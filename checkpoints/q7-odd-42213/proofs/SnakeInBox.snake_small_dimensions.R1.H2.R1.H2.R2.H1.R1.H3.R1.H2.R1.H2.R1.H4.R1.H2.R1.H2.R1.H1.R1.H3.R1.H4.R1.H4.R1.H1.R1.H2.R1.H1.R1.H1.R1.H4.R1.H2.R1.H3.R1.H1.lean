import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2755658 : Store4 := (node (node (node (node (node (lf 57349) (lf 132503030833297) (lf 14967087323) (lf 572024230805094494)) (node (lf 3422724115) (lf 106115557138605) (lf 9445746397716005191840) (lf 3162431)) (node (lf 1318945) (lf 127008023109831) (lf 1135039063399170220) (lf 1572928)) (node (lf 1532079) (lf 7584096337) (lf 2056439) (lf 1532079))) (node (node (lf 13221798021) (lf 522450545680990244) (lf 68725718556749) (lf 141304358772929)) (node (lf 696341) (lf 140200686117039) (lf 130307497435301) (lf 3342667)) (node (lf 55528357437477) (lf 1794253) (lf 140203907735759) (lf 139650862661696)) (node (lf 12684992653) (lf 1728595) (lf 8389566517) (lf 12684992653))) (node (node (lf 1122313) (lf 12886417576) (lf 69825498701911) (lf 3326211)) (node (lf 2214780949) (lf 141300197728417) (lf 9076843046387410583718) (lf 3285391)) (node (lf 125906229436549) (lf 15906480325) (lf 62129789599792) (lf 139653010145376)) (node (lf 16040583343) (lf 522464291522641940) (lf 17114783975) (lf 16040583343))) (node (node (lf 9731956871) (lf 4094124085) (lf 140202699612375) (lf 3211559)) (node (lf 4093911053) (lf 11953940565911115702276) (lf 62129722466349) (lf 139647641436176)) (node (lf 22542605918217) (lf 14966989007) (lf 958515) (lf 22542605918217)) (node (lf 62125695639569) (lf 9076798002144061571270) (lf 68726792364093) (lf 62125695639569)))) (node (node (node (lf 872488965) (lf 132504104607889) (lf 53332555817045) (lf 572022031244836926)) (node (lf 12013723795) (lf 864795044787683500) (lf 1859683) (lf 3350935)) (node (lf 6509830161) (lf 117661570228358) (lf 62129856897103) (lf 1867876)) (node (lf 4094042157) (lf 101553901350691461298487312) (lf 2056419) (lf 4094042157))) (node (node (lf 4764803079) (lf 103916265447603) (lf 123709890978005) (lf 141303419248833)) (node (lf 5704425477) (lf 1581121) (lf 9003056068993060733092) (lf 3211615)) (node (lf 29140078338053) (lf 5436448837) (lf 140203773452463) (lf 126458065109076)) (node (lf 1433647) (lf 6107619411) (lf 16980549861) (lf 1433647))) (node (node (lf 2751537157) (lf 4228341787) (lf 12913153249393756520526) (lf 3162391)) (node (lf 17593662603272) (lf 9445602264933595480224) (lf 128108608659625) (lf 3187075)) (node (lf 56628003282983) (lf 15906480269) (lf 132507192107185) (lf 139653278580836)) (node (lf 35737416622121) (lf 121510330671253) (lf 8523849851) (lf 35737416622121))) (node (node (lf 11745222791) (lf 4362575925) (lf 17114587351) (lf 3326247)) (node (lf 270233571573268492) (lf 125908377182341) (lf 13429788193594314162220) (lf 117659019165736)) (node (lf 26391030841352) (lf 13893165199) (lf 1007715) (lf 26391030841352)) (node (lf 91882494649641645491191824) (lf 9076798002144061472918) (lf 563017030879117372) (lf 91882494649641645491191824)))) (node (node (node (lf 2483200005) (lf 12550840499) (lf 6241869909) (lf 9445881521099197104318)) (node (lf 172051) (lf 1432179870104240174) (lf 15436906723) (lf 3342661)) (node (lf 6510092321) (lf 5436399625) (lf 69826438291535) (lf 2080894)) (node (lf 7315234853) (lf 132506252353741) (lf 1728691) (lf 7315234853))) (node (node (lf 10134560903) (lf 6936804533563976614036) (lf 139103322218709) (lf 3162371)) (node (lf 117110136283269) (lf 35738289143840) (lf 61029808136231) (lf 3162467)) (node (lf 10773348923201055662084) (lf 7315497029) (lf 1144046262788145326) (lf 125358687682646)) (node (lf 4228243495) (lf 14430150867) (lf 16443547829) (lf 4228243495))) (node (node (lf 2751602697) (lf 12819325083) (lf 140202833862875) (lf 3326231)) (node (lf 2147647496) (lf 5704884293) (lf 131957033582760) (lf 1179664)) (node (lf 96218610196615) (lf 7449747535) (lf 9445818464107210014896) (lf 139654083887216)) (node (lf 62125695688721) (lf 9003002017000365523092) (lf 8523833403) (lf 62125695688721))) (node (node (lf 6493974569610265067656) (lf 8389140541) (lf 53332689952801) (lf 3260715)) (node (lf 10805797007) (lf 5839118407) (lf 132507057823917) (lf 138549740404776)) (node (lf 8560118009301034123428) (lf 1712209) (lf 811059) (lf 8560118009301034123428)) (node (lf 106114751783057) (lf 15034163414) (lf 9445872513900345131228) (lf 106114751783057)))) (node (node (node (lf 13221568645) (lf 1482805) (lf 6510321749) (lf 141304359002337)) (node (lf 5704425491) (lf 1432213954964701230) (lf 522476937181675588) (lf 3195211)) (node (lf 15101075617) (lf 5369282568) (lf 13503584176538181550126) (lf 125357211287616)) (node (lf 11879686285) (lf 1080987069898670284) (lf 958549) (lf 11879686285))) (node (node (lf 13355835527) (lf 9002857884217955877012) (lf 1826911) (lf 3252619)) (node (lf 5838659591) (lf 106115691421881) (lf 531485236082032678) (lf 3342701)) (node (lf 99517145063557) (lf 14832771277) (lf 62129856716849) (lf 139652339056726)) (node (lf 12819243183) (lf 1744981) (lf 974935) (lf 12819243183))) (node (node (lf 79174032212100) (lf 1548349) (lf 15101321431) (lf 3227941)) (node (lf 119859250946194) (lf 6778560517) (lf 62129722662989) (lf 123154966773776)) (node (lf 95668787273862) (lf 7449862223) (lf 9445818463007429755056) (lf 95668787273862)) (node (lf 35737416605713) (lf 423386199232135190) (lf 17114816731) (lf 35737416605713))) (node (node (lf 7674638256168252850312) (lf 8389107757) (lf 53332488618016) (lf 3211569)) (node (lf 12819030159) (lf 6912794631) (lf 139104127590605) (lf 125356405981236)) (node (lf 385069) (lf 6510223437) (lf 2056437) (lf 385069)) (node (lf 97318390276241) (lf 6241869907) (lf 9335178535360133824700) (lf 97318390276241))))) (node (node (node (node (lf 141838207991812) (lf 106114751733905) (lf 16846119067) (lf 572024230805094462)) (node (lf 3422740499) (lf 139101174472885) (lf 9445746397716005126304) (lf 3211583)) (node (lf 270353) (lf 118211393151111) (lf 1135037413527748780) (lf 1736788)) (node (lf 12483674284) (lf 6510223377) (lf 2023651) (lf 12483674284))) (node (node (lf 1105927) (lf 522450545680990228) (lf 6241820749) (lf 141304224686305)) (node (lf 3556941829) (lf 17114341567) (lf 9003074085041039229124) (lf 3178833)) (node (lf 29139809902597) (lf 1794255) (lf 140203907735727) (lf 117661971955796)) (node (lf 15906349229) (lf 5839167571) (lf 7852564565) (lf 15906349229))) (node (node (lf 2751537159) (lf 1531963) (lf 69825498701903) (lf 3350935)) (node (lf 1543675913) (lf 7121298999747529801888) (lf 9076870068535266164902) (lf 3309935)) (node (lf 810742502202318980) (lf 13758931085) (lf 62129655382064) (lf 126459138850916)) (node (lf 16040452239) (lf 522468140014665748) (lf 17114783959) (lf 16040452239))) (node (node (lf 11745239183) (lf 68723570860085) (lf 17114587355) (lf 3227943)) (node (lf 6241624097) (lf 125908377247941) (lf 68726792429645) (lf 1376296)) (node (lf 26940786647049) (lf 16040730831) (lf 1007735) (lf 26940786647049)) (node (lf 62126769446929) (lf 8191327264458147414166) (lf 563017031416119388) (lf 62126769446929)))) (node (node (node (lf 1409359877) (lf 3959857203) (lf 68725987057755) (lf 9445881521099734106334)) (node (lf 12013756563) (lf 1564735) (lf 6913040483) (lf 3178821)) (node (lf 6510092321) (lf 126457663250566) (lf 62129856897071) (lf 1884262)) (node (lf 7315267629) (lf 132506252353743) (lf 2056403) (lf 7315267629))) (node (node (lf 2617434119) (lf 103916265447589) (lf 139103322218715) (lf 1157564759124345024)) (node (lf 5704687637) (lf 35738356260897) (lf 9003074083391570215076) (lf 3277151)) (node (lf 55528894341157) (lf 6241787981) (lf 131407143362735) (lf 138552693194836)) (node (lf 3288719399) (lf 5839151123) (lf 16980549845) (lf 3288719399))) (node (node (lf 73733) (lf 12819341499) (lf 12913288357932669026382) (lf 3227927)) (node (lf 2147663892) (lf 9445602264933327044768) (lf 132506789404841) (lf 3219847)) (node (lf 56627600613383) (lf 1695823) (lf 132507191877809) (lf 131956831289446)) (node (lf 62125695688745) (lf 9003002018649834406084) (lf 8389615707) (lf 62125695688745))) (node (node (lf 113811198697607) (lf 68723839311925) (lf 17114587343) (lf 3162411)) (node (lf 414364153214615572) (lf 116561924366468) (lf 13429788191944442740780) (lf 125355600674856)) (node (lf 26391030824968) (lf 16040845519) (lf 1007699) (lf 26391030824968)) (node (lf 106114751783081) (lf 9076798001593970114710) (lf 563013732344234044) (lf 106114751783081)))) (node (node (node (lf 4630683653) (lf 12148170899) (lf 8389369947) (lf 9445881518900173848766)) (node (lf 3556941843) (lf 11732696719620923932718) (lf 1876069) (lf 3162439)) (node (lf 53330676293649) (lf 5436383241) (lf 69826438291503) (lf 116561118134336)) (node (lf 7315365933) (lf 123709085556881) (lf 9224480056518695862450) (lf 7315365933))) (node (node (lf 11208302727) (lf 9002857885867424759972) (lf 139103322218701) (lf 3187075)) (node (lf 98966046916740) (lf 292768064666468384) (lf 531485236082262086) (lf 3342691)) (node (lf 10773348927599370608644) (lf 7315628109) (lf 1974385) (lf 126458199326806)) (node (lf 7449468967) (lf 14698586323) (lf 16443416757) (lf 7449468967))) (node (node (lf 335881) (lf 12550824091) (lf 15101321435) (lf 3244315)) (node (lf 1270064576834265106) (lf 6778626117) (lf 131957033566376) (lf 105562780467216)) (node (lf 127005338443943) (lf 6375989319) (lf 8892402629997261095088) (lf 139654889193596)) (node (lf 35737416605737) (lf 1761367) (lf 17114833147) (lf 35737416605737))) (node (node (lf 7674566190327676371080) (lf 4094074925) (lf 53332622934096) (lf 3309867)) (node (lf 12819112091) (lf 6912860231) (lf 139104396091597) (lf 139649252048936)) (node (lf 8560081976655523119240) (lf 6510223439) (lf 679987) (lf 8560081976655523119240)) (node (lf 132504104607919) (lf 15034163412) (lf 9445872513900345131196) (lf 132504104607919)))) (node (node (node (lf 13221601413) (lf 33538661834789) (lf 68725987057741) (lf 141304359002305)) (node (lf 46732801122323) (lf 12953575611) (lf 522476937181675556) (lf 3244363)) (node (lf 123708011454609) (lf 5369266184) (lf 140203907735783) (lf 126456722931776)) (node (lf 15906250925) (lf 1080978823360118928) (lf 958517) (lf 15906250925))) (node (node (lf 11208417415) (lf 9002857885867424645268) (lf 53332690034775) (lf 3260675)) (node (lf 1252047976952643590) (lf 106115691389105) (lf 9076870068535266394310) (lf 3211631)) (node (lf 125906229469349) (lf 15906513101) (lf 62129722499121) (lf 125359358771296)) (node (lf 16040468655) (lf 51132995510293) (lf 8523800679) (lf 16040468655))) (node (node (lf 9887797121270329483268) (lf 35738222026805) (lf 140202833862863) (lf 3309861)) (node (lf 4093911067) (lf 55531042086981) (lf 62129722662957) (lf 125353990062096)) (node (lf 126455515504774) (lf 7449731087) (lf 1007733) (lf 126455515504774)) (node (lf 62126769446957) (lf 531476438915366934) (lf 17114816699) (lf 62126769446957))) (node (node (lf 7674638256168252833928) (lf 106115557187765) (lf 123710025212065) (lf 3244337)) (node (lf 855771900466610318) (lf 56630687948871) (lf 139104127590573) (lf 126455917625396)) (node (lf 483375) (lf 7583965261) (lf 2007267) (lf 483375)) (node (lf 132503030833321) (lf 6376087635) (lf 9445872510601273245884) (lf 132503030833321))))) (node (node (node (node (lf 9798992004) (lf 132504104607913) (lf 9224371956933029675162) (lf 572024230804963390)) (node (lf 3025491222364862709779) (lf 139101174472877) (lf 9445746397715736690848) (lf 3277119)) (node (lf 532513) (lf 127007486173319) (lf 1957999) (lf 1753174)) (node (lf 1417261) (lf 7583965201) (lf 2023635) (lf 1417261))) (node (node (lf 1543577607) (lf 522446697188851732) (lf 8389369941) (lf 141304224686273)) (node (lf 5704425477) (lf 17114325179) (lf 9003074085041039229092) (lf 3211601)) (node (lf 55528894308389) (lf 14631420108) (lf 132507191861423) (lf 123159530176596)) (node (lf 15906218125) (lf 6107603027) (lf 7852564533) (lf 15906218125))) (node (node (lf 73735) (lf 4228358203) (lf 69825364451415) (lf 3178765)) (node (lf 2214780937) (lf 9445602264933595545776) (lf 9076870067985174806694) (lf 3342703)) (node (lf 1026915284316102788) (lf 15906611405) (lf 141303419363565) (lf 131956697071716)) (node (lf 8781505959783715618958) (lf 117112149942421) (lf 16577781975) (lf 8781505959783715618958))) (node (node (lf 13892722831) (lf 8389107771) (lf 140202699579599) (lf 3260711)) (node (lf 4093812749) (lf 117111747289221) (lf 68726792429613) (lf 105564391079976)) (node (lf 26391030841380) (lf 14027448463) (lf 974931) (lf 26391030841380)) (node (lf 91880723694654925561987088) (lf 9076798002144061571222) (lf 563017031416119356) (lf 91880723694654925561987088)))) (node (node (node (lf 2483101701) (lf 3557187603) (lf 6510321755) (lf 9445881521099734106302)) (node (lf 7748434236364146507923) (lf 69823350956091) (lf 194620404039779) (lf 3227973)) (node (lf 4362346513) (lf 5436399685) (lf 69826572574799) (lf 1966192)) (node (lf 4094009381) (lf 123709085573265) (lf 2056371) (lf 4094009381))) (node (node (lf 4764917767) (lf 101716973625493) (lf 139103053766869) (lf 1157564758318907584)) (node (lf 46732801122309) (lf 35738221944865) (lf 9003074085041038983332) (lf 3293535)) (node (lf 55528894275589) (lf 7315529805) (lf 140203773255855) (lf 139652204838996)) (node (lf 4228259887) (lf 6107586579) (lf 16980549813) (lf 4228259887))) (node (node (lf 2751602697) (lf 12685107355) (lf 12913288357382577635406) (lf 3277079)) (node (lf 1476558856) (lf 9445602263833815416992) (lf 132506789388457) (lf 92368640737296)) (node (lf 1324083581899038726) (lf 5436465223) (lf 132507057660081) (lf 139653412798566)) (node (lf 35737416622097) (lf 9003002018649834406036) (lf 8389615675) (lf 35737416622097))) (node (node (lf 1187857) (lf 4362575917) (lf 1843297) (lf 3195179)) (node (lf 414364153214615564) (lf 125358017388676) (lf 139104396091621) (lf 126455112319016)) (node (lf 101716705222823) (lf 16040714383) (lf 1007667) (lf 101716705222823)) (node (lf 97318524493969) (lf 123709622509781) (lf 141304224522429) (lf 97318524493969)))) (node (node (node (lf 4630814725) (lf 12550824083) (lf 53332555767885) (lf 9408965512754617893054)) (node (lf 5704425491) (lf 1432213955031851066) (lf 55531981545509) (lf 3211591)) (node (lf 12953329809) (lf 5369282628) (lf 13503521126143398363182) (lf 117660629778496)) (node (lf 11879686309) (lf 132505178579089) (lf 1024117) (lf 11879686309))) (node (node (lf 13355786375) (lf 9002857885867424759956) (lf 139103053717709) (lf 3195139)) (node (lf 1237015) (lf 35738289045536) (lf 531485236082262054) (lf 3178861)) (node (lf 99517413531813) (lf 3984911095072614285324) (lf 62129856946257) (lf 131955757547606)) (node (lf 7449600047) (lf 14698602707) (lf 1040503) (lf 7449600047))) (node (node (lf 92918464454791) (lf 16845856923) (lf 123710025162959) (lf 3326235)) (node (lf 12550627475) (lf 6778691653) (lf 1941613) (lf 116557896908816)) (node (lf 127004935774343) (lf 7449731143) (lf 9445818464107209818288) (lf 127004935774343)) (node (lf 26941055115281) (lf 52232641372183) (lf 16980599003) (lf 26941055115281))) (node (node (lf 7674638247921714299016) (lf 68723570810925) (lf 53332622934048) (lf 3326251)) (node (lf 10805764239) (lf 6912925767) (lf 139104396091565) (lf 1474612)) (node (lf 8560118009301034123400) (lf 7583965263) (lf 4501537042519412064306) (lf 8560118009301034123400)) (node (lf 132503030849681) (lf 1794139) (lf 9445872513900345000124) (lf 132503030849681)))) (node (node (node (lf 11074183301) (lf 33538661720085) (lf 6510321741) (lf 141304358904033)) (node (lf 172037) (lf 140200686117051) (lf 522473088689405988) (lf 3260747)) (node (lf 1351717) (lf 181425459019852) (lf 132507192058063) (lf 131954281152576)) (node (lf 12684992677) (lf 1080987069898670224) (lf 8389566565) (lf 12684992677))) (node (node (lf 13355901063) (lf 106115288703145) (lf 69825498701915) (lf 3293443)) (node (lf 14429642899) (lf 141300197744801) (lf 9076870068535266394278) (lf 3244399)) (node (lf 125905424130181) (lf 14027432077) (lf 62129789829200) (lf 131956428636256)) (node (lf 12819226791) (lf 522468140014780484) (lf 8523800663) (lf 12819226791))) (node (node (lf 95117487743109) (lf 4362575931) (lf 15101321423) (lf 3326245)) (node (lf 4093911061) (lf 55530505150469) (lf 68727060930637) (lf 131951059927056)) (node (lf 1384489) (lf 4058707078566841466894) (lf 958563) (lf 1384489)) (node (lf 35737416572945) (lf 531472590289027094) (lf 16846119099) (lf 35737416572945))) (node (node (lf 1204243) (lf 139101174472891) (lf 9445746397716005191888) (lf 3326257)) (node (lf 999903581619568782) (lf 56630687883271) (lf 130307497500845) (lf 131953475846196)) (node (lf 163831125229612) (lf 62128917192781) (lf 2007251) (lf 163831125229612)) (node (lf 106114751766673) (lf 8255168603) (lf 2089087) (lf 106114751766673))))) (node (node (node (node (lf 1089541) (lf 132503030800529) (lf 1810525) (lf 572024230268092478)) (node (lf 10403111059) (lf 139100905971885) (lf 9445746396616225063072) (lf 3309887)) (node (lf 794657) (lf 127008023044231) (lf 69826572574823) (lf 1835104)) (node (lf 3288703013) (lf 62128917192721) (lf 2023603) (lf 3288703013))) (node (node (lf 2617319431) (lf 522450545680875540) (lf 8389369933) (lf 141304224555201)) (node (lf 5704687637) (lf 17114325167) (lf 8707908163813707907236) (lf 3162451)) (node (lf 55528088969221) (lf 1679437) (lf 140203773452495) (lf 125358553464916)) (node (lf 8707709976289488437388) (lf 5704933395) (lf 7852433461) (lf 8707709976289488437388))) (node (node (lf 2751537159) (lf 8254890043) (lf 69825364418639) (lf 3244301)) (node (lf 2214764553) (lf 9445602264933595545760) (lf 132506789404901) (lf 3252619)) (node (lf 1368103) (lf 14832738445) (lf 132507192107217) (lf 138553766936676)) (node (lf 1450033) (lf 121510599237781) (lf 2056315) (lf 1450033))) (node (node (lf 113811198713999) (lf 35738221977645) (lf 14967038159) (lf 3309863)) (node (lf 6241624085) (lf 125907840311429) (lf 13429734148748914294828) (lf 116559507521576)) (node (lf 22542538801160) (lf 16040714439) (lf 974899) (lf 22542538801160)) (node (lf 91882494582086001678942224) (lf 9076770979996205891734) (lf 563017031415988284) (lf 91882494582086001678942224)))) (node (node (node (lf 4630585349) (lf 1378133375302656018) (lf 68725718605909) (lf 9445881521099733975230)) (node (lf 1220629) (lf 69823350956079) (lf 15504023779) (lf 3293509)) (node (lf 6509830161) (lf 4765294601) (lf 69826572574767) (lf 2064508)) (node (lf 3020201997) (lf 132505178595473) (lf 1859763) (lf 3020201997))) (node (node (lf 4765048839) (lf 103915996881045) (lf 123709890928845) (lf 1157563658807279808)) (node (lf 117110136283283) (lf 35738289143856) (lf 1892455) (lf 3318163)) (node (lf 10773132750418941878276) (lf 6241755205) (lf 1080995317645164718) (lf 123159664394326)) (node (lf 7449485359) (lf 12470404365078758055954) (lf 16443547861) (lf 7449485359))) (node (node (lf 139273) (lf 16845873339) (lf 123710025195735) (lf 3293463)) (node (lf 2147663880) (lf 1613893) (lf 131957033582820) (lf 98965710602256)) (node (lf 1324114368627269638) (lf 6376005711) (lf 9445818464107210014928) (lf 138554572243056)) (node (lf 62126769446959) (lf 9002984002601856041108) (lf 8523833435) (lf 62126769446959))) (node (node (lf 44533509398537) (lf 68723839311917) (lf 53332690051153) (lf 3244331)) (node (lf 10805797015) (lf 1630279) (lf 132507057823949) (lf 131952670539816)) (node (lf 6789194545579406164104) (lf 8781650092566125265038) (lf 811091) (lf 6789194545579406164104)) (node (lf 132503030849705) (lf 14564376788) (lf 139104127525053) (lf 132503030849705)))) (node (node (node (lf 9463472261) (lf 102266662445202) (lf 68725987057749) (lf 141304359002353)) (node (lf 3556941843) (lf 1432213955031851054) (lf 59930162274341) (lf 3162443)) (node (lf 15100813457) (lf 4698177544) (lf 13503584177088541343790) (lf 123158187999296)) (node (lf 12685025453) (lf 132506252353681) (lf 958565) (lf 12685025453))) (node (node (lf 10134610055) (lf 9002839869819446395028) (lf 1135030266232520908) (lf 3227907)) (node (lf 5838659603) (lf 35738154827808) (lf 531481387455791142) (lf 3309933)) (node (lf 125905692598437) (lf 14027432133) (lf 62129856946225) (lf 138552827412566)) (node (lf 11879702695) (lf 14430134419) (lf 974951) (lf 11879702695))) (node (node (lf 92918464454789) (lf 9224227824150620029082) (lf 140202833862871) (lf 3178789)) (node (lf 14698373275) (lf 5704818693) (lf 68727060930661) (lf 117657408552976)) (node (lf 127005338427527) (lf 5302181903) (lf 9445818464106941382832) (lf 127005338427527)) (node (lf 62125695672361) (lf 531476438915366982) (lf 16980598971) (lf 62125695672361))) (node (node (lf 7674638256168252850316) (lf 8389107765) (lf 53332622835744) (lf 3178801)) (node (lf 12819112087) (lf 5839052807) (lf 132507057627309) (lf 105565196386356)) (node (lf 8560118009301034107016) (lf 62128917192783) (lf 2023669) (lf 8560118009301034107016)) (node (lf 106114751766697) (lf 6376104027) (lf 9445872513899808129212) (lf 106114751766697)))) (node (node (node (lf 13221666949) (lf 270245118056103956) (lf 8389402717) (lf 141304358904001)) (node (lf 434197) (lf 12953575599) (lf 522476937181429796) (lf 3293515)) (node (lf 29140078370853) (lf 1695949) (lf 132507192058031) (lf 138551351017536)) (node (lf 15906218149) (lf 1080987069898653840) (lf 8389566549) (lf 15906218149))) (node (node (lf 13356032135) (lf 12416614568) (lf 53332690001999) (lf 3318163)) (node (lf 14429642887) (lf 141300197728433) (lf 8781695141208057757862) (lf 3260783)) (node (lf 125906229502117) (lf 14832738501) (lf 62129789829168) (lf 138553498501216)) (node (lf 16040452263) (lf 522468140014780436) (lf 7986798679) (lf 16040452263))) (node (node (lf 112161729912964) (lf 68723839311931) (lf 17114603743) (lf 3162407)) (node (lf 6241394709) (lf 55531042021381) (lf 68727060930605) (lf 138548129792016)) (node (lf 26940786663461) (lf 14027448519) (lf 958547) (lf 26940786663461)) (node (lf 62126769446953) (lf 531476438915268630) (lf 2072701) (lf 62126769446953))) (node (node (lf 1543675923) (lf 139100906021045) (lf 8302034753247350751392) (lf 3309875)) (node (lf 999903581619536014) (lf 12027736550504854511622) (lf 1080994217999302828) (lf 139650057355316)) (node (lf 1532077) (lf 53331750395921) (lf 2007219) (lf 1532077)) (node (lf 132504104607917) (lf 4501428942933745877018) (lf 69826438225983) (lf 132504104607917))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8ea3aac2f507ad 0x1812118c2310afe 0xe8c1ed423b8b92 0x178c2b583bc8eaf) (w 0xa7415081828eb3 0x15942b586048eb7 0xf7c2b283d88ebb 0x17ec2bc85f687b3)) (q (w 0x1596053822287bf 0x17de2e1846507c1 0x12b22fdc2f507b1 0x12f2253c4a70af6) (w 0x180a256c5870b1e 0x4d427f475f8a0e 0xf141a082390276 0x162c30543c58b22))) (q (q (w 0x7c17647618b0a 0x17c41e583cd09da 0x1d8e1d985ab0baa 0x1d962b3857307b5) (w 0x1d9e2d585d30be1 0x179a3b4c3a3077d 0x16141f4476b8b92 0x1b0433243e387c6)) (q (w 0xa6c14f818287d3 0x199624584b28537 0x1db62e9861b0be9 0x1bc437584ed0ecd) (w 0x1b9e37386ef0de6 0x17d2378c6cb0d31 0x16b43b6476f8ba6 0xa9c0c147718506)))) (q (q (q (w 0x1dd62b7849c8ee7 0x18023bbc5c90c01 0x1dee1eb87798ad6 0x180a1e1c5990785) (w 0x174c2f9477d8b92 0x1e0630c876e8eff 0x60a3c1c5b50c05 0x814166478583ee)) (q (w 0x101c26a85f88f0f 0x89c2b0821e8f13 0x89e27683de843f 0x17ca2b0c63f0c9d) (w 0x3a22bfc57f0b1a 0x16d430240098012 0x19cc357869e8c7f 0x60a327c17d063a))) (q (q (w 0x1e2e13e82850a46 0x1e3605782130469 0xd5e1ab835b0ef5 0x17d21adc2050589) (w 0x1e3e2d6877b8506 0x19d60be86430ce9 0x3fa3c8c3a30781 0x15c424e47938546)) (q (w 0x1e5e2eb81828f2b 0x1942325c6c70c95 0x13cc1ef46518c86 0x8e42c883d08f33) (w 0x1e6e245849c8b23 0x1e423cec4d507bd 0x173c30247918b32 0x1e862ea84048f3f))))) (q (q (q (q (w 0xf023d1c43308f9 0x19cc0be47a58ae6 0x1e9e28386088ce7 0x1ea624585070965) (w 0x1e4e08c845f0f25 0xada3d5c4d70bd5 0x17742c947ad83c6 0x1ebe2b982228bbb)) (q (w 0x1ec618e86f10d75 0xb3c18a47b38a2a 0x1ede2e9860a8f6b 0x19bc3dcc6c70c6d) (w 0xa1c0c147bb8006 0x1efe20383d08f7b 0x1a6a3dec27f0f79 0x1ee618e80030f72))) (q (q (w 0x126a3e0c2710bcd 0x11041eb47c38ad2 0x190c32047c58b7a 0x190e2b784988c83) (w 0x17242f147c7877a 0x1f2e2b783c08f93 0xefa3e6c5d50b25 0x1f3e2d384190156)) (q (w 0x1c623e8c1250939 0x135c38647d385aa 0xe0423c47d58e12 0xd7c27b83248faf) (w 0x153a27bc5570aa2 0x140c3ecc5570336 0x176c0c145038a9e 0x1f7613582b68fb7)))) (q (q (q (w 0x33a3efc4df0bc9 0xe1c23b47e1816a 0x1f961b884788fc7 0xa3f3c4d50bc5) (w 0x179a31bc6390c6e 0x15cc1df46398b3e 0x6dc16447e9844a 0xed42ee47eb837a)) (q (w 0x1fb602983168bbb 0x1b1231cc26b0c71 0x13542a947ef8cea 0x1fce16a87088fe3) (w 0xf0a3fac3310bc5 0x54c0c147f7811e 0x14c1c083188ff3 0x1eee3dd817c8ff7))) (q (q (w 0x9ac3fec56d0445 0x29c31cc59f0c72 0x20061c083148fff 0x1262337c66f02f9) (w 0x40406848038ad2 0x1a6e34d831c900b 0x179a403c27b0305 0x202e1de88098ad6)) (q (w 0x89227ec4fd0949 0x67411a480d8f4a 0x22e0458216901f 0x1812408c4fb0949) (w 0x10541de48138ada 0x18cc3188002902b 0x18ce12c82c28c63 0x11d240bc41908e9)))))) (q (q (q (q (q (w 0x174c3064819820e 0x145414687ee9037 0x20763008605036a 0x12a240fc04b01a1) (w 0x135c2f1482185d2 0x209609281669047 0x209e111856d0bcd 0x1bca412c0531049)) (q (w 0x1852374c6e90882 0xcf41cc4829854a 0xf9219ec07900e2 0x94c2c9482b8762) (w 0x9d42f2425584aa 0x1bc4354482d89be 0x20be22686f1863a 0x1b42414c5db1051))) (q (q (w 0xa04403483183c6 0x1eae2ce87aa900f 0x20ce20381010905 0xada41ac3b1079d) (w 0x20e61388837820a 0x89441dc5710935 0x155c19d8550907b 0x21060298168907f)) (q (w 0x210e1ee856f0965 0xb2c16381f1100d 0xb340fe875a908b 0x6541194847858e) (w 0x6560cd85f30b1a 0x1e2424c3850631 0x141c300484b80c6 0x213e21283be909b)))) (q (q (q (w 0x12aa428c45507c1 0x168c1e04853859e 0x12d242ac7190fa6 0x144c32748578916) (w 0x7cc16548598a22 0x217628284b890b7 0xa6a42fc5690965 0x218616382cd03fe)) (q (w 0x1212431c4590909 0x1792432c38b08aa 0xe1418d486789ae 0xb2a435c05110d3) (w 0xa04403829b036e 0xb340fe829a90db 0x18c0e2486f858e 0x21b414d81f110e3))) (q (q (w 0x21b64378281100e 0x21ce24582f5096d 0x8ea3b5c5950ed5 0xfb441548758b6a) (w 0x21de167849c9057 0x10941d18595077d 0x16542cc872a90f3 0x21f627685f290f7)) (q (w 0xf723d3c5b50f4d 0xd4260487f85ea 0x220e17783189103 0x1d5a427c599109d) (w 0x141c3bb48858b72 0x222626284d0910f 0x8ca15fc2bf1095 0x8da425c57b0b1e))))) (q (q (q (q (w 0xa445c57b0b1e 0x171426046418c82 0xc6a446c48f098e 0xe142a1488f80a2) (w 0x1d440f086e09123 0x225617a84b89127 0x14fa407c80f046d 0x77436e48978a0e)) (q (w 0x122c25b489983be 0x21ce2df88729137 0xb2a44ec7db0c19 0xf3244fc1190536) (w 0x6ec3ed48a18862 0xa1413e81829147 0x229e24784ba914b 0x1f6a454c2710e1d))) (q (q (w 0x22ae309860f0a46 0x22b614081ff0599 0x17c4457c5890955 0x60c152860e9163) (w 0x160430948b38fb6 0xb543a346118c22 0x22e129808a8c27 0x2082129c5a91021)) (q (w 0x16fc3aa48118b5e 0x1d7e2dd875e9043 0x22c23e8c5a50fa1 0xa1c0ca48b18b52) (w 0x21be08a886e832b 0x21b21abc44706ad 0x16fc43f486d822a 0x18f631e800290ff)))) (q (q (q (w 0xa31ac6350005 0x19ac0be40038c76 0x19ae336817c8c77 0x83a0bec67102f9) (w 0x1a5c18e420f8cfe 0x19c634c831c8cdb 0xc7233fc69d0639 0x1a8418e46978d3e)) (q (w 0xebe35383ae863b 0x123234cc6b30919 0x1b24340448d8d62 0x192636486488d03) (w 0x1a4a32fc6c90cbd 0x1b2431d46938d92 0x19b6364866c8c77 0x12321d7c6c9075d))) (q (q (w 0x1b2c31a448d8d92 0x19ae365866a8c6b 0x1962338c6cb0ce1 0x1b1c33146598d8e) (w 0x1a36363868c8cc7 0xa34ec6c10d7d 0x1b040be40038d82 0x19fe360867e82fb)) (q (w 0x1ab2347c6af0d1d 0x1abc31e469f8d5e 0x1a5e35786968c7b 0x195232ec6890cb9) (w 0x1a2433446558d12 0x19f6344867c8cd3 0x1d8a0cac5ad0329 0x15f41e246898642))))))) (q (q (q (q (q (q (w 0xd5e2de8356878b 0x20f2350c5710449 0x49424f46a7824a 0x4943ca82208d5b) (w 0x83410587ba8d5f 0x87c11181230d63 0x1abe2d286ae8d67 0x219a35fc269056d)) (q (w 0x167443346c18b42 0x175c0fd82888d8f 0x13b41ef85f10ab2 0x153a364c4cd0b52) (w 0x17d2365c4ef0722 0x20f627f87638346 0x219e2cc85970e4d 0x12740c583310c9d))) (q (q (w 0xbd437d48b58936 0xeac17b8636916f 0x1bea45cc3db07b2 0x17c245dc6fd0a0e) (w 0x165c3a3483d907a 0xe2c23e48bd8b2a 0x1be2460c45b117f 0x228a37cc5970b36)) (q (w 0xb1c3078611032e 0x170c23482a30596 0x4942d28220832f 0x230e16783d09147) (w 0x1b06360856d1145 0x1f5a462c5050c05 0xdc403d48c78222 0x232e12c82b69193)))) (q (q (q (w 0x23361d383a50f71 0xc6a467c0a10785 0x28406848d18702 0x23561be847891a7) (w 0x15bc118811d0939 0x168c1e183bd011e 0x23660cf84fe91af 0x236246dc0431199)) (q (w 0x17d411988d9868a 0x23762c085870be6 0x1e5a3d2c7a50445 0x1e5e1ef85f50336) (w 0x1eee0a4814b0f75 0x51246fc5d30c1d 0x8cc11a801d033e 0x5161ef85f50b1a))) (q (q (w 0x23860fe81f10305 0x1e7a471c05301a1 0xdf418e479f887a 0x136418e48e586ee) (w 0xffe2e783fe91cf 0x342474c4d90a79 0x193405d48eb813a 0x1e242a148ed8006)) (q (w 0x77c15b478988f2 0xedc05e808c91df 0x23c647086d0811b 0x1932479c1150db5) (w 0xac47640038006 0xefc02488da8c9b 0x236e20c80a101a2 0x13aa47ac37706fa))))) (q (q (q (q (w 0xefa47bc6970d6e 0x10241de48f9874a 0x23f621e847491f7 0x11a446f44098812) (w 0x170c46f48ff8b86 0xa540bd82969203 0xa56151871082f7 0xa5e2f9834509fd)) (q (w 0x2352481c5d70be9 0xa8c48048d5882a 0x23f2482c61b08d2 0x27432648fd881a) (w 0x34406781690122 0x9b415b464d80a6 0x242621c8604920f 0x5aa485c2a30c21))) (q (q (w 0xd142fa490d80a6 0x244605883cc921f 0x11e2489c0910c79 0x235420c88db06ee) (w 0x5ac24b854291ab 0x236e02983810636 0xc6a48ac5a311a9 0x237a48bc05305aa)) (q (w 0xa8c16449198c36 0x235643388d49237 0x14f248ec1150da1 0x1c0a48fc4d506b2) (w 0x33a46ac10711aa 0x27402d492180a6 0x1efa075c0eb01da 0x34423c82cf011e)))) (q (q (q (w 0x3b602983810636 0x235438285ad0762 0x135c24c47bf820e 0x248e20b847891ab) (w 0x2392492c5c90d8d 0x11e42e582470cea 0x105c123c5eb0bc6 0x41c387870909ae)) (q (w 0x1efc45e81cb03ae 0x23d423c49278e06 0x245648a874691eb 0x41c48a841711e9) (w 0x1c9a47ac7bf117a 0x23d649388f511b6 0x3b248ac08f0799 0x3b61d885b3020e))) (q (q (w 0x107c123853b08f1 0x3b447a4247820e 0x23d62e685e681db 0x170c30a492784ca) (w 0x72c0eb82469253 0x3b4398873711b6 0x180a076c7bf117a 0x1822123c1ad035e)) (q (w 0x1dfa3dfc1ad035e 0x171c46248db8c36 0x180c2828554918b 0x13d43ad89009257) (w 0x8c2496c62511b6 0xac0b3492f8482 0x13a2498c043019e 0xb22499c66d0d6a)))))) (q (q (q (q (q (w 0x24de27a89358536 0x246a49cc18b1265 0x18ec33b493b8c3e 0x127a49fc1e9127b) (w 0x23142aa49418026 0xa2c14d84f50be6 0x231638686250592 0x13a2351c66d0d45)) (q (w 0x185c3db49438316 0x1c442e2851b128b 0x3424a3c70d0e16 0x247446249498026) (w 0xdc40e382830b5a 0x1c32462c3830b6a 0x16b421c8711125a 0x11d423c88c50506))) (q (q (w 0x2ec328831c918b 0xa3433a46519262 0x1c040e482b1063a 0x4740c3892f04b2) (w 0x33c047807f0ca2 0x574029837901a2 0x1fb2328c43d069e 0x2ec498802d092e)) (q (w 0x62c27486b50c92 0x14c06780d100fe 0x192630b890089d3 0x127c05d82d90005) (w 0x33c068807f1262 0x1924386400380a6 0x6fc3de492d8e22 0xac4145892c9297)))) (q (q (q (w 0xc08e892f04b2 0x34404784e90e02 0x3b40ae805306f2 0x231432884390b2e) (w 0x41c23c847501da 0x13a628a86028007 0xc72001c0030e1d 0x138c0f486518cfa)) (q (w 0x110c2f182470312 0x16d42e4876b087a 0x97c32741e98b2e 0x19f60c485c9048e) (w 0x138c33e838303d1 0x17243b5843d0bc6 0xd3c2cb80ed0b6a 0x6242f541e988f2))) (q (q (w 0x1f1a462c4e50cfb 0x23d2496c4e305b6 0x249c49f48f584be 0x1fb24a6c597118a) (w 0x49c24b88ed005a 0x344067816700fe 0x20bc2e585e300a6 0x24ea4a7c34f0b2e)) (q (w 0x253c23c493b822a 0xca440185e2929f 0x6ac4a7495189c6 0x41c23c8951129a) (w 0x172c3e0494d8b2e 0x11e44a8834f0c9e 0x25340e4859711ea 0xe0c2cb8107118a))))) (q (q (q (q (w 0x3b4083847903d2 0x1c3a001c8190006 0xb425b41e9928e 0x6bc0d588568f83) (w 0x251e245849a918b 0xb6c466494d8b2e 0x12ca16dc3bf0786 0x25224a7c35306b2)) (q (w 0xac3e049498092 0x19ee31b867a8f83 0x155a4a9c4690ea5 0x122c24c49558a36) (w 0x2506093894092af 0x1c324acc3730d35 0x256e38787010c4a 0x127a4aec3331265))) (q (q (w 0x18da4afc32f0666 0x256a4b0c69b0122 0x24dc1ef495b81da 0x1c043868283123a) (w 0x247620381c70e1e 0x8e4476811d1261 0x1fc26a858d1282 0x3441ef85f5011e)) (q (w 0x1342d68283019e 0x165c48e870f0e02 0x16342fa491d880e 0x16b414189378472) (w 0xc076891c92c7 0x24e248ec10712b6 0xb418c49398666 0x33c068807f11da)))) (q (q (q (w 0x11bc0888163024e 0xa3435d84e892b7 0x25342b4864f0ce2 0x16d42cb895f0936) (w 0xfdc221893912b6 0x74c0e4800301da 0x19d435c44e9923a 0x193a4b2c94312b7)) (q (w 0xa34206896786e6 0x23c49782590562 0x57408e816301a2 0xcac0e981c90552) (w 0x1e7a4b4c11108ee 0x24e64b28939051a 0x126c4a685691039 0x20762da85971272))) (q (q (w 0xa342b489650935 0x20741a886090c02 0x25a419585b50b2e 0xc07684e908ee) (w 0x24740e981c90222 0xa342e8863e89d3 0x185c30d871c8c7f 0x1c843128750903b)) (q (w 0xfdc417481d903a 0x1c7c30f87529273 0x126240ec81d0e9e 0x16b449b49658666) (w 0x16dc24587c0926f 0x25ae1d883d092d3 0x25a4388846903d1 0x34403f812711da)))))))) (q (q (q (q (q (q (q (w 0x3b40888163019e 0x53a0f4c91d09d2 0x1ae43308943129a 0x34403f86410c6a) (w 0x16dc44d44e982ce 0x24c402984e89137 0x724490859712be 0x197c0a744e98222)) (q (w 0x12744a1848b0d6a 0x1244a48167093e 0x7a4498895f09d2 0x444001859701da) (w 0xac2076c91d0392 0x12447541e984ba 0x197e029831889d3 0x110c23b83510c01))) (q (q (w 0x13940c485e4923b 0x252614682b09263 0x1c424afc8030bc9 0xdcc18c496d88d2) (w 0x25c6010800492df 0xc6a4b9c5e1093d 0x1f0c49849758706 0x107c076493189ca)) (q (w 0x19f2001c7090006 0x146c31740ed8316 0x25aa33ec60f0c2a 0x1240b54977859e) (w 0x23c4714979824e 0x215e2db885692f7 0x19324bec1b11081 0x4740b540038006)))) (q (q (q (w 0x41c001464d925e 0xca419687c68007 0x1c3410486d08f8f 0x26062e8860292ff) (w 0x1dfa4c1c5210f6d 0x26162d6828709ea 0x1dbe2d686170edd 0x261e194832d0eb1)) (q (w 0x262634b86b709cd 0x179a4c5c6c50a29 0xb4476498d8b96 0x97c4a4498f862e) (w 0x7240e986729293 0x264e14782b49323 0x1c124cac46b0649 0x1a1414c40038006))) (q (q (w 0x265e1d883ea8533 0x181a4ccc3a50779 0x22aa303c6090ac6 0x2272304c61f0eb6) (w 0x187c0ff81f30eb6 0x266e16c8316913b 0xb224cec2d30639 0x1d24cfc209022a)) (q (w 0xf8a07ac07b01ea 0xc8c21b49a185de 0x268e2eb85f2886f 0x22ca4d2c34f08e9) (w 0x261448087b70382 0x1ef427a85f2934f 0x107c23a49a98306 0x26b615388aa9357))))) (q (q (q (q (w 0x26be221843d0d2d 0x26c6221843d0d35 0x23ea226c3f70899 0xd7c1cc48fb874a) (w 0x21140e088069367 0x21b608a886f10da 0x60a1bfc37f08f1 0x11da4dac1ff03e6)) (q (w 0x26143ad49b78706 0x26e62c68236930b 0x26ee05a82ef07d5 0x202a4dec4170e1d) (w 0x1246bc8d704b2 0x172c2f149bf815e 0x270e0e0852e9383 0x12480c9010f6e))) (q (q (w 0x148428143b7876e 0x13cc21a8766938b 0x27260318076938f 0x272e29182a70c19) (w 0x14c24e6c3c90471 0x13c4ba49cf86c6 0x274602280ce92eb 0x12624e9c0a1109d)) (q (w 0x138e2ce82d309c6 0x24b24eac94f08ed 0x269423c492d8b3a 0x275e0208172934b) (w 0x27661a8834d0965 0x1aec28b49d593aa 0x235e2ce88d693b7 0xf820ecc1d9056d)))) (q (q (q (w 0x64409749dd88c2 0xb7c05283c293bf 0x278e13585e493c3 0x26da4f2c3670615) (w 0x5c02f49e7821e 0x221a00bc07700f2 0x188c2f848878b76 0x27ae27685f093d3)) (q (w 0x257a46bc2d511ad 0x27b626b895f8b3a 0x22762e0851b1139 0x129a4f7c2d5062d) (w 0xcc44049f189aa 0x27ce26a84989103 0x2294162854911b5 0x206a2a4c81b0a46))) (q (q (w 0xe0423b49f58c36 0x27e61c3854293ef 0x12ca4fdc38708f1 0xb1a4fec50905e6) (w 0xc524ffc8ad0eb6 0x13ec2fc4a0185ea 0x13c409f84a49407 0x281e24784a4940b)) (q (w 0xf9a504c5bd0475 0x16fc3ab4a0b8762 0x26fe05889be941b 0x233a2a4c9850a91) (w 0x71c29f48cf85aa 0x28460c88932941f 0x284e05b80b90c81 0x285634d831d1172)))))) (q (q (q (q (q (w 0xbc41abc35706b9 0x16ec426435d8a1a 0x23562ce88d4909b 0x21a250bc6590d35) (w 0x10c41ef4a19809e 0x212602788489437 0xf0a50ec425119d 0x10ec23a4a1f85aa)) (q (w 0xada511c40b1443 0x1e0a076c26f01da 0xfec1df47838b92 0x8f43c34a2587ee) (w 0xf2c00f83cc8f0f 0x28a608388d2944f 0x11e2515c1070195 0x84c4b84a2d820e))) (q (q (w 0x32a4b8c231046a 0x28c60838a2f813e 0x11d2519c97107a1 0x148c3084a358216) (w 0x18440e180fe946f 0x28ee05587909473 0x120a51ec2690445 0x182a51fc623072e)) (q (w 0xac2520c5c10a36 0x9c41584a438216 0x291e22d8610948b 0x2ac51e4a498a42) (w 0xf9e2e283e6947b 0x1842525c4a107a1 0x11ac3084a4d88be 0x17ca528c521149f)))) (q (q (q (w 0x13ec2d485d3050a 0x27c13b822294a7 0x295e2d588a094ab 0xf3a52cc38d0909) (w 0xf921e7c3cd067e 0x13fa01ec3e1007a 0x2fc1f54a5b8682 0x297e27684a494bb)) (q (w 0x183a530c04f019d 0xfaa4e1c60b1386 0x100c06c4a638606 0x101c40c44038bae) (w 0x27ae2d489ea94cb 0x299e2c0858b0079 0x9c4534c1050561 0x29b6283878294d7))) (q (q (w 0x342537c45f0905 0xcc02c404d809a 0x29ce22b847c94e3 0x15524d1c4ed1345) (w 0x123c2544a758372 0x1e8622787a094ef 0x21f23bdc6270ef5 0x1764202487d8b52)) (q (w 0xd8c3084a7988a2 0x9bc3ef4a7b86c2 0x29f61c285408fbf 0xf253fc1a30a01) (w 0x77c2a04a81876a 0x269e30b89a69507 0x1afa542c5250aa1 0x14842ab4a878216))))) (q (q (q (q (w 0x2a2e18583e09513 0xf9253dca7b0aa9 0x9a42f54a8d876a 0x2a4613482b0951f) (w 0x17c2549c623044d 0x16a42e984ed0c2e 0x2a5e0d98516952b 0x2a6621885ab0795)) (q (w 0x2a6e21886190ecd 0x260a54ec5b907ad 0x198c0a7498388b6 0xc7c1c589c4953f) (w 0xc1c1db49c58c3a 0xede2e283e307ca 0x8ca298c1bb0a61 0x1e12550c13b0422))) (q (q (w 0x7bc0ba478583d6 0x170425d4aa382a6 0xccc1fb831c954b 0x2aa60108142954f) (w 0x12cc25b81b30299 0xc6406284769557 0x188408c8196955b 0x2abe20b880a832f)) (q (w 0x2ac6092826b09d5 0x1e8621583b50f41 0x17c40d1824b0305 0x1ac41114ab38bea) (w 0x170c1da89dc8d63 0x2ad60c885ea93bb 0x70e0e1836d0a5d 0xdb613a8ab50441)))) (q (q (q (w 0x32a4d5c10b1355 0x21dc1e84ab5820a 0x21e6050887890ef 0xf6a3b4c5990ed1) (w 0x13fc2f947798ef2 0x170440d4ab78866 0x9642fc4ab98a36 0x150c15b840709aa)) (q (w 0x78c1c3811308f2 0x2af619883149577 0x180255fc34105d5 0x11e2560c5c90882) (w 0x9ec5504ac3883e 0x342550c23d0b62 0xc342394ac58206 0x201c3ad885a958f))) (q (q (w 0x1e7242dc9ff115a 0x173c2ba479d84b2 0x28d62208a3493ff 0x24741a6856b0f89) (w 0x2b2e0cd84fe9593 0xbaa566c111056d 0xe442ac40218042 0xfb44504acf89e6)) (q (w 0x183a450c3b10b56 0x186c5294ad18b8e 0x2ae630b8ab894a7 0x24ea460c61d1181) (w 0x16a44d142098412 0x1dee2d6877a9277 0x2a8a488c5b31221 0x10b434449a38996))))))) (q (q (q (q (q (q (w 0x1ab62d286ac8d13 0x1e92496c4211259 0x15dc46e47a58b4e 0x2a8e2cf880a91bb) (w 0x20223e3c5a30f8d 0x170c48048098abe 0x5162d681449203 0x261242dc61f10b5)) (q (w 0x16cc51949858c3e 0x210e2df88429467 0x1a9a558c18d1561 0x16b44d446a78b4a) (w 0x25462ce89509353 0x24c24c3c59f130d 0xc7c21b4931830e 0xd76223835c886f))) (q (q (w 0x19f23bcc5bd0ef1 0x187c2a4467d8b82 0xe7c18f839c8a93 0x12fc2c184c2873b) (w 0x12fe2dd87a8873f 0x1f1a261c5bd1581 0xcac4a847a98656 0x254621089868f8f)) (q (w 0xd72498c59d1261 0x170c4d3435d86ea 0x15262d68548930f 0x244a4d3c48b0fa1) (w 0x162c5254913813a 0x24de2fa83df126e 0x892525c59b0445 0x18643db4ac1825a)))) (q (q (q (w 0x13d4100855895a7 0x2b561a083de8403 0xf72010c33f0041 0x16fc17a83ab016e) (w 0xfbe1f7848095af 0x12ca33dc67b03cd 0x2b6e2458ad985ea 0xf7a4e7c1bb139d)) (q (w 0xefa56ec4f5050e 0x53256fc56f0aba 0x15743504ae1804e 0x2b8e17d87b88abb) (w 0x283650683d7016e 0x1aa633886a90895 0x157c16984d90931 0x61c099455f8ade))) (q (q (w 0xe0c084847895cb 0x16d43884ae7883e 0x2bae294861495d3 0xfaa3e1c7c30d8d) (w 0x11ca576c5c308ae 0x15021fcc3f907f6 0x2a62577c1ab0366 0x4340ec4af187da)) (q (w 0xec01f83e283b3 0xc401a83e295e7 0xcc426d864e95eb 0x180257bc49d0936) (w 0x193a57cc5cf088a 0x159257dc445088e 0xe3419245658416 0xcac23a43938726))))) (q (q (q (q (w 0x159c4094afd88ee 0x204e333814c8acf 0x2bfe03f87c10c7a 0x2c06098863d0cb5) (w 0x2c0e33786630299 0x1502582c4470c0d 0xcfc56a4b078702 0x2c26092822495ab)) (q (w 0x1d32585c78b13e9 0xe7a586c5b50b6e 0x445804b0f8ff2 0xb22588c2210446) (w 0x14f2589c1a30336 0x2c562868601069e 0x16d422382f107ad 0xa660be8298962f))) (q (q (w 0x2c6621f843b0d35 0x209e21280ab104d 0x1ee251ec5a71479 0x2c41e84b1b85a2) (w 0x29c3b44b1d8b66 0x2c8601a8308963f 0x2972591c4c70979 0x43c4fd4a5d860e)) (q (w 0x2c9605380cc93f7 0x193a593c3110971 0x46c2434b2989be 0x2cb604f821e9657) (w 0x2cbe0278103019d 0x21e07e808701b1 0x128a598c01f05d5 0x27d2554c4a51552)))) (q (q (q (w 0x108c34d49f58b82 0xad2599c6370822 0x41415a4b358216 0x2bc61d88af0966f) (w 0x10c42d583b1144d 0xb5413487a49673 0x8343dd4b3b814e 0x19643374b3d8416)) (q (w 0x172c20785e2967f 0x2d0e12c88369683 0x8ca5a2c28b1499 0x145a5a3c5770b0e) (w 0xfc1854b498fde 0x2d3605387a49697 0xada5a7c50b0c9d 0x105c3ff421d843a))) (q (q (w 0x2d462e485e48fff 0x199a5a9c44113ed 0x2d5e5558b558c7a 0x11ca5acc11d043d) (w 0x193a5adc3810882 0xc2a5aec4db09b2 0x41c56140398072 0x7600e814296bf)) (q (w 0x235a5b0c40b08e5 0x277c24c48d7882e 0x144430049df893a 0xb543d24b638886) (w 0xfb423f4b65814e 0x103c4cc4b6788b2 0x23b25b4c2d51333 0x74c0b54b6b841a)))))) (q (q (q (q (q (w 0x1a8c1c441218242 0x49c16f849c8d47 0x52c17e889a96db 0x234e02988d296df) (w 0x11e20f4c28d03d1 0x2dc61bc831b065e 0xde4169896508f1 0x2dce146898092cb)) (q (w 0x18f25bac50d0a81 0xc6a5bbc0d10092 0x6c40b44b7980a6 0x172c1fb85e296f7) (w 0x2dfe12c83de96fb 0x23525c0c1890c9d 0x27da46ac48b05aa 0x62c29e4b83820e))) (q (q (w 0x107c40c4b858a82 0x274605c89d0970f 0x11e25c4c2d30629 0x107423c4415882a) (w 0x231a5c6c37d1717 0x101c3eb4b8f880e 0x2e4e14582b09723 0x13742f1832b0a79)) (q (w 0xd3c1a98314972b 0x1f5a5ccc2cf172f 0x19ca5cdc107083e 0x1aca5cec28f051a) (w 0x209a5cfc21f023e 0x1d7441048278b36 0x2e862b484b48ebb 0xdfa5d1c10b08f1)))) (q (q (q (w 0x6d425a437f8836 0x15743e84ba58362 0xf0a2aec12505aa 0x64c2a147d185ae) (w 0x1dd616a8774974f 0x1f3a5d4c2591485 0x3323e7ca3d0ae6 0x15025d5c0430172)) (q (w 0x2e725d6c359069e 0x5aa5d7c2b704da 0x186446f4bb1802a 0x190417e83dc9767) (w 0x111431f4bb59426 0xb541e04bb7863a 0x1664207898c9773 0x2eee1fb8960931b))) (q (q (w 0x2ee2272c4e50bc9 0x6ac0a74bb98b32 0x59a5dec16702d6 0x16e457c4bbf805e) (w 0x2f062e685e495f3 0x284c32f834f0639 0x2b940b44bc387aa 0xc3c0664ae582ce)) (q (w 0x2f161d183c107ba 0xad20f1c1e30a85 0x1bd25d7c991175e 0x104450a4bc7814e) (w 0xcbc2dc83d705e2 0xe8c2cc83bf0782 0xb5c1e04bc98142 0x16645e48bcb814a))))) (q (q (q (q (w 0x2f0c5e24bc98746 0xefc1e0832f144a 0x2f242cc85b90746 0x83e31e820e9787) (w 0x2f2a5e1c0a11785 0x2f0e5e185990746 0x2f2650982f10639 0x2f2e133812b043d)) (q (w 0x1b8a5e4c4111791 0x9bc2724bc39786 0x14a4153881a89cb 0x18741f74bcd8b82) (w 0x2f3e12f8bc087df 0x2f4616b82f10f71 0x2f4e14186270599 0x2ec254fca9f0cdd))) (q (q (w 0x2a45994bb1801e 0x2c008816a8153 0x2f563308bbc9667 0x18141aa85cf0639) (w 0x9143024bd78c0e 0x123c5524bd98ba2 0x241a5edc4c70a36 0x2b1c1eb490783a6)) (q (w 0xe8c2dc8599077a 0x174c4f5870c958f 0x9645ac88b097bb 0x2f425acc4ed044e) (w 0x2efa5e8c2d105ee 0x940b34bbf8052 0x2efe5df83dd0056 0x2f7e31186250e2d)))) (q (q (q (w 0x239418e83310a85 0x2f8e19888f697c3 0x1d025f2c7bb0969 0x186438b4be78c4e) (w 0x2f9c3904be98c36 0x9cc10f4be797d2 0x146c591411f823e 0xc5a591c5c1091e)) (q (w 0x5aa5f4c2f7008e 0x16242514beb8322 0x1c1c311870c97db 0x2fc604c80a897df) (w 0x2fce2e0852915a5 0x50a5fac4c70945 0x77c2a1414389f6 0x2fd62478bf497ef))) (q (q (w 0x17aa5fcc56d0bc9 0xefa5fdc599084a 0x2fc41e040998132 0x1b4451f870c97e3) (w 0xb1c13d878497fb 0x2ffe15186210596 0x18a410288ad113d 0x300e140875a9803)) (q (w 0xd6a3b4c0a10ed1 0xd6e141861b130a 0x1e5c55085d7156d 0x1e1c0f581950f0a) (w 0x1e162d6828317a6 0x1ef43c3c2a7146d 0x2a863e08aaa930b 0x140a55bc56d0441))))))))) (q (q (q (q (q (q (q (q (w 0x132453b45038a36 0x96c133867294ef 0x2ade55b85e6980b 0xa9430881c301fd) (w 0x301e45981830b82 0x184251cc2a71471 0xa9c5754c09854e 0x28e46034aeb8b82)) (q (w 0x185c4c2876e9473 0x261620c87688edf 0x301e3b484250e1d 0x17c4386834f123d) (w 0x108c30c876f0d52 0x174c1fb84390e0e 0x1da42038c070b5a 0x4ec53b491f930a))) (q (q (w 0x2845e24a778b62 0x301e0318070978b 0x60a48fc91f0de9 0x1c1a605c1ef03f6) (w 0x4643804c0d930a 0x18442e081c2981f 0xa8c30c87931232 0x303c1f7870f0e02)) (q (w 0x16c0e686be87df 0x34c074818f0d62 0x5431b86470ca6 0x9a40828565043e) (w 0x2d405c80b707de 0xf04354835307ba 0x16641d183d30772 0xfdc20384390b72)))) (q (q (q (w 0x247c0558c0d08da 0x16e3b48423084a 0x1c42074c48b1555 0x8f4380405b80b6) (w 0x1064563418f8dea 0x198407441cd80b6 0x191e231899487df 0x1c0437a811917fd)) (q (w 0x2f0c0e6818f0e0e 0x206e294881a8ca7 0x1c2a159c8c50565 0x1ef40078bf3141a) (w 0x17d422f83c101a2 0x108c20880a1020a 0x1c3c2e985ad0c32 0xf5c01684070b32))) (q (q (w 0x221421283a30b72 0x73402d87690e0e 0x2fc20e6c6f50ca6 0x16641d182f117a2) (w 0x29c0e646538822 0xefc05b8652839b 0xf5c0168599039a 0x16c44283a30b72)) (q (w 0x73c15a405b8e22 0x284c1a6831c839b 0x29423b840915fa 0x126a060c4410182) (w 0x464383440989aa 0x1da631387848ca7 0x21e432987070e1e 0x1bd43808bc3130a))))) (q (q (q (q (w 0x19020c7cbc3031e 0xb5c58d4007800e 0x16e42cc8bc48f0b 0x23160c382b690f3) (w 0x2e405087850781 0x16641d18879016e 0x21e602d8447088a 0x1d7a48fc50f0c05)) (q (w 0x1fc05449858ad2 0x221401683c1077a 0x16641d18b1707ae 0x27fa054c05b0b72) (w 0x2f44509820f0d32 0x2a405b82d705aa 0xf5c016863f05ea 0x22142dc85990746))) (q (q (w 0x16e02d818f10f2 0x14dc15740a99476 0x17944168b9d0c06 0x120a0c7c5c904d6) (w 0x1c7a107c6230716 0xaba34cc6290c46 0x143c29f4995848e 0x13b42d48bec93ff)) (q (w 0x2f22506c9eb099a 0x16e41eb82d7065e 0x21e643c88850746 0x221633586830521) (w 0x16c58f88790151 0x2a60c6813080b7 0xb2243cc32b0629 0x3041eb4a3b936a)))) (q (q (q (w 0x3062de83a30eae 0x12f2129c13704a5 0x117410747578a3e 0x17c419d84829557) (w 0x174c30c845f107a 0x2c5e2928554958f 0x217a58dc62313d5 0x200c411485f8a0e)) (q (w 0x208e12389fe9007 0x12a4252801f157d 0x2afe26e8b28803f 0x185258fc59f0779) (w 0x26b44594b298a5a 0x149c2e08ad29167 0x2f0e09d8b46935b 0x27fa4cac28f1329))) (q (q (w 0x1140664bc5839e 0x14141cf4bc98172 0x2fb617a84be97a3 0x18524f8c2cf13e1) (w 0x1ee25f8c0ff0386 0x543d242f785ee 0x2ffe01384b68f4b 0x3036210840f0c9d)) (q (w 0x1eb24adc95b09cd 0xbf457147ad821a 0x2f461778bd095c7 0x2e7259fcb3f0261) (w 0xdc418a4c0f8c7a 0x304e1c883249823 0x1b242ea8c158716 0x3410f46c99636)))))) (q (q (q (q (q (w 0x1d562de8754982f 0xbf605c82fd1085 0x1d6a0dcc1b90f2d 0x30663078a5394a6) (w 0x174c306836b11bd 0xb1c0ca829a86d7 0xa5c3cb419597a6 0x23840f881fd0bae)) (q (w 0x43c02642978592 0x87c3ce86a697a7 0x2b662df8ad88f3b 0x12a260dc4f50eb5) (w 0x50e2d484a30286 0x146c55c8c1b0aa1 0x16a452f489d913a 0x27d629489f494bf))) (q (q (w 0x27d260dc5290979 0x27d645282850eb6 0x2e7a51dc29b1475 0x101c5ac4c1d8172) (w 0x30860d48b9e983f 0xc92611c93b1369 0x306a612c42b0866 0x306e2e081830ff2)) (q (w 0x60a613c4f30ab1 0xa940c14c2989ea 0x30b6292854e9857 0x1dca5e8c14717a1) (w 0x131c5034773854a 0x30be19688f6940f 0xa22618c043019d 0x30bc541424b8496)))) (q (q (q (w 0x30ce2ff8540985f 0x2d3a61ac1cf1809 0x11c0b44b4f8a12 0x2ce61f68b38808f) (w 0x2b3a4c1c6191305 0x16d43bb4acf8c46 0x1f262ca87c8986f 0x261a1adc23d06b5)) (q (w 0x1694560498788d2 0x2b6e2df8ada9583 0x2db22b2c5a70ac9 0x16844164b6d8b46) (w 0x2d8e2dd8b62905b 0x1da25b4c5a316d1 0x16844f14769847a 0x2a3e2d08a8e93c7))) (q (q (w 0x2aba44ec61f1139 0x16841b64aaf8b3e 0x1fa62d387e886db 0x179a600c23d1801) (w 0x168c16d4c398b2a 0x2ed62df8bb485b7 0x3002413c277104d 0x16840c74c018232)) (q (w 0x237c5f98ab2831f 0x30ee15289a897e7 0xf0a61ec35f0975 0x175c6144c3f81c6) (w 0x342614c5f507be 0x310e0868c41809e 0x2b2e2f98acb0599 0x1dba622c1930a7d))))) (q (q (q (q (w 0x30ec55c4c4788be 0x312630b85d3179a 0x1462487c90f0efd 0x48c11247ef8fde) (w 0x11ac1538b289897 0x76c0e786749653 0x1ff615587fc989b 0x123c503819d1551)) (q (w 0x302c27b8c1a833b 0x29041528aa508c6 0x174c30b8ab90a36 0x71c3f2855889ef) (w 0xc3c3e24aa9856e 0xe8c088879101a2 0x1ef448181828747 0x2c8458747918b5a))) (q (q (w 0x240e0c0851f1346 0x268e2c4857b0be9 0x8923cec1250f39 0x2dc0654b0f841a) (w 0x87c09686b0989f 0x11fa628c5a51796 0x10d4192438d871a 0x27d43b6447f885a)) (q (w 0x315628f855698a7 0x1e5e16481f10f2d 0x9a415b8163043d 0x174c3b1876682c7) (w 0xea43e247638b56 0x12c1b98311142a 0x308445247c58b72 0x27dc3774c2184b2)))) (q (q (q (w 0x1bd40b186e298af 0x41c47186e282c7 0x316e0e4899298b3 0x2e741588c350569) (w 0x3440b18700986b 0x3176082870082c7 0xb8c255416382c6 0x150a62fc5ab09f2)) (q (w 0xb32630c191030e 0x194c0dcc2c70372 0x16ac21886271842 0x8fc3838bab0b36) (w 0x58c37186f50e06 0x1de20b1cc5900b6 0x73c62842cd8a0a 0x31461bd853c8ef3))) (q (q (w 0x275a62cc44114c9 0x275e15b80d1038e 0x2d4a631c1db1739 0x4f44084c658222) (w 0x16245594c67891e 0xe7c2a589ce98d3 0x10e417781730906 0x3343b283dd0082)) (q (w 0xcc457d454b8ae6 0x159c48f849d0936 0x86e2b685710436 0x2f145828af911cd) (w 0x284c31b866f0a1e 0x2f2c12d821b1582 0xaba10dc0b9016e 0x166c05c821b0ef2))))))) (q (q (q (q (q (q (w 0x267418a421b8b72 0xf541fb843f1426 0x974136867284b7 0xac463182b68ecb) (w 0xb4c1bd83348ef3 0xea41ff433589b2 0x136462843ff888a 0x19ca473caf9063a)) (q (w 0x1ac24cec26104e6 0x143c4ce821f0256 0x2dc509863d11ce 0xb643ca49cf8172) (w 0x212096c12d1582 0xc7432083ab041a 0x38406d833507fe 0x143c473408581c6))) (q (q (w 0x83409586410d62 0x21406dc223043e 0x32c0668045010b 0xea42af869a81c3) (w 0x86a1d5c3db1172 0x2ad405b80b9181e 0x10c408b8ac70e22 0x1c3402d87030b56)) (q (w 0x1c245e5812d0996 0x166c62186d10992 0x32c12d89f687ff 0x1c1c08888c70702) (w 0x4b4265870d07fe 0x96e2cd84c90e12 0x1c2426580e10e19 0x10c462987110992)))) (q (q (q (w 0x1c0402d87030b56 0x314c388835d139e 0x16c38185ab0862 0x132438484cb0e1a) (w 0xb4c5eb40e18e02 0x3145ec88d10522 0x27dc55680db0a1e 0xe04220835d11ce)) (q (w 0x2dc31a86831426 0x2e42cd85b9025a 0x36e21a8646818b 0xa542e08c531232) (w 0x28ac06283ff8e22 0x96c38080e10e0e 0x13243868709025a 0x16c38185ab0996))) (q (q (w 0x2b3c19240c58b36 0x2ff4555820708a6 0x45c5ce821b0e1a 0x310c09686d10c7a) (w 0x2dc02d87030862 0x1c242cd8bcb0172 0x186422f8bf281c3 0x301210dc5d30b82)) (q (w 0x18f461a877902f2 0x2dc62e80d10096 0x10c410d87110172 0x1c0c3808ab50b56) (w 0x1b220bcc70d00b6 0x1c4407081790c46 0x16ac2188ab50436 0x1c04062805b0e06))))) (q (q (q (q (w 0x2bf43e240e18dea 0x344220817988ee 0xcbc18e425b8222 0xf5421f8a13062a) (w 0xe044fb804b07ee 0x157e3868111118e 0x272c52080db18d1 0x157c30b84f71572)) (q (w 0x96c38885d30b82 0x1c1c08880cb01a2 0x1c0c2d5870101c2 0x58c37a80c500b6) (w 0x1c44042870881c3 0x1c0c2d5843118a6 0x152a042c70d00b6 0x88c10f87f9023a))) (q (q (w 0x404313825904fa 0x123c12989350196 0x12c3688203010a 0x314022835d009e) (w 0x10c462987110c4e 0x33402d87030b56 0x16e42cd80cb0202 0xb342ab40858e1a)) (q (w 0x81451f83970872 0x40402780850da2 0x189c06280cb019a 0x16ac2188c530e22) (w 0x273a042c05b0e06 0x96e3868709025a 0x82c07f82911211 0x88c0d480630ada)))) (q (q (q (w 0xaa43cb8259114a 0x82c094866a859b 0x88c10f81a90c6a 0xb3412c88a50d06) (w 0x40c62041298f2e 0xa6c09486d1059b 0xd7412d848f04a6 0x189c06285b90b36)) (q (w 0x16ac2188c530e22 0x194c05a805b0e06 0x21405c80b708da 0xb345fe40858e1a) (w 0x2aac567832508a6 0x194c0428533040a 0x16c381846d0862 0x16ac1ff4085818a))) (q (q (w 0x2140838706818b 0x4a40bc80d08253 0x21438380c50882 0x16c37a870301c2) (w 0xdec5c4408582c6 0x3861ea84450d2e 0x87a094c20b0445 0x2c220b1c267118a)) (q (w 0x69403841798b4a 0x12f41b38324834b 0xf443fc82e30982 0x16042c585d70baa) (w 0x96e264848f0b56 0xc92133c117147d 0x27c04242cd85c6 0xc6416982f6810b)))))) (q (q (q (q (q (w 0x18d45ea42f78636 0x1306194831687ff 0x258227bc0b91861 0x1bd22a5c0b906e6) (w 0x26d444f455f810a 0x5aa335c28504fa 0xa344c8421d843a 0x1b26218821a8d07)) (q (w 0x29044e580db1565 0x17042e986171572 0x1e56126828881b7 0xbb400d801900e5) (w 0x11dc47e8958918b 0x77c54348e795fa 0x308431381b89213 0x228a49ac6e30e02))) (q (q (w 0x2566092883b9076 0x1e74357808f1185 0x19d44c548c38b56 0x175c27a8a3a9317) (w 0x2a624e5c5f507be 0x135442942ed85da 0x273e2d48a0690a7 0x118c3b6878b0c21)) (q (w 0x271c2d5832508fe 0xc92231c2a314a2 0x35c144478b885a 0x10b420287630bea) (w 0x294430783250b0a 0x174c4e386470b56 0x28061b88a008b0b 0x672503c4630e01)))) (q (q (q (w 0x30720cec4ed098e 0xe3c2aa4a2b813e 0x28ac0654a3b8dc2 0x1b82515c59b013e) (w 0x27c5e98295133e 0x6a40838a2a947f 0x21da543c259114a 0x1c3243bc3a10ade)) (q (w 0x27342554a9988c6 0xc941528a50939b 0xfc41e642a59352 0xa143ad8b0a955b) (w 0x2bee13487009583 0x2aca582c4f90649 0x3ea584c5d3054e 0x162443e406980d2))) (q (q (w 0x14c04f80d081f7 0x2e2602786d09617 0x27ac50685d50599 0x2c2e0838b0a941b) (w 0x6a404f8bab173d 0x1ab25cfc259114a 0x162c26a83d1059e 0x2f265e486b0978b)) (q (w 0x162c2b8840913d1 0x10c42d588c31146 0x2f142fa4409824a 0x23c20482591436) (w 0x102621885ab0f3a 0x6e25e2c58b0795 0x10c42d5866b0232 0x2f2e20487088cd7))))) (q (q (q (q (w 0x16ac1e8808f16b1 0x12ac00e83d097ab 0x22944da8b16803b 0x11445204b1784fa) (w 0x2fce16787ec97af 0x1e1a5fec2f517aa 0x464555446b88d6 0x13cc3c785d5064a)) (q (w 0x2aae21882831436 0x303e3888431188d 0x127609382d90939 0x2b6a60ec8a51851) (w 0x2a140c14c218a0a 0x16242eb82531816 0x291a542c4cd09da 0x4b45e44c298542))) (q (q (w 0x964095c21f0256 0x6a404f86531396 0x1c242d58431183a 0x60a5e4c6f90dea) (w 0x114453c824d0f0e 0x1d8c2d587810766 0x9364e383250862 0x13d422987950809)) (q (w 0x17541d989e90bea 0x1d323cac4310b56 0x1554265850515b6 0x27a42eb8c0b159e) (w 0x1e5419284f30722 0x10c42d5824d0e92 0x1e565848610849b 0x1d8c22d824b0c21)))) (q (q (q (w 0x10c42d587810a42 0x1b8404f8c428497 0x1bfc22e820f022e 0x83e21887010496) (w 0x284c5da83fb1171 0x1aec36286bd0ce2 0x199416c82d30a2e 0x122c17a849915ae)) (q (w 0x311c3a4874d0b2e 0x15542ab84d50996 0x1e440d481ef0a4a 0xe2c1a585b90a66) (w 0x83e218820f15ba 0x10c42d58a2705d9 0xbb65428a0c8497 0xfee410856f15b1))) (q (q (w 0x2f0a45cc505149d 0x1c22506c283047a 0x27c10f86e3024a 0x10c42d5878104b2) (w 0x289e21887710dea 0x2a1637789590e89 0x27c3298bab1269 0x10c42cd82a90dc6)) (q (w 0x10c43b886f50b56 0x24d62188771047e 0x1d143cec09f0f39 0x2f0e218879c959f) (w 0x3fa60ec52d1851 0xc142624087810e 0x1c22182c52b02ae 0x22940d4809f0256)))))))) (q (q (q (q (q (q (q (w 0x1dc437c878104b2 0x1dc437a85ab0862 0x15c456c412b8862 0x1c2c3088a4b0a0a) (w 0x1bd4629875b013e 0x11443b887630b56 0x1e0412c812b160a 0x114621885ab1536)) (q (w 0x1e3c09d858d0465 0x2292262c283047a 0x10c42d58781183a 0xb2429884bc8a57) (w 0x92e2c5824a8a63 0x1e423c7c45b1359 0x7cc45249ad95ba 0x29442358c2a960b))) (q (q (w 0x5244a7851688d7 0x21cc56d88210d76 0x15cc04080130c6a 0x1dfc12c88a3043e) (w 0x2dbc4d3894d09aa 0x122c2dc85fd024a 0x16ac38485330dc6 0x26445df863c929f)) (q (w 0x15cc105820d0026 0x49445186af043e 0xabc37186af8b72 0x1c2c55c828b15f6) (w 0x1c24503894f08c6 0x18443c38c3a855f 0x1e1c21682a4929f 0x1bec152c6470ede)))) (q (q (q (w 0x36e06d89c70ba6 0x30842e98647129d 0xabc4e386f5129f 0x1c2415785ab01b6) (w 0x1c845438a3e81b7 0x269e2af86ec855f 0x152a51fc3830da5 0x11dc57e88fd013a)) (q (w 0x14c08380d1019e 0x36c38884410dc6 0xde45c540db8e0e 0x23f434b8bae8a97) (w 0x33c04e8a1295f7 0x2e2e18e805311c6 0x1d9415b4baf8876 0x1b9423186f29843))) (q (q (w 0x96426a883a9853 0x4942d585f50ece 0x191c3b7483b8ba6 0x174c152476f938e) (w 0x57c42b42a5938e 0x30ae2cb894702bf 0x2dda564c5b91591 0x30825bbc913189e)) (q (w 0x13dc5bb4c219322 0x22d25bbc63f1842 0xac414685ff02be 0x57e2458597056e) (w 0x25341ea81611135 0x244c26a80cb01a2 0x57c12c876507be 0x2ddc222844716de))))) (q (q (q (q (w 0xb345008b1682bf 0x67400e86ed059e 0x162c2ea82850506 0x16ac4f582270b12) (w 0x30a42208a6509da 0xaba0b0c0db0dca 0x118c37f42af940e 0x1c42157c2af0dee)) (q (w 0x21a152c2af054a 0xd941b084770202 0xb343808b1706e2 0x175c2c584ed17aa) (w 0x181414582270baa 0x11042dc89eb0b8e 0x22dc6084087854a 0x744da82cf0aaa))) (q (q (w 0x16ac1418285033a 0x162c2c4822709da 0x28fa00ec9eb0bae 0x11dc1b8855503ea) (w 0x7437b89ad020e 0x171c3008505010e 0x110427685b913d6 0x68400b401d854a)) (q (w 0x299400e408780ee 0x36c0b082a50882 0x58617a87ec803b 0x71c2aa41a18e9a) (w 0x44423b82b706e2 0x11040fac6010a0a 0x2f5416786e30342 0x16e42d58219033a)))) (q (q (q (w 0x171c2c584ed152a 0x676113825913d6 0x16ac458822f07a1 0x71c0ee8a3a8343) (w 0x6841668525056e 0x1b9c37f89ad0216 0x13b424985330bbe 0x27ac2ea858b152a)) (q (w 0x7d20eec22704b2 0x27ac2e384ed0b72 0x774220822704b2 0x29420cec05b033a) (w 0x1bcc23f810b1726 0xadc0e48a2a83bb 0x774085825903eb 0x7d20eec19d04b2))) (q (q (w 0x1dfc379810b04d2 0x28d427685ab03ba 0x29ea0eec19d080e 0xadc15881c70516) (w 0x13b437f83250a42 0x14943de41f584b2 0x71c3f28554845f 0xc9411782a5856e)) (q (w 0x10b420384ed03ea 0x6740ee8259086a 0x10ec1bc864e83eb 0x9b412e847508f2) (w 0x60c0d48525054a 0x1bfc4e6834b027e 0x1dfc2c4858d064a 0x42c0fa887d1276)))))) (q (q (q (q (q (w 0x10b420384ed0b56 0x28d40ee819d086a 0x36c00e819d080e 0x20ec384401d8e0e) (w 0x6761c0853c81b7 0x9644ac80db0e91 0x1be437186f509aa 0x77647089c881b7)) (q (w 0x9f445281090d9a 0x1b3a0fac1010dca 0x9f4452810903ba 0x45403b41dd8dee) (w 0x2a12117c8e100c6 0xa96220825913ee 0x9f4452822f0d9d 0xa9437e86f70fc6))) (q (q (w 0xd2419d84d50df2 0x36c22081a309fe 0x8be5cf871881b7 0x7d40ee825912b2) (w 0xcec1a480db0202 0x1be426a81a309fe 0x1bcc46186fe81b7 0x55c18441dd8e92)) (q (w 0x55e26984bd0976 0x1b9442688a50dda 0x1d120fac3d30dde 0x96415288c30a6a) (w 0x1bf2152c44108ee 0x230c11742af93ee 0x55c452422f84b2 0x7d411786f71176)))) (q (q (q (w 0x77422086010a0a 0x16042c4858b0b8e 0x1be406d87670be2 0x9642dc85ab07a6) (w 0x14fc615871a81b7 0x30220abc5050a52 0x13540ab8b830872 0x1e4438e87210ece)) (q (w 0x141c61541578e32 0x41c5a941f5912e 0x55c1b2c71d06c3 0x36c14182870dca) (w 0x134c25d40db803a 0x2384033801706be 0x1bbc42689a682af 0x157c45d45358882))) (q (q (w 0x180429a86f9054a 0x162c0ee84410b72 0x20f42e385d304b2 0x1b3a152c5ab063e) (w 0xa14452810902ae 0x40411786f71176 0x18042828535054a 0x16e437c81dd0882)) (q (w 0x162c2c4858104b2 0x20f42e985d70b8e 0x1c820abc5ab063e 0x55c141871d06c2) (w 0x36c18f883d0ba6 0x293a06dc01d0b56 0x5a0abc2a10a5a 0xdc436688e100ce))))) (q (q (q (q (w 0x11d423981010212 0xa1445281570dd2 0xf4c372847f04fa 0x184200bc435080e) (w 0x22943ad80678a5a 0x6a457b4157850a 0x228c45285710416 0x1d2437f8751024a)) (q (w 0x1be412c832502ae 0x110421f843b0e02 0x2a1c37f41dd8872 0x7760ee8818845f) (w 0xa8629686471811 0x1ef41508b5b0e41 0x774141871d064a 0x101c2168435002e))) (q (q (w 0x246a00bc01d01b6 0xaec03c40db8202 0x16ac3b6871083bb 0xa961518b128543) (w 0x4042d5877f09fe 0xaec1c087508577 0x190215dc47508e6 0x15bc18e8bbf012e)) (q (w 0x1ab424d89410652 0x10fc2dc81250d4e 0x8fc16240978876 0x1dfc27f819b0546) (w 0xa5c02081dc8a5b 0x21bc032811502d6 0xe1c04b86e10a76 0x1d4419286ff024a)))) (q (q (q (w 0x1be41b8852d0e92 0x174c11f8aca812f 0xa5414b41dd8202 0x77408486e1052f) (w 0xaec04b84790202 0x10d421684070b56 0x8e204bc6e30542 0x67c48c858712f6)) (q (w 0x10d42d5877f09fe 0xa92084c4390546 0x1dfc27f81090202 0x25c53284350b56) (w 0xa5a04bc6e30542 0x1d444fd86e1022a 0xa8420385ab012e 0x2f4c36840978e02))) (q (q (w 0x77647882c88213 0x175c084806d022a 0x16ac556406d8bea 0x424047806c8213) (w 0x162c2e386050516 0x16e42d583d30bea 0x5c04b84410dc6 0x5c04b8c59003a)) (q (w 0x5c04b8365003a 0x1abc37e4017803a 0x1b8c036c1df0e8a 0x49c4b04097856e) (w 0x2dbc4a380d106a2 0x1d43a580411856 0x13541a48063179a 0x174c3b3840d107a))))))) (q (q (q (q (q (q (w 0x1d143a887bd0b2e 0xdc437181df1132 0x16ac23a847715fa 0x96404b82b7038e) (w 0x1d2a084c01d002e 0x2f3426a85051856 0x1d443de87670c22 0x10e437181df0e8a)) (q (w 0xac414580970212 0x96400e8017056e 0x1ef204bc0170216 0x1b43a8832500ce) (w 0xa2c21c86e303be 0x96415b82b108ea 0x101c21684350216 0x19e00e8017012e))) (q (q (w 0x1de429c8af90d2d 0x2bec377406d856e 0x11dc57e8ac900da 0x19c08584410c7e) (w 0x19e00e801704b2 0x6d420686970ec9 0xddc1ef84d50a7e 0x11d423b8afd080e)) (q (w 0x1b60ef82b5056e 0xdf40da86971841 0xf7c26a8bf70a7e 0x284c55a409783be) (w 0x17cc2c68239011e 0x14fc08e812709aa 0x193c0d881b502ca 0x1bd40ef85ab11ca)))) (q (q (q (w 0x10fc21d837d1212 0x193c0da853e8213 0x9b4084812791ee 0x10fc12281df0bbe) (w 0x101c23c837d0876 0x1b421f843b012e 0x77c15b82b5048a 0x19c08586e30e1a)) (q (w 0x1c3200bc01d002e 0x90c3274067803a 0x454043406d8512 0x75c485806c812f) (w 0x150c20e8505035e 0x25a036c4790a7a 0x18440e1809791c2 0xa5406286d104fa))) (q (q (w 0x1b41b883870e02 0x1b621c843b087e 0x1b4084c2830e01 0x1d8c3b384d509f2) (w 0x1c84141822e80db 0x1b8c03389f700da 0xc92036c01d002e 0x11d421c870102ae)) (q (w 0x9f4032809682af 0x55c39083250dc2 0x10d423c8371070e 0x19c0368407085a) (w 0x283c1644065820e 0x1b3430881150a0a 0x11e423a83870872 0x71c45c853e80db))))) (q (q (q (q (w 0x101c23f806d01b6 0x294c3bf876d09aa 0x16ac37786e50de6 0x7454c871c80db) (w 0x174c5c885f4812f 0x41c03280970b56 0x224c4fc86e0812f 0x4543cb40db8ea2)) (q (w 0x135427d829b01b6 0x1d442d58b9107be 0x25c083872100da 0x19600b801d00ca) (w 0x28aa036c3610ddd 0xabc12c88a50352 0x41c141806d0882 0x741b2801d00ca))) (q (q (w 0x15ac3aa406d80ca 0x110462b4097909a 0xfc448a88e281b7 0x11d420385f50b16) (w 0x36c22085ab07a6 0x19600e806500da 0x17d2036c4d50945 0x19206dc5ab178a)) (q (w 0x23bc3714065820e 0x42c033825900ca 0x2e3c2fa415780ca 0x5962d586f30ba6) (w 0x49a0ebc5ab126d 0x11e421f843b06fa 0x1a12093c40708ea 0x6d414c417d82fa)))) (q (q (q (w 0x49c1ef84d50a7e 0x91424985df04da 0x42c0ef82b511de 0x55c032801702ca) (w 0x1940338c6500ce 0x1960ef8836802f 0x285200bc0170e0d 0x2b242dc87c511d6)) (q (w 0x19e47e8afd08ee 0x2604e800901a1 0x2584014887707b9 0x4bc55a80cf011e) (w 0x196412480091426 0x107458c831d0c9e 0x49e21d843f0216 0x19a075c24901d5))) (q (q (w 0x55e40e8441020e 0x11ca024c0491425 0x25820b2c37d083a 0x284c06580cf0086) (w 0xddc47284e9045f 0x41c23a8477081a 0x55e2ef815702ca 0x20740838b8d1715)) (q (w 0x110421f843b0bbe 0x11b400b86e302ae 0x55e117831c802f 0x11dc20684e906e6) (w 0x5960858afd08ea 0x10ec274854b02ad 0x42c3718165087e 0x6d428a4017802e)))))) (q (q (q (q (q (w 0x123c26841578c02 0x135408e84ab094e 0x223c2a1816b059e 0x1a2a0b2c1e100a2) (w 0x2a841ec422f8c62 0x90e41082f50ade 0x1d9432780eb1485 0x191434b81cf03b6)) (q (w 0x118a075cb8d0cda 0x141c57c42498c4a 0x198c5b1869a8513 0x2084121856b0752) (w 0x185c58485848487 0x6cc4ed42978b56 0xa8656d88730ce2 0x21f420382591551))) (q (q (w 0x174c54a8617054b 0x3c17042af89da 0x281a15dc319062a 0x133415743498c2e) (w 0xaec3468b18855f 0xa5a1b0c315065e 0xc441ec42498492 0x18dc2a58b1908ee)) (q (w 0xad214bc00b0122 0xd960a681cf0362 0x101c4fb82490e19 0x90c388424988ea) (w 0x16e400b815d0487 0xe1e051896086ef 0x9261248afd06ed 0x926124855f0e15)))) (q (q (q (w 0x2a821bbc14d10ad 0xf54509800d0d42 0x198c04f80cb01a2 0x10ec21f8b19063a) (w 0x2e341eec5b90b36 0x5741a4870d07e3 0x110437a8711002e 0x10741ee43498492)) (q (w 0xf76124801702ba 0x2e4037800d0cf5 0x3440b181ad041a 0x290c10f8a4b0196) (w 0x11e435f8269013e 0xd2400b815d07ba 0x5c0ae824907e2 0x1be2af870b0dea))) (q (q (w 0x926380835b0e19 0x1c3403786170edd 0xd264fb8475080e 0x16e41a48afd0485) (w 0x2372121c01702ba 0x8f414a88df141a 0x14cc380861b0506 0x92621c87110492)) (q (w 0x271c157894f0e11 0x1bc22082490c2e 0x101c09342af802e 0xadc0d480eb03b6) (w 0x16ac12c87bd1486 0x86400b815d0b72 0x165c21d843f00de 0x474167859081d7))))) (q (q (q (q (w 0x17e426a894d0932 0x49e24585970b56 0x24414b8ae317fd 0x49c203847906fa) (w 0x32c067808f0016 0x3ac245843b0b72 0x110412485ab1576 0x3ae121801700de)) (q (w 0x19c416e84d912ad 0x2dc55086610c6a 0x122c07583d50172 0x10fc0ae85b90b2e) (w 0x3ae00b82430876 0xe0417a8361118d 0x16c157870d01d6 0x1bc12184410492))) (q (q (w 0x110438885d3002e 0x19c38840178486 0x2e343d840678692 0x17e426a853d0a32) (w 0x231c3c48407039e 0x10ec21f85ab0702 0x2bac3de8c490e1a 0x1bc38885d30872)) (q (w 0x5c38580c50e02 0x5e08380670882 0x174c27682a51529 0xcec19b84a280cf) (w 0x8441e2859280df 0x174c2e08c1b04fe 0x26b40f78c54818b 0x49e05a8a3081d7)))) (q (q (q (w 0x87c10680b91601 0x27c11180cb02c6 0x342121c59b04d2 0x27c1218249982e) (w 0x19ac00e424384d2 0xa5e11f801717be 0x1b9438c84090ded 0x2f7c00e86f9052e)) (q (w 0x2aac3804297802e 0x2f7c00e8297054b 0x2f2c371401d802e 0x1be438386230dea) (w 0x5c3834297802e 0x4140af8708855f 0x10c460786e30e16 0x6a414b82af0c46))) (q (q (w 0xabc2188623135a 0xa9200ec01d052e 0x2ff437a415f8c46 0x162c31186e30e16) (w 0x742d584ed13d2 0x1c2a14bc2af0862 0x68416786e302c2 0x286c4f4858b052e)) (q (w 0x13b415784310c46 0x238a00ec5ab003a 0x244c34141a1820a 0x41406882b1056e) (w 0x244c627863c852f 0xac415b828d1322 0x19045db42a5820a 0x48416c89d90f76)))))))))) (q (q (q (q (q (w 0x16e42458b6f10e6 0x2e411742dd8652 0x41427480cf05c2 0x58432f832905ba) (w 0x8be17a805315ae 0x1bca16ec1190dc9 0x1bbc3758a2717da 0x2fb441d87208677)) (q (w 0xd2638e87190dee 0x1d221adcacf0df9 0x120a1b0c6ff1786 0x25c5f6843911e6) (w 0xdc41ad838506c2 0xbd41a48a270cbe 0x1d0a1a4c6f90862 0x741a486fb0f3a))) (q (q (w 0xd2637182af0862 0x50a1adc0171269 0x12240a5831d000e 0xca41ae8ad90972) (w 0x58456b865f059e 0x141c57c85b905ea 0xd6c388870d000f 0x13441a4870b0e02)) (q (w 0x50e37182af003a 0x1c745f680070e31 0x50c3138be70e36 0x7426880170dc6) (w 0x7d43844007855e 0x1dc419d87110e1a 0x10c41418a1b09aa 0x3f20a1c01d055e)))) (q (q (q (w 0x180c21c82dd0516 0x1e44283809700d6 0x10c43798325137e 0x12a411681b880d7) (w 0x58447182cf0202 0x1ac04782831346 0x13ec38680af01b2 0x16ac0a181d709f2)) (q (w 0x171c3b884d10b72 0xa0c50d85d50bae 0xabc00384310ef6 0x120a003c70b003a) (w 0x1c380406b822e 0x25e3138700800f 0x145a003c2af000e 0x97436182b703be))) (q (q (w 0x27640a487bb0c7a 0x2b6c439812105b2 0x1c24082848b16de 0x14c56b81610cbe) (w 0x16e402d82f5045e 0x1a4206cc0070dc6 0x33c17080fd9426 0xca40a1c10509d2)) (q (w 0x1b8c02981610cbe 0x364249805b05ea 0x2d0c3c040d9800e 0x77c21885ab0e9a) (w 0x2ddc07087648373 0x41415b8c5b019e 0x6e402981df06ba 0x1bb4003874b0e86))))) (q (q (w 0x38600e82af01b2 0xadc1b8810114dd 0x1e0426a825917ee 0x10c42d58a9b0c32) (w 0x27c45bc41b983be 0x244c3b2422d97ee 0x238c15b8c5b17d2 0x8b41bd81050286)) (q (w 0x1d34029816b023a 0x77c07084930372 0x1c06c86ed0e96 0x7402d84d1055e) (w 0xf 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227353051177),(3,1139537163857494103),(4,32987496529925),(11,139102515896407),(15,73753035317191154599231637),(16,121510263562405),(28,126457663250575),(30,9076798002144061571207),(35,26391030841351),(36,1842020079101992969),(38,22542136016913),(45,712789),(50,62126769537065),(51,5192928284428313638700532328046624),(52,7010550965915685666951),(53,9445746397716005126289),(54,9003056068993060733037),(55,9003056068993060839629),(66,1139537711398051893),(67,62871669742819887916654734),(69,12081062043),(70,968371786755506323),(75,141304224555072),(76,522468140014780435),(84,10773348932546904498180),(96,4685909895568966721557),(98,23295503721384351144913669173697259072949094547625),(109,77380587498748243787415740),(116,88860401637202931449397254),(117,5192923329041046992433678455840937),(118,4612208486566060204064),(122,7674638251220450508936),(125,9445872508951536099516),(126,178676478173188),(132,139100905971776),(143,29140078370836),(144,454899299512557576),(147,10134233141),(148,522450546083667988),(149,77078356079878331315003479),(150,522473085669113861),(162,633901773084911518939671339176),(171,7423676388583081296061343298338879),(175,9335137992516583202880),(176,56630687858729),(177,292763115857379348),(178,604187283169807904525403889681),(188,454892702778335252),(189,174830805057599),(190,175375997321260),(199,122106193817087101062619189),(202,633901772974109457307475026080),(203,1148541614467588280),(206,62129789829217),(208,4362412052),(210,71635348845291430560776328),(225,131957436235919),(230,508942496181903392),(235,633901773121805020831254225044),(236,35738154803217),(238,77378373754336014845083664),(241,508966136890007569),(244,69823350923296),(250,4685981960860659916841),(256,77380587593332631719485585),(260,1148550409084174481),(263,348491185451032967698879485134032245604439),(269,9408979022453518639324),(270,19647000139804861551255560),(271,32988905898004),(275,9445872508951536042172),(280,846777897163456660),(285,572025880072405054),(289,3689740663647176556576),(291,572024230804594735),(292,270245116848013317),(293,76473819383094722090934476),(294,2854839791214862071389220705324510058772414551),(297,9335097462319832473769),(298,9076897086833086128283),(301,5132071145447509560596275303620756),(307,9335137992517187502225),(324,572019281995980887),(330,12953575550),(331,4685765761686105554950),(332,567488191557648428),(333,12953575596),(336,311994743623349231121865490508),(338,38386604799000265638330372),(343,139103255044183),(345,292184982837739892531437887520),(349,11953940565911384195142),(351,636364051456599911014700556424),(358,1031444175731146949),(365,30528771529027799841030148),(374,633901773933556344464890044585),(379,250091091976681944363867111428),(382,60480052453383),(386,9076838540037728886919),(398,224306412503116),(410,508962289404715020),(414,594278926303732231058777817224),(427,38387453479846891496267846),(430,69826572378191),(434,88860216998591871328714758),(437,9445881522749001294014),(438,563000534513369133),(443,88860106489297750485958662),(447,563003284902903825),(451,3320765255823652986886),(454,68010268698602297288294545),(457,123709689569425),(462,131956429430928),(463,1071984270166769830),(465,4685909891720541642772),(469,292188005152419547238671499268),(471,14351972260597132320786),(475,8523395679932774531204),(481,50583239688212),(487,9002984002601856114836),(492,51682885550102),(495,1153060608667254972),(497,999917878962077846),(499,8523368657784919343254),(500,3285287),(503,118479084217761346229698566),(508,53332421533776),(509,60480052510807),(511,30829121195326570865147908),(513,139105066508434),(522,436895898468458528),(539,138553499295951),(550,12913288357382778961998),(552,633902378470181061683244965975),(565,1153061708514320556),(575,139103053717710),(582,213861857525859),(590,522473088689184773),(595,1062977070777794724),(598,1071984270166614182),(607,572019281996062790),(608,44535388880904),(609,572025879535558743),(610,633901773675247879287813349545),(625,68726255534157),(626,4612235521360380043309),(628,2751725573),(635,47831507533831),(638,73753035317191154129543332),(641,5192928284126082183797983338430668),(661,77380661434348274131263681),(664,23386858726812390676565952541076002707951215493280),(676,77078356160951919358443701),(677,6510190624),(686,454910295165706260),(687,139103724535895),(688,3318039),(690,46733271195701),(691,69825297104947),(703,1153060608666992819),(750,74357940935341591244529842),(763,9408812373322977894598),(765,56631157776406),(771,69826371108926),(772,9408947495606255362220),(776,1153061708313116862),(777,1135032458745126981),(792,213856219611140),(793,7121298997547969544253),(794,216055242866692),(795,218254266122244),(796,4612100396326712680468),(797,213858904293420),(798,222652312633348),(800,224851335888900),(801,522476937181552708),(804,9408979020803647135934),(805,3252503),(806,475425801277585953919812837384),(807,3320765255823988736044),(808,167681563672652),(809,12953329760),(810,3350811),(812,3252517),(814,3350821),(815,5369282601),(817,3252519),(818,531485236082286662),(820,3350823),(822,213861052039244),(823,217707194990636),(824,216060075294796),(825,222105241501740),(826,224854020571180),(830,631425591586592153365460287678),(831,220458121805900),(832,3187007),(836,9445872508950864920789),(838,3252549),(839,3318085),(841,3187015),(843,222657145061452),(844,1157557610485874752),(845,217709342736460),(846,3285359),(847,3318111),(849,33853465129440271045066768),(852,4649011904371877331020),(856,287220224957064504800886964228),(857,287220224957064504802296365062),(864,4612194980714644938793),(867,563017031214735420),(868,9408979022453518639317),(869,77380144857964065217847501),(888,192970331111500),(939,74357830281905344559308966),(940,4612208495363965493316),(942,572013783833829438),(943,572024230469492798),(944,1153061708313116883),(946,222105711386670),(948,9335065917328211648672),(949,69827377725500),(952,1148557007965921461),(953,17114325164),(954,522473087817113636),(955,572025880072536158),(956,14905541230836763295776),(957,9335178524913699397813),(958,572025880072536126),(960,9408979022453115945148),(961,69827377872958),(962,3320796782121629925382),(963,1153061708514443439),(965,1139532216055480524),(966,9002970478057333629075),(967,1148557008704381135),(968,9445872497403442348204),(969,1148541612990840974),(970,77380661434358721169572060),(971,5192923329947298464133601450786961),(972,9445872508950931939516),(973,522474188402360356),(975,572022030372397118),(976,1139534415481462938),(977,77380587521269540660576461),(978,3136216737647807332357),(979,572019281996005438),(980,55531042119757),(981,563012082607030332),(982,62126769537041),(983,522463190534496276),(985,33854018585810625662386222),(986,13221101638),(987,9445881522749001547998),(988,3320765255821304053764),(989,31131979875570177766735876),(990,139100905971886),(991,572022030170726447),(992,531481387455406087),(993,37783212016548400624795684),(995,68726255394893),(996,69827377856604),(997,522471988305362964),(998,76473634987712128990462130),(999,53332018733109),(1000,50583239294981),(1001,1026926273861558336),(1002,131956697178221),(1003,62128917282848),(1004,9445818464106941382829),(1005,140204578291884),(1006,562985691106377760),(1007,4612235521361185349677),(1008,10133700616),(1011,1067421839351775324),(1012,414377898519330836),(1013,9445602263833211363488),(1014,4698177577),(1015,38085258954455229361668140),(1016,8892402627796626964589),(1017,15301517381),(1018,4612235521359776161861),(1019,81919790981188),(1020,1040433780048076967),(1021,62128917102633),(1022,37178748890543561690587156),(1023,563003285440045109),(1024,62128917102660),(1025,37783212016548400625057860),(1026,10804690952),(1027,106115557138606),(1028,68725651431484),(1029,4612208486567402569788),(1030,4280027468455894876180),(1031,9002839869819446468756),(1032,8560320698775009263749),(1033,1819479540909793286),(1034,4280081520999218651204),(1035,53332622876704),(1037,77380661434359820211175599),(1038,1157494381789184064),(1039,2147647493),(1040,56631157776466),(1041,4686022498755535536175),(1042,55528894308390),(1043,8389304373),(1044,1148553160883421371),(1045,9076811516241478590614),(1046,563017031214342189),(1047,4649007398023202455628),(1048,79172421034033),(1049,9445746397715198877729),(1050,9002984003701568995476),(1052,8389140528),(1055,9445818464106941358256),(1056,3221561382),(1057,495452589698629654),(1058,77378373754333815486283921),(1059,77380661164111953577377937),(1060,7583875089),(1061,1022420481855627428),(1062,572024230469492830),(1063,68725181661204),(1064,74357239914028594649227462),(1065,9003042556540749717573),(1066,8412580035474758303764),(1067,60480052568102),(1068,38387490413869084560539692),(1069,9408924951217289207968),(1070,1076425189040373798),(1071,4686027002355162865734),(1072,9445818439364976771232),(1073,9445746394417134698656),(1074,77380144799408473029337248),(1075,15302557813),(1076,62126970511368),(1077,62126970707985),(1078,1153027619828441233),(1079,1153027620096901265),(1080,8781505959783715618961),(1081,56631627538470),(1082,69827377741886),(1083,604181237950323950678954369060),(1084,51132458647620),(1085,16913170549),(1086,9445872513900143747260),(1087,56630687973398),(1088,9076843046387410083975),(1089,13355319304),(1090,288265014660677676),(1091,572025879736934494),(1092,609139043659283615057878253734),(1093,1022418282630906004),(1094,8892371100950437871782),(1096,62129655119889),(1098,531485236082171942),(1099,572019282331623472),(1101,56631627399206),(1102,9408979020804318355649),(1103,9445746381770670342316),(1104,1139534415213011092),(1106,139101174472878),(1107,9076870068535266418886),(1108,16911966269),(1109,77380661402831873436532908),(1110,77380144655275690485457056),(1111,9261364533069014925476),(1113,9445881518900375175340),(1118,16913301621),(1119,77380144799411771899838671),(1120,9408924968811891458255),(1122,68916446482411162749247630),(1123,62128917282881),(1124,6493974569610130817105),(1125,103908211294240),(1126,3136320334185749331972),(1127,6778749013),(1128,62128917086216),(1129,5704589344),(1130,563012082741321813),(1131,6789217039383924580437),(1132,1080994217999442085),(1133,9408979022453853921468),(1136,106115355779217),(1137,2751725588),(1139,1783495277937410080),(1140,508967237811044429),(1142,387322213545590788),(1143,508942496047636512),(1144,106115355779088),(1146,563013731270271035),(1147,37480722248671019093557292),(1148,522468140417458196),(1149,522470889196527684),(1150,69825498669088),(1151,1153061709319692478),(1152,633902378470248625024578281678),(1153,4888635188481643205669913334481065),(1154,140204712845505),(1155,35737148137504),(1158,3221561380),(1159,77380661434362020106969276),(1160,8117540287063797440645),(1161,27179261958),(1163,55531042111529),(1164,9408979023552426025150),(1166,4686022498754461556768),(1167,4686022498755535159343),(1168,2751725590),(1169,563003285440167968),(1170,572025879736918076),(1171,68727262117947),(1172,9408965508355497582782),(1173,5192893616968061177324143782051902),(1174,68726255427661),(1175,7084396500551491420308),(1176,68726255132717),(1177,37480832969667857997201452),(1180,4649007399672469897292),(1181,9445872508951535780027),(1182,167679415926828),(1183,33852284393686771224117264),(1185,13429788193594314162225),(1186,9408979023553701462238),(1187,522476937315917860),(1188,572025876515348512),(1189,1139542110049312935),(1192,68725181653069),(1193,1135029716073300092),(1194,77380661380308928101482672),(1195,522476937315917892),(1197,33853944789819433645621292),(1198,37480832969669508069965868),(1199,563009333827764284),(1201,77380587498735597255950484),(1202,4280099542545560346656),(1203,29319771904421380357472300),(1204,56631627014151),(1205,9003002018100078477460),(1206,14967038078),(1207,53331616120840),(1208,73751743860435318383739014),(1209,37783211962496956544557092),(1210,6510116881),(1211,9003002018100078084165),(1212,55528558764037),(1214,34637837885481),(1215,106114751266832),(1216,572022031244574779),(1217,9408979023553701355727),(1218,572019281996046398),(1219,1148557009375387829),(1220,33853944789827131569438764),(1221,33854018585804027250196524),(1222,68725584339004),(1223,3173146238098295816196),(1225,571992890025566240),(1226,4686022498752313917487),(1227,9076798001594171441302),(1228,563013731203326020),(1229,55530034888709),(1230,222105442885678),(1231,9445818439365111021713),(1232,999917878961684551),(1233,1153060608063275196),(1234,53332488609824),(1236,77380587633869974691815598),(1237,68725987065921),(1238,9445872508950931742894),(1239,1824027674583752780),(1240,1783495277937418316),(1241,1080987069898653895),(1242,132504104681649),(1243,53332622442513),(1244,9261364504478491115668),(1245,9076798001593969074199),(1246,138544975421525),(1247,117110136283270),(1248,563013732344234075),(1249,633902378359595187678180262094),(1250,77078319244940828349309135),(1251,9445881522748665798861),(1253,633901773675301922483341852832),(1254,40546241087151246373718810008516706468),(1255,9335137998565105508516),(1256,5838733319),(1257,8389304402),(1258,4353895526039653310496),(1259,574455261469352824184439570452),(1260,531481387455881295),(1262,1148538315999994054),(1263,722992045518114597826852093956),(1264,55531511914501),(1265,563017030878896181),(1266,131407076188294),(1267,6510329873),(1269,9445872513900143747292),(1270,563012082606833724),(1271,55531042029576),(1273,1067416890140016708),(1274,1148557008704118973),(1275,62128917299232),(1278,531486885349703759),(1279,572019282331172911),(1281,76473782561666368001245357),(1282,73753367372096930460377261),(1284,572025878461734974),(1285,9076770979996407218326),(1288,37480832969667857997201445),(1289,224855966539780),(1290,35666780071889218503802884),(1291,161084493905996),(1292,7583858705),(1294,8389435477),(1295,55531511914516),(1296,436899747497435168),(1297,563003285842878496),(1298,522469789684899860),(1300,6510256136),(1302,6510313552),(1303,3557031958),(1304,6509994006),(1305,544758000333941088814342766726),(1307,9445881516150320775343),(1308,77380661375799826956157078),(1310,46733606690866),(1312,9445881521099398504670),(1313,53330676531260),(1314,68723839320096),(1315,9445881514501254799550),(1316,9445881516150522241214),(1317,32988906012692),(1318,1153061708313141438),(1321,1148557008569901247),(1322,68727261798450),(1323,9335065929974743187604),(1324,77379554490087314904318097),(1325,1080994217999245484),(1326,9076838537839242788999),(1327,9335137996365948010660),(1328,2147663889),(1329,74357129229057803783684231),(1331,1130525566757953671),(1332,4362584124),(1333,8389140542),(1334,572025879736934462),(1336,91818885718148),(1337,77380661308244735987212496),(1338,77380144857966262831538351),(1339,1040457421158785193),(1340,9408852908469007302810),(1342,62129789337617),(1343,1135039063399170237),(1344,9076798003793396162695),(1345,508967236401635369),(1348,77380661380308926557970608),(1349,609136020754362200886062203014),(1350,9076798003793396162710),(1351,563009333223759925),(1352,35738289086496),(1353,9335137994716412084412),(1354,1148557009375502556),(1355,13503584177088541343783),(1358,51682885648454),(1359,3763397025106856566790),(1360,88860401637201282181955607),(1361,563000536661000252),(1362,9408911461862038323398),(1363,1837528577726980174),(1367,563003285440069692),(1368,901253294632539205489865859109),(1369,77380587633871626241040558),(1370,4362256404),(1371,4612208486565724725284),(1372,1148557009375518910),(1374,59928753053766),(1375,37783101318059662709833774),(1376,9408979023553701093565),(1377,68725986951200),(1378,1342316552),(1379,631425893596726662734110490784),(1382,53330676514864),(1384,9445881518899099844731),(1385,9408979023553500029150),(1386,1153060606586691772),(1387,6912925715),(1388,60480052543575),(1389,60480052568151),(1390,9445872508950931742893),(1391,54432000286740),(1392,1324083581899038729),(1394,88255274414892394825711620),(1395,8389402641),(1396,2080887),(1397,1148555359436914863),(1398,9408852905719624155286),(1399,62127776063527),(1400,1139534415213011140),(1401,999917878961823879),(1402,999917878961578119),(1404,69826371084375),(1406,53332622811168),(1407,2393579378499369759541028045627396),(1409,2140029502325107515398),(1410,1139543209829441713),(1411,62129789739056),(1413,6509994025),(1414,17047535735),(1415,522446696249196563),(1416,2353007120167293719528285115924486),(1418,4686022498755535536207),(1421,9335178533710396661980),(1422,8117526774614708363397),(1423,563000536661114948),(1424,117661570228361),(1425,1148550411634647206),(1426,46732801130504),(1427,4353927053984749895689),(1428,1148555360443424943),(1429,77379554481080115716956305),(1430,4026966052),(1431,180241),(1432,116561924366485),(1433,26391030702085),(1434,53330676531248),(1435,4362584112),(1436,1139534415213011077),(1437,55531041988661),(1438,31131795439656287464644612),(1439,30225285519868054475153412),(1440,563013732344225877),(1441,12684107824),(1442,1153061708313141311),(1443,1112492474403037348),(1444,38085295888475773427105836),(1445,126457663250599),(1446,46733808074805),(1447,34156250045217882449068076),(1448,572025879938302012),(1450,162179173105668),(1451,292184982727081933989870616580),(1452,633901773564567414845756317716),(1453,572019281593335895),(1454,34156176249234388490338350),(1455,8389402704),(1456,563003286044237904),(1457,572024229798355023),(1458,55531041947701),(1459,8302025743299115614368),(1460,68726255476821),(1461,3173078699497383575556),(1462,454917444138770437),(1463,463926292795170823),(1464,53331481591816),(1465,572022031244599355),(1466,572019280452378672),(1468,5369266217),(1469,283753167957860360),(1470,563013732344258651),(1471,1153060608667254845),(1472,27203708975711765798461486),(1474,62129789599789),(1475,8389402718),(1476,1179657),(1478,62128917159968),(1482,4612235521361185718349),(1483,6375989316),(1484,13221224527),(1485,8389533793),(1486,1819524072808636460),(1488,554007632735428646),(1489,53332488618049),(1490,531481387455733807),(1491,508950742452011053),(1492,103910358917182),(1493,47831507435527),(1494,62128782958640),(1495,29319956398884815936757792),(1496,37936372719621),(1497,9408979023552627589310),(1498,15089900570890291265540),(1500,55531042127892),(1501,28715419661567706661961732),(1502,10847144905045612494854),(1503,4353823459645763911687),(1504,563013732343971899),(1507,12080291861),(1508,42540427911503047814804616952763121751),(1511,563013732344012859),(1512,1044962114592628775),(1515,77380661420846272550281435),(1516,572022030170824763),(1517,1148550411634647238),(1518,9445881522747860549744),(1519,1157564208629153856),(1520,123314603001751481291939888),(1521,37480722248671019093499948),(1522,2393596711172995571834372174790660),(1523,1157564200911634496),(1525,490918750682685448),(1526,572019281996062807),(1527,141304223629408),(1528,5172633493308612027649046307143830),(1529,13221019689),(1530,9003096605238333579460),(1532,563013732343971891),(1533,68726725189692),(1536,1085491218207908009),(1537,1148524020670898357),(1538,1819489987679658030),(1539,6494042131851214160008),(1541,132503634845865),(1542,37782363340203724858834988),(1543,9335137992516583202942),(1545,1085491219885859022),(1546,132506252427473),(1548,633902378470293669817414828225),(1550,9445881507353221144751),(1551,633901773564567401644704571412),(1553,77380587593330981445533873),(1554,139103322218702),(1555,77380587593332631719747760),(1558,77380144848956864553672879),(1559,20605326119331164229889256190248321065),(1561,4685981953712290521136),(1563,69827377872990),(1564,68727664771132),(1566,74357719601440902302277839),(1567,382843355815747604),(1568,2147647505),(1569,4362240017),(1570,508967235126427693),(1573,4279883343371408932869),(1574,1842034374364053553),(1577,9408979022453518598337),(1581,571992889958408224),(1583,9335083949870810767524),(1584,62127776047141),(1587,8560329707623531487365),(1588,77380587606840682627981486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755658,get4 s2755658 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755658 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7610c80171791 0x1c00e8c010de9 0x1c0400b8bdf055e 0x2b6c2ff85fa803b) (w 0x3865f6870c81b3 0x1c24157812b0e22 0x36200ec701003a 0x122c2dc82f51542)) (q (w 0x50e0828a908257 0x188c10782190499 0xabc1548c0f0dea 0x33a0dcc007003a) (w 0x4340278c4315fe 0x4ac4b48b54821b 0x266a06ccad701b2 0xbd406c812b8096))) (q (q (w 0x4c18b40d982ba 0x1b440278c43021a 0x21cc289843904ce 0x16e417a8adb0eba) (w 0x57406c848b0862 0x1c00e82af0372 0x2b5c5ab40d98e12 0x45c418410d85ea)) (q (w 0x9640828ac7056e 0x10c42d587810e1a 0x7406c82af0e22 0x6e60828242803b) (w 0x36400e80e10e11 0x10c41768b1a803b 0x386295845081b3 0x225a06cc62301b1)))) (q (q (q (w 0x19840ed867109c2 0x12e4015814d1606 0x16e417a835d1086 0xa3c146850715f2) (w 0x141c4c28ad8841f 0x189c262420f841e 0x2f9c0708700845b 0x3861578711002e)) (q (w 0x18d41bd804b0631 0x6c40a686610ce2 0x2b6425c85690c06 0x141c1ae82fd15f2) (w 0xbd456b80e10e1a 0x16e415780d902ba 0x2f72070c007003a 0x53621887510c32))) (q (q (w 0x1aac18c83e915c1 0x12dc354844b06f6 0x17ec43f856f0752 0x142c28482f50b72) (w 0x207a117c2f51086 0x198433386351226 0x1e52121c10506ca 0x90c30c845f10ba)) (q (w 0x53411780b90e22 0x16e42d582f515ae 0x364218815d002e 0x83c386414d855e) (w 0xabc06c815d029a 0x1c2c0708007003a 0x39c0728334800f 0x18dc22287790d36))))) (q (q (q (q (w 0x24402283ab0c7a 0x41455a80cf0016 0x12f401f83088017 0x157c003401d8976) (w 0x3840af82ae81c3 0x39e60782ae81cb 0x53614b80b9019d 0x57e029810504b2)) (q (w 0xaa412086e3028a 0x536082814c841f 0x188c072820f01cd 0x39607082af0862) (w 0x162c27f8ad507a1 0x258c3bd83df033e 0x10c42d586270506 0xc1414f853081cf))) (q (q (w 0x39c380419f8fd6 0x39e07282af01c2 0x67c03081a50f21 0x40408186d111e2) (w 0x1b8c00288e31102 0xf7c4d185810bae 0x189c14187710ef6 0x2bc058870109a6)) (q (w 0x10c400380e7011e 0x39e07282af01c2 0x4140ef88cb0289 0x394154870d0482) (w 0x10c407086e301ce 0x2d0c3264145855e 0x18643a881df00a6 0xabc07086e3028a)))) (q (q (q (w 0x51607382a901ca 0x67e489881f0c79 0x1de43b2828f0399 0x2c05c80b7033e) (w 0x1bac377835d020a 0x2efc48941a58b72 0x53443b88e30eca 0x77c3a28597020a)) (q (w 0x14c0b3816b0356 0x57c497811d0b72 0x10c42d58145034a 0xaa407282af01c2) (w 0x68437140e581ce 0x39c0728145811e 0x39e0c089ac81cb 0x5c38086530ed1))) (q (q (w 0x5e07280e1055e 0x240c590822b02e5 0x302c28f838b073e 0x1fe426589ad01d6) (w 0x3ae3118add01ce 0x17d44d185810979 0x1fe44d680eb0a3e 0x132c3118add01ce)) (q (w 0x10c400385ab07a6 0x39607280e1055e 0x1c442e086191035 0xa2c53440e78f7a) (w 0x39e12c80e701d7 0x39e07387810e21 0x2e40afc0b7033d 0xd74082800b0ef2)))))) (q (q (q (q (q (w 0x7320c0c7090e1a 0x2dc0cf8765173a 0x9b4082800b0172 0x1c24386835d0302) (w 0x1c2dc85ab01ce 0x39407082af0862 0x57c3b2400b802e 0x67c3394017956a)) (q (w 0x2e405b826d039e 0x2ad40f482b1056a 0x128411c40e5820a 0x16ac06240e78bf2) (w 0x10c408481d6818b 0x25c15780e10016 0xa6c0344109855e 0x40406680b5000a))) (q (q (w 0x13ec0c188e300a6 0x1dec1ef85d70806 0x23c37187010506 0x42405780b1012e) (w 0x2c15780e10862 0x25e4e8891280d3 0x16ac364814d0e21 0x1b8c0298259000e)) (q (w 0x1c32084c2af00d2 0x1b8c029816b03be 0x424549892f023a 0x1a415480e10862) (w 0x1a40a2800b055e 0x12b40dd817280d3 0x143fc81831102 0x4262c382130422)))) (q (q (q (w 0x16ac218822d0e01 0x2c157806901c2 0x275c04b8778828b 0x1fe43868711020a) (w 0x1324129825904fe 0x96c073813b091e 0x129406281450862 0x42415780d90b56)) (q (w 0x94c070813b14ee 0x123c03484c918ce 0x275a04bc0070016 0x414072828f002e) (w 0x8c0aa870d0e22 0x25c04780af000a 0x94c63380d9018a 0x123c09d84a514ee))) (q (q (w 0x1a407084c90b56 0x514003800b055e 0x2e49e81e6800f 0x30e200bc113136d) (w 0xfb41f04069882e 0x147445340978762 0x3663d783be818b 0xe32070c4d513c5)) (q (w 0xcc427340e588ba 0xd3c2b783d681cf 0x107c3d5410993b2 0x53626b853e828b) (w 0x218444f827b1369 0x1864480415f915a 0xc8c344839a8303 0xbc417b419f8642))))) (q (q (q (q (w 0x344048809d0632 0xe6c58d804f0e4e 0xc8c02d80070daa 0x10ac2ea832107ea) (w 0x220c1f1409d86e2 0x1c8c02787a101de 0x2741b8819f0daa 0x11f42408101022e)) (q (w 0x284620419f8856 0x2d2c0e28182834b 0xc8c54683e30b8a 0x6960d286d68377) (w 0xe6c2a685470376 0x35c07780f301e2 0x40404e83210646 0x11f42408117033e))) (q (q (w 0x10ac2f885f50346 0x1e840d240f38baa 0x67c080809d01e6 0x10ac23e8481022e) (w 0x3bc1f281a481e7 0x3cc2bb857d080a 0x175408b809d033e 0x10ac240810108fa)) (q (w 0x33c4dd8318813b 0x940258b6a81df 0x3ce06580d11496 0x295a0cfc02501a1) (w 0xec41f68b390166 0x68e16a89568167 0x69617785051111 0xc920ddc5c315a5)))) (q (q (q (w 0x115452c41cd86be 0x276227809c83af 0x79e2f4855b0bd5 0x7a6221850d0c0d) (w 0x83e29383011549 0x8ae2e184571765 0x32c068802505b5 0x174c316422d93c2)) (q (w 0xa6a117c3df0bf2 0xfc5914241850a 0x222c408403f97b6 0x13540f342438282) (w 0x94e205831c849b 0xefc012800f1199 0x96e06580d10786 0x33c0138029096d))) (q (q (w 0x16c381425d92d2 0x16c38a42678e0a 0x9ee1c2816484db 0x9fe33a86b909d5) (w 0x208214bc37d11d1 0x129a14fc3a9088a 0x88c08e856d01c2 0x1c92070c26b043e)) (q (w 0x273a157c05b000e 0xfdc54e42db89da 0xcbc43c42dd8752 0x135c29d82ba85db) (w 0xc16378844885ef 0xc520ddc4570375 0x21f2190c9d905e6 0x193a19ac5d30c2e))))))) (q (q (q (q (q (q (w 0xe9c1df433b86a6 0xd6e40483be8693 0x7921b0c2770d81 0x29c2ae4365927a) (w 0xb4426e875886fb 0x11e41a7825a871b 0x102c4e0439b902e 0xeae22b882a873f)) (q (w 0xd6a1e2c3390901 0x12021adc5950142 0x202442743d18852 0x10841c643dd884a) (w 0x254052863c871b 0xf960298b24812b 0x30e21f4c69d0d55 0x100e52583f18ada))) (q (q (w 0x101c204c277013e 0x10862838ad8881b 0x99413c88230c9d 0x10d636384270826) (w 0x10ee1d48b7d07ad 0xf2225c4550079 0xdd45414451889e 0x9e42f244638a1a)) (q (w 0x2caa23ec675157e 0x1792250c629072e 0x75613c81d517d6 0x17243e48b150869) (w 0x24c31a443589ae 0x122c5d282b2895b 0x168c3ba83bc8567 0x104c213864e898b)))) (q (q (q (w 0x1142df810c89b3 0x106c23c410d8096 0xc0406244e186f2 0x13ae2b686c6818b) (w 0x1214214842f0399 0xac06741cd8902 0xe045164485808a 0x142e02980ee89ff)) (q (w 0x14562e2830110a1 0x2d2228ec277043d 0x122c25b86650366 0x64c0c582b68a57) (w 0x147604f851c8a5b 0xb82298c1b10531 0xb3c60f45358652 0x14e62d383c1077e))) (q (q (w 0x29fa2a3c44f1519 0x61c10f454d8506 0x18744aa455b8312 0x105c4a884788abb) (w 0x15f60298a288abf 0x121cac395184d 0xede1db80bf017a 0x154201cc3690071)) (q (w 0x61c4a3436993e6 0x136e2cb84db112e 0x7ce0f988a51845 0x2fd2062c5c50189) (w 0xc2a2c2c2cd09de 0x18da2c3c9dd1502 0xc222c8c04b008a 0x2902184cbdb007e))))) (q (q (q (q (w 0x1d842fb45d58c3e 0xaea2f4c36306be 0x9c41ad45ff8d1a 0x18940f9435b884a) (w 0x170c529836a83e7 0x454031808686d7 0x170c60c408783e2 0x186c1b5462d8c36)) (q (w 0x18fe3b2877886d7 0x25120c0c4570301 0x191629084650b86 0x312323c2d11029) (w 0x55c30240c5898e 0xc6c01482fe82af 0x23341de42ff862a 0x170c30443bd814a))) (q (q (w 0xf9e18383e68c9b 0x127a046c0d50119 0x9bc14840d5831a 0x1ddc0da8bd90c9e) (w 0x1a5c34385c90c0a 0x127e0c482b4831b 0x2d42302c10f14c1 0x17644e146618b2a)) (q (w 0x19ee30b89c68cd7 0x183c55981c10f6d 0x16ac30b81c18ba6 0x2fe05f8a628d07) (w 0xd0e00d834305d5 0x422256c0a30959 0x16741cf4109869a 0xf5c2b78aa0873f)))) (q (q (q (w 0x9c438943d787b2 0x1ce402d872c87b3 0x1a262d88a048d0f 0x1234ec8110009) (w 0x1f320a0c69d0282 0x77c59b469d876a 0xc4c40284828d43 0xf72353c65f06e2)) (q (w 0x77c41c46ab8142 0x1abe21783248d5b 0x17ac0d6832d0c9d 0x3b447a82b70562) (w 0x75e08d81d681db 0x46414186270329 0x17ae04f8ac4832b 0x18de27484f70c6d))) (q (q (w 0x13b45fa802105b5 0x226c54b86648043 0x170c1d546bf8b6e 0x11dc20589668757) (w 0x2ee2360cafd08ea 0x196c3188095074e 0x256022804b0cae 0x2af21dec3bd0785)) (q (w 0x1b2617687c9065a 0x1b3650481b50eed 0x1e32367c6211839 0x85404646d58b66) (w 0x8562bd8c68811b 0x1142121c0b10485 0x11942f443b5876a 0x17a62cf8b4088a3)))))) (q (q (q (q (q (w 0x57a0d1c5a30345 0x16fc084415f8c52 0x1b862d08ab68213 0x2732262c2d50989) (w 0x24c58746e58b62 0x4b62d2812c8dcf 0x9ea086c0530219 0x209c387427b82ba)) (q (w 0x18742ec8bd68dd3 0x76613781d88dd7 0x16243ed81b70979 0x165423e41b78b82) (w 0x179a23ec31d0b92 0x1c9a25ec5cb07ee 0xde420a46ed80b6 0x61e0c3849a882b))) (q (q (w 0x2952136c26d0e25 0x22bc43e46ef8b42 0x1bc62d4862509da 0x1bce2e184570079) (w 0xf1622c83c510c5 0x1bde02d80070e51 0x1cca37cca250609 0xd5461b46f78dee)) (q (w 0x37c3b5435586a6 0xd3c61b46fb81ba 0x6d425c435186a2 0x14d418b46fd8362) (w 0x114c1e845358632 0x1bfe0538bb887a3 0x255203bc34700ed 0x15e44dc43478c3e)))) (q (q (q (w 0xe941d387848e43 0x255a393c3c3077e 0x2840d047398b2e 0x32c02480d08343) (w 0x1d0e22086cc8093 0x19c42c884c10631 0x130628b86bb0d7a 0x248a21ac5b50869)) (q (w 0x1bec06745178222 0x1f1c18d46bb819a 0xbc44b746bd85a6 0x13962ce84e48e8b) (w 0x11da0a2c2710289 0x1f6c30a474b86e6 0x139c2f4452f8a5e 0x19823a6c6b9063a))) (q (q (w 0x16a450147558a5a 0x2542b789de8eb3 0x2560688bb90096 0x69a3adc5d30c5d) (w 0x3b423c41a78686 0x1d7620f827101db 0x1d860d581af0971 0x1d8e2db86fd056a)) (q (w 0x106c239832d0bc5 0x12ac09e84d08ecf 0x40446947698946 0x18f41d380988edb) (w 0x1dbe085875c8133 0x12f423c834f0eb9 0x41404a475d84e2 0x1dd6019815a812b))))) (q (q (q (q (w 0x2b123bcc04b0635 0xc8c335477b8142 0x15040c583648cd7 0x23341e043658a7a) (w 0xafe15f88068eff 0x1bd23c2c8070de9 0xcbc3fa47898506 0x1e36003870e865f)) (q (w 0xed61da844b0649 0x112e24784c70d11 0xb22344c51f10e1 0x183a0fec28103fa) (w 0x1e8a3c8c5c10bb2 0x1c37647958c46 0x93e12781828ddb 0xd64327891f1311))) (q (q (w 0x21323cec23b0c06 0x16c39547a390be 0x118433547378e6e 0x8b64d2822c8cd7) (w 0x236c3b888d90461 0x107c1f842838506 0x2e1a1f8c6ef04ee 0xfc43a747718882)) (q (w 0x1ebe13b86608f57 0x1ec62dc85b70e65 0x1bd23e2c0a70fd1 0x64410f47c79352) (w 0x1f8e13a86610f9b 0x8b2157c2af0e5d 0x1bb4398422d8832 0x88c0498b108fcb)))) (q (q (q (w 0xb9e17383248fd3 0x1cba3f5c56d13c5 0x1fcc1e047f580b6 0x1c2437a85a5178e) (w 0x16943f986430ff3 0x19d22d2c7090dea 0x1fac111426f84de 0x1c641be87128c87)) (q (w 0xc0423383ea8fd7 0xe00186f488cf 0x1f0e26b859d0f85 0x201610980af0471) (w 0x200e26b859d1005 0x2112403c527148d 0x1c5240ac8471806 0x66402f471584e2))) (q (q (w 0xc1202fc07900e6 0x11943db40738b9e 0x143455f40798a4e 0x8b6083822c8333) (w 0x121a40cc47f18a5 0x46c0eb8393184a 0xe4e05a83e683af 0x257c11183bb03cd)) (q (w 0xcac5a743bb8b42 0x382195c53f0a86 0x13ac1dd40e1859e 0x1eb436843bb89ae) (w 0x118419243e78e1a 0xf2e16683ca890f 0x11942fb83670f6d 0x2c1416344eb8b86)))))))) (q (q (q (q (q (q (q (w 0x1efc2a042c78596 0x1d545ce45f78a1e 0x1e561c887948eab 0x18362918a750c19) (w 0x1d2a3d6c4691165 0x11842c3443f887e 0x84c37a43238646 0x161e20584748427)) (q (w 0x16123dfc579115d 0x91c2a045858b5e 0x30cc15a481b8a1e 0x208e0c88896903f) (w 0x58e082809f02c5 0xcbe197837b0635 0x85a09ac1350de9 0x8cc37a42178432))) (q (q (w 0x8de11b86f48467 0x1bd211ac2350de9 0x8e437a42818502 0x8c611886f48473) (w 0x1bd2057c0af0de9 0x16b437a40b18162 0x16ce2d986f48b5b 0x1bd22d8c5b10de9)) (q (w 0x4e437a423d847a 0x8a611486f48273 0x1bd2108c2110de9 0x4fc37a413b8276) (w 0x8fe10c823e827f 0x22a143c2870de9 0x203c37a408b8432 0x1ef63de86f4901f)))) (q (q (q (w 0x1bd2418c84b0de9 0x261c37a48379116 0x20f64a586f49077 0x1bd22a4c5490de9) (w 0x216c37a484590da 0x212e51986f4908f 0x1bd2428c9710de9 0x26fc37a485b9222)) (q (w 0x217e58e86f490bb 0x1bd2431cb470de9 0x864042486d91ae 0x1b9637286f4810b) (w 0x1bd2121c2430de9 0x864059415f82be 0x15362a686f48167 0x1bd236ac6d50de9))) (q (q (w 0x50437a4195832a 0x1c8639086f48283 0x1bd23fcc2190ff1 0x7f437a42bf857e) (w 0x201640286f483fb 0x1bd2225c44b0de9 0x8642d242838506 0x169640a86f48433)) (q (w 0x36007800d1019 0x5aa007c15d047d 0x15bc37f423f83c2 0xd6418246f58932) (w 0x20562e486030476 0x21c61a883550631 0x1e9605687a5043d 0x15ec0a381a5094d))))) (q (q (q (q (w 0x47426a85410632 0xe1413d8169059e 0x144434823f1122 0x1460ae853303c2) (w 0x129a0d2c04f0bd5 0x8fe2778559066e 0x2e0219bc0a31895 0x14fc5be8245048e)) (q (w 0x1ddc3c18661162a 0x17242ca85b5172a 0x18543ad86108af7 0x8442c9475b8b82) (w 0x16bc1e548698bb6 0x1e121e5c3ed0762 0x158c5d04087810e 0x21ce2e189968ac7))) (q (q (w 0x190a137c25f04dd 0x109c3e446438b42 0x61e0c5818690ef 0x62e30582bd0c29) (w 0x170c2ec84610c15 0x16345988238857b 0x89c43e86f1067e 0xcfe2d887890c4a)) (q (w 0xf4c230c00704cd 0x2104371460b8e1e 0x1c3453e86d08de3 0x229416482050406) (w 0x1bc438386270ca6 0x6c40da87010e1e 0xa2c0d4828f035a 0x6d621483248353)))) (q (q (q (w 0x131206cc5a701b1 0x131616a859d12e6 0x21822d3c9af0d81 0x90631282c70482) (w 0x57a163c8cd0dfd 0x2fe4387415f8232 0x1c3a360c59b0446 0xecc19246f184ee)) (q (w 0x13c409f84a68767 0x93612684a68dff 0x1ef2430c5950bc5 0x1da2f6c5ed185a) (w 0x1e1404381f100c6 0x2440244077822a 0x285c09840498c6e 0x7c63aa82b0810f))) (q (q (w 0x3323aac61d1491 0x10f42c34879813e 0x1dbc1a789aa9107 0x1dbe2f385cb08f2) (w 0xbc5814889883e 0x1ae1cb806a9117 0x2d32447c38501dd 0x9ac2cf80a701c2)) (q (w 0x1874365832481c3 0x131e263851b0dd6 0x2032365c3750a79 0x128c25282cf023a) (w 0xa2c0a144a3814e 0x203634a82fe8287 0x16ec40d8aef0ac5 0x127c15848938a0e)))))) (q (q (q (q (q (w 0x28f42b98538893f 0x6ac2b140ab8156 0x285a29cc5bb048e 0x5409883a505a2) (w 0x29c3e283bf0786 0x11cc0e78bac8ac7 0x19b435c837309ce 0x4c432b865d0c76)) (q (w 0x17343708647151e 0x124c034856b0b96 0x18e4056826b0b3e 0x2b42b6836c815b) (w 0x290a034c26b00d2 0xca412d40ad973a 0x1fdc11c436d8786 0x2abc24b86e08c73))) (q (q (w 0x191e20b826b151e 0x352370c6711019 0xd344f740d58326 0x28404a431b8636) (w 0xd2c19240958b46 0x101c219842b0e4e 0x4fc3df85f2869b 0x1e2414d85ad09f6)) (q (w 0x10ce21987988857 0x11222d1c05b0e09 0xff6301860707fa 0x22e3d0808b0d39) (w 0x1dea34ec3631879 0x14141b7479980a6 0x9c01789ee8f7f 0x17d456a824a804f)))) (q (q (q (w 0xbe2d5843101b6 0x5740b2857700a1 0x1a6c35185fe81b7 0x1444223835682cb) (w 0x9ac1dd424b86a2 0xeee4de870286af 0x1c0a223c4190e05 0x15ac4304577904e)) (q (w 0x454165456b963e 0xe140f142cb91c2 0x9bc123899283c7 0x220c34b831d03e2) (w 0x17242da811306fe 0x16b42a482828227 0x5de0bb86e283e3 0x8d209dc13b0dc5))) (q (q (w 0x175211ac5790b1a 0xa0e232820f0b12 0xf9a1bfc2451301 0x262a232c7011152) (w 0x6a448f45ff86b2 0x58c0d686b08f8b 0x32c15b80250562 0x27c134859b01a2)) (q (w 0x10041a28324804b 0xd16311843282c7 0x1c12200c5d3121d 0x111c27f443388c2) (w 0x13fe30e8a7288c3 0x20122c3c4bd0b0d 0x170c33546b18b66 0x161618f85848cd7))))) (q (q (q (q (w 0xc8a03cc5c100f1 0x45c07243238b86 0x1fde2cf899881cb 0x18b2010c5a90041) (w 0x16f4366462d8ba6 0x1d0e2de87428d9b 0x75a3d6c5c30f59 0x6bc29c41d7813a)) (q (w 0x6662878198835f 0x30229cc26b0c85 0x167c1c640c18882 0x190e2e48994871b) (w 0x1e8a15fc2c1057d 0x17bc2f642c18b76 0x92e17d824a8bdb 0xf5a17bc4dd05ed))) (q (q (w 0x29400642fb8b7e 0x296245825c801b 0x15e4407824f0469 0x7dc37142358b1a) (w 0x7e60fc86e283ef 0x1b8a0fdc1fb0dc5 0x7ac3714135826a 0x80e10186e283d7)) (q (w 0x1b8a102c2050dc5 0x1324371424f899a 0xf5e26586e284bb 0x1b8a11ec23d0dc5) (w 0x7bc3714207840e 0x7b60f686e283df 0x1b8a0b6c16d0dc5 0x154371405780ae)))) (q (q (q (w 0x4e609c86e280ab 0x1b8a0a8c1510dc5 0x554371415382a6 0x4de09b86e282ab) (w 0x1b8a09ec13d0dc5 0x5bc371417182e2 0x5d60ba86e282df 0x5620b9c1730dc5)) (q (w 0x574269415982ba 0x5760ae84d08993 0x24aa116c0a10459 0x14cc13d44cb8b6a) (w 0x36e29980da84f7 0x13362d8813b0951 0x19740538003025d 0x131406a89e1143e))) (q (q (w 0x24b45578417063a 0x131624985950fee 0x13320acc1bd02b1 0x91c00541bd849e) (w 0x16543ae84748017 0x1f2441744d1883e 0x2ed4362439f873e 0xbd415086bf0752)) (q (w 0x12743dc44d395ae 0x16641a4449d853e 0xbee17a82fa8693 0x1740fc805700f5) (w 0x8e62d9823880f7 0x27c13482490049 0x1d6a124c105004b 0x154a2dfc2a70a52))))))) (q (q (q (q (q (q (w 0x8f416245ef849e 0x7ec0f78182858b 0x13bc17184a68cbb 0x142628486ca89df) (w 0x1a6c34883750575 0x12c02285910c82 0xf4c04286f68d23 0x2cf401583fe810b)) (q (w 0x5e409680cd041a 0x4964128053024a 0xa6014802d0199 0x4b639d89ed0e79) (w 0x20420bcc28b0cf9 0x4f612e848f027a 0x282a33ec2e91069 0x4a235fc031006a))) (q (q (w 0xbb4430412984c6 0x144c3be46c589ba 0x2e9419d46cb851e 0x216430186650eee) (w 0xcee2e485bb0916 0x2b02371c905055d 0xa8c16246f78b86 0x1ef419c860c8ebb)) (q (w 0x174c27984010be2 0x121c0e043398b5a 0x19142d5867b08fe 0x2cec39d44f38b86) (w 0x1cfc15784f30e4a 0x1c9438b80ab0e2e 0x2ae39f82af09e6 0x1ef419285230579)))) (q (q (q (w 0xabe32285c30672 0x68c3cd83211421 0x4d40bb44f38916 0x17c60a880330306) (w 0x20fc19283f308a1 0x146c1eb8347057a 0x5ba228c737040a 0x1f1c0a883c70d7e)) (q (w 0x163410880050bea 0x218c11882330162 0x16ac3c4823d0d62 0x54c3ab458d840a) (w 0x1e440c45f587ae 0x115445f40798b56 0x7bc24483688c1b 0xda61eb851f0bea))) (q (q (w 0xf9428fc56f0f81 0xf962b183bf0e4e 0x2d6412c82cf1699 0x2572113c0a7044e) (w 0xf0c1d2832101aa 0x21542458b650346 0x29c11387190fa6 0x35629985990bbe)) (q (w 0x1c2426a8b7f16c9 0xf920d1c2270432 0x166406c8273119e 0x3ec52f42198142) (w 0xefc28f872681f7 0x233c1398562844f 0x156206cc59901b2 0xf9612784f103f6))))) (q (q (q (q (w 0x147e127813b094d 0x170c22b86f31515 0x9c17c889a8ab3 0x122c4968321077a) (w 0x16dc2cf87d30e32 0xc6408484d2877b 0xbd408684e30256 0x1f640db410d8916)) (q (w 0x1692095c51b0aba 0x4dc27e41b78236 0x176c19285290306 0x183c3c886110af2) (w 0x46c0fe44e3891e 0x1b3c11a818a83fb 0x1bcc1b3885d039a 0xec41f680970ab2))) (q (q (w 0x15620c5c4570b86 0xfb404b861106ce 0x6d20e6c4570762 0x21741e681b5879e) (w 0x1660a88058846b 0xc921e7c5f102e1 0xf161e283d110ca 0xf1208cc3ed0232)) (q (w 0xcdc50a43c587da 0xcde41085730752 0x1c0c050804d0da1 0x1c1c230870c809b) (w 0x1186626831c87a3 0x133a27ec189174d 0x5d60b781750276 0x162c53389e507c1)))) (q (q (q (w 0xf862e1860f0c22 0x1c22279c8fb09e5 0xeec38780690c8e 0x185c127806680d3) (w 0x13ce16a84f280cf 0x157626a82cf0a3d 0xc8c2bcc3390649 0x169630b85c30c8a)) (q (w 0x19c20a84f30fc9 0x16943d887330222 0xf4429985df0f9e 0x13ce02d83f30b32) (w 0x1574384406980d2 0x20bc5b487f70bd2 0x11d41a7855f00b6 0x4442fe841708f2))) (q (q (w 0x1514494455d8e1e 0x1bfc2c487ad0ee6 0x93c23484cd0a3e 0x13cc034855c8a8b) (w 0xf643b7406987a2 0xb7451043d9883e 0x1bb424589650542 0x17f4033843f10ce)) (q (w 0x1692033c2f50a66 0x1caa16ec111004a 0xf4416e887b07b2 0xb76034811107e6) (w 0xfec076846f0575 0x1a6c260826f0d1a 0x138451182a1063a 0x10fc43d872b0ec6)))))) (q (q (q (q (q (w 0x1c8c17a8ad700ce 0x1a4394811105ba 0x1c041e885330bfa 0x1cfc30b80aa80cf) (w 0x19e033870680d3 0x2ae38781430455 0x2d41e083a115d9 0x166406880cb061e)) (q (w 0x29407440ed85de 0x404331870901da 0x704241869b0b52 0x86420384230822) (w 0x6040dd834b06c6 0x16dc2e184570c32 0x21a052c0a70e36 0x15b42b8882d13fa))) (q (q (w 0x1e944c68223043e 0x5f41494087871a 0x14242f08ade81d3 0x12d2076c5b713fa) (w 0x6ac3b0830d0f96 0x30345a7832b0a7a 0x3b42b1840f0bc2 0xe34094808704ea)) (q (w 0x29c052871f11aa 0x9b438d871d0b6e 0x21e2cc80670492 0x29638780eb0455) (w 0x1354082836d0a79 0x14142f984070142 0x6ec2d687810696 0x3ae30c85d30302)))) (q (q (q (w 0x50e3a386130129 0x29412c80eb0e1d 0x19c133870d0b32 0xe45764087810e) (w 0x115c5f880ff0b16 0xd6c04340a58b86 0xf7a043c7030e02 0x187432284f5184a)) (q (w 0x60c12887a081d7 0xd140758523064a 0x3ae11581bb0c8a 0x924043883b0e1d) (w 0x5f645483dc81ff 0xe2c54441818bbe 0x93c09d823f064a 0x69c2a241ab8c3a))) (q (q (w 0x69e09a81fb09e2 0x3fc13886ab01fd 0x70207fc70304ce 0x6cc58141bb984a) (w 0x20ec61280d48433 0x16dc136861d0c8a 0x69c1de40d58e26 0x1eb4355842504b2)) (q (w 0x1c6c06a871f104e 0x187407f871304da 0x1cfa033c067010e 0x11a41f04087920a) (w 0xf4430f83f30546 0x8ac38740d580ce 0x69e2fe829501ff 0x3b4113423f904e))))) (q (q (q (q (w 0x1aac21281030192 0x1c3436880a1009e 0x69c38585b70b32 0x188411f823d036e) (w 0x179c1518ad08193 0x32406a40ed84b2 0x1bdc07540c980ce 0x35406486e9034f)) (q (w 0xa043ae422780ce 0x19c1028621047f 0x115c064864d044e 0x99c381806701aa) (w 0x3263e7870680cf 0x191461240d58e02 0x9460888024844f 0x1294167858f0c71))) (q (q (w 0x5f2137c5b1094e 0x1354137417d8142 0xa8638a8bfa8527 0xb3c12642bb89ae) (w 0x1004192424d9546 0x186c1b585a90cd6 0x16dc38542dd8f12 0xa4e12c8292861b)) (q (w 0x38612e80e10155 0x38438483570155 0x1c0406a80670e1a 0x8454a40d584ce) (w 0x1fcc1dd880a81c3 0xcae2ef85990e0e 0x38438787ff0e0d 0x25b43db434580ce)))) (q (q (q (w 0x17042fe870f0c2e 0x9ac19543578a36 0x19c06a834506ae 0x85400e432b8e02) (w 0x155c2a8838f02c6 0xda400b86d7040e 0x38421c873105aa 0x1cbc30b8ab90f6e)) (q (w 0x16642e0805b0e6e 0x5e03383d70a36 0x35400b87ff0fe9 0x5e195826d0656) (w 0x1624095820f1825 0x1bac30e84571482 0xf5c00b85a3003b 0xc9200bc06701aa))) (q (q (w 0x146c30f82bd0506 0x171c21c85d481ab 0x1cdc20b85e308e6 0x22741b884d501aa) (w 0x1c1c1a38551107e 0x81430f851b07ae 0x5c2cc806707a2 0x1fcc26a86f481c3)) (q (w 0x3094316870907be 0x18842cc878f13ea 0x3842d186e908ae 0x1c5a00bc067002e) (w 0xb3c2b540e186b6 0x16c425284a909aa 0xc920b1c48f0276 0x191430b8339057a))))))))) (q (q (q (q (q (q (q (q (w 0x60c1088236842b 0x4ec2d885f5003e 0xa0e1eb848f0896 0x1c245d183730989) (w 0x1c1c1dd81630fe6 0xf5c10a870f0e02 0x19c2e083d10a36 0x58a10ac3d3002e)) (q (w 0x5c033842504ba 0x17d42c48aea82c7 0x1f6c0bc42bd8b82 0x71c0fd81ef166a) (w 0x20bc2f484d50aa6 0x157c1b88439069e 0x17f4088851708ea 0x5e620b83d70a36))) (q (q (w 0x7ee10a84330e6d 0x9b402d88c70e69 0x1fd410a81fb082e 0x16c0bc432b842a) (w 0x7ec033832b0bbe 0x5e6383821504da 0x7c1a0854d0461 0x4ec2d884a50952)) (q (w 0x7e11e848f04ba 0x146c1eb883f01a9 0x248a06ac2050c3e 0xd1c080845106e2) (w 0xf5c38388470a92 0x8f41e882050c3e 0x5c03385c102f2 0x115c30c81ba82f3)))) (q (q (q (w 0x16c4107870f03f7 0x5c2e0848f04ba 0x6ea107c06702f2 0x170430c85ad0f1e) (w 0x50c38f41bb88ae 0x5c0bc81bb041e 0x5f4380414380ce 0x19c00b81790376)) (q (w 0x309410d41438286 0x5c03385ad0f1e 0x58c39b417d82f2 0xaec398416382fa) (w 0x5f439b873502c6 0x15e20a1c05b0286 0xa0a0b1c61d1306 0x170459181ab02da))) (q (q (w 0x16c150416d8dd6 0x18741c8854f09aa 0x1cdc0b689c5064a 0xf5c375801d02c6) (w 0x19c2e081430a36 0x1c22033c179002e 0x65c2d14143943a 0x5c0bc8067047a)) (q (w 0x97427140178e06 0xfa42264067900e 0x23220b1c3590a32 0x5b629f853d038e) (w 0xa9c03181ed0389 0x29fa0bcc52902a6 0x52c023417d8682 0x26e04d8348808f))))) (q (q (q (q (w 0x1c020e2c6e30e2d 0x2ae41383d10156 0x5c055800f032d 0x2102055c26707a2) (w 0xd2447641978a62 0x14fc26a85f9080e 0xa2c02189290a0a 0x23bc15a80d104b2)) (q (w 0x4140508ab509d2 0x174c00b81df07a6 0x10e23480ab0b5a 0x2c1c28289530c21) (w 0x1cfc3178b350516 0x17f415481df0086 0x2841cd4043802e 0x166420c8107171a))) (q (q (w 0x10e3878043038a 0x1f5a0e2c1a1002d 0x17a2021c043082e 0x10a107c7f710a6) (w 0x1fca021c707020e 0x29210ac86b00a2 0x41405a8701052a 0x28402988e3019a)) (q (w 0x29602180170bfa 0x188414a886903b9 0xe84081848f0b62 0x238c0a1870104b2) (w 0x1c3c0c083dd109e 0x6ec2e185fd0142 0x5c02180ab014a 0x29610885dc8087)))) (q (q (q (w 0x197c2a084c917a1 0x7841c280511082 0x5c3b6804280a3 0x10e02d87050e1a) (w 0x1c0a055cb330fa1 0x24431b40438086 0xaa456680688123 0x1c3a034c04304d2)) (q (w 0xc5668259066a 0x50e00b805b0086 0x50c397883b0e7d 0x1a602d804300d2) (w 0x1c14380857d010d 0x1a600b805b00d2 0x82402640879072 0x25b430f80ed020e))) (q (q (w 0x10c00b85fd0e02 0x21c076c5990b86 0x1c1c2d18069082e 0x191419c848680d3) (w 0x21e2e186170c92 0x105c55780e703cd 0x1a414580fe8287 0x179a07fc05b0e0a)) (q (w 0x65a0c0c2b71066 0x16642fe818104be 0xe442e380ff002e 0x170c30785d9064a) (w 0xa2c3aa861d08ae 0x16c382804300d2 0x1ad4340817a81ff 0x166429985e509ce)))))) (q (q (q (q (q (w 0x25f4074417b864e 0x171c2fe817b048a 0x1d5430785d9064a 0x18742e184570e1e) (w 0x10c382828b0456 0x5c03480ff00b6 0x6c442b870a82f7 0x10942f3824501d2)) (q (w 0x14142cc85fd02f6 0x146c387860f0b8e 0x18742e184570c22 0x10c382828b0456) (w 0x3a603480ff00b6 0x18742e184571155 0x3a40c2826701ff 0x2cdc021828b00d2))) (q (q (w 0x5c2be873e81d3 0x14cc2fe881d11fe 0xa54380417b8086 0x65e07481818bfa) (w 0xfe591803f02b1 0x1c140acc18102f5 0x105c076417b80b6 0x64c2f140ed82f6)) (q (w 0x1764192417b9872 0x170c30e87550c1e 0x1fac157418188ae 0x69c11380eb152a) (w 0x5c021870f0c3a 0x2f920d3c82701d7 0x28405583490ade 0x16dc21289d3124e)))) (q (q (q (w 0x61407585990e36 0x184428d850501fe 0x16c38284570c3a 0x1a407480170086) (w 0xb24080804c8157 0x2ac0ff828103fa 0x187407f8017034e 0x1a402d80e90e0a)) (q (w 0x1c3a026c1970086 0x1a602180c9010e 0xa2c3878ba90669 0x1a6021870700d2) (w 0x157c23c83730e99 0x19d435a8143055a 0x166420b88f50c76 0x21c15480e0810f))) (q (q (w 0x14cc24981c903a6 0x1a402680170086 0xa026c70701da 0x16c00b87070f9e) (w 0x209c0014069809a 0x564383805b002e 0x136133804d00d2 0x7f200bc799002d)) (q (w 0x17f4380864d052a 0x69c00b86d10c3a 0x13402d870508ae 0x5e3818043038a) (w 0x1c02026c2a31499 0x164a034c70704a2 0x27f40ba84890452 0xccc117882f107a))))) (q (q (q (q (w 0x2c1c29e81c709aa 0x101c1c0830d0a0a 0x2594417408787ee 0x13542cb848b0a12) (w 0xa1c3ac822f0e12 0x10404389290ee6 0x101c1fb843901de 0xe0408888c713ee)) (q (w 0x1c34383870b0e02 0xec42e183d30bfa 0x1a400b85ab0ba6 0xc443f08872810f) (w 0x15c00240ab85de 0x107c38740c980aa 0x1c1c38688c7010e 0x135c34840878e02))) (q (q (w 0x19143c5868281c3 0x2222074c5c30cf6 0x3a400b40eb84e2 0x3fe04380ed8e1e) (w 0x50e5a5803b07d5 0x56609d824f02e5 0x1c1c08884d101fd 0x65e30d890081ff)) (q (w 0x7dc0f582a30a5d 0x2d2c01a8174834f 0xc40ba41b18616 0x50e0d883eb0286) (w 0x80c583839d0f7d 0xdc0188175038e 0x170c18183eb0076 0xc611e80170762)))) (q (q (q (w 0x39201bc6210315 0x1c0413583e7081a 0x25c1b38ad30e1e 0xfb41d885590b86) (w 0x231201dc017010e 0x1417486db022e 0x28643878803017a 0xf342038835059e)) (q (w 0x1c342d983b107da 0xd9c569803b10ba 0x25c18f803906be 0xeac1f685590de6) (w 0x5c1d885c3010e 0x1b7c08a833c8077 0xc2c18c8035009e 0x1cfc1c082ef0072))) (q (q (w 0xd409383ea806b 0x65c00b83b10e7e 0xd62e1803b034e 0xd401cc3f10e0d) (w 0x21e3d5873c806b 0xd601d8197006a 0x85a072c9050e1d 0xd9c2c983eb0112)) (q (w 0x24643db8491053a 0x174c1b585ab0c36 0x1f5a044c3b10b86 0x41c5c689f71272) (w 0xd2c2fe83d30e7e 0x5c01d80350112 0xd404480870072 0xf8201ac0170076))))))) (q (q (q (q (q (q (w 0xd41f68621052a 0xd601d80170bfa 0x7040f883c709d5 0x170c16e861b032e) (w 0x1cea043c5b30762 0x96408e813b0f86 0x2bc10986d5046e 0x18c0ad40898b66)) (q (w 0x4540a1833d02ea 0x20bc36f834b0406 0xfdc20e8041009e 0x41c4fb847901de) (w 0x17f41e9873f0702 0x21c01b83b10b86 0xec01a8017047a 0x643b484ce80c7))) (q (q (w 0x14f40b7817109aa 0x1e1430a8505037e 0x4e41188721106e 0xfac05e80050162) (w 0x170c0d381b10286 0x8f400b85b30762 0x25dc40041278546 0x56e2d982ef10ba)) (q (w 0x212c3908b290f09 0x2f400280b10272 0xc421b815b07d6 0xec42e18381024e) (w 0x5c11e8087006e 0xafa018c03b006a 0x1b6411888450192 0xdc41c280b10272)))) (q (q (q (w 0x69c0a18127000a 0x8f401b83b10b86 0x9640964127802e 0x2c4167885105d2) (w 0x2fc21b800510be 0x18c0188089024e 0xdc2d983b10b86 0xec01a823d010e)) (q (w 0x18cc2c34031802e 0xd3c4178203022a 0x2e1c2a58ac30dba 0x1654151810715ce) (w 0xf4c018873d0e9e 0x8f404380370bfa 0xc601d8035002e 0x1c0201ac10f1881))) (q (q (w 0x42c0754037804a 0x18e30d80788077 0x1a403180390e1d 0x7ea034c0170062) (w 0xda03cc5c30b56 0x104c0704037820a 0x100c360820d05da 0x1bc404f86ef019a)) (q (w 0x2d41dc870d0e1e 0x170c04b82ef0756 0xec41f6851500f2 0x1a600b80690062) (w 0x5ba03cc591062d 0x58a020c1c70082 0xe042a1853d039e 0x21e08888c713ee))))) (q (q (q (q (w 0x23435881350305 0x3c403a4089815e 0x78c36c407580f6 0x25d439e408d810e) (w 0x101403a808d0dba 0x296c19283990336 0xb9400d8019059e 0x224002813d10be)) (q (w 0x29743de822f09aa 0x170c2fe83d30b7e 0x16cc01884af0762 0x5c23f85d300d2) (w 0xe6407a86d280eb 0x6c00c8605038e 0x2d42a1885f05ca 0x2241f584d5000a))) (q (q (w 0x29743de815b045e 0x1c7438b83810b7e 0xec42e1847f00ea 0x5c03485b30062) (w 0xb3c42f80048037 0x20bc1f58b97017a 0x101c1fb833302b6 0xf4c46389f7010e)) (q (w 0x297403484af0bfa 0x5c01885c30762 0x165401d40758222 0x1d603a8706810f) (w 0x1d439e80870e9d 0x1c5c5cd871e80eb 0x6e00d80750e3a 0x15c02e81f900e1)))) (q (q (q (w 0x2f41b78005073a 0x2fc07b80f90ee6 0x170c18083eb0a4e 0xec400d85270eb6) (w 0x20ba00dc0170062 0x101c20e896b1732 0x41c4fb847907ee 0x16cc2fe83d310ba)) (q (w 0x29740348381002e 0x170c00b83b10062 0x5e43c282c280af 0xa8c11e8203022a) (w 0x13c081888e80bb 0xec42e180570db2 0x1a400d805d002e 0x2b9c3a740578062))) (q (q (w 0x17402b86dd0e7a 0x5c018801b00c6 0x145411a401b80d2 0x16cc1d883ed0de6) (w 0x5c01880690036 0xc607f87168037 0x3b202bc0e90e1d 0x176383801b07e2)) (q (w 0x15142f785210599 0x5ec26a852b0e32 0x20bc1fa85cb16fa 0xdc41b980ab040e) (w 0x2d7c5c389270da6 0x41c20f8ae70a96 0x3fc38d871f0b2a 0x14cc2fe83d30062)))))) (q (q (q (q (q (w 0x5c00d830d01d2 0x8fc304403180ba 0x170c01882050c3e 0x1c02018c05d0036) (w 0x22f401d40638076 0x170c41481830896 0x6c07482bd0a36 0x1fc41cf4069802e)) (q (w 0x2d7c5c3837106e6 0x1c64083841f0a96 0x19741e9870f00d2 0x170c41481830896) (w 0xf5c06a82bd0a36 0x6c074805d0062 0x732018c707002e 0xf5c00e405d81ee))) (q (q (w 0x18741d583c500ba 0x5c2e1801b0062 0x762d7867c8037 0xe0438081110a15) (w 0xec42e1870d01ca 0x1c1c018c01b002e 0x238a02ec70707e2 0x172034c053043a)) (q (w 0x1c1c1f8801700ae 0x5c02b803080bb 0xc45cd870c8063 0x1c632d813280af) (w 0x1b42031c59500c5 0x1824140820915ce 0xc402e80630b86 0x23b2018c70700ae)))) (q (q (q (w 0x14c43c4057890a 0xeac05a801b00bb 0x20d2031c0170062 0x21742d982ef17e6) (w 0x170c04b86f300c6 0xc400b83b107da 0x27da00dc4690036 0x10643964031935e)) (q (w 0x164405486e680c7 0x110c4d882c70cb2 0x1dfa006c045001a 0x1d623b83730626) (w 0x166c1e9800d01e5 0x1d405380d1082a 0x18c4d28726801b 0x12c0228415001a))) (q (q (w 0x166c00d809f01a2 0xe3c192400d8e06 0x1d65ec856480c7 0x21e30087fd0c0d) (w 0x12006c1070019 0x974252408980fa 0x2743068324811b 0xc8a04ec6230f2a)) (q (w 0x23041c883250dd6 0x7b460340a989fe 0xbcc17c83868157 0x2fe00a82e0817b) (w 0xf2a06ac5c514b9 0x1de2070c44f08aa 0xb444c440e585ae 0xefc1e185e3074a))))) (q (q (q (q (w 0x10c4070809c81d3 0x51c02040eb87da 0x5240d781688083 0x3c63fc870281db) (w 0x3d622a86af01c1 0x3e60b8877502ed 0x3fe381837d0e11 0x147410680bf00f1)) (q (w 0x109c34d868d0dde 0x284c091851c80f3 0x109c18e805d80ba 0x4a414841238826) (w 0x1b345048a150146 0x49e33f86850b42 0x2212096c3d50199 0x4ce2228a090d9a))) (q (q (w 0x23624785af0119 0x60a09cc07b0305 0x7dc28040d781ae 0x27fa0a1c177094a) (w 0x225a0a4c8f70396 0x77c2838289185e 0x1e4c0e18a4c82b7 0x297a0b1c711052a)) (q (w 0x12da0bac9eb0b12 0x1ed425341798366 0xf9409b84f106e2 0x152c018413785ea) (w 0x6260c48c448063 0x33418c80290175 0x8342b385910882 0x192c1c0859b0446)))) (q (q (q (w 0x43c0f28be08317 0x24c2c88b7111a2 0x1e7c0f486970316 0x19d431d88850cee) (w 0x62e2da866f0ce6 0x125c30281e50a85 0x19e41c082ff11da 0x1c3a0cbc6350d2a)) (q (w 0x65c3f44085810a 0x88c04982210022 0xfe41d741978b36 0x4c432b848d0aea) (w 0xfe432841a78b36 0x12542a1857503ca 0xb430282d3092e 0x65c02288d10632))) (q (q (w 0x88c0088093034e 0x174410585650442 0x16d42cd83810316 0x14342218600832f) (w 0x2d8420d8126834f 0x65c2208b5b010a 0x16d40c585d1034e 0xa5c18e41978702)) (q (w 0x88400886410fd2 0x462cd82230126 0x114468849717c5 0x15b42e482210022) (w 0x206c0ce843d0886 0x16d40cb850f0bee 0x2cb20cbc3810b36 0x65e1c0819718c2)))))))) (q (q (q (q (q (q (q (w 0xc633981070061 0x69e025801511a1 0x6be02280290631 0x65c27e82610061) (w 0xbfa0d8c50f0702 0x4c419886570d26 0x125c37041b391ee 0x8940d381b3052e)) (q (w 0x206c21e84430ada 0x13f404280310bee 0x16d41bf819d0702 0x206c442419d8b36) (w 0xdfc0ce85c90efa 0x65c27e85b50362 0x65e386809f0702 0x3be4f3843901dd))) (q (q (w 0x65e3888251032d 0x67617c80450631 0x21345b1843d0021 0x224c0c585d10416) (w 0xe040ce8507170a 0x441bf80308023 0xe042838893170a 0x1c44128870d0b6e)) (q (w 0xb2a008c707032e 0x21bc13e82850536 0x4658580108063 0x1acc47680e30135) (w 0x166c0d785f701ca 0x27c066811f0b6a 0x30fc5a6409b80a6 0x4438340e5813e)))) (q (q (q (w 0x22140e58b7a8023 0x4a403284130f3a 0xd8413b84090f5e 0xcbc41685b5013e) (w 0x1962cd80530b92 0x247a06dc38501b5 0x10ca0c5c1cb16f6 0xfc4008870f0036)) (q (w 0x65e00d87048023 0x197a008c0110e0d 0x10220cec2f106ea 0x104c03c41238246) (w 0x171438541a78812 0x23c450870e835f 0xfb450580b50196 0x189c0eb86d08363))) (q (q (w 0xc1c04441b387da 0x114025870b11da 0x2ce404780d10196 0x6bc0d8870f1142) (w 0x6cc1678a188113 0x116404b41b195e2 0x2bc4167831505de 0x25e00881af0e1e)) (q (w 0xdc4387843116cd 0x2240808011012e 0x13ec14d40898022 0xb241ef80f1012f) (w 0x3cc4768259074e 0x34402580450196 0x1b4408d8203014e 0xd340538c410c4e))))) (q (q (q (q (w 0x1c0c05380d1008a 0x1c0438780110b36 0xc92078c0250112 0x974045806f0d3a) (w 0x392037c5a9091e 0x101c06c41bb8fe6 0xc941a584550906 0x1bc251808b09f2)) (q (w 0x6ec2d4848f04ba 0x1c0c31380a70e16 0x1c3c0d781010b36 0x3c408280110e02) (w 0x1c02037c7050112 0xc436840898362 0x1c04313800f042a 0x440448703035e))) (q (q (w 0x282a007c06f0e0a 0x3343f680b505de 0x2284578808f059e 0x2262e2805307da) (w 0x3c0ef810500d1 0xd4c37c400f80de 0xb442cd865f0136 0x1a605388e301ca)) (q (w 0x23e2037c1490c9d 0x1be403a806f0822 0x394168806906ea 0x238c2da859b023e) (w 0x3c3874069814e 0x27c13b80f2801f 0x91c5d6830480df 0x20540cc8885186e)))) (q (q (q (w 0x102409484dd0826 0x16d42cd809f0f5e 0x1d62e4882d0b92 0x1bc082871108da) (w 0xd545538c3680df 0x1a3c17b85370cea 0x1f744a486430ed6 0x20b4135818f13c6)) (q (w 0x1bc007408b8b92 0x1f4059400f8022 0x114025870f11da 0x1be04f8a2f01a2) (w 0xdd41bd80730f4d 0x16dc44981a90f8a 0xd945818b2680e7 0x31042838261004a))) (q (q (w 0x34402285b701e6 0x1c0c05380f30312 0x141c236807300de 0x156c411821e804b) (w 0x26e0c4809f00df 0x3c00880250e09 0x1c3c0d98700804b 0x159459f821e8167)) (q (w 0x158c1ba836481e3 0xb5407880e306fe 0x2cc38180e505ae 0x16dc2cd81a5020a) (w 0x39623680730a0e 0x3c6259888b0969 0x15a452582ab0ebd 0x3920a4c0f10ae2)))))) (q (q (q (q (q (w 0x26e283809b013e 0x141c2db8b730291 0xbe425f853481cb 0x28c04980c70c7a) (w 0x19cc34780e5014e 0x31e28385b716e6 0x3c008809b0e09 0x6240374025804a)) (q (w 0x96012871080df 0x221444983110df9 0x4a406880f304d6 0x20b453685b70b36) (w 0x1a4418c409b8b92 0xc1405e835101cb 0x166c2e48b95110e 0x29c283857b09ae))) (q (q (w 0x23b406740bd8126 0x224c37e82f90622 0x2f425e8263110a 0x29c05180930116) (w 0x29b42db859b0136 0x22e2e4882d110e 0x20b42db86cb018d 0x1c4403a808b0b92)) (q (w 0x3c008846d004a 0xbe40a584b8804b 0x494034870280eb 0x11b40d2811f0166) (w 0x141c03740698e0a 0x225c1bd8ab080df 0x1b9c03481df1506 0x19d42b086b90176)))) (q (q (q (w 0x1bc359837f0ce6 0x1d4029859b019a 0x11b403985b70a0e 0x1c14450870280d3) (w 0x1a404780a70e1e 0x9400780110e22 0x3c0328710801f 0x214007c197004a)) (q (w 0x1a1c0038752804b 0x56c581406587a6 0x1f14301837f110a 0xbf42b885691496) (w 0xd74210806f112a 0x94032850717da 0x3c2dc801108da 0x1e42c8812c804b))) (q (q (w 0x1374106869b024e 0x1dac33089250446 0xd7402d85b90b36 0x4a43f1813304ee) (w 0x6e2032c7110b36 0x196032853909ae 0x194034c19d0245 0x14d2012c00f004a)) (q (w 0x27c012406581fa 0x1be3c68042804b 0x92026c6210099 0x1b42037c00f00de) (w 0xa8c0334079834a 0x1c2c38485c108be 0x1bc436084d70c42 0x3c0378043000e))))) (q (q (q (q (w 0x1c22008c011004a 0x1c6a033c70b011a 0x6e438c408b8372 0x179426a808b011a) (w 0x87c2b6811d0d8e 0x22e2cd82770446 0x24e2cd8bf90445 0x10c00780110115)) (q (w 0x1a404f806f004a 0x58a008c06f001e 0xdc3804025816a 0x10e0618064806f) (w 0x15c426b89fd034d 0x16e404f86ef0126 0x3c13b82f500b6 0x3e386801100de))) (q (q (w 0x216432786fd0f05 0x92c14f86c90fc6 0x166c09482f50b6e 0xdd42304011813e) (w 0x3c2032c53d0a7e 0x18c100406980e6 0x267c4e5829b085a 0x18e31285ab022a)) (q (w 0x1be087838301dd 0x229415c81530d11 0x18941ca80630062 0x1b4401b83d7040a) (w 0x1c2c04f800d006a 0x3c38387050e1e 0x1e42508036801b 0xf0a018c3ed0862)))) (q (q (q (w 0x68c20380210fe6 0x2fbc0188703014e 0x11b4382870f0e16 0x360078533001a) (w 0x86382801b0e21 0xc9201ac98f019d 0x21400640378b0a 0x51c177888c801b)) (q (w 0x47416781670fda 0x16a427682db17ea 0x2c2c383406380a6 0x18c07f408b801a) (w 0x1c2c04587050112 0x214387800d001e 0x15da01cc039001b 0x3438086290232))) (q (q (w 0xe43828249001e 0x216314811880c7 0x22143c185ff0475 0x166c2da87e30252) (w 0x1dac203806a8113 0x1b3421c827700f2 0x1c04314809f0112 0x3400785330072)) (q (w 0x1ba006c24900c6 0x1343804063809e 0x1c4403cc51b00df 0x3400780390e16) (w 0x93c07d400d8492 0xc3c49987388073 0x16dc245866513aa 0x19644d788e68113))))))) (q (q (q (q (q (w 0x1b9c04481310cb6 0x9cc13088ed10b2 0x34407980450096 0x27c518854b11fa) (w 0x3c299859b020e 0x362044c707001a 0x68c2038c250696 0x1a640188703014e)) (q (w 0x224382870f001e 0xfb4218809c8063 0xc601880208113 0x132a045c70707e2) (w 0xfd45be84d5182a 0x8ec34f85110892 0x166c44286730f06 0x26e23685c90b6e))) (q (q (w 0x1e0c5d285710ddd 0x18a42db809b0a26 0x8143f1859b0252 0x34007808b013e) (w 0x92401087010062 0x443c687028063 0x10cc387401180b6 0x1a3c02285348117)) (q (w 0x11632b865b0c62 0x12dc43f802b0431 0x8942b8857315b2 0xbd42db859b0262) (w 0x2b6410c84b68057 0x87c11282750ae2 0x40258317002a 0x166c09482f50b6e)))) (q (q (q (w 0x9d43e680928003 0x43400080450056 0x16c17a859b0252 0x44299860b15ae) (w 0xd640bc84c08003 0x21fc421856f0752 0x2b5c17a85b70bf6 0x10c25683ee8057)) (q (w 0x4051802b0172 0xbd42db85330022 0x34007803100b6 0x462e784488003) (w 0x1a7c0b484b107f9 0x9844ce893f110a 0xbcc58585b7034a 0x47c2cd82f90d66))) (q (q (w 0x180a018c05301da 0x210425880870022 0x301415582ad0d3e 0xbe417986b30062) (w 0x47c47185b70b36 0x46585805301da 0x1acc52585710f81 0x2fa018c5b70b36)) (q (w 0x24340238bb10132 0x2674071893f0d1e 0x238c2cd81a504c2 0x14c066811f0062) (w 0x4943f6865f0652 0x44029811f01da 0x3c29980210492 0x4604f8001001a))))) (q (q (q (w 0xa7c22085eb0d45 0xca419b80530a66 0x16dc32f810902c2 0x1ae2018c59b05ea) (w 0x182c21d80e700ba 0x1aa408f85330b36 0x238c08f8471024a 0x4240b08329066e)) (q (w 0x166c17a85b70cbe 0x134c02140458062 0xc401580450146 0x16c32f81090652) (w 0x400882f502c2 0x60078533001a 0x23f44d7874b0d2d 0x3e085800d8a96))) (w 0x1874184803f100d 0xae0cf80ca8023 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,53),(1,1026874047126208553),(3,16980287575),(4,32987496529925),(5,2576168112700791787168167268515856),(6,222659628245024),(7,222659628245057),(8,77077913371533560996610089),(11,2089172),(13,2089175),(14,8449581681490282053765),(15,72544072604080680148041768),(16,1032278),(18,77380107928443270072352791),(19,55531041775623),(20,4764893191),(21,2147647495),(23,77380587534781988810170556),(26,3173146243046098141188),(27,8892371100950639321294),(28,77380587593330981109792808),(29,68727262158913),(30,9076798002144061571207),(32,6789140436404723310601),(33,30226355602175407979405316),(36,1842190506491453472),(38,140203706294465),(40,9076879075176844959761),(42,79723788034088),(43,3173015638657240023044),(44,6457112606110146134056),(47,62871669612198455084646532),(49,1108003719926784017),(50,34156213174247733166874682),(51,8707822559678337679400),(52,1416266119769092477456059806840485764441407528),(53,9445818456959444811921),(54,9003056068993060733037),(55,140203706294336),(56,14905419600110310170628),(57,38387970074258145450573871),(58,531485236081795079),(59,8154397735417671721012),(60,1148550411634614336),(61,7674624745369370665000),(66,1085491219684565185),(68,9335137992517187461333),(69,1753212),(70,8707903660213207859240),(72,1787976883573620757),(74,3726625146245413765160),(75,1139541013222138047),(82,74357940935341591244529716),(84,9408924968811891458263),(85,6457081081462711713832),(86,14905541222040670273580),(87,117107988783156),(88,117107988668468),(95,11953940565911115702309),(96,572010484829167637),(98,1085494519158989007),(100,80274080735272),(106,1040453574143393927),(107,120408201592987),(109,125901665017873),(112,8449622218285445210325),(114,279804675344778587478554099730),(116,20771662175346898744834332917133312020),(117,9335137994716412043477),(118,572013780679335944),(120,292187098531859811015072251944),(122,8449622218285310992597),(124,70126183868681498664402984),(134,4649142518107792515159),(137,4686035998007196393489),(144,454899299512557576),(149,633902378396466153429483135184),(154,95118829191208),(155,633898146455067151786696171560),(156,62871005592470442862485544),(157,125905154768936),(158,1040457422299242536),(159,125905692565556),(160,70126147164364874680680500),(161,2810226050486519311394213959276384946062688296),(162,563012082607071297),(166,563012083211083824),(168,96218475716648),(170,127004801294376),(171,906210496653208166023113195598),(172,72846230033291969760231464),(174,131957033582633),(175,1085491218207932468),(176,56630687858729),(178,2271877492634384626566694634569744),(182,48362382970945264964976748),(183,6789194543930004275240),(184,8560118009300832780328),(185,8560081975006121230376),(186,77380587593332633129156772),(187,8560118009300698333224),(189,563017031415988269),(190,1135039063399112893),(192,9408924968811555815614),(195,522473088689250349),(197,38387896309805343018655752),(198,314474553264204536229772492861),(202,1139534413736378420),(206,62128246087721),(208,5704785961),(212,572025328839942191),(213,631422266265797937140041416744),(215,16577650790),(216,9335065929424987234417),(218,604182749403052672253066592404),(219,77380661308229890432180276),(222,8892362092100639424552),(234,37783433390953445378367496),(236,68723839180817),(241,62129655259153),(243,68726725247036),(245,106114751782952),(247,132503030849576),(249,1139543212245393585),(250,4685981960860659916841),(254,77379554359468629777588276),(258,132504104607784),(259,132503030603816),(263,73752924623181822760280149),(264,12550823988),(265,12013690932),(278,6778789973),(280,846777896022474804),(281,9002857885867223318580),(283,9002839868169239298100),(284,7859159749997756579892),(285,572025880072405054),(286,106115287646248),(288,1139543209829400736),(289,8560320691626237272116),(291,572024230804594735),(294,70126146885093315647807548),(295,132506789388328),(297,15053106167432971141196),(298,9076897086833086128283),(301,35062243352582663004487700),(302,128108608659496),(307,1753300),(311,584377824689692690899568074804),(317,1099004210743418897),(319,37480722248663321169739820),(329,574473395282612384192801513524),(330,12953575550),(332,567488191557648428),(333,12953575596),(335,69825901322327),(338,38386604799000265638330372),(345,35667112162810045340704800),(352,572019281996005446),(354,77378373754336014173110312),(358,1031444175731146949),(371,1031444175261311109),(381,1324114921604702248),(382,60480052453383),(386,3542202753600629358668),(397,454910296910757896),(398,224306412503116),(400,531481387455864900),(413,314474552710833739215743172652),(415,76473450452709699157786676),(417,14228693133),(420,50583239294995),(422,76472860120817759626100742),(426,69827377619015),(430,69826572378191),(438,35062243352584312406147092),(443,88860106489297750485958662),(454,68727060734029),(457,8523368657784918827031),(465,4685909891720541642772),(469,1148541614467752086),(473,117112150016204),(474,74357239914028594649202823),(475,1040453574210543748),(477,138552692973661),(482,9445818456958974992544),(487,574460400068223070638363279400),(488,16107962580),(491,132506789404712),(495,1153060608667254972),(497,999917878962077846),(511,30829121195326570865147908),(528,572019281996038231),(533,77380587539269643975254068),(538,69827377897573),(543,53332153065504),(547,14227873885),(549,1085494519158644788),(561,572019280385155113),(562,138554572800144),(563,9076838533990616522902),(565,1153061708514320556),(574,314474553079719074496963362862),(575,139103053717710),(590,172882718291113903405501771609604192616454),(591,35738289020960),(609,572025879535558743),(611,9408924972111030395086),(614,8560320698773867495464),(620,4612104896077579534380),(621,572019281996062765),(624,68725986926624),(626,563017030409134125),(628,2751725573),(631,8892375604549931081892),(635,47831507533831),(641,5192928284126082183797983338430668),(650,8523409190731657134287),(655,8892393618947298459688),(662,59927746158624),(675,9076811514592278274198),(677,6510190624),(701,572025879736991852),(702,6510256169),(703,1153060608666992819),(710,5192923329040419722055532677595176),(712,26642366473),(723,8214690364031415881901383115702304),(726,16980549684),(728,16443547700),(729,16443416628),(758,626470506219318860588716105780),(762,9076883578784056729640),(773,1015895),(797,213858904293420),(798,222652312633348),(799,14905541230836763181088),(801,4686036009551196028975),(807,3320765255823988736044),(809,12953329760),(810,3350811),(815,5369282601),(816,69827377856572),(820,3350823),(822,213861052039244),(824,216060075294796),(843,222657145061452),(845,217709342736460),(848,62126769553449),(849,33853465129440271045066768),(851,633893310382813222772029071380),(852,4649011904371877331020),(853,8389304380),(854,68727060570153),(856,959370085729984564),(861,69827377152008),(862,68726255362056),(866,563017031214538822),(867,563017031214735420),(868,69827377602630),(869,4686036009553746206767),(870,572025878461734959),(874,959370087072161844),(882,4787215711312250152694669764755508),(885,1148550411634614491),(892,287231106839147705184037732372),(893,69827377242133),(894,531481385576685615),(929,572025878663061551),(930,53332153065480),(946,222105711386670),(947,4612235521360111845453),(949,69827377725500),(952,69827377766487),(957,5704392712),(962,106115557081140),(963,1153061708514443439),(964,139101174472756),(971,5192923329947298464133601450786961),(972,5704589329),(980,55531042119757),(985,33854018585810625662386222),(989,31131979875570177766735876),(990,139100905914420),(993,563012082606768164),(996,69827377856604),(997,522471988305362964),(1002,131956697178221),(1003,62128917282848),(1007,4612235521361185349677),(1011,1067421839351775324),(1014,4698177577),(1015,38085258954455229361668140),(1017,15301517381),(1021,62128917102633),(1028,68725651431484),(1033,1819479540909793286),(1035,53332622876704),(1039,38387564164811084083363872),(1045,9076811516241478590614),(1048,1022420481855488052),(1050,9002984003701568995476),(1052,8389140528),(1055,9445818464106941358256),(1056,3221561382),(1059,9408924951217289035828),(1060,7583875089),(1061,544758000333941088812128059444),(1062,572024230469492830),(1069,8117540287063797047348),(1073,1112492474402897972),(1078,6788964824610383765556),(1080,69827377618952),(1082,69827377741886),(1083,69827377856589),(1086,9445872513900143747260),(1088,9076843046387410083975),(1090,288265014660677676),(1091,572025879736934494),(1096,62129655119889),(1097,572019281995890735),(1098,531485236082171942),(1099,572019282331623472),(1104,1139534415213011092),(1108,16911966269),(1118,16913301621),(1126,3136320334185749331972),(1127,6778749013),(1137,2751725588),(1142,387322213545590788),(1146,563013731270271035),(1150,69825498669088),(1155,35737148137504),(1161,27179261958),(1163,55531042111529),(1166,4686022498754461556768),(1168,2751725590),(1171,68727262117947),(1176,68726255132717),(1181,9445872508951535780027),(1185,13429788193594314162225),(1188,572025876515348512),(1197,33853944789819433645621292),(1199,563009333827764284),(1212,55528558764037),(1215,106114751266832),(1220,33853944789827131569438764),(1222,68725584339004),(1231,9445818439365111021713),(1232,999917878961684551),(1241,1080987069898653895),(1257,8389304402),(1275,62128917299232),(1292,7583858705),(1294,8389435477),(1307,9445881516150320775343),(1308,77380661375799826956157078),(1312,9445881521099398504670),(1313,53330676531260),(1314,68723839320096),(1327,9335137996365948010660),(1333,8389140542),(1334,572025879736934462),(1336,91818885718148),(1340,9408852908469007302810),(1343,1135039063399170237),(1345,508967236401635369),(1359,3763397025106856566790),(1370,4362256404),(1382,53330676514864),(1387,6912925715),(1389,60480052568151),(1394,88255274414892394825711620),(1395,8389402641),(1396,2080887),(1400,1139534415213011140),(1401,999917878961823879),(1402,999917878961578119),(1414,17047535735),(1431,180241),(1434,53330676531248),(1436,1139534415213011077),(1442,1153061708313141311),(1454,34156176249234388490338350),(1455,8389402704),(1462,454917444138770437),(1463,463926292795170823),(1465,572022031244599355),(1466,572019280452378672),(1468,5369266217),(1474,62129789599789),(1475,8389402718),(1476,1179657),(1478,62128917159968),(1482,4612235521361185718349),(1483,6375989316),(1484,13221224527),(1485,8389533793),(1486,1819524072808636460),(1493,47831507435527),(1495,29319956398884815936757792),(1500,55531042127892),(1501,28715419661567706661961732),(1502,10847144905045612494854),(1504,563013732343971899),(1511,563013732344012859),(1546,132506252427473),(1554,139103322218702),(1564,68727664771132),(1581,571992889958408224),(1583,9335083949870810767524)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755658 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xc63a4801b0e61 0xfe39a801b0ea1 0x222022c44304b5 0x5c396404788b2) (w 0x17620d825280b7 0x2902043c6a907b5 0x131c1c5845b0256 0x187428140898c3a)) (q (w 0x26600080a48127 0x17d40de82cd0306 0x1714247844b018a 0x10a04dc0010b62) (w 0x238c17a80cf0026 0x12009c05302c2 0x29fc0a186d51102 0x23409e84cd0682))) (q (q (w 0x16c42e2848f04ba 0x10e000823d0276 0xe5c0358077133d 0x1de312858c80d7) (w 0x42fc83c90471 0x54402a8158813b 0xd202ac00103de 0x19542c880d30012)) (q (w 0x152c47e831d0d36 0x1c040828a43051a 0xc8402a800500fa 0x8438380630da2) (w 0x9643c487bd0e16 0x122416782e9013a 0x2c342c185890b1e 0x93c04d8a5f0a3e)))) (q (q (q (w 0x1c2d880eb09da 0x400d83b10276 0x73c007863e8013 0xe040888477103e) (w 0xc1202ac70d006b 0xb345cb837b07ea 0xbbc18182c1062a 0x2d41da83e3035e)) (q (w 0xb3c1718ab5000a 0x2bc404780af01c2 0x228459c843107da 0x841d880550e0e) (w 0x156000870d000e 0x17c21c89b307d5 0x1844fb80c9016a 0x1b440658005022a))) (q (q (w 0x18c04780b1020e 0x20c4431823118be 0x1e2411e87070d62 0x1c3402a87010362) (w 0x4ec38783b10012 0x2b2004c08b0002 0x316c00789070eca 0x1b4202fc0090222)) (q (w 0x60c2928555071e 0x11fc03186e5027e 0x15fc1ef85810b12 0x7cc3c4893b10fa) (w 0x427683b10c4a 0x18402f870080c3 0x17e00d87110e1e 0x196c03f805715c9))))) (q (q (q (q (w 0x13a400688e31242 0x14c0038493020e 0xd4c5dd40578002 0x24844fb87d7005a) (w 0x41c274854b11c6 0x17c02b803f0ff6 0x26004870f000e 0x1c3c00480eb0e0d)) (q (w 0xfe02a8700805b 0xfc38381b10e19 0x22c016870f0012 0xb600080768013) (w 0x119a00ec0b10039 0x93c0ba403f8b8a 0x156000813b0c46 0x3e40bb811b00b1))) (q (q (w 0x18a41e2824302e2 0x4ec04d824f040a 0x57a02bc001047a 0x114c01b40598002) (w 0x5f4254403788ba 0x177c2d8825d011a 0x17e000813b0012 0x218c0b781eb0f09)) (q (w 0x401e8af515e6 0x84c0578236807b 0x18e364816480c3 0x1b4a00ec0010039) (w 0x5cc1e780c9047a 0x28640bf819b02aa 0x1ac416785010282 0x23402f84cd0682)))) (q (q (q (w 0x242ef848f04ba 0x17e00085330276 0x2622030c00100c1 0x1f240bd8077865a) (w 0x247420f8b5f11fa 0x3d203ec5c90b2a 0x1fe1f6882b0a8e 0x2de2046c4dd10ed)) (q (w 0x18840db409d8a76 0xbec3d9409f8002 0x1d0c02e840b0cd2 0x130c3b38475087e) (w 0x1762e485950882 0x107c08387d700f9 0x2424980210b6a 0x27dc02e407d8e0e))) (q (q (w 0x454423405d8882 0x28e38686d10e22 0x1f5c1c1805d047a 0x107c5af81070e02) (w 0x242ca807d0076 0x2eba01dc0010e0e 0x2d7c0838b8706f2 0x1f402ec0530e8a)) (q (w 0xee00487070076 0x1984213852d12b5 0x22a403ec9490ed6 0x1c2c38086cb020a) (w 0x124c386809b00ae 0x2438285b50bbe 0x45c24040578042 0x22a43b5840708b2)))))) (q (q (q (q (q (w 0x177c38084650c56 0x10e401e409b8bfa 0x1843858005109a 0x14cc04d823d0086) (w 0x4ec2ef85b100ae 0xfb400e83b10b92 0x84004803b0e0a 0x91c03e401d8002)) (q (w 0x177c41c81051152 0x1201ec5c90b72 0x5dc0b882430066 0x1c0411e820500c2) (w 0x124c299824f007a 0x409d80090b62 0x1dac209847c8067 0x41445481cf1292))) (q (q (w 0x10e04685df1072 0x1bf417e88131129 0xbd453685070d2e 0x10c02f870b053e) (w 0xcc386835d011a 0x29e2019c0090b72 0x28dc1d9842901ae 0xa2c22f846b0356)) (q (w 0x2441c8a6b038e 0x1c2c09b813b09de 0x1c4430e824f0112 0x29c2021c0010066) (w 0x27c0bb81710486 0x10c380823d040a 0xcc388813b049e 0x14ec07240438002)))) (q (q (q (w 0x23d45e786c50826 0xbd456b82990b9a 0x20e40e781db14d6 0x2f3c14c40578b2a) (w 0x73c02b806709aa 0xee441c8a6b03b6 0x2cbc36840578b2a 0x8f4310809f004a)) (q (w 0x1c3402b870100be 0x124c01987110086 0x7400080090276 0x109c4ad401d8076) (w 0x7244a4876b0cc2 0x20e408288a903a6 0x21438040258bbe 0x242498533004a))) (q (q (w 0x2212012c7050042 0xc1426f8413124e 0x29b4283884d0af6 0xce04685c90b2a) (w 0x6bc03f80b50d75 0x26c0c582a90066 0x14c43880250e1a 0x1c142e485b507da)) (q (w 0xec23680090042 0x40c0314025803a 0x21c400982f5053e 0x1c41ff403380a6) (w 0x13a427b80b71226 0x40c59781d511c6 0x10e00080530b2a 0xa6c021806b0da1))))) (q (q (q (q (w 0xcc385844b006e 0x172401e87010c52 0x2423683b90926 0x267a019c0010a66) (w 0x1c0436882950f0a 0x1c2c00981050206 0x1874008845f0f0e 0xee424980330e22)) (q (w 0x1b2008c00107a6 0x574167857b0912 0x12bc0b085070842 0x238a009c0010b62) (w 0x2fc04e40338122 0x2eac0a78bbd1082 0x9945e080330df6 0x1a6c23e86670d16))) (q (q (w 0x2340ce86970cda 0x16542dc85c90316 0x5ec442403380a6 0x104c11d8037924e) (w 0x62c0098033088a 0x14c1dc84930b92 0xec008870d0d5a 0x742ca80250b72)) (q (w 0x137404340138012 0x30e40f388090b96 0x33406780dd01be 0x18840fe8a39016a) (w 0x4c388829508be 0x1ab43688701022a 0x44386827b033a 0xec23685b100a6)))) (q (q (q (w 0x2401285b9003a 0x2b9c05140098002 0x4600087711736 0x412682930f91) (w 0x7600484468027 0x11e422180a106d9 0x842cc801d08ea 0x3041d1401d8e06)) (q (w 0x9600b87030e22 0x2401281110039 0x11e421e8076803b 0x64c083891d08ea) (w 0xeec2e4876b0f92 0x14cc57484930e1e 0x9600480170e22 0x9419f857d0275))) (q (q (w 0x7400487030e02 0x2e34022401d8002 0x111c0508107102e 0x1c0c388870d0b32) (w 0x760048017003a 0x42cf87e704dd 0xce0008232804b 0x2c201dc001015d)) (q (w 0x4097403d8002 0x11600085ac8087 0x16c202bc0010b65 0x4108405f8002) (w 0x18e000813e80c3 0x1e12033c0010f11 0x43de406b8002 0x1c6000883080db))))))) (q (q (q (q (q (q (w 0x212a001c0010005 0x442d40778002 0x1fe000886c80fb 0x652042c0010da9) (w 0x419f40878002 0x23600085ec8113 0x4ea048c0010999 0x4215409b8002)) (q (w 0x28e000823c813b 0x252052c0010269 0x416240958002 0x6000801e814f) (w 0x284212817b01d1 0x23200fc05310e2 0x15401c8c250716 0xe6127809b0c46))) (q (q (w 0x9202ac0a300b1 0x96207898d04b2 0x193a009c4250025 0x13e02781d910e2) (w 0x93c01c80130e1d 0x1c3400487030136 0x1c0a009c01d0e0e 0xe600980090342)) (q (w 0x1dec14d899f0da1 0x224033805300c6 0x18a400487030e1e 0x74383870d0e02) (w 0x18c2e4801e80c7 0x124c2cc80390026 0x1c42009c0090e06 0x4e0048013002e)))) (q (q (q (w 0xb3c203809d0f2d 0x19c02f83c1077e 0x964038401f822a 0xe602f898d041e) (w 0x1a5a031c37516e9 0x122410784ab1732 0x1f7c26a8b9d01e2 0x1b2c4438b950af6)) (q (w 0x26c02f85c914da 0x4c2838b730b32 0x2400b8ae90e06 0x1945c2827e80e3) (w 0xf0421184110626 0x12c47683a70692 0x41455a802b01a2 0x2dcc03880730142))) (q (q (w 0x4c2cc84930a0e 0x2400b8ae90e06 0xae00e83d30042 0xb9c1b880990271) (w 0x12ec1778301062a 0x45c055816d0a0a 0x78c17586d10032 0x13541a082cf0686)) (q (w 0x123c12e84a50122 0x17c015870b035e 0x1c1c00480130136 0x10425c4019803a) (w 0xc141aa887100c6 0x221c1c680390a0e 0x21c000870f0e16 0x8400c87010146))))) (q (q (q (q (w 0x14cc04d801715d2 0x1c1c00487030026 0x92000c3d3003a 0x644327827f0b9e) (w 0x5ac44b837b023a 0x77c5b984631506 0x57428385bb0926 0x4c0768533095e)) (q (w 0x4004870300a6 0x1e5c04b83de8033 0x19c31380a1069a 0x45c004870300be) (w 0x2632012c01d0e0e 0x21c41828885048a 0x221c1c6857b09be 0x1c04012870f14da))) (q (q (w 0x1d407686d10032 0x741e9859901b6 0x402980090e06 0x8400985070b76) (w 0x684000401987a6 0x1fb2012c0090e06 0xfc1778c250d4e 0x7c05a83a107d6)) (q (w 0x1c0431380a1019a 0x1443688053004a 0x4c2998599035e 0x6438580090e06) (w 0x7438384590002 0x1be41d2818c8033 0xe3405086ab13a6 0x166400c870f10e2)))) (q (q (q (w 0x14c00b8ae90042 0x1c0c00983d30002 0x24133801d0012 0xa3c2d38b9c8003) (w 0x2474089800b056a 0x1724270894909ca 0x126c16c80428013 0x1d9412385690932)) (q (w 0x2cd4158849f1286 0x196c088854b0b2e 0x95412b40138d6e 0x1b40c180610bae) (w 0x122c38581af0bea 0x61456681870912 0xa2c1478b9d0eca 0x24387800f0026))) (q (q (w 0xc384870d0b2e 0x41d880570222 0x1c0438287030b6a 0xf400240098e0e) (w 0xd4004400f8076 0x1c22004c7010e0e 0x243838001045a 0x81431280a68013)) (q (w 0x29414d401380ce 0xdda00cc02d0026 0x35438588930a0e 0x7600087090046) (w 0x74002803d00ed 0x11e4203800d0cce 0x41c4fb83810872 0x19c00c80850e1a)))))) (q (q (q (q (q (w 0x2405183b10e1e 0x1ec002400d8e06 0xb0c385829b01aa 0xde408a80850676) (w 0x96413c826506e2 0x25fc3688439087a 0x2e1c3b58479086a 0x41c20f870915ce)) (q (w 0x1c0c00080a30762 0xc3838009001a 0xca002c7070002 0xa6c05284f50afe) (w 0x11405186250026 0x1fc384400d80ce 0x4e38780010146 0xee4009800d07a1))) (q (q (w 0x163838009000a 0x2db2004c0010005 0x1c1a006c2df0f96 0x1638280050012) (w 0x1dc400240098c16 0x2dc49040058012 0x122c56b849c8013 0x14383401396de)) (q (w 0x660008708800b 0x25200ec0470e05 0x14387801d05aa 0x74387401f8032) (w 0x76002801f0342 0x2c2138413009d 0x20e43b586431292 0x13942ef88a9020a)))) (q (q (q (w 0x2e00c85c90b6a 0x252426c401f803a 0x22a4082876b0c86 0x177c2da805310e2) (w 0x7c00c85c909ca 0x154380401d803a 0x26843f6401f800a 0x20d41e682cf08f6)) (q (w 0x238c067808f016a 0xec41f683c50202 0x18a4381805300ae 0x74002801f0e02) (w 0x46c5c480d0803f 0x1c3c12080a10202 0x1a8a011c7010146 0x1ea43cc88cf0822))) (q (q (w 0xb5402989170636 0x74002846d0046 0x6450e801f0032 0x1f200ec705003e) (w 0xedc28a800f036a 0xec402b845901aa 0x74386401f87da 0x74005860a803b)) (q (w 0x8e051800b8e02 0x8c00280590015 0x1d94004863c8017 0x316c27b84e9054a) (w 0x26005801d020a 0x4a011c60b0039 0x4e00e80190b2e 0xe2406683d50cbd))))) (q (q (q (q (w 0x1a940ab81030df6 0x1a6c33886c30092 0x14236831d0d2e 0x1af443880130b92) (w 0x742de801900a6 0x21d436680368027 0x165c00984450826 0x8c00e85c90032)) (q (w 0x26386800b0012 0x122c26d8b7300d1 0x24002846d0a0e 0x3c1c98ab48017) (w 0x22841d883ed011e 0x1fcc04a400f800a 0x2c385800f0e06 0x42da80190e1e))) (q (q (w 0x20404180cc8017 0x2d741d685cf0aea 0x2424581f50f76 0x9c381400f8b2e) (w 0x3c3858a9f003e 0x48435081a9051a 0x25e402984631082 0x11b400581df0e12)) (q (w 0x42da8009000a 0x2421a87088017 0x1c14005800f8002 0x1c3c05180868017) (w 0x195c02140138e02 0xfb4017401d8c76 0x189c03387050e06 0x7e00087010e1e)))) (q (q (q (w 0x4e002800b0025 0x2ee400680291199 0x1fb418d837b0142 0x7c3f98053122e) (w 0x6400480130b2e 0x3c00080050016 0x2600a801c800b 0x16007860b0009)) (q (w 0x36305800b8042 0xa642e686c70219 0x20e453582b3030e 0x177c24588a9020a) (w 0x16e400c800d0b3a 0x1c42007c0050016 0x81c2a94013800a 0xdc426a83d70a36))) (q (q (w 0x11e40f386d10e1a 0x107c0858ae7028a 0x56000870904e2 0x24a004c00912bd) (w 0x18743758c15107e 0x7600083d70a36 0x1f543e18bcf0011 0x24c40d6801d0e1a)) (q (w 0x9c45228707038e 0x22c08280151072 0x1c45e87090e16 0x4c00b801b0016) (w 0x263808001001e 0x2405180110e1d 0x4c00d8705000e 0x1c1a007c00500b6)))))))) (q (q (q (q (w 0x3c004870d00aa 0x14f4282804c8023 0x135c04f86d7070a 0x1400d80310e5e) (w 0x9945e040158002 0xbd417887ee803b 0x212429e893103a2 0x27c36883851122)) (q (w 0x6426b8707003a 0x28c0458595002a 0x3c009801b0012 0x5a004c0050022) (w 0x2600980090772 0xc003805d0ea5 0x1d040008009000a 0x1743874003800a))) (q (q (w 0x1c143838009000e 0x1402d80030036 0x146c5a28a6a8007 0x1c24045810d0e16) (w 0x1430e801b0e0a 0x3dc0c040018002 0xfb405483c5085e 0x4a003c61d0756)) (q (w 0x1c2a000c0030002 0x64026850515b6 0x1c38280790e02 0x4001801300b6) (w 0x22000c70d000a 0x1e000800d0d5a 0x1ac16440098e02 0x53438581c70a52)))) (q (w 0xa54310850515b6 0x24388806f0ca6 0x4006800b0032 0x14001846d000e) (w 0x5c00940018772 0x2 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h27 h28 h36 h44 h52 h60 h64 h79 h91 h100 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755658 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1224,(R u101 Z2304 101),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u1 Z414 1),Z1537,Z2484,Z3606⟩,⟨Z777,Z1808,(R Z2803 u117 117),(R (R Z4050 u27 27) u91 91)⟩,⟨(R u85 Z1066 85),(R u36 Z2028 36),(R u121 Z2935 121),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1310 u28 28) u154 154),Z2346,Z3300⟩,⟨(R u14 (R u12 Z472 12) 14),Z1588,Z2586,Z3670⟩,⟨Z896,(R u101 Z1891 101),Z2840,Z4078⟩,⟨(R u85 Z1110 85),Z2064,(R u57 Z2953 57),(R u85 Z1110 85)⟩⟩,⟨⟨Z141,(R (R (R Z1445 u76 76) u91 91) u124 124),Z2388,Z3327⟩,⟨(R u12 Z566 12),Z1648,Z2644,Z3823⟩,⟨Z929,(R u101 Z1937 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4140⟩,⟨(R u85 Z1170 85),(R (R Z2141 u44 44) u170 170),(R u121 Z3036 121),(R u85 Z1170 85)⟩⟩,⟨⟨(R u79 Z331 79),(R u14 Z1506 14),Z2420,Z3500⟩,⟨(R u14 Z685 14),(R Z1737 u33 33),Z2769,Z3917⟩,⟨Z992,(R u101 Z1986 101),(R u57 Z2918 57),Z992⟩,⟨Z1201,Z2217,Z3178,Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1228,Z2330,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u65 Z446 65),(R Z1547 u78 78),Z2488,Z3613⟩,⟨(R u14 Z792 14),(R (R Z1813 u97 97) u100 100),Z2812,(R (R Z4057 u27 27) u91 91)⟩,⟨(R u21 Z1078 21),Z2035,(R u121 Z2939 121),(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1315,Z2356,Z3310⟩,⟨(R u14 Z477 14),Z1606,Z2591,Z3752⟩,⟨Z900,(R u37 Z1906 37),Z2850,Z4117⟩,⟨Z1129,(R u57 Z2076 57),(R u121 Z2977 121),Z1129⟩⟩,⟨⟨(R u12 Z155 12),(R u21 Z1461 21),(R Z2404 u15 15),Z3422⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z1656,Z2677,Z3866⟩,⟨Z943,(R u101 Z1941 101),Z2889,Z4147⟩,⟨Z1187,Z2161,(R u57 Z3106 57),Z1187⟩⟩,⟨⟨(R u79 Z343 79),(R u14 Z1512 14),(R u79 Z2427 79),Z3506⟩,⟨(R (R u14 Z692 14) u142 142),Z1758,(R Z2777 u53 53),Z4024⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1997 101),(R u57 Z2923 57),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1206,Z2221,(R (R Z3182 u64 64) u190 190),Z1206⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1268 121),(R u14 Z2336 14),Z3261⟩,⟨(R u14 (R u12 Z460 12) 14),(R (R Z1574 u15 15) u27 27),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3641⟩,⟨(R u12 Z796 12),(R u36 Z1825 36),Z2823,(R (R Z4064 u27 27) u91 91)⟩,⟨(R u21 Z1083 21),Z2051,(R u121 Z2944 121),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1335,Z2367,Z3317⟩,⟨Z505,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2613,Z3765⟩,⟨(R Z906 u17 17),(R u37 Z1911 37),(R Z2856 u117 117),Z4125⟩,⟨(R u21 Z1140 21),(R u121 Z2093 121),(R u121 Z2981 121),(R u21 Z1140 21)⟩⟩,⟨⟨(R u36 Z160 36),(R u85 Z1487 85),Z2411,Z3430⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u36 Z1723 36),(R (R Z2698 u100 100) u124 124),(R (R Z3902 u27 27) u91 91)⟩,⟨Z968,(R u37 Z1961 37),Z2907,Z4164⟩,⟨Z1192,Z2168,(R u57 Z3118 57),Z1192⟩⟩,⟨⟨Z400,(R u14 Z1516 14),Z2444,Z3522⟩,⟨(R u79 Z752 79),(R u36 Z1770 36),Z2792,Z4032⟩,⟨Z1037,Z2011,(R u57 Z2927 57),Z1037⟩,⟨Z1216,(R (R (R Z2274 u76 76) u100 100) u124 124),Z3205,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1288,(R u14 Z2342 14),Z3293⟩,⟨(R u14 Z466 14),(R (R Z1579 u15 15) u27 27),(R (R Z2562 u52 52) u178 178),Z3663⟩,⟨(R u79 Z813 79),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R Z2832 u53 53),Z4071⟩,⟨(R u85 Z1105 85),(R Z2058 u100 100),(R u60 (R u57 Z2949 57) 60),(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1339,Z2382,Z3322⟩,⟨(R u12 Z521 12),Z1633,(R (R Z2619 u52 52) u179 179),Z3817⟩,⟨Z923,(R u101 Z1933 101),Z2869,Z4132⟩,⟨(R u85 Z1157 85),Z2117,(R u60 (R u57 Z3002 57) 60),(R u85 Z1157 85)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1500,(R u79 Z2415 79),Z3491⟩,⟨(R (R Z669 u69 69) u78 78),(R u36 Z1728 36),Z2765,Z3909⟩,⟨(R (R Z983 u81 81) u91 91),(R u37 Z1972 37),Z2911,(R (R Z983 u81 81) u91 91)⟩,⟨Z1196,(R (R Z2192 u44 44) u171 171),(R u121 Z3143 121),Z1196⟩⟩,⟨⟨Z404,(R u14 Z1520 14),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3546⟩,⟨(R u79 Z767 79),(R u36 Z1775 36),Z2796,Z4042⟩,⟨(R u21 Z1044 21),(R u36 Z2022 36),(R u121 Z2931 121),(R u21 Z1044 21)⟩,⟨Z1220,(R u37 Z2281 37),Z3209,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1225,(R u101 Z2322 101),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u1 Z420 1),Z1539,Z2485,Z3608⟩,⟨(R u14 (R u12 Z788 12) 14),Z1809,(R Z2804 u117 117),(R (R Z4054 u27 27) u91 91)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u36 Z2029 36),(R u121 Z2936 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z88,(R (R Z1311 u28 28) u154 154),(R u14 Z2347 14),Z3304⟩,⟨(R u12 Z473 12),(R u79 Z1589 79),Z2588,Z3689⟩,⟨Z897,(R u101 Z1895 101),Z2841,Z4114⟩,⟨(R u85 Z1111 85),(R u57 Z2067 57),(R u57 Z2954 57),(R u85 Z1111 85)⟩⟩,⟨⟨(R u12 Z149 12),Z1447,Z2390,Z3328⟩,⟨(R u12 Z567 12),Z1653,Z2645,Z3824⟩,⟨(R Z930 u81 81),(R u101 Z1938 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4141⟩,⟨(R u85 Z1171 85),(R (R Z2143 u44 44) u170 170),(R u121 Z3037 121),(R u85 Z1171 85)⟩⟩,⟨⟨(R u79 Z334 79),Z1507,(R u79 Z2424 79),Z3501⟩,⟨(R u14 Z687 14),Z1755,Z2770,(R (R Z4018 u27 27) u91 91)⟩,⟨Z1001,(R u101 Z1987 101),(R u57 Z2919 57),Z1001⟩,⟨Z1202,Z2218,(R (R Z3179 u64 64) u190 190),Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1242 57),Z2332,Z3258⟩,⟨(R u65 Z449 65),Z1553,(R u57 Z2490 57),Z3632⟩,⟨(R u14 Z793 14),(R (R Z1814 u97 97) u100 100),Z2813,(R (R Z4058 u27 27) u91 91)⟩,⟨(R u21 Z1080 21),Z2045,(R u121 Z2940 121),(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1325,Z2358,(R Z3312 u124 124)⟩,⟨(R u14 Z478 14),Z1609,Z2592,Z3754⟩,⟨Z901,(R u37 Z1907 37),Z2851,Z4122⟩,⟨(R u21 Z1130 21),(R u57 Z2080 57),(R u121 Z2978 121),(R u21 Z1130 21)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u85 Z1475 85),(R Z2406 u15 15),Z3425⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1657,Z2680,Z3868⟩,⟨Z946,Z1958,Z2895,Z4150⟩,⟨Z1189,Z2164,(R u57 Z3111 57),Z1189⟩⟩,⟨⟨Z345,Z1513,(R u79 Z2428 79),Z3517⟩,⟨(R (R u14 Z694 14) u142 142),(R (R Z1760 u97 97) u100 100),(R Z2778 u53 53),Z4026⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1998 101),(R u57 Z2924 57),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1213,Z2222,(R (R Z3184 u64 64) u190 190),Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z1271 121),(R u14 Z2339 14),Z3262⟩,⟨(R u12 Z462 12),(R Z1575 u27 27),Z2541,Z3642⟩,⟨Z797,(R u36 Z1831 36),Z2824,Z4068⟩,⟨(R u21 Z1085 21),Z2052,(R u121 Z2945 121),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1336,Z2369,Z3318⟩,⟨(R (R Z506 u76 76) u78 78),(R (R Z1630 u64 64) u160 160),(R (R Z2615 u52 52) u179 179),Z3774⟩,⟨(R Z908 u17 17),(R u37 Z1913 37),Z2859,Z4126⟩,⟨(R u21 Z1142 21),(R u121 Z2096 121),(R u121 Z2982 121),(R u21 Z1142 21)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u85 Z1490 85),(R u79 Z2412 79),Z3445⟩,⟨(R (R Z644 u5 5) u15 15),(R u36 Z1724 36),(R (R Z2699 u100 100) u124 124),Z3903⟩,⟨Z969,(R u37 Z1969 37),Z2908,Z4167⟩,⟨Z1193,Z2170,(R u121 Z3132 121),Z1193⟩⟩,⟨⟨Z401,(R u14 Z1517 14),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3524⟩,⟨(R u79 Z753 79),(R u36 Z1771 36),Z2793,Z4033⟩,⟨Z1038,(R u36 Z2016 36),(R u57 Z2928 57),Z1038⟩,⟨Z1217,(R (R (R Z2275 u76 76) u100 100) u124 124),Z3206,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1293,Z2343,Z3294⟩,⟨Z469,(R u79 Z1582 79),(R (R Z2563 u52 52) u178 178),Z3665⟩,⟨Z823,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2837,Z4072⟩,⟨(R u85 Z1106 85),(R Z2060 u100 100),(R u60 (R u57 Z2950 57) 60),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1340,Z2383,Z3323⟩,⟨(R (R Z538 u15 15) u27 27),Z1637,Z2641,Z3820⟩,⟨Z924,(R u101 Z1934 101),Z2875,Z4133⟩,⟨(R u85 Z1159 85),Z2135,(R u57 Z3010 57),(R u85 Z1159 85)⟩⟩,⟨⟨(R Z270 u5 5),Z1501,Z2416,Z3495⟩,⟨(R u14 Z674 14),Z1729,Z2766,Z3910⟩,⟨(R (R Z988 u81 81) u91 91),(R u37 Z1974 37),(R u57 Z2915 57),(R (R Z988 u81 81) u91 91)⟩,⟨Z1197,(R (R Z2193 u44 44) u171 171),(R u121 Z3144 121),Z1197⟩⟩,⟨⟨Z405,Z1527,Z2465,Z3547⟩,⟨(R u79 Z771 79),Z1782,Z2797,Z4043⟩,⟨(R u21 Z1050 21),(R u36 Z2023 36),(R u121 Z2932 121),(R u21 Z1050 21)⟩,⟨Z1221,(R u37 Z2287 37),Z3210,Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1226,Z2325,(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z429 u137 137),Z1541,Z2486,Z3610⟩,⟨(R u14 (R u12 Z789 12) 14),Z1810,Z2806,(R (R Z4055 u27 27) u91 91)⟩,⟨Z1076,(R u36 Z2030 36),(R u121 Z2937 121),Z1076⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1312 u28 28) u154 154),(R u14 Z2348 14),Z3305⟩,⟨(R u12 Z474 12),(R u79 Z1595 79),Z2589,Z3690⟩,⟨Z898,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2842,Z4115⟩,⟨(R u85 Z1112 85),(R u57 Z2070 57),(R u57 Z2955 57),(R u85 Z1112 85)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u21 Z1449 21),Z2394,Z3372⟩,⟨(R u12 Z570 12),Z1654,Z2646,Z3825⟩,⟨(R Z932 u81 81),(R u101 Z1939 101),Z2887,Z4144⟩,⟨Z1180,Z2152,(R u121 Z3039 121),Z1180⟩⟩,⟨⟨(R u79 Z335 79),(R u14 Z1510 14),Z2425,Z3503⟩,⟨(R u14 Z688 14),Z1756,Z2771,Z4019⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1988 101),(R u57 Z2921 57),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1203,Z2219,(R (R Z3180 u64 64) u190 190),Z1203⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1245 57),(R u14 Z2333 14),Z3259⟩,⟨Z455,Z1557,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3635⟩,⟨(R u12 Z794 12),(R u36 Z1819 36),Z2814,(R (R Z4061 u27 27) u91 91)⟩,⟨(R u21 Z1081 21),Z2046,(R u121 Z2941 121),(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1328,Z2361,(R Z3315 u124 124)⟩,⟨Z479,Z1620,Z2593,Z3755⟩,⟨Z903,(R u37 Z1908 37),Z2852,Z4123⟩,⟨(R u21 Z1131 21),(R u57 Z2083 57),(R u121 Z2979 121),(R u21 Z1131 21)⟩⟩,⟨⟨(R u12 Z158 12),(R u85 Z1481 85),(R Z2408 u15 15),Z3427⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1658,Z2686,Z3900⟩,⟨(R (R Z957 u17 17) u27 27),(R u37 Z1959 37),Z2901,Z4153⟩,⟨Z1190,Z2166,(R u57 Z3112 57),Z1190⟩⟩,⟨⟨Z353,(R u14 Z1514 14),Z2435,Z3519⟩,⟨(R (R u14 Z695 14) u142 142),(R (R Z1761 u97 97) u100 100),Z2790,Z4027⟩,⟨Z1020,(R u101 Z2000 101),(R u57 Z2925 57),Z1020⟩,⟨Z1214,Z2250,Z3200,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z1280 121),Z2340,Z3263⟩,⟨(R u12 Z463 12),(R (R Z1576 u15 15) u27 27),Z2551,Z3644⟩,⟨(R u79 Z811 79),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R Z2829 u53 53),Z4069⟩,⟨(R u85 Z1103 85),Z2053,(R u60 (R u57 Z2947 57) 60),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1337,Z2372,Z3319⟩,⟨Z512,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2616 u52 52) u179 179),Z3810⟩,⟨Z920,(R Z1931 u166 166),Z2862,Z4129⟩,⟨(R u21 Z1144 21),(R u121 Z2102 121),(R u60 (R u57 Z3000 57) 60),(R u21 Z1144 21)⟩⟩,⟨⟨Z173,(R u85 Z1493 85),Z2413,Z3449⟩,⟨(R u79 Z656 79),(R u36 Z1726 36),Z2753,Z3907⟩,⟨Z972,(R u37 Z1970 37),Z2909,Z972⟩,⟨Z1194,Z2188,(R u121 Z3137 121),Z1194⟩⟩,⟨⟨Z402,Z1518,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3525⟩,⟨(R u79 Z755 79),(R u36 Z1773 36),Z2794,(R (R Z4034 u27 27) u91 91)⟩,⟨Z1040,(R u36 Z2017 36),(R (R u57 Z2929 57) u185 185),Z1040⟩,⟨Z1218,Z2276,Z3207,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1305,(R u14 Z2344 14),Z3298⟩,⟨(R u14 (R u12 Z470 12) 14),Z1583,(R (R Z2565 u52 52) u178 178),Z3666⟩,⟨Z883,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2838,Z4075⟩,⟨(R u85 Z1107 85),(R Z2062 u100 100),(R u57 Z2951 57),(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1431,Z2385,Z3325⟩,⟨(R u79 Z551 79),Z1642,Z2642,Z3821⟩,⟨Z925,(R u101 Z1935 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4137⟩,⟨(R u85 Z1166 85),(R (R Z2138 u44 44) u170 170),(R u57 Z3011 57),(R u85 Z1166 85)⟩⟩,⟨⟨Z285,(R u14 Z1503 14),(R u79 Z2417 79),Z3496⟩,⟨(R u14 Z683 14),Z1731,Z2767,Z3914⟩,⟨Z989,(R Z1983 u167 167),(R u57 Z2916 57),Z989⟩,⟨Z1199,(R (R Z2194 u44 44) u171 171),(R u121 Z3150 121),Z1199⟩⟩,⟨⟨Z406,Z1530,Z2482,Z3551⟩,⟨(R u79 Z774 79),Z1785,Z2798,Z4046⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2025,(R u121 Z2933 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1222,(R u37 Z2290 37),Z3211,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z1227,Z2329,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u65 Z443 65),Z1544,Z2487,Z3611⟩,⟨(R u14 (R u12 Z790 12) 14),Z1811,Z2811,(R (R Z4056 u27 27) u91 91)⟩,⟨(R u21 Z1077 21),Z2031,(R u121 Z2938 121),(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1314 u28 28) u154 154),(R u14 Z2349 14),Z3306⟩,⟨(R u12 Z475 12),(R u79 Z1599 79),Z2590,Z3697⟩,⟨Z899,Z1905,Z2849,Z4116⟩,⟨Z1128,(R u57 Z2074 57),(R u57 Z2956 57),Z1128⟩⟩,⟨⟨(R u36 Z151 36),(R u21 Z1456 21),Z2399,Z3375⟩,⟨(R u12 Z576 12),Z1655,Z2674,Z3854⟩,⟨Z936,(R u101 Z1940 101),Z2888,Z4146⟩,⟨Z1182,Z2156,Z3105,Z1182⟩⟩,⟨⟨Z336,Z1511,(R u79 Z2426 79),Z3505⟩,⟨(R u14 Z690 14),Z1757,(R Z2776 u53 53),Z4023⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1996 101),(R u57 Z2922 57),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1205,Z2220,(R (R Z3181 u64 64) u190 190),Z1205⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1256 u17 17) u27 27),Z2335,Z3260⟩,⟨Z459,Z1562,(R u121 Z2516 121),Z3639⟩,⟨(R u12 Z795 12),(R u36 Z1822 36),Z2815,(R (R Z4063 u27 27) u91 91)⟩,⟨(R u21 Z1082 21),Z2047,(R u121 Z2943 121),(R u21 Z1082 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1331,Z2366,(R Z3316 u124 124)⟩,⟨Z495,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2594,Z3756⟩,⟨(R Z904 u17 17),(R u37 Z1910 37),(R Z2855 u117 117),Z4124⟩,⟨(R u21 Z1133 21),(R Z2086 u33 33),(R u121 Z2980 121),(R u21 Z1133 21)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u85 Z1482 85),Z2409,Z3428⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1712,(R (R Z2694 u100 100) u124 124),Z3901⟩,⟨(R (R Z962 u17 17) u27 27),(R u37 Z1960 37),Z2906,Z4163⟩,⟨Z1191,Z2167,(R u57 Z3117 57),Z1191⟩⟩,⟨⟨Z372,Z1515,Z2437,Z3521⟩,⟨(R u79 Z751 79),Z1765,Z2791,Z4030⟩,⟨Z1036,Z2009,(R u57 Z2926 57),Z1036⟩,⟨Z1215,(R (R (R Z2273 u76 76) u100 100) u124 124),Z3204,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1282 u81 81) u91 91),Z2341,Z3292⟩,⟨(R u14 Z465 14),(R (R Z1578 u15 15) u27 27),Z2560,Z3661⟩,⟨(R u79 Z812 79),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R Z2830 u53 53),Z4070⟩,⟨(R u85 Z1104 85),Z2057,(R u60 (R u57 Z2948 57) 60),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z125 65),Z1338,(R Z2379 u78 78),Z3321⟩,⟨(R u12 Z516 12),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2618 u52 52) u179 179),Z3816⟩,⟨Z922,(R u101 Z1932 101),Z2863,Z4131⟩,⟨(R u85 Z1156 85),(R u121 Z2106 121),(R u60 (R u57 Z3001 57) 60),(R u85 Z1156 85)⟩⟩,⟨⟨Z179,Z1496,Z2414,Z3488⟩,⟨(R u79 Z660 79),(R u36 Z1727 36),Z2764,Z3908⟩,⟨Z981,(R u37 Z1971 37),Z2910,Z981⟩,⟨Z1195,(R (R Z2191 u44 44) u171 171),(R u121 Z3138 121),Z1195⟩⟩,⟨⟨Z403,(R u14 Z1519 14),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3545⟩,⟨(R u79 Z756 79),(R u36 Z1774 36),Z2795,Z4035⟩,⟨Z1041,Z2019,(R u121 Z2930 121),Z1041⟩,⟨Z1219,(R u37 Z2278 37),Z3208,Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z1309 u28 28) u154 154),(R u14 Z2345 14),Z3299⟩,⟨(R u14 (R u12 Z471 12) 14),(R u79 Z1587 79),(R (R Z2567 u52 52) u178 178),Z3668⟩,⟨Z894,(R u101 Z1889 101),Z2839,Z4077⟩,⟨(R u85 Z1109 85),(R Z2063 u100 100),(R u57 Z2952 57),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1444 u76 76) u91 91) u124 124),Z2387,Z3326⟩,⟨(R u79 Z556 79),Z1647,Z2643,Z3822⟩,⟨Z927,(R u101 Z1936 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4139⟩,⟨(R u85 Z1168 85),(R (R Z2140 u44 44) u170 170),(R u57 Z3013 57),(R u85 Z1168 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1504,(R u79 Z2418 79),Z3498⟩,⟨(R u14 Z684 14),Z1732,Z2768,Z3916⟩,⟨Z990,(R u101 Z1985 101),(R u57 Z2917 57),Z990⟩,⟨Z1200,(R (R Z2195 u44 44) u171 171),Z3158,Z1200⟩⟩,⟨⟨(R u1 Z408 1),Z1533,Z2483,Z3560⟩,⟨(R u79 Z775 79),(R Z1791 u33 33),(R Z2802 u117 117),Z4049⟩,⟨(R u85 Z1062 85),Z2026,(R u121 Z2934 121),(R u85 Z1062 85)⟩,⟨Z1223,(R Z2299 u173 173),Z3231,Z1223⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
