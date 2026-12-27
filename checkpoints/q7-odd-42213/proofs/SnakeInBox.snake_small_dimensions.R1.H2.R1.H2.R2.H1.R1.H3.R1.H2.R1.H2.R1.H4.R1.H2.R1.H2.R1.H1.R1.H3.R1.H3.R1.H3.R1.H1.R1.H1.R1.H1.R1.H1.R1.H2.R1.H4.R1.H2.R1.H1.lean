import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2718151 : Store4 := (node (node (node (node (node (lf 57349) (lf 139100905906333) (lf 468430992672604198) (lf 138550545711156)) (node (lf 3556941843) (lf 1646665) (lf 508967238012370992) (lf 3556941843)) (node (lf 123705863938193) (lf 114912724066449) (lf 2072701) (lf 123705863938193)) (node (lf 11215908654132681342992) (lf 15101239501) (lf 3162411) (lf 11215908654132681342992))) (node (node (lf 11074183301) (lf 35738289143840) (lf 62129454227529) (lf 123158187999296)) (node (lf 810733704834072708) (lf 14631420108) (lf 811059) (lf 810733704834072708)) (node (lf 161635054764071) (lf 14430150867) (lf 69826371108926) (lf 161635054764071)) (node (lf 12550824083) (lf 6510338139) (lf 3211591) (lf 12550824083))) (node (node (lf 11208417415) (lf 117111747322053) (lf 139104396091597) (lf 131955623329876)) (node (lf 2147647496) (lf 7449747535) (lf 1728691) (lf 2147647496)) (node (lf 1417261) (lf 47834259308566) (lf 141304358772929) (lf 1417261)) (node (lf 4228358203) (lf 123710025162959) (lf 3211631) (lf 4228358203))) (node (node (lf 112710479126669) (lf 56629748359175) (lf 13503521126143398363182) (lf 139653278580836)) (node (lf 6509830173) (lf 62127843434569) (lf 17114783959) (lf 6509830173)) (node (lf 7449485359) (lf 123709622493385) (lf 3252619) (lf 7449485359)) (node (lf 68723839311901) (lf 1876069) (lf 105563585773596) (lf 68723839311901)))) (node (node (node (lf 1204357) (lf 69823350956091) (lf 1108016365720846534) (lf 1736788)) (node (lf 5704491029) (lf 468418346611163144) (lf 141303419347153) (lf 5704491029)) (node (lf 55528894341157) (lf 123709085524113) (lf 8389492796) (lf 55528894341157)) (node (lf 11879686289) (lf 15101173917) (lf 3309867) (lf 11879686289))) (node (node (lf 1105927) (lf 12953575585) (lf 68727060930661) (lf 138551351017536)) (node (lf 188423) (lf 7315497029) (lf 2056437) (lf 188423)) (node (lf 1450151) (lf 14430134419) (lf 9445881521099197104318) (lf 1450151)) (node (lf 33538661720085) (lf 69825498701903) (lf 3162443) (lf 33538661720085))) (node (node (lf 1140924423) (lf 125907571875973) (lf 139104127590573) (lf 131955757547606)) (node (lf 4228128795) (lf 7449862223) (lf 16712114389) (lf 4228128795)) (node (lf 4094009381) (lf 9076798002144061571270) (lf 141304224686305) (lf 4094009381)) (node (lf 16845856923) (lf 140202699579599) (lf 3252619) (lf 16845856923))) (node (node (lf 44533509398537) (lf 12027664488512367419398) (lf 132507192058031) (lf 136355548954736)) (node (lf 4362346513) (lf 62128917192781) (lf 2056315) (lf 4362346513)) (node (lf 11879702695) (lf 1794139) (lf 3178761) (lf 11879702695)) (node (lf 95509714830349899919622172) (lf 486445941139456068) (lf 123155772080156) (lf 95509714830349899919622172)))) (node (node (node (lf 2483101701) (lf 8523341883) (lf 1108016365720617126) (lf 1884262)) (node (lf 46732801187861) (lf 936859236700815496) (lf 1085498367919390896) (lf 46732801187861)) (node (lf 12148121765) (lf 8265082710607389065360) (lf 16980484285) (lf 12148121765)) (node (lf 16174817457) (lf 16980287645) (lf 3309873) (lf 16174817457))) (node (node (lf 4764803079) (lf 55530505183301) (lf 68727060930605) (lf 123158724870216)) (node (lf 14362534034) (lf 1679557) (lf 2023651) (lf 14362534034)) (node (lf 1351817) (lf 5704925204) (lf 141304359002353) (lf 1351817)) (node (lf 32988905898004) (lf 6376087639) (lf 3293515) (lf 32988905898004))) (node (node (lf 4899086345) (lf 954875284611965060) (lf 1957999) (lf 125359358771296)) (node (lf 6375612431) (lf 14966989007) (lf 16980549813) (lf 6375612431)) (node (lf 15906250925) (lf 9076798002144061472918) (lf 141303956250817) (lf 15906250925)) (node (lf 68723839311931) (lf 6510329936) (lf 98965710602256) (lf 68723839311931))) (node (node (lf 7674638256168252833928) (lf 127008023060679) (lf 140203773452495) (lf 7674638256168252833928)) (node (lf 4362346525) (lf 101553310987325458780586000) (lf 8523833435) (lf 4362346525)) (node (lf 16040452263) (lf 2056411) (lf 3178789) (lf 16040452263)) (node (lf 139100906021045) (lf 1099008066820260036) (lf 139648446742556) (lf 139100906021045)))) (node (node (node (lf 4630814725) (lf 105565935583406) (lf 66528037642343) (lf 2080894)) (node (lf 117110136283283) (lf 181425459019852) (lf 1007715) (lf 117110136283283)) (node (lf 15369281669) (lf 5704933395) (lf 69826438225983) (lf 15369281669)) (node (lf 3959857203) (lf 1135026967093543068) (lf 3178821) (lf 3959857203))) (node (node (lf 2582715319200744800263) (lf 55531042021381) (lf 13429788191944442740780) (lf 138551887888456)) (node (lf 17593662603272) (lf 15906480269) (lf 2056403) (lf 17593662603272)) (node (lf 163831125229612) (lf 9002984002601856041108) (lf 141304358969569) (lf 163831125229612)) (node (lf 2039989) (lf 8523604055) (lf 3277139) (lf 2039989))) (node (node (lf 13490004101) (lf 47834058006599) (lf 69826572574799) (lf 139653010145376)) (node (lf 423355958903881742) (lf 13893165199) (lf 17114800375) (lf 423355958903881742)) (node (lf 8707709976289488437388) (lf 136903762043093) (lf 3162371) (lf 8707709976289488437388)) (node (lf 35738221977629) (lf 9445746397715736690848) (lf 123154966773776) (lf 35738221977629))) (node (node (lf 12013723795) (lf 127008023044231) (lf 1144046262788145326) (lf 12013723795)) (node (lf 4362346513) (lf 114912858284177) (lf 16980598971) (lf 4362346513)) (node (lf 35737416622097) (lf 15101288605) (lf 3326245) (lf 35737416622097)) (node (lf 139101174472877) (lf 1099008066820014244) (lf 116560312827956) (lf 139101174472877))))) (node (node (node (node (lf 155655) (lf 7084401006900703232156) (lf 495453140528185382) (lf 139650057355316)) (node (lf 5704425491) (lf 44535120453641) (lf 508966138500743216) (lf 5704425491)) (node (lf 123708011454621) (lf 132506252353741) (lf 8389607532) (lf 123708011454621)) (node (lf 11216124826914795126800) (lf 16980386005) (lf 3195179) (lf 11216124826914795126800))) (node (node (lf 13221666949) (lf 292768064666468384) (lf 66527500738633) (lf 125357211287616)) (node (lf 1237015) (lf 1679437) (lf 679987) (lf 1237015)) (node (lf 15503581351) (lf 14698586323) (lf 9445881521099734106334) (lf 15503581351)) (node (lf 102266662445202) (lf 53332690001999) (lf 3227975) (lf 102266662445202))) (node (node (lf 13355901063) (lf 125907840344261) (lf 139104396091565) (lf 136353669906516)) (node (lf 10404369013426366930962) (lf 6375989319) (lf 9224480056518695862450) (lf 10404369013426366930962)) (node (lf 3288703013) (lf 51682885550102) (lf 141304224751857) (lf 3288703013)) (node (lf 12819341499) (lf 140202833862871) (lf 3244399) (lf 12819341499))) (node (node (lf 113809185431687) (lf 56630687948871) (lf 13503584177088541343790) (lf 131956831289446)) (node (lf 270353) (lf 62128917192783) (lf 16577781975) (lf 270353)) (node (lf 4228243495) (lf 136904298930389) (lf 3293443) (lf 4228243495)) (node (lf 33538661785629) (lf 59930162520101) (lf 109961632350236) (lf 33538661785629)))) (node (node (node (lf 1204359) (lf 4362592303) (lf 1108016365720846502) (lf 1753174)) (node (lf 3556941829) (lf 119311039013063) (lf 132507057660081) (lf 3556941829)) (node (lf 55528894275589) (lf 132505178546321) (lf 141304224768237) (lf 55528894275589)) (node (lf 16174686381) (lf 16980385949) (lf 3326251) (lf 16174686381))) (node (node (lf 1006706695) (lf 9445602264933595480224) (lf 62129722662989) (lf 139650862661696)) (node (lf 712727) (lf 14027432133) (lf 2007267) (lf 712727)) (node (lf 1368201) (lf 14698569875) (lf 9445881518900173848766) (lf 1368201)) (node (lf 32988906012708) (lf 6510338127) (lf 3195211) (lf 32988906012708))) (node (node (lf 4899020807) (lf 125908377247941) (lf 130307497500845) (lf 136353804124246)) (node (lf 4228128791) (lf 7449731087) (lf 16712114357) (lf 4228128791)) (node (lf 7315234853) (lf 8191327264458147414166) (lf 141304224686273) (lf 7315234853)) (node (lf 1548349) (lf 9371954918371161194702) (lf 3187075) (lf 1548349))) (node (node (lf 44533509529617) (lf 118211393167559) (lf 140203907735759) (lf 138554572243056)) (node (lf 6509830161) (lf 62128917192777) (lf 8523849851) (lf 6509830161)) (node (lf 12819243183) (lf 6107586587) (lf 3293449) (lf 12819243183)) (node (lf 106115557187741) (lf 486445941139456036) (lf 126454307012636) (lf 106115557187741)))) (node (node (node (lf 4630585349) (lf 8523341871) (lf 62129454243941) (lf 1966192)) (node (lf 46732801122309) (lf 972888033719779464) (lf 9445818464107209818288) (lf 46732801122309)) (node (lf 15369347237) (lf 1728595) (lf 9445872513900345131196) (lf 15369347237)) (node (lf 16174686353) (lf 16980222109) (lf 3277117) (lf 16174686353))) (node (node (lf 2617434119) (lf 55531042054213) (lf 68726792429645) (lf 125357748158536)) (node (lf 14362534022) (lf 15906480325) (lf 2023635) (lf 14362534022)) (node (lf 96768164659336) (lf 46734747664404) (lf 141304359002337) (lf 96768164659336)) (node (lf 12148056213) (lf 8523604059) (lf 3342667) (lf 12148056213))) (node (node (lf 9740205138888510980100) (lf 1026932878649892996) (lf 69826572574823) (lf 126458870415456)) (node (lf 6375858209) (lf 16040730831) (lf 16443547861) (lf 6375858209)) (node (lf 15906218149) (lf 9076798001593970114710) (lf 141303419248833) (lf 15906218149)) (node (lf 33539064504349) (lf 6510329888) (lf 1179664) (lf 33539064504349))) (node (node (lf 1204243) (lf 118210990497927) (lf 140203773452463) (lf 1204243)) (node (lf 6509830173) (lf 101553901283135817486237712) (lf 8523833403) (lf 6509830173)) (node (lf 16040583343) (lf 16846151899) (lf 3195173) (lf 16040583343)) (node (lf 139100906021021) (lf 1099008066820260004) (lf 1474612) (lf 139100906021021)))) (node (node (node (lf 10000343173) (lf 1581121) (lf 62129454243913) (lf 109964048269376)) (node (lf 99516339626117) (lf 1695949) (lf 1007699) (lf 99516339626117)) (node (lf 125906229502117) (lf 6107619411) (lf 69827176546398) (lf 125906229502117)) (node (lf 3557187603) (lf 1826911) (lf 3227973) (lf 3557187603))) (node (node (lf 10134560903) (lf 11953868503918762827780) (lf 139104396091621) (lf 139651399532616)) (node (lf 2147663892) (lf 1695823) (lf 2056371) (lf 2147663892)) (node (lf 1433773) (lf 1761367) (lf 141304358969537) (lf 1433773)) (node (lf 2040001) (lf 8523604047) (lf 3318163) (lf 2040001))) (node (node (lf 13490069641) (lf 56630151028807) (lf 69826572574767) (lf 126459138850916)) (node (lf 1318945) (lf 16040845519) (lf 16712130791) (lf 1318945)) (node (lf 1433647) (lf 123709622509769) (lf 3187075) (lf 1433647)) (node (lf 68723839311925) (lf 6913040483) (lf 138548129792016) (lf 68723839311925))) (node (node (lf 7748434236364146507923) (lf 963883583378350214) (lf 1974385) (lf 7748434236364146507923)) (node (lf 6509830161) (lf 132506252353743) (lf 17114816731) (lf 6509830161)) (node (lf 62126769446959) (lf 16980336853) (lf 3211559) (lf 62126769446959)) (node (lf 103915996946589) (lf 1892455) (lf 123157382692916) (lf 103915996946589))))) (node (node (node (node (lf 141838207991812) (lf 1564735) (lf 127008828350631) (lf 1572928)) (node (lf 1946329093) (lf 468418346611163204) (lf 141303419363565) (lf 1946329093)) (node (lf 123708011454609) (lf 132505178579089) (lf 68727664902204) (lf 123708011454609)) (node (lf 16174686383) (lf 15101239453) (lf 3244331) (lf 16174686383))) (node (node (lf 13221798021) (lf 35738289045536) (lf 66528037642313) (lf 126456722931776)) (node (lf 188435) (lf 5436448837) (lf 67076786634802) (lf 188435)) (node (lf 15503515783) (lf 14295916691) (lf 9445881521099734106302) (lf 15503515783)) (node (lf 1482805) (lf 69825498701911) (lf 3293511) (lf 1482805))) (node (node (lf 13356032135) (lf 125908377215173) (lf 132507057627309) (lf 139652204838996)) (node (lf 102814874558611) (lf 7449731143) (lf 16980582645) (lf 102814874558611)) (node (lf 4094042157) (lf 122610110881991) (lf 141304224751841) (lf 4094042157)) (node (lf 16845889723) (lf 140202833862863) (lf 3285391) (lf 16845889723))) (node (node (lf 113261375774854) (lf 56630687883271) (lf 140203907735783) (lf 138553901154406)) (node (lf 532513) (lf 53331750395977) (lf 2039929) (lf 532513)) (node (lf 7449468967) (lf 136903762026697) (lf 3326211) (lf 7449468967)) (node (lf 68723570810925) (lf 55531981545509) (lf 116558702215196) (lf 68723570810925)))) (node (node (node (lf 9798992004) (lf 69823350956079) (lf 1071983720075411622) (lf 1835104)) (node (lf 5704425477) (lf 972891882211819716) (lf 1153054011731837136) (lf 5704425477)) (node (lf 1315079681447600132) (lf 132506252353681) (lf 17249050861) (lf 1315079681447600132)) (node (lf 132504104607917) (lf 16980287693) (lf 3211569) (lf 132504104607917))) (node (node (lf 1543577607) (lf 1613893) (lf 62129722662957) (lf 116561655005256)) (node (lf 5838659591) (lf 1712333) (lf 2007251) (lf 5838659591)) (node (lf 1450149) (lf 1744981) (lf 9408965512754617893054) (lf 1450149)) (node (lf 32988906012692) (lf 8523620447) (lf 3244363) (lf 32988906012692))) (node (node (lf 1140924421) (lf 125907840311429) (lf 1135039063399170220) (lf 138552827412566)) (node (lf 6375612439) (lf 4058707078566841466894) (lf 16980549861) (lf 6375612439)) (node (lf 7315365933) (lf 9076798002144061571222) (lf 141304224555201) (lf 7315365933)) (node (lf 35738222026805) (lf 1144037465621479630) (lf 3219847) (lf 35738222026805))) (node (node (lf 7674638247921714299016) (lf 127007486189767) (lf 140203907735727) (lf 139654083887216)) (node (lf 6510092321) (lf 53331750363153) (lf 8389615707) (lf 6510092321)) (node (lf 16040468655) (lf 549490837693284378) (lf 3326217) (lf 16040468655)) (node (lf 139101174472891) (lf 468429893160960036) (lf 131951865233436) (lf 139101174472891)))) (node (node (node (lf 2483200005) (lf 140200686117051) (lf 66527500755045) (lf 2031736)) (node (lf 99516339626131) (lf 972891882211819656) (lf 1153054011731607728) (lf 99516339626131)) (node (lf 12148056197) (lf 5839167571) (lf 2089087) (lf 12148056197)) (node (lf 132504104607889) (lf 1008926177527169180) (lf 3309885) (lf 132504104607889))) (node (node (lf 4764917767) (lf 55530236715013) (lf 68726792429613) (lf 126457259802696)) (node (lf 1543675913) (lf 13758931085) (lf 2023603) (lf 1543675913)) (node (lf 385069) (lf 5704810516) (lf 141304359002305) (lf 385069)) (node (lf 9002857884217955877012) (lf 69825364418639) (lf 3178833) (lf 9002857884217955877012))) (node (node (lf 13490004103) (lf 1026937276964839556) (lf 62129856897103) (lf 131956428636256)) (node (lf 6375858199) (lf 14966972615) (lf 16443547829) (lf 6375858199)) (node (lf 15906349229) (lf 123709622509781) (lf 9482770506746634698944) (lf 15906349229)) (node (lf 68723570860085) (lf 53332622835744) (lf 105562780467216) (lf 68723570860085))) (node (node (lf 10134659219) (lf 127007083520135) (lf 1144046262788341966) (lf 10134659219)) (node (lf 53328528777233) (lf 123709085573321) (lf 17114833147) (lf 53328528777233)) (node (lf 16040452239) (lf 15101288661) (lf 3227941) (lf 16040452239)) (node (lf 139101174472885) (lf 1062975421309026468) (lf 105565196386356) (lf 139101174472885)))) (node (node (node (lf 13221568645) (lf 35738356260913) (lf 66527500755017) (lf 116561118134336)) (node (lf 117110136348821) (lf 1794253) (lf 1007667) (lf 117110136348821)) (node (lf 125906229436549) (lf 5839151123) (lf 69827176546366) (lf 125906229436549)) (node (lf 12550840499) (lf 53332690034775) (lf 3293509) (lf 12550840499))) (node (node (lf 11208302727) (lf 11953940561512800755716) (lf 132507057823949) (lf 117661971955796)) (node (lf 1476558856) (lf 5436465223) (lf 1859795) (lf 1476558856)) (node (lf 1532077) (lf 51682885648454) (lf 141304358904033) (lf 1532077)) (node (lf 16644571316) (lf 123710025195735) (lf 3309933) (lf 16644571316))) (node (node (lf 86321394720901) (lf 56630687899719) (lf 69826438291535) (lf 131956697071716)) (node (lf 270365) (lf 1712209) (lf 16712130775) (lf 270365)) (node (lf 3288719399) (lf 136904298930391) (lf 3195139) (lf 3288719399)) (node (lf 35738221912093) (lf 15504023779) (lf 98966515908636) (lf 35738221912093))) (node (node (lf 1220629) (lf 1035941177416278150) (lf 508967238281003088) (lf 1220629)) (node (lf 6510092321) (lf 123709085556937) (lf 17114816699) (lf 6510092321)) (node (lf 62126769446957) (lf 14698586269) (lf 3227943) (lf 62126769446957)) (node (lf 139100905971885) (lf 495453140528414790) (lf 125356405981236) (lf 139100905971885))))) (node (node (node (node (lf 1106053) (lf 4362592315) (lf 131407143297191) (lf 1638472)) (node (lf 3557007381) (lf 468414498119122952) (lf 132507192107217) (lf 3557007381)) (node (lf 1351717) (lf 132506252353737) (lf 8389607484) (lf 1351717)) (node (lf 132504104607919) (lf 16980385997) (lf 3260715) (lf 132504104607919))) (node (node (lf 7231862348606289805445) (lf 35738154827808) (lf 1941613) (lf 131954281152576)) (node (lf 5838659603) (lf 7315529805) (lf 2023669) (lf 5838659603)) (node (lf 1368229) (lf 14698602707) (lf 9445881521099733975230) (lf 1368229)) (node (lf 29140480991253) (lf 6510338135) (lf 3342663) (lf 29140480991253))) (node (node (lf 1122313) (lf 117111478853765) (lf 139104127590605) (lf 123159664394326)) (node (lf 6936696433977169445004) (lf 5302181903) (lf 16712114405) (lf 6936696433977169445004)) (node (lf 7315267629) (lf 119311441649815) (lf 141304224751809) (lf 7315267629)) (node (lf 12550824091) (lf 140202699612375) (lf 3342703) (lf 12550824091))) (node (node (lf 26940249612297) (lf 12027736550504854519879) (lf 132507192058063) (lf 139653412798566)) (node (lf 794657) (lf 62127843418185) (lf 1153058410315284696) (lf 794657)) (node (lf 7449600047) (lf 136904298930377) (lf 3350935) (lf 7449600047)) (node (lf 68723570810909) (lf 59930162274341) (lf 117658213859356) (lf 68723570810909)))) (node (node (node (lf 1409359877) (lf 8523358271) (lf 1108012517094375590) (lf 1867876)) (node (lf 5704687637) (lf 7969930299079227113608) (lf 1153054011731837104) (lf 5704687637)) (node (lf 1315106069726666756) (lf 8855446076609906966728) (lf 17249050813) (lf 1315106069726666756)) (node (lf 12953460881) (lf 14295867549) (lf 3244337) (lf 12953460881))) (node (node (lf 2617319431) (lf 46734412161093) (lf 68727060930637) (lf 117661166649416)) (node (lf 10134634630) (lf 15906513101) (lf 2056439) (lf 10134634630)) (node (lf 11879620745) (lf 5704925252) (lf 141304359002361) (lf 11879620745)) (node (lf 29140413874196) (lf 69825364451415) (lf 3260747) (lf 29140413874196))) (node (node (lf 4899020805) (lf 125908377182341) (lf 1135037413527748780) (lf 139652339056726)) (node (lf 4228128783) (lf 14027448519) (lf 16980549845) (lf 4228128783)) (node (lf 12685025453) (lf 9076770979996205891734) (lf 141303956250849) (lf 12685025453)) (node (lf 35738222026781) (lf 1843297) (lf 85771570872336) (lf 35738222026781))) (node (node (lf 7674638256168252850312) (lf 113812943986823) (lf 132507191861423) (lf 139654889193596)) (node (lf 2214830097) (lf 62128917192721) (lf 8389615675) (lf 2214830097)) (node (lf 12819226791) (lf 1827035) (lf 3293467) (lf 12819226791)) (node (lf 103916399665309) (lf 486445941139210276) (lf 138548935098396) (lf 103916399665309)))) (node (node (node (lf 4630683653) (lf 140200686117039) (lf 57731273498697) (lf 2064508)) (node (lf 117108525670547) (lf 972891882211803272) (lf 1153054011597390000) (lf 117108525670547)) (node (lf 15369412773) (lf 6107603027) (lf 69827243663423) (lf 15369412773)) (node (lf 1466419) (lf 1135030266031079580) (lf 3350935) (lf 1466419))) (node (node (lf 4765048839) (lf 55531042086981) (lf 13429734148748914294828) (lf 131954818023496)) (node (lf 2214764553) (lf 1941709) (lf 2056419) (lf 2214764553)) (node (lf 483375) (lf 14295802005) (lf 141304358969585) (lf 483375)) (node (lf 1581237) (lf 6376054863) (lf 3342673) (lf 1581237))) (node (node (lf 9731907717) (lf 1630279) (lf 62129856897071) (lf 138553498501216)) (node (lf 279240770828025870) (lf 16040714439) (lf 16443416757) (lf 279240770828025870)) (node (lf 15906218125) (lf 119311441764553) (lf 9482761497348356702400) (lf 15906218125)) (node (lf 35738221977645) (lf 6510215200) (lf 109960827043856) (lf 35738221977645))) (node (node (lf 12013707411) (lf 127008023109831) (lf 1080995317645164718) (lf 12013707411)) (node (lf 53330676293661) (lf 132505178595529) (lf 16980599003) (lf 53330676293661)) (node (lf 1450033) (lf 16980386011) (lf 3309861) (lf 1450033)) (node (lf 106115557073053) (lf 1099004218327990436) (lf 109963242962996) (lf 106115557073053)))) (node (node (node (lf 13221601413) (lf 35738289143856) (lf 66528037642341) (lf 117660629778496)) (node (lf 117110136283269) (lf 1794255) (lf 811091) (lf 117110136283269)) (node (lf 161631296610310) (lf 12470404365078758055954) (lf 69827176415294) (lf 161631296610310)) (node (lf 12148170899) (lf 69825498701915) (lf 3342661) (lf 12148170899))) (node (node (lf 13355786375) (lf 11953940565911115702276) (lf 132507057823917) (lf 123159530176596)) (node (lf 2147663880) (lf 6376005711) (lf 1859763) (lf 2147663880)) (node (lf 12483674284) (lf 51682885648406) (lf 141304358904001) (lf 12483674284)) (node (lf 1531963) (lf 140202833862875) (lf 3342701) (lf 1531963))) (node (node (lf 95118293082253) (lf 47833655336967) (lf 69826438291503) (lf 138553766936676)) (node (lf 4362346525) (lf 53331750412361) (lf 17114783975) (lf 4362346525)) (node (lf 4228259887) (lf 136903762043081) (lf 3227907) (lf 4228259887)) (node (lf 68723839311917) (lf 15436906723) (lf 1277980) (lf 68723839311917))) (node (node (lf 1946329107) (lf 1035945575865442438) (lf 508967238281003056) (lf 1946329107)) (node (lf 53330676293649) (lf 132505178579145) (lf 16846119099) (lf 53330676293649)) (node (lf 62126769446929) (lf 16980336797) (lf 3309863) (lf 62126769446929)) (node (lf 139100905971869) (lf 495453140528414758) (lf 131953475846196) (lf 139100905971869))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x184a338c25d0679 0x2ea339c6110832 0x13ac28f4675811e 0x19e618a833e8cef) (w 0x19ee281849b065d 0x85610a8217027d 0xd0a10bc49b0a3d 0x23c0d6467d874e)) (q (w 0x13841e483488cff 0xfd425583f88d03 0x156c2b8810e87eb 0x102a1fcc0050ab2) (w 0x1472341c4b5097e 0x12e4291468588a6 0x128c19f46878966 0xf141df82a08d13))) (q (q (w 0x1a3618a83308d17 0x141a347c4e10699 0x12cc1a8469189d6 0xf04135834b8696) (w 0x27c123833886a3 0x76404381ac848f 0x2ac33e46938946 0x1a561ed83fc8cfb)) (q (w 0x1a5e29d852f0c51 0x1a5c33785470c55 0x1a6626284e68d2f 0x139a34dc4c909cd) (w 0x127c19e469d8a5e 0x1a8624f83ec8d3f 0xd3a351c271081d 0x13ac28d46a584e2)))) (q (q (q (w 0x1aa624d851a8d4f 0x13ac28e46ab867a 0x1abe27a85128d5b 0x18ea358c4150ca1) (w 0x16c2359c6390a5e 0x4e414c85890b76 0xb1c16586aa8d6b 0xb2e139800c858f)) (q (w 0x162e09c85670b15 0xa82355c4530a41 0x147a35bc37d071e 0xdfc15046b989e2) (w 0x1aee251833286ff 0xa822c4c5890271 0xa5c14a82b104da 0x1afe24e81ae8d7b))) (q (q (w 0xf52360c217067d 0x79c28346c3875a 0x1b1e21485088d8b 0xa5a364c3710985) (w 0x1a42365c2dd008e 0x5fc11346cd83b6 0x1b4612283f68d9f 0x6b2369c4ff0985)) (q (w 0xbac1ea46d58946 0x1b660ed85068daf 0x148a36dc20f0449 0x17242af46dd89ea) (w 0x1b8600285850dbf 0xfc41fb81530899 0x7c40fe813e82a7 0x1436f85ac83fb))))) (q (q (q (q (w 0x17242d646df8532 0x1b9624c83ea8dc7 0xcba373c3a50679 0xc5437346e98466) (w 0x1bb622383f08dd7 0x130a377c44707e5 0x4fa27cc1a109f2 0xdfa100c1f30402)) (q (w 0x159c2b2437f8726 0x68c27d84c28acb 0x11340dd813d0aaa 0x54c19382510012) (w 0xfda0a9c1b90542 0xf3c0a982b3024e 0x159e24f83e88347 0x109c28146f1865e))) (q (q (w 0x140a37ac4eb0de7 0x13dc26146f789d6 0x1be607e83d289ef 0xe6c0dc81bb0bea) (w 0x1bf607383d28df7 0x188e31182330c35 0x181c37fc2330669 0x23c13887018c1e)) (q (w 0xc5430547038df6 0x139a382c08f0662 0x1c141a28703098e 0x181237dc4db0df6) (w 0x10a430947038376 0x76c0d647078c1e 0x1c2e17583d68e13 0x1c362f986d90c09)))) (q (q (q (w 0x123c16784450541 0x6ec386470f892a 0x1bec29184e90372 0x123237dc40709b6) (w 0x862386c49502a2 0x14ac27e816f0376 0xd9413d82d50a46 0x11431e84c909ce)) (q (w 0x1c4e1a285228e23 0x14941a284a909cd 0x132430447158a56 0x714291834509ce) (w 0x1c540b781bb0432 0xd6427341c58e22 0x76c11047118992 0x71238cc5f30e2f))) (q (q (w 0x101c26d82570cfa 0x1234386844e838b 0xa2c24a86408e37 0x1bec0e2428b86ca) (w 0x1bee27e813e838b 0x184a38ec1db044d 0xa2c13d82cf092a 0x3f436b86068e3f)) (q (w 0x1c8e1b286088e43 0x2fa392c7110c11 0xbbc1ea47278146 0x10a424785fe8e53) (w 0x4a430186f7084e 0xfca395c4070372 0x13ac26381270de6 0x101430185fd0de7)))))) (q (q (q (q (q (w 0x1b34302472b8e56 0x1cbe0dd86190e5b 0x12395c1b90e56 0xfc22afc5610abe) (w 0x128c1984561898e 0x140a399c1af0e63 0x8b433d47358852 0x1cde1f983f7084e)) (q (w 0x1caa39cc1cb0a0d 0x8cc2fe41c5838a 0x28c05d472b8bee 0x183c11986068e77) (w 0x1cfe0dc85f28e7b 0x140a3a0c4eb0db2 0x1f419a47438552 0x1d1e091813e8e8b))) (q (q (w 0x17d421485510bfd 0x1b8409c45518bfa 0x15462a885028bfb 0x1544370c08f0669) (w 0x6ec311455189d6 0x1d0413881c50aa2 0xfca2a8c4050de6 0x10142a886f5022e)) (q (w 0x12740d646f3898e 0x1bd636c81db011e 0x131c19681a307e5 0x13f40d084c28347) (w 0x44c006813f0652 0xf3c2aa81a30232 0x18aa0d1c4c7008a 0x140437a81a30a6e)))) (q (q (q (w 0x14dc38585fe8347 0x17dc2fa860301fa 0x6e409181bb0346 0x9c420284db0de6) (w 0x19820d1c1c504ee 0xcd2379c63b0dfe 0x1544379853b0c46 0x9c40d2808f0dea)) (q (w 0x4e20d1c1a3038a 0x126c28145858b0a 0x12641f446238662 0x16b62d682988de7) (w 0x1d060fd81ef027d 0x141a2a8c1b90aa1 0x1d2e19787498936 0x17fc3a6c0fd0e15))) (q (q (w 0x180c29d85370bea 0x68c2a881b90bee 0x1b820d1c271038a 0x197c30085518466) (w 0x8cc21082848beb 0x14bc29b866a8bef 0x19bc2a1866c8e9f 0x1c2c359466d8e9e)) (q (w 0x19b634b80fd0cda 0x131427a871309cd 0x1ace31d86390d2f 0x18640dc86970be9) (w 0x8622fac66d0d66 0xbac2fb466d827a 0x101c26d85f48bef 0x112c1f945f584e2))))) (q (q (q (q (w 0x13f409382a1027e 0xd140b7852309f6 0x112e26384e70e2a 0xfcc1fb82b302a5) (w 0x112c29b84c7024e 0x101c1e784db0cde 0x54e13b8271080a 0x3409f832909f1)) (q (w 0xfca359c1190226 0x136c09186b30a1a 0x54c2638405008a 0xcd2359c32d0bea) (w 0xfdc0478713845a 0x131c0dc81270c06 0x17d40a986b30d2e 0xcb4202840709b6))) (q (q (w 0x17d635d81ae82a7 0xf5a359c08f035d 0x10ec39e471581fa 0x150c094848f066a) (w 0x101c138808f0c26 0x10ec39583348e9f 0x4a42ee848f0112 0x1d3c2ff854306fe)) (q (w 0x6e413b8271080e 0x17fe02f81588bbb 0x95c30385f70c1d 0x3f436145f784e2) (w 0x175a395c6050d87 0x1b439582eb05de 0x94400f830f00ca 0x4ac2fb83f70dde)))) (q (q (q (w 0x101402283cf0252 0x131413b8271065a 0x11ec0dd8123024e 0x1960d181530bba) (w 0x147a0a9c44907e5 0x156400245d7893a 0x19430b45598ab6 0x6ec31440658346)) (q (w 0x156e047868c8347 0x17ca2eec4eb0e69 0x95c33e455b8ab6 0x19603285f78c16) (w 0x1492377c52f0c31 0xd9413d472b89ea 0x13c060474f8c7a 0xa2c167827a8ea3))) (q (q (w 0x1c7a145c47b092a 0x1c7e26284e70676 0x18641d287210c09 0xcec13d82d50dba) (w 0x114094871f0e46 0x136c2738065080e 0xd9431e471f898a 0x194304463d84e2)) (q (w 0x1b74361864e8e43 0x1d3c31782d505d6 0x11439083590c3e 0x139c38f863d080e) (w 0x18f626284db00ca 0x18f4392828b0c91 0x19420380450252 0x1c7c26284db09ce))))))) (q (q (q (q (q (q (w 0xdec15040658376 0x1b9a31ec38d0517 0x18142ef85f30d26 0x9b435b860b04ae) (w 0x184a349c54704e2 0x181407e86070dae 0x1c841d685430d26 0x19437780650a8e)) (q (w 0x93c1fb40658372 0x151e04580c0849f 0x1a4e0dd86b70bc1 0x68e34986c50345) (w 0x68e0d186d90c2d 0x9dc0d184eb0c2d 0x68e2fb872100ca 0x6b4349c49d0a0d))) (q (q (w 0x17de13b85f68d8b 0x76c34980870e11 0x1a4c35b85de8d27 0x186429d86050bee) (w 0x68c39080650c2e 0x14ee04080ba8347 0x17ca2fbc2050441 0x185a0d1c1b90346)) (q (w 0x19603281a3038a 0x130a0d1c3210699 0x14120e2c1c9038e 0x17820e3c43103ca) (w 0x1b642e841c983ce 0x1c6406d80f900de 0xb6429582050c0a 0xd9c13d82d5059e)))) (q (q (q (w 0x13d430b84e70c1a 0xb6602284a909d2 0xefc34582fd0d79 0x148c16a827b06ce) (w 0x6e40dd812b05b2 0x101c26d80650252 0x9ee032860d008a 0x141216cc3c30c19)) (q (w 0x194421485d183b6 0x19542fd86210cae 0x112c273870f06ba 0x12a427484fb0df6) (w 0x9dc34b82d90a46 0x6e409181bb04f6 0x101c20284db0252 0xcca13dc61900ca))) (q (q (w 0xc8419c42d98936 0x7840788226880b 0x186429c860c8897 0x147a13dc06504f6) (w 0xfaa34bc3b9041e 0xabc24746bd8942 0x127c1fe46d9892a 0x2242ef46e78682)) (q (w 0x1c26229851a8ddf 0x1c6626d83dd081d 0xd2238fc3c10691 0x4fa390c327077a) (w 0xffa0f5c1eb03ee 0xb5c23c41f787b6 0x117422f86b48e47 0x1d3e24c83fc8e4b))))) (q (q (q (q (w 0x1d4e17d83c107b1 0xd0a3aac4290a09 0xd540d1475784ba 0x1d6621d85128347) (w 0x103a3adc3b90ced 0x12dc292475d807e 0x1d8626f840e8ebf 0x123b1c3070929)) (q (w 0xf0c1a545658aca 0x1d9e13a82948ecb 0x11fa3b4c3c30d1d 0xc34038476b88a6) (w 0x1dbe1ed84008edb 0x13ac34b477184ba 0x1dce37d85248d2f 0x2c6059800b0161))) (q (q (w 0x2ce21e824307e1 0x7b60fc81ed027d 0x177a3bac3dd0811 0x1bea3bbc61703c2) (w 0x1de6295852708da 0x8f414c86e30b35 0x14a4257852a8dc7 0xd461ad83508a53)) (q (w 0x1b42295c4dd0e21 0x13340a946d189a6 0x93e269824e82a7 0xb1a388c4170ee1) (w 0x158c00242c7876a 0x162ae80048ac7 0x4e22aec5810271 0x161c09c45818b06)))) (q (q (q (w 0x160e2d482988273 0xa622c3c5ab0531 0x16c414c45a98b5e 0xa662d982988b57) (w 0x157218fc5b9063d 0x172c2c1455d8b96 0x15ce2e685728b07 0x1602002c5cd0009)) (q (w 0x17342c345818b9a 0x15d62e485748b0f 0x166a2bec5c90af9 0x17242d1459b8b92) (w 0x4e62e281388b47 0x15aa2d4c5c50b51 0x16ec2b7456b8b76 0x16762dd859c8adf))) (q (q (w 0x158a2d2c5bb0b49 0x16ec2d545638b76 0x15e62cb85788b57 0x17f22b6c5970ad9) (w 0xa5a2cbc19b0332 0x12322d7c307048a 0x8822d8c43d0606 0xc1c14a45b3841e)) (q (w 0x16ee0ec85b28b73 0x1b7429381730431 0x97c2af45c589ea 0xcfc1a1831d04bf) (w 0x172e10786188b93 0x184a2e6c17f0449 0x181a2fec60f083e 0x198a3b8c60f0846)))))) (q (q (q (q (q (w 0x8ea3bdc415083e 0xc5c36f477d8b32 0x22419a477f8632 0x1e0e35d81ac8f03) (w 0xa623c2c4f50a4d 0xf4a3c3c2e305d2 0xe6c29147898742 0x16f421c478b88a2)) (q (w 0x36c39d478d8b56 0x1e4627087848f1f 0x1e4e04180a50175 0x158a3cac26b0d01) (w 0xba41eb407f80fe 0x1e66108851e8f2f 0xfa23cdc0a9017d 0x13ac3aa479d8852))) (q (q (w 0x1e8627785068f3f 0x91a3d1c4e10a59 0x58428e424789ae 0x160c2da47a582be) (w 0x9c41a442f385e6 0xd5c1a647a789c6 0x14c436e47a98642 0x1eb629887908f57)) (q (w 0x1bc23d7c1450a11 0x1e823d8c433046e 0xd420047b383a2 0x5840ae81f68f6b) (w 0xcd411b877e8f6f 0xcc3da47b98662 0x163e2af858e8f6b 0xfa23ddc4650929)))) (q (q (q (w 0x9c420447bd87b6 0x1ed23e0c4650f7f 0x51428247c387b6 0x82411047c5886a) (w 0xf8e1f184a48f8f 0x882252c6f30a09 0x1f123e4c1d1040e 0x51c3d747c58dca)) (q (w 0x14b423285568f5f 0xd5c35247cb8a4e 0x170c23047cd8642 0x1f4610582248f9f) (w 0xe5a3e9c4f30a39 0x1b723eac3390562 0xa9c33d47d788d6 0x171c23047d9854a))) (q (q (w 0x1f76232840a8fb7 0x14b23e3c1d10f8d 0xc841a947df896e 0x1f8e18b832e8fc3) (w 0x1f9629f82150ef1 0x1f160a381430f89 0x6340c382150ee5 0x8d414341878a7e)) (q (w 0xd5c19087a6846b 0x1e9e13882948ee7 0x1f9e17b82ff0541 0x94e19c82b104a5) (w 0xf4a3f4c2bf07a5 0x12dc20547eb875a 0x1fb629b84650a46 0x19429184b70811))))) (q (q (q (q (w 0x1fb629b87ed08ca 0xe7e1d4839f0b55 0xd4a295c5370a55 0x1bc23f7c0a304ae) (w 0x9ac15046f18852 0x1fce15283e88fe3 0x91a3fac0990019 0x13b428147f78642)) (q (w 0x1fee0ef82268ff3 0xa323fec2f90529 0xa323ffc295003a 0x26419c480184aa) (w 0x11de0b984769007 0x1a123c8c7910dba 0xca4006480589d6 0x2026235871a900f))) (q (q (w 0x202e26c853709cd 0x1f42406c04b017d 0x1edc112417982f2 0x8c421983e8901f) (w 0x204e12d82849023 0x16f240ac03704d1 0x205e21b823d0b3a 0x206621982370cf5)) (q (w 0xf5a40dc4ed0a0d 0xaf41fe47e98fd2 0x1704231481d8582 0xeae1d583d4903f) (w 0x1f02410c14b0219 0x23419a47c189c2 0x9ec20548238472 0x9ee26c85150812)))) (q (q (q (w 0xf4a412c2d704f9 0x126c338482781ee 0x20a617a83d88ce3 0x61a415c4530d4d) (w 0x1d720c3c4df08ca 0x76c363403d807a 0x20b629a872a8ebb 0xf5a417c3a707a5)) (q (w 0x96c1fe483185de 0x166411e483388aa 0xe9c1e8423d8ab2 0x10fc08d83f2906b) (w 0x1024032840a906f 0x20e61ee83f280cb 0x15923c0c2330f01 0x172441dc0a7015a))) (q (q (w 0xb3241ec5ad0532 0x15d42d642c7858e 0xd7c138828c859b 0x21061838496907f) (w 0x1ebe0ef87af044d 0x210e1ad830707b1 0x211622882050d59 0x2ea423c3dd0985)) (q (w 0x212e0798849810e 0x11c4426c26d0811 0x1194291484f89be 0x138c3df485189be) (w 0x11ac1e2852890a7 0x1a9627186a490ab 0x200242bc2450671 0xd6c22088018ffe)))))))) (q (q (q (q (q (q (q (w 0x144a42cc841060e 0x112426684f503f2 0x217612283f490b7 0xce242fc4db09cd) (w 0x11441fe48618562 0xd24021834c90c7 0xd742a784e68087 0x10ec1f9486589ba)) (q (w 0x148c23b852690cf 0x215e269885688ef 0x1d82394c0fb0e51 0x1d8613a83dd024a) (w 0x12be25784b90085 0x882434c0f10441 0x5ac249486b81ca 0x55e0ab844c8927))) (q (q (w 0xfda436c32510ad 0x13343ac486f87ba 0x138c13884108eb3 0x186030807090e3) (w 0x7fc3ac4071860a 0x1b2c1eb430589ea 0x91414646cb8182 0xfd2439c26b05ee)) (q (w 0x11ac24a4875820e 0x21e613e834890ef 0xd3243dc0ed0441 0x12f41f8487d864e) (w 0x2206183829690ff 0x16ea441c16508c5 0xf143eb40df81be 0x1ffc15982548b77)))) (q (q (q (w 0xbec4044255851a 0x201a3ebc53d0536 0x138c1a5834d04f2 0xb5c01f827e900f) (w 0x1022404c28d052e 0x138c3e6488589be 0x119426f84108f9b 0x1a6e1b1869a910f)) (q (w 0xff42008165023d 0x222e21785029113 0xa82419c41b1065 0x198a17ac2f505fa) (w 0x212217ec41d084a 0x165c0d6488d81ba 0x223e0f285068b2f 0x1422448c0ab067d))) (q (q (w 0x224e0f281ab0296 0x1b061dc820f0d81 0x8823fbc3570fed 0x225e078889583c2) (w 0xcfa360c0ab0d81 0xd5c42b46a98d52 0x137c39548998642 0x3fc1eb489b88ca)) (q (w 0xf743df40ff85de 0x1efe154828485df 0x146a44ec2b304a1 0x30244fc4eb074a) (w 0x39c41740ef81de 0x9ee232827a905f 0x1be2450c36709cd 0x9412848a3874a))))) (q (q (q (q (w 0x11041818496804b 0x55e15c8156914b 0x226a15cc53510b5 0xd842d7485b8a62) (w 0x1dbe20a876e8b5f 0x1fb244dc4150f85 0x136c03247ed89be 0xc16298830480cb)) (q (w 0x5e2439c35710e5 0x13843c840e981d2 0x1e4620f879c82f3 0x1f2a3cec17d0ff5) (w 0x152442c47cb89be 0x103425884108ff7 0x1fe042807e881b 0x1b72042c10b035d))) (q (q (w 0xac401244118a66 0xc740538340804b 0x163c0c140a784ba 0x216612e83fc8b1f) (w 0x127c19848a787b6 0x22ae017811e9153 0xfa2456c25d0681 0x127c11888af8856)) (q (w 0x27e04f87f48463 0xf5a11ec23d065d 0x1d5207ac2ed01ea 0x3ac2e742ed8dca) (w 0x59424040eb81c2 0xfc1a546e582ba 0x10b435a434b8076 0x1d561f683eb0552)))) (q (q (q (w 0x1c8627182710e41 0x1fd605583b1067d 0x2fa33fc1990cfd 0x1a62458c0ab01ca) (w 0x21aa34cc4dd0a86 0x1054308486b841e 0x83c43d48b38c1e 0x14c2ac8568916b)) (q (w 0xfe600883f8916f 0x22e62c2857d023d 0x22ee22082ff0919 0x180a45ec43b092d) (w 0x141c24e84eb035a 0x146c15f847c8c07 0x2ac05d48bf88b2 0x103a461c0e51183))) (q (q (w 0x2316271812504f2 0x2242463c0910d89 0x38c06048918772 0x232e04780bc9193) (w 0x1ad2389c71307e9 0x3ec1eb44318862 0x35606a80ba919b 0x20b2467c4df0a49)) (q (w 0x39436d482d89be 0x5240a683ea91a3 0x235607e822491a7 0x235e0e681d70b15) (w 0x6aa46cc1df0d69 0x115c35a48db832e 0x237e275850491bb 0x238644485630afd)))))) (q (q (q (q (q (w 0x10b6216842b0d69 0x23c471c2330665 0xfb441083e891cb 0x1b7e04086de9043) (w 0x146a473c1990355 0x1f8a474c3a908ba 0xebc19e48eb8466 0xf5a19ec25d0636)) (q (w 0x8243e942e585ca 0x13bc0ea8504875f 0xf6c119879091db 0x87e0be821e8f23) (w 0x162238bc0fd0e2d 0x1a12104c20d0412 0x12641ff474f8e9e 0x58c0b383fe91df))) (q (q (w 0x1a8611986a091e3 0x23ce16482bf0901 0xd0247ac5330f09 0x23de41d856504ca) (w 0x141247cc2c50d4d 0xe241504435886a 0x13bc28248fb86f2 0x7a409c859289df)) (q (w 0x75c08481b08273 0x10d60ef84348b27 0x13ba47ec3070519 0xe2c2ef44ef83a2) (w 0x1e62480c60d11ff 0xe2c2f1479989e6 0x239e0ea88e69207 0x2416103820b0b09)))) (q (q (q (w 0x152e2a4854b0c41 0x1f72467c465119d 0xfc23eec4df07ba 0x6dc302490787ba) (w 0x242e04785f29213 0x8522adc9090ab5 0x10fc1f9490d887e 0x6742e2490f8226)) (q (w 0x76c28445c5896a 0x244e2f986171223 0x24562b280310681 0x3f4041883b017e) (w 0xe741d18299062a 0x245e18a832f002e 0x1c5248cc49d0355 0xc541978917054a))) (q (q (w 0x245445849178d1a 0xa6418a80830156 0x1c6e232871a922b 0x5c2ad83b71229) (w 0xec43468315065e 0x6d425f83f68763 0x142408b84d50396 0xec411b82a90c1e)) (q (w 0xcbc116868d00fa 0x183a1d8c617062a 0x6ac08383e707ea 0x76c2138507093a) (w 0xcbc11685f31226 0x1a3618a855b0762 0x244e0e681d70b11 0xcc4346808f0c01))))) (q (q (q (q (w 0x17ea1d8c3150762 0x24041d84601811e 0x245c18a83310112 0xf6c1f643b18ab6) (w 0x135408b886e8ab7 0x245602480be8d1b 0x6160c2818b027d 0x222248bc0ab1119)) (q (w 0x24242f9491b87b6 0x246e2bd891a9213 0x7f248ec2d70a45 0x22ec289849702da) (w 0x22ee268844105fe 0x88a33cc0ab0cf1 0xec433c42238f6e 0x64440487628763))) (q (q (w 0x20c04685648cf3 0x1ede0a182268ec7 0x147a404c45b0a39 0x52c0d5491f8932) (w 0x154c2a486289243 0x249622d847e9247 0x249e0d68149021d 0x9e1fa8157004d)) (q (w 0x102a0a9c11302a5 0xe9c37c415788d2 0x1bce37987349253 0x227239ac7a51249) (w 0x8e1fb83f30046 0x177a218c42f0861 0x1d5204ac00d012a 0x39405d47558932)))) (q (q (q (w 0x120c160847e913b 0x136429c84e69257 0x14407c80be925b 0x11c426f8410925f) (w 0x10f412183f49263 0x24d61b783949267 0x24de09f874702ad 0x1e7a0d3c1a707d9)) (q (w 0xb3c13f479f83b6 0x43a49cc293052e 0x643c1493b8aee 0x129c25883f6927b) (w 0xf961f28332927f 0x2412418c0fb1061 0x3e436749418abe 0x250e17f84968d9f))) (q (q (w 0x21024a2c08f1185 0x23c460425584aa 0x6bc0eb810e9083 0x83c35548c1835a) (w 0x251e00881b08d57 0x7044a4c1490271 0xddc1c382a09297 0xae615c8214929b)) (q (w 0xb6c3c2494f8a4e 0x103216dc4f50a4a 0x110c10a478588ce 0x254601283f28887) (w 0xf74266843b07e2 0x116c22c875492a7 0x1d563cc85210a3e 0x119442d8443091d))))))) (q (q (q (q (q (q (w 0x4741fb4187830e 0x133443344438492 0x20b6239882c90b7 0x21ba239c4730815) (w 0x20b2433c2490232 0x7b60f681f9042a 0x196a0fcc3071179 0x1e1210ac65d0832)) (q (w 0x1d1c239465d84da 0x1bb2239c4df027e 0x119c42646ed8486 0x11be237848c8f0b) (w 0x15822fbc0db0bed 0x13143ac84b712a2 0x2282416c43b0a86 0x70c101484d89b6))) (q (q (w 0x22860bd89128407 0x1c8222ac45511b9 0x138c177472186b6 0x2376263885e85df) (w 0x8c22ddc5330b75 0x152445242318842 0x110e26a8442914b 0x1fd20fcc54903f1)) (q (w 0x10643b547f58636 0x61e29f81868ed7 0x8f20fcc1f90ff5 0x105c453423d8efe) (w 0x1fee0f388c6882f 0x229e26285451099 0x302463c5bb1299 0x53423f495180a2)))) (q (q (q (w 0x1abe15b86ae92ab 0xe540b5836f0a51 0xc1421d88bb091e 0x13d43ac81fd08da) (w 0x2442ef43058a62 0x255e2a1885e9177 0x1a7626284d90d39 0x25660be817b0b15)) (q (w 0xc1c0fe846d0919 0x13d429883050eb2 0x1c3c23943058876 0x1ac4329470f830a) (w 0x256e417860c8d63 0x257621184150c69 0x2574319841d0cb5 0x8563bd821492bb))) (q (q (w 0x18d631b84190c69 0xf523bdc36509cd 0x66c0d7495f8506 0x6c4085859692c3) (w 0x258e110820d0b26 0x8924b2c4690929 0x824450c2211142 0x25a61ee86d092cf)) (q (w 0x8220b5c16b027d 0x464127496b82fa 0xe2c2f2496d87ba 0x7742c4496f8706) (w 0x25ac11341cf839e 0x78c2c441dd8442 0x4242cb496b83a6 0x4c1f649718362))))) (q (q (q (q (w 0x77409a891287db 0xe0c304413592ce 0x177a4b3c3b103bb 0x2ec07989738722) (w 0x183405583b10c12 0x6640d6496792ce 0x25de184829692eb 0x1ede0eb87b70361)) (q (w 0x18124bcc24b0541 0xb143e7497b9146 0xb161a186a90b92 0x8fa2e4c2a708fd) (w 0xa9414345998b32 0x2036056880c8f9f 0x1aa419f8167042d 0xe0c2f44217858a))) (q (q (w 0xb164b380870722 0xec4162896f0c7d 0xb164178967010e 0xb141d883830bf1) (w 0xcfc41785fa867f 0xb4c150433f858a 0x76411045f98556 0x1f6e2c587da8bf7)) (q (w 0x215a4b3c4cd1071 0x133c21d824510fe 0x21fe48b85de899f 0x1d62336c13b0cd9) (w 0xefc428497d896e 0xbf617e8634877f 0x212231ac0750141 0xf14498484981e2)))) (q (q (q (w 0x25fe154823a9263 0x1182338c6710e11 0x1482230c51b02ce 0x59440f49818426) (w 0x105e20b87110b0e 0xa241428013047d 0xa4612282908e23 0xfb62a3810b07d9)) (q (w 0x207e30984250c0d 0xc3c15782ab07e1 0xc3e4518618855f 0x228e312841d0c35) (w 0x167a4a3c9470181 0xfc146483b9076 0x6dc2f94983852e 0x26161c1895a836f))) (q (q (w 0x8d22fdc0f10bf5 0x29c4704235809e 0xe442f448e184ba 0x1fc3a885628723) (w 0x6ce0d981328ea3 0x1d520b6c16d0265 0x8cc37846b98d72 0xd6c1a444218842)) (q (w 0xd541a446f18786 0x119c3ba47558642 0x261e25683488eeb 0xcc2069c0d301a9) (w 0x109c2e840d58daa 0x207415f869e8dab 0x5e629981788d3f 0x9f24b5c96b0b2d)))))) (q (q (q (q (q (w 0x7643c1427d8086 0x1fbc14440918122 0x2a42b247ef817e 0x17524c4c299014a) (w 0xd222eac0e501c6 0x262e1e0835b04d6 0x20a2404c2131011 0xd22414c35b0782)) (q (w 0x1384208498d897a 0x129e2538986931f 0xd42378c4e10de1 0xa823c7c8290f1e) (w 0x1c057498786ee 0x11c413b88849323 0x2fc00780ba9327 0x1ebc3d98584932b))) (q (q (w 0x13841e188f4932f 0x30401687b891eb 0x1dfa3dcc8230176 0xcd4198802d0026) (w 0x10024ccc0bb0182 0x226c05f802f0062 0x182c1d886089337 0x187e1d8861e933b)) (q (w 0x10e62c585bf0871 0x22d22dfc3a50ce1 0x1e2c1a1467183b6 0x1b541fa478b8dce) (w 0x6c40d68107093a 0x261431f499f83b6 0x1a1c37849a18762 0x10ec4b349a38786)))) (q (q (q (w 0x263e1e1898e92cf 0x204e35a881d1025 0xcc24d2c2c30d69 0x1d2419849a78632) (w 0x16042c681808e93 0x8bc217867a9353 0x26b61cd86fc9357 0xff24d7c2bf1331)) (q (w 0x113240ac3ff102a 0x109c28449b1856e 0x26d610287169367 0x1af608586bd0109) (w 0x1a8a0d1c3c30345 0xbc05e49b789c6 0x20c04685629373 0x10240b884789377))) (q (q (w 0x39c36b49bd881e 0x21c36246d7875a 0x10a4e0c1e7137f 0xef402149c38782) (w 0x13f43878884938b 0x214423284b709f6 0x126c1a0470f8a7a 0x23cc22c86a68683)) (q (w 0x140c24d86e8910b 0x23ce04080048dd3 0x88e1ed88f10445 0x203e1ed88f1101d) (w 0xcba4e3c26d1001 0x12c47046a18d42 0x9dc3ba48e1809e 0xdbc16a89788eeb))))) (q (q (q (q (w 0x138c1908807069e 0x157c025879a85ab 0xbac07383d68f37 0x138c13b871e900f) (w 0x1c7e26b880284ef 0x200e0a68147044d 0x272604381e70361 0x60a38fc3250e3d)) (q (w 0x158c2c680ad122a 0x8840af85890b02 0xa9411f4915844e 0xef61de887c847f) (w 0x23f24e5c4c710dd 0xd7c34c48fd84e2 0x5140a181b0939b 0x274629e87ba939f))) (q (q (w 0x250a4e9c7d907ad 0xa7c1cb4445888a 0xb4c4e349438536 0x102620489bd0536) (w 0x2820b9c173027d 0x12ac13d4007800e 0x5540b940a190be 0x5560e18497092a)) (q (w 0x8440b9c4310a05 0x1ef24dec4eb0426 0x1d7c03249d58826 0x7ac115475f89b2) (w 0x1dee264877a93af 0x130a03dc1a100f5 0x1d403b834d06e6 0xb5403c84c280ef)))) (q (q (q (w 0xc8403b833906e2 0x1de1ee84e309a6 0x241a03cc4e30ee9 0x12c2af42d5887a) (w 0xeb41e8434d809e 0xdce29f885086e3 0xb4c16786870d01 0x1a0621487bc859f)) (q (w 0x1ee2343c4530e9d 0x20021d4c3d30752 0xae416d474f8562 0x13844a742db89c2) (w 0xeb437e47758a6a 0xb6e29a82da8dfb 0x9c41ee8171081d 0x103e23a847909c6))) (q (q (w 0x5e223ac0371171 0x13843d541798786 0x147a3d5c46b0792 0x13843f2446188c2) (w 0x1541378290929f 0x27661d086b48523 0xfba37cc3ad0df1 0x2c00341498292)) (q (w 0x2e27d8476800f 0x23621f7c34d017d 0x1f2446a82270416 0xb7c1d548d981fa) (w 0x27761ee815293b7 0xad600f82b504a1 0x8cc214856711c5 0x23ce04588f28acf))))))))) (q (q (q (q (q (q (q (q (w 0x5aa15ec2bd0d3d 0x2ba0a7c1c3029e 0xf0c1a487650652 0x21c2f3416b89c2) (w 0x29405489408387 0x294054855e8d3f 0x82c103855c9283 0x1b2619586c893bf)) (q (w 0x20da195c32b0da5 0x93c00646d389aa 0x93c08e800c849f 0x93e19384f6823b) (w 0x13de269897907e1 0xc8c19c837d000d 0x57c15386b4906f 0x1ecc11382210a12))) (q (q (w 0x21c07747b38f5e 0x241c012896681df 0x1c3c31340258876 0x220c34a49078c42) (w 0x134c42348838ede 0x68e27081a2908f 0x15644dd831911c5 0x12c02785710aee)) (q (w 0x1264431852c8633 0xa9c3df486389d2 0x59c35342a78dee 0x13144ab47bf8cee) (w 0x28629b80a092af 0x2712376c4cd0dd9 0xd6c47e4967864e 0xb3e1e482ce91fb)))) (q (q (q (w 0x271a0aac14f02a9 0x8cc35049798536 0x258604089608d43 0x266a204c4db0811) (w 0x1074332499b882a 0x105432f49c58c72 0xc1c4e849c78cca 0x181c20e861093c3)) (q (w 0x1a3634685f293c7 0xb52399c08f0e65 0x13ec1df42d58486 0xadc22743bf8a7a) (w 0x1bec0b4840a889f 0xa820b4c4df096e 0x17aa4f2c2fb0606 0xa824f3c5e3083a))) (q (q (w 0x23f403c87210486 0x90e0a183ea80f3 0x1a8a30fc61f0c39 0x10a351c4e307ba) (w 0x23e247ec4e10786 0xafc35342c38586 0x59c20142c18582 0x8fc143416382c6)) (q (w 0xb3c1ec41678512 0x9f613e84a6847f 0x1fc2201c74f0519 0x11943af474f8712) (w 0x14fc3dd475f8a6e 0x23e613782948f77 0x161c1a687cf0511 0x118e23185c10b86))))) (q (q (q (q (w 0x21922e1c5830ef9 0x12b413e477d898e 0x1b1e0f086c684fb 0xf561d182df07a9) (w 0x2082106c20d0ab9 0x238c0278319093e 0x101c29643198182 0x2a43b1440786a6)) (q (w 0x16b41a680c1017e 0x140a3e7c7930532 0x10dc0ae816111de 0x1ad4105880f044a) (w 0x16ac2de87c90f5e 0xb944ed87ce886f 0x5ec46c45bd8f12 0x1ece3d983d68f9f))) (q (q (w 0x39c2de482183c2 0x238e05583428b7b 0x214a410c0f71041 0x3c418c4853931a) (w 0x13fc48789368633 0x2a27fc3dd0952 0x51c4d4400b853e 0x19e214fc47d0902)) (q (w 0x7d42f94679860e 0x259c4e182a083eb 0x5e00b85c2926f 0x214a369c3dd0da5) (w 0x214e271827106b6 0x125a4c6c3c70015 0x654185822b121a 0x8ae0ea87a0832b)))) (q (q (q (w 0x21f2154c2a9102d 0xa323d0c4e1078e 0x1fa43dc481784de 0x1fa60f388de8f73) (w 0x191243ec18d0889 0x21d2327c64f0762 0x179243ac427045a 0x1fa22f2c5e70762)) (q (w 0x23b435a490d884e 0x270e0a581b091db 0x1ad24f4c1e511be 0x324f5c2110426) (w 0x2684323401b8036 0x27b60ed81b09343 0x18624f7c6f50c09 0x24424f8c6170d9a))) (q (q (w 0x54c1f98617084e 0x17cc1ee84c70226 0x24460dd86050372 0x272c1f9824b0899) (w 0x181a4f9c3dd098e 0x26c42b082450e16 0x185c07e86f50c12 0x131c496869d0c1a)) (q (w 0x18140dc85f307ba 0x26c630989110376 0x6ec46e83750aa9 0x1b5427b45559362) (w 0x17cc30b84eb0aaa 0x18640dd86050372 0x102c38c82d71362 0x15561ee84db024e)))))) (q (q (q (q (q (w 0x1dc15082b709ed 0xcfc30588c5001a 0x1c6420582d70aaa 0x6e41ee84db024e) (w 0x14344f9407792da 0xf74263807707e6 0x113203bc91111ba 0x272c1f982b30a1a)) (q (w 0x244446e83dd098e 0x130c0cb81ae856f 0x174a0cbc5f30a16 0x158415a806d12a2) (w 0x181c1578329032e 0x23144db80fd001a 0x131c2a2899d0c1a 0x242c0dd860511ba))) (q (q (w 0x41c0dc80770c12 0xb5c09681310232 0x26c438c872302ea 0x136c15b81270816) (w 0x27b430b406d87ba 0x242c15b810700da 0x6e42f980770c12 0x130a036c1bb0c0a)) (q (w 0x41c27f832311b6 0x119c30483f309ee 0x76c03286f5090a 0x150c2a786170c1a) (w 0x6ec2f9860500da 0xf7426384db0372 0x6e419f406d91ba 0x1b41ac860b00ef)))) (q (q (q (w 0x5d636785d28263 0x940cbc70b0c25 0x6ec30280fd098e 0x2672012c6070262) (w 0x2672098c36506be 0x94306836306ba 0x1b12012c06d0262 0x242c30282af83b6)) (q (w 0xade0dc81bb0be6 0x182401284678c2e 0x1b43068363090b 0x13de04586de898f) (w 0x13fe30982eb1069 0x13fc13d889f0c31 0xd64303860b0c2e 0x94036848506ca))) (q (q (w 0xf74263806508a2 0x1960e6867e804b 0xa82036c32b0541 0x1d74381424d849a) (w 0x6e42f980250c1e 0x182a13dc6130c2e 0x242c19a432b8156 0x6e4012860f0466)) (q (w 0x182c1ac86090467 0x9ec098860700ee 0x12f439d86a48263 0x9c4485840901fa) (w 0x119c34e899d0372 0x18343028131004a 0x181a13dc32d0376 0x184a119c27b0466))))) (q (q (q (q (w 0x1814306827b8e9a 0x21c4b944098376 0xa54168828a88cf 0x28c23380b9008e) (w 0x1f34138838d0ee6 0x183407e833f0c16 0x6e42f981bb0c0a 0x181c09882330c12)) (q (w 0x1d7430740b98812 0x6e42f980b90c2e 0x6ec3028613004a 0x242c39e83328173) (w 0xa2e37a86088467 0x132426282d18c2e 0x185a19fc1b90be6 0x24b42a286190f3e))) (q (q (w 0x6e42f9833f10be 0x4c40dd86050172 0x2e6012860f0c26 0x1412098c1df0b15) (w 0xbb219fc1ad093a 0xc5411942ed8852 0x6ec44e8604862b 0x2c443284cb1216)) (q (w 0x153c34d86090146 0x2c626d860d0172 0x186435286970c15 0x185c05084ad0c0a) (w 0x229c1b3884d0376 0x183405c854f0162 0x182418a860a8163 0xd9e3668616862b)))) (q (q (q (w 0x17cc18a835d0d32 0x153c34d81bb0c0a 0xd74461860a862b 0x181418a86190142) (w 0x1a6c304890b0376 0x136c30680b90a9e 0x2c60dc80250162 0x1c5a18ac1db12c5)) (q (w 0x22c04085630412 0x10d407e880d062a 0x18644da875e8413 0x183c05c8209062b) (w 0x6e42f980b1004a 0xc52104c1bb0c0a 0x2c405c820909d6 0x6ec30281b90be6))) (q (q (w 0xc5641385de8413 0x284204c6710c31 0x1824104860b06b2 0x18140dc85f30dea) (w 0x6e605880b90376 0x904150812b0cb9 0xd7c3f3883f0f4e 0xdbc30586070172)) (q (w 0x6e4303860b0ee6 0x200416e86c28413 0xf3214ec271053a 0x9414e87e712f2) (w 0x6ec30280b1079e 0x182c1af80a10c32 0x82405c81b90c0e 0x1f9c09587a6804b))))))) (q (q (q (q (q (q (w 0xd2425e8327136e 0x182c1af8271004a 0x6e430380b909b6 0xa841208608804b) (w 0xa5412b826d0dd6 0x6ec4bd40a1852e 0x2c401287ed0c32 0xdf418a42098172)) (q (w 0xe6c05881bb0c0a 0x4ac050426d8412 0x9b41e587e70cba 0x1dec1b285370c32) (w 0x181c05883cf09b6 0x9419d80b90372 0xadc30440258412 0x1dc30b4025804a))) (q (q (w 0x1fac30c4077804a 0x4ae30280a181fa 0x6ec09583c70fd9 0x2e403b860b0162) (w 0xa8409486d88257 0x11941e48345081a 0x1dc2a1860b0fda 0x2c4012861712ae)) (q (w 0x1814050812b0172 0x1ad2012c0b10376 0x2640da40778fb2 0x10a437940a1833e) (w 0x10342fc82948163 0x71c47640b98526 0x4fc0b6840a8257 0x244c8416d8e8e)))) (q (q (q (w 0xf601e87668013 0x2e20dcc2f50ffd 0x1b72020c03b0082 0x1b205cc4710792) (w 0xa94241406d8342 0x8262c185988343 0x9b60f289210a09 0x9f214ec3b10c15)) (q (w 0xf0c25484a7123a 0x11dc14d839884fb 0x57445c42b78016 0x139a01bc47f006e) (w 0x184a18ac4c50a8a 0xe0c30b417582ea 0xa8417a88f8868b 0x183c38389d48797))) (q (q (w 0x2a1e6c6130c22 0xc844c5400b89c2 0x22c05e440b89ba 0x1fc2c44477809e) (w 0x127c1f286b280ff 0x22321f2c08f0942 0x2742f944859282 0x11b42498524813b)) (q (w 0x5060a087788927 0x17ca217c42f0a11 0x1e94240419f833e 0x52c3b5448188b6) (w 0x3c404387b68297 0x17440a189188953 0x50e0eb8803044e 0x17ca0fdc1fb0be5))))) (q (q (q (q (w 0x6d42f941118222 0x26e04d85f2836b 0x17ca04cc0990be5 0x13442f944ad8996) (w 0x131e26b85f2898b 0x17ca265c4d50be5 0x6742f94115822a 0x7be0f785f2833b)) (q (w 0x17ca0f8c1f10be5 0x46c2f94117822e 0x6f60d281bc8237 0x17ca0ffc1ff0be5) (w 0x7f42f944d18e82 0x91e12385f283fb 0x17ca26ac7f70be5 0x694301409f813e))) (q (q (w 0x136e0d2860089af 0x17ca273c5c50be5 0x110c2f94095812a 0xc1618285f28887) (w 0x18d2101c1a50405 0x1c7c2f944ff834a 0x47608e85f28a0b 0x1a285c1a5106d)) (q (w 0x6941194007834a 0x28605085f2834b 0x17ca119c6d30be5 0x1aec04241b38366) (w 0x442fa42398472 0x16ac49d40138026 0x1fe439a812a8a1b 0x4ae2758429117e)))) (q (q (q (w 0x14961dd83b313d5 0x4ae20f88190255 0x150e049893d0361 0xfd22a2c05101dd) (w 0xaae21e84970556 0x153e1d983bb1379 0xf0c0b5834b0795 0x5e416b829b06ee)) (q (w 0x130a0b5c98f06b6 0x2c21e5c4fd033a 0x10a43fc86b5046e 0x15861ad87a68aab) (w 0x7be0ce81ef0369 0x210c17a87210015 0x215a005c3c307b2 0xfc04f811d097a))) (q (q (w 0x476282828d052e 0x4c22ccc4e10fc1 0xd5c3ca413183a2 0x1d405745c58642) (w 0xef43f8834e8be7 0xd3e1ad8937015e 0xef61fd83cd0c2d 0xf362ef89c10c2d)) (q (w 0xdd4150840b0c29 0x41c2ad440b8702 0x13ac39c822d0142 0x186430788b30c2e) (w 0xe141c183cd0816 0xce444c82770b8a 0xd6c3f883c1094e 0xdd4150835100ea)))))) (q (q (q (q (q (w 0x9dc30883210702 0xe041ba82a106b6 0x177433140a18642 0xf3633286670cb6) (w 0x6e147834b0035 0xd2e190824510ae 0xef200dc3370035 0x129c19c822d0696)) (q (w 0xd2c00d83cd0642 0x1fc42e283c104ee 0xc841ad82a105ea 0x2841c083750706) (w 0x2bc01d85b88037 0x9ac1a8801b0142 0xdd41c082a106b6 0xddc1c387f08037))) (q (q (w 0xf7426583f28077 0x51e0a382428143 0x138427d83c70a45 0x13040cf834e8487) (w 0xdd4150426b896a 0xbba1a5c3810673 0xf0c11f434f881e 0xd4608b83f4847f)) (q (w 0x123a1c3c7e7052d 0x23920a7c72b029e 0x79c30b43bd8efe 0xab41cb43c18bbe) (w 0x102e0f386c4879b 0x176a253c8cd0b9d 0x3bc2ec44c181de 0x270426040ef8bd2)))) (q (q (q (w 0xdec07784a7008e 0xc1c18582f70542 0xa3402382dd055a 0x177a077c2450526) (w 0x215c03e86170816 0x9fc16a83970646 0x134c19d89851286 0x173a16ac3cf01de)) (q (w 0x1b2c06d80fb032a 0x72c37e85f10a7e 0x17bc4cf86c50bc2 0x1f443982450c7a) (w 0x21cc31e40fb9132 0x102e07986ca832b 0x91444c807d01f6 0x70c20585e681f7))) (q (q (w 0x3ee12282d501f6 0x27220e1c3831341 0x9fc4b482d5820e 0x3bc32b85e91286) (w 0x30213fc0fb0386 0x12542a9840b8baa 0xa8402d812f05ae 0x12cc49f885700fa)) (q (w 0xe041ba8307048a 0x19e2097c5af008e 0xa82253c2450aa6 0x102a259c3dd0f0a) (w 0x21b403e804700b6 0x4bc25984a7001a 0x9fc2d783750702 0x9fc2d7805901de))))) (q (q (q (q (w 0x196448683f081df 0x134c3d4868f0962 0x4be00d8321048a 0xdbc1cb82d51265) (w 0x226402c84ff025e 0x6c2f481950cae 0x4ba13fc0fb01de 0x196203ac89900ea)) (q (w 0x121c24482430fd2 0x3401083f5084e 0xa5c1e6836f00ea 0x65432b85e904fe) (w 0x3ec07788990036 0x16bc1cb4021848a 0x133c25e80550166 0x84003850b10ae))) (q (q (w 0xa42003c24509a6 0xc94150800d05ee 0xa8417b88168043 0x215c04b800c80eb) (w 0xe3c1be80750042 0xe1a010c245000e 0x1c1be802100b2 0x110c0064007848a)) (q (w 0x215c1be84bd00ea 0x1c282809d071e 0x14140064021848a 0x260a059c245000e) (w 0x91a03ac07505fe 0x2ca077c443097a 0x1c077824500ea 0xd4424581b280eb)))) (q (q (q (w 0x344c1803f008a 0xc8c42b850501de 0xfe122800700ea 0x30407180eb0bb1) (w 0x8401f8293008e 0xc8c42b807d06ea 0x1d400689830616 0x914003850501de)) (q (w 0xd5c417860a800f 0x1c1b0860d000e 0x860cf84c2800f 0x7f201fc4b10fbd) (w 0x21b2022c50f08de 0x2640064075812e 0x1aa204bc89909aa 0x215204cc3a508a6))) (q (q (w 0x46c0da40b38a7a 0x3be1d6879881d7 0xf5c41082bf104d 0x1fc207dc50709da) (w 0x7344ba411b86f6 0x8b408385f4825f 0x65604783f107e6 0x23ba0d9c4850b59)) (q (w 0x91e22984810dca 0x160424c85a11029 0x23ba13fc7d30a3a 0x10020aec7a502ba) (w 0x12401782f30832 0xcbc05f849f0062 0x2343b186e31282 0xa4614c85ad1332)))))))) (q (q (q (q (q (q (q (w 0xb3214bc0ed086d 0x640878317045e 0x23c3998331066a 0xcd41528998845f) (w 0xb563a281b4859b 0x522049c0930471 0x22418c4149829a 0xed416340918122)) (q (w 0x1a120a6c2c108ba 0x243a11cc45311de 0x2762160c3dd09a6 0x1c3a163c3d313b6) (w 0x6740b642f38786 0x741ee8153096a 0xbde08c84cd10de 0x5b417fc4e31339))) (q (q (w 0x54c17b81b503e2 0x25b41ee88670046 0x464266886f003a 0xbde4b682fe83e3) (w 0x31a17fc6f70c31 0x22ec18981c503e6 0xf5c06d8335065e 0x1824309860705d6)) (q (w 0x8b400e801f02da 0x216c433886f0046 0x25b41ee84cd02a6 0x185a00fc2f70232) (w 0x109c38940c785fe 0x182408c808f0c46 0x7e00f861712da 0x185a0b6c96d0c11)))) (q (q (q (w 0x109c11681f10cf6 0x7c34681190142 0x9c4378401f82da 0x264c25b83728143) (w 0x7043e9416d8792 0x6bc25088d28383 0x46a0e2c9490272 0x1ddc0ba411b871a)) (q (w 0x6340ac41f18c0a 0x7ce16487da831b 0x884254815f0b2d 0x30405d8227005a) (w 0x1792175c08703b2 0x3217bc5e7130a 0x1bb4427847300da 0x13341ee89dd0ec2))) (q (q (w 0x7c33985fd09be 0x7e33985fd103e 0x14b435a845112a9 0xba41e9839b0742) (w 0x2672036c3d705c6 0xa8217fc60b130a 0xeaa18bc3c70792 0x75c46b86b50f0e)) (q (w 0x874036431981da 0x138427a82070416 0x183400f861301da 0x172c10282ff11ea) (w 0x81c3c486b4803f 0xf5c11082e305d2 0x1b60be817b01da 0x20f210ec5bd0c11))))) (q (q (q (q (w 0x2ac1d387f5132a 0x13844c6432381ce 0x2e626f80b8864b 0xc12005c35b0015) (w 0x13d43ba4305800e 0xdbe266886e865f 0x1f2a0fcc01b03f1 0x138413e437b804a)) (q (w 0x5760b0815c84fb 0x101a0b0c4151105 0x14c40a7438789be 0x1162888044829f) (w 0x4a0a6c2630299 0xf6c4cd4013811a 0xd6c17a828c84c7 0x132c08b83f6851b))) (q (q (w 0xe86052834c872f 0x1bfc2bc808f0219 0xa6435081491046 0x108c3f187b10e96) (w 0xe962af89968293 0xf5c15f881b0f65 0x98c40783a4876b 0xc6c47b85c6874b)) (q (w 0x29c12e841702c2 0x64c080876c8793 0x440d7405d80ba 0x17ba080c08b017a) (w 0x1be433743f1870a 0x226c01788ca880f 0xcc624d83308817 0xbaa20bc4c70369)))) (q (q (q (w 0x3c404381d9128e 0x26ec4d3856283b3 0x464124802685d7 0x10f412583f4804f) (w 0x167c17087108233 0x12c1a685650b5a 0x134c41c4249809e 0x11643fa81728497)) (q (w 0x1e6427587bf0d4e 0xb1430b41738772 0x43a0b9c1730847 0x66447381ad002a) (w 0x562b9858103aa 0x10f6402854f1055 0x3210fc1d7043d 0x103c169803d0ffe))) (q (q (w 0x9c427182ef07ba 0xc401a80bc807b 0x1ee062807a806b 0x1f404788990c7d) (w 0xb4e02a8292818b 0x110e21484ef0aa9 0x9d613a81250819 0xd320eac1d512e9)) (q (w 0x23c44d2446f814e 0x1c9428e86950d4e 0x18c2239c4eb07b6 0x106420e8655000e) (w 0x124a240c6530d62 0x110435781fd055a 0x18f20fec4c509ea 0x72c06a44418f56)))))) (q (q (q (q (q (w 0x9d62328274890f 0xb3e23582cf0929 0x12264e380071389 0x8ba0abc12302ad) (w 0x35606a81e30f02 0x25f442d40898112 0x124e06a85de8917 0x62e21f818b092d)) (q (w 0x13841e188fd10f1 0x1fc423589a2892f 0xe261c483790542 0x8d414482bd0791) (w 0x107412e88e11022 0x1c340b4423587b6 0xa2623289d102d3 0xaf604f88610671))) (q (q (w 0xce630485510c1d 0xad43c181cb0319 0x44c21f83f5045a 0x636304808f0672) (w 0x2cc29384fb0541 0x275a059c4e10786 0xbec15042b58206 0xefc0c887bb0db2)) (q (w 0x1d4c1a543c988ca 0xdd417a434b86aa 0xe04345836107b2 0x21f411480b28703) (w 0x562059c3c3129e 0x17e089805f0312 0x566306821d0c0d 0x62634f85631141)))) (q (q (q (w 0xa62036c06d044d 0x8a646c821d92b2 0x12e425788250691 0xf6627085270a52) (w 0xaa224dc1fd0541 0x1fe4041808d074a 0x21d419a42a98fc6 0x23fa253c7330c46)) (q (w 0x185c47a82050bf6 0x12be0ec85ee8953 0xbda254c4a902b1 0x12a430b838b03b2) (w 0x178217bc6f502b2 0x5e415d838b0112 0x71c419850c8113 0x6b40d8849d0942))) (q (q (w 0x12a64d585431036 0x79411788a91065 0x18a43c884a98952 0x1894313808f0112) (w 0x2260ac82f70c3e 0x81430d85fb1205 0xec4317863911ea 0x564044861b0dea)) (q (w 0x81443489008113 0x12c630b83cf11ea 0x109c07882cd08f9 0x114428989010dde) (w 0x263c262838b0576 0xf3c29984f502f2 0xbf425881cb0c2e 0x2240ac899d0c26))))) (q (q (q (q (w 0x5f4027869e8113 0x88411380c10176 0xfbc2c244b181ca 0x82c0be83ef8d3e) (w 0x88411387c9011a 0x184c07287930962 0x2fc05489ba8967 0x12d63c9834d0182)) (q (w 0x39410589050b12 0x162425a8584897b 0x39425e822502f6 0x12cc30981d103be) (w 0x22630386050112 0x50c040808b07dd 0x39425882070416 0x226044860887df))) (q (q (w 0x12c627088c70c2d 0x562259c2070979 0x1d2225ac0890962 0x50425944bd8eee) (w 0x14f40728221040a 0x21da0a0c4e10786 0x45c15582a105f6 0x203c40942ab8a7a)) (q (w 0x1cf440c88eb07b6 0x5dc1bc82ab0c1e 0x1ddc07284b3044a 0x5040e881df0a02) (w 0x12d417b80890c22 0x26744f1860702b2 0x59445c40898c12 0x22604486048283)))) (q (q (q (w 0x24c13182310779 0x177c30781a501ba 0x23d41c582b90576 0x1844309861702f2) (w 0x1544254861282f3 0x6dc0bc8611011e 0x5e6303808902b2 0x5e41e1818d129d)) (q (w 0x2220bcc08902b2 0x5e43034089836e 0x2264ce86090112 0x89a0bcc2e30755) (w 0x82c1038319043a 0x1e5c0bc85ab1142 0x3a42c4418d8f12 0x2a40098563116e))) (q (q (w 0x19d43c980c10f6e 0x3a42c241a580ca 0x1e4c0548941116e 0x39404781a481d3) (w 0x22430282810463 0x63607e818c8573 0x17a15cc2b90c11 0xc5c3d1405f8892)) (q (w 0x17c09f816f02e2 0x13d408b81330726 0x9a4444405f80b6 0x183c0b7c3db04c6) (w 0x73c0df85df00be 0x23540bb817b043a 0x168c03681cb003e 0x174c2d585ad0afe))))))) (q (q (q (q (q (q (w 0x3fc3cb878902f2 0x11ec1d882810c1a 0x26bc38a401f81ca 0x3f42ef86ef104e) (w 0xae400f808880bf 0x67c006401f8c2e 0x132c0148027036a 0xe94307823d022e)) (q (w 0x16c03e8083011a 0xed42e982cd0396 0xf4c3cb8831057e 0xa0430680fd07ae) (w 0x22400f850108f6 0x93a00fc6110572 0xf7c15083c709ce 0x1eac298830503fa))) (q (q (w 0x185c013c4e1098a 0x7c15c80890c26 0xb3415482968053 0xf4c15f87d90f5e) (w 0xa04306871501fa 0x184400f80890052 0x8dc457401f8c0a 0x1b63c482908053)) (q (w 0x22200fc01f1339 0xde43a7408382d6 0xd6c184805b052a 0x24ac03b8482811b) (w 0x12fc16a40778ff2 0x132c1fa83f3045a 0x11fc22b807681ff 0x7440bf80ff084e)))) (q (q (q (w 0x5d42e981cb03be 0x1de08b847b011a 0x1dc0b8c6ef0979 0xffa03bc6170c22) (w 0x77c22a83fd006e 0xf6c3fc84ef0a12 0x184430787071032 0xde30b807708f6)) (q (w 0x22203bc42701fd 0x7c23d8083006e 0x20a01bc6050572 0x20e15c8089004e) (w 0x12c207fc53d0711 0x184c07f860502e2 0x7c04480370106 0xafc166401f933a))) (q (q (w 0xf4c15f806c806f 0x3f420a89d30e2a 0x224140860d0c22 0x7c33980270c2e) (w 0x9e30280890572 0x259c3d085f30369 0x1de4135839902aa 0x45c265818b1266)) (q (w 0x3fc183835b09c2 0x19cc45983c30a7a 0x20c044801f0572 0x7e304829d004e) (w 0x185c1e9839b065d 0x177c30687fb01c2 0x1b62538616804f 0x23c03682db06fd))))) (q (q (q (q (w 0x7a041c01f00db 0x2622013c083004e 0x39c33a81790f12 0x183c1f280930052) (w 0x9c10a80298c1a 0x1da2013c99d0c26 0x22ec15b84b90e76 0xd6c00580db0206)) (q (w 0x182c270816b0786 0x22401385410762 0x39c3dc4027803e 0x1de0e580768107) (w 0x182400f8027036d 0x1b4041860e804f 0xdc1e94083811e 0x20c2ef80f307ae))) (q (q (w 0x1c1400f808f0c1a 0xa74059800a806f 0x9c29f8089006e 0x7c0db8609003e) (w 0x30407480ba803f 0x13e4433800c804f 0x54c150813f064e 0x4941ee86ed099a)) (q (w 0x6f201bc6a30246 0x104006408389ca 0x2843b281b90652 0x1061ad872104e2) (w 0x1abc1e3837f0729 0x2e40f684cd065e 0xa2044c6170a6a 0x20c30980890bfa)))) (q (q (q (w 0x1b43834029803e 0x1fec04785df0c46 0xa614e80290106 0x14fc121816d0541) (w 0xe6c1b9406d88ca 0x185c28183d109d2 0x123c0c382dd084e 0x14fc232860d0f76)) (q (w 0x20c00f80290322 0x226498894c8053 0x1462e980511191 0x183c1ee899311f5) (w 0x2c40f86070ace 0x185c3fd85df0206 0xf24309808f0112 0x20c014829d0a82))) (q (q (w 0x213c01b400b803e 0xdfa014c4df07ba 0x3f43dc4037909e 0xdfa050c60d0c0a) (w 0x6d4093840d08e2 0xdc25f80a100fa 0x17c0ff80290c1e 0x181430680fd0f2e)) (q (w 0x9c40058613098a 0xa630b801f02b2 0xf7408b84cb0e6d 0x110c3fc87ce806f) (w 0x183c1eb82e305d2 0x1e7401b85fd0e0e 0x184c302860d01fa 0xa6005801f0052)))))) (q (q (q (q (q (w 0x14c40fe82430541 0xb7c0a4405f8f56 0xdc39e860f0e2a 0xde302860d0c0e) (w 0x49c0da809b0129 0x81444b85df09a2 0x12fc1e9839b06f6 0x1f0409184b70956)) (q (w 0xdc07e827510e2 0x17c30b86050c1a 0x7c26f802908ca 0x24a430540298016) (w 0xa630686050052 0x14fc23286d900d9 0x6dc01440378322 0x22430b40298016))) (q (q (w 0xe1a02fc01f0052 0xc9c09982190012 0x4ec09e815109f6 0x1134128801d049a) (w 0xfcc1fb89930566 0xf0c1ee81170996 0x2c01480890082 0x1ba4307401d803e)) (q (w 0x7402086070e0e 0x267402f801f0052 0x14f42dd849a803b 0x1f7409482aa8083) (w 0x113c246405f877e 0x1f5c15083030e1a 0xefc29e804100be 0x7c26f801d08ca)))) (q (q (q (w 0x2c0db80290016 0x3941f782208017 0x2c304401d83b6 0x7e1e5813e8017) (w 0xa626581fb01d5 0x2782020c2e5058d 0x14f423288cf02d2 0x14c445e405f860e)) (q (w 0x1f610382c680db 0x14f41df85b10541 0x1c9c2cc408988ca 0x181a04ac2570506) (w 0x26e302860d04f6 0xe3418b811b0691 0x2861ab832109c2 0x5e43e487890451))) (q (q (w 0xa8c05086130c2e 0x2c2e283250542 0x3402a828e8167 0x141435b83cd0596) (w 0xa84120835709aa 0x183407e80b28173 0x2c27280a10aae 0x165a04dc09b0c0a)) (q (w 0x29402785631226 0x1edc05d80c10152 0x2ec05281888167 0x304054804f0f6e) (w 0xb9403e40e18176 0x50c110860702be 0x3ea03ec1db0e3a 0x1f430b40e983c2))))) (q (q (q (q (w 0x2c220860d01fa 0x1104005407d8136 0x10da075c09b0c2e 0x181c17289db0f12) (w 0x3f423d861113c6 0x183404d80eb01e7 0x18a41c284ae81d7 0x3fe1c285e081f7)) (q (w 0x28c07d801d111a 0x22341c285e2803b 0x17b200ec0a3003a 0x28c00e888d070a) (w 0x1d5416b84110346 0x2c1aa8321092e 0x1ce200ec4e10136 0x45c124841709da))) (q (q (w 0x2bc1298073033e 0xb9c30b80b10012 0x8b41968285050e 0x131c1908355080a) (w 0x27c309860705fa 0x95c16b8411003a 0xd5424b88fd0eaa 0xc84270809b0346)) (q (w 0x201c30640098016 0x26e4e085de803b 0x76309801d0c0d 0x28c1c2888d0bbd) (w 0x6dc005801d0346 0x1adc2f740098012 0x28c2e280a11096 0x2c27080090f52)))) (q (q (q (w 0x2c62e286b6815f 0x26c05740fb8016 0x6c306800901f6 0x82057c0090016) (w 0x25c16584fb07be 0x2bc26384d50172 0x171405080430692 0x1384004801b06ae)) (q (w 0x197a004c00b0642 0x3a2010c6650d2a 0x1dcc00e40a181ee 0x26fa00ec00b0012) (w 0x185c1c285df0782 0xc841aa8277129a 0x2be005801d0012 0xaf2020c1430081))) (q (q (w 0xc841aa88fd04ee 0x24057801d098e 0x3ac30240098016 0xdf41c787f0803b) (w 0x141c4318610815f 0x79c0768221040a 0x185c30685df0c0a 0xd5c1a48257015e)) (q (w 0x110419084e1003a 0x62a05cc00b0012 0x584307871105ba 0x11ec005832d0a2a) (w 0x28c29d834c81d3 0x95c04a83530fde 0x161c2cd85c101d2 0x276c3c482e50b5a)))))))))) (q (q (q (q (q (w 0x1384308860701ce 0x14fc004800b0642 0x25600484e10fca 0x90c228809b0041) (w 0xd243f88257015e 0x2541ab8007088a 0x64429f87e50c1a 0x110419084e10172)) (q (w 0x102010c00b0012 0x3b443d82070416 0x185c303860503b6 0x1dcc00480370882) (w 0x86010860d0016 0x2bc0cf86c90fa9 0xd241ef82cb013e 0xd5c00384d50086))) (q (q (w 0x131c220832109c2 0x24010801d0083 0x7601081b70016 0xdec01f81570df5) (w 0xd1c129403f88ca 0x221c13c800d00f6 0x7bc4238115024e 0x56c37d813f033a)) (q (w 0xfc10282210262 0x131c220832109c2 0xfe04e8773006e 0x7ec20b84bb06f5) (w 0xa6401f81110cda 0x276c3c482e5013a 0x181407e80a10bbe 0x110401b86170c0e)))) (q (q (q (w 0x743b980090042 0x228a00ec60d0016 0x22ca010c01d00fa 0x24010803f800e) (w 0x17fa010c00b003a 0xc444e089e703d6 0x62c247811908d6 0x12244ae843f0226)) (q (w 0x14fc0c8800b0882 0x2427087e50276 0x240058021007e 0x6dc4514021803a) (w 0x1224010804101e6 0x7424080090882 0xdc04140218016 0x7a01bc0210012))) (q (q (w 0x1f741ee82330246 0x1dcc01b84c70ee2 0xc84270801d0042 0xb3a00ec00b0012) (w 0x11ac29184fd030a 0x6c1aa82f3092e 0x1384004801d0a7a 0x26b4004c00b0642)) (q (w 0x2600483c30c1a 0x4e200ec1db0391 0x260435a401f8382 0x252c0d740218e4a) (w 0x1ff41504037835a 0x10ec0ca403f8fe2 0xe2c329404187ba 0x137418a860c8087))))) (q (q (q (w 0x1f605480ba80f7 0x20e12d826109ed 0xddc45287f103f1 0xee01d8402812b) (w 0x185204dc0e7032d 0x63430d409f8376 0x26e04d8637013e 0x185404d835d0c19)) (q (w 0x2be1d78474813f 0x1bfa05cc0250c21 0x1b82074c63f09b6 0x1ea075c6090e7a) (w 0x1ee30a809f0136 0x1812076c72f0c2d 0x8fc1ec801d0bee 0x125c1e18539070a))) (q (w 0xc8430b80250c1a 0x26c03d80ed0376 0x198200ec615013e 0x18aa04dc6450aa2) (w 0x182204fc6450dea 0x1ec30b81bb13de 0xec01d0c2a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,216055242866692),(3,132506520821961),(4,17114521721),(5,17114497145),(9,46732801024005),(10,14499703846868267417644),(11,27203930345656096844718101),(13,123709488275657),(14,1080982121491660853),(15,314474250737466603459238527004),(16,314467903286734919235539517484),(17,73752924623208216073109653),(18,2040039),(19,210471569741605672610028486660),(20,8449410521610939695156),(26,4764893191),(27,307028474880416613800310177812),(29,626466576952128181862454132937),(30,628946084029577262529404018834),(31,65894427130823216108544136),(32,76473561187227784719278133),(33,1139537160098857056),(34,9335137983170331779124),(40,9664274452),(46,8892344039765556920453),(47,9408924972110761763006),(48,62871706577752443885592712),(50,46733606740021),(54,9408979020804116840624),(56,72845344589573134576918664),(58,8449581680389965193363),(59,8449347436026951868468),(60,8892371100951109099721),(62,2147647495),(63,2140029502324369170438),(65,31133160611323677587709973),(66,454892702778163205),(68,9408924972111030395086),(70,1013428127148515473),(72,31435797935129352936628253),(73,55531041890309),(74,9335137992516717584560),(75,8449577176790337634356),(76,4685981958111478079510),(77,9371972926716181553205),(78,117108525670452),(79,9371900858127027773493),(80,68725986828317),(83,56630687899667),(87,38387453376252003156852775),(88,1148536116775297181),(89,2693517397877519024148),(92,2039910),(98,69219268282666969377185813),(99,17047715948),(105,6375858196),(106,3136297813437290094612),(111,69823350874141),(112,4169292959168841646100),(116,8265096163674661920821),(117,125358554284085),(119,8523620411),(122,53331213131793),(127,1013427027032145948),(128,29140413759493),(139,15369281588),(142,69218973125758446107918388),(149,38388007003780587782316085),(151,35738087759892),(154,14905541230836763238432),(156,37479061866046405432672284),(160,499931447428440070),(161,562985691106353184),(163,468429893160804397),(165,38387859393793699971702821),(166,572025879065714767),(167,77078356160951922378768573),(169,139103590695085),(174,572014334193311791),(177,468430990793498671),(179,802216581217963555740656402436),(183,54172004156271720790790975113199681568),(185,69826572378165),(194,16174760113),(202,9003074083391569305653),(206,12550823988),(208,4169450606597887270960),(210,3136270787441479385108),(211,31435797993673398306627605),(217,3320765255823653052420),(218,9002857882567748780084),(219,1581108),(225,139102583955552),(226,20605143555348208803257764455995637780),(227,563017031214342189),(234,68723436593172),(236,4362510365),(238,16980385876),(247,9002853371271070253108),(248,1135039060378878096),(249,33854018585813373099032620),(250,139101174472756),(251,495453140528439334),(252,76473450434696950452895920),(256,139100905914525),(257,7084410015748688412725),(260,30226466282644251840389124),(262,14352138882237063446572),(267,314470623664994976676645617668),(271,508942496181952557),(273,31435871794158843229233184),(277,8389091381),(279,3689731663596089679916),(280,46734076551221),(282,311998673296395312063893397577),(284,4685981958661636341798),(291,4685981958661636489263),(293,1062976521022120100),(298,42540184490400455946929042787837460656),(303,14647106647829904506884),(305,544992186538917895),(310,563017027187785773),(318,633902378175055681099770028232),(319,21103725755664602350500046195415957548),(324,77380661425349872177651920),(325,116556621684789),(326,8302016736099055485124),(332,224306412503116),(335,279807698175818434919547650064),(339,4686036001855420047430),(343,68723839246356),(346,77379554359468629979152541),(352,1085494519158972589),(353,69827377619015),(354,16979255349),(360,138552692711477),(361,972888033719779463),(364,67625669918740),(370,53331481927712),(373,222656808927236),(374,4612194982366663901220),(375,1071983720276877513),(378,123709689569481),(383,2072790),(391,139644487000129),(394,1139547611433017560),(399,14757800630218742456338),(401,436896997845860425),(405,1753111),(408,8255086612),(412,125358553243701),(414,572013783632502857),(415,563009331076177940),(416,67625804152854),(418,15101239420),(421,9445818456958974992544),(422,218257957208073),(423,76775645023141755612676297),(424,129757741613108),(435,138546988458037),(439,1139537714687279268),(440,8523620432),(448,9445881507353623863456),(456,1139533865322020892),(459,125909249589300),(463,1824027674583752780),(464,218257957249033),(468,4685927911616608993300),(471,69826370871355),(472,712789),(479,1148550411634614491),(484,9445881516150925041857),(490,436896997912944672),(497,4501496501875354517541),(502,3837377684773577949189),(504,1135030815450693660),(506,129757741613220),(508,3689546993467687772166),(515,1144052852139499585),(516,1143983031338934325),(517,36573806527532011868184583),(519,76775645059170552631640265),(523,7859159749997756579892),(528,563012082606973001),(529,8322211893),(534,34156176249234388490338350),(535,68727060668476),(536,37783101318059662709833774),(538,563017030409134125),(540,37480722248663321169739820),(542,69827377897575),(549,68723839205405),(560,110621398517234025747955790),(561,20937612838342158098752098853233999890),(563,139102515535893),(567,1787985682753986569),(569,2576175536109455283082613892792364),(570,319787462467878951),(571,40135731363845),(576,8486511197329034125408),(578,218256615120900),(579,103909553512468),(581,9445872508951535780004),(585,5755766999851559460884),(594,4612172464368527114300),(598,16712114228),(613,16443547700),(619,1143983028855808020),(631,68726725025851),(658,572009384579162156),(661,1148554810352132309),(674,40135731421201),(675,29139205685253),(677,1157564208629153856),(680,55531042054197),(684,213856219611140),(685,468430992873914404),(686,213858904293420),(687,218254266122244),(688,8523409190181431484552),(689,222652312633348),(693,3318025),(694,3350793),(695,3318043),(698,3252517),(702,3252519),(704,216057927548972),(705,213861052039244),(706,217707194990636),(708,222105241501740),(709,224854020571180),(711,277313379838514083846355468292),(713,454899300049461268),(715,18135842856281024290144260),(718,3318085),(722,3318087),(724,220458121805900),(725,222657145061452),(726,217709342736460),(729,69823350931488),(735,4685981958111478079561),(737,27203930345656096844718084),(740,4169459613797410512944),(742,508942496181780497),(744,563017030878896181),(746,12886081569),(747,69825297104947),(750,69827377897573),(762,382843355278901268),(766,131956697145449),(807,139652339761278),(822,12886466733),(824,572025878662881333),(825,131956831363177),(827,69827377741886),(830,6510272582),(832,4612194982366798454852),(833,130857387319462),(835,4685981958661636407358),(836,51682885394454),(840,8523849788),(841,68723839246365),(843,69827377684545),(844,1139547611097399511),(846,140204713124056),(850,8523368657784919367830),(853,572019281996005441),(854,69827377872958),(857,46732801359908),(858,3320765255823988736044),(859,14295875741),(860,38387564205355027548061732),(862,3984965149811403816965),(863,67623522172948),(864,8523538497),(867,563012082606809117),(870,69827377504309),(871,62126769537041),(872,1031448573777617060),(875,69826572460105),(876,1153054011731583152),(877,69823350833184),(883,4058752127208035762198),(890,68725181521973),(891,8523849836),(892,8523620417),(894,1040481),(896,125357748035604),(897,2039872),(899,131956697178221),(900,572024230469492830),(901,62128917127200),(909,633902378433359641026944958668),(910,562985691106377760),(912,1040455223679312073),(914,38387490413869084560539692),(916,62128917299217),(918,105561640116277),(920,5704671252),(926,125357748035653),(927,2039860),(929,68727664648261),(936,14942191480071667204102),(939,463922444504735766),(940,9445872513900143747260),(941,69827377684542),(951,544992186539229222),(952,125357748330601),(953,1040453574143418569),(955,138548934615101),(958,1121528813736173783),(961,382843355748802580),(964,6510305312),(965,5192928283521803164900275335512086),(966,37480722248671019093557292),(967,9445746393866841956372),(969,5704515603),(972,8523595835),(973,1787969186388131844),(978,69827176046639),(982,9408979020803647135934),(986,468430992672219143),(987,292763115857379348),(990,486445941273698372),(993,468430992873545735),(994,563007134804353069),(995,572025876515348512),(996,68723839295520),(998,1040449725718405270),(1000,35737349513248),(1001,69826370846779),(1017,3984965149814424215629),(1018,745559),(1021,68725181423645),(1026,572025879736934462),(1027,7584096329),(1028,69827176570927),(1029,1148554810553671896),(1031,3837386693622905561120),(1032,4612154448320548937801),(1038,468430992672694351),(1039,131954818097257),(1044,9445746393866841956512),(1046,76473745654667421163258044),(1047,794711),(1053,178676478173188),(1054,28413077566733106960474116),(1056,47834460495904),(1058,131404458352765),(1060,35737684910102),(1064,9445881521099398504670),(1065,8781690634309627207881),(1068,4058752127208774099017),(1069,1139543212245663908),(1070,1062975420436652196),(1074,1121530463808921815),(1077,8523358268),(1087,10469695541),(1088,8892344072204908527752),(1090,4686036006805034360880),(1092,10847153946333888954374),(1093,68727664943181),(1094,3557007382),(1095,68727664451629),(1096,8523538514),(1097,68723033915437),(1098,562985691710226461),(1109,161631296610313),(1110,463918595878494230),(1112,5839003656),(1114,69825498456124),(1116,261234070108037126),(1120,88255274473445787856699396),(1121,5839003668),(1125,46732801130504),(1128,8523358256),(1129,468429893160902701),(1135,69827377856572),(1136,3837386691975114727433),(1137,6308945990),(1140,572024229798355023),(1145,216057591799814),(1147,15089900570890291265540),(1151,16980385820),(1152,16979329052),(1155,77077544396099341609861184),(1156,524340),(1161,1819489987679658030),(1162,2271845296823081182909463617748996),(1163,5838905373),(1165,14462715784781162397702),(1167,69825632911422),(1169,1157557610485874752),(1170,4685981960860726591535),(1171,88255274419400942188396548),(1172,6510272577),(1175,40136536670225),(1178,1008928926306238620),(1180,69521204585161854402232454),(1184,26642407428),(1186,47834460594229),(1190,16980385998),(1193,9335137995816192082120),(1194,4169459613796068098093),(1197,1835095),(1199,3579091728801565245449),(1200,3557064723),(1202,9445818460257039810735),(1205,1000271571706995785064201109508),(1207,139103321096220),(1208,30527590793274302167826436),(1211,8302007721202883371144),(1215,11953981098307493601284),(1216,69826371108911),(1218,16980287575),(1219,139103322095820),(1220,405366852517289988),(1221,9076811512392852299977),(1230,1753300),(1232,139103255052384),(1236,2361444477154332344336),(1241,15905824828),(1244,21441953300487),(1249,490925348289355796),(1254,1139547611097391305),(1255,29140346839060),(1263,213859374194732),(1265,126457259958377),(1266,132506252427473),(1268,572025875709927444),(1272,139654888693813)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2718151,get4 s2718151 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2718151 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1c0c30c86f90c19 0x16c4bb407b8c2a 0xc541b340ed845a 0x1374381807b0c32) (w 0x1ee00e861506be 0x3ce1af869d0c2d 0x3cc05886930bbd 0x1c0c07986f50c12)) (q (w 0x7630a801d00f6 0x202a03dc7030c29 0x19c430b40b184fa 0xd9c32c40f38c32) (w 0xd6434c80f301f7 0x22d430c40f38efa 0x446079882d0396 0x4442038671013d))) (q (q (w 0x1df430680f30436 0xd6434c89f0813f 0x4462a8860881e7 0x18cc316808f0751) (w 0x27c07980fd0672 0x26e04d863a8227 0x3ce04f80f30226 0x132434c886501f5)) (q (w 0x3a431840fb86b2 0x1a641ae80e98ca2 0x44e07980fb013e 0x44c30b86cd0135) (w 0x185404f80f301f6 0x80a04dc07b003a 0x4b41fa409f8cda 0x24d415682b100da)))) (q (q (q (w 0x11b4100809f0f5a 0x1374416843b029e 0xb4429583cf0436 0x26c29580eb0a56) (w 0x1b630a801d00f6 0x2c204fc77d0c19 0x3a429b802506ba 0x26c036809f0a56)) (q (w 0x185a036c615003a 0xa2a04dc409139a 0x273404d861701f6 0x185400e806d00f6) (w 0x2734168807a8137 0x74036809b0a56 0x1af42e1401d8c2a 0x5e2148681002e))) (q (q (w 0x1b62a989650569 0x120c22d80671351 0x19e08483e708fa 0x1e2a04dc5410701) (w 0x97427a852f09b2 0x74305409f8836 0x7419588488163 0x181a074c5df00f6)) (q (w 0x3ae05c860d0b7e 0x2e430c832b013d 0x7430a860b01d6 0x26204fc6170c0e) (w 0xd9434e86190156 0x3ae17c82a08133 0x7430580990c19 0x2e404f86170c2a))))) (q (q (q (q (w 0x744ce40998c2a 0x18241a286130132 0x26600e860b0762 0x15602c80550019) (w 0xa4c49c826f0d6d 0x94122807500aa 0x1c2c317405586ca 0xe9c03d80fd003a)) (q (w 0x16603d80fd07a6 0x10bc3078413002d 0xf4c1d1839d03b6 0xa0402a80b10c22) (w 0x9400e80fd00b2 0x1ec19680e90c2a 0xe14309860d0132 0x1ec4a2860901d2))) (q (q (w 0xe9c05840178162 0x1ec30680fd07a6 0xe0c34b8616803b 0x13241b1880b0c32) (w 0x5c058801d0c12 0x2c4420807b0c2a 0x100200bc07b01ca 0x5144aa401d82ca)) (q (w 0x186436b8612804b 0x2043cd858480ab 0x87c0e6817b0116 0x83c2d986db01c2) (w 0x15602a860c80b3 0xc8a03ac0870669 0x2432482e507aa 0x201c073801700aa)))) (q (q (q (w 0x1ee1a280558c1a 0x1d639e807511fd 0xa8415d838b0925 0xf740ca8377088e) (w 0x23c3088075099a 0x15430b82810c12 0x79c26b407580f6 0xe842c2407b810e)) (q (w 0x2660ea80c10176 0x1ee03d83850bbd 0x26404fc08f0c11 0x71c02a807b1012) (w 0x2c630c807509d6 0x16340c08885045d 0x71c2128421002a 0x2024304801709d6))) (q (q (w 0x154058807b01c6 0x1d4366807509d6 0x1d444b540158c32 0x30405280a9009e) (w 0x165a03ac087111a 0x1ee060804b009e 0x5c4e7814b0361 0x21c1c183f08163)) (q (w 0x5c21280250162 0x20c06040b988a6 0x126427883fd0506 0x1094123880905ce) (w 0x1ea041c453002e 0x1d4304801f011e 0x20c02c8453068a 0x2e404f80b080b3)))))) (q (q (q (q (q (w 0x5c2128059004a 0x16600a805508a6 0x1d61fe847507fd 0x7c0d684a10332) (w 0x16ac2ca81e880f7 0x127427881ad0107 0x91c40482e105ce 0x114c212807b026e)) (q (w 0x9405840b9802e 0x5c21280b9004b 0xd1430440b188a6 0x39406e80b1011e) (w 0x186400a805500b2 0x16421e861880b3 0x114c0124015802a 0x5c004860a804b))) (q (q (w 0x127c4704059802a 0x16b412f82868163 0x20ec0b340b98412 0x3a64c2861681c3) (w 0x2c645880b11159 0x3ce2ef85450ba5 0x1541c2887f00b1 0x5600b80150016)) (q (w 0x156308824b0c1d 0x184a02cc0b501c1 0xe0c3204015802a 0x33433b40b5811e) (w 0x32e06080bd0196 0x394468815d0165 0x1ad40b186ac8167 0xcf415389e90e4a)))) (q (q (q (w 0x75412e841d029a 0x224c23940cd802e 0x23dc05c84a30456 0x16b414c808b08de) (w 0x53419e82a7019a 0x5c053825d083a 0x336198851c8173 0x1832070c6f90c09)) (q (w 0x254c38040fb8dfa 0x18441c18609011e 0x5414080fb0c2e 0x182c004861881fb) (w 0x3f408ac0170227 0x106266804081fb 0x85a07ec42301f9 0x414079411988ee))) (q (q (w 0x211403640f38206 0x142036c553092a 0x1fec2ef806d061a 0x3cc1a58609011e) (w 0x184439685530322 0x3ec07e80150c16 0x2ac1dc811880a3 0x14600a847b00a2)) (q (w 0x2432c4105822a 0x257c05f41198c8e 0x2ac33e83a701ce 0x964151883c8237) (w 0xe6c1e283430542 0x18441df83c9120e 0x186408d860d0a7a 0x11ec3fa80ab08ee))))) (q (q (q (q (w 0x1460828051002a 0x50c040820b0b1d 0x24bc0258221044e 0x22c407288c308ee) (w 0x11ec02881db0156 0x14608280fd002a 0x25342ef82bb01a9 0xe0c304808f0716)) (q (w 0x5c08980fb0c2e 0x1e24172802081ab 0x13ac47480e7075a 0x3f64f481d50043) (w 0x8ac01084eb111d 0x41602880d50043 0x49622f82130d59 0x43a082c1050c19))) (q (q (w 0x36c4b0834b0222 0x13c2a98099069a 0x4942c285750196 0xd2a088c9e903aa) (w 0x444047860901e6 0x54082860b0aa6 0x11ca079c0d500a2 0xf6c40882a106d2)) (q (w 0x1bc006810f00c6 0x174039896100e2 0xd342f08193061a 0x36c06e85d50aea) (w 0x2642c28047009e 0x3f431081250196 0x5c20e81d513d2 0x17841c28620801b)))) (q (q (q (w 0x23c04380210c3a 0x14400a80f3001a 0x3600b811301aa 0x3400b841d0165) (w 0x98c0b3402180a2 0x16742b1834d04c2 0x17620e85890b0a 0x1740ae82130449)) (q (w 0x21ac0e68017083a 0x204045808f01ca 0x1740eb886a80bb 0x454028800d0042) (w 0x2e40748608801b 0xbfc30b40218762 0x59a031c33b00bb 0x15dc2ac859d0096))) (q (q (w 0xcc0a0404b8ae2 0x128c42c8401115a 0x107408781af0942 0x1002019c01704ba) (w 0x79425088590282 0xa1c00c81b1035e 0x97420e8001009e 0xcfa027c01703aa)) (q (w 0xcc037c1e51386 0x75411a804f0096 0x29c20e83b104ba 0x8423d8063002e) (w 0xb2400e84628067 0x22b4373849f0636 0x29c12e841d0eae 0x23cc48d401d802e))))))) (q (q (q (q (q (q (w 0x22c00e80ad00b2 0x97423d80210066 0x3400b841d0762 0x183a006c051002a) (w 0x181c308860b05de 0x60423f8451002b 0x162421c839f0e52 0xdc200ec5810b1a)) (q (w 0x76077801d05d2 0x2fa010c5c9053d 0x1ac03485471282 0x10e423e847f0302) (w 0xce2c0858d0b0a 0x261c2a681031051 0x185c306860b0bbe 0x10c2f5404b8c0e))) (q (q (w 0xa8c02540438cca 0x542288033009f 0x604010401d803a 0x22340608941009a) (w 0x54228803301ba 0x16142c6801d010e 0x8443e9401d8b02 0x7600e801508a2)) (q (w 0x8622d83ad1301 0xfe40604051803a 0x37444680a50152 0xa6c0258087035e) (w 0x202424e801508f2 0x11ec00e815b00a2 0x74c0d6401d8a2a 0xecc21640518332)))) (q (q (q (w 0x16604286bd0bae 0x212034c3e3035d 0x37424283ed0942 0x14604380510b0a) (w 0x42c0cc81390361 0x19c05e406b810a 0xfa44a082a50176 0xecc2c286b5085a)) (q (w 0x6b40d884a10bae 0x19e03584590272 0x1c605d804f1311 0xf9c0348335063d) (w 0x60402984830006 0x15b42da80bd05e2 0x16a44c480e30b22 0x1ac2d582990b06))) (q (q (w 0x1ac038804f035e 0x664279851f0766 0xe22c805100ce 0x1ad421681a107d1) (w 0x38c0c0836d009f 0x157c2c6807d0192 0x6640cd85810b0a 0x145c01b84a10946)) (q (w 0x14403580030a32 0xac05f400388b2 0x13a01bc94101ae 0xe40c080d1123e) (w 0x250401b80b701c6 0x15bc2c280510186 0x20404585890ac6 0x147a027c5810b1a))))) (q (q (q (q (w 0x13e02784f10766 0x69a033c3e30355 0xdac03340698942 0x60417880d90906) (w 0xae05f80490056 0xac05b80cf0071 0xa8c35a823b00d2 0x13c28c85170096)) (q (w 0x163413381211282 0x169c2db85630af6 0x16042c281390b3e 0x204045858b0b12) (w 0x11640288003011e 0xae37e800d003a 0xe631c81dd0c61 0xe43b988530c7d))) (q (q (w 0x23c01587990736 0x114402880430006 0x1bf4305800d003a 0x1474069851a8007) (w 0x14400f81ad093a 0x6c1c886568057 0x23c04380390c12 0x1bf430580030056)) (q (w 0x11f2001c00d003a 0x20a015c42b0fe6 0x6b404283bb0366 0x1dcc0214049803a) (w 0x23c04380390c12 0x14841cd802b0092 0x182c24e849909e2 0x116c01088090426)))) (q (q (q (w 0x3400e8003026e 0x2502001c605022a 0x2ec00a820f00b2 0x39422c8451025e) (w 0x147400886be803b 0x2ec060820f1282 0x4bc2c2801d01ca 0xdc1d980c28023)) (q (w 0x6a42c286b9003b 0x54435820f039a 0x76409a856f0ac6 0x394008808b0102) (w 0x83c00e8520802b 0x158c0728451075e 0xebc2c485850ade 0x22c040801508a2))) (q (q (w 0x5c08981d90022 0x5ec07287d08023 0xe00680030022 0x1e40c8892304a9) (w 0xd6c00d83070c0a 0x184430382710c1a 0x3430986fd0c16 0x4600b81130006)) (q (w 0x158402380e50181 0x195405a872105ea 0x5631b866b0c92 0x18b200ec0e50349) (w 0x18e431883830462 0x5dc04a860c8043 0x54010861711a2 0x179c1c58646802b)))))) (q (q (q (q (q (w 0x1be402180150c9a 0x44001800d03b2 0x6c3064003822a 0x18342a6878e8023) (w 0x17f4177840f0c0a 0x11ec0088609011e 0x5630380170012 0x18340fc81910c09)) (q (w 0x181c13880150c26 0x232c05186a4802b 0x158419980470626 0xa3417a808f045a) (w 0xd6c00d87210c12 0x181c13880150cae 0x15c41068224802b 0x14c39888c102fe))) (q (q (w 0x3042b5802d0026 0x19404781350176 0x177c04685d28043 0x182401080f90c1a) (w 0x5c0ec841f0022 0x195405a801c8043 0x23c013401d8c82 0x183c072809300ca)) (q (w 0x3400e86090082 0x5401086170022 0xc30886fd0c0e 0x182c00b8113001a) (w 0x3430340038846 0x2ec073860c802b 0x119c3e680a30036 0x8b41b7860e803b)))) (q (q (q (w 0x41c08486090f06 0x2402010c1e30362 0x27c30880210dfa 0xc3088015003a) (w 0x185c00b833b0226 0xc162860a8007 0xc0407540038c2e 0x5c37e8112802b)) (q (w 0x1064012807a803b 0x72010c453002e 0x2c327402780c6 0x4600886068057) (w 0x23c39889270d65 0x1484109811e806f 0x5bc22e83bb03ee 0x15dc2bf85a1006e))) (q (q (w 0x4c3c98563000a 0x5c04780c100fa 0xcc152829e800b 0xce0478453004a) (w 0x13c440e82a50f19 0x202412389250932 0x23c012803302ba 0xcec06e8004804b)) (q (w 0x1d62019c0110c12 0x10ec0ca84b7090e 0x184c307854b099a 0x23c20a84190073) (w 0xbac2bb4041802e 0x23c01c4037806e 0x202401282d88073 0x23c01c8021026e))))) (q (q (q (q (w 0x102c3b740258082 0xe600b808f006a 0x25424a830b0bb1 0x71422881bf030a) (w 0x152c4b888d3003e 0xf6c30380210c26 0x117c10980cc803f 0x940498039003e)) (q (w 0x104019800501c6 0x44304808f0676 0xbfc19d811305fe 0x8e40c14005802e) (w 0x304026820f11a2 0x222422e82688023 0x394008401f80ea 0x16042c680011172))) (q (q (w 0x26e42004001825e 0x66c2b180350f6a 0x15c400088c10942 0x609785890aba) (w 0x600089cf11a1 0x15ec2c485a5003d 0x400240118b02 0x18c40628650803f)) (q (w 0x1406f801f12de 0x2f4017876e803f 0x164c00887c3006a 0x5c002833b025e) (w 0x25fc1f5402187b6 0x244c0d4859d0ab6 0x84045886b07b6 0xc0138005003e)))) (q (q (q (w 0x574468401f801a 0xe42c980108043 0x6032800107b6 0xcec010801f011e) (w 0xc0068027000a 0x268406f896e8023 0x84000401f800a 0x4400f83b1011e)) (q (w 0x340018027000a 0x9c0ec80048003 0x18fa008c003001a 0x444b7401f8902) (w 0x401383fb003e 0xda008c003002e 0x2ec0608013005a 0x44072801f811e))) (q (q (w 0x10540068027000a 0x600180170002 0x18ec32c801b0c89 0x70c01540118012) (w 0x1622008c0170022 0x24c01c880f05d6 0x39400f87b7082a 0x440478017025e)) (q (w 0x340138001000a 0x179a000c6170006 0x182001c5f10012 0x160c7805b002a) (w 0x72008c00b0c89 0x1a240804015905e 0x860958016803b 0x963a184330f79)))))))) (q (q (q (q (q (q (w 0x6e305801b0c11 0x1c8402d8005007d 0xd6c30885df0ba6 0x36c07186050c16) (w 0x6c3fd8021003e 0x54000860d0c0e 0x1b42ef4005801a 0x644308801b0ff6)) (q (w 0x181c30683070c0a 0x400680050c26 0x14943844005802a 0x13ac402888b038e) (w 0x17d43b7810e803f 0x220414a822d04ae 0xc1c02380131156 0x15f40658017011e))) (q (q (w 0xd6c0ea85850aea 0x23c037860b024a 0x184c30686070036 0x40068005003e) (w 0x1182002c115002a 0x171c2b1826502e6 0x9b42c585890586 0x84410988e3003a)) (q (w 0x1d6c1dc84a3063a 0x4e05584eb1122 0x18642ef81030135 0x4407f80170022) (w 0x5c30686070762 0x340028013122e 0x1742002c0150002 0xd0c1a083b70862)))) (q (q (q (w 0x277c2b480530062 0x1c740a1822102f6 0x230c05587f5001e 0x1b3c45880e50f92) (w 0x50c48a400f83b6 0x22c0ed80e50f92 0x4002800f0102 0x3600288c3001a)) (q (w 0x3e00286cd0001 0x3c00183850021 0x21c047800d002e 0xc36681188007) (w 0x1400a8001002e 0xabc0004003801a 0x262a000c0050006 0x138c1a7803d0652))) (q (q (w 0xa24428400386b6 0x14f404482fb078a 0x3629e871a800b 0xb4a007c001036d) (w 0x91404b835704e6 0xcdc20b40138002 0x38430640158002 0x12fc00a81f50226)) (q (w 0xe0c21d885b06a2 0x560008117130a 0x44c1c186d70c19 0x4c00a86070c26) (w 0x4e02e8617130a 0x185400ac0010e7d 0x472009c013002f 0x9141ba836105ea))))) (q (q (q (q (w 0xe3c226401b8002 0x4c280809d0052 0x44a00ec001097e 0x284484401f81f6) (w 0x2174368801d0bbe 0x408b8013000e 0x7608d8606800f 0x1e306801f000e)) (q (w 0x1404302877710d5 0x4c0038385036e 0x105a00fc0010226 0x48c23481cb0d06) (w 0xb04213813f11be 0x4c1f0861100aa 0x45c04e84cb03de 0xcac05840218002))) (q (q (w 0x26cc02a40278676 0x24242808777004e 0x4c08b83e1070a 0x9e000801b0c0e) (w 0x237c01087771211 0x15400284270c32 0x9c20e881f13c6 0x45c00f801b0c0e)) (q (w 0x1c009850107c2 0x1f2403f40058002 0x1430a40079186 0x1dc37b4005802a) (w 0xc3a009c0010d22 0x1be4089401b8016 0x181200dc0050036 0x6c484401f801e)))) (q (q (q (w 0x6e00a86150002 0x432010c0010369 0x425640278002 0xae00084ca8053) (w 0x112016c0010339 0x41cb402f8002 0x600081168063 0x1ab40e881df03e5)) (q (w 0xba019c6910cee 0x1524245894d05f6 0x54334402f8002 0xbc0098616806b) (w 0x184c00286090002 0x5a009c01b0c1a 0x1400986190016 0x4600886428027))) (q (q (w 0xeec0be817b04fd 0x114c35588d1041e 0x19cc0078605002f 0x11ec14080030c22) (w 0xcec089800b0026 0x6c30680150c2a 0x2bc11c4003800a 0x31a00dc4530d0e)) (q (w 0x4cc091813f02a6 0x84128802d00ae 0xfcc01184270566 0x6c30883dd0062) (w 0x5f40bd81cb0ba6 0x83c435817702fe 0x207c000802b11a2 0x14005801308f6)))))) (q (q (q (q (q (w 0x18540898003003e 0x144ce833b002a 0xea001c60f0003 0x41c1835b060e) (w 0x4e0148864800b 0xcc35a84150049 0x19dc3d282c90766 0x1f1c10786db0d5a)) (q (w 0x6e00184eb086a 0x2342010c0950c2d 0x8607d802102ee 0x181c011c09111fd) (w 0x185c1c186090e7a 0x84000800301f6 0x185c00287708043 0x1600080fb0042))) (q (q (w 0x7c00280e50035 0x192a002c6130c16 0x1430a401b802a 0x1400d80fb0026) (w 0x4c00280348027 0x1600786050d82 0xa04002841f002d 0x16c2e685d28027)) (q (w 0xbd42b080e5041e 0x3ec00986110e42 0xe0c07d4013800a 0x107c01180fa802f) (w 0x5c304873d000a 0xc30b80130c0e 0x183a009c6150002 0x4c00080050bba)))) (q (q (q (w 0x9a002c60b002a 0x7a009c55d0ae2 0x640094005800a 0x7c36080048027) (w 0x18c00bc113000b 0x5c30a40198c2a 0x7e1c2860c8037 0x51c00340219252)) (q (w 0x3c4225822304c6 0x4401085df0eee 0x14041ed84150762 0x1400d80030032) (w 0x1430c40038c2a 0x11940c98490800b 0x174c30982dd084e 0x3d436383d70a12))) (q (q (w 0x430781e101ee 0x2c1c2895a800f 0x7c407684a48023 0xd8402f87070bfa) (w 0x284110860d040a 0x442ef877701e2 0x86c307861100ba 0x5c4c280090006)) (q (w 0x4600080050016 0x177c005801d003d 0x660088005002e 0xefc4f286d90019) (w 0x3600084650a7a 0xbb427780130949 0x57c00686130e0e 0x225430681770f8a))))) (q (q (w 0x3c4003844b03c2 0x1743b886070032 0x2614008860f0c22 0x140058009002e) (w 0x5430a80010006 0xf0c0a 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h27 h28 h44 h58 h59 h64 h79 h91 h92 h110 h116 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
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
  have u15 := (R (R (R Z3965 u27 27) u79 79) u91 91)
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u84 := (R (R (R Z4018 u20 20) u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2718151 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1546,(R (R Z2618 u59 59) u179 179),Z4048⟩,⟨(R u12 Z462 12),Z1818,(R (R Z2884 u64 64) u184 184),(R u12 Z462 12)⟩,⟨Z818,Z2050,Z3158,Z818⟩,⟨(R Z1203 u20 20),(R u110 Z2366 110),Z3517,(R Z1203 u20 20)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2659,Z4070⟩,⟨(R Z506 u76 76),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2927 57),(R Z506 u76 76)⟩,⟨(R (R (R Z958 u17 17) u20 20) u27 27),(R u121 Z2093 121),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R (R Z958 u17 17) u20 20) u27 27)⟩,⟨(R u121 Z1280 121),(R u15 Z2386 15),Z3644,(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z128 65),Z1749,Z2793,Z4120⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u37 Z1961 37),(R u121 Z2944 121),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨Z1076,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3300,Z1076⟩,⟨(R u21 Z1449 21),Z2413,Z3820,(R u21 Z1449 21)⟩⟩,⟨⟨Z288,Z1775,(R Z2829 u53 53),Z4147⟩,⟨(R u15 Z781 15),Z2017,(R u121 Z3037 121),(R u15 Z781 15)⟩,⟨(R u21 Z1133 21),Z2260,Z3322,(R u21 Z1133 21)⟩,⟨Z1516,Z2541,Z3946,Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1557,(R Z2641 u116 116),(R (R Z4054 u27 27) u91 91)⟩,⟨(R u12 Z472 12),(R (R Z1843 u44 44) u164 164),Z2899,(R u12 Z472 12)⟩,⟨Z901,Z2055,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),Z901⟩,⟨(R u84 Z1220 84),(R u110 Z2370 110),Z3524,(R u84 Z1220 84)⟩⟩,⟨⟨Z88,(R u92 Z1638 92),Z2764,Z4077⟩,⟨(R u15 (R u12 Z517 12) 15),(R u37 Z1911 37),(R u121 Z2931 121),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u92 (R u84 Z1020 84) 92),(R u121 Z2106 121),Z3261,(R u92 (R u84 Z1020 84) 92)⟩,⟨Z1305,Z2390,Z3661,Z1305⟩⟩,⟨⟨(R u12 Z146 12),Z1754,Z2797,Z4129⟩,⟨(R u15 Z727 15),(R u37 Z1972 37),(R u121 Z2975 121),(R u15 Z727 15)⟩,⟨(R u21 Z1081 21),Z2217,Z3304,(R u21 Z1081 21)⟩,⟨(R u85 Z1493 85),Z2425,Z3854,(R u85 Z1493 85)⟩⟩,⟨⟨Z372,(R Z1787 u33 33),Z2839,Z4162⟩,⟨(R u15 Z785 15),Z2025,Z3105,(R u15 Z785 15)⟩,⟨(R u85 Z1156 85),Z2276,Z3351,(R u85 Z1156 85)⟩,⟨Z1524,(R (R Z2562 u58 58) u178 178),Z3952,Z1524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u15 Z1569 15),(R Z2645 u116 116),(R (R Z4058 u27 27) u91 91)⟩,⟨Z478,(R Z1867 u116 116),(R Z2908 u116 116),Z478⟩,⟨(R u84 Z920 84),Z2059,(R u110 Z3204 110),(R u84 Z920 84)⟩,⟨(R u84 Z1226 84),(R u110 Z2374 110),Z3550,(R u84 Z1226 84)⟩⟩,⟨⟨(R u1 Z92 1),Z1724,Z2768,Z4105⟩,⟨(R (R (R Z561 u76 76) u79 79) u91 91),(R u110 (R u101 Z1936 101) 110),(R u121 Z2936 121),(R (R (R Z561 u76 76) u79 79) u91 91)⟩,⟨(R u92 (R u84 Z1029 84) 92),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3292,(R u92 (R u84 Z1029 84) 92)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u15 Z2395 15),Z3668,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u12 Z159 12),(R Z1760 u97 97),Z2806,Z4133⟩,⟨(R u15 Z733 15),(R u101 Z1986 101),(R u121 Z2979 121),(R u15 Z733 15)⟩,⟨(R u85 Z1106 85),Z2221,Z3308,(R u85 Z1106 85)⟩,⟨Z1504,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3901,Z1504⟩⟩,⟨⟨Z405,Z1799,Z2849,Z405⟩,⟨(R u12 Z789 12),Z2033,(R u57 Z3117 57),(R u12 Z789 12)⟩,⟨(R u85 Z1168 85),(R u110 (R u101 Z2310 101) 110),Z3488,(R u85 Z1168 85)⟩,⟨Z1533,(R Z2588 u116 116),Z3960,Z1533⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1600 u79 79) u91 91),Z2652,(R (R Z4064 u27 27) u91 91)⟩,⟨Z495,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2923 57),Z495⟩,⟨(R u84 Z925 84),(R u57 Z2074 57),Z3231,(R u84 Z925 84)⟩,⟨(R u57 Z1242 57),(R u110 Z2380 110),Z3632,(R u57 Z1242 57)⟩⟩,⟨⟨(R Z113 u131 131),Z1732,(R Z2778 u53 53),Z4112⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),(R u101 Z1941 101),(R u121 Z2940 121),(R (R (R u12 Z586 12) u28 28) u140 140)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2167,Z3296,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R u15 Z2401 15),Z3703,(R u92 (R u84 Z1435 84) 92)⟩⟩,⟨⟨(R u84 Z183 84),Z1770,Z2814,Z4140⟩,⟨(R (R u15 Z746 15) u143 143),(R u101 Z1997 101),(R u121 Z3026 121),(R (R u15 Z746 15) u143 143)⟩,⟨Z1128,Z2252,Z3317,Z1128⟩,⟨Z1512,Z2486,Z3909,Z1512⟩⟩,⟨⟨(R u65 Z446 65),Z1811,(R Z2856 u117 117),(R u65 Z446 65)⟩,⟨(R u12 Z794 12),Z2044,(R u121 Z3138 121),(R u12 Z794 12)⟩,⟨Z1190,(R u110 Z2359 110),Z3496,Z1190⟩,⟨Z1541,(R Z2593 u116 116),Z4039,Z1541⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1547,(R (R Z2619 u59 59) u179 179),Z4049⟩,⟨(R u12 Z463 12),Z1825,(R (R Z2885 u64 64) u184 184),(R u12 Z463 12)⟩,⟨Z819,Z2051,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),Z819⟩,⟨(R Z1205 u20 20),(R u110 Z2367 110),Z3519,(R Z1205 u20 20)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1630 u64 64) u160 160),Z2661,Z4071⟩,⟨Z512,Z1905,(R u57 Z2928 57),Z512⟩,⟨(R u84 Z969 84),(R u121 Z2096 121),Z3258,(R u84 Z969 84)⟩,⟨(R (R Z1282 u81 81) u91 91),Z2387,Z3645,(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z129 65),Z1750,Z2794,Z4121⟩,⟨(R Z643 u5 5),(R u37 Z1969 37),(R u121 Z2945 121),(R Z643 u5 5)⟩,⟨(R u21 Z1077 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3301,(R u21 Z1077 21)⟩,⟨(R u85 Z1475 85),Z2414,Z3821,(R u85 Z1475 85)⟩⟩,⟨⟨Z333,Z1782,(R Z2830 u53 53),Z4150⟩,⟨(R u15 (R u12 Z782 12) 15),Z2019,(R u121 Z3039 121),(R u15 (R u12 Z782 12) 15)⟩,⟨(R u21 Z1140 21),Z2261,Z3325,(R u21 Z1140 21)⟩,⟨Z1517,Z2548,Z3949,Z1517⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u15 Z1561 15),(R Z2642 u116 116),(R (R Z4055 u27 27) u91 91)⟩,⟨(R u12 Z473 12),Z1849,Z2901,(R u12 Z473 12)⟩,⟨Z903,Z2056,Z3186,Z903⟩,⟨(R u84 Z1221 84),(R u110 Z2371 110),Z3525,(R u84 Z1221 84)⟩⟩,⟨⟨(R u1 Z89 1),Z1656,Z2765,Z4078⟩,⟨(R u15 (R u12 Z519 12) 15),(R u101 Z1932 101),(R u121 Z2932 121),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u92 (R u84 Z1023 84) 92),(R u121 Z2109 121),Z3262,(R u92 (R u84 Z1023 84) 92)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u15 Z2391 15),Z3663,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u12 Z150 12),Z1755,Z2798,Z4130⟩,⟨(R u15 Z730 15),(R u37 Z1974 37),(R u121 Z2976 121),(R u15 Z730 15)⟩,⟨(R u21 Z1083 21),Z2218,Z3305,(R u21 Z1083 21)⟩,⟨Z1500,Z2429,Z3866,Z1500⟩⟩,⟨⟨Z373,Z1796,Z2840,Z4163⟩,⟨(R u15 Z786 15),Z2028,(R u57 Z3106 57),(R u15 Z786 15)⟩,⟨(R u85 Z1157 85),(R u37 Z2294 37),Z3357,(R u85 Z1157 85)⟩,⟨Z1529,(R (R Z2563 u58 58) u178 178),Z3954,Z1529⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u15 Z1573 15),Z2648,(R (R Z4061 u27 27) u91 91)⟩,⟨Z479,(R Z1868 u116 116),Z2909,Z479⟩,⟨(R u84 Z922 84),Z2064,Z3206,(R u84 Z922 84)⟩,⟨(R u84 Z1227 84),(R u110 Z2375 110),Z3602,(R u84 Z1227 84)⟩⟩,⟨⟨(R u1 Z102 1),Z1726,Z2770,Z4106⟩,⟨(R (R (R Z563 u76 76) u79 79) u91 91),(R u101 Z1937 101),(R u121 Z2937 121),(R (R (R Z563 u76 76) u79 79) u91 91)⟩,⟨(R (R u84 Z1038 84) u116 116),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3293,(R (R u84 Z1038 84) u116 116)⟩,⟨(R u92 Z1328 92),(R u15 Z2398 15),Z3670,(R u92 Z1328 92)⟩⟩,⟨⟨(R Z164 u20 20),(R Z1761 u97 97),Z2811,Z4134⟩,⟨(R u15 Z734 15),(R u101 Z1987 101),(R u121 Z2980 121),(R u15 Z734 15)⟩,⟨(R u85 Z1109 85),Z2222,Z3310,(R u85 Z1109 85)⟩,⟨Z1506,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),(R (R Z3902 u27 27) u91 91),Z1506⟩⟩,⟨⟨Z406,Z1800,Z2850,Z406⟩,⟨(R u12 Z790 12),Z2034,(R u57 Z3118 57),(R u12 Z790 12)⟩,⟨(R u85 Z1170 85),(R u101 Z2316 101),Z3489,(R u85 Z1170 85)⟩,⟨Z1536,(R Z2589 u116 116),(R (R Z4034 u27 27) u91 91),Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1606,Z2653,Z4067⟩,⟨Z502,(R u101 Z1889 101),(R u57 Z2924 57),Z502⟩,⟨Z927,(R u57 Z2076 57),(R (R (R Z3232 u59 59) u64 64) u191 191),Z927⟩,⟨(R u57 Z1245 57),Z2382,Z3635,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1734 u33 33),Z2790,Z4113⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1958,(R u121 Z2941 121),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1060 85),Z2170,Z3297,(R u85 Z1060 85)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R u15 Z2402 15),Z3756,(R u92 (R u84 Z1438 84) 92)⟩⟩,⟨⟨(R u84 Z186 84),Z1771,Z2815,Z4141⟩,⟨Z777,(R u101 Z1998 101),(R u121 Z3027 121),Z777⟩,⟨Z1129,Z2254,Z3318,Z1129⟩,⟨Z1513,(R u57 Z2490 57),Z3916,Z1513⟩⟩,⟨⟨Z455,(R Z1813 u97 97),Z2859,Z455⟩,⟨(R u12 Z795 12),Z2045,(R u121 Z3143 121),(R u12 Z795 12)⟩,⟨Z1191,(R u110 Z2361 110),Z3500,Z1191⟩,⟨Z1543,Z2594,Z4041,Z1543⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1553,Z2636,(R (R Z4050 u27 27) u91 91)⟩,⟨(R u12 Z470 12),(R (R Z1839 u44 44) u164 164),Z2887,(R u12 Z470 12)⟩,⟨Z823,Z2053,(R (R (R Z3180 u58 58) u64 64) u190 190),Z823⟩,⟨(R u84 Z1215 84),(R u110 Z2368 110),Z3521,(R u84 Z1215 84)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2664,Z4072⟩,⟨(R u15 (R u12 Z513 12) 15),(R u37 Z1906 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u84 Z972 84),(R u121 Z2100 121),Z3259,(R u84 Z972 84)⟩,⟨Z1288,Z2388,Z3649,Z1288⟩⟩,⟨⟨(R u65 Z130 65),Z1752,Z2795,Z4123⟩,⟨Z650,(R u37 Z1970 37),(R u121 Z2973 121),Z650⟩,⟨(R u21 Z1078 21),Z2201,Z3302,(R u21 Z1078 21)⟩,⟨(R u85 Z1488 85),Z2416,Z3823,(R u85 Z1488 85)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1785,Z2837,Z4152⟩,⟨(R u15 (R u12 Z783 12) 15),Z2022,Z3052,(R u15 (R u12 Z783 12) 15)⟩,⟨(R u21 Z1142 21),Z2263,Z3327,(R u21 Z1142 21)⟩,⟨Z1518,Z2551,Z3950,Z1518⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1562,(R Z2643 u116 116),(R (R Z4056 u27 27) u91 91)⟩,⟨(R u12 Z474 12),(R Z1865 u116 116),(R Z2906 u116 116),(R u12 Z474 12)⟩,⟨(R (R Z904 u17 17) u20 20),Z2057,(R u110 Z3198 110),(R (R Z904 u17 17) u20 20)⟩,⟨Z1223,(R u110 Z2372 110),Z3546,Z1223⟩⟩,⟨⟨(R u1 Z90 1),Z1712,Z2766,Z4103⟩,⟨(R u12 Z521 12),(R u110 (R u101 Z1933 101) 110),(R u121 Z2933 121),(R u12 Z521 12)⟩,⟨(R u92 (R u84 Z1026 84) 92),Z2117,Z3263,(R u92 (R u84 Z1026 84) 92)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u15 Z2392 15),Z3665,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u12 Z152 12),Z1757,(R Z2803 u117 117),Z4131⟩,⟨(R u15 Z731 15),(R Z1983 u167 167),(R u121 Z2977 121),(R u15 Z731 15)⟩,⟨(R u21 Z1085 21),Z2219,Z3306,(R u21 Z1085 21)⟩,⟨Z1501,(R Z2432 u79 79),Z3868,Z1501⟩⟩,⟨⟨Z402,Z1797,Z2841,Z4164⟩,⟨(R u15 Z787 15),Z2029,(R u57 Z3111 57),(R u15 Z787 15)⟩,⟨(R u85 Z1159 85),(R (R Z2299 u46 46) u173 173),Z3359,(R u85 Z1159 85)⟩,⟨Z1530,(R (R Z2565 u58 58) u178 178),Z3957,Z1530⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1583,Z2649,(R (R Z4062 u27 27) u91 91)⟩,⟨Z491,(R Z1869 u116 116),(R Z2910 u116 116),Z491⟩,⟨(R u84 Z923 84),(R u57 Z2067 57),Z3211,(R u84 Z923 84)⟩,⟨Z1228,(R u110 Z2377 110),Z3603,Z1228⟩⟩,⟨⟨(R u1 Z103 1),Z1728,Z2771,Z4107⟩,⟨(R u12 Z567 12),(R u101 Z1938 101),(R u121 Z2938 121),(R u12 Z567 12)⟩,⟨(R u21 Z1044 21),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3294,(R u21 Z1044 21)⟩,⟨Z1339,Z2399,Z3689,Z1339⟩⟩,⟨⟨(R u84 Z177 84),(R Z1763 u97 97),Z2812,Z4137⟩,⟨(R u15 Z743 15),(R u101 Z1995 101),(R u121 Z2981 121),(R u15 Z743 15)⟩,⟨(R u85 Z1111 85),Z2250,Z3314,(R u85 Z1111 85)⟩,⟨Z1507,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3903,Z1507⟩⟩,⟨⟨(R u65 Z434 65),Z1801,(R Z2853 u117 117),(R u65 Z434 65)⟩,⟨Z792,Z2042,(R u121 Z3132 121),Z792⟩,⟨(R u85 Z1171 85),(R u110 Z2356 110),Z3491,(R u85 Z1171 85)⟩,⟨Z1539,(R Z2590 u116 116),Z4035,Z1539⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1608,Z2655,Z4068⟩,⟨Z504,(R u101 Z1891 101),(R u57 Z2925 57),Z504⟩,⟨Z929,(R u57 Z2080 57),(R (R (R Z3233 u59 59) u64 64) u191 191),Z929⟩,⟨(R u121 Z1268 121),Z2383,Z3639,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1735 u33 33),Z2791,Z4114⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u37 Z1959 37),(R u121 Z2942 121),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1062 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3298,(R u85 Z1062 85)⟩,⟨(R u92 (R (R Z1443 u76 76) u91 91) 92),Z2409,Z3816,(R u92 (R (R Z1443 u76 76) u91 91) 92)⟩⟩,⟨⟨Z284,Z1773,Z2823,Z4144⟩,⟨(R u15 (R u12 Z778 12) 15),Z2011,(R u121 Z3028 121),(R u15 (R u12 Z778 12) 15)⟩,⟨(R u21 Z1130 21),Z2255,Z3319,(R u21 Z1130 21)⟩,⟨Z1514,(R u121 Z2516 121),Z3944,Z1514⟩⟩,⟨⟨Z459,(R Z1814 u97 97),(R (R Z2880 u64 64) u184 184),Z459⟩,⟨(R u12 Z796 12),Z2048,(R u121 Z3144 121),(R u12 Z796 12)⟩,⟨Z1197,(R u110 Z2362 110),Z3501,Z1197⟩,⟨Z1544,(R (R Z2615 u59 59) u179 179),Z4042,Z1544⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u15 Z1556 15),Z2639,(R (R Z4053 u27 27) u91 91)⟩,⟨(R u12 Z471 12),(R (R Z1842 u44 44) u164 164),Z2888,(R u12 Z471 12)⟩,⟨Z883,Z2054,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),Z883⟩,⟨Z1217,(R u110 Z2369 110),Z3522,Z1217⟩⟩,⟨⟨Z87,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2753,Z4075⟩,⟨(R u12 Z516 12),(R u37 Z1908 37),(R u121 Z2930 121),(R u12 Z516 12)⟩,⟨(R u92 (R u84 Z1017 84) 92),(R u121 Z2102 121),Z3260,(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1296,(R u15 Z2389 15),Z3651,Z1296⟩⟩,⟨⟨Z141,Z1753,Z2796,Z4124⟩,⟨Z718,(R u37 Z1971 37),(R u121 Z2974 121),Z718⟩,⟨(R u21 Z1080 21),Z2205,Z3303,(R u21 Z1080 21)⟩,⟨(R u85 Z1490 85),Z2420,Z3825,(R u85 Z1490 85)⟩⟩,⟨⟨Z370,(R Z1786 u33 33),Z2838,Z4153⟩,⟨(R u15 (R u12 Z784 12) 15),Z2023,(R Z3099 u116 116),(R u15 (R u12 Z784 12) 15)⟩,⟨(R u21 Z1144 21),Z2266,Z3328,(R u21 Z1144 21)⟩,⟨Z1519,Z2560,Z3951,Z1519⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u15 Z1563 15),(R Z2644 u116 116),(R (R Z4057 u27 27) u91 91)⟩,⟨(R u12 Z475 12),Z1866,(R Z2907 u116 116),(R u12 Z475 12)⟩,⟨(R (R Z906 u17 17) u20 20),Z2058,(R u110 Z3200 110),(R (R Z906 u17 17) u20 20)⟩,⟨(R u84 Z1225 84),(R u110 Z2373 110),Z3547,(R u84 Z1225 84)⟩⟩,⟨⟨(R u1 Z91 1),Z1723,Z2767,Z4104⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R u101 Z1934 101),(R u121 Z2935 121),(R (R (R Z559 u76 76) u79 79) u91 91)⟩,⟨(R u84 Z1027 84),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3291,(R u84 Z1027 84)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2394,Z3666,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u12 Z156 12),Z1758,(R Z2804 u117 117),Z4132⟩,⟨(R u15 Z732 15),(R u101 Z1985 101),(R u121 Z2978 121),(R u15 Z732 15)⟩,⟨(R u85 Z1104 85),Z2220,Z3307,(R u85 Z1104 85)⟩,⟨Z1503,Z2435,Z3896,Z1503⟩⟩,⟨⟨Z404,Z1798,Z2842,Z4167⟩,⟨(R u12 Z788 12),Z2031,(R u57 Z3112 57),(R u12 Z788 12)⟩,⟨(R u85 Z1166 85),(R u110 (R u101 Z2304 101) 110),Z3447,(R u85 Z1166 85)⟩,⟨Z1532,(R (R Z2567 u58 58) u178 178),Z3959,Z1532⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1588,Z2650,(R (R Z4063 u27 27) u91 91)⟩,⟨Z492,(R Z1870 u116 116),(R Z2911 u116 116),Z492⟩,⟨(R u84 Z924 84),(R u57 Z2070 57),Z3226,(R u84 Z924 84)⟩,⟨Z1235,(R u110 Z2379 110),Z3613,Z1235⟩⟩,⟨⟨(R u1 Z104 1),Z1729,(R Z2776 u53 53),Z4110⟩,⟨(R u12 Z576 12),(R u110 (R u101 Z1939 101) 110),(R u121 Z2939 121),(R u12 Z576 12)⟩,⟨(R u21 Z1050 21),(R u110 Z2161 110),Z3295,(R u21 Z1050 21)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R u15 Z2400 15),Z3696,(R u92 (R u84 Z1431 84) 92)⟩⟩,⟨⟨(R u84 Z179 84),Z1765,Z2813,Z4139⟩,⟨(R (R u15 Z745 15) u143 143),(R u101 Z1996 101),(R u121 Z2982 121),(R (R u15 Z745 15) u143 143)⟩,⟨(R u85 Z1112 85),Z2251,Z3316,(R u85 Z1112 85)⟩,⟨Z1511,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3906,Z1511⟩⟩,⟨⟨(R u65 Z440 65),Z1808,(R Z2855 u117 117),(R u65 Z440 65)⟩,⟨Z793,Z2043,(R u121 Z3137 121),Z793⟩,⟨Z1182,(R u110 Z2358 110),Z3495,Z1182⟩,⟨Z1540,(R Z2591 u116 116),Z4038,Z1540⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2658,Z4069⟩,⟨Z505,(R u101 Z1895 101),(R u57 Z2926 57),Z505⟩,⟨(R (R (R Z957 u17 17) u20 20) u27 27),(R Z2086 u33 33),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R (R Z957 u17 17) u20 20) u27 27)⟩,⟨(R u121 Z1271 121),Z2385,Z3641,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1737 u33 33),Z2792,Z4115⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u37 Z1960 37),(R u121 Z2943 121),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3299,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1447,Z2411,Z3817,Z1447⟩⟩,⟨⟨Z287,Z1774,Z2824,Z4146⟩,⟨(R u15 Z780 15),Z2016,(R u121 Z3036 121),(R u15 Z780 15)⟩,⟨(R u21 Z1131 21),Z2257,Z3321,(R u21 Z1131 21)⟩,⟨Z1515,(R (R (R Z2537 u81 81) u97 97) u117 117),(R (R Z3945 u27 27) u91 91),Z1515⟩⟩,⟨⟨(R u12 Z460 12),(R Z1817 u97 97),(R (R Z2881 u64 64) u184 184),(R u12 Z460 12)⟩,⟨Z797,Z2049,(R u121 Z3150 121),Z797⟩,⟨Z1202,(R u110 Z2365 110),Z3505,Z1202⟩,⟨Z1545,(R (R Z2616 u59 59) u179 179),Z4046,Z1545⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
