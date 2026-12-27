import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 138549069316126) (lf 286725) (lf 286725)) (lf 12685025453) (lf 14698602707) (lf 17114833147)) (node (node (lf 15944059559941) (lf 1597494) (lf 15944059559941) (lf 15944059559941)) (lf 4228358203) (lf 6510305309) (lf 3178789)) (node (node (lf 30238650327047) (lf 138553498501216) (lf 30238650327047) (lf 30238650327047)) (lf 55530505150469) (lf 13134568226422339960868) (lf 3473761)) (node (lf 1335331) (lf 1695939) (lf 68726792429613) (lf 109960827043856))) (node (node (node (lf 2483200005) (lf 14362001443) (lf 2483200005) (lf 2483200005)) (lf 16040468655) (lf 1540282755446358086) (lf 2089087)) (node (node (lf 12013707411) (lf 14362001475) (lf 12013707411) (lf 12013707411)) (lf 139100906021045) (lf 53332690034775) (lf 3375413)) (node (node (lf 1677910025) (lf 16913358972) (lf 1677910025) (lf 1677910025)) (lf 56630151028807) (lf 128108608413863) (lf 3539303)) (node (lf 125905692598437) (lf 1695823) (lf 140203773452495) (lf 10201096216))) (node (node (node (lf 2617434119) (lf 17046683683) (lf 2617434119) (lf 2617434119)) (lf 3557187603) (lf 123709622509781) (lf 17249067257)) (node (node (lf 83417800140907063963435012) (lf 17047249022) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11732412989545260630046) (lf 105785658223678075989245982) (lf 3211591)) (node (lf 837756402579759250) (lf 127007486173319) (lf 7047258185) (lf 3506547)) (node (lf 783718705347707014) (lf 14966972559) (lf 1666398938913718322) (lf 11275567132))) (node (node (node (lf 40133315338245) (lf 17047027838) (lf 40133315338245) (lf 40133315338245)) (lf 99517749035156) (lf 136904298930377) (lf 3375365)) (node (node (lf 117110136348821) (lf 15772319828) (lf 117110136348821) (lf 117110136348821)) (lf 1597507) (lf 9371954918370892693662) (lf 3391829)) (node (lf 10671595673) (lf 114912455614601) (lf 1925227) (lf 3506557)) (node (lf 1532077) (lf 123709085573321) (lf 17114783959) (lf 10603487262)))) (node (node (node (node (lf 1204357) (lf 12080021539) (lf 1204357) (lf 1204357)) (lf 15906349229) (lf 1531270608053633044) (lf 17114816699)) (node (node (lf 25840603766799) (lf 15033172022) (lf 25840603766799) (lf 25840603766799)) (lf 16845873339) (lf 6510256205) (lf 3227943)) (node (node (lf 118207768879251) (lf 15772450916) (lf 118207768879251) (lf 118207768879251)) (lf 117111747322053) (lf 1062977070778040516) (lf 3309923)) (node (lf 811043) (lf 1925339) (lf 139104127393965) (lf 126453501706256))) (node (node (node (lf 10000343173) (lf 15301640227) (lf 10000343173) (lf 10000343173)) (lf 16040583343) (lf 12617996332616565440534) (lf 1720444884026638398)) (node (node (lf 1220629) (lf 15301640259) (lf 1220629) (lf 1220629)) (lf 16980091053) (lf 53332690001951) (lf 3506487)) (node (node (lf 119307280507029) (lf 139654620758136) (lf 119307280507029) (lf 119307280507029)) (lf 56630687883271) (lf 8781695141208057757862) (lf 3285391)) (node (lf 125906229502117) (lf 6375989319) (lf 1076488969238724782) (lf 117657945423896))) (node (node (node (lf 11208302727) (lf 1376323) (lf 11208302727) (lf 11208302727)) (lf 12550840499) (lf 123709622509769) (lf 17249050849)) (node (node (lf 117108257235091) (lf 125357748158536) (lf 117108257235091) (lf 117108257235091)) (lf 17114325167) (lf 140202833862871) (lf 3424585)) (node (lf 1946378253) (lf 8486430125394151096454) (lf 128108608659657) (lf 3424633)) (node (lf 128104447385737) (lf 53331750412361) (lf 2023603) (lf 13087506460))) (node (node (node (lf 92918464454791) (lf 109963242962996) (lf 92918464454791) (lf 92918464454791)) (lf 4228309031) (lf 9150593986187843240136) (lf 3383707)) (node (node (lf 7822230220957885309074) (lf 123159664394326) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 811075) (lf 15101321433) (lf 3359063)) (node (lf 15100797081) (lf 119310502109321) (lf 1007723) (lf 3441023)) (node (lf 1532067) (lf 1008921229322190992) (lf 141303956185305) (lf 10603642910)))) (node (node (node (node (lf 1335431) (lf 548899) (lf 1335431) (lf 1335431)) (lf 4228259887) (lf 118761551708308) (lf 1711436586065690684)) (node (node (lf 113809185431687) (lf 1925174) (lf 113809185431687) (lf 113809185431687)) (lf 68723570860061) (lf 6510190621) (lf 3195179)) (node (node (lf 118208171532435) (lf 15435915366) (lf 118208171532435) (lf 118208171532435)) (lf 125907571875973) (lf 1062977070777794724) (lf 3457381)) (node (lf 1859747) (lf 630853) (lf 8523735143) (lf 139647641436176))) (node (node (node (lf 11074183301) (lf 876579) (lf 11074183301) (lf 11074183301)) (lf 3288719377) (lf 122609976533143) (lf 9445881521099733975230)) (node (node (lf 46732801122323) (lf 1925187) (lf 46732801122323) (lf 46732801122323)) (lf 139100905971869) (lf 52232909938719) (lf 3244351)) (node (lf 14563877001) (lf 118211393167559) (lf 1908841) (lf 3441009)) (node (lf 1368103) (lf 7449731087) (lf 1657385143260479536) (lf 10201423896))) (node (node (node (lf 11208417415) (lf 14362673238) (lf 11208417415) (lf 11208417415)) (lf 33538661834789) (lf 119311441666201) (lf 3187075)) (node (node (lf 86321931657349) (lf 136352864600136) (lf 86321931657349) (lf 86321931657349)) (lf 1144019321196232862) (lf 140202699612375) (lf 3162443)) (node (lf 10537361557) (lf 40136939708425) (lf 128108608430249) (lf 3539321)) (node (lf 1044931881915957384) (lf 53331750395977) (lf 1859795) (lf 123155772080156))) (node (node (node (lf 92918464454789) (lf 125356405981236) (lf 92918464454789) (lf 92918464454789)) (lf 34638307581975) (lf 9150593986187708924056) (lf 3178773)) (node (node (lf 30238247673875) (lf 136353804124246) (lf 30238247673875) (lf 30238247673875)) (lf 1859779) (lf 6913040483) (lf 3490135)) (node (lf 15100780697) (lf 8560262138234951729288) (lf 2056427) (lf 83572547584016)) (node (lf 3288703013) (lf 5839167571) (lf 136905708339416) (lf 116558836432926)))) (node (node (node (node (lf 873787397950718084) (lf 13422362659) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468967) (lf 1761367) (lf 1153060609606910140)) (node (node (lf 1543675923) (lf 13422362691) (lf 1543675923) (lf 1543675923)) (lf 11658617006051033448476) (lf 8389304349) (lf 3522861)) (node (node (lf 963857191877664902) (lf 139653412798566) (lf 963857191877664902) (lf 963857191877664902)) (lf 8412634141899923931268) (lf 13208337187768711561254) (lf 3408231)) (node (lf 55528894275589) (lf 15906513101) (lf 8523735087) (lf 10939990040))) (node (node (node (lf 1105927) (lf 16643981347) (lf 1105927) (lf 1105927)) (lf 11879686313) (lf 9076798002144061571222) (lf 141304359002361)) (node (node (lf 46730922074117) (lf 16644595832) (lf 46730922074117) (lf 46730922074117)) (lf 69823216705567) (lf 69825364418591) (lf 3547567)) (node (lf 32437673631771) (lf 118210990497927) (lf 8121032807) (lf 3539313)) (node (lf 10847144907794593103878) (lf 16040730831) (lf 1007699) (lf 139648178307096))) (node (node (node (lf 1122313) (lf 1376363) (lf 1122313) (lf 1122313)) (lf 11363464594523139899412) (lf 123709622493337) (lf 3260675)) (node (node (lf 117108257235077) (lf 123159530176596) (lf 117108257235077) (lf 117108257235077)) (lf 17248526513) (lf 140202699579551) (lf 3293515)) (node (lf 1302559) (lf 12101532526851584983048) (lf 136904835670185) (lf 3391869)) (node (lf 876603) (lf 6510223433) (lf 17114800375) (lf 15771861020))) (node (node (node (lf 92919001391241) (lf 136351522422836) (lf 92919001391241) (lf 92919001391241)) (lf 8120623129) (lf 16846151899) (lf 3490073)) (node (node (lf 30238247673863) (lf 126458870415456) (lf 30238247673863) (lf 30238247673863)) (lf 55531042054213) (lf 1876069) (lf 3318163)) (node (lf 15100747921) (lf 1695949) (lf 7315693613) (lf 11275468816)) (node (lf 7315234853) (lf 5839151123) (lf 8389615707) (lf 126454441230366))))) (node (node (node (node (node (lf 286739) (lf 139648580960286) (lf 286739) (lf 286739)) (lf 15906250925) (lf 14430134419) (lf 16980599003)) (node (node (lf 24740957921293) (lf 13422362678) (lf 24740957921293) (lf 24740957921293)) (lf 8254906427) (lf 8389353557) (lf 3227941)) (node (node (lf 47832447049751) (lf 139653010145376) (lf 47832447049751) (lf 47832447049751)) (lf 55531042021381) (lf 130307766132933) (lf 3490145)) (node (lf 303139) (lf 1794255) (lf 110016824868412175078228012) (lf 116557896908816))) (node (node (node (lf 4630683653) (lf 14362632278) (lf 4630683653) (lf 4630683653)) (lf 12819226791) (lf 1540282755446358038) (lf 1720444884832075870)) (node (node (lf 14161191059) (lf 14362894422) (lf 14161191059) (lf 14161191059)) (lf 12685058221) (lf 69825498701915) (lf 3391797)) (node (node (lf 1677893641) (lf 17046683755) (lf 1677893641) (lf 1677893641)) (lf 56630687899719) (lf 127008828350631) (lf 3178861)) (node (lf 99517145063557) (lf 5436465223) (lf 140203773452463) (lf 13087473688))) (node (node (node (lf 4764917767) (lf 17046986878) (lf 4764917767) (lf 4764917767)) (lf 3959873587) (lf 119311441764553) (lf 17249067233)) (node (node (lf 83418980732527781374738436) (lf 116561655005256) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819325087) (lf 123710025195735) (lf 3227975)) (node (lf 981886983952629915) (lf 127008023044231) (lf 66527500738633) (lf 3252619)) (node (lf 1035923583015338118) (lf 16040714383) (lf 2056439) (lf 98966515908636))) (node (node (node (lf 40133852209157) (lf 12080037940) (lf 40133852209157) (lf 40133852209157)) (lf 846776247694688404) (lf 123709622395033) (lf 3514795)) (node (node (lf 117110136283269) (lf 136353669906516) (lf 117110136283269) (lf 117110136283269)) (lf 565315) (lf 9371950412022486253726) (lf 3473749)) (node (lf 1302685) (lf 119310502125705) (lf 893035) (lf 3359103)) (node (lf 1433763) (lf 123709085556937) (lf 16577781975) (lf 10940039198)))) (node (node (node (node (lf 1335429) (lf 12080930868) (lf 1335429) (lf 1335429)) (lf 15906218125) (lf 119311307530389) (lf 9372081034554964132026)) (node (node (lf 43432789811215) (lf 15301640246) (lf 43432789811215) (lf 43432789811215)) (lf 9224227824150620029082) (lf 8389402709) (lf 3309863)) (node (node (lf 87421443301511) (lf 136354743648356) (lf 87421443301511) (lf 87421443301511)) (lf 125907840344261) (lf 1062977070778040484) (lf 3375461)) (node (lf 1351843) (lf 1053962173398220994) (lf 1067481769849749676) (lf 15771762704))) (node (node (node (lf 11074084997) (lf 15302156388) (lf 11074084997) (lf 11074084997)) (lf 16040452239) (lf 119311441748167) (lf 14093884496544365527102)) (node (node (lf 15944596496403) (lf 15302418532) (lf 15944596496403) (lf 15944596496403)) (lf 16980091037) (lf 69825498701903) (lf 3522871)) (node (node (lf 14563877015) (lf 139654889193596) (lf 14563877015) (lf 14563877015)) (lf 98530627489893313900199942) (lf 9076843046387410583718) (lf 3342703)) (node (lf 125906229436549) (lf 7449731143) (lf 1144045712696787118) (lf 123155503644696))) (node (node (node (lf 13355786375) (lf 1597608) (lf 13355786375) (lf 13355786375)) (lf 12148170899) (lf 136904298930391) (lf 17249018081)) (node (node (lf 99516339626131) (lf 126457259802696) (lf 99516339626131) (lf 99516339626131)) (lf 17114325151) (lf 123710025162911) (lf 3457353)) (node (lf 4093878299) (lf 8486466157489704943750) (lf 128108608659625) (lf 3449251)) (node (lf 792726454291169416) (lf 5436465225) (lf 2056419) (lf 109961632350236))) (node (node (node (lf 92919001325703) (lf 116560312827956) (lf 92919001325703) (lf 92919001325703)) (lf 4228309015) (lf 8265118743802991411352) (lf 3326223)) (node (node (lf 7822230220957683957892) (lf 125358687682646) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1614019) (lf 17248821471) (lf 3408215)) (node (lf 1302673) (lf 8560262142083443769540) (lf 1941739) (lf 3473791)) (node (lf 1925307) (lf 1008921229322158224) (lf 1153058410315186392) (lf 10603749406)))) (node (node (node (node (lf 1597575) (lf 1597475) (lf 1597575) (lf 1597575)) (lf 7449485359) (lf 972894631594852500) (lf 139105067180221)) (node (node (lf 96217938911367) (lf 16643981366) (lf 96217938911367) (lf 96217938911367)) (lf 68723570810925) (lf 8389402653) (lf 3244331)) (node (node (lf 118208171532423) (lf 15772467302) (lf 118208171532423) (lf 118208171532423)) (lf 125908377247941) (lf 1892455) (lf 3506533)) (node (lf 1351717) (lf 7315497029) (lf 7449927759) (lf 85772107743256))) (node (node (node (lf 13221666949) (lf 1925155) (lf 13221666949) (lf 13221666949)) (lf 3288702993) (lf 135804653068439) (lf 9445881521099197104318)) (node (node (lf 15944596496389) (lf 1597547) (lf 15944596496389) (lf 15944596496389)) (lf 1564735) (lf 69825364451359) (lf 3309887)) (node (lf 972861642219094152) (lf 127007486189767) (lf 7047274597) (lf 3457393)) (node (lf 56628540203047) (lf 100949364644900102929432590) (lf 1657385142991847472) (lf 15771828248))) (node (node (node (lf 13355901063) (lf 15033761888) (lf 13355901063) (lf 13355901063)) (lf 29140480991253) (lf 136903762043033) (lf 3195139)) (node (node (lf 99516339658901) (lf 138551887888456) (lf 99516339658901) (lf 99516339658901)) (lf 1564861) (lf 122610245099679) (lf 3195211)) (node (lf 12684861595) (lf 44535120453641) (lf 136904835899593) (lf 3187075)) (node (lf 1044931881915941000) (lf 5436448841) (lf 1859763) (lf 125354795368476))) (node (node (node (lf 92919001325701) (lf 126455917625396) (lf 92919001325701) (lf 92919001325701)) (lf 11437260579116744491030) (lf 778331) (lf 3375385)) (node (node (lf 47830433718291) (lf 138552827412566) (lf 47830433718291) (lf 47830433718291)) (lf 1613893) (lf 106993846205060452603936802) (lf 3539287)) (node (lf 1286289) (lf 8560262142083443769480) (lf 1941613) (lf 85771570872336)) (node (lf 4094042157) (lf 6107603027) (lf 140754200363224) (lf 117658348077086)))) (node (node (node (node (lf 1409359877) (lf 13423108168) (lf 1409359877) (lf 1409359877)) (lf 7449600047) (lf 52232641470535) (lf 140754468946108)) (node (node (lf 82814444134824463330082835) (lf 13423370312) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12685107381) (lf 8389238813) (lf 3211569)) (node (node (lf 963857191810515078) (lf 16643981419) (lf 963857191810515078) (lf 963857191810515078)) (lf 8412670172895966150788) (lf 13208364209916567142438) (lf 3424615)) (node (lf 10773132750418740527108) (lf 15906480325) (lf 69826438291535) (lf 11275534360))) (node (node (node (lf 1543577607) (lf 16644333688) (lf 1543577607) (lf 1543577607)) (lf 11879653521) (lf 9076770979996205891734) (lf 141304359002337)) (node (node (lf 46732801155093) (lf 16912449603) (lf 46732801155093) (lf 46732801155093)) (lf 69823216672815) (lf 69825364353055) (lf 3178821)) (node (lf 50029859676187) (lf 127007083520135) (lf 7047274569) (lf 3359091)) (node (lf 96218610196615) (lf 14966972615) (lf 1007667) (lf 86871887822876))) (node (node (node (lf 40133315338247) (lf 1925288) (lf 40133315338247) (lf 40133315338247)) (lf 103915996881045) (lf 136903762026697) (lf 3293443)) (node (node (lf 117110136316053) (lf 125358553464916) (lf 117110136316053) (lf 117110136316053)) (lf 2105533) (lf 8265145767599913156766) (lf 3342667)) (node (lf 10551960982613777399830) (lf 12101532530700077023240) (lf 1117020816129425608) (lf 3416479)) (node (lf 10994736881380318609442) (lf 53331750363153) (lf 16712130791) (lf 136349911810076))) (node (node (node (lf 110512261177481) (lf 138550545711156) (lf 110512261177481) (lf 110512261177481)) (lf 8120606745) (lf 1126021967331868826) (lf 3522841)) (node (node (lf 47830433718279) (lf 15033262176) (lf 47830433718279) (lf 47830433718279)) (lf 46734143692805) (lf 13134568226422340206660) (lf 3375457)) (node (lf 1843353) (lf 1679555) (lf 8389501005) (lf 98965710602256)) (node (lf 7315365933) (lf 14430150867) (lf 8389615675) (lf 10604077086))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1376291) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12684992677) (lf 1744981) (lf 16980598971)) (node (node (lf 918828891648401540) (lf 14227767350) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819341499) (lf 6107602973) (lf 3326245)) (node (node (lf 47832446984199) (lf 126459138850916) (lf 47832446984199) (lf 47832446984199)) (lf 97926090784102505085681668) (lf 128108474179749) (lf 3514795)) (node (lf 319523) (lf 1925327) (lf 139104127590605) (lf 117657408552976))) (node (node (node (lf 4630814725) (lf 15033172003) (lf 4630814725) (lf 4630814725)) (lf 16040452263) (lf 1540278906820018198) (lf 1720444884832075838)) (node (node (lf 10403111059) (lf 15033172035) (lf 10403111059) (lf 10403111059)) (lf 12685058205) (lf 53332690001999) (lf 3522869)) (node (node (lf 1261021641035644936) (lf 17047576702) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 47833655336967) (lf 9076870068535266394310) (lf 3309933)) (node (lf 125906229469349) (lf 6376005711) (lf 140203773255855) (lf 109961363914776))) (node (node (node (lf 4765048839) (lf 12080971828) (lf 4765048839) (lf 4765048839)) (lf 3691405331) (lf 136903762043093) (lf 141304224751841)) (node (node (lf 86321931657363) (lf 117661166649416) (lf 86321931657363) (lf 86321931657363)) (lf 17114325179) (lf 140202833862875) (lf 3375433)) (node (lf 981886983952621714) (lf 8486466157489772093634) (lf 8121032777) (lf 3375481)) (node (lf 92919941079177) (lf 8781650092566125265038) (lf 2023651) (lf 10469425180))) (node (node (node (lf 40133852274697) (lf 12080144436) (lf 40133852274697) (lf 40133852274697)) (lf 103366241058964) (lf 136904298930329) (lf 3522821)) (node (node (lf 6641530511650192507012) (lf 138552693194836) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 581699) (lf 1843297) (lf 3490133)) (node (lf 15100797085) (lf 128106595147913) (lf 909419) (lf 3383707)) (node (lf 1532079) (lf 123709085524113) (lf 2039929) (lf 11275583518)))) (node (node (node (node (lf 1597573) (lf 442403) (lf 1597573) (lf 1597573)) (lf 1433647) (lf 119311307415701) (lf 2072701)) (node (node (lf 9961593105863934074886) (lf 15435874358) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1548349) (lf 6510256157) (lf 3326247)) (node (node (lf 118208171548823) (lf 138553766936676) (lf 118208171548823) (lf 118208171548823)) (lf 125908377215173) (lf 1044961022799544484) (lf 3391845)) (node (lf 1368227) (lf 5436448837) (lf 1135037413930401964) (lf 136349106503696))) (node (node (node (lf 13221568645) (lf 15435874339) (lf 13221568645) (lf 13221568645)) (lf 8781505959783715618958) (lf 122610110881943) (lf 9445881521099734106334)) (node (node (lf 29138736029715) (lf 15435874371) (lf 29138736029715) (lf 29138736029715)) (lf 103915996946589) (lf 69825498701855) (lf 3227961)) (node (lf 119307280507017) (lf 98531217785703672605851654) (lf 9076870068535266164902) (lf 3375473)) (node (lf 8412490009117514285188) (lf 5302181903) (lf 7449976913) (lf 125354526933016))) (node (node (node (lf 10134610055) (lf 13423149128) (lf 10134610055) (lf 10134610055)) (lf 12550824083) (lf 123709622509721) (lf 1157564759124410592)) (node (node (lf 117108525670547) (lf 13422649416) (lf 117108525670547) (lf 117108525670547)) (lf 140200551866527) (lf 140202833862863) (lf 3490121)) (node (lf 4093878293) (lf 1646665) (lf 136904835915977) (lf 3473785)) (node (lf 1044931881915957412) (lf 44535523123217) (lf 2056403) (lf 116558702215196))) (node (node (node (lf 110511187370119) (lf 117659824472116) (lf 110511187370119) (lf 110511187370119)) (lf 3691307031) (lf 9150593986187843240088) (lf 3358995)) (node (node (lf 7822230220957885309060) (lf 126458199326806) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1630403) (lf 1153045214564909264) (lf 3424599)) (node (lf 1843359) (lf 7969930299079227113608) (lf 1958123) (lf 3506559)) (node (lf 1053944579064430754) (lf 1008921229187940496) (lf 140754200477928) (lf 13087522846)))) (node (node (node (node (lf 1335443) (lf 1335363) (lf 1335443) (lf 1335443)) (lf 4228243495) (lf 117112082825364) (lf 141304224653501)) (node (node (lf 927837191354318991) (lf 16912449590) (lf 927837191354318991) (lf 927837191354318991)) (lf 68723570810909) (lf 8389304397) (lf 3309867)) (node (node (lf 711652314142883974) (lf 136354877866086) (lf 711652314142883974) (lf 711652314142883974)) (lf 125908377182341) (lf 13208364209916567371846) (lf 3539301)) (node (lf 55528894341157) (lf 893005) (lf 7449927727) (lf 86871619387416))) (node (node (node (lf 13221798021) (lf 1335403) (lf 13221798021) (lf 13221798021)) (lf 1369121227842879504) (lf 9076798002144061571270) (lf 9445881518900173848766)) (node (node (lf 46731190542357) (lf 1925315) (lf 46731190542357) (lf 46731190542357)) (lf 34638576148511) (lf 69825364418639) (lf 3326271)) (node (lf 1269787) (lf 113812943986823) (lf 66527500755045) (lf 3482023)) (node (lf 56628540137479) (lf 14027448519) (lf 1657384043480219696) (lf 136349643374616))) (node (node (node (lf 13356032135) (lf 15302197348) (lf 13356032135) (lf 13356032135)) (lf 4094074917) (lf 123709622493385) (lf 3227907)) (node (node (lf 117108525703317) (lf 139651399532616) (lf 117108525703317) (lf 117108525703317)) (lf 2105535) (lf 140202699579599) (lf 3244363)) (node (lf 12684861589) (lf 12101532530700077023300) (lf 136904835899561) (lf 3219847)) (node (lf 385069) (lf 6510223437) (lf 1728691) (lf 126454307012636))) (node (node (node (lf 110511187370117) (lf 12080472116) (lf 110511187370117) (lf 110511187370117)) (lf 3691421721) (lf 745555) (lf 3408153)) (node (node (lf 30238650343447) (lf 139652339056726) (lf 30238650343447) (lf 30238650343447)) (lf 46734412161093) (lf 15504023779) (lf 3277149)) (node (lf 1843357) (lf 8560262142083443753096) (lf 8389501029) (lf 9663963152)) (node (lf 7315267629) (lf 5704933395) (lf 2056315) (lf 123155906297886)))) (node (node (node (node (lf 2483101701) (lf 14227767331) (lf 2483101701) (lf 2483101701)) (lf 7449468943) (lf 52232641470487) (lf 139105000063164)) (node (node (lf 10134659219) (lf 14227767363) (lf 10134659219) (lf 10134659219)) (lf 16980091067) (lf 12839492371139302883356) (lf 3326257)) (node (node (lf 1253401) (lf 16644923512) (lf 1253401) (lf 1253401)) (lf 1630279) (lf 13208364209366475784230) (lf 3457383)) (node (lf 10773348923200854310916) (lf 13758931085) (lf 69826438291503) (lf 98966247473176))) (node (node (node (lf 4764803079) (lf 16912449571) (lf 4764803079) (lf 4764803079)) (lf 1466419) (lf 9076798002144061472918) (lf 17249067261)) (node (node (lf 46732801187861) (lf 16913031292) (lf 46732801187861) (lf 46732801187861)) (lf 69823216672799) (lf 105784551419033653416149022) (lf 3227973)) (node (lf 87421711769747) (lf 127008023109831) (lf 66527500755017) (lf 3391859)) (node (lf 127005338443943) (lf 16040714439) (lf 811091) (lf 10469269532))) (node (node (node (lf 40133852209159) (lf 16644374648) (lf 40133852209159) (lf 40133852209159)) (lf 103366241173668) (lf 119311307448473) (lf 3326211)) (node (node (lf 99516339626117) (lf 126458065109076) (lf 99516339626117) (lf 99516339626117)) (lf 2105521) (lf 9371954918371161194654) (lf 3359055)) (node (lf 10551960982613777367054) (lf 12101532530700077006856) (lf 1049465172316979368) (lf 3441021)) (node (lf 1433773) (lf 5436416017) (lf 16712130775) (lf 138548935098396))) (node (node (node (lf 110512261243017) (lf 139650057355316) (lf 110512261243017) (lf 110512261243017)) (lf 171531867422744) (lf 6510305365) (lf 3522845)) (node (node (lf 47832447000599) (lf 15772418144) (lf 47832447000599) (lf 47832447000599)) (lf 55530236715013) (lf 13134568226422340206628) (lf 3408225)) (node (lf 1843345) (lf 1794253) (lf 8389500973) (lf 9664118800)) (node (lf 90673421238059478307602444) (lf 14698586323) (lf 8523833435) (lf 15771877406))))) (node (node (node (node (node (lf 1106053) (lf 1376419) (lf 1106053) (lf 1106053)) (lf 15906218149) (lf 5704933445) (lf 17114816731)) (node (node (lf 918828892453707908) (lf 14362001462) (lf 918828892453707908) (lf 918828892453707908)) (lf 12685107355) (lf 8389353501) (lf 3211559)) (node (node (lf 87421443301523) (lf 15301697636) (lf 87421443301523) (lf 87421443301523)) (lf 97926681115943859833552900) (lf 130307497435301) (lf 3539297)) (node (lf 417827) (lf 1794243) (lf 139104127590573) (lf 123154966773776))) (node (node (node (lf 78582687194285503361908741) (lf 15033720928) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12819226767) (lf 1540282755446259734) (lf 1720444884831944766)) (node (node (lf 7748434236364146507923) (lf 15033983072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16980091061) (lf 69825498701911) (lf 3473719)) (node (node (lf 10268893333) (lf 138555109113976) (lf 10268893333) (lf 10268893333)) (lf 56630687948871) (lf 9076870068535266394278) (lf 3211631)) (node (lf 125905424130181) (lf 7449747535) (lf 1144045712696983758) (lf 116558433779736))) (node (node (node (lf 10134560903) (lf 1376310) (lf 10134560903) (lf 10134560903)) (lf 92484965266054652776169490) (lf 119311441764505) (lf 17249050873)) (node (node (lf 99516071190675) (lf 123158724870216) (lf 99516071190675) (lf 99516071190675)) (lf 12819226783) (lf 123710025162959) (lf 3408201)) (node (lf 1286173) (lf 7896134315035445444742) (lf 136904835916005) (lf 3408249)) (node (lf 128104984289445) (lf 1712209) (lf 2023635) (lf 10469531676))) (node (node (node (lf 84122371432583) (lf 13087703092) (lf 84122371432583) (lf 84122371432583)) (lf 3691405335) (lf 136903761928345) (lf 3547567)) (node (node (lf 7822122132367603810436) (lf 139652204838996) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 680003) (lf 193520556818512) (lf 3539285)) (node (lf 1302681) (lf 128107132035269) (lf 876643) (lf 3408255)) (node (lf 1925295) (lf 941365585509941392) (lf 25233924200) (lf 98966650126366)))) (node (node (node (node (lf 1204359) (lf 1335350) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 118761551708356) (lf 8389615725)) (node (node (lf 87420906365063) (lf 876598) (lf 87420906365063) (lf 87420906365063)) (lf 68723570860085) (lf 8389402701) (lf 3162411)) (node (node (lf 118207768879239) (lf 139653278580836) (lf 118207768879239) (lf 118207768879239)) (lf 117111478853765) (lf 1062975421309026468) (lf 3424613)) (node (lf 1466531) (lf 663629) (lf 1957999) (lf 138548129792016))) (node (node (node (lf 13221601413) (lf 15436374118) (lf 13221601413) (lf 13221601413)) (lf 1450033) (lf 122609976631495) (lf 9445881521099734106302)) (node (node (lf 46730922074131) (lf 15436636262) (lf 46730922074131) (lf 46730922074131)) (lf 139100905971885) (lf 69825364451415) (lf 3178813)) (node (lf 14563877013) (lf 98531217821735768159698950) (lf 9076870067985174806694) (lf 3408241)) (node (lf 8412526040113556504708) (lf 7449862223) (lf 1657385143260479568) (lf 126454038577176))) (node (node (node (lf 13355835527) (lf 14228455508) (lf 13355835527) (lf 13355835527)) (lf 1482805) (lf 136903762043081) (lf 3162371)) (node (node (lf 117110136283283) (lf 15772221512) (lf 117110136283283) (lf 117110136283283)) (lf 140200551768223) (lf 140202833862815) (lf 3539273)) (node (lf 10478020865789331144716) (lf 44535120453701) (lf 136904835915945) (lf 3506553)) (node (lf 1044928033423917192) (lf 6510223439) (lf 2056371) (lf 117658213859356))) (node (node (node (lf 110512261111943) (lf 123157382692916) (lf 110512261111943) (lf 110512261111943)) (lf 34638307680295) (lf 9150593986187843141784) (lf 3522835)) (node (node (lf 1237015) (lf 15772336214) (lf 1237015) (lf 1237015)) (lf 1728707) (lf 1859683) (lf 3473751)) (node (lf 1286297) (lf 8560226109437932765320) (lf 1925347) (lf 3539327)) (node (lf 1417261) (lf 1728595) (lf 140754200477912) (lf 109961766567966)))) (node (node (node (node (lf 1597587) (lf 1597603) (lf 1597587) (lf 1597587)) (lf 3154436111) (lf 118761551593620) (lf 140754468946156)) (node (node (lf 7674638247921714299016) (lf 17046683702) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 68723570745373) (lf 5704884253) (lf 3326251)) (node (node (lf 963857191877664914) (lf 138553901154406) (lf 963857191877664914) (lf 963857191877664914)) (lf 7822338331541218279556) (lf 13208364209916567371814) (lf 3359079)) (node (lf 55528357404677) (lf 14027432133) (lf 8523735119) (lf 10200834072))) (node (node (node (lf 7231862348606289805445) (lf 1925283) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702697) (lf 8191327264458147414166) (lf 9408965512754617893054)) (node (node (lf 29138736029701) (lf 16643981379) (lf 29138736029701) (lf 29138736029701)) (lf 69823216705591) (lf 52232641437727) (lf 3350935)) (node (lf 17044376608787) (lf 127008023060679) (lf 57731273498697) (lf 3506545)) (node (lf 10846928735012479320070) (lf 14966989007) (lf 1007715) (lf 138548666662936))) (node (node (node (lf 7305658333200028598407) (lf 15436415078) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 33538661720085) (lf 136904298930389) (lf 3252619)) (node (node (lf 99516071190661) (lf 117661971955796) (lf 99516071190661) (lf 99516071190661)) (lf 1548465) (lf 122609976598687) (lf 3260747)) (node (lf 846763051944411276) (lf 12101424440460528091144) (lf 128108474212521) (lf 3375485)) (node (lf 483373) (lf 5436448785) (lf 1126035161941164210) (lf 10469859356))) (node (node (node (lf 110512261111941) (lf 15772057652) (lf 110512261111941) (lf 110512261111941)) (lf 8120623157) (lf 8255168603) (lf 3473689)) (node (node (lf 47830836387863) (lf 125359358771296) (lf 47830836387863) (lf 47830836387863)) (lf 55530505183301) (lf 8634112179769926238370) (lf 3211615)) (node (lf 1253521) (lf 12175328519692063703106) (lf 7315693645) (lf 10939924496)) (node (lf 4094009381) (lf 6107619411) (lf 8523849851) (lf 125354929586206)))) (node (node (node (node (lf 4630585349) (lf 14228414548) (lf 4630585349) (lf 4630585349)) (lf 11879702695) (lf 47834326425623) (lf 140754468831420)) (node (node (lf 10403094675) (lf 14228676692) (lf 10403094675) (lf 10403094675)) (lf 103916399665309) (lf 1826911) (lf 3277107)) (node (node (lf 13745439023113) (lf 16912449643) (lf 13745439023113) (lf 13745439023113)) (lf 47834058006599) (lf 131407277777095) (lf 3506535)) (node (lf 99517413531813) (lf 15906480269) (lf 110621361574202983892762670) (lf 10200989720))) (node (node (node (lf 2617368583) (lf 16912769148) (lf 2617368583) (lf 2617368583)) (lf 3691421747) (lf 9076798001593970114710) (lf 141304358969569)) (node (node (lf 46732801122309) (lf 17046683715) (lf 46732801122309) (lf 46732801122309)) (lf 69823216607263) (lf 105785658228184424664121374) (lf 3293509)) (node (lf 102815008776339) (lf 118211393151111) (lf 8121032805) (lf 3424627)) (node (lf 127004935774343) (lf 16040845519) (lf 811059) (lf 10940022812))) (node (node (node (lf 13745036271621) (lf 16912810108) (lf 13745036271621) (lf 13745036271621)) (lf 103366241173652) (lf 136903762026649) (lf 3350935)) (node (node (lf 117108525670533) (lf 14227955796) (lf 117108525670533) (lf 117108525670533)) (lf 140750240579760) (lf 9371954918371161129118) (lf 3375445)) (node (lf 10671579287) (lf 119310502125765) (lf 1117020816129196200) (lf 3473789)) (node (lf 1417379) (lf 6510223377) (lf 17114783975) (lf 139648446742556))) (node (node (node (lf 7379382255801213173892) (lf 548918) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1531963) (lf 8389402715) (lf 3522847)) (node (node (lf 47832446984211) (lf 136354475212896) (lf 47832446984211) (lf 47832446984211)) (lf 55531042086981) (lf 13134550210374361710628) (lf 3440993)) (node (lf 1008893188419813520) (lf 1925325) (lf 68726792429645) (lf 13087408144)) (node (lf 11879686309) (lf 14295916691) (lf 8523833403) (lf 136350046027806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1082496c3230841 0x2232497c327094a 0x68c13249318a72 0x17dc313493381ba) (w 0x108a49bc2bd126b 0xb240f6493987e2 0x16e431342c5858a 0x24f62a8836e9277)) (q (w 0x1cbc386c75b0e19 0x2161ce8084927f 0x97a4a0c4a9084d 0x135421a4943854a) (w 0x1d9437449458bc2 0x24da4a4c6c5128f 0x1d6c3ac494b895a 0x17242e985268eb3))) (q (q (w 0x253e2c88624929b 0xe2c0438091012d 0x54404f8140810f 0x5462e684108123) (w 0x180430b49518c2e 0x25562f0843892a7 0x1d5c4abc7650ec5 0x41c085801892b3)) (q (w 0x42e0818424820f 0x171c21e495b87e2 0x131c1988437886e 0x38c1878412887b) (w 0x250607b894092bb 0x24024afc63912a5 0x20024b0c6470c96 0x7b24b1c90102da)))) (q (q (q (w 0x14524b2c2c3058e 0x116c435496789e2 0x230a4b4c87910d2 0x238a4b5c45f08ce) (w 0x25b64b588d108ba 0x1ed43d2845b0f4d 0x1194463496f92da 0x118c468497188ce)) (q (w 0x1eaa4b8c97111fe 0x25c43da87a508c2 0x1d8c3b2874492e7 0x180431e861a92eb) (w 0x25e606d841092ef 0x1b7a4bdc5590be5 0x1ffa4bec6e90eca 0x17024bfc8ff02da))) (q (q (w 0x24aa39dc6690e76 0x1b4a4c0c6410c8e 0x59c3fa49838eaa 0x186a4c3c17b130b) (w 0xa9c4bb49898c02 0x26363db87b91317 0x1d8c4c7c7650df5 0x10224c9c4e71323)) (q (w 0xfc4210897d92fa 0x265e29c85b2932b 0x198e331870309cd 0x2666463845111d1) (w 0x266422684631189 0x266e19c80569333 0x2604493863d1251 0x1c7439a86ee933b))))) (q (q (q (q (w 0x224c4bd8882933f 0x268e2de84fe9343 0x1b824d0c9a1108d 0x155c28449a58eb6) (w 0x263e4c786e8934f 0x188a381c7050e05 0x132c21c49a98bee 0x26b62dc86229357)) (q (w 0xc2420749af8842 0x26ce30086189363 0x67c0d2890903d9 0xce421b49b58316) (w 0x26e631d8988936f 0x1d5a4ddc16f0f75 0x36c3e649bd8eca 0x172412f49bf8f86))) (q (q (w 0x270e11c81ec9383 0x23d24e2c309082d 0x21124e3c5d90bba 0x21a24e4c84f01b6) (w 0x1cb24e5c8c301b6 0x273e38b89cd8eca 0x9724e8c0db0265 0x1be436c49d3834a)) (q (w 0x27560ed83770d2a 0x23144ebc5dd0bdd 0x97a4edc8d113b3 0x277e06789dd8496) (w 0x26ba4f0c0cf0031 0x17c21d6c3ad0762 0xce400c43b18ab2 0x278e153861a935f)))) (q (q (q (w 0x1a5e0ed865f0d2d 0x10424f2c16f0f99 0xb1416f49e787f6 0x27ae153819f13d3) (w 0x7b24f6c2b10c35 0x35443549ef8c0a 0x18a24dfc9bf01a6 0xe5c1b949f18b22)) (q (w 0x1d6c35149f386e2 0x20ec45c80188d47 0x1c4439a86e29173 0x27de27f840913eb) (w 0x1b924fcc53f0f59 0x18e42f646e58e0a 0x27f624587b693f7 0x26ba4ffc17b10dd))) (q (q (w 0x5ec46c49af85da 0x280e0bd88e89403 0x1fd2275c4eb0c35 0x73a502c17102c2) (w 0x1d22503c18b031a 0x130c4db4a098e96 0x28363b287169417 0x17f43134a0f8e16)) (q (w 0x284e301847a9423 0x285619c81b100ad 0x17ba34ac69503b5 0x27343b14a178bb2) (w 0x16443148997139b 0x15440df81d0932f 0x8e40cf81d29433 0x287649d84229437)))))) (q (q (q (q (q (w 0x287e33486e90ec6 0x288e2738a218df6 0x1fb63f187ed0031 0x2896086810f0212) (w 0x208c45181070fe5 0x129c5114107944a 0x28963a5875c9447 0x17c24f0c0e313c1)) (q (w 0x1cbc2da4a278bb6 0x28ae4ac86109453 0x1632516c64111cd 0xc342864a2f8736) (w 0x28ce22d85f09463 0xd5251ac5210bb6 0x1d2c3764a3785e6 0x108451cc7690ddb))) (q (q (w 0x289e2908a269477 0x1bfc51ec74b0d91 0x2906273835b147f 0x1e52521c6010c59) (w 0x1d0c32a4a458206 0x29262498792948f 0x252c525c79502c6 0x1bec2734a4d8ec6)) (q (w 0x129c5268669149f 0x81c2c6466987b2 0x74a526c5090a1a 0x29462c68203040e) (w 0x1e7a527c3d9149d 0x17b432387b70cd2 0x14842ed8a350f4a 0x19a651384450f52)))) (q (q (q (w 0xa8615082af03d9 0xddc0028a470da9 0x289e2db84fc855f 0x17b433486410f71) (w 0x1082334c5210bb6 0x1d6c3634a35894e 0x7b2523c3550dc2 0x16142854a538492)) (q (w 0x295e4c8862694ab 0x29a32ec65f0cb9 0x80c517465f8496 0x69428581d30a1a) (w 0x29664fe87a6945f 0x296252dc5bd09f5 0x1bc2334c6470cd2 0x1aa63548a5d8e0a))) (q (q (w 0x6452fc0cb13b9 0x180c2eb4a619266 0x29962ed85ec94c7 0x19a63348a678a42) (w 0x222a534c275110d 0xfc42104a6b8aea 0x29be13a888494db 0x1b32538c60903d9)) (q (w 0x199c33d46cd8e0a 0x29ce1ef84e68cf7 0x1253ac0b50f85 0xb7a32ac6570caa) (w 0x21c232bc223043e 0x220a53bc86905f2 0x1aaa53cc88b05f2 0x6f40f64a7b8cce))))) (q (q (q (q (w 0x29fe2ba885494fb 0xd52333c6670d49 0x1a4c0ed46a587b2 0x2a062db84fa8d27) (w 0x298236ac6d506ed 0xa6c0f64a83854a 0x2a1e0b58780950b 0xa7e156829f03d9)) (q (w 0x154156c18d0381 0x1cce39a87329513 0x28fc1aa4a8b8e02 0xbe42a08354951b) (w 0x2a4638686c6951f 0x17b2549c20504bd 0x1cd43654a958c8e 0x29d254bc6770d97))) (q (q (w 0xf7c3c04a758176 0x176c54a4a9987b2 0x142a54ec5211537 0x16ec3134a9f8b0e) (w 0x2a8e4d286749543 0x193e328864f0009 0x1f72328c2751129 0x217c5418aa5891a)) (q (w 0xbb444a827510f6 0x122c54e8055031a 0x15c45384a838cd2 0x2a9e300862e94e3) (w 0x1f12554c3f11469 0x3dc3f44aab891a 0x2abe0548410955b 0x92c00c80350829)))) (q (q (q (w 0xb6c12f82650baa 0xbb40c6805513c2 0xc5428649e194ce 0x6f414f8a609563) (w 0x124c3e64a61831a 0x23944708a611567 0x2a7402a82ed109e 0x19a24f0ca8313c2)) (q (w 0x2a0c4f0886b14de 0x2a0e1ec84e694c3 0x109c4c7c98f09cd 0x218255bc4a7156b) (w 0x2ada55cc851094e 0x3f44314abb87b2 0x190443e8abb157b 0x19a418e886d10d2))) (q (q (w 0x2786199833d13c2 0xbcc2a08a4d1115 0x1d2c364835706b6 0x4841ec84e70dfe) (w 0xe142918521063a 0x1d94527452386f2 0x2aee21386c98dd2 0x225a291c31d0a46)) (q (w 0xcf44438523094e 0x9d432083331106 0x17b454e866913c2 0x17c2291c5210bb6) (w 0xbb41a38669888a 0x1542908a610a46 0x176c5308a330bb6 0x263c55445238a42))))))) (q (q (q (q (q (q (w 0xf644728981094e 0x12343e0498f91a6 0x17b418e898e93c3 0x2a74479846708be) (w 0x14842ed85f108a6 0x117c2f8498f8a46 0x176c22985f094c3 0x17c254ec5230a42)) (q (w 0x119c2f94abf88ce 0x2b0e1fd84389583 0x2b162be82930c21 0x1bda563c1671005) (w 0x13044c1c3771306 0x2afe2ed8abe8983 0x1aa613986a90849 0x2a12564c1031569))) (q (q (w 0x122c4c74a858546 0x2adc08187f0931f 0xf6418e888502ce 0x263c46b8a2d1186) (w 0x14842f8846714c2 0x299c54e85230bb6 0x188c4e685b08a43 0x263e23285f28a47)) (q (w 0x142a516c2751111 0x2ade2868a9d8736 0x240a565c4650be1 0x190453385210c96) (w 0xfec2094a6794ce 0x2b3e3b2870a959b 0x2b4615e81030d51 0x2b4e28a85b70c55)))) (q (q (q (w 0x2b5619184b9084d 0x2b5e21285bd0a29 0x103a56cc0b50f89 0x2b6e22b85ef0b8e) (w 0xd6a4ebc44b13ad 0x16443114add87ba 0x4e409d89d495bf 0x1d8e56787628277)) (q (w 0x492570c9cd0b65 0x1d2c3b44aa39546 0x24e451c862a95c7 0x2b9e22b85ee95cb) (w 0x176c2a384f50a55 0x2bae2d181ec95d3 0x2a8e05a8aa30811 0x1c3a576c64b13ad))) (q (q (w 0x2bbe3088a25944a 0x131c21a4af18a02 0x1004261843495e7 0x2bde201843a95eb) (w 0x2be617c89a30811 0x2bee15389211509 0x145c30889bd0e2d 0x109238bc4f10aea)) (q (w 0x9724dec51b133e 0x2bf60f08249035a 0xd6c54bca970249 0x2c063ad871895ff) (w 0x16aa581c19304c9 0x2a441ac4b05877a 0x166c2ce89d4960f 0x2c2e2de85189613))))) (q (q (q (q (w 0x1cc2586c94906b1 0x1c6c2d887318e96 0x164438b4b0f8a2e 0x15d458747178bee) (w 0x24da587c4f10b22 0x16ec1394b118972 0x1cd43b486a70c56 0x1a9e38d871d0e96)) (q (w 0x16c2507ca0f09f9 0x1c7c28c4b13927e 0x1bc637885bf0e0a 0x1aa258ac5b70a29) (w 0x9ca354c4250de2 0x145c35c85bf0d56 0x12e458886a70ede 0x1c3a353c2bd0206))) (q (q (w 0x1c1438946ab8e96 0x1c3e4fa84fa8de3 0x1c6a58bc5730c31 0x1bbc2104ae395c6) (w 0x1c7639a871c9633 0x4ea370cb010dc1 0x15d430840898112 0xbe42ba8af08277)) (q (w 0x1c4639a871095e3 0x1cd62ed85470be1 0x186c580c5cf04bd 0x2c7620480a91637) (w 0x64c2e78b170a01 0x14aa58bc26504be 0x2c2c2124b1f863a 0x2c864a387449617)))) (q (q (q (w 0x2c8e19185e7084e 0x108a4bac9750bcd 0xfc4592c5e71642 0x2ca6324861a964f) (w 0x24d2595ca391271 0x11045614b2d92ea 0x2cc617984fe965f 0x2cce014802b04c9)) (q (w 0x702581c0a91605 0x23720e0c22300a2 0xfc44764b358b22 0x2b3c3744b3791ba) (w 0xc8c17c842509fe 0x2cac58846e989e2 0x14aa567c1030972 0x2c842f34b398096))) (q (q (w 0x2cee06d84129643 0x18ba59ec4b9164d 0x2cfe2ef852f0b96 0x142c5a0c5d304b9) (w 0x2d161ee835c9687 0x2cea5a3c5d304c1 0x8843174b4987f6 0x197632e80049697)) (q (w 0x10da5a6c4c3086d 0x16443534b4f8992 0x2d46191851a8d4f 0xdca5a9c4f10a2d) (w 0x2a4c1304b558676 0x1cc639887489527 0x46a3a4c7470bcd 0x186a08dc009000e)))))) (q (q (q (q (q (w 0x2d662f78b578b86 0x14625adc5910b61 0x2d7e1918b5d89e2 0x2d862b985f50c31) (w 0x187a51cca390845 0xc8c4de4b63840e 0x1bc427f49bd8b22 0x2a8c09285bd0cf2)) (q (w 0x46400781168de3 0x3c00380e6822f 0x2d9657186288233 0x1dc238dc74b0e35) (w 0xa740f64b6787ba 0xb42094b698552 0x19fe35c867e96d7 0x2252515ca2b1269))) (q (q (w 0x143a5b6c8010206 0x170c31a4b6f8b96 0xbe448646338c66 0x12e449a463591a6) (w 0xbe017808496e3 0x182a042c18d0381 0x15b42d341c18ae2 0xd2e176834a8b4f)) (q (w 0xd122d4c56d0b51 0xbb41a4434585da 0x13de17884f68693 0xc6a1a3c2ed068d) (w 0xbac18b431b85d6 0xc661758318862f 0x70a21ec4490879 0x15b42d541c3831a)))) (q (q (q (w 0x162e2b5858a8b57 0x6b22c6c56b0b19 0x62c0d741ad8316 0x182e2ee8668835f) (w 0x2c12334c4471691 0x34c4a14b058ada 0x160e2b185829287 0x6e20dbc185036d)) (q (w 0x61c12341b9830a 0xc1e1718306848f 0xcba195c2e50655 0xb94196432f85ca) (w 0x66e0c1819a865b 0x167a182c2e30609 0x159c279459f8aca 0x6760c1819c89e7))) (q (q (w 0x2d7a50cc06f1431 0x3dc56a4b498a6e 0x2b6e3228ada95ab 0x2bf2528c56b14a1) (w 0x14cc5874afd83d2 0x1c5e2998716961f 0x2bc21d6c4b50759 0x14ec4de4af18a82)) (q (w 0x2c262b28b08937b 0x21a4f5c18b13d5 0x2d437840878026 0x196e32d80048de3) (w 0x12329c6530009 0x198401340058cb2 0x9e33280268cb3 0x26a330c66d0135))))) (q (q (q (q (w 0x1a3c0ed409b8cde 0x76e34881da8ccb 0x91a0fec69903f9 0x1b441bb42478d3e) (w 0x19be36983768cdb 0xdda347c6d706ed 0x1b6c1bb46918db2 0xece36e83b286ef)) (q (w 0x1702279c70909e5 0x1cfc2e046998e7a 0x17063a085c08d3f 0xeca330c7650cc1) (w 0x1d6c34c43b38eca 0x1a7e3a5869e8d33 0x19f233cc7050cf1 0x1ae4013467d8d72))) (q (q (w 0x26e35c809a804f 0x19920fec6b903f9 0x1d4c33646658ea6 0x194e3aa86528cdb) (w 0x19ba0edc75503b5 0x1d0c341466f8eaa 0x1a263a186888d07 0x1af2356c7430d59)) (q (w 0x1d0c36146b98e86 0x1639480048d7b 0x1afa347c7290d1d 0x1be432d46bf8df2) (w 0x1a4637c86908cb7 0x19aa35ac6b70d69 0x1adc342466b8d6e 0x1a3635b868c8d0b)))) (q (q (q (w 0x6234ec6b70d39 0xe0400c46b7916a 0xbbe17780188703 0x62175c2eb0031) (w 0x22cc00c46c39026 0xb8617080188da3 0x62176c2ed0031 0xdec00c42f185e2)) (q (w 0xe1e1c3801886f7 0x62369c84b0031 0x226c00c46d79156 0x1b6e44f80188db3) (w 0x6236ec8bd0031 0x228c00c46f99182 0x1c2644080188e0b 0x62394c8af0031))) (q (q (w 0x229c00c473d8f46 0x1d0643380188e7f 0x623a1c77f0031 0x5c1c540198f92) (w 0x1d2e40b838a802f 0xe2a006c00d0715 0x20dc3a540138026 0x1ade41b86b68717)) (q (w 0x1b0a27bc19109ed 0x20d436846c38302 0xb8640a82e08da3 0x13ca178c19105e1) (w 0x201c36944f38312 0x1b5e41586d68da7 0x1b6a36cc81b0db1 0x20fc36e46db903e)))))))) (q (q (q (q (q (q (q (w 0x1be642186f88dbb 0x1c22382c8230e09 0x20bc3944709901e 0x1cf63cc873c8e53) (w 0x1d0239fc8270e7d 0x1ddc3a147419016 0x663df80188e87 0x28ba3a5c53d1645)) (q (w 0x1c04347538aaa 0x1ba629b86e8810f 0x984549802b0359 0x4c00b88b88eab) (w 0x4a3adc91d001a 0x186a3b2c4c5099a 0x1dfe2c587778412 0x104420b839b0b9a))) (q (q (w 0x52c09d47a392a2 0x1d9c33f875902b6 0x12e415e8b110ede 0x7fc0d747c98bee) (w 0x92c1304813839e 0xc8c4394817834a 0xc9432a483790d2 0x212e211842707f2)) (q (w 0x2352433c59110e5 0x982440c90f05f2 0x14fc438489b8346 0x228e29f888a913f) (w 0x229e29f85451191 0x22ae44585431105 0x236a457c53f1219 0x1dfc30b48b38a7e)))) (q (q (q (w 0x25e41ff82ea8eff 0xe6c3bf48b5882e 0x4dc33048bd881e 0x56c044815c8cc3) (w 0x16d2044c15d0116 0x15141ee85e70e62 0x1cc6018825c8117 0xc12460cafd0492)) (q (w 0xfcc1574a2f8d76 0xf641ae43f387ea 0x186c10189ee87eb 0x11142f749ef8c3e) (w 0x18043184afd8bba 0x3c607886549647 0xdda508c4a31421 0x18725afc3cf07aa))) (q (q (w 0x173421d4b738b9e 0x163c24f862c96eb 0x189c2fa861a96ef 0x100c08880a696f3) (w 0x4f6065813d0496 0x2dee3be81730f89 0x1c9634887250b05 0x2df644b82cb0fd1)) (q (w 0x18a25bfc6050c35 0x10425c0c2bd095a 0xcc44a24b8381c2 0x27c07189ae928b) (w 0x134423d8411086a 0x110c4a289b10eb6 0x178430083fb1076 0x2e1e0718410970b))))) (q (q (q (q (w 0x13c45c4c5910a29 0xc7419b89151717 0x2e3e17c835c971b 0x249400680130df1) (w 0x2e4e31e8b229723 0x189a5cac5730b5d 0x13f44144b978572 0x3c25ccc1830312)) (q (w 0x44c4db40f181f2 0x189c4ab867281f3 0x1dbc33f815a936f 0x2e762ba84fa9737) (w 0xb8c17488a91176 0x2e862fb813a973f 0x104214cc6af0531 0x2e8e07086af8886))) (q (q (w 0x18925d2c5e10c6d 0x18a25d3c2110426 0x10d25d4c2110426 0x13f25d5c5e3066e) (w 0x10c28c4bad8ace 0x2ec6388874c975f 0xea45d9c3af0a29 0xa9c15287dc976b)) (q (w 0x1060208bae976f 0x13ea5d7c38d0609 0x2ac24e4bb989e2 0x1a3c32a86f5015e) (w 0xfec3574bbb8daa 0x98c2e7861a8d5f 0x15943114bbd854e 0x262c4914bbf8ad2)))) (q (q (q (w 0xe5427d4bc1923e 0x2f1619b85249787 0x185a5e3c3fb0829 0xe9c3114bc98ae6) (w 0x2eb25e5c4ab09ce 0x7cc3084bad8ac6 0xfec5d14bcd8b02 0x2a0654086109747)) (q (w 0x2e0a5e7c03505d5 0xf6c1ae4bd187f6 0x16045138bcc97a7 0x5c00986d697ab) (w 0x38c36e4bd7801a 0xa9c41f8afa97b3 0x5160b1814495f7 0x2f6e1fd80e10829))) (q (q (w 0x13ea5e7c18b179d 0x18925eec5630ace 0x1c743a64bdf8bfe 0x2f8e00b82ec97c3) (w 0xdca5f2c6bd0da9 0x4c3824be7878e 0x2fa64778017001a 0x28fe2738a3f06b9)) (q (w 0x2eaa5f5c2fd06b1 0x2325f6c44307f6 0xcdc1b9408d8cd6 0x2fbe06784108cd7) (w 0x10e421a80530229 0x2fce53d872097e3 0x2fd625584a30d21 0x2fde25584a30da9)))))) (q (q (q (q (q (w 0x2e4649280171721 0x2fe61fd84450821 0x24925fdc2f3147d 0x9725fec5710c5a) (w 0x2ff25ffc18f0316 0x173c1304bfd8ada 0x3bc18e843e9803 0x301624588949807)) (q (w 0x301e07080e30031 0x13ea604c2a504c9 0x2a1c3f74c0b8e1a 0x30361528bfe950f) (w 0xce45f14c0f8f7e 0x33c1764be38662 0x304e1fd895c9823 0x30564f9831b06e1))) (q (q (w 0xe2a603c0cf180d 0xbc4176818f14c6 0x149411282ac94c7 0x27cc1f442ad8a56) (w 0x15bc27b4c1786e6 0xdcc016836a89ef 0x306e06784129833 0x1892398c73104bd)) (q (w 0x8a42d44c1d92ae 0x308620182ee983f 0x16aa611c0f50fe5 0x1945e94c258772) (w 0xd541d484e697a7 0x213c5e887c0984f 0x309e1e48c2697a3 0x13ea614c3211765)))) (q (q (q (w 0xc62615c2f70afe 0x2ed42734c2d8736 0x30be022832a976b 0x2ed41d383a30a29) (w 0xb8c1aa8898874f 0x134421a4bb585ca 0x30ce50485e69863 0x299c2934c358dfe)) (q (w 0x299e2ec86210a4a 0x30de2ee84530bdd 0x97a61cc4a90fc9 0x16e456f4c3b854e) (w 0xf6c2734c3d8846 0x3106069825e987f 0x148a621c6990ecd 0x17ba291c5910bee))) (q (q (w 0x1d6409d4c458c8a 0x18fc50b4c478ece 0x1f2608187c89893 0x179a625c277108d) (w 0xacc5694c4d8a7a 0x3146281877e989f 0x17ca629c7330b5d 0x315e2328c558c96)) (q (w 0x217262cc70d0e91 0x11946244c4b9896 0x317617c835898b7 0x26aa62fc04b0691) (w 0x2ce24d5c44d021a 0x15144264b398092 0x285e3208a1698c3 0x109c2de826d0a31))))) (q (q (q (q (w 0x318e4a38a0d0842 0x1f04632c49310bd 0x17bc0b7864718cf 0x5ec42984110b8e) (w 0x31ae1cd858a98d3 0x185c20782a90a06 0x17cc2e185c70c36 0x124c42f86470bde)) (q (w 0x3543e0817b10a6 0x15cc27d4c6998d2 0x31be61a84e698db 0x312a638c53f10a9) (w 0x30e44284c4b98d2 0x31a631e8aa69873 0x31ba639c5450bcd 0x17ba63ac54507b2))) (q (q (w 0x251c49c4c778c8e 0x108c135862698f3 0x1f0263dc94712ae 0x31fe2468c7d82de) (w 0x3206427817b10a6 0x1b41774c4b9896 0x32162a985f09907 0x12a4643c3231569)) (q (w 0xeec1a44c8987b2 0xc8428a4c8b8872 0x40c49c4c8d8b26 0x32461ef8778991f) (w 0x31d24eec0c713b9 0x12344274c93895a 0x325e0b787c1192b 0x31dc64cc2a716ad)))) (q (q (q (w 0x172461d4c9b8c8e 0x97c2ea89789877 0x320464fc0db193b 0x21141538c4b108a) (w 0x2ddc28a4c4b9896 0x31f2640c323125a 0x5ec4298c7d8926 0x1432625cc4b10be)) (q (w 0x117464b4ca1968e 0x325e0bd88531896 0x1b52651c5870c39 0x117c64a4ca59096) (w 0x5ec429827710ba 0x5bc3e088471896 0x21141538c649897 0x214c0b787c11896))) (q (q (w 0x141c6164c6582f6 0x175430e8415006a 0x2724132825f0b9e 0x217c63f824f109e) (w 0x325c0bd885318fa 0x312c42249c998ca 0x148429349c99392 0xc7455445218a4a)) (q (w 0x151c27a85089897 0x2f462498bd098cb 0x213263ec3fb0875 0x33c3694c7f889e) (w 0x25c0bf4c9581c6 0x5fe13c8846812f 0x329264bc9c90f36 0x25045e9831f05fa))))))) (q (q (q (q (q (q (w 0x5cc3f2877901ee 0x1bfc4a38a3d02c6 0x20141ec84e70df6 0x27243cd88591092) (w 0x2bf4428848f08fe 0x124c3e08c9710ba 0x211a652c48b109e 0x2132653c84504ea)) (q (w 0x17bc298845b194a 0x21742ec86410bda 0x3296245884f192e 0x32a62ec86410bd9) (w 0x29020bfc17f10b9 0xc8c55a8cab8242 0x122c4278afd10a2 0x154c42b884d07b2))) (q (q (w 0x17642f685310a8e 0x21544e4879b0c82 0x27243cd817f194a 0x32b61558976994b) (w 0x1e6c657c2a7194d 0x329442f89771392 0x27240bf879a994b 0x151c27a85209963)) (q (w 0x164442b8cb38bb6 0x176c2a385ec996b 0x215c07e8c3c996f 0x17742ed8851108e) (w 0x255c4a389c90f36 0x30f407e88469973 0x329443089c90f36 0x13ec1ca86d4987b)))) (q (q (q (w 0x212c18f85bd08ea 0x191c57e4cbb8846 0x123c427885f197b 0x9544224cbf8912) (w 0x15d409d8bd10a02 0x1114323885f0bee 0x3294430840515fa 0x165c3114bd19962)) (q (w 0x10242dc83f31983 0x214465f8bd1109e 0x255c51e83551976 0x26943868759128e) (w 0x484091805d00c6 0x28fc37e86fb0dfe 0x212440283d909ce 0x21844e4879b10b2))) (q (q (w 0x30f25e8ccb1194a 0x2f4261ec94712ae 0x3ec32e4cbb8a62 0x1b541bb884b01e6) (w 0xc7c1d683b2997f 0xeb64ab89470b2e 0x17f423a8c7b108d 0x1bec4a383ad197e)) (q (w 0x2bf442883d909ce 0x1e6c42c8849100a 0x32c465288611392 0xbe442782fd0722) (w 0xeb465f43b39976 0x139c42886fb128e 0x103c23f83d907f6 0xecc32385e910be))))) (q (q (q (q (w 0xe4417c82fd109e 0x21244028cbb05e6 0x21844e4879b10b2 0x32fa1d9ccb1194a) (w 0x11fc17e83ad091e 0x217c1ec854117a2 0x251c65c85ed0c8e 0x1e6c42c8849100a)) (q (w 0x21841d98cb11392 0x267c28a4475994a 0x293a65dc42717a3 0x2a5442f447588ea) (w 0x1774305884f0916 0x32c41d9847510a2 0x1c042b98c528767 0xf6415584e70c3e))) (q (q (w 0x215c42f87c10b22 0x14c42a3848b091a 0x177457e85ed109e 0x255c56f885688eb) (w 0x139c30586fb0a8e 0x17dc24583d9109e 0x11d623a864710be 0x255c311858f1969)) (q (w 0x293e1ec84e70df6 0x314e323885f0bee 0x215265ac54710ad 0x218465883b3149e) (w 0x32d42f64a4f994a 0x1bec4a38cb9125a 0xf6452784e70b72 0x215423a885118a6)))) (q (q (q (w 0x32c465288610766 0x11d613a88448767 0x1e6c2e18caf0c35 0x5cc6484a4f9392) (w 0x30f43e086fb09ce 0x213c4288857091a 0x17b422d844f0a9a 0x21346588a4f0bde)) (q (w 0x13c45ce4a4f8766 0x215c385885505e6 0x32e42988553081e 0x17bc2f985c70bb6) (w 0x217c245884f08b6 0x32c46528861149e 0x11d2527c3b3109a 0x171c208884701c2))) (q (q (w 0x1b5223ac9c90f36 0x9412a819b0d06 0x13ec09d8bcd074e 0x1d6438d870309fa) (w 0x1d9c3b4876d0e1a 0x13c429185910c46 0x153442a8a7f10ae 0x11d451985310aa6)) (q (w 0x123c42787c108b6 0x17dc245849308fe 0x2134527864710be 0x218442c88490766) (w 0x109a12accb1194a 0x1b3452e835b0242 0x11d64e685ae8767 0x103a341c59115be)))))) (q (q (q (q (q (w 0x113c2f849cd87f6 0x17645914a4f8aa6 0x2e7617c89f694ff 0x278261ec4f10a6e) (w 0x314e64a884f0196 0x314c36980dd13c1 0x213a4f0cc95109e 0x191c42f848b17f2)) (q (w 0x27864f082551572 0x314e24681630f81 0x1f944f08afd109e 0x9544308ab9095a) (w 0x2bf40b18c3893c3 0x122c249884f0f82 0x2784320898b10be 0x2c8c63349e184aa))) (q (q (w 0x12a43f282cb02c6 0x95424f8afd10a2 0x217a61cc5d90c82 0x30e4427848b1316) (w 0x12b462987e49873 0x314e12a8c3910c2 0x314c42784451585 0x12b42ee87e50226)) (q (w 0x278461c88611572 0x18c212ac255093e 0x95465349e18c82 0x1e6c0bf89c90f36) (w 0xc3420742559392 0x279a561c4551573 0x1945a24c398882 0x9a460e875698a7)))) (q (q (q (w 0x21542c887170276 0x2b5a42ac5f70aa6 0x1f9256bc947141a 0x21544268ad502da) (w 0xa9c42f8a1710c2 0x27243cd8847051a 0x115c2f985db10ae 0x192c4eb885115ce)) (q (w 0x9544298c9710ba 0x319e1348624983b 0x297438e876d0a36 0x14c42c88c1d0dde) (w 0x215442683230bee 0x17cc50b8861108e 0xa34153885f08ae 0x214457385db10ae))) (q (q (w 0x325c42e864b13ae 0x213a42ac25510a6 0x1f0442f88550932 0x1f0242ac2a5054e) (w 0x95442981750932 0x30744dc885e983b 0x307612a885310aa 0x312460e8457109d)) (q (w 0x1e6c423827910ba 0x307612a88531392 0x1f0403280b50249 0x1e6c0be81750ef2) (w 0x324612a88531392 0x1f9433984b918f1 0x954429816d1922 0x21344e4879b01fa))))) (q (q (q (q (w 0x192c4eb885108c2 0x3074430825510a6 0x27243cd817f108e 0xf1c2d94c79909e) (w 0x5fe325817e9923 0x95442989c90f36 0x12645ac885e992b 0x214c42a81750f82)) (q (w 0x9e442e884f04aa 0x1e6c63c8c95108e 0x1b141ad47c19392 0x164463ccad716b3) (w 0x2134191806507ba 0xb4264ac5310aa6 0x325446081ad03ba 0x1cc412f825d10ae))) (q (q (w 0x21442f985c90bb6 0x21744eb845715ce 0x1e6c423827901ea 0x218412a88531392) (w 0x1f0460e88550fca 0x214c0b6817d0ef2 0x32540d647e584aa 0x1cc412e885703fe)) (q (w 0x17242ed884701fa 0x115c57388510be6 0x21844e4879b13ae 0x5f43bc87c1183a) (w 0x1f9416f825510a6 0x56a0d6ccb110aa 0x5fc0d641ff8296 0x95442989c90f36)))) (q (q (q (w 0x6b6571862482ff 0xbe412ac70f0811 0xd6409084248e1f 0x1b7c37189470d96) (w 0x2b72090c3f10812 0x5fc653477980ca 0x26f20bfc9c90f36 0x14cc27e47c187e2)) (q (w 0x3f421247e589e2 0x230629f88a890ab 0x22a429f8c59173d 0x307627a85d69393) (w 0x325620780330821 0x1dbc33f82bd02b5 0x227264bc94b095a 0x12343e34ca58916))) (q (q (w 0x97c1258bce994f 0x32be20a8bcf84ca 0x1a92658c0e1054a 0x1b2c17182e50a62) (w 0x32e62c78cb2996b 0x2152661c6471175 0x2192662c2e705ca 0x278a663c61b054e)) (q (w 0x9dc4324cc98c8e 0x37c18784169997 0x333e13c88b6999b 0xb8c17285450d49) (w 0xb9c172810a99a3 0x168419985248217 0x6941324cd38bbe 0x335e26488be99ab))))))))) (q (q (q (q (q (q (q (q (w 0x109266cc5e31789 0x18ca66dc2e705ca 0x178c21d44cd899a 0x1f1c0b187ea99bb) (w 0x2294450848d0216 0x1d144a3846308a2 0x17940bd84688217 0x113466888a488c7)) (q (w 0x2274085889908c6 0x2262085c74f0d9a 0x116422e88a519a2 0x42e3a786cd0216) (w 0x2292231c07d0265 0xc3420944698916 0x133e26786328fd7 0x161c30082a90c31))) (q (q (w 0x1446186851099bf 0x1c52670c2790f41 0xeec21d4ce38cce 0x111421c4ce58872) (w 0x18e453f4ce78bba 0x33a622b841094ff 0x30da675c5591091 0x2b8c28a4ced8c82)) (q (w 0xb942c88adf19df 0x336a678c5f705d2 0x22b407e859117a2 0x17bc4eb85db1142) (w 0x22b266dc2e905ca 0x2262679c53b14ca 0x15544244cf599d6 0x17642f64cf7973e)))) (q (q (q (w 0x14c21c4cf98c7e 0xb943524cfb886a 0xcfc21b4cfd85c6 0x17a463b4cff8226) (w 0x21943e382b1163a 0xb9c20480bb016a 0x31da680c6e305c6 0x177468087a108a6)) (q (w 0x2e2c66b88a49a03 0x3404365871d19fa 0x1554454853105ca 0x17b266bc5591132) (w 0x111467d4d018bba 0x17c2681c5dd07f6 0x113c2f54d058bba 0x3426089843e9a0f))) (q (q (w 0x342e52a83170a19 0x2e7a686c0510875 0x24fc2d74d0f8a82 0x2c62688c4fb127f) (w 0xb942a68899196a 0x2ec2044b1985ce 0x22fa65ac2e305ce 0xe6c30b4cdb99b6)) (q (w 0x140c2f54d138632 0x25464a884170b8e 0x307e3168c1f0c61 0xc342844d158bb2) (w 0x2b7c2fb8cc29a2f 0x15645194d19894e 0x347623383b09a37 0x1c6c214826d0a39))))) (q (q (q (q (w 0x164468c87690dda 0x129c17482e705ca 0x1b343a785e68a3b 0x334644c8cd10a8a) (w 0x227268fc06b03a1 0x110c4d84995932a 0x10fa691c3fb1a43 0x3542084d25867e)) (q (w 0x34a62e6861a9a4f 0x34ae2e185cd19f5 0x3e2696c23f0d31 0x36c4ca4d2f8996) (w 0xc2c1b649958152 0x5ec6704d3187c6 0x2d40ba87c699c3 0x227417182e70812))) (q (q (w 0x36c18684168f8f 0x10f450580129a67 0x34d60c981ce9417 0x282a69bc5350bcd) (w 0x1b408783391a62 0x82e105858c9417 0x1432698c3ff0fd5 0x338443f4d3989ea)) (q (w 0x284e2618a1299c3 0x21fa69dc64913c5 0x173430b4d3d84ee 0x34fe1cb8399081e) (w 0x35062f183370a59 0x336a271c16909c5 0x1e842f98c490a62 0x22dc43f864b02f6)))) (q (q (q (w 0x8242c64cdb99c2 0x35162a785f09a87 0x215437589a50f8d 0x112c45082e505ce) (w 0x115c23287a110fe 0x1f1e67088b719b6 0x22fc456853b1711 0xba417285d90bb6)) (q (w 0x1f1c67e88a49713 0x336e67a86cb0a62 0x33862ee844f0bdd 0x290c66b8afd1139) (w 0x2e2c28a88bf0b1e 0x1b143868a0d173e 0xb942ee8bb50d8e 0x22641ec853105d2))) (q (q (w 0x22a43e388a519d6 0x21242a788ad0aaa 0x2e7c3008c8099af 0x1b142ec870d141a) (w 0x28d45da88bf0d8e 0x15544568cd71142 0x22641ec88490a9e 0x14c466d86ef19d6)) (q (w 0x229417482e705ca 0x2e242f64b9f8f8e 0x2ed25c4cb9f141a 0xf645c486c519e6) (w 0x2e7c3e388a51132 0x227465a8cc69713 0x25ec2fb845b1176 0x29744d2876d0c46)))))) (q (q (q (q (q (w 0x170c43f8cc50dd6 0x16443e388a5094e 0x176c45685d9117e 0x32065cf8b890bda) (w 0x2e246408ac10f41 0x2282560c849173e 0x2b065cf8ac11a02 0x14c458c8cf11159)) (q (w 0x22fc25386471176 0x1f1c4528ac10c82 0x226468788a89633 0x22b42c7845b1966) (w 0x122c68c8623113a 0x1bac52e870d0eda 0x129c17382e50842 0x22fc2fb87c7114a))) (q (q (w 0x2b0432388bb0c82 0x176c28e88ac9713 0x22fc58c8b890be2 0x2b043e388a50c82) (w 0x17642f8451d90fe 0x14ec4a48bb49633 0xb9c44c83d9125a 0x1b1c3868cf69713)) (q (w 0x32925cfc531176a 0x1f1c4528b9f0c16 0x2e7e306851d1142 0x2ed628e8d051141) (w 0x14744508b9f089e 0x2ed25cfcb9f19d6 0x1474450844f19d6 0x22945cf83d91132)))) (q (q (q (w 0xcc132451d8f8e 0x142c52a83170c2a 0x22660d2860b0a1a 0x330a52ac9930c51) (w 0x1d5228ecac10a3a 0x10341304ac180fa 0x302c3754b9f8a1a 0x21fc28e8cce976b)) (q (w 0x1b41db836c9817 0xb82640c10f086e 0x10d2652c06b00e6 0x6fc0e74cb58692) (w 0x272429c81a5115a 0x31c06b8ca505c2 0x1e84298851d116e 0x335446048ad9816))) (q (q (w 0x330e28e88b7115a 0x6940e988171949 0x2a1411b88ad1182 0x22dc45888151986) (w 0x302c3d085310a3a 0x230622e8d32915b 0x3342456c8ad1091 0x229460587a11182)) (q (w 0x230628e88b70f8e 0x25e2234c7c708d1 0x36c13085d50216 0x13fc0c98c0b0f42) (w 0xb8c17487470e1a 0x21fc2f388c11152 0x11a444e851d116e 0x22dc66588bb115a))))) (q (q (q (q (w 0x2652085c87f0a3a 0x302c3d082e305ca 0x42c4c588bf094e 0x22dc43f827710ca) (w 0x11a63e388a50a3a 0x22a4456c53f0bcd 0x251c3a2846919aa 0x262c15388bf146a)) (q (w 0xb9413b884910ca 0x2294085887f05ce 0x42e28e88b70f8e 0x11a628e8d3d116d) (w 0x147606d844713cd 0x2126605816f0f41 0x329a43fc5430bcd 0x219428e889d1092))) (q (q (w 0x1e843e388a508d2 0x42e08588a11816 0x10e2234c30d1399 0x31c40b47a18802) (w 0x21260648d308f8f 0x17ba450c6390bdd 0x2f2427d48a988be 0x265612986989183)) (q (w 0x2d744e6cbe10bcd 0x302e06d826093cf 0x4ca652c37d09bd 0x13243164ac19582) (w 0x4fe09f828a994f 0x1b6a145c40d0a19 0x2384009800d002e 0x31c06b86da881b)))) (q (q (q (w 0x10e41a18c209987 0x1b6a610c5e3086e 0x16aa062c0c501a2 0x92412e40d18442) (w 0x8dc4e14cc5834a 0x331e2ef85249387 0x332e15b82bb13a9 0x6da667c4570bd5)) (q (w 0x334628a85190432 0x335e2ba8c5909f5 0x336e1e9839106a9 0x1972646c53b1919) (w 0x1cf2058c0b1017e 0x1ecc0068013002e 0xffc067865e99d7 0x284e2008a128cbf))) (q (q (w 0x33c61f083e30025 0x185c104828503d9 0xa40e542858c36 0x10046184cf38062) (w 0x297449c4c318bc2 0x33de245881c99eb 0x33d42e04cfd88be 0x6240c383f1094e)) (q (w 0x33d62aa88048b83 0x205c3614d019052 0x1ba2687c06b00e6 0x267c21346e987e2) (w 0x189a68cc3231692 0x15644024d338ed2 0x206468c882c9a7b 0x351e0c285590a9e))))))) (q (q (q (q (q (q (w 0x20126a4c4611891 0x14626a5c82d0a9e 0x35360c481850646 0x145a6a7c45f1675) (w 0x38c44d4d518b22 0x304e2218c129137 0x354e2ba8c591731 0x6240c182f909fd)) (q (w 0x355e2548b269aab 0x1b0a5f0cbe10a2d 0x179a361c0c701ae 0x25725f0c59117c2) (w 0x26b4211495d88ba 0x6240c28d50935b 0x9826adc5311ab3 0x1b0c5e74d5d8baa))) (q (q (w 0x14340de81bf0542 0x20e25e7c4f5039e 0x1e5c406864504f2 0x6945184d5f82f6) (w 0x270c0de81cc9ac3 0x20b40d28cc503da 0x6042c38539100a 0x358e29882a71066)) (q (w 0x5ec3cb82791019 0x359e64c85ec9acb 0x35a66b288391abe 0xbcc56d4d6b8a62) (w 0x21541f884ff103a 0x1c6438f870d14ba 0x20b44108b490646 0x153c4eb88191052)))) (q (q (q (w 0x35a440285590aaa 0x357c6b288391ad6 0x60c0c2817b0f2e 0x346256dc80d0312) (w 0x176c420882d094e 0x9ca6afc1850bb2 0x1c8453f8a7b0566 0x127c2538b491082)) (q (w 0x17b42a78d47105a 0x351e0c381851abe 0x17142e48b9f08d5 0x15540d285ed0be6) (w 0x106407e8d471052 0x20941a6811d101a 0x3d41394b9f95b6 0x18bc26c82b30fc2))) (q (q (w 0x164442086010c5a 0x29ec50685170b1e 0x20b46aa87150e16 0x20742aa854f1052) (w 0x20842ee8afd0bda 0x6240c38185173e 0x1c746a844d9901a 0xfc425384230dde)) (q (w 0x207407e8841105a 0x116c41085d90bb6 0x15644bd8ce10bda 0x6240c284d91032) (w 0x136656d8825101a 0x136626c85311acd 0x207402c845f13a1 0x1c7c3668a8f06b6))))) (q (q (q (q (w 0x2d2419183d901de 0x2064414882d1a8e 0x14c42ac85550a9e 0x208456d8825030a) (w 0x203426c8797186e 0x1c7429d8d4c93a3 0x129c1918a6d0dde 0x2104416881d1032)) (q (w 0x17642ed845f08ce 0x20844e885ed0be6 0x209426c8797186e 0x177468344d995b6) (w 0x136626c880493a3 0x2e7e1fd84430fd5 0x2f3a683c2790f2d 0x20b4414807d034a))) (q (q (w 0x14e429f8819100a 0x20cc0c085310a8a 0x2de25e7c4d91072 0x59c3f082bd095a) (w 0x20942f3874512ae 0x9e43cb8bcf15b6 0x136441c880d054e 0x337c4e189e896f3)) (q (w 0x26cc2b98b99198a 0x1d1c3868b791082 0x20141538bcf0bce 0x136441c82790f2e) (w 0x136640688330302 0x27a60d285571685 0x99412f819f14a5 0x1362529c8330302)))) (q (q (q (w 0x13d45e24b438c7a 0x191c5f0883896f3 0x13625e2c189030a 0x1b0c5294bcf8c8e) (w 0x2082529c1bd037e 0x1b0c40e83431552 0x14b412f831d01b6 0x2f8656d8825129a)) (q (w 0x207406d8b7304bd 0x20a45cc8d550ae6 0x351e2a8854b1032 0x14a44108c4b1039) (w 0x97c2e285e301b6 0x294c6a3894d17c2 0x203413c8797100a 0x1c342c78adb104a))) (q (q (w 0xa9c3a289470e8e 0x20b45e788390bce 0x13645a18841178a 0x5ac539877494a7) (w 0x1f840b38d06978b 0x1d144ab8a531702 0x21045e788390bce 0x2b6c412880d1686)) (q (w 0x2536110894c94a7 0x27a256dc0d704c9 0x201440c88291ac6 0x191c41c85450a7e) (w 0x136652984d9054e 0x207440c8d611051 0x294e5b2851693d3 0x20f25a1c39b062d)))))) (q (q (q (q (q (w 0x1ef25b2c4d90916 0x20f42498bf901c2 0x2f3e5b2881d09b2 0x2f3e5e78aed1049) (w 0x17cc4208d5b1059 0x2b9c22b85d90bb6 0x283439d83f1103a 0x20b25f0c189030e)) (q (w 0x13f43f2853114ca 0x60c2ba8be10e16 0x1f0440c4be18312 0x3f4420882d103a) (w 0x17642ed845708c2 0x315c2f685f30f2e 0x33d4625c64b030a 0x33d64068bcf1042))) (q (q (w 0x20641ee8065171d 0x11843ba881d0f2e 0x31240be8ae708ca 0x1c4c42086cd0bb2) (w 0x15d45f084fd0bee 0x312c2988cf51052 0x20f440681890306 0x192c5e7882109b2)) (q (w 0x61c1f886988eeb 0x283c6a64b8f8312 0x153c414882d0aea 0x34f440c88050aaa) (w 0x20f40c481830a62 0x283e5e7882109b2 0x190442084a709cd 0x353441685db0bda)))) (q (q (q (w 0x283c5e7882107b2 0x1c2c5068775104a 0x15d427e87130e06 0x136441e81830312) (w 0x17dc2538ade97c3 0x17642ed8841105a 0x312c5198cf69897 0x1c2c4ab8be11032)) (q (w 0x6240c1857509fa 0x20f45078bcf1042 0x2f863ba882509b2 0x2d963ba8b651049) (w 0x188c56f8cb91059 0x17dc253899319eb 0x190440c884107b2 0x136441e85ed1466))) (q (q (w 0x2f3c4108775104a 0x20a45078b65103a 0x1c6c6a64cf797c2 0x28c441687691032) (w 0x33dc2e285db1896 0x20a40d28b65103a 0x208426c883d17c2 0x283c3ba8825179e)) (q (w 0x17dc253862296cb 0x2d965b2880497c3 0x170440c845b1039 0x1f822e0c5f70a82) (w 0x1c0c13982bd178a 0x33d43b7876d14f6 0x1e5c07e85c11052 0x61c0c285f119fa))))) (q (q (q (q (w 0x17dc5b28a0f101a 0x208425384d9107a 0x17063ba8825179e 0x14cc5c789e91009) (w 0x312c41687670a76 0x17dc2e085c50bb6 0x2f3c41084d9107a 0x2d945078775104a)) (q (w 0x170465488408b83 0x24dc42045c1941e 0x10d43f0849f0992 0x20f4406844d1356) (w 0x1b0c687477589b2 0x27a624c87bc9357 0x283e2e085451071 0x36c06989e91039))) (q (q (w 0x2d9626c883d13d3 0x343c5c7c39b14a1 0x14325e2c50b0a1a 0x2f125c7c50b171e) (w 0x136427a854b034a 0x203440282790f2e 0x2e625e2c5c11072 0x2f3e4148b998aea)) (q (w 0x1d1c3868b65178a 0x1e5c26c883d0bce 0x170441c880d04f2 0x14fc6a94a0f941e) (w 0x20e426c883d1052 0x6945c74b658b82 0x154403e8b6509ea 0x1e5c4028a0f1032)))) (q (q (q (w 0x20e426c880d04f2 0xa6c6624a0f8b82 0x74c03e8d0696cb 0x270c0d2880d0aae) (w 0x20e4419818116ca 0x124c4124b8f8b82 0x1464410831d0eea 0x1d1450689571a9a)) (q (w 0x136441e8189030a 0x20b42e088390a72 0x17543de85e7141e 0x335413082a50b92) (w 0x14e40d281bb0d86 0x283c41685c11072 0x26aa361cb8f1032 0x1b0c0e5477580d6))) (q (q (w 0x2d944e181a50eea 0x3352361c8330302 0x6043618a8513d2 0x341c26c883d1066) (w 0x20142e08839101a 0x60469b88288303 0x170441c8a0f105a 0x1d1c3868b988d87)) (q (w 0x14d436184d9107a 0x283c41681811052 0x1ef20c0c5c11072 0x2a406a8259052a) (w 0x6044048183030e 0xa540b787bc89b3 0x1b0e13b880c8b83 0x117420847759072)))))))) (q (q (q (q (q (q (q (w 0x207440c86a309b2 0x26ae22f84109067 0x10424f4c6a309b2 0x31ba26cc6a309b2) (w 0x19b41e484a50a8a 0x209424980c30ce2 0x18441ca84d908b2 0x412c89e91072)) (q (w 0x20c440881830006 0xfdc3ac86a3103a 0x1a641f78833023a 0x61c0c481811012) (w 0x149c1de83468003 0x60436188088007 0x20242e0800088b3 0x163c2d740018302))) (q (q (w 0x14c42aa8bce89b3 0x1a8e62588248b83 0x1e5c361c2751019 0x60440480011023) (w 0x20c622d8b188003 0x17b42e0c5c11009 0x17dc42085d90c82 0x116441c48338e1a)) (q (w 0x6000883313d3 0x20b2419c3990a11 0x17642ed88411ab2 0x2e3e1d88804941f) (w 0x20645cccd4d1a95 0x1c645078a61171e 0x116441c845f0002 0x1b0c4044b8f903a)))) (q (q (q (w 0x2e3c3cb86c38302 0x2f1669e8818971f 0x2f3e0c082751011 0x1e5c5308c570d45) (w 0x20e45c785310d86 0x2074000876708b2 0x662b88250916 0x2e6222cc70d0b81)) (q (w 0x429884590e32 0x20e2000c001178a 0x604404800104ee 0x2f3c3cb4001901a) (w 0x11842f940018002 0x6000880c88b3 0x20a22e0c28d04b1 0x15342a388191aaa))) (q (q (w 0x1c643858d59105a 0x180434c873b1082 0x14c40c481870bea 0x186c15587bc8d47) (w 0x1c4c3728409017a 0x6044048d5505f2 0x27a435185311a02 0x2f14000883d07e2)) (q (w 0x59c3f046a393d2 0x119c40c832315a2 0x17642ed8841105a 0x61435185ed0be6) (w 0x1e5c4f483f1030e 0x27a4323880d179e 0x2042351c001107a 0x60440485f308be))))) (q (q (q (q (w 0x20f432386a3103a 0x173420a46c38002 0x186405485c08f7b 0x13f417985730826) (w 0x1c64333870d09fe 0x170c2e38a0f0e42 0x117c2aa88a91052 0x9d43cb88050c8e)) (q (w 0x20240c48183030e 0x1b0c40685310302 0x441e86a3103a 0xe8c2dc8a348003) (w 0xf1c27341879796 0x1dd2351c49f0b83 0x60c088090002 0x441085310c15))) (q (q (w 0x430588208d87 0x1dd63208afc8e43 0x103a3cbc0011042 0x1c6438684ff05e6) (w 0x1e5c42085910a2e 0x15542a78829105a 0x61440286c30e42 0x11141fd81890306)) (q (w 0x20920c1c0011042 0x191c325883d0916 0x208461b8183103a 0x60440488110002) (w 0x60601a83168003 0x2b7a0c1c39d0631 0x44f4418595c6 0x62617484f28003)))) (q (q (q (w 0x339a105c39f0415 0x1124697439d87f6 0x1b0e31e8cde89e7 0x2282390c0db1985) (w 0x110c23447978bb2 0x1f8622e884888d3 0x2d4a402c53516b9 0x176c29048098a6a)) (q (w 0x20362ec89e08a43 0x2afa408c5db1839 0x14cc5c548198a9a 0x20862288a0a903b) (w 0x22d2412c63d13d5 0x158c392482981b6 0x20b629f8cd68e4b 0xeb241cc1f117a9))) (q (q (w 0x155444c43ad896a 0xfb41bc83ea907b 0x3a400480ec87d7 0x13741c184e08013) (w 0x14a42e2852c81d3 0xfb61ff8bee81db 0xeb226ec6391311 0xcc60a43ad8796)) (q (w 0x1bc45c44e186e2 0x27457b452990ba 0x11f424483768a5b 0xac458089ec9083) (w 0x2654204484981c2 0x22861cd861e9133 0x420480b11081 0xfe40798424916b)))))) (q (q (q (q (q (w 0x1ac17749898646 0x62c2ea802b0eaa 0x1d5619185148057 0x24245eb49e189e2) (w 0xfdc079842293d3 0x1aec336864f0942 0x1be24f5c001060a 0xaba4f6c10f0212)) (q (w 0x24e421080f3064e 0x1bdc25f42af8002 0xc8c21244bf8cde 0x16f417b8bc28def) (w 0x283e0718c109417 0x283c20a835f0821 0x193c33880c086bf 0x18bc07440c18002))) (q (q (w 0x240a074c16705b6 0x147407486370e2e 0x6f4112822311f2 0x2a144e181cb0362) (w 0x2c47e88f71202 0x9242e785c900e6 0x68c13282a7051a 0x3252074c89b01b6)) (q (w 0x1f2a111c89b0baa 0x156a55fc8d30926 0x124c3ec4ad1837a 0x2c065428afb15ef) (w 0x74c20a831515a2 0x1cc00582d70396 0x36c0d18265054a 0x117c44d85d512ba)))) (q (q (q (w 0x143c10580369137 0x226c0744037862a 0x2d1c1538223006e 0x36c03981a304ca) (w 0x3a61758414806f 0x23d2105c3190829 0x200a111c4ad0952 0x88e11187f3094e)) (q (w 0x226e5968c7511a9 0x226e44d8c7511a5 0x249c4aec4930fb5 0x2d762de842295a3) (w 0x6ec5804b8b89fa 0x3a403582d70396 0x694130818f0baa 0xa9401b80db0f8e))) (q (q (w 0x74c0df855a9603 0x3a403582d70396 0x9840c785d50496 0x117c22e803701b6) (w 0xa9c57b8920971f 0x14bc2ad4af7854a 0x2e660dd822d009e 0x15c28f83bd0689)) (q (w 0x6ec68f8b990456 0xd162e385d105de 0x136c28fc37d0415 0x88c63a8abe9733) (w 0x2cfc1dd8b98978b 0x2b445e285a30c66 0x3a40dd8d1f0ab6 0x117c223845d068a))))) (q (q (q (q (w 0x270c54282a5054e 0x62c14d803715ee 0xb4c0b38b01171e 0xd1606d812b05b6) (w 0xffc32f851f0285 0x36c0b383450a3f 0xa9414d845d006e 0x3a2095cb010256)) (q (w 0xae0c580db0056 0x1f921a2c5a301d9 0x4aa32fc57518b2 0x4c40e8412b8262) (w 0x6ec6574af7846e 0x2c0606d825f0baa 0x2e6432685a30c6d 0xc641cd83790c3a))) (q (q (w 0x156c0b382d5082a 0x117401b8b0115ee 0x172466a845f088e 0x4ac12f85d50b9e) (w 0xdfc105464d81b6 0xdc32681ed0417 0x17545ff8cd508ba 0x9940cf825f0492)) (q (w 0x2b42326c0db0256 0x88c29889e31136 0x195c15982c515ee 0x82c4e181ed05be) (w 0x117401b816f02ce 0x17542e78bff19aa 0x9940cf825f0492 0x111c22f80db0256)))) (q (q (q (w 0x278c480412b8c9a 0xb1448184b9165a 0x209c47e82b305aa 0x12e415e8a1c8417) (w 0x13c297464d8206 0x240c2ad85a3045a 0x1d144a389570c9a 0x23dc46385430bce)) (q (w 0x59c3fa820b11fe 0x270c0f681bb1a3e 0x22240cf85430e7e 0x173c2e9824b0492) (w 0x97c13288f70b92 0x23f401b80db19aa 0x23a4413845d118e 0x117c09588ff088e))) (q (q (w 0x12e415e8b2c809f 0x15d4513813a8417 0x1d1c44dc70d0eb2 0x69429888f70bce) (w 0x28760e581d10326 0x1ac39f87c70a3d 0x4b622e80db025a 0x14f419189e711ed)) (q (w 0x6f439f88f90f8e 0x4b450e81b10376 0x23a422e88c7006e 0x2a14152828d088e) (w 0x209c47e829b1386 0x23fc02782a71202 0x13e0b3845f0256 0x13c413800f1051))))))) (q (q (q (q (q (q (w 0x197c47b412b806e 0x168c0c981a511f2 0x74411681cb0a62 0x2a1416982d71202) (w 0x327441388fd054e 0x1ac0998051009a 0x4ac39f804f01b6 0x13c64f412d806e)) (q (w 0x744298820a8a3f 0x147c15382d71202 0x59c3fa812d1206 0x222408788e900a2) (w 0x13c06d806b0266 0x4ae01b812b0e7e 0xb6c45485c712f1 0x4ac47f8c9d025b))) (q (q (w 0x2b42095c04f01b6 0x327c15282a7025a 0xaa096c04f0256 0x69401b81d11a3e) (w 0xae02782d707da 0x984105c5d50821 0x3a232fc04f01b6 0x62c01b83ed05de)) (q (w 0x197c0e2813300a2 0x88a074c04f01b6 0x17342e3849f0c62 0x1f3c24988f2838b) (w 0xfbc0e28b2513cf 0xa94095810f12f2 0x59c298812d054e 0x4cc07782db05a6)))) (q (q (q (w 0x3a428f802b0392 0x20a402780db0cbe 0xdc027865f0316 0x14bc2b68aea8057) (w 0x18e452140378bbe 0x3fc08280c0809f 0x8642d940e981fa 0x16e4660412b841e)) (q (w 0x716220840e825b 0x16bc2d981f50e49 0x147e4c98ade8433 0x197e0288055086d) (w 0x1c96023804b086d 0x2752414cae10c51 0x13fc27e83930af2 0xcdc57a49798002))) (q (q (w 0x12bc31149938bc6 0x12e44d64a1d8bfa 0x12c42114a2781ee 0x12d44ea44b181ee) (w 0x139a570c001095e 0x45844aeb871e 0x193e000864e95ef 0x194a002c0010009)) (q (w 0x41f946538002 0x1976000865c87e7 0x196a32ac0010ca9 0x434a465b8002) (w 0x22600080888d2b 0x1a4a34bc0010d2d 0x433246938002 0x76e00081da8ccb))))) (q (q (q (q (w 0x2752425c0011095 0x45dd49d58002 0x3c600080f09603 0x332a584c001197d) (w 0x40584b258002 0x1ed422388f08003 0x111422f87a88163 0x155448240b18162)) (q (w 0x176c4464b3f8a9e 0x114c3d34b8f8be2 0x14d44464b9991ae 0x1a3c37a45359116) (w 0x1bd62a48b788d1f 0x10432d868b036d 0x2c45cc4b798132 0x1f40e94b998bca))) (q (q (w 0x14cc5294bbb8ab2 0x225a529c4f10b22 0x6da5e2c5ed0bb2 0x31125e5c6930d12) (w 0xf642d94bcf8896 0x2e762788b9c97ab 0x2f5e2ec85db1231 0x5c00680130e7d)) (q (w 0x19741bb4bef91fa 0xf2418f83549823 0x2ccc125873c9897 0x2d9c3d24c5984ba) (w 0x29f60c68a7c96cf 0x16ba583cb0709f5 0x255c2cb8623074a 0x32763a687330e8a)))) (q (q (q (w 0x327e25a831f0841 0x6fc65fc3430a55 0x128436a4cc18bc6 0x17845fe44a1894a) (w 0x30425c8c00d1722 0x117420b42f585ea 0xdb2661c30f01b2 0xa618784170052)) (q (w 0x108a665c54f10b5 0x224266bc4b901ee 0x6042854cdf84ea 0x15bc2b5837f0a12) (w 0x149c02a85248303 0x1b5435e832c99cf 0x33d61a18d08865b 0x186267bc103164d))) (q (q (w 0x136a30cc56b0ae2 0xe144928bfd0596 0x9dc48e4bfd8712 0x253e2fb894e99fb) (w 0x345a680c2791121 0x2382683c56f0ad6 0x17745274d0995fa 0x340c1fd8cb4949f)) (q (w 0x15f44ea4d0f8bba 0x11662a984589a2f 0x34be32085d90c5d 0x186269bc31d1039) (w 0x18660f3892115f6 0xd5269ec45b119d 0x5b43fe4d478646 0x35360bd802a9a97)))))) (q (q (q (q (q (w 0x185a680cd011239 0x108a6a8c56b0ae2 0x177c6344d5381fe 0x35560b387fc98d3) (w 0x356608480c90265 0x356e019809f05d9 0x30424284970da9 0x26d428540c18caa)) (q (w 0x15ac0f581e71212 0xfec0e241e78ade 0x15ae1fd8c9483d7 0x13f24dacb310829) (w 0x329a0fdc1f703f6 0x2cc62b685710bc2 0x24824fdc5d913f5 0x4145854ca79aa2))) (q (q (w 0x122c6534b0b8652 0x2ebe2418bae9abf 0x358654785ad13c1 0x34326b1c5c904b9) (w 0x1a5c3954d0d80aa 0x359602a83488e57 0x18426b3c59513a9 0x357c4704d698bee)) (q (w 0x17cc62b845f11fa 0x23841918d3c9ad7 0x1da43768939084e 0x164425380fd17c2) (w 0x17642ee892511de 0x35b638584fa9a7b 0x15d427882f915ae 0x242429d83230b22)))) (q (q (q (w 0x33e40c08913124a 0x23bc23088cf14ca 0x17cc22b88e10896 0x186466f88768303) (w 0x3f40c088fc8c33 0x177448988ef1a7a 0x18642f985ed0bb6 0x6066b587b31122)) (q (w 0x1f6266fc5c70821 0x34f6490849302de 0x60432588fd0c8e 0x122c4704d6b8f66) (w 0x192c47e860b1adf 0x35c60c086471242 0xc9c1c7802513d5 0x207434184fb0652))) (q (q (w 0x15d429984f10fca 0x15844708d071212 0x1d9c38685f71162 0x1c0c54188cf0e36) (w 0x2f843b486ed0eda 0x27ae24584a70b22 0x35ac4f58d7111dd 0x23f449085211226)) (q (w 0x19043258647124a 0x6060c0856f0ada 0x1bec2db8a0d0ea9 0xf6429d84e70a3e) (w 0xaba2b7c4a70b22 0x1f41b849eb8606 0x334432d868a9507 0x332e66581808cb7))))) (q (q (q (q (w 0x34ba683c319081d 0x15b42b8892517fa 0x233c2ac885a97fb 0x23826b5c68307b2) (w 0x1a0c245849f1a1e 0x14c41c288cf07b2 0x15d42fb89130302 0x14c42538d6a9a1f)) (q (w 0x24942ba85f70302 0xacc4a74d6b8c82 0x1a9e3538d4a9ae3 0x352e49685bd0ea9) (w 0x2f843b486ed0e36 0x12b428f4d73894e 0x357c68488ee9aeb 0x34f66a88d3c9a13))) (q (q (w 0x17645fe8afd1add 0x1ecc30c84e5124a 0x35cc6844bfd9a7a 0x1ecc30c8bfd0b22) (w 0x332c48985311a7a 0x18660c08559119e 0x16442fb8c470c49 0xbe46318d6c97fb)) (q (w 0x23bc47088910646 0x34545988ae7093e 0x14c41c285710bb2 0x244c2788559119e) (w 0x15d430c88fd1996 0x6042aa8909194e 0x311e134894e9663 0x224438e86a70ed6)))) (q (q (q (w 0x14c457e88ef13c2 0x156446785551212 0x164430c88fd0302 0x2cc44928ccb1226) (w 0xa044ea4619994e 0x11cc10a8bcd07a6 0x253c2d885af0276 0x1d7c5a98c8d15be)) (q (w 0x1c4450689570e5e 0xbe427d870b0e1a 0x16442fb861911c2 0x329c2ba8b31124a) (w 0x156448488cf09e2 0x14c445885610aaa 0x216c66589130302 0x343c6b588ee8ac3))) (q (q (w 0x244c2aa85591212 0x190449281810bd2 0x191c490864b11fa 0x606665856110b6) (w 0x13ec2b0ca9106a9 0x15e42bb89d48c33 0x22c651d8ade8d4f 0x1da42de871b0ea9)) (q (w 0xc8c2c88adf1162 0x24261798416919f 0x3402489c2f90811 0x7423d9c7b30302) (w 0x1c8a490c1b100b2 0x3ec32e47238cca 0xa3c3084a3b81e6 0x17dc56f4b318bf6)))))))))) (q (q (w 0x16cc0fa85ae98c7 0x15ec1c785ae994f 0x18ca665c74d0e66 0xea41aa4d018c86) (w 0x5ec3d943a5874a 0x60467e48fd91fa 0x145a67ec8771122 0x164456f8d098b6e)) (q (w 0x34f60b387b29a1f 0x34f43fe81031aad 0x21dc42d802b11c2 0x247447e84e50f66) (w 0x43bc8910302 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089819494550180372486),(1,4990047236500344315685013342699654),(2,1805979735667294212),(4,954862087519273109),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(19,130868728892618215167950853),(20,7969952820925856006277),(21,1008923426667438233),(23,108313439240333),(27,631419243840446821342454792354),(32,13208337187768711176199),(39,9408979025203304448222),(66,105014636109975),(67,38884340957047103400135936313234882695),(68,389300641935232441916208542080267184160785),(69,544994933439070225),(70,15089787958355189424134),(72,102265185853589),(75,4543774787472882829974632513241224),(77,130869245464505973024653331),(88,977398225181523992),(96,17613995142105041031073924933650268164),(98,7822126636516986896468),(104,139654017433777),(116,215421516141055859897210675204),(118,1071984270166769830),(120,14647012062339038109700),(124,8191327264457543114887),(131,689133764974657566),(133,67),(139,117658348617879),(140,954848893111279751),(141,117658348609669),(144,257517825444211009154460098580),(149,1657381842846081063),(150,1720444882952806479),(157,1711436586065633340),(158,968373436358566035),(159,75564874335441879278280851),(162,981886983885512850),(168,138003206545556),(191,168),(192,2040043),(193,1026930679424852100),(194,1616862093402497118),(195,945892588104301574292467490895),(196,222108194734179),(205,1315079681447600132),(206,1315106069726666756),(214,1616862093402554430),(215,1026919682631049348),(219,1324087980348203014),(220,1324114368627269638),(224,1144052860663316666),(225,126455515504774),(226,1013428127954256068),(237,1769972931565568044),(243,1058473467928977508),(245,123709488275652),(253,13134550210374361653293),(254,130870204740245898366582796),(255,86441664369588557469425686),(261,118761551454356),(268,61147003097275227364555517762478899266),(273,1144031963700273247),(291,14757656497436332810258),(298,267426484283635822124312592404),(322,77380587633866126736605346),(325,70126147164367078200475797),(332,14314948152665208881180),(335,8633927506343123763357),(336,9335106447525834768546),(342,74357498236005667501834374),(343,31240779577655527425639675988981227375052806209540),(354,1148546560659128482),(368,80273342496835),(373,887298196832829572),(374,896305396087570564),(375,950348591616016516),(376,124804368744580),(378,17614096571487847391846150224063021060),(386,11953868503918762827780),(387,11953940565911115702276),(395,954875284611965060),(396,1026932878649892996),(397,1026937276964839556),(405,12027664488512367419398),(406,2150187984958800258232302042628102),(407,12027736550504854511622),(418,9408884439712303276198),(419,963883583378350214),(420,1035941177416278150),(421,1035945575865442438),(431,64383048432322900221247622),(443,15053020595190753755202),(445,923326993851793540),(448,932334193106534532),(451,986377388634980484),(453,119860593524899),(462,1121518367436087446),(466,12101532538946816909380),(467,108211847831768195333365839),(470,1860056470931497033),(472,1121531561642631337),(473,1062183989246545999232332513305),(501,123159329702032),(502,118761551470739),(505,262468981064678267941168398340),(506,12101532540045925842952),(518,981901280825409620),(539,999917878962077846),(542,1013428127551529110),(556,1153058409174278345),(561,7969898756286629200020),(564,125908511531209),(570,1724939137671037008),(592,119687567288493311217205314),(600,12617982821817683009561),(607,2555846082366163931527589801771038),(608,2555846082063747991168796903096350),(614,9445881514501254799550),(615,9445881514501254660255),(620,1657456061760471120),(622,140204713124028),(624,574473094970082794893888102536),(625,76775091584784699926102169),(629,1139548159779528892),(633,1013428127148531847),(635,15436906723),(648,8707908163812835532964),(654,118211795656857),(655,4686022490508124471376),(656,9187550532977523703905),(657,38388006945228844958466096),(660,9150490364358582894712),(662,9076770979995400183955),(666,1035953266741813302),(688,13171443686975231017028),(693,118761685950597),(695,572013784035156041),(705,13429788191944442740780),(709,130307430383788),(710,138554371571884),(719,13503584176538181550126),(723,139654017630414),(724,131407076245678),(725,139654017433774),(736,193528073035870),(773,136904768676053),(780,267426484283635819374929559620),(793,1153061708313116862),(794,9298185943824139460677),(806,14094852773211485429791),(807,1751936540138848260),(808,138546787033113),(809,1769950938648330244),(810,1787965337157812228),(811,140750106255527),(812,124521868339641412000743429),(813,59485062437019034444379789088444694532),(814,1842008532686258180),(815,999917878961823879),(816,1022563257273840241868556894227),(817,235851754487888),(818,1751958533056086060),(819,3547445),(820,968391031027835033),(821,70126220906306276918108296),(822,14352044320389790793794),(823,14499618272979467206722),(828,3514649),(829,3547417),(830,3547421),(831,3547423),(833,38387896264764402701156432),(834,3350821),(836,3252519),(838,3350823),(839,12876304794493026664514),(840,14942340130748496445506),(841,1783483730447679532),(842,1819512527466643500),(843,1842030525603495980),(844,1878068121400131634),(846,3350833),(847,1896082519909613618),(849,193529013477473),(850,12101532540045925859396),(851,269902968825080357342314709038),(852,2109625640725028670359478737354774),(853,3449189),(854,3252537),(855,118211795820692),(858,3350847),(859,129202415255684),(860,3252549),(862,3252551),(863,3318085),(865,140204712960173),(868,188572754493513),(869,3481929),(870,3514697),(872,80273342496875),(873,92368775725188),(874,14610298737421724516418),(875,1026900988382969956),(876,900800198816596040),(877,954843394345042004),(878,1134987379439861884),(880,2941269),(882,3514709),(884,31133566489239492302766102),(886,3449175),(888,2109620688359891957056469400207368),(890,9076870067985376272585),(891,12618036865013211799574),(892,1143994578694602878),(897,3514721),(898,963850593599782998),(900,80273342496822),(902,3416421),(903,267426484283635822124312633364),(904,3481957),(907,4686036001307274739750),(909,3449191),(910,3481959),(912,815235655193903188),(913,1643872141999194156),(914,999917878961578119),(916,1035908187637710950),(917,1652879341253935148),(920,103366241173637),(921,3481969),(922,136904701681880),(925,1860053722890649650),(926,684627416702812184),(927,1008886589873487968),(928,810728206269186100),(929,657604719426961424),(932,27918278760),(933,4464575988282216226838),(937,623997044066210344282984095880),(938,108202919607636519910301769),(940,3416445),(941,1117012568181407864),(945,3137893),(946,9408893443614701092999),(954,140204444410069),(955,1153060609606918317),(956,12101532526851584630801),(959,1153060609606844620),(971,140204713124056),(976,9076798003793396162710),(977,9445872501803837989012),(985,1925272),(990,138003005079700),(992,38387195193903562189226006),(995,1031423831812808851),(996,38388006913694298496294941),(1008,1031441426146336915),(1010,1603340847884836900),(1013,8449581680390569533588),(1014,711649014467035166),(1026,13208413748962578186278),(1028,13208413752811003355174),(1030,1148555360644874430),(1032,9224493560170953719986),(1033,574473093641759578005508784260),(1035,1031423831812767891),(1036,136904701452441),(1038,1612358492500041798),(1040,70730610069669692843434119),(1042,77078356106875737340190885),(1044,38387453524886736060530736),(1046,563016480653590596),(1048,1148554809748136137),(1049,8560320698774741164228),(1051,8486403092793753395252),(1052,114861087508177387602190381),(1054,5213205741062439599101694346436777),(1056,15053020599039514230850),(1060,1153060607123431581),(1061,983027757818548728225922727940),(1066,12617964804669589348377),(1075,1035926878865449012),(1083,129199596298292),(1087,206716307021897),(1088,9371972920119111884869),(1100,8458606640825314068308624958464037),(1101,15385147564608570490916),(1103,1026919679208005684),(1104,1153060606586691772),(1105,125352446599222),(1107,125357748330601),(1108,1153058410315030681),(1109,1026930674324283446),(1110,25233924197),(1111,1135032458745421929),(1112,38387896242240905932324934),(1113,1026937271394050132),(1114,56494339996462971996124668918069895174),(1116,1116972980930379896),(1118,633901773896644841368937210066),(1120,881490688558824550380616826948),(1127,38387896246749453831823433),(1150,1925216),(1156,118761551200325),(1161,12544240880419607224340),(1168,1044931881914916873),(1174,12618036868861838114889),(1175,12618036870511105556559),(1176,126451958226998),(1177,846776247090651269),(1178,1720444885033271358),(1179,14093884498192558907423),(1180,1540282755446382614),(1181,1720444882952806462),(1182,69823140833611887920095368),(1183,1607845547359404112),(1184,12618009843414641926169),(1185,99517748977817),(1186,9408812373322977894601),(1187,3383639),(1188,2810185),(1189,14093884498192760234015),(1190,8560329680133324923046),(1191,1720444885033345086),(1192,633901773859715317827228033172),(1193,140754603188460),(1194,9408839395470833500310),(1195,3383679),(1196,3137917),(1197,12617964806318856790047),(1198,1116978477884440673),(1199,140204713124076),(1200,141303955292256),(1201,138546787385374),(1202,1053947327709200543),(1203,13208364209916567396422),(1204,8006697641899207491636),(1205,1121515614495211592),(1206,977365239832674376),(1207,977347095474798616),(1208,977365239832772680),(1209,977347096280104984),(1210,25703686248),(1211,17114833084),(1212,484579704875981214396874133141171615416356),(1213,1153058408301666473),(1214,1544781406935744532),(1215,136347495694366),(1216,141303955308668),(1217,12950091770787864870978),(1218,123155570753566),(1219,10268442654),(1220,12618036865012607426579),(1221,17114833077),(1222,815235103894503448),(1223,1153058409375604889),(1224,3137889),(1225,8523409192380991725769),(1226,126035018141776923609833493),(1227,38387859348752758043295792),(1228,977365238222078024),(1229,64987179143083960426365063),(1230,141295700902008),(1231,2941271),(1232,1153040259916300342),(1233,13134550210373355077668),(1234,3416405),(1235,8707894651363880632489),(1236,1720444885033402462),(1237,1121513419297726612),(1238,115465033918161135642271766),(1239,7933005284632488460420),(1240,972894631594926281),(1241,1153061709319864508),(1242,881477691019384335615975505956),(1243,1265581322467524670),(1244,140204712927420),(1245,86871686496284),(1246,38387195193901912921784342),(1247,689132662241525788),(1248,135802303979668),(1249,1053944579265732770),(1250,972894631259349140),(1251,136905774579798),(1252,138553766912067),(1253,7379386762146062336052),(1254,24093073512),(1255,3023207),(1256,1153058409375523017),(1257,1031427680909017257),(1258,262470492037476332793191841836),(1259,140754200305879),(1260,9445854480807183958088),(1261,9445705853218019000392),(1262,103366240968851),(1263,117110606307475),(1264,108202919607636520111628361),(1265,140754468946101),(1266,116558500888604),(1267,1135024764311314518),(1268,1026940575633997924),(1269,255924466300163609241788862052647153520837195420868614),(1270,9371914347487110922366),(1271,77380587561783242991714466),(1272,1720444883556876350),(1273,8560262140434176327816),(1274,2924885),(1275,257522057164249056065618214932),(1276,1026904286045216792),(1277,140204713124072),(1278,1134990675491332120),(1279,98966314942516),(1280,116558500986964),(1281,117658012614742),(1282,86321931223070),(1283,127554691555464),(1284,3449209),(1285,13134550210373355151433),(1286,3383655),(1287,7859209291242790887558),(1288,1720444883154198590),(1289,1139534415481462938),(1290,64987179071021967939264551),(1291,17114800344),(1292,1040442026653720711),(1293,1044934630963486856),(1294,1720444884026613847),(1295,15237582613719651172374),(1296,13023973324874504978454),(1297,4685909891720206073878),(1298,3121509),(1299,115465033918161135172050969),(1300,1873556825594003504),(1301,38388007008281438160666684),(1302,123151745196057),(1303,14315051745353585434628),(1304,8560320698775009566884),(1305,1121531562716471497),(1306,12618144956902162448454),(1307,12101951378660031799366),(1308,1724930340168548374),(1309,15089828501747556081668),(1310,3449161),(1311,31435650401713008532815880),(1312,31435650401713008532832264),(1313,9445881522749001547998),(1314,5829855722268025618455),(1315,12581147876616525365316),(1316,702645113142911000),(1317,684615869346856984),(1318,76170960756909156876255428),(1319,136904567349449),(1320,9298226493818341236872),(1321,4685936921015491215398),(1322,4685968444013859700798),(1323,1589840495638200382),(1324,1135023664531251224),(1325,13134568226422340083780),(1326,3514711),(1327,103366241001619),(1328,1121531562716471449),(1329,5132058759699407531524040141357188),(1330,140754200363239),(1331,9408961004756541432034),(1332,117653515968537),(1333,125352715067446),(1334,1540282755446382662),(1335,116553870123033),(1336,1148555905367113890),(1337,193520556818449),(1338,810733700538114069),(1339,8412616116498780954676),(1340,1026930671908069430),(1341,3547447),(1342,8634116660276118233255),(1343,1148557009912316094),(1344,940942028867007175288410374204),(1345,70125667436420724566597785),(1346,1053946228801650850),(1347,109955994861584),(1348,109413085282471),(1349,3023201),(1350,13023869734385554604100),(1351,12101519022650443767878),(1352,2924873),(1353,99517749108884),(1354,139104933036264),(1355,1481698022776799240),(1356,109960827248721),(1357,139104932921575),(1358,8560320698774472663204),(1359,9335097462319832473764),(1360,1720444882952634419),(1361,25692699239099677586669576),(1362,1134992876326625365),(1363,9445881522749001547966),(1364,12618144956902162473030),(1365,85768417222710),(1366,711616573504430103),(1367,118761551708181),(1368,8560320698775009263749),(1369,954848891298914388),(1370,3579091736498750930966),(1371,1044961022799618212),(1372,1031443076219551945),(1373,3579091736498281168918),(1374,810695765172363287),(1375,1135017067729920072),(1376,564565947324798962360032346260),(1377,1031448024021876937),(1378,1711436586065240109),(1379,139648245415966),(1380,29319919505397767626743839),(1381,1121531562716569753),(1382,972895731307806868),(1383,4686035992510107934751),(1384,1135043456009175137),(1385,7748766872050519959116362566647870),(1386,103367843513964111937658905),(1387,124825649627337670324174870),(1388,702608274738061333),(1389,846776246755074181),(1390,12101532526851584565256),(1391,1720444884832018526),(1392,2576128491667288936085707345477676),(1393,3137895),(1394,314473646274691918429740843030),(1395,1153058410315129045),(1396,1121523316177813670),(1397,193520556818509),(1398,16711950551),(1399,1607853794636169276),(1400,37783433323421443348201508),(1401,74357239914028594649227462),(1402,9076811514592278274246),(1403,314470321470415540720478142508),(1404,881516070503235676836121051156),(1405,103915996954748),(1406,140754200223957),(1407,257515709381291290243394338824),(1408,20605184092936967036127233118293770244),(1409,103366240018453),(1410,139654017376430),(1411,267426484283635815526437519368),(1412,465523892125557326400555437718122614956036),(1413,886468435123296013547863326727),(1414,12654934849062871531528),(1415,4686036001307274641446),(1416,14093884498192089145375),(1417,1607845547359404080),(1418,13208422760010325221446),(1419,7221171720671603667255883295662148),(1420,140204444549336),(1421,1153060605445709972),(1422,841876607301413200737071677508),(1423,9076843046387410321479),(1424,23019331688),(1425,9445881522749001416894),(1426,2576128490155799620174094440783916),(1427,4464580491881843695638),(1428,139104999973052),(1429,1724930340168572950),(1430,4686036011203080994878),(1431,9076811516241478590614),(1432,1711436585125765173),(1433,103366240837765),(1434,1035944471051493460),(1435,1035945576267300947),(1436,9076843046387410083975),(1437,7969952822025031950489),(1438,38387859353252509715259414),(1439,1121524411662123108),(1440,124807187701924),(1441,1067469673342738564),(1442,12101532526851450347528),(1443,124806717800596),(1444,13208332683068834390054),(1445,77380661420849018577494191),(1446,8302021240249378193558),(1447,9408852906269715513494),(1448,108202919607636519171989542),(1449,13208364209916567396390),(1450,70126220906302428157116551),(1451,140754468921532),(1452,15200585535083281694728),(1453,13577375654783514107952),(1454,1540285504695230486),(1455,15053020599039849799746),(1456,1153060605445234797),(1457,1153060605445644453),(1458,125906632220841),(1459,900803498022150168),(1460,1139539361270186146),(1461,7969952822021810364549),(1462,1134993975838171159),(1463,1130533264211607716),(1464,14093884498192089202719),(1465,139104060145843),(1466,9261373529272213880982),(1467,9445881521099733065823),(1468,487301631484059928958990654722889727778820),(1469,3624108048),(1470,105011816611870),(1471,140754468438203),(1472,14093884489946423025695),(1473,972894631594729629),(1474,631425893744188017085154500728),(1475,972894631594729605),(1476,7379161553578062700611),(1477,7221384602531700378310817012285462),(1478,7261716721353962852079568195223653),(1479,1121523865060425782),(1480,633892403540852115988185915518),(1481,1148557009710989502),(1482,1657454962383061072),(1483,14093884496543291498527),(1484,1121515609998917656),(1485,14130629332913430413334),(1486,257522661737839327822798422036),(1487,1031442526463664276),(1488,1711437685778587708),(1489,968391031363379357),(1490,9408965508355497582782),(1491,1720444884831576111),(1492,1720444882952527919),(1493,8523395679932775022793),(1494,1603340298196131876),(1495,97927603484675491683147780),(1496,3088741),(1497,108202698242201286787850310),(1498,12654952880505891864644),(1499,103915996545052),(1500,13134568226422474448964),(1501,9187383869000824160409),(1502,1153060604975808660),(1503,210015244607582),(1504,99514259046507),(1505,13134550210374361784388),(1506,1153058409374793782),(1507,118211795779732),(1508,140754468946029),(1509,32038674285319895036256262),(1510,14020088513049668231213),(1511,1139547611433017559),(1512,12654961887705280823366),(1513,99135754568056224505602065),(1514,13577299091390355546160),(1515,136905774579814),(1516,76170185763930494244798588),(1517,968391031027835037),(1518,1603340298196131908),(1519,1720444884026376251),(1520,14093884498193632993367),(1521,579421832775745762476176982148),(1522,12064648055249806393410),(1523,8560262138234951237713),(1524,981902380337037398),(1525,99135754586070623149162501),(1526,1040453574143418569),(1527,1008926177124515936),(1528,609133602681357536391301628050),(1529,2941239),(1530,122408425186410819356295234),(1531,119688342092277903713206338),(1532,136903627808916),(1533,59543433975688664711766024),(1534,4686036001307274756156),(1535,12617949347),(1536,138000857333908),(1537,9076798001593969074199),(1538,138544975355958),(1539,959366236432547868),(1540,99516809453716),(1541,959366238378950809),(1542,12148039837),(1543,12148039708),(1544,262470492037476332790507159556),(1545,968391031363379333),(1546,574473094970082794893887996036),(1547,574471886044236158666949132424),(1548,8560262142083443769477),(1549,7969952822025031950483),(1550,9224480049372071608498),(1551,77380661420849021262217422),(1552,69823657410009289765077124),(1553,7895918079571503816727),(1554,139654017458350),(1555,106397573658627413702680644),(1556,108202698242201286787850313),(1557,107599010100150317097787465),(1558,1067478469435760772),(1559,12027664488512367419431),(1560,1148538315999994054),(1561,28253823080),(1562,23690420328),(1563,140754200223897),(1564,123709488275604),(1565,139104798285972),(1566,31133566480230643780583444),(1567,1585320401457192977),(1568,846776247694631065),(1569,1724945734069534770),(1570,1139547611433017560),(1571,14093884498193162887207),(1572,140204444491992),(1573,99135754568063921825587268),(1574,206716307038281),(1575,7748766891393960289271083610914886),(1576,77380587633867778822865093),(1577,12101532526851450413073),(1578,136904768757976),(1579,136904768757913),(1580,56826191981916165036359704),(1581,140204444491929),(1582,99135754586077220420763656),(1583,1035941177416278153),(1584,109962438058089),(1585,1720444885033345118),(1586,1121526065091354820),(1587,14093884496544365207591),(1588,1148557009174192318),(1589,130307430326444),(1590,13135149190774271000644),(1591,544992736026804304),(1592,125355600846953),(1593,25233924169),(1594,66526963810377),(1595,139104933036248),(1596,2231322579062905054605010431819784),(1597,124826276897696021939372087),(1598,9076770979996407218326),(1599,1121515618656649288),(1600,534855084371945943980223701127),(1601,63778253305456582278062212),(1602,1121531562515169481),(1603,31133418946813199999639574),(1604,3800466176181677580310),(1605,4990042280206309504225034221305990),(1606,1612345298024783945),(1607,12617996332616766644255),(1608,1657439569220272176),(1609,572023679639691295),(1610,118761551708293),(1611,38388006895662306190114838),(1612,140754468921525),(1613,139104932790453),(1614,13909417055807135875151),(1615,12618144951404268740681),(1616,8560320682280187363476),(1617,1139548160047677613),(1618,9371954918370355814558),(1619,1657385142991847469),(1620,17114800360),(1621,257520848090832965900962045975),(1622,17114833053),(1623,7859258834688257720454),(1624,959382181498822790),(1625,1121527164602982497),(1626,4990042282019735149658621567631494),(1627,140754200355045),(1628,1121523316177100897),(1629,272378244514564324466885181462),(1630,139104932782293),(1631,74357498236005668642668679),(1632,8560329705974398263431),(1633,117111478493317),(1634,1031427681311695017),(1635,9408911461862038323398),(1636,139105000169653),(1637,1697925786378240077),(1638,972894630990553221),(1639,9445854497302006997205),(1640,886453928013460644046087569414),(1641,9408884439714182586569),(1642,1031427680908943508),(1643,12618144951404268347417),(1644,8781695141208057897161),(1645,1477237857550147654),(1646,8523368657784919343254),(1647,135804183290004),(1648,140754200223945),(1649,2924853),(1650,9076770979996205965462),(1651,9076870068535266394247),(1652,1121520016569286804),(1653,981897982155882520),(1654,140204444410009),(1655,14130701413602044952646),(1656,8634089656273023344775),(1657,792726454291046533),(1658,74357461301979076927676551),(1659,36573843389496063554936863),(1660,140204444549345),(1661,9076798002144061571207),(1662,1925300),(1663,8191327264457945768071),(1664,1148548761964495038),(1665,1121518367436087431),(1666,136904768684247),(1667,68916741670855888527229060),(1668,13208422760010325221414),(1669,626467786025566783427505848452),(1670,9076770979996205637767),(1671,115465624213968196417077286),(1672,33249445004552116728627268),(1673,77380587633862828805890180),(1674,77380661420850670529659086),(1675,2535571103424878000936832075251758),(1676,31133566520765789206003734),(1677,1121531561441304745),(1678,1121531560635736217),(1679,8560081976655523029127),(1680,968391031967555785),(1681,118211795853513),(1682,74357129229057803783684231),(1683,972894631594533017),(1684,140754468626620),(1685,1130525566757953671),(1686,15385134050509878386741),(1687,1148555360645005502),(1688,8449581680389965119635),(1689,1891581670672023614),(1690,1044928033423687717),(1691,1612398076529270885),(1692,1044962122512498852),(1693,139104999973045),(1695,9445872495206566863053),(1696,8781695141207319584934),(1697,138554371571901),(1698,1121531562649387177),(1699,99135754595085519656919108),(1700,140204444491977),(1701,886468435344661454830715985993),(1702,117110136447129),(1703,9187437930889862357145),(1705,12617996332616565317651),(1706,15771836446),(1708,7969961830870668173448),(1709,7342691439533838475398),(1710,116010624778388),(1712,59489605711627347496351491513511387206),(1713,135802303979684),(1714,1035941177416278183),(1715,2251609940426824538008949281472556),(1716,1711437685778645052),(1720,1720480069539831911),(1721,314474552969101674194794111049),(1722,4686022490508124356639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c2a69ec1050ca9 0x86c28b4b0b836a 0x9dc43b4d51842a 0x21de0c0891d1122) (w 0x1e2a448ca7311f9 0x1d3c381889102ee 0x1144231478b8bce 0x6043c5891c88c7)) (q (w 0x12c21f478b8f66 0x15b42b88ba49123 0x1e2c24f887711de 0x24942568d548adb) (w 0x2e960b787b28ae3 0x23f45d2848d0fb1 0x111c4aa85708fb3 0x1ecc3ec88e107f6))) (q (q (w 0x127c43b88ef11fa 0xb542b645718f16 0x1adc25689251722 0x43408781090ffa) (w 0x23bc3c5849f0ae2 0xe241c2837f10ee 0x79a086c8fd0f66 0x14c40c0891d0a7e)) (q (w 0x43667e885b021a 0x2f0a0c0c63b1645 0x91c39d41e785fe 0x2eca0ecc56903b2) (w 0x76436a82af064e 0x251c1f880050caa 0x120c1bb4005941a 0x91e2fa862283b3)))) (q (q (q (w 0x17ec30842ff8c3a 0x58c0ba87f486ff 0x22544c58896870b 0xbec18f8c108713) (w 0x15c64c6879c8adb 0x17ee1d183ab0b5d 0x15a35bc5ff172d 0xa04313408f811e)) (q (w 0x1a440c4478b8bfe 0x24020c4c31f0646 0x1ece481886f1316 0x1eea3eccbc110e9) (w 0xe2443147fd82d2 0xb1608682c48713 0x21a0f6c10d03d9 0x4344b24087821a))) (q (q (w 0x2096086882490b7 0xa7a3a9c10d0ea5 0x434526429f821a 0x23860868a8490ef) (w 0xa82477c10d16d1 0x43400642a1821a 0x23f608689ee801b 0x5a009c10d0025)) (q (w 0x4343b24017821a 0x24760868be28ecb 0xa12410c10d1041 0x4344e14285821a) (w 0x25960868cf0924b 0x1cea086c10d14f9 0x5b43ca49c384de 0x1f424f7c9870f56))))) (q (q (q (q (w 0x1f42526c16f02f6 0x199414c4a7d82de 0x275415a84be8533 0x15441b542b5964a) (w 0x26e09b809a8ccb 0x1ee4542c279112d 0x2e4613b879e96d3 0x20025cbc1b116a5)) (q (w 0x9dc44a4ba582ce 0x24025e0c87b1767 0x9dc3a04bc382f6 0x1f440b687ba97c7) (w 0x62c1304cf1870a 0x1ac0e14cfd831e 0x355e13b87089aab 0x357e00a800b0022))) (q (q (w 0x21f46b5c277112d 0x2c00887089adb 0x30a425f4d6f802a 0x1fa223bc5b708ee) (w 0x2e4225fc7c502c6 0x58c3ef4c2984f6 0x18345c885709aef 0x35ee13c88629af3)) (q (w 0x97c41282491249 0x20961538bff04ca 0x22226bec1670fcd 0x360613b8d7f82f6) (w 0x26ea1c9c3930b5d 0xb3c0f649bb82ce 0x218c05d879e859f 0x1060208cd09b07)))) (q (q (q (w 0x32860d285571941 0x1df269cc54b1a71 0xc942124d8587be 0x362627884fe9b0f) (w 0x29d43c980bd0f39 0x362e0828d8694eb 0x1ff650287fd0fa1 0x22546c6c2790f6d)) (q (w 0x3646245898b1b1f 0x262c40081610fb9 0x123424584a91b22 0x364e0ba88889b23) (w 0x364c13c81750f55 0x1f1413c87929b2b 0x12646c74d959b2a 0x36566c8898b1b2a))) (q (q (w 0x1ece53e84990f65 0x140253ecd951b22 0x69469c4d918aea 0xc8c27886189a73) (w 0x29f40bd8d949b2f 0x29f413c879c94fb 0x36542548d7c9b2b 0x27fa6ccca7d10de)) (q (w 0x29f46ca8d9909ca 0x222253eca7d10c6 0x9ec3cf4d9584ee 0x26ec6148a7c9b33) (w 0x9dc44484a9091a 0x5b43f44d9b94fa 0x367e6cc8a7c9b3b 0x366a6d0c16f0f89)))))) (q (q (q (q (q (w 0x29f413b8d9f02f6 0x10226cdc89714fb 0x9e43dc4a47948e 0x366e6cd8a7d1b3f) (w 0x88c24681610fbd 0x5866cd8a7d0832 0x584481817b1b35 0x3dc593416194fa)) (q (w 0x122c4c5889494fb 0x15c26cdcd9910c6 0x366c13c82770916 0xeec1de862c9b37) (w 0x12346d04da38696 0x2c9c08189ba9b43 0x366c6d2cda1091a 0x36142734d9b82c2))) (q (q (w 0x5c00980189b0b 0x2b643cf4da7801a 0x36a60b08b2695b3 0x22243cf80f71b39) (w 0x13f26d5cd9b1b52 0x33dc4f74dad8326 0x366c0b08dab04f2 0x2c9c081898699ef)) (q (w 0x36be150861a9b57 0x366c67b8dab1afd 0x37439e416182c2 0x108267bc7930196) (w 0xfa41b64d9b94ba 0x906120809a9b57 0x2da26d8cd930f89 0x12343ef4b6982c2)))) (q (q (q (w 0x2b1e0818ac69b67 0x5845b48da9112e 0x28ec1d1837682c3 0x2e4273847d15d6) (w 0x1dc21d1c2e5094e 0x15c0348b6994e6 0x7b439e80930376 0x924125819f0346)) (q (w 0x1edc153825f04ca 0x1e7c64787950916 0x2a41d187990f3a 0x129c59380ef02fe) (w 0x28d418e874f0e06 0x5842f38745128e 0x434295409387e2 0x22342e982490aa2))) (q (q (w 0x67c18182af04be 0x335413289c11116 0x1e7c44183f1176e 0x22344f5888a855f) (w 0x1bc1b885510aae 0x1f1449980cb0e12 0x2edc17983f10f3e 0x220c2f38745128e)) (q (w 0x1064272846d055e 0xc7417284050bca 0x1d144a38a350086 0xe4424584a7164e) (w 0x24c246847d0812 0x179c3a389a507e2 0x1e7a157c17f02c2 0xabc64f82fb1612))))) (q (q (q (q (w 0x251c51a82e5094e 0x11f420483910e8a 0x1d1c4d283f10126 0x24e43181610bce) (w 0x1e4c157c1630f29 0x24c13c8c8f0607 0x179c3a28947091a 0x1e72049c161094e)) (q (w 0x367444443a39af6 0x27ae4f7827908db 0x2c9e0b080930972 0x27bc59ec1031679) (w 0x24c4f54c8f84f2 0x2c6e1538b1a93d7 0x2c9c4f58a7d0f3d 0x24e0498161191e))) (q (q (w 0x74a4f5c1b104e5 0x6945b28557124a 0x129c4c3809294fb 0x2222593c1610972) (w 0x5ec6d28987167a 0x24e593809302c2 0x5860dd806b0395 0x6e217ac2fb05e9)) (q (w 0x2e432e4b278d1a 0x166431240af815e 0x1c3427881e6967b 0x327e05e87fc991f) (w 0x16c26d2c27b0e79 0x2c342104da98b32 0x36844444db58646 0x36de0498d9902f6)))) (q (q (q (w 0x24e6db82770125 0x1fec253816d11f5 0x251c4ab864d0c46 0x15942b485e70e8a) (w 0x36de049888f0126 0x23ea6dcc2f909f5 0x126424587d702ea 0x36de0498db70fb2)) (q (w 0x1d1c34c823f111d 0x159c1f885690bce 0x2d22049c0931b6e 0x14aa6dbc6f7133e) (w 0x17c2001c54f0006 0x149a6ddc55908c2 0x1ed26dec52b160a 0x1bda6dfc7db016a))) (q (q (w 0x21cc41b8967133e 0x11844bd4dc1869a 0x13c45da86f69b87 0x155467c4bb58aea) (w 0x371e2aa85f09b8b 0x13fa6e4ca8b0b65 0x1eaa6e5c90d0c6a 0x20726e6c7d1016a)) (q (w 0x1db43134dcf933e 0xbd42044dd194ba 0x1b8440e4dd3934a 0x37562a78a648dc3) (w 0x2b7c3118cb910e5 0x375e0d08a9e9973 0x1ed26ecc1630ffd 0x122c47f4ddb82ce))))))) (q (q (q (q (q (q (w 0x377e04981751bbb 0x1f6a23bc47714d9 0x24c6ef8de18932 0x18942cc81b89bbf) (w 0x1f9448a41b984e6 0x12e459586269bc7 0x262c2fa8929057a 0x23fc4bf81031a76)) (q (w 0x2c9e59388409657 0x27c42cb859904e6 0x1f6a6f2c6291542 0x9ca6f3c48d02c6) (w 0x2a846f2815d007e 0x1db46f387ff057a 0x1bcc52e8a7b0cfe 0x262c49484a71272))) (q (q (w 0x1ffa01fc9271656 0xfc08180fd1bb6 0x24c449810b1bbe 0x376e0b387fe9657) (w 0x2d661d6831f16b1 0x2c526efc1751bc1 0x2a7c0f64b158b22 0x154419d84e0953f)) (q (w 0x33145a08a9e9bcf 0x73c0e9821f0542 0x69403e8557153f 0x37a624c87c4998b) (w 0x30226f5c89502e2 0x13943fe4ded81a6 0x1f7a3fecacf0932 0x316c3fec7fd0932)))) (q (q (q (w 0x19340b488009bdf 0x102436f894712ae 0x17ba6f8c3f10152 0x37c413085c912c2) (w 0x37b46f786351256 0x119462d84e509f2 0x153c4b08a649bdf 0x37ce3748df1922e)) (q (w 0x1ff4469816916da 0x37ac6f7819302e2 0x5a659584e518b6 0x1ff644a848b1111) (w 0x122c5024b6d82d2 0x299a502cb6d159e 0x11da6f5c54f0b46 0x251c506873b12b6))) (q (q (w 0x13c419184fb0e16 0x15d424a8deb11f2 0x11de17c83f11206 0x7b42788deb11f1) (w 0x8f42e982490e76 0x33f4578828d04be 0x92423b81ec95e3 0x16ec152825f0ba6)) (q (w 0x240c6c8870b15e2 0xbe40698cfd07e2 0x122c46344778916 0x64c0cf847715e3) (w 0x2cac0858a051bda 0x1f4223bcb6d02d2 0x37be2458a058932 0x231a6fac54f1951))))) (q (q (q (q (w 0x37ba6fbc7cb091a 0x1b7223bc16908ee 0x3a26fcc07300d6 0x1ba45ce8db50036) (w 0x37e40e84dfb87e2 0x924125810d124a 0x37ec48b854f1286 0x129c6f68193033e)) (q (w 0x18d4469883f0216 0x37b60a3890109f2 0x13fc37b802101d1 0x269438689470812) (w 0xc8c1aa86c70d8a 0xa7a010c3f109e2 0x3a61328b471bd6 0xa7c0f682491881))) (q (q (w 0x372c18e85609bf7 0x37ac0de84ef068a 0x3a40c9819f1bf6 0xf6401089170a9e) (w 0x51c0698ded1256 0x18d4469883f0216 0x2404552890109f2 0x2cac0b48b6d08ee)) (q (w 0x8241cd858c81d3 0x2d1c286850b02d3 0x8260d2855519aa 0x82423bc4990fa5) (w 0x2db656789868ac3 0x2d0c2854dcb921e 0x2b2c2e2850d1bd7 0x139462d8dcb0aaa)))) (q (q (q (w 0x158406b8def080a 0x2cac074816f1bd2 0x15840d284768ac3 0x9922b0c0e902de) (w 0x1d4a6e5c0d3053e 0x2b2e2aa8acb0b8a 0x1f74565848d1201 0x74c0e7821f1b96)) (q (w 0x15540d287c71bf2 0x3a42b0883f121a 0xc6c1ba40e99656 0x138402a81c28ac3) (w 0x2eec0e78261043e 0x1724233807d0ab2 0x1582270cd1d0bb6 0x158660a8379076a))) (q (q (w 0x742565cacf0ff1 0xd2c02a8dcb85ba 0x13840d18c150ac2 0x17142ed85f30ea6) (w 0x156468e807d08ce 0x2cac20c840501d2 0x31162328c4481d3 0x37b61aa85ad09f5)) (q (w 0xa9c1324df993c2 0xc8c37084089bfb 0x220c4468a790dc3 0x138c2764dff87e2) (w 0x185c1bc837d0732 0xc8c40e44e38efe 0x380e2e184e29c03 0x19142328c5b188a)))))) (q (q (q (q (q (w 0x4bc63b4e058832 0x381c1538d629c0f 0x88468f4dfd9bfa 0x6f42e985270006) (w 0x31061588dfb1882 0x2c726fdc54f1529 0x30258bcb1713ea 0x29b41ac83a50036)) (q (w 0x1c2c38989470d9a 0x1ba427f80ff020a 0xfc42788323173a 0x191c58d40c185f2) (w 0x310258ecb2b01d2 0x31062a7819f0316 0x381e3ea848d11f1 0x37dc1f88b9d1bf6))) (q (q (w 0x2e747034dfb9c0a 0x37ec6fb85db07e2 0x2c7405480d31c0a 0x2cac0748dfd0326) (w 0x24142b7890e963b 0x10641588c4109ba 0x1f4c62288f71192 0x310662288f7091a)) (q (w 0x23da6fbc64516ad 0x96c3e98df7091a 0x2c746208c3b01a6 0x2c760748b2b1bfa) (w 0x2a7e0d28a07153d 0x1cc03582f11a15 0x15540d287c7153e 0x3a45958405163a)))) (q (q (q (w 0x1cb464883748f8f 0x16444fb8a0d05e6 0x23e448184f1103a 0x1c7440e87d4963b) (w 0xfc451a86ef091a 0x19141f88b1d1b66 0x2c7624687d2946b 0x34c51a8c3b91ee)) (q (w 0x744560822f0152 0xc741a5805500a6 0x64c0d18c150ac2 0x2a7c2f984e10c8a) (w 0x119c40c85c90bb2 0x1f1c2ac8d1d00fa 0x2cac20c840501d2 0x2d4c137894e80a7))) (q (q (w 0x3a650689570e76 0x29742fb88550f6d 0x207438c871f0d32 0xbe4370434b89e2) (w 0xa9456c44e187e2 0x2b2c48b45619bfe 0x234c56787ee8dc3 0x5b4370834b0646)) (q (w 0x994130823d0ac2 0x1b2c5a2434b87e2 0x10243c486e300ca 0x1ebc37082f902d6) (w 0x1f2a2b0c3f11196 0x2b3c3f7849902c6 0x37fc2b084e111a6 0xd2e029834b0152))))) (q (q (q (q (w 0x1fdc24c81650fa5 0xd2c445890d159e 0xd2e0d881ce82cb 0x15862a7864b14c9) (w 0x10220b2cb2b02ca 0x251c37286f7023e 0x13ec583870b0e26 0x29ac44684f10646)) (q (w 0x225c3cf8cf90a9e 0xfc444a888314f2 0x246407e8bb4823f 0x1ee446a892b1102) (w 0xb4c40646e187e2 0x99413085cf09d2 0x1943c447c79892 0x1ebc07e817d024a))) (q (q (w 0x21544ad89ee946b 0x19ec4a38a350646 0x2a420486e70dbe 0x2b0627283f10f8e) (w 0x1c34365871d1bf1 0x2b02565c6eb0dde 0x12643e54ac185f2 0x70c6794b45854a)) (q (w 0x249407382c9000e 0x92412584e9101a 0x2ffc12e81750b9e 0x2b0446987c7168a) (w 0x47c20286e11892 0x5d43e947c78ac2 0x1f1c560c90d0932 0x5960298b2b02ca)))) (q (q (q (w 0x222444685911ae5 0x27823e3c8951106 0x3f42c886f7133e 0x32ea4cfc7ab11f2) (w 0x3f427883230b22 0x122c25387b7122e 0x234a4cfc3f1133e 0x267e4cf8af195e2)) (q (w 0x3106486848b11ed 0x365a4cfc7c7133e 0x2224535888d07b2 0x324644a888314f2) (w 0x33ce1ec85750c31 0x11ac6488a170dc1 0x1b864cf84050832 0x267c3708a17121d))) (q (q (w 0x59423585f10a9e 0x14c5958419080a 0x1c442ba8a8082cb 0x102437287610dc6) (w 0x245a370c3f105f2 0x1386370892b09c2 0x17642708b4511a5 0x2a46b1828d0bb6)) (q (w 0x2cac0b285c904c2 0x126415287d289c3 0x5946b184e1121a 0x2bc07d8d8682cb) (w 0xeb437283770812 0x120c3858713128e 0x47c5358501092a 0x42c1f888950f3e)))))))) (q (q (q (q (q (q (q (w 0x3043d7411f85f2 0x1b865d38da889c3 0x1024057831f03b1 0x251c3728d8b10aa) (w 0x36443858713092a 0x2be17c83f109c2 0x14c595810b0ac2 0x1edc07e8df283b3)) (q (w 0x14c595811f03b2 0x47e27281650326 0x1cec28b826f0c49 0x1f943858a0d12ae) (w 0x1f2a0ecc4f10b22 0x234c39dc49902ea 0x1208fcac1023e 0x2e438584950906))) (q (q (w 0x2e7427f80fb0132 0x1e7c44684f10dd2 0x1617c810b07e2 0x2d44e082a50fa9) (w 0x1a340dc40998152 0x16042bf8377164a 0x24e4280831f095e 0x255c3888d8b10aa)) (q (w 0x1b8c2df8a7b128e 0x10244fb86e70dbe 0x1ba45eb85f70132 0xfc400284e101fa) (w 0xbe42ed81930216 0x245c07e86e8800b 0x64c00288950f6e 0x2bc4ce40058bb6)))) (q (q (q (w 0x17bc2a7899f1922 0x42c04980050be2 0x11ac0b281931656 0x14c2028419023e) (w 0x47c620811f15e2 0x2b641588b16800b 0x1b2c6b040998152 0x102436f86e3141a)) (q (w 0xc8c04c80af84aa 0x19146ea888d09e2 0x2e3a04cc2f907e2 0x225c2b7888d0a9e) (w 0x26423588890f2e 0x1fe204cc419080a 0xac43ea411f82da 0x2d605480b5162e))) (q (q (w 0x1024373867b1469 0xbe41f887af016a 0x2c5a05ac6451baa 0xbe41f880a9054e) (w 0xbe41f880af0c8a 0x14c05a832309e2 0x176c6a240af9656 0x2e41928b00816b)) (q (w 0x10241aa8c4b0912 0x1bbc4d286cb08fa 0x129c1ec89390dd6 0x23e43d7891901fa) (w 0x1ee205cc2f907e2 0x21520b2c7ab0ade 0x13c419181651596 0x11ac3cb80b50172))))) (q (q (q (q (w 0x101417c8099015e 0x2cac08583f10832 0x266002860d00a6 0x9742b9819303b1) (w 0x33242e785f50c3e 0x375446583f1054e 0x262c46a40af8c8a 0x16c2057c883015e)) (q (w 0x25e42bc80b983e2 0x28740d982b7164a 0x1ccc3b6851713e2 0xc9c3868c8f0e3a) (w 0x32ec37586ef14ba 0x129c2c884f11272 0x1e5c05a88d51196 0x3f4057846b118e))) (q (q (w 0x101404c88830f4a 0x14c595810b0832 0x16446334099800a 0x1db466485f5137a) (w 0x375448286f714ba 0x243a057c0fd0c8a 0x2be1f880af1316 0xc8c46785b71975)) (q (w 0x243c48284a70b22 0x11ac47b8797016a 0x222c3d680fd015e 0x101400280991192) (w 0x160298b2b0832 0x143428580331685 0x26632585ec8067 0x155410480330b8a)))) (q (q (q (w 0x982057c405034a 0x5962e285c90066 0x17b42358645015d 0x15540d281650be2) (w 0x2cac20c8405000a 0x1c2c3f2400580a6 0xca40da86a8815f 0x90c6218bde836b)) (q (w 0x192c6e141b98bfe 0x826595800503b3 0x82402989fd0f55 0xde418d893c80a7) (w 0x3b411080d1184a 0x1bc0df8a190676 0x90e5ab85ec8443 0x1564270c2a70c8e))) (q (q (w 0x2cac00280530aff 0x9240cf81ec80a7 0xa7c346c25f04ca 0x2b3c24c8cf0853f) (w 0x25e2371c9010d53 0x343c19381b11a6a 0xadc27885911976 0x8846f289170576)) (q (w 0x297c36e803900de 0x11f45db87dd1266 0x1db4245890d091a 0x297453d870d0e3a) (w 0x24e437986eb0dde 0x1ff407e86e3094e 0x156408584050c42 0x14c1048b2b000a)))))) (q (q (q (q (q (w 0x1564654890280a7 0xf3c1938ab48443 0x190448c46e3894a 0x82424582208dcf) (w 0x826595800500a6 0x14c1048ca91255 0x15fc59580050ab2 0x350a029cb2b000a)) (q (w 0x1434104c50b0616 0x15646dd85c51ac6 0xda43a94221834a 0x6946508b4706d3) (w 0x145a2bfc5590be2 0x345a3fec5950366 0x17242bf493d8af6 0x1eaa2bfc1a504c2))) (q (q (w 0x32c502499f8916 0x29f403780770e7e 0x1b724fbc901104e 0x29f44998a5f00de) (w 0x123441f8bb70fba 0x8842bf89f70916 0x14e0298b2b000a 0x972110c6451b85)) (q (w 0x1384029457f854e 0x1659580050ab2 0x18641ee81790ef5 0x21a4439883709e2) (w 0x315a029ca7710e2 0x21bc2ba80530a9e 0x122c438809310f2 0x21ca029c0050f3a)))) (q (q (q (w 0xa270c54f176a 0x2c3437b49f79672 0x27f64348873106e 0x1ba46db81930695) (w 0x1584439434b87e2 0x218c07e84e10696 0xfc4049887910f6 0x15844fe434b800a)) (q (w 0x3f4437834b00b2 0x21c453b886300a6 0x24c43c887b10d2 0x21ec24583f1000a) (w 0x155462b4053800a 0x1386245886e8697 0x1f9c24c81630f85 0x21ec6e2887d159e))) (q (q (w 0x218c049887900a6 0x1443d84e1000a 0x24c0ec887880a7 0x2032029c00500a6) (w 0x14c27045618596 0x138a029c00510f6 0x13862f985c30aaa 0x10642328c4518b6)) (q (w 0x37b46e044e38c8a 0xfc44388a7709e2 0x27f641b887310d2 0x16443aa85b718cd) (w 0x371443e80fd0f82 0x1b2c38e876d13fa 0x1bac3778a5d0e1a 0x138c3ce80fd10aa))))) (q (q (q (q (w 0x21a46ea8873106e 0x218c1f882210c8a 0x24c002887900a6 0x138e3238dd48443) (w 0x1bbc38686cb13fa 0x21e402989390dd6 0x88443784a70126 0x312c42049fd800a)) (q (w 0x74377865d0d96 0xfc4060892d1b6a 0xeb43628c4a803b 0x7427188728183) (w 0x129c4fe80ff020a 0x21e402988630216 0x21c4110886f0126 0x760028a7710d2))) (q (q (w 0x21cc1ec848d0041 0x7443e86391baa 0x218c085886914ee 0x21bc049887900a6) (w 0x7600288710442 0x119c010c6470be5 0x21e400e8559146b 0x143ce80530126)) (q (w 0x32cc2c78218803b 0xd5441b848908fa 0x21e437786cb0e66 0x3041ec84f90126) (w 0x138c41b4a7790d2 0x21f404988791552 0x21cc43387549553 0x31942c78b949583)))) (q (q (q (w 0x32e42db8ac11966 0x1c74399876d05e6 0x2aa43778a5d14ee 0x1834085887d094e) (w 0x21a4049887907b2 0x742aa89fb146a 0x14c04988790f3a 0x76002822110de)) (q (w 0x11ac4fe879710f9 0x24c43c8419080a 0x3f408e822100a6 0x760028863003a) (w 0x186c4fec2ab0f85 0x191c2f685c3091a 0x14c00e8559146b 0x884437809310f2))) (q (q (w 0x155451a401d800a 0x14c110886f003a 0x16002809310f2 0x2b4a00ec31710ed) (w 0x1bbc52e871d0eda 0xc9c25a859b0842 0x6940b285ec80a7 0x156423542218aaa)) (q (w 0x28d6233897a862f 0x2a8a53bc1a51ac5 0x4bc4124aa380ca 0x1bac4d288989553) (w 0xbe41f886f70dd2 0x94c27f46e989e2 0x269438686990812 0x2266054825484a7))))))) (q (q (q (q (q (q (w 0x2b0625a83271975 0x1432565c3251821 0x6b45a94ad38b8a 0x2b660c987e4835b) (w 0xbe41ec8323148d 0x87c0e14a4787e2 0x2b145928624843f 0x12bc3ab84950eda)) (q (w 0xc8c56b8a5d096a 0xfc42c886f7119e 0x9c43124b0d8bee 0x1b7c50689570a36) (w 0x12bc07f82f50812 0x233c1918b0d096a 0xbd62fb83f10b22 0x24c36fc17b11fd))) (q (q (w 0x19045b689029657 0x2cae595864b1112 0x2c340828c9f05e9 0x261217acacf0216) (w 0x8bc2d94985959e 0x16441918c78961b 0x2d1613a88929687 0x24c0028b6d8f6a)) (q (w 0xafc2cb89d4973b 0x2b145b886230d6e 0x125424187590eda 0x12e449c86eb14ba) (w 0x2cac5ce4b718bee 0x125424189d4973b 0x2e763258b9c976b 0x2e745dbca2d0f55)))) (q (q (q (w 0x2dc2595cb2b000a 0x25844934b7181ee 0x376a595c0931656 0x122c5954b9d8952) (w 0xd5401e88b49883 0xfc431a80c107ea 0x1bbc36586eb134a 0x2f42060c3d9069a)) (q (w 0x233c191892d0b6e 0x2f462c884a7116b 0x2ea42c185ff0e45 0x2f542d7862303ea) (w 0x13e4659858f0912 0x297406087330eda 0x245c1ec84a70dde 0x139a060c3f117a2))) (q (q (w 0x420489a50dfa 0x122423e88410ada 0xc7c1ec810b07e2 0x24e42108d8b01fe) (w 0x129c08583f10182 0x3060b78aa48003 0x7d65958c410f6e 0x140fa848b0ca1)) (q (w 0x1d8c63141f59656 0x160e24c8a4c8adb 0xbe4374860f09f5 0x1bdc375870d09e2) (w 0x1b7c3da472387e2 0x24c493848b1083 0x2cac0498b449657 0x153c2f94b2b800a))))) (q (q (q (q (w 0x310664f82549753 0x1eba621c5550bd9 0x312e6ea88f902f6 0x15d412a817514e9) (w 0x319e17c84f107e2 0x319a63cc4990f25 0x319e625824f02f6 0x40c2ba82f91881)) (q (w 0x1c8c63387ab1112 0x1c8e62584f107e2 0x25ec463817b0f49 0x14049872312e6) (w 0x1c8e2458b2b03ea 0x1f2a344c6890941 0x9d43e24c4182de 0x62c0c681cc9897))) (q (q (w 0x323e13a888c98cf 0x1413a84991b61 0xe2ed80029923 0x220a391cc910e45) (w 0x327e0028c9184ea 0x240a391c48b0e45 0x2322650c7b918ae 0x1eb2685c7ad146a)) (q (w 0x155459f888b05ea 0xbd447c4b3f800a 0xbd61a68c570f8e 0x1e5424c81630f25) (w 0x375417a879f159e 0x7d45958723167e 0x15542f942f5800a 0x2cfe4b98d0b0f8f)))) (q (q (q (w 0x23dc3d68c5b121d 0x17646504d0b8aaa 0x2cfc17a8d0b0bda 0x1c8c59581f50126) (w 0x9d444542f58916 0x12645b884be9943 0x1417a82750216 0x22246e18882897f)) (q (w 0x155413a8bc496e3 0x7d400284bf1942 0xbd617a87231656 0x245a25fc5551115) (w 0x444a47239baa 0x28d4469817b1202 0x2cac0fa80050f6e 0xbd4328400185ea))) (q (q (w 0x1c8a000c0050002 0x2f451a88d3148e 0x316c480816f0fba 0x1c8c32887b68e47) (w 0x24ac2ec8c43121a 0xbd40fa8b2b0002 0x5bc3ed4001800a 0x9b452941f5891a)) (q (w 0xbd6049884084db 0xbd2391c48d0fb5 0x2d1404987b503ea 0x191c17ac093000a) (w 0x2c1465940018002 0x291e39685ae9083 0x223245ac5911169 0x13e47014b2b9baa)))))) (q (q (q (q (q (w 0x28d459f85ef118e 0x28d43cf4b3f92e6 0x28d44654ca19106 0x1c344604d0b8f5e) (w 0x1bdc37486eb0bea 0x1ba627882f907e2 0x1c3412985f51181 0x259c2ca8b7884a7)) (q (w 0x1ba412987191692 0xc8c1f882f909e2 0x16b44b340bf817e 0x94c3638719151e) (w 0x95617c84f104aa 0x16564818c450f71 0x230662d8dd511f1 0x1ee42ca846509c1))) (q (q (w 0x13a270c4191206 0x29b44f0849f0b1e 0xbe412986eb0e32 0xc8c2ec83f109e2) (w 0x316c62188f6809f 0x2a2c27345958bb2 0xd2c4444a6d8b5e 0x2fe05f834b9116)) (q (w 0x2a2e6218c4511ed 0xfc405f82550695 0x328459583230216 0xbe412940bf8f3e) (w 0xfc45e8425389e2 0x2de66ea888d0697 0x24b402083d10d11 0x1b1c375871906aa)))) (q (q (q (w 0x13c437482f904a6 0xc8c000800507e2 0x2f142aa888d1116 0x2fc6ea810b16f2) (w 0x465080050002 0xf460b787de817f 0x1a2662185d9091a 0x2b1e374804f158d)) (q (w 0x1a24563816f1639 0x2fc00280010696 0x1a260b787d48697 0x37541a58b79891a) (w 0x2f443dc434b8002 0xd2c3d7846b142e 0xfc420c8405069a 0xd2e27280011baa))) (q (q (w 0x328651a848d1881 0x129c0818a391701 0x345e2c882af1473 0x345c68ec48d0f25) (w 0x27ec3dc83f11a2f 0x342c65087a50ab2 0x2fc0008dd50696 0x1e5c59f87a48697)) (q (w 0x179420c897312f6 0x12141208dd293f7 0x6d402986f30dd6 0x14e08182bd12b6) (w 0x1e4c53a816d0f2a 0x42c002824f07e2 0x46ea87af0646 0x371402787ac836b))))) (q (q (q (q (w 0x1ebc0ba81b50f72 0xd2c4fd8dd50f56 0x13e0028001017e 0x1ba4081817b0fe9) (w 0x2a2c2328e02836b 0x59c20c81b511ee 0x2f402987f4836b 0x155462b87d102ce)) (q (w 0x1400083f1036a 0x13c19186210216 0x405f834b13f6 0x23e2029c04f02de) (w 0x375402981b582f6 0x14e027834b0002 0x27ec563859509c1 0x90446089188483))) (q (q (w 0x2fc1a5804f00a6 0x13e00080051baa 0x170c63b83170bd9 0x12343e282ab0c36) (w 0x139408e8419080a 0x9d4027405384ea 0x45b840bf800a 0x75416086268483)) (q (w 0x16dc12c819d03ae 0x1a043438cd10b7e 0x195432786530d62 0xc8c07d80f301ee) (w 0x49449089bc81e7 0x19ec492888b0aaa 0xfc419184210de6 0xa34079829d0176)))) (q (q (q (w 0x1bbc38e86f30cce 0xbec0858a5d0eda 0x203c05d89a50812 0xc8c21086eb04a6) (w 0x164462740f387e2 0x186c302892505be 0x1c743b6880f01e6 0xfc421086ef14ba)) (q (w 0x12e46ce40f38646 0x2fc444824101e6 0x4027800500a6 0x95425f8bc481e7) (w 0x2ec1f88b710646 0x2cac07980531656 0x14000804f017e 0x32dc47b404f82fe))) (q (q (w 0x119c42640bf91f2 0x3ee36182c481e7 0xefc591419d8c62 0x2c5a0eac6010c5e) (w 0x91c30d41d785f2 0x90649c8a5d0eda 0x2efa123c6471931 0x129c49c8a5d0eda)) (q (w 0x9566ea817e84a7 0x1f5a17dc98b10e9 0xc5e027816f091a 0xd2e3d8805310b1) (w 0x1f640278647062e 0x94e027860d04a6 0xc5e05e816f0fad 0x12162a38bd11221))))))))) (q (q (q (q (q (q (q (q (w 0xc5c242870f120d 0x31dc2f68467119a 0x191c2b3856307e2 0xc5e02786470696) (w 0x241c0eb82f91131 0x159c2b183f1090a 0xd2e07e888e83af 0x75c46684670f62)) (q (w 0x21d415385ed18ee 0x94c0278647062e 0xc5e621817e83af 0x2f4242c70f120e) (w 0x119c0b788cd0fae 0x159c2b183f118ee 0x1ec417d804f0c8e 0x94c0eb89230696))) (q (q (w 0x121446640bd809e 0x158c1f88c7708c2 0x1ec405d86470ace 0x2a458d41d7988a) (w 0x241c110885884a7 0x118446682530e1e 0x158c1f8840518ee 0x94e47d86470ace)) (q (w 0x23ec12981d710e9 0x18aa05ec04f017a 0x1d9c211851704e2 0x21d20ebc6eb0e32) (w 0x129c0eb8d2d13c6 0x159c2b2856907e2 0x176449185c30c8e 0x75e44785db1222)))) (q (q (q (w 0x1fec25c82bd15c9 0x5ec3d880fd02da 0x248c44781d711f6 0x15a42b280bd0bb2) (w 0xc6c1b7404f809e 0x13c2988a94817b 0x2224230888283af 0x3ce079879a84a7)) (q (w 0xbee47c8c570f5d 0xd2e2ed8b790f5d 0x1ee2079c53b01e5 0x17641f8879f1a2e) (w 0x121429d8ca0890b 0x14c41a585f301e6 0x3ce32381d7009e 0xbec2f9853b12e5))) (q (q (w 0x13c29885e501e6 0x3ce32381d70bb6 0x223413a824710e5 0x14cc07981d70bb6) (w 0x69442b4247809e 0x9d443982a704ba 0x24142ed888d0b92 0x14c12942fb8bb6)) (q (w 0xbec13a88470a76 0x91c29886470be6 0x14e02781d701e6 0xd2e3238c9910e1) (w 0xaac242c48d0f85 0x118443784a70482 0x21f4433853b10d2 0x191c2f985db0bb2))))) (q (q (q (q (w 0x274a120c0fd0a62 0xd2c12084bf854e 0x13e2e4804f02fe 0x211c43184bf1115) (w 0x91c17d8053009e 0x13e0eb85c901e6 0x13c04982f510b9 0x3ce2a0890a80a7)) (q (w 0x75e3da81f50dbd 0x90618881ab0a19 0x75a123c0510a55 0xbee5c881d7809e) (w 0x220a188c2771b41 0xc446c0434b84ee 0xbee0eb82fb0623 0x12fe503892503a1))) (q (q (w 0x31a2270c2771119 0x14fc58e45698b46 0x16fe29f88f68b2b 0x18ae0b7817b0b2a) (w 0x206c340c07d140d 0x27fc0b784848d63 0x4340e644858f3a 0x2d940d28dd7124a)) (q (w 0x18ac4fc46c389ea 0x121629884850d86 0x75a315c6b10f31 0x5fc31582fb090a) (w 0x23e2242c0530a62 0x215c0bd8cc50b2a 0x20bc465887302de 0x75c02984850f5e)))) (q (q (q (w 0x138443942fb85f6 0x14c2a282fa890b 0x43425f405383ae 0x138624687ca85f7) (w 0x241c361831110e9 0x1ec441a88590a7e 0x246c04985311222 0xbea029c053009e)) (q (w 0x255c68742fb80fa 0x14e40494311941a 0x14e02981d70b2b 0x75e029804f1689) (w 0xfa199c33301d9 0x246c029860d01fa 0x13c449804f116e 0xfe02781d710f2))) (q (q (w 0x23bc15482c50ad1 0x75e2c5861c809f 0x1b622b4c27b1af5 0x1ac600b800d0026) (w 0x1b7e07e80f708d9 0x228a374c27b10c5 0x211c29889310d86 0x203c13c80930ad2)) (q (w 0xfe029803f04f2 0x2412029c275101d 0x9e444545698a72 0x1f660378de68e1f) (w 0x2a9a166c2cd059d 0x2c4c3f242cf8b52 0x2efc3b18bac8ff7 0x21661cc877e90af)))))) (q (q (q (q (q (w 0x185a167c1d5059d 0x164c6b3485990b2 0x31606a80c49133 0x2f3a460c4491325) (w 0x178c37a49218bba 0x256e220856a8deb 0x282a4c9c1471375 0x111c6ac49bd8a82)) (q (w 0xfce17383f293a7 0x2d6a258c3f70961 0x33f414f49fb8a72 0xbee2a882fa853f) (w 0x1a32505c4ad14e5 0xb94196468d97fe 0x6261748188865b 0x1a9a174c5631279))) (q (q (w 0x152c36146a78ac6 0x22662b288988d87 0x22d2467c53b119d 0xf2c5ac48b58a76) (w 0x6e615b81b8927b 0x25e23fdc5330ff5 0xac452f4979975a 0x141c1038c6a94eb)) (q (w 0x173c30e85d5082a 0xac4070826504be 0xe6c62885f29517 0x185c22b85c7081e) (w 0x2b1e3228ae70b86 0x6224f0c53713c1 0x14cc00241898ace 0xf8c1f0800c8acf)))) (q (q (q (w 0x1cae395859e95cb 0x13d42a385a114cd 0x2c4e299891894cf 0x7b258bc33b05d9) (w 0x15a258ec2a116fe 0x172c30d45698a7e 0x2cfe29f882a9657 0x232a5a2c53910e5)) (q (w 0x116c2f54b598a72 0x2d6e3228cce8bd7 0x25da5b8cdc909cd 0xc420b404f809e) (w 0x18043bb89528063 0x61e0c384e68eef 0xbfe2b985ad05fd 0x16b627a85491461))) (q (q (w 0x2de62c283130a1d 0x7e60fc81f10b69 0x251c4ab858f1359 0x139c18e86fb01da) (w 0x1d6a5d6c4a7156a 0x2f162e686031362 0x224a5e7c3d30b5d 0x2ac2622c17f09c6)) (q (w 0x2f3a627c4f5034e 0x2f3e50e83770aee 0x212c1fb89bd0da9 0x13c44b49bd8846) (w 0x1ba46224c51901e 0x311613c86e98f3e 0x21e2634c2750dd1 0x31166228c6909c6))))) (q (q (q (q (w 0x5fa519c54d1465 0x9dc3da4c45988a 0x1ba63748c450f3a 0x311437484e30f35) (w 0x31162a285ae8dd3 0xe2c009801705d5 0x2b2a634c3150626 0x2b2e1ae835b05ee)) (q (w 0xb9617282e70841 0x1f9a173c6bb060d 0x3f4556430782da 0x2ab66ea88608d77) (w 0x136e1bc837d09b5 0x42c32786710185 0x193e1fc8d528187 0x5fa338cb910f69))) (q (q (w 0xf0c02b4c9989c6 0x4a1a0c3410a5e 0x22121cbc3970772 0x15440e943c384ee) (w 0x32863da885d00fa 0x1e92662c3fd081d 0x16f44da4ccf869e 0x9e42b849b587de)) (q (w 0x33f60cf825c99a3 0x342e3c6806511a1 0x343e0ee81e105a1 0x1e5268bc45f18ed) (w 0x2112696c10301fa 0x338c3f24d359886 0x225c13a87b899c7 0x354e22d897a9a8b)))) (q (q (q (w 0x89c1cf8399012d 0x162c0e482df058e 0x33f412e892503da 0x332430f85cf0c0a) (w 0xa9c5ab85ed17fe 0x103a04bc02b1092 0x365443742c78b9a 0x133616484cc873f)) (q (w 0x21263d789e10f49 0x15fe0c5818f0afd 0x352a6accc951a0d 0x4bc20a4d4b8b1e) (w 0x29da662c3fd198a 0x16942664a77854e 0x16963108d78899b 0x262464683f71821))) (q (q (w 0x9ec2d24c118dee 0x16944c5827910c6 0x2d662a28b588b4b 0x278c0d285cf04b9) (w 0xf842764d61854e 0x35ce04e80e49acf 0xa9c67e858b0c3d 0x55a6bcc77f0b9e)) (q (w 0x117c2f94145828a 0x35662e68d589af7 0x33a25adc5c316b5 0xb1a4a8c45712a2) (w 0x33a630f861b0a06 0x2d6a6c0c38b05dd 0x2d6e22b861b19d2 0x32ea674c70d15b1))))))) (q (q (q (q (q (q (w 0x27f26c3c58f093e 0xa0c16049fd854e 0x22d2141c9f115be 0x103a45ac8cf0b72) (w 0x186a467c30d08ba 0x36c20a42c7858e 0x1276347849c9b2f 0x1a3e2c9832712cd)) (q (w 0x1d144ab8947030d 0x10920c3c74f0e06 0x8541414d9d87f2 0x8564ab831113e2) (w 0x108421180430659 0x139c2408b5e8087 0x1d3c3818d848507 0x26f618f89bc865b))) (q (q (w 0x117403e855706e9 0x5dc3bd4d85861a 0x5fc1ef84e50056 0xac6be4da184ee) (w 0x1c0c6d084e69afb 0xac4344da18e9e 0x36866d085e69b53 0x36841ef81770ef9)) (q (w 0x179c3a7870309ce 0x3fe07f8d3c9b43 0x5fc27282771af9 0x1fa269ecda10952) (w 0x34f46d084a902ce 0x195407f8d9c9a7b 0xd5417e82f70942 0x28344a383231616)))) (q (q (q (w 0x3fe3a786cd0e8a 0x2b605b80ad0cb9 0x12842738353084d 0x9dc66840b78922) (w 0x188469e860d06a7 0x35f64ba864c99a3 0x1d3c381816b16d1 0x35f43ca85e7094e)) (q (w 0x334469e87b91642 0x35dc4014b2184f2 0x2c8469e879e96d3 0x2a7e2ab8a9e99a3) (w 0x34f62de841b0a29 0x2c84431827b19a1 0x6de0db88089aef 0x8526cec98b1aed))) (q (q (w 0x1d144a38957144e 0x164414186b50bce 0x225c54587c5186a 0x36746bb8cd11642) (w 0x2c8a10acb21111e 0x18f41538b7d16ae 0x28c235ac49f112e 0x12a435a4b7d8aae)) (q (w 0x2c846bb8215094e 0x36b40e942158216 0x154403d823b0b7a 0xbfc441832d0086) (w 0x139c575848107b2 0x1c344a389570e06 0x1d1c3a2874f030e 0x2a2c44587c50bce))))) (q (q (q (q (w 0x35dc0bf82a70d86 0x2c84446880f111e 0x2c846ce8897042a 0x10c2538c508087) (w 0x10e10a8b21111a 0x9dc44f41878a72 0xbfe37487ae842b 0xdc2196c2771b51)) (q (w 0x1f43f0830d162e 0xcb435acc4f08ba 0x5fc29884e5042a 0x220a10ac0430a8a) (w 0x121410a88a30d6a 0x14c40bf85450c56 0x61e0c382ff0086 0x1ba4021827b1689))) (q (q (w 0x22320c3c187023a 0x1514441421584f2 0x121601587ae865b 0x2df235ac2b31441) (w 0x203e0d282a71682 0xac3cc86c313f1 0x2d62242c539090a 0x1212407c569101e)) (q (w 0x13940bf804304f2 0x151440d86c2890b 0x1b0e40781a50b5a 0x5fc36184851145) (w 0x1eba021c1870086 0x121613c81878a72 0x21f44338a27060d 0x10c015839e8d87)))) (q (q (q (w 0xe7e0bf80430f56 0xe7a1ebc3d70b5d 0x2734424480f82f6 0xa9c18482c69093) (w 0x2e443ce88679af2 0x1ee42c8884908aa 0x203c3d686490b4a 0x21260bf839f0ad2)) (q (w 0x21244e6c2791111 0x15fc4054a218086 0x2c5e02189cc944f 0x9e444b8e011105) (w 0x16942f38745141a 0x219a590c70f023a 0x1b0a433c4550c92 0x1d144a3895704f6))) (q (q (w 0x28842d288670bce 0x212408e817f1642 0x38c39e45a58ad2 0x21260318bea8d87) (w 0x196e19189890cb5 0x146a510c0431b29 0x9c65068ad704e2 0x2c8613b817b0f3d)) (q (w 0x37446be4a219442 0x19246b04b458972 0xe7c407879d16fb 0x203e2d2817f1442) (w 0x2c5c13c8b7d10c5 0x5fc2d2880f04f6 0x1ebc02181b48b4b 0x169410a480f8b4a)))))) (q (q (q (q (q (w 0x27341cf4215901e 0x26f4213439f8086 0x8540bd86e88b4b 0x228420a480f873e) (w 0x187c10385cd0b16 0x19241538bbd1a76 0xa845b18b1c937b 0xe7c06d89bc8543)) (q (w 0xaf45a24a21901e 0x34ec4f7879f0bea 0x10c3068a21131a 0xe7a4c6c80f073e) (w 0x2bfa4dec80f137a 0x1df40328a2187ba 0x14bc18e82791106 0x249458e82df0452))) (q (q (w 0x1b7c3028589021a 0x187c5958b5702fa 0x289c1538d3b1af2 0xe7c10a80430c92) (w 0x2a40bf880f049e 0xe7c433898d137a 0x229c021c17f101e 0x10c4338c70842b)) (q (w 0x10e1cf880f042a 0xe7c0bf8b7d101d 0x283432d40438086 0x17403186fb128e) (w 0x8561918a4109ce 0xe7e2ff82b70c4d 0x162626484490869 0xbe448989f51771)))) (q (q (q (w 0xfec2208434901f 0x26f617c8bdc931b 0x1f944f081951131 0x1bac377870d0e3a) (w 0xdfc2dc85f9084a 0x30ac19185750c22 0x6b22fcc7570e16 0x14920d6c2bb0366)) (q (w 0x502293c5271512 0x57c052828702a6 0xe0c1f340a58c36 0x2b0c42c415386fa) (w 0x54e1fe860302a6 0x116442c415f91c6 0x27d60f481409133 0x186c14380910265))) (q (q (w 0x284c052843706c2 0x246276816d0c06 0xe8a052c4e51406 0x2944f183619852) (w 0xf9a052c03f0c06 0xe0c0528a1382fa 0x284a052c4ed06fa 0x284e276837d0706)) (q (w 0x224c4f1827510f1 0x180c50988990f6a 0x23c2544c0a509da 0x13b430188990122) (w 0xf9c54480a5007e 0xdf41c18a8902f2 0x11640af409189da 0x296301885907ca))))) (q (q (q (q (w 0x5ec3d3827b10d5 0xf940a980a513c6 0x180c2768a130122 0x63c0c885d68123) (w 0x54e00a89f4814b 0x57e435803f10d9 0x5e63c180651185 0xf96021803f0db5)) (q (w 0x359a1f3c3310869 0x1c345dc4459898e 0x226617c8bb890b3 0xf9e263844907cd) (w 0x208c4fac03f103d 0x2fa401f840c9427 0x10d42e8852e881b 0x4c1a44a898bc6))) (q (q (w 0x130c0484b17876a 0x16262f085889657 0x1cf25a2c4cb0229 0x2df63848b6384f2) (w 0x2d1421d4b9182f6 0x2e443ad85dd086a 0x2cac48e817b0702 0x5fa5a2c6490892)) (q (w 0xdcc18d8bdd8aae 0x4a5f5c72506da 0x11245958b4508b2 0x5b408a4b458c92) (w 0x313e008838b087a 0x259400984c717d5 0x24745a283fb05de 0x1124595817b189e)))) (q (q (q (w 0x72c0bf4b458c92 0xa9c16b81af17d7 0xdb4450830b0552 0x19241f1804700a2) (w 0x2dd2154c3390892 0x313e30b8b758b86 0xdb4628c06f02fd 0x11243248c4f0736)) (q (w 0xaa6154833907c6 0x62c5de82750e81 0xaa41bd873d0e12 0x2d14691817501ce) (w 0x34154c17b0c92 0x1c08a4b45802e 0x165c3144bbd8552 0x14ec6a34c4f8956))) (q (q (w 0x168419e8cc698e3 0x33461e08094998f 0x6062f084c90301 0x4fe302829d027d) (w 0xa760d58b471561 0x30e25a3c47f06ed 0x175421a4c3981c2 0xbbc21a4d478b92)) (q (w 0x2f6c00c4d6785da 0x35de24584930db6 0x35e6443803f1109 0x29026bec5470a19) (w 0xc8c55d4d9d87b6 0x28a61178a289577 0x17e629b84f10bf1 0x251c56b8b77084d)))))))) (q (q (q (q (q (q (q (w 0x29460168a5096ef 0x368601f804311b1 0x156a6d4c8e10d19 0x72c0e7892516ca) (w 0x21b4021815e9b5b 0x36d601f88229b63 0x284e56389211425 0x2ba26dbc5550da5)) (q (w 0x21060f1818d1082 0xb3e2ec8639059d 0x44001854f0d01 0x1b4a340c191031a) (w 0x36ee008800b002a 0x1b4a6e0c3fb0149 0x18046e04dc38a96 0x12f64c184bc9b83))) (q (q (w 0x302a4c1c55102fd 0x37026e2c18b031e 0x10041c54dc18bc2 0x37461d489d49b93) (w 0x374e3f181670f31 0x18aa6ebc2771171 0x62315c34d0ab2 0xfc41f816f0932)) (q (w 0x1e64008800b002a 0x5ec24588269bcb 0x17743cc8c77107e 0x2c6f2870508a6) (w 0x37963cc8011002a 0x1efc38280c517f1 0x209c41f84930ade 0x285c421864b0c8e)))) (q (q (q (w 0x18ac36c879908be 0x4400586db1b76 0x373c21340c5802a 0x40c25c83230dae) (w 0x30dc6bd88230aaa 0x36ec31586d9018a 0x1b6c22f8a171086 0x4400580151bca)) (q (w 0x2c6eb8dd30f32 0x1b4a062c011002a 0x4400580150c56 0x5406287088c57) (w 0x20fa062c0110016 0x126441f4dcf8916 0x289c6058c0f103e 0x314405818f0f32))) (q (q (w 0x25d44d440c58316 0x6440c58ab6831f 0x2ade6db883a92eb 0x25d628589750b19) (w 0x14bc19e8dc914c5 0x634008800b002a 0xc7c2134a638322 0x176c26c852e9817)) (q (w 0x15041ec8191031a 0x13642f388b889b3 0x1d1c36a882f0aee 0xc74191831f0e5e) (w 0x109c425870d07ee 0x2c00a85a50846 0x150441a88150022 0x5fc001883a9097))))) (q (q (q (q (w 0x44005801507ca 0x372620c8191031a 0x20ec386872f09b1 0x20fc2ba882d09f6) (w 0xc8c17e882f1b92 0x109c42585bd063a 0xd342a086c90846 0x2ba4533834689b3)) (q (w 0xd1e0c680111082 0x541a38abb0e51 0x10641a680110016 0x25d21a3c4d91056) (w 0x1b260c8818b03be 0x1d2c417882d9b86 0x2c1a388b90c1a 0x13644158011002a))) (q (q (w 0x13641f2883e89b3 0x2c00a83471172 0x326441d43478022 0x44005801507ca) (w 0x10643408dba89b3 0x3f4062882f0f32 0x2f8a340cd6f068e 0x24c36d8dbb0056)) (q (w 0x4400a800b0a8a 0x3f43cc86811172 0x440058015068e 0x143a1a3cd6f09ca) (w 0x143e2c2831d146e 0x84c0ed869b0469 0x15d414785b50b5e 0xa3e6db86c883b7)))) (q (q (q (w 0x289c6078493107d 0x5414746819016 0x201a34dc0110016 0x1a6c32388419886) (w 0x2c1a387050bba 0x31d441d8011002a 0x14e02986808d37 0x1a060e0837d1a0d)) (q (w 0x1b6c1fd80a5142e 0x114c63b883f0916 0x177434d80530f32 0xd1c3828c751076) (w 0x7a4008800b002a 0x1a040524053869a 0x129c38283fb0bba 0x4400580151086))) (q (q (w 0x14c1a68a1703d2 0x1a060b187be868f 0x12a434dc7e30926 0x14c1a384451046) (w 0x123c3374347907e 0x205407f859f0e4e 0xebc2398d6f106a 0x16d42d7821300a6)) (q (w 0xf642a0874d0e66 0x8d207fc6210aea 0x111c5b142358d3a 0x5407f859f8e0a) (w 0x35bc63980110016 0x210c253859e8d3b 0x4400580150d3a 0x1a6a2cfcd6f00a6)))))) (q (q (q (q (q (w 0x19a4405469b895a 0x27540ac8b31022a 0xd5417982f70982 0x25542f08435063a) (w 0x210c07f870507f6 0xebc109859f0d36 0x11cc2da85af1072 0x1c343ac86cd0e66)) (q (w 0x31cc3a3874f0e9a 0x15042ba83471172 0x4400580150dae 0x127c1ec8835102a) (w 0x2d8a07fc83f00a6 0x35bc008800b002a 0x3146e1882e868f 0x2c00a8347023a))) (q (q (w 0x2adc07f86c90022 0x1b24008800b002a 0x9e445c40ff81fe 0x20ec16582ce868f) (w 0x12a402184d90fc6 0xb3e0f18dc11046 0x289a15bc2b717bd 0xebe07f8d6f04ee)) (q (w 0x1c141d78cbd1075 0x3fc1678843094e 0x14c008800b002a 0x207c246868081ff) (w 0x3fc02984ad0fc6 0x3fc245881e859f 0x130613a873c875f 0x440058015186e)))) (q (q (q (w 0x2bec3a08db50c82 0x210c1d7883f09ba 0x546b781e3059e 0x3fc40f80110016) (w 0xcbc13c80c4859f 0xf424486d50d7a 0x11f454783a506ba 0x24c2f3874f0d9a)) (q (w 0x150417c82cf1172 0x4400580150dae 0x35bc1ec8835102a 0xb3e07f881f00a6) (w 0xe9632385dd1081 0x178c297850f14c5 0x8642c78591105e 0x1d3c3a686cd0e66))) (q (q (w 0xe9445c85450bce 0x1c144bb88430956 0x1efc41f82ab007e 0x11cc244848d0916) (w 0x62c008800b002a 0xf6440a8191031a 0x13e407f881f00a6 0xbec3694053859e)) (q (w 0x1c2207fc0c5105e 0x2f94195421984f2 0x145c6178514859f 0x1e640ef80fe85f7) (w 0x54008800b03d2 0x77e13c8d6e81ff 0x5400588b901fe 0x3fe029881b0022))))) (q (q (q (q (w 0x1c120f4c5530d91 0x28c440f803f13a2 0x7a42ba86d6874b 0x440058015107e) (w 0xebe07f80531036 0x17cc411845b13e9 0x1366323855919c2 0x4400580150749)) (q (w 0xe962a981910316 0x116c29180b5105d 0x463386db045e 0x4400580150ab2) (w 0x3fc029881b106a 0x9d4384450f894e 0x207c6dd80050b3f 0x54227845b1046))) (q (q (w 0x1a0641a80110016 0x207c6dd84d91b9d 0x1a6e029881b01fe 0x20fc1d7850f1045) (w 0x156426c897b0c16 0x1a0434d8a171086 0x14c40d80ff0c56 0x4400580150da6)) (q (w 0x7a432383a4875f 0x2c141b18b1883d3 0x176c290852b140e 0x1b5c299882f100e) (w 0x3fc1d7853103d2 0x2c00a80531036 0x78c0c8818d0022 0x540ec86d280a7)))) (q (q (q (w 0x14c41380110016 0x253c0fb8b2481ff 0x1dac61587e50c22 0x2b04257870d0eb2) (w 0x3f465d87190e3a 0x16442fb80c509e2 0x1ca438483231c02 0x17642ed88231086)) (q (w 0x2c00a8ae715fa 0x150441a88150022 0x209c509883f0aea 0x203c39441e380a6) (w 0xfc400280030176 0x20d40c8818d0832 0x54008800b0db2 0xc4eb87048007))) (q (q (w 0x284c41f85750a82 0x209c32581e3103e 0x2c07f86d900a6 0x20ba001c0150022) (w 0x1e640628c570a9e 0x14c41388070006 0x4400580150dae 0x14c50988268007)) (q (w 0x440058003051e 0x1b2459f4003802a 0x126440f40538a62 0x2c00a80110032) (w 0x20aa07fc57f107e 0x1d1c3ac813b105a 0x14c146883f0bce 0x2c00188b90afe))))))) (q (q (q (q (w 0x2942fa8011002a 0x29607f83fb0bc6 0x29439481df0189 0x5400580031172) (w 0x37145be40a58022 0x5400580031172 0x14c04986db0022 0x2c00188b90afe)) (q (w 0x2ffa029c011002a 0x2c0298705014a 0x14e6068011002a 0x22e40298d5f0e81) (w 0x4400a800b0006 0x2e6ab87408007 0x14e2ee844b0869 0x29621a86a306d9))) (q (q (w 0x13ea07fcdb710ed 0x153c292418d869e 0x18a44f8858f0e52 0x64600182ed05e2) (w 0x41c22684ad17dd 0xbb41c3843f1ace 0x1064177837b0702 0x78e64689d483bf)) (q (w 0xaf40f4c1670fd9 0xd1c38441f78e12 0x149411285aa851f 0x2bb4147434f8a56) (w 0x369a1b1c1f70e7a 0x2bf436d848d02c6 0xaf43f682790eb6 0x2fbc0fb873d0e12)))) (q (q (w 0xe1c1bd838106c6 0x14e42f343a58006 0x13666bb86dc875f 0xd8c5f782eb0c8e) (w 0xc1c3837b0702 0x1cf43848347074a 0x1af417d434783ee 0x1554323887686c7)) (q (w 0x167c3a043a59886 0x7de0fb873d068e 0x1b4a1a3c44f0761 0x64637d89570322) (w 0x132c21d8c370229 0xbb4029864b0896 0xec62ee800305de 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9482387620504831451221),(1,163),(2,6235476935654773530676),(4,954862087519273109),(5,810728206269186169),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,623991905946996022877976330372),(16,139104932921560),(19,130868728892618215167950853),(20,7969952820925856006277),(21,1008923426667438233),(23,108313439240333),(24,972894630655074437),(25,70126147164364328548991125),(27,631419243840446821342454792354),(31,16979255381),(32,886453928013460644046087569431),(33,139102516093015),(39,140204712976546),(41,9187491980683735875782),(66,105014636109975),(67,4422080338314117699579800034803847),(68,389300641935232441916208542080267184160785),(69,544994933439070225),(70,15089787958355189424134),(71,59847953106111429574983815),(72,9445872500154973249752),(73,66527433515093),(75,633901773859710818625646928041),(76,136905708339425),(77,1072080858845255452864521863187),(82,58491021822153881201318210098632392801),(86,15089733919008555704326),(87,1855542427017584676),(88,977398225181523992),(90,136904701575337),(91,539065762171427619481254119213453312966665),(92,13577299093589848334373),(94,4706083592785844875715963922743428),(95,9445854485198653915232),(96,1134991227059183701),(97,25388475337673277540712452),(98,10939588632),(104,139654017433777),(116,562167574183426718256319061290772257718327),(118,1071984270166769830),(120,14647012062339038109700),(121,1117018059967373385),(124,8191327264457543114887),(125,1148557008569884834),(127,5111783783479127086312529979293828),(131,689133764974657566),(133,67),(134,1040433780048076967),(139,117658348617879),(140,954848893111279751),(141,117658348609669),(143,126458937524254),(144,257517825444211009154460098580),(149,1657381842846081063),(150,1720444882952806479),(157,1711436586065633340),(158,968373436358566035),(159,9334908288042517389459),(162,65893393982524857099894924),(168,138003206545556),(169,89620802142363),(175,1139528367697461300),(176,6494042136800291659911),(178,74659729681894429093699748),(180,138554371514557),(188,7822320286348798533641),(191,168),(192,1148557008301646014),(193,1026930679424852100),(194,1616862093402497118),(195,1035911485299957784),(196,30226798351064124178899015),(198,881445952805698035491350847559),(199,4686036011203483730014),(200,7160307158582928738154423260004414),(205,1315079681447600132),(206,633902378470293669817414828194),(214,314473646274736963223181254703),(215,1026919682631049348),(218,126454105686112),(219,7261830583424462606339795862274054),(220,4685968444562810036279),(224,1144052860663316666),(225,126455515504774),(226,1013428127954256068),(234,9445881522749001294014),(235,9335178526561893056684),(236,136904298799273),(237,61147023369781310738791341214644142096),(239,40878264097681357796395379858462466143),(241,487301963791058882442325576713708761366572),(243,13134550210374361849933),(244,689131016330182686),(245,123709488275652),(246,102266259734690),(250,1116976828281266261),(251,7932757550916841758783),(252,1657381842846064677),(253,13134550210374361653293),(254,130870204740245898366582796),(255,86441664369588557469425686),(260,623991905946996016830192525476),(261,118761551454356),(266,141574580437472461531079393268395602788377),(268,657599221734514713),(271,126455716831366),(272,77380439965325850861543593),(273,1144031963700273247),(282,1841999188716781584),(288,8560320698774204096645),(289,1153060609539768508),(291,74357498236005667501695111),(297,1121515610669908022),(298,17181909223),(310,38387195256958904036679703),(312,1022571721747150195295640870967),(321,123323420585954960468361245),(322,9445872513896787853474),(325,70126147164367078200475797),(327,1116972980930379801),(332,32038784983802034472189980),(334,8560320691626036068485),(335,815247201408360596),(336,9445872475962495770786),(340,9335065929424181543044),(342,74357498236005667501834374),(343,86321863573528),(346,144295676237479092629783422816950273032236),(347,1720444884026351671),(354,140200551743650),(355,9445872495206566756540),(358,1148522919883980959),(359,2150158273188931589491075288940550),(368,80273342496835),(370,188022797295683),(371,14315123807345938309124),(372,37782953658532082238308398),(373,887298196832829572),(374,896305396087570564),(375,950348591616016516),(376,124804368744580),(378,9150346227178059522133),(381,7261909808262209505806627541467208),(383,1139509671972618264),(385,83564897206296),(386,11953868503918762827780),(387,123707138146334),(392,15237582619218283315238),(395,140754200477925),(396,1026932878649892996),(397,1026937276964839556),(405,12027664488512367419398),(406,109959283810358),(407,12027736550504854511622),(409,8781695141206782714022),(416,609136323133350497794323972231),(418,9408884439712303276198),(419,1121531561575522473),(420,1035941177416278150),(421,109959283540021),(423,76775866388575340004491462),(425,684616420915355703),(431,64383048432322900221247622),(432,12080840825),(433,8053003010967138916678163885572168),(436,5111783783479127144862077337116841),(443,15053020595190753755202),(445,923326993851793540),(447,1711436585125773371),(448,932334193106534532),(450,10536878110),(451,986377388634980484),(452,69277554491444),(453,119860593524899),(457,13577299091389214728261),(459,1076480171736342663),(462,1121518367436087446),(463,1720444882952609847),(465,98966248038452),(466,75264709100543504398450857),(467,108211847831768195333365839),(470,1860056470931497033),(471,25233924199),(472,9187491976830814044292),(473,1062183989246545999232332513305),(481,116556353404981),(488,139648245415964),(491,13577299093589848596497),(498,9334710100518767632471),(499,9076811512392852299977),(501,123159329702032),(502,118761551470739),(505,32039670540121858879045636),(506,12101532540045925842952),(518,9335034403677772824780),(539,999917878962077846),(542,1013428127551529110),(556,9445746394417134690505),(561,7933005268139210096788),(564,125908511531209),(566,6442893342),(570,1724939137671037008),(571,1026906485336866901),(578,1035911485299957815),(590,307041169597786374370585231388),(592,119687567288493311217205314),(600,1540281106178498585),(606,2150173131189928875084353894891550),(607,1044937379474096264),(608,5608467797629437665333),(614,1153061707440578735),(615,9445881514501254660255),(620,623986766794574853567339855969),(621,1008928926440464542),(622,140204713124028),(624,900805693891321928),(625,139104932913321),(629,1139548159779528892),(633,1013428127148531847),(635,15436906723),(648,8707908163812835532964),(654,118211795656857),(655,4686022490508124471376),(656,9187550532977523703905),(657,38388006945228844958466096),(659,74357719601440902301991080),(660,9150490364358582894712),(662,9076770979995400183955),(666,1035953266741813302),(688,1148555360644874399),(691,51081027052388001851809844),(692,126459139006569),(693,118761685950597),(694,1607854894349082718),(695,572013784035156041),(696,684616420914790424),(705,84121028919381),(708,9408852905719624179910),(709,130307430383788),(710,138554371571884),(714,66527366406229),(719,657599221733957657),(722,59157582658987022389330030969271533572),(723,139654017630414),(724,131407076245678),(725,139654017433774),(726,1040457422299799716),(735,1026943868463816800),(736,193528073035870),(757,9445854497302006898889),(764,68457777339169800593144930912900128790),(765,1657384043480211527),(773,136904768676053),(780,267426484283635819374929559620),(793,1153061708313116862),(794,9298185943824139460677),(806,14094852773211485429791),(807,1540282755446136851),(808,138546787033113),(809,1769950938648330244),(810,1787965337157812228),(811,140750106255527),(812,124521868339641412000743429),(813,3992298914096982662208538467103235809281622020),(814,1842008532686258180),(815,999917878961823879),(816,1022563257273840241868556894227),(817,235851754487888),(818,69823436013043914066395305),(819,3547445),(820,968391031027835033),(821,70126220906306276918108296),(822,14352044320389790793794),(823,14499618272979467206722),(824,136349642825752),(828,3514649),(829,3547417),(830,3547421),(831,3547423),(833,38387896264764402701156432),(834,3350821),(836,126454105686044),(838,846776247426293908),(839,13208337187768913027151),(840,14942340130748496445506),(841,1783483730447679532),(842,1819512527466643500),(843,1842030525603495980),(844,1878068121400131634),(847,1896082519909613618),(850,12101532540045925859396),(851,32946955232168386186657838),(852,4686035997458044723255),(853,3449189),(854,3252537),(855,118211795820692),(856,981897982156275784),(858,13024261573393068515350),(859,1720444882952609823),(860,3252549),(861,86867257270295),(862,3252551),(863,3318085),(865,64381978300462753186365464),(869,3481929),(870,3514697),(872,80273342496875),(873,92368775725188),(874,14610298737421724516418),(875,1026900988382969956),(876,900800198816596040),(877,954843394345042004),(878,1134987379439861884),(879,52782396809239),(880,115465993148859566548385839),(881,463924093772226582),(882,3514709),(883,1157562008867946598),(884,139103724535960),(886,3449175),(888,2109620688359891957056469400207368),(890,1071983720276877513),(891,12618036865013211799574),(892,1143994578694602878),(897,3514721),(900,80273342496822),(902,3416421),(903,125352446558233),(904,3481957),(907,4686036001307274739750),(909,3449191),(910,3481959),(912,815235655193903188),(913,1116978477548707925),(914,999917878961578119),(916,1035908187637710950),(917,311994441502579288907440308268),(920,103366241173637),(921,3481969),(922,136904701681880),(925,1013419875710443592),(926,684627416702812184),(927,1008886589873487968),(928,810728206269186100),(929,657604719426961424),(932,27918278760),(933,4464575988282216226838),(937,76171514145718916993065096),(938,108202919607636519910301769),(940,3416445),(941,1117012568181407864),(945,3137893),(946,1148541615004549255),(954,140204444410069),(955,140754603188397),(956,12101532526851584630801),(959,1153060609606844620),(965,1720444882952626235),(971,140204713124056),(976,9076798003793396162710),(977,9445872501803837989012),(985,8264830465040542507060),(990,138003005079700),(992,38387195193903562189226006),(995,1153058409174204585),(996,38388006913694298496294941),(1004,571997214891512034342143697031),(1008,1031441426146336915),(1010,1603340847884836900),(1013,8449581680390569533588),(1014,711649014467035166),(1021,4058770141607484588068),(1022,13208337187768711438383),(1026,13208413748962578186278),(1028,13208413752811003355174),(1030,1148555360644874430),(1032,9224493560170953719986),(1033,574473093641759578005508784260),(1035,1031423831812767891),(1036,136904701452441),(1038,1612358492500041798),(1040,8449622213886123122823),(1042,1148557005348479124),(1044,38387453524886736060530736),(1048,1148554809748136137),(1049,8560320698774741164228),(1051,8486403092793753395252),(1052,114861087508177387602190381),(1054,5213205741062439599101694346436777),(1060,99135754586070623149301765),(1066,12617964804669589348377),(1067,4685954937063738163236),(1068,15385071003415039746116),(1069,105014904504479),(1075,76472970819349934492786857),(1083,9298203974172413624516),(1087,206716307021897),(1088,9371972920119111884869),(1096,74357129229057799958372487),(1100,107598382910852910686052425),(1101,15385147564608570490916),(1103,1026919679208005684),(1104,1153060606586691772),(1105,125352446599222),(1107,125357748330601),(1108,1153058410315030681),(1109,1026930674324283446),(1110,25233924197),(1111,1135032458745421929),(1112,38387896242240905932324934),(1113,1026937271394050132),(1114,572013783833829449),(1116,1116972980930379896),(1118,633901773896644841368937210066),(1120,1040455223679312073),(1127,1031441426750709913),(1136,103915996954786),(1143,139100905914530),(1150,9445872479810987868322),(1156,118761551200325),(1161,12544240880419607224340),(1166,65894390187793823386845316),(1168,139104932864215),(1170,102266461036706),(1174,12618036868861838114889),(1175,12618036870511105556559),(1176,126451958226998),(1177,846776247090651269),(1178,1720444885033271358),(1179,14093884498192558907423),(1180,1540282755446382614),(1181,1720444882952806462),(1182,4685941416917530648584),(1183,1607845547359404112),(1184,12618009843414641926169),(1185,99517748977817),(1186,9408812373322977894601),(1187,3383639),(1188,2810185),(1189,14093884498192760234015),(1190,8560329680133324923046),(1191,1720444885033345086),(1192,77380587629359780612186260),(1193,140754603188460),(1194,9408839395470833500310),(1195,3383679),(1196,3137917),(1197,123709488275589),(1198,1116978477884440673),(1199,140204713124076),(1200,141303955292256),(1201,138546787385374),(1202,1013429776953188487),(1203,13208364209916567396422),(1204,8006697641899207491636),(1205,1121515614495211592),(1206,977365239832674376),(1207,977347095474798616),(1208,977365239832772680),(1209,977347096280104984),(1211,17114833084),(1212,59152755433121046056936128967443071012),(1213,1153058408301666473),(1214,1544781406935744532),(1215,136347495694366),(1216,141303955308668),(1217,15638257865),(1218,554643383698486620178784886839),(1219,10268442654),(1220,12618036865012607426579),(1221,17114833077),(1222,9076811516241478590662),(1223,1153058409375604889),(1224,3137889),(1225,10537345054),(1226,126035018141776923609833493),(1227,38387859348752758043295792),(1228,977365238222078024),(1229,64987179143083960426365063),(1230,141295700902008),(1231,1008889887804006424),(1232,1153040259916300342),(1233,13134550210373355077668),(1234,3416405),(1235,8707894651363880632489),(1236,1720444885033402462),(1237,1121513419297726612),(1238,115465033918161135642271766),(1239,7933005284632488460420),(1240,972894631594926281),(1241,1153061709319864508),(1242,107602256925267323051991076),(1243,1265581322467524670),(1244,140204712927420),(1245,10267901980),(1246,13134563722822712729673),(1247,689132662241525788),(1248,135802303979668),(1249,124826092322162295106363431),(1250,972894631259349140),(1251,136905774579798),(1252,138553766912067),(1253,7379386762146062336052),(1254,123153423269913),(1255,3023207),(1257,968391028141875336),(1258,262470492037476332793191841836),(1259,140754200305879),(1260,9445854480807183958088),(1261,9445705853218019000392),(1262,103366240968851),(1263,117110606307475),(1264,13208364209366677250121),(1265,140754468946101),(1266,116558500888604),(1267,1135024764311314518),(1268,1026940575633997924),(1269,11437733460926244732950),(1270,9371914347487110922366),(1271,6442696728),(1272,1720444883556876350),(1273,8560262140434176327816),(1275,41377211416042006888446679762555158665),(1276,1026904286045216792),(1277,13577375661930608123952),(1278,139100904914972),(1279,98966314942516),(1280,116558500986964),(1281,117658012614742),(1282,1008892086827352149),(1284,3449209),(1285,1585336894332592145),(1286,3383655),(1287,7859209291242790887558),(1288,1720444883154198590),(1290,64987179071021967939264551),(1291,17114800344),(1292,1040442026653720711),(1293,1044934630963486856),(1294,1720444884026613847),(1295,15237582613719651172374),(1296,257513593650223836567447937032),(1297,4685909891720206073878),(1298,3121509),(1299,16979877940),(1300,1873594759013793872),(1301,38388007008281438160666684),(1302,123151745196057),(1303,14315051745353585434628),(1305,1121531562649362633),(1306,1153058407294771353),(1308,38387453493357690512400415),(1309,15089828501747556081668),(1310,3449161),(1311,31435650401713008532815880),(1312,31435650401713008532832264),(1313,9445881522749001547998),(1314,5829855722268025618455),(1315,1855543526864781392),(1316,702645113142911000),(1317,684615869346856984),(1318,10268442652),(1319,136904567349449),(1320,76171071437359853291774085),(1321,4685936921015491215398),(1322,4685968444013859700798),(1323,1589840495638200382),(1324,1135023664531251224),(1325,13134568226422340083780),(1326,3514711),(1327,103366241001619),(1328,1121531562716471449),(1330,140754200363239),(1332,117653515968537),(1333,125352715067446),(1334,4058770142156972343376),(1335,116553870123033),(1336,1148555905367113890),(1337,193520556818449),(1338,139100368904339),(1339,1139546510780178601),(1340,1026930671908069430),(1341,3547447),(1342,8449514108801221148808),(1343,1148557009912316094),(1344,940942028867007175288410374204),(1345,70125667436420724566597785),(1346,139646433435673),(1347,109955994861584),(1348,71939609662750368669941926),(1349,139102516584605),(1350,13023869734385554604100),(1351,12101519022650443767878),(1352,2924873),(1353,99517749108884),(1354,139104933036264),(1355,1481698022776799240),(1356,109960827248721),(1357,139104932921575),(1358,8560320698774472663204),(1359,9335083936124767641736),(1360,1720444882952634419),(1361,210474592351347642111784828945),(1362,1134992876326625365),(1363,9445881522749001547966),(1364,9408979007606755762329),(1365,85768417222710),(1366,1153061159295574142),(1367,118761551708181),(1368,8560320698775009263749),(1369,954848891298914388),(1370,3579091736498750930966),(1372,1031443076219551945),(1373,3800466180030908145686),(1374,810695765172363287),(1375,1135017067729920072),(1377,1031448024021876937),(1378,1711436586065240109),(1379,139104932864213),(1380,29319919505397767626743839),(1381,29961965646353279914391515904291907012083186728964),(1382,972895731307806868),(1383,4686035992510107934751),(1384,1135043456009175137),(1385,1112516666678870180),(1386,103367843513964111937658905),(1387,124825649627337670324174870),(1388,1603372184301789285),(1389,846776246755074181),(1390,12101532526851584565256),(1391,1720444884832018526),(1392,2576128491667288936085707345477676),(1393,3137895),(1394,1013429776953188485),(1395,1153058410315129045),(1396,1121523316177813670),(1397,193520556818509),(1398,16711950551),(1399,1607853794636169276),(1400,1135030264822145096),(1401,74357239914028594649227462),(1402,9076811514592278274246),(1403,314470321470415540720478142508),(1404,881516070503235676836121051156),(1406,140754200223957),(1407,257515709381291290243394338824),(1408,20605184092936967036127233118293770244),(1409,103366240018453),(1410,139654017376430),(1411,267426484283635815526437519368),(1412,465523892125557326400555437718122614956036),(1413,108211478896886720403791879),(1414,1657421977034227792),(1415,4686036001307274641446),(1416,14093884498192089145375),(1417,1144040757645877349),(1418,13208440781555660283974),(1419,8486484173537817460935),(1420,140204444549336),(1421,140754468380820),(1422,9445872475962495828130),(1423,9076843046387410321479),(1424,123703178731544),(1425,9445881522749001416894),(1426,2576128490155799620174094440783916),(1427,2150187987074678705978834074001414),(1428,139104999973052),(1429,9445872500154771898583),(1430,4686036011203080994878),(1431,9076811516241478590614),(1432,1711436585125765173),(1433,103366240837765),(1434,1035944471051493460),(1435,1035945576267300947),(1436,9076843046387410083975),(1437,7969952822025031950489),(1438,1720444884831682607),(1440,124807187701924),(1441,314468205850217706520033017864),(1442,76472860107361394691244233),(1443,123315045764145495258267714),(1444,13208332683068834390054),(1445,77380661420849018577494191),(1446,8302021240249378193558),(1447,9408852906269715513494),(1448,108202919607636519171989542),(1449,13208364209916567396390),(1450,70126220906302428157116551),(1451,140754468921532),(1452,126457259958377),(1453,77380587629359780612186300),(1454,1540285504695230486),(1455,15053020599039849799746),(1456,1153060605445234797),(1458,125906632220841),(1459,900803498022150168),(1460,139646432690204),(1461,7969952822021810364549),(1462,136349643374645),(1463,1130533264211607716),(1464,4058752123909970722864),(1465,139104060145843),(1466,1130522268155822230),(1467,68626588210679803741823939762308300822),(1468,9335083949870810767524),(1469,3624108048),(1470,684627416702812281),(1471,140754468438203),(1472,14093884489946423025695),(1473,972894631594729629),(1474,631425893744188017085154500728),(1475,972894631594729605),(1476,7379161553578062700611),(1477,7221384602531700378310817012285462),(1478,7261716721353962852079568195223653),(1479,1121523865060425782),(1480,1013390189500858489),(1481,1148557009710989502),(1482,1657454962383061072),(1483,13208620918393929523301),(1484,1121515609998917656),(1485,14130629332913430413334),(1486,9150274177280133292119),(1487,1031442526463664276),(1488,1711437685778587708),(1489,968391031363379357),(1490,138548733771806),(1491,1720444884831576111),(1492,1153058409308422313),(1493,8523395679932775022793),(1494,574473999819390235344433184790),(1495,97927603484675491683147780),(1496,3088741),(1497,138546787590197),(1498,309517049491862665987245850668),(1499,123155503644725),(1500,13134568226422474448964),(1501,9187383869000824160409),(1502,626465669888761004081863123090),(1503,210015244607582),(1504,138550545711225),(1505,138548733771872),(1506,626473529124141192270933729400),(1507,118211795779732),(1508,140754468946029),(1509,32038674285319895036256262),(1510,14020088513049668231213),(1511,4549872033103966259350101494120514441735381058),(1512,38387232159455901655908425),(1513,99135754568056224505602065),(1514,13577299091390355546160),(1515,136905774579814),(1516,76170185763930494244798588),(1517,968391031027835037),(1518,15638241481),(1519,1720444884026376251),(1520,14093884498193632993367),(1523,8560262138234951237713),(1524,981902380337037398),(1525,96768164659336),(1526,1040453574143418569),(1527,1008926177124515936),(1528,609133602681357536391301628050),(1529,2941239),(1530,122408425186410819356295234),(1531,119688342092277903713206338),(1532,136903627808916),(1533,59543433975688664711766024),(1534,4686036001307274756156),(1536,138000857333908),(1537,9076798001593969074199),(1538,138544975355958),(1539,959366236432547868),(1540,99516809453716),(1541,12617996332616364138518),(1544,32704912707004740904179855737169377780289610235908),(1545,968391031363379333),(1546,574473094970082794893887996036),(1547,574471886044236158666949132424),(1548,8560262142083443769477),(1549,7969952822025031950483),(1550,9224480049372071608498),(1551,77380661420849021262217422),(1552,69823657410009289765077124),(1553,7895918079571503816727),(1554,139654017458350),(1555,106397573658627413702680644),(1556,10201538613),(1558,1067478469435760772),(1560,1148538315999994054),(1561,28253823080),(1562,23690420328),(1563,140754200223897),(1564,1013428127954018461),(1565,1026943870812586069),(1566,31133566480230643780583444),(1567,1585320401457192977),(1568,109961431023644),(1569,1153058410315161769),(1570,13577348634285529759817),(1571,14093884498193162887207),(1572,140204444491992),(1573,85765463965721),(1574,206716307038281),(1575,1720444883154100286),(1576,13490004103),(1577,12101532526851450413073),(1578,136904768757976),(1579,136904768757913),(1580,56826191981916165036359704),(1581,140204444491929),(1582,99135754586077220420763656),(1583,1035941177416278153),(1584,109962438058089),(1585,1720444885033345118),(1586,1121526065091354820),(1588,1031444175731146949),(1589,130307430326444),(1590,13135149190774271000644),(1591,544992736026804304),(1592,12101528030949210136644),(1593,25233924169),(1594,66526963810377),(1595,139104933036248),(1596,702645113142812696),(1597,124826276897696021939372087),(1598,9076770979996407218326),(1599,1121515618656649288),(1600,534855084371945943980223701127),(1601,63778253305456582278062212),(1602,1121531562515169481),(1603,31133418946813199999639574),(1604,3800466176181677580310),(1605,4990042280206309504225034221305990),(1606,1612345298024783945),(1607,126450682732569),(1608,109955995050009),(1609,572023679639691295),(1610,118761551708293),(1611,38388006895662306190114838),(1613,139104932790453),(1614,13909417055807135875151),(1615,495227096741208993864413151257),(1616,74961924117189355776180248),(1617,1139548160047677613),(1618,9371954918370355814558),(1619,1657385142991847469),(1620,17114800360),(1621,257520848090832965900962045975),(1622,17114833053),(1623,7859258834688257720454),(1624,959382181498822790),(1625,1121527164602982497),(1626,4990042282019735149658621567631494),(1627,140754200355045),(1628,7748497031952146794153034841309236),(1629,272378244514564324466885181462),(1630,139104932782293),(1631,74357498236005668642668679),(1632,8560329705974398263431),(1633,117111478493317),(1634,120410819035289),(1635,9408884439714182652111),(1636,139105000169653),(1637,1697925786378240077),(1638,972894630990553221),(1639,7379382221162167181336),(1640,1004398385019617423),(1641,9408884439714182586569),(1642,1031427680908943508),(1643,12618144951404268347417),(1644,8781695141208057897161),(1645,1477237857550147654),(1646,8523368657784919343254),(1647,135804183290004),(1648,140754200223945),(1649,1391671665398423588),(1650,9076770979996205965462),(1651,9076870068535266394247),(1652,1878091761571389541),(1653,981897982155882520),(1654,140204444410009),(1655,14130701413602044952646),(1656,6442696732),(1657,309516445619338758067348619332),(1658,74357461301979076927676551),(1659,6678405983748827086872),(1660,140204444549345),(1661,9076798002144061571207),(1662,846776247694762153),(1663,8191327264457945768071),(1664,1148548761964495038),(1665,1121518367436087431),(1666,136904768684247),(1668,13208422760010325221414),(1669,9150485859658302169097),(1670,9076770979996205637767),(1671,139650795937950),(1672,33249445004552116728627268),(1673,77380587633862828805890180),(1674,77380661420850670529659086),(1675,1139547611432919193),(1676,31133566520765789206003734),(1677,1121531561441304745),(1678,702645111263764504),(1679,8560081976655523029127),(1680,968391031967555785),(1681,118211795853513),(1682,74357129229057803783684231),(1683,972894631594533017),(1684,140754468626620),(1685,1130525566757953671),(1686,711652309847171095),(1687,1148555360645005502),(1688,8449581680389965119635),(1689,1891581670672023614),(1690,9445854497301805301812),(1691,1612398076529270885),(1692,1040457421158785193),(1693,139104999973045),(1694,108202919607636519708975187),(1695,9445872495206566863053),(1696,8781695141207319584934),(1697,138554371571901),(1698,139648178307125),(1699,999917878962077875),(1700,140204444491977),(1701,886468440103921425847780302921),(1702,117110136447129),(1703,9187437930889862357145),(1704,13208337187768711503919),(1705,1153058408100339881),(1706,8486285993161497190537),(1707,657599221734514741),(1708,9261292464478787043528),(1709,7342691439533838475398),(1710,116010624778388),(1712,1153060608197173417),(1713,135802303979684),(1714,1035941177416278183),(1715,609133602681357510002217107588),(1716,1711437685778645052),(1717,139646433435701),(1718,139650057355385),(1720,1720480069539831911),(1721,6641530511650326749316),(1722,4686022490508124356639),(1723,532373460936253588940776251489),(1724,139102583947318),(1725,1153058409375506585),(1726,9187519006130528878756),(1727,10268442678),(1728,65894242622850078675615876),(1729,810731501515096085),(1730,8449568166842304110745),(1731,591802740230241978953385951254),(1732,13134550211474074664996),(1733,12617964804669790674951),(1734,1134990677303566391),(1735,138548666663033),(1736,13134644787616005259300),(1737,10536878134),(1738,123153423269941),(1739,959382182505652377),(1740,83571004325941),(1741,1932095923027591238),(1742,31435650401709160040374280),(1743,1143997876692525111),(1744,1139533859148005463),(1745,633902378359595182179548192902),(1746,5608467797629438206005),(1747,981897982155915292),(1748,815247201408401556),(1749,4543794603582152346310806611296392),(1750,5030607094576655003351121006968968),(1751,9445872513896116764834),(1752,1139528365549494324),(1753,1144000075715584085),(1756,107598382910851810973098057),(1758,76775866388575340004229286),(1759,9150287705672744869909),(1763,1121531562515169449),(1765,1157552658925797512),(1766,8264843990133075779605),(1768,2150170653798176453410861072367660),(1770,140754200354985),(1772,136349978918942),(1773,136349710483486),(1774,1117015861279785045),(1775,1117016411035598933),(1776,1116978477884440661),(1777,107603548566656448727916580),(1780,85770296270902),(1781,574473397570472579475550011524),(1783,123155772317781),(1784,9298280502373884149856),(1786,140204444541097),(1792,13208440770560342548553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b7413a8d770e81 0x10ec083873d18ee 0x106417782ed05d6 0xec45f787090bba) (w 0xc1c3837b0702 0x30fc0b58742820f 0x1b642ee81f70322 0x2fbc0ac8107089e)) (q (w 0xe1c1bd83810762 0x188426f81078006 0xc1c383810762 0x114c08381148323) (w 0xbb40c8843f1ace 0x41e00185dd05de 0x646153829b0381 0x64412f816301cd))) (q (q (w 0x177417782f10bae 0x6460018387088a 0x3324287c48b0db9 0xdec1c08bef0db6) (w 0x6442e78003070e 0x111439e82750e82 0x12b46b381df0fda 0xec45f78107093e)) (q (w 0xe1c1c085dd0e12 0x41e310800306f6 0x12645f781c50db5 0xa9436e80191aee) (w 0xe0417782eb054e 0x66001837b070e 0x14c429f887713d1 0x351c4a18b7c8323)))) (q (q (q (w 0x369c0c88b2d093e 0xbc420786db0932 0xe0417782ed05d6 0x7dc001837b070e) (w 0x71636e81071172 0xe041bd8d7717dd 0xc36e838705d6 0x12f40ac81148763)) (q (w 0x110436d8473092a 0x77c21f83b109ca 0x253c2cb87290bc6 0x127c3a289570c4a) (w 0x6440e28b2d0bce 0x1b4417886dd0bee 0xbbc17682eb05c2 0xdec1c383810832))) (q (q (w 0x41c45c81f70006 0x41c5c888b8838b 0x1b643538db88763 0x34e42a886db0dae) (w 0x1c3467586d30cd2 0x179c384874704f2 0x16642f185250a62 0x16dc2ff87290b1e)) (q (w 0xbc431389f10c52 0x313c17582ed05c2 0x41c45c81f71422 0xdec1c083b117de) (w 0x75a0fbc003070e 0x29dc2e185c919fa 0x9e467586d303be 0x22e40fb849f0e12))))) (q (q (q (q (w 0xe040e28019020e 0x66001838706f6 0x22e42f183af0e51 0x643b48a09020e) (w 0x14e41a78728838b 0xe0417682f10a62 0x18840e285e70006 0x1da450481071172)) (q (w 0x41c45c800b0032 0x1b4c55484d88033 0x178417782ed0876 0x13245f78d570e82) (w 0xe041bd80190df2 0x716001838705d6 0x2fbc0efc49f18e9 0xdec00c86f90992))) (q (q (w 0x7de00183870702 0x7dc358807d0149 0xbac0e2842d0da6 0x2fbc2f082ef05da) (w 0xe0400c86f90992 0x296001837b070e 0x1b4c35884511505 0x28242f385310a8a)) (q (w 0xbb417580a50dfe 0xc1c3837b0702 0x294676875a814b 0xc1bd83870702) (w 0x143a052c0190df2 0x9dc3a086d3104a 0x22e45f786db0e12 0x114c22684470252)))) (q (q (q (w 0xbb40528435087e 0xdec1c3838105de 0x6437c85e10006 0x1b746568da6814b) (w 0xe1c1c0848b091a 0x6437c800306f6 0x7163ba828e8253 0x1b6a0fbc97b02fd)) (q (w 0x29439e81c50252 0xa3a094c0190df2 0xbbc17684c900a6 0x14c0948bee80a7) (w 0xe1c1c080a50e7a 0x6437c800306f6 0x14e2a988768033 0x8c411984a513a9))) (q (q (w 0x123c2da84e708fe 0x369445c40a587be 0xe1c358845b08ba 0x103c001837b0702) (w 0x4a600182ef05d6 0xdac1b8807b07d1 0x22e40c882f4838b 0x2fa417586d105e2)) (q (w 0xe1c00c840d0db6 0xbd6001838106f6 0xbd4233859f0e79 0xe1c09486d30d62) (w 0xbd6001838106f6 0x14c41b8807d16f9 0x2fa417682eb0126 0xe041c386b10032)))))) (q (q (q (q (q (w 0x1b6c369800306f6 0x712094c2f50252 0x1d6c2ac81c583b2 0xbac36982f50252) (w 0xe041c386b105da 0x712094c00306f6 0x1ac42ac82ed05d6 0xc1bd8381070e)) (q (w 0x2994320834e838b 0x14cc39485db05eb 0x103400280530dae 0x15640e2845b0db6) (w 0xbb417586d105e2 0xe1c358801917d2 0x4a4001837b0702 0x124c603841480a7))) (q (q (w 0x1b6c22e8b7c838b 0x4a40c886d1000a 0x2fa41f282f105d6 0x1ac402988b90032) (w 0xc1bd8381070e 0xebc59d8b7c875f 0xf940c880050db6 0x1b4417880531172)) (q (w 0x645f482ef05d6 0xc1bd8381070e 0x285a029c1290e82 0x116c207412988ce) (w 0x14e02986d28323 0x1ca44f48d390da5 0xbac1c3853b0a82 0x14c001837b0702)))) (q (q (q (w 0x176c2a782f4875f 0xe0417682f105eb 0x283460843b18006 0x115c62443e5928e) (w 0x1b6c0e28bef07d3 0xe0400c8be9000a 0x93c368838706f6 0xc17582ef075e)) (q (w 0x155443b41c58dba 0x10b622b840e881b 0x11ce2b7844d97de 0x1ca40e284bd8df2) (w 0x1436d80530762 0xbbc1d7824f0da2 0xe0400c8be905d6 0x716001838706f6))) (q (q (w 0x180431c849f1a29 0x2fbc2b786f91576 0x1ca407e81c5158e 0x1b6c6a7873d0762) (w 0xebc12786d1000a 0x2fa402982eb05de 0xe1c1bd83810032 0x71636987090006)) (q (w 0xfc17582f101fd 0xdec1c0801917d2 0x2a0207fc003070e 0x1d64489850104ae) (w 0x95e17c89a50e1a 0x3f408181e919d5 0xdec00c8be90e12 0x7a600183870702))))) (q (q (q (q (w 0x1ca436980011ba9 0x15d412b86eb0dee 0x7a407f86d70a82 0x1b4401f83f10dba) (w 0xdec1c0801917d2 0x1d040298003070e 0x2940ed40ff838a 0x1bec2fc8b310526)) (q (w 0x1bbc4a387590e66 0x14c41ec86f70dd6 0x17b436b8bef0e52 0x19041d28ae71baa) (w 0xb8436882f10bb2 0xe0400c8be905d6 0x14c001838706f6 0x7143a080ff0db6))) (q (q (w 0x176c2a7834e814b 0x29437c84730e52 0xbbc17682eb05e2 0xdec1c0801917d2) (w 0x1b6c0298003070e 0x94430840a581fe 0x1c343ac86990fca 0x15d42fb8e010e32)) (q (w 0x3f438441db89e2 0x176432088a90e7a 0x2fa439481db0df2 0x14c1c383810032) (w 0x103436b81c50e82 0xdec07f86db0c1a 0xbd4178800305d6 0x15d41c082ed014a)))) (q (q (q (w 0xdec306840d0dae 0x296178800305d6 0x176c374854f14c1 0x18e4621877e83b7) (w 0x2fbc5e886f90c02 0x76c394853b158e 0x2fa40e280ff0db6 0xe1c1bd83810032)) (q (w 0x29436e80530006 0x7a42ec84bc83d3 0x29436e81db0e52 0x645f482ef05d6) (w 0xc1c3837b0702 0x3fc36d81c500a6 0xbbc175840e814b 0x7a600180ff0db6))) (q (q (w 0x128432a805d15fd 0x186417e82f707f2 0x15d42a08abb0b7a 0x852128c3d90646) (w 0x8562de841d01fa 0x85412880a90829 0x1b440f4845f0e7a 0x645f4854105c2)) (q (w 0x1b5c2168bef07b2 0x29436e82f1081a 0xbac17780ff0db6 0xc1c3837b0702) (w 0x298426041e980a6 0x1ca42ed854f0e12 0x1b6c0e2874103d2 0x85455d41e981fe))))))) (q (q (q (q (q (q (w 0x22a468a873d093e 0x1be42ec86010c72 0x29417083d90ade 0x7a40ed87290a76) (w 0x2fa40e280ff0db6 0xe1c1bd83810032 0xe1c22680530006 0xbbc1bd838105d6)) (q (w 0x1b4c07f86db0006 0x3fe2c88754814b 0x27520e2c0a5051d 0x121c14882970dc2) (w 0x71439e41e98936 0x7146cb800a838b 0x22e42a280930db6 0x645f48053014a))) (q (q (w 0xbac1c0837b05de 0x33ea005c003070e 0x130c67d4019898e 0x24631d809080a7) (w 0x104a052c83310ed 0x7a409d41c581b2 0x1d642ba85f7193a 0x1ccc3a289570e8e)) (q (w 0x36c12f41e98e9a 0xfc245892a842b 0x115c4a887a284a3 0x239c6a6886084af) (w 0x212432d428f90fa 0x251c50686cd10aa 0xc8c278870b0e26 0x13f42ba898085c3)))) (q (q (q (w 0xfbc1fd88f505c2 0x171c2f784f1117e 0xfb437c80390822 0x243c298855911aa) (w 0x17c2170c0b51232 0x2c4a170c2e119be 0x124c48142f1816a 0x126c4ea42f58c96)) (q (w 0xbd44c0437b890e 0x212466d83e485eb 0xe1e278832301fa 0xdee148829706f5) (w 0x1c2c38986cd070d 0x2d5c495857509fa 0x17bc46a88f5112e 0xbc417a8d5315fa))) (q (q (w 0x96c3ef86f90072 0x13c417080e1019e 0x22fc49180b51232 0x69448781a30326) (w 0x212432a80b685c3 0x19e43668703024a 0xc8c29b88bf1246 0xf9205bc98901fa)) (q (w 0x1c4c27f82f705fa 0x22fc4918947016e 0x23d407e853709e2 0xbc6249892a816f) (w 0x115c48185e9012e 0x34640b58222812f 0x8ec04b81d10362 0x49402c80650f22))))) (q (q (q (q (w 0x243c01c80b70ce6 0x23d407e845b11aa 0x25e22b8903088a 0x115c48182a705e1) (w 0x1be4067824b04be 0x13f204bc7b9012e 0x2504375870d0aea 0x1f7c545892b16d2)) (q (w 0x115c481887d012e 0xc8c487853709e2 0x23d43dc845b11aa 0xbdc1f24097888a) (w 0x2c2c5b484ff0166 0x1c344a38a0d1282 0x48c1ad86c70d8a 0x240c45f892307b2))) (q (q (w 0x243c29b84f108ae 0x3f422d88d50646 0x1ee404b844511ea 0x1f7a04bc89711ce) (w 0x267415280b78926 0x97c4a6868c8247 0x1f7c249898085e3 0x153c17882f581c2)) (q (w 0x6f459c81d11baa 0x97c34686f90ba6 0xbd4091854f13be 0x25c48c8bd71baa) (w 0x68c17084571206 0x21f44738193034a 0x25e494828f0f72 0x2182091c5db1465)))) (q (q (q (w 0xd40184097812e 0xd664488f48063 0x35412c82950fbd 0xfec01a428f8152) (w 0x156409388d50822 0x200c22f80b51232 0x1f8446a403581de 0x70c0ee81af1912)) (q (w 0x46c6e580510df2 0x35ec530860b138e 0x2d448c80ef006a 0xd6481880308be) (w 0x24a46bd84931339 0xa3c2ba8ce28237 0x81416882df133a 0x243c0d781dd03c2))) (q (q (w 0x36408d8555038e 0xd40b781330fbe 0x93c0c98897047e 0x240c22f80b51232) (w 0xd6494886102f6 0x88c1ed8103190d 0x1e4446a8897138e 0x1e403e8a610c16)) (q (w 0x246440180350392 0x5ec481845f016a 0xd60b3892910c2 0x1e625283c91569) (w 0x239c04b80351a89 0x25e3318712806b 0x46e1de83bf086d 0x2bca0e1c2470559)))))) (q (q (q (q (q (w 0x306a0e4c5e3067a 0x2a1401a420587fe 0x5ec0158d6c848f 0x91c3dc803511ce) (w 0x130c3d0403590c2 0xa3e27a8d7c848f 0x350a0e2c30f0389 0x312448042d1854e)) (q (w 0xcc400642e18f2e 0xc4c20b42f1923a 0xc3e2aa898e85eb 0x2112039c07302fd) (w 0x1d8c4a743878ab2 0xec6002886a874b 0x42608781090e81 0x285a1f2c07d1089))) (q (q (w 0x18e457e440d88be 0x1e5c43d441d90f6 0x14dc55e8cba885b 0x1ba4439883709e2) (w 0x25a422d845f0f3a 0x2a9c24f858f085a 0x18e42ec85e514fe 0x1074436840510f6)) (q (w 0x1ddc162441d90e2 0x10b643d86391016 0x176469a441d883a 0x107643d8639083a) (w 0x21bc435848d13f9 0x57c21684dd0302 0x22620c0c87b083a 0x25e29983d9012e)))) (q (q (q (w 0x21ec22785dd18ed 0x21ec202815f10d2 0x2fdc2fe8ade883b 0x10b636086bd0cde) (w 0x354a1b1c3630d25 0x107443588450c8e 0x21ca20ec87b10d2 0x60443e81db0ade)) (q (w 0x21ec20c815f083a 0x111463b41db908a 0x76c43685dd10f6 0x35d45b08096889b) (w 0x27f40b187e7095a 0x21c41ec848d0f86 0x113443586471886 0x10740c0887d10f6))) (q (q (w 0x25e0ed886d0bba 0x21ea0c0c4530169 0x25e04b887309c6 0x308408981111acd) (w 0x107600380e483b7 0x21ea04bc0971089 0x113604b886f1242 0x21ec2268ac702bd)) (q (w 0xc1a04bc09710de 0x76443488b50972 0x2bb44368873108a 0x27ec0f887e482bf) (w 0x7640bf41f18af2 0x115c1d8886c860f 0x259a1d8c8750896 0x1d7450686ab031a))))) (q (q (q (q (w 0x21ca0c6c4f10eae 0x21f2226c53b1baa 0x192c5d48c4902be 0x57c22683b082bf) (w 0x29420afc17f0c96 0x69c285850d0736 0x11ce245886a8763 0x12860af886f012e)) (q (w 0x325408344a590f2 0xe741fd8d030222 0x21b43f384a5088a 0x21bc24f84a7095a) (w 0x11ca083c87902be 0x25c2b7886d0c16 0x129624580968223 0xbf4031854106b9))) (q (q (w 0x28f465c8b0910e2 0x1bfc4a38957075a 0x17dc43a88650df6 0x25c23f848f07b2) (w 0x2984436879d09ce 0x176c252886b0c16 0x4461ec811110e6 0x21cc43885750d05)) (q (w 0x444298854f0aaa 0xf6404b85f7020e 0x41e43c815f10de 0x8bc0e580591481) (w 0x13f42da81b10326 0x1cdc389871f0a32 0x20dc43983b309e2 0x10344368dd50f3a)))) (q (q (q (w 0x15d4245886b0eea 0x21bc1a683d9089a 0x1904621887102be 0x1f0a088c0970bb2) (w 0x1f9c0b183b38926 0x25c3ba886d0952 0x57c43781110942 0x211443c810710fa)) (q (w 0x211468d8472820f 0xeca088c0970bba 0xece04b815f82de 0x15d4206c5331771) (w 0xbcc1868871089b 0x1bb421183ef0322 0x2b7c3b387690e1a 0x17dc435812310e6))) (q (q (w 0x21e40838869012e 0xc1c43780970916 0x2af443c810710d2 0xc1c43783b30f3a) (w 0xece43c810710d2 0x21bc1d9811110d9 0x21e40838869060e 0x17741c385f08223)) (q (w 0x346c0bf43b3889e 0x129c1d9886c88e7 0x21a4183886f0222 0x17b2088c879020e) (w 0x21a432085d9070e 0x21e4083811110fa 0x10e423c85d6820f 0x21a2088c09d0142)))))))) (q (q (q (q (q (q (q (w 0xe1e44f84690a8a 0x3941a181090875 0x19521d9c5e30e82 0x10d223cc06300ba) (w 0x5fa250c3fb088e 0xfec21a44a58a96 0x5fa25ec5dd088a 0xb6c30b44c19b0a)) (q (w 0x3ec0ea44d98c3a 0x17840ce40fb8bc2 0x1ec0bf419d8c7a 0x21bc0bd83a283ab) (w 0x3ee31e80fa89bb 0x14aa27fc4ad09cd 0xcdc27a8549044a 0x8962d385ab0bc6))) (q (q (w 0x320a022c0451795 0xde4652407580ea 0x188c1d583548a1f 0xcba1d5c4ab0792) (w 0xf61aa835d007a 0x21ea197c16f0f85 0x7421aecdb10926 0xeac1f945199026)) (q (w 0x41c20c835c8757 0x103c6348d1286bb 0x18041fd84d509a2 0x124c43d863d12aa) (w 0x3ac1fd843b0672 0x3c08785e10266 0xcbc0a3806b000e 0xd74436452593fe)))) (q (q (q (w 0x14964ff832f0a4a 0x218c295c2bd14a9 0xecc43983df0b22 0x1c0a380eb07f6) (w 0x21b40878133001e 0x59c3f384ad06ba 0x5dc3bd852510fa 0x3ae035832f13fe)) (q (w 0x21aa0a3cc35187d 0xd744368447091a 0x3ae19789ff01d6 0x3372197c3a3020d) (w 0x3645b5435d8686 0xece03981088747 0x10421f2c3e510d1 0x111c1fd87410192))) (q (q (w 0xf6c5fd840e8a4b 0x19c392877b093e 0xe1c02c844707f6 0xe8c292406787ca) (w 0x27fc22383fb00ce 0x1d040648bf880cf 0x17741d1843b0096 0x111c1fd806710f2)) (q (w 0x216439740678766 0x424223856a870f 0x36407587408213 0x111c4e98133108a) (w 0x41a033c10900ce 0x27417640eb8bca 0x41e25e8d03073a 0xb02084c50f0631))))) (q (q (q (q (w 0x189c4d4821b0f16 0x4ce34886b30bee 0x11ea160c00f0839 0x307a176c40f1ab6) (w 0x8a4521439d8c0e 0x8a63008631050a 0x111464a810717f1 0x300c1ac410787f6)) (q (w 0xd660588410850b 0xece38687591501 0x164429983870b61 0x15d452d8912870f) (w 0xf9638689a505f2 0x1f419b85511829 0x12f62018114883b 0x339421d836518bd))) (q (q (w 0x149614889d486cb 0x102182c01f0609 0x251c21384210b7a 0x2ac41754041941a) (w 0x6ac00544218a1a 0x37400544218842 0xfc3d440dd8196 0x318442e45538f4e)) (q (w 0x238c01f88f08aff 0x2c140f281c08b3f 0x32406c83808b4f 0x17a606786c28703) (w 0x6ac12f824b0015 0xc16245f984ca 0x24d410d89a88c57 0x133632184cc8cab)))) (q (q (q (w 0x24232dc647186d 0x36c2f44091898a 0x17a61278004898b 0x2d6a334c2a319f9) (w 0x62c15046798c8a 0xa76071829c8543 0x1162340c4551361 0xb0c09f44598892)) (q (w 0x14e2008052827f 0x317212bc64504ad 0x178c0ed42c38a86 0x3fe29d80fe83b7) (w 0x2d0a03cc31f00f1 0x14dc0c644018a76 0x7a629f81e8831b 0x2f3a172c2e50b49))) (q (q (w 0x2efc09945a58a82 0x1a364fc80928267 0x2d94151810d030d 0x1a4c0248c588d27) (w 0x69449281cd03a6 0x14c43cc868d16ca 0x862346c17f0126 0x99412e8b330142)) (q (w 0xa8c08689308143 0x7340e980490142 0x9e42988b65124a 0x24c001817f034a) (w 0x9e445180928143 0x2861b0868d0142 0x866441853d1119 0x21ea050c17b0141)))))) (q (q (q (q (q (w 0x234a05dc7b70176 0x3400543618a8a 0x34e40d28dea8d1b 0x150c619469389ea) (w 0xd1e2ee83468d37 0x236a295c4ad0a55 0x1a8e475869d807e 0x33ea358c2791105)) (q (w 0xd22359c5e10992 0x13b4695843507c6 0x1b0e2e685c306f2 0x1b261ef84a918dd) (w 0x1bda368ca9718a5 0x2252369c3f112fa 0x23cc62b87b701fa 0x1edc05d81208daf))) (q (q (w 0x217c48f85e90646 0x2ee469863502f6 0x22d451d84b50b49 0x1b34396876b1092) (w 0x164438f8a0d0e3a 0xb843db892b1c02 0x2ec472845702f6 0x243427288bb123e)) (q (w 0x155448b88d30646 0x1b5c29885590a9e 0x243205dc8f310be 0x1bbc187871d13c2) (w 0x247c29d86f70002 0x764469400187e2 0x245c2c880010243 0x119462d80b51256)))) (q (q (q (w 0x605d88f310be 0x12187c1d910bd 0x234c48f853b0ca2 0x1edc42f84e51be2) (w 0x23cc4728001061e 0x32ec25c89628003 0x17cc2aa890d09e2 0x1644479853b0646)) (q (w 0x2d448b82e11256 0x422b812112c2 0x605d885f09ca 0x1394000896113ad) (w 0x26943868af88003 0x4861fe8ac28177 0x732170c2bd1001 0xc3e0d28b65124a))) (q (q (w 0x16960e88a1b0219 0x18d600080a1124d 0x249c36bc2791129 0x20fc53e8bc08db3) (w 0x217c1b0807d115e 0x1b643db89270126 0xde4003801c86c3 0xab627a834f055a)) (q (w 0x1b6e31a80c11201 0x245c36ec56f11a5 0x194436d87b68ddf 0x13d41d886928db7) (w 0x150448b890d0e0b 0x1c7629888d30a76 0x29f448b85331219 0x1c9e41f807d1032))))) (q (q (q (q (w 0xebc6d480cb1549 0x14cc48b8a19037a 0x7440e9890d0346 0x1e3c03d823b14fa) (w 0x24e44a386fb14e6 0x1c7439387b701fa 0x32a44958895094e 0x18d44808405107e)) (q (w 0x142988361012e 0x1ee48f885f0db6 0x2f0c272802b10bd 0x25c06088e4812f) (w 0xcd41b940979786 0x16040fd8d688183 0x1952065c7590e1a 0x19b451741fb894e))) (q (q (w 0xd861798d90866b 0x1a544ea86bf175d 0x11fc5af438d871a 0x18d607b8c88875f) (w 0x16a62d48a710c6d 0x195607b84b916b9 0x109a1e4c3c909cd 0x127c63146bf81ee)) (q (w 0x99c20f86988db7 0x21bc0af832e84cf 0x21e420c8db110f6 0x5bc197415f81d6) (w 0x21ac437848d0f86 0x57c436832f00ce 0x27545928b3c80cf 0x3ac26e887882bf)))) (q (q (q (w 0x16c2033c06709ca 0xe72075c61103e6 0xe2c178432f8706 0xe7647080668707) (w 0x19a20fcb6500cd 0x277c5ec42a7854e 0x6f441f88e11b52 0x25c6c644dd837e)) (q (w 0x4a34cc8950086 0xcd200cc0530032 0xa2c13240238046 0x123447240539682) (w 0x1a76021869c8517 0x2c92144c28903d9 0x2b7a096c93b025a 0x324005471d962a))) (q (q (w 0x1ca6087835c8e4f 0x1d06479807b11c9 0x2a197c4d1065d 0x28aa06fc0df019a) (w 0x1f453e47438bee 0xcc426383c48eab 0x1f3c05087cc8ec7 0x1dee22a89c48eef)) (q (w 0x1a6647986990e81 0x2aca3ccc0970f6d 0x3684474479d8916 0x1a7634e88ea8f47) (w 0x16aa3dfcc910f49 0x151c54d45ab8c82 0x116c2278d788f87 0x32dc32588888fc7))))))) (q (q (q (q (q (q (w 0x34e41b486928fcf 0x22121b4c54709ea 0x201e44a87ed8916 0x2dea405c7e70f86) (w 0x1db43818a730926 0x190444b8be1094e 0x1f0c44a85db1886 0x13d43f385210b1e)) (q (w 0x202c22288870a8e 0x33aa39ac8470e6a 0x69c0bf47c389a6 0x1f9e0008900834f) (w 0x1fb2405c03f11d1 0x6f45d6480f888a 0x124c3e280e11b52 0x221422d888307b2))) (q (q (w 0x225c40788870916 0x22542a780031bea 0x7ec34a48139112 0x1d644ab8ac51662) (w 0x139c34886fd0df6 0xf6425385f700f2 0x116c441847f091e 0x222c2ba888f0216)) (q (w 0x225440980670e6a 0x22243f688971112 0x203c44341fb912a 0x225444481fb101f) (w 0x29843f641fb9bea 0x124c0b187c49027 0x204c3cf81fb0d76 0x22242ed854f112a)))) (q (q (q (w 0x138c4448895101e 0x203e0be877c83f7 0xf94363881398a6 0xbe42f4807b1b06) (w 0x1e7c4438d790a82 0x11942258253110a 0x223c0fd84e508ae 0x2e3a0fdc7351116)) (q (w 0x7ee0fd854f0a26 0x94e384811306b9 0x1fa239ac2f30829 0x129c25488970ac2) (w 0x11d45f04815893e 0x7ee0fd817e9033 0x206e3e6803f0f9d 0x209e27384a91495))) (q (q (w 0x1184415c2511205 0x1504382890e905b 0xfc20289230bd2 0x23d441688d50a9e) (w 0x20ac2328d448bd3 0x119647a85e900ce 0x17c22f4c64b1751 0x11962ed854f08ca)) (q (w 0x1c1601f848b00f5 0x17a2232c46510c1 0x2d443045e98896 0x1196232844b105b) (w 0x240c2f2848b1339 0x153c2ed85ed08ca 0xb43a9446590c2 0x17b43498d39107a))))) (q (q (q (q (w 0xb62a384f50bb6 0x98e12580cf04c5 0x1d4e0de82370399 0x20ce1fd8445081d) (w 0x19c41ac0e11811 0x19c41a80b6906f 0x240c3dc899d04ea 0x2ab4416845708be)) (q (w 0x179423288e7006a 0x350c02940b783f6 0x13d4285828f0626 0x2da416c1a508cb) (w 0xec41b448359bea 0x109a1b4c54f09ea 0xdca082c105064a 0xc961b880ed072e))) (q (q (w 0x27aa1cbc45b0169 0x6245748b2504ce 0x6c1ab831d063e 0x124c082864f0186) (w 0x199c3768a3d04b2 0x1dbc3b3876914f6 0x163c17981930c46 0x13d46598c650a16)) (q (w 0x15f42ba857b0f5a 0x17dc3d8810b0ae6 0x129c23f81fb047e 0x198c3b0401b87b2) (w 0x17dc253801b0c22 0xaf4157401b87b2 0x1db438188268187 0x129c0fd80c3126a)))) (q (q (q (w 0xa543c983d9016e 0x1e9a00dc0b70036 0x30e3d283970916 0x12fa0c4c1a500a5) (w 0x6f439e85d31672 0xa7c499825f03ca 0x277c249879301c2 0x122c3d3801b00ce)) (q (w 0x153c2ed828d0186 0x124c15e83028187 0x1e6425385750e86 0x1ea46fa84e3016e) (w 0x1eac0fd854f0c16 0x99e3d380b508ae 0x142c181c6151a85 0x34e40d281890626))) (q (q (w 0x153c13387ad09ea 0x6263d380b51baa 0x182c3d48df50035 0x1eac09187a50a9e) (w 0x1edc3d380b508ae 0x6e0c480670dd2 0x48e508819312f1 0x2394559816f0f4d)) (q (w 0x153c62b88d909c6 0x30c3db41898f4e 0x192c32084e30f56 0x182c6ea801b0f52) (w 0x153c2ed818914c2 0x30e24587408037 0x62600d840509c6 0x99e3d48c5711d1)))))) (q (q (q (q (q (w 0x153c2ed80990f55 0x7ec4c2801a8133 0x153c05b809918ae 0x6c20284e30e82) (w 0x37d42a7818904ce 0x6c2f4899e8133 0x60404c84e30f6e 0x43c005401b8132)) (q (w 0x6e00d817e8133 0xeca0c0c80b11b1 0x236a0c4c57505f2 0x325408442678916) (w 0xeca084c833020e 0xa3a1abc5751212 0x2ce45aa428f953a 0xec612f8066872f))) (q (q (w 0x308a25fcae51831 0x346c045e981fa 0x11c0288324801b 0x2d605a817e864b) (w 0x2e1c07180311ab9 0x5c009868c8063 0xf2c2fd83548c2b 0x149a327c72f0d8e)) (q (w 0x20442d381c103ca 0x2c00e824b06fa 0x762ed82ad09ea 0x46a0e0c59714a9) (w 0xa3a08dc33d0386 0x2c0a0e1c54709ea 0x6241f28d91051a 0x6262a082f90e1a)))) (q (q (q (w 0xa7c21381bd163d 0x2c443b488530dda 0x2dc0b187f50972 0x6c07e85db1952) (w 0x174c54587e703f6 0x19c07082a504be 0xa7e2a78852851f 0x3754429428f851e)) (q (w 0x19c41680b4867b 0x33c0df800a87cb 0xc6d48dbd01c6 0x1d4c4708b41084f) (w 0x121c0af45278006 0x1d7c09d82970936 0x1c2c3888957075a 0x7b4277827f09fa))) (q (q (w 0x17dc001810b084e 0x4ea0afc5750a82 0x27da1bdc5f706f6 0x1d7435584fd09de) (w 0x169402c893d06f6 0x79410681bd046e 0x149c0c9819f02be 0xf9447b85410aea)) (q (w 0x2a6c4b080b710a6 0x1f4414f85ed1952 0x176c22d88c7051e 0x23ec05a81fb0216) (w 0x2da0afc41900ce 0x236403d8ca90d52 0x11ac2a681fb0302 0x2d400d811d02be))))) (q (q (q (q (w 0xde405e415f8832 0x5cc3c340bd984a 0x25840c486c718a6 0x6c2ed829f0bda) (w 0x150422288d905f2 0x57c474844f118e 0x25820dec067016a 0x6f43e8833d0932)) (q (w 0x57c474844511b2 0x350c13241bd816a 0x6ac01981c30a16 0xab42158343003a) (w 0x151c01686470c82 0x6f447b80bf09ea 0x57c4748445089e 0x19c05a85db0a26))) (q (q (w 0x743258254803b 0xb62458800803b 0x64c2c7893f09f9 0xd0c2778b4101da) (w 0x24cc00581bf1982 0x15d43ce82a514be 0x236c47283d90a82 0x2a94245801c817f)) (q (w 0x24320afc4e3003a 0x57c05f41bd8916 0x139408e846b06d2 0x742a784e3069a) (w 0x57e00d8067016a 0x58c01683d90a55 0x6fc1a180ed0b1e 0xa9452f89330016)))) (q (q (q (w 0x11ac1b480bf02be 0x139405a801b023a 0x138c2a7834d003a 0x7ec0338df5016e) (w 0x174c59c85a4805b 0x97c00581e5046e 0xa940708a5f1b52 0x37d429381a30006)) (q (w 0x1f3a05bc5db0a9e 0x23cc05b80bf8926 0x5fc271802d088a 0xb6033801d016a) (w 0x4b42da81f31741 0x255c63d872f0ebe 0x13f4385870d0e22 0x123c23f852109de))) (q (q (w 0x15d442b88190b1e 0x7ec08583d90a82 0x20d42fb801d094e 0x153c6fa85270326) (w 0x474016841908d6 0x7427280b50036 0x4b62ed8067069a 0x57e26e83d91759)) (q (w 0x4b40e1c4930fa5 0x20d41f280b702be 0x3f4033854f09c6 0xb420c846b03f6) (w 0x139405a801b023a 0xb60bf834d003a 0xda2006c0130019 0x19c05a81a508ca))))))))) (q (q (q (q (q (q (q (q (w 0x31fc428412d8a9e 0x234a0afc02d016a 0x21320f2c741089e 0x1f32106c02d0a9a) (w 0x9563e5845b0916 0x3b411b80bd0b55 0x6fc50c806f0676 0x2dc499846b0016)) (q (w 0x6c08e82a514be 0x17b400e84e5016a 0x1be2a785db00ce 0x1884037849304a9) (w 0x10640bf8835025a 0x74306802d016a 0x2f63ce801c816f 0x95622d84451189))) (q (q (w 0x1bc227848b1185 0x95400e8621017a 0x4b405a802d016e 0x2dc0af88350c1a) (w 0x230c22788d6803b 0x2a6c0f2406f84aa 0x2d4016801d080a 0x2dc2a7815e816f)) (q (w 0x7420281e5007e 0x234a05bc0b5005a 0x4b647280bd88b6 0x4b4271820d1535) (w 0x7401680b5016e 0xb605e81e4803b 0x6c0fd82750039 0x11ec04f82ea8037)))) (q (q (q (w 0x185200ec40f192a 0x19b4173409f87c6 0x25cc64f88c4816b 0x2b9c4618c490896) (w 0x33e42988559119a 0x13942f285d90c7e 0x2f60128334816f 0x14cc34781ad06f5)) (q (w 0x2e82096c5f70b22 0xe320afcc6312b2 0x103459885fb0332 0x20743f281ad0d06) (w 0x1c342c8810b0aea 0x1dac39987690e36 0x1d9c3ac85f7158a 0x1ea20ccc53318c6))) (q (q (w 0x1cec00041e594d2 0x23140fdc8c3007e 0x2762106c44b08ae 0x7ee0fd820d0c96) (w 0x23240b687c90fdd 0x276c3e388830f96 0x2b1c000864b02ea 0x83405b88d50bca)) (q (w 0x255c6b840b783f6 0x2de0ec80b683f7 0x30630a89650181 0x14cc2c884f11a21) (w 0x836446888b14d6 0x191c44480c31109 0xc0a061c06704ea 0x2b4c2858d630616))))) (q (q (q (q (w 0x156405b80c3034a 0x32142e28a4f12f6 0x9562c187aa8187 0x279212fc0b70916) (w 0x1e9c46c828f8926 0x30c323874104be 0x30e05b897b149e 0x9d444486471809)) (q (w 0x23a212fc97b016e 0x122c47c88fb0ace 0x6c12f83470e82 0x97e4bd8647016e) (w 0x2f214fc34711ad 0x1c3420687e508fe 0x20643b383d5079e 0x14cc2ba829f17c2))) (q (q (w 0x237c59a88d911ca 0x6c12f889d11ba 0x2f64bd8647016e 0x2dc47b86470379) (w 0x30c05e88db12f6 0x122c6828740817b 0x97e4bd86470ab2 0x1c341ba82f30819)) (q (w 0x318c3418767078e 0xab62ba85f70a66 0x73c11781b1161d 0xb9e03e85591776) (w 0x8bc5068b9703a1 0x64c3f287fb0e16 0x14cc2ba807d05ce 0x258447b87ab0b22)))) (q (q (q (w 0xb9e2ac801b11f2 0x1f414f84a70559 0x237446d88e50f4e 0x191c05e82e704be) (w 0x2dc00d80c312f6 0x126403d40bd8ab2 0xbb420840c3807e 0xa94033425f8c06)) (q (w 0xa96634840e853f 0xf9a014cda30051 0x14aa173c5dd07f6 0x2ae43bf43038b22) (w 0xcf639880668617 0x32021b4c5cd0825 0x230425f43318662 0x15e405c84fc86f7))) (q (q (w 0x10619180408173 0x19a1c6cc3900cd 0x2b8c4b340e181c2 0x34e0698066875b) (w 0x19a1e7c3d91519 0x2e9c2d9424b8496 0x5b43f843e58b32 0x262c374440d8c9a)) (q (w 0x1e8c20688e702f6 0x30fa206c0430832 0x5dc3f887830952 0x10c4c586e902ce) (w 0x255c206874f0e06 0x24c2f38745128e 0x239c2538c748827 0x24c021840d0826)))))) (q (q (q (q (q (w 0x179c3a28957128e 0x10c13c8d78881b 0x67c03344138832 0x97612e8066833f) (w 0x19a130c26100cd 0xa8c033429b8536 0x36e06d80668547 0x392132c26500cd)) (q (w 0x31c03340e5849e 0x33e0678066818f 0x19a06bc0d700cd 0x68c03340e381c6) (w 0x92612480668347 0x19a0d2c1a500cd 0x6ac03341a98352 0x6be12781ae8357))) (q (q (w 0x19a12dc25b00cd 0x286c03342b18562 0x10ae5498066884f 0x19a227cb4100cd) (w 0x205c033413d827a 0x13765c2806688cb 0x19a271cbdb00cd 0x262c03343ed87da)) (q (w 0x149e5d180668a43 0x19a295ccaf00cd 0x278c033454799aa 0x153e66480668a9b) (w 0x19a2b3cd3b00cd 0x1c8403345a59962 0x16ae60980668b4f 0x19a28ec51d00cd)))) (q (q (q (w 0xd7c03345b39382 0xae015806686bf 0x222edca0f00cd 0x31640334009849e) (w 0x198e6b180668c7f 0x19a333ca7d00cd 0x34e4033466d99ee 0x1aa658d80668d1b)) (q (w 0x19a355c82500cd 0x884033416582ca 0x1ba654580668443 0x19a376ca7500cd) (w 0x85403342418482 0x1c866b08066842b 0x19a398cb1d00cd 0x2a7c03346698cd2))) (q (q (w 0xbfe12782fe8e77 0x19a150c2a100cd 0xa74033474390ce 0x1d4e6d68066853b) (w 0x19a3b0cda900cd 0x93c6b947fb9b5e 0xb4616880669017 0x19a102c20500cd)) (q (w 0x1084033481193be 0x146612785188843 0x19a349c69300cd 0x37403344c5898a) (w 0x93e12782c081bb 0x19a160c5f900cd 0x25c033430f861e 0x17e66008066812f))))) (q (q (q (q (w 0x19a40bcd5d00cd 0x1e64033481995b6 0x1a6634c80668f33 0x19a029c05300cd) (w 0x2774033426384c6 0x1d563aa8066904b 0x19a413cc9b00cd 0x62403340318062)) (q (w 0x19e5c180668313 0x20b6471801b11b9 0x1ea441ac279110d 0x164417d483d82f6) (w 0x9e43d442fb89e2 0x210613b8886907f 0x210e021803f0fe1 0xd343da80b70f35))) (q (q (w 0x20b401f88ec8f37 0x1d6c1fe8410908b 0x2172423c77b08aa 0x224c26682750ec2) (w 0x1d863cd8003108e 0x182630482490bad 0x1d82423c0b702fd 0xf8404f476187d2)) (q (w 0xf86224866a813f 0xa9622083fb0549 0x176c21085d10fd5 0x8141b583750096) (w 0x23fc4dc8928840b 0x18da1b5c4a90972 0x16842a88a89010a 0x17442e6843719a6)))) (q (q (q (w 0x21619b85e3086a 0x15461fd84431289 0x6457a827706bd 0x41c48a83fb0892) (w 0x230444684c3105e 0x19ae13c87ae86bf 0x7419c8437021e 0x24541af85c30822)) (q (w 0x130c446882f020e 0x761fd84491182 0x223420881270cd5 0xb9c21e81c9122a) (w 0x1852173c3fb0892 0xfec34082e7003a 0xb9e1fd8680803b 0x10dc00a82ed002d))) (q (q (w 0x325440580e5087a 0xb9c1fd84490b86 0xbb66148b6c802b 0x545978c951015) (w 0x13cc24f83fb0892 0x16ac1f6800a86bf 0xd7e22484f306be 0x249c1d2c3a50899)) (q (w 0x24a43ff82bd0552 0xbea335c90b1126 0xbee3378a0d0d82 0xaf413c83a50f6d) (w 0x19bc13c87948cdf 0x9e43d6466f9b3e 0x19be154866f0d83 0x11341c782fb0e15))))))) (q (q (q (q (q (q (w 0x12cc1548895041a 0x225c44587e90976 0x19ac2b4866f111e 0xc00581070d66) (w 0x16ac20783ed05e6 0xfec224834d0832 0x74289810b08d2 0x45217dc35f093e)) (q (w 0x93c00a8b2f013a 0xbee24f835f05f6 0x45412383830875 0x91e22483e70032) (w 0x54c1c584c308f5 0x170c08a82eb087a 0x2d340094115848e 0x54e19c8449087a))) (q (q (w 0xaf40e8822f132d 0x367c156880110be 0x83444a435f8d82 0x836289835f112e) (w 0x242c49482ad124d 0xbcc1e38367041a 0x249c2b68d90841b 0x1c3c3d6435f9216)) (q (w 0xd9e3b3870d1b12 0x318c31482e11129 0x1644170c35f06ce 0x14c412e8193006a) (w 0x31ac30e820d06e6 0x10140a081e1050e 0xb8401a414185e6 0xaa416d825d0326)))) (q (q (q (w 0x11643b185310b1e 0x11ec30a809f0182 0x11c02680510282 0x45419c81530866) (w 0x325420780e505e6 0x170c2e485dd0bc2 0xfec2028449048e 0xbec173801d08d2)) (q (w 0x130c00a87a08183 0xfb404e843d002e 0x3e1738449001e 0x5627985ab0015) (w 0x30400a8c9501c9 0x3e1fd8449001e 0x103c175810f02a5 0x47466180c9018a))) (q (q (w 0xb9c00e83fb0892 0xe342ee82ec802b 0x2a00bc015001e 0x333406680170032) (w 0xfec2248015001e 0xfec224841105ce 0x5613c87a6801f 0x5e2728a01105a)) (q (w 0x72421e84031779 0x1b2200ec44902f6 0x104c3d340c19166 0x456060878302ee) (w 0x1d540a0c0151109 0x45646b881f022a 0xa9c32385590485 0x78613c888482a7))))) (q (q (q (q (w 0x238c46c817b0281 0x59c3d3420d82a6 0x4543f8888504f2 0x4560a988e3041a) (w 0x54e471896d104d 0x83620c8115109d 0x114420e81a31031 0x46c1a74243909e)) (q (w 0x1d542a484f50dea 0x207c19b85e30486 0x235c22882a70c42 0x9b4044411b841a) (w 0x16bc3aa839511b6 0x8cc33f8733109e 0x27c44cb876f0ed6 0x46c46e8b350a72))) (q (q (w 0x12b43e6878307be 0x28040b78177057a 0x207c0a981670fe2 0x2261a6889d11be) (w 0x46e31682d50c6d 0x83608184a91a31 0x1ea121c0431af1 0xaec236407b807e)) (q (w 0x89437a4247857e 0xa1e2e4826084db 0xafe25682bd14a5 0x22d2170c7770fb5) (w 0x35540e642e78972 0x5ec01542ed83a6 0x2b4c2f842fb90a2 0x1394501435f8aaa)))) (q (q (q (w 0x36c66f88a886cf 0xe2e24588d68707 0xd9c47480d5017d 0x104e1b388e90716) (w 0x2e621c5c8a90715 0x4746e3841d8916 0x10f6478836711d2 0xd9c474811d0839)) (q (w 0xe2c474441d91e2 0x34421c5c8f106ce 0x346c46283d91212 0x23d42c8848b11ae) (w 0x15d4299838b0c82 0x10f447584f1083a 0x23a400d88ed0826 0x1f3a1c5c8f106ce))) (q (q (w 0x2e64209c48d02de 0xe2c479811d18ee 0xe2e1b388e911e2 0x1dac3998bc90b5d) (w 0x14ec2c883d913e2 0x23142e1801b11da 0x23a42ec8223146a 0x59c3f982bd06ce)) (q (w 0xe2c4e388870c8e 0x1f3c24988f311e2 0x21441b388e902de 0xde124803686cf) (w 0x235c41e841311d1 0x3217dc36705f6 0x269c1b88399076a 0x174422e830d0aae)))))) (q (q (q (q (q (w 0x1f84001807507fa 0x36467817f0982 0x1d635d85e9110d 0x175a1b8c1a502fd) (w 0x17a4522438b8496 0xff60678260876b 0x26b2066c0cd1a61 0x5fa209c94712ae)) (q (w 0x345b6441d80ee 0x33c232885c887b 0x119620e8529087a 0x2e7c2d580cf0015) (w 0xc333885c88f7 0x10f621e846588ca 0x104a11dc23b02fd 0x2952259c4a70b22))) (q (q (w 0x27c27644bb87b2 0xcae216832a8983 0x16ba216c3d91889 0x4ac68443cb8796) (w 0x255c506859107ca 0x4ae3a687330e8a 0x10d427686c3162d 0x35440f143e58b9a)) (q (w 0x16dc636861c83c7 0x24426044f38bea 0x14a622484c90c76 0x9e42abc8471251) (w 0x155a2b4c529069a 0x23d401f88e70086 0xbba2abc569069a 0x93c2e383ff0052)))) (q (q (q (w 0x1d6c69f877b0d02 0x13c4778091099a 0x26e422a8cad0a42 0x1804324859f1076) (w 0x20f2014c11d1a92 0x9e40144091807e 0x1e9a014c5690aae 0x280c3d443ff82f6)) (q (w 0x139404883ff0086 0x14a41ffc17b0f36 0x14a40bd87b88a53 0x2dc33840298052) (w 0x14a60bd834d02fe 0x2dd4314831d0759 0x1c842a6849f0f5a 0x1924224817b09da))) (q (q (w 0x14b419e82a8875b 0x10cc21886a90b9e 0xa9c224864909d6 0x5fc1d684ed0867) (w 0x14a457687b5030e 0x16440b68795057a 0x11245958029013e 0x144c32483ff02f6)) (q (w 0x187c61482a6875b 0x14a6332817e89d7 0x33ac1f184eb0736 0x6c19b801d0f6a) (w 0x2cac0b683ad0f5e 0x19241ff817b0892 0xf8c19b8528803b 0x15321d6c4490736))))) (q (q (q (q (w 0x7413a843316ea 0x192422483e309da 0x9e46f1890a87ff 0xacc31387670e1a) (w 0x2412e82df0326 0x192403b82a9014e 0x3c00e811d0052 0x189a004c34d016e)) (q (w 0x242c15e8b8d15c6 0xdd4298827912fe 0x184c0a189250012 0x13942e785f50c0a) (w 0x15cc595801d0052 0x5d41cd858502da 0x10c41d6849f0006 0x112427683ff085e))) (q (q (w 0xd3405b864907c6 0x2413a85668013 0x2d12004c17f003a 0xa632484491656) (w 0x116203bcd0f05bd 0x2600480290c92 0x192430f8275054d 0x72004c009003a)) (q (w 0x211c2cf402984f2 0x261a680090052 0xb1c186874302fd 0x2422a8649054e) (w 0x5fa004c01d04ea 0xa6116801d846e 0x1ed2053c9210f69 0x9d42a940b784ea)))) (q (q (q (w 0x8b613a87a88287 0xaa646689bd120d 0x2de13b8ac7016d 0x50c13b8275014d) (w 0x1aaa053c17b016e 0x100457f88e70152 0x5e4191853b07ba 0x3f40bf817d0f06)) (q (w 0x1e9c05388d7002e 0x5e00488c302f6 0x2bb4471817b0029 0xdac4db4015802e) (w 0x1ed43ff8d0b024a 0x23c200bc043076a 0xd41598017107e 0x1aa412e82df0152))) (q (q (w 0x24492817d158e 0x173c15389b902f6 0x29c2a686050bea 0xc00a816d0c92) (w 0x64175401782fe 0x256c22088a107da 0x1734001801703d6 0x192400a854d0b86)) (q (w 0xf9200ac0a7054e 0x17342e184c70392 0x3d407986d0802f 0x1e346858dbf05f2) (w 0x242c3da87ff11a2 0xaf434d8d32816f 0x1e942b887950f5a 0x13b424f80b704f2)))))))) (q (q (q (q (q (q (w 0x5b430a85850732 0x54306817502fa 0x15342fa800902f6 0x29c15386490c3e) (w 0x2bb4004854d002e 0x5e3248b2b014e 0x92c05bc2a70761 0x7260d182648287)) (q (w 0x1841c783cd07e5 0xb0c1aa891300b6 0x140438986cd0dca 0x1ec43b887ad05f2) (w 0x1bc202dc2790f4a 0x342c48580f505f2 0x1ed43ed87ff11a2 0x10fc298831d00b6))) (q (q (w 0x64c32b809d03a2 0x2494398807f01ce 0x15cc334833d04ba 0x170c2e685cf0c0a) (w 0x187c39080a90232 0x5b427486a90a9a 0x1924513817502fa 0x29c5768405054e)) (q (w 0x5c004817b002a 0x16e2c783c4802f 0x5fa030c5850c29 0x8840bf4017802e) (w 0x2442cf80090c92 0x5c00a8405014e 0x1e1403286f080ff 0x173c12e817d0326)))) (q (q (q (w 0x1a8c17c85370c36 0x5d403a881b00fe 0x167c00d88ed02da 0x5c2a98091118a) (w 0x5ec00a8405007e 0x192400480a7054e 0x186c4508d588013 0x205c20a4017858e)) (q (w 0x2460c2881c80ff 0x5fa04ec1a302fd 0x150c3d240a78342 0x14dc44c41198f5a) (w 0x107c086830e830b 0xa2c3ee410d8a96 0x2aac44241a18f3a 0x239c01f88f48347))) (q (q (w 0x221405088868443 0xcdc2c4428b9112 0xb1e45a89708587 0x17b2175c009110d) (w 0x18e42ec817f0ab2 0x17941b3822c861f 0xd9c0f2422d910e 0x257c2b98a6c83cb)) (q (w 0x18bc53f858f093e 0x6c476853b0c02 0x18e400488e907b2 0xc3c46288870bb2) (w 0xc3c16487fa861f 0x208c3008639045a 0x15cc153861e861f 0x18943b587330b5e))))) (q (q (q (q (w 0x164456388e907b2 0x6c476830f11ea 0x231429885f50566 0x15342e185ed0ab2) (w 0xbac235430f82fe 0x17b42f78559061e 0x17941b3854d0b86 0x11d4312430f82fe)) (q (w 0xb7c5bf892486ab 0x5fc411830f054e 0x1554285430f8c8e 0x8b6116830e86d7) (w 0x5fa187cb9b0c4d 0xed60bd83ad8056 0xa9c1e2c499012d 0x35c5268265079b))) (q (q (w 0x5fa1f1c8d9013a 0x47412a41d383a6 0xf9614f8a0484ab 0xf8e0bd83b507c5) (w 0xf8c0bd88250e7d 0x92c05b809707ca 0x5ec46c873f018e 0x5fa1f1c3b507c6)) (q (w 0x1ac0bf43ff833e 0x107e2aa817e8803 0x95632d82550fcd 0x23620dfc1bf02fd) (w 0x1d1c626442f8b06 0x5fc0d287528863 0x12c02a8a8f11ee 0xf74008831d0686)))) (q (q (q (w 0x125c4ea4433918e 0x165c2cc82330bfa 0xaf42d7808b0c4e 0x1adc30e88890ae6) (w 0x10cc21b8b75093e 0x1d344ab86cd0e66 0x15142f387450e9e 0x236447d88c707ba)) (q (w 0x36aa219c2a711fe 0x1c39d831b0662 0x5fc18dc06d0672 0x10cc19c84370a1e) (w 0x42c310842f012e 0x59c46c8255021e 0x5dc3c38a4d130e 0xbec1f188d90f66))) (q (q (w 0x1c342184331876a 0x64c29e82f91b12 0xdc447b442f84ca 0x742217c265085e) (w 0x5840d281bb0ab6 0x10bc1ce82d702fe 0x95447f801111f2 0xf361e68a4c84ab)) (q (w 0x252217c5d30761 0x15c1a0852f0456 0x59c1e6842f037e 0x9542f1834302ee) (w 0x11444cc812f0262 0xed446c810f0662 0x4c60bd82fb07c6 0x982115c0c5105d)))))) (q (q (q (q (q (w 0x50a12ac0c70496 0x5bc3ce4143818e 0x13940158521012e 0x682198c13102fe) (w 0x324c3f8434182de 0x138446143b591ce 0x1f7c64989ba879b 0xac1e683b5091a)) (q (w 0xed60b3816f09ca 0x2660e4809908c5 0x26bc18d850f086d 0x26406b81270016) (w 0x59c0bb83b508a2 0xac1a082a70286 0x5fc198800309ca 0x371a04cc13105f6))) (q (q (w 0x238a093c4530bba 0x1394015865b03ea 0xac04c82fb0682 0x9ca04cc13109ca) (w 0x2640bf413197e6 0x50e2a3817e8133 0x5820e4c521012d 0xeb44714161846e)) (q (w 0xc6e2e783b0846f 0x16fa198c1a111b1 0xed619880930342 0xb7a1f1cddd00f5) (w 0x10c616281ed1696 0x10c40d4819f0ab9 0x32a450b864108ce 0x9241f1819f8036)))) (q (q (q (w 0xc6c2d980990762 0x6a6132818b02f6 0x8dc124818b033d 0x9940bd831b0b66) (w 0xed20cfc3b10352 0x5ec306802b0a8e 0x5bc0bf819f0132 0x12a43f8402b812e)) (q (w 0x18f4015419f91b2 0x62c18d85b30862 0xffc1d8824904ca 0xf64511402b84ca) (w 0xaf404481031186 0x1e8c4218043110a 0x54a0c5c0990832 0x26441688d90ade))) (q (q (w 0xac01a818b075a 0x25c04c807b04ca 0x8542ea89aa82a7 0x62e249879d0fb6) (w 0x23dc0d4cdc702fd 0xb1c3ac871b025a 0x24dc47c87670ed2 0x22243fa801b0972)) (q (w 0x62c47f88fb0fa2 0x4b62d980990216 0x264096882b0069 0xae0a9802b04ca) (w 0x183401583ad0769 0x5bc0a1809902a6 0x2362015c16702f6 0xa9c04b829f0f3a))))) (q (q (q (w 0x5ec1f2812d875a 0x122c01582a7012e 0x5ec1538097025a 0x10f4485402b8056) (w 0x24c48d8004825b 0x119c05e89228287 0x2640a180050252 0x54e1a6802b01b6)) (q (w 0x4a423380bd121d 0x16540a985331216 0xd3401580db0132 0x474062817f0eaa) (w 0x236408a81a0818b 0x34c20c817f018a 0x5ec04c802b01b6 0x26fc24981c8818b))) (q (q (w 0xac06d817b11b2 0x4542b788e6822b 0x36c46c80c51396 0x31604c817b0056) (w 0xac0698def00f5 0x31604c80c502f6 0xac069810d1875 0x5fc03584270142)) (w 0x1d54482406b8132 0x14fc0bf806b16b2 0x31c06b80030016 0x1ae29880c50056)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,138555177050236),(1,163),(2,6235476935654773530676),(4,16980385847),(5,9798992004),(6,125908377215129),(7,123709488275657),(9,119860593524871),(10,139103321096247),(11,77380587534777040806412476),(12,74357239914028594649202823),(13,2040039),(14,1450159),(16,139104932921560),(17,2150158272584468679683760567369749),(19,130868728892618215167950853),(20,1071961176664227982),(21,10268868660),(22,1135044009858662472),(23,108313439240333),(24,118761551077428),(25,70126147164364328548991125),(26,139649050722388),(27,5172586445540940328912192267370548),(30,6653437518339196800118881595760708),(31,16979255381),(32,1022627332334852472087108984886),(33,139102516093015),(34,32039153918684608174850087),(39,140204712976546),(41,70126147123832480853164084),(45,8191291231262276173935),(48,1139541013222342862),(51,972894631594532916),(53,689117270488293428),(55,1121515609998917704),(57,10268778629),(58,117658347577367),(59,9445876983410548121758),(60,436896997912944662),(61,8322211925),(63,959374483776503860),(66,77077544396112542662516937),(67,4422080338314117699579800034803847),(68,626461740363122232644069679156),(69,544994933439070225),(70,15089787958355189424134),(71,59847953106111429574983815),(72,4686022490508392906822),(73,66527433515093),(75,138548733771828),(76,10268360756),(77,1072080858845255452864521863187),(78,11074052148),(79,123709689569481),(80,123703179010133),(82,9298203974172413665476),(83,15369347237),(86,15089733919008555704326),(87,1855542427017584676),(88,977398225181523992),(90,2150183033198864486649485104529412),(91,139100167503924),(92,111234309981779505667915821),(93,126034354072502719557697556),(94,75263602219324141915332680),(95,963856090553655382),(96,564564735447121943536219709457),(97,5839167517),(98,10268500020),(99,84122639949876),(101,126035202730826948493983789),(102,8449581680389965193363),(103,117107988783156),(104,139654017433777),(105,86321931657268),(107,84122639835188),(109,117108257234996),(110,86321663098932),(111,117108525670534),(112,117108525670452),(113,117107988668468),(114,5756068780064155664437),(116,562167574183426718256319061290772257718327),(117,940945655644529072869722619949),(118,1071984270166769830),(120,14647012062339038109700),(121,1117018059967373385),(124,8191327264457543114887),(125,9408979014206107541666),(127,13208440770560141221961),(130,12617996332615961337863),(131,1121518367436087458),(132,345768261637986336445440757692409144688798),(133,67),(136,609134811717862121814629720211),(139,117658348617879),(140,8412616101108034379800),(141,1148555360443678942),(143,126458937524254),(144,1031448024424554697),(145,34897321348528111394905332454234348476499594002478),(147,1121522215726424217),(149,13909417045911195484207),(150,1117009819066105956),(152,13245041498340280549398),(153,519972560685161018099072178292426002579486),(157,1711436586065633340),(158,968361341596360756),(159,1139513522008613011),(160,116558434082900),(161,9150346226077407027252),(162,65893393982524857099894924),(163,4464580493531580801041),(168,138003206545556),(175,4686036001307275018300),(176,788222854529491079),(178,74659729681894429093560372),(180,138554371514557),(188,7822320286348798533641),(191,168),(192,1139533865390080096),(193,1026930679424852100),(194,13134568225872584286281),(195,1035911485299957784),(196,15385147562958229413940),(198,115154243088435036375621705),(199,4686036011203483730014),(200,1121513419298119876),(204,2576175536713918192892127234940981),(205,1315079681447600132),(206,77078356178959722744570018),(207,8265096195010676318292),(208,138552693456993),(209,116558702321718),(210,125905424130100),(211,15369281669),(212,136905708314840),(213,125905155432500),(214,314473646274736963223181254703),(215,1026915284114505781),(218,126454105686112),(219,7261830583424462606339795862274054),(220,4685968444562810036279),(222,1135032457134612565),(223,15503515783),(224,4685909895568496910398),(225,1026906485336866913),(226,7969952822025367265413),(233,127555161325704),(234,13490069641),(235,9335178526561893056684),(236,136904298799273),(237,69823657410009289765150852),(239,122603667464265),(240,116556353404953),(241,3991977687542609296299935846550527431240269868),(242,117655797940277),(243,13134550210374361849933),(244,933445177628180504013431128093),(245,123709488275652),(246,102266259734690),(248,111234310058350045316292653),(250,1116976828281266261),(251,140754200232137),(252,1657381842846064677),(253,1860091657988317287),(254,130870204740245898366582796),(255,86441664369588557469425686),(258,4706086069875033751546278366691380),(260,623991905946996016830192525476),(261,118761551454356),(262,255046177048793809618980880415),(268,1035937873579024438),(271,126455716831366),(272,1144053407936053374),(273,1144031963700273247),(274,9372022475663905243337),(276,9445881522749001416866),(277,15436374040),(278,139104932773974),(282,1841999188716781584),(285,1450129),(288,8560320698774203703348),(289,1139528361589792822),(291,69825431330863),(292,12550823988),(293,12013690932),(295,702645114753835061),(296,1143983581094928469),(297,571993588077150672016657907766),(298,90170222338100),(299,1139547610023633044),(301,103914923008052),(302,103366039732276),(303,5131999341297973902823682334802054),(304,97867541938228),(305,959370085729984564),(306,103365100077108),(307,1026937271662444641),(310,9371986446866886279369),(312,1022571721747150195295640870967),(321,123323420585954960468361245),(322,54503337849654414053594434324658315272),(323,135800693096500),(324,1130507421997170850),(325,963886876610789430),(327,954847242031472724),(332,32038784983802034472189980),(333,12685107252),(334,1044961021926613044),(335,12684861492),(336,1153060604506054708),(337,12684992564),(338,8449622215536330580174),(339,16980090932),(340,13135108711154585501781),(342,4706053878897699344683562812874846),(343,86321863573528),(344,139100905775156),(346,144295676237479092629783422816950273032236),(347,1720444884026351671),(351,38387195256960552834220063),(352,1031427678694064180),(353,9408879932815282159817),(354,140200551743650),(358,1148522919883980959),(359,2150158273188931589491075288940550),(360,130305819648052),(368,9150598488138068492316),(370,7221384601927126756510013545693188),(371,572013783363952671),(372,37782953658532082238308398),(373,139103322161238),(374,70126183832651601798267033),(375,950348591616016516),(376,8043748802220925706402),(378,1031443076219510932),(381,117658012532788),(383,1139494275453984792),(385,4685936918815528378399),(386,11953868503918762827785),(387,16711950537),(389,633901773896550257530022494409),(391,38387896201690913341390870),(392,15237582619218283315238),(395,140754200477925),(396,1026932878649892996),(397,138001326964788),(402,574474001738252496559116836999),(405,4259615213976105129298435426925399016731066374),(406,109959283810358),(407,9445881518899636953303),(408,1135030265628033108),(409,8781695141206782714022),(410,2150158272584468679683760567369732),(414,103366039478324),(416,138552693432417),(418,9408884439712303276198),(419,136903627710633),(420,1035941177416278150),(421,109959283540021),(423,76775866388575340004491462),(425,684616420915355703),(426,38387896273773801046147134),(427,1032507282617245916112880443452),(428,7859258812693931016216),(430,8523368657784918950023),(431,9187509991782435070116),(432,13134969058334249623588),(433,3991983132392807325053002493891056829720805420),(434,609136927743874817037295599753),(435,117658012811350),(436,1130522268021588116),(437,9187541524128665510052),(440,15369281588),(443,15053020595190753755202),(445,574474001996506921287833665669),(447,1711436585125773371),(448,7859245309593845407878),(449,9445854480808056922164),(450,10536878110),(451,4685959440113609506864),(452,69277554491444),(453,9224480046622016954420),(454,1013428127953821748),(457,13577299091389214728261),(459,609136625549358438073316745351),(462,103915527094324),(463,1720444882952609847),(465,7969952822022145908869),(466,4686036001307274805310),(467,108211847831768195333365839),(469,285876298435555995379905212253715866271834723064004612),(471,15053106172381041926210),(472,103366039601204),(473,126035128867289459990233148),(481,116556353404981),(482,1134991224441569309),(484,1585320401457242185),(485,13577299093589848612937),(486,954873082635100232),(487,13023869743731403440196),(488,139648245415964),(491,13577299093589848596497),(496,70126220946838673564442760),(499,9076811512392852299977),(500,140204444491989),(501,123159329702032),(502,118761551192116),(505,32039670540121858879045636),(506,12101532540045925842952),(510,959364588171845684),(511,11611185204),(512,10268778631),(518,76473081031380084468555831),(521,15237582622516214161430),(526,13490004101),(527,16712016101),(528,574473397570477062181033656372),(533,97868145918004),(534,13577348634285529899081),(535,124807187431476),(536,633902378359595159087924740258),(539,999917878962077846),(542,1117018615965098104),(550,1603350193733673028),(551,124807187562548),(562,9150616501986083668020),(564,125908511531209),(566,6442893342),(569,136905708183753),(571,1026906485336866901),(572,14647043593583743614985),(573,8449577176790337634356),(578,1035911485299957815),(590,307041169597786374370585231388),(592,9076798001594171441305),(594,15638257893),(600,1540281106178498585),(601,15237582618668124790806),(605,4685968444013859643454),(606,7933050298088102748294),(607,70125999554385140944257157),(608,9445746397715870974153),(610,959348643239198744),(614,140202833731759),(615,9445881514501254660255),(620,16980590828),(621,1008928926440464542),(622,631425893744188017085154000948),(625,968391031027638324),(633,107603732844947650472878148),(635,15436906723),(639,1585336894332993567),(647,1144037465621373086),(648,8707908163812835532964),(652,70126110014145709307101237),(654,118211795427380),(655,4686022490508124471376),(656,17114832948),(657,38388006945228844958466096),(658,20771337592410081520240228793716146205),(659,968391031363182644),(661,7859258834686043013172),(662,9076770979995400183955),(666,1035953266741813302),(678,140754468945972),(679,139105000169524),(680,1148536116775346377),(688,1148555360644874399),(691,139104999972916),(693,118761685950597),(695,572013784035156041),(696,684616420914790424),(703,136352864993385),(705,84121028919381),(709,130307430383788),(710,138554371571884),(719,1139547059529613432),(722,959382179888021556),(723,689132665597231156),(724,5172623584951930275257692554887330),(725,968391031362986036),(726,1040457422299799716),(729,135802303709236),(735,1026943868463816800),(736,193528073035870),(749,7859209280796557885492),(757,9445854497302006898889),(764,137999716352052),(765,1657384043480211527),(772,9408947487359112798260),(773,136904768676053),(778,14631420108),(780,267426484283635819374929559620),(789,17114325164),(793,1153061708313116862),(794,3800466176181677580313),(799,56825564738566216843952152),(806,14094852773211485429791),(807,15348177515266009800772),(808,138546787033113),(809,1769950938648330244),(810,12618144958001673658393),(812,124521868339641412000743429),(813,139104932782233),(814,1842008532686258180),(815,999917878961823879),(816,1022563257273840241868556894227),(817,135802303840308),(822,5608481308422950846488),(828,9335174023513430991036),(829,3547417),(830,3547421),(831,3547423),(832,1013427028241260745),(833,38387896264764402701156432),(834,3350821),(836,126454105686044),(838,1040457421158686772),(839,13208337187768913027151),(840,14942340130748496445506),(841,574474002144062851230515363892),(842,1819512527466643500),(843,1842030525603495980),(844,1135024762164027444),(846,1139536064412590180),(847,1896082519909613618),(850,12101532540045925859396),(851,32946955232168386186657838),(852,140754468110388),(854,3252537),(855,118211795820692),(856,109959283539993),(857,9408852906269715611783),(858,13024261573393068515350),(860,3252549),(862,3252551),(863,12617996332615759814681),(869,3481929),(870,3514697),(873,31133049971391631775154196),(874,14610298737421724516418),(875,138546787590169),(876,138555109113881),(877,1720497661725876327),(878,76169705905376451137118295),(879,52782396809239),(880,115465993148859566548385839),(881,463924093772226582),(883,1157562008867946598),(884,139102516387892),(886,139098758209588),(887,76170813038785297184989271),(888,2109620688359891957056469400207368),(890,1071983720276877513),(891,12618036865013211799574),(892,1143994578694602878),(897,3514721),(898,6510272597),(900,80273342496822),(902,3416421),(903,125352446558233),(904,3481957),(907,4686036001307274739750),(909,3449191),(910,115465624213968196417077318),(913,1116978477548707925),(914,999917878961578119),(915,959350843269759108),(916,8523368657784918974599),(917,311994441502579288907440308268),(921,3481969),(922,117112082432069),(926,684627416702812184),(928,138552828133500),(932,27918278760),(933,4464575988282216226838),(938,8449514102203681546292),(940,3416445),(944,77077322994643010936012920),(946,1148541615004549255),(954,140204444410069),(956,12101532526851584630801),(959,1153060609606844620),(965,1720444882952626235),(971,140204713124056),(972,138546787024920),(974,116558702551137),(977,1139533865389334624),(990,138003005079700),(991,109961363914805),(992,38387195193903562189226006),(993,67405547471320955692974104),(995,1153058409174204585),(996,38388006913694298496294941),(1004,571997214891512034342143697031),(1009,1139547609486663734),(1010,1603340847884836900),(1011,138555176222816),(1014,116556621946934),(1022,13208337187768711438383),(1026,13208413748962578186278),(1027,138552692973622),(1028,13208413752811003355174),(1029,5756068781163868618805),(1030,1148555360644874430),(1031,15099936784),(1032,117110606028852),(1033,99140218711647259608924185),(1034,9224493486494681063478),(1035,116009483796532),(1038,1612358492500041798),(1040,8449622213886123122823),(1044,38387453524886736060530736),(1046,116556286443604),(1048,1148554809748136137),(1049,136903627808964),(1050,117655865049113),(1051,117108995498036),(1052,114861087508177387602190381),(1054,123709420413014),(1055,963853891261874231),(1056,117655865049141),(1058,9335088446873300566118),(1060,99135754586070623149301765),(1069,105014904504479),(1087,206716307021897),(1088,9371972920119111884869),(1096,74357129229057799958372487),(1101,15385147564608570490916),(1105,125352446599222),(1107,125357748330601),(1108,1153058410315030681),(1109,1026930674324283446),(1110,25233924197),(1112,38387896242240905932324934),(1114,572013783833829449),(1116,1116972980930379896),(1118,633901773896644841368937210066),(1120,1040455223679312073),(1143,139100905914530),(1150,9445872479810987868322),(1156,118761551200325),(1168,139104932864215),(1174,12618036868861838114889),(1175,12618036870511105556559),(1176,126451958226998),(1179,14093884498192558907423),(1187,3383639),(1188,2810185),(1189,14093884498192760234015),(1191,1720444885033345086),(1193,140754603188460),(1194,9408839395470833500310),(1195,3383679),(1198,1116978477884440673),(1200,141303955292256),(1203,13208364209916567396422),(1205,1121515614495211592),(1206,977365239832674376),(1207,977347095474798616),(1209,977347096280104984),(1211,17114833084),(1212,59152755433121046056936128967443071012),(1215,136347495694366),(1216,141303955308668),(1217,15638257865),(1219,10268442654),(1220,12618036865012607426579),(1222,9076811516241478590662),(1224,3137889),(1225,10537345054),(1226,126035018141776923609833493),(1229,64987179143083960426365063),(1230,141295700902008),(1232,1153040259916300342),(1233,13134550210373355077668),(1234,3416405),(1236,1720444885033402462),(1239,7933005284632488460420),(1240,972894631594926281),(1241,1153061709319864508),(1242,107602256925267323051991076),(1249,124826092322162295106363431),(1251,136905774579798),(1252,138553766912067),(1253,7379386762146062336052),(1254,123153423269913),(1255,3023207),(1257,968391028141875336),(1258,262470492037476332793191841836),(1267,1135024764311314518),(1270,9371914347487110922366),(1271,6442696728),(1272,1720444883556876350),(1273,8560262140434176327816),(1276,1026904286045216792),(1277,13577375661930608123952),(1280,116558500986964),(1282,1008892086827352149),(1285,1585336894332592145),(1286,3383655),(1288,1720444883154198590),(1290,64987179071021967939264551),(1291,17114800344),(1294,1720444884026613847),(1295,15237582613719651172374),(1296,257513593650223836567447937032),(1298,3121509),(1300,1873594759013793872),(1302,123151745196057),(1308,38387453493357690512400415),(1310,3449161),(1311,31435650401713008532815880),(1312,31435650401713008532832264),(1315,1855543526864781392),(1316,702645113142911000),(1317,684615869346856984),(1318,10268442652),(1319,136904567349449),(1321,4685936921015491215398),(1322,4685968444013859700798),(1323,1589840495638200382),(1324,1135023664531251224),(1326,3514711),(1328,1121531562716471449),(1332,117653515968537),(1334,4058770142156972343376),(1335,116553870123033),(1336,1148555905367113890),(1337,193520556818449),(1340,1026930671908069430),(1341,3547447),(1346,139646433435673),(1347,109955994861584),(1352,2924873),(1354,139104933036264),(1355,1481698022776799240),(1356,109960827248721),(1360,1720444882952634419),(1361,210474592351347642111784828945),(1365,85768417222710),(1367,118761551708181),(1368,8560320698775009263749),(1370,3579091736498750930966),(1373,3800466180030908145686),(1375,1135017067729920072),(1378,1711436586065240109),(1379,139104932864213),(1380,29319919505397767626743839),(1381,29961965646353279914391515904291907012083186728964),(1382,972895731307806868),(1383,4686035992510107934751),(1384,1135043456009175137),(1385,1112516666678870180),(1386,103367843513964111937658905),(1387,124825649627337670324174870),(1388,1603372184301789285),(1390,12101532526851584565256),(1391,1720444884832018526),(1392,2576128491667288936085707345477676),(1395,1153058410315129045),(1397,193520556818509),(1398,16711950551),(1399,1607853794636169276),(1400,1135030264822145096),(1403,314470321470415540720478142508),(1406,140754200223957),(1407,257515709381291290243394338824),(1408,20605184092936967036127233118293770244),(1411,267426484283635815526437519368),(1414,1657421977034227792),(1416,14093884498192089145375),(1420,140204444549336),(1424,123703178731544),(1425,9445881522749001416894),(1426,2576128490155799620174094440783916),(1427,2150187987074678705978834074001414),(1428,139104999973052),(1430,4686036011203080994878),(1432,1711436585125765173),(1435,1035945576267300947),(1436,9076843046387410083975),(1438,1720444884831682607),(1443,123315045764145495258267714),(1444,13208332683068834390054),(1447,9408852906269715513494),(1448,108202919607636519171989542),(1449,13208364209916567396390),(1451,140754468921532),(1452,126457259958377),(1459,900803498022150168),(1462,136349643374645),(1463,1130533264211607716),(1464,4058752123909970722864),(1465,139104060145843),(1466,1130522268155822230),(1467,68626588210679803741823939762308300822),(1468,9335083949870810767524),(1472,14093884489946423025695),(1476,7379161553578062700611),(1477,7221384602531700378310817012285462),(1481,1148557009710989502),(1482,1657454962383061072),(1486,9150274177280133292119),(1488,1711437685778587708),(1490,138548733771806),(1493,8523395679932775022793),(1496,3088741),(1497,138546787590197),(1498,309517049491862665987245850668),(1499,123155503644725),(1501,9187383869000824160409),(1506,626473529124141192270933729400),(1507,118211795779732),(1508,140754468946029),(1510,14020088513049668231213),(1513,99135754568056224505602065),(1514,13577299091390355546160),(1515,136905774579814),(1518,15638241481),(1519,1720444884026376251),(1520,14093884498193632993367),(1523,8560262138234951237713),(1525,96768164659336),(1526,1040453574143418569),(1528,609133602681357536391301628050),(1530,122408425186410819356295234),(1531,119688342092277903713206338),(1532,136903627808916),(1534,4686036001307274756156),(1538,138544975355958),(1541,12617996332616364138518),(1547,574471886044236158666949132424),(1548,8560262142083443769477),(1550,9224480049372071608498),(1551,77380661420849021262217422),(1552,69823657410009289765077124),(1555,106397573658627413702680644),(1556,10201538613),(1558,1067478469435760772),(1560,1148538315999994054),(1563,140754200223897),(1566,31133566480230643780583444),(1567,1585320401457192977),(1568,109961431023644),(1570,13577348634285529759817),(1571,14093884498193162887207),(1572,140204444491992),(1573,85765463965721),(1575,1720444883154100286),(1576,13490004103),(1577,12101532526851450413073),(1578,136904768757976),(1585,1720444885033345118),(1588,1031444175731146949),(1592,12101528030949210136644),(1593,25233924169),(1594,66526963810377),(1596,702645113142812696),(1598,9076770979996407218326),(1604,3800466176181677580310),(1605,4990042280206309504225034221305990),(1606,1612345298024783945),(1607,126450682732569),(1609,572023679639691295),(1610,118761551708293),(1611,38388006895662306190114838),(1614,13909417055807135875151),(1616,74961924117189355776180248),(1617,1139548160047677613),(1619,1657385142991847469),(1620,17114800360),(1621,257520848090832965900962045975),(1622,17114833053),(1626,4990042282019735149658621567631494),(1630,139104932782293),(1631,74357498236005668642668679),(1633,117111478493317),(1634,120410819035289),(1635,9408884439714182652111),(1637,1697925786378240077),(1639,7379382221162167181336),(1640,1004398385019617423),(1641,9408884439714182586569),(1643,12618144951404268347417),(1644,8781695141208057897161),(1645,1477237857550147654),(1648,140754200223945),(1650,9076770979996205965462),(1651,9076870068535266394247),(1652,1878091761571389541),(1655,14130701413602044952646),(1656,6442696732),(1657,309516445619338758067348619332),(1658,74357461301979076927676551),(1660,140204444549345),(1661,9076798002144061571207),(1663,8191327264457945768071),(1664,1148548761964495038),(1669,9150485859658302169097),(1670,9076770979996205637767),(1671,139650795937950),(1672,33249445004552116728627268),(1675,1139547611432919193),(1677,1121531561441304745),(1678,702645111263764504),(1679,8560081976655523029127),(1680,968391031967555785),(1681,118211795853513),(1682,74357129229057803783684231),(1683,972894631594533017),(1684,140754468626620),(1685,1130525566757953671),(1686,711652309847171095),(1687,1148555360645005502),(1691,1612398076529270885),(1694,108202919607636519708975187),(1696,8781695141207319584934),(1697,138554371571901),(1698,139648178307125),(1701,886468440103921425847780302921),(1704,13208337187768711503919),(1705,1153058408100339881),(1714,1035941177416278183),(1717,139646433435701),(1722,4686022490508124356639),(1727,10268442678),(1731,591802740230241978953385951254),(1732,13134550211474074664996),(1733,12617964804669790674951),(1734,1134990677303566391),(1735,138548666663033),(1736,13134644787616005259300),(1737,10536878134),(1738,123153423269941),(1740,83571004325941),(1741,1932095923027591238),(1742,31435650401709160040374280),(1744,1139533859148005463),(1753,1144000075715584085),(1763,1121531562515169449),(1766,8264843990133075779605),(1768,2150170653798176453410861072367660),(1772,136349978918942),(1773,136349710483486),(1775,1117016411035598933),(1776,1116978477884440661),(1780,85770296270902)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d543ec848b12e5 0x26403d80db023a 0x31c06b88b91076 0xd3406289150056) (w 0x15fa063c06b02fe 0x234429880f30d26 0x35c0358915018e 0x1ae062802b01b6)) (q (w 0x264035814302fd 0x2364069879c80d7 0x31e01580db00d6 0x15244738cd3182d) (w 0x25c060808909ea 0x280406387f10f06 0x5ec0b38177025e 0x20b404c806d0676))) (q (q (w 0x169c06288dd110a 0x1b601580db00d6 0x1514206817b0661 0x20b4069806d1396) (w 0x31446e88850132 0x1ae01580db00d6 0x26420c88450789 0x237406987d50bca)) (q (w 0xac06d806b0036 0x122c46e402b818a 0x1b60b387f680d7 0x160a044c16f0fa5) (w 0x1db463140978916 0x2f40bf409994ba 0x1fe40b187d4817b 0x192c32089028183)))) (q (q (q (w 0x1b6093806c818b 0xd02063caed1111 0xd9c32d87e7080a 0x25e04b85e500f6) (w 0x8ac0bf81270211 0x59c3ba8001023a 0x196c04b88e507f6 0x2394239801b08a6)) (q (w 0x34e04b85dd0cb6 0x14640d882bf1749 0x156403e85c7038a 0x2434015817f1a36) (w 0xd9c2b788d3001a 0x1f9c00d89170bca 0x1d0422f8a171256 0x185a06bc89501a6))) (q (q (w 0x117c3e380db917a 0x345c2e385c30c8e 0x2f2084c17f01ae 0xd9c2b788c312d6) (w 0x23642f2882d01a6 0x42406b8885002a 0x67c56440bd812e 0x20b419181670fe2)) (q (w 0x25b41ec80d306ce 0x179405e88e70f2e 0x35c442801511b2 0x280200ac0970212) (w 0x25c00a828f012e 0x129c25c89ee817b 0xd9c00a811d055a 0x156422f85e50c16))))) (q (q (q (q (w 0x1f4a069c0bd00fa 0x34c47b84931a4e 0x764006801508be 0x34e05e8d1b0b8e) (w 0x3102044c4930111 0x54069856f0926 0xd9c093808881af 0x542ba85e501ae)) (q (w 0x49c57688f68113 0x15d40bd88f681af 0x12d415a4109802a 0x253c6318a1d0366) (w 0x164450689570a36 0x4565578258821b 0x1a8408a82951499 0xc8c11f8193021a))) (q (q (w 0x231c444836b0a76 0x371c32585c50b8e 0x35c1b381090f8e 0x15d42bd857d0112) (w 0xac08585630ae6 0x5405e845f0bca 0xf6447b408981a6 0x14c432588c90b5e)) (q (w 0x113453088a91b8e 0x105c20882f30b8e 0x35e05e845f002a 0x14ec2d783d91499) (w 0xa5406b80d50f96 0x1d5c385872d0c22 0x35e05e802b002a 0x1b41fd8d370869)))) (q (q (q (w 0x261c25383670bba 0x283405e845f0bca 0x35c4ab8c63093e 0x17dc2c880d30112) (w 0x31c1b3406d802a 0x1b425684b9057a 0x35c4ab894f18c6 0x17dc2f280d30112)) (q (w 0x1b60bf8591002a 0x52044c55902fd 0x1b400d86890926 0x1b600d806d036a) (w 0x16340ee823905d9 0xd7c2e283130a16 0x6c0bf85551b8e 0x1b401a80150c1a))) (q (q (w 0x25c05e845f142e 0x2f422f840e818f 0x33cc48140d38b8e 0x5406982f302f6) (w 0x31c487853309e2 0x6c03689190646 0x31e05e845f142e 0x22a4062849307a1)) (q (w 0x117c50b806d018e 0x354a00ac015017a 0x5446a8bbb05ba 0x117c50b806d006a) (w 0x560bf8097017a 0xfec1b283a313d9 0x343416e8bea818b 0xfec04b80350df2)))))) (q (q (q (q (q (w 0x182c06289d3186e 0x117c50b806d138e 0x179400a83670036 0x15ac1b3406d817a) (w 0x2f422f85e5002a 0x31d4441401580da 0x127c4d788931112 0x542f0895518fa)) (q (w 0x4741158709021e 0x1fa4649888280db 0x224c0bd8889012f 0x225c00a8c7d135e) (w 0x1c24087817b00da 0x59c4e9811d0456 0x8640a38882817b 0x1cb45ca861c818b))) (q (q (w 0x23bc1ef85910622 0x34e2498894818f 0x285406340d78f8a 0x1fa4256877d19a2) (w 0x7740d78160818f 0x35c06381098056 0x26bc29a843702fe 0x1df425680c5001a)) (q (w 0x224c44688890fd2 0x1b444b80bd0b86 0x43c0b7817702f6 0x5408e822b0e12) (w 0x1c24394816713a6 0x9dc015406d93a6 0x3160b7895c817b 0x31e00a817b11fe)))) (q (q (q (w 0x8bc0e585051a3d 0x164429d817f1052 0x134418c8929057a 0xf6c0b387ff06fa) (w 0x1e340bd88ff11a2 0x43624f8177002a 0x4c31e839b12a5 0x249c207810d09be)) (q (w 0x59c1dd8055018e 0x1ca448a817b00da 0x4346624013802a 0x59c02b83c109be) (w 0x43c0bd8c7d0bc2 0x14ec1888a46818f 0x234426c85730b22 0x249c06381b11252))) (q (q (w 0x31f45ba85e10926 0x1f6c036849f0026 0xf6c394891502de 0x1e340bd88ff11a2) (w 0x4e0878177002a 0x141c063c1cf02fd 0x103c26c8c2d0a06 0x34ac32f8493124e)) (q (w 0x543ed88ff0026 0x1b405e817b02de 0x266c0d882be8027 0x242c0bb810919a2) (w 0x23fc0b387ff001a 0x1784494843702f6 0x444e989af18fa 0x24540bf8015021e))))) (q (q (q (q (w 0x543948013017a 0x9e43d5400d80da 0x2f7a009c02b0023 0x97c17841098502) (w 0x43619c83fb1a46 0x2cf2087c4bb1251 0x78c4a74115848e 0x28344ab8b31158a)) (q (w 0x11fc397872d0eb2 0x15d427885af091e 0x14ec2c883d90bee 0x4a600d88ec824f) (w 0x4be29d85451229 0x24ac487844d1231 0x51e12188868287 0x54e26884d50c29))) (q (q (w 0xeaa0b0c11d1851 0xfd42dc805d00c6 0x255c3a389a50812 0x179c3a786cd0e8a) (w 0x1a340bf41778a8a 0x1af401e82f314f2 0x165c2c886d5111a 0xd34447810b085a)) (q (w 0x12242a2809307b2 0x94c2af403d88fa 0x2dbc28481a50356 0x17342e582f314f2) (w 0x15cc01e418b8c3a 0x24c443834d0316 0x2c0201ec8930a8a 0x5dc02e8063184e)))) (q (q (q (w 0x1fa409e803d07ea 0x584158838909fe 0x1d3436687030e66 0x11f440385e70e9e) (w 0x11c40d1848b0912 0x1394447810b023a 0x24c44383d9069a 0xf644288930a8a)) (q (w 0x15c20b0c34702fd 0x6c37341778056 0x4fe126813e8317 0x1ea0cfc4d719fd) (w 0x14cc34741a5959e 0x6d62f0832e8357 0x712042c4d50109 0x18040ce41c588ba))) (q (q (w 0x7262b2872a833b 0x6b20e5c01b1941 0x28c08841ad8b3a 0x44600184208147) (w 0x8a0e7c2e30669 0x1504679402385c6 0x10ac144831a83b3 0x183c4ca41dd8b9e)) (q (w 0x5fc00284f1030a 0x1b4c1a684f90552 0x1bdc375870d1b12 0xbe403d853707e2) (w 0x78e11c817e800b 0x5fa0e3c1c702fd 0x1c40bf407d80fa 0x1a6034817e80e3))))))) (q (q (q (q (q (q (w 0x5fa0ddc1bb02fd 0x7440bf41cd839a 0x7461b8850c82ff 0x85600d80150f5d) (w 0x8663b6871f0e39 0x23443c68d0b15b9 0x163c1628d008457 0x1afc56b8929093e)) (q (w 0xc8c41d80f715aa 0x164c1e54237928e 0x13d4252850a8473 0x1edc02187a6847f) (w 0x36200800c8487 0xee41cb8c190015 0x1bd42a484f5044a 0x182a112c3370bc6))) (q (q (w 0x107c58c4247883e 0xcec0df80ec849b 0x94e6458c7c81db 0x129427a81a71561) (w 0x96604485f0834f 0x3212fc3151599 0x2faa006c00707f6 0xfec12942818376)) (q (w 0x11c0258c7c84a7 0x74c10f80c68513 0x23fc05e8888843f 0xea421140bd802a) (w 0x64c44d428f884a 0xab64c484788553 0x259c4d48d511ba1 0x17dc2788af70c4a)))) (q (q (q (w 0x16040ca84fc8563 0x656149858115de 0x74a149c9cd0f55 0x6ec02481ed07fe) (w 0x134403089528093 0x222a030c0fb033a 0x2444140fb8012 0xb160048884833b)) (q (w 0xb1e363870d0309 0x178426486b31969 0x13340ee811a85c7 0xb8c35983bd0bb6) (w 0x17841fd8441131a 0x176c20841dd8992 0x12602481cc85c7 0x29e2c380a70a15))) (q (q (w 0x736101820703a5 0x2224441803d0f3d 0x1a45f5403d8bca 0x221404988868407) (w 0x5fc1b8855a85db 0x68c44442f197d6 0xac189c27702de 0xd4a197c03d062b)) (q (w 0xcc618a832f0c42 0xcc4197848b0021 0x5ec6cc4315862a 0x2254300854c8663) (w 0x5d46f443358c86 0x3632198c331066a 0x31e219ac00902f6 0x5ec198833502ea))))) (q (q (q (q (w 0xc541988279062a 0x502198c3c3062b 0xc5419881418056 0x64c0d88bea862b) (w 0x31c02a821e8663 0xc4e0bd831280ab 0x30a2176c93105d9 0x28441e43138626)) (q (w 0xd062458176866b 0x18841a0848b0dad 0x4c44443418626 0x4e18985210682) (w 0x132422481b50981 0x6d618a80130c86 0x12140158093107d 0x6d4189802b05da))) (q (q (w 0x6d40a083c3036b 0xbb605e87aa836b 0x30c404289f30c29 0xcdc4c1807d08a2) (w 0x100c19282ee810b 0xcdc1618b4f097e 0x13a161c4491182 0x9dc197404f8006)) (q (w 0xbbc0428c2885df 0x1ec4204085836a 0x122c05e4085810a 0x30a2042cc29010a) (w 0xb0a042c08502f6 0x15143d242c39306 0xe6c6a1826485df 0xdc4285850d0066)))) (q (q (q (w 0x2a189c4f5094a 0x99218acc51083a 0x1434019839b05a2 0x13d425283710a16) (w 0x9e43108388864b 0xd1e31081770683 0x8a21a9c279028d 0x8a626485df0c76)) (q (w 0x6fc0348113011d 0x6243a3408f8686 0xd9636b817686bf 0x179c3d6835f0f49) (w 0x229c1b28de904f2 0xcd41618229064a 0x214009802b02ea 0x4e0da80030c42))) (q (q (w 0x12a453940858786 0x2140098140836b 0xce22780328027 0x21614f80dd0581) (w 0x1eb20a0c02b0f3d 0x44c69242298056 0x1a4038800a8583 0x54c086843480e3)) (q (w 0xc1fd85e11a46 0x348c30a410d8886 0x3594028843e82a7 0x128400683488587) (w 0x17840098c29088e 0xbcc1b4811a866b 0xc741de83810d4a 0x1e7c22384a1001a)))))) (q (q (q (q (q (w 0xc2f088891106 0x1b34009833504ee 0x2c845ac85e70e9e 0x7431585a88237) (w 0xbc219ac00303c6 0x12e1a48d650096 0x10fc161804705e1 0x226c11442c38096)) (q (w 0x984146819306e2 0x307a1a4c24b1022 0x2742fc826505b6 0xb0c26283490016) (w 0xfec2f085e5066a 0x18840bb8b590026 0x2f541f5805a85b7 0x11c178822f0476))) (q (q (w 0xcfc21f8051009a 0x4c1fd85e10bca 0x20dc524405b96b2 0x13141a4800b013a) (w 0x4c3d582db00b6 0x1d3439987470f4a 0x46c0bb802b0bce 0x772117cb590c42)) (q (w 0x46c11781dd8006 0x8be13d811b8026 0xb6e11783410235 0x1694178c2790f89) (w 0x179419a82c3067f 0x8bc00983fb0bc2 0xcfa161c11b0926 0xfec24982c300b6)))) (q (q (q (w 0x4c11781dd0236 0xb6c639874d0e66 0x8bc0ee811b139a 0x16e08d86b10026) (w 0x4c02d810d1765 0x46e24987c4821b 0x9dc3cf81dd82de 0x3c6ca810d04f6)) (q (w 0xe2a086c05b0026 0x11ec4d7860709ee 0x10d408685ab02a6 0x16c221855119f6) (w 0xc00983fb0bc2 0x13c13b80d680b7 0x30a46ca805b02de 0x2faa06bcc2902f6))) (q (q (w 0xd84114410d80b2 0x3840c98371178e 0x29240bb4153906e 0x54c06b802b0c42) (w 0x1eac2f387470e1a 0x4c310802b02ee 0xd0c01b415381ae 0xffc1d8842f037e)) (q (w 0x20dc14f80e10b4a 0x16c009800307f6 0x9e408d403781ae 0xdc02786d702ef) (w 0xde0a989cd00b6 0x110435982e31319 0x54e00183fb0bc2 0x2c117c1bf197d))))) (q (q (q (q (w 0x31a43038c1d0496 0xdc427a8cc70a1a 0xdc29888a7034e 0x16c5f680d702a6) (w 0xde00983fb0bc2 0x18f4300806101b5 0x30a413b8447112a 0x16e001801307f6)) (q (w 0xd1a030c0d90015 0x774444405b80b6 0x16c3cf80370992 0xda02dc27b04ee) (w 0x147414940d783be 0xdc264801300b6 0x34843d240d781ae 0x4c1fd805b0a3a))) (q (q (w 0xdc26a84d10c2a 0x348406b86b101ae 0x134430a801307f6 0x1fc201bc03709aa) (w 0xdc6b5405b82c6 0x3666d988e681af 0x31d406b84ad1325 0x9dc0d140d79852)) (q (w 0x77668e87a682a7 0x35e1a580d702a5 0x7020a9c037112d 0xf3c27341c18956) (w 0x11a448741df87b2 0x246429d853311aa 0x1ebc29d87a48587 0x14cc09688d085b7)))) (q (q (q (w 0x28a096c915025e 0x1852051c61509ee 0xc2405142e389a6 0x3941298ce508d2) (w 0x2fe464a824f1016 0x6c1fd8833088a 0xa1409240a38bba 0x6a2072c6750d8e)) (q (w 0x16441aa424f8bba 0x35d413a87e884a7 0x58c0b98a99191e 0x312c155861b0bea) (w 0x6c6708a6f091a 0xc5a142ccbd0c8e 0xbe468843098c8e 0x33840b98b670f4a))) (q (q (w 0xc243d684f10a66 0x1e4c155861f0ae6 0x1ebc3d38591091a 0x191c2ee801b050a) (w 0x2322142cbb7197a 0x234c46688830332 0x323c10c86cd0d4a 0x49c3d643098036)) (q (w 0x1ebc3d887b70f4a 0x49e085801b0612 0x1f9c47b85f70121 0x31f418e812711f2) (w 0xc64298850f0226 0x37c12c860b0352 0x3254051849f05e6 0x41c419844517f2)))))))) (q (q (q (q (q (q (q (w 0x18842ee801b07f6 0x245a093c003050a 0x11410c406b80d6 0x9d440342598622) (w 0x49c5db8a590613 0x32b43e24127850a 0xb1c6294285912e 0x123413a8284858f)) (q (w 0x18344ce8afd14de 0x32b405181dc850b 0x28a20eec2850f72 0x2fac2ba870d07b2) (w 0x50c46a82891a1a 0xb0c01a892b121e 0x11cc17981a901be 0x11145fc80a30eea))) (q (q (w 0x6c20283fb1066 0x37e18480a38bba 0x77406f80a314b1 0x28e5b68bb7024e) (w 0x17fc2bc821104b1 0x2dc452a86fb0e06 0x1644273851f14da 0x342c6ce40df8a66)) (q (w 0x33d2093c8d10f1a 0x2444941438bc6 0x130c26382a483bb 0x28c5768b6c8423) (w 0x93e225824e8147 0x1c9a12ccc790f4d 0x2c41ac8c95001a 0x47420c88e307f6)))) (q (q (q (w 0x5ec47f80a303ea 0xc0c06f40b18146 0x5405840df895a 0x1ff41b140a38146) (w 0x7b600181ec8163 0x29c20fac00310b5 0xc1ce42858006 0xa9600188fc8513)) (q (w 0x76a161c0031841 0xc16641db8006 0x41e0018106859b 0x26ba102c0030409) (w 0xc21843098006 0xe00180488623 0x2db2024c33706f5 0x6fc0bf433582f6))) (q (q (w 0xd0600d8c8e867f 0xc5a1a3c1730ef9 0x161c16643498c82 0x14ec2a08904859b) (w 0xd562478bf48697 0xc7424f8cef18c5 0xd662c8843b0872 0x24ba1afcd0b0249)) (q (w 0x24410c85b914ba 0x22c21b0c4a7064e 0x34421b1c327096a 0x94a1b2c391071e) (w 0x12d404843698566 0x335a1b5c5f7064e 0x2661f884b90132 0x366a1b2c39506c9))))) (q (q (q (q (w 0x86604882190b72 0x1b34396839318e1 0xdee1e9871f141a 0x11321c0c025039d) (w 0x19ec3868125060a 0x376a1c4c7070dfa 0x251c4ab88930c9a 0x24a425384e70df6)) (q (w 0x28c47883d916da 0x13c48a438b91a2 0xe2c0b387ff1912 0x28c478892716da) (w 0x4e424e404f91a2 0x19fc1fb815b13aa 0x1cb451c80b90366 0x294c3b783d50e16))) (q (q (w 0x37c37184b30b22 0x245409684f113e2 0xaf403d891b116e 0x7416b82a481bf) (w 0x3240a8413985ba 0x81c0df800b09b2 0x4e40e5817f035e 0x10f422e811d1986)) (q (w 0x2db4493807d0b3e 0x37c02789830146 0x23c45ce843d1216 0x167c02781670ffe) (w 0x37e5b680a3124e 0xb4c2e384db1725 0x18044bb80db0efe 0x139406f8929133a)))) (q (q (q (w 0x13c22e8167087a 0x2db405189270b3e 0x78c0f6404f9126 0x13c0628b6c81b7) (w 0x23c40818dda809f 0x13c44980a316da 0x1860648060809f 0x13e027833511fd)) (q (w 0x249a062c5a10665 0x15bc49540c983ba 0x6c479802d122e 0x142c0f1858c805b) (w 0x323c10a40df83a6 0x15bc3e541518036 0xbb20adc7d50fbe 0x3dc55d4167945a))) (q (q (w 0x124c0ad41af9006 0x13c00d80a3017e 0x279c027801b0dde 0xbfa0adcd450146) (w 0x8b400d856f191e 0x35143df804f0146 0x6be11181ae8367 0x59c0ad81b302cd)) (q (w 0x6ce00a804e82b7 0x9d43ca415b82b6 0x180424f84a90ac2 0x28346a58d2e8397) (w 0x34b437d82cb128e 0x14ec0e58abb09ce 0x5461ec860102a2 0xc8c29d8cab1575)))))) (q (q (q (q (q (w 0x5443cf888d102a 0x8b41ec86010036 0x1efc0ad80a3009e 0x7920a8c1670366) (w 0x124c3db415b8146 0x6ce0a881b304ea 0x34a0e5c0150f3d 0x2bfa069c1510366)) (q (w 0x1e4a0a8c0650152 0x34c62581b3802a 0x1ee2069c167009e 0x191c4d041e5802a) (w 0x26c41854207809e 0x88e2f585c30b8e 0x9d444a87e3040d 0x82103c04f069a))) (q (q (w 0x22403d834d12de 0x543d84021809e 0xb5e00a87b6854b 0x56c103804f0042) (w 0x543d6402181a6 0x56e00a87a681a7 0x13a010c4930041 0x840d9cc4b0366)) (q (w 0x28c534402182ce 0x81e56382c482cf 0x225c45a84b908d9 0x22342728457142e) (w 0x30c44242dd8036 0x13c13a888305ba 0x81a17fc02102ce 0x28c3f3822d007e)))) (q (q (q (w 0x1ea201fc04f09ca 0x654592420786ce 0xdac5fe84af0936 0x17dc069809109e2) (w 0x31242f981e5083e 0xc8c14a82a50216 0x115c10a80a3040e 0x5b46964195809e)) (q (w 0xb6c3258194852b 0x13c00a87a50036 0x13c00a879f04b2 0xfe01082ff007e) (w 0x16444ab8271129d 0x255c6238b50832b 0x88a138c591141a 0xc1c02742238112))) (q (q (w 0x860d98021007e 0xb7a01fc22d11e5 0x4e407b84ff0d6a 0x24640b184a70ff2) (w 0xf641558cad0c8e 0x23e44658917042a 0xe120d9c03f0036 0xfc2b788b50972)) (q (w 0x17d454c851e845b 0xaac323861b02e6 0x8b446388d3094e 0x58c0d7422d807e) (w 0x8b448181e511aa 0x20020d7c1b3007e 0x1f9c16b88d30c6a 0x6cc0d78cad02c6))))) (q (q (q (q (w 0x28c027803f0042 0x191c32882d6835f 0x13c0d7845b03ee 0x6bc537815a835f) (w 0x28c027803f00f6 0x6442e880a4835f 0x29622d830d06ea 0x31c41fc801f0ca5)) (q (w 0x10451e892d0d0e 0xec37d86ff128e 0x14ec1918a4109ce 0x55400b403b87b2) (w 0x1040aa86788083 0x95c22b86450446 0x6bc02780010042 0x6bc16280008083))) (q (q (w 0x13c01f807b0082 0x9d41a340018146 0x2f843b6870314e6 0xd045168591094e) (w 0x59c02780010042 0x84c41c81c88083 0x1d643998b310b6a 0x1e437e87010e1a)) (q (w 0x12a41ec84e714da 0x14c4465857501ee 0x17b423989050ff2 0x24640c5834902c6) (w 0x55600d88f917ae 0x820c5c1630fdd 0x59c25487e902c6 0xec55d419184ea)))) (q (q (q (w 0x6445c482750077 0x40b3804102aa 0xe220d7c04f0042 0x1b5419480ad0d72) (w 0x2ad4371847f06ee 0x3dc24788c909ce 0x23340c585d90692 0x2e2420281af11aa)) (q (w 0x59c02081550322 0x2b602780210002 0x2b407bc1731531 0x20c46a240ad8042) (w 0x2920aac089023a 0x116c04480cd062a 0x1040aa80ac814b 0xea020ca2d009e))) (q (q (w 0x8e201dcabb01fa 0x2b629d81ab139e 0x12a40278015055d 0x104051820705da) (w 0x40c55d40cd8042 0x1ebc0b187950f3e 0x117c4b781038036 0x81c2028021009e)) (q (w 0x334051804105da 0x13c448481d882ab 0x79406a824d01a6 0x854191856f0206) (w 0x35400a87a481ab 0x41038021009e 0x334051804105da 0x6640e5401582aa))))))) (q (q (q (q (q (q (w 0x34c23985d903ca 0xd3402082a5042a 0x43068015014a 0x5d4066804f0042) (w 0x17641a440158042 0x28e245815a8083 0x59c00a870514dd 0x2b8419388b0814b)) (q (w 0x17dc1f88495176a 0x2960528a2c819b 0x13c00080150145 0x840ba80a505da) (w 0x14dc0328b068003 0x1dcc19184f105f2 0x318a00ac7d50fa6 0x9dc000402186aa))) (q (q (w 0x18c01283f4809f 0x1e7c13d80008147 0x135c16040a5809e 0x35616288e481a7) (w 0x11628a80450a2d 0x36a081c2eb11e5 0xb2c26740db803a 0x243db41558c86)) (q (w 0x54c44341678f3e 0x23a401b890282a7 0x6466d089008317 0x1a420a3c1471129) (w 0x12442408bf50792 0x275435383d68333 0x6ce4c18d40835f 0x23620e5c10311d1)))) (q (q (q (w 0x27c1f041d981aa 0x25e20fbc9831182 0x1ec46142078b7a 0x6744634213918a) (w 0x28402180d4833b 0xb8a111c7a30396 0x4c473422d89ae 0x9365ee85108473)) (q (w 0x76a12bc48f168d 0x3c4424275897e 0xcdc13a427b910e 0x132c22489831182) (w 0x90e03d824284eb 0x9b4112840307cd 0x2112c4490bc6 0x5ec052426d9082))) (q (q (w 0xa2a0bdc0011b2a 0x5bc052428b84ee 0x1f14249817a82df 0x10c44a804f02de) (w 0x5ee136804f0002 0x201a136c277028d 0xa2c306817b009e 0x4136817b0002)) (q (w 0xfec0e2806c82f7 0x5bc3e2848d110a 0x13c052845100fa 0x184208406d82f6) (w 0x35c22383fb001a 0x40bd80a500da 0x602780a51afe 0x2ce4005400d8056))))) (q (q (q (q (w 0xe6c6a180df1022 0x129411f81a703a2 0x41b885e309ea 0x1860068d8e809f) (w 0xadc65381990d29 0x1d144ab85910256 0x1d34399874f0e06 0x1294117406d87b2)) (q (w 0x2960dd810c80fb 0x31a06bc01d03d9 0x179a086c1bf1672 0x42c3d7816f80da) (w 0x1ee437487930f62 0x1e942a2879f006e 0x131403e800108d2 0xdc4132844f0cc6))) (q (q (w 0x59c3d58001054e 0x224203ec061001a 0x29b45f5849f008e 0x7b42b9801d0376) (w 0x173c3318ca316e6 0xdc4153825d0492 0x15141fd80478002 0x204413280e30016)) (q (w 0x11a444183d9054e 0x339a0bdc00106e2 0x163c2c8888d094a 0x2c594888902f6) (w 0x198c12e80e30b9e 0xa9c4088265089e 0x1f413c837102a6 0x1f600080610086)))) (q (q (q (w 0x1f43d48279028d 0x18600680610086 0x26ca03ec0e304bd 0x11a0bdcb23059a) (w 0x4bc4bb89290b22 0x23441ec83fb122a 0x99407188b908d2 0xdc41538263048e)) (q (w 0x2b4c23940478002 0x420f8371061a 0x1840238926838b 0x8be0ee88fe808f) (w 0x11e0308927008e 0x4232856f11a1 0x184289804711e2 0x98e0308927045e))) (q (q (w 0x2044331810d1171 0x8fc0d38b7905a2 0x249c27a8371094a 0x5ea086c00100c2) (w 0x249c4ce82a70cc6 0x12a43ff80011252 0x22dc1b8803b093e 0x23c448a826311a2)) (q (w 0x3408680470f6a 0x8bc000806108ca 0xfa023c061124e 0x1f9c12381c50dba) (w 0x186023801b122e 0x1844958041008d 0xa9c3318a948083 0xdc420f80618002)))))) (q (q (q (q (q (w 0x10600080470082 0x11e00082fb0f51 0x812086c44f0a15 0x2f740908455013e) (w 0x18fa04fc001061a 0xb4406f86631672 0x129411f81d10736 0x2c44525412189ea)) (q (w 0x14320bdc0010056 0x1834252823f02d2 0x5a600083710082 0x1cf20b7c10b02dd) (w 0x97c17a824b0032 0x11041fd828704c2 0x7414440198002 0x1c9432f866317d6))) (q (q (w 0x8440d3c00119f6 0x110400c84c5038b 0xbbc3d7816f0f56 0xfec23487a5009e) (w 0x1e4c3d880410c1a 0x660008371106e 0xdc4020860d0241 0x9c43a241218002)) (q (w 0x27c3d2816f8bce 0x1ebc0c384930f56 0x1e4c00c87a90242 0x343da8371106e) (w 0x1e9200cc0010082 0x336c05a4205813e 0x31c425b835b003e 0x2d9c3a586cd090e)))) (q (q (q (w 0x5f414a874f0f2a 0x27c19185e702da 0x1e4c52487ab040a 0x1ea441b87af030e) (w 0x1ee401b83710242 0x6400687b10f6a 0x42c020840509f2 0x2cc32e40198002)) (q (w 0xff200fc0ab06ee 0x441b409f8496 0xe6402a836e816b 0x1f6000807c80ab) (w 0x48627282bd12fd 0x37a04fc001013d 0x4441cd86631672 0x129411f816903a2))) (q (q (w 0x27c020860d09ea 0x22e206fc00106e2 0x23fa088c07d038a 0x4420b4c7db0926) (w 0x1041fd81690882 0x9e41b8809f016a 0x992088c0010032 0x1b1405482370546)) (q (w 0x342c11583dd15fe 0x5b40be87ff0f1a 0x2344191849311fe 0x23c407e81698002) (w 0x4bc48a87db0222 0x23441b880df016a 0x10400c827908ca 0x343cf40198002))))) (q (q (q (q (w 0x69a0c3c0190223 0x13c005888d0db6 0x124c444844100fa 0xfec2f3874512ae) (w 0x1043068153110e 0xdc405a87c5013e 0x1542c6404f8002 0x9342d68315039a)) (q (w 0x104306830d17ba 0x1560008371013e 0x22341918779101d 0x220c249888901be) (w 0x179c3a786cd00aa 0x10405a87c5009e 0x61c00c800106e2 0x10402a832c8083))) (q (q (w 0x6444940418032 0xa6c00140198082 0x17c42f9866305b2 0x7400140418002) (w 0x104029829b0512 0x107c04f829d0016 0xe000801906e2 0x87a00cc00100cd)) (q (w 0x1ee2027c00b00e6 0x2962029c0010056 0x6ec06340558006 0x90418a800b03da) (w 0x113c1258249014e 0x2f7402a82a704ba 0x1e6202ac00106e2 0xa7c010825d16e6)))) (q (q (q (w 0x329c3c986950ae6 0x255c3998c45056e 0x1d342c8806d0256 0xf642f387af0e8a) (w 0x1543d282ef064a 0x14c0a0810b06e2 0xc00687b10026 0xac3da40218002)) (q (w 0x432010c0010042 0xdc40e98201039a 0x9e4010402b8002 0x6840b1880080ab) (w 0x7e44ea40678916 0x74c01580d680e7 0x21412e8c510492 0x45ee8371053e))) (q (q (w 0x47401e81a30057 0xc02a84e50042 0x238c0158722807b 0x49a02ac03d0006) (w 0x10ec24f831d02e6 0x11c4042811319f6 0x1ec47884e5023a 0xc94097866311c6)) (q (w 0x9742ea88d10006 0x41b88927054e 0x24a418187ff0e46 0xa9c1928977122a) (w 0x23441ec88930042 0xc471892700aa 0x238c2458001007a 0x992010c003007a))))))))) (q (q (q (q (q (q (q (q (w 0x107c00080030066 0xfa019c00106e2 0xac0d0403d80f6 0xc20f837100c2) (w 0xa7a02ac0210002 0x1840d0407d8002 0x107c1b8803300fa 0x1f52030c0010006)) (q (w 0x15403040a78926 0x14840d040218042 0x200202ac00101b2 0x9f2030c78f02d6) (w 0x412e40c78002 0x36600083b081af 0x99206fc0010545 0x4070410d8002))) (q (q (w 0x33e00080ce81c3 0x92a071c00101c5 0x40cd41278002 0x61e00082488283) (w 0xa9a0cdc00104b5 0x414441a78002 0x736000844e838b 0x137209ec0010279)) (q (w 0x427141d18002 0x80600083ec83a7 0xcf2102c0010a41 0x429342118002) (w 0x8be000852a843f 0x153a11bc0010a99 0x42b3423f8002 0x92600085aa848f)))) (q (q (q (w 0x198a125c0010b65 0x42b8424d8002 0x976000866c84b7 0xa6212fc0010d51) (w 0x40b242618002 0x98e00086ec82cb 0xa82120c0010481 0x41c642658002)) (q (w 0x9de00086e884db 0x131213ec0011021 0x42fc42898002 0xa5600088168517) (w 0x1a6214cc0010f31 0x4018429b8002 0x37600080dc8063 0x18220c4c0010311))) (q (q (w 0x4143429d8002 0xa7e0008370850f 0x10ba05bc001016d 0x418d42a18002) (w 0x276000809c8547 0xe0a152c00107fd 0x412a42a78002 0x1fe000807e84ab)) (q (w 0x8a2155c0010625 0x402542298002 0x600080848097 0x9545ee8821009d) (w 0x31441b9404f853e 0x9341048ad2810b 0xabe03e80d884ab 0x23fa160c02105d9))))) (q (q (q (q (w 0x90407342c5949e 0x906001802b17ba 0x904019827911fd 0x73408680d7024e) (w 0x474010829f034e 0x90601089010582 0xb14160c2790581 0x1f450242c58042)) (q (w 0xb1416088ff0066 0x904001802111b2 0x90613c82ec8067 0xc23581650351) (w 0x2812162c41f053e 0xb0447f82c50056 0x6043a080bd11b2 0xce00180330042))) (q (q (w 0x2f601980090531 0x2f4001802b04b1 0x27ba027c033009e 0x255c4a78181857a) (w 0x343d785e70e8a 0x13c05e802116b2 0xb0600687b4809f 0x13e019824f009e)) (q (w 0x183402782250555 0xcc3108003017a 0x24493404f84f2 0x2f6019824f009e) (w 0x3ae5da82e901d5 0x13c4718ddf0179 0x13e019824f0006 0x234a05ec7e7124d)))) (q (q (q (w 0x343d3419d833a 0x238a162c003044b 0x2bb448a42cb95da 0x9343228208859b) (w 0x6a42f985c515a6 0x230c4718bdd08c2 0x952104c29f0006 0x2f7414f81a90b8a)) (q (w 0x1d0401e859e8353 0x6a623081a884ab 0x23c2094c12911e1 0xb12168c04704f2) (w 0xb1616882c10142 0xac16bc49905c1 0x9e410488d104aa 0xc5a015c003058a))) (q (q (w 0x6a40b2c1650c96 0x82412a860d0353 0xa7c01585e5083e 0xae02780330006) (w 0x4bc471816f11b9 0x1b5435680c682df 0x42c45a84af092a 0x24542fb83f106c6)) (q (w 0xaac0b780a11236 0xac0048741069a 0xcc02782d10006 0x40d88202818f) (w 0x30c3e0823b05c2 0x1b1406380fd0456 0x28448a832304e2 0x1d04155812f02de)))))) (q (q (q (q (q (w 0x13c00182d10012 0xcc14f802b069a 0x420f81648003 0xcc015834d053e) (w 0x8e447140018006 0x13e0c588fe8057 0x28600980a11205 0x14e009827900a5)) (q (w 0x14c0048ddf0179 0x40158021009e 0x5d416b40098006 0x1064050807b11fe) (w 0x84001802b0012 0x8840d440098002 0x107c019824f19f2 0x4001829f0012))) (q (q (w 0x18c42d182848003 0x364a004c62b0c66 0x91a019c0010042 0x22540d380d70b9e) (w 0x222401987c50932 0xc442829f0042 0xae45ef40018002 0x110c07c800a8007)) (q (w 0x67c3e140218492 0x348c06782890042 0x82019c6af0886 0x1abc69180cf045a) (w 0x33c071800a8043 0x139c4c8839e809f 0xaf44fc8b2c80a7 0xa640b18795095a)))) (q (q (q (w 0x400682770222 0x40d381d68143 0x2dd412682a5018f 0x69c13e830918fa) (w 0xefc01440cf8492 0x181469584df03da 0x2faa014c0c70c06 0x187a097c1e3054a)) (q (w 0x69c310802905aa 0x840144165825e 0x33c028812f009a 0x9f418a82490016) (w 0x162c0b24029834e 0xa4028804d1a1e 0x348c18a800b019e 0x9f431082490886))) (q (q (w 0x1e92026c001034e 0x1e54256804d18ea 0x5ac3b8404d801a 0x1d3c381800d187e) (w 0x27408640518bce 0xa240b7c00b02cb 0x50c3d7418b84fa 0x179c028806d093e)) (q (w 0x13401981190f4a 0xa640d3818b0222 0x1e4c1fd87b10216 0x124c000800d0142) (w 0x343d380a10f26 0xa0c10e808c8067 0x5743148c4f14e6 0x1d3c33f89570e06))))) (q (q (q (q (w 0x22b425687510e8a 0x222c44787e90f8a 0xe407782b304f2 0x348c00580cf0052) (w 0x42c31082490886 0x40d3827d04ee 0x13413c8096809b 0xe9c195404d8db2)) (q (w 0x592028c4f1103a 0xca036c00b01c6 0x16440db408d84f2 0xe40a1888d0256) (w 0x43a28a0d1116 0x2c071822e812f 0x1c0c0cc868b012e 0x31d41ec874f093e))) (q (q (w 0x1f1444188ab10fe 0x69c13b802104fa 0x234445888f112a 0xcc1fd810b009a) (w 0x3740b7404d8002 0xcc02681e0811b 0x5cc61f877c809b 0x220c43f874f0e06)) (q (w 0x1fa43e284ad043e 0x124c00082791116 0x25c0b182f0812f 0x2860f4887e812f) (w 0x1340f08493012d 0x38415740338066 0x1b613e806c809b 0xce00680330525)))) (q (q (q (w 0x342c881b30f5d 0xb3c40240978b1e 0x97415040cf8b36 0x1ebc0df898319b2) (w 0x6c41398101019e 0x163c2db81e7012e 0x2e0450886271542 0x29ec3868a0d12ae)) (q (w 0x179c3a887470e8a 0x12b43d882290216 0x1e4c03e834d057a 0x344fc8001001a) (w 0x189a04bc48d0002 0x1c344ab81a709e6 0xbe43a387450532 0x4643d285e70916))) (q (q (w 0x3425682bd012e 0x5fa04bc0010452 0x3b40df858f161a 0x58c68e40cf9306) (w 0xcc00680970f2a 0x33e62880ce812f 0xcfa04bc279012d 0x1df4446823b1306)) (q (w 0x1c0c5758a0b00a2 0x1d143a78a0d12ae 0x23445188ad0072 0x69c447834d062a) (w 0x98c256888b0216 0x101419740518002 0x3740288aaa81bb 0x68a028cc050fd2))))))) (q (q (q (q (q (q (w 0x101404b805102c6 0x84407340338066 0x340c3813f016e 0xcc0084051834e) (w 0x460198889001a 0x221c0088279008d 0x2740c140118022 0x2d410f81d302ae)) (q (w 0x4d424588e301c2 0x343da80f5192e 0x1a5a019c00100fa 0x376204bc2970522) (w 0x23fc493895d0066 0xce00888f11126 0x2de0d382d50c35 0x37650581730f19))) (q (q (w 0x313c4f88217164d 0x19fc4ab827302ba 0x37438386fb14f6 0x246c45b80f5057a) (w 0x376401c800d0f6a 0x23413b889311c6 0x38e2dd81a704c6 0x38c073c4ad1bb1)) (q (w 0x38e019801111fe 0x189c3b6870301b9 0x23fc06ecdd9057a 0x23fc07180e71126) (w 0x17d411b40e38022 0x1e3402f865881cf 0x21c1bb865d05e6 0x4dc0a4895706da)))) (q (q (q (w 0xedc0c984810922 0x189c06d83a10152 0xa8c69580d7061e 0x17d43018605178a) (w 0xa468780b70b9e 0x110c6918c510672 0x1f6c48d88b70c42 0x1b401c88ff095a)) (q (w 0x343da80f5034e 0xa63ff8893057a 0x255c27781230399 0xd0c0df852f0e1a) (w 0x245437e86fb0bc6 0x704029858f0b32 0xf64087830309fe 0xaf401488d101e6))) (q (q (w 0x22dc310806d1126 0x1ffc25681a71216 0x238a014c00111fe 0x23fc0148087891a) (w 0x165c03940298fb6 0x15cc53684fd0b32 0x17f4279861d05ee 0x1bf438685f50b6e)) (q (w 0xf6427387010e66 0x9ac054835e80e7 0x23c0df852f0542 0x24542c785e30686) (w 0x1cc313851f0c46 0x1c1c37d867b12ae 0x246c45b84e700a6 0x8446883d91216))))) (q (q (q (q (w 0x492039c00100da 0x2834078881d06a2 0x1cb40548bf70cf6 0x2f1c17b82fd0e72) (w 0x15cc6168d110b5e 0x13c41ec85f50c3a 0x10fa047c0010b22 0x170c06d80d30096)) (q (w 0x15cc353861d04fe 0x12e0a18113034e 0x1cb4506826916a5 0x6b402585af04a6) (w 0x50c48a8591011e 0x1cc24f84a30956 0x1c46880f307b2 0x22dc1fd806d0042))) (q (q (w 0x1ed40d3890b1236 0x21c0008893001a 0xcc47888ff0052 0x1e00880e30fb6) (w 0x143a008c0011115 0x2fe2010c3190226 0x122c461802981c2 0xc0c02d403391a6)) (q (w 0xa62025c885105a 0x40de40738916 0x1ff45ef81ae810f 0x28344ab8737164a) (w 0x1b1436684a30956 0x1e3c0328c53147e 0x34440b585770af2 0x122c17c891f1002)))) (q (q (q (w 0xf64181808709e2 0x1ac08588070b22 0xf64014804b00e6 0x179400d80330696) (w 0xa6000800702c2 0x44c63e831d03bd 0x13c17983190a1e 0x17745fc8c951066)) (q (w 0x127c22283fb0c42 0x14c455f8001020e 0xa400381610c16 0x13a014c0290342) (w 0x20cc08383590042 0xfec2228bf9192a 0x8600085dd0c42 0x6345e682b51111))) (q (q (w 0xe1c3708c63129e 0x1cbc3b3864f1a22 0x23640c482f90906 0x16442fb83650042) (w 0x231c29b84f10aea 0x229447d88f90fce 0x58400d802911ee 0xc0a010c001000e)) (q (w 0x232c0b187ef01ee 0xa644183cd0036 0x4e42b9836905bd 0x69c11f861f0bea) (w 0x295a019c3d90c8e 0x12b415e84ff01ce 0x6c019888d0ff2 0x8da019c3d90c8e)))))) (q (q (q (q (q (w 0xa94025c0d70b9e 0x14406d82df03ea 0x32f432381a702c6 0xa6019802880a3) (w 0x1e1a019ca9118a5 0x187c0b98573058e 0xbe400687ab034e 0xfca035c00111ee)) (q (w 0x1740318c8d092e 0x2ec61e86f10e32 0x186c2e780d70326 0x3d403587d11b9a) (w 0x22243fa84f105f2 0x23e40ce87ab11b2 0x14401488f711f6 0x191c65e8a950a62))) (q (q (w 0x584010860d034e 0x34003801b0bba 0x643e740218002 0x1bc23984930b8e) (w 0xfc24588d7118a 0x1c3456c80b48053 0x16bc249872f0f9e 0x122c46b802907b2)) (q (w 0x23a429985910aea 0x8401f812911d6 0x1e00080070bca 0x249a010c2430f69) (w 0x51c44940298536 0x384105804c807f 0x242c34e890c80bb 0x195406540638002)))) (q (q (q (w 0x1e2c24789d50266 0x86c2b28ba108fe 0x63c3ac894712ae 0x1d1c3a28c9d165a) (w 0x129c4e488ad0a7e 0x42ba85f70c1a 0x15bc446406b9126 0x1ce299821880df)) (q (w 0x17cc04482a70f49 0x21e20285e512de 0x1c6c5a983311b11 0x129c2798adf0ed2) (w 0x12cc38585330b22 0x8c1828124811f 0x1e3435c823b011e 0x31442488a730daa))) (q (q (w 0x12cc46886730df6 0x129c2b7853306c2 0x22dc0d3806d080a 0x1f6c07e84811236) (w 0x31a011c04304ee 0x34406d83790c0a 0x3144076817f025e 0x23e0df86211306)) (q (w 0x108c05182fd1345 0x1c344a38a3d05ca 0x139c37e86fb0dfe 0x23c46883d901e6) (w 0x129c07e8023122a 0x10c48d81a700da 0x18c014803f0002 0x3400384190042))))) (q (q (q (q (w 0x191c2b780868043 0xdca011c299042a 0x2240ea831d0b82 0xb4469878f00e6) (w 0x15bc20c8621121a 0xb600084a714e6 0xb7c02b822704c9 0x45c0d8831d17d6)) (q (w 0xafc039823b00e2 0x2a1c464878102b2 0x1b413e8b5708e6 0x29cc01681a70c8e) (w 0x10642b784b30df6 0x8c07e800d094e 0x28c103402d8002 0x28f417284230576))) (q (q (w 0x1bfc3868947143e 0x139c02986fd0df6 0x232c29883d900f2 0x1f542398a950902) (w 0x69c323827716ae 0xb448b89051222 0x6c253810b01fa 0x220a011c0010046)) (q (w 0x191c5ab802d88e6 0x8c0378895034e 0x8600380210036 0x1d144ab817b0221) (w 0x343da8229115a 0x3743ed40238002 0x17dc25382790926 0xfe00380210046)))) (q (q (q (w 0xfc008c06b0021 0x8e01080070046 0xf1c044808500d9 0x25bc3d2828d063a) (w 0x57c29980910d06 0x8a410a85750ade 0x17942fb8405094e 0x1343e9403f8002)) (q (w 0x232423984930b92 0x400d89050ade 0xebc0f9823480a7 0x6b4341852307be) (w 0x1f54031c15f0a66 0x42c2fb84a70fae 0x12cc057406b8aea 0x252c4c884fe80df))) (q (q (w 0x1bc46587f907b2 0x64c125847302c6 0x1ac03e80b501c2 0x6c02985750926) (w 0xfe006803f01fa 0x2234125856f0059 0x1f1400d807d01c2 0x84011803f0926)) (q (w 0xd4c3a04021800e 0x3403d87a70832 0x84c0448a948047 0x20b4323856f16ae) (w 0x1d040d3802311c6 0x84003841900f6 0x18340068a588047 0x1c1413c88e2805b)))))))) (q (q (q (q (q (q (w 0x84011802d0022 0x41334011800e 0x237c03188dc805b 0x17dc253810b0e0a) (w 0x6c3f6802d0aea 0x1c01080230022 0x21244c4865c8023 0xe43668a5d06ee)) (q (w 0x12d4257871f06f6 0x22d407f832300da 0x2d5c2f7845b118e 0x16442998961034e) (w 0x23fc00d88f909e2 0xbb447b81911202 0x4447d88a5000e 0x4412040218002))) (q (q (w 0x270a011c0111112 0x104c5a9894f0836 0x17dc5068957032a 0x14cc2c884f10042) (w 0x8c47f801b11f2 0x4417680fd11ee 0x1492016c001000e 0x64c05a87d1090e)) (q (w 0x2e843f280b906ca 0xb43ab870b0e5a 0x17dc47d88a5035a 0x84003836b0aea) (w 0x23e4299859109e2 0x23dc01188ff0036 0x4444480010022 0x8e29f80928043)))) (q (q (q (w 0x1ec2fb83f101d1 0x23e4299859109e2 0x236401188ff0036 0x4447b80070042) (w 0x2e4066402d8002 0x6b4016870b0e5a 0xfc447d88a50372 0x1644278807b0bee)) (q (w 0x23fc00d88f90a66 0x1c01088d90046 0x2224000801111ee 0x411440078022) (w 0x1ea2008c0010e1e 0x1da010c26d02e2 0x8045f8402381be 0x32540ed402d87f6))) (q (q (w 0xfe22083fb0996 0x2eac16187250979 0xa6111802880a7 0x1e52031c41909ca) (w 0x343c9406b801a 0x1ce00687b080df 0x1de3f880050ff1 0x139403181dd0179)) (q (w 0x407d890c80f3 0x9ec2208016810b 0x69c08184e503b2 0x5e00088950c92) (w 0x232043c5911011 0xd3a046c07d027a 0x14c29684c70542 0xcdc0fb8049062a))))) (q (q (q (q (w 0x18842f1898304ea 0x2212024c0070892 0x7a43e2818904da 0x1c57682c080a7) (w 0x4576890a811f 0xbcc09083a48123 0x24e003809103d6 0x1ccc05c82b70161)) (q (w 0x32743868a0d12ae 0x17dc3a387450e9a 0x14cc27885910aea 0x1ffc07c808c815f) (w 0x253c63182bd093e 0x236003844915da 0x2e8420381b904c1 0x1d64399844d0172))) (q (q (w 0x2343b3876b0e1a 0x164448d84990fb6 0x24429981ad09e2 0x2bb404982cb0bee) (w 0xadc075408d800e 0x193c39787670ebe 0xbe40c484830e22 0xb2c04688d1030a)) (q (w 0x164429981ad0126 0x246c04885750bee 0x3782046c00715da 0x3c02482cb00fa) (w 0xeca049c00715da 0xc3c17987670296 0xaf407a81eb126e 0x2fc43ed87ff093e)))) (q (q (q (w 0x11041368201007e 0x15d42fb800707f6 0x3cc2f18893023a 0x221a058c00111a2) (w 0x2de1ee8253057a 0x83c2fa8bc913f5 0x7c40018045022a 0x13942c884f1010e)) (q (w 0xe00386490a7e 0x1240ce8a791025 0x1b343998003111a 0x1d343868a0d12ae) (w 0x179c3a387450e9e 0x5c0b681a70fd2 0x21429f84e5112a 0x340b38279111e))) (q (q (w 0x322001c001000e 0x139400180bd1242 0x13940c04003800e 0x2bc2f34017800e) (w 0x9e40398539069a 0x113440e8ccf0006 0x1d9c3b4870d0e36 0x9e400b8253129e)) (q (w 0xc2ba800d0bee 0x42415840178a72 0x28344ab8ba10906 0x1d1466587590196) (w 0x14e42c885e70e8e 0x2843e2404589e2 0x221413d826d1106 0x1c00b888f008a)))))) (q (q (q (q (w 0x5e008810b0006 0x3c024807d04b1 0x1160068003000e 0x19fc1d980ef03fd) (w 0x2c3b7876706ba 0x7ac018893705e6 0x2fc4035849f057a 0x1104100803f00de)) (q (w 0x15d4003802107f6 0x1d22010c5e30006 0x1e9401082250312 0xc13c87af008a) (w 0x4429f8017001a 0x9ec03e8de88043 0x3400180070092 0x5e00b8021111a))) (q (q (w 0x220c63980530e8d 0x44010888f002e 0x5e00180070216 0x24c0588ddf0595) (w 0x2bb4449808d059a 0x244047811d0216 0xe0038003002e 0x5e0018835008d)) (q (w 0x1fcc0be80b70f09 0xc1c299816d118a 0x17dc00b88f10252 0xc47581cb0aea) (w 0xe000800709ca 0x17940018063000d 0x7a45888cf0802f 0x1c27280730222)))) (q (w 0x255c08580170006 0x1f2400140218e8a 0x8601085e6807f 0x179c0f481750f89) (w 0x42c00b800704f2 0x14fc01080110a7e 0x178022 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229),(1,1040470),(2,3800484190580992712726),(3,1835135),(4,9445881518899704086700),(5,9798992004),(6,153),(7,123709488275657),(8,991332),(9,17114497145),(10,38219929654486781498274465198157037593),(11,8523817066),(12,118761551708317),(13,2040039),(14,1450159),(15,2150158270771006118225883240243206),(17,1153061154396151966),(19,130868728892618215167950853),(20,1117010363654545504),(21,136353669955668),(22,74357129233564152592842904),(23,108313439240333),(24,14497259653),(25,13171443683126604406801),(26,139649050722388),(27,17114521721),(29,31133418946813199529820185),(30,136903559970901),(31,4686036000204675866653),(32,1121523865060933767),(33,139102516093015),(35,14362001432),(37,140754468438180),(38,14295646365),(39,14295408774),(40,139104932782239),(42,116558702559329),(45,116558769324062),(46,14497259677),(48,138546786844688),(51,1135023660840165406),(52,9731907719),(53,10603446296),(54,14295728262),(55,10469212184),(56,9799082121),(57,876568),(58,117658347577367),(59,569516496969340540488094302230),(60,136354542354519),(61,8322211925),(62,1548445),(63,117111143039124),(68,16712016073),(69,544994933439070225),(75,15089999660526044823581),(76,38388006922701499764301849),(77,1072080858845255452864521863187),(78,1351813),(79,14295531667),(81,99135754568056222425227269),(82,792729752691597321),(83,1035913684591624289),(86,3984960646214058631241),(90,14295531677),(94,138546787582048),(95,963856090553655382),(96,126450682544156),(97,5839167517),(98,9408884439712907468966),(100,136354542354552),(103,13577844080274131714128),(106,123709286219860),(107,12617924772),(108,12617924756),(109,1523889),(111,1548461),(112,14295474325),(114,566270736820539299066153467803583463456776),(121,1117018059967373385),(130,12617996332615961337863),(133,67),(134,12617810068),(136,442392),(139,117658348617879),(141,85770296369206),(143,126458937524254),(147,1466515),(150,1117019165720248425),(151,11611193480),(152,13245041498340280549398),(156,2072753),(157,1711436586065633340),(160,160531650748420),(162,65893393982524857099894924),(168,368937566730161155329392558097),(169,69277353426998),(170,140203706294431),(173,136903425425432),(175,4686036001307275018300),(176,16711868617),(180,337593342012090274932797475469694215594006),(187,702630269467500569),(188,7822320286348798533641),(191,127555161342088),(194,13134568225872584286281),(195,1532083),(205,12684927125),(208,138552693456993),(210,572004987136565279),(211,2072765),(213,1612345298226176079),(218,1585320400987086865),(221,11745419399),(222,1135032457134612565),(223,15503515783),(225,1026906485336866913),(226,1548462),(227,15637815461),(228,38085258954455229361668140),(229,117656066457686),(231,262470492258846274375459053572),(232,77078356169944826304340088),(233,118211795779741),(236,116556554829908),(242,139654687866904),(246,12483674284),(252,1657381842846064677),(253,1860091657988317287),(254,130870204740245898366582796),(256,14497259667),(258,2089213),(262,255046177048793809618980880415),(266,16710942744),(271,118211795820701),(274,14227767320),(276,15301640216),(277,812163626551371781150496833561),(285,1450129),(294,16577429668),(296,1143983581094928469),(299,15053106172381041901634),(301,83571340443672),(303,17181941908),(320,792729752691605639),(323,16577233044),(325,16845668500),(327,1540278906820091926),(330,14161313940),(333,138552827412601),(334,1148553160078016699),(337,16845865108),(338,1417381),(340,15385327720138739064892),(342,983027758150590121552694681609),(352,16643981336),(366,9187491975727342493750),(370,7221384601927126756510013545693188),(371,572013783363952671),(374,15033171992),(387,16711950537),(392,77380661420849018443350188),(394,13490077833),(396,1026932878649892996),(418,9408884439712303276198),(421,126459138875465),(427,1032507282617245916112880443452),(431,693321382779975274754878914580),(443,15053020595190753755202),(447,1711436585125773371),(448,262470492258846274375459053605),(473,126035128867289459990233148),(500,140204444491989),(550,1603350193733673028),(566,6442893342),(569,136905708183753),(571,1026906485336866901),(572,14647043593583743614985),(600,1540281106178498585),(635,15436906723),(647,1144037465621373086),(688,1148555360644874399),(709,130307430383788),(735,1026943868463816800),(765,1657384043480211527),(780,267426484283635819374929559620),(789,17114325164),(793,1153061708313116862),(814,1842008532686258180),(816,1022563257273840241868556894227),(829,3547417),(830,3547421),(832,1013427028241260745),(834,3350821),(840,14942340130748496445506),(842,1819512527466643500),(847,1896082519909613618),(850,12101532540045925859396),(869,3481929),(870,3514697),(874,14610298737421724516418),(879,52782396809239),(891,12618036865013211799574),(902,3416421),(904,3481957),(907,4686036001307274739750),(921,3481969),(922,117112082432069),(940,3416445),(944,77077322994643010936012920),(946,1148541615004549255),(954,140204444410069),(956,12101532526851584630801),(990,138003005079700),(1010,1603340847884836900),(1022,13208337187768711438383),(1030,1148555360644874430),(1052,114861087508177387602190381),(1088,9371972920119111884869),(1110,25233924197),(1187,3383639),(1188,2810185),(1198,1116978477884440673),(1215,136347495694366),(1216,141303955308668),(1217,15638257865),(1242,107602256925267323051991076),(1254,123153423269913),(1258,262470492037476332793191841836),(1271,6442696728),(1276,1026904286045216792),(1282,1008892086827352149),(1286,3383655),(1291,17114800344),(1296,257513593650223836567447937032),(1298,3121509),(1316,702645113142911000),(1326,3514711),(1346,139646433435673),(1355,1481698022776799240),(1361,210474592351347642111784828945),(1375,1135017067729920072),(1379,139104932864213),(1381,29961965646353279914391515904291907012083186728964),(1384,1135043456009175137),(1395,1153058410315129045),(1398,16711950551),(1400,1135030264822145096),(1407,257515709381291290243394338824),(1411,267426484283635815526437519368),(1435,1035945576267300947),(1444,13208332683068834390054),(1459,900803498022150168),(1467,68626588210679803741823939762308300822),(1477,7221384602531700378310817012285462),(1488,1711437685778587708),(1496,3088741),(1513,99135754568056224505602065),(1523,8560262138234951237713),(1525,96768164659336),(1534,4686036001307274756156),(1541,12617996332616364138518),(1576,13490004103),(1577,12101532526851450413073),(1578,136904768757976),(1604,3800466176181677580310),(1620,17114800360),(1622,17114833053),(1652,1878091761571389541),(1684,140754468626620),(1686,711652309847171095),(1687,1148555360645005502),(1694,108202919607636519708975187),(1731,591802740230241978953385951254),(1733,12617964804669790674951),(1736,13134644787616005259300),(1753,1144000075715584085),(1775,1117016411035598933)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722931 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x5c447827900e5 0x36445128ba0802f 0x3640c98531051a 0x175414a82f30be2) (w 0x38400c84170b8e 0x76200cc00708ae 0x1ec05e80c9158e 0x5c001800709ca)) (q (w 0x139401f897e8043 0x283469e869e808b 0x1c5c3ab875d04de 0x1265d08bfd02be) (w 0x242c44980450041 0x5c00381750fb6 0x12400140178002 0x13c429985910bee))) (q (q (w 0xb9c0b687f6808b 0x400180071192 0xb7c0fd870a8093 0x9340c981c70fca) (w 0x1242ba8045051a 0xc1c3258c5515ce 0x5c00384570042 0x1f5401f811e808b)) (q (w 0x8402289050032 0x400380170036 0xc1c16e88828033 0x5c00180070032) (w 0x8940d289ee8033 0x116001800709ca 0x43e680150f95 0xfc03b87ee802b)))) (q (q (q (w 0x5d40be816d002a 0x3f400380490aea 0x69406040158006 0xc1c00a88dd0932) (w 0x840018007008a 0x26423640158036 0x544428111111a 0x8400b801b0032)) (q (w 0xe001800709ca 0xc3d480370f71 0x6ac1c087e4800f 0x24a200ac575089a) (w 0xc00687b9150a 0x54c13c8006802f 0x2e2a003c003001a 0x1ac69681930952))) (q (q (w 0x58c05a870d128e 0x15d452487470e8a 0x8a408889f9115a 0xdc021829b001a) (w 0x1cd46c840198002 0x2d407085d50326 0x5dc010c53f009a 0x4445687470e1a)) (q (w 0x1c021829b0032 0xc0158017006e 0x74410f8ad08033 0x814493403f802e) (w 0x52022c0170087 0x1bec48a870d141a 0x5fc0da89830dfa 0x11fc0b981bb0f1a))))) (q (q (q (q (w 0x123c18a80db03da 0x49c0c3806d054a 0x13403e80b50ffe 0x2344022891b02c6) (w 0xc000890b0056 0xfc478804512ba 0xc015801911a2 0x1261528310807f)) (q (w 0x13403e80b50b9e 0xbc1be814480a7 0x2740b981d30632 0x3840938187054a) (w 0xd34026807d016a 0x124c021402f8002 0xbe00b802f0fb6 0x1743ed84930089))) (q (q (w 0xb0408e802f08de 0x139401f834d0032 0xbb200cc0030056 0x5341ab402f939a) (w 0x2ec4010403f8152 0xa6c47b85bf0bce 0x5c01b8cad02ea 0x6401740218002)) (q (w 0x11603c81ca805f 0xc5419d8be7019d 0x260c01882010016 0x1c3424d801480bb) (w 0x12dc2fd842880c7 0x126c20781cf07de 0x2974396807785e6 0x94031871f141a)))) (q (q (q (w 0x1c342ba844d0fca 0xd1404a4063890e 0x6fc19d80c500ae 0x80418a800b00af) (w 0x18c3d789830062 0x34b43d2845500e6 0x1d942e3868080f3 0x16c42c786330c5e)) (q (w 0x1a540f782330c56 0x1d7c09d837f0bea 0x1a440058711012e 0xc4100801506ee) (w 0x14fc32184870936 0x1ff40d584550aea 0x1dc4039853f09e2 0x2e00687a502fa))) (q (q (w 0x1cbc005805d0f5d 0x27bc08b80790e32 0x1e94037845502da 0x14fc00680370216) (w 0x9e40be80070022 0x15d403b844c8017 0x2232018c70d090e 0x49402f803100ba)) (q (w 0x19ec01f89470e66 0x1d443a387450e9a 0x11542f386df08da 0x44444187c50efa) (w 0x4429f800b111e 0xbc0be8045000e 0xdc00c802b0042 0xdfa005c003002e)))))) (q (q (q (q (q (w 0x12dc605402f8522 0x1ac696802f13aa 0x8c42c78155090e 0x22c24d85af1072) (w 0x1bc0be877116ce 0x42c03981110f56 0x1d64386800d069a 0x1ccc3a289470e8e)) (q (w 0x179c00885750e9a 0x722018c0070a8a 0x20e41188323063e 0xf7404587790b5e) (w 0x2224017817d0efa 0x15d401882790f8a 0x1d6436687330022 0x1d1c3a7874d0e1a))) (q (q (w 0x8401480070bce 0x5c01b800b0a8a 0x1e00180190056 0x1cbc375848700ed) (w 0x115448585751236 0xac468800f11e2 0x53a005c0010006 0xa5c041865d026e)) (q (w 0x126c01789d506ee 0x1c54388867d0ebe 0x15d448d800b089a 0x1c640d584870072) (w 0xac468800f11e2 0x2e00180011216 0x4622683010029 0x9c24d819713a9)))) (q (q (q (w 0x8cc0fe40158102 0xc0401289d5052e 0x1c443af802f002a 0x20402f80110e2a) (w 0x1c640d587fd0016 0x246c08584f100c6 0x11540be878d0aea 0x2a4449816d1a5a)) (q (w 0xb0408e8761009e 0x25fc00788f1090e 0x5d43ed802b11a2 0x6447f80c9002e) (w 0xc00080071216 0x31444c180568017 0x2454096800a8023 0x1d8408b804f0022))) (q (q (w 0xac468800f02da 0x23fc160817d023a 0xc00380170032 0x17840b6802c8017) (w 0x5a2007c4410992 0xc8c11586c719d2 0x3cc1a6890b0aea 0x7c09240118002)) (q (w 0x19ec4a38d8b051e 0x13ec36786c50b7a 0x5607e806518a6 0x2b2c12283f90cc1) (w 0x19cc33b831f0d96 0x242c48d835f15fe 0x3f43c68065069a 0xaa403f401f8002))))) (q (q (q (q (w 0x22010c0a9029a 0x414036849f01be 0x1b1432e89470072 0x262ef8acb06ee) (w 0xc7c17289490455 0x7c0558009096e 0x246c243801505fa 0xf74079834d0aea)) (q (w 0x3f4008891500ca 0x126c38680170582 0x56000878d1216 0x2cc17b831f0011) (w 0x314c3bc84b10156 0x19d436386eb024a 0x4448a897f002a 0x19400788f101fa))) (q (q (w 0x1f6c00580f307ba 0x5f406481750f1a 0x224c47f811d0c86 0x1c48d890b0582) (w 0xac00b810b0032 0x10a003c0030002 0x5c00384050026 0x101400988ff0916)) (q (w 0x322004c007002e 0x101400980091bbe 0x13a003c017000e 0x11cc22d82870082) (w 0x22465488e7006a 0x23d2004c003000e 0x32a40b0800904a2 0x240c00180070112)))) (q (q (q (w 0xc00380891952 0x24ac0d3804a8013 0xc01a80071302 0xd405a87df0926) (w 0x392005c00311ce 0x162c032870d0a1e 0x2a40118791030a 0x34a409c81730ae6)) (q (w 0x220429b861f04be 0x1440d385dd1302 0x2464245803d1256 0x2354005890f0036) (w 0x240c00381e50012 0x2a007c0030002 0x240c00780031b66 0x61c029400b8006))) (q (q (w 0x1c32085d9009a 0xa8c0c38048801f 0x19042ec80d9021a 0x361c6974011800e) (w 0x1c6548531101a 0x24340e188f68027 0x4005800f040a 0x2455f88c6802b)) (q (w 0x5e005800f040a 0x3412d849300dd 0x4ba00cc003001e 0xb7c106862b0362) (w 0x16403280db00c2 0x2a42058aff053a 0x19042ec84f70022 0xc8c50b8ca90a62))))))) (q (q (q (q (q (w 0x23cc07e801b122e 0x410280070eea 0x251c4da86f6803f 0x1a9436386c50e1a) (w 0x105414582f30326 0xc8c0038ca90a62 0x29457f40238b9a 0x14c4054804f0336)) (q (w 0x71400e80071952 0x71416480130046 0xc8c07e84f1003e 0x6c44a88f3122e) (w 0xf6410280070eea 0x2c00a80170032 0x1dcc0a88022803f 0x127c3dd816b0ac2))) (q (q (w 0x32a4298803b1912 0xc8c1ec800f000e 0x3f408d40238926 0x1dd408580bf0046) (w 0x29c00c800f000e 0x3c003801b003e 0x6600b80150016 0x1de457f80210d8d)) (q (w 0xb4c009401f80ca 0x26a009c0110f7a 0x11e4379824507f2 0x4c0548aff055a) (w 0x7c3c3816b0fea 0x32a4298861905e6 0x1eac07e800f0fa2 0x23a419184f1001a)))) (q (q (q (w 0x15d400d88f90eea 0x81400385e5017a 0x1bac156401f8016 0xa3417983b3160e) (w 0x32a429880110026 0x4e19184f1000e 0x6c411e81311691 0x18ac152812f01ae)) (q (w 0x1c32082df0566 0x7140cd82808043 0x4c02780690042 0x7c1ee87870476) (w 0x23e447d80ad0daa 0x1dd447480fd0036 0x121c2ba800d0f56 0x2f400787d10936))) (q (q (w 0x2c10280070bca 0x5400b80191112 0x814005400f8216 0x5602d81a08027) (w 0x1f9405181f90281 0x1c3436587330d0a 0xc8433a867704ae 0x5e40548aff024a)) (q (w 0x15403e81730022 0x23740858ca90a62 0x236c2ba88df0036 0x4c00a80f511ca) (w 0x236400488c307b2 0x2214003815b0016 0x3e0008003001e 0x3c009800915e1))))) (q (q (q (q (w 0x34245825a8013 0x6f200ac003001e 0x5e000800f0026 0x2a40328a9717a5) (w 0x5cc07a80110f1e 0x14c402a806700fa 0x101400980071952 0x2400b82f9002a)) (q (w 0x2254001800b001e 0x4600780130916 0x314c3c381731409 0xbe422687130d9a) (w 0x23dc47c87ab017a 0x3c00980090022 0x6c0058ca90a62 0x400680070bca))) (q (q (w 0x230c06187ca8013 0x235446283e902ea 0x1c004830715da 0x140ad400b8006) (w 0x5b41f481111a5a 0x7941148047042a 0x1c0048aed001a 0x3600180010016)) (q (w 0x1640388a210f21 0x71400e81bb17d6 0x93407e80a9009e 0x2b9c04f8897050e) (w 0x23d447380350646 0x243258aed1232 0x6c005834b001a 0xe0008003000e)))) (q (q (q (w 0x2ddc3f281930515 0x1b1c36280a90e1a 0xc8c2ba835b15fe 0x236c46b80d507ba) (w 0x5e43c1807511ba 0x17640be816d07d2 0x2bb400d834b0006 0x1c004864b060e)) (q (w 0xe000800d0016 0x5d400184770079 0x4003800915da 0x11340198784801f) (w 0x6c1a5803d000a 0x2bb40b6807502fa 0xbe400680070012 0x4001800b001e))) (q (w 0x1e2455187d48003 0x3c17c8001166e 0x5f40b6817500ea 0x2c0068003080a) (w 0x1c00d800915da 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h20 h28 h44 h46 h56 h58 h59 h64 h80 h91 h96 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3979,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1104 85),(R u121 Z2102 121),(R u121 Z3132 121)⟩,⟨⟨Z258,(R Z4052 u91 91),Z258,Z258⟩,(R u21 Z1449 21),(R u46 Z2333 46),Z3488⟩,⟨⟨Z529,Z4139,Z529,Z529⟩,Z1731,(R Z2567 u58 58),Z3761⟩,⟨Z830,(R u101 Z1894 101),Z2771,Z3906⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3997,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1159 85),(R (R Z2191 u44 44) u59 59),Z3211⟩,⟨⟨(R u65 Z440 65),Z4083,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1533,Z2383,Z3563⟩,⟨⟨(R u28 Z573 28),Z4159,(R u28 Z573 28),(R u28 Z573 28)⟩,Z1771,Z2630,Z3792⟩,⟨Z922,Z1958,Z2849,Z3926⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4015,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1245 57),Z2250,(R u96 Z3297 96)⟩,⟨⟨Z480,Z4102,Z480,Z480⟩,(R Z1574 u32 32),Z2408,Z3644⟩,⟨(R Z665 u69 69),Z1810,(R u56 Z2659 56),Z3840⟩,⟨(R Z983 u91 91),(R u101 Z1999 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3943 u20 20)⟩⟩,⟨⟨⟨Z154,(R Z4033 u20 20),Z154,Z154⟩,(R (R Z1338 u92 92) u122 122),Z2266,Z3329⟩,⟨⟨Z504,Z4119,Z504,Z504⟩,Z1659,Z2433,Z3708⟩,⟨(R u80 Z804 80),Z1851,Z2700,Z3878⟩,⟨(R u85 Z1062 85),Z2042,(R u121 Z3037 121),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3983,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1111 85),(R (R Z2141 u44 44) u58 58),(R u121 Z3144 121)⟩,⟨⟨Z308,(R Z4056 u91 91),Z308,Z308⟩,(R u85 Z1482 85),(R u46 Z2340 46),Z3501⟩,⟨⟨Z542,Z4143,Z542,Z542⟩,Z1749,(R Z2588 u122 122),Z3773⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1901 101),Z2799,Z3911⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4001,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1170 85),(R Z2196 u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z459,Z4087,Z459,Z459⟩,(R u96 Z1541 96),Z2389,Z3578⟩,⟨⟨Z595,Z4166,Z595,Z595⟩,Z1785,Z2643,Z3823⟩,⟨Z927,(R u37 Z1969 37),(R Z2855 u120 120),Z3930⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4020 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1268 121),Z2254,(R u96 Z3306 96)⟩,⟨⟨Z489,Z4106,Z489,Z489⟩,(R u96 Z1588 96),Z2414,Z3654⟩,⟨(R u46 Z680 46),Z1814,Z2676,Z3860⟩,⟨Z1031,Z2016,(R u121 Z2938 121),Z3948⟩⟩,⟨⟨⟨Z173,Z4038,Z173,Z173⟩,(R u28 Z1346 28),Z2270,Z3341⟩,⟨⟨Z508,Z4124,Z508,Z508⟩,(R u37 (R u1 Z1678 1) 37),(R u80 Z2468 80),Z3716⟩,⟨(R u80 Z810 80),Z1859,(R u37 (R u21 Z2720 21) 37),Z3883⟩,⟨(R u85 Z1069 85),(R Z2061 u120 120),Z3095,(R Z3965 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3989,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1131 21),(R (R Z2166 u110 110) u122 122),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z333,(R Z4060 u91 91),Z333,Z333⟩,Z1510,(R u46 Z2344 46),Z3519⟩,⟨⟨Z551,Z4148,Z551,Z551⟩,Z1754,(R Z2593 u122 122),Z3780⟩,⟨(R u85 (R u65 Z875 65) 85),(R u46 (R u37 Z1910 37) 46),(R u56 Z2811 56),Z3917⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4005,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u56 Z1192 56),Z2214,Z3260⟩,⟨⟨Z469,Z4092,Z469,Z469⟩,Z1545,Z2395,Z3609⟩,⟨(R u80 Z609 80),Z1796,Z2647,Z3828⟩,⟨Z936,(R u37 Z1974 37),(R (R u56 Z2881 56) u64 64),Z3934⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4024 u20 20),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1293,Z2258,Z3318⟩,⟨⟨Z496,Z4111,Z496,Z496⟩,(R Z1605 u91 91),Z2420,Z3661⟩,⟨(R u80 Z698 80),Z1822,Z2683,Z3864⟩,⟨(R Z1040 u92 92),Z2022,(R u121 Z2942 121),Z3952⟩⟩,⟨⟨⟨Z179,Z4042,Z179,Z179⟩,Z1358,Z2275,Z3412⟩,⟨⟨Z515,Z4130,Z515,Z515⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2490 57),Z3722⟩,⟨(R u80 Z816 80),Z1868,(R u101 (R u85 Z2746 85) 101),Z3895⟩,⟨(R u21 Z1077 21),(R u57 Z2067 57),(R (R Z3102 u92 92) u122 122),Z3970⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3993,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1142 21),Z2170,(R Z3206 u122 122)⟩,⟨⟨(R u1 Z408 1),Z4079,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1521 u32 32),(R u46 Z2348 46),Z3534⟩,⟨⟨(R Z563 u91 91),Z4153,(R Z563 u91 91),(R Z563 u91 91)⟩,Z1761,(R Z2618 u59 59),Z3786⟩,⟨Z903,(R u101 Z1934 101),(R u56 Z2815 56),Z3921⟩⟩,⟨⟨⟨Z88,Z4011,Z88,Z88⟩,(R u96 Z1219 96),Z2219,Z3291⟩,⟨⟨Z474,Z4098,Z474,Z474⟩,Z1569,Z2401,Z3620⟩,⟨Z621,Z1800,(R u56 Z2652 56),Z3832⟩,⟨(R Z959 u20 20),(R u101 Z1987 101),(R u57 Z2924 57),Z3939⟩⟩,⟨⟨⟨Z141,(R Z4028 u20 20),Z141,Z141⟩,(R Z1313 u58 58),Z2262,Z3323⟩,⟨⟨Z500,Z4115,Z500,Z500⟩,(R u96 Z1647 96),Z2427,Z3668⟩,⟨Z724,(R Z1842 u44 44),Z2693,Z3874⟩,⟨(R u21 Z1057 21),(R u56 Z2028 56),(R u121 Z3026 121),Z3956⟩⟩,⟨⟨⟨Z184,Z4047,Z184,Z184⟩,(R u28 Z1404 28),(R u101 Z2316 101),Z3437⟩,⟨⟨Z520,Z4134,Z520,Z520⟩,Z1726,Z2541,Z3756⟩,⟨(R u80 Z821 80),(R u101 Z1889 101),(R u56 Z2766 56),(R Z3900 u20 20)⟩,⟨(R u21 Z1083 21),(R u57 Z2080 57),(R u57 Z3111 57),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3980,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1106 85),(R u121 Z2106 121),(R u121 Z3137 121)⟩,⟨⟨Z261,(R Z4053 u91 91),Z261,Z261⟩,(R u21 Z1462 21),(R u46 Z2335 46),Z3491⟩,⟨⟨Z531,Z4140,Z531,Z531⟩,Z1732,Z2579,Z3762⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1895 101),Z2778,Z3907⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3998,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1166 85),(R (R Z2193 u44 44) u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4084,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u96 Z1537 96),Z2385,Z3564⟩,⟨⟨(R u28 Z579 28),Z4160,(R u28 Z579 28),(R u28 Z579 28)⟩,Z1773,Z2636,Z3810⟩,⟨Z923,(R u37 Z1959 37),Z2850,Z3927⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4016,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1248 57),Z2251,(R u96 Z3300 96)⟩,⟨⟨Z481,Z4103,Z481,Z481⟩,(R u96 Z1582 96),Z2409,Z3645⟩,⟨(R Z668 u69 69),Z1811,Z2661,Z3854⟩,⟨(R Z988 u91 91),(R u101 Z2000 101),(R u121 Z2935 121),Z3944⟩⟩,⟨⟨⟨Z156,(R Z4034 u91 91),Z156,Z156⟩,(R Z1339 u122 122),Z2267,Z3337⟩,⟨⟨Z505,Z4121,Z505,Z505⟩,(R u37 (R u1 Z1666 1) 37),Z2434,Z3712⟩,⟨(R u96 (R u80 Z806 80) 96),Z1853,(R u37 (R u21 Z2710 21) 37),Z3880⟩,⟨(R u85 Z1065 85),Z2048,(R u121 Z3039 121),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3984,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1112 85),Z2147,Z3155⟩,⟨⟨Z309,(R Z4057 u91 91),Z309,Z309⟩,Z1496,(R u46 Z2341 46),Z3505⟩,⟨⟨Z543,Z4145,Z543,Z543⟩,Z1750,(R Z2589 u122 122),Z3775⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R Z1904 u69 69) 101),(R Z2802 u120 120),Z3913⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4002,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1171 85),Z2198,(R Z3237 u59 59)⟩,⟨⟨Z460,Z4088,Z460,Z460⟩,(R u96 Z1542 96),Z2390,Z3579⟩,⟨⟨(R u80 Z598 80),Z4167,(R u80 Z598 80),(R u80 Z598 80)⟩,Z1787,Z2644,Z3825⟩,⟨Z929,(R u37 Z1970 37),(R Z2856 u120 120),Z3931⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4021 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1271 121),Z2255,(R u96 Z3309 96)⟩,⟨⟨Z491,Z4107,Z491,Z491⟩,(R u96 Z1589 96),Z2415,Z3656⟩,⟨(R u46 Z681 46),Z1817,Z2677,Z3861⟩,⟨(R Z1036 u92 92),(R u56 Z2017 56),(R u121 Z2939 121),Z3949⟩⟩,⟨⟨⟨Z175,Z4039,Z175,Z175⟩,(R u28 Z1347 28),Z2271,Z3390⟩,⟨⟨Z510,Z4125,Z510,Z510⟩,(R u101 (R u65 Z1692 65) 101),(R u80 Z2471 80),Z3718⟩,⟨(R u96 (R u80 Z811 80) 96),Z1865,(R u101 (R u85 Z2736 85) 101),Z3884⟩,⟨(R u85 Z1073 85),(R Z2062 u120 120),(R Z3099 u122 122),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3990,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1133 21),(R Z2167 u122 122),Z3193⟩,⟨⟨Z343,(R Z4062 u91 91),Z343,Z343⟩,Z1518,(R u46 Z2345 46),Z3521⟩,⟨⟨Z556,Z4149,Z556,Z556⟩,Z1755,Z2594,Z3782⟩,⟨Z883,(R u37 Z1911 37),(R u56 Z2812 56),Z3918⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4006,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u56 Z1198 56),Z2215,Z3261⟩,⟨⟨Z470,Z4093,Z470,Z470⟩,Z1553,Z2398,Z3611⟩,⟨(R Z615 u92 92),Z1797,(R u56 Z2648 56),Z3829⟩,⟨Z954,Z1983,(R (R u56 Z2884 56) u64 64),Z3935⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4025 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1296,Z2259,Z3319⟩,⟨⟨Z497,Z4112,Z497,Z497⟩,(R u96 (R u80 Z1635 80) 96),Z2421,Z3663⟩,⟨(R u80 Z700 80),Z1825,Z2687,Z3866⟩,⟨(R Z1041 u92 92),(R u56 Z2023 56),(R u121 Z2943 121),Z3953⟩⟩,⟨⟨⟨Z181,Z4043,Z181,Z181⟩,(R Z1367 u59 59),(R u46 (R u37 Z2278 37) 46),Z3432⟩,⟨⟨Z516,Z4131,Z516,Z516⟩,Z1712,Z2511,Z3724⟩,⟨(R u96 (R u80 Z817 80) 96),Z1869,Z2753,Z3896⟩,⟨(R u21 Z1078 21),(R u57 Z2070 57),(R (R Z3104 u92 92) u122 122),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3994,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1144 21),Z2181,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z429,Z4080,Z429,Z429⟩,(R u96 Z1527 96),(R u46 Z2349 46),Z3546⟩,⟨⟨(R Z564 u91 91),Z4156,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1763,(R Z2619 u59 59),Z3787⟩,⟨(R Z904 u20 20),(R u101 Z1937 101),Z2823,(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4012,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u96 Z1225 96),Z2220,Z3293⟩,⟨⟨Z475,Z4099,Z475,Z475⟩,Z1571,Z2402,Z3632⟩,⟨Z622,Z1801,(R u56 Z2653 56),Z3833⟩,⟨Z968,(R u101 Z1995 101),(R u57 Z2925 57),Z3940⟩⟩,⟨⟨⟨Z148,(R Z4029 u20 20),Z148,Z148⟩,Z1331,Z2263,Z3325⟩,⟨⟨Z501,Z4116,Z501,Z501⟩,(R u96 (R u80 Z1648 80) 96),Z2430,Z3670⟩,⟨(R Z747 u16 16),(R Z1843 u44 44),(R Z2694 u120 120),Z3875⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2029,(R u121 Z3027 121),Z3958⟩⟩,⟨⟨⟨Z186,Z4048,Z186,Z186⟩,(R u28 Z1410 28),(R Z2325 u110 110),Z3439⟩,⟨⟨Z521,Z4135,Z521,Z521⟩,Z1727,(R Z2562 u58 58),Z3758⟩,⟨(R u96 (R u80 Z822 80) 96),(R u101 Z1890 101),(R u56 Z2767 56),Z3901⟩,⟨(R u21 Z1085 21),(R u121 Z2093 121),(R u57 Z3112 57),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3981 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1107 85),Z2117,(R u121 Z3138 121)⟩,⟨⟨(R Z296 u69 69),(R Z4054 u91 91),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1475 85),(R u46 Z2336 46),Z3496⟩,⟨⟨Z532,Z4141,Z532,Z532⟩,Z1734,Z2583,Z3763⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1896 101),Z2796,Z3908⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3999,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1168 85),(R (R Z2194 u44 44) u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4085,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1538 96),Z2387,Z3570⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4161,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1774,Z2641,Z3816⟩,⟨Z924,(R u37 Z1960 37),Z2852,Z3928⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4017 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1251 57),Z2252,Z3302⟩,⟨⟨Z486,Z4104,Z486,Z486⟩,(R u96 Z1583 96),Z2411,Z3652⟩,⟨(R Z670 u69 69),Z1812,(R u56 Z2664 56),Z3858⟩,⟨Z1018,Z2009,(R u121 Z2936 121),(R Z3945 u91 91)⟩⟩,⟨⟨⟨Z159,Z4036,Z159,Z159⟩,(R (R Z1340 u92 92) u122 122),Z2268,Z3338⟩,⟨⟨Z506,Z4122,Z506,Z506⟩,(R u37 (R u1 Z1672 1) 37),Z2435,Z3713⟩,⟨(R u80 Z807 80),Z1854,(R u37 (R u21 Z2716 21) 37),Z3881⟩,⟨(R u85 Z1066 85),Z2055,Z3052,(R Z3963 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3985 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1129,Z2158,Z3158⟩,⟨⟨(R Z323 u5 5),(R Z4058 u91 91),(R Z323 u5 5),(R Z323 u5 5)⟩,Z1500,(R u46 Z2342 46),Z3506⟩,⟨⟨Z545,Z4146,Z545,Z545⟩,Z1752,(R Z2591 u122 122),Z3776⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1906 37),(R Z2803 u120 120),Z3915⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4003,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1180,Z2203,Z3258⟩,⟨⟨Z462,Z4089,Z462,Z462⟩,Z1543,Z2392,Z3583⟩,⟨Z600,Z1788,Z2645,Z3826⟩,⟨Z932,(R u37 Z1971 37),(R u56 Z2862 56),Z3932⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4022 u20 20),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u121 Z1280 121),Z2256,(R Z3311 u120 120)⟩,⟨⟨Z492,Z4108,Z492,Z492⟩,Z1595,Z2416,Z3658⟩,⟨(R u46 Z690 46),Z1818,Z2681,Z3862⟩,⟨(R Z1037 u92 92),Z2018,(R u121 Z2940 121),Z3950⟩⟩,⟨⟨⟨Z176,Z4040,Z176,Z176⟩,(R u28 Z1349 28),Z2272,Z3401⟩,⟨⟨Z511,Z4126,Z511,Z511⟩,(R u101 (R u65 Z1698 65) 101),(R Z2482 u110 110),Z3719⟩,⟨(R u96 (R u80 Z813 80) 96),Z1866,(R u101 (R u85 Z2742 85) 101),Z3885⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2063 u120 120),(R (R Z3100 u92 92) u122 122),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3991,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1140 21),(R (R Z2168 u110 110) u122 122),Z3199⟩,⟨⟨(R Z350 u69 69),(R Z4063 u91 91),(R Z350 u69 69),(R Z350 u69 69)⟩,Z1519,(R u46 Z2346 46),Z3524⟩,⟨⟨(R Z559 u91 91),Z4151,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1758,(R Z2615 u59 59),Z3783⟩,⟨Z901,(R u46 (R u37 Z1913 37) 46),(R u56 Z2813 56),Z3919⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4007,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1203 u20 20) u32 32),Z2217,Z3262⟩,⟨⟨Z472,Z4094,Z472,Z472⟩,Z1565,Z2399,Z3612⟩,⟨Z618,Z1798,Z2649,Z3830⟩,⟨Z956,(R u101 Z1985 101),(R (R u56 Z2885 56) u64 64),Z3937⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4026 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u28 Z1299 28),Z2260,Z3321⟩,⟨⟨Z498,Z4113,Z498,Z498⟩,(R u96 (R u80 Z1642 80) 96),Z2425,Z3665⟩,⟨(R u80 Z709 80),(R Z1839 u44 44),Z2688,Z3868⟩,⟨(R u21 Z1044 21),(R u56 Z2025 56),(R u121 Z2944 121),Z3954⟩⟩,⟨⟨⟨Z182,Z4044,Z182,Z182⟩,(R u28 Z1397 28),(R u46 (R u37 Z2281 37) 46),Z3433⟩,⟨⟨Z518,Z4132,Z518,Z518⟩,Z1723,(R u121 Z2516 121),Z3746⟩,⟨(R u96 (R u80 Z819 80) 96),Z1870,(R u56 Z2764 56),Z3898⟩,⟨(R u21 Z1080 21),(R u57 Z2074 57),Z3105,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3995,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1145 21),Z2183,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u65 Z434 65),Z4081,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u96 Z1530 96),(R u46 Z2354 46),Z3551⟩,⟨⟨Z565,Z4157,Z565,Z565⟩,Z1765,(R Z2620 u59 59),Z3789⟩,⟨(R Z906 u20 20),(R u101 Z1938 101),Z2824,Z3923⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4013,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1235,Z2221,(R u96 Z3294 96)⟩,⟨⟨Z478,Z4100,Z478,Z478⟩,Z1572,Z2404,Z3635⟩,⟨Z645,Z1808,Z2655,Z3835⟩,⟨Z969,(R u101 Z1996 101),(R u57 Z2926 57),Z3941⟩⟩,⟨⟨⟨Z150,(R Z4031 u20 20),Z150,Z150⟩,(R (R Z1336 u92 92) u122 122),Z2264,Z3327⟩,⟨⟨Z502,Z4117,Z502,Z502⟩,(R u96 (R u80 Z1652 80) 96),Z2431,Z3680⟩,⟨(R Z749 u16 16),(R Z1844 u44 44),(R Z2696 u120 120),Z3876⟩,⟨(R u85 Z1060 85),(R u56 Z2030 56),(R u121 Z3028 121),Z3959⟩⟩,⟨⟨⟨Z187,Z4049,Z187,Z187⟩,(R (R u28 (R Z1420 u20 20) 28) u32 32),(R u46 Z2330 46),Z3458⟩,⟨⟨Z522,Z4136,Z522,Z522⟩,Z1728,(R Z2563 u58 58),Z3759⟩,⟨(R u96 (R u80 Z823 80) 96),(R u101 Z1891 101),(R u56 Z2768 56),(R Z3902 u91 91)⟩,⟨Z1102,(R u121 Z2096 121),(R u57 Z3117 57),Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3982 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1109 85),(R u46 Z2122 46),(R u121 Z3143 121)⟩,⟨⟨(R Z298 u69 69),(R Z4055 u91 91),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1481 85),(R u46 Z2339 46),Z3500⟩,⟨⟨Z539,Z4142,Z539,Z539⟩,Z1737,Z2586,Z3764⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1898 101),Z2797,Z3909⟩⟩,⟨⟨⟨Z61,Z4000,Z61,Z61⟩,(R u85 Z1169 85),(R (R Z2195 u44 44) u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z455,Z4086,Z455,Z455⟩,(R u96 Z1539 96),Z2388,Z3577⟩,⟨⟨(R u80 Z592 80),Z4165,(R u80 Z592 80),(R u80 Z592 80)⟩,Z1782,Z2642,Z3820⟩,⟨Z925,(R u37 Z1961 37),(R Z2853 u120 120),Z3929⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4018 u20 20) u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1256,Z2253,(R u96 Z3303 96)⟩,⟨⟨Z488,Z4105,Z488,Z488⟩,(R u96 Z1587 96),Z2413,Z3653⟩,⟨Z671,Z1813,Z2675,Z3859⟩,⟨Z1028,Z2011,(R u121 Z2937 121),Z3947⟩⟩,⟨⟨⟨Z172,Z4037,Z172,Z172⟩,(R u28 Z1344 28),Z2269,Z3339⟩,⟨⟨Z507,Z4123,Z507,Z507⟩,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3715⟩,⟨(R u96 (R u80 Z809 80) 96),Z1856,(R u37 (R u21 Z2719 21) 37),Z3882⟩,⟨(R u85 Z1068 85),(R Z2060 u120 120),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3986 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1130 21),(R (R Z2164 u110 110) u122 122),(R u46 Z3166 46)⟩,⟨⟨Z331,(R Z4059 u91 91),Z331,Z331⟩,Z1507,(R u46 Z2343 46),Z3517⟩,⟨⟨Z547,Z4147,Z547,Z547⟩,Z1753,(R Z2592 u122 122),Z3778⟩,⟨(R u85 (R u65 Z873 65) 85),(R u46 (R u37 Z1907 37) 46),Z2806,Z3916⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4004,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1182,Z2207,Z3259⟩,⟨⟨Z463,Z4090,Z463,Z463⟩,Z1544,Z2394,Z3598⟩,⟨(R u80 Z604 80),Z1791,Z2646,Z3827⟩,⟨Z934,(R u37 Z1972 37),(R (R u56 Z2880 56) u64 64),Z3933⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4023 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1288,Z2257,Z3317⟩,⟨⟨Z495,Z4109,Z495,Z495⟩,Z1599,Z2418,Z3660⟩,⟨(R Z692 u16 16),Z1819,Z2682,Z3863⟩,⟨(R Z1039 u92 92),(R u56 Z2019 56),(R u121 Z2941 121),Z3951⟩⟩,⟨⟨⟨Z177,Z4041,Z177,Z177⟩,Z1352,Z2274,Z3410⟩,⟨⟨Z512,Z4128,Z512,Z512⟩,(R u101 (R u65 Z1703 65) 101),Z2488,Z3721⟩,⟨(R u96 (R u80 Z815 80) 96),Z1867,(R u101 (R u85 Z2745 85) 101),Z3886⟩,⟨Z1076,Z2064,(R (R Z3101 u92 92) u122 122),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3992,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1141 21),(R (R Z2169 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z402,(R Z4064 u91 91),Z402,Z402⟩,Z1520,(R u46 Z2347 46),Z3525⟩,⟨⟨(R Z561 u91 91),Z4152,(R Z561 u91 91),(R Z561 u91 91)⟩,Z1760,(R Z2616 u59 59),Z3784⟩,⟨Z902,(R u101 Z1932 101),(R u56 Z2814 56),Z3920⟩⟩,⟨⟨⟨Z87,Z4008,Z87,Z87⟩,(R u96 Z1213 96),Z2218,Z3263⟩,⟨⟨Z473,Z4097,Z473,Z473⟩,Z1566,Z2400,Z3613⟩,⟨Z619,Z1799,Z2650,Z3831⟩,⟨(R Z957 u20 20),(R u101 Z1986 101),(R u57 Z2923 57),Z3938⟩⟩,⟨⟨⟨Z139,(R Z4027 u20 20),Z139,Z139⟩,Z1305,Z2261,Z3322⟩,⟨⟨Z499,Z4114,Z499,Z499⟩,(R u96 (R u80 Z1646 80) 96),Z2426,Z3666⟩,⟨(R Z722 u110 110),(R Z1840 u44 44),Z2689,Z3873⟩,⟨(R u21 Z1046 21),(R u56 Z2027 56),(R (R u121 Z2945 121) u122 122),Z3955⟩⟩,⟨⟨⟨Z183,Z4045,Z183,Z183⟩,(R u28 Z1398 28),(R u37 Z2290 37),Z3436⟩,⟨⟨Z519,Z4133,Z519,Z519⟩,Z1724,Z2537,Z3752⟩,⟨(R u96 (R u80 Z820 80) 96),(R u37 (R Z1888 u5 5) 37),(R u56 Z2765 56),Z3899⟩,⟨(R u21 Z1081 21),(R u57 Z2076 57),(R u57 Z3106 57),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3996,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1156 85),Z2185,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R u65 Z437 65),Z4082,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1532,Z2382,Z3559⟩,⟨⟨Z567,Z4158,Z567,Z567⟩,Z1770,Z2626,Z3791⟩,⟨Z920,(R u101 Z1941 101),Z2832,(R Z3924 u91 91)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4014,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u57 Z1239 57),Z2222,Z3296⟩,⟨⟨Z479,Z4101,Z479,Z479⟩,Z1573,Z2406,Z3639⟩,⟨Z656,Z1809,(R u56 Z2658 56),Z3837⟩,⟨Z972,(R u101 Z1998 101),(R u57 Z2927 57),Z3942⟩⟩,⟨⟨⟨Z152,(R Z4032 u20 20),Z152,Z152⟩,(R (R Z1337 u92 92) u122 122),Z2265,Z3328⟩,⟨⟨Z503,Z4118,Z503,Z503⟩,(R u96 (R Z1654 u92 92) 96),Z2432,Z3707⟩,⟨(R u80 Z751 80),Z1846,(R Z2698 u120 120),Z3877⟩,⟨(R u85 Z1061 85),(R u56 Z2031 56),(R u121 Z3036 121),Z3960⟩⟩,⟨⟨⟨Z189,(R Z4051 u91 91),Z189,Z189⟩,Z1447,(R u46 Z2332 46),Z3467⟩,⟨⟨Z528,Z4138,Z528,Z528⟩,Z1729,(R Z2565 u58 58),Z3760⟩,⟨(R u80 Z825 80),(R u101 Z1892 101),Z2770,Z3905⟩,⟨(R u85 Z1103 85),(R u121 Z2100 121),(R u57 Z3118 57),Z3978⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
