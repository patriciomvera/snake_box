import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2742999 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1548349) (lf 62129454227497) (lf 126454038577176)) (node (lf 29138736029715) (lf 13758963909) (lf 2056419) (lf 11274838056)) (node (lf 106113677910161) (lf 13893165199) (lf 3260675) (lf 16107724912)) (node (lf 4228243495) (lf 69825498701915) (lf 3359063) (lf 4228243495))) (node (node (lf 11074117765) (lf 139101174472885) (lf 1117024664621465768) (lf 123155772080156)) (node (lf 47830836387863) (lf 127008023109831) (lf 17181909224) (lf 13087703092)) (node (lf 55528894308389) (lf 132506252353743) (lf 3522841) (lf 123159664394326)) (node (lf 35737416572945) (lf 140202833862863) (lf 3457383) (lf 35737416572945))) (node (node (lf 40134925950981) (lf 140200686117051) (lf 132507057627309) (lf 123155906297886)) (node (lf 13745439023113) (lf 936859236700815496) (lf 1720444884026638398) (lf 14362787926)) (node (lf 1384489) (lf 188022797295686) (lf 3260715) (lf 1925220)) (node (lf 12685058227) (lf 15101206689) (lf 3473785) (lf 12685058227))) (node (node (lf 9961593105863934074886) (lf 175926223028272) (lf 140203773452463) (lf 13423108168)) (node (lf 10478020865789331144716) (lf 1679557) (lf 141304224751857) (lf 126456722931776)) (node (lf 1532079) (lf 14967070875) (lf 3547567) (lf 138554572243056)) (node (lf 16711606425) (lf 1071984270166999206) (lf 136349106503696) (lf 16711606425)))) (node (node (node (lf 1597573) (lf 35738221977645) (lf 66528037642313) (lf 136349643374616)) (node (lf 10182836931262867980292) (lf 1630279) (lf 1859763) (lf 123156577386536)) (node (lf 8265006124671624773784) (lf 1712209) (lf 3449251) (lf 16913031292)) (node (lf 12819243183) (lf 53332690001951) (lf 3359067) (lf 12819243183))) (node (node (lf 4764917767) (lf 139100905971869) (lf 909419) (lf 136349911810076)) (node (lf 118208171548823) (lf 1646665) (lf 17114816731) (lf 12080414772)) (node (lf 774711505958748292) (lf 132506252353737) (lf 3326245) (lf 136353804124246)) (node (lf 132503030849681) (lf 122610245099679) (lf 3244399) (lf 132503030849681))) (node (node (lf 110510650499207) (lf 140200686117023) (lf 69826572574823) (lf 131951999451166)) (node (lf 153933305774088) (lf 12175328519692063703106) (lf 1153061709118554302) (lf 1491051)) (node (lf 10920940892388331929636) (lf 122609976631495) (lf 3522869) (lf 17046683748)) (node (lf 12282388647) (lf 13134568226422339960868) (lf 3391869) (lf 12282388647))) (node (node (lf 7674638256168252850316) (lf 9445602264933595480224) (lf 9372026984762365821102) (lf 1335396)) (node (lf 10537312397) (lf 5436465223) (lf 141304224686273) (lf 138551351017536)) (node (lf 3288703013) (lf 1794205) (lf 3293511) (lf 139654889193596)) (node (lf 16711590057) (lf 1908841) (lf 86871619387416) (lf 16711590057)))) (node (node (node (lf 1335443) (lf 68723839311917) (lf 136905372803303) (lf 10940022812)) (node (lf 10268876933) (lf 56630687948871) (lf 991333) (lf 15771959336)) (node (lf 1351843) (lf 53331750395977) (lf 3211535) (lf 123158724870216)) (node (lf 16040452239) (lf 52232909938719) (lf 3440993) (lf 16040452239))) (node (node (lf 13356032135) (lf 1564735) (lf 2056427) (lf 92369580261406)) (node (lf 118208171532435) (lf 57729796874249) (lf 208915598770236) (lf 131953475846196)) (node (lf 10846892702916925472774) (lf 1794259) (lf 3375401) (lf 126458870415456)) (node (lf 12550840499) (lf 140202699579551) (lf 3441009) (lf 12550840499))) (node (node (lf 110511187370117) (lf 140200551833759) (lf 69826438291503) (lf 11275624488)) (node (lf 17044376608787) (lf 1695939) (lf 141304359002361) (lf 16912924796)) (node (lf 11879653543) (lf 118211594469526) (lf 3326271) (lf 138553901154406)) (node (lf 12282290327) (lf 1612349146718330918) (lf 3441023) (lf 12282290327))) (node (node (lf 1812127763) (lf 1630403) (lf 13577312604388730732592) (lf 16107462768)) (node (lf 10551960982613777399830) (lf 5302181903) (lf 9482770506746634698944) (lf 14362001475)) (node (lf 15906250925) (lf 16980385997) (lf 3457353) (lf 15906250925)) (node (lf 16711491737) (lf 57731273498665) (lf 12215058456) (lf 16711491737)))) (node (node (node (lf 2483200005) (lf 139101174472891) (lf 128108608430249) (lf 105563585773596)) (node (lf 6641530511650192507012) (lf 127007486189767) (lf 827445) (lf 139649252048936)) (node (lf 1351717) (lf 62128917192721) (lf 3408153) (lf 131954818023496)) (node (lf 62125695688745) (lf 140202833862875) (lf 3539297) (lf 62125695688745))) (node (node (lf 40133852209159) (lf 69823350956079) (lf 62129722662957) (lf 10603749406)) (node (lf 118209782210711) (lf 12101532530700077023240) (lf 69826438225983) (lf 12886392896)) (node (lf 127005875298439) (lf 1613973) (lf 3506473) (lf 138553498501216)) (node (lf 6863008549520194945170) (lf 1843297) (lf 3252619) (lf 6863008549520194945170))) (node (node (lf 7379454317793767399556) (lf 1581121) (lf 140203907735783) (lf 1491107)) (node (lf 87421711769747) (lf 1053962173398220994) (lf 141304358969585) (lf 109964048269376)) (node (lf 10994736881380318609442) (lf 190221820583962) (lf 3440961) (lf 16913358972)) (node (lf 12282405017) (lf 131407143526599) (lf 12214992912) (lf 12282405017))) (node (node (lf 12013723795) (lf 55530505183301) (lf 9445818464107210014896) (lf 17046986878)) (node (lf 8191210140627843104910) (lf 14966989007) (lf 3187075) (lf 1597540)) (node (lf 1433647) (lf 2072733) (lf 3293515) (lf 1433647)) (node (lf 4094124059) (lf 66527500754985) (lf 109961363914776) (lf 4094124059))))) (node (node (node (node (lf 1106053) (lf 35738222026805) (lf 66527500738633) (lf 10201423896)) (node (lf 15944596496389) (lf 13490495621) (lf 2056403) (lf 13087604776)) (node (lf 123705863954577) (lf 16040845519) (lf 3293443) (lf 16643981379)) (node (lf 7449468967) (lf 53332690034719) (lf 3424599) (lf 7449468967))) (node (node (lf 13221798021) (lf 139101174472877) (lf 1080992019110232232) (lf 10469802012)) (node (lf 47830433718279) (lf 127007486173319) (lf 17114833147) (lf 109963242962996)) (node (lf 55528088969221) (lf 123709085556937) (lf 3522845) (lf 14362116182)) (node (lf 62126769446953) (lf 123710025097375) (lf 3506535) (lf 62126769446953))) (node (node (lf 22541666230281) (lf 106115691372703) (lf 1080994218401956012) (lf 10604019742)) (node (lf 153933305790484) (lf 1044945627757707400) (lf 141304358985967) (lf 15033876576)) (node (lf 22542605918217) (lf 188022797295638) (lf 3309867) (lf 16107044964)) (node (lf 12148170901) (lf 1153045214564843680) (lf 3506553) (lf 12148170901))) (node (node (lf 1187857) (lf 175926223011888) (lf 131407143362735) (lf 14362632278)) (node (lf 1279055281468424212) (lf 1941709) (lf 141304224751841) (lf 15772155968)) (node (lf 1925295) (lf 1843419) (lf 3178821) (lf 139654083887216)) (node (lf 12953493673) (lf 1044962122311188646) (lf 138548129792016) (lf 12953493673)))) (node (node (node (lf 1204359) (lf 35738221977629) (lf 66528037642281) (lf 138548666662936)) (node (lf 10268876947) (lf 47834058006599) (lf 1728691) (lf 11275108392)) (node (lf 8265006124671490523280) (lf 53331750412361) (lf 3547567) (lf 17046683715)) (node (lf 12819226791) (lf 69825498701903) (lf 3318163) (lf 12819226791))) (node (node (lf 4765048839) (lf 139100905906333) (lf 1941739) (lf 138548935098396)) (node (lf 118207768879239) (lf 40136939708425) (lf 17114816699) (lf 126455917625396)) (node (lf 1368103) (lf 132505178546321) (lf 3211559) (lf 138552827412566)) (node (lf 106114751766673) (lf 140202699612319) (lf 3285391) (lf 106114751766673))) (node (node (lf 110511187370119) (lf 140200551866551) (lf 62129856897071) (lf 136350046027806)) (node (lf 10268893333) (lf 1695949) (lf 1153061709118423230) (lf 1925302)) (node (lf 10920940888539839889416) (lf 122609976533143) (lf 3326269) (lf 15435915366)) (node (lf 12282388631) (lf 1892455) (lf 3416479) (lf 12282388631))) (node (node (lf 7674638256168252850312) (lf 565315) (lf 1974385) (lf 15436374118)) (node (lf 12684861581) (lf 7449747535) (lf 141304224555201) (lf 139650862661696)) (node (lf 11879686309) (lf 1843405) (lf 3342663) (lf 11879686309)) (node (lf 16711590041) (lf 62129454243941) (lf 10939990040) (lf 16711590041)))) (node (node (node (lf 1597587) (lf 68723839311901) (lf 132506789404873) (lf 92369446043676)) (node (lf 12147957909) (lf 56630687883271) (lf 991285) (lf 131952670539816)) (node (lf 1368227) (lf 62128917192781) (lf 3277077) (lf 13422592072)) (node (lf 8781505959783715618958) (lf 69825364418639) (lf 3473761) (lf 8781505959783715618958))) (node (node (lf 7305658333200028598407) (lf 35738356244511) (lf 1941613) (lf 98966650126366)) (node (lf 118209782145171) (lf 12101532530700077023300) (lf 17249050875) (lf 136351522422836)) (node (lf 10847144907794593103878) (lf 1728659) (lf 3408169) (lf 15772418144)) (node (lf 12148170899) (lf 140202699514015) (lf 3457393) (lf 12148170899))) (node (node (lf 110512261177481) (lf 140200551768223) (lf 110620845065368920025317422) (lf 12080021539)) (node (lf 32437673631771) (lf 1794255) (lf 141304359002353) (lf 17047142526)) (node (lf 8560081976655523119240) (lf 122060220711062) (lf 3350935) (lf 16108052592)) (node (lf 855784546461073558) (lf 1612345848116068390) (lf 3539327) (lf 855784546461073558))) (node (node (lf 10134659219) (lf 1728707) (lf 132507192107241) (lf 16643981347)) (node (lf 10551960982613777399822) (lf 7449862223) (lf 9482770504547611443392) (lf 14362894422)) (node (lf 11611185293) (lf 16980385949) (lf 3490121) (lf 11611185293)) (node (lf 864791196094234776) (lf 66528037642343) (lf 105563317338136) (lf 864791196094234776)))) (node (node (node (lf 10000343173) (lf 103916399665309) (lf 136905372803273) (lf 13087506460)) (node (lf 1237015) (lf 113812943986823) (lf 2039929) (lf 12215287860)) (node (lf 29140078370853) (lf 123709085573321) (lf 3424537) (lf 136352864600136)) (node (lf 62126769446959) (lf 123710025162959) (lf 3391845) (lf 62126769446959))) (node (node (lf 40134925950983) (lf 69823350956063) (lf 110016824868412175078228012) (lf 13087522846)) (node (lf 118209782145159) (lf 12101532530700077006856) (lf 210015244632158) (lf 1491011)) (node (lf 6715398561535624495238) (lf 14094467220) (lf 3522857) (lf 139653010145376)) (node (lf 1482805) (lf 23623114846) (lf 3375481) (lf 1482805))) (node (node (lf 9887797121270329483268) (lf 1441187619047702576) (lf 140203907735759) (lf 12886237248)) (node (lf 1286173) (lf 5436448837) (lf 141304358969569) (lf 117660629778496)) (node (lf 1433773) (lf 1827035) (lf 3473729) (lf 17046683755)) (node (lf 16711606453) (lf 127008828350631) (lf 105562780467216) (lf 16711606453))) (node (node (lf 7748434236364146507923) (lf 55530236715013) (lf 8892402629997261095088) (lf 98967321215016)) (node (lf 8191210140627843072142) (lf 16040730831) (lf 3195139) (lf 15435874371)) (node (lf 3288719399) (lf 1135030266031079580) (lf 3342667) (lf 3288719399)) (node (lf 4228341787) (lf 57731273269289) (lf 117657945423896) (lf 4228341787))))) (node (node (node (node (lf 1204357) (lf 35738222026781) (lf 66527500738601) (lf 15771828248)) (node (lf 29139004497941) (lf 13758931077) (lf 2056371) (lf 109962437656616)) (node (lf 88521223381137) (lf 14966972559) (lf 3326211) (lf 16644595832)) (node (lf 7449600047) (lf 53332690001999) (lf 3473751) (lf 7449600047))) (node (node (lf 2617319431) (lf 103915996946589) (lf 1117020816129196200) (lf 126454307012636)) (node (lf 10256777031044682629126) (lf 7896134315035445444742) (lf 16980599003) (lf 117659824472116)) (node (lf 55528894341157) (lf 114912724066449) (lf 3359007) (lf 15772336214)) (node (lf 62126769446929) (lf 140202833862815) (lf 3539303) (lf 62126769446929))) (node (node (lf 40134926016521) (lf 140200686117047) (lf 1135037413930401964) (lf 126454441230366)) (node (lf 1261021641035644936) (lf 1044949476249747592) (lf 141304358887647) (lf 1491044)) (node (lf 57727112224777) (lf 188022327394326) (lf 3326251) (lf 16643981412)) (node (lf 846776247694688404) (lf 1053968771877191842) (lf 3539321) (lf 846776247694688404))) (node (node (lf 97317584773257) (lf 12953575613) (lf 140203773255855) (lf 15033720928)) (node (lf 12684861595) (lf 1679501) (lf 141304224751809) (lf 131954281152576)) (node (lf 1925307) (lf 16980386011) (lf 3342661) (lf 138555109113976)) (node (lf 12953493657) (lf 1071984270166769830) (lf 139647641436176) (lf 12953493657)))) (node (node (node (lf 1335431) (lf 68723839311925) (lf 62129453998121) (lf 139648178307096)) (node (lf 10537312403) (lf 56630687899719) (lf 137454121795762) (lf 126455112319016)) (node (lf 303139) (lf 62127843434569) (lf 3383707) (lf 17047249022)) (node (lf 11745419407) (lf 69825498701855) (lf 3375457) (lf 11745419407))) (node (node (lf 10134560903) (lf 7084401006900703232156) (lf 1958123) (lf 139648446742556)) (node (lf 118209782161559) (lf 57729796874311) (lf 9372081034554964132026) (lf 12080472116)) (node (lf 56628003282983) (lf 8855446076609906966672) (lf 3227943) (lf 139652339056726)) (node (lf 132503030833297) (lf 140202699579599) (lf 3342703) (lf 132503030833297))) (node (node (lf 110512261111943) (lf 140200551866527) (lf 69826572574799) (lf 138549069316126)) (node (lf 10805780631) (lf 1679555) (lf 1153061708313116862) (lf 16107618416)) (node (lf 10920940892388331929608) (lf 122060220809414) (lf 3211583) (lf 131956831289446)) (node (lf 12819292327) (lf 61029808136231) (lf 3359103) (lf 12819292327))) (node (node (lf 7674638256168252833928) (lf 581699) (lf 13577312605488510992432) (lf 1335403)) (node (lf 6936696433977169445004) (lf 6375989319) (lf 141303956250849) (lf 13422362691)) (node (lf 12685025453) (lf 2072801) (lf 3375433) (lf 12685025453)) (node (lf 16711688361) (lf 66527500755045) (lf 92369177608216) (lf 16711688361)))) (node (node (node (lf 873787397950718084) (lf 68723570810909) (lf 136904835915977) (lf 98966515908636)) (node (lf 12147990677) (lf 98531217785703672605851654) (lf 1024101) (lf 136350717116456)) (node (lf 1466531) (lf 62128917192777) (lf 3277079) (lf 126457259802696)) (node (lf 1450033) (lf 69825364418591) (lf 3490145) (lf 1450033))) (node (node (lf 1122313) (lf 69823350956091) (lf 68727060930661) (lf 12215107614)) (node (lf 100615985488007) (lf 12101424440460528091144) (lf 1153060609606910140) (lf 138550545711156)) (node (lf 127005875314855) (lf 14698602707) (lf 3424553) (lf 131956428636256)) (node (lf 12550856883) (lf 8265145767599913156766) (lf 3482023) (lf 12550856883))) (node (node (lf 6198790635083801870468) (lf 7084410014100092207262) (lf 110621361578709332567638062) (lf 12080930868)) (node (lf 50029859676187) (lf 1925327) (lf 141304359002337) (lf 12885450816)) (node (lf 385069) (lf 999917328870719638) (lf 3375425) (lf 16643981419)) (node (lf 12953510069) (lf 128108608643271) (lf 10939924496) (lf 12953510069))) (node (node (lf 12013707411) (lf 1859779) (lf 132507057856689) (lf 16644333688)) (node (lf 10551960982613777367054) (lf 100949364644900102929432590) (lf 9482761497348356702400) (lf 15033983072)) (node (lf 15906218149) (lf 2072781) (lf 3539273) (lf 15906218149)) (node (lf 1116998272919339160) (lf 62129454243913) (lf 10201096216) (lf 1116998272919339160)))) (node (node (node (lf 11074084997) (lf 139100906021045) (lf 136905372803241) (lf 109961632350236)) (node (lf 47830433718291) (lf 127008023060679) (lf 25233924200) (lf 105565196386356)) (node (lf 55528357437477) (lf 132505178595529) (lf 3473689) (lf 138551887888456)) (node (lf 35737416605737) (lf 140202833862871) (lf 3359079) (lf 35737416605737))) (node (node (lf 22541666164741) (lf 11732417495893935505438) (lf 139104396091597) (lf 109961766567966)) (node (lf 6715326495144419672198) (lf 114912455614661) (lf 210015244632126) (lf 1597622)) (node (lf 8486285992611741450374) (lf 1761367) (lf 3195179) (lf 15435874404)) (node (lf 33538661720085) (lf 193520556818512) (lf 3424633) (lf 33538661720085))) (node (node (lf 918828892453707908) (lf 175926223028284) (lf 140203907735727) (lf 1335363)) (node (lf 15944730714125) (lf 12249124497688531337228) (lf 141304358969537) (lf 123158187999296)) (node (lf 1532077) (lf 2056411) (lf 3506497) (lf 17047576702)) (node (lf 16711688375) (lf 131407143297191) (lf 13087408144) (lf 16711688375))) (node (node (lf 1220629) (lf 11953832472922519257092) (lf 9445818464107209818288) (lf 12215189544)) (node (lf 123705863954589) (lf 14966972615) (lf 3227907) (lf 15436636262)) (node (lf 4228259887) (lf 1826911) (lf 3391821) (lf 4228259887)) (node (lf 12819341499) (lf 66528037642341) (lf 123155503644696) (lf 12819341499))))) (node (node (node (node (lf 1335429) (lf 68723839311931) (lf 57731139051561) (lf 131951596797976)) (node (lf 29138736029701) (lf 918844288368394372) (lf 1859795) (lf 117659019165736)) (node (lf 7084274890716363292816) (lf 16040714383) (lf 3350935) (lf 16912449603)) (node (lf 11879702695) (lf 69825498701911) (lf 3539287) (lf 11879702695))) (node (node (lf 2617434119) (lf 139100905971885) (lf 893035) (lf 131951865233436)) (node (lf 118207768879251) (lf 8486430125394151096454) (lf 16980598971) (lf 123157382692916)) (node (lf 88255274414894044026257412) (lf 132506252353741) (lf 3522847) (lf 131955757547606)) (node (lf 106114751783057) (lf 140202699612375) (lf 3309933) (lf 106114751783057))) (node (node (lf 40134926082057) (lf 140200686117039) (lf 1957999) (lf 15771877406)) (node (lf 153933305790472) (lf 1044949476249731208) (lf 1153061709118554334) (lf 15436529766)) (node (lf 10920688686960707141640) (lf 1540282755446259734) (lf 3391797) (lf 16912449636)) (node (lf 12819292339) (lf 59930162274341) (lf 3219847) (lf 12819292339))) (node (node (lf 7674566190327676371080) (lf 12953575585) (lf 8855513644349823500462) (lf 819235)) (node (lf 12684894365) (lf 1695823) (lf 141304224686305) (lf 136352327729216)) (node (lf 1053944579064430754) (lf 2072795) (lf 3227975) (lf 139654620758136)) (node (lf 16711688373) (lf 1071983720075411622) (lf 85772107743256) (lf 16711688373)))) (node (node (node (lf 1597575) (lf 35738221912093) (lf 66527500509225) (lf 86871887822876)) (node (lf 12147925139) (lf 47833655336967) (lf 1024121) (lf 11275165736)) (node (lf 319523) (lf 62128917192783) (lf 3326221) (lf 117661166649416)) (node (lf 16040583343) (lf 69825364451415) (lf 3408225) (lf 16040583343))) (node (node (lf 13355901063) (lf 9298023808194401632412) (lf 1925347) (lf 10940039198)) (node (lf 100615985488019) (lf 57729259986953) (lf 2072701) (lf 15772057652)) (node (lf 56627600613383) (lf 1761491) (lf 3309863) (lf 15033204832)) (node (lf 12282405043) (lf 122609976598687) (lf 3375473) (lf 12282405043))) (node (node (lf 110510650499205) (lf 140200551833775) (lf 69826572574767) (lf 139648580960286)) (node (lf 10805780629) (lf 1794253) (lf 1148555359906676926) (lf 16644489336)) (node (lf 10920940892388331913224) (lf 122060220809366) (lf 3277119) (lf 136354877866086)) (node (lf 12819292311) (lf 1612349146718330950) (lf 3383707) (lf 12819292311))) (node (node (lf 1543675923) (lf 1614019) (lf 13577312605488242360368) (lf 1925283)) (node (lf 1302559) (lf 7449731143) (lf 141303956250817) (lf 13423370312)) (node (lf 11879686285) (lf 1843357) (lf 3424585) (lf 11879686285)) (node (lf 16711688345) (lf 57731273498697) (lf 98966247473176) (lf 16711688345)))) (node (node (node (lf 1409359877) (lf 95509714830349899919687724) (lf 136904835915945) (lf 12215091228)) (node (lf 12147925125) (lf 118211393167559) (lf 1024053) (lf 138549740404776)) (node (lf 1859747) (lf 53331750363153) (lf 3375385) (lf 15772221512)) (node (lf 35737416622121) (lf 123710025195735) (lf 3514795) (lf 35737416622121))) (node (node (lf 22541666164743) (lf 35738356146207) (lf 62129722662989) (lf 105563719991326)) (node (lf 118208171532423) (lf 12101532526851584983048) (lf 2089087) (lf 139650057355316)) (node (lf 127005875364007) (lf 14430134419) (lf 3457321) (lf 136354475212896)) (node (lf 12282388627) (lf 9371954918371161129118) (lf 3539313) (lf 12282388627))) (node (node (lf 7379454317793767399558) (lf 9371810785588751548574) (lf 110621361574202983892762670) (lf 1490979)) (node (lf 50029725442067) (lf 1794243) (lf 141304359002305) (lf 13087801408)) (node (lf 483373) (lf 1794139) (lf 3408193) (lf 16644923512)) (node (lf 12282405033) (lf 128108608413863) (lf 98965710602256) (lf 12282405033))) (node (node (lf 10403111059) (lf 1613893) (lf 9445818464107210014928) (lf 16912769148)) (node (lf 105014166282391) (lf 14027448519) (lf 3162371) (lf 819267)) (node (lf 15906349229) (lf 1679517) (lf 3244363) (lf 15906349229)) (node (lf 4228358203) (lf 62129454243881) (lf 13087473688) (lf 4228358203)))) (node (node (node (lf 10000375941) (lf 139100906021021) (lf 136904835670185) (lf 117658213859356)) (node (lf 17044108140551) (lf 118210990497927) (lf 17249018089) (lf 12080144436)) (node (lf 29139809902597) (lf 114912858284177) (lf 3490073) (lf 139651399532616)) (node (lf 62126769446957) (lf 123710025162911) (lf 3424615) (lf 62126769446957))) (node (node (lf 40133852209157) (lf 11732696719070832476190) (lf 139104396091565) (lf 117658348077086)) (node (lf 1253401) (lf 1044949476249747652) (lf 210015244501054) (lf 13423263816)) (node (lf 8486322021408760414342) (lf 52232641372183) (lf 3244331) (lf 876644)) (node (lf 1387141674136010772) (lf 23623114832) (lf 3449251) (lf 1387141674136010772))) (node (node (lf 1171471) (lf 1441187619047702576) (lf 140203773452495) (lf 1597603)) (node (lf 33537051025429) (lf 1712333) (lf 141304358904033) (lf 12885721152)) (node (lf 1433763) (lf 16846151899) (lf 3522881) (lf 136355548954736)) (node (lf 16711606441) (lf 1071984270166999238) (lf 9664495632) (lf 16711606441))) (node (node (lf 15944596496403) (lf 11953940561512599404548) (lf 9445818464106941382832) (lf 105564391079976)) (node (lf 88521357598865) (lf 16040714439) (lf 3252619) (lf 16107044931)) (node (lf 7449485359) (lf 53332690034775) (lf 3359055) (lf 7449485359)) (node (lf 12819325107) (lf 62129454227529) (lf 10201366552) (lf 12819325107))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16423b5c28d0681 0xeec3b6c51b0b7e 0x90412381668edf 0x12c02880148483) (w 0x1462e5859a8097 0x145c2868581068d 0x166e1c48247818e 0xd323b8c389068d)) (q (w 0x173c2c04773875a 0x12f23bbc56d0eeb 0x120c26347798892 0xd0c3ba85168ef7) (w 0x1dfe054834e8efb 0xcea3c0c5cf0b99 0x120c3c1c0970506 0x1dc605087708f0b))) (q (q (w 0x1b7627284e30db9 0x1ba23c3c5cb0aad 0x1baa26ec4dd09a2 0x137626e876909ca) (w 0x17343c4c5cf0b19 0x12823c6c3bd0f17 0x135c373478f89a2 0x1e4626e87650ece)) (q (w 0x16162d085b50b09 0xf8a2d0c7890b01 0x165c2ca4789826a 0xef43c9c55d0b2b) (w 0x151a12fc25f0f2b 0xa741a847978f0e 0x1e6e25184b48f33 0x1e761d8829f06a5)))) (q (q (q (w 0x15e23cfc5cf0aa9 0x56416485430b16 0x1e8e04780148f43 0x523d2c2f10681) (w 0x141c2a247a7853e 0x8c4130454582b2 0x1dfe1d8877e8f53 0x1eae1b4837705b1)) (q (w 0x151a3d6c16b02cd 0x1c1400a47af8b96 0xa7c1a847058cea 0x1ece12581668f63) (w 0x98a2e6c79f0b99 0x9c43d347978f2e 0x1e9e24583508f3f 0x15642dec5bf0b79))) (q (q (w 0x1ede2e7859c8f6b 0xb622a1c54302b1 0xd0a3dcc35b05c2 0x1eee2c6850d0b02) (w 0x2ae05580a70029 0x18ee317863b0029 0x1ef615082990e1d 0x79c09d81610371)) (q (w 0x1c4a3dfc11303da 0x1f0e38e87c1892a 0xcec17082d906ce 0x126438947c58e2e) (w 0x25c3e4c6a30f8f 0xd3c3e28073002a 0x1e8a3e2c32f0226 0xdd43e147a3812e))))) (q (q (q (q (w 0x1c5e38b835b05b2 0x4840d18797037d 0xa9438b87c48f2f 0x1c8a38bc03104e2) (w 0x1f1635287c38932 0x8bc163801d0389 0x54140837505be 0x122c198833305b2)) (q (w 0x6cc1ae848c803b 0xa0c140801505b2 0x763d1801d0676 0x76c09d815b02c2) (w 0x36c3e281e703d2 0x187a245c7250226 0xb1a245c48b0f56 0xb64025828105be))) (q (q (w 0x13c2025c3310666 0x133c3e2c44508f6 0xd6c1b3835d0f97 0xcec14082bd05b2) (w 0x52025c2710096 0x12c045c0910116 0xd741bd404b84e2 0x24619d87ab050a)) (q (w 0x2ae05581b9091a 0x2aa15ec32f069d 0xcea055c0cb014e 0x22e04580cb8f72) (w 0xcec26782850f89 0x2c400a80970122 0x24619782710696 0xd3a142c4950bfd)))) (q (q (q (w 0x17c2045c32f0116 0x1a6a1a5c5ef03b6 0xd2c3dcc1e103d6 0x22c0b080aa8697) (w 0x44c0f086cb0276 0x125c30540ab865e 0x5041dc80ab0f8b 0x1232055c34b0376)) (q (w 0x29c0dc87cd8966 0x5840b1832f0116 0x1e5c2ff408b8276 0x1f3e065834e814f) (w 0x1f462f681350be1 0x15622e4c7870b91 0x12a3c3c5350b7e 0xf5c01881130532))) (q (q (w 0x1eac00e404b87ba 0x76c09d815b02c2 0x7608981e703d2 0x17bc3e9c4990bfd) (w 0x9c414c801d0fab 0x18141ed83d70062 0x1f662c683ba8faf 0xd043edc5810a1a)) (q (w 0x18343efc3870fbb 0xa242f881cd099e 0x17cc272860a8fc3 0x128210ac20b042a) (w 0x1f1424284830f9a 0xcf415282fd0fc2 0x1f3a3f0c03104e2 0x7cc3df807900ea)))))) (q (q (q (q (q (w 0x5041ae848d0392 0xa8419787d105b2 0xc413887e10bf6 0x1f5c30283db07ba) (w 0x181a03ac5ef07ae 0x17cc05584e1014e 0x32c03e85f103ba 0xb2c25082150c0a)) (q (w 0x7442f840a7865e 0x1f4419780a7069e 0x9c403a82cb054a 0xf5c3eb83db0062) (w 0xde43e240758bde 0x1d603a85e70bde 0x1744053c5bf0b05 0x6ec1a540ab8682))) (q (q (w 0x98203ac075042b 0x16041a045838476 0x15ba3dfc50d0b03 0x1f3e2c8856f8b7e) (w 0x1f5e1de87d18572 0x13f23f0c4a3098d 0x1f8e000853f0b72 0x59a2c0c3870b01)) (q (w 0x16fc29a47e5844e 0x1f922d8c5b10a6b 0xe1c1a0421d843a 0x87c11581668fcb) (w 0x14162838504843f 0x5220dac1b50919 0x1e4c12e45078242 0xc541df47e78776)))) (q (q (q (w 0x11fc0b884768fd3 0x1fae3ed877082e3 0x11123f6c3d70941 0x4ea0b8c47702e2) (w 0x59a0a8c18702a2 0x2842cd44778956 0x15ce2cb85728957 0xc540a682b90a72)) (q (w 0x14822cdc1a3081a 0x1fbe06485218a16 0x23f8c3190779 0x32227ec4ff09fa) (w 0x11c2cd44ff8ede 0x1fd602180c68fe7 0x14ea3fbc5450b59 0x1f3c15a453b8a16))) (q (q (w 0x103415c42b5877e 0x1fee02387f9862a 0x562285c50b0a91 0x1f3c1df45498fc6) (w 0x11c18a82b48fc7 0xad636c867f0dca 0x562159c3150565 0x11c15b453f8a7e)) (q (w 0x1ffe20387428ffb 0x59a2bbc5770591 0x16ca10dc2250436 0x16ce2c982258b6a) (w 0x1d22400c3bf08e2 0x1d82401c74709a2 0x1d8a402c4d109b2 0x2016402876909c2))))) (q (q (q (q (w 0x151e2a385cb0a31 0x14742b8c5b50ae1 0x11c3fc80c9100f 0x3243b683be8ff3) (w 0x13e427b80009013 0x13e62da853689ef 0x26c1a345378a3a 0x1fae1c487ea8b6b)) (q (w 0xeea218c43108ed 0x48436f447786fa 0x20362df851a9017 0x2046061880f8ab2) (w 0x13223edc7db0fc9 0x44c0a848138946 0x20560ee86c082a3 0x28431a48178db6))) (q (q (w 0x114c11a87f69033 0x1fde25d84bf030a 0x1b0240dc03f0191 0x59416c481d870e) (w 0x1e41b381658372 0x1e619d87cd05c2 0xdd41b381650919 0xd3c03c80730966)) (q (w 0x44c13882a1065e 0x1e61be881d07b6 0x1fcc3de848b0e1d 0x1b6c39287270d0e) (w 0xc4095828904e2 0xaf40b2c3db07ae 0x1c3a245c13503a2 0x1b6c39386870fe6)))) (q (q (q (w 0xe1c24580788967 0x1e627084e506fa 0xef42c6850d0b01 0x160614487da8a1b) (w 0x122c25983490f99 0xf6c09582890b02 0x1fb403c84e109ca 0x1e60e4813500ea)) (q (w 0xa740b282890fbd 0x1384272813500f2 0x1b1203cc0750fda 0x122e34d83498932) (w 0x122a2c0c4990dbd 0x1344369407980f2 0x1f363f680790f7b 0x82c04287971005))) (q (q (w 0x1c7c14c87ab0c5a 0x1f3409a86990fe6 0x137440286b70eba 0x4ac144827100f2) (w 0x1fb426884af00ea 0x7614c801c80f3 0x7a434c87f30e3e 0xa2426e88050eba)) (q (w 0x12bc1ed83d70256 0x1376138803109a2 0xf5c01882710039 0xd9c16c401d87b6) (w 0xa94197833b05c2 0x1f7c259475d84e2 0xa8409582890282 0x1384272801d0eba))))))) (q (q (q (q (q (q (w 0x9c408980310f46 0x1d43f6807909ba 0x1f6e0ed813a8f9b 0x44c0a087cd02c6) (w 0x14323e6c0790062 0xc5415084b3070e 0x1a4c00e86850eba 0x1e8c09582890d22)) (q (w 0x7a413881130062 0x138403c84dd0f9a 0x1e603a87ed09ca 0x7a4259c1db0cf9) (w 0x19243f9863c89bb 0x9dc3f580f9056a 0x59419d80e701ca 0x120c25684cd09b2))) (q (q (w 0x1d41ee812b0512 0xa9417e82d300f2 0x1282072c03104e2 0x133c222847b09e2) (w 0xf5c0f3822f01ca 0x7a408987a307ba 0x56c26e83b900f2 0x61c0c5818d02c2)) (q (w 0xa9417e82f70596 0xc40b1801d04e2 0x1eac0f3822e81cb 0x1e413880e50542) (w 0x3960b1816102b6 0x2f41df83090121 0x123428481b30b22 0xb64063835d0a36)))) (q (q (q (w 0x79c02382e10136 0x32c38b833b069e 0xee415084a1065e 0x1d41ed83dd07ae) (w 0x44c01887a300f2 0x62c0ad84dd04e2 0x58c00e8137030e 0x24624287ca80eb)) (q (w 0x120c23d84cf09e1 0x4a4011833b088a 0xf5c2508091038a 0x7a408987a307ba) (w 0x62c0ad83b900f2 0xbdc16580e5030e 0x9c403a82a505fa 0x79c0188163003a))) (q (q (w 0x98c40780c6803b 0x1d602380c68047 0x44c0f4801d0fb5 0x21c064401d8062) (w 0x32e24b86d08123 0xef2072c4970dd1 0x31a07cc3470b42 0x28431e4161900e)) (q (w 0x63624c874682cb 0x11c318422f80f2 0xe3425f42b58c7a 0x1a1c1c3869886bb) (w 0xccc0db848c895b 0x23406c807a89bb 0x1f43f78598811b 0x125435440d98776))))) (q (q (q (q (w 0x146e24b801d0a13 0x7428d822f0d69 0x1e63dc801d80f2 0x8be1308793077d) (w 0x14c228dc1e10039 0x7c404545318b9e 0x9c408982a10942 0x741ed83d70062)) (q (w 0x22e28d80790376 0x97a1edc1f10039 0x185c31a820b0476 0x1764035810501fe) (w 0x166c18a8035008a 0x1b040d183870d7e 0xc0417b82890d9a 0x114270847e808b))) (q (q (w 0xf6c09d867d030e 0xf741eb81130256 0xbdc28d8079003a 0xc4138808b054a) (w 0x128427286b8808b 0x11628d83d7008a 0x114250851b0f79 0x62c025404587ae)) (q (w 0x54409d815b02c6 0x11425081f103de 0xee41eb80310226 0x146c368851b003a) (w 0x53200ec079092e 0x204413140318b62 0x12e197833a808b 0x10340a685370191)))) (q (q (q (w 0x112425d4079808e 0x3fe2df85d08117 0xd42082c39b0699 0x1c1209dc0b3066e) (w 0xe9426541518166 0x61e17f846882c7 0x11ba0c5c2710f45 0x3fc2cf425f8b5e)) (q (w 0xf5e19083c281ff 0xf6e190839b0785 0x1eb21eec5310b39 0x24c19d451b8312) (w 0x2298c32f0127 0x10143a145058a0a 0x93c3d9459d8816 0x167e2e684c0849f))) (q (q (w 0x157a2d0c447099d 0xa341e9455f8ac2 0x88c10c81668b63 0x149e2b085268433) (w 0x16fe36882130c2d 0x1334265845d0861 0x1c5e2af82608d23 0x10c40b3824d0995)) (q (w 0x840b981288ebb 0x44c09f40218222 0x5ce08a81b8827f 0xa9a0dcc42d08cd) (w 0x9d41e242a784e2 0xa9613882a4878b 0x4f2143c26f050d 0x10b4234413d8226)))))) (q (q (q (q (q (w 0x110e215844288cf 0x4a2215c42b0889 0x44428d41298222 0x61e2168186888b) (w 0x4c221dc4270875 0x43c0994131821e 0x9fe135827e8267 0x115214ac26d0529)) (q (w 0x9ac13e44558852 0x115e214845684fb 0x49a229c42908a5 0x2dc3ce4127821a) (w 0x146e1f785b088d3 0x22d8c3930f49 0x13ec00045038a06 0x6280800089f7))) (q (q (w 0x562280c53d02b1 0x15e416441598a82 0xb262bd82c88a7b 0xbd216ec57d05b9) (w 0x16241ac42f58afe 0x14962e7852486b3 0xd6217ac5cf05e9 0x172c16e43598b9e)) (q (w 0x147e2cb851e85bb 0x13ea291c5610a45 0x171c28044fb8b8e 0x14b62dc852c8a03) (w 0x22a0c5b90acd 0x16ac0ac40018b56 0x15862c5856882b3 0x14f2281c58b0a05)))) (q (q (q (w 0x154c2a8453d8b16 0x14a62a985288aa3 0x143a2a5c5530a95 0xb4400a450f8aa6) (w 0x9ce139801485a3 0x52137c26f0029 0x9d400a427184e2 0xb36166801484eb)) (q (w 0x5216bc2d70029 0x1be400a45538d06 0x15a637780148acf 0x522bcc6d70029) (w 0x1c3400a457b8e12 0x15fe38080148afb 0x522c4c6f30029 0x1bf400a458b8d7a))) (q (q (w 0x16ae2fb80148b2f 0x522dcc6f50029 0x177400a45c78d42 0x5630d80148b97) (w 0xb62009c01305b1 0x2416c45cf8cbe 0x3e00782d88013 0xf1216cc66f0b9d)) (q (w 0x45c13a43c5822e 0x154e328855284eb 0x15a22b3c6690acd 0x196c2bc45698cc2) (w 0x15ee33b857a8af3 0x15fa2bec6790af9 0x198c2c4457f8ce2 0x162e32c858a8b13))))) (q (q (q (q (w 0x16aa2cbc66b0b2d 0x19942dc45ab8bd6 0x171e32a85c68b73 0x522e5c5d50b95) (w 0x83431540158c22 0x101438945cf8416 0x4c38245d5881e 0x17763ab8009001e)) (q (w 0x17de351828d0d55 0x186e35884490d55 0x1c4a32fc23b0da5 0x1d1a337c3fd0812) (w 0x1aa2341c48f0922 0xd42350c4910926 0x1fec38d46bd8136 0x98a36bc289053a))) (q (q (w 0xc5415d46ef8402 0x1bd63f182ba8de7 0x16641e3853b029d 0x68c3f486f51002) (w 0x132a37cc315008e 0x111c23646fd8946 0x69c0b347018866 0xd403641a78356)) (q (w 0x50408c8021029e 0x1c261c084be80db 0x1c3618783130591 0xeea3cec0830191) (w 0x1c342a6823f0706 0xe0e0fb85450a02 0x12e623784b90779 0x11b22a6c1a304c5)))) (q (q (q (w 0x5223d1c4270852 0x12e2086c10f021a 0x1452087c5990b6e 0x9c052c0a50002) (w 0x14f42d3843a8973 0x14563c583ba8877 0x1d122d3c1d50d9d 0xeea3d2c40b0802)) (q (w 0x92431a47ab8702 0x91432747ad8da6 0x110a121c7ad0486 0x1772122c4b505c6) (w 0x204c37e8303074e 0x1f408c81c48f5b 0x2034064814f0f67 0x2c413a47bd8a6a))) (q (q (w 0xb041a88283016e 0xcbc24683c5053a 0x1f361bc86228f97 0x1f323edc3790c59) (w 0x428947e38922 0xd3c05b826e8003 0x5ac09445138366 0xdf428981c500da)) (q (w 0x50419d82830776 0x16542e2853b065e 0x179438f806d8b86 0xe341dd41298cf2) (w 0x144e248874882d7 0x53403f80830971 0x14ec29080c9018e 0x162c04d87b08973)))))))) (q (q (q (q (q (q (q (w 0x1f404780970186 0x148419787a500da 0x1b123f5c6590b8a 0x1fac2ec47ed8922) (w 0x1fbe14e834c8fd7 0x112425c8645056a 0xdf41978141071a 0x19160ea87ec856b)) (q (w 0x7dc10b82390a89 0x143c2a5805b01c2 0x8f4107826280b7 0x1c402d815702aa) (w 0xdc282807f0186 0x14842af84b9007a 0x154429d810d0a46 0x38624886de80b7))) (q (q (w 0xc642e2805b0476 0x16543d5870d0626 0x170411287a30b86 0xa7c2bc405b893a) (w 0x2e4047809706a2 0x55e32d832f00da 0x55c10bc35d0c6d 0x9842ed86d90d72)) (q (w 0x157c25781bb00b6 0xc242dd87810b8a 0x16541df8319062a 0x15f20abc49d0b86) (w 0x23c04b8351053e 0x8dc32781290172 0x984131820f0706 0x55c37586d30e3e)))) (q (q (q (w 0x14ec086855f0fc6 0xc5418487a30b8a 0x170411283bf0632 0xcbc24e85c30b2a) (w 0x189422483d08253 0xd440e9829d0256 0x185c30e81af0172 0x18641308231065e)) (q (w 0xdf425f41578c5a 0x98435c80b9069e 0x157c25781bb00b6 0x171419785bb0f02) (w 0x5e409e423d893a 0x74c1c1829d053e 0x2e4118820f06a2 0x1c7c1308263035e))) (q (q (w 0x55c11e86eb0da6 0xc5409483790212 0x5041dc80bf077e 0x16542dd87b70abe) (w 0x171429d810d0b86 0x12742e082250f46 0x4a6322832f0f4a 0x11a404780970af1)) (q (w 0x196c2ed86d900da 0x1f2c0d787ea80db 0x43407784b9006a 0x4f63d285c50a76) (w 0x12341aa83d90789 0x55e35f81af0172 0x8c4267842d027a 0x157c1d8806d04c2))))) (q (q (q (q (w 0x1b63d2832f0b8a 0xa7409ec4770699 0x1ae40d7848d078a 0x5e619786e30db2) (w 0xce41e2829d0581 0xd40d781c5091a 0x191c31a863d0232 0x60411b8149029a)) (q (w 0xcbc3d1810d0706 0x9841df83150612 0x1b40bc8263041e 0x171429d855f0fc6) (w 0xc5418484b70c8a 0x4a425183bf0632 0x170411285c30b2a 0x422036c7a5093a))) (q (q (w 0x2e41a7438386f2 0xec41bc861707b3 0xee405f8383065e 0x1ae40d787ca8707) (w 0x22287c6e30db2 0x6bc0d9858b052e 0xcbc3e58469069a 0xdd41b381570762)) (q (w 0x98411884cf085a 0xec425c80350a1e 0xe0c06d810901de 0xefc184831500da) (w 0x2fc32281290946 0x170c2ca855f0772 0x12742e2853b021a 0x1bda036c32f0f4a)))) (q (q (q (w 0xb02036c06d0922 0x124439140db8536 0x18a2036c06d0253 0xb842ee415786f2) (w 0x1e6c17187ac8707 0x11a614b8772885b 0x143e1ba83670bb9 0x17722a5c32f08d2)) (q (w 0x2e41ab834f075e 0x8ec2a2864b0e1a 0x9840fb820f0472 0x157c0ea86e704c6) (w 0xd5e38187550ce6 0x1d5c1e286d70279 0x2ec3824551865e 0x177414b813b06a2))) (q (q (w 0x154424684a50f0a 0x18a41ab85750b32 0xc5438d837906ea 0xd5e36781af065e) (w 0xd3c1d783a90bb9 0x160c37344a58172 0xef42cc855f03aa 0xdd42524583871a)) (q (w 0xd5c2c1864b065e 0x1b439486cf0ece 0x1ef42c883be86af 0x152c38d8047062a) (w 0x1e9436781af06ae 0x140a036c06d0e52 0x11241e7435780fe 0xa2414e874f094b)))))) (q (q (q (q (q (w 0x3c00985788b07 0xf1c23845db8012 0x11c18a82bb029e 0x16c11e82168c8b) (w 0x16ec3c084af0376 0x16e36d849d0daa 0x11bc1be83d90569 0x1ae4197805b077a)) (q (w 0x4342e082250daa 0x18642e185950a76 0x17142af82630db6 0x8a410087a5093a) (w 0x5e202dc06d0442 0x191402d86eb0946 0x89413186df0db6 0x157c29d85730b2a))) (q (q (w 0x12742e285c30b82 0x1b411082010f4a 0x2ec3c2870480b7 0x154409d8351091a) (w 0x1d9c2c186cf035e 0x191438d832f0a96 0x8942ca87450f4a 0x15743db85350ade)) (q (w 0x98c2aa85590ab6 0x88402d87290dce 0x1bf202dc06d0402 0x754362406d89ae) (w 0x27c06341798dbe 0x2e431b409f806e 0x8a635e80c6842f 0x16c0d1849102f1)))) (q (q (q (w 0x8f63c084be82f3 0x68c15ac5a70dcd 0x1ec202dc17900b6 0xebc1a94179816e) (w 0x152e02d868287b3 0x1d942a8c4950e89 0x16e02d854b0b07 0x12f20a8c0bb02a1)) (q (w 0x7d20bfc17d02fe 0x52a2a5c1c5035e 0x148401b80c7004e 0x134c3f045bb8a76) (w 0x191612886fc8c6f 0x152a000c0010111 0xbcc1e740898232 0x14842e2411985da))) (q (q (w 0x9f616d827c85db 0x12fa179c4290975 0xbb424e454b846a 0x9740fc80f285db) (w 0x27c27e853f0466 0x11c15c409f814a 0xef417584ba81e7 0x1bc00041f98716)) (q (w 0x16ec3d980c88003 0x1c4a2ddc521006e 0x31c2b380470f06 0xcbc04d80bb0166) (w 0x17143628521057a 0x16541dd837d093a 0x159a323c49d0b86 0x1b5e0048013001e))))) (q (q (q (q (w 0x53a323c4910c8d 0x1e623c2c123007a 0x9c00047ad865e 0x4340a680c70192) (w 0x43617680c28003 0xbb60648537029d 0x2223d8c5730b85 0x226064814f00fa)) (q (w 0x1ece13187b50939 0x2223dac0b903a5 0x50405f85210a76 0x176e37185da8113) (w 0x1e6a371c45b0fc1 0x1f2e11387bd887e 0x1f8e04d812b03a5 0x31a3f5c01304e1))) (q (q (w 0x26c1dd87f38eda 0xcbc1a6835106fa 0xb1419585de9003 0xfa440080350086) (w 0xfe439e829d0b3a 0x101632385d5080a 0x1bc28287ab0591 0x191e22e821c8bab)) (q (w 0x20060cb819d0a85 0x1622402c4d30f95 0x1c940098009001e 0x4a620281288e4b) (w 0x10161de87cf0575 0x8fa11ec23d0aa9 0x1e1c0a6423f8a9e 0x12e4000454f84c2)))) (q (q (q (w 0x166413d85210a76 0x602383bf0dea 0xd3a25cc1290aa1 0x2ec1a8415182a2) (w 0xa5c1c147cf853e 0x1ec09d833b06c2 0x1f3c38280b3011e 0xcbc3c181af02a2)) (q (w 0x1f2c12784ca82a3 0x9721c1c4a309a6 0x1bbc04448078abe 0x1f441df40898abe) (w 0x141409783d28ddf 0x1774150874f0106 0x324037837506ce 0x15643db880d018e))) (q (q (w 0x18a4102825d0aaa 0xb243d0823506f2 0xd5414486ef0622 0x1c0c3aa8673065e) (w 0x65c0238745080e 0x83c2a1412f833a 0x98413182350472 0x53401385d48fa3)) (q (w 0x203429a80c70192 0x9ec31487d10ab2 0x166429e82b706f2 0x22414483110aea) (w 0xcbc09783550002 0xe041c6864b0172 0xdf41c187670716 0x1d5433986750376))))))) (q (q (q (q (q (q (w 0x16c3af87030eae 0x101c25c87650dce 0x1b3c38d80470e8a 0x10b2000c1290e52) (w 0x1f2c12788130c8e 0x1d943ab867509a6 0x81411e825c825f 0x1444178806086ab)) (q (w 0x9ec01484fb013e 0x157c20386f50dde 0x31c064806f0a4e 0x11c1dd85990a42) (w 0x27e2a587a080c3 0x87409b83d30e9d 0x29409585bb0052 0x19d4118823b03a6))) (q (q (w 0x101c38187570ce6 0x1bc04d86cf035e 0x11c29080c70192 0x97406f835880df) (w 0x1edc2af808300de 0x55c02385210192 0x1841858311013e 0x1e040d08197033a)) (q (w 0xeec2cc858d0112 0x1b3c000812f0ece 0x1ca438187550ce6 0x1d94373805b0ebe) (w 0x11c3a284070972 0x322000c1290e36 0x1e04260405b901e 0x1be2cf826080c3)))) (q (q (q (w 0x4a439481510d9d 0x609485a70002 0xd32044c32f0fdd 0x36419d40a5852e) (w 0x37e1ad83b681b3 0xcec094c2e1050d 0x546002808f025f 0xeea178c515097d)) (q (w 0x76c35f43838b2a 0x12e60238001085b 0x59c10e843f0969 0xd3401780bc8a23) (w 0xcbc0a88515869e 0x42a5c1db017e 0xcec13b82b68b3f 0x9c428e80970ae2))) (q (q (w 0x26c05b8289018e 0xcbc0a8834f069a 0x1964203859f016f 0x12e421681db0d8a) (w 0x24143459f8002 0x3642eac2e10b77 0x1b2c1be83a7075a 0x12543684647865e)) (q (w 0x148411447cb8d8a 0x12fc1db85d305fa 0x64a114c37d06be 0x16ec0018305027e) (w 0x11d4239835b050e 0x70c25a833b087a 0x6c412b85110382 0x10441e28229091a))))) (q (q (q (q (w 0x197c3e584e10942 0xee431a86470da6 0xcbc32c86cb0d72 0x64e2ea833a827f) (w 0x25c2c58375001d 0xea41d787cb0326 0x1b2c1978151027e 0x6c6007858a827f)) (q (w 0x5042cf81db027d 0x14f209fc4b90002 0x16320e0c38b0702 0xcbc06c406180c2) (w 0x70e14486bc81b3 0x1282114c4110941 0x1e4c1dd425789b2 0xd7e268879a850f))) (q (q (w 0x19221c0c0470859 0x15c43fd8671016e 0xa2404d80c70a3a 0x2de197834d069e) (w 0x31a1c5c40d0ffd 0x12e60a684758a6e 0xe2c05b80ef0a95 0x409f8381085a)) (q (w 0x36413b8404816f 0x76c36640d9862a 0xe04216838b01b2 0x4fc00080b706fa) (w 0x3661438260816f 0x32409fc76d0779 0x40f380b68703 0xa5c14f87ea816f)))) (q (q (q (w 0x7140ba842a853f 0x196073806508f6 0x3b2073c1db0c69 0x1a2010c1c50042) (w 0x8410d80eb0352 0x162c0d9807700ca 0xedc18183050092 0xa7c1a68351058a)) (q (w 0x196404a836906ee 0xcbc3c186170d96 0x860a083b90656 0x842ef84950bc5) (w 0x127c0ed84e109b2 0x9ba010c001016e 0xcec032c013001e 0x196404a836906ee))) (q (q (w 0x1a619786170d96 0x1d4c009800f0afd 0xa041b4806480ef 0x18ac3ac80950676) (w 0x19619787830cee 0xcec14083690dad 0x12543a08623012a 0xcbc268846900ca)) (q (w 0x1943ed84f080cb 0xde430b40658772 0x19425b84f1012b 0x76c01080658772) (w 0x1f2a010c001016e 0x13443e540eb89c2 0x152210dc1db01db 0x34c0688037023a)))))) (q (q (q (q (q (w 0x4ac078854f0292 0x1e141a883e50136 0x1b1c2928535053a 0x112422785550ab2) (w 0x68c0378261088e 0x195c32f838d0802 0x1b1436686bb0d92 0x86c068c6b90da6)) (q (w 0x127c0ed832f01d6 0x405b802101ce 0x34e19787828043 0xd32073c4950acd) (w 0xa7a075c297075e 0xaf41a883610502 0x23c058807b0676 0x1ee069832f0366))) (q (q (w 0x34c03d81790b15 0x1ee32c86cb065e 0x8400081db016e 0x3b607680008043) (w 0xd44162802d00a9 0x1940348297063a 0x34c1978141017e 0x1f2c27080d0805b)) (q (w 0x18d4076832f005a 0x424f81db016e 0xf12010c02100c6 0x8f4130402d885e) (w 0x76c03d802080ab 0x1ba010c001016e 0xcea031c65f071a 0x6cc0d84065811e)))) (q (q (q (w 0x128c1ba848d06ce 0x11a406986cb0f96 0x105401681db065e 0x63c0dc40698942) (w 0x3b6171835e81a3 0x2dc000802100d1 0x5e624a874880d3 0x1124031807b0c69)) (q (w 0x1b3436386d30346 0x105420d81db0d72 0x2dc00080210942 0x1e2c25d402180d2) (w 0x79c01040638776 0x12543b440218002 0x1ee22d817080d3 0x401081db0d81))) (q (q (w 0x117412984c88003 0xe3411d806e8043 0x5c627084a0816f 0xef20c7c2fb08cd) (w 0xba41e741198232 0xd3208cc11905d6 0x16542e141b1874e 0xb94074805c8437)) (q (w 0x19c035816f003e 0x3a6112846e803f 0x1a4a11ec7bb0775 0x204a171c68b07fa) (w 0xbf415342e589ae 0xcdc175c351069e 0xc7622484c085f7 0x761ef801d07c1))))) (q (q (q (q (w 0x1412195c3890779 0xb241a1809d0146 0xa2c2d882f4866f 0xf3a17ac775089a) (w 0xafa1b0c3470b0a 0x1dd41a243c5853a 0xff622e84cc87bf 0x131a215c4a3099d)) (q (w 0xcbc3bf442f88b2 0x11ee3d882b688cf 0x127e22d83a10999 0x1332288c45f07cd) (w 0xa741614537874a 0x116c1d984cc8a93 0x7ac24c869e8a97 0x126437b454f8dee))) (q (q (w 0xd3c17e83508b0b 0x16c620d82568b3f 0x12822ddc4d10df9 0xb8419d45d5882a) (w 0x177e150877285c3 0x1282323c3ad069d 0xcbc1a646bd89da 0xd34017834e8eb3)) (q (w 0x132a3c1c32f0eff 0x1332068c4c701a2 0xcbc082478b88b6 0x1ec619a877e8f27) (w 0x15623ddc41d0941 0x68c23747d18ade 0x1fbe20d84a08fd7 0xf4c37d47ff89c2)))) (q (q (q (w 0x20462488702901f 0xb12212c1410849 0xe241dd481d8532 0x2086153834c903f) (w 0xaf21a7c335069d 0x153c4084823815a 0xb3c1db454f8dee 0xede1188716859f)) (q (w 0x4ca371c3a10dc5 0x83412e452d8a5a 0x204602782c08e2f 0x137c165832100f5) (w 0xf4c0c1813080f7 0x102424e4131879e 0x3c00985aa8307 0x204a204c6050012))) (q (q (w 0xde43134605849e 0x2403b4825810a 0xcd40d840778ea6 0x64418381b88363) (w 0xc1e17482948323 0x12aa19ac3870685 0x1bba3a9c047051a 0x2b41a846ef862a)) (q (w 0x19cc2488666904f 0x15042d4467383b6 0x20a602180c88a83 0x204a32bc6730cad) (w 0xc641df467388b2 0x20b61be808a9057 0xa961f082ff0549 0x194a417c4e30941))))))))) (q (q (q (q (q (q (q (q (w 0x194e33386570932 0x17d232bc45d0431 0x134c339454f8a9e 0x191e19786468beb) (w 0xbea1f5c3eb0949 0xb5403d42fb8016 0xb56213843a80f7 0x16217ac39305e9)) (q (w 0x54202bc0570006 0xc3417a40598666 0x194c041835682a3 0x85e10b86b885eb) (w 0x1ae21abc4d50fc1 0x2741a2443b83b6 0xa341e744a5851a 0x19ce3a086d68ccf))) (q (q (w 0xd0a36bc4a30919 0x12443b34831813a 0x20d614683449067 0x1cb241bc6830ec9) (w 0x193a396c38d0712 0x18fe396863f070e 0x19bc3a184030e31 0x130e261848c8c9f)) (q (w 0x19be2b384910e09 0x1cb63a084910ead 0x1cdc3abc4910e5d 0x20ee26887e09073) (w 0x204241ec78d0115 0xe3c25d48118506 0x2841c88342907f 0x21062b582948723)))) (q (q (q (w 0x31a421c4d50c89 0x194c3fb48458142 0x13de32984f68fef 0x141227dc65309f5) (w 0x194c27e45058ca6 0x140e329850289fb 0x15122a1c6530a85 0x194c29f45458ca6)) (q (w 0x140632985008a7f 0x27a0acc65302b1 0x194c3d0409f8ca6 0x200632988008f43) (w 0xd7219bc653066d 0xbf406f435d8476 0x13f42d440df86a2 0x1f94177828f08a6))) (q (q (w 0x7441f242fd8ed6 0x1a1a329c7ad053a 0x194a343c7230242 0x201c2e94653882a) (w 0x11ba1aec23b06ba 0x3c2dc4807862a 0x1cce39980130012 0xb92423c5050591)) (q (w 0xdfc2bb46578cae 0x4d41f34849870a 0x1e0c19788209097 0x1abe24c86ae8f07) (w 0x2102426c4950ce5 0xa242da48418a0a 0x1daa2dac3e703a6 0x114429f484f8eea))))) (q (q (q (q (w 0x2146050824688a3 0x1b2c3a081db0d5d 0x1b2e0de82628d5f 0x1d061c383151079) (w 0x14ba41ac7751069 0x98a098c1310a06 0x10dc3d0483d850e 0x16c13148538872)) (q (w 0xa34055808a90ab 0xa341c783408117 0x215e28188008157 0x216608e819d029d) (w 0xccc0db80af0119 0x6de357872c811b 0x140a357c311077d 0x1412396c0c9007a))) (q (q (w 0xaf242dc09d0146 0xef21cfc0b9073e 0x1404295485d8e1a 0x8e411a85428a03) (w 0xdc05180c490bf 0x210e1d28842818b 0x216c28282930689 0xd0417784ba868b)) (q (w 0x2186183834085df 0xe9412884df0999 0x9442fa486388b2 0x53c0bd813290cb) (w 0x4940df414b8296 0x49c0a441258412 0x5ee0d187a2824f 0x6600b8019029d)))) (q (q (q (w 0x219e08d8209037d 0x14fa434c1f7097d 0x1922119c233046e 0x1164264486b8c8a) (w 0x9060db824090db 0x87a0b3c1b702cd 0x6dc222421f836e 0x93e0db824e888b)) (q (w 0x87210cc1b70431 0x6dc3ae421d836e 0x260db80088ebb 0x3a0d3c1b7034d) (w 0x6dc009400f836e 0x64e0db81928027 0x181214fc1b7053d 0x6dc32b4605836e))) (q (q (w 0x195e00485c6836f 0x162a238c1a308e1 0x15ea437c0090026 0x3c2cb48718026) (w 0x195a439c0090026 0x11b232bc013001e 0x4c2a94875844a 0x843ae48778012)) (q (w 0xff612983fc8043 0x21c23aec25302cd 0x150a438c009001e 0x87243cc2030412) (w 0xc0c1da487b88ba 0x521dac6fd1026 0x560048013001e 0x1cce1d583b30e65)))))) (q (q (q (q (q (w 0x21ba43bc00f10ed 0x112c237486f801e 0x165c20c87888897 0xf8a20cc2750ad2) (w 0x1e2620b82a5854a 0x16822d9c5b308dd 0x157c2db45a186fa 0x3b4221835e8b6f)) (q (w 0x21f62db82608887 0x133a43fc3890479 0x20d428b488188ca 0xe641d085dc906b) (w 0xa6e14d800e9107 0x133a1f5c28d07d5 0x211a07dc0fb0322 0x16c12e4191851e))) (q (q (w 0xa4c148884680b7 0x11be18c846e8523 0x1e54423c1a504c1 0xe1c39b48858632) (w 0x12bc373879109d6 0x1184129881289d7 0x222611d831c910f 0xdf41c386450ecd)) (q (w 0x1fc2445c3890c96 0x1fc618c81a50b66 0x21ba446c0a10185 0x1bf2437c3ab0766) (w 0xc0e25184c90606 0x69c0d584a70489 0x77434d41a784d2 0x10fc12741ab83ce)))) (q (q (q (w 0x9a621d869c848b 0xb8a253c35b0bb9 0x118417242e38b3a 0x1186050864a85cb) (w 0x864111824105c9 0x2400785688433 0x151c0df42e58026 0x15a612681668a8f)) (q (w 0x11e621f816d08f1 0x87c115845d0c09 0x116c25384ca8457 0x10fc21e8605049e) (w 0x134c25186750f36 0x1176126875c887b 0x204a253c1e10d99 0x191431841b98372))) (q (q (w 0x1d761be83890b3b 0x21aa409c04305d9 0x1912435c37d0712 0x151442e47338e66) (w 0x223e01b80c690bb 0x6e2448c0470701 0x7f411641b98606 0x225618a88909127)) (q (w 0x97a42ac04710a9 0x5461868151089a 0x8ca0cdc19b10f1 0x98a119c2370a5a) (w 0x135437142378f2a 0x5ee205817a84bf 0x8aa186c26d1081 0x210c399422b89a6))))) (q (q (q (q (w 0x109e213885289ab 0x1fda148c26d0521 0xfbc333452d85e6 0x1cce050887e8dc7) (w 0x82271c4e30ba9 0x10cc43a402190de 0xedc2cc44338ab6 0x10341fd874c876f)) (q (w 0x121624281d28fef 0x113622684490619 0x19d421e887b0c09 0x51a21ec80509a6) (w 0x74c281812b1002 0x51e04d80c10146 0x94e1d982531101 0x8a2420c44f00dd))) (q (q (w 0x11e425a484389c2 0x17d422c824f087e 0x1a2a23cc4a309a6 0x130225ac403081e) (w 0x122422381d30462 0xa2404d83e307ca 0x1dd43c087e50686 0x11641f04489870e)) (q (w 0x17d608981170cf2 0x1d12183c3070779 0x21be35988538932 0x1284437487589c2) (w 0x21d643a841310f7 0x1d2443fc4990d6d 0x19ec20386a89103 0xabc158850c912f)))) (q (q (q (w 0xab41de42af870e 0x14843ba85990fca 0xe1c15780c90a2e 0xabe3c0852c855b) (w 0xc2c42a8517033a 0x11c448820b0192 0xac624c868b0c46 0x1e0427c88590a59)) (q (w 0x32418585170a3a 0x19ec35480471122 0x11ac1e583790562 0x22043e482ad070e) (w 0x126439742ad88f2 0x1aca286c36d0563 0x1882296c50d0942 0x226e1b6889986f2))) (q (q (w 0x14b427084e70e6d 0x104443742ad855a 0x1952156c875055a 0x1f5415686690932) (w 0x1aca156c25903e6 0x1df406144e78932 0x1df624c87488a5b 0x210642f88410a85)) (q (w 0x1dba43ac09d0a59 0x824420489d870e 0xc1c3f242038406 0x15542ae87750b2a) (w 0x14142b5820304c6 0x324062803d0a06 0x1d0c0d18875113a 0xe1c24c86f70e7e))))))) (q (q (q (q (q (q (w 0x31615483cb0efa 0x80a183c56110c1 0x28c1a142038336 0x12643454307860e) (w 0x214c26880c50ac3 0x155422687be818b 0x11361c3826100de 0x144087827d0791)) (q (w 0x4740a485330a76 0x8e442f81330872 0x13dc2978563089a 0xf2c01b803d0a06) (w 0x68c200869f0d5a 0x2102028c6b70d62 0x166443483bf060e 0x148408e87750f02))) (q (q (w 0x14406482ed0a2e 0x68c20086ad0796 0x1ac435b838710ea 0xc3c186834080a3) (w 0x14d42ca8785077a 0x15642ae80a30eea 0x14413180450aaa 0x68c35b838710ea)) (q (w 0x19ec35484d10802 0xf2c06286b30d62 0x146156887b0552 0x316023812105d9) (w 0x1c7c3a484010346 0x2254389411d8ec6 0x5261c384990e86 0x187213ec4990e85)))) (q (q (q (w 0x82c023830786f2 0x484200879705da 0x1914321430d8346 0xc54448837d0712) (w 0x312186c30d0e26 0x13443a2871b0f4a 0x47413e81a3061a 0x217c12e40c58292)) (q (w 0xfc28182030793 0x30c06481250146 0x16642af85210a16 0x1a642568875077a) (w 0xc543478681067a 0x80e1ba8876824b 0x94432283030756 0x1664290888d0c62))) (q (q (w 0xcac1be859c8873 0x4942688439077a 0x1a143498125862a 0x31606286950d16) (w 0xf9428e844701d1 0x1e414480c90256 0x68c3fc8047062a 0x1ac433d86a3112e)) (q (w 0x1461568051018a 0x1e63af882f0e69 0x12643a2882f0e5d 0x1acc41786a6818b) (w 0xc32028c051018a 0x52413e811d09a2 0x1a12062c853082a 0x1a2c3498415024a))))) (q (q (q (q (w 0x2022062c0c50d2a 0x10543518047062a 0x31435986b10cf6 0x135410f80ec818b) (w 0x19943208621110e 0xdb439740e989a2 0x496062850c823b 0x4940a4c36d0d4d)) (q (w 0x1461568051018a 0x1f52012c0250265 0x219a028c48b00a2 0x12ec42f85d30a16) (w 0xe1c43a806f0a06 0xde01e80370346 0x1664433883f10b9 0x145c29087af0f02))) (q (q (w 0x32411a82390a32 0x68c1c3803700de 0x3161b38202806f 0xd22092c5b30779) (w 0x1a72099c58103ba 0x87e34d820383ba 0x30a028c0510266 0x14443742ad8eda)) (q (w 0x28429640518d42 0xde4308432b8712 0x13de24c86688873 0x1ac2297c4990acd) (w 0x9b43f2453384fa 0x15ae24986b08ac7 0x16761b383750811 0x217c12e819b04c1)))) (q (q (q (w 0x5660ac823e8337 0x14424c81df0e89 0x16ce0c48166847f 0x14411f81df0d65) (w 0xdd400a40518916 0x174e1bc823f86ce 0x1420cfc19f10bd 0x83c2a140518d42)) (q (w 0x67c1314543840a 0x1dd419a419f84ba 0x67c0aa8878866b 0x98a0aac5030336) (w 0x5a610481bf02d2 0x145a0cdc3790c25 0x117c2ce468f866a 0x1d122cec37d1076))) (q (q (w 0x18a238fc4990926 0x12223b6c0850926 0x12643114135826a 0x21c05181548f7f) (w 0x9e40c841558102 0xd020c8c2bb0572 0xa3c123427984da 0x8e417e42bb8072)) (q (w 0xc2c19b883f0e12 0x1a8435942fd870e 0x223a1a0c71f066f 0x28c15d47098146) (w 0x185c09a86208577 0x1c7e1c387d8826b 0x20bc1bc8621026a 0xd0420b8051010a)))))) (q (q (q (q (q (w 0x1886365814e826b 0x147428f84f90aba 0x1c4a365c1a3018e 0x1f661c587190802) (w 0x1a140aa83150f29 0xe1c340867f0d26 0x16642af81548f2b 0xc5420283bd04d6)) (q (w 0x2162202c0c1070e 0x103420248098a6a 0x1f644048712880b 0x554281885f0ab2) (w 0x68c20286ed089a 0x1e041798081010e 0x101606080a3070e 0x165435782fd0779))) (q (q (w 0xf2217ec38705e6 0x14e40a581bd0236 0xe1c17982fd0aba 0x20427d852b0a06) (w 0x1bfc38c838b010e 0x1e043ba83cb080a 0x52a0dec0c10146 0xef42cc853b1016)) (q (w 0x13ec18a840d0a56 0x6f436a86e50db2 0x20404383cb0f2a 0x28c1c3878105e6) (w 0x51a060c3350182 0x8d442f85350236 0x68c0aa844d0ab2 0x20405180870a06)))) (q (q (q (w 0x46c1bc86188237 0x7340cd8563104a 0xaa420a84890392 0x1e0417983350182) (w 0x1c7c1c380850eea 0x4d41a0805103e6 0x3061a088430a1a 0xd0406081dd0129)) (q (w 0x1852060c051010a 0x814420411b86f2 0x80c0cf81a3041e 0x28c0ef82f50cf6) (w 0x16642c6855f066a 0x1a7c3568315077a 0xdb4353811b070e 0xd0c05182f4826b))) (q (q (w 0x83c10287751082 0x68c1dd883d0b1a 0x77c272867b0d3a 0x4d435184150942) (w 0xe1c34f86ad0236 0x46e34d836d0d4e 0x98c12e82351001 0x51e42186b0826b)) (q (w 0x30402883410236 0x11c20686ca8183 0x1441bc876c8237 0x157c29d86208297) (w 0x1fec19f83bc82ab 0x46c0aa85750b32 0x103402383150346 0x14404287da8237))))) (q (q (q (q (w 0x86430c419b8182 0x187400a811b01da 0x21430886270c26 0x3a418183ab06f2) (w 0x3bc43282510c8a 0x77c2ea836d010a 0x4fc063401589a2 0xe24023831501d3)) (q (w 0x183c309861d0142 0x67e04283790c4e 0x67c20885f508f1 0x2140ef80151132) (w 0x5626885d506da 0x117c0cfc3b31075 0x66c00a8094837b 0x52c02880850182))) (q (q (w 0x1fa20a5c337002b 0x7260c1819b8436 0xd9c0e6c3750cad 0x86635b81bd0407) (w 0x15dc155843705b9 0x37406a83ff0322 0x8c427e80f10d52 0x18541da807f0106)) (q (w 0x149c2b7837906ce 0xa2c2cc858f0b22 0xc5407c83bd051e 0x1a8c34f86ad067a) (w 0x28435b84d10baa 0x30410c86330712 0x1440a5836d0d4e 0x540a58147002a)))) (q (q (q (w 0xd1c013859a80a3 0x1f52013c28f0076 0x68c11b403b80a2 0x7ac34e4051862a) (w 0xd9c1da408383de 0x376042852c81ab 0x190a078c4910cd1 0x10f436740f98922)) (q (w 0x9040db41478d66 0xcc4246414b8446 0x64608a811705b2 0x52c120843f06bd) (w 0x6de0f0848a8297 0x102431d80850655 0x8fc0098009001e 0x6dc0f9822b06ce))) (q (q (w 0x1eec25183750322 0x3c127858a8433 0xd9c1da80130012 0x64410c835f087e) (w 0xdd425183b9067a 0x10fc0b6847c8323 0x11fc20e81f28433 0x8aa0c4c2550312)) (q (w 0x864116818909ee 0xbe418181b703fa 0x6260c8845b1076 0x88e35c820b0c2d) (w 0x95210cc2f90431 0x110a0adc15b02ba 0x1264339415d9126 0x8ae1b383750a96)))))))) (q (q (q (q (q (q (q (w 0x5ca0cfc45b033d 0x1234115824d04a2 0x3c13a82d904e6 0x67c00984a30012) (w 0x1afa115c37506ce 0x1cf2116c6350ea6 0x151c064423f8932 0x93610580850483)) (q (w 0x8b20b0c1610571 0x76c33e86590042 0x1b1a010c8050946 0x1fbc01081db1086) (w 0x10ea010c21506ea 0x8643f0422d83ce 0x10ba10cc45b0c0a 0x11c42242558732))) (q (q (w 0xaae1d983fc851f 0x1b3a16cc4910d15 0x12443a142dd83b2 0x1ce03980988657) (w 0x76c19ac4990d4d 0xcd60f58334866f 0xcdc36143418e5e 0xd1e090824c866f)) (q (w 0x57421181bd02b5 0x7ac0f081f10942 0xfdc38a41bd8606 0x1a321dac7f70e32) (w 0xed4349868507ea 0xe561ca88508793 0xaae2a582ab0ad1 0x10fc1bc86050445)))) (q (q (q (w 0x19ca111c2010f36 0x201412783670606 0x124433486c50d52 0x9821fec3750926) (w 0xe0c2e143ff832e 0x10161c38383893a 0x1cbc3898749096a 0xa52208c3fd0922)) (q (w 0x61422980290a82 0x18c25f87df047a 0x1e042de849d07f2 0x19cc2c6859105ce) (w 0xe1c1b383750776 0x124434583fd0e92 0xa620882a908d6 0x8f617a88750e59))) (q (q (w 0x1d5a14ac23907fd 0x6a40b340298052 0x1a8411080e08353 0xff623284cc8443) (w 0xe24036824901f1 0x170c2ca83bb06fa 0x69a036c2e3093a 0x20ac2f281010486)) (q (w 0x1b433c87630c7e 0x16541dd8389067a 0x384171849d0b86 0x3e6171838280db) (w 0x8840368101870e 0x68c2b5406d8052 0x18c4322867c834f 0xff410e42218d32))))) (q (q (q (q (w 0x69c338876300ee 0x8c41be82210346 0x157c131825d0776 0x165440f82010b8a) (w 0xdd4171849d0b86 0x404014806d06ce 0x61423640778052 0x1bdc0d3c2d50f42)) (q (w 0x5ec257820f0922 0x68c24e85c1044a 0xc4c1bf838503ee 0x1e6c38084cc82f7) (w 0xde41df817b0c5a 0x984118838306fa 0x157c19581a30f66 0x8942e185950b8a))) (q (q (w 0xb64171849d0b82 0xa403680770202 0x68c20587b28053 0xa6014875680db) (w 0xeea03bc313077d 0x13a40704101870e 0x1d22070c3b90052 0xe1c24886df09ae)) (q (w 0x10413d86f282f7 0x80601e885a8083 0x242110c03d0f39 0x7543504091807a) (w 0x3840bd80f88487 0x1aa2070c3b90052 0x1244362849303b2 0x114c42d85ac81f3)))) (q (q (q (w 0xa5411084bb0686 0x157c29087750f02 0xe1c08085990b1a 0x1f92080c40507f2) (w 0x7e417485d1014e 0xbba053c387077a 0x29c2c687750f02 0x17fc3e68101070e)) (q (w 0x1bdc07082d901f2 0xa4269874908d6 0x98a014c4910772 0x69a053c20f033a) (w 0xefc18783bb06fe 0x1b4130820f040a 0x68c37b873f095e 0xb6407084910e86))) (q (q (w 0x170c2ca85c50abe 0xb8c24e85c1044a 0x1dc24887cd0052 0x1d0c24e85c30b2a) (w 0xa6248802905c6 0x1a82036c1af0dad 0xc5413e40e183ca 0x40610d849c81f3)) (q (w 0x183a0bdc31f1039 0x20428241a786f2 0x12442ff41f9810e 0xa40eb87ec8437) (w 0xd9c32b40298d42 0xdb401487568493 0x9ee14687fc8053 0x86e35081d90435)))))) (q (q (q (q (q (w 0x4c614684a50261 0xa4e051829307bd 0x140a07fc0ff0ccd 0x159a16ac2f51036) (w 0x13a437342e38922 0x22c37242e989c2 0xbd6014886e85df 0x1d3c3af84eb0115)) (q (w 0xba425787910e36 0x1b8417786d8861f 0xc3c36e84e5070e 0xbbe17484af0f22) (w 0x12b4349808b0d31 0x22e19e86890d1a 0xbd2187c02910a5 0x160404141b7836e))) (q (q (w 0x1d04369408383de 0x4cc18743438d9a 0xe0c10f86b28707 0x9141af421f8052) (w 0xcf4115818901aa 0x1dd43db813081ab 0xef401c803f0b1a 0xc543ae828d0fae)) (q (w 0x19f41f780d50d26 0x1a2c34086510bda 0x35612c80290d2a 0x1f9c10584390445) (w 0x116c11887e106fa 0xc3c11581910606 0x3e43eb413184b2 0x3e602383fb051a)))) (q (q (q (w 0x21ac0c4c11b0ff1 0x3540f987d301f2 0xc3206ac259051a 0x1a3436386010236) (w 0x87c09880d50e9a 0xcdc39b40d5836e 0xa406a80f98e5e 0x9fc2b682b681ab)) (q (w 0x47c42d8565109e 0x46e02383fb051a 0xc4408d824d0f99 0x1d241c387d7048e) (w 0x1f4c02384990dee 0x158411f828d07f6 0x18343a086068237 0x6460c4827c8263))) (q (q (w 0x68c1f583dd029d 0xac203cc42300f2 0x6dc10f80d50236 0x1344270813081ab) (w 0x1384429411b8c12 0x6243af41318052 0x64404542238d2a 0x46c098822309a2)) (q (w 0x6dc10f8029051a 0x1cea045c23f01aa 0x11c26884e100f2 0x1cdc2fe812107e2) (w 0x22c398872f0d12 0x6dc10f802901aa 0x67c12440798f8e 0x1f7c35b408b86ea))))) (q (q (q (q (w 0x18cc01486b30116 0x17bc351867b0ea6 0xdf426886448117 0xc543a087d70d6e) (w 0x1d4c319808b0d62 0x17dc34d83f1008e 0x17bc35386a30cf6 0x1e435986ab0d52)) (q (w 0x1e61b68029036e 0x22e0dd8029028d 0x1cdc367888b0fb9 0x1b4a06ac28d0052) (w 0x1f7a010c02103b6 0x8603c8021051a 0x8408dc1db0d85 0xb72010c07901aa))) (q (q (w 0x222c36740d58052 0x35430480470fae 0x1cdc34a875f062a 0x1e206ac28d0052) (w 0x1bbc3664131842a 0x4c433e80470d86 0x841e480d503b6 0x1d9a010c28d00f2)) (q (w 0x138426987370fbe 0x3560148021051a 0x166c0b082510fc5 0x18243a980470c96) (w 0xc5436781af03b2 0x1cdc34a875f09e6 0xbbc12c828d00f2 0x3541e480290042)))) (q (q (q (w 0x46c0ed83428263 0x8406a813109a2 0xc2c04f402180f2 0x1e40ed86c6813f) (w 0x8601080290e9e 0x1e206ac2350f41 0x84014871b085a 0xa4273402186da)) (q (w 0x4c601485a680f3 0x1f9a0a3c68f018d 0x8f442c854310be 0x157c290853b052a) (w 0x51c05183bb0b32 0x1b3c0ec8609008e 0x1b9c0458767070e 0x101c3aa87030262))) (q (q (w 0xde431486950e8a 0xa438d82f50052 0x109c06b83588117 0x9c020847109fa) (w 0x1dd42b782250a7e 0x164c227820f040a 0x494028858d0b22 0x5441c38315077a)) (q (w 0x55c013c4070346 0x1d7c3a287550e06 0xdf409240418052 0x128c26486fd088e) (w 0x35c118822e81af 0x4c402087668263 0xc543a284070346 0x1a5415a80290ebe))))))) (q (q (q (q (q (q (w 0xa43a280790052 0xa438d87370116 0x143c17384568083 0x8140c285450b5a) (w 0x98413187eb041e 0x16642c9855f044a 0xf2c1df81a30eaa 0xde43148029062a)) (q (w 0x101c39b84af0f22 0x1e601486950e8a 0x1e425b85a709e5 0x1aca03cc0290ebe) (w 0x1c6c0108079061e 0x140203cc0410052 0x98c11a80250412 0x484130814f0a0e))) (q (q (w 0x962af82950a76 0x1f5c2c6828b055d 0x22e1c38407077a 0x9720a8c2af0b19) (w 0x27a0c8c2950a86 0x1abc1de87ab032e 0x14d42ca814f10b2 0x15542ac855d0f02)) (q (w 0x217c0c8409f880e 0xc440a887ab0a7a 0x29c1c3808b0616 0x1e0409182fc8117) (w 0x15542ae809f0eea 0x22e0458047070e 0x18240238147013a 0xf2c1bc862905ba)))) (q (q (q (w 0x1c6c3aa87030042 0xa43b386950e8a 0x134c174830f0d66 0x1cdc020807908d6) (w 0x22c30b40418052 0x11c04e86c50d92 0x8a401040798d76 0x53a045c04109c2)) (q (w 0x68c3798471078e 0x8942b884f9062a 0x35c2ad87a8813f 0x1b4c18a81a3013e) (w 0x11c1c586cd0d8a 0xedc06b412383b6 0xc540d1859d077a 0xe2c09186070c1a))) (q (q (w 0x10b401d84b30076 0x8401d808b0082 0x84020803b0236 0x19cc24c865681af) (w 0xde41b38375037a 0x10404581eb04b2 0x10406b81eb1102 0x48e013861481af)) (q (w 0x153c24c86ad0d46 0x82c0284151817e 0x1c4c35480518c46 0x19f4299838702a2) (w 0x22c1bc803b03c2 0x54606b80210082 0x1e60238079028d 0x17fc30180270bcd))))) (q (q (q (q (w 0x185a0a3c5f90c0e 0x1afc36286c9004e 0x1e438c40278d76 0x9e35d8147004e) (w 0x5440f581db0966 0x22c1bc80d70796 0xea03cc0210082 0x1cbc19a80d78236)) (q (w 0x1e6010804100f2 0x8406b83410081 0x9c36940d78082 0xec1bc81db0cfa) (w 0x9e26880210796 0x14208dc87f1005 0x14625383870932 0x1aa435681230d61))) (q (q (w 0x12bc1bc811b00a2 0x14605f854f09a2 0x7ac02885610cf5 0x1e404580d7004e) (w 0x9c0f587c90082 0x104045807901ae 0x9c116803a804f 0x10404180210082)) (q (w 0xaf2010c36d004e 0x126439f4027873a 0x194c26285d48083 0x173425e40518112) (w 0x126424b874680f3 0x10d4200846c8117 0x45408b848c81af 0x48e01486628237)))) (q (q (q (w 0x2920a3c3d50059 0xc05e40a58736 0x2ec059826e82a3 0x31c00b80c28167) (w 0x9c4139834c802f 0x646105835c8177 0x31a0cbc20d06b9 0x45c1f1419f906a)) (q (w 0x198c14e81b78226 0x82624b85c6837b 0x171a10ac4970ced 0x44073421f89ee) (w 0x46a111c00d000e 0x171a08dc4a3065e 0x3400381eb0932 0x8ae33486750022))) (q (q (w 0x8540dcc4d10371 0x8ae11585ea842b 0xa92116c1a30aa5 0x8be08b8113001a) (w 0x124c32a81d90b15 0x8ac00680070022 0xbdc153422b8bd6 0x92643e8806848b)) (q (w 0x68c3fd87d104c1 0x133421584f4849b 0x162408d8678854b 0xad60e0885e855f) (w 0x4400381c90e09 0x8b412442dd801a 0xfd42c581df0493 0xba600680070022)))))) (q (q (q (q (w 0x18bc26886450b15 0x441c383890cf2 0xabc1be800d000e 0x1c00881c90cea) (w 0x112417442af801a 0x72433a8597055e 0xabe0068011000e 0x105c144824d0aa5)) (q (w 0x1c00883e107ce 0x8ac08b8113001a 0xfa420b8248849b 0x92600680070022) (w 0x9240db878f030d 0x11ac157824d088e 0xabe0e4867502be 0x924260878f0cf1))) (q (q (w 0x1622124c24d088e 0x19e43b5824d8236 0x1e041248597063a 0xabc1de858d0eea) (w 0xc5400680070022 0x982124c1c90cea 0x1c00881e9045a 0x157c38b8655001a)) (q (w 0x19dc0e486750b32 0x1282116c7e90492 0x45c08a801d0986 0x432a4249865e) (w 0x4420b8553092e 0xabe115800d000e 0x740db8249030d 0x43a0c3c15f022e)))) (q (q (w 0x46c2e38679004a 0x159c33b81a30002 0xfa420b82af0aa6 0x1c008846b030e) (w 0x19ac115866d001a 0x1ed43174025867a 0x454008823b0b16 0x8c4089800d000e)) (q (w 0xb7418a8024822b 0x164c3f44025845a 0x154c37c85668237 0x94117878907d2) (w 0x3400380110cd6 0x8ac15481170226 0x2585ba 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,815204864639705113),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,76473081297118850762317849),(11,153933305790469),(12,10920940892388331790341),(14,9187550532977523703905),(15,7674566192526900969608),(16,139101644062807),(17,2398346971949840908296),(18,6014147530868809867329),(19,140202833797270),(20,16979533911),(22,1884387),(24,13614165527149926465544),(27,1416251146015577951320248078331387962582048788),(29,1139537711398584407),(32,876597),(34,2398346971949840908308),(37,14430011540),(40,9408961000907109638327),(42,572008834085142576),(43,900812294652559497),(44,13423255699),(45,2398355985746165399560),(48,1589840494832894014),(49,69826371133534),(50,115461875736723),(52,139654889193573),(54,9408979012556504359093),(55,4685968442362645954608),(57,6641530511650326749316),(58,1261048030589820950),(59,193521630584909),(60,176480139984958),(61,9408974517204690936015),(65,16711360576),(68,127008492937417),(69,2064437),(70,100615985537171),(72,1261037035473543173),(73,115461875736729),(74,16980033564),(79,8620303887436636415292257262182408),(82,1013428127752904905),(83,1441187617906696221),(85,12618144960200965808201),(89,7932987261437885997188),(91,4685968444011913281567),(93,8191322731717166416004),(96,76473081297118853446950937),(98,139102046715944),(101,16912924725),(104,77380661420845722727334094),(105,118210990350469),(106,21103644591356310488466182758950354988),(107,111225787599531549271654441),(108,436900845264027696),(109,7674777890300112208007),(110,3468379728163981434902),(111,76775054691294902970728598),(112,12953264249),(114,138551350526005),(115,80273342496893),(116,3579091732646768853000),(117,968389382498754719),(118,1148557009912176828),(120,1335417),(121,99135754491495030974652441),(124,15033368672),(125,5172633491494854327299237135769750),(127,14130701413602044862537),(128,23690420328),(130,1013428127752904902),(134,544992731194376212),(135,1069618581506773910340428619824),(138,968363538605678655),(140,13209454081026391023695),(141,233104049184841),(142,16979361888),(145,139102583545977),(146,34156213156237184156172336),(147,49187358565167906820731697376048496644),(148,13423386756),(151,115462143901828),(152,5192928284423590695684341471125552),(153,16710631477),(154,122113314269300151913250857),(157,118210789040275),(158,1585385280428884065),(159,154487894032464),(163,15638225095),(164,139100301295668),(165,77078356174462718240612514),(168,6715326495144419672197),(170,1072087508490764745174706987016),(171,139104864895004),(172,38085074311363110877102110),(173,864796144030818462),(174,5172640921855541933487838641619100),(176,31435023117833409453539336),(177,9445881521098324426911),(178,7379409246058533036055),(179,102266259734690),(180,11807303351597028188180),(181,193522570108959),(184,139104932995304),(185,837769598330101906),(188,17046683773),(189,8560329695528098078856),(191,210015244132399),(193,206716307120201),(196,2292152471877090238220027570757657),(197,896315842521899142),(198,16912449589),(199,1144046262788169902),(200,4685909879623765975069),(201,981900181313749140),(203,4686035998006323879967),(205,207265525932105),(207,3800421132485601181704),(211,139098824359964),(212,8892168410377017901201),(213,16711688244),(216,140202431144134),(218,1126024165750956215),(220,77078356174462170967818414),(222,1044962120633180246),(224,122408425186410819356295234),(225,118211593429015),(228,66528037576777),(230,1139530566318063668),(252,15089733919008555704326),(256,123615875086324775648419849),(257,139102046814260),(260,810728206269186173),(266,631424684523288038624841719861),(267,968379483134885918),(268,633902378470253115977607078050),(269,12281913368),(270,1139514621721690274),(271,810737552923345028),(272,1261030437598470149),(273,1335421),(274,3481969),(276,140754200436967),(277,1335320),(278,6014147528118420119614),(281,262474118335261271873208705030),(283,3579091732649453518896),(286,8215069164313893126325308689162246),(287,15435874357),(288,2213847999418284015624),(289,12953510009),(290,1035942826683719814),(291,3468379737509561810952),(294,77078355787100919524524118),(295,1148522920622260386),(297,1148555357825917087),(298,77380661420846272550281435),(299,140204444623080),(303,1148557009375469775),(308,136902083084340),(311,887298196832829572),(312,896305396087570564),(313,950348591616016516),(314,124804368744580),(316,188022797295683),(317,812120101642940573180854870041),(318,16107044917),(319,1459221259950268420),(322,10201571352),(323,21542740062),(327,10330568534579856269337),(328,262474421489161483201370275844),(329,1860043276791521287),(330,1441221704109383721),(333,981896882443313287),(335,65894390187793823386845316),(338,631424382291869182459486142654),(339,1035941177416278150),(341,77380661380295180246335647),(342,194065480204308),(344,15033172021),(345,99136086640987943144570948),(346,2576128492272046993798201755557932),(349,423386198627786759),(350,14899929238),(356,15053020595190753755202),(358,923326993851793540),(359,9371954918370355814558),(360,932334193106534532),(362,1002816059322052934992117514246),(363,986377388634980484),(364,11275280424),(366,1116982325369643081),(368,14094540948),(369,80273342496889),(370,981897982156275784),(373,8486470663288422318214),(374,31433842382078812268691464),(376,69825498693694),(377,210015244607582),(381,1035946125218201747),(385,1153061709319626942),(387,139101643276316),(398,14093884491596093440062),(405,16107118704),(416,136904231297120),(418,1012738319093439244299231444996),(419,30527775260712291088408584),(420,1490997),(421,16710533144),(423,122060489285782),(426,4685896368825488072733),(427,1148557009174143198),(431,1148557009912430780),(432,33249297426092078395867158),(448,3579091732646768836616),(456,1540281106178498585),(458,4685864846374794895368),(463,123709488029855),(474,1080990367828746281),(482,8560329699926614810820),(491,9445818456959444705440),(492,968387732626989206),(493,9445818456958974943392),(516,981897982155882520),(524,490279570148915054280358805576),(530,1117020816129196073),(535,9445881521099398504670),(536,1148555905367113890),(537,11843877110563008741424),(540,16979877916),(546,105015844151461),(549,111225344837137533896097839),(552,119688342114800850189107244),(554,13503584177088541343790),(558,1148522919883980959),(560,9150296695277598482455),(563,140202162249881),(564,1148536116574019785),(567,111225344864159682556985361),(570,163279154626568),(571,23624147041),(573,13909313446075121041416),(578,1130507972356915350),(591,9445881516150522241214),(594,12618036865012607426579),(595,136905305038960),(597,3579060201952221798408),(604,31433842382079911780335624),(618,77380661434336727245512800),(622,137454121574547),(625,1139547610426384585),(636,3481897),(638,1787965337157812228),(639,436900842579329032),(641,1823994134176776196),(642,1842008532686258180),(644,12080619572),(645,3547445),(646,16979329077),(647,139104865599608),(648,9408879933364501004454),(649,17046683769),(650,67103316034419602213765266),(653,13208332683068834390054),(655,3514649),(656,3547417),(657,3547421),(658,3383583),(660,3350821),(663,80273342496821),(664,118210654806169),(665,16107602032),(666,3449129),(667,9445881514501254660255),(669,3547433),(670,14942340130748496445506),(671,1783483730447679532),(673,14905446628856040898589),(674,1842030525603495980),(676,8560329699926145007752),(677,9445881516149314142367),(678,1441214007528095785),(680,16644022392),(681,756685010740740136),(687,3547457),(688,11274723368),(689,1540300898059345987),(691,80273342496868),(696,3481929),(697,3514697),(700,864771401797632064),(701,1134987379439861884),(702,1143994578694602878),(703,1080944183911415920),(704,12885426229),(705,16913465464),(706,548917),(708,963850593599782998),(709,100065357119620),(714,3514721),(715,1035908187637710950),(719,118211594543254),(720,1148555356684542047),(725,684627416702812184),(728,140204444623049),(729,860289795288826018),(730,56829324605287432133439569433671221335),(731,3023169),(732,1008886589873487968),(733,1148557009912316094),(734,3449209),(735,1135007172125007933),(739,810728206269186100),(740,3121473),(741,657604719426961424),(743,1134992872366907445),(745,16980230172),(746,140754200355017),(749,981897982156210240),(750,1117012568181407864),(751,1148544913002610895),(781,8855473082259450224692),(795,1148557009375576286),(797,711649014467035166),(803,140202162643094),(807,131954818097257),(811,981897982156111924),(815,1144014365272825887),(823,136349240836228),(833,2064505),(835,963862685005815845),(840,77380661380303427791585442),(848,1474681),(855,193520556679241),(862,136905372795105),(881,13208364209366677250121),(887,4169432588350818664456),(890,3837359660480806289416),(898,1116972980930379896),(900,1261055727171215367),(902,123314603042287727034376258),(914,981902380337037398),(921,53332152672281),(928,4685981958111478079561),(937,31133418915280303409061913),(939,15033376864),(940,14899929286),(951,18858385502),(952,12618009843414641926169),(953,1148536116574019782),(954,3383639),(955,2810185),(956,1720444884228038718),(957,1153061708313116883),(958,17046683701),(959,122060220809351),(960,3383679),(961,1035949974515990728),(962,89464348029139843910148101),(963,2629929),(965,9445881516150320914622),(966,210562987049040),(967,140204713124072),(969,123709488226502),(971,34155880939183128199897108),(972,1040449725517078678),(973,1153061709319864508),(975,7933005284632488460420),(977,1657386792460812336),(978,136347026006057),(979,118210789007510),(981,193522570109019),(982,127008023060630),(983,3416373),(984,122060489285767),(985,544992733879042096),(987,3383655),(988,16711360564),(990,9445881522748665594029),(991,10469416988),(992,13422796872),(993,14362001461),(994,138548666081304),(995,13422362677),(997,2064566),(998,16979361820),(999,968389382095954055),(1001,10200981528),(1003,31435650401713008532832264),(1004,131954817966121),(1005,139654956302364),(1008,1153061709319880926),(1011,436900845264027708),(1012,193521630584905),(1013,111225344864159681416273961),(1015,140754200436937),(1016,34156213156237184156049425),(1017,194065480204296),(1018,1261030437330010129),(1020,34155733401264832295149588),(1023,139104932995273),(1026,1148557009375109293),(1030,3449113),(1031,13208904641869636984870),(1032,936859236700397701),(1033,31433842382078812268691473),(1034,136903560536150),(1035,136903559659584),(1036,819741999438700567),(1039,193520556761119),(1040,69521425950599287018160262),(1041,122060220588185),(1043,968389381894627481),(1044,1261030437329993745),(1046,1720497661725778023),(1047,139104932921569),(1048,1540282755445891091),(1049,139654620758117),(1051,16913465468),(1052,16644833376),(1053,1148557009912447198),(1054,436900845264011312),(1056,8194407950801318875095517500932140),(1057,139104932995303),(1058,1261055726500126728),(1059,1441214007528112145),(1060,119687567288493311217205314),(1061,8781690634857772146857),(1062,119860593524861),(1065,16643981365),(1066,22065294554938933353062420),(1067,2150098845719447346883892655210500),(1068,89464348029149190027550728),(1071,14905541226988472623148),(1073,9408924972110761615519),(1078,9445881521099398504638),(1080,1135026966690889852),(1081,1035947774888738918),(1082,423386195406520339),(1084,14905446628856040955950),(1089,9408956494009484279928),(1090,4169401061503622692881),(1092,115457101755155197461012511),(1097,7084410015749225414812),(1098,34155733495842073737371668),(1101,16979329052)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742999,get4 s2742999 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742999 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4408bc1db0b15 0x19540c3c00d000e 0x19e40dc8677092e 0x8b411882dd0e82) (w 0x57c01283cb08d6 0x45410a8678836f 0x4400381b70b12 0x8b411882dd001a)) (q (w 0x57c01283cb08d6 0x9408b8654804b 0x34003801105ba 0x6de1118676804b) (w 0x3c433a81e7043d 0x85600680070022 0x2da012c0250cb6 0x3c4382421f8892))) (q (q (w 0x3c60068011000e 0x68c1764187830e 0x105401d81bc8447 0x54c02985ca837b) (w 0x1c0088195034a 0x107c0898111001a 0x9433081a30ca2 0x61c0de405381e2)) (q (w 0x2fc07880250cc2 0x15742ca881e804b 0x6e4128863b049a 0x34003801108d6) (w 0x44601280f102be 0x165c08887790cf1 0x1e042c581b7004a 0x15e402982610aaa)))) (q (q (q (w 0x85400680070022 0xdc042843880a7 0x154c08a84490cc6 0x76c0ef86790b8e) (w 0x162c02982310372 0x15e40db80250b2e 0x1c008846b042a 0x19b432e815f001a)) (q (w 0x6da012c22b01e2 0x96012866506da 0x2ea01bc3e70b2d 0x9c41a84053804a) (w 0x2f2078c02504e6 0x209a088c35103be 0x44e012827304e2 0x162c036884d0af5))) (q (q (w 0xb34168827304ea 0x456104802505ae 0xec405e81cb0919 0x94139827500a6) (w 0x2fc08a857b0946 0x94139827106a2 0x2f6089858a80a7 0x14e05e80530b55)) (q (w 0x1bc2238449006d 0x4440e885530346 0x15f431d823b04ea 0xd341be835100a6) (w 0x2fc012827104e6 0xdc05c8350806f 0xde012827304e2 0x2ee012837d0175))))) (q (q (q (q (w 0x212a01bc0370b15 0xc742608597088e 0x2f6012827104ea 0x60c24e83f30831) (w 0x154c05e85d10b7a 0x9413880550346 0x18ec05c80f080ab 0x15f405d80550476)) (q (w 0x162c01b870500a6 0xd44056858a806f 0xdc204827304e2 0x9416b82d1059a) (w 0x171c0f3866e806f 0xb3401b85db0a5e 0xde01282d705a2 0x15ec01481170bb9))) (q (q (w 0xb5c01b872501ce 0x171c01282cd05a2 0x123c30540378a5e 0x17242a640538052) (w 0x53a02ac2130962 0x11c07440bb88ea 0x1d241b68068817b 0xddc1b4800880d3)) (q (w 0x3c6150810481d3 0x9fa032c33300c9 0x126435a410585b6 0xa7401d86a48223) (w 0xa7c14b80088227 0x45e0d18124822b 0xd9c41d83ad0cad 0x574076879b08e6)))) (q (q (q (w 0x119c1bc815b1126 0x1ad426884a103c2 0x167c0588172824b 0x57432b81ff02b6) (w 0xde41ba8367091a 0x7cc20e8417005a 0x1ad426884a10946 0xd42058c125065e)) (q (w 0x71c0e7848d028e 0x1dcc1508422824b 0x3b41b3865708d2 0x2c40f6814b04ca) (w 0x12842518655024a 0x2c619786b509a2 0x16ec18183a70399 0x2c635a84d10162))) (q (q (w 0x1ad426883030405 0x51e0ef869a824b 0xd2c12887330c65 0x49405886a50d36) (w 0x2c635a836d0d4e 0x1a6a092c0a90c65 0x2dc22383e503a2 0xa243d381d2816f)) (q (w 0x52e1e883cf0256 0x68c11d807904c1 0x53e1b686b480f3 0x150c29082930479) (w 0x20f40a9c5990b1a 0x18541d786a50776 0x1bc11c83790406 0x68c356869f06fa)))))) (q (q (q (q (q (w 0x54c30a415b8d62 0x8e41bc83bb107a 0xaf4352838700de 0x1ad4356869f02b6) (w 0x1ac40d180b10d6e 0xc2440885d680df 0xd8408b87f10512 0x2bc3528037070e)) (q (w 0x1a8c04d80b9016a 0x4541a840af87ee 0xcbc1ba82bd0752 0x1a9c057806e816b) (w 0x186c0f985ef029e 0x1ac434e80b10d6e 0x2d2037c6ab0cf6 0x30435280af8172))) (q (q (w 0x17bc35b865500de 0x1ad435181f30ffe 0x2dc3d6406f8162 0x105408986a50d4e) (w 0x1adc35a803b09c6 0x1e205ac6a30162 0x1bc31980b50c36 0x1ad43ff86b10346)) (q (w 0x19ec35180b10d6e 0x51c0d587b90d3a 0x1bc154802080df 0x5c205ac1470d6a) (w 0x49415e40b7883a 0x582060c37d071a 0xaf41a6809b0512 0x70c3eb4113865e)))) (q (q (q (w 0xc54089837d017a 0x11c358840d017b 0x51c33d832f00de 0x262089c0b50d4a) (w 0xbec15381930006 0x45e19783510b3e 0x6c05c8109003d 0x12c34d81ab00e6)) (q (w 0xc5c13b83010bae 0x91407982b7054e 0x11c1dc8289005e 0x14742b8817107d2) (w 0xd9c08b809b00ea 0xaa405f81131086 0x1a940a3867b00de 0x166409e86b5016a))) (q (q (w 0x45c04d80750a42 0xcbc089884306ce 0x1bc15486b5017e 0x51c33d80b50d4a) (w 0x18cc32f82f08037 0x7bc34e80a9015a 0x1a9400d85ef0182 0x6e05886b7016a)) (q (w 0xcbc00d859f0405 0x6e05a86a50d6a 0x6e00d83790d69 0x7e05480b903e5) (w 0x6e35a801b0291 0xc6409f402f8a12 0xbc359406f8fea 0x1ce15683be805f))))) (q (q (q (q (w 0x2c60d887b1054d 0xe601f803909f9 0x1dca01fc101077d 0x1a8401740b58ef6) (w 0x306054834e805f 0x3ce16983970f05 0xb3a080c7810ef1 0xeb431b41138596)) (q (w 0x12a4068411788b6 0xa0c05987ac81a3 0x7f40b685b28167 0x4f6207849c824b) (w 0x1a942fd80850c3d 0x14e0298608827f 0x51e24880290e8d 0x4f201bc0370afd))) (q (q (w 0x526023840f08f6 0x1442012c0250ce1 0xb0a09cc1390546 0x9c413780370826) (w 0x88438484fc829f 0xd8c1b585dc82a7 0x3061d480c082b7 0x8620aec4d30f79)) (q (w 0xfec13d415f89a6 0x2d61d680b482db 0x27a0b9c1a11025 0x12a412a409f880e) (w 0x93c348418389be 0x6c60048036830f 0xa64231818f057d 0x1d4200ec415003a)))) (q (q (q (w 0xe743bf418f892e 0x6e624a86c4836f 0xada01cc0390a7d 0x1af2082c2b9020a) (w 0x76c36841bd8836 0x6a088c7470222 0x132a00dc18d03b6 0xeea0e1c4a90756)) (q (w 0x20da0e3c4fd1092 0x11c27f41cb83d6 0x30c10080c8839b 0xdfc38683be8187) (w 0x10541e241d18776 0x6a60d681a883a7 0x1f5a097c333025d 0x133a0f3c30b0516))) (q (q (w 0x10c40da41fd890a 0xc2c1de416782ce 0x111c09581fc836b 0xa420fec3cf07a6) (w 0x1dc40508831002e 0xb4c06840178712 0x7fe24b802e81a3 0x1a0a100c499005d)) (q (w 0x125c3b042038052 0x85624a87428413 0x6aa068c3a701a1 0x13bc3f7421984fa) (w 0x125c38e42198432 0x6ac10c87c68443 0x8b624b81108433 0x864117c32b0ebd))))))) (q (q (q (q (q (q (w 0x7560ea802e8433 0x1e4a11dc39d030d 0x123c438423d852e 0x926247871c848b) (w 0x1c820e5c1cb0c15 0xa4391424d8052 0xa5443c813484ab 0x1b140f48200826b)) (q (w 0xe1c41e41df83be 0x1e14384850284cb 0x1dd429a880d1062 0x54a13dc5550ab2) (w 0x163429087751062 0xa5429f83bb0b32 0x814107884104f6 0x430b838704ca))) (q (q (w 0x1ae40f981a306f2 0x1e3c36184e50da6 0x1aec20a84e30baa 0x77c33e84010d92) (w 0x1b4405f86c50d9a 0xdb436142658372 0x99401082010002 0x1b4436281df0cfa)) (q (w 0xa8405a42658372 0xd241a540b588be 0x8442a2426584ca 0x9fe0ed802e84f7) (w 0x442145c265092e 0xa2e145829186da 0x802149c1db0a65 0xa4c132429f83b6)))) (q (q (q (w 0xcfc2c983bc8527 0x11c0c4809f0176 0x1cac38e8121062a 0x2ee24b81a30e8e) (w 0x11c1118379027d 0x2ec01d870f0d0e 0xa4c0ef8581005e 0x76c01781dd03c2)) (q (w 0x182a05dc7d904ca 0xee2fd84970076 0x76c01781e10176 0xbc0ef856104ca) (w 0x158205dc26503b6 0x76c017813f83be 0x742150c2650313 0x20342ca87090a0a))) (q (q (w 0x8342a685590aba 0x1cfc39180150e8e 0x20404381e1053e 0x1c1a040c1db005e) (w 0xbc3788497002a 0xddc0bd8870841b 0x173c2f1803506d2 0x10043cb81730446)) (q (w 0x5420a87470242 0x4860ed81e1005e 0x482061c0c303a1 0x1f0c0ed802f092e) (w 0x784149820d0102 0x2ec13281db005e 0x5407240818542 0x76c01781e1102e))))) (q (q (q (q (w 0xec040826503ba 0x9940ed802f03c2 0x78414f85fe802b 0x44c196403b84ca) (w 0x9d405c804f05f2 0x15240e9813b069a 0x105414e87cf0f32 0x156c1304081890e)) (q (w 0x11c0aa809f021e 0x2ee20081a3062a 0xd4438982890ff1 0x644321801f015e) (w 0xbc10587970e92 0x77c01287bf065e 0x540ed802f0526 0x7e01d826503ba))) (q (q (w 0x18b405980bb0c39 0x1f4042804b0c46 0xbc1498025003e 0xec00a826503b6) (w 0x76c01781df0ac2 0x1b6200fc26506f2 0xaf43d6837d112a 0x2cc040801c8177)) (q (w 0xdd444a85db0db2 0x2ec10b838d06ce 0x19fc3758619010a 0xa2c0ef8025003e) (w 0xde40ed802f0526 0xec13281dd002a 0x1c4c1058854803b 0x7e0d184990c46)))) (q (q (q (w 0x9dc18a80470de9 0x1f4042804b0c3a 0x7e3c783e9003e 0x160400f85df0189) (w 0xde400e84d10baa 0x77414981df065e 0x5413281db005e 0x125434b401d8076)) (q (w 0x11c05e401f8d16 0x1f64059c2210103 0x7400f832f00a2 0x76c01780150076) (w 0x7e0ef82650526 0x12842ea83e90165 0x76c0178293065e 0x7c278803b002a))) (q (q (w 0x9940ee801d0516 0x77c0ed802f0ac2 0x4017401584ca 0x7e0c8861c803b) (w 0x1caa015c02b0465 0x1254397403b892e 0x82c042879680a3 0x2ee14f872e8167)) (q (w 0x56132828b002a 0x1b4205dc0bb0d85 0x2f600a81b91086 0x2f2062c2290029) (w 0x5406284e10036 0x2f200ac1bb03fe 0x5600a802f03b6 0x8a00dc1a301ad)))))) (q (q (q (q (q (w 0x802011c0430342 0x79401740018002 0x3160d28236817b 0x8b206bc1eb03fd) (w 0x2a41ec40e586da 0x35e06b8284821f 0x1ac033816f00b9 0x4c00781b080bb)) (q (w 0x18603083ba80cf 0x1ae076835b00cd 0x3b61b3837500cd 0x19a040c32f0101) (w 0x7a401741138646 0x4ee3e081108243 0xeb43b982ff0fc1 0x5be241833a82ab))) (q (q (w 0x2c2087c297021d 0xba058c2d3074e 0x13642a541738366 0x6c612881c282f7) (w 0xba0b4c08502d1 0x6ec04c41b3838a 0x23e047802e8133 0xba04bc097005d)) (q (w 0x75c01741c383c6 0x74e0ec802e838b 0x7ca0d7c1af005d 0x89c01741bb8376) (w 0x24e049802e83af 0xba0ecc531005d 0x201401741db843a 0x16602c802e83bb)))) (q (q (q (w 0xba069c0d3005d 0x194017418b8316 0x1b6036802e80cb 0x19a017c1cb005d) (w 0x1d920e5c36906ee 0x78e14881df86da 0xc6c08941e58aa2 0x7a6103827a8227)) (q (w 0x21d20f5c32f08d1 0x1dbc0a9407f80fe 0x1b920f9c07f0e06 0x29403341ff8432) (w 0x2961b58363065e 0x6f411e824502b5 0xdb41b1836b014a 0x1ca43e187b8814b))) (q (q (w 0x81e22487ea8403 0x97414a80a701a9 0x1b0412186da81ab 0x83440a8728841b) (w 0xb7c1bd420d8db6 0x8660cc844a842f 0x123210ec8190d81 0xe4400b417382e6)) (q (w 0x18e2248062802f 0x19a111c4df093d 0x89e1ba80eb06ce 0x452114c78d1111) (w 0x1ffc010411586ce 0x19f42b0827e8467 0x3ca11bc2d90d2a 0x140a840f3802a))))) (q (q (q (q (w 0x2442818134800b 0x54600087228123 0xf6043803d0481 0x8da043c0b7046d) (w 0x126c10085fb02a2 0x1f0c090836d0e42 0xdd41b3800e82a3 0x2f40708852847b)) (q (w 0xdd408a40e183de 0x906247802e822b 0x740e2c1c5046d 0xcf400e4243867a) (w 0x99600e8236848b 0x19a13ac0290d81 0x19d213dc3a7075a 0x1ffc094428b8ffe))) (q (q (w 0x19d401b80e70cee 0x16e2137c26f05c6 0x8ac19e836d0002 0xa2c01040018ace) (w 0x401b85890246 0x19d2000c57b046e 0x15ec01b82e3016e 0x14bc04940018002)) (q (w 0x86000827304de 0x177401b81210465 0xb5c166857b0052 0x262049c00105a2) (w 0x24a04cc33b06f2 0x26413240938a5e 0x2de27084a1083a 0x26c2ca847706a5)))) (q (q (q (w 0x43624e810d0b86 0xd41be83090701 0xb940a78089057e 0xfa41f6840310e6) (w 0x12c03e8567021a 0xb3416b82d104e2 0x842d580b70e0a 0x16e401b800104e6)) (q (w 0x16242bd826f06da 0xca408940018126 0x24e00a87828043 0x86205bc4df0475) (w 0xe140f3410d87ee 0x48e00a82a48227 0x1e2062c3190189 0x7c411b40798892))) (q (q (w 0x79e20e8236829f 0x8da0f6c1ed046d 0x13411b41c38386 0x4860908236809b) (w 0x7d202bc14100ad 0x50421141f18282 0x8660a0842083eb 0x20a0c1410375)) (q (w 0x3c004800181ce 0xa412440098026 0x1184123400f8e1e 0x17e2009c37d074a) (w 0xa430540e782ca 0x6ee1b1806682cb 0x5425081f5029d 0x7f61e681fc8457)))))))) (q (q (q (q (q (q (q (w 0x5c60b8814103cd 0x2c00181290131 0xcbc1754003865e 0xdc41b280088017) (w 0xe740db88208133 0x62c17081ba8253 0x116c212847e8377 0xc8400442338642)) (q (w 0xc9c220847c846f 0xd8c1b580088477 0xe8c004426587b6 0xd8c010426f86c6) (w 0xe6400440218786 0x861b580210742 0x44003800d0001 0x360d2846e800f))) (q (q (w 0x49a008c37d01f5 0x640c281810036 0x30c108852903d2 0x68c13087b303a2) (w 0x171429d85210abe 0x170411285c30b2a 0x26200cc40b093a 0x12a4004401b84be)) (q (w 0xe7426f82230996 0x1b7c05e85fe8133 0x111c1188536817b 0x9ec08a87588187) (w 0xfa07dc02506ea 0x49e303803f862a 0x1b0c35f81c90d99 0xdc02682c08303)))) (q (q (q (w 0x1940e582170f3e 0x19c140802501a6 0x13d40688493004b 0x126c0c081eb01f6) (w 0xdc24981c4806f 0x1361b38008806f 0x902032c375022e 0x123c36840678926)) (q (w 0xbfc1ab8493038a 0xcbc01b81290eb2 0xdc24981c2806f 0x12a40168172806f) (w 0x124c06980250f3e 0x2940f580fb069a 0x96003832f006e 0x224361803f0d7d))) (q (q (w 0x6ea01bc6cd004a 0xcbc0db875901e2 0x193c01b403f800e 0x22424981c5007e) (w 0x1943414025804a 0x12a40c94025804a 0x9dc15986cc806f 0x103c3ac81d90512)) (q (w 0x9409e85c30ae6 0x942078493024e 0xfc1228024807f 0x194368403f8926) (w 0x4f201fc6bf007e 0xcf400e86070336 0xba044c0251046 0x22403280d1803a))))) (q (q (q (q (w 0x17e2032c025067a 0xfc41180650486 0x454068403f8926 0xcbc19e803f069a) (w 0x123c0038493004a 0x524120403f8eae 0xdb4144804b04ee 0x1d640db84930316)) (q (w 0x1c012803f065e 0xfc1b680a50492 0xfe1ba8008804b 0x1a0c01283ad074e) (w 0x12e05c85e8804b 0x12a032c315040d 0x16dc006404b815a 0x169408c400d908e))) (q (q (w 0x117c09140898b32 0x157c290809081a3 0x34e00a823e8123 0x78436240f190a6) (w 0x4660fa84a0822b 0xe2093c1ef0b01 0x3240be81fb00e2 0x5a4071826300e6)) (q (w 0xe6105808504ba 0xad2038c1170a1d 0x5a412e83bb0d5e 0x14843d7855d0b32) (w 0x38e10585190a3e 0x1f3c07580e90001 0x5aa046c32f011a 0xeb43c540e98fe6)))) (q (q (q (w 0x526003824e81d7 0x57a0b4c00703b5 0x1c22e415f800e 0x496003812482d7) (w 0x59a0b9c007030d 0x1c0d44167800e 0x2be00380ae82fb 0xaaa05bc007016d)) (q (w 0x5540764007800e 0xe341144155865e 0x404118814a8303 0x66409680308203) (w 0x5fc0a64031821a 0x540c7410d825a 0x5360f688528297 0x157c01c83790c49))) (q (q (w 0x148c18a85210df6 0x1d343f485990a16 0x1b840a580150e96 0x167c0764039802a) (w 0xcbc18a80730136 0x60405c860e80e7 0x174c30c862d0b3e 0x21404a832f06f2)) (q (w 0x214c01c831500e6 0x32a01cc27d029a 0x214c01c80738312 0x17c4025859e8073) (w 0x17cc0c0832f01da 0x181c3068315029a 0x214c00a80390c02 0x55201cc0390f8a)))))) (q (q (q (q (q (w 0xe601c885309a2 0xe601c807310a5 0x9f400a83b50101 0x12c3db810080e7) (w 0x112403281810b5e 0x139430685f30282 0xed40fa84a10f1e 0x181c18a80150c02)) (q (w 0xe403987c500e6 0x7c31e403990a6 0x214c0c486be803f 0x2cc183404b8072) (w 0x1c4c25084e50db2 0x12c00a85f903ea 0x88401c871910a6 0x214c116850d0072))) (q (q (w 0x12e429814f0073 0x2a43c0882d0579 0x60403286350b5e 0xc5400a86d30d8e) (w 0x20c00a83b503c2 0xe402580e50682 0x644324404b90a6 0x12c25340658c4e)) (q (w 0x8aa025c8530072 0x784065407389a2 0xe402580730103 0x78435f404b90a6) (w 0xe642980390096 0x214a025c32f044d 0x29439d4073827e 0x25609988528107)))) (q (q (q (w 0x1b4410f804b0c69 0x1b3436384970346 0x12c3a340cb802a 0x12c0d340e58c86) (w 0x1934046862a8203 0x125c07280b30202 0x182a046c1a3043e 0x2342f484970096)) (q (w 0x32c0d180d3043e 0x2bc1bc8064811b 0x32c04682090072 0x254429803900e6) (w 0x2cc3ed876880cb 0x18343b18749092e 0x196039809500ca 0x12c39880790c81))) (q (q (w 0x2540328015014a 0x8b4429803900e6 0x29439a404b90a6 0x20c03280390096) (w 0x22a025c03900ca 0x12e01c804b01f6 0x7840dc83750da1 0x19608780c10012)) (q (w 0x784369821f0c69 0x53c06981a300ca 0x2943614065824e 0x214c01c804b00ca) (w 0x9f4429804b03c2 0x125c07d86d080cb 0xe4025806503c2 0x45c01f403990a6))))) (q (q (q (q (w 0x191a025c08b007f 0x19626c80eb039e 0x38a03cc0870115 0x1d4074860f0c72) (w 0x26c05c801f008e 0xc02083790016 0x1e412c801502e2 0x22c04a88530072)) (q (w 0xd1c44d40038efa 0x214c023822d023a 0x214c01c80790f8e 0x64a001c003012a) (w 0xc3e9401f8b3e 0xac40e687c68007 0x4a40c9837d00fa 0x79c0a080650126))) (q (q (w 0x5419782570162 0xe4001809504b2 0xfc3e2406590a6 0xc03280150162) (w 0x632001c03910a6 0xc01fc4970ffe 0x208a001c8530072 0x196056832f01be)) (q (w 0x2c2cf823d0101 0x2e0548015065e 0x1df431a81910c2d 0x1b4203cc37903c2) (w 0x1943698635032e 0x2c09383b900f2 0x334067801e8017 0xcbc07984ed04ca)))) (q (q (q (w 0x12a005c00b0562 0xfc00a800b0162 0xe42980390006 0xc4416481f90399) (w 0x2ac04885868017 0x91c3eb809d0016 0x44c14683870576 0x215a005c04707f6)) (q (w 0xc0c287401f846a 0x57c287403989a6 0xe601c814902ba 0xea01fc38700c5) (w 0xe429800302a2 0x71a01dc11f0079 0xf603b80a3013a 0x1e8c01e826d101d))) (q (q (w 0x6fc0648143028a 0x1ebc40682250b2a 0x15642ad855d0f6e 0x153402285550aae) (w 0x82c01d80850346 0x62400a809504fa 0x7842ff403d90a6 0xd24429803d0932)) (q (w 0xa4415887bf0006 0x17ea01ec49710a6 0xde401e40458402 0xc7c004403d831a) (w 0xf624b803c8097 0xdd441d845b0099 0x9bc1eb800880c7 0x3f4032c36b06c6))))))) (q (q (q (q (q (q (w 0x158c3bb816c80ef 0x3fc179407984d6 0xe1c03c800b0852 0xb6c29e400b87f6) (w 0x15c42ae816d026a 0x584063851d0a3e 0xe3c14683fb008e 0x7c02d40798726)) (q (w 0x21410588550076 0xdcc311401f808e 0x274051801f0e5e 0x3c404a800b00f2) (w 0x188a02dc00300e6 0x7c397864300ee 0x16c15d8247013a 0x2c023828d072a))) (q (q (w 0xc03980f1012a 0x126401e885309c2 0x16140208853045a 0xf43ff87128017) (w 0x634005849910a6 0x6f4397400b892e 0xd142b2401f8e26 0x1dd42b884a5020a)) (q (w 0xec06485170a3a 0xfec02380850932 0x5439e403b851a 0x254105803a8083) (w 0xee001807301e2 0x125c01d87cd0e8d 0xdf40fe403b8932 0x9e41e783d30136)))) (q (q (q (w 0x14843ba87b700ea 0x5b412885750ada 0xec135870b0c72 0x3c41fd828d0ea6) (w 0x2c1a480730006 0x91c05086428077 0xdd403184d506fa 0x1cc023822d09b2)) (q (w 0x1d2400180f1051a 0xf41a4800b0076 0x1df201dc49910a6 0xdd4110400b8016) (w 0x6c4128817b0012 0xd2400584d90fde 0x16e01d803d10a6 0x37430e83790441))) (q (q (w 0x16c31e80e70712 0xc01d80bf0fde 0x214c01e800b09b2 0xec24c801e8007) (w 0x1f4c0018853007a 0x2e09780008007 0x126442981150005 0x7e3f785f88007)) (q (w 0x1b4a01dc0290ed1 0x1caa01ec6c1004a 0x1cea02dc769004a 0x8da031c721004a) (w 0xa439c4073864e 0x1e613a86d080ef 0x1eac0e081b50a79 0xdd402640818d5e))))) (q (q (q (q (w 0x1d240128722809b 0x1c9c01287628107 0x12e192804a810b 0x22001c4930005) (w 0x6c4128836b0446 0x4b428d408789be 0x2042a180d48117 0x23600187b88103)) (q (w 0x4343d586af0101 0x13e42ae85990112 0x147428f85210f02 0x1bba040c3fb0a2e) (w 0x226023840d051a 0x74a048c0030241 0xc13f40938006 0x1240278000812b))) (q (q (w 0x28e00181aa809f 0x6ca054c00303a9 0xc04740ab8006 0x25e0018096811f) (w 0x75a056c003035d 0xc1a540af8006 0x2ce00181688163 0x16205cc00303b9)) (q (w 0xc00e40598006 0x3060018268803b 0xba036c00300d9 0xc0e2402f8006) (w 0x2f600180bc818f 0x1d92001c0030031 0x18c39b40198222 0x1b1424886ce8193)))) (q (q (q (w 0x33624785508197 0x86c067c01d018d 0x23c04b800081a7 0x24c0678608811f) (w 0x25e41c80cb01a6 0x7405840cf8122 0x17e2067c097019e 0x33c05d40d3811a)) (q (w 0xa403340bb812e 0x33e04986ce80cf 0x2ec0a380c70d9d 0x3542a8848f01ab) (w 0x33c30440d58122 0x33e05d802f0052 0xe1c0ce820f1079 0x184102845081bb))) (q (q (w 0x8d429f40618fce 0xe1c03040df8472 0xa1c14a406181ba 0x3741c383550a7e) (w 0xe1c0f980dd01be 0x20dc01481570eaa 0xa437440df8176 0x33c06f80298dce)) (q (w 0x33e06680d50176 0x23430384e1003d 0x2c605880ce803f 0x37e04a87ff0da1) (w 0x37e06f80950d99 0xb540a9885f00c1 0xaec03f80dd0102 0x1b243638617008e)))))) (q (q (q (q (q (w 0x2541c386bb0d7e 0x37c088801506f2 0x33c06a80bb0162 0x6e2030c0cf0182) (w 0x18603080cf012a 0x1b3a03fc1650c11 0xcf4054807980f2 0x33405d80610103)) (q (w 0x1d1a030c0610146 0x1fa058c74504aa 0x254363407f8126 0x18405d8015007e) (w 0x20405d403f819e 0x33401f80a3007e 0x3e201fc03f0146 0x125401f80bb00ee))) (q (q (w 0xdb401fc03f0e5e 0x2543a240618e8e 0x1dc247806080ef 0x1de24880618d8a) (w 0x16619780590a29 0x125401f807703c5 0x9640f8403f80c2 0x21643c380a680c3)) (q (w 0x1b9c070860880ef 0x29e24881de8103 0x20a05dc4910161 0x33e01f87450406) (w 0x3562fd80250c19 0x1143af80710ecd 0x12440674071807e 0x35601f80d4819f)))) (q (q (q (w 0x134c05c80070099 0x13606380ca800f 0x20a05cc03f0a25 0x80c063c03f0922) (w 0x136048804c8197 0x2461e080db02b5 0x1d24306808d1065 0x9403840db807e)) (q (w 0x7c0174071867a 0x7c0388078803f 0x182200fc02f01b6 0x33400f407181aa) (w 0x34c2d8821481ab 0x7e06d801f01aa 0x7a038c09300e1 0x7c03880530126))) (q (q (w 0x1d9a00fc01f012a 0x1b4c05c8053812a 0x80c00e40b9807e 0x1d5c026801f01a7) (w 0x2e42d886ce81ab 0x1d9206ec0d50d9a 0x1d7a06fc5b10072 0x37e06f80e1812a)) (q (w 0x2e406f85b10aa1 0x37406a80df042a 0x2a437340dd8172 0x38e0ff85b101bf) (w 0x1c6c04a80dd0d7d 0x7c206ac0dd01aa 0x2e400f80bf0b62 0x376366804d04b2))))) (q (q (q (q (w 0x16c40ad82670445 0x80c37384df0042 0x3740ff820d0b62 0x37606a80a50172) (w 0x354072c36d0d05 0x5d40bb80aa81cf 0x56c0d6845b08fa 0x2b41b5888302e6)) (q (w 0x3a619484df012a 0x23c02483390121 0x21c08380e701d2 0x2fc26f802106de) (w 0x2e406e8095003e 0x254117825901aa 0x394071401f81ba 0x35405c80dd003e))) (q (q (w 0x3e012800e803f 0x3c38d836d0275 0x3e00f80d50172 0x1b3a00fc03f0da5) (w 0x32c010c5f1011a 0x24c04a86088093 0x1d2024c0490436 0x4f42e28521043a)) (q (w 0x1c3414075809a 0x960128075010f 0x1b3c00a819f0d8d 0x3c023801d1032) (w 0x2e401286c3009a 0x1f2a012c049001e 0x1e05c8025000e 0x1484031828f0c81)))) (q (q (q (w 0xfc026813d0b8a 0x134024800f01a6 0xe2012c0b9010e 0x9404a8583012a) (w 0x302003c0b9000e 0x382012c6cf0146 0x1e00386cd0196 0x1ec002808d0849)) (q (w 0x26400480f7016a 0xdac1b1808f0016 0x9c00d8265036e 0x137c0638045065e) (w 0x841548067009a 0x16003800f01b6 0xdb401780930509 0x202002c007000a))) (q (q (w 0x3dc04c400b8922 0xe74132805906d6 0x96a00dc4df004e 0x6c36040218186) (w 0xda013c2a9017e 0x1154263877b05ce 0xaa4371808b088e 0x58a01bc04d007e)) (q (w 0x5b4118827702de 0x168c2af857304b6 0x1f42d480370b4a 0x6841d2882902a6) (w 0x843714037809a 0x145c28f87b70aba 0x40c2ec81a1006e 0xdbc03285bf0c2e))))))))) (q (q (q (q (q (q (w 0x1b1c0cf821d013a 0x1b14367801506da 0xaa4065801b004e 0x1aec26f8047017e) (w 0x2e4002800f009a 0x65411d4021800e 0xde0728006804f 0x56c0d680b50465)) (q (w 0x2dc1cf8265020e 0x13404a84df06de 0x109403d815a8073 0x13404a836d0552) (w 0x12e40138166808b 0x120c2da812b026e 0x21b4004837d0902 0x2b426f8223099a))) (q (q (w 0x9e026818308b2 0x5dc09c808f0155 0x8ec23e800902ea 0x18a4109825b032a) (w 0x137c217848106de 0xdb400c8095015a 0x260c1807308b2 0x4ac0e78033011d)) (q (w 0x49425c80570156 0x17c0ca817d088a 0x4c07a823b0512 0x524004837d1106) (w 0x157401382310496 0x145c28f85250eea 0x218c32580a1108a 0xe4394804508b2)))) (q (q (q (w 0x25401b8745080e 0x1402380bf0552 0x2e426f8259001e 0x13401080ad000e) (w 0x1c01f80688013 0x83410180248027 0x4c05f82a90036 0x240028007001e)) (q (w 0x25407280de800b 0x160038009000a 0x13400a84db0231 0x1d7c10180848013) (w 0x1415487630012 0x1601f8007001e 0x1e01f808d0c19 0xecc0b580af00d5))) (q (q (w 0x1344251883b0992 0x13405f8060801f 0x10041fb80408027 0xea00dc04d0f4a) (w 0x74385875b0006 0x7c029804d007e 0xfc02480050e76 0x13400e80628007)) (q (w 0x860248203007e 0x1c4439080fb0e71 0x62012c04d003a 0x1dd400b40198042) (w 0x16642c683130a42 0x68c00d881f0262 0x1b1c26886c9009a 0x10cc1af4017802a))))) (q (q (q (q (w 0x94c11880b304c2 0x128c0d1801b0606 0x11ac007844709a2 0x5c31a80ed009a) (w 0x9400c833d00f2 0x1423580490006 0xa6c000400f8d86 0xb1416382830502)) (q (w 0x1374198804f0096 0x128c016821900da 0x362000c04d012a 0x5e02683890346) (w 0x1dc25c802b0955 0x172013c04d0142 0xc7c4088123060a 0x3b4165829908be))) (q (q (w 0x5c1188027006a 0x178400083cb0212 0x3bc1c480a100de 0x68c12c801b08d6) (w 0x1d143aa8737017e 0x13404a83790c52 0x342d08884802f 0x26c008400d8036)) (q (w 0x5640fb8023018a 0xc6403b8031001a 0x42f0810b0086 0x96400d846b0796) (w 0x1d143aa8737017e 0x94425183790c52 0xfc02680950c96 0x3b41d980d08003)))) (q (q (q (w 0x192c12880010e9e 0x25412c846b002e 0x940108019001e 0x124002846b0006) (w 0x1c6c04a86be8003 0x6e4000c0210002 0x3601085508007 0x600180950002)) (q (w 0xe01f836d00b5 0xa440f180a50175 0x3c1b6871c801f 0x3e06680018002) (w 0x3a000c1b90001 0x1d12000c001012a 0x1b3a007c03f0106 0x1e2008c03f007a))) (q (q (w 0x460088017867a 0x540fa878f000d 0x14235802f0022 0x1e02680010552) (w 0x13400e878f0e71 0x6604486c68023 0x7d400f80110d86 0x11ac0038013002a)) (q (w 0x13400082a9000a 0x25403f8070800f 0x740644011800e 0x46a009c04d007e) (w 0x40238005013e 0x93439b401b809a 0xcf4058801b0e72 0x1c00880950026)))))) (q (q (q (w 0x35c008c0cd000f 0x6400e401b800e 0x25400a8051009a 0x14003801b0022) (w 0x125400740078002 0x3c00181de801f 0x29c0584003800e 0xc247800f867a)) (q (w 0x1543144011800e 0x443a2843506de 0x1c0028003001e 0x20bc0884003809a) (w 0x3c0048178801f 0xfc235801503ea 0x41548005009a 0x2f2000c003000e))) (q (q (w 0x4a001c0010016 0xa2001c003002e 0x400180970152 0xe06781e5001a) (w 0xc04a80010d71 0x405180028003 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h44 h58 h59 h64 h92 h106 h108 h110 h114 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742999 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1500,Z2660,Z3933⟩,⟨Z462,(R u106 Z1749 106),(R u121 Z2939 121),Z4020⟩,⟨Z811,(R u101 Z1997 101),Z3323,Z4096⟩,⟨(R u21 Z1140 21),Z2385,Z3716,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z67 65),Z1539,(R Z2695 u114 114),Z3952⟩,⟨Z519,Z1808,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4037⟩,⟨Z898,Z2045,Z3439,Z4124⟩,⟨Z1199,Z2416,Z3789,Z1199⟩⟩,⟨⟨Z157,Z1583,Z2795,Z3972⟩,⟨Z567,(R Z1866 u108 108),(R (R Z3236 u59 59) u64 64),(R Z4055 u27 27)⟩,⟨Z989,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3522,(R Z4143 u114 114)⟩,⟨(R u92 Z1315 92),(R u110 Z2476 110),Z3862,(R u92 Z1315 92)⟩⟩,⟨⟨(R Z323 u5 5),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2850,Z3994⟩,⟨(R Z692 u16 16),(R u110 (R u101 Z1936 101) 110),Z3301,Z4072⟩,⟨(R u85 Z1066 85),(R u101 Z2317 101),Z3620,Z4163⟩,⟨(R u92 Z1430 92),(R Z2642 u123 123),Z3915,(R u92 Z1430 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1511,Z2664,Z3937⟩,⟨(R Z484 u42 42),Z1765,(R u121 Z2943 121),Z4025⟩,⟨Z826,Z2011,Z3333,Z4100⟩,⟨(R u85 Z1157 85),Z2389,Z3733,(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1545,(R u37 (R u21 Z2716 21) 37),Z3958⟩,⟨Z545,Z1818,(R u121 Z3143 121),(R Z4042 u114 114)⟩,⟨(R Z932 u114 114),Z2054,Z3496,Z4130⟩,⟨Z1218,Z2421,Z3821,Z1218⟩⟩,⟨⟨Z174,Z1589,Z2811,Z3977⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u37 (R Z1888 u5 5) 37),(R Z3259 u123 123),(R Z4059 u27 27)⟩,⟨(R Z1011 u28 28),Z2207,Z3570,(R Z4147 u114 114)⟩,⟨(R u92 Z1369 92),(R Z2564 u49 49),Z3874,(R u92 Z1369 92)⟩⟩,⟨⟨Z403,Z1656,Z2856,(R Z4002 u114 114)⟩,⟨(R u110 Z715 110),(R u37 Z1959 37),Z3305,Z4077⟩,⟨(R u21 Z1077 21),(R u110 (R u106 Z2362 106) 110),Z3649,Z4167⟩,⟨(R u92 Z1435 92),Z2647,Z3919,(R u92 Z1435 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1515,Z2678,Z3942⟩,⟨(R u106 Z500 106),Z1782,(R u58 (R u57 Z2948 57) 58),Z4029⟩,⟨(R u85 (R u65 Z862 65) 85),Z2022,Z3384,Z4105⟩,⟨(R u85 Z1171 85),Z2395,Z3760,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1553,(R u101 (R u85 Z2746 85) 101),Z3963⟩,⟨Z551,Z1837,(R (R (R Z3182 u46 46) u61 61) u64 64),Z4046⟩,⟨(R Z957 u27 27),(R u121 (R u106 Z2096 106) 121),Z3508,Z4134⟩,⟨(R u121 Z1268 121),Z2427,Z3828,(R u121 Z1268 121)⟩⟩,⟨⟨Z182,Z1598,Z2824,Z3982⟩,⟨Z619,(R u101 Z1894 101),Z3291,(R Z4063 u27 27)⟩,⟨(R u92 Z1020 92),(R (R Z2220 u108 108) u123 123),Z3612,Z4152⟩,⟨(R u92 Z1375 92),(R (R Z2616 u49 49) u59 59),Z3883,(R u92 Z1375 92)⟩⟩,⟨⟨(R u1 Z417 1),(R u101 (R u65 Z1698 65) 101),(R Z2885 u64 64),Z4010⟩,⟨(R Z747 u16 16),(R u37 Z1971 37),Z3314,Z4083⟩,⟨(R u85 Z1106 85),(R u110 Z2369 110),Z3656,(R u85 Z1106 85)⟩,⟨(R u92 Z1440 92),Z2651,(R Z3924 u27 27),(R u92 Z1440 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1530,Z2683,Z3946⟩,⟨Z506,Z1797,(R u58 (R u57 Z2955 57) 58),Z4033⟩,⟨Z883,Z2031,Z3433,Z4110⟩,⟨Z1189,Z2411,Z3764,Z1189⟩⟩,⟨⟨Z150,Z1562,Z2766,Z3967⟩,⟨Z557,(R Z1843 u44 44),Z3231,(R Z4050 u27 27)⟩,⟨Z982,(R u110 (R u106 Z2161 106) 110),Z3514,Z4139⟩,⟨Z1282,Z2435,Z3854,Z1282⟩⟩,⟨⟨Z193,Z1606,Z2837,(R Z3986 u27 27)⟩,⟨Z645,(R u101 (R Z1904 u69 69) 101),Z3295,Z4067⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2299 u41 41) u46 46) u61 61),Z3616,Z4159⟩,⟨(R u92 Z1423 92),Z2632,(R Z3902 u27 27),(R u92 Z1423 92)⟩⟩,⟨⟨(R u65 Z446 65),Z1724,Z2907,Z4016⟩,⟨Z774,(R u101 Z1986 101),Z3318,(R Z4088 u114 114)⟩,⟨Z1129,(R u110 (R u106 Z2374 106) 110),Z3668,Z1129⟩,⟨(R u21 Z1455 21),Z2656,Z3928,(R u21 Z1455 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1501,Z2661,Z3934⟩,⟨Z470,(R u106 Z1753 106),(R u121 Z2940 121),Z4021⟩,⟨Z812,(R u101 Z1998 101),Z3325,Z4097⟩,⟨(R u21 Z1142 21),Z2386,Z3719,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1541,(R Z2696 u114 114),(R Z3953 u114 114)⟩,⟨Z521,Z1810,(R u121 Z3132 121),Z4038⟩,⟨Z899,Z2048,Z3458,(R Z4125 u114 114)⟩,⟨Z1200,Z2417,Z3791,Z1200⟩⟩,⟨⟨Z158,Z1585,(R Z2802 u114 114),(R Z3973 u114 114)⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R Z1868 u108 108),Z3239,(R Z4056 u27 27)⟩,⟨Z992,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3524,(R Z4144 u114 114)⟩,⟨(R u92 Z1317 92),(R Z2486 u108 108),Z3863,(R u92 Z1317 92)⟩⟩,⟨⟨Z353,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2851,Z3998⟩,⟨(R (R Z694 u16 16) u46 46),(R u110 (R u101 Z1939 101) 110),Z3302,Z4074⟩,⟨(R u85 Z1068 85),(R u110 (R u106 Z2356 106) 110),Z3632,Z4164⟩,⟨(R u92 Z1431 92),(R Z2644 u123 123),Z3916,(R u92 Z1431 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1512,Z2665,Z3938⟩,⟨(R u106 Z489 106),Z1770,(R u121 Z2944 121),(R Z4026 u114 114)⟩,⟨Z829,Z2016,Z3339,Z4101⟩,⟨(R u85 Z1166 85),Z2390,Z3756,(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1546,(R u101 (R u85 Z2736 85) 101),Z3959⟩,⟨Z547,Z1822,(R u121 Z3144 121),Z4043⟩,⟨Z936,Z2056,Z3500,Z4131⟩,⟨Z1222,Z2424,Z3823,Z1222⟩⟩,⟨⟨Z176,Z1592,Z2813,Z3978⟩,⟨(R u92 Z594 92),(R u101 Z1889 101),(R Z3260 u123 123),(R Z4060 u27 27)⟩,⟨(R Z1013 u28 28),Z2214,Z3604,Z4148⟩,⟨(R u92 Z1370 92),Z2594,Z3875,(R u92 Z1370 92)⟩⟩,⟨⟨Z404,(R u37 (R u1 Z1666 1) 37),Z2859,Z4004⟩,⟨(R u110 Z717 110),(R u37 Z1961 37),Z3306,Z4078⟩,⟨(R u85 Z1103 85),(R u110 (R u106 Z2366 106) 110),Z3651,(R u85 Z1103 85)⟩,⟨(R u92 Z1436 92),Z2648,Z3921,(R u92 Z1436 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1516,Z2679,Z3943⟩,⟨(R u106 Z501 106),Z1785,(R u58 (R u57 Z2950 57) 58),Z4030⟩,⟨(R u85 (R u65 Z868 65) 85),Z2025,Z3417,(R Z4106 u114 114)⟩,⟨Z1180,Z2399,Z3761,Z1180⟩⟩,⟨⟨Z139,Z1556,Z2753,Z3964⟩,⟨Z554,(R Z1839 u44 44),(R u110 Z3187 110),Z4047⟩,⟨(R Z962 u27 27),(R u121 (R u106 Z2100 106) 121),Z3509,Z4136⟩,⟨(R u121 Z1271 121),Z2428,Z3829,(R u121 Z1271 121)⟩⟩,⟨⟨Z186,Z1599,Z2829,Z3983⟩,⟨Z621,(R u101 Z1895 101),Z3292,(R Z4064 u27 27)⟩,⟨Z1038,(R (R Z2221 u108 108) u123 123),Z3613,Z4155⟩,⟨(R Z1393 u123 123),(R (R Z2618 u49 49) u59 59),Z3886,(R Z1393 u123 123)⟩⟩,⟨⟨(R u65 Z434 65),(R u101 (R u65 Z1703 65) 101),Z2886,Z4011⟩,⟨(R Z748 u16 16),(R u37 Z1972 37),Z3315,Z4084⟩,⟨(R u85 Z1108 85),(R u110 Z2371 110),Z3658,(R u85 Z1108 85)⟩,⟨(R u92 Z1441 92),Z2652,Z3925,(R u92 Z1441 92)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1532,Z2690,Z3948⟩,⟨Z512,Z1798,Z3052,(R Z4034 u27 27)⟩,⟨Z894,Z2042,Z3434,Z4111⟩,⟨Z1191,Z2413,Z3776,Z1191⟩⟩,⟨⟨Z151,Z1563,Z2778,Z3968⟩,⟨Z558,(R Z1844 u44 44),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4051 u27 27)⟩,⟨Z983,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3515,Z4140⟩,⟨Z1288,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3858,Z1288⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1627 u16 16) u28 28),Z2840,Z3988⟩,⟨Z671,(R u37 Z1906 37),Z3296,Z4069⟩,⟨(R u85 Z1060 85),(R u110 (R u101 Z2304 101) 110),Z3617,Z4160⟩,⟨(R u92 Z1424 92),Z2636,Z3903,(R u92 Z1424 92)⟩⟩,⟨⟨Z455,Z1728,Z2908,Z4017⟩,⟨Z775,(R u101 Z1987 101),Z3319,Z4089⟩,⟨(R u21 Z1130 21),(R u110 Z2379 110),Z3670,(R u21 Z1130 21)⟩,⟨(R u21 Z1461 21),Z2657,Z3930,(R u21 Z1461 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1503,Z2662,Z3935⟩,⟨Z471,(R u106 Z1756 106),(R u121 Z2941 121),Z4022⟩,⟨Z814,(R u101 Z1999 101),Z3327,Z4098⟩,⟨(R u21 Z1144 21),Z2387,Z3721,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1543,(R Z2697 u114 114),Z3954⟩,⟨(R Z538 u27 27),Z1813,(R u121 Z3137 121),Z4040⟩,⟨Z901,Z2050,Z3460,Z4128⟩,⟨Z1202,Z2418,Z3792,Z1202⟩⟩,⟨⟨Z160,Z1586,(R Z2804 u114 114),Z3974⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1869 u108 108),Z3245,(R (R Z4057 u27 27) u114 114)⟩,⟨Z1005,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3525,(R Z4145 u114 114)⟩,⟨(R Z1339 u122 122),(R Z2537 u114 114),Z3864,(R Z1339 u122 122)⟩⟩,⟨⟨Z396,(R u92 Z1633 92),Z2852,Z4000⟩,⟨(R u110 Z707 110),(R u110 (R u101 Z1940 101) 110),Z3303,Z4075⟩,⟨(R u85 Z1073 85),(R u110 Z2358 110),Z3641,Z4165⟩,⟨(R u92 Z1432 92),(R Z2645 u123 123),Z3917,(R u92 Z1432 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1513,Z2666,Z3939⟩,⟨(R u106 Z492 106),Z1773,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4027⟩,⟨(R u21 (R u1 Z836 1) 21),Z2017,Z3341,Z4102⟩,⟨(R u85 Z1167 85),Z2392,Z3758,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1547,(R u101 (R u85 Z2742 85) 101),Z3960⟩,⟨Z548,Z1824,Z3155,Z4044⟩,⟨Z943,Z2061,Z3501,Z4132⟩,⟨Z1224,Z2425,Z3825,Z1224⟩⟩,⟨⟨Z177,Z1595,Z2814,Z3979⟩,⟨(R u92 Z597 92),(R u101 Z1890 101),(R Z3262 u123 123),(R Z4061 u27 27)⟩,⟨(R Z1014 u28 28),(R (R Z2217 u108 108) u123 123),Z3608,Z4150⟩,⟨(R u92 Z1372 92),Z2613,Z3880,(R u92 Z1372 92)⟩⟩,⟨⟨Z405,(R u37 (R u1 Z1672 1) 37),(R Z2881 u64 64),Z4007⟩,⟨Z718,(R u37 Z1969 37),Z3307,Z4079⟩,⟨(R u85 Z1104 85),(R u110 (R u106 Z2367 106) 110),Z3652,(R u85 Z1104 85)⟩,⟨(R u92 Z1438 92),Z2649,Z3922,(R u92 Z1438 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1519,Z2681,Z3944⟩,⟨(R u106 Z504 106),Z1788,(R u58 (R u57 Z2951 57) 58),Z4031⟩,⟨(R u85 (R u65 Z873 65) 85),Z2028,Z3427,Z4107⟩,⟨Z1182,Z2401,Z3762,Z1182⟩⟩,⟨⟨Z141,Z1557,Z2764,(R Z3965 u27 27)⟩,⟨Z555,(R Z1840 u44 44),(R Z3206 u122 122),Z4048⟩,⟨Z971,(R u121 Z2102 121),Z3510,Z4137⟩,⟨(R u121 Z1274 121),Z2430,Z3830,(R u121 Z1274 121)⟩⟩,⟨⟨Z188,Z1600,Z2830,Z3984⟩,⟨Z622,(R u101 Z1896 101),Z3293,Z4065⟩,⟨(R u21 Z1044 21),(R Z2222 u123 123),Z3614,Z4156⟩,⟨(R u92 Z1421 92),Z2623,Z3899,(R u92 Z1421 92)⟩⟩,⟨⟨(R u65 Z440 65),(R u101 (R u65 Z1704 65) 101),Z2898,Z4012⟩,⟨(R Z749 u16 16),Z1983,Z3316,Z4086⟩,⟨(R u85 Z1109 85),(R u110 (R u106 Z2372 106) 110),Z3660,(R u85 Z1109 85)⟩,⟨(R u92 Z1445 92),Z2653,Z3926,(R u92 Z1445 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1533,Z2691,Z3949⟩,⟨Z516,Z1799,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4035⟩,⟨Z896,Z2043,Z3436,Z4112⟩,⟨Z1193,Z2414,Z3784,Z1193⟩⟩,⟨⟨Z155,(R Z1574 u27 27),Z2793,Z3969⟩,⟨Z559,Z1845,(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4052 u27 27)⟩,⟨Z985,Z2170,Z3519,(R Z4141 u114 114)⟩,⟨Z1305,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3860,Z1305⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2841,Z3991⟩,⟨Z676,(R Z1931 u46 46),Z3297,Z4070⟩,⟨(R u85 Z1062 85),(R u110 (R u101 Z2310 101) 110),Z3618,Z4161⟩,⟨(R u92 Z1427 92),Z2639,Z3905,(R u92 Z1427 92)⟩⟩,⟨⟨Z459,(R Z1734 u42 42),Z2909,(R Z4018 u27 27)⟩,⟨Z807,(R u101 Z1995 101),Z3321,Z4090⟩,⟨(R u21 Z1131 21),Z2382,Z3672,(R u21 Z1131 21)⟩,⟨(R u85 Z1475 85),Z2658,Z3931,(R u85 Z1475 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1504,Z2663,Z3936⟩,⟨Z473,(R Z1761 u114 114),(R u121 Z2942 121),Z4024⟩,⟨Z824,(R u101 Z2000 101),Z3328,Z4099⟩,⟨(R u85 Z1156 85),Z2388,Z3724,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1544,(R u37 (R u21 Z2710 21) 37),Z3957⟩,⟨Z542,Z1814,(R u121 Z3138 121),Z4041⟩,⟨Z908,Z2051,Z3467,Z4129⟩,⟨Z1216,Z2420,Z3816,Z1216⟩⟩,⟨⟨Z161,Z1588,Z2806,Z3976⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z1870 u108 108),(R Z3258 u123 123),(R Z4058 u27 27)⟩,⟨(R Z1010 u28 28),(R (R Z2195 u44 44) u59 59),Z3564,(R Z4146 u114 114)⟩,⟨(R u92 Z1368 92),Z2560,Z3868,(R u92 Z1368 92)⟩⟩,⟨⟨Z401,(R u92 Z1638 92),Z2855,(R Z4001 u114 114)⟩,⟨(R u110 Z713 110),Z1958,Z3304,Z4076⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u110 (R u106 Z2361 106) 110),Z3645,Z4166⟩,⟨(R u92 Z1433 92),(R Z2646 u123 123),Z3918,(R u92 Z1433 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1514,Z2667,Z3940⟩,⟨(R u106 Z495 106),Z1774,(R u58 (R u57 Z2947 57) 58),Z4028⟩,⟨(R u21 (R u1 Z842 1) 21),Z2019,Z3380,Z4104⟩,⟨(R u85 Z1170 85),Z2394,Z3759,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1550,(R u101 (R u85 Z2745 85) 101),Z3962⟩,⟨Z550,Z1828,Z3158,Z4045⟩,⟨Z946,(R u121 (R u106 Z2093 106) 121),Z3505,(R Z4133 u114 114)⟩,⟨(R u121 Z1265 121),Z2426,Z3826,(R u121 Z1265 121)⟩⟩,⟨⟨Z180,Z1597,Z2815,Z3980⟩,⟨(R u92 Z603 92),(R u101 Z1891 101),(R Z3263 u123 123),(R Z4062 u27 27)⟩,⟨(R Z1015 u28 28),(R (R Z2219 u108 108) u123 123),Z3610,Z4151⟩,⟨(R u92 Z1373 92),(R (R Z2615 u49 49) u59 59),Z3881,(R u92 Z1373 92)⟩⟩,⟨⟨(R u1 Z408 1),(R u101 (R u65 Z1692 65) 101),(R Z2884 u64 64),Z4008⟩,⟨Z724,(R u37 Z1970 37),Z3308,Z4080⟩,⟨(R u85 Z1105 85),(R u110 (R u106 Z2368 106) 110),Z3654,(R u85 Z1105 85)⟩,⟨(R u92 Z1439 92),Z2650,Z3923,(R u92 Z1439 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1522,Z2682,(R Z3945 u27 27)⟩,⟨(R u106 Z505 106),Z1796,(R u58 (R u57 Z2953 57) 58),Z4032⟩,⟨(R u85 (R u65 Z875 65) 85),Z2029,Z3432,Z4109⟩,⟨Z1187,Z2409,Z3763,Z1187⟩⟩,⟨⟨Z149,Z1561,Z2765,Z3966⟩,⟨Z556,(R Z1842 u44 44),Z3211,Z4049⟩,⟨Z980,(R u121 Z2106 121),Z3512,Z4138⟩,⟨(R u121 Z1277 121),Z2432,Z3832,(R u121 Z1277 121)⟩⟩,⟨⟨Z192,Z1602,Z2832,(R Z3985 u27 27)⟩,⟨Z625,(R u101 Z1898 101),Z3294,Z4066⟩,⟨(R u21 Z1046 21),Z2276,Z3615,Z4157⟩,⟨(R u92 Z1422 92),Z2630,Z3901,(R u92 Z1422 92)⟩⟩,⟨⟨(R u65 Z443 65),Z1712,Z2906,Z4014⟩,⟨Z756,(R u101 Z1985 101),Z3317,(R Z4087 u114 114)⟩,⟨(R u85 Z1111 85),(R u110 (R u106 Z2373 106) 110),Z3665,(R u85 Z1111 85)⟩,⟨(R u21 Z1449 21),Z2654,Z3927,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1536,Z2693,Z3951⟩,⟨Z517,Z1800,(R u92 Z3096 92),Z4036⟩,⟨Z897,Z2044,Z3437,Z4113⟩,⟨Z1197,Z2415,Z3787,Z1197⟩⟩,⟨⟨Z156,(R Z1579 u27 27),Z2794,Z3971⟩,⟨Z565,(R Z1865 u108 108),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z4053 u27 27)⟩,⟨Z986,Z2188,Z3521,(R Z4142 u114 114)⟩,⟨(R (R Z1309 u25 25) u28 28),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3861,(R (R Z1309 u25 25) u28 28)⟩⟩,⟨⟨Z300,(R (R Z1630 u16 16) u64 64),Z2849,Z3992⟩,⟨Z677,(R u110 (R u101 Z1933 101) 110),Z3298,(R Z4071 u114 114)⟩,⟨(R u85 Z1065 85),(R u101 Z2316 101),Z3619,Z4162⟩,⟨(R u92 Z1429 92),(R Z2641 u123 123),(R Z3910 u114 114),(R u92 Z1429 92)⟩⟩,⟨⟨Z460,(R Z1737 u42 42),Z2910,Z4019⟩,⟨Z808,(R u101 Z1996 101),Z3322,Z4095⟩,⟨(R u21 Z1133 21),Z2383,Z3680,(R u21 Z1133 21)⟩,⟨(R u85 Z1484 85),Z2659,(R Z3932 u114 114),(R u85 Z1484 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
