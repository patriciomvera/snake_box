import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s2676430 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12214689846) (lf 57349) (lf 57349)) (lf 125906229436549) (lf 14966989007) (lf 991297)) (node (lf 24740957921293) (lf 1062946280693858444) (lf 14832853147) (lf 3424565)) (node (lf 6641530511650192507012) (lf 170427993604118) (lf 1603340847951945796) (lf 3482023)) (node (lf 1286173) (lf 6778626117) (lf 1957999) (lf 10469859356))) (node (node (node (lf 4630814725) (lf 15033983072) (lf 4630814725) (lf 4630814725)) (lf 127005338443943) (lf 123709085573265) (lf 3416479)) (node (lf 113810124955783) (lf 16040452263) (lf 105181121531399715726983196) (lf 3227975)) (node (lf 47832446984199) (lf 16845856923) (lf 13208364209916567142438) (lf 3211649)) (node (lf 86441664369572614550798350) (lf 6912794631) (lf 130857723297968) (lf 15771877406))) (node (node (node (lf 4764917767) (lf 125358687682646) (lf 4764917767) (lf 4764917767)) (lf 128104447402149) (lf 119311307415701) (lf 3490073)) (node (lf 29138736029715) (lf 97318390276241) (lf 139103053652125) (lf 3391829)) (node (lf 118209782210711) (lf 4362592311) (lf 66527500738601) (lf 15771762704)) (node (lf 53330676293663) (lf 745549) (lf 16577781943) (lf 98967321215016))) (node (node (node (lf 22541129293829) (lf 138553766936676) (lf 22541129293829) (lf 22541129293829)) (lf 1925295) (lf 119311441764505) (lf 3375401)) (node (lf 86321931657363) (lf 33538661720085) (lf 122609976598687) (lf 3391845)) (node (lf 972861642219094152) (lf 1581121) (lf 1941739) (lf 10201423896)) (node (lf 24741763391493) (lf 5167947789) (lf 8389369917) (lf 116560312827956)))) (node (node (node (node (lf 1204357) (lf 13087801408) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 13893165199) (lf 8389402689)) (node (lf 95117487743109) (lf 7449485359) (lf 1810525) (lf 3359031)) (node (lf 17044108140563) (lf 855784546461073558) (lf 130307766132933) (lf 3449251)) (node (lf 85837127537679366701088780) (lf 55531042086981) (lf 13503516619794991923246) (lf 10603487262))) (node (node (node (lf 11074084997) (lf 1925315) (lf 11074084997) (lf 11074084997)) (lf 127005875364007) (lf 14027432081) (lf 3522821)) (node (lf 936828446616682632) (lf 1450033) (lf 123709890977949) (lf 3424585)) (node (lf 118207768879251) (lf 33539064504349) (lf 9076870068535266394278) (lf 86871082516496)) (node (lf 122606218076311) (lf 127008023044231) (lf 129757943038128) (lf 12080021539))) (node (node (node (lf 13355786375) (lf 136353804124246) (lf 13355786375) (lf 13355786375)) (lf 1044931881915957412) (lf 118761551593620) (lf 3375389)) (node (lf 46732801122323) (lf 11879686289) (lf 6510338139) (lf 3539285)) (node (lf 18143619768341) (lf 4228309039) (lf 136904835916005) (lf 86871619387416)) (node (lf 35736342732817) (lf 1679555) (lf 136905708339416) (lf 116559507521576))) (node (node (node (lf 22541666230281) (lf 138553901154406) (lf 22541666230281) (lf 22541666230281)) (lf 3288703013) (lf 136904298930389) (lf 3522857)) (node (lf 117108525670547) (lf 1387141674136010772) (lf 12986944728738600452128) (lf 3359079)) (node (lf 32437673631771) (lf 11806208975238779502624) (lf 1941613) (lf 86871887822876)) (node (lf 55528088969221) (lf 15906513101) (lf 16980590828) (lf 126455917625396)))) (node (node (node (node (lf 1597587) (lf 125357211287616) (lf 1597587) (lf 1597587)) (lf 56628540153895) (lf 1712209) (lf 3187075)) (node (lf 918828892453707908) (lf 4228243471) (lf 51133398294557) (lf 3506487)) (node (lf 47830836387863) (lf 1107989974220062870) (lf 1062977070778040484) (lf 3187075)) (node (lf 86321998758028) (lf 125908377182341) (lf 131407143362735) (lf 105563719991326))) (node (node (node (lf 11074183301) (lf 123159530176596) (lf 11074183301) (lf 11074183301)) (lf 1035923583082487942) (lf 745557) (lf 3326221)) (node (lf 1543675923) (lf 26941055115281) (lf 123709890928845) (lf 3162443)) (node (lf 100615582834823) (lf 68723839311925) (lf 9076870067985174806694) (lf 100065222246416)) (node (lf 18144022470681) (lf 5436399685) (lf 2056419) (lf 14227767331))) (node (node (node (lf 11208417415) (lf 15033262176) (lf 11208417415) (lf 11208417415)) (lf 1044931881915941000) (lf 1540282755446259734) (lf 3490079)) (node (lf 29138736029701) (lf 12953460881) (lf 6510338079) (lf 3490135)) (node (lf 1261025489527685140) (lf 106115691405471) (lf 136904835915945) (lf 100065759117336)) (node (lf 53328528744465) (lf 1794255) (lf 16712007896) (lf 126455112319016))) (node (node (node (lf 84122371432583) (lf 16913358972) (lf 84122371432583) (lf 84122371432583)) (lf 4094009381) (lf 1008925627905638552) (lf 3260715)) (node (lf 117108525703317) (lf 12148162708) (lf 1013431976714764496) (lf 3539303)) (node (lf 10404369013426501148690) (lf 12953567408) (lf 16980484325) (lf 100066027552796)) (node (lf 99517413531813) (lf 15906611405) (lf 909407) (lf 138550545711156)))) (node (node (node (node (lf 2483101701) (lf 136352327729216) (lf 2483101701) (lf 2483101701)) (lf 88858040197222780681601030) (lf 6510223437) (lf 3260675)) (node (lf 87420906365063) (lf 11879702695) (lf 68725987057693) (lf 3350935)) (node (lf 47830836371475) (lf 1414164371881811994) (lf 1892455) (lf 3383707)) (node (lf 990878240020267148) (lf 5839118407) (lf 16040730801) (lf 123155906297886))) (node (node (node (lf 1543577607) (lf 15772319828) (lf 1543577607) (lf 1543577607)) (lf 10920940892388331929636) (lf 1744981) (lf 3277079)) (node (lf 10403111059) (lf 11879702697) (lf 123709890863261) (lf 3342667)) (node (lf 118208171532435) (lf 68723570810909) (lf 8121032807) (lf 117657408552976)) (node (lf 18144022437905) (lf 1477224662940811272) (lf 16712130791) (lf 15435874339))) (node (node (node (lf 22541129293831) (lf 126459138850916) (lf 22541129293831) (lf 22541129293831)) (lf 1433773) (lf 1108004270018969750) (lf 3227941)) (node (lf 46731190509573) (lf 12148170899) (lf 123710025162959) (lf 3440993)) (node (lf 119307280490633) (lf 105015911309471) (lf 16712016041) (lf 117657945423896)) (node (lf 303139) (lf 1053962173398220994) (lf 1135045110511911098) (lf 138549740404776))) (node (node (lf 92918464454789) (lf 15906250925) (lf 1794139) (lf 3211569)) (node (lf 99516339626117) (lf 1499191) (lf 123709823844560) (lf 3342701)) (node (lf 120407194820755) (lf 1630403) (lf 16980484269) (lf 117658213859356)) (node (lf 125905424130181) (lf 7449747535) (lf 1024121) (lf 117659958689846))))) (node (node (node (node (node (lf 155655) (lf 15772074038) (lf 155655) (lf 155655)) (lf 810742502202318980) (lf 16040730831) (lf 794689)) (node (lf 9887797121270329483268) (lf 1433647) (lf 16846151899) (lf 3473717)) (node (lf 7822122132367603810436) (lf 1396149973036613654) (lf 1603340847951945764) (lf 3252619)) (node (lf 33537051025429) (lf 6778691653) (lf 7449927759) (lf 15771861020))) (node (node (node (lf 78582687194285503361908741) (lf 15302418532) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 100616656707719) (lf 14027448465) (lf 3449251)) (node (lf 927837190414786694) (lf 16040583343) (lf 105181121531399715324264476) (lf 3342663)) (node (lf 84023517546408279781031942) (lf 1126004372998078618) (lf 128108608413863) (lf 3342721)) (node (lf 86441664369572614550765582) (lf 12027736550504854511622) (lf 1071986469257216176) (lf 136350046027806))) (node (node (node (lf 4765048839) (lf 126458199326806) (lf 4765048839) (lf 4765048839)) (lf 128104984289445) (lf 121510330671253) (lf 3522841)) (node (lf 46730922074131) (lf 11879686313) (lf 8265136760400524181660) (lf 3424597)) (node (lf 118209782145159) (lf 4362592303) (lf 7047258153) (lf 136349106503696)) (node (lf 18143888220177) (lf 745551) (lf 16577650871) (lf 100066832859176))) (node (node (node (lf 22541666164741) (lf 15435915366) (lf 22541666164741) (lf 22541666164741)) (lf 1925307) (lf 136904298930391) (lf 3408169)) (node (lf 99516071190675) (lf 169328817643556) (lf 1008928926708908190) (lf 3457381)) (node (lf 118757524684936) (lf 4362592317) (lf 1958123) (lf 15771828248)) (node (lf 55528357437477) (lf 7315628109) (lf 68726792364093) (lf 117659824472116)))) (node (node (node (node (lf 1597573) (lf 116561118134336) (lf 1597573) (lf 1597573)) (lf 30239724216359) (lf 16040845519) (lf 8120967233)) (node (lf 95118293082253) (lf 4228243495) (lf 53332555817045) (lf 3408183)) (node (lf 30238247673875) (lf 1107989974220161190) (lf 130307766132901) (lf 3473785)) (node (lf 85837127663781805736280084) (lf 55531042021381) (lf 16040911055) (lf 92369580261406))) (node (node (node (lf 13221568645) (lf 16644595832) (lf 13221568645) (lf 13221568645)) (lf 127005338427527) (lf 15101206673) (lf 3547567)) (node (lf 936845489248256140) (lf 35737416622121) (lf 139103053766869) (lf 3457353)) (node (lf 87421443301511) (lf 68723570860085) (lf 8781695141208057757862) (lf 9663963152)) (node (lf 999886538786652302) (lf 963883583311200390) (lf 2056439) (lf 12214255651))) (node (node (node (lf 10134610055) (lf 138552827412566) (lf 10134610055) (lf 10134610055)) (lf 8560081976655523119240) (lf 120960574849172) (lf 3391773)) (node (lf 15944596496389) (lf 106114751733905) (lf 6510338135) (lf 3359063)) (node (lf 13745439023113) (lf 4228309023) (lf 128108608659625) (lf 10200834072)) (node (lf 53328528777233) (lf 1794253) (lf 16712122600) (lf 117659019165736))) (node (node (node (lf 1677860873) (lf 16643981419) (lf 1677860873) (lf 1677860873)) (lf 4094042157) (lf 123709622493337) (lf 3162411)) (node (lf 117110136283283) (lf 1387141674136010772) (lf 123710025212121) (lf 3408231)) (node (lf 50029859676187) (lf 12953567408) (lf 68726792429645) (lf 10469269532)) (node (lf 55528894275589) (lf 14832738501) (lf 16980590812) (lf 12080472116)))) (node (node (node (node (lf 106662426886276) (lf 126456722931776) (lf 106662426886276) (lf 106662426886276)) (lf 56627600613383) (lf 6510223439) (lf 3195139)) (node (lf 17043571204103) (lf 7449600047) (lf 53332555767885) (lf 3522871)) (node (lf 30238247673863) (lf 9076653868811560468630) (lf 1044961022799544484) (lf 3219847)) (node (lf 990878240020267148) (lf 954875284410613892) (lf 1076488969238724782) (lf 13087522846))) (node (node (node (lf 13221666949) (lf 125358553464916) (lf 13221666949) (lf 13221666949)) (lf 1035927981531652230) (lf 696339) (lf 3211535)) (node (lf 1812111379) (lf 35737416572945) (lf 139103322218709) (lf 3195211)) (node (lf 118207768879239) (lf 35738221912093) (lf 1908841) (lf 105562780467216)) (node (lf 18144022470673) (lf 4765294601) (lf 2056371) (lf 14362001443))) (node (node (node (lf 13355901063) (lf 15772418144) (lf 13355901063) (lf 13355901063)) (lf 483373) (lf 1108007568621101254) (lf 3522847)) (node (lf 46730922074117) (lf 7084346957107568115856) (lf 6376054815) (lf 3539287)) (node (lf 1261021641035644936) (lf 106115691372719) (lf 16712016101) (lf 105563317338136)) (node (lf 53330676293657) (lf 1925327) (lf 16980599003) (lf 11275165736))) (node (node (node (lf 92918464454791) (lf 138555109113976) (lf 92918464454791) (lf 92918464454791)) (lf 7315234853) (lf 1117012018962530456) (lf 3309867)) (node (lf 99516071190661) (lf 99517749035156) (lf 123709958095064) (lf 3178861)) (node (lf 102815008792731) (lf 12953567408) (lf 15906676941) (lf 105563585773596)) (node (lf 125905692598437) (lf 15906480269) (lf 909375) (lf 105565330604086)))) (node (node (node (node (lf 4630585349) (lf 138551351017536) (lf 4630585349) (lf 4630585349)) (lf 88859811084653856798556166) (lf 6510223377) (lf 3293443)) (node (lf 96217938927759) (lf 12819243183) (lf 68725718556749) (lf 3440961)) (node (lf 47832446984211) (lf 12819325083) (lf 1612349146718330950) (lf 3408255)) (node (lf 120956816359564) (lf 6912860231) (lf 15906709681) (lf 125354929586206))) (node (node (node (lf 2617368583) (lf 136353669906516) (lf 2617368583) (lf 2617368583)) (lf 10920940888539839889416) (lf 1531274456545656852) (lf 3375385)) (node (lf 12013723795) (lf 106114751783057) (lf 139103322218653) (lf 3211601)) (node (lf 118209782145171) (lf 95509714830349899919622172) (lf 66527500754985) (lf 123154966773776)) (node (lf 35736342749209) (lf 1477237857080344584) (lf 16712130775) (lf 1925155))) (node (node (node (lf 22541666164743) (lf 15301697636) (lf 22541666164743) (lf 22541666164743)) (lf 1532077) (lf 1108007568553853078) (lf 3211559)) (node (lf 46732801187861) (lf 12550856883) (lf 123710025162911) (lf 3514795)) (node (lf 84122707067016) (lf 105015642808479) (lf 1117020816129425576) (lf 123155503644696)) (node (lf 319523) (lf 1679437) (lf 2072701) (lf 100067638165556))) (node (node (lf 92919001325701) (lf 11611185293) (lf 6241869851) (lf 3244337)) (node (lf 117108525670533) (lf 34638307581975) (lf 15504023779) (lf 3211631)) (node (lf 120409073901723) (lf 1859779) (lf 139104127590573) (lf 123155772080156)) (node (lf 99517413499013) (lf 7449731143) (lf 1024097) (lf 123157516910646))))) (node (node (node (node (node (lf 1161947396767268868) (lf 136351656640566) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 1026915284316102788) (lf 14966972615) (lf 8389599329)) (node (lf 9887797121271134814221) (lf 3288719399) (lf 14967070875) (lf 3506485)) (node (lf 7822230220957683957892) (lf 1396149973036613654) (lf 1603338648727093284) (lf 3375481)) (node (lf 51129237069837) (lf 5704818693) (lf 7449927727) (lf 136349911810076))) (node (node (node (lf 9463472261) (lf 15436636262) (lf 9463472261) (lf 9463472261)) (lf 127005875314855) (lf 15101206733) (lf 3482023)) (node (lf 82209907356971112272592904) (lf 16040452239) (lf 123709890978005) (lf 3375433)) (node (lf 87421443301523) (lf 35738222026805) (lf 131407143297191) (lf 83572547584016)) (node (lf 86441664369572064459407374) (lf 127008023109831) (lf 130857723101360) (lf 138549069316126))) (node (node (node (lf 10134560903) (lf 14362173526) (lf 10134560903) (lf 10134560903)) (lf 128104984289417) (lf 120960776315076) (lf 3244315)) (node (lf 29139004465171) (lf 106114751766673) (lf 9298154428528259072156) (lf 3473749)) (node (lf 6715326495144419672198) (lf 4362592287) (lf 8121032745) (lf 138548129792016)) (node (lf 35736342732825) (lf 1486246157188972620) (lf 2039929) (lf 105564391079976))) (node (node (node (lf 1677795333) (lf 15772467302) (lf 1677795333) (lf 1677795333)) (lf 128655344124076) (lf 123709622509721) (lf 3424553)) (node (lf 117108257235091) (lf 169328817643540) (lf 1843297) (lf 3506533)) (node (lf 118757524668552) (lf 4362575921) (lf 1925347) (lf 136349643374616)) (node (lf 29139809902597) (lf 14027432133) (lf 139105067180253) (lf 123157382692916)))) (node (node (node (node (lf 1204359) (lf 117660629778496) (lf 1204359) (lf 1204359)) (lf 56628003282983) (lf 14966972559) (lf 1729450434685042752)) (node (lf 112710479126669) (lf 3154436111) (lf 53332555816989) (lf 3424567)) (node (lf 17044108140551) (lf 1107989974220161174) (lf 128108474179749) (lf 3506553)) (node (lf 85837127663781805736230924) (lf 125908377247941) (lf 16040911023) (lf 98966650126366))) (node (node (node (lf 11074117765) (lf 16913031292) (lf 11074117765) (lf 11074117765)) (lf 127005875298439) (lf 1008921229322190992) (lf 3383707)) (node (lf 936845489248256136) (lf 26941189333009) (lf 121510733455517) (lf 3490121)) (node (lf 100615985504407) (lf 35738221977645) (lf 9076843046387410583718) (lf 92368640737296)) (node (lf 999903581552459926) (lf 1035941177349128326) (lf 2023651) (lf 12885426211))) (node (node (node (lf 11208351879) (lf 125359358771296) (lf 11208351879) (lf 11208351879)) (lf 1044928033423917192) (lf 990910679573102740) (lf 3440925)) (node (lf 29139004497941) (lf 12953460905) (lf 53332690001951) (lf 3408215)) (node (lf 10330320810210796666888) (lf 4228243487) (lf 16712016103) (lf 92369177608216)) (node (lf 53330676293661) (lf 1925325) (lf 16712122584) (lf 123156577386536))) (node (node (node (lf 2751602697) (lf 16644923512) (lf 2751602697) (lf 2751602697)) (lf 3288702989) (lf 136903762026649) (lf 3195179)) (node (lf 86321931657349) (lf 99517816152213) (lf 123710025212113) (lf 3457383)) (node (lf 50029725442067) (lf 12953567408) (lf 68726792429613) (lf 92369446043676)) (node (lf 88255274378863047984037892) (lf 15906480325) (lf 139105000063196) (lf 15772057652)))) (node (node (node (node (lf 872488965) (lf 12885778496) (lf 872488965) (lf 872488965)) (lf 56628540203047) (lf 5436465169) (lf 3227907)) (node (lf 25840603766799) (lf 7449468943) (lf 68725987057749) (lf 3391803)) (node (lf 47832447000599) (lf 1531963) (lf 1062975421309026468) (lf 3416479)) (node (lf 120956816408724) (lf 1026932878448541828) (lf 16040960209) (lf 116558836432926))) (node (node (node (lf 13221798021) (lf 126458065109076) (lf 13221798021) (lf 13221798021)) (lf 1384489) (lf 745559) (lf 3522833)) (node (lf 1812127763) (lf 11215908654132681342992) (lf 123709890928797) (lf 3244363)) (node (lf 118209782161559) (lf 33538661785629) (lf 7047274597) (lf 13087408144)) (node (lf 35736342749213) (lf 5436383241) (lf 1859763) (lf 15033172003))) (node (node (node (lf 13356032135) (lf 136354475212896) (lf 13356032135) (lf 13356032135)) (lf 483375) (lf 999917878962077846) (lf 3326241)) (node (lf 46732801155093) (lf 12282405043) (lf 123710025195735) (lf 3293533)) (node (lf 1261025489527685128) (lf 106115691372703) (lf 15638241449) (lf 13087473688)) (node (lf 53330676293649) (lf 1794243) (lf 16980598971) (lf 15771959336))) (node (node (lf 92919001325703) (lf 7315365933) (lf 1117015867454570648) (lf 3457327)) (node (lf 117108257235077) (lf 99517749035156) (lf 123709958095056) (lf 3244397)) (node (lf 120407194837147) (lf 1581232) (lf 15906676909) (lf 13087506460)) (node (lf 99517145063557) (lf 1695823) (lf 778303) (lf 13087719478)))) (node (node (node (node (lf 2483200005) (lf 14228676692) (lf 2483200005) (lf 2483200005)) (lf 88859811120685952352403462) (lf 12396644407632502292496) (lf 3326211)) (node (lf 113810124972175) (lf 12819226791) (lf 51132995575837) (lf 3547567)) (node (lf 47830836371463) (lf 16845889723) (lf 1612349146718330918) (lf 3441023)) (node (lf 1302559) (lf 6912925767) (lf 15906513073) (lf 126454441230366))) (node (node (node (lf 4764852231) (lf 138552693194836) (lf 4764852231) (lf 4764852231)) (lf 10920940892388331929608) (lf 121510599237829) (lf 3408153)) (node (lf 1220629) (lf 12953460911) (lf 139103053717709) (lf 3293521)) (node (lf 100615985488007) (lf 1564735) (lf 7047274537) (lf 125353990062096)) (node (lf 53328528793625) (lf 1477237857751449608) (lf 16712130743) (lf 16643981347))) (node (node (node (lf 1677795335) (lf 15772450916) (lf 1677795335) (lf 1677795335)) (lf 1925293) (lf 123709622509781) (lf 3227943)) (node (lf 46732801122309) (lf 12282388627) (lf 123710025097375) (lf 3539297)) (node (lf 972861642219094152) (lf 864796144299262110) (lf 893035) (lf 125354526933016)) (node (lf 1351717) (lf 6241787981) (lf 8389501021) (lf 105565196386356))) (node (node (lf 684626317392527492) (lf 15906218149) (lf 6376087579) (lf 3375413)) (node (lf 117110136348821) (lf 170428463505446) (lf 1053968771944571074) (lf 3244399)) (node (lf 981886983818403986) (lf 1613893) (lf 130307497500845) (lf 125354795368476)) (node (lf 125906229502117) (lf 5302181903) (lf 1024065) (lf 125356540198966))))) (node (node (node (node (node (lf 1106053) (lf 138550679928886) (lf 1106053) (lf 1106053)) (lf 1026919682631049348) (lf 16040714439) (lf 8389599297)) (node (lf 86321394720901) (lf 4228259887) (lf 1126021967399051418) (lf 3522869)) (node (lf 1237015) (lf 135802505322647) (lf 13134568226422339960868) (lf 3408249)) (node (lf 33537319477269) (lf 6778560517) (lf 7449731119) (lf 138548935098396))) (node (node (node (lf 10000343173) (lf 1597547) (lf 10000343173) (lf 10000343173)) (lf 127004935774343) (lf 123709085556881) (lf 3514795)) (node (lf 792713258540826760) (lf 8781505959783715618958) (lf 139103322218715) (lf 3408201)) (node (lf 100615582834835) (lf 35738222026781) (lf 9076870068535266394310) (lf 85771570872336)) (node (lf 87421577519247) (lf 118211393151111) (lf 130857454665904) (lf 11274616867))) (node (node (node (lf 11208302727) (lf 15772336214) (lf 11208302727) (lf 11208302727)) (lf 792726454291169416) (lf 120960776315028) (lf 3277083)) (node (lf 46731190509587) (lf 12953460909) (lf 1826911) (lf 3490133)) (node (lf 1253401) (lf 4228341815) (lf 15638257893) (lf 85772107743256)) (node (lf 53328528777241) (lf 1695949) (lf 25233924200) (lf 13087604776))) (node (node (node (lf 2751537157) (lf 136354877866086) (lf 2751537157) (lf 2751537157)) (lf 1417261) (lf 136903762043033) (lf 3457321)) (node (lf 99516339626131) (lf 169328347742228) (lf 6510223393) (lf 3539301)) (node (lf 17044376608787) (lf 4362477601) (lf 2056427) (lf 138548666662936)) (node (lf 55528894308389) (lf 14832771277) (lf 139105000063196) (lf 125356405981236)))) (node (node (node (node (lf 1597575) (lf 123158187999296) (lf 1597575) (lf 1597575)) (lf 30239321546759) (lf 8781650092566125265038) (lf 3162371)) (node (lf 918828891648401540) (lf 7449468967) (lf 68725718605909) (lf 3473719)) (node (lf 30238650343447) (lf 1107986125593821334) (lf 1062977070778040516) (lf 3539321)) (node (lf 121506572230797) (lf 125907840311429) (lf 16040714415) (lf 100066161770526))) (node (node (node (lf 13221601413) (lf 117661971955796) (lf 13221601413) (lf 13221601413)) (lf 819750800968704134) (lf 712789) (lf 3178765)) (node (lf 936845489248239752) (lf 35737416605737) (lf 139103053766813) (lf 3539273)) (node (lf 118208171548823) (lf 35738221977629) (lf 9076870068535266164902) (lf 98965710602256)) (node (lf 999903581552427150) (lf 1035945575395639430) (lf 2023603) (lf 1597475))) (node (node (node (lf 13355835527) (lf 126458870415456) (lf 13355835527) (lf 13355835527)) (lf 1044931881915957384) (lf 1761367) (lf 3490077)) (node (lf 46731190542357) (lf 11879653521) (lf 6510338127) (lf 3473751)) (node (lf 10330320810210796666888) (lf 106115691405495) (lf 15638257833) (lf 98966247473176)) (node (lf 35736342700049) (lf 1695939) (lf 136905708339416) (lf 125355600674856))) (node (node (node (lf 2751668233) (lf 16912449643) (lf 2751668233) (lf 2751668233)) (lf 7315267629) (lf 136904298930329) (lf 3244331)) (node (lf 99516339658901) (lf 12148162724) (lf 123709890961617) (lf 3506535)) (node (lf 10404369013426366930962) (lf 1581246) (lf 13429788191944845393964) (lf 98966515908636)) (node (lf 88255274414894044026257412) (lf 13758931085) (lf 16980476124) (lf 136351522422836)))) (node (node (node (node (lf 1409359877) (lf 15772155968) (lf 1409359877) (lf 1409359877)) (lf 56628540137479) (lf 53331750412305) (lf 3252619)) (node (lf 9961593105863934074886) (lf 91277957943850287122137102) (lf 53332555767837) (lf 3277117)) (node (lf 30238650327059) (lf 4228358203) (lf 1062977070777794724) (lf 3359103)) (node (lf 120956816408716) (lf 1630279) (lf 16040960177) (lf 117658348077086))) (node (node (node (lf 1105927) (lf 14227955796) (lf 1105927) (lf 1105927)) (lf 22542605918217) (lf 712723) (lf 3277077)) (node (lf 10134659219) (lf 106114751783081) (lf 139103322218701) (lf 3293515)) (node (lf 100615985488019) (lf 68723570810925) (lf 57731273498665) (lf 116557896908816)) (node (lf 53328528793629) (lf 1477237857751449668) (lf 137455464104114) (lf 15301640227))) (node (node (node (lf 1122313) (lf 138553498501216) (lf 1122313) (lf 1122313)) (lf 10994736881380318609442) (lf 1108007568621101206) (lf 3178789)) (node (lf 29139004465157) (lf 12550840499) (lf 123710025195679) (lf 3318163)) (node (lf 1261025489527668744) (lf 106115691307167) (lf 136904835899561) (lf 116558433779736)) (node (lf 87046201075363972919820304) (lf 1925339) (lf 16846119099) (lf 136350717116456))) (node (node (lf 84122371432581) (lf 11879686309) (lf 1117015867454554264) (lf 3178801)) (node (lf 117110136316053) (lf 12148048020) (lf 123709958062288) (lf 3309933)) (node (lf 120409073885339) (lf 1614019) (lf 16980484301) (lf 116558702215196)) (node (lf 125906229469349) (lf 5436465223) (lf 210014103650366) (lf 116560447045686)))) (node (node (node (node (lf 4630683653) (lf 14362894422) (lf 4630683653) (lf 4630683653)) (lf 96218610196615) (lf 15101206735) (lf 3350935)) (node (lf 113811198713999) (lf 11745419407) (lf 68725718556701) (lf 3211591)) (node (lf 47832447049751) (lf 12550824091) (lf 1612345848116068390) (lf 3539327)) (node (lf 86441664369572614550798358) (lf 5839052807) (lf 130857723298000) (lf 10604077086))) (node (node (node (lf 2617434119) (lf 123159664394326) (lf 2617434119) (lf 2617434119)) (lf 10920940892388331913224) (lf 121510599237781) (lf 3473689)) (node (lf 15944596496403) (lf 11879702673) (lf 139103053717661) (lf 3375445)) (node (lf 118208171532423) (lf 35738356211743) (lf 8121032805) (lf 126453501706256)) (node (lf 35736342749201) (lf 1477237857751433224) (lf 16577781975) (lf 16912449571))) (node (node (node (lf 2751537159) (lf 136354743648356) (lf 2751537159) (lf 2751537159)) (lf 1532079) (lf 136903762043093) (lf 3309863)) (node (lf 83418980840616371454885892) (lf 1482805) (lf 122610245099679) (lf 3375461)) (node (lf 118757524684948) (lf 860289795624386718) (lf 909419) (lf 126454038577176)) (node (lf 29140078370853) (lf 7315529805) (lf 8389500989) (lf 13087703092))) (node (node (lf 756683911430455428) (lf 15906218125) (lf 14967087323) (lf 3391797)) (node (lf 117110136283269) (lf 170428463505430) (lf 1876069) (lf 3285391)) (node (lf 981886983952621714) (lf 5704884293) (lf 9298226494919463764140) (lf 126454307012636)) (node (lf 125905692565637) (lf 14027448519) (lf 991329) (lf 126456051843126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc2618485af0621 0xbda188c7090db1 0xc320fdc0f903f6 0x1c54370487585aa) (w 0x18b4365845090ef 0x55443dc63b10f3 0x23a266c4cd10fb 0x354172487f87de)) (q (w 0x1b2e38c86ca9103 0x14f41dd84510d4a 0x1bb428f4883873a 0x114436786258c4a) (w 0x22161ce853d0422 0x18ec443c7190d11 0x544445c2ff1113 0xbf2447c0d5111b))) (q (q (w 0x95c448c3490416 0x185c32b866f03da 0x1430786150c22 0x15c401983949127) (w 0x174c2f38445088e 0x225e08f82fe912b 0xb9238bc7190e2d 0x226e1978899819a)) (q (w 0x227641e85711065 0x99244fc5ab0bcd 0x192a1a8c35106ae 0x3dc223464b8e2a) (w 0x1a04384864c9143 0x1a0638486809147 0x229637687010d9d 0xbf4453c8870cf9)))) (q (q (q (w 0x22ae38a86c09153 0xba2456c5710a1d 0xc32457c18d1146 0x1c2436148b18b86) (w 0x22d626d84569167 0x11ee23e847b09d1 0xbf245bc5af05e1 0xdd2146c291051a)) (q (w 0x1a2417e4291859a 0x1fbc07b883a9173 0x22f62b885ee9177 0x193a45fc5b30bd1) (w 0x3dc3f846278c4e 0x1b5c35b464f907a 0x1ade12b83c50ce6 0xc3a460c5bb0b99))) (q (q (w 0x16f42e648c38446 0x231e2fd8872918b 0x3ac464c2d905e1 0x2336166836c9197) (w 0x193431186c30875 0xb9a311c4970312 0x16ec2e746c39152 0x19fc38a87069153)) (q (w 0x23462ea8264919f 0x992469c4bf088d 0x1c5433f48d584ee 0x20ae415801291af) (w 0x130446cc5770bdd 0x1b8c38086c491b7 0x8942e0852e91bb 0x1b1e36d86c691bf))))) (q (q (q (q (w 0x17ba470c4950ecd 0x136c22a48e38ad2 0x239e38c86e891cb 0x15c42cf48e98dbe) (w 0x23b625b84f091d7 0x203a339c67304ad 0x12ec2f548ef8c02 0x1e4e3c9801291e3)) (q (w 0x23ce09781330252 0xbc247ac5c3061d 0xd0417e48f785aa 0x23ee14c836a91f3) (w 0x1c5433148fd853a 0x1a6a480c67f11ff 0x16da34dc6650e12 0x7043a449038bae))) (q (q (w 0x1b6438486a8920b 0x1a36384868c8d53 0x185236cc06d0e49 0x1433787098e06) (w 0x1438486b4920f 0x16e42e54709878a 0xbca291c5231213 0x1c54353490b85aa)) (q (w 0x12bc243490d8d82 0x234054490f82ea 0x244e0f385049223 0x140230ec61f0c39) (w 0x1b4230fc6210dc2 0x1b4634886218db6 0x8e2370c0e71191 0x3e447b48c983ce)))) (q (q (q (w 0x79c2a18504922b 0x24661a7836e922f 0x172248dc3831021 0x1b44228491d88be) (w 0x11443688300923f 0x44426646d1822a 0x1ab636d86ac899b 0x55c321c62b0c85)) (q (w 0x248e067876e9243 0x185630b86150009 0x55a30bc62d1171 0x23fc36048b98c7a) (w 0xe0c2a1843b0476 0x169c1f4857e8d83 0x150c1dd48ff8b42 0x249e20885a6924b))) (q (q (w 0x552494c1730359 0x13443cb492b80d2 0x1bc492492d8996 0x24be1c187e6924b) (w 0xbba498c3830ff9 0xc44332493385aa 0x199631586688623 0xb9a334c62b0d25)) (q (w 0x18ac343469381aa 0xb2e16580ae8c57 0x24ca343c90704ad 0x19bc12b490783fa) (w 0x1ad635a83c48cdf 0x55a49ac175090d 0x1c5431e493780ae 0x21dc353467f8cfe)))))) (q (q (q (q (q (w 0x24ee43b86629273 0x223a49ec03105e1 0x1f72447c10f0696 0x1c04355493f8c06) (w 0x248a4a0c63f0d57 0x1ac396492381aa 0x15ec288494380de 0x251e0878302928b)) (q (w 0x1dca4a4c6030f89 0x5524a5c1d3038e 0x22ac31e494d9112 0x18443078004929f) (w 0x18461a589468c1f 0x18fc333c7010ccd 0x254e0ec869292a3 0x13324aac11302a9))) (q (q (w 0xb6c19144cd837a 0x2566088878e92af 0x202a4adc67f05cd 0xe44289495d8c06) (w 0x25862fd883c92bf 0x8ea4b1c0d102ad 0xc024b2c1e70a86 0x552316c62d0d12)) (q (w 0xb2405549419282 0x1c6638c866092cf 0x119c2e446898d12 0x25ae0ba819492d3) (w 0xc124b6c0bd02bd 0xc7c2db496f8cd2 0xa7c051431f8642 0x25c645382e48643)))) (q (q (q (w 0x25ce2d383e90b41 0xd04087894d128d 0x25d64a88156929b 0x8124bbc06f0479) (w 0xdd407c897984ee 0xdd24bdc2f105de 0x25fe102897d84ee 0x16da4bdc97b0205)) (q (w 0x11424c0c5670aca 0x1dc24c1c39d09a6 0x12cc2224985819e 0xbba4c4c469130f) (w 0x16ac2d785e90a16 0x172a285c5d10b9a 0x118c460498b8aa6 0x16cc13b82ee931b))) (q (q (w 0xdca4c7c2790bd2 0x24f4499499185a2 0xb1c1ba493d85aa 0x5a40b586b69327) (w 0x265e23485cc932b 0x16e44ccc54d0b95 0x96412d835c9337 0x267e151835e933b)) (q (w 0x114a4d0c98d1019 0x25f449949a389b2 0x1174224497d84ca 0x269e26a8452934b) (w 0x20aa4d4c3830a09 0x81417749ab8276 0xc3a4d6c25b05ae 0x20aa4d7c05300aa))))) (q (q (q (q (w 0xbc449980b70062 0x24e41dd49b185aa 0x26d602381629367 0x8124dbc46f0b99) (w 0x1a3c18249b98aa6 0x26ee23785d0860b 0x26f606d833905d1 0xb1c15e891904c9)) (q (w 0x264c1a8491986ea 0xd2c08f8304937f 0x270636d86e4860b 0x1ff24e1c5690bd1) (w 0x26fc1b749c58aa6 0x1bb638086ec937f 0x13da4e3c41f09ed 0x136427b49c989b6))) (q (q (w 0x12a427949cb883e 0x1c6437449cd89aa 0x24c04a86868dd3 0x67c0d1816902ce) (w 0x104427c40938366 0x1c6634189bc812b 0x26f61048107061d 0x11bc4e7c5b90b99)) (q (w 0x1b8e38086e293a3 0x274e0b1802702bd 0xdbc1ba82c506a1 0x275e04d82a693ab) (w 0x27662f585b305e1 0x8a418549db817a 0x277e2fc876693bb 0x115a4f0c34f04c9)))) (q (q (q (w 0xa417b49e388ba 0x2dc43a49e5804e 0x15c42f449e78b82 0xd3c1a9897c93d3) (w 0x27ae2fc883c92fb 0xbda4f6c5f9100d 0xa6c46a49ef817a 0xbdc16b837511ab)) (q (w 0x12429649f185e2 0x27d618e89e893e7 0xbba4fbc0f70891 0x16d417949f98b6a) (w 0x27f61f484f893f7 0x265230ec61d0009 0x6cc0c5818d0102 0x151c2df852c8103))) (q (q (w 0x1b41df49ff89f6 0x280e19e836e9403 0x23ee1a988fb0615 0x21c2502c2a906e9) (w 0x26c0d74a078bf2 0x282e2fe88189413 0xc2a506c20105e5 0xa741874a0f8542)) (q (w 0x169a508c2d510ea 0x28441324a13883e 0x285e2d585d5142b 0x277250cc5f91035) (w 0x170443a49dd8b82 0x28761ce851e9437 0x190250fc2a906e5 0x13405349c19382))))))) (q (q (q (q (q (q (w 0xd441b94a21808e 0x3400381029447 0x289e028830a944b 0x111a514c46f1189) (w 0x17e43f84a2b8966 0x28be4368918945b 0x13ec2934a319032 0x28d601584489467)) (q (w 0x194a51bc0f502ca 0x4b40af46538d3a 0x11ac25988a09473 0x1e9408f88069143) (w 0x28f62d885149477 0x27c42d985610bd1 0x1ffa4f8c36f05e2 0x218251fc79d023e))) (q (q (w 0x9ec1024a418706 0xbc43f4a43805a 0xc86026832090ff 0x164a2ecc5670bb1) (w 0xde41d645938ac6 0x13f61bd84fc875b 0xe4a1d5c3790755 0xddc1ca439386ee)) (q (w 0xebe1bc83ae872b 0x21d22bfc5610afd 0x16ec48e4a458b7a 0x291e2de85ca923b) (w 0x15ba524c46113ed 0x76c10c456f8aba 0x8760ed821c8433 0x162210dc1db0435)))) (q (q (q (w 0x7640f645898abe 0x7be0ec81ee83db 0x260a525c5351439 0xf5444a49838222) (w 0x224e0ec8892912b 0x1230dc61b0009 0x186400246138c26 0x8e3148022800b)) (q (w 0x95a30cc66b04ad 0x19c412b46298cda 0xa5e33a829684af 0xf1218cc6950631) (w 0x1acc1e2466b8d62 0xf1635c83c48cdb 0xa5a18cc7150631 0x1b6c32042978e02))) (q (q (w 0x194636d86508c83 0x8a31ac69d0c69 0x1c4430c40238d3a 0x19ae388866a8c33) (w 0x18a2309c7130c25 0x1c4c33646298e26 0x196638186588cdb 0x1a8232ec7030cb9)) (q (w 0x1bfc00246718e06 0x95e37f8256800b 0x1b5233ac6d70d79 0x1b5c30d46958dae) (w 0x18c634c86308c37 0x4a32ac6990ca9 0xf3c00946999052 0xdde1bb8012879f))))) (q (q (q (q (w 0x4a34ec7af0025 0xde400946a1904e 0xdee1bd801286f3 0x4a1e4c3c90025) (w 0x1f1c00943d587aa 0x1ace41180128d63 0x4a35cc81d0025 0x20b400946bd9012)) (q (w 0x1b5e40f80128dab 0x4a36dc7f50025 0x1d5400946ff904a 0x1c0e41080128e03) (w 0x4a388c7df0025 0x1dd400947138e6a 0x4600883d88027 0xf62005c00b07b1))) (q (q (w 0xf2c44a400f801e 0x1c560f382e687b3 0xb8a39ac1e70a0d 0x1dd646b875583ce) (w 0x2c00780111055 0xcfc44b47af90da 0x1f7e2e0852c8f8f 0xbda3fac66905fd)) (q (w 0xd2c44b480983ee 0x207e46782e4903b 0x20860fb82d905e5 0x1852411c39d0fd1) (w 0x20962288437073e 0x13c2413c53f1065 0x14fc3f34829883e 0x225629f8860905b)))) (q (q (q (w 0x2782467c971112d 0xdd41b782bb058a 0x278601882ee92e3 0x9944d6c9ad05ae) (w 0xdd41b7898f0536 0x290c0cd4a4d93e2 0x10cc2188708949f 0x2946067843a8e13)) (q (w 0x55c4a7c94f0875 0x295624b80cf14a7 0x2f417b81dd0a09 0x295e45588770876) (w 0x234252cc8d705c9 0x9e62f785eb04f2 0x16ec468c45f0b99 0xc413e820494b7))) (q (q (w 0x17ac2d982ef05e2 0x26b41784a5d8bde 0xaec13249ad85ae 0x42c30a42bb858a) (w 0x297e108851c858b 0x29860ed81d90471 0x243e2e984df121d 0x48e09180050c71)) (q (w 0xc3231cc10b05fd 0x199c3854a6386aa 0x299e087888c94cb 0x18da534c5d50bd5) (w 0x84428f4637800a 0x138426f87ae94d7 0x29be05f861a94db 0x2c00780110d79)))))) (q (q (q (q (q (w 0x1bc1c183be94e3 0x29d6107830094e7 0x29e04c808b014d 0x1eda53bc35506d5) (w 0xb1253cc1d90a06 0x1bc0aa42c58226 0x29f608782fe94f7 0xe5253fc33d06e1)) (q (w 0x112c1f78a81805e 0x1152541c0fd0336 0x4fc4154a8589c2 0x50c4d54a878272) (w 0x19ac379856e9357 0x77411d466b8aba 0xad430c86769513 0x2a2e137856e8cef))) (q (q (w 0xad24ebc35b13ad 0x4ec36a4a8d8506 0xa1c17e4a8f8286 0x76c0ec823a9523) (w 0x15ac1c4861e9527 0x37e31b80de952b 0x147231bc0410a3d 0x1c22142c289050a)) (q (w 0x18da54bc43b0712 0x190c3874637807e 0x2a6e2e381551533 0x8ea545c3df1515) (w 0x42c3094a9d80de 0x16cc2f54a9f8226 0x2a7c1804aa185ea 0x140215ac2b50cf2)))) (q (q (q (w 0x1bc1de467987c6 0x2a8e2ae8502953f 0x55a552c03506ed 0x106c1df4aa780de) (w 0x2aae2bc82049553 0x1df24aac05b12a9 0x3c3594aad819e 0x8fa557c00b0022)) (q (w 0x21d2558c1e900c6 0x3fc36a4ab38b86 0x55c4a8823e956b 0x2ae60a08312956f) (w 0x1402538c81714e1 0x1bb43854abb8aba 0x26b4132470b8b8e 0x6ac0c780aa957b))) (q (q (w 0x26400784e10846 0x108c055418f827e 0xe942074abf813a 0x138404e84230b16) (w 0xaac15786729583 0x163411485289587 0x2c00786d6958b 0xdb2563c8470022)) (q (w 0x84c28f4ac986a6 0x130425787ae9597 0x25e31980968983 0x18ce2ff86031031) (w 0x8ea566c6e90479 0x24ee10885051276 0xdc2567c0fd11ed 0x84411d4ad1857a))))) (q (q (q (q (w 0x2b56445815495a7 0x8d42fd8a4d10e5 0x2b5e31985ff10da 0x14dc52f83fb0a3d) (w 0x22243084ad98422 0xa841324adb82aa 0x16c42ea852d0a4e 0xa862f785eb0af2)) (q (w 0x2b6a56ec58b0f5d 0xfac1ca4adb821e 0x3ac56fc4470892 0x17542f44ae18012) (w 0x18e6444863895c7 0x245648a82051265 0x2b96499893d0409 0x7740ab89510475))) (q (q (w 0x15e42f44ae7817a 0x14c0a24ae984ca 0x117c570845708a6 0xdf41dd4aeb8b76) (w 0x18fc07f86ab0892 0x4fc1cb815506f2 0x2b8422b8453020e 0x242a570c5bb08be)) (q (w 0x18fc07c86671512 0x4ec10481550d7a 0x21d418581070286 0x2452544c2d50b76) (w 0x245652a8773133a 0x23dc499820915cd 0x2a2448a8141061e 0x202c48d8a550ee6)))) (q (q (q (w 0x1fcc2a18a5b05aa 0x16ec11a86031022 0x2b9248acad700de 0xe524ceca45133a) (w 0x180c3f94a898016 0x11241f58a8895cf 0x19a43784aed888e 0x554444830295df)) (q (w 0x133c26486b495e3 0x185431c81548993 0x2b845754639858a 0x180c408880b0a86) (w 0xbe40378ad7028e 0xb140aa4ae1922a 0x78c378866f0c86 0x2a2c5394aeb83d2))) (q (q (w 0x1a3c43b86ab0a02 0x18e437a82fd0d16 0xe0c2a1893b03d2 0x198231ccaf10226) (w 0x2a2e11e86f58c2e 0xda231cc5430c72 0xe9422d43698d36 0x29cc35484e88d37)) (q (w 0x1ccc150841b0912 0x16ec2a68ac1074a 0x297a354c543102e 0x1aa4409893b15d6) (w 0xd1c1a485f50be6 0x29c42a188150f5a 0x17ec40d890f11b6 0x1a6a354ca550ee6)))))))) (q (q (q (q (q (q (q (w 0x18e44094aeb8b76 0x1aa4578810715d6 0x206c48788db14e2 0x1eb456d85fb0f22) (w 0x18e652a87731022 0x1a7c31481e30a09 0x29cc1dd84130746 0x18f431f88770d56)) (q (w 0x150c1a382fb02aa 0xbee107820b0422 0x2bac3c8890f14e1 0x236c56a8107021e) (w 0x204c17d85fb1036 0x29543b986390422 0x20443d688151236 0x1bc56b8ae10c06))) (q (q (w 0x117c22342fb922a 0x180c52d880a8c73 0x1384538469f95ae 0xd2c56a46a989be) (w 0x1aa43c8810f15c3 0x1dcc2fd881b11b6 0x1a7c301891b14aa 0xbee037891505f6)) (q (w 0x14dc1088acd0a3d 0x8f44a881548d3f 0x1fdc41c89188d53 0x14124a8ca5b122b) (w 0x2f40ab863d10ee 0x2b3649988f703ba 0x2bae16382bd04c9 0x2b344018a4d100d)))) (q (q (q (w 0x14cc11a83830bf6 0x1ff2566c06f0b96 0x2544566885d1232 0x27bc52949518b76) (w 0xdd24f7c49503ba 0x2bce41c8acd95d6 0x17a449d89ef10e1 0x2b342b3856110ca)) (q (w 0x2b324f7c06f0706 0x26b457989ef10ba 0x14cc52d8951046a 0x16ec17d85cb0a9a) (w 0x2bac1b642fb95ae 0x27be1cb845a92a3 0x1b02566c495100d 0x82405e893303ba))) (q (q (w 0xb540a0830f11ee 0x297c14482b48d83 0x19a433288e7047a 0xad610886af0d4a) (w 0x249420c83a10e11 0x7a40f182b514e6 0xfd456088131276 0x206c48788db14e2)) (q (w 0x20543d6894b0bf6 0x74c39981bd0f22 0x1bc1c1854303a2 0x125452e881a856b) (w 0x16ec11a86c10912 0xad43f944199022 0x1e44405806f0832 0x296c0de81d31022))))) (q (q (q (q (w 0x10661688374856b 0xb443a046c18e52 0x6f43608375137e 0x2b5c17d82b503a2) (w 0xbee2b284fc856b 0xbc227ec5fb1035 0x41c18146c193c2 0xafc04d80aa93c3)) (q (w 0x2bd607e82f095e7 0x2bde15a86031019 0x1e5a221c44305e9 0x26b44a84af9821e) (w 0x173421f847092a3 0xbba57dc5bd11ee 0x16bc2f486c11556 0x1a2411d4aab8b56))) (q (q (w 0xbdc0ee82fd15fb 0x210c037843f0422 0x1734299854d08e2 0x2bec3fc8aab0b96) (w 0x212c52e8951067a 0x8d427281470bf6 0x2b5c57b82b5108e 0x1a8e35183a2856b)) (q (w 0x14024a8c06b1551 0xbfa2b5c3810ad6 0xe5219fc10f067e 0xe5c1dc4aa987da) (w 0x2b5e10b83008773 0x19cc337861b058a 0xfe41fb851a95ef 0x1cc03c86bc87f3)))) (q (q (q (w 0x2b401280aa80f3 0xe2c069843a95f7 0x2e605c817e95ff 0x16ec580c4670b99) (w 0x2b401280909607 0x41c18440918156 0x15c42f34b058412 0x414006807e960f)) (q (w 0x2c264e9815f02c6 0x57a585c5fd0fb1 0xe0c1dd4b0d826a 0x119409788b4961f) (w 0x3c005807e916b 0x27ca588c42b084a 0x166c2f449f3808e 0x592589c5ab06ea))) (q (q (w 0x17fc3e64b1580ee 0x2c6609a8458962f 0xeb2589cb130ba1 0x2c7622b8b1b880a) (w 0x2c7e038812b02c5 0x592590c5390fa1 0x1442591c15f008a 0x14a2592c57503fa)) (q (w 0x1442291c5270a46 0x1b8c2824b2789f6 0x13ec2874b298d8a 0xa8c5074b2b8a92) (w 0x16f45138a44941f 0xe0c5284a2785aa 0x2cb6028823094a3 0x19aa597c59b06d9)))))) (q (q (q (q (q (w 0x229428d427384e6 0x227c4c54b3188a2 0xaec1ba4b338ae2 0x2cde32c86b4966b) (w 0x1a9a59cc5b30bcd 0xaec1b54b3b94ae 0x2cf622e844686d7 0x285259fc8e70a35)) (q (w 0x17bc2d585d504fa 0x235250ac9330bd6 0x23125a0c933069e 0x12cc2f74b4388d2) (w 0x2d1e23185cc968b 0x10ea5a4c14308b1 0x6a40c94b4b8706 0x6a60ed82fc8327))) (q (q (w 0xdd41b7831b11a9 0x2d3e4438704969b 0x111a5a8c34105fd 0x29525a9c4450066) (w 0xb645524a55838e 0x5425aac2f705e2 0x104427a4b57819a 0x33c24b843a96b3)) (q (w 0x2d760d88a6696b7 0x13d25afc7050b8d 0x2d3417b4b618856 0x2d8e06d82e4969b) (w 0x80a5b2c5bf08b1 0x11842234b6784fa 0x2dae38385c696d3 0x22ac383853f0b8d)))) (q (q (q (w 0x66c012815c96db 0x108427b402581da 0x2dc631586e696df 0x2dce22b840508b1) (w 0x2dd62dd845f08ad 0x11225bbc46d0b99 0x24925bcc44707d6 0x29f25bdc6ef0d5a)) (q (w 0x11a42e84b7d8696 0x2e06258844c96ff 0x2e0e229805308ad 0x172a5c2c3a708a9) (w 0x117c5c14b878b76 0x19443484b898b76 0x25a62dd89689717 0x17225c6c13f08b5))) (q (q (w 0x14425c7c5bb08c6 0x14422c4b918ae2 0x2e562a985d09727 0x16ac1ca83ed0bcd) (w 0x15c42bb8394972f 0x2e6e03581549733 0x23e25cec4dd138d 0xe9c22d4b9f8cd2)) (q (w 0x118407888d2874f 0x2e8619c82e491a7 0x2e0a5d1c5450b8d 0x2e2c17f4ba58b56) (w 0x27f42f74b8b833e 0x2e9e16685a893fb 0x2b8a5d4c5410b8d 0x4cc5c24ae38ae2))))) (q (q (q (q (w 0x2eae05e815c970b 0x11125d6c4bb0329 0x15642e84baf87ca 0x2ece19882e29763) (w 0x172a5dac0f10c71 0x11c42e84bb78ab2 0x144c22082f29773 0x2ba5ddc1f70883)) (q (w 0x2eda057c429011a 0x100c2d04bbd8b76 0x77428b4bbf8b52 0x156e11a855a9783) (w 0x2da25e1c3ad08a5 0x2d9c2874b6981ee 0x131c5ac4b678a26 0x2f162de898a96b3))) (q (q (w 0x2f1e2e180491631 0xc3a5e4c5bd16ed 0x170c22b4bcb8b6a 0x2c00886b8979b) (w 0x1ae25e7c839001e 0x115a5e8c0e301e6 0xd2435b4bd38b7e 0x11a42e44bd5868e)) (q (w 0xe4c1f588bc97af 0x2f662878511006a 0x2e6a5edc0350405 0x2f760e887f3022a) (w 0x2f7e0ea81c10e51 0x1872482c1d31209 0x1c025f0c0c901ba 0x1d8c005800f0022)))) (q (q (q (w 0x5f618d817c97c7 0x221c5f2c11505fd 0x2fa60d88b5697cf 0x11220bec17d0355) (w 0x14525f5c46d01ca 0x16c42f4457d8afa 0x2fbe21787b097db 0x7645d94bf188d2)) (q (w 0x2fce54c85c69767 0x26343da4bf582a2 0x292c452845097ef 0x2fe626588a5873a) (w 0x2fee0ab80bd11ed 0x24f417880b70d39 0xb545228a2717fb 0x300645287b897ff))) (q (q (w 0x155c2a884d30f6e 0x1140a1824f0f66 0x3002601c10703b6 0x172c600c1db0aa2) (w 0x2832602c4d30b7a 0x10bc3d94c0781e6 0x1734234898d0f62 0x302e30187b49813)) (q (w 0x16f41a987ad1812 0xd7460289ac981b 0x1e2408387b706c2 0x1a740a187b3027a) (w 0x24f416a82f1016e 0x25f43d6435d981a 0xd763dd835d12fb 0xbec602c31d0b6d))))))) (q (q (q (q (q (q (w 0x1eec0f8822504ca 0x8c2607c5bd05aa 0xd741878c0f1332 0xb5460682ef0b7a) (w 0x180c4cb87b49333 0xbc449e85bd0206 0x28a46054c1185aa 0x341ba87ad1822)) (q (w 0x303c55e82771332 0xbbc2de835d061e 0x266616a87bb181a 0x180c3da84bb1429) (w 0x9dc1ba87ad1332 0xd741878c0f157a 0x1eec60682ef0b7a 0x2ffc2de898b05aa))) (q (q (w 0x1441218c0286bb 0x30224ccc13d0f12 0x133250acc0b0b7a 0x1ed2266c06f073a) (w 0x118c4624abd8bf6 0xb540288bfc97ff 0x1ed45a1897a97fb 0xbbc05b81fd0bf6)) (q (w 0xd3c132893d05e2 0x8d45fe830b06a6 0x1efc2de82d50f76 0x28543d6814706ba) (w 0x26645a0824e92f7 0x1a74513804500a2 0x24f417882ef016e 0x25ec3d382d50f76)))) (q (q (q (w 0x2a4a4bdca150f5a 0x14cc05e806f12ea 0x1a7413d8a209333 0xd64073826511aa) (w 0x73c3c4876b0e56 0x9ee3dd81bb038a 0x172c12089990f4d 0x24f4177830f04f6)) (q (w 0x16f450882d505e2 0x29144be897b148a 0x2af2120c7bb12f6 0x1efc2de85cd08de) (w 0x906120874b06ba 0x230a13dc1db1439 0x17e43de435d8286 0x25ee0ec89a89187))) (q (q (w 0x24624bec5ff0f79 0x18043de49998f76 0x26643d68241142b 0x2ff62ff87b48483) (w 0x1a72601c5f90f7d 0x55a604c0e301e6 0x10ac0564a999532 0x181c48c87ac9817)) (q (w 0x1a40ab4c0d8f76 0x18044cc87ac981f 0x304e5e381629823 0x99403a89f51359) (w 0x263c14d813302c6 0x27c41ba836f1812 0x2c0c3de49f58f76 0x27d64fa87ad0c02))))) (q (q (q (q (w 0x2c9a5b4c4b316d1 0x1edc3dc81f70ae2 0x3056299853f0a72 0x9ea47cc1db11f1) (w 0x25ec3d84c178a66 0x14cc2a988a10f6e 0x1ee460b86eb10ee 0x1ecc2e685d10b72)) (q (w 0x41c0b149f593ea 0x30665a78300982f 0x30760ed8c1b8b8e 0x199460fc0571525) (w 0x171c60e870f182e 0x1ef412087ab0f4e 0x30240af4c2193ea 0x305e0838c1700ea))) (q (q (w 0x1eaa5afc88716bd 0x27d43de8241183a 0x1eb260bcc21182e 0x30543de4c218522) (w 0x1e9a611cc1713ea 0x305c6118c258a8a 0x1a724fac9f50f7a 0x2c60bc00f0022)) (q (w 0x171c5cf870e9847 0x302404c8c0a973f 0x1b4154815b0e56 0x19945498a6100ae) (w 0x41c08f870f0f12 0x1eac2a28c1d0b8e 0x76c5cf472b8482 0x1cac3d38c151842)))) (q (q (q (w 0x11bc3de82410f56 0x1cae4fa84650f66 0x6a24facc151849 0x171c38786691406) (w 0x18043d682410f56 0xa443d349f593ea 0x17445f887b29407 0x1ef42e585bb173f)) (q (w 0x302e2998c0993ea 0x1ecc60ac1150601 0x8ec3308887131a 0x1eac0ec81db00de) (w 0x1ef4395874b0482 0x2622395cc0b13ea 0x10bc28287b106fa 0x1ecc52586eb10ee))) (q (q (w 0x15444c687b70f72 0x302439587a70aae 0x76c4fa87bd1816 0x2fe43dc472b83b2) (w 0x30024c4c1db0b72 0x2fe64c485cb0996 0x16b42d7844108e1 0x155c0fb85cb0ba2)) (q (w 0x113c08a8bf90f6e 0x1ed40a382410f56 0x2ef43d944418e56 0x2fba220c44117f3) (w 0x15642e88bef88da 0x11043a58b030f66 0x454236874a8883 0x188421784510f62)))))) (q (q (q (q (q (w 0x14f41ce827b0dde 0x16e43d987b90996 0x30062e885cb0b76 0x1eaa4a2c1fd1289) (w 0x1cac3da82411802 0x1ee2604c4410f4e 0x1a3c376854d04f6 0x1eb2605cc090a66)) (q (w 0x6a419e88f906de 0x302e12087ab1816 0x2c0c3a585530569 0x11043d3872b0f6a) (w 0x110660587b31812 0x110622089f50f79 0x1efa395c3ed0725 0x27d65fb84410bf6))) (q (q (w 0x2e7a5f8cbf10ba1 0xcf450f4b9f93ea 0x19a433281a914c2 0x156413d87a70de2) (w 0x266c3dc8b9f0a66 0x27d43d982410f56 0x2e7c2fe87ac973f 0x58a5cfc4410f7e)) (q (w 0x4543a5810717de 0x9043d581db0602 0x199460f89f50f66 0x1ee413d86f10cd2) (w 0x14cc4fa87b30a9a 0x2fdc2ac87a697ef 0x26245dd87b697ef 0x1ecc0a3811508e2)))) (q (q (q (w 0x16bc2d685d113ea 0x1ed460087a70b96 0x9043d58bf7173e 0x9045f7874a8483) (w 0x27d43d98bf70ba2 0x1ef42208c028483 0x70c0ab42418482 0x181630287b48883)) (q (w 0x3c417483390ed5 0x9043d481d9017a 0x26262a987b685d3 0x27d6166854f049d) (w 0x11b422384b51579 0x30742a28a02957b 0x57c2358604973f 0x2af43de8b9f020e))) (q (q (w 0x2f243de46058f5a 0x1dac30287ab181a 0xba45d982e30672 0x1ea446b87b103b2) (w 0x154c53c42e98482 0xb8c2e585330bbe 0x1ea443b88d703b2 0x1e9a2efc5bd0482)) (q (w 0x177c4614605976e 0x2af608a8c1c8bbf 0x2a760ec81db1539 0x9ec3dc85b90c0a) (w 0x1bb43338abd0f7a 0x76c08a83010d1e 0x17ec5bf87b48c0b 0x1eac30288c30a66))))) (q (q (q (q (w 0x1ec4174874b0bbe 0x177e18087aa85d3 0x1bac13d899b0f71 0x18162fc87bd05d2) (w 0x1eaa55ec1db1829 0xba43458abd148e 0x181429985f90f7a 0x2e7e23685d085d3)) (q (w 0x181429982e90e96 0x10bc3d885f90f7a 0x27a429f87b685d3 0x23c43b546058b8e) (w 0x1ea40ec82e701b6 0xe743684bb38482 0x1ee43a584cb0da3 0x16f42dc846d0f56))) (q (q (w 0x1ec40ed85cb0ba2 0x2eee5f887b5085e 0x112a5f7c43d1655 0x2fde3b58bf1897e) (w 0x16f42178b770f61 0x3341be8bf69803 0x2fde1738505017a 0x1bac3158c0390ee)) (q (w 0x1edc3dc8a4b0de2 0x7640ed85570aa2 0x10bc3d882410f52 0x2eec29982e90f7e) (w 0x15245fb87b69813 0x21dc473827b0f72 0x2a74331866111ae 0x1ea40ec8c090f4e)))) (q (q (q (w 0x1ec417487bf0482 0x1d2c5dd8533085e 0xdf4224427b9802 0x21dc1738505017a) (w 0x11b437886eb0c56 0x1edc3dc874b1496 0x76c2ab85511812 0x14cc12087a903b2)) (q (w 0x2a7621787b11776 0xb9c08380571755 0x199431583011526 0x1ea40ec81db0cd2) (w 0x9ec3d585330482 0x11b454e87a71776 0x1eb25d5c42f0f62 0xcf415488f906e6))) (q (q (w 0x221c33381a914c2 0x2f4173867d0d06 0x1b9c282837d0892 0x1ec40ec846d1756) (w 0x1eac54e87a7085e 0x1ea45dd853304f6 0x235c60141a98482 0x6a43a58abd0d16)) (q (w 0x1ec412087a903b2 0x1efc13d87ab085e 0x26245dd853305d2 0x135c61141a99776) (w 0x13e42798baf09ba 0x2ff43dd846b0966 0x76c180811f0f12 0xba43df842f0f62))))))))) (q (q (q (q (q (q (q (q (w 0x9ee3a581a90f7a 0x2ff447cc46b1455 0x1a2c46b82e7017a 0x10bc3d881d904f6) (w 0x6a43de82e90f7e 0x9ee3a582410f52 0x2626279840109f1 0x1a744c383ed001e)) (q (w 0x17ac07a80e50ba6 0x11ac3dd88f9168a 0x30443de469d8966 0x9ee13d87ab0352) (w 0x1eaa47cc1a91429 0x19f44438abd1232 0x112a530c27b0f76 0x236c540c19b1502))) (q (q (w 0x2f4066876b117a 0x1ea40ec8a6105ce 0x1ec4259827b0482 0x2ff417487bf085e) (w 0x6a43de88f90f5a 0x9ee2a1897a8353 0x1d2a174c1a917f1 0x296c3d848f99606)) (q (w 0x6a45c387b292f7 0x9044a987a894c3 0x9ec373862b11f2 0x1ecc53085530f6e) (w 0x25ec17487a70352 0x285413dc1a90f66 0x13540128c1685d3 0x6a43d987bb0976)))) (q (q (q (w 0x23e63dd8c22804b 0x177a4bdc27b12f9 0x1ecc0ed8107026a 0x27f401245df8352) (w 0x1dac22b84bb09b2 0x1ec45d980db0b56 0xb9c0d487b30d3a 0x9612087a903b2)) (q (w 0x16842d484030b25 0x9ec2a287bc92fb 0x235c0128bfc942b 0x198a530c68b004b) (w 0x57402b8a93004a 0x1e22012c27b0f7a 0x17fc1a587b5116a 0x285401280bd0d86))) (q (q (w 0x9043d481d903b6 0x9ec3de89990f56 0x280c0d487b30b7e 0x25b453f86c2804b) (w 0x1ea40ec81db059a 0x1e264cc87ab0482 0x22d647385f30a39 0x76c17386c30cfa)) (q (w 0x1b0e12087a903b2 0x15c54988b50cc1 0x1ef429d81db02ba 0x14ec36180bd04f6) (w 0xbf20aec27b0f7a 0x1e243d3815d14c2 0x26643d580250f72 0x9613d87bd03b6))))) (q (q (q (q (w 0x9601282e90f59 0x174c3b580b91759 0x1ec45d980db0baa 0x2f44bd87b50d3a) (w 0x177c34588d705ce 0x1ecc0ec8025025e 0x9612087a90352 0x119405cc97b0f69)) (q (w 0x960d487b3004a 0x29e20aec0350725 0x22f42b487b70a7e 0x17fc3da84bb0bde) (w 0x1ed20edc27b0f7a 0x12fc22385ff08ba 0xb9c4a980bd0f62 0x7640ed86e70c56))) (q (q (w 0x943a581a90f66 0x9043d4827b0f7a 0x15dc21285a883b7 0x15e42c7826485d3) (w 0x23e420f85a90b4e 0x18043d68aeb05d2 0x175413d87bd0f76 0x25ec3da86050ba6)) (q (w 0x33417388d70e0e 0x943a581db0ed6 0x9043d4827b0f7a 0x12dc4fe402583b2) (w 0x12dc25388f883b7 0x2e423284f31396 0x28aa2efc1a90f66 0x254c05e87b108ba)))) (q (q (q (w 0x6a43d981d905ce 0x2e40ecc2410f52 0x2daa120c5df0e96 0x1ef412085df91ae) (w 0x906012853304f6 0x9ec3de85df03b1 0x9601285330172 0x23e205cc42509f1)) (q (w 0x119426c84d503b6 0x943a5897b0f6a 0x6a43d987bf0482 0x9413d88c2804b) (w 0x6a607b8bd0804b 0x2d220ecc5b90a45 0x170c1ae42418b86 0xd7625583d884f7))) (q (q (w 0x2c421ecc54314e5 0x14dc49d4523883e 0x14ac2d6852e8bbf 0x14be29b8a5e8a57) (w 0x65e1f583ef032d 0x122e24584930789 0x124e01280cb14dd 0x2762302c4bb1179)) (q (w 0x2c8234ec4bf01fa 0x1bc36c46c38a8a 0x1d2e40f85c68db3 0xc5c05886370d0d) (w 0x8e417382e3050e 0x199431582fd0602 0x1a1e01282110cd2 0x1a1c11c826b05c5)))))) (q (q (q (q (q (w 0x1a1e10886650c56 0xa1414986f50471 0xa1629782110a6e 0x7c31b80b10c35) (w 0x221c17385050602 0x198c33088d710ee 0x94108853703ce 0x1a1c00b82e68527)) (q (w 0xecc28246878c56 0x8ec1d9c6870dce 0x14dc28f86730526 0x157c0f382850422) (w 0xeca142c0250a5e 0x147c11d852f0abe 0xb9a149c2110a6e 0x16ac2e543b383d6))) (q (q (w 0x1a1e45b85cc8a5f 0x1dca3b5c80f08de 0x33c4ed87898976 0x2f4407876b0ea6) (w 0x174c25785ea8ed7 0x16ac5db8a5c895f 0x1d4a3d3c5eb117a 0x292c4068b03056a)) (q (w 0x20443e287f30422 0x774594843a8f53 0x1ea447b8933017a 0x204448d8a570dd6) (w 0x15642a685531026 0x10bc40647a98a66 0x1eb62e585bb0f57 0x16c428847a98f52)))) (q (q (q (w 0xbec2db47b193d2 0x203c3d4880a8f67 0x1e9c24484bb097e 0x107433a86f68f4f) (w 0x14041ef81e30ade 0x1b8c0e183d90a0a 0x1bc3628a530d56 0x2c0c3d5467594a2)) (q (w 0x13943b586750ea6 0xf1c1e883f50986 0x14cc3d387730bb6 0x202c48d85590f8a) (w 0x19d624485531022 0x252c4a880830c45 0x18c425b816d101e 0x1bcc37c8a710c1e))) (q (q (w 0x78c335856f08f2 0xf7c1fb83a103d2 0xf6449285050a02 0x33c36286ab0dc6) (w 0x2034581875314a2 0x176c2448675085e 0x1f1429987a70ee6 0x246c2a688130ab2)) (q (w 0x942a988111016 0x11e6471850082db 0x1d4c52886c50dc6 0x15be217880d1606) (w 0x125c407842f1341 0x202c48d816d0ade 0x204429987a70ee6 0xfb42f7416d8aa6))))) (q (q (q (q (w 0x188e52d880c8adf 0x1ab427884110779 0x292c44286ef098e 0x1bc1ce8211022a) (w 0x19d446287f28ceb 0x297233ac4690966 0x16f447b85cd087e 0x132c43e81150fe6)) (q (w 0x1e9c33a880f1296 0x188c1ce88110a66 0x1534409855302da 0x188e2ac87c500de) (w 0x1d4a33ac43f05e1 0x3dc34346238c46 0x5b4311868788da 0x12f42558a7082db))) (q (q (w 0x824295858b0542 0x18ec2dc88870602 0x21f40aa8813072e 0x252c40b806f110a) (w 0x2dfc40784cb0f4e 0x1fcc48e880d022a 0x1d4c3e2816d148e 0x7dc52588108543)) (q (w 0x188e12782510412 0x2cc41de8581124d 0x3ac41088110a6a 0xb3c311805700f2) (w 0x1aac3768bdd0e66 0x114436986cf0c86 0x172c2dc8813073a 0x203426581150542)))) (q (q (q (w 0x1fcc5bf891d101e 0x1e63a9816d148e 0x1e4405816d0f59 0xa86217880a80f3) (w 0x1444311c3eb02b9 0x203423682a08ddf 0x5b403c8b030ba2 0x5b62ac8a4680f3)) (q (w 0xa861738b710a09 0x1472379c31705f9 0x14341ca42898512 0xe7428d450d806a) (w 0x1be608a81528def 0x17ba3b5c85d155d 0x12d427c47a78af2 0x292c57783008f53))) (q (q (w 0x1ed608d83008f5b 0x2c523dbc26903dd 0x38c0af47b981e6 0x30645d447bb8252) (w 0x17ec42547bd822a 0x207e2fd88688f7f 0x1c4a410c5f910ad 0x1d04007800b0022)) (q (w 0x109425c84f4916b 0x23e622e89869187 0x249e022804908a9 0x24ee1a5811f0605) (w 0x254e21384210015 0x25b608881bb02a9 0x2652049c0250125 0x94040497b804a))))))) (q (q (q (q (q (q (w 0x183e012860e8103 0x184a002c0250009 0x943844613804a 0x1876012861c8e13) (w 0x186a30ac0250c29 0x94339461b804a 0x19be012866e8ce7 0x18a230cc0250c31)) (q (w 0x9412b4629804a 0x2096012882484af 0x48a4cac025152d 0x9435b4123804a) (w 0x26660128ac28d6f 0x37a33bc0250ced 0x9416240df804a 0x26860128af6858b))) (q (q (w 0x2f824ecc02517a9 0x10442d44025804a 0x1d94230884893b7 0x117c236875893fb) (w 0x119c3ab49fd93fa 0x197c10d4a03905e 0x153c46f4a158c36 0x186c32f821891bf)) (q (w 0x2c4059819e8433 0x17144fe8a028163 0x21040f387ca8167 0xb40bf81988cbf) (w 0x1c0a004c0090062 0x214c008800b001e 0x5fe30e83c4805b 0x130a0ccc3eb0add)))) (q (q (q (w 0x280e2f485ef0ba6 0x297e12780290491 0x298606a80cd0eed 0x1402537c46509f1) (w 0x4d45e649b39366 0x2f4c1d6845494e7 0x89c1d4852c94f3 0xcbc5b14a7f8b7e)) (q (w 0x2a5e1bf817e9527 0x2a76387862b05cd 0x1f52557c22f0a61 0x17a45034abd859a) (w 0x21b4503c5610ace 0x17a257bc99b1587 0x14422b3c5610ace 0x15841e6850f02ba))) (q (q (w 0x79c11f415d8aca 0x2c8c5aa89f69623 0x15429349f781ee 0xea45c64b158a52) (w 0x200c10887ac9643 0x1dac0fa87d511ee 0xf4c1e683d70402 0xd7a5a4c0f305ee)) (q (w 0x2d24563812f026a 0x2794079815b020e 0xf4c1e6826304c2 0x22ac5b54b4987ae) (w 0x2e36217883896e3 0x17ec0164bab81ee 0xf4c1e68ac308de 0x2eb62b3887107ae))))) (q (q (q (q (w 0x57c17880bb0d31 0x2eb45a48bab1646 0x26e205dcaf710ca 0x17342d782ef0486) (w 0x21945a4825d0ba2 0x8f2121cbad15ee 0x8444dcc5c714ca 0x1d440187d50d86)) (q (w 0x4cc0b18057178e 0x2ec56387bb0d32 0x2d245d6824310da 0xf5c1e983cd0552) (w 0x59205dcaf710ca 0x8f2121c163016e 0x84454546898d12 0x15c1228a658faa))) (q (q (w 0xbfa122c5330552 0xd7a344c2110d12 0x58c12186990256 0x98c13082f9048a) (w 0x174457b8865067a 0x200a121ca0710da 0x281c4368243118a 0xc1c2e68ac28487)) (q (w 0x21c2131c24313a6 0x3b43c185671742 0x235c1228165017a 0x274c08382ff0d16) (w 0x2174019851681db 0x15c0ee81e702ca 0x21b429d86890472 0x1a3c33380ed0ba2)))) (q (q (q (w 0xb343ea821105fe 0x274c08382631006 0xcf42b082a90486 0x2ec3f68af710ca) (w 0x3b610882fc8177 0x251a05dcbad0175 0x84457842438422 0x2b1c52d8838848b)) (q (w 0x1b2c48989830706 0x8fc331866110ee 0x2b943d087ed03ce 0x974532880306aa) (w 0xcf41eb83d3079a 0x22d43ea806909fe 0x2f8c15482d1059a 0xf341e983d70176))) (q (q (w 0x281c4368af710ca 0x2ec29b8abc8177 0x214a05dcaf710ca 0x11a40ae4263931a) (w 0x154c2cf85d1085a 0x21b405d885d05a2 0xf4c1e68563140e 0x3540a940bb8ac2)) (q (w 0xc1e10887bc82bb 0xa121e6c2110479 0x3b4171834704ea 0x1984473888711ae) (w 0x79c33188770a06 0x2ec1b742758a6e 0xc2c596830c8177 0xf4e2fd8870850b)))))) (q (q (q (q (q (w 0x1a141ebc64117d1 0x1a6603781528d13 0x8e23c1c06f047d 0x45431647a184ea) (w 0x21c608a84508f7b 0xe4a4a3c06f1371 0x2f6c2874a078066 0x13142794a658a22)) (q (w 0x14602889b4957b 0x26d605d8601102d 0x762578c42b0b3d 0x2bc22b2c5650ac6) (w 0x97416985610ac6 0x214a12ec0bb04c2 0x1594436825d0c16 0x21b212ec0bb102e))) (q (q (w 0x9742a682618c02 0x13d212ec0bb102e 0x180c40b42d3896a 0x2bc642985658176) (w 0x1c3c57bc66917c9 0x15462a88908965b 0x97612e89b510da 0x58a484c4b316a5)) (q (w 0xb8421d4b49825a 0x16f416a898085c3 0x20e421788469303 0x26d4436846908c6) (w 0x2e8430188529743 0x21b42e880bb102e 0x79c3d0486d936a 0x13223d0c5370422)))) (q (q (q (w 0xe0c48949b58c2a 0x2eae08f88849743 0x2e3642389971719 0x2eb60dd811110f9) (w 0x2e3622785bd1719 0x19a423789e102c5 0x15c03786f10ec6 0x8441a0869f1496)) (q (w 0x205c1548b8d1006 0xe742a9885d0faa 0x974432886d0176 0x2d1c429425d95e2) (w 0x97442385bb0aca 0xbba12ec86d0ab2 0x97413045658b5e 0x2e4a05dc0bb102e))) (q (q (w 0x239c50e425d80aa 0x15842b185a084c3 0x21b62ac87638176 0xdd21e9c56707a5) (w 0x21b43ea45678176 0x2e844c087ec8fab 0xe0c1db86a710ee 0x200c2de89971072)) (q (w 0x1d0403682b30d3e 0xe741e988530856 0x159c40b8533108e 0x21742a688650faa) (w 0x169420887630aa6 0x2ee05d85610ac6 0x2ee05d83d304c5 0x2b0a131c04f0759))))) (q (q (q (q (w 0xb1433740bb8176 0x1586265887087a7 0x8fa2b1c0d514b1 0x14122b3c1e3055e) (w 0xefa1c5c1e90716 0x83c30a469f80de 0x12ec2f747418cde 0x1f5621585a48ec7)) (q (w 0x2a823f6c0dd0c29 0x16c0a948038976 0x20e61c18aba902f 0xbdc5218b4d0321) (w 0x22f2423c0bb09fe 0x281411f48538912 0x8ec3db823c90bb 0x79c19782ea90cb))) (q (q (w 0xcec12b869690db 0xcee30087dc84af 0x285a34bc0ef11ed 0x8b429648718176) (w 0xd3c1a982649303 0x8fa4f0c0bb061a 0x286200bc017003a 0x1634298401d8c02)) (q (w 0x28660ef8892942f 0x1fea50ec57b0a29 0x2862561c0bb1232 0x123c35a4a1983ce) (w 0x1e244074af18936 0x2d1e5f685148f13 0x2d360ef833505d5 0x143a290c2110a41)))) (q (q (q (w 0x23dc3f24b8d8b62 0x151c2874b938ff6 0x8400d823a975f 0x2eba5d9c7b50c3a) (w 0x2ec1324baf89f6 0xd4605d835084cb 0x26fa47fc0bb11fd 0x2ec48c49bf8176)) (q (w 0x235605d88d49233 0x288a4eac0bb13a9 0x2ec0054a238176 0x293605d8a4c8017) (w 0x9e24b8c0bb12e1 0x2ec15d42798176 0x3e05d800e8577 0x2ba2008c0bb0021))) (q (q (w 0x2ec0c74ae98176 0x2bb605d8aec831f 0x148a544c0bb1511 0x2ec57545238176) (w 0xdae05d836a95d7 0x2cd25a0c0bb1681 0x2ec4a94b358176 0x254e00587108177)) (q (w 0x1f925ddc13d0611 0x1b6a5e6c85713e2 0x275a5e8c00b0022 0x275e11482bf0b1a) (w 0x1bfa5eac0110da9 0x2f6e0058011001e 0x288e16689931445 0x254e008800f12a5)))))))) (q (q (q (q (q (q (q (w 0x1ac600580110d61 0x4ac050817d035d 0x2c0078bd48143 0xc94196867282fb) (w 0x1d6c06a87e4864b 0x1d1c06d874e865b 0x3543ae4bd59246 0xae4161826497bb)) (q (w 0x2fb60d88bf497c3 0xd641324bf78222 0x3c0094bf986b6 0x1d425fec00b0022) (w 0x3e43804985930a 0x1ac2600c74701ce 0x3c5e846b1801e 0x300e1a7826497a3))) (q (q (w 0x86a604c36d1592 0x88c5dd421b8516 0x300e1a98c029777 0x2a5a605c5ff0fc9) (w 0x4f43814a97870a 0x34c30e4c0d826e 0x13744a94c118186 0x107c27a4c1589ae)) (q (w 0x2fe44948264982f 0x15542b88b8c9253 0x9c40f64b8d960e 0x307648c88149833) (w 0x33c3b24c1f8c02 0x17f44394c218f0a 0x1dec067875a9847 0x1da40678748984b)))) (q (q (q (w 0x1c0988102984f 0x16342944c29816e 0x30b625487ae9857 0x1eba617c42b09f1) (w 0x137460b4c3189ba 0x30d61f484f49867 0x17bc2e985770f5d 0x11c4154c378bd6)) (q (w 0x29e03980a69873 0xe4a61dc57b04c9 0x1d436a4c3d87d6 0x3bc17b4c3f80f6) (w 0x310e2fd87fa9883 0x1caa622cc110789 0x1cae28985110066 0x311e2d685af05e6))) (q (q (w 0x17aa053c2c1014d 0x12e400842c18a5e 0x11bc5d8452f8952 0x312e29588669893) (w 0xef2626c1f90725 0x17f45184c4f8d56 0x7dc62385ca98a3 0x12e46164c538aae)) (q (w 0x20244fc872a985b 0x17762ee85009013 0x1f9262ac29100f1 0x12dc4a94c578c06) (w 0x15ec1a84c59894e 0x54a62dc5e906de 0xe7c0bf4c5d80ba 0x31861a08be498bf))))) (q (q (q (q (w 0x8ca631c9af06f1 0x155c2e74c658532 0x248649086c88b9f 0x319e2fe85fb101d) (w 0x81a4edc56913b5 0x12dc3d74c6994be 0x2f845df4c6b894e 0x2f862aa857115c6)) (q (w 0x16d416d8c2b04c9 0x31b62e08bf90626 0x302212bc27104ad 0x1a4a138c2cd0af2) (w 0x5bc0d24c0983ba 0x6962e985ea82df 0x2312637c46f09ed 0x16ac4f44c7188e2))) (q (q (w 0x31d61a8836e98e7 0xa4a63bc5ab176d 0xb9c33e8c7991ce 0x286263dc1e704ea) (w 0x31cc4c54a1983ca 0xdbc14d827898fb 0x32062448c7f86ea 0x213a641c4bb18fd)) (q (w 0x266c3af4c859336 0x6b61a881ac990f 0x2162644c41b1401 0x31e2645c54d0aa6) (w 0x140c37386df0cca 0x263c1a84c7983ce 0x1f72646c37506de 0x7444954c8f80f2)))) (q (q (q (w 0x32460e88c0e9257 0x324e39e89d50f35 0xc3a64ac1151109 0x32661188c97816e) (w 0xdd42d988fb04f1 0xc2c47e828484f3 0x142e2858a4c850b 0x54a47dca1905cd)) (q (w 0x15e41a84c9b8cfe 0x2f6264ec5e906da 0x327e27d85710a8e 0x2012650c9bf0f45) (w 0x2b8c1324ca39232 0xdbc1ba829b131e 0x329e1488ca5949a 0x2132654c2910fad))) (q (q (w 0xa4a655c7cd0a82 0x79c34786670dda 0x1a4c60c8880995b 0x32be33f82ea9833) (w 0x2022658cae315d5 0x162c538480983ee 0x6644f485a10ba6 0x1444532850f04ee)) (q (w 0x2044409857109f6 0x14cc11a85410a76 0x129c25b8a708333 0x44463687909967) (w 0x15dc2d44c6d820e 0x32de2c68264996b 0x15e42d885d503b2 0x32e62bc826483b3)))))) (q (q (q (q (q (w 0x16c42ea8ac50bde 0x3b265ec5eb1977 0x33061a08cbf995a 0x2caa661c5370a05) (w 0x1bbe2a984fb0dde 0x1442595c1c50ef5 0x14aa532ca6504ee 0x2b141324cc58412)) (q (w 0x33262d885d5198f 0x32ee25d8cbb11e1 0x2f62665c39710f9 0x154c2b889e90b62) (w 0x2c9e2a38b2697b3 0x2ade03481cf156d 0x30ea666c61b0649 0x30ee2f585ef0baa))) (q (q (w 0x18ea667c57b0bdd 0x12ec61d4cd197ce 0x334e0ef82e29877 0x29ca66ac05f0479) (w 0xb546034a7388c2 0x242622e8908980f 0x2b12489c5371225 0x14ec1e64ac58b82)) (q (w 0x2e862a18ba0879b 0x76266bc5bf08b5 0x3405041d98a9a 0xa2610a82888143) (w 0xa4a63cc53718f1 0x2d4c1ca429383ce 0x11141f685d10a12 0x16ac25985e708d2)))) (q (q (q (w 0x14d437b4cd9932e 0x2861e880a099b7 0x297237cc06f0df1 0x3464c4cdd8976) (w 0xbc4572810304b2 0x40e16a85bd127a 0x17ac2f785d51971 0x73c03581569933)) (q (w 0x337e4cd87e89973 0x338647386670525 0xc4a671cc730b99 0x30c2672c5ab0b66) (w 0x180c42a4c3189ae 0x2fe4504892899cf 0x2826577851e9253 0x18ea577c1c502a1))) (q (q (w 0x74c3a34ce98c5a 0x163c1324ceb839a 0x12ec5278aa099db 0x1d34067876c949f) (w 0xc0e57e830299df 0x13d257ec42109e9 0x33c3bf4cf19862 0x14fc3e74cf38ebe)) (q (w 0xf941c94cf58a8a 0x129c26b84f299ef 0x33ee60088f699f3 0x216267eca6904c9) (w 0x1e4a67fc53f0a72 0x16c42f54d018022 0x20c465d87769a07 0x275c64c4cbb8b82))))) (q (q (q (q (w 0x235c38a49d7897e 0x21ee43d81509a0b 0x1bc11f8d050cc5 0x174c2f34d0783ce) (w 0x22f45f784709a13 0x1bba5f7c9cf0ae2 0x15c445e8bef17ae 0x1ac22a4c5490b72)) (q (w 0x1cca377c4ab097a 0x1fcc4a5879113ae 0x22e24ebc1d1037a 0x25c439d48b99a0a) (w 0x12fc2f74bef8386 0xd741c68adc9a17 0x11d42878a650b42 0x299627d85470ae2))) (q (q (w 0x2a2568cad11931 0x69e0ba81a70176 0x2b7626e809d035d 0x343625384b7179d) (w 0x92452f827d040d 0x12ac25e87ae840f 0x7660ec85ea94bf 0x257a627cc4f0c7d)) (q (w 0x1dda0fcc4fb03f2 0x69a687c4b30976 0xccc33941a7810e 0xcd43394327864e) (w 0xf941ca43338652 0x344e21b8a149a23 0x344a074c0e90e21 0x4545f3862d0692)))) (q (q (q (w 0xd1c21b88fa9a27 0x221c5f28301041e 0x45431e863b11ae 0xacc11f48fb90d6) (w 0x3c00883769a2b 0x326268bc391071a 0xe0462f4d198452 0x21f262fc3bf077a)) (q (w 0x24d268dc05d073e 0x158249ac4bf0ba6 0x1b2c3168d130086 0x10c2284d1d822a) (w 0x1b2c08a862d1a26 0x32ee2178cba9a27 0x76625f81d91a15 0x256268fc1cf1735))) (q (q (w 0xd5c5684959822a 0x4744124ad19932 0x264054411d8c2a 0x29d60908a748153) (w 0x2c0088377130d 0x26241ae8425001e 0x348623584b309f2 0x15c442681e70a05)) (q (w 0x35c30d45038ad2 0xe544c34d23818a 0x349e0ba8bce9a4b 0x652691cd230665) (w 0x1ddc61988db1a4e 0x20dc05e8d231a1e 0x1a2c0c18d049867 0x349e08f88971716))))))) (q (q (q (q (q (q (w 0x542694c0d70765 0x4541088d2b99d2 0x1a0c3338bb29a5b 0x184c06b83b30542) (w 0x14dc6568a750f6a 0x16925d9c21103ce 0x84460d4d2f8802 0x22143eb4c1b8a76)) (q (w 0x132c3d18291023e 0x296431e488590ce 0x334699c1511a63 0x221269ac115038e) (w 0x2c142284885937e 0x1aac35286cf04c2 0x11145a98aa884c3 0x2c1625f85ef117a))) (q (q (w 0x34c60378d3102ad 0x328a69bc1c7019a 0x123462f4885910a 0xef427483870732) (w 0x150c036841b1912 0x18a406b8b4c891b 0xa542c486fb0c26 0x11441fe803d0bee)) (q (w 0x1944310871f0346 0x19a40b3816911ae 0x225c5c5868b0d22 0x328c01ec34b023e) (w 0x1e140db82910fae 0x132c43587a3160a 0x12fc56846298a32 0x45447d81508df7)))) (q (q (q (w 0x1aac36e848c91f7 0x1d0c648863f0c86 0x23ec40283551322 0x3340e3885f086e) (w 0x1394227876514ca 0x1bec3c2886b05be 0x28455748fb8fae 0x16ac2d8840107fe)) (q (w 0xd5c2bc85e90b4a 0x162c48c837106a2 0x8fc18884e894cb 0x79c2a1841b00da) (w 0x32c43a1885f0396 0x297c53282a905a2 0x1f5c47d8ad10912 0x18a437d87851446))) (q (q (w 0x18cc2ff84cb110a 0x2f941eb86908397 0x2eac4024311823e 0x3340e38d2c87af) (w 0x1f5c48c83d68c53 0x247c44b43d78996 0xf5a442c34b023e 0xf21ebc7a30522)) (q (w 0x2aa201ec4cb036e 0x22f4225819b005e 0x1e1425f85ef01e2 0xf5c651886b007a) (w 0x113c23a8ca90f46 0x72c2ff89bf09ca 0x47c48f87c68397 0x72e0e5863287af))))) (q (q (q (q (w 0x340c67e85ab142d 0x1c3a23ac5eb0f4e 0xbba3e3c5c70fea 0x110c28a47f583e2) (w 0xd442d987f48887 0x1fd616688cd193a 0x23ee4c78cb10409 0x27c248fc06b0e85)) (q (w 0x160c04b498f81ee 0x17dc30981a30b0a 0x16c03486510e3e 0x1a44334843700c6) (w 0xd2c108824315b6 0x18ec53d405b8222 0x6dc04bc34b17ce 0x328c088869d0f0a))) (q (q (w 0x1e8c3eb898f0eca 0x299652f8c36942f 0x2abe12c825b06bd 0x1fbc3198291142d) (w 0x23ea50bc1cb0bfe 0x24cc16a8a770d82 0x122423a48fb8fea 0x18b436e820909d2)) (q (w 0x1b640aa863b0c86 0x454208842307fe 0x1b7421b848c88eb 0x1d0c31f86430d56) (w 0xd44037899102aa 0x16942b8857910be 0x18b25a6c1c710d6 0x18ec2cd8397198a)))) (q (q (q (w 0x1a449585e910fa 0xb4457587430baa 0x219c2c58475169a 0x23ec4028115192a) (w 0x1f5c4c78765038e 0x18cc3fa8a650996 0x1fbc34e8785142e 0x1d320e5c1cb0bfe)) (q (w 0x1d2223ac76d1a6a 0x22122cdc11f022a 0x24ae3c587f5873a 0x1dfc431803d0fa1) (w 0x1fd43cd48638f3a 0x263e59785e88feb 0x285e2368b1316ed 0xc4249dccad1275))) (q (q (w 0x31e43fa43118696 0x12fc2b488631256 0x113c49685eb0bd2 0x2fa23fac5b90b56) (w 0x15a43b88cc31382 0x79c2f585e9097e 0x1ff43ff87c30222 0x16e43fa878f0ea2)) (q (w 0x20723fac5ab0b7a 0x216c01e4863910e 0xc443a64a658efa 0x1d22589c78b0eda) (w 0x16a49dc2111276 0x18a43b4805b837a 0x1d72597c44f125a 0x1d1a49dcb2f1276)))))) (q (q (q (q (q (w 0xf63b08749007a 0x2fa4597c67f0e29 0x6f404b4b4d819a 0x5525d5c115012f) (w 0x1bc06681c7165e 0x4545d58769165f 0x2eac532879a9757 0xf6589893b007a)) (q (w 0x1d72495c92b0fa1 0x24b463c879b00b6 0x28fc04b405b889e 0x24ac02d879d0ebe) (w 0x12fc0ec85ef0ad2 0x113c49682f9007a 0x1b2c4c187d0807b 0x4445f4863b1336))) (q (q (w 0x16e3c5876d0e9a 0xc3410481071149 0x24643a840978616 0x24b60888b4c9257) (w 0x71c45cc06f1171 0x13343b4893b819a 0x28fc266879a947f 0x24ae01e805b1256)) (q (w 0x266c3ce892d0efd 0x28fe4cd8858925b 0x16c4958c87125a 0x24ae601828480b7) (w 0x24ac3a8492d8f86 0x1ffc266878e94cb 0x16cc4968a651256 0x7642f785eb0af2)))) (q (q (q (w 0x1fd401e805b097e 0x347201eca1718fa 0x2f9c1d9828b1342 0x18ec46b88870c5a) (w 0x45421b81510c7a 0x3340e383350652 0x1db43e7874d08ea 0x18430a405b8fa6)) (q (w 0x9bc1a3866f0cee 0x8ec3da8a751122 0x14dc6568c7905fa 0x79c10882750f42) (w 0x1d843ae8c8700c3 0x32b43be447586c2 0x45410886290602 0x2164597877e8c53))) (q (q (w 0x11d408a86291336 0x55a02dc6fb00b6 0x1ac20d839d189e 0x172c39687d10a66) (w 0x71c2de89711336 0x1db43e1874d019a 0x25c2d9898e88eb 0x16f404bc3550b96)) (q (w 0x18a63ae87510996 0x18f44c88c910e61 0x17a42bc8d0506a2 0x16ac2de8771019a) (w 0x1dc426580968c5b 0x25e23a862d1276 0x106c648839d189d 0x172c39e806f0a66))))) (q (q (q (q (w 0x1ff406685bd12e2 0x11d431480970efa 0x33445c409780b6 0x18b649d8c868c53) (w 0x28fa3dac99b0efd 0x11d404b87b50c5a 0x285c01e86fb00b6 0x26fc3c6403d98fa)) (q (w 0x1f6c10888a5023e 0x72c23688c519be 0x5fa02dc4cb0fce 0x67c05880df02d6) (w 0xe1c3218653029e 0x84c2f985830702 0x229459888830da6 0x208c29b806f1306))) (q (q (w 0x4440de899b19be 0x132c3f581cb085e 0x12344c8872e812f 0x1aac36e8437067a) (w 0x18ec31f864317ce 0x1dbc03781c702aa 0x45464a87e903b2 0x98454f40b18fd6)) (q (w 0x208c29b872f0836 0x266c66f835512e2 0x25c3c680b10fb6 0x1f9c265805b0e9e) (w 0x72c63e803d0f82 0x16e4e18c78807b 0x204a04bc6031021 0xd8c3aa40b18c06)))) (q (q (q (w 0x37e334862b01da 0x31e42ae860300c1 0x72c23688c515ce 0x764671809683b3) (w 0x72c23689cf0162 0x1d4a0ecc03d1292 0x84430184cb0da2 0x25240e5899b0162)) (q (w 0x1d4a130c1d9007a 0xd8e3018791099a 0x259223acce50bd5 0xeca246ca4b0dd2) (w 0xccc31e861b11ae 0x33469b843702ae 0x84c40a87731296 0x1336037848d041a))) (q (q (w 0x139c36786ab153d 0x11d4083887d08a2 0x133425f8c9906b6 0xe74037848d0412) (w 0xd8c30184cb0ea6 0x16c44f4435b8a6e 0x154c2e4843d0a1e 0xd6c04b88bd0ae2)) (q (w 0x98457385bd1292 0xd6e01e81d90396 0xcbc0668caf02ad 0x31b4665852a86c7) (w 0x326468c82590b1a 0x1bc3148773097e 0x180c265875313ae 0x2c42a68549012e)))))))))) (q (q (q (q (q (w 0x7641308ae706b6 0xf44a481cb089e 0x17a201ec03d127e 0x10f428741d9840e) (w 0x2ec2103c5711666 0x25041de426188da 0x1b4c2f98af686b7 0x14d41ce85611662)) (q (w 0x180c3a981150996 0x5b41488ae7012e 0x25e0e5803d04c2 0x10f63b9894b16ad) (w 0x2c1c5c685d31a2d 0x12fc2a4cbe1099b 0x15843698643087a 0x180c3a98115073a))) (q (q (w 0x5b41488ae7012e 0x25e0e5803d04c2 0x2c221ec5d3160d 0xf414880971336) (w 0xf4148893f0396 0x25e5048300807b 0x21ec03280c10431 0x81a058cd1b10fa)) (q (w 0x29342a9898b0b5a 0x180c03cc0790a16 0xb02060c03d0396 0x2edc2d782078cea) (w 0x30401e85591762 0xdf439a403d8396 0x2f45a285690896 0x30643b84b31a0a)))) (q (q (q (w 0x72e17188a71039 0x26fc3fd881d0f31 0x61c69342199232 0x72c26988d70e2a) (w 0x1fec3cc833d0d16 0x24644df836f0432 0x60c38a418783ce 0x12fc0c3877a8307)) (q (w 0x1f943e6884d18fe 0x12cc63f4187807a 0x171c06087068397 0x61e0e581868433) (w 0x16920e5ccb106e9 0x72c0c345618816 0xf44778854830f 0x66410c45ad830e))) (q (q (w 0x18043ee87c51022 0x1e8c037896c8333 0x18f4690876519e2 0x86620f87d70966) (w 0x1ebc10c85430181 0x1f5c3f7885f1032 0x17ac2bb85d30332 0x16b42598187168a)) (q (w 0x3062d684b3117a 0x213a0c3c2111495 0x6663fd87cd060e 0x2f3210cca5d0181) (w 0xc1e16f85db01ee 0x1e6439d83511321 0x29ec2d6c1b10386 0x1f3457287fb022a))))) (w 0x1c3c321869d0ef6 0x203c183875b0b8e 0x172601e8cab0c02 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(4,66498963696980992978034821),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(11,10920940892388331790341),(14,16913006713),(17,130868728892618215167950853),(18,1842018980395655174),(22,1008926177124515936),(30,139102515896407),(40,118758464233607),(45,76473781926588440723759145),(48,262474421894989846224837189673),(60,9335174014714384810048),(64,386578382959305069783596116961495485677585),(72,62871669684270893469147278),(73,47522051017480196892684665266186100740),(74,123709823844433),(75,3837386676579804168214),(80,8191286701271551254663),(83,6383334645262242160775),(84,7674561686727914750087),(87,923334691171475592),(88,127960626736629409022170822556167654547478),(89,1121515609998917656),(92,123709823844557),(93,1013429776952729733),(96,9335169511114690330711),(111,130870020457462092513321001),(116,64381941429492603098791988),(118,1396172513494884393),(129,5050889512643931172268683862179992),(142,119998505593084558732050436),(145,25993897505195122300600324),(174,10330559516384411435016),(182,16711606441),(183,389329884951174371177438964367626783047694),(190,1135026966690889852),(191,32039854985043494433767428),(193,93091014627378052861239323),(195,13208332683068834242601),(199,4482952329251437458081546318782599),(201,67405731727066671241920652),(203,112713163579546),(204,4665508860989807491336503154106393),(210,16980345051),(211,557121078272726585324201902213),(212,815235655193903188),(214,8191223658023794983062),(229,16980418753),(236,626473226302444503306507460774),(237,139103322177741),(246,10773348923201055662084),(247,10773348927599370608644),(252,8560329707623531487365),(253,99517413433477),(259,76473745614128427514110130),(268,76473708702627530852859991),(269,10847144917140509089798),(270,10847144912193109417990),(288,972895730301067399),(289,93695551328666361425813529),(290,255034388472318876668064350216),(299,307041168638452088749129244700),(302,1108004270018715783),(304,136903493230745),(305,126457663250575),(306,12483674284),(312,1139541010806137001),(313,4575283472122610548773),(314,10957829906074121445417),(316,9335183040058198859959),(317,968374537145360519),(322,74357424277872794607698088),(324,13208337187765825708079),(326,170427993677839),(328,1581225),(329,108209781791927237838544937),(331,128452426897000134244352014),(336,3837377668280903565332),(346,8412530502476195242009),(349,106115355779217),(352,139104932921564),(354,1787959290313760772),(357,7674714822309720457352),(361,1013431976244936861),(368,102762089250996398223433765),(372,1139538264174731440),(381,15436906723),(385,257510268550889640517135679496),(386,1909574074452197407),(387,76472823191343152829243488),(388,104465886920854),(392,3209981195944106106905),(396,1878035133500973082),(399,135255098351771),(400,113260906021007),(402,14905446628856040955950),(403,14905446628856040898589),(406,8264952076524132671509),(409,14905446626656480772125),(413,105565196853300),(415,1396151622303997977),(424,106115691282591),(429,31435023104301719850500104),(430,139102919524565),(433,19647000085756718019190792),(436,10957658747848140128288),(437,106115624288401),(443,108311694327940),(444,109411205955716),(445,124804368744580),(453,13134550210373489074181),(457,116561924366468),(458,125358017388676),(467,9076798001593768394887),(469,117661570228358),(470,126457663250566),(471,126458200121478),(473,1387164214124249093),(476,1477290084553752584),(482,1837526928123871308),(484,112709740839044),(486,89464975227449398050234376),(487,113809252466820),(489,262460819782234068283491016708),(490,120406322233476),(491,3468379737512246435871),(492,12101519022650443505689),(508,1612345848116158543),(524,1581201),(542,139103590645979),(544,10330307299411780313096),(545,584376917884796161217141293220),(570,9335043397680941547670),(572,13135221312140184690756),(573,12986944727088527310875),(581,15053020599040051159118),(582,31133566489221897969254408),(585,1823973793681547270),(599,16980336797),(608,9335169515514481582200),(612,1783483733065326668),(614,9335083946572275892393),(638,138551350796352),(641,881489781274046935459382599721),(645,9335174016364457664680),(646,128106796458149),(656,108202919607636518030991401),(657,1013429776952918153),(661,1071984270166769830),(663,1013431426018943123),(676,1139536614571810985),(680,16711999657),(685,1117020816129425449),(688,1062972121566273712),(689,1878047777884643353),(690,16577372324),(691,89464348029149190027550728),(693,1603350193800781901),(695,139102986543301),(702,8449626711987856973988),(703,1135037413527748780),(708,1648378493358686254),(713,131407076245678),(717,711652309847171095),(726,67706967116303600351158297),(740,5132014198089491777304744457871447),(743,1121531562515169449),(748,138555311210682),(750,13134644787616005464132),(751,31133566403654604560826376),(770,139103590686877),(775,213856219611140),(776,1396146123605008409),(777,216055242866692),(778,218254266122244),(779,227053312335910),(780,1751958533056086060),(781,222652312633348),(782,224851335888900),(783,1878060425221546052),(784,3514711),(785,121510263562405),(786,1914087023149891622),(787,3514653),(788,3726481016211716153369),(789,3547445),(792,3350797),(793,16644571233),(794,3547409),(795,1612345848115683335),(796,1121517267924459668),(800,3514649),(801,3547417),(805,3416349),(807,9297848145814540156980),(808,3514655),(809,3547423),(810,3350817),(812,3252517),(814,3252519),(815,8412679160296561352741),(818,3547433),(819,3481897),(820,3547447),(821,4575283472122610548780),(822,1769972933713313868),(823,1783483730447679532),(824,3252551),(825,1819512527466643500),(826,995414828956164274),(827,32038895664264827462058000),(828,13134550210374026240068),(831,2531609),(832,3449141),(835,136903493329049),(836,11400326545377130127382),(838,3449143),(841,1387155418031357977),(842,3318109),(843,100617461932185),(844,1261030437330010132),(845,9076838537839242764438),(846,139102516584605),(847,12101532530699741241369),(848,80273342496875),(849,15053002578593220976646),(852,257506036793998641153001570312),(853,3481929),(854,3514697),(856,981897982156013608),(857,1026900988382969956),(858,1783483732595425356),(859,32039854985043497118449708),(860,954843394345042004),(862,864771401797632064),(864,12148162693),(865,126455112474729),(867,3514709),(869,3383639),(874,1134987379439861884),(875,963850593599782998),(876,83572547723273),(877,819735405523927094),(880,12147990675),(881,3481957),(886,3481959),(887,9335047913926496157736),(889,1396149423549374502),(890,163281637924902),(891,1612349146718330967),(892,10330568524684251570196),(893,1139527816666407069),(895,1035908187637710950),(896,684627416702812184),(897,1008886589873487968),(900,3911092592480805240836),(901,24093073512),(904,810728206269186100),(905,657604719426961424),(906,1387164214124421140),(907,3383679),(908,15643401971191922327581),(917,8560320698774942154901),(922,107598382910851808959569961),(928,2150079035656061487387155575750660),(933,544992733543440404),(938,1387164214594281513),(945,139104060448925),(949,1026940575633997924),(954,1878056573977665577),(961,10920940892388331913241),(964,9335047902374241239068),(969,711649014467035166),(976,3800484172986658979881),(979,16980345005),(980,1013428677710053533),(981,117660629770304),(982,3800484190578979160086),(983,1117012568181407864),(984,1139540463667945636),(985,1126035162209747122),(987,10773348927599706152964),(988,972877035583185029),(989,972895729159970963),(990,1860034478551121945),(991,138552827191382),(995,544992733677674518),(1002,1071986468787191953),(1007,8560329705973257527462),(1014,14647097629632178044934),(1025,9335065910730000933012),(1028,1044961021859897513),(1035,10330361342607443001351),(1039,138553900974177),(1040,138553498476640),(1042,14648255077280829849604),(1043,1026937271394050132),(1044,1013431976714764495),(1045,1116972980930379896),(1046,1026919679208005684),(1052,1603340298196131925),(1059,7121258456353955020901),(1065,16980418653),(1070,10921341743541493465096),(1073,227054990057503),(1074,6004316231099598000573751083728900),(1078,93091014645392451370721300),(1080,9335183005420965167254),(1082,1107989974220185750),(1083,3416421),(1084,1860038328989564950),(1086,28412966809682178847457288),(1087,108313439240333),(1088,1387155418501259289),(1090,423386198426705951),(1091,3383607),(1092,2547993),(1093,154485544902678),(1094,2287643980713353723924),(1095,3136194219649335025689),(1096,170427993677865),(1097,51509735019689016462887955931185856516),(1098,1135032458745421929),(1099,1396163717401862175),(1100,1387141674135953433),(1101,1387144422915022873),(1102,1067469668241670228),(1103,139104798736604),(1104,1139534415078531225),(1105,2531613),(1106,3800484194429417340950),(1108,136904768684247),(1109,3416405),(1110,1139538264443338948),(1111,227799103071321209012989624332),(1112,968378385771675798),(1113,3449173),(1114,981897982155816976),(1115,16577372308),(1116,3726481016211716120596),(1117,9150274193224595308596),(1118,16980418780),(1119,16980476083),(1120,16711876823),(1121,123709957972125),(1122,16711876791),(1123,138555109081185),(1124,89464348029142593159110694),(1125,14295670931),(1126,12953567401),(1127,26296424243129542303277076),(1128,136905708200149),(1129,1139528917520195737),(1130,105015844151461),(1131,3416373),(1132,16980345037),(1133,16980222109),(1134,2924885),(1135,1071983718196240553),(1136,9297843613625530097688),(1137,16980344941),(1138,8302007728899599098006),(1139,3383655),(1140,2941285),(1141,1139541563179573456),(1142,9335065933273479381197),(1143,123158188204128),(1144,139104999973021),(1145,968358042658701342),(1146,968374537145335958),(1147,12282405012),(1148,1139534415213011140),(1149,1139516820879220895),(1150,12953444519),(1151,9298230997419579277484),(1152,2531625),(1153,1108009767845454002),(1154,711652310518341665),(1155,125906363785389),(1156,1139534415213011077),(1157,100617461989524),(1158,2793801),(1159,1139531116677685405),(1160,7674768858908179153032),(1161,13134545706772720951337),(1162,116561185243190),(1163,1603336997244936233),(1164,1581239),(1165,1026926273861558336),(1166,136904768676053),(1167,1116971880478351369),(1168,1535745066797269000),(1169,810733700538114069),(1170,12101519014403300991001),(1171,999917878961578119),(1172,67102135271649454511538321),(1175,1026919676791791668),(1176,1026920776303419446),(1177,12282405028),(1178,9335052420825128099997),(1179,1261083214357930004),(1180,2924873),(1181,3726679181192994201625),(1182,12282404997),(1185,92368640614409),(1186,9335097462319832539309),(1187,4464580466589988864025),(1188,105564391350312),(1190,19647073881740212246355976),(1191,1265562078530797588),(1192,12101532540045589946385),(1193,981897982156111924),(1194,10330424401798990340103),(1195,1126004372998119578),(1196,819741999438700567),(1197,154484940767252),(1198,116561118240852),(1199,8560320698775009263749),(1200,138552692973652),(1201,10330415389651463372805),(1202,10920927384338228887560),(1203,936843839980814476),(1204,136904768675993),(1205,990912325216346260),(1207,1950092727203184662),(1208,12953510033),(1209,130857454641328),(1210,1337586683192967176),(1211,10920940892388331929625),(1212,1026918033095172228),(1213,262466865186095392525568417819),(1214,1062977070844739758),(1215,1026926829188194436),(1216,74357498236005667501957255),(1217,1540287703248265241),(1218,6715317487940734992405),(1219,1139534415280120004),(1220,123709823844559),(1221,16712122597),(1222,16711950551),(1224,12953567377),(1225,1581229),(1226,6896281739058667973788143892611076),(1227,136905708282069),(1228,14905446628855839596585),(1229,2040039),(1230,616563055420211393316076634262),(1231,1076465326785740958),(1233,9076811512942943658182),(1234,1013428127954141332),(1235,9076811514592278274246),(1236,1603338648727232548),(1237,9150553435095270719608),(1238,125356876406952),(1239,1107994922022486151),(1240,9150409318807683252344),(1241,3984965149812545060872),(1242,32040113316021720032788484),(1243,136905708282009),(1244,4464580466589988864008),(1245,136904768757913),(1246,1107986125592780823),(1247,1581215),(1248,2924825),(1250,1121524412534521910),(1251,123709958062287),(1252,1013428677844271263),(1253,123709555400911),(1254,1013430327178879133),(1255,16711999704),(1256,136904701649049),(1257,118757524684933),(1258,12953313425),(1260,32039854985043497454067756),(1261,127555160875089),(1262,1040435979809603759),(1263,138548666638360),(1264,9076667379610442629270),(1265,9076811516241478590614),(1266,12147826821),(1267,8523251546600475107475),(1268,16980590821),(1269,138552693170260),(1270,138550679904310),(1271,1108007568553459783),(1272,139101174407316),(1273,9076843046387410083975),(1274,1040437628137422984),(1275,118761551470745),(1276,15235195044),(1277,124806717800596),(1278,977398225181523992),(1279,1040457422433992870),(1280,12101532530699741241361),(1281,9335115473968623616156),(1282,1581105),(1283,116561924366485),(1285,136352327770232),(1286,1031423832416747653),(1287,1108016912255041711),(1288,1107986125795221654),(1289,1071984269764190384),(1290,30829305680793252013326340),(1292,6287809437951800097015480319098886),(1293,1040435979809628310),(1294,9335083949869669654692),(1295,12953567281),(1296,792725353370058887),(1297,12953395359),(1298,954848893111279751),(1299,1121500773102297223),(1300,136904298651801),(1301,1139534415280119956),(1302,138550545686580),(1303,136352395354232),(1304,136351723749440),(1305,9076870068535266418886),(1306,972894627433619589),(1307,118761551241349),(1308,972878135497531540),(1309,9297978755151536250903),(1310,1130533264211607716),(1312,1135032458745126981),(1313,125355601207437),(1314,1121500773102297238),(1315,16712007863),(1316,968391031027835033),(1317,1612345298226176038),(1318,1139536063003795624),(1319,76472970819332340091953300),(1320,12544240884268098887705),(1321,27808430103891370167140360),(1322,3579051193653321211912),(1323,126037194884609667079249988),(1324,229252201357332),(1325,16711868629),(1326,1139536064815734952),(1327,9335169515514951745656),(1328,954848886466486293),(1329,9076667379610442522774),(1331,2287643980713756401684),(1332,16980345019),(1333,13208337187766832390185),(1334,9150589481488032718968),(1335,1013430876867526809),(1336,981897982156210240),(1337,999917329071923353),(1338,1396163716931985415),(1339,106115154444447),(1340,8191327264457878585478),(1341,1261030437799796758),(1342,1396149973036556313),(1343,8560329705974398263431),(1344,8412706206641256898708),(1345,1026941675615199389),(1346,7969961827575153287318),(1347,9150553421901131186296),(1348,1026940575633998021),(1349,31434358953969869062979592),(1350,11216408561937858002960),(1351,9298127387684947132540),(1352,1396146124343336998),(1353,1387155418836803613),(1354,15385147564608570695757),(1355,32039855016569794759639046),(1356,1697874653382606856),(1357,4464580457792821968904),(1358,207261498900500),(1359,12101532530699875459097),(1360,1139531664151838868),(1361,1603340298196131876),(1362,108312969494662),(1363,1261030437799796756),(1364,130307430326404),(1365,1139546510713069736),(1366,8412417914134711181333),(1367,105015575683230),(1368,89464348029139843910148101),(1369,968378385771700374),(1370,76170185763930494244798588),(1371,257511174986999933356833144849),(1372,74356870862035935812698271),(1373,1603340298196131908),(1374,623989790068521253647528067228),(1375,932341890560434316),(1376,1040449725315408017),(1377,123158255108150),(1378,1044962122311065775),(1379,981902380337037398),(1380,106115154444463),(1381,13208337187766832275463),(1382,9297978721614351212598),(1383,117110270763165),(1384,139102986444959),(1385,89464348038150891455676424),(1386,2287643980713353723912),(1387,1396172513024851975),(1388,13208332683068297371689),(1389,2029313002488157380616),(1390,8301967182756440096913),(1391,1026939476591673476),(1392,2029285980340234665992),(1393,16980418747),(1396,139104999653550),(1397,12953534641),(1398,8412697201091873980564),(1399,10330469431197724491796),(1400,14610384314611744284750),(1401,936844940431990924),(1402,117110136520861),(1404,7895918079571503816727),(1405,936845489248256133),(1406,1013431976714690705),(1407,12544240884268098854917),(1408,136905708200089),(1409,16711868569),(1410,139102718173341),(1411,139105000005852),(1412,534854176681308411147693768848),(1413,138549739921448),(1414,972895729294188692),(1415,12101532542245754421256),(1416,89464348029142593159110664),(1418,9076870068535266394247),(1419,123156577591336),(1420,9076770979995400462489),(1421,126458804101254),(1422,74357424381469331006079110),(1423,972864940955279495),(1424,9076838537839242371207),(1425,118757524668551),(1426,1044961022799421613),(1427,129757876101284),(1428,1535784654316535844),(1429,8264843959344669401113),(1430,1697904892435685401),(1432,33249297426092078395867158),(1433,139104932896988),(1434,12953534609),(1435,1319612970976264268),(1436,139104060407987),(1437,99440826853087825235714116),(1438,1013430876867567764),(1439,1860047126223708230),(1440,869299743725363377),(1441,136904298897591),(1442,139104060448981),(1443,1139540463466348708),(1444,972878135497531528),(1445,1531279404817883156),(1447,3088695),(1448,170428664832022),(1449,120960776315013),(1450,108314043252870),(1452,123709822853201),(1453,12544222866020157857817),(1454,2287643980163866370068),(1455,20871848040),(1456,123709958094993),(1457,1387155418501259293),(1458,1040450275608412310),(1459,70126147164355531113824388),(1460,9335065929424987136153),(1461,27918278760),(1462,22885113957),(1463,1013431976446255249),(1464,22885113960),(1465,1108004270019043478),(1466,1121518367436087446),(1467,136905708183705),(1468,118761551667348),(1469,13245217146973293191193),(1470,170427993546777),(1471,136904768757973),(1472,8302007727800557535380),(1473,1108007568621101191),(1474,8191327264457945718919),(1475,16712007895),(1476,1121518367436087431),(1477,28412044404924499362005014),(1479,136904768757975),(1480,1139538264443338916),(1481,1008887686834339892),(1482,16711983320),(1483,9335165015764084760708),(1484,139104127328388),(1485,1261025489527685137),(1486,123709555335327),(1487,136904768659609),(1488,1603336998385786921),(1489,25233924137),(1490,1130525566757953671),(1491,1062977069368484009),(1492,206716307021865),(1494,28412966809700321191993352),(1495,129757876101316),(1496,16711876777),(1497,8296478579897978001513494773833757),(1498,9187469458837173674137),(1499,16712122537),(1500,9187523506980572004504),(1501,855784545857036423),(1502,16711868585),(1503,129757943029936),(1504,1062977070777794597),(1505,74357424408491479600316550),(1506,16711983287),(1507,7969961814377993674887),(1508,136903493345433),(1509,1108010315185176726),(1511,981901280825409620),(1512,981897982156128310),(1513,1040453574210543766),(1514,810733705034899477),(1515,1121531562716569813),(1516,139104932896980),(1517,1035947774888738918),(1518,8412399899736201928725),(1519,711647912471830561),(1520,139103590539433),(1521,981897982155882520),(1522,1396163717401862169),(1523,1860034479021023257),(1525,1121513418358202515),(1526,36573843105737397166587924),(1527,67706967165843196252233753),(1528,1139527816867717268),(1529,18858582120),(1530,4464580457792821968916),(1531,36573843357940076079423508),(1532,105015642783903),(1533,10331000939517107707912),(1534,981897982155915292),(1535,136904298913975),(1536,6678405983748827086872),(1537,106115691372716),(1538,1108009765966405810),(1539,1031424932129742981),(1540,1387199400644091929),(1541,123157382897716),(1542,8264965591174996852832),(1543,10330361346455935025169),(1544,1842018978516606982),(1545,7969961814377993781383),(1546,8302039248048468779060),(1547,123709958095055),(1548,762659319474357767117593583620),(1549,544992183451983894),(1550,12281798720),(1551,12281913451),(1552,9150287705672744869909),(1553,138555109081153),(1554,8264843990133075779605),(1555,5829873772402676318229),(1556,7822243731756700311687),(1557,9076843046387410395302),(1558,9150598491985956544632),(1559,123709823844497),(1560,9150598493085333971064),(1561,42041399433793420664086957580448079878),(1562,1067476821644902605),(1564,9150337241971252297848),(1565,1139536614907035805),(1566,121510263562372),(1567,9297920205609078169724),(1568,99516809453721),(1569,123157517148214),(1570,262470492295739762519723646982),(1571,9113736533434378395812),(1572,136904298537113),(1573,74962182511230070920511590),(1574,8449563661043385049253),(1576,136351723790456),(1577,1121522215525195945),(1578,1139547607070482496),(1579,123157382438964),(1580,9335065932723052249140),(1581,1139548160047718559),(1582,1261021641035644935),(1584,1396163717603188761),(1585,9076694401208206639236),(1586,1035927981732978822),(1587,15033958525),(1588,574473093641755076055350427813),(1589,9335169517714511872120),(1591,1121520017173250201),(1592,9187487472685860446360),(1593,16980566245),(1594,12953419935),(1595,16846364841),(1596,3984960646211910934569),(1597,3800484172986658922516),(1598,16980582629),(1600,16980123741),(1601,139103321989277),(1602,136904230879328),(1604,12101532540045590077457),(1605,136904834859108),(1606,139101174407327),(1607,1139547607807819828),(1609,1026926824623685648),(1611,9076622340864584360083),(1612,16980345006),(1613,1391626030229389320),(1615,139103724937428),(1616,136352394838046),(1617,136352394838070),(1618,139101174407336),(1619,16980123829),(1621,8412724196295184293984),(1622,11474338740137988890665),(1624,139103590424753),(1625,9335065932723052347456),(1626,1139538263033880752),(1627,131407143190700),(1628,1261043631469527057),(1629,626467786099290693377662312476),(1630,9335160514364219031735),(1631,3800484176835083935785),(1632,3800484178484351377449),(1633,13134568225872583925796),(1635,74357498236005666696650924),(1636,76473819464163364680687788),(1638,262462935623810849065494691844),(1639,139103590645933),(1640,1265559328208117785),(1641,1387141674136084521),(1642,10920940892388331929607),(1643,1040453574143295638),(1644,139104932864213),(1645,1612349146651205719),(1646,9335079445719279796381),(1648,128463605808585524549951529),(1651,136354475212865),(1652,154485075001366),(1653,702645111263600673),(1654,131405532577964),(1655,6198808653876867432469),(1657,8486204919017993052181),(1658,125355600846953),(1659,116562259910788),(1660,1139534415481471135),(1661,6752323566082126479384),(1662,139102986289324),(1663,126459139006569),(1664,65894058146376852752597022),(1665,16980402396),(1666,1878056573507805204),(1667,31435797791000419153158164),(1668,139104060408027),(1669,139104060350621),(1670,9335065932723455115348),(1671,1139534415614607388),(1672,125358352932996),(1673,1022569303526504009374862876676),(1674,89464347867006408698503176),(1675,1031444175731146949),(1679,1261043631469543441),(1680,139103322153113),(1681,32038784961280736659415046),(1682,76472970819351584565723268),(1684,1387164214124322821),(1685,2029313002487754702868),(1687,1071986468653228208),(1688,2213848002167532888084),(1689,2213847997219260776468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676430,get4 s2676430 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676430 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6405e811102a1 0x18b647d88f717de 0x1bc39d81c302a9 0x4542c585a50846) (w 0x15e431687fb0332 0x1c3c32185c9058e 0xb4183875b0b8e 0x1f3410c84ab097a)) (q (w 0x2134655869d0ef6 0x21540608601101e 0x3dc1784199807a 0x213c1ce835a8433) (w 0x169408a85470822 0x2b242c787fb0b42 0x110c0fe85ad04ca 0xb410c875b00de))) (q (q (w 0x16c42d985d3097a 0x32c457188bd0a8a 0x15c434e877b13d2 0x21543e6819911de) (w 0x1f1a0ccc0c1007a 0xc1e08f82198696 0x66406084b314b9 0x7a41c385048183)) (q (w 0x12cc45e80c08b5b 0x26f452540c18332 0xe7436588e708a2 0x172614880c08333) (w 0x18b601e885511de 0x1b3e25584bd0059 0x2d120d2c4b30349 0x70c5cd46d18aee)))) (q (q (q (w 0x1ed626988848dd3 0x1604409870b19b5 0x109417485a50a9e 0x14fc0d28a710aee) (w 0x1e9c67e82b91022 0x103a385c6010966 0x2d4c69243af875e 0x237c40947f58966)) (q (w 0x1e4418389830fe6 0x1b2c26e840b080a 0x1d4c60b85c70e0a 0x204429f84b31a42) (w 0x5ac0b3817e880b 0x67c1c383810076 0x21dc2f985010346 0x1b344528b310ca6))) (q (q (w 0x260c08881b10da6 0x101201dc39d09a6 0x1eba0b3c70b0c02 0xea0b5c1a50da2) (w 0x219c1ce8b310b06 0x1e1443585330a9e 0x59c0b5403b8222 0x5ae060862d0b92)) (q (w 0xe7445283d70161 0xae42d3854f10ce 0x4440dd8c990506 0x102c3d18d210eca) (w 0x12cc11a84c709ba 0x1fbc20f881910be 0x59c0b584b3182e 0x2c6060862d0b92))))) (q (q (q (q (w 0x131c26e803b0f45 0x17c459f403b8eca 0x5fe0aa887d0c76 0x16942b4803b182d) (w 0x33f415c858f0b4e 0x2c434e87a71142 0x3040b3885f0966 0x18b40b5841f0b92)) (q (w 0x30431684b30a92 0xe7408a80968077 0x11ac4c440b18422 0x59e05b81008183) (w 0x24643fd80611909 0x21443e68a4d0fca 0xb02030c361109a 0xec030816b8ab2))) (q (q (w 0x1bc40c34061807a 0x273c3f2884f01be 0x1f3401d846d0d0e 0x84442740df807a) (w 0x1f940f3899b0606 0x71456a419f8f9a 0x1bc0cf869d0ef6 0xd0406f875b022a)) (q (w 0x203c426803b0f9a 0x17c4228419f807a 0x1a3c376839d19b6 0x32140d1c6910c42) (w 0x1d6c08a803b17ca 0x67a0d2c341007a 0x5ae01d806102d6 0x18ac22580bd0e29)))) (q (q (q (w 0x140c4d986e706fa 0xf41ce85ef0ad2 0x153465e419f80de 0x16f43f2819f109e) (w 0x5b43e68bc90eb6 0xec426816b0ff6 0xe740bf419f807a 0x28440e2884f020e)) (q (w 0x291c67e877b0a9a 0x1bc0cf869d0f4e 0x16f43e68bc90eb6 0xec0b587fb02da) (w 0x18601e8061101e 0x1f343f28bb3109d 0x11b41308687139e 0x1be20b5c7230e42))) (q (q (w 0x1f940f380cd12b6 0x25a03cc7cd00f2 0xe7410381d90412 0x2edc42785ab0b5e) (w 0x15442ac82cd1762 0x5ac3ad811500f2 0x1834561880f109a 0xec2e285db101e)) (q (w 0x98406f4079807a 0xd8a06fc1a50076 0x19d20b5c1c503ce 0x5ac3f288c505aa) (w 0x2f243e6875b00de 0x1e406f87fb02da 0x12fc3bd884d0076 0xec63e8061007a)))))) (q (q (q (q (q (w 0xf429a8c8480c3 0x2132030c0610076 0xec01e806118fa 0x1d4c5e487f2807b) (w 0x1e6376830480c3 0x2f5a06fc211030e 0x12cc2a98b070b56 0x67e68b898682ff)) (q (w 0xee01d8cd90079 0x1fdc41a805b0fc1 0x16ac2de85b91556 0x10bc3e4883b1066) (w 0x26fc3ca403d8076 0x844376830500b7 0x20cc3e48835030e 0x266c48a803b085e))) (q (q (w 0xec41885ff1076 0xec418895d085e 0x47c45241a5885e 0x288c0ec87950412) (w 0x20d42d584cb18aa 0xd841668551176e 0x6940b687f70ab2 0x20cc41885ff1076)) (q (w 0x20c44ae803b085e 0x30ca0d2c42f0076 0x224417382e314ea 0x1f820ecc42f03ce) (w 0xc1c3ca81d9149a 0x1c3c31586690f92 0x20ec29f81a50b8e 0x245401d842f1066)))) (q (q (q (w 0x202a0ecc03b085e 0x20ec0ec82078c02 0x1e520ecc03b085e 0xa4440542619446) (w 0x764217803b0c02 0x766217803b1076 0x2c4181c99b1069 0xec21785430eae)) (q (w 0x1714419803d136e 0xf601d842f0f92 0x7621b1c11515a9 0x245401ec1a5007a) (w 0x2eb21ebc42f0076 0x2d641ad440589a6 0x21c0c9450390fa 0x341c39b80bd16c2))) (q (q (w 0x1ae42818367039e 0x11d40838137027a 0x824202879517f2 0x9642a1839d091a) (w 0x5ac3bb8d0f1932 0xf5c40587c900de 0xf43fb8a290eae 0x10bc01d8833034a)) (q (w 0x153465d419383b2 0x5ac2728193106a 0xf5c40587c900de 0xf43fb8a290eae) (w 0xec41981d9034a 0x266c0814193885e 0x28a40c987e119ba 0x10bc01d803d0fee))))) (q (q (q (q (w 0x202a01ec1d9034a 0x4540d1829116a2 0x5b462487f70eae 0xec2178551106a) (w 0xf4217803b1066 0x2c201ec1a503b2 0x2f6401e40b18a7a 0x20c42ff883b0207)) (q (w 0x147a0c9c42f0076 0x15145d1870511ce 0x10bc3e48211073a 0x327c41a89150076) (w 0x10bc01d883b007a 0x10bc01d883b040e 0x40e01d81028347 0x34245e741a38346))) (q (q (w 0xba42d4841f1a1a 0x10bc2b88555059a 0xec0d18193007a 0x64e01d842f040e) (w 0xf40c98bd91075 0x19ca01dc03b085e 0x71c3af403d868e 0x1b468a41938efe)) (q (w 0x69615f82648347 0x46641281190239 0x143a08ec33305c9 0x1fa20ecc3e907ca) (w 0x124c19342078a72 0xc9e2598548857f 0x255a1b3c1b102a9 0xe4428a43d7869e)))) (q (q (q (w 0x75439343e98402 0xe0c1504475839a 0x2832249c1e70a86 0x44350450381fe) (w 0x30722a4c00f0016 0x15364c688510c06 0x21aa2a8ca990b8d 0x28ca2a6c54d183e)) (q (w 0x12dc2a445c98b16 0x15344224549894e 0x23a4551454d9002 0x157c29b81e70a36) (w 0x18362fd88308abf 0x82c3a0462d907a 0x149c02a822e8ceb 0x129c27940558a52))) (q (q (w 0x1b360878bf48d43 0x2032368c03b105d 0x129c2f546d38076 0x70c2a8470b8ba6) (w 0x73c0dd87288e43 0x1e440dc87328e47 0x15142a847418e46 0x207621787e29003)) (q (w 0x40451548238fc2 0x305a43dc45d1212 0xe0c280488389b2 0x228620385a4910b) (w 0x11e2453c4db09e9 0x1bc2a848df90ee 0x23ee64f86c291d3 0x1f2c42485411081))))))) (q (q (q (q (q (q (w 0x24ae2e18b188a83 0x24b6563842f179d 0x1fe082807f02c9 0xbf2082c5bf08a5) (w 0x272c005493f969e 0x2c24099812900fe 0x129c25d84b708ca 0xffc00783ac80ff)) (q (w 0x1c3c1a5896e9283 0x2f445d188f30422 0x31ac00586b117b6 0x23ce08384a7096e) (w 0x26245378425179d 0x252e23284f309aa 0x15c450083830ed5 0x17bc0ed86b1116a))) (q (q (w 0x26242e3870d0d5a 0x23ec67a49578822 0x10943d748fb92ae 0x26245378b0311f6) (w 0x252c23284f309aa 0x255e212895291f7 0x23ea03fc07f11f5 0x23ee21c8465185e)) (q (w 0x29e422985bf11e5 0x2ec007801106f2 0x12dc232842109da 0xca444944ed894e) (w 0xbfc172820f022e 0x7940f381df05fa 0x1c3c54e86690c56 0x151406d834b0b8e)))) (q (q (q (w 0x1ac45e88bfd0f26 0x152400780110016 0x13dc4e484d918d6 0x12dc58184651232) (w 0x1fa479c4a70976 0x10e4581891909da 0x136462c44ed91f6 0x23ec27684f711e6)) (q (w 0x2dbc03f44ed88ca 0x11942598d0d09b2 0xddc47c407f89da 0x2ec5e7800f0022) (w 0x34844a540bb884e 0x1fe65284ed00fe 0x1a82276c42514dd 0xa4403f46a189aa))) (q (q (w 0x23ce26d814480ff 0x231a47dc5ab08b1 0xe44ca494b8076 0x256e57f815102ae) (w 0x257668b84b10889 0x257a4b6c33719a5 0x1c224b7c20113f6 0x55c21d80390036)) (q (w 0x3f459e401b82a2 0x263e1bc8452930f 0x1fda4cac6010d79 0x26de3fc89a1885e) (w 0x2cc2fd803b1079 0x23142378831028e 0x270e5e589f2937b 0xacc0368369047d))))) (q (q (q (q (w 0x275e16d8aea86d3 0x31c24f9c67d0ea9 0x27ee4de844f09ca 0x18742c184350789) (w 0x16b421b8cdb0702 0x198443b88e71226 0x33321c0c5430cc6 0x18ac3aa861d886e)) (q (w 0x26cc66183870dce 0x84c0f3839d0a86 0xe1e037848d041a 0x21dc4f985ad0c39) (w 0x160466d86eb11ce 0x10ac1c385690b4a 0x8fc15482b30e6e 0x1234109820d0702))) (q (q (w 0x150c037883703ce 0x4dc0fd86b88427 0xc2c1878bf9027a 0x774499438185aa) (w 0x26f43ab806f0476 0x19942de83810412 0xe041048a4b0de2 0x336a1c0c5430b7a)) (q (w 0x18ec47381990be2 0xe043bb81c517f6 0x1e5410987e105aa 0xe7448c880b080a) (w 0x16f4037899b106a 0x20c44de87571066 0x5b43e4419993f6 0x235c44d41998332)))) (q (q (q (w 0x84e0668aef0c7a 0x2d9a1c0c03b0fc5 0x15c459343878aa6 0x29cc58d8458880b) (w 0x16b623085c3026a 0xfe61fc839b076d 0x171a064c0c90fd9 0x17fc415453b8a76)) (q (w 0x187606a84928be3 0x1fb633e8ce10d05 0x13ca226c4b50899 0x1294279489b87ce) (w 0x303a4d9c4d51227 0x12d44c349f3839e 0x10ec2448478930f 0x119409788e488f3))) (q (q (w 0x27ee22f844891cb 0xdd20aec06f02b9 0x1112504c36f11aa 0x12d42224a1788ba) (w 0x1136235844c9467 0x2e0a050c4dd0141 0x13545c14a3f89b2 0x29ce217883a94cb)) (q (w 0x21ca53ac03b1845 0x3cc36b4a998076 0x4c436b4aa381c6 0x14342244ad5824e) (w 0x21dc4d4450d96f2 0x17261d285c89353 0x96413b827d12f9 0x2b9626f845692fb)))))) (q (q (q (q (q (w 0x25e108839d012d 0x17410b8ce902a9 0xd401889fa82ab 0x278416d82648063) (w 0xb9c0878688842f 0x102c22a4689819a 0x1bc5694407880e 0x16fc1d289a293c3)) (q (w 0x2b4e25880b89347 0xc02573c5450f05 0x2eba57bc211195a 0x115a57fc405189a) (w 0x12b42234b0989aa 0x1fb63f687549627 0x29e2226c0f10899 0x18941824b1989b6))) (q (q (w 0xe743ec82110a7a 0x18964628806860b 0x8442468b9510c1 0x1f642e685b910d2) (w 0x15c072864f187e 0x3364237816302be 0x3124182464f8872 0x193c434812b0f4a)) (q (w 0x2c0c2e6884b0b72 0x3d407286d508de 0xc143d2412b99b2 0xddc56f81250aae) (w 0x193c22488691646 0x201c51b85b90256 0x23144dd85cd1096 0x4962378cd91606)))) (q (q (q (w 0x4ae2b985550b51 0x254a182c38d1701 0x13cc20f85b9894a 0x11bc5698c1518de) (w 0x1f84581881c8c9f 0x10844a9464f8c9e 0x17f43ee481d884e 0x2cbe2a989ba9637)) (q (w 0x1f6a59ec03b0fe1 0x2c0c3f188c501be 0x1f9c23789d10fd2 0x1e3462487c1165e) (w 0x1bc52a464f8c9e 0x1f743278c5693a3 0x2d3e2148cb4969b 0x2d4659e8bbd0fc5))) (q (q (w 0x2f4c09f8139131d 0x1f04037892096af 0x2f64497492196a2 0x71c3f8892116b6) (w 0x1dbc0a38bd50872 0x2d6600381009243 0x16ec49088d10fc1 0x2b7a468cb3d0fc6)) (q (w 0x2c043a7492182ce 0x2cf43f185bb11a2 0x2d4c5548d0a91a3 0x117c25f84451553) (w 0x2d9e5ec87f09603 0x111448e85091a15 0x1fc45b3845f097e 0x14264688b3d0fc6))))) (q (q (q (q (w 0x1754468caeb06e9 0x21dc44285690bd2 0x10643978c890d4e 0x266c3f4853d0fba) (w 0x24bc3f88b510f82 0x2cf43f1845f0fc2 0x142630185090fce 0x1f9e29e8b7b0a3d)) (q (w 0x1f8c2dd85090b99 0x2e44a94509967a 0x24be35089cb18b2 0x208a4abc41f12ad) (w 0x14243f28439131a 0x208c66c87e09047 0x14263f885090fca 0x13cc27c84d512ad))) (q (q (w 0x2c448c87da9047 0x193c3a785590f82 0x2cf64c687e30fd2 0x1f040588a470fb5) (w 0x26343f18b3d0522 0x193e3f4864f0e9e 0x278a3f4c3811459 0x16e259ec5c30282)) (q (w 0x117441189cb15a6 0x208e1d083ba8b73 0x2d462cf82bd0b25 0x1422327c99b0c9d) (w 0x1fbc32787e50bf6 0x275e4eb836c8c9f 0x2554089820f19d1 0x2b6656c870892ab)))) (q (q (q (w 0x14825a8cb510b51 0x16e43f24521872e 0x25764ae89528b73 0x129458480b7088d) (w 0x29fc0fc871112ba 0x16fc27d89a30f82 0x1174103882d0a8a 0x16fc2e441f98a66)) (q (w 0x1c462b98bae8b93 0x7e43f2495d9a2e 0x170c22d41f98bfe 0x17430a4a7f8282) (w 0x1184229405d80ca 0x15c457f87c096cf 0x2dbe103882d0a8a 0x2c6a5b3c5bf16cd))) (q (q (w 0x117c2294b1b8c9e 0x18dc56b4b798b76 0x2e0630087ee95af 0x17225c6c5ff0fdd) (w 0x255c27845c98a8e 0x2d961d48b649737 0x170c16e813b061d 0x1f5616887d49757)) (q (w 0x28d2515ca2b1459 0x193c5a64a3581ea 0x17fc2dc464f8fde 0x171458d45b98c9e) (w 0x3ec07445098a12 0x2dd405b837881d3 0x2e3207dcb791712 0x302c3f7464f8a12)))))))) (q (q (q (q (q (q (q (w 0x28ac5a6c5091637 0x55a515c5090fde 0xb2c3974b758c82 0x1bc3e0833b00d6) (w 0x1e340d88b7500ae 0xfbc080800d1632 0xf1c05e803307ca 0x28b2019c74f0302)) (q (w 0x1fbc2dc803311f2 0xce5a68a2b0a12 0x7e4019870d0b8d 0x1d8a019c5090fde) (w 0x1dbc5a688f907da 0x14243f78a2d0066 0x1cbc40e89108067 0x12c3c68bf50372))) (q (q (w 0x1d3c0748045027e 0xf2c05e81f90b72 0x21ec516404b820e 0x14243f785b90096) (w 0x302c5158033016e 0x2d62019c5090fde 0x13644a9404b801a 0x12cc5cd40b789aa)) (q (w 0x1fc2074c5f90fe2 0x2dc2fc80e90e16 0x1fbc019864f0fca 0x117458d40338a12) (w 0x18e2019c03308be 0x2de22f8b5301f6 0x3a636e862b16c5 0xe4a07dc9fd088d)))) (q (q (q (w 0x1de2017c02f07de 0x1f8c0fcc759019a 0xfb626b817c8597 0x426084810d0c29) (w 0x43625183c10941 0x16dc18e89e711ed 0xc7616a84fb0b82 0xc74114890704c9)) (q (w 0xfbc16a8c9687df 0x7f417a44a18b82 0x16e667388188947 0x12842518a0f04c9) (w 0x170418e83ef0a52 0x283218ec2d509f6 0x143a1f7c2010e56 0x15c466485eb187a))) (q (q (w 0x128627d89450b82 0x1b54327c5f91055 0x13ec1f784a08e5f 0x1cac25144a185aa) (w 0x1dbe16a84fb03fa 0x170411689af0fbd 0x193a3efc2d509f6 0x1f7c3f2c6d5148e)) (q (w 0x13ec1f784a1063a 0x301418943ef85aa 0xb5429283ab00a6 0x13ec5628b2504ca) (w 0x1cba029c58b0b82 0xdda189c22d0402 0xc4a1d5c51312be 0x8b41d58571148e))))) (q (q (q (q (w 0x13ec18e80530a5a 0x2a9428785c107de 0x14c296822d0756 0x17041f7831d09f6) (w 0xde410083aa80a7 0x13ec2948527045a 0x14c2e083ef063a 0x7f466487e480a7)) (q (w 0x16dc18e83ab0402 0xc4e2e084fb05aa 0xeae2e083a91301 0xddc1c7858b0015) (w 0x8042b887e487df 0x240c1f785130a1e 0x149c114876f04ca 0xc7416a85c10a5a))) (q (q (w 0x13ec02983ab0626 0x2c4818cc68453 0xde41008513071e 0xc7416a85c10ede) (w 0xe9427d83ab0626 0x14e2a380530452 0x300a114c1fd0af9 0x6ec3b44313920e)) (q (w 0xe3e2178758863b 0x10bc3e543ef8eae 0x2872292c7c90943 0x6fc3cc457d83fa) (w 0x10bc424472f8e76 0xf3a3efc83b0edf 0x1ac23f2c0e501ea 0x110240ec4a50962)))) (q (q (q (w 0x188c2024441819a 0x2d22311c571175e 0x12c43d7487b88de 0x12cc3674911894a) (w 0x251609a8ad48d9f 0x2d824a9c4db1679 0x3fc4b749818976 0x26be2de8a6292df)) (q (w 0x2ae24f3c4691465 0x14fc5874a0f8b86 0x2ee21080ba943b 0x304a515c5bf16ad) (w 0x15c457f4a338262 0x278629e89e094c7 0x25a552c2b3156d 0x44c0aa40978a7a))) (q (q (w 0x2ade29c886882ab 0x1fc63b380d50fe1 0x5de2eb817707ad 0x168c294829900a9) (w 0xa6625484f480ab 0x1f621ebc53917b5 0x17e455b45a38a8a 0x2ae61668cf4956f)) (q (w 0x24ae1bc892b0db5 0x2b56420842f1065 0x202a57fc4bb0335 0x2a4411c47ab8f56) (w 0x226619c88989523 0x2d1a18bc31705fd 0x33dc02a4b0f8ae2 0x13ec2df820103ee)))))) (q (q (q (q (q (w 0x1562a38baf164e 0x54a58dc553171d 0x2722031c06301a6 0x2c6244dc4db1136) (w 0x239423281630092 0x273405d4b19825e 0x210a05dc4bb09f2 0x2e945e14b3d8076)) (q (w 0x20a25a4c5ab078e 0x305c5ed482989b2 0x13d425784bb084a 0x236c5ed4b578976) (w 0x2cf45ab84d909aa 0x12f425583d696af 0x2e9c2d08403099a 0xb3467f85330ae2))) (q (q (w 0x10bc42543d78d86 0x11945acc83d099b 0x135c4894b7588d6 0x2de62348bb09227) (w 0x13da4e7c9cf10d1 0x208a5c4c4f307ce 0xfe435a870900ba 0x1e92411c4310866)) (q (w 0x2de45ac49af935e 0x1d125bcc98d0fb2 0x150c5884b8d80d6 0x2e6e0e287869623) (w 0x13325d2c4b509e5 0x496092883d131a 0x133603481cf0d51 0x1d9c058898d1095)))) (q (q (q (w 0x4964e78b79024a 0x273e231846916b1 0x4964e78625024a 0x26ba312c42b0f51) (w 0x121a3d4c1070222 0x1d120bac1750952 0x17fc42b49af83a2 0x2de62ff8872939f)) (q (w 0x38c36a4ba790ae 0x24644034bad81e6 0x2ef65ba815e9767 0x8ac295804f054d) (w 0x1a1c439404f8a8e 0x10bc4fb883c8457 0x27dc5ba89ce93ef 0x8ae217883d0456))) (q (q (w 0x27de1718d2305cd 0x2f0e03b80710da9 0x2f2e09981290da9 0x28d45e5822b1095) (w 0x11ac07b815f02ca 0x1a1c5bc422b90ae 0x1eec61f422b8456 0x20f4217884b02ca)) (q (w 0x11944e74a358456 0x10bc4258a3516f3 0x21ca51ac22b107a 0x212c51a8bcd9606) (w 0x28d6115883d085e 0x2a5e2188433152d 0x58c2328467174d 0x3cc0718bcb187e))))) (q (q (q (q (w 0x20f4217884b146a 0x2a5c21d4a358456 0x17dc1fd83bc952f 0x1e9454b834b082a) (w 0x1d1445587170d5a 0x1c3440384c709b6 0x2f0c05e87070e0a 0x171c02b8bc7124e)) (q (w 0x215c232816302be 0x28d42d1886f0bfe 0x212c0998037001a 0xfee115883d085e) (w 0x11943c3849710ad 0x212c0ad816301de 0x1056115883d085e 0x219247ac2d511e9))) (q (q (w 0xe141d188658422 0x19c450083bd0706 0x6821d1c6b50cb2 0xe8c1fe80a5030a) (w 0x12440d98095077a 0x131c1a58787093a 0x57c49387a501de 0x199432986350d5a)) (q (w 0x1c3c386846511ca 0x201c2ff85c710ae 0x124023874511ea 0x122420a80571786) (w 0x1f6416f886f07f6 0xdc0068a350b46 0x20f4217884b0266 0x41c10c40958456)))) (q (q (q (w 0x215c4df8bbd0f4a 0x28d42d185ff003a 0x57a052c095175a 0x294403813516f2) (w 0x10bc4258095175a 0x212c5e6822b107a 0x256115883d085e 0x208a052c38d0451)) (q (w 0x1b1c1ec843b07ba 0x1b7c37288e70d5a 0xf8c38441858706 0x20320d0c3830876) (w 0x211438441b38bfa 0xe6c5bd851a8433 0x862114c5430b06 0x150c42281850ad6))) (q (q (w 0x140210cc3830452 0xf6449283f70cd6 0x21dc33386ab0ace 0x18f431f849d0922) (w 0x20340e2815714a6 0x150c27f884b149a 0x18743f1806f0706 0x26fc3cb4229846a)) (q (w 0x7140d8880d0457 0xe0c114849f14a6 0x26b4468422980de 0xe2c10c43a389fe) (w 0xe0c49283a10a86 0x9b431880848433 0xf143328ab1154a 0x10ec21880230936))))))) (q (q (q (q (q (q (w 0x1b940c286c703d2 0x24941fb82190dce 0x1bc1c1854307b2 0x21144cd88430302) (w 0x8e21c814708e6 0x10cc31b8ad90245 0x55c0a9838b0376 0x190c43b8a9511ce)) (q (w 0x8c35786a70d4a 0x150c422899b1086 0x10e40a3847300de 0x8c1d1880c8047) (w 0x8e11a861d0fc6 0x13fc0118cdd1095 0x51c238861d0fc6 0x1de2011c2350872))) (q (q (w 0x1c22011c0230452 0x25541fb80858716 0x21dc35583d9124a 0x294c31e863f093a) (w 0xe0c2a181c502ae 0x177421d412380de 0x2f411a8846830b 0x33c3bc80d50fc6)) (q (w 0x76c5634219901a 0x12ec61742299312 0x27cc0e287390ef2 0x20fc037802302ae) (w 0x13fc30e87e3056a 0x9b62fe884b0c86 0x2f40678a4f0ef1 0x8d42fe884b04da)))) (q (q (q (w 0x18743f182b5107e 0x293c41f426d89fe 0x33c3f18779056a 0x13fc11a80bd01aa) (w 0x23c42e982288717 0x212c25d838b0046 0x33e4244822887bb 0x6c445587970876)) (q (w 0x21245d485510e0e 0x1bc1c185430a16 0x20fc1ee8779046a 0x8c30e87e3056a) (w 0x8a627f884b0716 0x1fe42e388c51091 0x203413681230e1e 0x20fc1ee87790452))) (q (q (w 0x212c1c58023056a 0x1f8c2a184ff108a 0x1b9c0c240238c3a 0xe0c2a1826d0d92) (w 0x8d41d141238046 0x48c406861d0fc6 0x150c2b580848247 0xf6449283f70082)) (q (w 0x86413686af0dce 0x1060118383108a 0x2161d0856b1889 0x1aa20c2cc110d45) (w 0x1aec20e81cf0566 0x614021856b0cda 0x249421883f7010a 0xad435786e707b2))))) (q (q (q (q (w 0x48c10c804104da 0x1bc30e87e30046 0xe0c2a184ff108a 0x9fc1f9857e8047) (w 0x21616481a48083 0x2e02091c08b12cd 0xbc14041858a12 0x61448c87dc805f)) (q (w 0xe04232892e830b 0xcec3f741a5969a 0x11c11942198a12 0x8ce03283be8453) (w 0x1e32136c4f51699 0x19a413684db16fa 0x1f6c5a685c70e1e 0x1fa428487ef030a))) (q (q (w 0x2d32136c5090fde 0x9b44ab8a2d0e16 0x9b628487ef169a 0x1fba095c4250255) (w 0x28b2164c5090fd2 0x4ac164803314c6 0x20b42a287c1059a 0x1fbc5a68219040e)) (q (w 0x3172019c26d0a12 0x81e54b812b8226 0x1c3c38386431156 0xfd44918b6f0b8e) (w 0x1fac62c84bb096e 0x12240c287db169a 0x14243f787e10066 0x61628487ef145a)))) (q (q (q (w 0xcc0c284b31459 0xce5a685090fde 0xcc3a781a51459 0x2a6a019c5090fde) (w 0x98a0c2c06b0372 0x175c19141a58812 0x19a43328a908433 0x24fc2e3420b8416)) (q (w 0x9b6253843c84c7 0xb2c06d8d21105d 0x98a164c77905be 0x151442182cb8422) (w 0x2d141b88623067a 0x1fe42b88cb1117a 0xe0c41743239232 0x15a439a837d0896))) (q (q (w 0x2f416484bb0ec6 0x1c1c31588770e2a 0x21042a08ba90e1e 0xa442e287cb0646) (w 0xc8e65380328593 0x203441f884b0592 0xb2630085ff0bf2 0xcee25384b7158d)) (q (w 0x2ad2011c023105d 0xc4c1b743819196 0x9dc53b87a48717 0x1e1c1c5820517ee) (w 0x2543b385a3159e 0x1b0447b80bd1266 0x21821c5c80705aa 0xc4c43484cb114a)))))) (q (q (q (q (q (w 0x23dc1c08a27045a 0x215c16a87a90412 0x2543b38873024a 0xc2c5a08374845b) (w 0xe2c43985bd045a 0x215a116c80705aa 0xbcc15a8035134a 0x50c54783810a06)) (q (w 0x212c16a80950ece 0x97422e88568617 0x23dc1898381056a 0x170c1858ab3061e) (w 0x201c16a822d1096 0x8b604a87670fb2 0x1be212ec45d139d 0x974425830b97e6))) (q (q (w 0x97605e80950ece 0x2ea4387866513c1 0xbbc0ee81fd10c2 0xe2e04a876706a2) (w 0xe2c3d2810f17d9 0x2d9443480950ece 0x1e1c12e830b1096 0x1d9c05e80fd0702)) (q (w 0x2fcc34c430b812a 0x2f418581070717 0x1d9c3ec822d05e2 0xad2185c5a3012a) (w 0x2b9442b800f014a 0x2dcc3d2835109b6 0x2e0c1c58107021e 0x2543b380bd04ba)))) (q (q (q (w 0x136c4f140a5889e 0xbdc0fe82b510ae 0x113c04a876706a2 0x6c45f98a7a84bb) (w 0x4fc12e438b821e 0x1d9c052838b0f4a 0x261c4e740a5812a 0x1f1a052c0a50f0e)) (q (w 0x1d9c052884b022a 0x212a052c33d012a 0x41c08a87a504ba 0x2543b382ff14fa) (w 0x2941c08b5f067a 0x1f6418585af0b6a 0x2961b7822d0b46 0x8b65328a3f001d))) (q (q (w 0x2c9212ec9bf0f49 0x1d12185c4fb0a8e 0x11744d9438b85a2 0xc661a383188747) (w 0x25aa1ecc4971079 0x4cc5b243dd895a 0x1bcc034867687c7 0x8ec2ae826f1122)) (q (w 0x1e8413a8cad0fda 0x8440f3853718f2 0x9be2fd883e80d3 0x2864173814b0475) (w 0x44c33486650c56 0x306c38783470216 0x52e10885c704c6 0xa5a0bac4d702e9))))) (q (q (q (q (w 0xa342c282150512 0xa2c12b42898692 0x95e18082ff062e 0x15fa142c9d70509) (w 0x334682428d87e2 0xfee2fc8b58852f 0x1dda1fec0d51539 0xc2220ac779085e)) (q (w 0x2b220ec047008a 0x32c42d4443d85a2 0x292225c5470ae2 0x1d9a052cb590522) (w 0x12643bb4473812a 0x17fc4104499892a 0x140601d82c8895b 0x2102281c03b107d))) (q (q (w 0x243421d45098076 0x15064de87568a37 0x1a82241c4830bb1 0x49442b455d88c6) (w 0x15fe217883e8acf 0x237a213c42709f1 0x55c529863d0912 0x168e4ce80328b0b)) (q (w 0x16d6408861d1015 0x1df21a9c35313b9 0x187443045d78c3a 0x177615a80328bb3) (w 0x159a318c03b10ad 0x194e01d86358bfa 0x1d4a2ebc5d70e8d 0x66441745b58b6a)))) (q (q (q (w 0x12e4254800a8333 0xd161a283688953 0x79c38c86e3122d 0x19b62fe812486d3) (w 0x19c62c583a50a55 0xbd616c80eb05e9 0x922150c1e70541 0x111234cc221056e)) (q (w 0xe7c22846a388be 0x26343ad41218242 0x15fe2bf8830873f 0x1a9664489a90d4d) (w 0x2dca357c12f1509 0x12ac2f646bb820e 0xe0c3e445ed8ba6 0x12a429783788de7))) (q (q (w 0x2ae15280aa8953 0x1f2a152c11515f1 0x194c41f42b5856a 0xad441f452f901e) (w 0x8e0118840856b 0x223a10cc31f0431 0x19fc1d94653837a 0x54a33fc06512c6)) (q (w 0x19fa37cc6910c82 0x524180467f81a2 0x198446b88870e2a 0x52603789650cc6) (w 0x43c5be888902b9 0x1d3e30185668e33 0x88415b8c690d31 0x17f442542b784b2))))))))) (q (q (q (q (q (q (q (q (w 0x1e3625a87728d33 0x1ea60668c9b1131 0x11123e0c1b11a65 0x319c40d47db894a) (w 0x1f862dd89a68fbb 0x1f0a213c4b9084d 0x26fc3c586531232 0xec52d87ca8fc7)) (q (w 0x122459d47e98fb2 0xcc3968a5d12a2 0x2c0c3a687e30832 0x1fa43e485250de6) (w 0x266c3e884ff0a6a 0x2f62292c7d90f9a 0x16a42d084030dde 0x154c59985711962))) (q (q (w 0x17ec3ec85250f9e 0x2e7435844038f9a 0x14963c5891315a6 0x21f402b843d1285) (w 0x2f4467443d8362 0x28dc0198adf0672 0x1db421e874d0d0e 0x262427b84b5081a)) (q (w 0x1f441ce834b083e 0x1f2c08f84d31336 0x14945a187c314b6 0x33643ec8469172a) (w 0x3444222443d8806 0x10f440e84f916a6 0x10f62018469172a 0x1f24250898d0805)))) (q (q (q (w 0x345c2224403887a 0x1286097815e887b 0x54a292c6c10065 0x612343c06501a2) (w 0x172467a4185821e 0x35400d46c18d86 0x3f607e80328037 0x76e4e581db0d61)) (q (w 0x1f14585855d08c6 0xec58546c38806 0x1b0c20187c50f96 0x1bbe21288ec8d87) (w 0x1bce2b88d17175d 0x17e43ec86a103b5 0x23620edc6c30fae 0x122460b472d896e))) (q (q (w 0x33bc3b6c12b152e 0x1d361fa874d0fa6 0x22ac3a684bb09e9 0x171c38787070c86) (w 0x1f0c26c86c1083e 0x1c2c35846c19232 0x18043e2872d0d82 0x76c22e87c908ca)) (q (w 0xec3e586c30fae 0x1b0c3eb85f90fb2 0x2522358cb1703b7 0x1f3435887d70806) (w 0x3bc01941db83b6 0x100e522803281df 0xca16cc2d90065 0x47c04b46b1927a))))) (q (q (q (q (w 0x1b0e2a588088d83 0xca0f8c1f10065 0xbcc01942ef85de 0x7ee0fd803285e7) (w 0xca3a6c8750065 0x3dc01942f185e2 0xbde17b803281ef 0xca080c2df0201)) (q (w 0x39c01940f981f2 0x38e071803281cf 0xca075c0eb0065 0x3fc01940f381e6) (w 0x7d60fa803281ff 0xca16ac2d50065 0xb5c01942ed85da 0x7de0fb803285af))) (q (q (w 0xca0fec1fd0065 0xb7c10142018402 0x1e2e47b80328407 0xca3e2c9330065) (w 0x279401947c99216 0x1f4652480328f9f 0xca3e9c9b10065 0x283401947d79422)) (q (w 0x1f8e4fc80328fb3 0xca3f4c9ad0065 0x295c01947eb93e2 0x207655980328fdf) (w 0xca410ca830065 0x2bd4019482d9542 0x211e5558032908b 0xca43ac9070065)))) (q (q (q (w 0x2da4019488996aa 0x6a60d480329133 0xca45bc8b70065 0x1ee401947bb8f76) (w 0x1a7634e80328f73 0xca2b2c5650065 0x21c401948cb980e 0x1a5e34b803290e3)) (q (w 0xcb2401c8030065 0x286c019432d85be 0x236616f8bd491a3 0xca476cc010065) (w 0x293401946e18dc2 0x241e620803291ef 0xca485cc470065 0x293c019490d98a6))) (q (q (w 0x20264048032922f 0xca285c50b0065 0x33ec01944438886 0xfa61f480329247) (w 0xe1a492c96f0065 0xb7c0b3438785be 0x248616f892082cf 0xca189c3130065)) (q (w 0xb7c3f8492f991a 0x128e25180328fe3 0xca025c2df0095 0x14c019457d8afa) (w 0x15602a803280a7 0xca47ac8f50065 0x11cc0194095812a 0x24ce551803288e7)))))) (q (q (q (q (q (w 0xca052c0a50065 0xe0401942f585ea 0xc2e18580328703 0xada15ac2b50065) (w 0x1b0c01942b785be 0xb7e16488488067 0x205a181c3031075 0x77c17546c38226)) (q (w 0x11060358440902f 0xf4e180889107a5 0xf4a37cc6f90601 0x7940ef82fd068e) (w 0x20bc234883e83cb 0x26fc3cb87190bf6 0x154c63985d11096 0xf4e11a865f1316))) (q (q (w 0x8aa49ecc7d1081 0x278433088870c22 0x266c42182110457 0x237452843d387a6) (w 0x17ac2b48489110a 0x288c3e546618bd2 0x6c444648dd87a6 0x23743cb82a50696)) (q (w 0x23760a3877903f2 0x250e1e982910f95 0x20fc1648a291091 0x3c0058d009293) (w 0x1e5e217879692a3 0x10bc42149558f2a 0xbca4b1c30312af 0x117421e496585ae)))) (q (q (q (w 0x19d466a861a887b 0x25ae05e815292cf 0x11fe23f83e70f5d 0x21a2495c92b0e01) (w 0x2c0c368496f8bfa 0x181c41e49879076 0x281c17946078076 0x27a458783eb0b66)) (q (w 0x2e6447c499d917a 0x201a4d2cb451212 0x215c3d2884b12a6 0x254c36949a7907a) (w 0x1b4e48c880b0f22 0x1b4c3fb89a50ff1 0xb42b784448da7 0x170c5b98ae50d9e))) (q (q (w 0xe941eb456f8282 0x70c0358a7f0aa2 0x1b3c39d80cd09c2 0x1bec64c89910ef6) (w 0x20742b784610eb6 0x1e6441887fb0282 0x269c369883f101e 0x201c48c881a87af)) (q (w 0xf5e1eb803b0adf 0x1f0c3a88545128d 0x1b4e164891900fe 0x1cec1b5825b042d) (w 0x5042a289b900da 0x1e643fd87cd0b86 0x233421786d3107e 0xc3210bc3d70ade))))) (q (q (q (q (w 0x5042e1826505b6 0x22c43f942db8f56 0x116c2048cb286d7 0xb6c2bc836b1672) (w 0x50426d81af0b86 0x15bc40787f30f56 0xf5c10b87910872 0xd341a482870516)) (q (w 0x85e19e82830686 0x24fa143c5af05e5 0x31ac27c42db8422 0xa1c2e643439396) (w 0xd36597883e850f 0x5921b5ca290ff1 0x1d8c42543d788de 0xcc619783310ef2))) (q (q (w 0x2cbc4208c7b06d5 0x1f2c1eb80bd1266 0x1c4cd88431892 0x197c1c185de87af) (w 0x1fe42248287105e 0x11bc4cd88431452 0xac014802700ae 0xd34420807b0f96)) (q (w 0x1fb2013c4e507ae 0xdac63c85690662 0x21044cd88430f96 0x1a62198c8491892) (w 0x11bc62485cd108e 0xbba198c8490662 0x16bc1488993040a 0x9e013846f0b9a)))) (q (q (q (w 0x31243e58a050f41 0x21044cd8843004e 0xcc440689490ff2 0x2124597884909ca) (w 0xa1e2868286804f 0x9c198c603107d 0xdae148880d069b 0xc8c0768cad1279)) (q (w 0xdac3e5899b1086 0xb5c504436b9092 0x1fe419e836a87af 0x17ec425891906de) (w 0xd344068027107e 0xbc2204c2c906d7 0xf4c16f450d85b2 0x8a2b7c7f90f96))) (q (q (w 0x1f2c4c582b5132e 0x212215ac56f05be 0x197e28085cd8076 0x1a663b88339100d) (w 0x1404369c03b06d5 0x1f0e46388548f43 0xa943fc47cb895a 0x252c42442a592b2)) (q (w 0x20764d787668f9b 0x312a423c5030959 0x32e2458c2090422 0x3024288493d81aa) (w 0x24fe100882c8a23 0x118c3f08a650759 0x2d244a043ad8b76 0xeb2278c45309e2))))))) (q (q (q (q (q (q (w 0x2cda1d6c99b07a2 0x840f6843106fe 0x22ac06a83fd0876 0xfc17f40218e0e) (w 0x3741d9403f85fa 0x22ac17089a881bb 0xefc1fb8a1c85c3 0xfde2f1843a8767)) (q (w 0x15c45d782db0ebd 0x15141c185c70eba 0xff61be87510696 0x178e0ed85450d99) (w 0xff40d8806f1001 0x6c447443fd83b6 0xca408b8a188fc3 0x2d8c17382ff007e))) (q (q (w 0x24641fe403f8696 0x246417e8750822f 0x20062a28cd487fb 0x45c4a0c9bf0e91) (w 0x9dc51e8c5a928f 0x31d41ba873d0af6 0x7f45a3427793aa 0x52c43249498af6)) (q (w 0x112c307879d0cae 0x1e6c21586c30216 0x2464394878f0f3e 0x25241a846c382a6) (w 0x1dac1fa820690cb 0x129c432893110b6 0x2d844c88489096e 0x25261c1891906fa)))) (q (q (q (w 0x2196658886506e1 0x190c33282770d85 0x15442e381c30e1e 0x1bc2a28383070a) (w 0x251c08b837d03b6 0x9de54e85c6822f 0x1c3c0d8866904ad 0x171c13b86cd0e96)) (q (w 0x10bc1644257821e 0x1b3621780270d87 0x17324a3c4b31311 0x14044a3846908ba) (w 0x14024a3c94708ba 0xd2c4a0495380fe 0x1a6e2df869a9283 0xbfc08380ed0ebe))) (q (q (w 0x251c1f784d91282 0x254c0ed870f0cd2 0x6843b188d89283 0x3744428ad70ad2) (w 0x124424e86b681bb 0x195c0f68001152e 0x9dc19483350c32 0x1d843a388d916c6)) (q (w 0x1c1c455870f0c56 0x2f843ae41a18b8e 0x19a43b083f501ba 0x21dc455870f0c56) (w 0x250438288e70e0e 0x254c4a387570b8e 0xbf410b81a081bb 0x14b42c882091876))))) (q (q (q (q (w 0x1d7427d854b0a4e 0x19a41fa85db09ca 0x68611a85c70e1e 0x7b61c188d908f1) (w 0x6840f684bb182d 0x3743af85bf074a 0x1c1c45588771282 0xfbc26c87570b8e)) (q (w 0x1d7a06ec94712a6 0x14fc29c875d0b92 0x251c4a983ef01ba 0x6864c6876481bb) (w 0x7b606e894707de 0x3740f6807f0da5 0x37401d894281bb 0x1a4a0f6c9470fbe))) (q (q (w 0x12ec57e421783ca 0x6c40dc87850e86 0x263441d8ca1111e 0x3744a381ed09b2) (w 0x11e638c879a83db 0x982293c98d10bd 0x28145884261928e 0x199413081db00de)) (q (w 0x7b429f85c70e1e 0x1c3c3348b7d01ba 0x7b406e853f0b8e 0x176c44e876284c3) (w 0x20d2296c94704c2 0x1a2429c81dd080a 0x14b4530877704ae 0x7b406e83610bb6)))) (q (q (q (w 0x251c1308833106e 0x1c22130c94700b6 0x7ac1708abb0cf2 0x7ae38388770706) (w 0x4ac0f5885b0ed9 0x1c3c38386431156 0x3542e3874b04ee 0xfd406e81cb09b2)) (q (w 0x3760f682610d86 0x33fc55c858b1425 0x72c06e812b8a66 0x2ae417440dd83da) (w 0x7b615b8c9883d7 0xba429f876b094e 0x14cc2a281db059a 0xb341748a6301ba))) (q (q (w 0x986299854503b6 0x98467f826d17b5 0x14cc06e82cd05d2 0x9862a281db0a72) (w 0x2a22136c3270a11 0x1174350819f03d6 0x76c130826d11f2 0x14cc06e85450a7e)) (q (w 0x1ebc4cd8bda833f 0xeb40f6886683d7 0x67c29a81eb094e 0x14cc16682e901ba) (w 0x9865c7885e83db 0x9842a181ed03b5 0x22f20f6c19f0a66 0x7b458d826d98d6)))))) (q (q (q (q (q (w 0x7aa0f6c0dd033e 0x22f429e84b7094e 0xc9c5ec42b783b6 0x2372170c26d056e) (w 0xfbc20a89550622 0x26ec66c8a231906 0x7b42e681ed0a66 0x150c28442e9833e)) (q (w 0x7b417082e903b6 0x1d620cfc0dd033e 0xec42480271286 0xb8626a87ae83db) (w 0x1e143a188db1302 0x37444781b10372 0x7b403f87651076 0x26340f689a51942))) (q (q (w 0x23643ab41ed83da 0x1c2c5e742e994c2 0x21dc442879a8623 0x20e442d43278e0e) (w 0x15a41938257080b 0xd842ed85ef117a 0x171c06a870710ee 0x2542193c1ed033e)) (q (w 0xc9c253854904ae 0x67c06e83610bb6 0x1aca12bc0d503da 0x3c1be8383161e) (w 0x129c21d800b0022 0x16741ba43278912 0x136c19385ef09ea 0x35434981dd04ae)))) (q (q (q (w 0x22ac387862b01ba 0x7b40cf85c70e0e 0x67c3858be2833f 0x1cb418886c301ba) (w 0x7b44a981ed01ba 0xec4d282c881bb 0x212206ec1ed01ba 0x17ba0cfc03b19b2)) (q (w 0x1b420f6c4b7186a 0x1fc36687eb01ee 0x2024413425781ba 0xc462a281db0a66) (w 0x1bc0a980bd0fd5 0x2fcc148875703b6 0x263441d831104ae 0xe4a188c0dd0da2))) (q (q (w 0xc9e4ce88650402 0xc44087892f0f29 0xc4606e82570eae 0x22f43fa84690cbd) (w 0x12cc5a289a50aee 0x268c27843118622 0x1612278c5ab09b2 0x217c3b2852d8706)) (q (w 0x263c47988fa8a93 0x8b4005801106f2 0x17bc2d584f10aee 0x1a8412b82f90bd6) (w 0x33c0d885e2845b 0x2ff45f189510522 0xc444c684d918d6 0x12dc25d86a104ae))))) (q (q (q (q (w 0x51453c44f1845a 0x13c44e5800f0022 0x95c350822d096e 0x151439044f185f2) (w 0x2f8c45a86d9019e 0x10ac0ed8c6b17fa 0x13c44e482911396 0x1a8412b8311131a)) (q (w 0x8b611684b70976 0x299a278c3830eb9 0x16460d8854b8696 0x1d943c287a31842) (w 0x2f448b8c208b3b 0xffc543845a8b9b 0x13d42d580f90f5e 0x17ac48b84af03da))) (q (q (w 0x1e8c3c284db0976 0x17342a481b90386 0x76c4c6876500de 0x804543859c83db) (w 0x16c42f2845b0a2a 0x2c3a28ac9e90b56 0xe9443389e103ba 0x31ac21d837d0a2a)) (q (w 0x199c45e848909d6 0x55c31e863f1156 0x8b430287850386 0x7b40ed876500de) (w 0xc44148898d0e86 0x23a28ac0dd04ae 0x1d8c1f9827f127e 0x2f46108aff0976)))) (q (q (q (w 0x26343a181ed0a2a 0x37412b83110522 0x219c2e482b683db 0x14cc29e854304c2) (w 0x27c132426183b6 0x15f204fc3c70122 0xaec04f81fd005e 0xbe2f485b10baa)) (q (w 0xcf41a88b5d0f45 0x3084017857b06de 0x108427a84bb0f0a 0x1d94188843909b2) (w 0xa4413081ed04ae 0x263413680dd131a 0x7b614880dd11ee 0x10c41df83df0cd5))) (q (q (w 0x1d72130c3830c3e 0x1a6c679426d955a 0x8441078a9704ff 0xfd417f82fd020e) (w 0x12240ed833d056f 0x19a411684eb0976 0x21dc20288ab0e1e 0x33d412b85c70e0e)) (q (w 0xf7e18881ed0522 0xfce21d820709e1 0x26a2210c9670ce5 0xd1c210826d03c6) (w 0x10cc1f980170692 0xf7c1b882a9056e 0x19944558877080a 0x1c3c38386690c86)))))))) (q (q (q (q (q (q (q (w 0x76c12b8cf50b8e 0x122418881ed0522 0xfd411684eb0976 0x1692136ccb1002f) (w 0xd442b88ae3133e 0x13bc17c826d06e2 0x9b61338017045a 0xff215bc20f1001)) (q (w 0x95c1038a97041e 0x1c3c32186690912 0xc442e387071156 0x7b414881db0a8a) (w 0x30c0638746840f 0x27a001c003152e 0xbc18a857b0576 0x8fc11c86d90cea))) (q (q (w 0x195c15b860e805f 0x10e4136802f03de 0x5c27f822d09de 0x22ac001870f0cca) (w 0x76c2a285c70e0e 0x122425d83f50522 0x95c18880dd03da 0xbf4108827e8007)) (q (w 0xcf410382ff020e 0x13ac00182a906e2 0x171c3878669045a 0xfd414881db0a8a) (w 0x95c18881ed0976 0x34c06c87468007 0x95c0018001152e 0x22ac1fa84bb0912)))) (q (q (q (w 0x151418885c70e0e 0x60f6829103b6 0x1e0406781170875 0x1c1c45580010ec2) (w 0xa440ed85450b8e 0xc4425d848903da 0x252421d400184ae 0x254432188ab116a)) (q (w 0x1f8438787070386 0x15142e380cf0aa2 0x45f18bfd00de 0x12ec25b84a709d6) (w 0x8b412b80dd0912 0xc440f6829103b6 0x15dc442876a8003 0x15a42f585d3117a))) (q (q (w 0x1c1c43b80010bde 0x76c2a283110b8e 0x220a001c1ed0522 0x912000c0030002) (w 0x24340ed834b00de 0xbe4152899b1086 0xfbc64184150362 0x1f7c497895504ae)) (q (w 0x10e421780dd0d86 0x76a001c0010622 0xc01180178522 0x10e4217800107de) (w 0x1052000c2570622 0x258c29a88f10cc2 0x20bc63b899b0b8a 0xfba001ccd90076))))) (q (q (q (q (w 0x336456a80031892 0x14043ef40038cbe 0x19424e8822805f 0x1ab4363815714a2) (w 0x1b7c372864311ce 0x33c1c185350dce 0x266c0588962813f 0x67c3ef83ef0046)) (q (w 0x9a001c00303b6 0x1404001c0030076 0x2742118afa804f 0xe0c29a8b288187) (w 0x6f42a540c79696 0x15645cf875e81a7 0x149441540d99336 0x45e5dd82d50dc2))) (q (q (w 0x183a0cfc5351109 0x1fda0f6c10b0226 0xf643c341ef959a 0x10bc3fc42078932) (w 0x15c42a987b0841f 0xa116c5c50006 0xa11cc5c50aa6 0x2b8c67640038b8a)) (q (w 0x8b420f897d11d6 0x8e40018b330676 0x291c3fc40039336 0x3364011422d8006) (w 0x5b40ed822d0aa6 0xdac3ac80030ff2 0x8b619880038b8a 0x8e6037897513c1)))) (q (q (q (w 0x16ac45b843f0bd5 0xf1c1e884c2848b 0x300c5db82b484db 0x1d642f5836d0b56) (w 0xaf43d385c506d6 0x9fe116880d1932 0x11c421f894305e1 0x2edc5d887f90b5e)) (q (w 0xdac3ac800302da 0x9fc116880d0b8a 0x2f1445c8840856f 0xdac3ac81f90ade) (w 0xad20fcc1db0b8a 0x11c421f82450f16 0x1de40e381f90a16 0xc41f822d101a))) (q (q (w 0x9fc2e2836b0eb2 0x2f640114003856e 0xadc0ed8003097e 0x17141b5875904fe) (w 0x7e602183ba8007 0x1f42116c00305bd 0x2c8a122c0f71112 0x1024122846101ee)) (q (w 0x9fe07982f6848b 0x2c0c42a8cab0f8d 0x1e641a5827f03ea 0x4d43fd81070942) (w 0x76a0b0c0f302c2 0x80417b41f584a2 0x5863e780f302c2 0x215425680f30fd5)))))) (q (q (q (q (q (w 0x586204816108ce 0x58423287cf02c9 0x2520b0c40901e6 0x9fe03f82518bf2) (w 0x11943dd898d1056 0x1c0c071850c856b 0x5862048161056a 0x213215ac5390595)) (q (w 0x14fc42781db0066 0x76a019c5390a8a 0xad40ed42b7919a 0x2c0c42a833d0522) (w 0xaee02b885c8523 0x3bc483815b03ba 0xaec0ad40ef8266 0x301413242bb8266))) (q (q (w 0x26a442684fb03fa 0x16fc0ee82bb05da 0x171c38786650e0e 0x1caa15dcb0310aa) (w 0xeca165c7e30a8e 0x127417e8709046e 0xe0c4d487ef03d2 0xaec17b82cb109a)) (q (w 0x199435680ef0ef6 0x1c3c383870d0cd2 0xcf442880370b8e 0x21540198291109e) (w 0xce418836f1606 0x76c03a822713e9 0xdbc148884f0066 0xde0fb81da8067)))) (q (q (q (w 0xdbc019829b06e9 0x9ec4bf87c48067 0xcc3fd82d50626 0x9140b0836f000e) (w 0xaf41ba40338812 0x2d444ff885e81df 0x8fa0fbc5330a86 0x219c0ee82110dea)) (q (w 0x7dc3f489ff05de 0x99415483f105ae 0x3bc4c9837509f2 0x20143d1834b0a46) (w 0x12402b8051131a 0x135426c800f03b6 0x28cc03a892709b6 0x9fc232813302c6))) (q (q (w 0xce20481610066 0x38c0b0c2d905e5 0x17ec191809483ef 0x1f5a019c033044f) (w 0x4cc4154237826a 0xe0c35241298252 0x173c0ed423f8a86 0xbdc1eb82f0848b)) (q (w 0x9fe2a0883a84f7 0x24643fb825704a1 0x9ec07b8033085e 0x1e5406f883284af) (w 0x2e540ed842f0fee 0x28a423789bf1762 0x37e13d80f70066 0xcc06f842f1175))))) (q (q (q (q (w 0x20c206fc25704f6 0x9ec07b80df044e 0x89e4df879881bf 0x37e019842f01bd) (w 0xca03ac07503b5 0xec1284257885e 0x3dc12b83030066 0x1e72019c0df04f6)) (q (w 0x25c0ed40df937e 0x9ee0f3823e84af 0x9d436f88e70525 0x12e427642759742) (w 0xa4e581836a8523 0x28ea14dc5c5085e 0x201c5d88257137e 0x2d64434846d1792))) (q (q (w 0x1714581836b1336 0x171458186d284af 0x3124306425784ae 0x108215dc29b04ae) (w 0xcac332820b0cee 0x1bc408d806700da 0x61c3d6848d0fda 0x15b40f382110a6a)) (q (w 0x1714149406798f2 0xaec03381da8237 0x20dc12b803306c2 0x26f43fb85c50606) (w 0x183208dc29b0236 0x46c41985531376 0x95a08dc29b04ae 0x218c3ce41878bf6)))) (q (q (q (w 0x1bfc38a80a10cfa 0x1f6c5f580bd17b6 0x28dc1ca8adf089a 0x51c06c81db15a6) (w 0x154c2e28a5b06d6 0x23143ff8b9f1916 0xcc4cd811b08da 0x3642fd884e81b3)) (q (w 0x2b7a06cc2571336 0x11b40788293946e 0xa6e08d8b9f0aa6 0x1df215dca330b59) (w 0x1aca165c7710fda 0x1cf216cc6db0fda 0x3a16fc7310fda 0xbb656989130142))) (q (q (w 0xc463fd87ed1099 0x27143cd834b119d 0x2043ea82de862b 0x330c2b5820d0ad2) (w 0x239c37186271496 0xbac33e86830d0a 0x1fb40f3855f0f1e 0x107c637840b062a)) (q (w 0x1224176800f07ea 0x2fac22280bd05b2 0x28dc1ca8adf0fb6 0x95c165831115a6) (w 0xa6c46281870066 0x14cc2368bb103b6 0xdac1ce8b9f0aa6 0x3642e2811b14b6))))))) (q (q (q (q (w 0x1df43c080668103 0x154c04083390d32 0x296c5cf81db06d6 0xd844628bb10536) (w 0x95c2ed85c50066 0x19e06c811b08da 0x169203cc0791495 0x4cc0b140818aea)) (q (w 0x46e12681da81b3 0x4ce25e84ab001d 0x61e27084df0059 0xa12126c2c70501) (w 0x32641388c0306a6 0x6d439442578f4e 0x10bc3ca42718392 0x7140da87488503))) (q (q (w 0xa1418e8746850b 0x1e640dd875a850b 0x734009429b920a 0x2cac3ad41cd8e06) (w 0x6d43c942cb99d6 0xb6607980e30026 0x119420a81b512a9 0x1dc39442df88d6)) (q (w 0xbae3b487930392 0x6fc00980770e4d 0x59409382eb036a 0x1052009c15f1646) (w 0x58c47a807104e2 0x3dc16c8c2900a2 0x1cda009c2df0026 0x10540e48739085e)))) (q (q (w 0xb5403882f101ee 0x1c600980a11632 0x22ea0afc42f0811 0x3dc0af882f0c0e) (w 0x2c64038815b10f6 0x1c6009812d0142 0x1194050c42f1265 0x4b40ad81630352)) (q (w 0x6a449580a082bf 0xbe407980e302b2 0x18043ef40a1828e 0x28e4237846508d6) (w 0x4c038815f0142 0x138d2e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139103321989175),(1,139104932773974),(2,220453289377796),(4,66498963696980992978034821),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,8301859076018109055009),(11,1581096),(13,56497869158019043824780075128464867353),(14,16913006713),(16,62642019484397963874881840016760569881),(17,8412679184485817065497),(18,1842018980395655174),(19,1139536065151549495),(22,1008926177124515936),(23,139104865665236),(24,1121514519010779269),(25,12953264180),(27,125905154768936),(29,2072663),(30,14905446627756126617644),(31,51513832081292394821061089918206582804),(32,138554371768461),(37,702645114753835061),(39,71939609694261269792940167),(40,118758464233607),(41,127008962437172),(42,589330793846625478553500041268),(45,116561185243166),(46,218254735982601),(48,9187437920985398296600),(49,10330559509787341668357),(51,16711688345),(52,31133566385640206856691737),(58,84121834545192),(60,3800484190578979160095),(63,1139534415212847257),(64,1071982619355644077),(66,12483698833),(72,62871669684270893469147278),(73,47522051017480196892684665266186100740),(74,138548733771828),(75,463918594066292758),(79,883921228384465493429028364313),(82,9298122889581065871412),(83,6383334645262242160775),(84,7674561686727914750087),(85,8818480512724427219084),(87,923334691171475592),(88,463918594066292761),(89,1121515609998917656),(91,1121518367771648213),(92,123709823844557),(93,76472860098354192147685460),(96,1013430876733300889),(97,932341890560434309),(99,3800484193329771479060),(100,1787975784867209222),(105,436879402505281556),(108,972895727280783495),(110,1139534413735321653),(111,126456790040606),(113,84122639949876),(115,86321663205428),(116,1589817401732931613),(117,117107988783156),(118,1396172513494884393),(119,1581231),(121,84122639835188),(123,117108257234996),(124,86321663090740),(125,8117526740524746850328),(126,117108525670452),(127,117107988668468),(128,5756068780064155664437),(129,16980582487),(130,1040453574210543814),(132,1787946096174227460),(134,12839492374438441811996),(139,614075690214249837972197146676),(140,14648255077280829923332),(141,1044926384022028328),(142,122112871452837652375773204),(144,1540282755446136839),(145,936843840786145422),(146,138555177050236),(148,9150553418602596302968),(149,8412728721340120375401),(153,1139532216055480455),(164,30527406325830817501421593),(165,299613529878668482532050542617),(170,463901000336613383),(174,10330559516385485201430),(176,90169886793780),(179,5756068781163868618805),(181,30527775260712291088408584),(182,16711606441),(183,389329884951174371177438964367626783047694),(186,1126023616598892701),(187,986394433817075869),(190,1135026966690889852),(191,1139547610292166869),(193,93091014627378052861239323),(194,4464580470437608366097),(195,8265145765949974241376),(199,4482952329251437458081546318782599),(201,8486204919017993150497),(203,112713163579546),(204,9187505487084369928276),(207,1603340847884836949),(208,1013428123859877912),(209,10920940901734180749329),(210,15436669071),(211,557121078272726585324201902213),(214,8191223658023794983062),(217,117660630098006),(229,16980418753),(230,67705601940169452897706017),(236,1044961022799651021),(237,1376296),(242,767554862920536119541426855961),(245,981897982155620454),(246,1751930493294796804),(247,9298113876332685008950),(248,95119098552372),(250,1044931881580167208),(251,90170222338100),(252,12101532524100725047303),(253,95118292983860),(254,125905692565556),(256,125905155432500),(257,774711505958502453),(259,1135023664799686749),(261,15975348772433442447396),(263,117659958681654),(265,292763114783580182),(267,6288309580235888039680308827963417),(268,9076816018190160584882),(269,10847144917140509089798),(270,10847144912193109417990),(275,123158255108126),(276,1035927981531652233),(277,4340913531169634570288724172898329),(278,16980295766),(281,12101532530699741110277),(283,9076766458802043297844),(284,31131869181592187378540564),(287,3726679198785180303377),(288,972895730301067399),(289,93695551328666361425813529),(290,1121531562515169320),(294,1062955626542694540),(296,138548733747252),(299,76473634956183631318933682),(302,138551418126366),(304,8458576930869055561977470457839624),(305,544992733677674534),(306,12483674284),(310,1008927826794635420),(311,123159664631894),(313,4575283472122610548773),(314,3800484189479467655209),(315,544992733073539092),(316,9335183040058198859959),(317,3726679198785985650705),(319,954863734370238488),(320,116558836457502),(322,711654513232584737),(323,9187528006182085230644),(324,128461577598984191853649967),(326,1135037413527888044),(328,1013428127416950937),(329,1026939476591714452),(331,15385039450175940304921),(332,1013431976647590045),(333,1008893188150665249),(336,3837377668280903606292),(338,963870386418819095),(346,544992183921860649),(347,12953567272),(349,8486475169637701443737),(351,262462935623779314522724147206),(352,139104932921564),(354,1787959290313760772),(356,14362288214),(357,1008892088639037473),(361,1013431976244936861),(362,12282388532),(363,12550823988),(365,1697913688528707625),(368,74961702855361106359713912),(372,954848893110493205),(375,11946721332),(376,11946590260),(377,97867541938228),(378,117108995416116),(379,11007066164),(381,15436906723),(385,116556286443604),(386,8449622214436684669076),(387,544992735355396127),(388,104465886920854),(389,127008962355252),(393,1031430430359216180),(395,1396149423549374486),(396,1878034033922203674),(399,135255098351771),(400,113260906021007),(401,16980123700),(402,14905446628856040955950),(403,76473007654286338416697396),(406,8264825944947502260245),(409,14905446626656480772125),(415,1396151622303997977),(417,76473708689114533082038392),(418,257511175429721791126332235793),(422,963854440950579265),(424,106115691282591),(429,31435023104301719850500104),(430,139102919524565),(433,3210012722241076404232),(435,10330316308810393894920),(436,37782658488103406317936669),(437,117658012811350),(443,108311694327940),(444,109411205955716),(445,124804368744580),(448,9298118361792853803060),(451,75264081897717704300724277),(453,1135013220848730128),(455,117657945415704),(457,116561924366468),(458,125358017388676),(463,1121514514916573208),(465,123709756727509),(467,9076798001593768394887),(469,8560329705974398378119),(470,136904298946775),(471,589328980125787105439928926342),(473,812125239614630480494857846792),(476,1477290084553752584),(482,1837526928123871308),(484,112709740839044),(486,89464975227449398050234376),(487,113809252466820),(489,616558824216299311820578299929),(490,120406322233476),(494,986405427054092436),(497,1040450275608043655),(500,8707894651364685422644),(502,76170628674970787597508732),(503,117661972496408),(507,102763306844201000429395988),(508,13209345994635333984324),(509,138552828133497),(513,1121500773102043188),(515,1076479072627450006),(516,14362550358),(522,117661972529180),(524,1581201),(526,104465886683271),(531,1013428677172764817),(542,69219305198682468769243342),(544,1261037034668236817),(545,584376917884796161216939851828),(549,1139537714687377601),(569,138546787024920),(570,702640713217089569),(572,564548414173739834156765224985),(573,12986944727088527310875),(575,9150589484786903531640),(577,138555311251642),(581,15053020599040051159118),(585,454910295165706260),(593,1031422182813761588),(596,8302030241950000717958),(598,16913268857),(599,16980336797),(608,9335169515514481582200),(612,1783483733065326668),(614,257511174986999934456344789009),(638,138551350796352),(641,139103255052384),(644,139103523487844),(648,762642399383472211225586606105),(653,1481734860644581396),(656,108206203155103788065808425),(658,11946467380),(659,1026944424527986788),(661,1071984270166769830),(662,626429095676337525909019066376),(663,1121519466880434272),(669,206716307038249),(672,1121512867729408024),(678,7181353014),(680,4464580457792821952520),(685,1117020816129425449),(686,1139547610023682263),(688,1062972121566273712),(689,1878047777884643353),(690,16577232948),(691,138555176222816),(702,9335083949869669654580),(703,123159665344608),(706,5131707151780557174380119403429896),(708,1648378493358686254),(712,247715023881969684),(713,131407076245678),(717,711652309847171095),(721,616563055420211386168579899444),(730,68916594002295811442384937),(732,136354475802744),(740,127008962699471),(747,68914527786778736499957788),(748,76170738909512336157253657),(750,8412152194057900466201),(751,31133566403654604560826376),(758,139104060399829),(760,1116972980930379873),(770,139103590686877),(775,213856219611140),(776,1396146123605008409),(777,216055242866692),(778,218254266122244),(779,227053312335910),(781,222652312633348),(782,454910295165706265),(784,3514711),(785,1139537714687484116),(786,1013428677709635729),(788,3726481016211716153369),(789,3547445),(790,138553499222100),(792,123153624596567),(793,16644571233),(794,138555175993409),(795,1612345848115683335),(796,1121517267924459668),(800,3514649),(801,3547417),(805,3416349),(807,1116972980930379901),(808,3514655),(809,3579051186508106293273),(810,3350817),(812,3252517),(814,3252519),(816,76473781931092042364198937),(818,3547433),(819,3481897),(820,3547447),(821,4575283472122610548780),(822,138555177050177),(823,1783483730447679532),(824,1044962121573064870),(826,262460819782225059435908317188),(827,32038895664264827462058000),(831,454892701570244613),(832,3449141),(835,1261037034399776773),(838,3449143),(841,1387155418031357977),(842,3318109),(843,100615851286580),(846,139102516387892),(847,12101532530699741241369),(848,1139534415481471191),(849,1121517267924459716),(852,257506036793998641153001570312),(853,3481929),(854,3514697),(855,7969961827575153287321),(856,12282011700),(857,1026900988382969956),(858,1783483732595425356),(859,32039854985043497118449708),(860,954843394345042004),(861,1108004270019043351),(862,864771401797632064),(864,463918594066292767),(867,3514709),(869,3383639),(871,1139532216055480416),(874,1134987379439861884),(875,963850593599782998),(876,83572547723273),(877,819735405523927094),(880,10537295924),(881,3481957),(884,1261023840260243473),(886,3481959),(887,1139534415682797773),(889,9335092958719668560078),(891,1612349146718330967),(892,2029312998639262662664),(893,1139527816666407069),(895,1035908187637710950),(896,684627416702812184),(897,1008886589873487968),(900,3911092592480805240836),(904,127008962617540),(905,657604719426961424),(906,1387164214124421140),(907,3383679),(908,3136194219649939005465),(912,36573843096727998553006088),(913,711647910324084761),(917,8560320698774942154901),(918,16980385997),(919,8264852992934283845665),(922,107598382910851808959569961),(928,864777999537676313),(933,544992733543440404),(934,1107989974219931700),(935,138555176222785),(938,1387164214594281513),(945,139104060448925),(951,136353804124245),(954,1878056573977665577),(961,10920940892388331913241),(964,9335047902374241239068),(965,12282134580),(966,8302030245797820891164),(969,711649014467035166),(971,117658348068894),(976,16980295833),(979,16980345005),(980,4611924725152235044872),(981,117661972824128),(983,1117012568181407864),(985,1126035162209747122),(986,47833453879327),(987,10773348927599706152964),(988,972861641883426868),(990,1860034478551121945),(991,138552827191382),(992,18135842788718783878053908),(993,138555109933176),(994,12282265652),(995,544992733677674518),(996,100616321007668),(997,16913465568),(998,136353804124257),(999,9195003956),(1001,9150409302313867870260),(1002,1071986468787331217),(1003,1107986125392363572),(1004,1031422181135917108),(1006,138553499058240),(1007,136353804877944),(1009,15235055668),(1010,959380530352267398),(1011,31133566412668950641164313),(1014,3800484175735572308009),(1015,126034354072506568653963316),(1016,9297843628468399939605),(1025,9335065901383682261044),(1035,11363464594522804396052),(1038,9297843639466133823521),(1039,138553900974177),(1040,1026941675615002676),(1042,14648255077280829849604),(1044,1013430876934693071),(1045,1116972980930379896),(1046,1139531663010857012),(1058,117109935022132),(1059,123159664599136),(1065,16980418653),(1078,93091014645392451370721300),(1080,9335183005420361007156),(1082,125906363719732),(1083,3416421),(1084,1860038328989564950),(1086,28412966809682178847457288),(1087,108313439240333),(1088,1387155418501259289),(1089,123709823836367),(1091,3383607),(1093,154485544902678),(1094,2287643980713353723924),(1095,3136194219649335025689),(1096,170427993677865),(1097,51509735019689016462887955931185856516),(1098,1135032458745421929),(1099,1396163717401862175),(1100,9335065929424986906676),(1101,1013428677844246687),(1103,139104798736604),(1104,1062963875161890992),(1105,2531613),(1106,3800484194429417340950),(1107,1013430876867526815),(1108,136904768684247),(1109,3416405),(1110,1139538264443338948),(1111,227799103071321209012989624332),(1112,614090199131996715687700930599),(1113,3449173),(1116,3726481016211716120596),(1118,16980418780),(1119,16980476083),(1120,16711876823),(1121,123709957972125),(1122,16711876791),(1123,138555109081185),(1124,89464348029142593159110694),(1125,1031424930250530868),(1127,26296424243129542303277076),(1128,1040435979809374260),(1129,1139528917520195737),(1130,105015844151461),(1131,3416373),(1133,16980222109),(1135,15385724089132749987908),(1136,9297843613625530097688),(1137,16980344941),(1138,1013428126947205273),(1139,3383655),(1140,4464580462741094080532),(1142,5608481308422950846488),(1143,123158188204128),(1144,139104999973021),(1146,968374536339898420),(1148,1139534415213011140),(1149,1130522268155822230),(1150,12953444519),(1151,9298230997419579277484),(1152,2531625),(1153,1108009767845454002),(1155,90170490822708),(1156,1139534415213011077),(1157,9113736533434378256436),(1159,1139531116677685405),(1160,9150598491986426708088),(1161,1013430327178862751),(1162,116561185243190),(1164,1581239),(1165,1026926273861558336),(1166,136904768676053),(1167,1116971880478351369),(1168,564565947767408215844591796277),(1169,6752192951791825158168),(1170,1044961021926613044),(1172,67102135271649454511538321),(1174,981902380739707084),(1176,1026920776303419446),(1178,9335052420825128099997),(1179,1261083214357930004),(1180,2924873),(1181,3726679181192994201625),(1182,10330559522983360274449),(1186,824242854582845526),(1189,136347495702615),(1190,19647073881740212246355976),(1191,1265562078530797588),(1195,126458199326805),(1196,819741999438700567),(1197,56497869158021764166160151371535556628),(1198,8523427206229543993549),(1199,8560320698775009263749),(1200,138552692973652),(1202,102815344263220),(1204,136904768675993),(1205,1261089810957910024),(1206,1387177408263987241),(1207,138553900974145),(1208,12953510033),(1209,130857454641328),(1211,10920940892388331929625),(1212,1026918033095172228),(1213,262466865186095392525568417819),(1216,1139534415682314385),(1217,1540287703248265241),(1218,6715317487940734992405),(1219,1139527264225919060),(1221,16712122597),(1222,16711950551),(1224,12953567377),(1225,1581229),(1226,864771401797632121),(1227,136905708282069),(1228,14905446628855839596585),(1229,2040039),(1230,1139536614034538548),(1232,116560447070262),(1233,1040455223477985487),(1234,139103322169557),(1236,1878058225996832804),(1237,9150553435095270719608),(1242,32040113316021720032788484),(1243,117661972742198),(1245,136904768757913),(1247,1581215),(1248,2924825),(1249,609136625549164755797656281223),(1251,123709958062287),(1253,123709555400911),(1254,1013430327178879133),(1256,3579051193654126551065),(1257,118757524684933),(1258,12953313425),(1260,32039854985043497454067756),(1261,127555160875089),(1263,138548666638360),(1264,10920936392636995239961),(1267,1121520016569172125),(1268,16980590821),(1269,138552693170260),(1270,138550679904310),(1271,1108007568553459783),(1275,93091199058786144311549958),(1277,1121514519011033236),(1278,977398225181523992),(1279,1040457422433992870),(1281,9335115473968623616156),(1283,116561924366485),(1285,136352327770232),(1287,7932955736241568268447),(1290,30829305680793252013326340),(1291,1013430876867567812),(1294,12101609103439419719688),(1295,12953567281),(1296,792725353370058887),(1298,954848893111279751),(1301,8523395679932774604932),(1303,136352395354232),(1304,136351723749440),(1305,972895729294188679),(1310,1130533264211607716),(1312,1135032458745126981),(1313,125355601207437),(1315,16712007863),(1317,1612345298226176038),(1320,12544240884268098887705),(1321,27808430103891370167140360),(1322,3579051193653321211912),(1324,229252201357332),(1325,16711868629),(1327,9335169515514951745656),(1332,16980345019),(1333,13208337187766832390185),(1334,9150589481488032718968),(1335,1013430876867526809),(1336,981897982156210240),(1337,136353669906519),(1338,136347495620673),(1339,106115154444447),(1342,1396149973036556313),(1343,999917328065290399),(1344,8412706206641256898708),(1347,9150553421901131186296),(1349,31434358953969869062979592),(1350,11216408561937858002960),(1353,1387155418836803613),(1355,102762605791365006471888902),(1356,136347764326487),(1357,4464580457792821968904),(1359,12101532530699875459097),(1363,1261030437799796756),(1364,76472970796833586428813469),(1367,105015575683230),(1371,138553901129833),(1374,623989790068521253647528067228),(1375,932341890560434316),(1376,1040449725315408017),(1377,123158255108150),(1378,1044962122311065775),(1380,106115154444463),(1381,13208337187766832275463),(1384,139102986444959),(1385,123709555384525),(1387,13209264929842041118727),(1389,2029313002488157380616),(1390,8301967182756440096913),(1392,2029285980340234665992),(1393,16980418747),(1394,9076784491345179041942),(1395,10921017453581997211673),(1396,139104999653550),(1397,12953534641),(1398,8412697201091873980564),(1399,10330469431197724491796),(1400,14610384314611744284750),(1401,936844940431990924),(1403,3800484172986658922518),(1408,9335174022963004088477),(1409,16711868569),(1410,139102718173341),(1411,139105000005852),(1412,9076811514592278274198),(1414,972895729294188692),(1415,139103590449316),(1417,986407079945412756),(1418,9076870068535266394247),(1421,136904567431383),(1422,74357424381469331006079110),(1423,972864940955279495),(1424,9076838537839242371207),(1427,129757876101284),(1430,1697904892435685401),(1431,136904567431321),(1432,33249297426092078395867158),(1434,12953534609),(1438,139103657705574),(1439,1860047126223708230),(1441,136904298897591),(1445,1531279404817883156),(1447,1139538262832316561),(1448,8707908164362255843521),(1449,120960776315013),(1451,1139537164662710374),(1452,138552828133500),(1453,12544222866020157857817),(1455,20871848040),(1456,123709958094993),(1457,1387155418501259293),(1459,8523395679382884892825),(1461,27918278760),(1462,22885113957),(1464,22885113960),(1465,1108004270019043478),(1466,1135030815719366780),(1467,136905708183705),(1470,170427993546777),(1471,136904768757973),(1473,1108007568621101191),(1474,8191327264457945718919),(1475,16712007895),(1476,123709958062285),(1477,28412044404924499362005014),(1478,1134986279256268809),(1479,136904768757975),(1480,1139538264443338916),(1481,1008887686834339892),(1482,16711983320),(1483,9335165015764084760708),(1485,9297861642865567080473),(1488,1603336998385786921),(1489,25233924137),(1490,1013431976446304413),(1493,118209782268051),(1495,129757876101316),(1497,138551418126390),(1498,9187469458837173674137),(1499,16712122537),(1500,9187523506980572004504),(1503,129757943029936),(1504,1062977070777794597),(1506,16711983287),(1512,981897982156128310),(1515,1121531562716569813),(1516,139104932896980),(1518,8412399899736201928725),(1519,711647912471830561),(1522,1396163717401862169),(1523,1860034479021023257),(1528,1139527816867717268),(1529,18858582120),(1532,105015642783903),(1535,136904298913975),(1537,106115691372716),(1540,1387199400644091929),(1542,8264965591174996852832),(1547,123709958095055),(1548,762659319474357767117593583620),(1552,9150287705672744869909),(1553,138555109081153),(1554,8264843990133075779605),(1555,5829873772402676318229),(1557,9076843046387410395302),(1558,9150598491985956544632),(1559,123709823844497),(1560,9150598493085333971064),(1564,9150337241971252297848),(1569,123157517148214),(1576,136351723790456),(1584,1396163717603188761),(1585,9076694401208206639236),(1586,1035927981732978822),(1587,15033958525),(1589,9335169517714511872120),(1596,3984960646211910934569),(1600,16980123741),(1604,12101532540045590077457),(1607,1139547607807819828),(1609,1026926824623685648),(1612,16980345006),(1615,139103724937428),(1616,136352394838046),(1617,136352394838070),(1622,11474338740137988890665),(1624,139103590424753),(1627,131407143190700),(1631,3800484176835083935785),(1632,3800484178484351377449),(1639,139103590645933),(1640,1265559328208117785),(1643,1040453574143295638),(1644,139104932864213),(1651,136354475212865),(1665,16980402396),(1673,1022569303526504009374862876676),(1679,1261043631469543441),(1680,139103322153113),(1684,1387164214124322821),(1685,2029313002487754702868),(1687,1071986468653228208),(1688,2213848002167532888084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2676430 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6d40e086970ef5 0x1502050c01300e3 0x2843d1846d085e 0x4d41a6812d028e) (w 0x1c0c0e087928143 0x57e5ef872e82b3 0x4d40e0850304a1 0x5640af87b90142)) (q (w 0x4c0968131024e 0x28430187988143 0x1dea050c013025a 0x241c23a873b0392) (w 0x3cc0ad80770052 0x215203bc0a10026 0x2c7c2bf84670c02 0x1e2c07b80e3039a))) (q (q (w 0x1a5c3bd81c90e76 0x180c03b80130f32 0x642009c01300e2 0x1c604387cf034e) (w 0x1cea03bc0470151 0x1d6a050c72503a6 0x2882079c1cf03aa 0x22c38187c511aa)) (q (w 0x2fe41ac80f901ce 0x16f4201878b061e 0x1f12093c2d510aa 0x22c0538a2112f2) (w 0x2fe407c88ed10ea 0x16f4201878b061e 0xb5409381d30eca 0x28414d86010302)))) (q (q (q (w 0xbc2045c01301e6 0x60449140a191da 0x303407c82f0814f 0x22c09e80a703a6) (w 0x22e00982d50536 0x24b2038c0f900e1 0x1c41ea83c9079e 0x4f40a082d5108a)) (q (w 0x50c3cb4071826e 0x6ec3ca86e10f26 0xe3a079c2d5108a 0x9fc17888ed0286) (w 0xb54422818101e6 0x4c300808b00e2 0x1e8c0dd8764824f 0x1c435880f2825b))) (q (q (w 0x1c09340718116 0x1e0098071014e 0x6fc3a4813d0141 0x60400982d50e4a) (w 0x10bc0cc4071800e 0x1c4c07c87d9132e 0x4f409b85bd0e72 0x73c39187430282)) (q (w 0x180416a800700e2 0x10bc39c40078116 0x1e2c07e873717fe 0x22c30081cf0e86) (w 0x15045ff838e80e3 0x1c43b2878b01fa 0x1c604586010026 0x10ac056898b12f1))))) (q (q (q (q (w 0x11c02682230f8a 0x1e2c18780f911da 0x4c16a87650b7a 0x1c04586010302) (w 0x290c03b404d80e2 0x5b44c582310b46 0xc3c3eb87c50856 0xd8416a899b0b7a)) (q (w 0x1de03880070116 0x1074618808d0151 0x2640918bf91252 0x2343d740998856) (w 0x16ac118817515e6 0x23441848add022e 0x28604c842b0e9a 0x2fe40fd86e11055))) (q (q (w 0x1dc3d180990142 0x1c038804d0376 0x1d92003c6010116 0x2892026c785038a) (w 0x1342de878b132e 0x4c00382cb0c02 0x1f5c0b6823080e3 0x266c2de82d5061e)) (q (w 0x4dc292870080ef 0x1c414282d500ee 0x4c0038601009a 0x19b466c841480e3) (w 0x13403881c5131a 0x4c00382cb0c02 0x4e25d87a6800f 0x22b2038cb5f14f9)))) (q (q (q (w 0x17fc38140778aaa 0x26601989948117 0x28648c80010db5 0x167a053c6011055) (w 0xec36b40a98b26 0x1b54050808a81e7 0x1ebc52d80f28117 0xf241ea83cf0116)) (q (w 0x182c415408b8daa 0x45e01d86d481e7 0x23e43818a5b01e5 0x1b541bb808b0d7a) (w 0x2652045c1170dae 0x1b542ff87030142 0x1de03b838681e7 0x187408bcbb703b5))) (q (q (w 0x1dc3598b030e02 0xdec07987af0b76 0x22c49686b906ee 0xf3c1e486d507aa) (w 0x26342ee870280ef 0x1c0435c842f01e7 0x16ec5db81db1606 0xf241ea808b125a)) (q (w 0xa091c077079e 0x17fc4a541278076 0x4de200847e8263 0x257209ec4db030d) (w 0x16340274159878e 0x56e29f83b2809f 0x76a0afc5f900ed 0xb0c0ed41638ab2)))))) (q (q (q (q (q (w 0x5b60f881da82cb 0x76a0bac2cd03b5 0x15540ed41878aae 0x69e2a781da8323) (w 0x76a0d4c2cf03b5 0x1ec0ed41b58572 0x1ce03981da80f7 0x76a0dfc21f03b5)) (q (w 0x8940ed41c18442 0x7260f981da838b 0x76a0e6c22303b5 0x91c0ed41d38492) (w 0x7c612781da83ab 0x8ba0edc24b03b5 0x8d411841f3846a 0x81611a820483f7))) (q (q (w 0x1982101c2350405 0x48c2f8421f8a6a 0x1c0c00089948443 0x48c41586d50442) (w 0x29e09180a68443 0x1b6c05389190d79 0xc9c0a240a78442 0x9942d584591592)) (q (w 0x32c457189e908ee 0x24b41bc80330142 0xf2404583cf07aa 0x15c428785530afa) (w 0x1dc36a837b06ee 0x143c2a9882b132a 0x1b541bd83770ae2 0x22e2fc8077814e)))) (q (q (q (w 0x29e2a980a19056 0x20aa091c5fb00ed 0x29e053808b170e 0x143c289827d0405) (w 0x2660af8098828b 0x1da0afc1631375 0x20ac03386bd0bfa 0x187438040998132)) (q (w 0x154c0a242218132 0x88435980a1028b 0x158a110c37b06ee 0x3541c1819f07ee) (w 0xefa111c8771156 0x1b8c02b819f13b6 0x1a9c0ee86c503ea 0xe0c11180c71696))) (q (q (w 0x125435e81750a6a 0x1c0406a80770c12 0x266c37f81630132 0x31c5c78702818f) (w 0x8840b180a70d66 0x2472063c08b1056 0x88606386b902c6 0x1b6c10881490471)) (q (w 0x51435981e7118a 0x27ec37f80bd0442 0xdec1bb899b08be 0x31c35c80990e02) (w 0x279c32740c78142 0x112203bc07706ee 0x26403b810106ee 0x1dc23480a080ef))))) (q (q (q (q (w 0x286091870280ef 0x10bc35c407780ee 0x1de06386d700ee 0x168447f827d03a5) (w 0x1742063c5810412 0x11a4058810182c6 0x26438081230e06 0x10bc35c899b0dfe)) (q (w 0x16f44cb80a08247 0x10bc35c81230db6 0x16ec08b40a19056 0x20ac05086d70247) (w 0x28405386d6828b 0x29c0798144814f 0x28436b80990e02 0x22c03bc0771056))) (q (q (w 0x10602085a48117 0x169a04cc4dd07d9 0x107c2c586e90716 0x129425a817d0f0e) (w 0x12d45cd881b0962 0x1a7c27381d68143 0x2b9c065801f0562 0x190c33286ad02a6)) (q (w 0x2a6c2e3870f0e1a 0x276410d81e10a8a 0x1741ce83410696 0xc042288be7104a) (w 0x1ad432e84370242 0x45421a83c50caa 0x17d417f401f910e 0x7e00f8887022a)))) (q (q (q (w 0x162c1688041157d 0x1ba40be85470e8a 0x1e1c25884a50142 0xf72020c2d309ea) (w 0x1ba40a98787017a 0x10ac0be874500d6 0x215c020841f084a 0x27ac43487a51036)) (q (w 0x17608a8a9a8083 0x131c2698bf30081 0x4542b38873085e 0x26402040a19096) (w 0x1e94425842f10ae 0xe6400f83db0262 0x2f9c228834b0682 0x2c42e387050d96))) (q (q (w 0x212c5f985c510de 0x1a1c6898704803f 0x21e2020cbf30b8e 0x171c0208705073a) (w 0x212c00f801d014a 0xe743438a14803f 0x6417340418086 0xf2021c0d102a6)) (q (w 0x18ac021861b10de 0x10201ec5c70e1e 0x1f1a020c84b03be 0x114421b8041007a) (w 0x2fcc2e387050d96 0xe7410e403d9096 0x184c32d8451007a 0x1c143658043086e))))))) (q (q (q (q (q (q (w 0x2fcc2e3870f0c56 0xe74425403d9096 0x19bc13587828083 0x10450a821d062e) (w 0x1994334886f05c6 0x184c32d861508a2 0x1c143658043086e 0x2fcc2e3870f0c56)) (q (w 0x1c8201ec03d1096 0xed423d4041819e 0xe4002864702e2 0x105c0414005816a) (w 0x14264825309d2 0x1b1c5ad83e10e12 0x1854440862f0d0a 0x18f40ab80390c1e))) (q (q (w 0x2d406a80e914b2 0x6344518880800b 0x22ba002c0d5000a 0xb9200ac019002a) (w 0x140c5864d0d02 0x296431e8157002a 0x133c2fb400581aa 0xbf460c828f12b6)) (q (w 0x1c5c45986811122 0x354324864d110e 0x294444940158692 0xcd419488b30d1a) (w 0x13242c385f68033 0xe65ad83e10036 0x8540ed81a710cd 0x224417e81750412)))) (q (q (q (w 0x1c7401c86c90cd2 0x55c02b81dd0032 0xccc1a4861501aa 0x6619788190c36) (w 0x1a1438b86c70071 0x6417340438cfa 0x186c19983490086 0xe200cc0d50c2a)) (q (w 0x1a2c33488ab0e3e 0x2754035873e8073 0x644cd88130f3a 0xcbc01c82fd042a) (w 0xcd433783490bfe 0x6606a81570652 0x1c5c17e828f0bed 0x6c36486bf0cd2))) (q (q (w 0x5c41e183c108fa 0x35400a80190312 0xcd433783490c8a 0x13242fb40158652) (w 0xbf44498389051e 0x221c38b82e716b6 0x18f431d88d71156 0x19bc32b8349002a)) (q (w 0x42c08982c503da 0x1419a832901aa 0x204a002c10f038e 0x564cd875f00ce) (w 0x660b281b504c9 0x8ea00dc3610c65 0x1a9c331805f03f2 0x10e26c82e08073))))) (q (q (q (q (w 0x44007800b00ed 0x17145c489cb075a 0x118c414405f88c6 0x20bc26d87948107) (w 0x2961e581588133 0x29e3a181a90b51 0x15cc0ba81910b51 0x2c465140b5884a)) (q (w 0xe3450b8849016a 0x219c23587650962 0x29d442440cb88d2 0x2064258838d142e) (w 0x14c2065c4690196 0x29406540d1853e 0x32e45387a4814b 0x22a074c4db0359))) (q (q (w 0x2c344e98a3301c2 0x1d406c40e1826a 0x3ce072808a81b3 0x25a209accc100d1) (w 0xe0c1b44145830e 0x5c658e84588293 0x227a0bec3910891 0x4ce5c18b850266)) (q (w 0x138c0c4c40b1a5d 0x4ce2b88cb10266 0x63607b82870ba1 0x6b6631824100ed) (w 0xc607f80310f91 0x11620ebca5b1061 0x7ea024c0450092 0x4ec5d5830d053a)))) (q (q (q (w 0x19c29741df85ba 0x319408d41e1889e 0x113c42341ed83ea 0x7c20f0c1e110aa) (w 0xb920f8c1c5034e 0x16542f441f98656 0x7642d0802d0ba6 0x140c22585710b92)) (q (w 0x213c42684fb095a 0x151429c853f02ea 0xb6300880f0a66 0x22820fdc1dd05dd) (w 0x1c5415b421587fe 0x15c42bc884d06a2 0x3543348b7d0f32 0xc8c2e3870f0c56))) (q (q (w 0x2c3c1c1884c8437 0x17bc244843b06fa 0x35434981dd0436 0x1c3c38388ab0c56) (w 0x1c0a10dc3230b8e 0x4fc09c873b0186 0x2bac10a845b0882 0x1b3c2d585d5027a)) (q (w 0x1dec2f785e9097a 0x110439d40c38df6 0x30c2bc83511322 0x86c41886fb0ef6) (w 0x19a43218b7d0f32 0xb419185c70e1e 0x158422d40c38a06 0x30e0618ac28273)))))) (q (q (q (q (q (w 0x140c46989a91061 0x2134383801703ce 0xcc01685c70396 0x19da10dc0c30eb6) (w 0x19d4464823b00b2 0xcd419489f7018a 0x1d540f387150416 0x5c3158d290cca)) (q (w 0x72c426821b0ef6 0x24643fd85c70e1e 0xcc1b0802d10a2 0x23bc25680c30eb6) (w 0x14141fc8272805b 0x1240ea4059833e 0x17ac57481bf087e 0x3fc2d982d70116))) (q (q (w 0xbd42b282f705de 0x85409c404982ea 0x69c0e08c2a8187 0xb62ff802c818b) (w 0x2c00780110115 0x3e25b84a70017 0x13641d284650209 0x2a5c31b815c8023)) (q (w 0x448a40218042 0x2e453841059016 0x119403f86a11396 0xb4300803b0592) (w 0x13543968a708173 0xec164802d09ea 0x21dc0cf41398c02 0x179c1df85690d4e)))) (q (q (q (w 0x29c439985d300d6 0x4e420884250856 0x14e40168601020a 0x16942ad80188273) (w 0x21dc5b540198b3e 0x163c00c8569033e 0x204448d8139083e 0x14e464c8a69117a)) (q (w 0x4142e288130ea6 0x6605c802d0c02 0x174c396888317a1 0x6400089190bd6) (w 0x66016803b0592 0x64401b87e31721 0x4e61a582da8173 0x6400784651395))) (q (q (w 0x6fe016803b0592 0x22ac4738a510041 0x1c1c38283350c86 0x14e42e3874b0e1e) (w 0x18dc54b4021819e 0x190c45588e702a6 0x14ec38787070e0a 0x14120eac53900de)) (q (w 0x1b142d986e303f6 0x204448d8a51043e 0x33c01081d50172 0x1e2429c81bf0ea6) (w 0x41427288151026 0x3c1fa84890c02 0x5a010c02d0032 0x1d443ff898503aa))))) (q (q (q (q (w 0x403f89190a9a 0x12ec00783f50042 0xec16480190912 0x660168601020a) (w 0x1c1a010c0350405 0x246c29f85c711be 0xb408288bd1022 0x34420740358c02)) (q (w 0x2f4426c841f074a 0x16c42e9858d0e5a 0x448c85eb1932 0x642df802d006a) (w 0x294201ac03b0592 0x1e24408875316da 0x2942068c48909ca 0x1d443b887fd16e2))) (q (q (w 0x34400089190256 0x12ec00786230022 0xb2400c80350912 0xb430081050076) (w 0xb401d82c9134a 0x15d40b285a88023 0x2e341de40198322 0x1d1201ac4110856)) (q (w 0x4400e40d18856 0x4161f584f4803b 0x1d9c40387f10471 0x1d9a095c869107a) (w 0x1e920b2c83d0bb2 0x1c63b3880700e2 0x6fe43480b1100d 0x1c1436581210079)))) (q (q (q (w 0x4541808be50516 0xf62e3870f0cd2 0x2ada090c46b09ed 0x17e45ba41d58022) (w 0x1e920fdc011005a 0x17e443488070272 0x80e2e380110273 0x27aa105c01107f5)) (q (w 0xdcc00e421b8022 0x87e1b7801c843b 0x2e8a110c2b70039 0x5c00e41398272) (w 0x4bc0d281aa8447 0x2c240820311ca 0x7ec4e584f31712 0xb4111820b03aa))) (q (q (w 0x201c0a58766834b 0x6942fc886f10d2 0x52e0ea80110446 0x88a038c5f900e1) (w 0x82c0a584db0272 0x1d1209cc011005a 0x1e1c220814b9322 0x190c00e80110ece)) (q (w 0x17e40ea85c70e1e 0x1d9c1ce8034834b 0x117416485f910d2 0x69425a8ba509ea) (w 0xb42e3870d0d5a 0x69609c81d50022 0x2a0d5c01113bd 0x136426a81fb95a6)))))))) (q (q (q (q (q (q (q (w 0x1294005420388ba 0x48456984f3083e 0x272c005412188d6 0x117444d8913044b) (w 0x7540088070845f 0xb245f289ec80e3 0x1c3c3348071045e 0x4401681ab0b8e)) (q (w 0x1c619e813903aa 0x692118c01113d9 0x4e4016812100e2 0x3b42f986f680e3) (w 0x19a447385f910d2 0x442e3870f0e0a 0x80c164801703aa 0x74016813900e2))) (q (q (w 0x6143a240718462 0x287c1e641398f4a 0x171c387866510d2 0x8c4110806f0022) (w 0x1c401981ab03aa 0x21a2038c5f9003a 0xcf411185f9056a 0x1c6118801100e2)) (q (w 0x1c40c2c9190039 0x52e0dc814a80e3 0x11744e583a303f5 0x1e1c06d803e834b) (w 0x226c53787a50972 0x41c584800b084a 0x8c410f833d05fe 0x19a403885bf10de)))) (q (q (q (w 0x88c5d1870f0c56 0xb45ba820b1396 0x2464008821b0356 0x1374005403f803a) (w 0xc1c5d941d59226 0x88c2a281d50f4a 0x4840d28ad30592 0x6ac0088b75007e)) (q (w 0x2a01fc02d003a 0x7ee4e589cd0522 0x218201fc5f9007d 0xe5c01a8a1d0032) (w 0x41c0ed8cd700ae 0xbfc26d83510412 0x2df419e87a504c6 0x77433486ad06e2))) (q (q (w 0x171c13b870f0e1a 0x86c3f8820b005a 0x69c01f81470022 0x6600e817500e2) (w 0x1d143c3842b0531 0xd644781b90362 0x145c1c9802b03e9 0x1e941a881c90aea)) (q (w 0x2c26a821d006a 0x6444a80b50b92 0x86c008803f005a 0x5d403881a70416) (w 0x740088bb3003a 0x8c438c825c8033 0xfc00c821b003a 0x2644051402b8022))))) (q (q (q (q (w 0x52c3d284db035e 0x3442d44035820e 0x1e9457585750372 0xd41aa834f1806) (w 0x5740158ac50756 0x13ec2e4870f0c86 0x5945d188e90a8e 0x86c3f880190a8a)) (q (w 0x1c400e802d0416 0x66008803f028e 0xf42e385f51659 0xae01f82c90022) (w 0x6940158185100d 0x88c2a2802d0032 0x8c200cc5f90022 0x1c3c334891916fa))) (q (q (w 0x6ac11185450b8e 0xae00e80190066 0x86c520815b04c1 0x1c1c430806f045e) (w 0x15142e3870d0d5a 0xcc0d5802d0446 0x1e941a882670032 0xb2201ac01d0022)) (q (w 0x1c1419e803517ce 0x6ac11185450b8e 0xd600e80190066 0x45402e80a1003d) (w 0x14641b084e50592 0x1bc2a2802d00e2 0x6401981ab0446 0xdc200fc011003a)))) (q (q (q (w 0x2464118802b006a 0xc6c0ca402b803a 0x30ac1d484a906be 0x18444b5820913fe) (w 0xdc41a887a5021e 0x151c2df89190f0e 0xd62e4830b09f6 0x32c2b984810989)) (q (w 0x10ac3d280e90b52 0x54c3a281b1020e 0x60406780410aa2 0xac2a3830b006a) (w 0x19a410d806f00e2 0x6942e3870f0c86 0x4448c8231003e 0x6ac01682230a8a))) (q (q (w 0xae00e80190066 0x5cc4b5810701d1 0x774020878712ca 0x2bac57387450272) (w 0xac15482d1058e 0x171c38786430cca 0x8c400f81a50436 0x1bc2a2802d1232)) (q (w 0x6401981ab0446 0x462fc8011003a 0x663af8af70eb9 0x1e2a00ec16d0f89) (w 0x50c47a401f81c6 0x78441f402b839a 0xd604e800a805b 0xbba016c02d0eb5)))))) (q (q (q (q (q (w 0xb5c481403d85ae 0x1fcc0198750807f 0x2044019875c8083 0x1c609f83a680bb) (w 0xd9a050c4ab0015 0xd405640a3821e 0x108c0054035815e 0xd60d480af006a)) (q (w 0x2d6392861d0e79 0x2a065c1e71351 0x16842d8858f03b2 0xf8c03b40d18b52) (w 0x58c454407781ca 0x59c025817081c7 0x17240ac87ae8097 0x2e44010850e81cb))) (q (q (w 0x12a010cb070b62 0x266c22f863916a6 0x154c48e404b8b76 0x154c2b8802081d3) (w 0x21340d288328043 0x1a8c22f8aa88273 0x4fe64c82590042 0x1bbc0e783450131)) (q (w 0x20c05d800b0e6e 0x1d5c19283ad08c6 0x14dc09f88371062 0x4e40f38283089e) (w 0x26664c82590042 0x261a05dcb57109d 0x2e3c4184139976a 0x4e404c8163123a)))) (q (q (q (w 0x91204cc99b0176 0x26209cc45f0b76 0x12242ed810d0d2a 0x180c31a81810c06) (w 0x43630e884c8133 0x16ec08b813f8042 0x21320a5cc9904b2 0x38c3fd80211982)) (q (w 0x52c3ad8467118a 0x326412c899b0176 0x180c04c8489131a 0x15cc57980a88133) (w 0x77a054c429011a 0x362dd899b001a 0x26630180990c69 0x1574041872d0015))) (q (q (w 0x17f42b3804b1062 0x1874667884c82b7 0x52c2b3413f827e 0x12243bd875b093e) (w 0x180c244815b131a 0x16ec5bb414b8132 0x21320adc98d1062 0x119c45485530926)) (q (w 0x119c3bd80e301b6 0x2640a5815b131a 0x69441d40998c06 0x180c04c885501c7) (w 0x1ebc21283428297 0x2a0adc6a11052 0x59e26d88c3182e 0x1d9430e88bd10bd))))) (q (q (q (q (w 0x2bc096893682db 0x26040d484db0086 0x1d9406a893d0e86 0x16fc0628c98815f) (w 0x237c29a8d0310ce 0x217c1c180af0c7a 0x12240b6c16d117a 0x2640a5860310aa)) (q (w 0x308a0a5c0991846 0x52c232817182b6 0x264244860310aa 0x308c39680428297) (w 0x1a84414800a82e7 0x5c442a41818dde 0x5c624480990c06 0x18f449e8b610e85))) (q (q (w 0x5c422e883b0ac6 0x5cc3c28765065e 0x26430188550296 0x11940ad414b8912) (w 0x21540a5848902b7 0x26461186030132 0x1d7423c87fc8133 0x203c24a881a8297)) (q (w 0x1254086875a82e3 0x842da410d82ca 0x122464c8259022e 0x32fc3fb41858b76) (w 0xefa0d5c3031066 0x106c1c187351272 0xcf40d580b50296 0x2cd41b682570db2)))) (q (q (q (w 0x100420585a70a66 0x15a400585b309c2 0x17bc46d84af0bd6 0xaf412f845f0b76) (w 0x6ae3d380211932 0x1dda0e4c4970bad 0x72405988331276 0x113c22f80210356)) (q (w 0x20c20d5c4890f4e 0x45c0d5875b027e 0x16ec04c8489030a 0x202a09fc8c108be) (w 0x117c4b0417182e2 0xf945e0812a8357 0x15cc0548b51103a 0x1e9426f84e10016))) (q (q (w 0x154c5e281ef0ca6 0x6ac24a876702ca 0x2a622f899b040e 0x774349890113c1) (w 0x15cc5a883e50a2e 0x1c643cc813d09c2 0x21342a98bc50ff6 0x1d6c42788310c3a)) (q (w 0x4fc0b8899b0152 0x45c04c88c108be 0x15c406840a98b76 0x1a448a40d1960e) (w 0x2ce05983031066 0x1d42095c2790bd5 0x52c30e875f04ea 0x844cd812b15a2))))))) (q (q (q (q (q (q (w 0x8405981170f4e 0x113c0c287a7022e 0x2a405b85bb0132 0x432010c8c10912) (w 0x8408b862d1316 0x16ec24480a9016e 0x2a64718c788043 0x205a059c8e10ead)) (q (w 0x320440c40b7866e 0x1e8a086c0210132 0x174c068412b81a6 0x32640ba8b070322) (w 0x215408688c681a3 0x16fc59040218042 0x4fe0008ca2821b 0x52e26a84d90879))) (q (q (w 0x20620b2c3850465 0x61604c8171802e 0x21cc3c2849f01c5 0x8404c8819027e) (w 0xab408486a881c7 0xe6c57886b7041a 0x2dc0fc8165077a 0x18f431f88d70d56)) (q (w 0x26fc3d181b9154e 0x13d45b084110e86 0x354037886b0912 0x20ec24d848f0eca) (w 0x14f409f8873034a 0x8404c8819030a 0x235c2f082e4816f 0x42606a8aa70c7a)))) (q (q (q (w 0xb4404680ab0b25 0x4240dc87430faa 0x10c3d184250ae6 0x219c05b84d909b6) (w 0x187442f813f10e6 0x61407181a51076 0x8404c88190eca 0x9942ba85108157)) (q (w 0x2b1431e817711ae 0x1c640dc8805154e 0x1ebc3a189bf0f46 0x151c06a88c316c2) (w 0x187442f85c909f6 0x2de3b281a51076 0x2a9c31e88d70a21 0x16a416887430372))) (q (q (w 0x10c3d184250ae6 0x151c27d80b709b6 0x35430e885f0156 0x61407181a51076) (w 0x26424488190eca 0x86010898d0042 0x3ec5a980d901e5 0x51c227883b13fa)) (q (w 0x219c29b82a08157 0x111405e807706fa 0x20ec4fe80fb16a6 0x840a38489089e) (w 0x38e24289ee816f 0xfd420987af076e 0xbfc01281070916 0x65433486ad0072))))) (q (q (q (q (w 0x2f437386e510ee 0x150c1c184930a0e 0x1e140f3886b0912 0x31e443385bf092e) (w 0x15a43d188050696 0x236c2f78ad11232 0x217c05b84970f0a 0x1224439801710a6)) (q (w 0x17ec42a80991032 0x52c279402590aa 0xaec40287ed10be 0x122407a807710ce) (w 0x20ec19c818508ca 0x8403f8873093e 0x3ec01280991032 0x1224227849f1076))) (q (q (w 0x8403f8873028e 0x26601280991032 0x1e1405bc46503f5 0x2c0c01080250132) (w 0x26443a140218042 0x1b74274841b004b 0x54444686430bea 0x297a04cc0cd038e)) (q (w 0x3440c88571177e 0xa2408e40d182ea 0x18fc46b888711ce 0x92079c63d0c76) (w 0x42c30d80f30882 0x33443580210132 0x116a079c1c702aa 0x29b407dc2150b56)))) (q (q (q (w 0x41c25e8a5f0bd2 0xd444468c990af2 0x3ca084c33d06ae 0x34442f867f0a6a) (w 0x33406987a30212 0x3ce0ba8785038e 0x1961c2806514a9 0x14446833d0131)) (q (w 0x71c435802100ca 0x3cc002c83b019a 0x219c65188c70f0a 0x10b2032c76510aa) (w 0x25cc2d382a70136 0x69c0e0858d0ce2 0x82408386f88133 0x29b41d2867108b6))) (q (q (w 0x264425e8a5f123e 0x16fc08480991932 0x5d453b8805034e 0x33442a81c7000a) (w 0x1e140ba8a77100a 0x2012002c0650eca 0x143d1891901a6 0x1d943c280cd10aa)) (q (w 0x21fa002c855118e 0x1e9c0cd8395010e 0x20ec25f80d117e2 0x19646d80bd01aa) (w 0x1403289bf0255 0x1f0c651876510aa 0x2a02002c8550c66 0x19646d84bf117a)))))) (q (q (q (q (q (w 0x201410881e50471 0x29b410a886714fe 0x12ac25e8a5f01ca 0x21ac2b88cb1117a) (w 0x1bc0ab863b110e 0x21c45c885e810f 0x7fc044824c810f 0x30c2c789ab04ca)) (q (w 0x169445e8ae314be 0x22616885c30ae2 0x1d0c044829710bd 0x13a440284110836) (w 0x21c3d184d101a6 0x190c36e863d0042 0x3340e3806f02ae 0xdf46048b0e810f))) (q (q (w 0x20ec30e89d110be 0x55c31e88d7010e 0x231c06681c700de 0x215400287851032) (w 0x21e42a801b0eca 0x2f442f81bd1171 0x19425f88bd0f46 0x1442a8765137e)) (q (w 0x21544638819010e 0x8540c4845280cb 0x22f44f484c10b56 0x231c044c5711962) (w 0x11dc30e809990be 0x21c40c80651076 0x6c3b2800510aa 0x146c0b2400590aa)))) (q (q (q (w 0xcf44454065870a 0x2014087836f02ba 0x69400240878eca 0x20ec0438ca081a7) (w 0x24640b8881901a6 0x5cc22b40879032 0x20ec22e89091242 0x602069c087000a)) (q (w 0x3ce22e84b30296 0x18f420f893d014d 0x20ec45e856318d6 0x21c002857101e6) (w 0x21a053c1910eca 0x29c61141098bfa 0x29e0438785065e 0x242447c84b3172d))) (q (q (w 0x34e002883b01a6 0x2944364862b1525 0x424439410b8eca 0x29c42f810b01a6) (w 0x29e04380210f0a 0x21c00286051845 0x253c05740d3814e 0x69441d80d50706)) (q (w 0x21c00287650042 0x29c069885f1846 0xcbc69840a7810e 0x21c3c2804d019a) (w 0x20ea053c765014e 0x1425d81a502da 0x21c61180a7010e 0x2bb45a98076800b))))) (q (q (q (q (w 0x21e07a817c80ef 0xa4a053c52111c9 0x2ac0688a5f0fca 0x20ec4fe881901b2) (w 0x2ae2278005028e 0x2a4222838d10bd 0x4dc2d240af897a 0x854223840708aa)) (q (w 0x32c42b887e50252 0x32b442f8133010e 0x26fc3d1834b01da 0xd7405580af0f5e) (w 0x27f443388051032 0x113c00281471076 0x1c22043c855118e 0xdfc56b851f0736))) (q (q (w 0x1a14363843b070a 0x29645b1868b0dd6 0xa8c1b640ab81b6 0x9b41f385a50b26) (w 0x32c42b888bd1406 0x2bc19c8872815f 0x84429e885f0156 0x21c21c817104ea)) (q (w 0x20643c2886b0042 0x1da043c867100a 0x113c0a389fd14be 0x235c0c1877480ef) (w 0xd2c5c582ff0d16 0x41c26387a3036e 0xe945b98b670d5e 0xd74072885f00ee)))) (q (q (q (w 0x51c227883b13fa 0x1de2df8785000a 0x36c64f849310bd 0x231c3c280770872) (w 0x2154402808702e2 0x1e8a03bc8191232 0x3b41a585f3014e 0x2d8c33e888711ce)) (q (w 0xce440280170a7a 0x219c0d2883b0f0a 0x1403b807f10e6 0x2b9455e40879032) (w 0x119426d812f1136 0x131c5c440a780fe 0x2c242c0800b0bee 0xbfc10481070a52))) (q (q (w 0x29c3d1834b05fa 0x221c38b84fb0a8e 0x2d8c0a4867d10be 0x201404385bf002e) (w 0x69419c883b145e 0x119403f88731396 0x1e14002881900ee 0x31aa03fc60300ef)) (q (w 0x21e232815b1396 0x215403b8c23000a 0x3ec3d7407780fe 0x32c42b889e914da) (w 0x206203fc8db121e 0x72c43940a7937e 0x328c13a85fb10be 0x206443384611076))))))))) (q (q (q (q (q (q (q (q (w 0x231a055c171000a 0x9d404c40af91a6 0x38440280af1076 0x219c03b80050156) (w 0x215400d81711032 0x2660028077016e 0x2ae42a801b02e1 0x2b040f3823f0e85)) (q (w 0x243c03f87af10be 0x4bc04c807711b6 0x14469883b000a 0x2ac42a88c700ee) (w 0x16242fb407f8b72 0x38c0ca40af8dfa 0x104c26087af076e 0xbfc08380af07ea))) (q (q (w 0x1c6c05e80c91122 0x124c01c868b0d4e 0x79c2a183830196 0x201442f834b09a2) (w 0x246446d883b193e 0x2642df851911a6 0x2064463800500ee 0x2154055807f0f46)) (q (w 0x1dc00280b719ce 0x10cc1d089b4800b 0x1aac36e8a9f09d2 0x55c1bf863f0c86) (w 0xe6032806f14a6 0x22ac4738acb152d 0xec431e863b0826 0x1bc52981570072)))) (q (q (q (w 0x19a410882168073 0x44c54b40658c56 0x1fe52d800480ef 0x19410886f10a39) (w 0x2ae42d88330133 0x12057c5bb1315 0x8a40fa40b78246 0x18a43bf40c983a6)) (q (w 0x2c0440f40cb8326 0x266c00a88590196 0x1aec37c40cb8aa6 0x1df425e80cd0016) (w 0x1bc580804b06ba 0x2dc2dd875d10c2 0x2a025c00508be 0xd7425e80190d76))) (q (q (w 0x12c03487670152 0x1422f85bb1336 0x32c2fd80b70422 0x6605b80050aa6) (w 0x5442c861d1069 0x160c03b404b9336 0x19405586f90d92 0x216c419806f01aa)) (q (w 0x1d5a03bc2110eba 0x1de03b813504ea 0x2dc01080190096 0x6600285530a66) (w 0xe40de81d11925 0xe63ae883317ba 0x153401c861d1229 0x9ec4b880b48153))))) (q (q (q (q (w 0xe405487570ea2 0x153403f804b0073 0x113c29985530032 0x6600280b70042) (w 0x1942c186c9152d 0x1be4089853d0132 0x1da032c21100de 0x2474057804b0a7a)) (q (w 0x12c29e803880ef 0x247403b854d1316 0x16ec010844f0032 0x213200cc005016e) (w 0x213c3fd875b00d2 0x266c22f88c5034a 0x213430e88308073 0xe4034c98d0097))) (q (q (w 0x19201cc39f0aa6 0x214441887fb065a 0x266c58d8bc5109e 0x1945c7804a80cb) (w 0x2e3c3ad404b923a 0x8400c80390096 0x13f200cc0b7000a 0x2dc03f85b517b2)) (q (w 0x16d2010c0050032 0x844078b1b14b6 0x6605b80050032 0x5ac3bf40218c06) (w 0x1a201cc8590176 0x8403f8123015e 0x6943ad404b800a 0x1d1a010c04b0042)))) (q (q (q (w 0x892032c2e910da 0x118c1d68065084e 0x68c39286030eb6 0x2e8437386650c56) (w 0x14f40f380210eae 0x48c025875f0eba 0x64002899b015e 0x1f34002c0051606)) (q (w 0x8654c88488033 0x3343e0404b800a 0x1a6052830480cb 0x1e8a032c33900c9) (w 0x21241ce80a70f6a 0x20644338ca3000a 0x95414a816e80ef 0x46432286fd0b12))) (q (q (w 0x1a1c21a84370bee 0x18ec32886210e3e 0xe645f386910cd2 0x1ed4032834b16fa) (w 0x270a032c4d30222 0x74c014807d008a 0x17040e281f112e2 0x14640d38065100a)) (q (w 0x14424817500ee 0x21cc05387a30eca 0x206400c8855027e 0x201405880648053) (w 0x1442480a70f46 0x215409f88730eca 0x28c401488190032 0x11620689108053)))))) (q (q (q (q (q (w 0xa4025c5fd0095 0x12e02581708053 0x24203bcd211845 0x10ac6178081008a) (w 0x217c3a1858105a2 0x1d544b680930bee 0x35c46b86510e3e 0x233c34586910cd2)) (q (w 0x1e8c08f834b112e 0x48419c84c71862 0x21ac09f8ad310e6 0x11ac02580051092) (w 0x1e14014801910aa 0x11403b8818808b 0x11600c88550052 0x2b4c0608b130f5d))) (q (q (w 0x11407884b508d6 0xa400c8855100a 0x66002884914e6 0x21ca014cca31415) (w 0x2124022c03b18a2 0x1f7a00cc019000a 0x4543ff404b8966 0x49a03bc99b002a)) (q (w 0x1efa03ec019000a 0x1fe00c80050006 0x2063b380671035 0x2463ab80671015) (w 0x24e00281270acd 0x139404940998032 0xdac3ac40938032 0x2a62de8244814f)))) (q (q (q (w 0x206a055c0031095 0x23144db40b5824e 0x266c59e84710162 0x19c055842f107a) (w 0x11c40548198816f 0x3060c385d08153 0x6400283d31019 0x3465a187f88197)) (q (w 0x34e4cd8b430ffd 0x1b042cd80670f21 0x19c3a440d5812e 0x2d0c3a840d78f22) (w 0x2a43fb406780ce 0x366234826e8153 0x6400280ab0202 0x3862fe80aa81b7))) (q (q (w 0x36e00280db105d 0x1fc41f80cb01a1 0x36c00c8005105e 0x32e56981d480ff) (w 0x1400c80e100fd 0x1400b880c80ff 0x6400280ab0bfa 0x2f141e987f881a3)) (q (w 0x1400c880d0046 0x17f4068807f0872 0x1fe00c80050156 0x640028127100d) (w 0x6400b80b481a3 0x19406f40b5800a 0x36e03f80191336 0xe743da85fb044d))))) (q (q (q (q (w 0x291c621807f01b6 0x2d4633801902c6 0xe743da805a816b 0x6403f899b106a) (w 0x36e5e2819880b7 0x11a406d805b0fed 0x16e00c80050202 0x32e25a80cb09e5)) (q (w 0x202a06fc7910ee6 0x58c05a805b16fe 0x16e03f842f0032 0x1cc2c78423075d) (w 0x326401a800b0136 0x12fc0d48b4f126a 0x1e6439d84c70ace 0x347c22885fd0ef6))) (q (q (w 0x141ce82131306 0x213c320811502c6 0x1a4431086031336 0x6402d807f18c2) (w 0xd602d86031062 0x182402d407381a2 0xd601a87fb00e6 0xd202dc5fd00b5)) (q (w 0x18d201ac05b0126 0x291c01a405b80fa 0x1fa01ac01902c6 0x6fa01ac035085e) (w 0x644cd8005024e 0x1ce2fd807f006a 0x213c40980dd0ffd 0x26da049c0191336)))) (q (q (q (w 0x24c05887fb19b2 0xd403f8019000a 0x1dfc23480ca8127 0x1943d488350f3a) (w 0x213c3ff8077085e 0x1cc04981bf00de 0xd400c899b00fe 0x104423484f680cb)) (q (w 0x21f41ad87f7098e 0xe7429e806f085e 0x2a03bc0b10ff6 0x2b4c48981d5138e) (w 0xa944d0809388d2 0x2c43fd800500ee 0x1de00c807f006a 0x6e43b886250e61))) (q (q (w 0x11a4049878f0362 0x1fec03b89a10137 0x1fc01a80650162 0x2f62032c0730032) (w 0x213c4b7803919b2 0xd4032860300de 0x1fda01cc0191336 0x1fec217856719b2)) (q (w 0xe405885fd00e7 0x19403f80190c06 0x1f440f4039806a 0xe417c80d3109e) (w 0xe2032c0191336 0x1f427e80779232 0x2d6269887c80fb 0x22e406680df0222))))))) (q (q (q (q (q (q (w 0x30ba065c39d00de 0x1e443a081b10f1a 0x154c40880cb0126 0x1dc4078bd708d2) (w 0x16f401a807f00fa 0xd603280190072 0xd4301805b0031 0x6421780da806b)) (q (w 0xd4002807f0072 0x17ec0938080806b 0x180c00280350032 0xb423481008073) (w 0x16e00c8005006a 0x29c00a809301a9 0x17f400c8005006a 0x19c2fe806080cb))) (q (q (w 0x2640328019006a 0xd401c802d00b6 0x261c31a405b800a 0xe402d80910eae) (w 0x29c21780350032 0x35a002c005006a 0x5fc01340198126 0xe62708070806b)) (q (w 0x59a002c0110009 0x564005405b921e 0x1174259818080c3 0x19e2e486f280cb) (w 0x1dfa038c4bd0141 0x283a03bc8690176 0x274007407d97f2 0xcc581863280ff)))) (q (q (q (w 0x2c0c44c8855000a 0x1404a8011000a 0x2043d080948103 0x1401f4081800a) (w 0xe040b0808a807f 0x24940e981f5008e 0x1401b819102ea 0x15c42f680668127)) (q (w 0x126002804880cf 0x2560088a5b10e5 0x12204cc1390c65 0x25404c8005006e) (w 0x26607988548093 0x25400881390092 0x4431980988093 0x1e8a04cc0e9012a))) (q (q (w 0x4dc56d845b150e 0x163c40285a50422 0x110c0fe82651592 0x16c410a81c707d2) (w 0x219c03887850b56 0x1a7457185e9117e 0x15c40338cb1117a 0x1409f885500de)) (q (w 0x26402480810eca 0x12652d8011012a 0x8602480110041 0x843a780931035) (w 0x266c5e281be80cf 0x2ac040876700ce 0x49a033c0490042 0x8603380210092))))) (q (q (q (q (w 0x17ec01040498bfa 0x1c6008876480cf 0x124040c0111031 0x14ac20883b88127) (w 0x137426b8060812b 0x24c019807080c3 0x8044af4093800a 0x1417a4099800a)) (q (w 0x7d461c81d2813b 0x2740c88175124a 0x12440c8005006e 0x69442a40a18022) (w 0x2ee008884900ce 0x169c242858b0015 0x23c168842b16c2 0x12440c81950336))) (q (q (w 0x13ec18585470132 0x24c05d80b110ce 0x215403484b50142 0x1407e801100ce) (w 0x994575804e80d3 0x121c0bc817b1056 0x151c04c89110f5e 0xc2c1a8806109f6)) (q (w 0x2b4a027c0050b56 0x33440514061814a 0xe5c458408f8696 0xd8c2fa887d0f7a) (w 0xb5c10c4099822a 0x162c13287af009e 0xc2c1a884fb0b1a 0x26431d404f800a)))) (q (q (q (w 0x45403781c30dd2 0x17ec42a804f004a 0xc2c04787a306a2 0x1e142a385fd1032) (w 0x2ec058886700d2 0x8404980a100de 0x215403080050022 0x9600880210bf6)) (q (w 0x74c49280470115 0x2740c8817503ea 0x28c2023c005006e 0x9400888050092) (w 0x92027c0c1004b 0x3642e8406181d2 0x94010855300c2 0x13c234880e8043))) (q (q (w 0x2e52023c025008e 0x94016804f88d2 0x2c4027884e80c3 0x944cd804700c2) (w 0x1240108067089e 0x19c02787fa8043 0x92010c0250042 0x7b2010c021178a)) (q (w 0x2032012c08b00f6 0x11e00287590066 0x443b280331031 0x2e2024c0050036) (w 0x1f8c395404f800a 0x64401b802105ee 0x11dc0444061800a 0x206446380210fbe)))))) (q (q (q (q (q (w 0x1240a384e50036 0x8e4433401b8022 0x267464f81dd006e 0x71c46380050042) (w 0x51c00d87851842 0x2014010883b0092 0x2f6441e401b8022 0x1401e40498042)) (q (w 0x10bc5c380aa807b 0x17ec00d85530092 0x172c2dd8bb88037 0x19e21780aa8093) (w 0x1a60108b2f0ead 0x1a403dc0111075 0x1a6010801b1062 0xbca044c00505dd))) (q (q (w 0x141784093800a 0x27600282f68133 0x3aa050c00501f9 0x1407f40a3800a) (w 0x2e600282d4814b 0x1e2a05dc00505ad 0x1435840c1800a 0x33600287d28197)) (q (w 0x1d32068c0050fdd 0x143e240d3800a 0x35e002882081ab 0x149206cc0051059) (w 0x143db40db800a 0x37e0028c8e81bb 0x21c2070c0051195 0x1440140e3800a)))) (q (q (q (w 0x3a60028b9281cb 0x1b82075c0051215 0x1418940ed800a 0x3ce00284a281e3) (w 0x152029c00500a5 0x142ee4055800a 0x3ee002847281eb 0xc2a07ec0050645)) (q (w 0x1407340ff800a 0x3de00280f681cf 0x259207cc00501f1 0x1401b4109800a) (w 0xce0028032806f 0x632003c005000d 0x1411b410b800a 0x44e00281f68223))) (q (q (w 0x7200fc005003d 0x14015401d800a 0xc600280308057 0x10202ec00500b9) (w 0x13c07d4005800a 0x46600888548083 0x1194581842b0685 0xacc0368a8a823b)) (q (w 0x4429e811d0e86 0x2c0c10883410232 0x6c034842f0812 0x2c0c040804101f6) (w 0x1a421780330812 0x1b658d80708083 0x84020875b07de 0x51408c40418036))))) (q (q (q (q (w 0x11940284081805a 0x44c01280750236 0x17f43d54025806e 0x840198081004a) (w 0x960c885190036 0x6c3ad8b8f00e1 0xe3c02080250322 0x960208069004a)) (q (w 0x2c0c01980111415 0x1d6108861680a3 0x1443d585fd0081 0x14602080210066) (w 0x6c028806d0eb5 0x17f44df875280db 0x1b43ac80970b36 0x96020802500a2))) (q (q (w 0x6c427899b0231 0x32dc02a4041804a 0x219a028c02101fe 0x2b8c58d80510022) (w 0x3ec2178571045a 0x10401280690bfa 0xcc0088b2f1032 0x23f40f940418082)) (q (w 0x1c202ac529162a 0x94020875f1336 0x1e6414d894c804b 0x154c0244041828e) (w 0x6c010801110aa 0x21ca024c025028e 0x12458d804f0022 0xfc0f5404f8bfa)))) (q (q (q (w 0x31459382650ae6 0x13ec07f85c90b7e 0x18ea034c03710ce 0x30840268aa700ea) (w 0x4441d88730c0a 0xd040a38b1b0042 0x1c607c808a80db 0x21cc2b88ae300a1)) (q (w 0x2c6c036801110ce 0x94024804f0bfa 0x146010820a809f 0x49c3ef406d809e) (w 0x1b42fe802116b2 0x23f4064404f809e 0x1a40ba851903a6 0xdc0c880111032))) (q (q (w 0xde0248b1b009e 0x2a32034c105175d 0x42432c835f0cf6 0x77406e82691322) (w 0x278411e806312d6 0x6e433386410e86 0x184456d868f0d22 0x20ec27f819d021e)) (q (w 0x14f4108806f0042 0x44012804f1032 0x328401b80491636 0x2c6c008804f1032) (w 0xc7c0cb40638092 0x99401f81eb0e22 0x3fc27d80550b1a 0x219c2df85c90a8e)))))))) (q (q (q (q (q (q (w 0x1a40f540559636 0xdc401f85970b32 0x13ec615852904ca 0x16fc2e4854701fe) (w 0x34aa01fcb1b10ce 0xc840e181af020e 0xfc10489910e86 0x16443d184db06a2)) (q (w 0x172402a87851842 0x51c031886701fe 0x13c40c8025006e 0x2c6c01080111076) (w 0x843d540378092 0x1260588848807f 0x3ac05881dd0455 0x84402485530b96))) (q (q (w 0x144010803f002e 0x96012804f006e 0xfe010876f0605 0x255a024c0bd0131) (w 0x94181803f1336 0x9601b80510042 0x1fec58d80111009 0x1fdc107801b004a)) (q (w 0x21ca00dc0250042 0x5a418c40258ace 0x318c47d8ae8806f 0x251400f84650222) (w 0x170c22780b901c2 0x1ea00fcae30036 0x170c4c5403f8042 0x339a01fc01b007e)))) (q (q (q (w 0x107c061404f8022 0x6c2e188bd001e 0xdfc4bd40518ae2 0x3c21d818b07ea) (w 0xabc1b288bd0912 0xbe4227854d0556 0x18f4455864b0f0a 0x1d943028c21154e)) (q (w 0x6c003803f003e 0x281c51e400f80c2 0x1cb44f4809300ab 0x84007878303ba) (w 0x219c29e85710172 0x2a9c31f866700a6 0x7c3b286051842 0x18400d8007007e))) (q (q (w 0x5041548050801f 0x1cb402a40518036 0x1f412c80f315d2 0x25dc3c1820903ba) (w 0x199c00787a300a2 0x1d94553853d0c7e 0x15c400f8c2115c6 0x4443388730c0a)) (q (w 0x1c02980b90042 0x184027803f0036 0x2d62007c0af0bfa 0x17f40078021005e) (w 0x332007c01b178a 0x3c42e180d30286 0x6c00888191092 0x24643d5401f801e))))) (q (q (q (q (w 0x6c010801f089e 0x3e00d8bc5001e 0x46200dc5fb01f5 0x36c102401f8c66) (w 0x28c052808a8043 0x2ec010803c805f 0x28404c4021801e 0x13e2c5855a807f)) (q (w 0x162028c0e700e1 0x14e47386ab0a6a 0x7e00f80fd0f95 0x9bc05540558246) (w 0x15600f805500b3 0x7a030c5fd01f5 0xc40d6406394b6 0x117c2dd85c50172))) (q (q (w 0x1a6581801e8063 0x7c30180df0fb9 0x122447180b280db 0x1a9c43b80d1033e) (w 0x14dc1c187251912 0x1d5c3ae875f0832 0x1c600780331336 0x96c2db848308b5)) (q (w 0x3d403840758286 0x7c031806d001e 0x2c1431a406380aa 0x1c600f806308be) (w 0xe606c803900a1 0xacc266810708b5 0x14203dc75b0e76 0x27403d8085031e)))) (q (q (q (w 0x4f41cb803d0072 0x177c02087e703ba 0x236c005806f0706 0x8442fe8857095e) (w 0x266c42785370b76 0x21340388831003e 0x15403180690eb6 0x2f42c24039801e)) (q (w 0xe0c2fe88570182 0xe43fd800700de 0x1c441880690eb6 0x266c427884d0a6e) (w 0x18c4078055003e 0xe6c3354007801e 0x67c0f18491093a 0x27c2ef8a530fce))) (q (q (w 0x21444268c250706 0x1d6c03782110ef6 0x213c2fe81d7001e 0x1c165801f1336) (w 0x154031880f00d2 0x124424e80528073 0xf6529863b0c7e 0x27c03785fd02ae)) (q (w 0xc44188c250706 0xb2c01c87fb001a 0x1c3bd80690eb6 0x21444268055101e) (w 0x7c4cd8063109e 0x84456d4007801e 0x318c03a8204801b 0x3f406580d500a2)))))) (q (q (w 0x343fd80e90172 0x10643cc873b0372 0x16ec17d89bf01da 0x154037899b109e) (w 0x7c00380330eb6 0x1cea018c00f00c6 0x294c3cc81c313aa 0xe6019875b0b22)) (q (w 0xe424f80fd10ad 0x21341c1875b00de 0x3c0198c250ef6 0x296c41880311586) (w 0x15400f8063000e 0x4c4003c01f00b2 0x63 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139103321989175),(1,139104932773974),(2,100059853537304),(3,1835094),(4,66498963696980992978034821),(5,14631420108),(6,31131869181589988288176136),(7,229),(8,121),(9,139103321825437),(10,136896043286552),(11,1581096),(12,9187491975725798637592),(13,16912228376),(14,12282339368),(15,2031840),(16,12550766633),(17,8412679184485817065497),(18,138546787582048),(19,1139536065151549495),(20,136347831435318),(21,118209782013992),(22,123159664394264),(23,14295408774),(24,16644833377),(25,1581209),(26,9335174021313669537847),(27,15384854805890692538397),(29,2072663),(30,3969915143323993326971242955867789213518954504),(31,14295646365),(33,9150598493086072537208),(34,136351723749463),(35,117653516058648),(36,1458197),(37,9335169517714511937656),(38,9150287705672744706081),(39,9150661548979286302761),(45,9335065932173900243101),(46,125351036977176),(47,136904298971351),(48,16911966232),(50,1139534415682789589),(51,136903559970901),(54,15033958497),(57,9187298272015702220854),(59,1035896090862026780),(60,3800484190578979160095),(63,9335065932719897845903),(65,1121520017039089871),(67,9335169517714108784760),(68,1458340),(69,9798992004),(71,3209981183849343950856),(72,1121512861085466648),(74,812160605417806227394980773896),(76,1458324),(77,75263934265210615235878937),(79,883921228384465493429028364313),(83,117655797940248),(84,616561847306179106370759344168),(88,463918594066292761),(90,26296719264920736071073800),(91,616561847306179128913431961625),(92,1499315),(98,1108012517094187048),(99,76170886951889318751567911),(107,125359091261597),(109,1458309),(111,139104932593728),(113,1139548706716352662),(114,1139534411790000276),(119,1581231),(123,14295441557),(125,16912449560),(128,16711876648),(129,16980582487),(133,136903694917785),(134,1040453574142976135),(139,16712122408),(146,138555177050236),(147,16980582614),(150,9150296712871999447073),(159,1139547060267655288),(175,136904298405928),(177,16712015912),(184,136347495432232),(186,12953460776),(204,9187505487084369928276),(207,1603340847884836949),(208,1013428123859877912),(210,15101255893),(212,11879456808),(217,117660630098006),(218,11879702568),(223,76170812957718852141391897),(224,127005338427432),(226,127005875298344),(258,1026915284114505769),(289,93695551328666361425813529),(320,116558836457502),(322,711654513232584737),(326,1135037413527888044),(351,262462935623779314522724147206),(352,139104932921564),(385,116556286443604),(415,1396151622303997977),(470,136904298946775),(599,16980336797),(644,139103523487844),(659,1026944424527986788),(662,626429095676337525909019066376),(678,7181353014),(706,5131707151780557174380119403429896),(781,222652312633348),(792,123153624596567),(800,3514649),(819,3481897),(822,138555177050177),(853,3481929),(886,3481959),(945,139104060448925),(981,117661972824128),(985,1126035162209747122),(1002,1071986468787331217),(1091,3383607),(1093,154485544902678),(1106,3800484194429417340950),(1122,16711876791),(1133,16980222109),(1139,3383655),(1144,139104999973021),(1164,1581239),(1167,1116971880478351369),(1176,1026920776303419446),(1196,819741999438700567),(1211,10920940892388331929625),(1216,1139534415682314385),(1218,6715317487940734992405),(1222,16711950551),(1224,12953567377),(1225,1581229),(1227,136905708282069),(1228,14905446628855839596585),(1229,2040039),(1232,116560447070262),(1233,1040455223477985487),(1243,117661972742198),(1247,1581215),(1248,2924825),(1258,12953313425),(1264,10920936392636995239961),(1301,8523395679932774604932),(1315,16712007863),(1317,1612345298226176038),(1321,27808430103891370167140360),(1332,16980345019),(1333,13208337187766832390185),(1337,136353669906519),(1367,105015575683230),(1377,123158255108150),(1392,2029285980340234665992),(1398,8412697201091873980564),(1399,10330469431197724491796),(1409,16711868569),(1432,33249297426092078395867158),(1439,1860047126223708230),(1449,120960776315013),(1456,123709958094993),(1470,170427993546777),(1479,136904768757975),(1493,118209782268051),(1552,9150287705672744869909),(1553,138555109081153),(1555,5829873772402676318229),(1558,9150598491985956544632),(1587,15033958525),(1612,16980345006),(1644,139104932864213),(1665,16980402396),(1679,1261043631469543441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2676430 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x26200dc1030035 0x2cc201cc2c1087e 0x5d40b18041818e 0x6fc1ce8535114a) (w 0x113c093886110d2 0x3c08a82f91336 0xc4003801b0996 0x104452405180da)) (q (w 0x106007839d0a6a 0x201a028c5fb00a1 0x58c2d785bd0072 0x6fa01cc1170202) (w 0x266c22781271232 0x2a201cc01b0072 0x113c0338039016e 0x1b4018801b0066))) (q (q (w 0x6e2fd8051000e 0xc6007850910c1 0xe600d8631000d 0x31c525405198ce) (w 0x14d41ce88e7167e 0x1240a74053801e 0x70c03580530c76 0x1dec3cc89d50e76)) (q (w 0x16bc020803f09a6 0x2c408b817502c6 0x176c227802d022a 0x266c42780070072) (w 0x14400f801b109a 0x6c0288ac3001e 0x7c2178830803f 0x149a003c0070036)))) (q (q (q (w 0x3c00388410022 0x39400482048037 0x6c22780308013 0x3c2fe805c803f) (w 0xc62fe801e805b 0x1ff41ba80b102e9 0xb401888111232 0x266c42c801b003e)) (q (w 0x6e007801110be 0x21a00fc4bb00b5 0x17f407d80071606 0x236c041800a805b) (w 0x1a005c3ad0976 0xb43b28031931a 0x2062016c011014e 0x440d080331606))) (q (q (w 0xb6003802d008e 0x2eac07181c50f65 0x7406d808b0276 0x3c05c85c30056) (w 0x2d4c2528aec803b 0x43451589a3005e 0xae007845d09b6 0x1d0c0cf89c11a3d)) (q (w 0x10c062898110ce 0x326468185ab0ad2 0x12ec478876311b6 0xbe2728025131a) (w 0x2bbc31d8887067d 0x20ec01787851842 0x26340a3810f034a 0x2d8403f80ac805f))))) (q (q (q (q (w 0x15c48f842b0352 0x161401cc4db131a 0x13441d80cf0706 0x136c00f80650f0a) (w 0x51c4c6802f0f46 0x22201fc4e5004a 0x23c42d980db040a 0x2662023c00f0026)) (q (w 0x2fc30d82bf006e 0x5340f482ab0742 0x19044f0897714d6 0x1a3c34886670dda) (w 0x90c108806f0d16 0xd0418188370eee 0x1da01bc10f0376 0x1e144cd806f001a))) (q (q (w 0x2bba006c00709ca 0xdc00680cf1116 0x11c0dd810f034a 0x13940128341007e) (w 0x27c01e400d800e 0x1e74613803782ae 0x266c3ca806f0706 0x1da4142879f034a)) (q (w 0x20ea01ec1470f46 0x14b2024c4db00be 0x51c610804d00de 0x194024805f00a3) (w 0x11c006803d09b6 0x94016801b007e 0x3600384e50022 0x3401ec0df1031)))) (q (q (q (w 0x139400880250002 0x744024001800e 0x1c2728025131a 0x161405e8008801b) (w 0x29a4096838300de 0x4c00584af1076 0x3c0a381a50976 0x6c028883a8013)) (q (w 0x1bc49880368017 0x1ffc3fb8771130a 0x2c4cd8463118a 0x6c0048285034a) (w 0x51c00684e5004a 0x2a004c00f000e 0x136c00f806500be 0x1394012800d0012))) (q (q (w 0x263409f4009800e 0x42a68009007a 0x13940088025005a 0xc4244001800e) (w 0x70404a85a68007 0x1aac64c81b50b1a 0x55c529863f0912 0x20ec0268c210706)) (q (w 0x1e8c015801f0072 0x150c29a802f10ce 0x9409f8819028e 0x1c2998b8f09ca) (w 0x20142a1801c8013 0x42998b8f0012 0x1c27280250006 0x6008802d0036)))))) (q (q (q (q (q (w 0x69400340038bfa 0x18ec4438b7c8013 0x43c0378ae08017 0x43c0058152801b) (w 0x66c04680428017 0x16a2009c42b09ea 0x30b414687d5009e 0x10ac4c88aaf0026)) (q (w 0x308400782d1000e 0x6e43a1800b017a 0x1e8c004883b001a 0x1bc17c85db028e) (w 0x40018819002e 0x20644df8011005a 0x2601880110006 0x2400080110051))) (q (q (w 0xd7a004c007131a 0xdbc07789930042 0x24001880d002e 0x265c01181628007) (w 0x2e00785bd148e 0x400189bf0365 0x2400888490016 0x111a000c007005a)) (q (w 0x18407b846b0096 0xcc40c844f000e 0x40088a730eca 0x139401d80248007) (w 0x400885fd000e 0x9a004c01102e2 0x113c0038c23001e 0x2e0008011100a)))) (q (q (q (w 0x3600784b501ad 0x343c2806f011d 0xc0048001000e 0x29cc00887a3100a) (w 0x20644df80110002 0x2001c0110016 0xe0018011008a 0x57c000842f0ead)) (q (w 0xc003810108d2 0x1cc01381248013 0x58c523844f09ca 0x5d4020400b801e) (w 0x134c21783031016 0x6c4ac85fd0502 0x291c08084690b8a 0x2c2ed800902c6))) (q (q (w 0x2600380010006 0x400185fd0015 0x244df87ab000e 0x4227810108d2) (w 0x19b2004c0070006 0x11a40858751006a 0x1c0018001089e 0x3c01389b68017)) (q (w 0x1c00580118cda 0x2e0018001089e 0x400d80790031 0xc00a8211000e) (w 0x10bc04840138012 0x400580050026 0x336433640058006 0x1c00880070006))))) (q (q (q (w 0x2e0018001089e 0x26fc3bf808f0f39 0x1c0588813001a 0x1e3a006c06f1336) (w 0xe744df8959016a 0x343f9809b0ffe 0xc4cd800100de 0x2c0028009000e)) (q (w 0x2c421783028017 0xc00580090b8a 0x2c4d080050002 0x10bc00040058002) (w 0x142de89970332 0x422780070006 0x1e 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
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
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h36 h41 h44 h58 h59 h63 h64 h80 h81 h92 h94 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have good : Claims4 f s2676430 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4059,(R u1 Z3 1),(R u1 Z3 1)⟩,Z929,(R u101 Z1986 101),(R u64 (R u63 Z3271 63) 64)⟩,⟨Z261,(R Z1128 u94 94),(R u101 Z2311 101),Z3566⟩,⟨Z506,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z2562 u49 49) u58 58),Z3830⟩,⟨Z671,(R u36 Z1724 36),Z2806,Z3955⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4086,(R u1 Z45 1),(R u1 Z45 1)⟩,Z969,Z2046,Z3331⟩,⟨Z344,(R u85 Z1168 85),Z2352,Z3645⟩,⟨Z532,(R u85 Z1493 85),(R Z2619 u59 59),Z3888⟩,⟨Z748,(R u36 Z1775 36),(R (R u120 Z2907 120) u128 128),Z3976⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4125,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1019,Z2158,Z3437⟩,⟨Z462,Z1220,Z2375,Z3708⟩,⟨Z557,(R u63 Z1560 63),Z2662,Z3913⟩,⟨Z787,(R u37 Z1875 37),(R u121 Z3040 121),Z4017⟩⟩,⟨⟨⟨Z153,Z4146,Z153,Z153⟩,(R u85 Z1068 85),Z2253,Z3508⟩,⟨Z486,Z1305,Z2426,Z3776⟩,⟨(R Z615 u92 92),Z1606,(R u101 (R u85 Z2736 85) 101),Z3934⟩,⟨Z895,(R u37 Z1912 37),(R u64 Z3174 64),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4066,(R u65 Z21 65),(R u65 Z21 65)⟩,Z936,(R u101 Z1997 101),(R u64 Z3280 64)⟩,⟨Z285,(R u21 Z1133 21),Z2329,Z3572⟩,⟨Z513,(R Z1388 u92 92),Z2579,Z3861⟩,⟨Z693,Z1729,(R Z2829 u56 56),Z3961⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4094,(R u65 Z64 65),(R u65 Z64 65)⟩,Z980,(R u120 Z2053 120),Z3338⟩,⟨(R Z401 u80 80),Z1182,Z2359,Z3654⟩,⟨Z542,Z1506,Z2642,Z3897⟩,⟨Z763,Z1811,(R (R u120 Z2911 120) u128 128),Z3983⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4130,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1037 u92 92),(R (R Z2167 u105 105) u122 122),Z3451⟩,⟨Z469,(R u120 Z1224 120),(R u63 Z2385 63),Z3715⟩,⟨Z566,(R u63 Z1571 63),Z2675,Z3919⟩,⟨Z791,(R u101 Z1890 101),(R (R Z3099 u122 122) u128 128),Z4023⟩⟩,⟨⟨⟨Z158,Z4152,Z158,Z158⟩,(R u21 Z1077 21),Z2261,Z3515⟩,⟨Z492,(R (R Z1313 u25 25) u58 58),(R Z2457 u44 44),Z3784⟩,⟨Z621,(R Z1627 u28 28),Z2753,Z3940⟩,⟨Z899,(R u101 Z1934 101),(R (R (R Z3206 u94 94) u122 122) u128 128),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4071,(R u65 Z32 65),(R u65 Z32 65)⟩,Z945,Z2011,Z3318⟩,⟨(R Z298 u69 69),(R u21 Z1143 21),Z2336,Z3578⟩,⟨Z519,(R Z1392 u92 92),(R Z2589 u122 122),Z3866⟩,⟨(R (R Z718 u80 80) u94 94),Z1758,Z2851,Z3966⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4115,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z985 u81 81),(R u57 (R u41 Z2070 41) 57),Z3380⟩,⟨(R u1 Z408 1),Z1194,Z2366,Z3661⟩,⟨Z546,Z1513,Z2646,Z3902⟩,⟨Z778,(R u36 Z1819 36),(R u121 Z2939 121),Z3995⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4135,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1041 u92 92),(R (R Z2195 u44 44) u59 59),Z3465⟩,⟨Z473,(R u120 Z1228 120),(R u63 Z2392 63),Z3722⟩,⟨(R (R Z588 u28 28) u44 44),Z1582,Z2682,Z3924⟩,⟨Z795,(R u101 Z1895 101),(R (R (R Z3104 u92 92) u122 122) u128 128),Z4027⟩⟩,⟨⟨⟨Z172,Z4159,Z172,Z172⟩,(R u21 Z1081 21),(R Z2271 u100 100),Z3522⟩,⟨Z498,(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z2482 u128 128),Z3792⟩,⟨(R Z644 u5 5),(R (R (R Z1656 u80 80) u94 94) u128 128),(R u120 Z2790 120),Z3945⟩,⟨Z920,(R u101 Z1939 101),(R u64 (R u63 Z3219 63) 64),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4076,(R u1 Z38 1),(R u1 Z38 1)⟩,Z957,(R u36 Z2022 36),Z3323⟩,⟨Z331,(R u85 Z1156 85),Z2345,Z3613⟩,⟨Z525,(R (R Z1470 u25 25) u61 61),Z2594,Z3881⟩,⟨(R Z722 u94 94),(R u36 Z1770 36),(R u120 Z2895 120),Z3972⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4119,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1011 u28 28),Z2117,Z3427⟩,⟨(R u65 Z443 65),(R u120 Z1215 120),Z2370,Z3670⟩,⟨Z551,Z1519,(R u36 Z2655 36),Z3908⟩,⟨Z782,(R (R u36 Z1840 36) u44 44),(R u121 Z3027 121),Z4003⟩⟩,⟨⟨⟨Z147,Z4141,Z147,Z147⟩,(R u85 Z1060 85),(R Z2220 u105 105),Z3491⟩,⟨Z477,(R u121 Z1271 121),Z2413,Z3760⟩,⟨Z606,Z1591,(R u120 Z2691 120),Z3930⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R Z1904 u69 69) 101),(R Z3155 u127 127),Z4032⟩⟩,⟨⟨Z179,(R u85 Z1106 85),Z2276,Z3546⟩,⟨Z502,Z1341,(R (R Z2487 u80 80) u128 128),Z3817⟩,⟨Z657,(R u101 (R u65 Z1698 65) 101),(R u120 Z2794 120),Z3951⟩,⟨Z925,(R u37 Z1961 37),(R u64 (R u63 Z3265 63) 64),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4060,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z930 u81 81),(R u101 Z1987 101),(R u64 (R u63 Z3274 63) 64)⟩,⟨(R Z270 u5 5),Z1129,(R u101 Z2316 101),Z3568⟩,⟨Z507,(R (R Z1366 u28 28) u59 59),(R (R Z2563 u49 49) u58 58),Z3854⟩,⟨Z677,(R u36 Z1726 36),(R u63 Z2823 63),Z3956⟩⟩,⟨⟨⟨Z61,Z4088,Z61,Z61⟩,Z970,(R u120 Z2047 120),Z3333⟩,⟨(R Z349 u69 69),(R u85 Z1170 85),Z2355,Z3651⟩,⟨Z538,(R Z1496 u94 94),Z2630,Z3892⟩,⟨Z749,(R Z1791 u33 33),(R u120 Z2908 120),Z3978⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4126,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1028,Z2161,Z3439⟩,⟨Z463,(R u120 Z1221 120),Z2377,Z3710⟩,⟨Z558,(R u63 Z1562 63),(R u36 Z2663 36),Z3915⟩,⟨Z788,(R u37 Z1879 37),(R u121 Z3041 121),Z4018⟩⟩,⟨⟨⟨Z155,Z4148,Z155,Z155⟩,(R u85 Z1073 85),Z2255,Z3509⟩,⟨Z488,(R (R (R Z1310 u25 25) u28 28) u58 58),(R Z2432 u127 127),Z3780⟩,⟨(R (R Z616 u80 80) u92 92),(R u64 Z1610 64),(R u101 (R u85 Z2742 85) 101),Z3935⟩,⟨Z896,(R u37 Z1913 37),Z3178,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4068,(R u65 Z23 65),(R u65 Z23 65)⟩,Z941,(R u101 Z1998 101),(R u64 Z3283 64)⟩,⟨Z287,(R u21 Z1140 21),Z2330,Z3574⟩,⟨Z515,(R Z1389 u92 92),Z2580,Z3862⟩,⟨Z694,Z1732,(R u120 Z2838 120),Z3963⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4098,(R u65 Z65 65),(R u65 Z65 65)⟩,Z981,(R u120 Z2057 120),Z3339⟩,⟨(R Z403 u80 80),Z1187,Z2361,Z3656⟩,⟨Z543,Z1507,Z2643,Z3898⟩,⟨(R Z772 u80 80),(R Z1813 u100 100),(R u121 Z2935 121),Z3985⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4131,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1038,(R (R Z2168 u105 105) u122 122),Z3452⟩,⟨Z470,Z1225,(R u63 Z2388 63),Z3716⟩,⟨Z567,(R u63 Z1572 63),Z2677,Z3920⟩,⟨Z792,(R u101 Z1891 101),(R (R (R Z3100 u92 92) u122 122) u128 128),Z4024⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4156,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1078 21),Z2262,Z3517⟩,⟨Z495,(R (R Z1314 u28 28) u58 58),Z2462,Z3786⟩,⟨Z622,(R (R (R Z1653 u80 80) u92 92) u94 94),Z2770,Z3941⟩,⟨Z903,(R u101 Z1936 101),(R (R (R Z3207 u94 94) u122 122) u128 128),Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4072,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z946,(R u36 Z2016 36),Z3319⟩,⟨Z305,(R u21 Z1144 21),Z2340,Z3579⟩,⟨Z520,Z1393,(R Z2591 u122 122),Z3868⟩,⟨(R Z719 u80 80),(R Z1760 u100 100),(R Z2858 u127 127),Z3968⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4116,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z988 u81 81),(R u57 (R u41 Z2074 41) 57),Z3384⟩,⟨(R u1 Z411 1),Z1199,Z2367,Z3663⟩,⟨Z547,Z1514,Z2647,Z3903⟩,⟨Z779,(R u36 Z1822 36),(R u121 Z2941 121),Z3997⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4136,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1046 21),(R Z2217 u105 105),Z3467⟩,⟨Z474,Z1229,(R u63 Z2401 63),Z3724⟩,⟨(R (R Z589 u28 28) u44 44),Z1584,(R u120 Z2684 120),Z3925⟩,⟨Z796,(R u101 Z1896 101),(R u121 Z3137 121),Z4028⟩⟩,⟨⟨⟨Z173,Z4165,Z173,Z173⟩,(R u21 Z1083 21),(R Z2273 u100 100),Z3524⟩,⟨Z499,(R (R Z1338 u92 92) u122 122),(R (R Z2484 u80 80) u128 128),Z3810⟩,⟨Z647,(R (R (R Z1657 u80 80) u92 92) u128 128),(R u120 Z2791 120),Z3946⟩,⟨Z922,(R u101 Z1941 101),(R u64 (R u63 Z3220 63) 64),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4077,(R u1 Z39 1),(R u1 Z39 1)⟩,Z959,(R u36 Z2029 36),Z3325⟩,⟨Z334,(R u85 Z1157 85),Z2346,Z3616⟩,⟨Z528,(R u85 Z1487 85),(R (R Z2615 u49 49) u59 59),Z3882⟩,⟨(R (R Z723 u80 80) u94 94),(R u36 Z1771 36),(R u120 Z2898 120),Z3973⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4121,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1013 u28 28),(R (R Z2143 u44 44) u58 58),Z3432⟩,⟨(R u65 Z446 65),Z1216,Z2371,Z3690⟩,⟨Z554,Z1524,Z2656,Z3909⟩,⟨Z783,(R (R u36 Z1842 36) u44 44),(R u121 Z3028 121),Z4006⟩⟩,⟨⟨⟨Z149,Z4142,Z149,Z149⟩,(R u85 Z1062 85),(R Z2222 u105 105),Z3500⟩,⟨Z478,(R u121 Z1274 121),Z2415,Z3763⟩,⟨(R (R Z612 u80 80) u92 92),Z1596,(R Z2697 u100 100),Z3931⟩,⟨(R u21 (R u1 Z842 1) 21),Z1905,Z3158,Z4034⟩⟩,⟨⟨Z181,(R u85 Z1108 85),(R u37 Z2285 37),Z3547⟩,⟨Z503,Z1358,(R u121 Z2516 121),Z3820⟩,⟨Z660,(R u101 (R u65 Z1704 65) 101),Z2797,Z3952⟩,⟨Z926,(R u37 Z1970 37),(R u64 (R u63 Z3267 63) 64),Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4062,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R Z932 u81 81),(R u101 Z1995 101),(R u64 Z3276 64)⟩,⟨(R Z271 u5 5),(R u21 Z1130 21),(R u101 Z2317 101),Z3569⟩,⟨Z510,(R (R Z1367 u25 25) u59 59),(R (R Z2565 u49 49) u58 58),Z3858⟩,⟨Z680,(R u36 Z1727 36),(R u63 Z2824 63),Z3958⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4090,(R u65 Z62 65),(R u65 Z62 65)⟩,Z971,(R u120 Z2051 120),Z3335⟩,⟨Z375,(R u85 Z1171 85),Z2356,Z3652⟩,⟨Z539,Z1501,Z2639,Z3895⟩,⟨Z750,Z1808,(R (R u120 Z2909 120) u128 128),Z3979⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4127,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1034,(R (R Z2164 u105 105) u122 122),Z3445⟩,⟨Z465,Z1222,Z2380,Z3712⟩,⟨Z559,(R u63 Z1563 63),(R u36 Z2667 36),Z3916⟩,⟨Z789,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3052,Z4019⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4149,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2256,Z3510⟩,⟨Z489,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2435,Z3782⟩,⟨(R (R Z617 u80 80) u92 92),(R u64 Z1621 64),(R u101 (R u85 Z2745 85) 101),Z3937⟩,⟨Z897,(R u101 Z1932 101),Z3192,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4069,(R u65 Z25 65),(R u65 Z25 65)⟩,Z943,(R u101 Z1999 101),(R u64 (R Z3290 u56 56) 64)⟩,⟨Z288,(R u21 Z1141 21),Z2333,Z3575⟩,⟨Z517,(R Z1390 u92 92),Z2583,Z3863⟩,⟨Z697,Z1755,(R u120 Z2839 120),Z3964⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4100,(R u65 Z67 65),(R u65 Z67 65)⟩,Z982,(R Z2059 u100 100),Z3341⟩,⟨(R Z404 u80 80),Z1188,Z2362,Z3658⟩,⟨Z544,Z1511,Z2644,Z3900⟩,⟨(R Z773 u80 80),(R Z1814 u100 100),(R u121 Z2936 121),Z3987⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4133,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1039 u92 92),(R Z2169 u122 122),Z3454⟩,⟨Z471,(R u120 Z1226 120),Z2389,Z3718⟩,⟨(R Z586 u28 28),(R u63 Z1573 63),(R u120 Z2678 120),Z3922⟩,⟨Z793,(R u101 Z1892 101),(R (R (R Z3101 u92 92) u122 122) u128 128),Z4025⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4157,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1079 21),Z2265,Z3519⟩,⟨Z496,Z1322,Z2463,Z3789⟩,⟨Z625,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2771,Z3943⟩,⟨Z906,(R u101 Z1937 101),(R (R Z3209 u94 94) u122 122),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4073,(R u1 Z36 1),(R u1 Z36 1)⟩,Z954,(R u36 Z2018 36),Z3321⟩,⟨Z308,(R u21 Z1145 21),Z2341,Z3591⟩,⟨Z522,Z1447,(R Z2592 u122 122),Z3875⟩,⟨(R (R Z720 u80 80) u94 94),(R Z1761 u100 100),(R u120 Z2888 120),Z3970⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4117,(R u65 Z71 65),(R u65 Z71 65)⟩,Z989,(R u57 (R u41 Z2076 41) 57),Z3399⟩,⟨(R u1 Z417 1),(R Z1206 u56 56),Z2368,Z3665⟩,⟨Z548,Z1517,(R u36 Z2650 36),Z3905⟩,⟨Z780,(R u36 Z1831 36),(R u121 Z2943 121),Z3999⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4138,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1050 21),(R Z2218 u105 105),Z3475⟩,⟨Z475,(R u121 Z1265 121),Z2409,Z3747⟩,⟨(R (R Z590 u28 28) u44 44),Z1585,(R u120 Z2686 120),Z3927⟩,⟨Z797,(R u101 Z1898 101),(R u121 Z3138 121),Z4029⟩⟩,⟨⟨Z175,(R u21 Z1085 21),(R Z2274 u100 100),Z3540⟩,⟨Z500,(R (R Z1339 u94 94) u122 122),(R (R Z2485 u80 80) u128 128),Z3813⟩,⟨Z648,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R u120 Z2792 120),Z3948⟩,⟨Z923,Z1958,(R u64 (R u63 Z3221 63) 64),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4082,(R u1 Z43 1),(R u1 Z43 1)⟩,Z962,(R Z2035 u56 56),Z3327⟩,⟨Z335,(R u85 Z1166 85),Z2347,Z3620⟩,⟨Z530,(R u85 Z1488 85),(R (R Z2616 u49 49) u59 59),Z3883⟩,⟨Z724,(R u36 Z1773 36),(R u120 Z2901 120),Z3974⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4122,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1014 u28 28),Z2154,Z3433⟩,⟨Z459,(R u120 Z1217 120),Z2372,Z3694⟩,⟨Z555,Z1553,(R u36 Z2657 36),Z3910⟩,⟨Z784,(R (R u36 Z1843 36) u44 44),(R u121 Z3029 121),Z4011⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4143,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1064 85),Z2250,Z3501⟩,⟨Z479,(R u121 Z1277 121),Z2417,Z3764⟩,⟨(R Z613 u80 80),(R Z1603 u127 127),(R u37 (R u21 Z2710 21) 37),Z3932⟩,⟨Z883,(R u37 Z1907 37),(R u64 Z3172 64),Z4035⟩⟩,⟨⟨(R Z189 u100 100),(R u85 Z1109 85),(R u37 Z2291 37),Z3563⟩,⟨Z504,(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2537 u81 81),Z3821⟩,⟨(R Z669 u69 69),Z1712,Z2798,Z3953⟩,⟨Z927,(R u37 Z1971 37),(R u64 (R u63 Z3268 63) 64),Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4063,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z934 u81 81),(R u101 Z1996 101),(R u64 Z3277 64)⟩,⟨Z284,(R u21 Z1131 21),(R Z2325 u105 105),Z3570⟩,⟨Z512,Z1386,(R Z2567 u58 58),Z3859⟩,⟨Z683,(R u36 Z1728 36),(R u63 Z2826 63),Z3959⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4093,(R u65 Z63 65),(R u65 Z63 65)⟩,Z972,Z2052,Z3337⟩,⟨(R Z400 u80 80),Z1180,Z2358,Z3653⟩,⟨Z541,Z1503,Z2641,Z3896⟩,⟨Z761,Z1809,(R (R u120 Z2910 120) u128 128),Z3981⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4128,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1036 u92 92),(R (R Z2166 u105 105) u122 122),Z3446⟩,⟨Z466,(R u120 Z1223 120),Z2382,Z3713⟩,⟨Z565,(R u63 Z1566 63),(R u120 Z2674 120),Z3918⟩,⟨Z790,(R u101 Z1889 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4021⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4151,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1076,Z2259,Z3512⟩,⟨Z491,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u64 Z2455 64),Z3783⟩,⟨Z619,(R u64 Z1626 64),(R u101 (R u85 Z2746 85) 101),Z3938⟩,⟨Z898,(R u101 Z1933 101),(R (R Z3205 u122 122) u128 128),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4070,(R u65 Z27 65),(R u65 Z27 65)⟩,Z944,Z2009,Z3317⟩,⟨(R Z296 u69 69),(R u21 Z1142 21),Z2335,Z3577⟩,⟨Z518,(R Z1391 u92 92),(R Z2588 u122 122),Z3864⟩,⟨Z706,Z1757,(R u120 Z2842 120),Z3965⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4114,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z983 u81 81),(R u57 (R u41 Z2067 41) 57),Z3372⟩,⟨(R Z405 u80 80),Z1193,Z2365,Z3660⟩,⟨Z545,Z1512,Z2645,Z3901⟩,⟨(R Z775 u80 80),(R Z1815 u100 100),(R u121 Z2938 121),Z3990⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4134,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1040 u92 92),Z2170,Z3456⟩,⟨Z472,(R u120 Z1227 120),(R u63 Z2390 63),Z3721⟩,⟨(R Z587 u44 44),Z1580,(R u120 Z2680 120),Z3923⟩,⟨Z794,(R u101 Z1894 101),(R (R Z3102 u92 92) u122 122),Z4026⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4158,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1080 21),Z2268,Z3521⟩,⟨Z497,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2472,Z3791⟩,⟨(R Z643 u5 5),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z2777 u56 56),Z3944⟩,⟨Z908,(R u101 Z1938 101),(R (R (R Z3210 u94 94) u122 122) u128 128),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4074,(R u1 Z37 1),(R u1 Z37 1)⟩,Z956,Z2020,Z3322⟩,⟨(R Z323 u5 5),Z1154,Z2342,Z3602⟩,⟨Z524,(R u21 Z1449 21),(R Z2593 u122 122),Z3880⟩,⟨(R (R Z721 u80 80) u94 94),Z1765,(R u120 Z2889 120),Z3971⟩⟩,⟨⟨⟨Z88,Z4118,Z88,Z88⟩,Z992,(R u57 (R u41 Z2080 41) 57),Z3417⟩,⟨(R u65 Z434 65),Z1213,Z2369,Z3668⟩,⟨Z550,Z1518,Z2651,Z3907⟩,⟨Z781,(R (R u36 Z1839 36) u44 44),(R (R u121 (R Z2945 u105 105) 121) u122 122),Z4001⟩⟩,⟨⟨⟨Z141,Z4139,Z141,Z141⟩,(R u21 (R Z1059 u5 5) 21),(R Z2219 u105 105),Z3488⟩,⟨Z476,(R u121 Z1268 121),Z2412,Z3756⟩,⟨(R (R Z591 u28 28) u44 44),Z1587,Z2688,Z3929⟩,⟨Z801,(R u101 Z1901 101),(R u121 Z3150 121),Z4031⟩⟩,⟨⟨Z178,(R u85 Z1103 85),(R Z2275 u100 100),Z3545⟩,⟨Z501,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z2486 u80 80) u128 128),Z3816⟩,⟨Z654,(R u101 (R u65 Z1692 65) 101),(R u120 Z2793 120),Z3950⟩,⟨Z924,(R u37 Z1959 37),(R u63 (R (R Z3237 u59 59) u61 61) 63),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4084,(R u1 Z44 1),(R u1 Z44 1)⟩,Z968,(R u120 Z2045 120),Z3328⟩,⟨Z336,(R u85 Z1167 85),Z2348,Z3644⟩,⟨Z531,(R u85 Z1490 85),(R (R Z2618 u49 49) u59 59),Z3886⟩,⟨Z747,(R u36 Z1774 36),(R (R u120 Z2906 120) u128 128),Z3975⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4124,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1015 u28 28),Z2156,Z3436⟩,⟨Z460,(R u120 Z1218 120),Z2374,Z3707⟩,⟨Z556,Z1559,(R u36 Z2661 36),Z3911⟩,⟨Z785,(R (R u36 Z1844 36) u44 44),(R u121 Z3039 121),Z4013⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4145,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1066 85),Z2252,Z3505⟩,⟨Z484,Z1288,Z2421,Z3775⟩,⟨(R (R Z614 u80 80) u92 92),(R Z1605 u127 127),(R u37 (R u21 Z2716 21) 37),Z3933⟩,⟨Z894,(R u37 Z1908 37),(R u64 Z3173 64),Z4037⟩⟩,⟨⟨(R Z190 u100 100),(R u85 Z1112 85),(R u101 Z2304 101),Z3564⟩,⟨Z505,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2541,Z3823⟩,⟨(R Z670 u69 69),(R u36 Z1723 36),Z2804,Z3954⟩,⟨Z928,(R u101 Z1985 101),(R u64 (R u63 Z3270 63) 64),Z4058⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
