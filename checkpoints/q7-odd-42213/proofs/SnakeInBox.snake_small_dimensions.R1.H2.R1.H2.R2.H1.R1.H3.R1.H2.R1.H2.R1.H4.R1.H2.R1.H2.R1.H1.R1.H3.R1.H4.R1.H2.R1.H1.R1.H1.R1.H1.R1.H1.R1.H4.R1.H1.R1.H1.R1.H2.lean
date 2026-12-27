import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2692885 : Store4 := (node (node (node (node (node (lf 155653) (lf 3691421747) (lf 7315693637) (lf 116557896908816)) (node (lf 12013723795) (lf 105565935583406) (lf 141303419347121) (lf 14228414548)) (node (lf 87971199107208) (lf 1053962173398220994) (lf 210014908956734) (lf 14362894422)) (node (lf 56628540203047) (lf 1761367) (lf 3506487) (lf 56628540203047))) (node (node (lf 4630683653) (lf 1098981675319574692) (lf 1108016365720846534) (lf 117657945423896)) (node (lf 117108257235091) (lf 1614019) (lf 2056439) (lf 12886278184)) (node (lf 86441664369572614550798358) (lf 7449731143) (lf 3252619) (lf 15772319828)) (node (lf 97318121808009) (lf 1810525) (lf 3391829) (lf 97318121808009))) (node (node (lf 13355786375) (lf 4228341787) (lf 1941613) (lf 117658213859356)) (node (lf 1237015) (lf 8412670172895966150788) (lf 16443547861) (lf 116560312827956)) (node (lf 123708011454621) (lf 16174948559) (lf 3277079) (lf 126459138850916)) (node (lf 7315234853) (lf 123709890928797) (lf 3424613) (lf 7315234853))) (node (node (lf 10268844169) (lf 106115557187741) (lf 7584211023) (lf 14362001438)) (node (lf 118207768879239) (lf 13960265924) (lf 8389615675) (lf 131953610063926)) (node (lf 55528894275589) (lf 14295916691) (lf 3211559) (lf 55528894275589)) (node (lf 12819226791) (lf 1843297) (lf 3416479) (lf 12819226791)))) (node (node (node (lf 1335429) (lf 12148170899) (lf 1062975421309026468) (lf 9664552976)) (node (lf 46732801122323) (lf 141300197728433) (lf 1085498367919390896) (lf 15033720928)) (node (lf 50029859676187) (lf 6241755205) (lf 17249050849) (lf 15302418532)) (node (lf 96218610196615) (lf 1540282755446259734) (lf 3350935) (lf 96218610196615))) (node (node (lf 11074084997) (lf 1499191) (lf 1108016365720617126) (lf 10201423896)) (node (lf 86321931657349) (lf 1613893) (lf 2056371) (lf 117659019165736)) (node (lf 18144022470673) (lf 14966972615) (lf 3350935) (lf 125358687682646)) (node (lf 96768366002312) (lf 68725718605909) (lf 3359063) (lf 96768366002312))) (node (node (lf 13356032135) (lf 16845889723) (lf 68726792429645) (lf 10469859356)) (node (lf 47830836387863) (lf 12027736546106338197510) (lf 2023639) (lf 126455917625396)) (node (lf 303139) (lf 14027432081) (lf 3490073) (lf 15435915366)) (node (lf 11879686285) (lf 9298167940976811278492) (lf 3285391) (lf 11879686285))) (node (node (lf 918828892453707908) (lf 139101174472885) (lf 110620845065368920025317422) (lf 16107044894)) (node (lf 819738705199775878) (lf 13960265864) (lf 2072701) (lf 14228652116)) (node (lf 99517145063557) (lf 1531274456545771588) (lf 3244331) (lf 99517145063557)) (node (lf 106114751783081) (lf 1585320401457348640) (lf 3359103) (lf 106114751783081)))) (node (node (node (lf 1597575) (lf 33538661834773) (lf 6913024039) (lf 10200793112)) (node (lf 46730922074117) (lf 1153027620231151792) (lf 1007667) (lf 15436374118)) (node (lf 85837127537679366701088780) (lf 14832771277) (lf 17248952545) (lf 16107724912)) (node (lf 127005875364007) (lf 999917328870719638) (lf 3342663) (lf 127005875364007))) (node (node (lf 13221666949) (lf 1396146124410372118) (lf 7584129065) (lf 10469228572)) (node (lf 117108257235077) (lf 14295867589) (lf 9224480056518695862450) (lf 11275165736)) (node (lf 53328528777241) (lf 1712209) (lf 3547567) (lf 131955757547606)) (node (lf 1433773) (lf 53332555702301) (lf 3539287) (lf 1433773))) (node (node (lf 92918464454791) (lf 68723570860085) (lf 132507057823949) (lf 1335326)) (node (lf 47832446984211) (lf 15503909063) (lf 16577650871) (lf 12886392886)) (node (lf 1351843) (lf 1728595) (lf 3326235) (lf 16107044971)) (node (lf 15906218149) (lf 6510338135) (lf 3391859) (lf 15906218149))) (node (node (lf 6493974569610265067656) (lf 1564735) (lf 1076488969238724782) (lf 12080021539)) (node (lf 1261025489527685140) (lf 12175328519692063703106) (lf 14020088513050138345532) (lf 15436611686)) (node (lf 6641602578041397330052) (lf 1531274456545656852) (lf 3375413) (lf 6641602578041397330052)) (node (lf 106114751766697) (lf 141302345490641) (lf 3506559) (lf 106114751766697)))) (node (node (node (lf 872488965) (lf 1387137825643986964) (lf 61029808365607) (lf 100065759117336)) (node (lf 46732801122309) (lf 565315) (lf 2023669) (lf 16912449571)) (node (lf 8117414157133615890572) (lf 15906611405) (lf 3162371) (lf 123159530176596)) (node (lf 8486322024707295297670) (lf 6376087579) (lf 3342667) (lf 8486322024707295297670))) (node (node (lf 4764917767) (lf 1107989974220161174) (lf 1941739) (lf 100066027552796)) (node (lf 117110136348821) (lf 14295801989) (lf 2007221) (lf 100067638165556)) (node (lf 88521223381137) (lf 53331750395921) (lf 3244301) (lf 15033262176)) (node (lf 1532079) (lf 123709890978005) (lf 3440993) (lf 1532079))) (node (node (lf 84122371432581) (lf 68723570745373) (lf 9298240007368015970476) (lf 1572894)) (node (lf 84023517546408279781031942) (lf 127008023044231) (lf 2015476) (lf 123157516910646)) (node (lf 1351717) (lf 6107619411) (lf 3522845) (lf 138554572243056)) (node (lf 7449600047) (lf 6376087639) (lf 3187075) (lf 7449600047))) (node (node (lf 1812127763) (lf 4228309023) (lf 7584211025) (lf 1572899)) (node (lf 88520954929301) (lf 1695939) (lf 9445872513900345131196) (lf 16913006716)) (node (lf 1368103) (lf 1098999269653364884) (lf 3522869) (lf 1368103)) (node (lf 132504104607913) (lf 8634112179769926238370) (lf 92368640737296) (lf 132504104607913))))) (node (node (node (node (lf 9518817198302440767492) (lf 3557187603) (lf 13134568224772871192612) (lf 117657408552976)) (node (lf 7748434236364146507923) (lf 141300197744817) (lf 141303419117745) (lf 14362001443)) (node (lf 87971199090824) (lf 6241787981) (lf 210014103650366) (lf 15033172035)) (node (lf 56628540137479) (lf 1540282755446358086) (lf 3522871) (lf 56628540137479))) (node (node (lf 4630814725) (lf 1098981675319574676) (lf 1108016365720846502) (lf 123155503644696)) (node (lf 99516339626131) (lf 1630403) (lf 2023651) (lf 11274838056)) (node (lf 86441664369572614550765582) (lf 14027448519) (lf 3260675) (lf 131955623329876)) (node (lf 792726454291169416) (lf 53332555817045) (lf 3424597) (lf 792726454291169416))) (node (node (lf 10134610055) (lf 8254873627) (lf 68727060930661) (lf 123155772080156)) (node (lf 30238247673875) (lf 1630279) (lf 16443547829) (lf 117659824472116)) (node (lf 106113677861009) (lf 14027448465) (lf 3375385) (lf 15772450916)) (node (lf 7315365933) (lf 139103053717709) (lf 3424615) (lf 7315365933))) (node (node (lf 11342585993) (lf 103916399665309) (lf 7449927759) (lf 15033171998)) (node (lf 118209782161559) (lf 114362498449544) (lf 1007707) (lf 138550679928886)) (node (lf 88255274378863047984037892) (lf 14698602707) (lf 3309863) (lf 88255274378863047984037892)) (node (lf 11745419407) (lf 53332689952801) (lf 3441021) (lf 11745419407)))) (node (node (node (lf 1597573) (lf 12550856883) (lf 1099004218327990436) (lf 131951059927056)) (node (lf 29139004497941) (lf 141300197728417) (lf 1153054011731607728) (lf 15301640227)) (node (lf 10404369013426501148690) (lf 7315497029) (lf 17249050817) (lf 15435874371)) (node (lf 127005338443943) (lf 12617996332616565440534) (lf 3547567) (lf 127005338443943))) (node (node (lf 13221568645) (lf 34638307680295) (lf 7584145509) (lf 15771828248)) (node (lf 99516339658901) (lf 55531042086981) (lf 1859795) (lf 123156577386536)) (node (lf 53328528793629) (lf 16040714439) (lf 3416479) (lf 126458199326806)) (node (lf 96768365985928) (lf 68725987057749) (lf 3408215) (lf 96768365985928))) (node (node (lf 1122313) (lf 9224227824150620029082) (lf 68726792429613) (lf 15771861020)) (node (lf 30238247673863) (lf 14430101703) (lf 2023607) (lf 15772057652)) (node (lf 319523) (lf 16175079633) (lf 3522841) (lf 15772467302)) (node (lf 15906250925) (lf 1826911) (lf 3309935) (lf 15906250925))) (node (node (lf 25840603766799) (lf 106115557073053) (lf 132507192058063) (lf 16912449566)) (node (lf 963870385950048390) (lf 13960249480) (lf 1711436586065690716) (lf 14362869846)) (node (lf 125906229469349) (lf 1531274456545771540) (lf 3260715) (lf 125906229469349)) (node (lf 132503030849705) (lf 12986944728738600452128) (lf 3383707) (lf 132503030849705)))) (node (node (node (lf 1335443) (lf 11363464594523139899412) (lf 7449927751) (lf 10200834072)) (node (lf 46732801155093) (lf 1153027620231151776) (lf 811091) (lf 1925283)) (node (lf 85837127663781805736280084) (lf 15906513101) (lf 17248952513) (lf 16912449603)) (node (lf 127005875298439) (lf 1108007568553951382) (lf 3162443) (lf 127005875298439))) (node (node (lf 13221798021) (lf 1396149973036613654) (lf 893035) (lf 10469269532)) (node (lf 117110136316053) (lf 15369609413) (lf 2072821) (lf 15771959336)) (node (lf 53328528777233) (lf 62128917192783) (lf 3383707) (lf 138552827412566)) (node (lf 1417379) (lf 68725987057693) (lf 3318163) (lf 1417379))) (node (node (lf 92919001325703) (lf 33538661785629) (lf 132507057823917) (lf 11274616862)) (node (lf 47832447049751) (lf 14430036103) (lf 17181884660) (lf 12214362166)) (node (lf 1368227) (lf 5839167571) (lf 3375389) (lf 16108052592)) (node (lf 15906349229) (lf 53332690001951) (lf 3506547) (lf 15906349229))) (node (node (lf 7674566190327676371080) (lf 4228341815) (lf 1974385) (lf 12080930868)) (node (lf 1261021641035644936) (lf 1695949) (lf 141304224653533) (lf 1572971)) (node (lf 8412490009117514285188) (lf 121510330785989) (lf 3391797) (lf 8412490009117514285188)) (node (lf 106114751766673) (lf 141302345474209) (lf 3539327) (lf 106114751766673)))) (node (node (node (lf 1409359877) (lf 11363464594523139899412) (lf 61029808136231) (lf 12886147096)) (node (lf 83417800140907063963435012) (lf 581699) (lf 2007267) (lf 16912769148)) (node (lf 34636831121431) (lf 1695823) (lf 3187075) (lf 125358553464916)) (node (lf 1384489) (lf 8255135771) (lf 3178833) (lf 1384489))) (node (node (lf 4765048839) (lf 1107986125593821334) (lf 1958123) (lf 12886179868)) (node (lf 117110136283269) (lf 15369543813) (lf 16980549861) (lf 12886376500)) (node (lf 106113677893785) (lf 62128917192721) (lf 3326221) (lf 15772418144)) (node (lf 1053944579064430754) (lf 139103053766869) (lf 3490145) (lf 1053944579064430754))) (node (node (lf 92919001325701) (lf 11658617006051033448476) (lf 9298226494919463764140) (lf 548894)) (node (lf 100615582834835) (lf 8486466157489704943750) (lf 2097398) (lf 125356540198966)) (node (lf 29140078370853) (lf 5839151123) (lf 3522847) (lf 29140078370853)) (node (lf 11879702695) (lf 6376054863) (lf 3219847) (lf 11879702695))) (node (node (lf 10134659219) (lf 4228243487) (lf 7584194641) (lf 1573027)) (node (lf 88520954929289) (lf 1794255) (lf 9445872513900345000124) (lf 14227767363)) (node (lf 30239724216359) (lf 1098995421161226388) (lf 3359031) (lf 30239724216359)) (node (lf 132503030800529) (lf 1876069) (lf 98965710602256) (lf 132503030800529))))) (node (node (node (node (lf 1106053) (lf 12282405043) (lf 1099008066820260036) (lf 123154966773776)) (node (lf 1220629) (lf 141300197744801) (lf 1153054011731837136) (lf 14362632278)) (node (lf 1269787) (lf 7315529805) (lf 1720442135247568958) (lf 15033983072)) (node (lf 88859811084653856798556166) (lf 1540282755446358038) (lf 3178813) (lf 88859811084653856798556166))) (node (node (lf 9463472261) (lf 1098977826827436180) (lf 1071983720075411622) (lf 125354526933016)) (node (lf 117108525670547) (lf 1728707) (lf 2023635) (lf 13087604776)) (node (lf 1318945) (lf 14966989007) (lf 3293443) (lf 138552693194836)) (node (lf 96768366002340) (lf 68725987057755) (lf 3490133) (lf 96768366002340))) (node (node (lf 11208417415) (lf 12819341499) (lf 68727060930637) (lf 125354795368476)) (node (lf 47830433718291) (lf 56630687948871) (lf 16443416757) (lf 123157382692916)) (node (lf 123708011454617) (lf 15101206733) (lf 3408153) (lf 131956697071716)) (node (lf 11879686309) (lf 121510330736797) (lf 3539303) (lf 11879686309))) (node (node (lf 11342651529) (lf 106115557138605) (lf 7449927727) (lf 15301640222)) (node (lf 118209782145171) (lf 114362498449544) (lf 1007675) (lf 1572931)) (node (lf 99517413531813) (lf 14430134419) (lf 3162411) (lf 99517413531813)) (node (lf 16040452263) (lf 1585320401457348688) (lf 3506557) (lf 16040452263)))) (node (node (node (lf 1204359) (lf 12282388627) (lf 1099008066820014244) (lf 138548129792016)) (node (lf 46731190542357) (lf 141300197630113) (lf 1007715) (lf 15302156388)) (node (lf 1286173) (lf 5167947789) (lf 141304224686273) (lf 15436636262)) (node (lf 127005875314855) (lf 135804653068487) (lf 3178821) (lf 127005875314855))) (node (node (lf 11074117765) (lf 1396149973036711974) (lf 6913040425) (lf 131951596797976)) (node (lf 117108525703317) (lf 55531042021381) (lf 1859763) (lf 125355600674856)) (node (lf 53328528793625) (lf 13893165199) (lf 3449251) (lf 14362173526)) (node (lf 483373) (lf 53332555767837) (lf 3424599) (lf 483373))) (node (node (lf 22541666230281) (lf 1548349) (lf 110016382146554406048989228) (lf 131951865233436)) (node (lf 47830433718279) (lf 15503843527) (lf 16577781975) (lf 131953475846196)) (node (lf 417827) (lf 16174948497) (lf 3244315) (lf 131956831289446)) (node (lf 12684992677) (lf 53332690034775) (lf 3342703) (lf 12684992677))) (node (node (lf 43432789811215) (lf 103915996946589) (lf 132507191861423) (lf 11274616867)) (node (lf 1253401) (lf 745549) (lf 1711436586065690684) (lf 15033958496)) (node (lf 125905424130181) (lf 1531270608053633044) (lf 3309867) (lf 125905424130181)) (node (lf 106114751783057) (lf 1585320401457250336) (lf 3408255) (lf 106114751783057)))) (node (node (node (lf 1597587) (lf 1387141674136125476) (lf 6912794663) (lf 92369177608216)) (node (lf 29139004465157) (lf 1153027620231053472) (lf 679987) (lf 16107044899)) (node (lf 85837127663781805736230924) (lf 14832738501) (lf 17248821441) (lf 16913031292)) (node (lf 6715398561535624495238) (lf 1108003719927611542) (lf 3244363) (lf 6715398561535624495238))) (node (node (lf 1543577607) (lf 11437260579116744491030) (lf 909419) (lf 92369446043676)) (node (lf 99516339626117) (lf 13758931077) (lf 2007269) (lf 131952670539816)) (node (lf 53328528744465) (lf 53331750412305) (lf 3227913) (lf 125359358771296)) (node (lf 1925293) (lf 68725718556749) (lf 3375457) (lf 1925293))) (node (node (lf 10268778631) (lf 68723570810925) (lf 139104127590573) (lf 12080021534)) (node (lf 47832446984199) (lf 15503777927) (lf 17181884660) (lf 116560447045686)) (node (lf 1466531) (lf 6107603027) (lf 3440925) (lf 16912449643)) (node (lf 4228243495) (lf 6510338127) (lf 3252619) (lf 4228243495))) (node (node (lf 7674638256168252850312) (lf 4228341791) (lf 7584211053) (lf 12214255651)) (node (lf 1261025489527685128) (lf 1679555) (lf 141304224653501) (lf 1925312)) (node (lf 8412526037914533249156) (lf 1098999269653364932) (lf 3424565) (lf 8412526037914533249156)) (node (lf 132504104607917) (lf 6913040483) (lf 85771570872336) (lf 132504104607917)))) (node (node (node (lf 2483101701) (lf 1387141674136010772) (lf 13208364209366475784230) (lf 10201096216)) (node (lf 86321931657363) (lf 680003) (lf 2007251) (lf 98967321215016)) (node (lf 34636696870935) (lf 5436465223) (lf 3195139) (lf 126458065109076)) (node (lf 97318121824421) (lf 16846135515) (lf 3293521) (lf 97318121824421))) (node (node (lf 10134560903) (lf 1531963) (lf 1925347) (lf 10469531676)) (node (lf 6641530511650192507012) (lf 125908377247941) (lf 16980549845) (lf 12080144436)) (node (lf 123705863938201) (lf 12396716465226540220432) (lf 3178773) (lf 131956428636256)) (node (lf 4094009381) (lf 121510733455517) (lf 3514795) (lf 4094009381))) (node (node (lf 10268778629) (lf 11658900734477227884572) (lf 1957999) (lf 1597470)) (node (lf 118207768879251) (lf 13356277897) (lf 2097396) (lf 126456051843126)) (node (lf 29139809902597) (lf 14430150867) (lf 3244321) (lf 29139809902597)) (node (lf 12819243183) (lf 6376054815) (lf 3375485) (lf 12819243183))) (node (node (lf 12013707411) (lf 106115691405495) (lf 141303419363537) (lf 1597603)) (node (lf 87971199107220) (lf 1794243) (lf 210014909087838) (lf 14228676692)) (node (lf 30239321546759) (lf 9003002017000365523092) (lf 3408183) (lf 30239321546759)) (node (lf 8855301943827497320592) (lf 59930162520133) (lf 100065222246416) (lf 8855301943827497320592))))) (node (node (node (node (lf 1204357) (lf 12550840499) (lf 1099008066820260004) (lf 126453501706256)) (node (lf 29138736029715) (lf 106115557105825) (lf 1153054011731837104) (lf 15033172003)) (node (lf 32437673631771) (lf 5436448781) (lf 17249050865) (lf 15301640259)) (node (lf 100617059377319) (lf 1540278906820018198) (lf 3277117) (lf 100617059377319))) (node (node (lf 10000343173) (lf 1098981675319459988) (lf 1108012517094375590) (lf 126454038577176)) (node (lf 117110136283283) (lf 1859779) (lf 2023603) (lf 116559507521576)) (node (lf 18144022470681) (lf 16040730831) (lf 3326211) (lf 123159664394326)) (node (lf 92919873962120) (lf 53332555816989) (lf 3539285) (lf 92919873962120))) (node (node (lf 13355901063) (lf 12819325083) (lf 68727060930605) (lf 126454307012636)) (node (lf 30238650343447) (lf 56630687883271) (lf 2023655) (lf 125356405981236)) (node (lf 1008911880453062800) (lf 16174948557) (lf 3424537) (lf 138553766936676)) (node (lf 12685025453) (lf 139103053717661) (lf 3244397) (lf 12685025453))) (node (node (lf 9887797121270329483268) (lf 106115557138589) (lf 7449731119) (lf 15435874334)) (node (lf 118209782145159) (lf 13289160840) (lf 1135045110511911098) (lf 1597632)) (node (lf 125905692598437) (lf 1744981) (lf 3195179) (lf 125905692598437)) (node (lf 16040583343) (lf 12986944728738600452128) (lf 3539325) (lf 16040583343)))) (node (node (node (lf 1335431) (lf 1482805) (lf 1892455) (lf 85772107743256)) (node (lf 29138736029701) (lf 869299194305052832) (lf 1007699) (lf 15435874339)) (node (lf 33537319477269) (lf 14027432133) (lf 141304224555201) (lf 16107044931)) (node (lf 127004935774343) (lf 1108007568553951430) (lf 3342661) (lf 127004935774343))) (node (node (lf 11074183301) (lf 1396149973036711958) (lf 7584145449) (lf 138548666662936)) (node (lf 99516071190661) (lf 11953940561512599404548) (lf 1728691) (lf 126455112319016)) (node (lf 53328528793617) (lf 16040845519) (lf 3514795) (lf 15772336214)) (node (lf 10994736881380318609442) (lf 68725987057741) (lf 3490135) (lf 10994736881380318609442))) (node (node (lf 9740061023700435124228) (lf 33539064504349) (lf 139104396091621) (lf 138548935098396)) (node (lf 47832447000599) (lf 13893165191) (lf 16577781943) (lf 138550545711156)) (node (lf 811043) (lf 8855446076609906966672) (lf 3277083) (lf 138553901154406)) (node (lf 11611185293) (lf 6510338139) (lf 3359091) (lf 11611185293))) (node (node (lf 44531361882121) (lf 9298023808194401632412) (lf 1080995317913600174) (lf 11275624488)) (node (lf 18143619768341) (lf 745551) (lf 1711436586065559612) (lf 15302393956)) (node (lf 125906229436549) (lf 12544200348022960848916) (lf 3326251) (lf 125906229436549)) (node (lf 132504104607919) (lf 1585320401323032608) (lf 3441023) (lf 132504104607919)))) (node (node (node (lf 873787397950718084) (lf 1387141674136125460) (lf 61029808365639) (lf 98966247473176)) (node (lf 46732801187861) (lf 1153027620096835744) (lf 1666398938913718322) (lf 16107462768)) (node (lf 8117414155484147122316) (lf 15906480325) (lf 1157563658807279808) (lf 117661971955796)) (node (lf 8486285992611741450374) (lf 1108007568553853078) (lf 3293515) (lf 8486285992611741450374))) (node (node (lf 2617319431) (lf 1107989974220161190) (lf 1007723) (lf 98966515908636)) (node (lf 117108525670533) (lf 15369674949) (lf 2007253) (lf 138549740404776)) (node (lf 10625473221738958618640) (lf 62128917192781) (lf 3178765) (lf 126458870415456)) (node (lf 1433763) (lf 68725718556701) (lf 3408225) (lf 1433763))) (node (node (lf 11342520455) (lf 68723570810909) (lf 8855504637150434525356) (lf 12214255646)) (node (lf 84022336846697872777953286) (lf 127008023109831) (lf 17181884660) (lf 117659958689846)) (node (lf 1859747) (lf 5704933395) (lf 3490077) (lf 16913358972)) (node (lf 7449468967) (lf 6510338079) (lf 3449251) (lf 7449468967))) (node (node (lf 1543675923) (lf 4228309039) (lf 62129856946257) (lf 12215148598)) (node (lf 1261025489527668744) (lf 1794253) (lf 9445872513900345131228) (lf 16107700336)) (node (lf 8412526040113556504708) (lf 990909030104334484) (lf 3506485) (lf 8412526040113556504708)) (node (lf 106114751733905) (lf 15504023779) (lf 9663922192) (lf 106114751733905)))) (node (node (node (lf 4630585349) (lf 846776247694688404) (lf 131407143297191) (lf 116558433779736)) (node (lf 99516071190675) (lf 811075) (lf 2007219) (lf 100066832859176)) (node (lf 52231030431771) (lf 7449747535) (lf 3227907) (lf 14227955796)) (node (lf 92919941079177) (lf 16846151899) (lf 3375445) (lf 92919941079177))) (node (node (lf 11208302727) (lf 4228358203) (lf 2056427) (lf 116558702215196)) (node (lf 7822230220957683957892) (lf 125908377182341) (lf 16980549813) (lf 13087703092)) (node (lf 106113677893777) (lf 15101206735) (lf 3211543) (lf 138553498501216)) (node (lf 3020201997) (lf 123709890928845) (lf 3539297) (lf 3020201997))) (node (node (lf 11342520453) (lf 106115557187765) (lf 7584211047) (lf 14227767326)) (node (lf 100615582834823) (lf 14027382921) (lf 1024123) (lf 12214689846)) (node (lf 55528894308389) (lf 14698586323) (lf 3178789) (lf 55528894308389)) (node (lf 16040468655) (lf 123160269373646) (lf 3391869) (lf 16040468655))) (node (node (lf 14161191059) (lf 106115691372719) (lf 141303419347153) (lf 14227767331)) (node (lf 84122707067016) (lf 1925339) (lf 210014909087806) (lf 14362001475)) (node (lf 56628540153895) (lf 1098999269653250196) (lf 3424567) (lf 56628540153895)) (node (lf 1466419) (lf 55531981545509) (lf 12886081552) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x151e2a385d70b71 0x87e10f849f044d 0x87a113c2050471 0x14022dcc0b502d2) (w 0x1d7613c875b89be 0x14023afc3530709 0x17400b4761891e 0xf4c1c4476380aa)) (q (w 0x80404982168ecb 0x1da613382228ecf 0x15ea3b5c5eb0b51 0x8bc2a1876d8bd6) (w 0x24c3b7c20101e2 0x1dce1eb875c8ee3 0x16dc3bac5e10bbd 0xfa43bcc4eb0eef))) (q (q (w 0x112622483af0ef7 0x1026204849b0819 0x6bc13b817b0459 0x14842af856902c6) (w 0xc28c851f0a36 0x1df622f84fe881b 0x16042808491045d 0x16bc296852f0bde)) (q (w 0x12541c2477f8b5a 0xdfc24e83768f03 0xdfe100822e86ef 0x17a23c1c35306d5) (w 0x1e1e2ee87858bd6 0xf743c4c4ef0a02 0x1dfc1c2478b89be 0x1e361a980d307ba)))) (q (q (q (w 0xe461c884a5072d 0xe5e05d82b906f5 0x1d923c7c08b042d 0x142437647658192) (w 0x145437c47918a16 0xde23c9c7910e7e 0x12cc26e47958166 0x17ac2cf47978a12)) (q (w 0x175c2aa47998b52 0x84c08a879b8aea 0x137424c84da8427 0x1e762f585b489bb) (w 0x1e7e1f685e98bd2 0x173e29985cf092d 0x15d23d0c4b709a5 0x1db42b847a38bae))) (q (q (w 0x16862f085a08f4b 0x1e742d447a78b6e 0x16ea3d4c3830f3b 0x90c08545bb8b7a) (w 0x15cc10c42438736 0xb441ca439b8a56 0x1eb626f84fc8f57 0x168a3d7c5e509dd)) (q (w 0xdbc2aa87b18bae 0x15dc10c47b3822a 0x13f23dac5a50a5e 0xac41ba47b7891e) (w 0x1e5626287948f73 0x18c23ddc4c909b1 0x14fc06b47bd8276 0x18dc059863e81af))))) (q (q (q (q (w 0x1efe25382228a7f 0x7c40dd47c189b2 0x1f1615883768f87 0x8623e3c1f9052d) (w 0x12cc36747c98402 0x132c26c47cb8972 0x155e29785568f9b 0xbc42b685b30b2d)) (q (w 0x132426b4597835e 0x1f4626584d68f9f 0xa423e9c2090445 0xb4c00b429183f2) (w 0x1f5e28584dc8fab 0x15ba3ecc2710471 0x4022b7c1af0a52 0x1f6e31f86e90276))) (q (q (w 0x13643eec49d0729 0xde23efc4c905a6 0x17a43ae47e186ba 0x2b436047e387d6) (w 0xba229fc53f0156 0x15ca187c2e7061e 0x16f42bb47e58bc2 0x1ed41b647e78b4a)) (q (w 0x7c40b281aa86db 0x1fa62de85a48f6b 0x1f523f5c3ab0c5d 0x51437547d58546) (w 0x4ec37647ed8e4e 0x54c0d347ef827a 0x124428047f182a2 0x15b62b681ae8fe7)))) (q (q (q (w 0xe123fac18f0351 0x7a40d447f78ec2 0x81c07581bb008a 0x2063da87f10102) (w 0x1ed609d80ab0205 0x374328865d002d 0x452328c66101c2 0x134411d465d8766)) (q (w 0x19de0a981550cee 0x1fe606f80db002d 0x178a3fdc1f90351 0x13bc10b87fd8f46) (w 0x1ffe04583b304ae 0x1ff4277480189be 0x20161d984ee9007 0x131c403c4b709b1))) (q (q (w 0x1f161e287c49013 0x1e22405c0610201 0x110c391480d89be 0xeac374871b0a26) (w 0x5a407c4ef09da 0x3f4408c0a9013a 0x205605481029027 0x205e06d87f90ec6)) (q (w 0x40407e809d0ec5 0xc5c22c4817902e 0x206e15b840a9033 0x95c1d988030429) (w 0x20761e883829007 0x85a40fc5330b52 0x131c26c4821892a 0x20962eb85ac9047)))))) (q (q (q (q (q (w 0x20a61c188278bde 0x15fe2f785d70afd 0x147a415c501045a 0x74422c482d8baa) (w 0x6aa417c4050816 0x20c622c81cb03a2 0xbc4001882d0b29 0x1de63bc83e4905b)) (q (w 0xfbc3bbc77709dd 0x20d610282249067 0x8b240fc81f0b3d 0x17a4280422d8402) (w 0x149e2948526906f 0x102c0e584811031 0x12060b584070356 0x14a62f885bb07c9))) (q (q (w 0x186a40cc76b0bb9 0xf8428b48398a26 0xe0c40c84ea9077 0x18b422183d109be) (w 0x18bc31283ab1072 0x20661a984b3096a 0xf94275847709f9 0x14b42da85dd0bde)) (q (w 0xe0c2d485ad0a66 0x20f62de85ae9073 0x28c3e9483f8b02 0x188440c84d88fa7) (w 0x131c404861f05a2 0xb4431048198586 0x210e26f84ea9083 0xdaa422c4b309b1)))) (q (q (q (w 0x134a423c3ad012e 0x212e40c8849898e 0xda410883fd092d 0x137c27784eb06d6) (w 0x12d431786250756 0x17742cf884b0966 0x14ac2e885a90a66 0xb0c1e883830b56)) (q (w 0x14ae404861f06a6 0x185c425c4b909a9 0x14ae40c84c70a56 0x137c1eb82791055) (w 0x14ae29588409033 0x134a3d4c7a907d1 0x110c370482b896a 0xd4c1c148418db6))) (q (q (w 0x14cc2bd822c909b 0x1ddc1f4484f8bba 0x20fe41f82308eef 0xf4406782010712) (w 0x152e298854a90a3 0x1a9a429c33b07d9 0xb4436b48558862 0x21661b5835310af)) (q (w 0xdc442dc7b10bc5 0x102c22082a909d6 0x123c1b5485d880e 0x14bc2f185a509de) (w 0x16962ba85770a5a 0x15a40d782d10e59 0x32c001851f0a42 0x2164427823104ee))))) (q (q (q (q (w 0x95412881490046 0xd4c1ab82170432 0xdc41b58299092a 0x14b42bd85750b46) (w 0x24c2ee85e30a66 0x148428f80028047 0x14b42d1836a8a3f 0x13bc10b85e3092a)) (q (w 0x12d420245218b4a 0xd4c40f836a8aeb 0x168e19884848af7 0x121c245831308b5) (w 0x100620084ea890f 0x122e2cf85dd06d2 0xd4c40e85a90a66 0x1b1c16884df0d86))) (q (q (w 0xeac16184b9096a 0x213e02680f4903f 0x21661e883d70cc1 0x13aa2e6c56f0b99) (w 0x14c42c1430b8616 0x110c28986cc8b07 0x1f2242fc6c70d76 0x14c42bc47c98126)) (q (w 0x12442d282168a63 0x15a62b481ae8af3 0x2186275885b06d5 0xbc2431c491092a) (w 0x97c0dd45958b2a 0x9b413181ba90cb 0x15cc2f0854484c7 0x15ce0e6822284db)))) (q (q (q (w 0x1dc2433c0930431 0x8ca434c0c704f2 0x4c431d4233818e 0x21b62d0854490d7) (w 0x146628d85190005 0x1d1a119c2790465 0x146e25a87cb02be 0x2072437c76b0ae1)) (q (w 0x4c41f4487186a6 0x21d641f838690e7 0x1d6243bc0cf0402 0x4b433548798862) (w 0x9c41e8850090f7 0x21ec07880c10472 0x15c42f788670922 0x16b4299852d0a86))) (q (q (w 0x146c40e80930b52 0x21dc371818d0d6e 0xd4c411849f0f96 0x5e426382c30e66) (w 0x15ea28dc2d10a56 0x207c296c3ab0126 0x14c4433481f8586 0x110c27588630bce)) (q (w 0x1bac289873109be 0x1aa4394809302be 0xeac0c6881f0d86 0x13aa40fc4b50972) (w 0x1cc426f84430046 0x1b0c39486eb0a26 0x12d425c83ab02f2 0x217c2754023903e))))))) (q (q (q (q (q (q (w 0x17742c082310922 0x16a42d785330a5e 0x14b435c80cf070e 0x12d440f802306a6) (w 0xeac0bc82c30972 0xdac43680f08047 0x5240a688668a5b 0x137401188228a5f)) (q (w 0x8e29582d10a36 0x15d428dc2a906d1 0x11e623c83e48a67 0x21123d4c3d10f51) (w 0x8e011881f898e 0x1c5a42fc4310ddd 0x10c43a1486785a2 0x21ee25c882290ef))) (q (q (w 0x19a243ec2bf0815 0x12e426c487f84f2 0x220e25a84d89103 0x10c438d4885898e) (w 0x6343538885110f 0x21ec36088510daa 0x8c16181790a56 0x214624f82388a57)) (q (w 0x14ac39185130dd1 0x8c433802309ba 0x85c24884ee8047 0xe243ce83ec8a57) (w 0x8e40480228f3b 0x5a433c2bf06ed 0xf443544889804a 0xd8410684b09117)))) (q (q (q (w 0x17942bb852a911b 0x22463e58822911f 0x1d64449c5130df1 0x12d435b87470862) (w 0x63426c84dd0966 0xf1c1bc4895898e 0x1e3613c878c912f 0x211c327813b0df1)) (q (w 0x21c42d485eb0b3e 0x304118489986a6 0x211c327881101fa 0x17ac2de859f0b02) (w 0x21c444c85a90b5e 0x804168873306a6 0x12cc25b86e30e4a 0x5e444888951046))) (q (q (w 0x12415182c302a6 0x49407e48918046 0x3042bd87a9010a 0x804161817910ea) (w 0x198244ac3530756 0x8c0bc88951032 0x197a44ac2011122 0x12dc10081791032)) (q (w 0x22561688891112a 0x17842d5887110ad 0x144c42084eb0bbe 0x137c1d582c30da2) (w 0x12d444888950daa 0x167419e4841896e 0x11a42e5859d8b66 0x4bc13d831f08ee))))) (q (q (q (q (w 0x140427e8433060a 0x17bc27583e907ca 0x17ac2eb85dd0b6a 0x137c1c485a90b5a) (w 0x205c320427b87ae 0x16dc1f481250256 0x110c27585df0bc2 0x1bac39485130e62)) (q (w 0x137c15182c304f6 0x9ee07180c107ae 0x93408180250231 0x1774374880f0276) (w 0x20441c485a90bd6 0xeac1d9863f0e2e 0x38c3fc827b0742 0x137c15182c30182))) (q (q (w 0x222408b402587ae 0xa0412382450106 0x204407e80ff0276 0xe841d583b30c7e) (w 0x95c0958776822f 0x18fc14288128233 0x20c3b142458dd2 0x3fc09d8281048e)) (q (w 0x1902041c81101fa 0x3f416880850af6 0x914041863b050a 0x131c42881170232) (w 0x127c24e82a30586 0x941eb84df096e 0x9625b84b5081e 0x177408bc44309d5)))) (q (q (q (w 0x16a428985eb0cd2 0x19841e883890cb2 0xeac26f80c101c6 0x1694431821a848b) (w 0x19a412b80970886 0x196404185130c62 0x19940af83ab0cca 0x1994329824510a2)) (q (w 0x6340c880250cbe 0x127c25a84b71082 0xb0c2638153093a 0x224401180490546) (w 0x53c2e640239046 0xc7c0ec849708d2 0x70c23b82510422 0xf9427e875b0866))) (q (q (w 0x17bc2e984eb09de 0x175c2de85dd0b6a 0x16a42d685af0bd6 0x137c1a988710af6) (w 0x13b2012c3d10756 0x40a041c44704aa 0xf4441c424580ca 0x1aec28986cd09be)) (q (w 0x1b0c36083ab06a6 0xb4401188910586 0x2192011c4c7100e 0x2204011424784ca) (w 0x131c26d4023898e 0x9435d40238046 0xa063d2821684f7 0xc5e2058317080d)))))) (q (q (q (q (q (w 0x11a612b83b70a41 0x1e0c26dc85b09dd 0x169612b8097076e 0x137c1db84db06d5) (w 0x16a622f84fc89b7 0x165a2d6c3b706d5 0x1352083c1070212 0xfdc21341098a22)) (q (w 0xd941ca44d5898e 0x136a2d7c4d101ca 0x1e641b545cb811a 0x9ac0dd45cd8ebe) (w 0x12411d426184c2 0xcac237426b808e 0x118c23285968bbf 0x1d8e0f081968bd7))) (q (q (w 0x1d8a3d2c03f0201 0xe5411d823904d6 0xf743ae426b81c6 0xa5c13f82608ec7) (w 0x216c2784297852a 0x175c2e0436f86de 0x9ac071867689e3 0x76c06f819684d7)) (q (w 0x170611b823902a6 0x41a33bc05d1029 0x110c276406b80d6 0x40401380fc820f) (w 0x203e28884dc8ff3 0x1d7a0c8c191046d 0xa410f4811904e 0x117c38e4813804e)))) (q (q (q (w 0xd4c39548178e46 0x20443b148398e3a 0x109a408c0d307ba 0x2cc1bd48418082) (w 0x126c256822090af 0x126c256822490b7 0x13141ae8856895b 0x149e293800290c7)) (q (w 0x219637080d30cd1 0x9ba444c3b709dd 0x5bc11248918372 0x79411b48958986) (w 0x64626781909133 0x3aa2b9c5730449 0xe1244dc007000a 0xadc0b9489d904e))) (q (q (w 0x1f4244fc22506f6 0x136a450c4b90a2a 0x8da26dc08d06a6 0x175c2e148a3808a) (w 0x114415984048b87 0x16b604b85ac88a3 0x16922e6c3530b99 0x162c2ad45a589be)) (q (w 0x199c06986dc8ab7 0x81410480ea8baf 0xb40e7817281d7 0x10fc273402d82a2) (w 0x10fe21d8470839f 0xfe216dc2a305b5 0xa8416043f9854e 0x6560a981948583))))) (q (q (q (q (w 0x65a0ccc1530331 0x10ec237419782a6 0x115e21c845688df 0x116a22cc43908b1) (w 0x5440b9445b8872 0x5c60a8817082e7 0x5da0bac15102e9 0x132c113417782a2)) (q (w 0x139e26487a088e3 0x212a41ac4b91069 0x132440348a58996 0x177e21d85de914f) (w 0x11323b4c0ab0ed1 0x52c0c2444d8866 0xabe14c82ae830b 0x58a164c29b0591))) (q (q (w 0x15c3fa41638292 0x206e260881a8feb 0x214243ec4c110f9 0x131442b48518996) (w 0x20c621c883090af 0x462234c09708d1 0x10d42f541198766 0x120625c84808bd7)) (q (w 0x1032135c22904d5 0x1494001440d8292 0x147628e80028a4b 0x6ba001c5230005) (w 0x159c0d745238aca 0x6be2b581ae8acb 0xbc22b3c59305e1 0x174424b42f18b32)))) (q (q (q (w 0x125e2e984968ad7 0x15222b5c5e10ad5 0x162c2ac45498b7a 0x148e2ec85228ab3) (w 0x14722b3c5d90acd 0x176c2b2451d8bb6 0x14d62ea85348acb 0x6ba001c5c90005)) (q (w 0x16cc29241af8b92 0x15462c485508a4b 0x5a29dc5890a75 0xa9400b42f985f2) (w 0xa861508016854b 0x5a151c2a3002d 0xbd400b42a7854e 0xbf617e801685eb))) (q (q (w 0x5a2c4c6a5002d 0x1bf400b458b8e12 0x166637380168b27 0x5a2d9c715002d) (w 0x1c0400b45bd8e22 0x174638680168b93 0x5a2e9c705002d 0x5418040178d7e)) (q (w 0x175633e8300802b 0xc02005c00b0601 0x1a4c2ea40118022 0xfe60ab83f88603) (w 0x1622153c157054d 0x1a342c545898cde 0x164e34085928b17 0x16ca2ccc67b0b31)))))))) (q (q (q (q (q (q (q (w 0x1a5c2de45b38d36 0x172634285c88b7b 0x174a2e8c6910ba1 0x19cc00b45d38d12) (w 0x9ae268826a802f 0x1662040c2050101 0xbaa2eac0df01b6 0x176e1a585d9856e)) (q (w 0x8942b9802902e5 0x63426784268bc3 0x19f62c1822e8cdf 0x114c13746938be6) (w 0x87c1128407040e 0x9be0b584c3095a 0x114e22b81d309f5 0x1b22352c2090449))) (q (q (w 0x89235fc6cd08be 0x114c27b46e782d2 0x484035812288a7 0x20b2035c12300da) (w 0xdc2036c35706aa 0x74422b412390da 0x13e427d82210632 0x14821abc4a1094e)) (q (w 0x7b40dd44f78af2 0x30c28f41ed83e6 0x1486138828e89f7 0xcce199833705e1) (w 0x36606c80030a81 0xfa22a0c5e907d1 0xdaa1d1c3a3079e 0x16d42d087850ec2)))) (q (q (q (w 0x1a22bcc3e90b6e 0x2e41bc41f383e6 0x9e41eb85028dfb 0x1c161e187b88e03) (w 0x2c00880150b31 0x13ee06584fa8e13 0x8ba386c13f0bed 0x13b43aa4711818e)) (q (w 0x41a38ac433086e 0x161412d410789be 0x1616077836a84b7 0xe5a270c4e109dd) (w 0x110c4214397898a 0xa7414c83688ec3 0xcf42b3859a905b 0x210e10282228acf))) (q (q (w 0x39607380e50b65 0xdac1b882ab00d9 0x10d427e486d905a 0x13942804435886e) (w 0x22a62628724886f 0xf541f6831f09f9 0x22ae01982a0863f 0x2c00a80110b15)) (q (w 0x12fe25f88a8915b 0x16ca454c54901e1 0x54445548af8176 0x1c2637a87089157) (w 0xf22272c4e509fd 0xa8a458c37b062a 0xf5c33248b3802a 0x117422085a2916b))))) (q (q (q (q (w 0x29c2b9889e8883 0x168e1cb84c50412 0x134416980e70729 0x227e2bf877281cf) (w 0x15043ad42338466 0x22de26f87768a83 0xf3c2ca48b987ae 0xeac1f443cf87aa)) (q (w 0x7d40f781ba8b2b 0x5540a8822083df 0x22ee2a383ec83eb 0x22ce16582d31165) (w 0xa8a45ec85f0ded 0xd741cb48bf814e 0x230e216874c9183 0x231618782c105cd))) (q (q (w 0x109c21081e50329 0xba4187834e918f 0xfe621e83f89193 0xae174802b05c1) (w 0x1bc2465c2c105c1 0xdea466c6ef085a 0x1e9c1b548cf814e 0x132444048d187d2)) (q (w 0xe761ce81ce91a7 0xfa446ac5e909f9 0x236626f845f11af 0x236e05c82630445) (w 0x8c246ec32708dd 0x15a429284fb0306 0x61c11b41838ada 0xab4048837091bf)))) (q (q (q (w 0x5ce15b817291c3 0x238e09883b30ef5 0x40a472c51309b9 0x12dc1bd48e780c2) (w 0x174057810291d3 0x1234249836e91d7 0x123601f884086df 0x124e2da876b0709)) (q (w 0xfa2420c3d70ca5 0x38c1c944938926 0xf5c26f811891db 0xecc12b880c91df) (w 0x12cc28584d6901b 0x12cc28384d691e3 0x23ce02a82a489af 0x23d607e803d0205))) (q (q (w 0x5ca47bc48f0925 0x163415741738572 0x8c211458d8a32 0x79c44c48f98842) (w 0x23ee1ae83949133 0x11c20b9c17306ed 0x228e10284cb1146 0xfa247ec045032d)) (q (w 0xfdc47c4837906e 0xb4417048ff898e 0x240e1ae83749203 0x1e22482c2b706e9) (w 0x1e2626f83b704ae 0xe941e683590925 0x24260678386920f 0x15da485c201042d)))))) (q (q (q (q (q (w 0xde2454c2171152 0x12dc486c3750062 0x48e09180f0921f 0x17cc2ad82790241) (w 0x2052090c77307ae 0x4c41f7481580b6 0x20b61d5882c9223 0x87c11182091155)) (q (w 0x244e04580f09157 0x245604683ad06e1 0x85a48bc45d11fd 0xae41bb49198fce) (w 0xb34210491b816e 0x247e15b837a923b 0x3fa490c1d102e1 0x13343d5492380ca))) (q (q (w 0x232e01588ca8f57 0xe5233ec67d0b61 0xe4a194c3930652 0x80438849258992) (w 0x142c25987ce8e23 0xde418a837a924f 0x22c64588378862b 0x482494c2d1061d)) (q (w 0x12e41114121825e 0x24b628a84dc9257 0x20aa497c2010ad5 0x9e43884931898e) (w 0xa7410084968e23 0xe4a14fc4df053e 0x1eea24bc38f008e 0xd7424b49338966)))) (q (q (q (w 0x1fa414f44978992 0xc941b18010853f 0xba418783950722 0xc3e01f80450992) (w 0xe52084c4c90211 0x1e644164325808a 0x12cc37d8713109a 0x10121c8c29b096e)) (q (w 0x142c3724395856e 0xf442d484df0e26 0xe2c069865a8f33 0xa6c3cc85ef104a) (w 0x6a232dc3d1053a 0x130448f479980a6 0x1c1625e8704909b 0x225a429c13510a5))) (q (q (w 0xbaa44bc4bd015a 0x4941f4491f8682 0x9e411749358742 0x24e609683e8926f) (w 0xdda49dc4a31035 0xd841bc493d856e 0x6940f08294927f 0x250e1b0884c9283)) (q (w 0xba24a2c3f70815 0x1454372494780ca 0x74c22c494989ba 0x11a626f846883a7) (w 0x1364263865b0e15 0x252438183d10722 0x1af21c8c6d309ba 0x1bec25c882d053e))))) (q (q (q (q (w 0x1c0c36988a709b2 0xe4437f84c91292 0xe443dd86fe853f 0xa7e14f87130966) (w 0x109a1c8c3650f55 0xb4426488c7061e 0x140e3cf8502861f 0x137232dc3f7061d)) (q (w 0x239437246bd8a0e 0xa7e14f86d38e1e 0x20b625b80ad0fc1 0x240a4a4c2b705c1) (w 0x12ac202494b856e 0x102c4908404929b 0x253e24e84ab1243 0x4024a8c0a11285))) (q (q (w 0x255606f895380aa 0x9ea4abc4cb1105 0x137444087130a26 0x201c37d829b09ae) (w 0x8ea13dc29f0996 0x13141124713831a 0x12743d549598166 0x2576265880692b7)) (q (w 0x9ee13d85110e05 0x108c11b81dd0bbd 0x1940c681a90cde 0x126c23984310d46) (w 0x220c38384d9093e 0x1c3a0eec29f0996 0x1c2c26e81dd04f6 0x1bfc07187aa83bb)))) (q (q (q (w 0x136424e870b03ba 0x1b4a0eec29f0996 0x220c38381dd0856 0x4020eec29f0996) (w 0x1e04118427b80ca 0x27405485928d47 0x77e0ef846e8da7 0x1c0e0b582070441)) (q (w 0x8da383c1e90f85 0x9dc2cb470b899e 0x137c3bd47c384e6 0xcc0b8495f8756) (w 0xeac26f88d692c3 0x22404c852692c7 0xcfc1a2801092cb 0x33c3c0822e92cf))) (q (q (w 0x244a4b4c76b0eda 0x13044a54127824e 0x137c12b88049297 0x25ae12a84ee900b) (w 0xb223dcc3bf0f71 0x132c440496d863a 0x212e285884a92df 0x22524b8c2c30711)) (q (w 0x9fc46f4895815e 0x131405d86e691bf 0x1ede3db83848dcf 0x206a026c04d01ed) (w 0x20fc1c2497382d6 0x25d61ae884c907f 0x19e24bbc4ab1035 0x25cc34549798fae))))))) (q (q (q (q (q (q (w 0x15fc27f49738cfe 0x2176042885c89ff 0x15aa4bdc92d0cf1 0x25f60a7814d06a6) (w 0x25fe26f83d10b51 0x25624c0c4c70d1e 0x13f24c1c807094e 0x19b24c2c4df07a2)) (q (w 0x10bc215897d12e6 0x131c4c0868f0bda 0x1a6426f88810946 0x1a1c469868312f2) (w 0x239433c497392f6 0x25ce4b9869512f3 0x9123c1c3ab0f05 0x137c4be497b8166))) (q (q (w 0x168e1b085a292fb 0x1c0e261825f0e05 0x2b410d82570c65 0x19c40a4814d010a) (w 0x2024347498792e6 0x9143364989885a 0x19e4319813b1312 0x261c4b9867104ae)) (q (w 0x1a2c10a867f0fca 0x19c40a4814d109a 0x19fc3f2898712e6 0x5340a7856b06a2) (w 0x26264ae867e930f 0x144c34389810d29 0x201c26e83c11303 0x18cc2f984b706f2)))) (q (q (q (w 0x8c4042808b0b06 0x262433a80cf0432 0xd444c386130cf2 0x5240a6814b0ad6) (w 0x19fc4b98671029e 0x10120a5c4df0fca 0x24b44c0414d8626 0x17b440384dd0cf2)) (q (w 0x26120a5c67f0296 0x16dc1a8c3d108f2 0x1a1c0a583ab0bda 0x239434a897d125a) (w 0x1a2a0a5c6790296 0xf441f244799106 0x19d625987d08c67 0x19e40a587d70d31))) (q (q (w 0x171629885c48297 0xc7c18e848f1039 0x25cc2978670903b 0x127424f826a8a5f) (w 0x52c45386828ce3 0x13de1d584f692e7 0xeac275844308f1 0x145434c868709be)) (q (w 0x1a0c26484dd0a16 0x19fc4bc86950296 0x19e429885e712e6 0x25cc297867e88f3) (w 0xaa4173447988f2 0x1a3c201806505a2 0x10c421584f10cda 0x110c26f84eb0bc6))))) (q (q (q (q (w 0x1a1c25a83ab0d16 0x23c449684d90d32 0x53c0a484790c26 0x1a540a586830992) (w 0x19e44b9867f12f2 0x52e02d81028293 0x18720a7c0dd0721 0x12dc3f041dd83ba)) (q (w 0xe461ae89248553 0x2412201c4c711f1 0x4c2d144798982 0xd5e24c835689e3) (w 0x2502297c4c511b5 0x128c21445a383d2 0xc44624425884a 0x58410c403185ce))) (q (q (w 0x10a60a4858c82c3 0x141c25987cf0dd5 0x1db43b586a28b1b 0x18763a188ac8c27) (w 0x22fa336c0c50709 0xea41b446798176 0x524293842905e2 0xed418583688cff)) (q (w 0x26a341c7750b42 0x26e0a485190a7a 0xe5e37384af072d 0x14f633083b31171) (w 0xbf415083c906f9 0x6240d1437d85ea 0xa1c0d081028313 0x68403281a88343)))) (q (q (q (w 0xb6c46441a18166 0x1c1c0c481ba8347 0x22c41be82ff00a6 0x99c0aa84af0412) (w 0x894132826904be 0xe5c05984c5043e 0xa1e152837c8313 0x7940c584870345)) (q (w 0x22c417f82fb0376 0xa2c143836101ba 0xe5c262826904be 0x6740b2816b02a2) (w 0x11408181430f6a 0x2cc0c4819f01fe 0x22ac43180ea833b 0x3fc022819d0446))) (q (q (w 0x62405984c5033e 0x22c417f808081d7 0x3fc07088f50276 0x12bc1bd82a100a6) (w 0x5441cb82230412 0x20626280b30312 0x20427c828d0f31 0x23d402987fb08ae)) (q (w 0x82418a837b0542 0x131411184a9095e 0x5ac0a883970166 0x684075818902ca) (w 0x18c2040c18901d6 0x17d2075c5f70266 0x3ae075812b025e 0x13f20c4c79f0b51)))))) (q (q (q (q (q (w 0xb220cec4e307b2 0xf6c2cb419f8b22 0xfa20d0c14907b2 0x135a0d1c3ed0606) (w 0x5242f542878992 0xdf60a485188607 0x1472001c1490005 0x52403644578292)) (q (w 0x12a60a4852680db 0x149226bc1490a3d 0x5242b644e38292 0x1ae0a4806a89f3) (w 0x15a228cc1490add 0x524291451d8292 0x148e0a485648a3f 0x21b20d7c149035d))) (q (q (w 0x52406c45258292 0x149e0a4859681b3 0x60a27dc14909f5 0x5243e141838292) (w 0x5260a489648acb 0x13642b4c4c70db9 0x118c3a6456d8f9a 0x158c0c2456f88c2)) (q (w 0x138c27c456389c6 0x17ae03281aa8b2f 0xe42b582110135 0x8408783fd00ee) (w 0x13bc27583830ebe 0x1dd4412836b06d2 0x26142f685ef0b42 0xd4c0ee84df12c6)))) (q (q (q (w 0x12a4178407787a2 0x9dc27f822c8137 0x862087c18108ca 0xa40d2421182be) (w 0x115c06b43fd8352 0x63c16c842681af 0x25c295418f899a 0x115e3ba87e5076e)) (q (w 0xdda27fc4cf0e25 0x8ba295c2b90162 0xe122fac201019e 0xe522fbc3dd0192) (w 0xe5621e84390982 0x88c45584af10ad 0x12be26280b311ea 0x1a1e080807b0205))) (q (q (w 0x220a345c4df0ef9 0x111c293468f8992 0x1a6606e80fc8d2b 0x1b9e11b88fd0471) (w 0xe22389c0cf0c25 0x12a40cf477d819e 0x101c4b08404833f 0x10f421c81b50f3f)) (q (w 0x1f0e1ad856a836b 0x1e923f0c0d10709 0x127c11b4045808a 0x126425382208f4b) (w 0xc9602483248ff7 0x6d635981b510ed 0x129425387691161 0x14ca359c8070166))))) (q (q (q (q (w 0x1dc2f687430b42 0x117c21c8353130a 0x10f421d84030e96 0x1cec1d585130ea6) (w 0x137428587570a2a 0x2b412281b480ef 0x1b2c402864b0276 0x17b439087750d66)) (q (w 0x1eec397898500ee 0x117c285875705fe 0x145439d84030e96 0x144c3a9843d0876) (w 0x1d0a03bc62b09ba 0x1dc25a81b58856 0x145439d84030e96 0x144c3a9843d0876))) (q (q (w 0xe540da407789ba 0x10f421d84030e96 0x145439d85130ea6 0x16143af42ff89ba) (w 0x1c841d5835312c6 0x17bc2d0882505fe 0x1d5c1e889850bda 0x100c3a5845f0a16)) (q (w 0x10f421d85150e76 0x1dc26e85130ea6 0x1cbc34781b480ef 0x1cec201874b00ee) (w 0x1d4c21e843b0a2a 0x1de37a84dd0a26 0x6261eb812d0311 0x1dfc0dac7810d25)))) (q (q (q (w 0xe5641485a885ff 0x1df221cc57f0d15 0x118c27e443b87a2 0x334254443d87aa) (w 0x137c2d440c5818a 0x13c29a851c8a67 0x14d61d98872809f 0x6160c285230ac1)) (q (w 0x219a291c3530d05 0x35426b4561816e 0x161604c84d68aff 0x161a254c0d50951) (w 0x149a0d7c25d035e 0x1542d9425d858a 0x64e0c984268b0f 0x13aa21bc273086d))) (q (q (w 0x11540b844918922 0x6ee03b81ba88ab 0x121a240c0770901 0x1dc131448780ee) (w 0x18ae03b882e84c7 0x982123c077048d 0x1dc14b426180ee 0x2e03b800a852f)) (q (w 0x420f6c07703d9 0x1dc00a401180ee 0x14be03b852e802b 0x22ca0f7c07703dd) (w 0x1dc187464b80ee 0x1a4e03b8706861f 0x259a32dc0770cb5 0x514321407780ee))))))))) (q (q (q (q (q (q (q (q (w 0x147c12d46b38276 0x5ac2d1824684b7 0x1b2e24c87be8b47 0x1bd60aa81510449) (w 0x49a383c0930c49 0x1ef432c41278192 0x51409e863a8e43 0x1cee04e80fc8e5f)) (q (w 0xbc23a1c27d0375 0xe8c0d180c5063a 0xf44077809107da 0x63438540c58536) (w 0x1c0c34981aa8347 0x9fc3a142f182d6 0x7060e08214863b 0xe8e1fe81770349))) (q (q (w 0x19ca0b1c1bd02c5 0x108a339c151106a 0x79c2ef47038bbe 0x1d7c06283828e17) (w 0x3161a9883d0b76 0x91a12dc1c304b5 0x17323a1c20511be 0x17323a5c3d10756)) (q (w 0x245c3644753875a 0x124a27ec5a909fa 0xa3a3abc0c1024a 0x12c079413f827e) (w 0x81c0b281ba8097 0x98c3b4c223043e 0x1df61d5852c84c7 0x74a3c0c12d0925)))) (q (q (q (w 0x102c3dec4070566 0x136440784a30ff6 0x1a523dfc16b0972 0xf4c3c04695888a) (w 0x12e2a4804a8f03 0xb9c175832305b5 0x20be22e84249053 0x219e0b682bb0811)) (q (w 0x21b624c84a30815 0x6620b6c16d0576 0x76e0d581a703b6 0xea61da83a90a4d) (w 0x137c4c2847710c1 0x16dc1f283ab06a6 0xdac2cf85a10f0a 0x2142439c3ab06a6))) (q (q (w 0xf444394877850a 0x4d419d83ee90e7 0xdac3d383e4915b 0x22c61e885cc8f4f) (w 0x24b439a48b3819e 0xb1c162809a917f 0x20be161882e8137 0x6ba33ec67d0ebd)) (q (w 0x6aa0d7c23f037a 0x150c07841bd80c6 0x34c44e87009193 0x1fa4423489d87a2) (w 0x5e4161887491b7 0x213a47cc4230842 0x4d4026484f826a 0xf7413c867c809b))))) (q (q (q (q (w 0x23f622e84028cfb 0x1bdc22f889d0cb1 0xd4c26e86bd0f22 0x1f5c36884c70de2) (w 0x19f23c8c8450996 0x5f441f467d81a6 0x80433e40d581aa 0x227609988d082fb)) (q (w 0x12ec20284550815 0xaec0b7840a88ab 0x1fc434981a88977 0x1fc62db83e48d27) (w 0x1d9a482c703084d 0x157c0b1c7c902c6 0x24962838848922f 0x2492235c46b1239))) (q (q (w 0x5e4417491d8966 0x24962188734905f 0x1cf44a0c42f0e6d 0x2596218864492c3) (w 0x1d12356c42b0d59 0x10bc31349679186 0x117c47f86dc92e7 0x56c10a48ff88ba)) (q (w 0x85605686d282b7 0x1c82369c2051129 0x130c25d4721821a 0x1b614e806c8977) (w 0x35a14cc2990851 0xa6c0cf40d783ba 0x10a63cb87be833f 0x1da2131c6f504c5)))) (q (q (q (w 0x10cc34a41f583ea 0x26e14d809a8d2b 0x19fa035c12900d5 0x95c22b467f80da) (w 0x1bd6064878088af 0x1da625985091091 0x18b23c0c42d0e69 0x10ac39a47bf8862)) (q (w 0x25e602a82e8912b 0x67e230845f033d 0x1aaa0aec15d0431 0x25c3224461924a) (w 0x25f621586c8924b 0x1b6a4c0c42b0c4d 0x23432349878856 0x104c1c149898c4e))) (q (q (w 0x5400582a68827 0x194316498b8022 0x263e2ef8426931b 0x744279802f02e5) (w 0x206c269857508aa 0x142c4244173856e 0x134e2a380f088ab 0x21f4279c02f06ed)) (q (w 0x20741f64849857e 0x1e1422e87b6903b 0xb0c2da84250ed6 0x10961e8879d07da) (w 0x1f423cec8070dd1 0x158a3e8c4b30a16 0x20bc3db456386b6 0x1352417c43b0c26)))))) (q (q (q (q (q (w 0x9dc2b147038e06 0x1dac4b48613070a 0x158e0678229053e 0x33c3b58785105d) (w 0x4b432c482f87a2 0x2646403871892d3 0xa8201dc03b0711 0xaf41808011002a)) (q (w 0xa741c142bd857e 0xec2b1429b8536 0xee3b580cf0c26 0xe1214ec50b0d75) (w 0xd6c3f042bf86b2 0x9dc0bd822c86b3 0xadc4a6884c82f7 0x5821c1c4bd089e))) (q (q (w 0xd7c1ba4095812a 0x242a25ec4bd0776 0x22a2136c0f104da 0x80406781310116) (w 0x1f86067884e8ac7 0x23222b4c4cb0ad1 0x1ec05e48c98c26 0xa0614085f4929b)) (q (w 0x189a180c3010549 0xfba4c9c6470262 0x6d43fb43b18762 0x6d613c80d30efe) (w 0x1dfe31d812b0cb1 0x194a06bc11b01ad 0x4b4334411b8256 0x265609686528fef)))) (q (q (q (w 0xec20dac3dd0369 0xd6425443b1866e 0x1dac40e429b8536 0xe9c19944a98f0a) (w 0x6721d3c3ed07d2 0x3442bf419d88be 0x15fe067891281a3 0xde2172c2b705c9)) (q (w 0xa9240ec361014e 0x55c40d49138016 0x104170499782a2 0xd1c005499985d6) (w 0xb1c1c4499b8682 0xd6c33640cd819a 0xe2621686ee86b7 0x19b639a842d0d55))) (q (q (w 0x1f7626887dd0f99 0xe3a4cec35d071d 0x20841b5499f893a 0x268e04980f09343) (w 0x6524d2c49f0f99 0x269e21184210092 0x16b20f7c25f03dd 0x18aa12fc0971232)) (q (w 0x1e922d6c4990946 0x143c33a47a58932 0x126624c899e8a1f 0xdc2074c0e90f55) (w 0x152c04880f7003e 0x2462db85a10b7e 0x6e07a801b01e1 0x3c407b80350a49))))) (q (q (q (q (w 0x1842fd40f591c2 0x56e12a815a8ceb 0x12b60b784ad10f9 0xdac01a801f00d9) (w 0x246607880f706e2 0x22642ef866f10a9 0x127c25a84030e36 0x11cc26587cd0936)) (q (w 0x1c6449686e890ab 0x2394374485590aa 0x21544d4c723133f 0x132c33884d890ab) (w 0x26ae215871a8ce3 0x1c744cf872312ae 0x984149485590aa 0x10ac38e499f8282))) (q (q (w 0xa061008280935b 0x26be1db83530a59 0x24820fac24703e9 0x2242c24921896a) (w 0x26c63fe88048b0b 0x11640ab8151062d 0x55c0a881b3080e 0xc5e13984e48367)) (q (w 0x17220d9c4b50365 0x206c34087910f9e 0x54400780090026 0x6cc28584b302ae) (w 0x131c4c7840289cb 0x13942c5842b0d22 0x2400984730cf6 0x6dc0ab8153001e)))) (q (q (q (w 0x162e437890889cb 0x241233dc4c70e05 0x6dc0ab815308e6 0x10ac2e84153898e) (w 0x3c004801302a6 0x54c0d9868c82a7 0x1394344879708e6 0x5440aa895882a7)) (q (w 0x10840f2846e82a3 0x10bc2e84155884e 0x6ce262837482af 0x18740dbc4b50c55) (w 0xbf415384730862 0x54c17a82f90542 0x131c0ab44e589d2 0xbe417a870911e2))) (q (q (w 0x13942d9815305fa 0x139625b837482af 0xb841738063069d 0x187449685988c3b) (w 0xa8423981570b12 0x54c17a82f90546 0x6e412486e682af 0x5360a6862a8373)) (q (w 0x1722124c0b106f5 0x172230ec09f015e 0x1d9a315c05300b6 0x232a2c5c3530b16) (w 0x95c12f4681859a 0x1a3625b87c084bf 0xdd448682b702e9 0x13ce01984f28d23))))))) (q (q (q (q (q (q (w 0x1a44373c2b7129d 0x5d62798175096e 0x23a2279c6e71099 0xcbc1c7469186ba) (w 0x233a197c4cd0842 0x95c10e438f898a 0xd841c7421d8116 0x52e017814a871f)) (q (w 0x76a266c4b51289 0x9220edc1a7064a 0xef41bc42498572 0x1b9e0568378864b) (w 0x219c17583451061 0x131440e42bb8576 0x1f0602e82ea8e07 0x1be240ec42b0e8d))) (q (q (w 0x1e4c26e4831925a 0xfce1f984dc90cf 0xf22437c7971061 0x22da17dc2f305f6) (w 0x23dc46b48b787a2 0x192c165800a919f 0xbcc19386808597 0xde2325c42102aa)) (q (w 0xd9c1d083b30a7e 0x1ee415b81b68d03 0x23de25284a3096a 0x137c3ae8787022d) (w 0x38406e8016920b 0x242605688c4802f 0x25f2486c3d71209 0xa7426e49459012)))) (q (q (q (w 0x1405e429d8d9e 0x263e24d88228d9f 0x1e1408b84fd0d8d 0x13f62db85b50eea) (w 0x1b024adc95b1045 0x24141d083ab0a56 0x38c32a86b907ae 0x256c4be4017802e)) (q (w 0xa7434786c7002e 0xfaa00bc8e50d9a 0x17ec1d9833b09fa 0x49409d81430c6e) (w 0x2272295c29d09be 0x1b0431b83ab06a6 0x2140ab80a1013a 0x1fe407e867500aa))) (q (q (w 0x137c27e40a18202 0x4bc32a44fd853a 0x195231bc33b07d6 0x7ca32ac53f0256) (w 0xb8c03a80730562 0x55c19880470086 0x195405680b107d6 0x40c04288b10d82)) (q (w 0x18dc2fd86750d0e 0x14ac05080c109fa 0x1b3400b86c307a2 0x1b1a00bc29d11ca) (w 0x1b0429f893d128a 0x5c1d083ab0766 0x5e14e88e50d9a 0x10e1d5835311a1))))) (q (q (q (q (w 0x4d4427833b1175 0x2c624d84d88143 0x1b1a0f9c4c70806 0x10bc21886c9110a) (w 0xb8e26e85130d9a 0x209421d84150d45 0x17cc2f780cf0b06 0x5c1e889850c2e)) (q (w 0x1afc26486b90d86 0x221426c87cd0d92 0x5e239829d096a 0x77c1d1c1b10745) (w 0x192c01182cd0bbe 0x208c40481f30936 0x1b1c21586c9098e 0x11cc171869d002e))) (q (q (w 0x5c47286cc802f 0xb8e17f875a802f 0x1b1217fc3d1019e 0x12c200bc017125a) (w 0x1ec03e8393073e 0xe4e26983ee80fb 0x1f8a1cfc4d111d9 0x13244ce44b187ae)) (q (w 0xadc25581b689a7 0x4b41f644fd909a 0x174479452b87ae 0x15c16782e48a7f) (w 0xeac1a986f485cb 0x185e15c86908bf7 0x125c1c8807b0545 0xf5c49c407b89a6)))) (q (q (q (w 0x3600686ce8723 0xd74487807b0551 0x18de4108846892f 0x16842df8531012e) (w 0xf4425446558b6e 0x188404586408953 0x1a4621787588ceb 0xa86205887d0541)) (q (w 0x5bc2dec1570b79 0x64a150c4c30542 0x1a5a0c9c4cf05b2 0x2d42de415382a6) (w 0xaf420240b58146 0xb661a9825e857b 0x3215ec4c10579 0xd7c1bd8375077a))) (q (q (w 0x133e3e0817086f7 0x55a11fc23f04b5 0x130c0b782230412 0x7643d6416f843e) (w 0x12cc22a425b8eb6 0x2ee05d84ac88ab 0x1082256c0e30fb9 0xb5c1974421898e)) (q (w 0x6e610581b885af 0x19ea105c433047d 0x33c464423f87ee 0x5ce25a8172865f) (w 0x192a15dc05f0575 0xc740d14433898e 0x19ee0be866a8c97 0x1eb234bc78d0cd5)))))) (q (q (q (q (q (w 0x2c2de44138826 0x1a8e1d9878a8d3b 0xe1235cc1b11121 0x235c2f780ef104a) (w 0x1afe1e8845f0b52 0x1b06056813b0489 0x1e3a11bc31d046d 0x29449f46c384ae)) (q (w 0x6f60fb81bc8d8b 0x220a348c6910e9d 0xf0448d46c791ee 0xd7c1dc84788d93) (w 0x1b3e20d87b68d9b 0x1d6421589570e8d 0x4d419d84248deb 0x18c032860d0c5e))) (q (q (w 0x1a4c1fe80e50e66 0x13fc13e81f10182 0x6344d281a30c96 0x1a6c3ac86f50e9e) (w 0x39647288310e7e 0x12a213ec7530c9d 0xff62a1854b0b7e 0x1d1a212c67b0dc5)) (q (w 0x1be44ab88e510f2 0x12a634b86b70dc6 0xab43b5829b0ebd 0x524108836d0ae2) (w 0x57c100835301aa 0x17602e85868537 0x1be425480e50849 0xbc440e874e855b)))) (q (q (q (w 0xdb634d80651046 0x7d4051808504f9 0x1d3c3fa818b02ae 0x6ac3a381690856) (w 0x18c0fb82f10352 0x1dac2da88530c1a 0xdb431780cf0ebe 0x1b8c1e888e50eb2)) (q (w 0x20c439f869b01ca 0x12a4156829d0f96 0x39628b84dc8147 0x1222051c0a30df1) (w 0x10fc0a3834d03f6 0x1e54122845b05f6 0x1ae42528165062a 0x9bc34688071306))) (q (q (w 0x39441188310102 0x12fc39288310102 0xa2c34641478146 0x596051872509ba) (w 0x13c447588f50b65 0x28c392816502d3 0x3742d94147828e 0x20c439f416581c2)) (q (w 0x25ec059816883eb 0x248c278805c82d3 0x59202ec0b301fe 0x51c39988630572) (w 0x3ec05986f90f6a 0x254a02ec16900ba 0x234c39940e181c2 0x17602e87250146))))) (q (q (q (q (w 0x40a07dc117055d 0xf4412d4147815a 0x5a60a1880a82cb 0x19dc34380470b79) (w 0x5c35d41fb8202 0x96e02f82ea802f 0x25da137c1810839 0x206a0bac4e502ea)) (q (w 0x9f6255894f0052 0xa76122875701fd 0x69c0e2802f02ed 0x5de01880230352) (w 0x69e1d5835306d1 0x24420e2c20b09dd 0x6c04d420b8766 0xf9418284ea8037))) (q (q (w 0xd6c00d42ad875e 0xf4c09687650192 0xabe01082988037 0x24aa15cc2d1128d) (w 0xa52178c209013e 0x7be289829303de 0x1502149c50d09b9 0xecc092827110b2)) (q (w 0x1904149805d0fda 0xa4614887c70276 0x934092853d0fd9 0x17414882670c82) (w 0x168c24343158526 0xa540f3826503f2 0x1a141488247062a 0x79e28981f90526)))) (q (q (q (w 0x5a148c4b706f1 0x9a400b4247848e 0xa4e184830a84d3 0x1c92184c0a7115d) (w 0x11dc3f8430b875a 0xeac1b588610b42 0xd361028958862b 0x921b6c8e50cd1)) (q (w 0xc3c21987310586 0x202441187230936 0x1cf40cd842d0e9a 0x137428587590a2a) (w 0x6a21bcc3fb11ca 0x40c219828d0046 0x202441181770936 0x9e4406402391ca))) (q (q (w 0x4ec1b6864d07ae 0x142c3ac85150e7a 0x19a20bbc8e509ba 0x20142ee87850ee6) (w 0x7ec48443d38dc2 0x9141e9864d0cee 0xfec1bc86b5131a 0x1d6428a873d01da)) (q (w 0x1b840bb84dd0a16 0x1d2c391437991ca 0x9ec04280ad0182 0x206433443d3848a) (w 0x8041e986b502fe 0x193443f880c87a7 0x1d3439883d107a6 0xde43a288850d1e)))))))) (q (q (q (q (q (q (q (w 0x142c39e875902ee 0x239437084dd0a2a 0x137428a873c82ef 0xf4e39886a306f3) (w 0xf4a1f2c8e501ba 0x23941f285bd01c2 0xf9613c801711d6 0x1cc404288b106f1)) (q (w 0x16f41db80e111ea 0x239425782f10e46 0xf94326442591d6 0x5c472824d04ce) (w 0x193405588f487cb 0xf9417884250b7a 0x5c47588e50dc2 0x4041f2c36d0182))) (q (q (w 0x5dc3eb875900aa 0xf9407e442591ca 0x23ac21285bd013e 0x5dc00b87d70eb2) (w 0x96427743e591ca 0xf5c26f81dd00d6 0xecc258833904f2 0x17b43ba85f30ab6)) (q (w 0x234c398406b8ee6 0xdb4326806b10ca 0x50c09d873d0c16 0x1d641f28125028a) (w 0x1b840bb80170fae 0x1ae472875101da 0xa2c49580f9044d 0x132c4528205050a)))) (q (q (q (w 0x1d64477873c81f3 0xdb407c80170c9a 0x1ac3e881450276 0x256c1e9414591ca) (w 0x9c413f8257032e 0x8e411d864d06da 0x1fe42de820d013a 0x1d6426580fd04f6)) (q (w 0x5144aa88e50fa2 0x23bc1bc417780d6 0xdb42de86770c9a 0x1f443ac817701b6) (w 0x1ac0a2895511ca 0x5de4b78016828b 0x1c92035c06b028a 0x19a20a2c7330146))) (q (q (w 0x106c21d42278bf6 0xde60da866886db 0x1b8446983d38e62 0x5c1f2c96f11ca) (w 0x10fe2168744884b 0x1c8c1d583910cd1 0x15dc2dd87bb096e 0x121e1d5836a88ef)) (q (w 0x25ac319859d09f1 0xab42b8878502ca 0x15dc2dd84df07a2 0x19a20b2c5310bce) (w 0x15bc0b283a50036 0x1e0c39188090e9a 0x9c414781ed047a 0xf444c28501055a))))) (q (q (q (q (w 0x1d440a984770e62 0x15c43c2876b09be 0x14c42f385bb0fd2 0x182c26e850b0eb2) (w 0x24b439e86b5009a 0x1524212806b0c5a 0x14ac33441658aee 0x20243a6843d0ace)) (q (w 0xe941d783ab0e46 0x1d440b2824d09de 0x15c43c284df0e1e 0x1d6429885e70b76) (w 0x1ad402684dd0a16 0x1ac316892d0e7a 0x10fa026c5770a92 0x20243e2874d09fa))) (q (q (w 0x13404280930e46 0x14c42f388050c9a 0x137435a850b0eb2 0x1ac316892d0e7a) (w 0x1b1417e404d884a 0x6e41ce81cf1236 0x16f405b861682cb 0xd740738165111a)) (q (w 0x220c1fc84b702a6 0x1c8a05bc8090996 0xf142d6416592ba 0x1d1444182b702ea) (w 0x142c35a820f085a 0x137439188090e9a 0x23bc3344175884a 0x16842db83908373)))) (q (q (q (w 0x84424a84870cd2 0xeac049868f0e8a 0x73c1138730839f 0x1340dc864d02ea) (w 0x1d6439e862d0d6a 0x1ac49684dd0a16 0x21a4334404d884a 0x6f4305813502eb)) (q (w 0x229c39187c902b2 0x6e637083790e62 0x1d320dec3d70cd1 0x127c149864b0606) (w 0x1f344b1837103e2 0xd542d08775051e 0x16dc126825104e2 0x1ddc2bc88d10386))) (q (q (w 0x1c3c0a9895f0b2a 0x1c8c1d5809309be 0x6f43fb84cb100e 0xeac2008370837b) (w 0x229c3a287230126 0x1d320e1c4df0d1e 0x20bc389843b0836 0x1dac3d681c30e62)) (q (w 0x70c39841cf8f0a 0x1fa42f381cf07a2 0x6e42b885770a62 0x142c3ac81bd0dc2) (w 0x24b439e84dd009a 0x136212806b0c5a 0x22ca0dcc09309ed 0x70e04981bd8756)))))) (q (q (q (q (q (w 0x25aa026c8e50099 0x5720adc15b0ffa 0x17342d380d10a62 0x3541d585850f06) (w 0x1132068c20106a6 0xeac3d38861060a 0x148c18287f082bb 0x19fa0e7c3ab089a)) (q (w 0x178c19a83390f62 0x257c2758779026e 0x5740448099039e 0x354068855d0b8e) (w 0x137c1e8817d02b6 0x8041a9825f03ba 0x235431940d18756 0x94164896d0642))) (q (q (w 0xa6c06a8591085a 0xeac1a981dd0402 0x188a06ac3d109be 0x7840cc4137925a) (w 0x57644f871082b7 0x1aa434f81c30d4d 0x12541cd41cf8d56 0x24c4d1877d0a8a)) (q (w 0x10e1e88042844f 0x9440ec80390b2d 0x22404c883704aa 0x137c45b89630926) (w 0xd4c1e880430f52 0x123c41b41d98756 0x1d6211ec3d10926 0x49404987910086)))) (q (q (q (w 0x2394316804d02ca 0x5961f2801700d6 0x1c8c04580c9135d 0x1e8432686690eb2) (w 0x1cf428a81410a1e 0x18b4026812502ca 0xf9400b806b11ca 0x256c46140c98996)) (q (w 0x59635a868f0e8a 0x2dc32689b10439 0x59406082270e46 0x1ad40af892d0e7a) (w 0x1d143e88759024a 0xd5418141658d1e 0x94446b844911a2 0x19a445c83d704aa))) (q (q (w 0x24c1d584df0e9a 0xa1424f87230346 0x13743e688070e7a 0x1d143ac8165125a) (w 0x324398868f0fa2 0x1c3c02681250996 0x5c03588e50c5a 0x5d439140c987ca)) (q (w 0x1b841e98125114e 0x18b41f280170192 0x136472804d00d6 0x2c626480b1061d) (w 0x9aa064c2cf05c1 0x16f4106814f06ca 0x38c070827b0ff2 0x59610187c2829f))))) (q (q (q (q (w 0x116a0bac0db0b79 0x16ec1c841a38632 0xeac1d9863e841b 0x89e3c28984843b) (w 0x65212fc51308dd 0x8fc2ef88dd12f2 0x14441fb84c7134e 0x89c2cf41959262)) (q (w 0x11643cf423f8f06 0xa16049878284d7 0x1c9a147c68f0dd5 0x1c2c21142938f22) (w 0x1f3424d87a50cde 0x21820c6c18d098e 0xeac26f895f01de 0xb5c168815481df))) (q (q (w 0x17743c289850dae 0x1b541d5845d0ec2 0x127425b86d90806 0x15b437185150936) (w 0x131c207845509ba 0x63437088850db6 0x1a7a0c6c18d0da2 0x1b6c370818d0862)) (q (w 0x1b140ab429b910a 0x10c435042c99236 0xc8644080168633 0xc660c6892d0631) (w 0x221418c892d0ddd 0xd9643d80168633 0x1bda1b8c9650c69 0x64218cc319125a)))) (q (q (q (w 0x13437b419184fe 0xde6218872884ff 0x1a9a1cdc2d10865 0x126c1cd439d910e) (w 0xf4e40483af9046 0x26143af8039033d 0x55a0cfc3d110e2 0x40c47a80db00b2)) (q (w 0xc54113405981fa 0xd4c14280930b3e 0x10ca113c4df07a2 0x126c24f88990bbe) (w 0x131c404882303e6 0x1eaa142c29b110a 0xa14230429b8956 0x22140c6831904fe))) (q (q (w 0x63447286ec831b 0xa14407818c850b 0x11cc02686d0850b 0x22c43754315831a) (w 0x1baa18cc3ab0126 0x3ba11fc093047e 0xc6411f87a70882 0xe041d5809306a6)) (q (w 0xad448040ef87a2 0x11ac384847d0b32 0x12ac1b184030326 0x13742898285098e) (w 0xc5416885af031a 0xac23e81f28327 0x16bc0c980e70b32 0x144c18a828505a2))))))) (q (q (q (q (q (q (w 0xb82015c18d09ba 0x17b416185a10a36 0x5c1a98985004a 0x2204375845d08fa) (w 0x131c207802b03e6 0xc5440488550756 0x144c28386f9050a 0xafa015c18d09ba)) (q (w 0x12dc481418d879a 0x110c44286248327 0xda4010819e850b 0x1dac3c287b106b2) (w 0x13ac010c5dd0bc6 0x187c1a983ab10e6 0x137c1e8802b1012 0x194011419f850a))) (q (q (w 0x1372142c8850047 0x24b438c83fb0046 0x25c426a40238dd2 0xad4011871a856b) (w 0x160c412823502f2 0x34c13c85f30bde 0x1c5c1e8865f0eba 0x24b438c84550e4a)) (q (w 0x5c100861f0dd2 0x85434c40238056 0x205424d818f0b26 0x1e642c940d39046) (w 0x1f4c2dc818b03d2 0x12e4055826704c6 0x187c09d80d30046 0x11740f940238dd2)))) (q (q (q (w 0x20142ee8785130a 0x18fc38b887b002e 0x1c6422a87250046 0xf4a011c6e9125a) (w 0x1ba4011888511ca 0x132011c4c7100e 0x11540a28621033e 0x82069c02306ce)) (q (w 0xf4443983530756 0x18cc2f489848043 0x84275847b08ea 0xa1426e418b89be) (w 0x1c9a069c0d310f6 0xffc1b7418f925a 0x177429885cf0436 0x25c12b84ef0bce))) (q (q (w 0x1acc0fd419f876e 0x10cc100819f0c86 0x19443d849b002e 0xd9c45f84431046) (w 0x137c015802306a6 0x4dc496804d08e6 0x11540a284c71106 0x34c0c7802306ce)) (q (w 0x4de407873081a7 0xac40788110cd1 0x34c37681370046 0x34c27480e4826f) (w 0x10ca10ac13708e6 0x126c442806503f6 0x67c31d872f1046 0x1bbc10084df0886))))) (q (q (q (q (w 0xd4c4408885002e 0x11cc10a86eb0c36 0xd9c01584c7026e 0x7d209bc0d30046) (w 0x137209bc137103e 0x34c41184b31076 0xb0c4a3419f826e 0x1bac0cf847d004a)) (q (w 0x208c00b84b3028a 0x103c43d81f309ba 0x4dc069802306ce 0xe8a069c0d30c36) (w 0x4de2ef81df083e 0xd9c4728885075d 0x67e069861b0046 0x7cc26e847d0571))) (q (q (w 0x5520cfc0d3033e 0x7cc0cf81df826e 0xb5c44288d3098e 0x34c411849b093a) (w 0x1bb4407839a833f 0x126c442802306ce 0x67e0698823033e 0x126c0cf88e50735)) (q (w 0xd9c0698823110a 0x8a405840238046 0x67e011802b01a7 0xac10ac8110cc5) (w 0x98e496819f0e4e 0x131c131892d1321 0xa16149871884c7 0x131c13188f103e9)))) (q (q (q (w 0xa4e407862284c7 0xa4c01187bf0c29 0x1bb2149c8850c4a 0x133c26642b58ed2) (w 0x6c413583450566 0x1bbc25a83f7032a 0x8a426388810862 0x144437b86a10056)) (q (w 0x8c37682b509ba 0x1bda0cac29304c6 0x22f435041b1901e 0x5cc37442638046) (w 0x8c26386eb0f22 0x98c440865b07ee 0xac11484c70df2 0x24c442f41738046))) (q (q (w 0x8c35083e10a2e 0x65437b817309d2 0x1ba406a80d082e7 0x220437c80171012) (w 0xac26386eb123a 0x1bcc01186a1032a 0x8c069817308e6 0x4ac41b40d18056)) (q (w 0x512069c3d704f2 0x67c26388f11012 0x843b040d581a2 0xde435441738756) (w 0xb0c1ce802504c7 0x220424d80170866 0x103c02688071046 0x67c0ca8023098e)))))) (q (q (q (q (q (w 0x34406a888511ca 0x3461af83248047 0xc3a06ac92b002d 0x65601582290536) (w 0xd1419f80771225 0xb5424682e680ef 0x9ae0058300833f 0x1d403981c900d1)) (q (w 0x54008869c80d3 0x1ba43c886ea80e7 0x726008826a80eb 0x9ae1dd83c300e5) (w 0xa4e2f985830e21 0x514011823f0dd1 0x23f414dc365103e 0xa6c37642b58dda))) (q (q (w 0x108423e88ca8573 0x79412f84dc857f 0x79621084c7084e 0x97e00282c1033d) (w 0x18c26e82bf069d 0x231c21088cb064e 0x221441184b704be 0xafe263802b0452)) (q (w 0x231400380e90571 0x117419381e5057e 0xac11484211196 0x97c24e802301da) (w 0x131c4428823096e 0x33c1a988f8800f 0x131c20187270e32 0x8c01583650402)))) (q (q (q (w 0x75401b818481d3 0x14c41bf80f30422 0x9442d885830a96 0x162c1c3887504aa) (w 0x1c64067809306a6 0x80439387390e6a 0x10c409b81ce806f 0x1c6c374804d08e6)) (q (w 0xb3410782290386 0x207c0a2803701d2 0xd9444282c305a2 0xde207802b0046) (w 0x4de1b2820f026d 0x11cc09b8431039d 0xdc39486eb009a 0xb34168814501d2))) (q (q (w 0x8a441184b7000e 0x207c011802b06ca 0x132003c98f110a 0x1ffc1b840e98862) (w 0x8c01583650402 0x207c37c413789be 0x15dc060804a830b 0x24c3e481951252)) (q (w 0xac1b28725028a 0x57c404881f0046 0x8e40f83650d6e 0x12e24d81df03e5) (w 0x13423980231046 0x131c0fa8747030a 0x221440f8365041e 0x12a011c00705e6))))) (q (q (q (q (w 0x131c026882308e6 0xbcc4428365041e 0xf7c24c404b800e 0x201c24d82b505a2) (w 0xbdc17984c71046 0x1bb4025c04b000e 0x79425b803682bf 0xbcc393815f1046)) (q (w 0x1bb20afc04b000e 0xbcc0af82d103ca 0x12e4c7804b000e 0xbcc4c7803703c9) (w 0x12ac0cf4037800e 0xac41e283750592 0x1aac07486ec82bf 0x3a602588850e6a))) (q (q (w 0x12c442803704c5 0x57c09b4037809a 0x22142638037096e 0x3a4026804b000e) (w 0xac11480b10046 0x117414d40078096 0x1c058880703e6 0x8a4263804b01d2)) (q (w 0x204432c40078056 0x207c00388310047 0x2024375802b0dd2 0xb5c40781548057) (w 0xb44411849b093a 0x24b400384c70056 0x151c4564007800e 0x13b43fe890a8057)))) (q (q (q (w 0x13b201bc08b04ae 0x1ba2025c2550382 0x13bc37783b70d8e 0x95c2f68775020e) (w 0x5c378863b0a66 0x20c426f892d000e 0x3a621586ee8163 0x2c421481378de2)) (q (w 0x1bdc49683cb000e 0x255c0744155925a 0x24b437886d102bf 0xba20c2c27f000e) (w 0x1943f781fb07e2 0x24b41f0861b09ba 0x6543888658832b 0x17cc2c1818502aa))) (q (q (w 0x24b400386f10a66 0x55613f83cb1062 0x61600b842901d1 0x9fc00386f102aa) (w 0x1c142294155925a 0x1e5c0aa419588f2 0x1e5c0fa4155901e 0x44c08f8658833f)) (q (w 0xaec074411f824a 0x47c1228687017e 0x15643c285330d16 0x95c27785e70bba) (w 0x11cc31d83b7012e 0x1e5c03280070de2 0x1e4c49686e909be 0x25e10783e109ba)))))))))) (q (q (w 0x15ac2c184110469 0x9e41a985f30bda 0x196437582010ec6 0x1754060868f0da2) (w 0x91433b827b0062 0x11cc04b813d03f6 0x137c03280070de2 0x13743c9892d0dd2)) (w 0x1c378818507c2 0x31925a 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(3,231),(5,119860593524869),(6,810733705035423879),(8,119860593524871),(10,119860593524883),(11,1474612),(13,56830176156968597781785874137180528665),(16,115154796513271946324647991),(17,864759853771038775),(18,37782695435645196773670965),(21,10367579129515149041681),(22,125355601207437),(24,1013426475733557361),(27,37783433354930146722947097),(29,1022569303526504009374862876676),(33,4612122915425703165972),(34,91819959591047),(37,114859316620756203868667949),(38,1581168),(39,2150079032935904588249800676261892),(44,6752228991040647995505),(46,138550613057660),(52,515044717463179285298995593348),(53,12953264240),(54,32039670540121858879045636),(57,131956026753228),(58,139102583947456),(59,8302016733900568805522),(61,8191322759755786788996),(62,609140252142318315476731732115),(64,8265100717857529208985),(65,14020088513050473570349),(72,13023815693936053395461),(74,11363649242107862032389),(77,262474421489161483201370275844),(80,34155733495824480477560849),(81,138546787311701),(88,76171182086285901266034782),(90,1080963426908545158),(91,76171182041268048746578077),(93,125908377051269),(98,1062184593820167800035664404501),(100,114363102429319),(102,12618036868861837647879),(104,1098998719897116820),(105,4501442453730211651613),(106,103366039601204),(107,155996766666115920032627212292),(108,212945636025492529259076435972),(112,118208238657671),(114,138554573062336),(115,118211594346631),(116,125357211394151),(117,85771571437601),(119,5192893603666814646240623796330521),(122,56497869158021764166160151371535556628),(124,869295345544470681),(125,7708117872316525064986577489928196),(131,1711436585461653564),(132,134156593668311),(135,549495783079452719),(139,14020088513050473963612),(140,37783433305411991298629661),(141,756658066396815389),(144,37782510779022485043200017),(145,27808430103891370167156756),(147,10330568523584068886553),(155,126459139588209),(159,7121298999746992775313),(162,138552828133500),(163,959354692097482888),(164,15089819494550180372486),(165,761199057473577093),(166,76171329727819428086292676),(167,1080982120351137945),(168,117110136397977),(169,1966243),(170,15101321385),(171,80273342496881),(173,1035932929870848134),(174,4612122897831369629721),(175,105565398114407),(176,11363649242107861958661),(177,6247705145133938837241673724141572),(178,15385134050510213914643),(180,106113140965521),(182,135805055344773),(183,8449455562004655816817),(184,810742502202318980),(185,37783101282034714585767991),(186,8855261398235167637636),(187,1499188),(189,1396146124611772457),(190,391859900516835359),(193,3456759802610970293228846808983953707041439748),(196,36876406926330941489274905),(197,37783101264017567297216567),(198,1540284404982276118),(199,117660696969302),(200,1040437629077045423),(201,120960709206212),(202,633901773896676373163667005650),(203,1035923583082487942),(204,1035927981531652230),(206,1720437186975457367),(207,15100510304),(208,262472003526792244406432153644),(209,1135037413527888044),(211,12544348973408069525572),(215,37480611401557445557133340),(216,15101067376),(217,990909030104334517),(218,5838921759),(219,9298240002969432588484),(220,4612122914324513988633),(221,102266259734690),(222,37782510923167361879187476),(225,37782510923167361879416857),(226,7707625171273715408988742604931100),(228,981900731069595794),(233,1135039063399170237),(236,309517049934625066598818816032),(237,609136020496080744111670591624),(238,548888),(243,72845676707539200691609686),(246,869296994543485073),(247,8892199942721839055008),(250,16912449632),(253,8855333459677899071624),(261,12987070831176628543513),(262,1932097572630159385),(265,1866130252360779871084523250941964),(266,8264704347757697736759),(270,954848891298914397),(271,103366241058964),(275,37783101264014818383667225),(278,1396149973036736550),(281,4612122897830362996761),(283,74356059173768746019111074),(286,3579082729298287919126),(287,529896369865665727575628357657),(289,1270082716897075218),(290,92919471218836),(291,869298643609600052),(292,1098995421160874117),(301,114362364010629),(302,17614360255194815450199068847160803372),(304,869298643609600157),(308,139101174472756),(309,1139542661952872654),(310,18135916674775919785852948),(311,108202919603130169624551471),(317,92919471218838),(318,69218862436280206116585609),(319,1966192),(320,26296424243129542303227924),(322,1139533865390080096),(323,16980517079),(327,15369502806),(328,120960574963860),(329,1724908897409687577),(331,77378373722804218773110941),(332,3689691126247949647876),(334,3428106077404426905041380137689170),(335,1491011),(336,594280438199043157025853948038),(337,896305396087570564),(338,950348591616016516),(339,124804368744580),(340,120960709206164),(342,114860939934234693262360653),(343,3689691126248151072774),(350,8707894651365021622478),(356,9003002016996808245361),(357,981902929958592674),(364,4612077878327770497053),(365,1035945575865442438),(369,4612109404625277739030),(370,8449568166842706763911),(376,103366240968851),(378,923326993851793540),(380,932334193106534532),(381,1135030266232430748),(382,986377388634980484),(383,4612122915424159850521),(385,33551491928950896100589612),(388,9298118379386046562428),(389,9298113844446847803421),(395,210014103363639),(398,869299743725289634),(399,14094897806459651350560),(400,2015284),(404,1108003719927685270),(407,28412966742131483441569812),(409,123314603042287727034376258),(422,959367338091905177),(424,115465402844037060047372375),(427,77380587620358628872519861),(428,1540282755446136851),(429,1540282755445891091),(438,846784538363160590171068751897),(443,120960574849172),(445,73752555629771149290963079),(446,1751936540138848260),(447,1396149973036736534),(449,1139543212245557396),(452,125357211312169),(455,117111143178387),(456,1585320401322631193),(457,29319845686869884097708052),(458,36876406926329292692013126),(459,117110136447109),(463,999917328870596761),(467,8276094662233603991441753449431069),(468,2535563671855448907461402672087084),(472,12987016787980898795549),(487,14610298741271156064322),(505,15101304993),(508,15436906723),(510,1265564827444174880),(516,129757741613220),(518,3456759802112509794809503356636015011421011972),(521,115465033909150088096833618),(532,125909182357673),(538,25636462686),(539,210013029621815),(540,1400688211173105726),(541,12618009843414642122777),(548,37783433323428041827393568),(552,1099010815599329485),(555,1878069769794920477),(564,68725181423645),(568,104465887043734),(572,125908847075538),(576,77682782100701645718757512),(581,124523971655819918433755218),(584,1711436585126035507),(587,999920077985456290),(598,118210789040281),(600,37782510945682611237027871),(605,125909249466501),(606,139102919499972),(617,122060220833990),(619,1787965337157812228),(621,4612077878328240087065),(622,256),(624,1711436584052031547),(625,1823994134176776196),(626,120960574963908),(627,17181630677),(632,117110136438931),(633,8449568151446926557316),(636,1819512527466643500),(637,14647012062339038109700),(638,9298240002968560173204),(641,4058720597062372016160),(652,1842030525603495980),(654,1783483730447679532),(655,1751958533056086060),(656,869298093987987519),(657,15385147574503235821645),(658,6896281739058667973788143892611076),(659,262470492037476332793191841836),(660,1724931989905834064),(662,27808430166941764950343700),(663,7859128224801036189853),(664,3547445),(665,1720443784716410974),(666,12987070831177568067609),(669,3350797),(671,950348592085876873),(677,3547417),(680,3350811),(683,3514653),(684,3547421),(688,1031445275242373253),(689,29319661129369800717606937),(690,262470492037476332793527459884),(692,16576725046),(693,1878068121400131634),(694,16375398454),(697,1098977826827509908),(698,129757741859012),(700,29319919527918514005606420),(701,3579082729299831734292),(703,84628017354219986402648089),(705,3547447),(708,756685010740740136),(710,139104395722838),(716,105562915258500),(720,3416405),(722,562997787881807901),(724,1720442135448969310),(726,9298271534214339461316),(733,3514721),(734,131951194325124),(736,609136019573621941037767655577),(737,3449191),(738,2941237),(740,963850593599782998),(741,4612068869479717904409),(742,3468402264857574031380),(743,1860053722890649650),(744,1035908187637710950),(745,1008886589873487968),(747,1035927976699158551),(748,125908377272456),(749,1085493419378909320),(752,73752887527039391577047177),(757,96768365985945),(762,11437373172956055117849),(763,1540278906819698713),(765,4612122915425703157785),(777,15237433991081509568534),(782,7896021699202881994838),(789,7895967656007152246870),(793,1585320401323090000),(795,841892317581220102634742194196),(808,689133764974657566),(810,13023838211936069525533),(814,703187724824897537175839735820),(822,1026943871617917024),(824,1035946124077498521),(825,100616253898804),(826,7895909108658213396501),(827,87971467567237),(828,7859209291242790887558),(830,391859900516810783),(831,462804790350093481308189430282135533568004),(832,604179122219481683581312147508),(833,15385147574503101579341),(835,87971199082632),(837,1720443784716410942),(839,1876183),(840,1135039062928752681),(841,869296994006646920),(842,309519165997544756919495245870),(850,1098977825887781011),(854,1026913081601351720),(857,869283249036984348),(860,1135012671898640540),(862,2072817),(863,2474733777227801225469692737691669),(864,959372834844680345),(865,11363757328498918924313),(866,1098999269652930707),(868,123709353599109),(869,135802303979668),(870,125909182669013),(871,945889556972060246200029601814),(873,1031424932129742981),(883,9003002017000365203609),(894,9003002017000365400221),(896,1720435537305067551),(897,120960574726291),(899,8412399899736201928725),(902,869283249304879120),(904,1396146124611641369),(905,15237433991081509568537),(906,208924121587772),(912,88521223381022),(919,123705863905308),(925,720662262310944915),(929,74356059200793093166407842),(942,1720443783440949279),(943,1540282755446382614),(944,1711436585461653596),(945,1720443782971187231),(947,11363577188362450542617),(949,3383639),(950,3383607),(951,18740379584583234373206036),(952,25691961310803128658108438),(953,1720443783642275871),(954,3416445),(955,37783433305411993916112928),(957,37783433354953239219109920),(959,105563586043937),(960,1026943867255783465),(962,3383679),(963,3137917),(964,4612109403525766094877),(968,16979255381),(969,17247993952),(971,2072801),(972,792726454291079303),(973,2531613),(974,16510353492),(976,17181884629),(977,3449141),(979,29319919527918515348176916),(982,210015110414430),(983,1927609368179343420),(984,3449173),(985,1866192158128120523177374324523020),(986,869294244422164616),(987,14094852763866106617878),(988,1099002018432434381),(990,623995533130296754882104238244),(994,117111746961556),(996,11363577185613537116185),(998,1999031),(999,17181868247),(1000,16980123831),(1002,968383332164452484),(1003,2072769),(1004,1107986125593690175),(1005,7822108620468337147932),(1007,14429634695),(1008,84628386433217748785111057),(1010,3416373),(1011,2793781),(1012,3514709),(1013,9297843613625530097688),(1017,210013029646387),(1020,87971199107205),(1021,135802303979684),(1024,4612122896731656658969),(1025,37783433305389451108974621),(1026,1711436584387518493),(1027,2015445),(1030,4612122919272450531357),(1031,1974497),(1032,562997787881824287),(1033,103366240837765),(1035,1080990368634101844),(1036,4612122897831168360479),(1038,1135032458745356391),(1042,3449175),(1043,3137879),(1044,1035945575193837702),(1045,17181884645),(1046,990910129816969369),(1048,16913277052),(1049,37783433305410893599178784),(1050,100617461989524),(1051,4501442454832206561312),(1052,1035945576267300947),(1054,3514711),(1055,28412966863738020437475350),(1056,92365487071272),(1057,1098981675453816980),(1058,2072822),(1059,12544222866021097578525),(1060,1031448574247477381),(1061,139104731275445),(1062,125908377288852),(1064,134702926586006),(1065,12987016787982039588881),(1067,959382182505652377),(1068,14362091615),(1069,124807187701924),(1070,4949474988139360298996830359486549),(1072,37783433354950489835978772),(1075,1015904),(1077,864776896871931929),(1078,135805055565988),(1079,1843324),(1081,4612194978517433884692),(1083,9482729941910569623702),(1089,2015461),(1092,14020088513048594579485),(1093,963862685744357416),(1095,15790975927630359339028),(1097,141304157577340),(1098,1026943867926929504),(1099,1139527817807241369),(1101,117659959222405),(1104,123708011634869),(1105,104465887043719),(1107,1761493),(1108,18135842874288826065534996),(1109,9002898420463094104198),(1110,12987016787981905371153),(1112,3579082729299831341076),(1114,125351037247583),(1115,4612122918174616682528),(1120,118211795656837),(1122,1026937276561686660),(1126,126459139588137),(1127,33249039131141550303870998),(1128,29319919527918515347783700),(1129,1761461),(1131,4501501003276764282912),(1132,37783101291041914310328352),(1133,15827743311141397766173),(1135,9076667379610442653865),(1136,12544240884268098854917),(1137,37783433354953239218593817),(1138,1974465),(1139,87971199090833),(1140,117112082825364),(1143,563003283292282909),(1144,16980558017),(1146,87971199090823),(1147,9298271534214339633365),(1149,1108003720128938134),(1151,8449428503021012918326),(1154,37783101282033065653624863),(1155,4612122917624860639254),(1158,37783101282034714921066527),(1159,120960574963845),(1162,12544222866020157857817),(1163,7870337527507329603326250598998020),(1164,56497869158019043824780075127055523860),(1165,120960574529669),(1167,132505044287624),(1168,8449626707038980866180),(1170,8412417914134711410709),(1171,16980304065),(1174,1843393),(1175,15385134050509878386741),(1177,2072791),(1178,1585388575674605662),(1179,1396146124410314774),(1181,135805055705252),(1184,1035951067181613097),(1185,125908376780947),(1188,125908377272518),(1189,125908847091925),(1190,6641530511650326749316),(1191,8449559153044570308740),(1192,125908376821907),(1194,100616052613255),(1195,1876151),(1198,1745079),(1199,4612172460519766794272),(1200,1080990369439285289),(1201,4612181467719021535264),(1203,1080990369707851817),(1204,105559626096665),(1205,14020088513049064284205),(1209,1035911484762562584),(1210,125908511531156),(1215,14093875484396838723671),(1216,1035911484763054104),(1218,1720443784515035223),(1219,1026920778182746166),(1220,8486204919017993052181),(1221,124809201172684),(1225,8486204919017993150497),(1226,756658066396815385),(1227,15369674915),(1228,13960249479),(1229,132505782591621),(1231,77379554359468629844836509),(1232,102770058275970783923052564),(1233,10330559516384881221654),(1234,1499315),(1236,14227996756),(1237,1026937270857162836),(1238,1035944470111887444)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692885,get4 s2692885 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692885 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc440388f701d1 0x11cc378861b0f2e 0x24b40d8892d000e 0x125c1dc82ca8063) (w 0x12dc05386a4812f 0x14243e78074817f 0x110c377411f8966 0x9e421c4185806e)) (q (w 0x1b4432c81b18e22 0x47c41886f70f9a 0x47e49680070de2 0x1bdc08f84b501d1) (w 0x203c49680070de2 0x10ac37b411f8062 0x1bc40e7c6ef0383 0x5c214880f03bf))) (q (q (w 0x47e4968007023e 0x25a0f2c0071359 0x134c08487b902a6 0x159204bc4b706ba) (w 0xf641408447088a 0x2c412b808b006e 0x1bac36886f70c76 0xa7c01880170de6)) (q (w 0x55404b84b70f9a 0xf0449684df09d2 0xefc1dc80730636 0x7f40d44037823e) (w 0x1ae40e680690332 0x23a445580bf05ba 0xdc1cb867905f2 0x12dc3e6892d000e)))) (q (q (q (w 0xcfc1e0815309d2 0xee4039832d059e 0x18ea01bc11f077e 0x1a636886f7030a) (w 0x1b7201bc3f3006d 0x25240ef4097930e 0x96c2de40b1800e 0xb3c01b836106e6)) (q (w 0xee4039833f0162 0xde08f892d077e 0xd8400b847900d1 0x17c02b85bd0e06) (w 0xd8403b406989be 0xadc366847905d6 0x1c03481df00ef 0x24b40a984b70f9a))) (q (q (w 0x1dc00381de80d3 0x1b2436285bd00ae 0x24b40a9803700d2 0x203c08f84b70062) (w 0x186a01bc3e1033e 0x74c24088e500ca 0x101c3fd82b309ea 0x137425a816b10da)) (q (w 0xfaa034c8830946 0x7dc1988603025e 0x17c43cc82e90b76 0x21643b98045008e) (w 0x9ec34386510b7a 0x11e03284dd0a26 0x1f6c06089370cbd 0x9cc12e407780ca))))) (q (q (q (q (w 0x17d421d82ad031a 0x20c03b861f019e 0x1dd441285bb100a 0x17b42f785f10b06) (w 0x80408783d10be6 0x1b5438b8719130a 0xa7c38e871f102e 0x574330407789be)) (q (w 0x4ec3204083844e 0x62a058c621008e 0x5642f540bf8756 0x11c058828d1006) (w 0x80404180bf0c42 0x220c0b684dd0d1e 0x19fa023c3ab09be 0x26404485a10a46))) (q (q (w 0x21cc2f682c7058a 0xf441a98985072a 0x15b436f86d711fe 0xa7c25a83fb008e) (w 0x137c347804d12ae 0x1b6410a8726808f 0x142c0a28077008e 0x13447284dd0d1e)) (q (w 0x5c4ab8037000e 0x1ba4011828e808f 0x1d203bc9570da2 0x11c03b86f90d1e) (w 0x1b440de86ea808f 0x51447286ed0dd2 0x89427a81d3010a 0x128c25382b3080e)))) (q (q (q (w 0x1a4441886d0ff6 0x11c26e88d302d6 0x11e01b84b512ae 0x1a63b587850825) (w 0x1f3437580230da1 0x122a011c4b911a6 0xf441a984df00d2 0xeac00386f10dd6)) (q (w 0x1de1aa852680d3 0x118c232844b04a2 0x1dec224877711a2 0x1bcc049896912c6) (w 0xeac26f86f10dca 0x49441b40838dd2 0x38c11c827b04e2 0xd5449740b18992))) (q (q (w 0x112c2db82730a4e 0x20dc224846308ca 0xfd44b1877b07d2 0x166205fc3ab09be) (w 0x3841228687005e 0x1b440ed80bf024a 0x20c30d80650162 0x1bcc26c849d093e)) (q (w 0x137c00386f10dca 0x132401180170756 0x1bbc37686e900d2 0x8e01b86f9008e) (w 0x1bb401183d70cb1 0xa1c0e04023806e 0x1bc4377802300ea 0x199a011c047000e)))))) (q (q (q (q (q (w 0xe442158069800e 0xeac08b85e50b76 0x1d3a03ac04d09be 0x1c03a80838856) (w 0x1cda03ac50b009a 0xdc00380750856 0x1d601184dd009a 0x26b205fc42b0e55)) (q (w 0x8c026800700ea 0xd4c35f887280eb 0x1992084c4df0756 0x22d429941178722) (w 0x142c3a380070e82 0x13426e80370e6a 0x17c42dd8116823f 0x1c6c3a383ab023e))) (q (q (w 0x11c01b80750e6a 0x1d601184dd0a16 0x4940a581fb1189 0x2c44b1864503b6) (w 0x127424f83d711de 0x234c26c80170cca 0x137c03288e50992 0x137428587470756)) (q (w 0x21414e40b1800e 0x1ca41a983d110e6 0x1d1c1d580650162 0x1d0422f84dd0a16) (w 0x21da058c625000e 0x1b7208bc14f01c6 0x45c2158667121a 0x136426e88e5000e)))) (q (q (q (w 0x1c4c080bf0992 0x1e142dd8351009a 0xeac27585dd0bca 0x20c02684df0886) (w 0x13402380070162 0x1d401184dd0a16 0x1c44a873680eb 0x2c60f2871a8107)) (q (w 0x8c026808300ea 0x5a011c037008e 0x1a3c356404784ce 0x45e294853280eb) (w 0x47e49689950d55 0x2ac40988f50b11 0x46c31a414b8f6a 0x1aac178814b0237))) (q (q (w 0x46a0a5c125125a 0x24b4355814b04ce 0x52e09286768237 0x21407085cd0d51) (w 0x1a1c08180c102ae 0x1ad41f1806102d2 0x49449686ab11ca 0x1841eb811680c3)) (q (w 0x52c329812f0bf2 0x46c00b84690c6a 0x1c357811f0c2a 0x1aac1d588e50d6a) (w 0x1d43574061925a 0x137c46b888b000e 0x1ad400386af08be 0x24b435583ab11ca))))) (q (q (q (q (w 0x2b4473406180c2 0x4bc30a86350bf2 0x1aac329812d0256 0x49403086a7125a) (w 0x1f1427e86ac80eb 0x1ad400386af09d2 0xecc42088d68237 0x1abc22f86ab0c6a)) (q (w 0x1aa208fc4df000e 0x152c41280b70036 0xcdc1d285f30bde 0x62446b85330d3e) (w 0x5c32983d702ba 0x46c05680b90c2a 0x117c26f8075023e 0x1abc35880610d4e))) (q (q (w 0x24b435584e9000e 0x1c0200dc8e50d6a 0x123c46b40618526 0x33c09888ce80eb) (w 0x1f5c35b40b787a2 0x24c48c401b8036 0x47e00d86a08237 0x5a05cc0b9002d)) (q (w 0x2ac00b412f91a6 0x52e23880168157 0x20120a7c209002d 0x5a0a9c5330f0e) (w 0x89400b41558442 0x5b6111801682d3 0x5a0c2c265002d 0x87c00b40b38166)))) (q (q (q (w 0x2f610780bc8313 0x5a04fc09f002d 0x2bc00b40a7814e 0x62e25c8016815f) (w 0x5a0ccc4c5002d 0x81400b419f8986 0x7061038016837b 0x5c20b5c16b002d)) (q (w 0x20d400b4171841e 0x74e42b8016839b 0x5a0edc573002d 0xd5c00b41df90b6) (w 0x7ce2f0801683cb 0x5a0fdc843002d 0x14bc00b41fd89e2 0x81e4518016840b))) (q (q (w 0x5a104c20f129d 0x20400b42119182 0x85633c80168103 0x5a10fc7fb002d) (w 0x1d0c00b42218da6 0x89636580168447 0x5a11cc4bb002d 0x83c49040bb8176)) (q (w 0x5460a88016848b 0x5a12dc20f1299 0xe3c00b41b38366 0x97e150801684bb) (w 0x5a131c20f06f5 0x83c00640b5816a 0x5be0b78016801b 0x5a132c8a1002d))))))) (q (q (q (q (q (q (w 0x83c13e405d80ba 0x9ee1a6801684cf 0x5a07cc0f9002d 0x187400b41ef83de) (w 0x79e0f3801684fb 0x13ca140c309002d 0x212c00b420f841e 0x5e37e8016851b)) (q (w 0x1ca147c0070e39 0x1ca2039c3bd078a 0x1cca149c2b70856 0x1e44395429b8fae) (w 0x12ac426429d851e 0xbac020821504be 0x1b52020c25d05c2 0x1e440514215836a))) (q (q (w 0x97e12b88888147 0xa863f285a11341 0x804118811d0459 0xbc0e88170823b) (w 0x1294436857511d2 0x266c17542b38946 0xf840c786ea856b 0x1cc400380be831f)) (q (w 0x1ca426e86eb0a26 0x1baa15cc883017f 0x226c3fc42bb8fae 0x2744068640857f) (w 0x3f4029862b04fa 0x414090427d8202 0xa240fb824b0c06 0x1140d486930506)))) (q (q (q (w 0x30403286870b92 0x216413c82bf04fa 0xaec39984dd0cc2 0x1284375818f0e4e) (w 0xae426586d7094e 0x79c19d8730808b 0x9e41d9880d0962 0x180c33088590536)) (q (w 0x49409d81430c82 0xae426586d7008a 0x1160c787270dd6 0x1aa4217804d0dd5) (w 0x116003872b008a 0x25444cb853f0bb1 0xc4c19181c8820b 0xadc260840505ce))) (q (q (w 0x265c29f835f0956 0x220a082c10512a2 0xc8c13581218b5a 0x41423c8311056e) (w 0x25442de805505ce 0xadc08284c10492 0xcec09983ee8287 0x1540a182ea8267)) (q (w 0x92415b89510b7a 0xa8a0a1c1050982 0x63e17582e100aa 0xa9c17380650489) (w 0x74c4a889970546 0x13040828249056e 0x137424181a883cf 0x91415984d8848b))))) (q (q (q (q (w 0x1304124818f03a6 0x124082899712a2 0xadc0a1805505ce 0x113c15e404983ce) (w 0x22da02ac3c91316 0x11fc26e410584ae 0xadc2608143880a 0x128c26084d8831f)) (q (w 0xadc170818f03a7 0x9c133884c831f 0x139a0f3c2b700be 0xbc175840908fe) (w 0x1ec4ba82b7004e 0x1362013c975132e 0x63c2608027071a 0x144415987a0804f))) (q (q (w 0x1212017c2b7006e 0xbc17d844f0a0e 0x20a416d82df0656 0xadc0c78027000e) (w 0x11442ed83c8804f 0xe0c10784ab00ae 0x140068263109a 0x12415b84c1004e)) (q (w 0xd8442480bc800b 0x141ba83770956 0x1602482b70982 0x114402b891f0021) (w 0x12ac1af8209054a 0x265c1ba85610d8a 0x3600282b70982 0x824152834105c9)))) (q (q (q (w 0xadc4cb83610392 0x441a080c8804f 0xa9c0a182e0805f 0x9c42680a50546) (w 0xef401784c1132e 0xadc002800d078a 0x9c0f382b4804f 0xadc002800d077a)) (q (w 0xbc11c82f8800b 0x213406884ab0392 0x13044cb80b90f8a 0x3615b800504ba) (w 0xb840d9834b00a9 0xa8c17a82f9054a 0xadc002825d132e 0xd1c4cc400d801a))) (q (q (w 0x2ec15b800d005e 0x74c0a1400d800a 0x2ec00682fd1332 0x13044cb800504ba) (w 0x33c1364005856e 0x10ec367803a801b 0x1dac1e880cf0e26 0x11b424440278f0a)) (q (w 0xee1d98104805f 0x16f202ac0a51285 0x144ba8211014e 0x2961e888d880f7) (w 0x1eda053c519074d 0x1dac3c283d108be 0x1dac1e887b68193 0x3242a140d18f0a)))))) (q (q (q (q (q (w 0x10bc00d410581e2 0x10b408f401b806e 0x50e217811e806f 0x63e06180cb06f9) (w 0x6ce10e830b0c9d 0x23420e4c8e50dd5 0x24c454407580ea 0x79e022862083a7)) (q (w 0x47a0d5c1ab023d 0x53c0b4416b82d6 0x19340698668829f 0x4bc02241698dc2) (w 0x83e0d380a28413 0x193426f83b302d1 0x89419041698e7a 0x40c01485bc8423))) (q (q (w 0x6d436c402991ea 0x181211cc2090cc6 0x3ac33186430252 0x4a6003894081d7) (w 0x55a11cc92d0471 0x20447a82bf03fa 0x24b410483810516 0x34a040c21109ba)) (q (w 0x18fc36a865f09be 0x16a436e40d3843a 0x13bc2ee80210f0a 0x20410e80d309be) (w 0x174023824d000e 0x8e442c821104d2 0x5a2010c2090702 0x17402380210a26)))) (q (q (q (w 0x1374496821104d2 0x174c11087808043 0x81c11180db023e 0x64439b84cb0296) (w 0x6143448247063a 0x20601081bd0422 0x22da069c0f903dd 0x78c07c807101d6)) (q (w 0x7cc11b85c1005a 0x9340c584cb039a 0x61418e8047043a 0x840de82470322) (w 0x824108826900ba 0xb601086730102 0x52c10380d302e9 0x19cc18e802d0442))) (q (q (w 0xb60108211030a 0x91c01684cb11bd 0x840de82110ce6 0xa2c06d8028805b) (w 0x9ec26e814b01a6 0x6140168151063a 0x8413280210422 0xa607c89548043)) (q (w 0x8a016c14300d5 0xb601680210166 0x1cda029c053023d 0xa42eb88b1125a) (w 0x2bc04f85d1010a 0xe0414e805d076e 0x1c7405586470412 0xb401080b3000e))))) (q (q (q (q (w 0x6cc052864c8043 0x49409d86b30c8e 0x69a014c4e906ce 0x16843ba858f01f6) (w 0xb1c2f683370292 0xd4c1ca85a9022e 0x2641e884df0756 0x164303402d90e6)) (q (w 0x35a02cc0070676 0x1e141c285010072 0x16431985b50ed6 0x1d2436e802503b2) (w 0x2140448099005a 0x77426f83d110e6 0xeac1a9800701da 0x137428980290042))) (q (q (w 0x19b2012c06b000e 0x1b6426588830046 0x137428a80250e6e 0x842d28367000e) (w 0x3b40ee802c804b 0x204433340298042 0x1ac01280070052 0xb61b380228053)) (q (w 0x80433e80290cc5 0x964968021004a 0x15f42ab811d0225 0x95c0958457111e) (w 0x19941d58645124a 0xa60bf84310e6a 0xa401cc4310e81 0x16f406e873a8053)))) (q (q (q (w 0xa409d867701c2 0x84016811f0d1e 0x11cc0128045000e 0x19c2014c92d00d6) (w 0x1141b380070046 0xa43478097004a 0x94022800700d6 0x8c01b8746804b)) (q (w 0x28c02283670d1e 0x11449380070e9e 0x1c92012c0250146 0xa60128927114e) (w 0x144c3ac80491039 0xa40a280070e9e 0x50a014c7d709ba 0x1ac012828f0046))) (q (q (w 0x19141d086e68047 0x17b43ba880509d6 0x842158735130a 0x117c01484df096e) (w 0x201c252892d0092 0x9601188a7008a 0x1dd440286c10c89 0x110c39a89850bda)) (q (w 0x24b44538045004a 0x8c01480210092 0x8a012c14308be 0x10c408f402d92ba) (w 0x1d7403440318062 0x95c08385dd0f0a 0xb436e80290042 0x9401180490e82)))))))) (q (q (q (q (q (q (q (w 0xe844824037800e 0x2b447a86670592 0xa401b86470276 0x1d0401686dd096e) (w 0x1c01280230092 0xf4445380448053 0x1d0401480310e6e 0x8c00380ed0092)) (q (w 0x20ca011c06b004a 0x28a012c3b30262 0x66400b40298086 0xb626d80a2802f) (w 0x8da01bc5fb0145 0x89c0514043837a 0x1760b980a280b3 0x1f2034c1990d01))) (q (q (w 0xf44062406b80fe 0x1f60ec80a280e3 0x97c2f2835311b5 0x47a03fc0a309be) (w 0x7a408f408183e2 0x27e0fb811e812f 0x47a055c1f9023d 0x18c08f40af83d6)) (q (w 0x196032811e80c7 0x47a02dc05b023d 0x15c08f405180a2 0x3160c3811e80af) (w 0x47a069c167023d 0x69408f405f80be 0x36e0d4811e81af 0x5c206ec19b032d)))) (q (q (q (w 0x15d420581d10336 0x1bbc02486e881d7 0x1374289859881f3 0x31413040fb8b7a) (w 0x3cc00e8218820f 0x149414c411d811e 0xc2a7810b05de 0x19a001c079006a)) (q (w 0xf3c0d683e7066a 0x211c186806d0006 0x14dc2bb87e9122a 0x3641be84d70ece) (w 0xa842a280f7006a 0xe03c80930caa 0x36408a879b0ecd 0x151407b80350006))) (q (q (w 0xe03c80930542 0x6410984950f65 0x18da00cc01d003e 0x44c2aa87b10f46) (w 0x151407b80190006 0x1412001c0930542 0x58c0eb80f507aa 0x1ec43d1817b045a)) (q (w 0x154c2aa876d0f0a 0x141200cc2770126 0xc3408d83cf08ce 0x160c2d085f3122a) (w 0x249c395401d8afa 0x604003874f0de2 0x95c051801d045a 0x93c129851d04ee))))) (q (q (q (q (w 0x8b40eb8504803b 0x169c2cf85830f0a 0xbbc17683990236 0x6400e81110216) (w 0x147413b854d0126 0xf9a00cc24f04a6 0x14e41e7806700de 0x7418383ee803b)) (q (w 0x16842ac85b70222 0x123c121836b0b4e 0x94c04980f70032 0xf3c28240198a9a) (w 0x1034155848f03ae 0x86448a8847045a 0x1f942d0876d0f0a 0x9dc00c85450a86))) (q (q (w 0x13ec0c7851d0abe 0x24c06180cb0402 0x1d2200cc253049e 0x134379401d800e) (w 0x1342c686f8803f 0x1f9c470403584fe 0xa036c201012a 0xe06381310032)) (q (w 0x123c3c285bf063d 0x150c2a582530aca 0x74c3b8852d0556 0x1b400181231346) (w 0x66098808d0402 0x1c31380230de1 0x1e603282e880df 0x70411781ed0a41)))) (q (q (q (w 0x37c07d408d83fe 0x3ea04ac6870202 0x23ea02fc05f00ae 0x53201ec2d3007a) (w 0xadc44180410946 0xcc17340c38332 0x5e420e82c3118a 0x3aa019c0db0356)) (q (w 0x78406e40c78956 0x37601186ec81b3 0x12dc15b80c709c9 0x91c0628042818f) (w 0x2c07d4043830a 0x3ea005c0150022 0x6aa008c05300b6 0x3ea00ac1cb03a2))) (q (q (w 0x260098009001e 0x4f403286770129 0x4e04f813e801f 0x18c009810701b5) (w 0x18c0d54053813e 0x25c4cf405b813e 0x188a04ac141052a 0x93400940c581ba)) (q (w 0x11c05a816e81b7 0x1b440108618816b 0x37e12884e08043 0x862069c0d30355) (w 0x2112075c217035e 0xfe403540f589a2 0x257436d406b8016 0x38434380fa81ef)))))) (q (q (q (q (q (w 0x1aa070c0650cee 0x2f4194894b0562 0xaa448784b704b6 0x1324003835d0326) (w 0x2f644189aa80d7 0x3ea083c42f051d 0x12dc03586c501ce 0x1ae1ae83a1121e)) (q (w 0x186c368815d0cb1 0x139a073c6ed0df2 0x26a403580e70a26 0x1be2035c28708e6) (w 0x134073c6ed0756 0x1ae239828700d6 0xe2088c0e70dd1 0xeac3914039885e))) (q (q (w 0xeac38e41158eb2 0x1fac30f411b8e9e 0x9dc29880ea823f 0x8041f685030b7e) (w 0x6ac028815a81d7 0x9340ac801301ae 0x14604f87670f92 0x27c02885c50065)) (q (w 0x220c40e403380c6 0x2f2091c0070236 0x46c08a81230756 0x225205ec4c9000e) (w 0x1cdc39e81158d1e 0x1ac49988a7017a 0x20418e406b800e 0x1aa040c009052e)))) (q (q (q (w 0x1a3c07440bd925a 0x46e37b80070de2 0x46a091c88301d1 0x6c436a40bd817a) (w 0x2f208dc28f0e46 0x1e72035c06b101e 0x8c37684c9075a 0x211408840bd80d6)) (q (w 0xe8405e863b105a 0x2f603580230992 0x1bc407868f039d 0x1ac05e802301da) (w 0xc1aa852c80d7 0x22c098806d0032 0x168429289168007 0xf54065818f0a62))) (q (q (w 0xe4c2df85b70122 0x6604983ef01d6 0x1b61e283bd0015 0x812048c0090375) (w 0x2418e40bd8012 0x10600480408197 0x252075c0090fa9 0x2402940958012)) (q (w 0x236004808c80a7 0x10a061c0090185 0x1f643f940098012 0x274008404383fe) (w 0x1d2008c10101fa 0x1d14096845f07ae 0x1c1c31287410cca 0xf5c096807481fb))))) (q (q (q (q (w 0x504040809480eb 0x4d419d80188103 0x196200cc229053e 0x1bb404ac45f00c2) (w 0x1c478861b0de2 0x22b430341018992 0x179429885bb00a2 0x1d0438e87610bce)) (q (w 0x2004323868f100e 0x1c03786f10e9e 0x14610082290992 0x6432780330c19) (w 0x1d1c39283f50006 0x1d5422f868f100e 0x1c1c0862f0df2 0x144114829f0992))) (q (q (w 0x18940ae86648007 0xc028868f0856 0x45439b40038202 0xe00380030033) (w 0x132447880f50da1 0x199c10685e48067 0x1bc3a787410ec2 0x10ac07e4051800e)) (q (w 0x1a3c02889ab000e 0x640018033114e 0x48c3784003800e 0x13240038003125a) (w 0xe2001c27f00d6 0x1c3478967000e 0x1c4b940038006 0x9fc074806e8033)))) (q (q (q (w 0xce347802301da 0xa028c42f04fd 0x9d403b40038066 0x234423184650896) (w 0x1d44af84490af2 0x24c32c83d7025a 0x1a3c37788a70dd2 0x137c372801f00d6)) (q (w 0xd402680070de2 0xce1c0800308e6 0xcc03bc80f0dd9 0xce0018473009a) (w 0x11cc07ac04d0c35 0xce001803301fb 0x5fc40c82870df1 0x40600386f10402))) (q (q (w 0x17743c287730cb1 0x9ba08ac63b100a 0x25ac1aa85270606 0x24bc2e182c301be) (w 0x17b42f780790eea 0x17fc19883350672 0x1c8409c84b10ee6 0x77408a80e1024a)) (q (w 0x1bc426f86f301da 0x27405480ea80f3 0x9c41e587890c76 0x12b4428839f01fe) (w 0xfd403c86d101c6 0xd437886e90dde 0x8c23980070702 0x1274403868f00ca))))))) (q (q (q (q (q (q (w 0x196201ac4c909b2 0x1e601180350202 0x127c42880d90475 0x1c07187cd0fbe) (w 0x1e4368409d8992 0xd601a809d0046 0xcc01a802300ed 0xe52001c06b0006)) (q (w 0x14ca019c2c507b6 0xd4c1ee85f7104e 0x10640b28182806b 0x8c421b804b023a) (w 0x1eb43ba84df0402 0x9541fe852680d7 0x3407889070892 0x9dc1e884df019e))) (q (q (w 0x332006c2ff04e6 0x60c2718581107a 0x17742b8804b09f2 0x8040478087004e) (w 0x9cc13b83d109be 0x70c051402785fe 0x19c0df821a80f3 0x14ec08580010406)) (q (w 0x4cc1d883330aa2 0xecc12b81310416 0x1a2c120839907ae 0x16ec32e81130a66) (w 0x179429885590f0a 0x1cc440285e70bba 0x1c395872d0dfe 0x95c02286210262)))) (q (q (q (w 0xc15d87330766 0x600180450cea 0x1e142df8435014d 0x1dbc2a1854b03aa) (w 0x15fc1278253065e 0x19e0458563019e 0x652043c7d70da1 0x12cc3d084a1094a)) (q (w 0x19c04386e2811f 0x10ac07c4067853e 0x28c26e850b0c36 0x8c379408780de) (w 0x8c072409d8c52 0xf4403380870c5e 0x1dfa033c27f0002 0x8c37c40878a16))) (q (q (w 0x21c26e40a78c5e 0x19e0338131014e 0x21e31280230ddd 0x257437488f10e49) (w 0x19c05180a98996 0xf440a940678002 0x187c01186e8819b 0x401d806681b3)) (q (w 0x1bc066827e8077 0x19c000803b0262 0x1c21786468003 0x193c01381048077) (w 0x33c01d84dd0a16 0x192431e80070c8e 0x19e3e8864e8077 0x191c4ae821d0149))))) (q (q (q (q (w 0xec31c8067000e 0x18ea01dc64d0c76 0x190401d860f0046 0x18c201dc0010006) (w 0x1dfc011860f025a 0x219a000c0010076 0x8042a287e50d86 0xec09386628077)) (q (w 0x19e3e881f48077 0x95c4ae802d0e31 0x1bb401d86d900ce 0x406287270c86) (w 0xf6c34a40018006 0x14cc0ce831709da 0x15c429887850bce 0x117c100810f042e))) (q (q (w 0x8c316403b89be 0x21bc00040678dee 0x95c045803a814b 0xc407c408b853e) (w 0x1bc41b3808b0c36 0x1ba2045c6d1000e 0x1b44100808b05b2 0x9fc001892d0dd6)) (q (w 0x1ba401680308117 0x255c49686eb0dde 0xc612b800312ba 0x1c066c92d0de1) (w 0x386215808681bf 0x413f80310115 0x6c3234031814a 0x1934000863b000e)))) (q (q (q (w 0xaec39940018062 0xf1c285808e8037 0xc6003874f0de2 0x1b8c22f80610cd5) (w 0x13743c9850b014e 0x18601880a30152 0x186c40384a5112d 0x1bb437c86d1012a)) (q (w 0x4054803100c2 0xc6001801b0146 0xc432f80a90429 0x9fc001801b0146) (w 0x2e1a1800a8063 0xbac27284ab0299 0x31a030c4b7056e 0x21bc018408b9236))) (q (q (w 0x10ac2d687288063 0x12942748375078a 0xc39588070526 0x12dc0188001000e) (w 0x4740c6809a811f 0xd6c10080cf0876 0x574333409587a2 0x257400387370dba)) (q (w 0x182406d87148137 0xdfc04a82710de6 0x261a04ac4e9019e 0x18c27483a100c2) (w 0x16ec429895d0bfa 0xf4422f89850be2 0x2941c88656814b 0x16ec1568853012a)))))) (q (q (q (q (q (w 0x152c2988775104a 0x17b42f785f10b06 0x137c1e889850be6 0x225204ac45f12ba) (w 0x6dc39a40a5856e 0x29427283c50856 0x136425184a509d2 0x404d8095096e)) (q (w 0x1ca047c08f0062 0x1841738829059e 0x1c15b805500be 0x17e047827e80ab) (w 0xadc04583c50241 0x13a400384310e82 0x17c0188001085e 0x384037405f84fe))) (q (q (w 0x13a402a805f00c3 0x1ce00180010062 0x17c039842f00dd 0x184202fc05f00ce) (w 0x4da033c6590046 0x13a402a892d000e 0xc4000805f0006 0x154045803880ab)) (q (w 0x402f83c1000e 0x16438e403984fe 0x117c03a866080ab 0x1c39580310756) (w 0xc01c87170126 0x15202fc0030e4e 0x4c3004055800e 0x4141268271026a)))) (q (q (q (w 0x33c37d803b05fe 0x15401386e900aa 0x1c6a009c6fb0e3e 0x14c21580cb01a6) (w 0x214c300809f00c6 0xf442d485f10b76 0x4c36a805389be 0x402c80550dd2)) (q (w 0x4e02f80310072 0xe40098059020d 0xb141ca401380be 0xd4c1da83a90342) (w 0x11140d0405589be 0x95402a85cd10c2 0x137c01d810f04a2 0x198a01dc0cf06a6))) (q (q (w 0x1c640038737006a 0xe4018805f0026 0x1dd43b0867e8027 0x17b419b82c70b42) (w 0x22404c8117072a 0x21cc1e88033130a 0xeac1a984df08be 0xe406c809d00de)) (q (w 0xc40ee800303ce 0x4e13f8013018a 0x4040811b0cbd 0x4c28a80390062) (w 0x1c7406c86e9085e 0x1b42019c039000e 0x1bcc37280310076 0x1bac04980070de2))))) (q (q (q (q (w 0xcc0018013125a 0x1c0af86f0806b 0xd60098035125a 0x209411a84150715) (w 0x9e42f985ef0b06 0x30410083dd0ec6 0x1cbc00780110da2 0xd4c01a861b00ce)) (q (w 0xc49686eb0de2 0xc4000810d000e 0x37a000c0330026 0x4c000800f885e) (w 0xc0e4400184fe 0x141c44940138002 0x3441b686128063 0x1372019c3d10ed6))) (q (q (w 0x1aa01ac0010062 0x150c2b885830be2 0xcc2d885ab107a 0xf4408780cf0876) (w 0x584027403989be 0x15c409a804b01e6 0x3416385dd0a86 0xe4087803304e6)) (q (w 0x80406782ff004e 0x144ae86ef0da2 0x1ba437886f309be 0x137428986ed0dca) (w 0xd40098001000e 0x2006c001101e 0x3bc376402791ca 0x9c00980a30002)))) (q (q (q (w 0x9e000880f001a 0x1e142e784cb0085 0x167c06086d1082e 0x15ec03c83d1047e) (w 0x1bc426f836b1162 0x144428980e70dda 0x28c1a98093004e 0x1c001800d0f22)) (q (w 0x1bba006c0130002 0x1e421686e9000a 0x1c02686f10da2 0x34009800108e6) (w 0x9c0268076804f 0x1bc2013c00108e6 0x42398007009a 0x1bbc216800c806b))) (q (q (w 0x11cc0268035000a 0x147c2cd40358002 0xc1419e825104aa 0x4d423284630372) (w 0x8fc26f88610f4e 0xd4c049807d0756 0x1bc437286e90146 0xd40038003003e)) (q (w 0x11cc026801307a2 0x20ac1c440138002 0x13437886ed0a22 0x340008473000e) (w 0x3600980270996 0x2b40a389350521 0x4642f8863b0b76 0x129426f80670ee6))))))))) (q (q (q (q (q (q (w 0x201c1e880310da2 0x186c26e806512ba 0x134001800d03ce 0x1892009c00108e6) (w 0x4c374401f800a 0x4e0008473009a 0x9e037842d01f1 0x9a018c00d0c35)) (q (w 0x11cc0268031001a 0x312009c0130002 0x9e000800d101e 0x9a018c80f0001) (w 0x3f400040138026 0x5f40334027801a 0x13404389570da2 0x340f3800108e6))) (q (q (w 0x173201ac0130006 0x4408180c1010a 0x1fc03e863b024a 0x1340ee806507a2) (w 0x28c1d5800108e6 0x274009800303ce 0xd2000c027001a 0x374000806f085a)) (q (w 0x6018800d004e 0x3ea001c3490015 0x6ac01f8281029e 0x67c05580bb01ae) (w 0x242005c00102d6 0xf4173400d812e 0x132415b807b05a6 0x2c06140118002)))) (q (q (q (w 0x1a42005c0010df2 0x1be4472800b000e 0x5ac49d88828017 0xfec00f40138002) (w 0x7c00c862c803f 0x181a00cc0490026 0x1b7400180cf0142 0xadc0208177097a)) (q (w 0x1c1e880510e9a 0x1e5c00389610002 0x6c00c8013000a 0xa32001c00b0022) (w 0x2e0008269043e 0x30a008c1df080d 0x14000800309d2 0x71c00a80108007))) (q (q (w 0x40b581ab033e 0x15c0e081ab001a 0x67c02380b502aa 0x2172002c00102d6) (w 0x40cf818903be 0x4601587e0801b 0x19a009c00301b1 0x1140108015836a)) (q (w 0x6607a8001025e 0x13400fc0030dd1 0x28c347801a804f 0x1c43d74027804e) (w 0x33c00685cd049a 0x1a3c37584df07a2 0x437983ab02d6 0x5fc11986588057))))) (q (q (q (q (w 0x1c378801f0056 0x714248401f809a 0xcc41f82770bba 0x33c26f83d105fe) (w 0x7c368402b8002 0x6600c804d004e 0x36000816b0019 0xaba00fc001025d)) (q (w 0x2094163820f06b2 0x17bc1ca85a10d06 0x25fc1e888730bda 0x79c051835309be) (w 0x4c03783fb0d1e 0x4e00080210032 0x2da00dc0a30035 0x1438b863f0366))) (q (q (w 0x205c0b5800b0d1e 0x400384730006 0xc14786e9085e 0x180c19d80248017) (w 0x1402d824d0c82 0x42426f86eb001a 0x6c1d5816b08e6 0x191a010c0010d1e)) (q (w 0x20e412680470b96 0x137c010800d0de2 0xc347801b0756 0x4c00c800b000e) (w 0x23406a40258002 0x1c3430380850b02 0xdc008887300e2 0x6c39583ab019e)))) (q (q (q (w 0x7437880470d1e 0x40058007085e 0x264c014872a8023 0x44347842f1312) (w 0x9400580ed000e 0x62005c0130032 0x1b5400386dd0042 0x10bc00580130006)) (q (w 0x1c00586dd0032 0x46000816c8017 0x62a009c0010171 0x40cc40198002) (w 0x86000819e803b 0x76a012c00104d1 0x40f240278002 0xc600081fa8053))) (q (q (w 0x352019c0010179 0x410f40358002 0xe60008224806f 0x5a01dc00100d1) (w 0x405940178002 0xfe0008046807b 0x22020c00102d5 0x13437640018002)) (q (w 0xd2004c80f0016 0x2413f4035810a 0x4601f80108013 0x10e004847301c9) (w 0xedc016824d0019 0x1c6402180050c86 0x2423980c50e4e 0x2c142814509be)))))) (q (q (q (q (q (w 0x2c09480030d1e 0x14243de40038012 0x1374251886d006e 0x11cc02080211106) (w 0xc00780030012 0x42001c9570012 0x1bba002c01d0026 0x7c05f40098006)) (q (w 0x1af437b400b8006 0xd04017400d8df2 0x9c057806d0346 0xc0098033002e) (w 0x3c3bf88b6801f 0x1294253824d0076 0x186c01e88070072 0x39427480190016))) (q (q (w 0x1592008c00d09d2 0x2dc11e825908c6 0x241c22483b3116e 0x137c1e8886b0c76) (w 0x1bcc0678229053e 0x3a00bc0030dde 0x6440384a5094e 0x4437b86f1002e)) (q (w 0x3427480070016 0x4600a800a801f 0x15ac171822b0055 0xd4c3af810d0b56) (w 0x1ba408883f5002e 0xf4406780090de2 0x4426f84e90016 0x260068007001e)))) (q (q (q (w 0x2400c87cd0da1 0x3601c88068013 0xc00388cd0011 0x1c09b8009809a) (w 0xc07b400f8006 0xe0400d80b08023 0x207200ac0090016 0xa440340178006)) (q (w 0x11cc00b80250a16 0xa447840178006 0x5c3a780250a16 0x24001800708e6) (w 0xc0304017801e 0x129c00286448037 0x3242da88070a6a 0x6c00383d10e82))) (q (q (w 0x10ac32340058006 0xfc009800c803b 0x110c471801d001b 0x1c26f83d1000a) (w 0x18e2002c01b019e 0x110c471800d12ba 0x6c26f83d10022 0x240058017000a)) (q (w 0xc00a8005801e 0x1e144bf806e801b 0x21c08f87610bba 0x4600184e90046) (w 0xc38d81090e81 0x4c02e89ac8027 0x1b54029863e802b 0x4c22188e30212))))) (q (q (q (w 0x1c00a83d109be 0x3c002800d0022 0xc200bc00b0012 0x1b744398001010a) (w 0x6400b828f0ad2 0x340088007002a 0x2c004800f000a 0x269401f80348003)) (q (w 0xa3c36e864710e6 0x238c00a8001085a 0x4400380130886 0x3c002800d09be) (w 0x600583d10012 0x20a002c04d0dda 0x600180050002 0xc074827f101e))) (w 0x1c0668001125a 0x2 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h32 h44 h52 h58 h59 h60 h63 h64 h79 h92 h100 h108 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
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
  have good : Claims4 f s2692885 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z1239 57),(R u52 Z2553 52),Z3907⟩,⟨(R u65 Z446 65),(R (R Z1603 u79 79) u127 127),Z2900,Z3996⟩,⟨(R (R Z616 u92 92) u108 108),(R u101 (R Z1904 u69 69) 101),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4084⟩,⟨Z954,Z2170,Z3578,Z954⟩⟩,⟨⟨(R u1 Z44 1),(R Z1336 u92 92),(R Z2641 u116 116),Z3930⟩,⟨Z489,(R u101 (R u65 Z1692 65) 101),(R u121 Z2935 121),(R Z4019 u32 32)⟩,⟨Z747,(R u37 Z1970 37),Z3322,Z4119⟩,⟨Z1027,Z2329,Z3708,Z1027⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1461 21),Z2753,Z3951⟩,⟨Z512,Z1763,(R u121 Z2980 121),Z4039⟩,⟨Z819,(R u100 Z2043 100),Z3427,Z4141⟩,⟨(R u21 Z1083 21),Z2368,Z3778,(R u21 Z1083 21)⟩⟩,⟨⟨(R u100 Z185 100),Z1529,(R u63 Z2814 63),(R Z3971 u79 79)⟩,⟨Z547,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u57 Z3112 57),Z4061⟩,⟨Z903,(R u121 Z2100 121),Z3500,Z903⟩,⟨(R u85 Z1166 85),Z2435,Z3875,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u121 Z1271 121),(R Z2590 u116 116),Z3912⟩,⟨Z469,Z1647,(R Z2908 u116 116),Z4000⟩,⟨Z622,(R u37 Z1910 37),(R u124 Z3302 124),Z4088⟩,⟨Z968,(R (R Z2195 u44 44) u59 59),Z3613,Z968⟩⟩,⟨⟨(R u65 Z64 65),Z1341,(R Z2645 u116 116),Z3934⟩,⟨Z496,Z1712,(R u121 Z2941 121),Z4024⟩,⟨Z779,(R u101 Z1995 101),Z3328,Z4125⟩,⟨(R (R Z1040 u92 92) u116 116),Z2335,Z3716,(R (R Z1040 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1488 85),Z2770,Z3955⟩,⟨Z519,(R Z1788 u36 36),(R u124 (R u121 Z3028 121) 124),Z4043⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z2050 100),Z3437,Z4148⟩,⟨(R u85 Z1105 85),Z2379,Z3823,(R u85 Z1105 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1539,Z2829,(R Z3977 u79 79)⟩,⟨(R Z559 u79 79),(R (R (R u100 Z1869 100) u108 108) u116 116),Z3158,(R Z4068 u32 32)⟩,⟨Z923,(R (R Z2138 u44 44) u58 58),Z3521,Z923⟩,⟨Z1213,(R (R Z2458 u44 44) u64 64),Z3880,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1294,(R u52 Z2598 52),(R Z3919 u79 79)⟩,⟨Z474,(R Z1654 u92 92),(R u57 Z2925 57),Z4004⟩,⟨Z693,(R u101 Z1933 101),(R u124 Z3307 124),Z4096⟩,⟨Z980,(R Z2218 u108 108),Z3651,Z980⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1365 u28 28) u59 59),(R u52 Z2660 52),(R Z3940 u79 79)⟩,⟨Z500,(R u100 Z1749 100),(R u121 Z2945 121),Z4028⟩,⟨Z790,Z2011,Z3339,Z4129⟩,⟨(R u85 Z1060 85),Z2344,Z3724,(R u85 Z1060 85)⟩⟩,⟨⟨Z173,Z1507,Z2791,(R Z3962 u79 79)⟩,⟨Z528,(R u100 Z1799 100),(R u121 Z3041 121),(R Z4050 u32 32)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2064,Z3449,Z4154⟩,⟨(R u85 Z1109 85),(R u63 Z2388 63),Z3835,(R u85 Z1109 85)⟩⟩,⟨⟨Z400,Z1553,(R Z2858 u127 127),Z3983⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 (R Z1888 u5 5) 37),(R Z3183 u58 58),(R Z4072 u32 32)⟩,⟨Z930,(R (R Z2143 u44 44) u58 58),Z3563,Z930⟩,⟨Z1219,Z2469,Z3885,Z1219⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1312 u28 28) u58 58),Z2607,Z3924⟩,⟨Z479,(R u37 (R u1 Z1666 1) 37),(R u121 Z2930 121),Z4013⟩,⟨Z723,(R u101 Z1939 101),Z3317,Z4115⟩,⟨Z988,(R u37 Z2291 37),Z3670,Z988⟩⟩,⟨⟨(R u1 Z103 1),(R Z1390 u92 92),(R u101 (R u85 Z2736 85) 101),Z3945⟩,⟨Z504,(R u100 Z1753 100),(R u124 (R u121 Z2976 121) 124),Z4034⟩,⟨Z814,Z2026,Z3375,Z4135⟩,⟨(R u85 Z1066 85),Z2356,Z3760,(R u85 Z1066 85)⟩⟩,⟨⟨Z178,Z1520,Z2803,(R (R Z3966 u32 32) u79 79)⟩,⟨Z538,Z1811,(R u124 (R (R (R Z3102 u92 92) u108 108) u116 116) 124),Z4056⟩,⟨Z883,(R u57 Z2076 57),Z3458,Z4163⟩,⟨(R u21 Z1144 21),(R u63 Z2394 63),Z3866,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z417 1),(R u63 Z1572 63),(R u52 Z2865 52),(R Z3987 u32 32)⟩,⟨Z592,(R u101 Z1894 101),Z3206,(R Z4077 u32 32)⟩,⟨Z936,(R Z2166 u108 108),Z3570,Z936⟩,⟨Z1226,Z2537,Z3900,Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1245 57),(R Z2566 u58 58),Z3908⟩,⟨Z455,Z1641,Z2905,Z3997⟩,⟨(R (R Z617 u92 92) u108 108),(R u37 Z1907 37),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4085⟩,⟨Z956,(R (R Z2191 u44 44) u59 59),Z3579,Z956⟩⟩,⟨⟨(R u1 Z45 1),(R Z1337 u92 92),(R Z2642 u116 116),Z3931⟩,⟨Z491,(R u101 (R u65 Z1698 65) 101),(R u121 Z2936 121),Z4020⟩,⟨Z749,(R u101 Z1985 101),Z3323,Z4120⟩,⟨(R Z1036 u92 92),Z2330,Z3710,(R Z1036 u92 92)⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1467 21),Z2764,Z3952⟩,⟨Z515,Z1765,(R u121 Z2981 121),Z4040⟩,⟨Z820,(R u100 Z2044 100),Z3432,Z4143⟩,⟨(R u21 Z1085 21),Z2372,Z3787,(R u21 Z1085 21)⟩⟩,⟨⟨(R u100 Z186 100),Z1532,(R u63 Z2823 63),(R Z3972 u79 79)⟩,⟨Z548,(R (R u100 Z1866 100) u108 108),(R u63 (R u57 Z3117 57) 63),Z4063⟩,⟨Z906,(R u121 Z2102 121),Z3505,Z906⟩,⟨(R u85 Z1167 85),Z2444,Z3876,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1274 121),(R Z2591 u116 116),Z3914⟩,⟨Z471,Z1648,(R Z2910 u116 116),Z4001⟩,⟨(R Z644 u5 5),(R u37 Z1911 37),(R u124 Z3303 124),Z4089⟩,⟨Z969,(R Z2196 u59 59),Z3620,Z969⟩⟩,⟨⟨(R u65 Z65 65),Z1352,(R u52 Z2648 52),Z3935⟩,⟨Z497,Z1729,(R u121 Z2942 121),Z4025⟩,⟨Z781,(R u101 Z1996 101),Z3331,Z4126⟩,⟨(R (R Z1041 u92 92) u116 116),Z2341,Z3718,(R (R Z1041 u92 92) u116 116)⟩⟩,⟨⟨Z141,Z1496,Z2771,Z3956⟩,⟨Z520,(R u100 Z1796 100),(R u124 (R u121 Z3029 121) 124),Z4045⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z2054 100),Z3439,Z4149⟩,⟨(R u85 Z1106 85),Z2382,Z3824,(R u85 Z1106 85)⟩⟩,⟨⟨Z308,Z1540,Z2838,(R Z3979 u79 79)⟩,⟨(R Z564 u79 79),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R Z3179 u58 58) u64 64),(R Z4069 u32 32)⟩,⟨Z924,(R (R Z2140 u44 44) u58 58),Z3522,Z924⟩,⟨Z1215,(R Z2459 u64 64),Z3881,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1309 u28 28),(R u52 Z2600 52),Z3920⟩,⟨Z475,(R Z1655 u92 92),(R u57 Z2926 57),Z4008⟩,⟨Z694,(R u101 Z1934 101),(R u124 Z3308 124),Z4099⟩,⟨Z982,(R Z2219 u108 108),Z3661,Z982⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1366 u28 28) u59 59),(R u37 (R u21 Z2710 21) 37),Z3941⟩,⟨Z501,(R u100 Z1750 100),(R u124 (R u121 Z2973 121) 124),Z4029⟩,⟨Z792,Z2019,Z3341,Z4131⟩,⟨(R u85 Z1061 85),Z2345,Z3756,(R u85 Z1061 85)⟩⟩,⟨⟨Z175,Z1517,Z2792,(R Z3963 u79 79)⟩,⟨Z531,(R u100 Z1800 100),(R u124 (R (R Z3099 u108 108) u116 116) 124),Z4051⟩,⟨(R u85 (R u65 Z868 65) 85),(R u57 Z2067 57),Z3451,Z4155⟩,⟨(R u85 Z1111 85),Z2389,Z3840,(R u85 Z1111 85)⟩⟩,⟨⟨Z401,(R u63 Z1566 63),Z2859,Z3984⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1889 101),Z3198,(R Z4073 u32 32)⟩,⟨Z932,Z2148,Z3564,Z932⟩,⟨Z1222,Z2477,Z3886,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1313 u58 58),Z2613,(R Z3925 u32 32)⟩,⟨Z480,(R u37 (R u1 Z1672 1) 37),(R u121 Z2932 121),Z4014⟩,⟨Z730,Z1958,Z3318,Z4116⟩,⟨Z989,(R u37 Z2296 37),Z3689,Z989⟩⟩,⟨⟨(R u1 Z104 1),(R Z1391 u92 92),(R u101 (R u85 Z2742 85) 101),(R Z3946 u32 32)⟩,⟨Z505,(R u100 Z1754 100),(R u121 Z2977 121),(R Z4035 u32 32)⟩,⟨Z815,Z2031,Z3380,Z4136⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2361,Z3762,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z181,(R Z1521 u32 32),Z2804,(R Z3967 u79 79)⟩,⟨Z541,Z1817,(R u124 (R (R (R Z3103 u92 92) u108 108) u116 116) 124),Z4057⟩,⟨Z894,(R u57 Z2080 57),Z3467,Z894⟩,⟨(R u85 Z1156 85),(R u63 Z2399 63),Z3868,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z434 65),(R u63 Z1573 63),(R u52 Z2871 52),(R Z3988 u32 32)⟩,⟨Z596,(R u101 Z1895 101),Z3207,Z4081⟩,⟨Z941,(R Z2167 u108 108),Z3572,Z941⟩,⟨Z1227,Z2541,Z3901,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1265 121),(R Z2588 u116 116),Z3909⟩,⟨Z459,Z1642,(R Z2906 u116 116),Z3998⟩,⟨Z618,(R u37 Z1908 37),(R u63 (R Z3237 u59 59) 63),Z4086⟩,⟨Z959,(R (R Z2193 u44 44) u59 59),Z3598,Z959⟩⟩,⟨⟨(R u65 Z62 65),(R Z1338 u92 92),(R Z2643 u116 116),Z3932⟩,⟨Z492,(R u101 (R u65 Z1703 65) 101),(R u121 Z2937 121),Z4021⟩,⟨Z777,(R u101 Z1986 101),Z3325,Z4122⟩,⟨(R (R Z1037 u92 92) u116 116),Z2332,Z3713,(R (R Z1037 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1475 85),Z2767,Z3953⟩,⟨Z516,Z1782,(R u121 Z2982 121),Z4041⟩,⟨Z822,(R u100 Z2048 100),Z3433,Z4144⟩,⟨(R u85 Z1103 85),Z2373,Z3792,(R u85 Z1103 85)⟩⟩,⟨⟨(R u100 Z187 100),Z1537,(R u63 Z2824 63),(R Z3973 u79 79)⟩,⟨Z554,(R (R u100 Z1867 100) u116 116),(R u63 (R u57 Z3118 57) 63),(R Z4065 u32 32)⟩,⟨Z920,(R u121 Z2106 121),Z3517,Z920⟩,⟨(R u85 Z1168 85),(R (R Z2456 u44 44) u64 64),Z3878,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1277 121),(R Z2593 u116 116),Z3916⟩,⟨Z472,Z1652,(R u57 Z2923 57),Z4002⟩,⟨Z671,(R u37 Z1912 37),Z3305,Z4090⟩,⟨Z971,Z2213,Z3632,Z971⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1363 u28 28) u59 59),(R u52 Z2651 52),Z3936⟩,⟨Z498,Z1732,(R u121 Z2943 121),Z4026⟩,⟨Z784,(R u101 Z1997 101),Z3333,Z4127⟩,⟨(R u21 Z1046 21),Z2342,Z3719,(R u21 Z1046 21)⟩⟩,⟨⟨Z158,Z1500,Z2776,Z3957⟩,⟨Z521,(R u100 Z1797 100),(R u121 Z3039 121),Z4046⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z2056 100),Z3445,Z4150⟩,⟨(R u85 Z1107 85),Z2383,Z3825,(R u85 Z1107 85)⟩⟩,⟨⟨Z309,Z1543,Z2842,Z3981⟩,⟨Z565,(R u37 Z1875 37),(R (R Z3180 u58 58) u64 64),(R Z4070 u32 32)⟩,⟨Z925,(R (R Z2141 u44 44) u58 58),Z3524,Z925⟩,⟨Z1216,(R (R Z2460 u44 44) u64 64),Z3882,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1310 u28 28) u58 58),(R u52 Z2604 52),Z3922⟩,⟨Z476,(R Z1657 u92 92),(R u57 Z2928 57),Z4009⟩,⟨Z697,(R u101 Z1936 101),(R u124 Z3309 124),Z4100⟩,⟨Z983,(R Z2220 u108 108),Z3665,Z983⟩⟩,⟨⟨(R u1 Z90 1),(R Z1367 u59 59),(R u37 (R u21 Z2716 21) 37),Z3943⟩,⟨Z502,(R u100 Z1751 100),(R u124 (R u121 Z2974 121) 124),Z4030⟩,⟨Z795,Z2020,Z3353,Z4133⟩,⟨(R u85 Z1064 85),Z2346,Z3758,(R u85 Z1064 85)⟩⟩,⟨⟨(R u100 Z176 100),Z1518,Z2797,(R Z3964 u79 79)⟩,⟨Z532,(R u100 Z1801 100),(R u124 (R (R Z3100 u92 92) u116 116) 124),Z4054⟩,⟨(R u85 (R u65 Z873 65) 85),(R u57 Z2070 57),Z3454,Z4158⟩,⟨(R u21 Z1140 21),(R u63 Z2390 63),Z3854,(R u21 Z1140 21)⟩⟩,⟨⟨Z404,(R u63 Z1569 63),(R u52 Z2860 52),Z3985⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1890 101),Z3199,(R Z4074 u32 32)⟩,⟨Z933,(R Z2164 u108 108),Z3566,Z933⟩,⟨Z1223,(R u57 Z2490 57),Z3896,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1314 u28 28) u58 58),(R Z2620 u59 59),Z3926⟩,⟨Z486,(R u37 (R u1 Z1677 1) 37),(R u121 Z2933 121),Z4017⟩,⟨Z736,(R u37 Z1959 37),Z3319,Z4117⟩,⟨Z1016,(R u101 Z2310 101),Z3694,Z1016⟩⟩,⟨⟨(R u65 Z116 65),Z1447,(R u101 (R u85 Z2745 85) 101),Z3947⟩,⟨Z506,Z1755,(R u121 Z2978 121),Z4036⟩,⟨Z816,(R Z2034 u36 36),Z3412,Z4137⟩,⟨(R u21 Z1081 21),Z2362,Z3763,(R u21 Z1081 21)⟩⟩,⟨⟨(R u100 Z182 100),(R Z1524 u32 32),Z2806,(R Z3968 u79 79)⟩,⟨Z542,(R u100 Z1848 100),(R u124 (R (R (R Z3104 u92 92) u108 108) u116 116) 124),Z4058⟩,⟨Z897,(R u121 Z2093 121),Z3471,Z897⟩,⟨(R u85 Z1157 85),(R u63 Z2401 63),Z3873,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z440 65),Z1580,Z2893,Z3992⟩,⟨(R (R Z614 u92 92) u108 108),(R u101 Z1898 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4082⟩,⟨Z944,Z2168,Z3574,Z944⟩,⟨Z1232,Z2547,Z3902,Z1232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1268 121),(R Z2589 u116 116),Z3911⟩,⟨Z462,Z1646,(R Z2907 u116 116),Z3999⟩,⟨Z621,(R u37 Z1909 37),(R u124 Z3301 124),Z4087⟩,⟨Z967,(R (R Z2194 u44 44) u59 59),Z3602,Z967⟩⟩,⟨⟨(R u65 Z63 65),(R Z1340 u92 92),(R Z2644 u116 116),Z3933⟩,⟨Z495,(R u101 (R u65 Z1704 65) 101),(R u121 Z2938 121),Z4023⟩,⟨Z778,(R u101 Z1987 101),Z3327,Z4124⟩,⟨(R (R Z1039 u92 92) u116 116),Z2333,Z3715,(R (R Z1039 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1487 85),Z2768,Z3954⟩,⟨Z518,Z1785,(R u124 (R u121 Z3027 121) 124),Z4042⟩,⟨(R Z827 u79 79),(R u100 Z2049 100),Z3434,Z4146⟩,⟨(R u85 Z1104 85),Z2374,Z3813,(R u85 Z1104 85)⟩⟩,⟨⟨(R Z270 u5 5),Z1538,(R u63 Z2826 63),(R Z3974 u79 79)⟩,⟨Z558,(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z3155 u127 127),(R Z4066 u32 32)⟩,⟨Z922,Z2117,Z3519,Z922⟩,⟨(R u85 Z1170 85),(R Z2457 u44 44),Z3879,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1288,Z2594,Z3918⟩,⟨Z473,(R Z1653 u92 92),(R u57 Z2924 57),Z4003⟩,⟨Z683,(R u101 Z1932 101),Z3306,Z4095⟩,⟨Z972,(R Z2217 u108 108),Z3641,Z972⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1364 u28 28) u59 59),(R u52 Z2654 52),Z3938⟩,⟨Z499,(R Z1735 u36 36),(R u121 Z2944 121),Z4027⟩,⟨Z786,(R u101 Z1998 101),Z3337,Z4128⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2343,Z3722,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R Z164 u36 36),Z1506,Z2790,Z3959⟩,⟨Z522,(R u100 Z1798 100),(R u121 Z3040 121),Z4048⟩,⟨(R u21 (R u1 Z849 1) 21),Z2061,Z3446,Z4152⟩,⟨(R u85 Z1108 85),(R u63 Z2385 63),Z3833,(R u85 Z1108 85)⟩⟩,⟨⟨Z366,Z1550,(R Z2856 u127 127),Z3982⟩,⟨Z566,(R u37 Z1879 37),(R (R Z3181 u58 58) u64 64),(R Z4071 u32 32)⟩,⟨Z929,(R Z2142 u58 58),Z3525,Z929⟩,⟨Z1217,(R (R Z2461 u44 44) u64 64),Z3883,Z1217⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1311 u28 28) u58 58),Z2606,Z3923⟩,⟨Z478,(R Z1658 u92 92),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4010⟩,⟨Z722,(R u101 Z1937 101),(R Z3314 u127 127),Z4114⟩,⟨Z985,(R Z2221 u108 108),Z3668,Z985⟩⟩,⟨⟨(R u1 Z91 1),(R Z1389 u92 92),(R u37 (R u21 Z2720 21) 37),Z3944⟩,⟨Z503,(R u100 Z1752 100),(R u124 (R u121 Z2975 121) 124),Z4032⟩,⟨(R Z798 u32 32),Z2025,Z3372,Z4134⟩,⟨(R u85 Z1065 85),Z2348,Z3759,(R u85 Z1065 85)⟩⟩,⟨⟨(R u100 Z177 100),Z1519,Z2802,(R Z3965 u79 79)⟩,⟨Z533,Z1808,(R u124 (R (R Z3101 u92 92) u108 108) 124),Z4055⟩,⟨(R u85 (R u65 Z875 65) 85),(R u57 Z2074 57),Z3456,Z4159⟩,⟨(R u21 Z1142 21),(R u63 Z2392 63),Z3861,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z408 1),(R u63 Z1571 63),Z2862,Z3986⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1891 101),Z3205,(R Z4075 u32 32)⟩,⟨Z934,(R Z2165 u108 108),Z3569,Z934⟩,⟨Z1225,(R u121 Z2516 121),(R Z3897 u79 79),Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1335 u92 92),Z2639,Z3929⟩,⟨Z488,(R u37 (R u1 Z1678 1) 37),(R u121 Z2934 121),Z4018⟩,⟨Z740,(R u37 Z1961 37),Z3321,Z4118⟩,⟨Z1018,(R u101 Z2316 101),Z3707,Z1018⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1449 21),(R u101 (R u85 Z2746 85) 101),Z3950⟩,⟨Z510,Z1758,(R u121 Z2979 121),Z4037⟩,⟨Z817,(R u100 Z2042 100),Z3424,Z4139⟩,⟨(R u21 Z1082 21),Z2366,Z3764,(R u21 Z1082 21)⟩⟩,⟨⟨(R u100 Z183 100),Z1527,(R u63 Z2811 63),(R Z3970 u79 79)⟩,⟨Z546,(R u100 Z1851 100),(R u63 (R u57 Z3106 57) 63),Z4059⟩,⟨Z898,(R u121 Z2096 121),Z3488,Z898⟩,⟨(R u85 Z1159 85),(R (R Z2432 u79 79) u127 127),Z3874,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z441 65),Z1584,Z2899,Z3995⟩,⟨(R (R Z615 u92 92) u108 108),(R u101 Z1901 101),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4083⟩,⟨Z945,(R Z2169 u108 108),Z3575,Z945⟩,⟨Z1235,Z2551,(R Z3903 u32 32),Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
