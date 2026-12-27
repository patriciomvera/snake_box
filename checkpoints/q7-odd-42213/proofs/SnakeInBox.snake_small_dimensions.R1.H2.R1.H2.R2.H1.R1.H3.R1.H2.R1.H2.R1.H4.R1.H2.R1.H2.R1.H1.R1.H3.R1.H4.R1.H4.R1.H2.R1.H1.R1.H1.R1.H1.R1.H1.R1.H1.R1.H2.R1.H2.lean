import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1968621 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100067638165556) (lf 57349) (lf 57349)) (lf 29140078370853) (lf 98530627489893313900199942) (lf 9298226494919463764140)) (node (node (lf 110512261111943) (lf 117661971955796) (lf 110512261111943) (lf 110512261111943)) (lf 876591) (lf 5302181903) (lf 16980541676)) (node (lf 46732801122323) (lf 3691405331) (lf 123709622509769) (lf 3260741)) (node (lf 1253401) (lf 16845889723) (lf 8707908163813707907236) (lf 10201423896))) (node (node (node (lf 2483200005) (lf 109963377180726) (lf 2483200005) (lf 2483200005)) (lf 810742502202318980) (lf 44535120453701) (lf 1085498367919587536)) (node (node (lf 86321394720901) (lf 1835115) (lf 86321394720901) (lf 86321394720901)) (lf 3984766962290204639244) (lf 132505178595529) (lf 3326211)) (node (lf 86321931657349) (lf 101716973740181) (lf 549490837760466970) (lf 3293533)) (node (lf 10404369013426501156891) (lf 106115691372719) (lf 8781695141208057757862) (lf 125354795368476))) (node (node (node (lf 2617319431) (lf 15302393956) (lf 2617319431) (lf 2617319431)) (lf 127005338443943) (lf 8560262142083443753096) (lf 2023651)) (node (node (lf 927837191354310790) (lf 2064624) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819243183) (lf 14430134419) (lf 3244321)) (node (lf 1237015) (lf 105015777091735) (lf 123710025195735) (lf 83572547584016)) (node (lf 51131384569883) (lf 811075) (lf 132506789404901) (lf 126454441230366))) (node (node (node (lf 22541129293831) (lf 15435874371) (lf 22541129293831) (lf 22541129293831)) (lf 468396903785332744) (lf 6241755205) (lf 16577781975)) (node (lf 225194276496244755) (lf 106114751783057) (lf 6308945990) (lf 3260715)) (node (lf 118207768879251) (lf 101716973658265) (lf 6913040483) (lf 16912613392)) (node (lf 999903581552459926) (lf 125907840344261) (lf 1958123) (lf 1966115)))) (node (node (node (node (lf 9518817198302440767492) (lf 109963242962996) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528088969221) (lf 127007486189767) (lf 132507192058063)) (node (node (lf 92919001325701) (lf 14227955796) (lf 92919001325701) (lf 92919001325701)) (lf 1532077) (lf 16040730831) (lf 778303)) (node (lf 46730922074117) (lf 12148170899) (lf 123709622493337) (lf 3227975)) (node (lf 13745371906056) (lf 33539064504349) (lf 1892455) (lf 86871887822876))) (node (node (node (lf 10000343173) (lf 125356540198966) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 468414498119122952) (lf 1085498367650955440)) (node (node (lf 918828891648401540) (lf 126459138850916) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906218149) (lf 132505178579145) (lf 3326217)) (node (lf 117108257235077) (lf 1098979476296319124) (lf 16846119067) (lf 3228003)) (node (lf 120407194837147) (lf 105015642808479) (lf 1908841) (lf 10603487262))) (node (node (node (lf 4765048839) (lf 1966272) (lf 4765048839) (lf 4765048839)) (lf 100617059360903) (lf 876635) (lf 2056403)) (node (lf 2951623176328392572936) (lf 11745419407) (lf 51132995510293) (lf 3227941)) (node (lf 30238650343447) (lf 9076653869361651925142) (lf 123710025097375) (lf 98965710602256)) (node (lf 2213753419977885646860) (lf 1859779) (lf 132506789404841) (lf 11274616867))) (node (node (node (lf 40133852209157) (lf 1966275) (lf 40133852209157) (lf 40133852209157)) (lf 101716705222821) (lf 6241755149) (lf 2056315)) (node (lf 14161191059) (lf 132503030833321) (lf 122610110881991) (lf 3277107)) (node (lf 100615582834823) (lf 864792845361676440) (lf 1876069) (lf 92369177608216)) (node (lf 18144022470681) (lf 125908377247941) (lf 59930162339885) (lf 12886278184)))) (node (node (node (node (lf 1204359) (lf 125356405981236) (lf 1204359) (lf 1204359)) (lf 88255274414894044026257412) (lf 127008023109831) (lf 1080995317913600174)) (node (node (lf 110512261177481) (lf 15034138710) (lf 110512261177481) (lf 110512261177481)) (lf 3288703013) (lf 13893165199) (lf 67077592039486)) (node (lf 46732801187861) (lf 837769598330101906) (lf 1008925627905638552) (lf 3195211)) (node (lf 119307280490633) (lf 1564735) (lf 495453140528414790) (lf 100066027552796))) (node (node (node (lf 11074117765) (lf 16107618358) (lf 11074117765) (lf 11074117765)) (lf 56628540153895) (lf 119310502125765) (lf 811059)) (node (node (lf 87420906365063) (lf 16913301604) (lf 87420906365063) (lf 87420906365063)) (lf 4228259887) (lf 123709085524113) (lf 3326223)) (node (lf 117110136348821) (lf 1499191) (lf 1567303803656044572) (lf 3211625)) (node (lf 120407194820755) (lf 106115624272048) (lf 7047274569) (lf 12886196254))) (node (node (node (lf 10134610055) (lf 14227767363) (lf 10134610055) (lf 10134610055)) (lf 819750800968704134) (lf 1794253) (lf 1728691)) (node (lf 792713258540826760) (lf 16040452239) (lf 1098997070630109380) (lf 3211559)) (node (lf 47832447000599) (lf 106115288719541) (lf 1004422578034032798) (lf 109960827043856)) (node (lf 86321998758028) (lf 46734143692805) (lf 1080992019110461608) (lf 1597475))) (node (node (node (lf 40134926082057) (lf 117661166649416) (lf 40134926082057) (lf 40134926082057)) (lf 128105521225897) (lf 13758931085) (lf 16980598971)) (node (lf 14161240211) (lf 132504104607913) (lf 8191327264458147414166) (lf 3277117)) (node (lf 118209782145171) (lf 8254890043) (lf 486445941139456036) (lf 10201096216)) (node (lf 1297054836638056472) (lf 8412634141899923931268) (lf 132507057823917) (lf 116559507521576)))) (node (node (node (node (lf 1089541) (lf 16912908340) (lf 1089541) (lf 1089541)) (lf 125906229469349) (lf 7896134315035445444742) (lf 132507192107185)) (node (node (lf 7379454317793297612932) (lf 16107880534) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 3020201997) (lf 1712209) (lf 3227907)) (node (lf 117108257235091) (lf 32988906012708) (lf 1794139) (lf 3342667)) (node (lf 7969822186296669536392) (lf 4228243487) (lf 131407277777063) (lf 109961632350236))) (node (node (node (lf 13221798021) (lf 13423345736) (lf 13221798021) (lf 13221798021)) (lf 88858040197222780681601030) (lf 7969930299079227113608) (lf 2007267)) (node (node (lf 113810124955783) (lf 1966187) (lf 113810124955783) (lf 113810124955783)) (lf 7449468967) (lf 14430150867) (lf 3277083)) (node (lf 7822230220957885309074) (lf 34088551858198) (lf 52232909938719) (lf 3342703)) (node (lf 981886983818403986) (lf 12953518256) (lf 7047258153) (lf 116558836432926))) (node (node (node (lf 13355901063) (lf 1835075) (lf 13355901063) (lf 13355901063)) (lf 22542605918217) (lf 1053962173398220994) (lf 16980549813)) (node (lf 1204243) (lf 26941055115281) (lf 1098995421161226388) (lf 3326247)) (node (lf 47832447049751) (lf 106115288719513) (lf 15101313232) (lf 125353990062096)) (node (lf 3468267126628559306766) (lf 97926090784102505085681668) (lf 909419) (lf 1835043))) (node (node (node (lf 84122371432583) (lf 13422649416) (lf 84122371432583) (lf 84122371432583)) (lf 8560118009301034107016) (lf 5436465223) (lf 139105000128748)) (node (lf 29138736029715) (lf 3691421747) (lf 9076798001593970114710) (lf 3211583)) (node (lf 118209782145159) (lf 3959840795) (lf 128108474179749) (lf 117657945423896)) (node (lf 319523) (lf 56630687899719) (lf 139104127590605) (lf 126455112319016))))) (node (node (node (node (node (lf 155653) (lf 12886376500) (lf 155653) (lf 155653)) (lf 55528357437477) (lf 98531217785703672605851654) (lf 1957999)) (node (node (lf 84122371432581) (lf 15034122324) (lf 84122371432581) (lf 84122371432581)) (lf 876603) (lf 7449862223) (lf 1007711)) (node (lf 29139004497941) (lf 92484965266054652776169490) (lf 123709622509721) (lf 3293509)) (node (lf 18143619768341) (lf 12550824091) (lf 9003056068993060733092) (lf 15771828248))) (node (node (node (lf 4630683653) (lf 116560447045686) (lf 4630683653) (lf 4630683653)) (lf 1026919682631073957) (lf 40136939708425) (lf 1085498367919587504)) (node (node (lf 95118293082253) (lf 1925344) (lf 95118293082253) (lf 95118293082253)) (lf 11879686309) (lf 132506252353743) (lf 3350935)) (node (lf 99516339658901) (lf 101716973625493) (lf 14967070931) (lf 3342685)) (node (lf 10404369013426501148690) (lf 106115691372703) (lf 9076843046387410583718) (lf 126454307012636))) (node (node (node (lf 4764803079) (lf 15436611686) (lf 4764803079) (lf 4764803079)) (lf 100616656707719) (lf 647245) (lf 2023635)) (node (lf 1187857) (lf 11879702671) (lf 14698569875) (lf 3326241)) (node (lf 30238247673875) (lf 101717107859607) (lf 123710025195679) (lf 85771570872336)) (node (lf 33537319477269) (lf 1614019) (lf 128108608659657) (lf 10604077086))) (node (node (node (lf 22541666164743) (lf 15436636262) (lf 22541666164743) (lf 22541666164743)) (lf 468400752277372936) (lf 7315497029) (lf 16577781943)) (node (lf 10134659219) (lf 132504104607919) (lf 6308945942) (lf 3309867)) (node (lf 87421443301511) (lf 106115288604825) (lf 106993846205060452603936802) (lf 85772107743256)) (node (lf 999903581552459918) (lf 125908377215173) (lf 1925347) (lf 2064419)))) (node (node (node (node (lf 1106053) (lf 116560312827956) (lf 1106053) (lf 1106053)) (lf 55528894341157) (lf 127008023060679) (lf 132507192058031)) (node (node (lf 110511187370117) (lf 15772319828) (lf 110511187370117) (lf 110511187370117)) (lf 1532079) (lf 14027448463) (lf 8255299679)) (node (lf 46732801155093) (lf 12550856883) (lf 119311307448473) (lf 3293511)) (node (lf 17593863946248) (lf 33538661785629) (lf 61029808365639) (lf 10469269532))) (node (node (node (lf 11074084997) (lf 126456051843126) (lf 11074084997) (lf 11074084997)) (lf 30239724216359) (lf 468418346611163144) (lf 1085497268139327664)) (node (node (lf 918828892453732493) (lf 15301697636) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906218125) (lf 132506252353741) (lf 3178765)) (node (lf 117110136316053) (lf 9002839869819446395028) (lf 1126021967331868826) (lf 3309923)) (node (lf 120407060603027) (lf 860289795624386718) (lf 7047274597) (lf 92369580261406))) (node (node (node (lf 10134560903) (lf 2064576) (lf 10134560903) (lf 10134560903)) (lf 127005875364007) (lf 12175328519692063703106) (lf 2056371)) (node (lf 2951695233922430500872) (lf 16040452263) (lf 6174711876) (lf 3309861)) (node (lf 47830836387863) (lf 9076626847213796245654) (lf 122610245099679) (lf 100065222246416)) (node (lf 3394471143134332141580) (lf 1613893) (lf 132506789388489) (lf 12080021539))) (node (node (node (lf 22541666230281) (lf 2064451) (lf 22541666230281) (lf 22541666230281)) (lf 101716168319113) (lf 14027432133) (lf 1007707)) (node (lf 10403111059) (lf 106114751766673) (lf 119311441649815) (lf 3309875)) (node (lf 118207768879239) (lf 1531963) (lf 55531981545509) (lf 98966247473176)) (node (lf 18144022470673) (lf 125908377182341) (lf 1639370194860736556) (lf 11274838056)))) (node (node (node (node (lf 1597575) (lf 126455917625396) (lf 1597575) (lf 1597575)) (lf 99517413531813) (lf 118211393151111) (lf 1076488969238724782)) (node (node (lf 110512261243017) (lf 125358687682646) (lf 110512261243017) (lf 110512261243017)) (lf 4094042157) (lf 16040845519) (lf 3162371)) (node (lf 46732801122309) (lf 1482805) (lf 977398781112287384) (lf 3244363)) (node (lf 828746454143238280) (lf 4228341815) (lf 495453140528414758) (lf 12886179868))) (node (node (node (lf 13221601413) (lf 16912924726) (lf 13221601413) (lf 13221601413)) (lf 56627600613383) (lf 119311039013061) (lf 8188084274)) (node (node (lf 96216999387271) (lf 15435915366) (lf 96216999387271) (lf 96216999387271)) (lf 7449485359) (lf 132505178546321) (lf 3178773)) (node (lf 117110136283269) (lf 30239992635415) (lf 12839352759550854397980) (lf 3244397)) (node (lf 120409073901723) (lf 12953567416) (lf 7047274537) (lf 10603749406))) (node (node (node (lf 11208351879) (lf 14228676692) (lf 11208351879) (lf 11208351879)) (lf 1035923583082487942) (lf 1695939) (lf 9224480056518695862450)) (node (lf 936845489248256140) (lf 8781505959783715618958) (lf 972894631594852500) (lf 3227943)) (node (lf 47830836371475) (lf 101717107974313) (lf 123709958062288) (lf 116557896908816)) (node (lf 10537304204) (lf 55530236715013) (lf 1049465172316979368) (lf 13422362659))) (node (node (node (lf 79791760533807327459983364) (lf 15034024008) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560118009301034123428) (lf 15906480269) (lf 16846119099)) (node (lf 7748434236364146507923) (lf 132504104607889) (lf 9076798002144061571222) (lf 3309885)) (node (lf 100615985488007) (lf 4228341811) (lf 468429893160960036) (lf 13087473688)) (node (lf 1297054836638056464) (lf 8412670172895966150788) (lf 139104396091597) (lf 117659019165736)))) (node (node (node (node (lf 1409359877) (lf 12886392886) (lf 1409359877) (lf 1409359877)) (lf 125905424130181) (lf 8486430125394151096454) (lf 132507191877809)) (node (node (lf 7379454317793767399558) (lf 16913186902) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 4094009357) (lf 1513254010252525640) (lf 3252619)) (node (lf 99516339626131) (lf 32988906012692) (lf 6376104027) (lf 3178833)) (node (lf 972878684850667656) (lf 11732412989545260630046) (lf 131407143297191) (lf 116558702215196))) (node (node (node (lf 7231862348606289805445) (lf 14228652116) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88859811084653856798556166) (lf 8560226109437932765320) (lf 2007251)) (node (node (lf 113811198828687) (lf 1966315) (lf 113811198828687) (lf 113811198828687)) (lf 4228243471) (lf 14698586323) (lf 3326235)) (node (lf 7822230218758660702340) (lf 30239925518358) (lf 6376054863) (lf 3252619)) (node (lf 981886983952621714) (lf 1597507) (lf 57731139051561) (lf 117658348077086))) (node (node (node (lf 13356032135) (lf 1835203) (lf 13356032135) (lf 13356032135)) (lf 57727112241189) (lf 1679437) (lf 16443547861)) (node (lf 1543675923) (lf 1369121227842879504) (lf 1098997070629994644) (lf 3162411)) (node (lf 47832446984199) (lf 101717107875993) (lf 123709958062288) (lf 9664552976)) (node (lf 105014032031895) (lf 97926681079912863791333380) (lf 876643) (lf 15301640227))) (node (node (node (lf 110510650499207) (lf 15772221512) (lf 110510650499207) (lf 110510650499207)) (lf 385069) (lf 6376005711) (lf 16980590836)) (node (lf 46730922074131) (lf 3959857203) (lf 123709622509781) (lf 3350935)) (node (lf 6715326495144419672198) (lf 8254873627) (lf 130307497435301) (lf 15033630744)) (node (lf 417827) (lf 47833655336967) (lf 139104127590573) (lf 11275165736))))) (node (node (node (node (node (lf 548869) (lf 12080144436) (lf 548869) (lf 548869)) (lf 29139809902597) (lf 98531217821735768159698950) (lf 7449927727)) (node (node (lf 92918464454789) (lf 125358553464916) (lf 92918464454789) (lf 92918464454789)) (lf 10994736881380318609442) (lf 14027448519) (lf 1007679)) (node (lf 46731190542357) (lf 12282405043) (lf 119311441666201) (lf 3342661)) (node (lf 13745439023113) (lf 16845856923) (lf 9003074083391570215076) (lf 16107372568))) (node (node (node (lf 4630814725) (lf 117659958689846) (lf 4630814725) (lf 4630814725)) (lf 1026915284316102788) (lf 468418346611163204) (lf 8892402629997261095088)) (node (node (lf 95118293049477) (lf 1966304) (lf 95118293049477) (lf 95118293049477)) (lf 15906250925) (lf 123709085573265) (lf 3178761)) (node (lf 117108525703317) (lf 828761849185206420) (lf 14967070875) (lf 3318163)) (node (lf 87421711769747) (lf 106115691307167) (lf 9076870068535266164902) (lf 16107405340))) (node (node (node (lf 2617434119) (lf 1572971) (lf 2617434119) (lf 2617434119)) (lf 127005875314855) (lf 745551) (lf 2023603)) (node (lf 44533509529617) (lf 16040468655) (lf 8043744303020015894674) (lf 3178789)) (node (lf 47830433718291) (lf 7010591510958326464662) (lf 123710025162959) (lf 86871082516496)) (node (lf 51131384602653) (lf 1630403) (lf 128108608659625) (lf 16107421726))) (node (node (node (lf 40134925950983) (lf 1925187) (lf 40134925950983) (lf 40134925950983)) (lf 468400752277356552) (lf 5167947789) (lf 16577650871)) (node (lf 10403094675) (lf 132503030849681) (lf 5839044630) (lf 3326251)) (node (lf 100615985504407) (lf 833265998702641304) (lf 15504023779) (lf 86871619387416)) (node (lf 999903581552427150) (lf 117111478853765) (lf 2056427) (lf 98967321215016)))) (node (node (node (node (lf 1204357) (lf 117659824472116) (lf 1204357) (lf 1204357)) (lf 55528894275589) (lf 118210990497927) (lf 132507191861423)) (node (node (lf 110512261111941) (lf 16107864148) (lf 110512261111941) (lf 110512261111941)) (lf 128655344124076) (lf 14966972615) (lf 8255168575)) (node (lf 29139004465157) (lf 12282388627) (lf 123709622395033) (lf 3342663)) (node (lf 17593863929864) (lf 1423171021246464028) (lf 56631493189671) (lf 92369446043676))) (node (node (node (lf 13221568645) (lf 12214689846) (lf 13221568645) (lf 13221568645)) (lf 56628003282983) (lf 468418346611146760) (lf 1007715)) (node (node (lf 918828892453707908) (lf 15772450916) (lf 918828892453707908) (lf 918828892453707908)) (lf 1062946280693858444) (lf 123709085556881) (lf 3211535)) (node (lf 99516339626117) (lf 1098977826827436180) (lf 51133398294557) (lf 3342691)) (node (lf 120409073885339) (lf 106115691389105) (lf 57731273498697) (lf 98966650126366))) (node (node (node (lf 11208302727) (lf 13422362691) (lf 11208302727) (lf 11208302727)) (lf 127005338427527) (lf 1695949) (lf 1859795)) (node (lf 2951695242168969052172) (lf 12819226767) (lf 6174711828) (lf 3326245)) (node (lf 30238247673863) (lf 9076653869361651826838) (lf 122609976598687) (lf 12886081552)) (node (lf 10537353364) (lf 46734412161093) (lf 132506789388457) (lf 12214255651))) (node (node (node (lf 40133852274697) (lf 2064579) (lf 40133852274697) (lf 40133852274697)) (lf 128105521160357) (lf 15906513101) (lf 1007675)) (node (lf 14161207443) (lf 132504104607917) (lf 135804653068439) (lf 3178813)) (node (lf 118209782161559) (lf 4228358203) (lf 59930162274341) (lf 100065759117336)) (node (lf 18144022437905) (lf 8412670172896167502018) (lf 139104396091621) (lf 13087604776)))) (node (node (node (node (lf 1597587) (lf 12080472116) (lf 1597587) (lf 1597587)) (lf 125905692598437) (lf 127007486173319) (lf 132507192107241)) (node (node (lf 6198790635083801870468) (lf 126458199326806) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315267629) (lf 16040714383) (lf 3187075)) (node (lf 83417800140907063963435012) (lf 29140480991253) (lf 1008925627905540248) (lf 3260747)) (node (lf 972861642219094152) (lf 4228309039) (lf 468430992672604198) (lf 10469531676))) (node (node (node (lf 11074183301) (lf 1572931) (lf 11074183301) (lf 11074183301)) (lf 56628540203047) (lf 119310502109321) (lf 2023669)) (node (node (lf 96217938927759) (lf 16108011622) (lf 96217938927759) (lf 96217938927759)) (lf 4228243495) (lf 132506252353681) (lf 3211543)) (node (lf 6641530511650192507012) (lf 34638307581975) (lf 1826911) (lf 3342701)) (node (lf 120409073868947) (lf 12953567408) (lf 57731273269289) (lf 13087522846))) (node (node (node (lf 13355835527) (lf 14362001475) (lf 13355835527) (lf 13355835527)) (lf 1384489) (lf 1794255) (lf 16980549861)) (node (lf 936845489248256136) (lf 1450033) (lf 1098997070630109332) (lf 3260711)) (node (lf 47832446984211) (lf 101717107974297) (lf 123709958062288) (lf 117657408552976)) (node (lf 1302559) (lf 55531042086981) (lf 1080992018976014504) (lf 14227767331))) (node (node (node (lf 79791760605864921497911300) (lf 125357748158536) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560081976655523119240) (lf 1062963875027648652) (lf 1135045110511911098)) (node (lf 1220629) (lf 8855234388183685070992) (lf 9076770979996205891734) (lf 3326269)) (node (lf 118208171532423) (lf 4228341787) (lf 486445941139210276) (lf 109961363914776)) (node (lf 1297054836638023696) (lf 1630279) (lf 139104396091565) (lf 15033761832)))) (node (node (node (node (lf 4630585349) (lf 12214362166) (lf 4630585349) (lf 4630585349)) (lf 125906229502117) (lf 8486466157489704943750) (lf 132507057856721)) (node (node (lf 7379454317793767399556) (lf 15302656100) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 7315365933) (lf 1513254010252525584) (lf 3260675)) (node (lf 117108525670547) (lf 29140413874196) (lf 8255152219) (lf 3178845)) (node (lf 972878684850651272) (lf 106115691405495) (lf 9076870068535266394310) (lf 117658213859356))) (node (node (node (lf 1105927) (lf 14362869846) (lf 1105927) (lf 1105927)) (lf 88859811120685952352403462) (lf 8560262138234951729288) (lf 2007219)) (node (node (lf 927828394321764486) (lf 2064491) (lf 927828394321764486) (lf 927828394321764486)) (lf 4058562945784431820814) (lf 14295916691) (lf 3178785)) (node (lf 7822230220957683957892) (lf 34088551759894) (lf 52232641437727) (lf 3187075)) (node (lf 1286173) (lf 565315) (lf 7047028777) (lf 15033679902))) (node (node (node (lf 7305658333200028598407) (lf 15301640259) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26940786663433) (lf 5436448837) (lf 16443547829)) (node (lf 3422724115) (lf 106114751783081) (lf 1761367) (lf 3195179)) (node (lf 84022336846697872777953286) (lf 106115288703145) (lf 15101264080) (lf 15771762704)) (node (lf 105014032031887) (lf 97926681115943859833552900) (lf 1007723) (lf 15435874339))) (node (node (node (lf 92919001325703) (lf 16107765832) (lf 92919001325703) (lf 92919001325703)) (lf 483373) (lf 6375989319) (lf 16980590828)) (node (lf 29139004465171) (lf 3557187603) (lf 119311441764553) (lf 3178821)) (node (lf 7895918115861830975622) (lf 4501284810151336230938) (lf 9003074085041039229124) (lf 125354526933016)) (node (lf 811043) (lf 56630687948871) (lf 8855504637150434525356) (lf 16107503656))))) (node (node (node (node (node (lf 155655) (lf 13087703092) (lf 155655) (lf 155655)) (lf 55528894308389) (lf 118211393167559) (lf 13503516619794991923246)) (node (node (lf 110510650499205) (lf 126458065109076) (lf 110510650499205) (lf 110510650499205)) (lf 1433773) (lf 14966989007) (lf 909407)) (node (lf 29138736029701) (lf 12550840499) (lf 123709622493385) (lf 3211591)) (node (lf 17593863946260) (lf 1126004372998078618) (lf 9003074085041038983332) (lf 16912678936))) (node (node (node (lf 9463472261) (lf 15033876534) (lf 9463472261) (lf 9463472261)) (lf 1026919682631049348) (lf 360328107062231048) (lf 1085498367919390896)) (node (node (lf 112710479093893) (lf 2064608) (lf 112710479093893) (lf 112710479093893)) (lf 11611185293) (lf 123709085556937) (lf 3227913)) (node (lf 99516071190661) (lf 1098979476296319140) (lf 14698569883) (lf 3162467)) (node (lf 102815008792731) (lf 105015911309471) (lf 9076870067985174806694) (lf 16912711708))) (node (node (node (lf 4764917767) (lf 1925312) (lf 4764917767) (lf 4764917767)) (lf 127004935774343) (lf 876623) (lf 2056419)) (node (lf 1771031555610981269512) (lf 12819226791) (lf 1744981) (lf 3195173)) (node (lf 17044108140551) (lf 9076653869361651925158) (lf 123710025162911) (lf 92368640737296)) (node (lf 51131384569869) (lf 1728707) (lf 132506789404873) (lf 16912728094))) (node (node (node (lf 22541666164741) (lf 1966147) (lf 22541666164741) (lf 22541666164741)) (lf 101716705222823) (lf 7315628109) (lf 135805122822326)) (node (lf 12013707411) (lf 106114751766697) (lf 51682885550102) (lf 3178801)) (node (lf 118208171548823) (lf 864792845495894168) (lf 1053968771944571074) (lf 10200834072)) (node (lf 8191210140077751713934) (lf 125907571875973) (lf 1941613) (lf 100066832859176)))) (node (node (node (node (lf 1597573) (lf 15033860148) (lf 1597573) (lf 1597573)) (lf 88255274378863047984037892) (lf 127007083520135) (lf 131407143362735)) (node (node (lf 110511187435657) (lf 16913170516) (lf 110511187435657) (lf 110511187435657)) (lf 1417261) (lf 16040714439) (lf 7449862207)) (node (lf 46731190509573) (lf 12550824083) (lf 1008925627905638600) (lf 3162443)) (node (lf 84122774184073) (lf 1423171021246398492) (lf 61029808136231) (lf 98966515908636))) (node (node (node (lf 10000375941) (lf 15772074038) (lf 10000375941) (lf 10000375941)) (lf 30239321546759) (lf 114912455614661) (lf 1007667)) (node (node (lf 9961593105864873598982) (lf 16107995236) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3288719399) (lf 132506252353737) (lf 3244303)) (node (lf 117108525670533) (lf 1098979476296204436) (lf 51132995575837) (lf 3178857)) (node (lf 102815008776339) (lf 106115624272048) (lf 57731273498665) (lf 100066161770526))) (node (node (node (lf 13355786375) (lf 13423370312) (lf 13355786375) (lf 13355786375)) (lf 127005875298439) (lf 1679555) (lf 1859763)) (node (lf 114910844559497) (lf 16040583343) (lf 5704810516) (lf 3162407)) (node (lf 47830433718279) (lf 9076653868811560468630) (lf 1008928926708908190) (lf 13087408144)) (node (lf 10537353356) (lf 55531042054213) (lf 132506789159081) (lf 1572899))) (node (node (node (lf 40134926016521) (lf 116561655005256) (lf 40134926016521) (lf 40134926016521)) (lf 101716705222793) (lf 15906480325) (lf 16980599003)) (node (lf 12013756563) (lf 132503030833297) (lf 9076798002144061571270) (lf 3244349)) (node (lf 100615985488019) (lf 4094124083) (lf 486445941139456068) (lf 12886147096)) (node (lf 18143888220177) (lf 7822338331541218279556) (lf 132507057823949) (lf 109962437656616)))) (node (node (node (node (lf 106662426886276) (lf 16107601972) (lf 106662426886276) (lf 106662426886276)) (lf 99517145063557) (lf 127008023044231) (lf 132507192107217)) (node (node (lf 7379382255801213173892) (lf 15772336214) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4094009381) (lf 8781650092566125265038) (lf 3195139)) (node (lf 99516071190675) (lf 33538661720085) (lf 1008925627771322520) (lf 3293515)) (node (lf 972878684850667668) (lf 4228309023) (lf 495453140528185382) (lf 13087506460))) (node (node (node (lf 13221666949) (lf 1597632) (lf 13221666949) (lf 13221666949)) (lf 56628540137479) (lf 8560262142083443769540) (lf 2056437)) (node (node (lf 113810124972175) (lf 16913317990) (lf 113810124972175) (lf 113810124972175)) (lf 3154436111) (lf 8855378520966094717072) (lf 3277079)) (node (lf 7822122132367603810436) (lf 34088551858214) (lf 6376087639) (lf 3285391)) (node (lf 837756402579759250) (lf 106115624272048) (lf 7047258185) (lf 109961766567966))) (node (node (node (lf 11208417415) (lf 14362894422) (lf 11208417415) (lf 11208417415)) (lf 26940786663461) (lf 1794243) (lf 16980549845)) (node (lf 936845489248239752) (lf 26941189333009) (lf 9002984002601856041108) (lf 3309863)) (node (lf 47830836371463) (lf 106115288719529) (lf 15101313240) (lf 15033565200)) (node (lf 52229017165847) (lf 55531042021381) (lf 893035) (lf 14362001443))) (node (node (node (lf 79791760605869319544422404) (lf 126457259802696) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 8560118009301034123400) (lf 1695823) (lf 139105000128748)) (node (lf 15944596496403) (lf 1466419) (lf 9076798002144061472918) (lf 3162431)) (node (lf 118209782210711) (lf 8254906427) (lf 130307766132901) (lf 116558433779736)) (node (lf 303139) (lf 47834058006599) (lf 132507057627309) (lf 125355600674856)))) (node (node (node (node (lf 4630618117) (lf 13087719478) (lf 4630618117) (lf 4630618117)) (lf 125906229436549) (lf 1646665) (lf 132507057660081)) (node (node (lf 9887797121271134789636) (lf 15436873830) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7315234829) (lf 123709085573321) (lf 3293443)) (node (lf 117110136283283) (lf 32988905898004) (lf 8255135771) (lf 3277149)) (node (lf 10404368998033204142098) (lf 106115691405471) (lf 9076870068535266394278) (lf 15033663516))) (node (node (node (lf 1543577607) (lf 1835200) (lf 1543577607) (lf 1543577607)) (lf 100617059377319) (lf 8560262142083443769480) (lf 2056439)) (node (node (lf 927837190414786694) (lf 2064619) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879702695) (lf 14698602707) (lf 3211553)) (node (lf 7822230220957885309060) (lf 105015777091751) (lf 6376054815) (lf 3219847)) (node (lf 51129237069837) (lf 581699) (lf 13282128667113555558440) (lf 125354929586206))) (node (node (node (lf 1122313) (lf 15302418532) (lf 1122313) (lf 1122313)) (lf 468400752277372964) (lf 6241787981) (lf 16443416757)) (node (lf 3422740499) (lf 132503030849705) (lf 52232641372183) (lf 3244331)) (node (lf 87421443301523) (lf 106115288703129) (lf 1859683) (lf 16107307024)) (node (lf 855771350710796430) (lf 117111747322053) (lf 1941739) (lf 1925155))) (node (node (node (lf 110511187370119) (lf 16913072200) (lf 110511187370119) (lf 110511187370119)) (lf 483375) (lf 7449731143) (lf 139105000128748)) (node (lf 46731190509587) (lf 3959873587) (lf 119311441764505) (lf 3227973)) (node (lf 7896026202252887867526) (lf 12819325083) (lf 9003074085041039229092) (lf 126454038577176)) (node (lf 1351717) (lf 56630687883271) (lf 9298240007368015970476) (lf 16912810024))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd32461c3f909c1 0xcba1a2c3450c8a 0xd22192c3250c7a 0x16424b434d860a) (w 0xb140dd854903ca 0x2a2462c28b0582 0x18dc33e48c788e2 0x42c18d467d8d02)) (q (w 0xca2464c2f90d03 0x42c0c348cb86be 0x160431c8586919b 0xe5411583368b03) (w 0x1b1436f820f050a 0x1a4c34c86950d36 0xb4405f45878012 0x1914327859e85a3))) (q (q (w 0x23460a88186919f 0x13542f6803707e1 0x195c337867709a2 0x18ec26948d38976) (w 0xbe419c44d389b6 0xca246ac15909b7 0x1392135c32d04d6 0x190c27b48d782b2)) (q (w 0x151420384f189e2 0x1b5639b86d489ef 0x205c40c85ed1021 0x223c2f6888491b3) (w 0xd7c3f448db911a 0xe9414648dd86c2 0x15842c848df873e 0x238e257855291c3)))) (q (q (q (w 0x239643985051121 0x2394281850d10e1 0x1fa41ad881a91cb 0xd641b187e691cf) (w 0xd5c3b748e791ce 0x23a6473876d0ed2 0x68e28f837b0345 0x13d21bdc6650691)) (q (w 0xd743b7451f8816 0x1342475c8dd0ed2 0x143441f48ed87be 0x103427848ef9072) (w 0x23ce2d5889c91e3 0xa3247ac6b502b9 0xadc19b48f785ce 0xf7c26942bb8576))) (q (q (w 0x23ee17883b891f3 0xc7247ec4af0ab9 0x179c33f48ff85f2 0x240e2f6867c9203) (w 0x237440183630fc9 0x196432b880a91bb 0x1b8c3928716920b 0xd2a483c2850896)) (q (w 0xbc41d849098486 0x243632c867a9217 0x1b9614286a30dc9 0xa32487c4b909a9) (w 0x195c26a49118ce2 0x2456151828c9227 0x169248bc5f30cf9 0x19f248cc2450cc6))))) (q (q (q (q (w 0x151c278491b8bce 0x247e337852a923b 0x19da371c6e30509 0x6ac29549218c7a) (w 0xba431541ab8986 0x1ed400b49238bea 0x2496332834a8f6b 0x249e18286590651)) (q (w 0x24a6208840910e1 0x194a047c08f0329 0x1bc3a0492b8ce6 0x24be39d8698925b) (w 0x1c4a498c0090dbe 0x24be2258009125e 0x1c4a499c2f90631 0x6a429549358e76))) (q (q (w 0x24e62fc857c926f 0x1a8249dc2f9066d 0xc2407946a18d46 0x1a8e182832881e7) (w 0x97a49ec30b0ca5 0xc2c146493f840e 0x250e33786529283 0x20e24a2c39d0765)) (q (w 0x9424a3c841079e 0x132a4a4c2bf04ce 0x4143c7494b879e 0x1a6c34c8008929b) (w 0xb1c15f83b08d33 0xb1c15f83b48d37 0x1c42dd8428929f 0x20241e7881092a3)))) (q (q (q (w 0x20a41e7882092a7 0x92c4a0834892ab 0x255e18283269283 0x250418583810ca5) (w 0xa324acc24b051a 0x42c47f495b8482 0x24c6498828492bb 0xa124afc21d12ad)) (q (w 0x18c419b46df8dbe 0x1fbc122882092c3 0x2596038842892c7 0x1e62389c7130895) (w 0x42c18e4967820a 0x25ae0a488cc92d3 0xc424a6c10b1299 0xbdc196496d81de))) (q (q (w 0x1c4036874692df 0x25ce2fd857e92e3 0x224bac1490679 0x25d2349c6950d26) (w 0x7ec4b44695872e 0xc2c1c3497783ee 0x25ee17c833a92f3 0x6324bec3eb0b05)) (q (w 0x28c069497f820e 0x260e1f584d29303 0x261640d82450fd1 0x13ca4c3c1a90399) (w 0xe0c32949898972 0x17c0c9498b870a 0x263e16480be931b 0x13924c8c0930339)))))) (q (q (q (q (q (w 0x12e426b49938282 0x265e3188570932b 0xa8c1124999863a 0x139a4cec12d1337) (w 0xc9a4cfc3f90a7e 0xa9433c864b0546 0x268e10e88de9343 0x10e421e84af0ba1)) (q (w 0x2c0be49a58a02 0x13ec4ca417d801a 0x12fc2a084ee932b 0x5c426084f4934f) (w 0xf3c26749a98cca 0x189c2cc862a9357 0x1c403587508b33 0x26be4a384ce935b))) (q (q (w 0xa241838225064d 0x16402d834a9363 0x26d624786109367 0xcaa4dbc5650b3d) (w 0x26e6093819d0056 0xbb417189450519 0x129c2ae49bb8772 0xee417688de937b)) (q (w 0x254c26749bf8766 0x156a4e1c41f1383 0x155a4e2c4a30a8a 0x14fc3e349c78a82) (w 0x192c19449c99136 0x133c07a89cb8cf6 0x273e1258346939b 0xe1a4e8c39d0519)))) (q (q (q (w 0xbac06a49d3834e 0x262627d898893ab 0x275e014802b0649 0x27662de85b310ed) (w 0x21f24edc5ed0cf1 0x24524eec89907f2 0xc1c1dc89158582 0x135a197c329065e)) (q (w 0x193c19349df8256 0x12e44ef49e18c72 0x11b42ae49e38cbe 0x1a86350800893cb) (w 0x10b24f3c54109e1 0xe7448a49e980de 0x27b62dc88ae93d7 0x27be41881590f89))) (q (q (w 0x27c632e821f0655 0xc141a682c70695 0x27ce2518628858f 0x18fc33882c70519) (w 0x27d62b08592858f 0xd324e7c663139d 0x17b4424434d8cc6 0xd1416481e493ef)) (q (w 0x15842ca49f98752 0x27f6154867c93f7 0x27fe25785c7087d 0x15f2500c8df076d) (w 0x2022501c5ef07c2 0x15942ce4a058a1a 0x282601684d6940f 0x27fa505c3a30689))))) (q (q (q (q (w 0x24d437f49ff881e 0x21f249ac3db0896 0x5644194a0d8b7a 0xbb41dc4a0f8f8e) (w 0x19dc32385849423 0x192c2ef86788b0b 0xcbe1d98329065e 0x284e43f83cf1161)) (q (w 0x285601882a70449 0x231a168c49505a1 0x14c4c748c78066 0x19d62f28674931f) (w 0x1072309c5e10c25 0xf1420d441d878a 0xf261e485668837 0xfb220cc3c50831))) (q (q (w 0xf1c26243ed8786 0xfce1e183f2898b 0xfc21f7c3c307dd 0x140427b43f18786) (w 0x159e2f0861089ef 0x17fa2fec5df0bf9 0x177c30045ff8bbe 0x18461c1896c8c03)) (q (w 0x26d24b6c4ff13c5 0x48c46545e18bc2 0x17ae2eb85ea9197 0x8f211cc1f90471) (w 0x7e411d423d83f2 0xc0e0fd83028477 0xf6a1eec3bd07b9 0xefc20043db877a)))) (q (q (q (w 0x10161df84048803 0xf62201c3bf0805 0x176430343d9877a 0x158e2ed85628c0f) (w 0x842107c1f7041d 0x19544b9421183ee 0x25f632d897c92e7 0x267a4dac65f13bd)) (q (w 0x19542c2499f8296 0x250633189408b0b 0x2312469c45711a5 0x198c4ac48c58586) (w 0x273632c89cc92b3 0x222c3c1f70b0d 0x1a5c004469f8d3e 0x2634e80088d2f))) (q (q (w 0xa1234ec6db0509 0x1b8414246db8dba 0x1b763748302850b 0x112a181c6eb0605) (w 0x1c4422546e18e1e 0x1bae38a844a8dd3 0x112a387c7170895 0x1ca42b1444b8e32)) (q (w 0x1c5639685628e23 0x158a38bc72b0ac5 0x1cf437b45638e4e 0x1b3e39e86ce8def) (w 0x1b8234ec73d0d39 0x1cf42b146e18e7a 0x1b1e39f86c68ac7 0x1b6a34bc73f0d2d))))))) (q (q (q (q (q (q (w 0x1cfc37446db8e7e 0x1a9e39d86a68dd3 0x1b4a364c73b0d91 0x1cec37f46d38e76) (w 0x1c2639d87088dff 0x1c02388c73b0e21 0x1cdc00447018e6e 0xa1639b82848013)) (q (w 0x1c0a375c7370dd5 0x1c9438547038e4a 0x1c6639287208e17 0x1c3a34fc7250d3d) (w 0x1bec358470f8e4a 0x1b3637d86cc8d63 0x1b6235dc6fb0d75 0x1bec35446d98df6))) (q (q (w 0x1bd637d86f48d53 0x5a361c6fb0d85 0xf1c00b445388a6 0xf0e1e18016878f) (w 0x5a37dc7d1002d 0xf1400b43bb8776 0x113e2278016878b 0x5a22bc457002d)) (q (w 0x217c00b47218fda 0x1c9e42780168e4b 0x5a394c853002d 0x21b400b472b906e) (w 0x1cde43480168e5b 0x5a39dc857002d 0x218c00b473d903e 0x1dce3b980168e7f)))) (q (q (q (w 0x5a3e8c85b002d 0x1d3c00b47ed900e 0x5e3cb80168e9f 0x116200ac01508b1) (w 0x4c22c400f801e 0x11660fe87148027 0x158a38ac1fd0e2d 0x7f4388456383fa)) (q (w 0x1c5e32c89a08e23 0x234a3cbc9410689 0x44462480788a2 0x20de1038998903f) (w 0x27fa427c2070ae9 0xf941e3485380fe 0x195c26a84d3097a 0x16f42dc887490af))) (q (q (w 0x12bc1f3844090b7 0x198c2d1485f8b96 0x19ea434c24510c7 0x21b632b84d50c92) (w 0x10fa462c39711a9 0x241a469c4af0b9e 0x15cc2eb829508c6 0xfe440948d58ae2)) (q (w 0x16dc3db49419012 0x16dc41049998f7e 0x16dc43749a19052 0x16dc40849df910a) (w 0x16dc43f49e39012 0xbac4e849ff9162 0x27461dc83b305c2 0xce250bc3cb09b1))))) (q (q (q (q (w 0xd41934a1985ee 0x26c64d883071437 0xecc38b82c1051a 0x74a50ec32f0772) (w 0x287e1928a15942a 0x19ea4cbc9970671 0xa944884a218c7e 0x2872488c67d0cf6)) (q (w 0xaa41124a1d8cb2 0x192c1938329006a 0xca2511c67d0cf6 0xa324d8c3071362) (w 0x1a62512c2eb05c2 0x8c44fa4a278286 0x7e40fb825e9453 0x152c25f89369457))) (q (q (w 0x20bc51249378cde 0xc0419c482f8e96 0xd22517c143145b 0xc141a881770746) (w 0x3d42674a318cca 0x28d61a889569467 0x19ea51bc149030d 0x11c40564a398ce2)) (q (w 0x28ee1188594815b 0x28f608f81330775 0x3c00980150e55 0x1c41e7842c947f) (w 0x290e117833a9483 0xd22522c351075d 0xe8c5224a4786a2 0x289e0a68a26948b)))) (q (q (q (w 0x23c2524c1490671 0x3d426a48f182ea 0x29361c883b49497 0xd9a527c03307e1) (w 0x2946192832d060a 0x294e2fa88df0769 0x1b9a209c4130025 0x15d216dc2db0d3a)) (q (w 0x1b8438d46e78046 0x295e1c9833694ab 0x2966330840b09dd 0x295a52dc2950bd5) (w 0xd441944a5785fe 0x7fc4b74a5d860a 0x15c252fc63312df 0x18c42ca4a618bb6))) (q (q (w 0x5e40b8872c94c7 0xac4157833c94cb 0x29a6158833694cf 0x29ae0fc81f704c1) (w 0x1652536c3d50995 0x4240c64a6f808e 0x15842b84a7180ce 0x29d61a8832494e7)) (q (w 0x297253bc4830b21 0x1145374a798cb2 0x29ee0a4818a94df 0x98253ec5610add) (w 0x8243734a7f80e2 0xd4432c89568dcf 0x118423385749503 0x3ec07b85329507)))))) (q (q (q (q (q (w 0x1c4c37586990e3e 0x14ce1a887b081ef 0x19f2542c5f511bd 0x192c33d4a5394a6) (w 0x2a2632c832d150f 0x15ba545c91b0add 0x197c4474a8d88ce 0x2a461a883b8951f)) (q (w 0x10ea549c40b0b39 0x1c42154a958966 0x29862eb8a60952f 0xf0a523c305148d) (w 0x92c1a74a998072 0x2a7601082609537 0x3c00a80130e49 0x82403382648e4b))) (q (q (w 0x12e427e851e953f 0x2a3e32c8a8e9543 0x892551c1330e59 0x29e4540803513fa) (w 0x285650a8a88954b 0x294a553c2e30519 0x21ec3a887b705e6 0x13e243dc87f10fa)) (q (w 0x28fa529c34f00b6 0x7fc2ba4847908e 0x2aa622e84ca947f 0x2aae2eb85db0add) (w 0x274a556c0150789 0x2a143154aaf8ce2 0x92c2cf4a85876a 0x4c39d4ab18c16)))) (q (q (q (w 0x225e44b8015001e 0x2ace1a883a10761 0x1994206817909e9 0x2ade338867e956b) (w 0x2ae632f813114b9 0xed255dc23104c1 0x12cc5424abd85e6 0x11fc2ca44b385e6)) (q (w 0x8c42b085af1452 0x13f425c8a58950b 0x1674165828c94b3 0x17d432386710b46) (w 0x135255fc67d0cf6 0x4c54c4ac1823e 0x2b1600783f09587 0x13e2553c2ed154d))) (q (q (w 0x168a563c14107ea 0x2ab2326c4f90c9a 0x1cda556c407081a 0x2b2645d80150026) (w 0x168c2ce82cb04a1 0xf262f183c89597 0xb621f802d086d 0xca221fc3f3086d)) (q (w 0x12c21c45e39436 0xb9405a80d29437 0xb9623783f081a7 0x1caa11bc2370675) (w 0x35406b80b10142 0x2b360ff832a81af 0xefc1de84251099 0x2b4607581ba959f))))) (q (q (q (q (w 0x1524569c49f0ab5 0x2b5e246841c95ab 0x66c08b807f0e41 0x49c0ce4ad9832e) (w 0x19641974adb8116 0x2b7629a84e0865f 0x10a256fc3a30765 0x2b8e1fc8ae1879e)) (q (w 0x15ba572c00f0e41 0x166c1294ae78bce 0x106a574c05b0596 0x2bae27a84f3091a) (w 0x2b9600a801315c9 0x1fe2576c15909c5 0x892577c7ef0b62 0x6722bcc0390af2))) (q (q (w 0xf6a578c1970096 0x94a579c6930dfa 0x79257ac2c90cc6 0x197c1944af7817e) (w 0x17c410e857e95f3 0x2bf62b2857e95f7 0x1c8257fc4b909e9 0x15c1294b018236)) (q (w 0x5140a786a09607 0x1342582c44b09c6 0xf8c2684b078972 0x13ec4874b098a0e) (w 0x2c2e29f84e2921f 0x18aa4f5c9eb12ad 0x4b45804b0d895e 0x2b4e2a28ad29603)))) (q (q (q (w 0x1332587c50111c5 0x7ec19b4b118a36 0x5442724b1383f2 0x2c5e1ae88fa962b) (w 0x2c66268803709a9 0xc9419483091531 0x2c7608181869637 0x2c7e09480e50775)) (q (w 0xef4590c10b099d 0x2c9632b867a9647 0x2c9e09783e509a5 0x1562594c3e31099) (w 0xefc46b4b2b896a 0x2cb6204859c91af 0x2a4a597c5b90ae5 0x16f43f54a938cc2))) (q (q (w 0xefc02f80890852 0x3c1dd4b31877a 0x1faa599c4a3002a 0x85c42e8b35965e) (w 0xeec19281ff043e 0xd7c58f83c1077a 0x2cdc0778328966f 0x2cde58f865f06be)) (q (w 0x213259cc50910b1 0x6540458b319662 0x16f42144b3b8776 0x13d259ec3bd077e) (w 0x81c5974b3f8cc2 0x2b2a597c3c1077a 0x2174330840b0aca 0x16cc2dc884d10c2)))))))) (q (q (q (q (q (q (q (w 0x2b2e3f585a90b7a 0x17c26b8b3d1651 0x196c59d819501e2 0x2cbc272885d0282) (w 0x2cdc4028b1f077e 0x138429a855889af 0x2ca61df88550a1e 0x2ca459ec50310b1)) (q (w 0x107c2de84250932 0x2ca659c83bd077e 0x21345a0c50d10b1 0x12642ac4b299652) (w 0x64c02f84271687 0x139427081410a6a 0xef41df88550a1e 0x3d45a08b3d109a))) (q (q (w 0xd8c1de8851099e 0x109e59c8b290fd6 0x1fac0a08363032d 0x2c7c1df84d709ca) (w 0x17c1b1819c89af 0x16dc59784290fd6 0x12e426a865b10ba 0xef41df84d710aa)) (q (w 0x135e59b8805163e 0x1fac1b180930331 0x21741dd8b2f01d6 0x135c42683e307ca) (w 0x2c7c2698b37100a 0x22c0ce44d7884e 0x3ac1dd8b310776 0x1eca58fc197033a)))) (q (q (q (w 0x2152594c167072e 0x50419c8b2909ca 0x6943ca4b29877e 0x133c59d87b30222) (w 0x147a3d9c3bd11ae 0xefc51d451f8cc2 0x130459d48d78782 0x198443586550ca6)) (q (w 0x2b2c46b88610aca 0x19a459487b310aa 0xbe4597863310ba 0xd8c40286110fd6) (w 0x109c1e08b1f06be 0x20d440e84d710a2 0xef426b88511466 0x12ac59944d7906a))) (q (q (w 0x8641ae83248f67 0x235e2bd84d890c3 0xef41dd82171669 0x2cd21ddc1ff0782) (w 0xeec077832906ba 0x19641e083bd10ba 0x17b443343bb83fe 0x21ac54483bb0cfa)) (q (w 0x28f426788508777 0xeee1de83bb01ea 0x28f627d8b1510a9 0x195c33d86690c65) (w 0x2b2e17c83c110d6 0x2c7e1dd8805103a 0x214221fc02d087d 0x1dc41de8b1f1642))))) (q (q (q (q (w 0x20d41dd880509ae 0x74c01381948777 0xbe452440278242 0x135e43287b28243) (w 0x13ca3d9c3970241 0x17f258fc4ef00b2 0x15c27a4b2988de 0x17b42f983f080af)) (q (w 0x2cc6036818a965f 0x2cce03e836304ed 0x12e427e865711d9 0x19c429481b8966b) (w 0x195c09284d4966f 0xcba092c4b909fe 0x19544ed4b3986be 0x109c56e855693b7))) (q (q (w 0x2b7642c8835077e 0xefc56e8b150ee1 0x104a59dc81d15bb 0x5d42ac84f908da) (w 0x19c429481bb0a8e 0x5d6008863f0c92 0x201432b8b2310a1 0x19f40ba890d0cf6)) (q (w 0x2cec42a877110ca 0x19f20bac8590776 0x1514009841393ca 0x14a628188650a4a) (w 0x14a44f2c5030aad 0xeec59d885502ea 0xbe4319417590b2 0x14a62a388f08777)))) (q (q (q (w 0x66c0ca835f0279 0x5d60ba886a90ab 0x4143cac1cd0f29 0x21441de84cf01ea) (w 0x20740ba83bf147a 0x28f61b188fa91e3 0x23c43b884271069 0x19bc00984d6884f)) (q (w 0x128c43585ed0cee 0x109c432855d0956 0x12642ae44d78cba 0x23f2567cacf11e3) (w 0x16dc5674b23884e 0x135c42e8b23109a 0x17b455b4427884e 0x2136045885e89af))) (q (q (w 0x219a42fc0f50329 0x15942c14427884e 0x247e2a0891e959f 0x2c8e42883bd1465) (w 0xef426781110f29 0x2c8c428880502ea 0x2b2c4024175884e 0x5d60ba881d084e)) (q (w 0x10da213cb1f0789 0x192433b47958812 0x11ac236881d89a2 0xa8c4b94acb8cae) (w 0x5d60ba88589647 0x2cee31584890c45 0x174a59ec60d0c45 0x48c0e64b4184aa)))))) (q (q (q (q (q (w 0x2c1e1f18b06968b 0x20d25a3c22904c5 0x12fc2794b4986b2 0x2d265a481749697) (w 0x26ea5a6c4af0881 0x219c41a817510ca 0x1fc0cd48659692 0x13925a4c16910cf)) (q (w 0x19941a74b4f877e 0x2d4e1ac89ba96a3 0xd2a5aac65709a1 0x19741954b57848a) (w 0x24c0cd4b59860a 0x8825aec50d16b7 0x6bc1c34b5f854e 0x2d8e1a9832896c3))) (q (q (w 0xc145b2c0f50651 0x10e25b3c17506a2 0x11bc1f94b69810e 0x1ca2016c437005a) (w 0x222c009800f002a 0x86418383269117 0x23de16e88f696d7 0x10625b6c663068d)) (q (w 0x2dbe2cf85a10cc2 0x24f2550c6611541 0xe4110493d8cc6 0x165415c823896e3) (w 0x159443442398b22 0x40408986a096e7 0x4c00a877296eb 0x247a3c1c783001e)))) (q (q (q (w 0x129c009491f897e 0x16c445a4b77893e 0x2dee0a884e296f3 0x22ee45d800f1591) (w 0xc8607383210621 0x2f2564c1e91639 0xd641a2805102ca 0x196c5834051931e)) (q (w 0x2c1e08b832e817b 0x13925b9c5c516e5 0x2df60ad833b0092 0x16525bfc4790805) (w 0x2e060fe81f907f2 0x29fa5c1c16d09e9 0x242253fc1f703f2 0xf3c2b9490982f2))) (q (q (w 0x45c09386fa970b 0x26de12589b6970f 0x2e263e789bb0fc1 0x2e225c5c06b0319) (w 0x2e263e783510fbe 0x26c41c089db05e9 0x2154146807d00f2 0x49c38b82c102d6)) (q (w 0xecc5c3812b0246 0xd7c19783b9160e 0x21563e786590fbe 0x1f7410c85ed15f9) (w 0x19642db85b10fb6 0x17c0cd4b078b52 0x1f2419d8a6b0282 0x1f34535c1fb03f2))))) (q (q (q (q (w 0x5040cd4b8d9712 0x7ec0fc833a971f 0x1f4c5c087dc9723 0x29ac2d485cf0b92) (w 0x21543eb85a90fc2 0x65a42acb890f9a 0x5045c7807d170e 0x2e245c887cc94d7)) (q (w 0x2c6a535cb8d14d6 0x24c4298441170e 0x1f4c3ee87e1095e 0x215432c85b70b56) (w 0x27842bf444194d6 0x1f8410c86590bda 0x110642a84410fb6 0x17b45c38b1b0af9))) (q (q (w 0x1f6c3f0856510a6 0x16cc2dc87d30fba 0x29ac22087c90b7a 0x1bea220c65910aa) (w 0x1bee0078013002a 0x1f3a429c4b50ab9 0x1106220885586be 0xe4416a83b70f9d)) (q (w 0x1f342de8b131456 0x2c1c3f04a6b9712 0xecc1c0867a960f 0x1f243e783b911ee) (w 0x1f4c32c87df14d6 0x110642a84410a1a 0x215658385bd0f91 0xfd420585950fb9)))) (q (q (q (w 0x1ea4280854709e2 0x5040a881490fae 0x1d9c0fe81f91722 0x16565c487cd0882) (w 0xe443e4835d0765 0x2e243e68b1314fe 0x11043b385950fa6 0x17b43f044418f9e)) (q (w 0x1f841718b0c8b2b 0x19c42bf821d051a 0x1f7c2ca86790c8e 0x1f4c2d487cf0cb2) (w 0x1f822cac44110aa 0x1f6c2dc87c9162e 0x11063e784410b2a 0x1f622cac21d12e5))) (q (q (w 0x11bc1f744418882 0x110622087e28fa7 0x2dba3eec14109f1 0x2daa42ac5a1090a) (w 0x632535c35d0cba 0x123c20c4a7f83de 0x1f40c94b078b3e 0xb541da416982d2)) (q (w 0x2c1e583886896d7 0x12bc5b7c5070ab9 0x11044bb87ca9703 0x1f6c4ed87e0970f) (w 0xe4458947db8b72 0xee41ac83b50f9a 0x1f6c51582d50f9e 0x7ec31986690fc6))))))) (q (q (q (q (q (q (w 0x7f65c3876703fa 0x1f3a3edc3630f9d 0x23da515c3910766 0x1f3c3ef83b9128a) (w 0x1f6c5158b130f9a 0x251628688fc8fb7 0x1d9c0fe87db0f91 0xaac2fe41fd970e)) (q (w 0x14344c847c988e6 0x64c049850e8fb7 0x192426c4991832e 0x2c4e1b183b29457) (w 0x2b2c2a485430df5 0x1f7c284855d0aae 0xcec0ac87a90fb2 0x7f43ea81fb03f2))) (q (q (w 0x24c0ca41f98fc6 0x7e60fc87668f53 0x2e1e2ab84870ab9 0x15445c4c66f0cf5) (w 0x155c56f855d090e 0x1f3c284865706b2 0x1f543f184dd0fb2 0x7e43e6876703fa)) (q (w 0x1f36335863283f3 0x2ce05983a903c9 0x74c3248a4f09b1 0x1e2c33d8903122e) (w 0x2e0418e80f50206 0x195c0fb81fb0fc2 0x1f540fc84410f96 0x7e63ec87e303fa)))) (q (q (q (w 0x1bea0fec663136d 0x122430946fb8fbe 0x18aa3c5c6230c56 0xee23e7c5f30956) (w 0x27943ec47df85aa 0x13524dbc1f90fae 0x1f5425c865709f6 0x7ec18e897701ea)) (q (w 0x1f2c0fc87d703ee 0x1d9c0fbc7d90882 0x12ac2ae41fb936e 0x15142a086fb0883) (w 0x7dc3b387d90a06 0x1f5c3f187e103f6 0x21943b841f783f2 0x7ee1e0871483f3))) (q (q (w 0x116237dc3c10e21 0xf042b144598782 0x14a628085288ac7 0x27ea05ec4fd0179) (w 0x16ac4fa47118b56 0x1d9e32e895e8e2b 0x135a3b8c65b1611 0x143442644d78caa)) (q (w 0x1f5633289088f97 0x215a0b4c35b02d1 0x16ac53947d78a0e 0x1f8632f8ac08fb3) (w 0x207a3f1c50115a5 0xd444dd481f88aa 0x215e2dd8a40909b 0x272432c6591445))))) (q (q (q (q (w 0x4fa04dc09b0016 0x169204ec139001a 0x28a209cc5a10c82 0x12f43f0413f8b5e) (w 0x169622f8aa88b43 0x19062d985b91151 0x1f862b082070ae5 0x19f4544864911ad)) (q (w 0x242609888d78cf6 0x18344afc0151585 0x9b413484330c52 0x11bc11285fd07e2) (w 0x1364194828d0072 0x19c433782a909aa 0x19f42f286490c96 0x195c098890d1512))) (q (q (w 0x17964ec8aee84db 0x24b64d6892d0ee9 0x16dc4bbc91b109d 0x26de3e481d2935b) (w 0x29bc49849d98cfa 0xc64158836d01b6 0x24ec19d825f063a 0x24c60fb823105f2)) (q (w 0x24c412f82930631 0xc72498c23105f2 0x5d417c89310036 0x98409f85d90662) (w 0x24c62b082310b5e 0xc724f2c4590c65 0x7dc57949fb841a 0x17d4177862a9447)))) (q (q (q (w 0x28a6337890c85df 0x1572520c46f0cf9 0x12bc2894a4f8962 0x164a554c5570ab2) (w 0xacc158896192c2 0x2b0e1fc85909583 0x209c44f813f0fe9 0x2b0e2b08ac295a7)) (q (w 0x1c92577c1510311 0x17d433e4725915a 0x12bc2838552915b 0x2c260a284e295e7) (w 0x4f6008800b0279 0x13840a283fd125d 0x1392497c1f709c6 0xc0419d4b8d87f2))) (q (q (w 0x1acc08a4b8f82aa 0x84208ac1f70d26 0x45c0cb46b38522 0x16dc43e4b9182c2) (w 0xd6c5ab4b93915e 0x1d3a5cac63d0c6a 0x1d74009800f002a 0x5540ad81148ebb)) (q (w 0xd5c1a24b9782a2 0x13ec5aa4b998746 0x2e7608588369737 0x13c25b1c30516c5) (w 0x269a5cfc04b009e 0x2da25d0c6610816 0x1c342014b6987ca 0x14dc29d89069747)))))) (q (q (q (q (q (w 0xbec3404ba583ee 0x12b4252800e8d03 0x23560fb88d4974f 0x22349c1f70d25) (w 0x7dc34b400983ee 0x1a860fb86a08d2f 0x1a7a34cc1f70d31 0x7dc371469f83ee)) (q (w 0x1b960fb86e48dc7 0x1a7236fc1f70dbd 0x7dc36d469d83ee 0xa160fb82848db7) (w 0xb6a483c1f7120d 0x7dc07b42db83ee 0x289e0fb8a2681ef 0x2dd2582c1f71609))) (q (q (w 0x172448c41f783ee 0x9142e2859e9233 0x81c3f94b758aca 0x2443a04ba99126) (w 0x15c423185ea8e83 0x2eae10385610fc2 0x19c41a5823f0519 0x1a925d6c63f0c96)) (q (w 0x4c3e84baf8d26 0x228e4518015001e 0x164a5d8c6a10895 0x5c427945938c62) (w 0x18aa5d9c4c10cca 0x81c18e4bb58bda 0x9dc0158272976f 0x248632589209773)))) (q (q (q (w 0x1e225ddc1e912d5 0x1e6a3c4c1ed03de 0xc6c5dec10b0206 0x2f06281855c977f) (w 0x6e25e1c2ab03a5 0xd220dcc0f10a4e 0x1944321816d06b2 0x2f1615283b48c87)) (q (w 0x13825e3c35f15b5 0x11625e4c53b07ee 0x2f2e1fc83fb03ee 0x255a47ac69711e9) (w 0x105c2d1495786a6 0x4525e6c661048e 0xf345d84bcf81b6 0x2d5e3318b5697a3))) (q (q (w 0xf94094850b09a5 0x134c01484388a17 0x4cc26c4bd387ca 0x54419c4bd58cbe) (w 0x19f445f4bd785f2 0x198c5ba45df8bbe 0x2f660278418917f 0x26d25edc20704c9)) (q (w 0x2bc41948b1b0ca2 0x100a4dac65f0256 0xcda5eec7130e12 0x25d25efc2f90462) (w 0x7b40c549758462 0x2f8e085818897c3 0xd225f2c23104c5 0x2e8a581c3471606))))) (q (q (q (q (w 0x2dc42be4ba38d42 0x4641e24be78afe 0xdc07283c497d3 0x14b4297871297d7) (w 0x2e6e25c8b9a97db 0x2fbe32b84b91631 0x2fc638884df0679 0x2fce14b829d0ae1)) (q (w 0x1ca3f0c3cf0fc1 0x56c2724baf975e 0x298c19b4bf587fe 0x2fc45bd4a638462) (w 0x50442f4bf18462 0x99242fc4e3099a 0x16c02b4bf780e2 0x2fe6103831880af))) (q (q (w 0x26aa5fdc0550835 0xe445eb4bfd8216 0x30061d183b497ff 0x300e2a384fb0aa9) (w 0x62224eca550939 0x15ca52ac14501f6 0x1c42602c20907ae 0x112a119c23307fe)) (q (w 0x1c421647118a76 0x1b7c1178698980f 0x5140a786a09813 0x303602c84189817) (w 0x2c52607c357076d 0xdd40d04c118086 0xdd61d18c0e8343 0xd3a607c0a903a5)))) (q (q (q (w 0x4bc4c14c138cc6 0x260e25a8626825f 0x3056031814f0311 0x10c60bc04904c5) (w 0x13943868c198806 0x306e03181850d42 0x138c2708047179d 0x8bc34b4c1d83f2)) (q (w 0x306460d870704c6 0x42407d84e308fa 0x306e56e8151162a 0x132a1bcc3790a41) (w 0x1562290c3d5151a 0x1b743194a8d895e 0x27d2141c5dd0506 0x1b762ec8a6104b2))) (q (q (w 0x29de49783fd14ed 0x2aa448b854915c9 0x1c4a572c5df1452 0x2434c828314ee) (w 0x1bac38f853094ef 0x30863918530983f 0x13942708c0b1622 0x13342678461077a)) (q (w 0x10ec25785109847 0x11142984511887a 0x2b8e0388ae2984b 0x1a842728063182d) (w 0x176c1414c179816 0x30a629a8aa8984f 0x1694555851b01ed 0x215c1e7894b07f6))))))))) (q (q (q (q (q (q (q (q (w 0x2ec207bc47d0212 0x8c409f8b8f0bb2 0x96453086e88b4b 0x2e8c2018b8f0e0e) (w 0xf3c1eb8c110b4a 0x133c5778b1108c2 0x2c5423e8add099a 0x2e8a56ec15109c6)) (q (w 0x3ec084847d01ee 0xd1416a8b4681ef 0x1f1c1a88a450746 0x1a425a3c8331096) (w 0x211a2c7c2630b1e 0x212455489170a92 0xe94456828c9857 0x30ac54083b51062))) (q (q (w 0x14cc3d74c2d8bbe 0x1f640ff8327185a 0x1cd42c782d514b6 0x29122c7c65905ee) (w 0x20fc53c8a81133a 0x163c3cf88270f7a 0x163e2b48181168e 0x14cc43283511855)) (q (w 0x7fc616453390ca 0x1f6440d87af105e 0x15a433e85e70a66 0x20fc5128a448a67) (w 0x14cc41387bd0eae 0x174421d45338bbe 0x291425882f30ba3 0x212c3b087c71426)))) (q (q (q (w 0x1ac29988a71066 0xdcc1b5858f00be 0x14b41e586330606 0x131c26684cf0a3a) (w 0x15a4189818109ba 0x138c0a581450282 0x1484270858907ea 0x15ca1b9c5190ac2)) (q (w 0x3d4264851d14be 0x18bc1bc83028a33 0xc4c32c85190f9a 0x29dc1b98185168e) (w 0x30142908c0b0d3e 0x5140a083130ac2 0xdce271814b029e 0x198c1bcc5c7157d))) (q (q (w 0x251c40d88431092 0x20c228cc5df0cb2 0xd44415882106f2 0x146448688650c7e) (w 0x177c32c84e107ea 0x198c1d18a4686f3 0x14ce334890c8a33 0x133c1e7856906f1)) (q (w 0x12c42ac437986e6 0x212c28c87c68b1f 0xde428cc8b71066 0xdcc271814b0282) (w 0x994157823c86f3 0x3d4544499d84c2 0x1a5c368899d03fe 0xde40c281450212))))) (q (q (q (q (w 0x1464271814f06e6 0x138c0a0814b06e6 0x2cac25885d086e7 0xde64d7874d107e) (w 0x29e45408035026d 0x1d2c2c78826806b 0x6f401a81379042 0xd626383790a62)) (q (w 0x21fc3b0858f114d 0x1b74370871d006a 0x17c03583f508fa 0x3640a28a5509ca) (w 0x133c58883cb14ee 0x15a41898181099a 0x8cc2c483730a6a 0x15842908c0515c6))) (q (q (w 0x3ec29b8a76806b 0x8cc6028521006a 0xd61b983130ac2 0x308c38e847d0dc1) (w 0x133c2308b110a62 0x18c0c44379899a 0x1b7660586a10ba3 0x1c1c27280070805)) (q (w 0x112c3748c0b0dba 0x2c44422874b8a76 0x295626684cf08c2 0x298441681ff1501) (w 0x11845888a550e96 0x133c1eb83cf099a 0x295445e874a94ab 0x2c4423083cf07ae)))) (q (q (q (w 0x9823a5c4cd099e 0x18c27280498092 0x6144ce4a55829e 0x3dc34b84e50da2) (w 0x297e07d810914aa 0x1d32528c65914a1 0x29444254a778b1e 0x297c0ff80f50302)) (q (w 0x2b8e1b980350e96 0x7fc5448a751065 0x2b8c3a58a5f01ea 0xc9201ac373006a) (w 0x133c2b980f503fe 0xef41e0883506a2 0x1a3c09f437382ea 0xf060a884e317e2))) (q (q (w 0x80c15885211749 0xcf431882ff04c6 0x8bc5be806314aa 0x2c5456e83c101ee) (w 0xcf2158c15109c6 0x306c11782d5149a 0x211409f83cf01ee 0x138c15885d91556)) (q (w 0xd40a88b1515ba 0x24343ff403586e6 0x1eac1d18a470c7e 0x15a443287fe81ef) (w 0xd43f487e706a2 0x7b40d080e08563 0x1d4517830103de 0x112c35d86a90d42)))))) (q (q (q (q (q (w 0x11841e783d71822 0x133c4688aef1622 0x138c58a847d099a 0x2aa44ec41a182a2) (w 0x14d426e87f506e7 0x3d4082878d0ffe 0x138c3f587fb0342 0x131c0c0856902a2)) (q (w 0x35a01ac0350562 0xc0a06bc72b00f6 0x18cc158c21104fa 0x1b44365851d133a) (w 0x116403883f7160a 0x302c51186970d3e 0xefc0a7814502a2 0x2ed21e0c46109c2))) (q (q (w 0x309c1e045218b96 0x53c0a281510012 0x19f21e0c4e1077e 0x8f235dc84113ee) (w 0x1acc108826304f6 0x1aec425423d933a 0x20c24fbc0350e97 0x19f454888290bda)) (q (w 0x9452fc26505aa 0x5441fc8a23003a 0xefc271814f028a 0x1334267846109c2) (w 0x159431f85a294eb 0x208441585c3121a 0x8a416a8a911052 0x74012826104ca)))) (q (q (q (w 0xc4c53a83c107a2 0x13841fa84e302a2 0x288a53ac4cd099e 0x53c0a283c107f2) (w 0xf0623084e1077e 0x20cc3e383511415 0x2b7636c899c9417 0x29d41e0801d168d)) (q (w 0x50418984cd099e 0x29d6271814b02a2 0x237c063882f0769 0xa3c13d8307015e) (w 0x1acc1088299065a 0x1ebc32c831303fe 0x1ab452f85df14f2 0x1a7c365823d07fa))) (q (q (w 0xc4c1df86970da2 0x60c0c28b4709c2 0x27dc53a80f50212 0x5440a2814f0296) (w 0x31e01a84e30282 0x309c54b847b0895 0xef460580091446 0x60e26f814502a2)) (q (w 0x211414cc53b0dc1 0x20e2417c5310e3a 0x20bc0f7883f14ee 0x29c41e883bd0a6a) (w 0x2c4460a84610306 0x13341898035099e 0xa6438e482f818e 0xb545488531105a))))) (q (q (q (q (w 0x2a4409b429984ca 0xb54417829903de 0x740128a7104ca 0xc4c0a8818307a2) (w 0x31c5888535006a 0x133c23083bd182a 0x163c3ad4137899a 0x1ac49a88791142)) (q (w 0x62423e807100ce 0xef4230813709ca 0xd426684cf1622 0x14c209bc0c70a6a) (w 0x3ec349871d020a 0xa6628d814f0212 0x1cac14680b30151 0xc415381a5034e))) (q (q (w 0x212c0e98a51039a 0x177c40d87b10f26 0x60414c845b0167 0x41407a80c70a6a) (w 0x54409b814b0282 0x53c29b81828533 0x604059482f8626 0x52c0a080f50a6a)) (q (w 0x132c417845b02a2 0x41406380350532 0x2daa14cc1370212 0x7fc10e826511be) (w 0x29e454488290f5e 0xd414c85df168e 0x52c0a8814101ea 0x20d214cc137030a)))) (q (q (q (w 0xa6442e865d16ce 0x295214cc137006a 0x1b3460b86a10d66 0x294410f872a905f) (w 0x2cc425816f02e6 0x1ec4059c44b08b6 0x60442088451036 0x20bc08280f50a6a)) (q (w 0xd408480fb169e 0xa64272847d0626 0x5be09b80c70a36 0x211c258881f01ad) (w 0x6a4054872b051a 0x87c10e83070612 0x294419481cd03a6 0x20fc42588390cba))) (q (q (w 0x177c42087b10f26 0x116c22f8c0701af 0xd9c264810501ea 0x4dc0c0816f0662) (w 0x1c8c0828531006a 0x3ec14c8b4f105e 0xc4c01a81370212 0x31c29f80c70a36)) (q (w 0x14d429b80b282df 0x2ce40d87b1108a 0x1a7c36886cb0479 0x604059481f8d2e) (w 0x139423e810501ea 0xa645a7882f018e 0xc4c09b810901f6 0x35a059c0351082))))))) (q (q (q (q (q (q (w 0x14dc225845b079a 0x2cc1988367108a 0x11f408280f50302 0x2d3c41780c709ca) (w 0x4dc08480fb0532 0x5bc2658313006a 0x35e1e68ba28167 0x8c45f286b304c1)) (q (w 0x1a7c5d186cb02df 0x31c29f80b290bb 0x22741b988b08167 0x2ddc39e49f78f42) (w 0x177c0e681a50ab2 0x20cc5448a29043e 0x1ebc3c888271042 0x131c4fb865d14ba))) (q (q (w 0x294629a818109ba 0x25be5be896f14a9 0xcf419d868f0b25 0x19744b78ba30462) (w 0x13742638a5113ee 0x139423e85350302 0x117c6104593969e 0x132428d8593180e)) (q (w 0x2d3c417810501ea 0x25be189810901f6 0x22ac45e89031171 0xf3429b844b13ef) (w 0x3d44b784cb0b26 0x20bc272847d020a 0xc4c08480fb169e 0x20be2aa88a08b27)))) (q (q (q (w 0x25be13086b304c5 0xa64059853f0b25 0x2ce01a80c7026e 0x31e00e84231445) (w 0x11f400e84231269 0x77a09bc4e50312 0xafc029828d034e 0x29141a287671602)) (q (w 0x1eac1a88a5d0746 0x5040a8814b0fce 0x4da0efc5df0cba 0x133c23084e31622) (w 0x3dc3f34299899a 0xa640a081510296 0xd43fd87eb0fd2 0x77c3f440f78166))) (q (q (w 0x4143c680350fee 0x1ff201ac0b301ee 0x1fd426387ff15ca 0x60426e853f0f56) (w 0xd6059803509c6 0xc7c17d8bf3071d 0x15843198803040e 0x14c4222851d1746)) (q (w 0x2ce1df869f0de6 0x133c230814f079e 0xefc36e8723099a 0x6f4271814509c2) (w 0x77e15c826281ef 0x1a4207bc0f70e95 0xbdc31783490722 0x11fc42189690cc6))))) (q (q (q (q (w 0x206c225892f040e 0x13841df88451006 0x5440a080b30a5a 0x1c8c0a784cd08c2) (w 0x51427083bf0dba 0x2ce26783cf09c6 0xefc29688451609 0x288c3c984e107ee)) (q (w 0x53c0a280f70166 0x118427083bf09c6 0x1bc2059c4cd099e 0xa4c07bc38f050a) (w 0x200c4b4831f05f6 0x71418f4285908a 0x133440182850b27 0x29c41308265055e))) (q (q (w 0x133c059801d004a 0x2cc08588028167 0x2ce0c0803506d2 0xc0c40b836b154d) (w 0x2e8c1da85610c66 0x1a7c29884450a3a 0x177c40083a3077e 0x1ec00a87ec850b)) (q (w 0x171c21d87cf010e 0x15642a1881705e6 0x6340f787490962 0x1ee2ef88130796) (w 0x12c421d85c7102d 0x1ec02f806b0e92 0x24bc225881308ee 0x20644a982850a5a)))) (q (q (q (w 0x54440a87ad101e 0x302c39183f50296 0xefc2718145029e 0x133423083cb09c2) (w 0x1ee26783cf0ad2 0x21e18f829d0bd5 0x1cd403d8b9d040e 0x138c27083bf1816)) (q (w 0x1ee26684cf08c2 0xb5c13182b70195 0x147431982fb0dc6 0x14c404f81f30892) (w 0x17641cd8690813f 0x2c1434085dd0502 0x80404f852d038a 0x10841fb81fb133a))) (q (q (w 0x31c511818d07f2 0x52c0a8807b0782 0x1afc60587230d3e 0x1aac34b86f90da2) (w 0x13841df81450d26 0x133c23084e3029e 0x2a9c4ec407b899a 0x7340d388d90ad2)) (q (w 0xe8c40c867d076a 0x25342ef87ad1002 0x54403d80f50216 0x1eb203dc4e30296) (w 0x14c204fc8011802 0x1bcc34e87190892 0x714149838f0dda 0x27c4b4831f05f6)))))) (q (q (q (q (q (w 0x98413282af05aa 0x13342678461004a 0x1ec084806714e2 0x138c0a8814b0166) (w 0x60c09b407b806a 0x2ce1de8c15102a 0x17742ed82fd0c65 0x13940c48299018e)) (q (w 0x20546058710826f 0x11ec417844a8307 0x107c54b85130932 0x51426f8c0b1446) (w 0x305429a818109ba 0x131c0598137077a 0x11841de8b11182a 0x1d22059c4cd099e))) (q (q (w 0x60c0c4806b0b1e 0x2c4429a880f12a6 0x13342678461077a 0x1c4209bc0b30ad2) (w 0x175c4b482fd0dba 0x2c4409b8b9d040e 0x13342678461077a 0x2ce03d80350166)) (q (w 0x131c2b483731031 0x3d429a818109ba 0x4de085880f129a 0x127c258800f0151) (w 0xaac2fc866f0a26 0x19ec2ac81d30aae 0x60e2ef867d0caa 0x3d44a688111032)))) (q (q (q (w 0x4dc26384dd0a6a 0x42c407818100f6 0x200a059c0350166 0x29c40eb8aef013e) (w 0x99416a818900f6 0xd408484cf004a 0x2e9204fc0b300ce 0x16444ce4137908a)) (q (w 0x241c36d84830da2 0xa061308265055e 0x16441d18c131165 0xa042ec882d0f86) (w 0x18c417d8293026e 0x27c4b4831f05ee 0x9841328229055e 0x1184012814109be))) (q (q (w 0x2c44577818903ae 0x19c53884cd099e 0x2cc00280010212 0xfdc225400580f6) (w 0x53c0a28c0b1446 0x143f4407b877e 0x1ff45578aa6813f 0x158431983b505ee)) (q (w 0x14b45d1878d0ffe 0x13343f584450a3a 0xe8c0a7814509c2 0x1eac0a887e7013e) (w 0xf3c1eb84e30296 0x143f2810b099e 0x12ca059c5df006a 0x7bc3a387fd0b8e))))) (q (q (q (q (w 0x4de2ef83cf0fde 0x1ff40ebc5c70a21 0x14c409b818d00be 0x2cc49787f90ffe) (w 0xf2c3fd84dd098e 0x13841fa84cd08c2 0x53c04f814b0f56 0x302c39183cf0fde)) (q (w 0x1f9408584cf07ae 0x1fac0c0803509c6 0x17b425b40b3800a 0x30c2ae8b870826) (w 0x7cc3ff85130cfa 0x288c29686bf083e 0x1374263807b0d2e 0x11843fd87eb0302))) (q (q (w 0x1fd40a5814f028a 0x253c1a7407b8fee 0x19ec1da863f1222 0x1ffc061c5df0caa) (w 0x1ec012896905ee 0x2cc06387f7031a 0x1f9c3d5809f0746 0x5440a2814f0296)) (q (w 0x1fac27184e10282 0x42c26684cf08c2 0x1ee00280350fca 0x10c03a81ef06f1) (w 0x302c2728189030e 0x118429d844b0d52 0xf3c1eb8b11099a 0x1fac03ac10b099e)))) (q (q (q (w 0x1401a87e50ff6 0x14c1a740b380f6 0x1fe40d286630e42 0x18c40e282390f1a) (w 0x25fc4b4831f05ee 0x302c00c801d004a 0x50408587eb0db2 0x1eac0a887e7029e)) (q (w 0x7840f287110296 0x137c3f387ab0746 0xa640a081510296 0x14d4588809f0166) (w 0x11843fd87eb00f6 0x1f9408584cd099e 0x1caa01ac035000a 0x206c1aa8adb1692))) (q (q (w 0x212203dc0d902aa 0x20fc41c809f928a 0x1dbc09bc3cf0167 0x10da0a2c4cf006a) (w 0x1b8a0f9c5c7095e 0x18cc101860505fe 0x8e62b087d9027e 0x11dc3c185f30f09)) (q (w 0x55434f82391746 0x19bc1a885e70eda 0x2434432867d0cd2 0x11c0fc876b0f0e) (w 0x1fc39642398ad2 0x65c0cd811700ff 0x2194509850d178e 0x2194453428186be)))))))) (q (q (q (q (q (q (q (w 0x138c0a0835f0502 0x251440b42858ad2 0xa144078953053b 0x138427180350472) (w 0xa161e783d70ad2 0xade1af8123143d 0x51626782850289 0x2414185a51745)) (q (w 0x11242ed863301be 0xf3c0a285dd088e 0x118401a81f907ae 0x138402384cd099e) (w 0x1b4c11e414589c6 0xa0e37087130d8a 0x1b6435081550479 0x1e12181c44b0d9a))) (q (q (w 0x1df43c383699206 0x20e4477807a86f3 0xd54493407b9446 0xccc4b743c18246) (w 0x116436584218c66 0x206c0aa86a10d3e 0x147429687930782 0x108c1fc83031006)) (q (w 0x200c425807b07ee 0x8f203dc04708c2 0x158c22c86c50db2 0x138c0fc807a8607) (w 0xf44059407b89c2 0x1474141407b80f6 0x207c06f83030c66 0x1b2c28e84208507)))) (q (q (q (w 0x2b7422c430388b2 0x7ea210c2610b1a 0x147420186330e16 0x941304447888a) (w 0x31c1fc82311446 0xf441fb8bb08893 0x23e286808e8b1f 0xde4266807b099d)) (q (w 0x25ba03dc035028a 0x1c1431986cd0b1a 0x24d41ed80df0a3a 0x175e02384611446) (w 0x20222ecc35f0761 0x17ae407829d853a 0x147434883910bb2 0x18be1af83b88bb3))) (q (q (w 0x9413282d50bd6 0xfe427185d70d03 0xe6a2ebc4e107fa 0x97c108827d04f6) (w 0x162c2ec869105aa 0x18cc37b86cd0b1a 0x54c28e86fd0e0a 0x31c49a83db01be)) (q (w 0xfe41fe85d7003a 0x138c270804708c2 0x1b3c366823c8423 0x1a041ed86fd0e0a) (w 0xf441fb828284fb 0x9f6023846104fa 0x66a141c90d0a31 0x2024400850d06b2))))) (q (q (q (q (w 0x18cc3348283101e 0x37c0a986fd0ac6 0x7421180c707b6 0x504108827d00be) (w 0x138c270804708c2 0x229c4a288c08423 0x1a44334890d10fe 0xccc2238bdd08fe)) (q (w 0x288c0128261066a 0x11c0aa8449018e 0x1a7c181427d88c2 0x31c1e8858f0d42) (w 0x118402381550892 0xa0c13e85ea8507 0x7e427184e10422 0x133c01a837900f6))) (q (q (w 0x245203dc145099a 0x84619383b30ce2 0xd7c45e890d0772 0x18cc32e82f7108a) (w 0x176c3c088151156 0xd40a2807b0bba 0xf0440d407b8bbe 0x241a0a2c84b0f26)) (q (w 0x18ca13ec3fd045a 0x240c452428386e2 0x5160a2876e8607 0x168a163c5df058d) (w 0xe841464379849e 0xe6e2ef8349073a 0x19f454485e7147d 0x14b42978bb08783)))) (q (q (q (w 0x89454443fd821e 0xff460e80191206 0x22b404f883907ee 0x20fc3b7884b1092) (w 0x3d401a81f9108a 0x138c270804701b6 0x158e00d8a9c888f 0x162e00d802104c9)) (q (w 0x175e3c383551065 0x1ca223c44700f5 0x176c3194073819a 0xf043be45d98bba) (w 0xd7c4e645db86d2 0x1b444ce45db8bb6 0x17ae32e8a5c8bbb 0x3d43d38833056e))) (q (q (w 0xd4189807b0f0e 0xadc4d183ae8d03 0xcc43d38a0f064a 0x176c3c3835f0d02) (w 0xd460e858b05aa 0x138c03d84c901ea 0x1a062ef8313088e 0x176e26480f50bb5)) (q (w 0x65c1fb850d10fd 0x1e1c45e835f07fa 0x11c34085db114e 0x111c0a080db09c2) (w 0x3d401a81f909c6 0x1a8a223c31300f6 0x176e32c881b06aa 0x1a062b4809f128d)))))) (q (q (q (q (q (w 0x17c21188ef10bd 0x163a354c4e10996 0x11641e686330cd6 0x98411880b30666) (w 0x1a8426581370d66 0x1384023869f0d96 0x2ce354884509c6 0x111433586070d21)) (q (w 0x163c09b83da888b 0x36c3b786a10e0a 0x7e422384cb0046 0x1ec27184e1008e) (w 0x4de42280350626 0x111409b844301ad 0x98c5f2822b066a 0x1a8439c86a90166))) (q (q (w 0x1384023876f0bb6 0x111c265802303f2 0x1ec07a84e301b6 0x2ce42580350626) (w 0x35e53c8b390ed9 0xda43be894b0471 0x132c01184e109c6 0x2cc189807b088e)) (q (w 0x1b7a09bc0350f02 0x2634132423985ae 0xc940ff862f05aa 0x1ec07a813706be) (w 0x2cc27181410626 0x26741fc887e826f 0x284a12bc25705af 0x17c12b896f0ad2)))) (q (q (q (w 0x5040cb81930a1a 0x138c27080470996 0x2d645094257914e 0x17c13281ff141e) (w 0x5040cb81930a1a 0x75412b88a706be 0x1b44265831311ea 0xd7c34f86cb0d2e)) (q (w 0x138c27080470f0e 0xcd422241d583f2 0xfe44b7858f0456 0x1a8439c83cf079a) (w 0x1384023869f0d96 0x17c43f825789c6 0x5040cb81930a1a 0x229c45e84cb09c6))) (q (q (w 0x4dc3c3835f03aa 0x36c26580230166 0x3d401a81f909c6 0x2ce223831300f6) (w 0x200a09bc0350edd 0xa4c18f41d58166 0x7fc2c244478402 0x108c1fc85ed133a)) (q (w 0x1aa61e58839135e 0x2eac02f829504c9 0x10e44218207106e 0x143425781f307b6) (w 0xfd442486a9083e 0x133426784610796 0x1b4435087350e0a 0x138c27080470d2e))))) (q (q (q (q (w 0x81c35d429583f2 0xa5614a82fd063a 0x163c13f83930889 0x1ce451184490b0e) (w 0x23fc35082070402 0x138402382f902aa 0x1334267846109c6 0x112414a883e8893)) (q (w 0x1aea14ac84503f2 0xa56267829507ae 0x20e44d689031081 0x1aa6264809f1092) (w 0x27c4248903128d 0x27e14a86a90996 0xf342c78bcb0f99 0x20fa14ac101079e))) (q (q (w 0xd409b81d5013e 0x8c1e7881e813f 0x30743ef858a826f 0xfe409b84cb07fa) (w 0x143402f880907ee 0x20041ac81970326 0x1384023814103f2 0x36c07a88150ed6)) (q (w 0x11fc30341d589c6 0x19b419b86910462 0x9fe13f839305fe 0x10da142c8150509) (w 0x181e28684af0b96 0x95e270842304ad 0x110c42f805f10b9 0x95c40483db0a1a)))) (q (q (q (w 0x8c3508705050a 0x138402381f90992 0x75427180db102a 0x27c03d880f0ed6) (w 0xa7212bc0350166 0x7e45e783fd07ee 0x20543b584e1008e 0x237a142c4e301b6)) (q (w 0xb5433e83b51786 0xa14087858b0f1e 0x2bb43d682570996 0x1ec40780f503aa) (w 0x177c04f80b3006a 0x81c043883680f7 0x21c481877c810f 0x7e435087350f0a))) (q (q (w 0x118427184e1008e 0x2a1a0eac4cd099e 0x1df412bc0c30caa 0xc743b282070746) (w 0xa160a082fd02a6 0x7541eb83690ef9 0x133c271876d050a 0xa16102844883ab)) (q (w 0x7e40ea829d91fe 0x17c0eb41d58f02 0x27643ba877f133a 0x15a4103894b0fb2) (w 0x15d41e584c9098e 0x3d41b4877d040e 0x40408986970da2 0x1d8c33e85e703f2))))))) (q (q (q (q (q (q (w 0x237c1d941d78222 0xcc457683650eca 0x1d8c33e8bc303ae 0x13740ea80f50222) (w 0x138402383f5006a 0x77a0eac5df09c6 0x1b7c1cc86910566 0x1474100863305f6)) (q (w 0xfe42c7899d08b2 0x11840438a23018e 0x1cd434c84cd099e 0x11c34b86d10d42) (w 0x22e20ebc4e309c2 0x177c41683591376 0x7e40eb88f483bf 0x75e27184e1008e))) (q (q (w 0x177c4148b53115d 0x192c1ac839a8567 0x17ec33d88310c7e 0x19f415986551206) (w 0xe661ac8ade86d3 0xbf418e820706d1 0x77c271814103ae 0x77c1eb836883bf)) (q (w 0x77e26784e30282 0xbe447f85d90509 0x25520efc1f903be 0x64c0ca83590a1a) (w 0x99452d87d8850b 0xf54142805f133a 0x81c4bb85690e6a 0x44c34b86d106d2)))) (q (q (q (w 0x11c07a81f70202 0xa16271814109c2 0xda621183f91339 0xa160fc828503bd) (w 0x33613280cd175d 0xa6e0fc82930536 0xe3c1c9866d0d21 0x2e8c23f84810536)) (q (w 0x7e434c86ef16fe 0xe6c1e789ac8737 0xbe410389310632 0x80414d83188893) (w 0xe541c986df015e 0x110c22e8ba317be 0x7dc382829507b6 0x40408986990d5e))) (q (q (w 0x11fe17c85d903f2 0x162e17c82010b0d 0x17f43ac88df1579 0x19a433d86550f7e) (w 0x14c4319806f08b6 0x8c422284590736 0xa4c132825f066a 0xe3c33e828f04f6)) (q (w 0x132c13f858b0632 0x7c42ec844908fe 0x1bbc1428aed05f2 0x1c3439187390d82) (w 0x44c08081f70d32 0x7e40ea81df0222 0x138402380b3006a 0x177c03d809f09c6))))) (q (q (q (q (w 0xc7417e81d683ab 0x77e267820707ae 0x22840ef83031139 0x77e45081f9053a) (w 0x209c1ac89bb1149 0x162a142c5df0ef6 0x107c287428f840e 0x17c11881950736)) (q (w 0xe3c149826504be 0x9fc0f8828f0632 0x1bbc1428aed05f2 0x1a6438687390d82) (w 0x444089810103ee 0x22843bd81df01ea 0x131c04f807b03aa 0x50401a81f909ba))) (q (q (w 0x1ee27184e1008e 0x27e03d80b31031 0x1e1c41983990f8d 0x14b41c740b382a6) (w 0x1b4c376899d04fa 0xabc22386df0d3a 0xc7c130826505f6 0x11c102801d063a)) (q (w 0x133c23084e309c2 0x2cc0eb4153899a 0x138c0fc884b02a6 0x19ac38940b3917a) (w 0x132c216863308be 0x21fc1fb82951796 0x65c0c9850d00be 0x229c3c3883306b2)))) (q (q (q (w 0x44c080869901ea 0x504103831503f2 0x2cc4258047117a 0xb5a0a9c4e309c2) (w 0x65c0c9850d00be 0x229c3c3883306b2 0x1a5c368884b02a6 0x2cc07a81130202)) (q (w 0x1384023814103f2 0x2c402e40b389c6 0x74c0d280a10e5a 0xe6c0378761039a) (w 0x97c02f82290462 0x7c41c7829304ca 0xa3c18c87c70f4e 0x1ce436086ef04fe))) (q (q (w 0x44c0fb86990e1a 0x55414e80f50222 0x22f40598aed05f2 0xfd4023807b013e) (w 0x7e4271814109c2 0x514401407b806a 0x1c041fb83da813f 0x14c438e871f0dc2)) (q (w 0x1c3c0fd40a188c2 0x22ba059c3f707f2 0x22743be8875128a 0x12c4286855c828b) (w 0x1d7c43e8785114a 0x7561ac819682a7 0x9820ebc2d90471 0x1b7c0eb82af175e)))))) (q (w 0x20e20efc1f90d32 0x1dbc42488410c0e 0x21344574239907e 0x9fe2ef88111052) (w 0x4de1fc8423026d 0x20e442188ef03e5 0xa1641f876f1092 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,6198574430962116272153),(4,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(19,972863841443692677),(22,586853704731496090487578239174),(26,756661917842055193),(36,3837242545447534395399),(40,62266801009150399167463567),(43,9076770979996205637767),(57,359351473208921209955036354238706356371460),(58,2150185510590211043912462387970073),(61,6198574434810541547561),(63,9298064320797154025604),(67,110016086962603933848379412),(71,8301940140817106763921),(77,900812294652559497),(78,954862087519273109),(79,864720818758975512),(80,17614299415394551831093160898097020932),(86,887303695062114436),(89,2150183035919168982243682177048642),(94,125908511531209),(97,76473007568710248244330646),(99,247610980067397176060280905734),(102,77829347495699242771270031890880484896749430591504388),(105,8892267488468435869836),(107,9334921795540850491416),(121,7748447747163028619411),(123,3910984495092619116572),(138,163423802254450952530827460612),(144,279253417023758361),(146,1139528917520195737),(151,1031443076219117701),(155,9500730840775140449233160685246802386970277462022),(156,1071984270166769830),(158,954862087519248519),(159,495452590638030889),(162,125351037042712),(169,131946227367952),(180,824251650810216583),(183,5922721126927988574507789111590916),(186,1491011),(190,963857191877664901),(193,5132016674272133993003055519563924),(208,2150185508172285532132468093820948),(209,1270082716897075218),(213,1126021967331434643),(220,116010960257179),(234,7969862735186191630484),(235,14610298719827592028177),(239,1182081064950990600054872032084091945642672132),(249,72846304040972138493558980),(251,15089819494550180372486),(252,548888),(253,222108194734179),(254,8781695141208258961583),(263,10773348923201055662084),(264,5132071149376702820171424963379377),(281,463926292795170823),(283,463901001544548359),(284,7305793464275774799896),(285,10847144907794660253702),(286,400220582430492951235215441899464352120836),(299,9335083931727325225110),(309,9002826357370692731017),(310,1139536064345972893),(318,144296839210555928168030771995941166981159),(319,1026926824623882292),(320,4624946520987608552233078541164613),(321,53880163885106),(322,7305793464275909017624),(327,17613609726801645568886776846857846788),(330,144294180653117646485695560117057491214342),(332,262473514684107295087332081684),(333,9500652770470268142757704431429170540243304103940),(344,8194816467083355486296141260275716),(345,1026926828181028918),(347,8412584591856715931801),(349,30239925592079),(355,76473819184913246393303190),(360,131401304367238),(365,3910970979345934680080),(370,1067478469435760772),(375,9335137996364538290321),(400,837771247731761301),(402,101167217803412),(407,1139516820946329748),(418,855785096552431766),(422,8523251547150365401238),(436,48851238431118070454551571324933013510),(441,5132014198392055422242505721315476),(442,869295345208991903),(444,74357498236005667501957255),(445,7932955736791659724950),(460,106115154305177),(477,67076786413621),(480,9334867734200427782212),(481,108311694327940),(482,109411205955716),(483,116008275722372),(484,15436906723),(492,11953868503918762827780),(493,11953940561512800755716),(494,11953940565911115702276),(502,1026937276964864197),(503,954875284611965060),(504,1026932878649892996),(505,1026937276964839556),(510,2150165700526935801809428260470790),(512,12027664488512367419398),(513,12027736546106405347334),(514,12027736550504854511622),(521,139103322177741),(524,963883583378350214),(525,1035941177416278150),(526,1035945575865442438),(528,2109618216711164516482955071258630),(531,609133602681357536394053042308),(543,574473094970082798742581878982),(544,132506252411085),(549,15053020595190753755202),(551,112709740839044),(553,113809252466820),(555,120406322233476),(556,224307217989731),(575,77831174540027360670881893780266845785652294668427270),(590,32039854998555396720312336),(601,626470506293155372630224920721),(610,981902380739747986),(617,118761551593620),(619,139104396026043),(621,34088551882774),(632,999917878962077846),(635,1013428127551529110),(645,117111478493317),(648,4888635183343634662821144357437576),(652,9297974247152385703966),(655,8523368657784919367830),(656,9335137994715271078064),(660,1013428127148531847),(665,16980025467),(689,468396903785209861),(691,131957436039342),(700,1049447026616762533),(704,1062977070777794724),(706,1139540463466348708),(707,144296340263207871467024375518977994047492),(711,144294679154210597108698960016868626284550),(713,3431333108283651366932),(714,9335097462319832539309),(716,8892393620047616409767),(720,118761551470739),(722,140213118500505720982149428001397092171780),(744,184661330094096391),(747,1135008823070081048),(748,876594),(749,9334917291941559435318),(750,970576426634427123838486642694),(751,235),(752,131957435981998),(753,1098979476296319109),(754,126457260343401),(757,1031430429822328980),(766,1080994217999302828),(767,1135039063399170220),(768,1135037413527748780),(771,72846230253987597116801177),(776,100067639189659),(777,131407076245678),(791,106115020226713),(800,126459138875433),(801,7933050317332106633369),(806,609136625549340423124380074134),(826,138555311210682),(830,2072812),(832,8301899608417171578949),(841,1751936540138848260),(842,30239120154649),(843,1769950938648330244),(844,1787965337157812228),(845,106115221545127),(847,1823994134176776196),(848,1842008532686258180),(849,1098979476430561428),(851,3252489),(856,3350799),(857,10773348927599706152964),(865,3350817),(867,3219749),(868,3252517),(870,3350821),(871,3186983),(874,3285287),(877,1769972931565568044),(879,1783483730447679532),(880,14352044320389790793794),(881,1819512527466643500),(882,1842030525603495980),(883,3984965149810598518789),(884,14499618272979467206722),(885,14794766178158820032578),(890,3350845),(893,218259904036963),(895,3252549),(897,3318085),(900,3252551),(901,3318087),(903,14942340130748496445506),(904,123314344738327250707513410),(905,14610298737421724516418),(906,60480052568102),(907,1139511872942645421),(912,756685010740740136),(914,1026940575633997924),(915,900800198816596040),(916,954843394345042004),(917,105562915258500),(918,138548264091780),(923,131951194325124),(925,963850593599782998),(926,819735405523927094),(927,1035908187637710950),(928,7416352309540343185424),(935,657604719426961424),(942,981897982155816976),(952,1031448024021876937),(953,684627416702812184),(961,981897982155882520),(964,711654505246302225),(965,8892393620598848618670),(970,70126220906302428560302276),(971,70730683699002957085638806),(980,7969898756286629200020),(985,30240126787609),(986,711649014467035166),(996,131957302001805),(997,8892362091551219982469),(998,6577414194),(999,9335137996365679403184),(1000,123155101302916),(1001,1067469673342738564),(1002,7932928714643804070023),(1003,9335065928324669931654),(1004,59380540940324),(1005,8301940157860812103828),(1006,9076798001593970114583),(1007,12953518129),(1008,31435871794169839217975337),(1009,123709488226505),(1014,810728206269186100),(1027,9335137989218249908424),(1038,9335151509362980856004),(1051,3984965149811403989012),(1059,119860593524928),(1062,1085496166010249397),(1063,3984965149812410720297),(1065,132506252411025),(1066,589329584920792349826102902918),(1067,3726625152843020312601),(1069,125357748199465),(1072,1031430429688012948),(1073,8560329705973257527462),(1074,1139536062399815848),(1075,7969898764532966408327),(1076,8560329705973257527465),(1078,139102718173332),(1085,900826033178263568),(1093,981901280825409620),(1099,981902380337037398),(1105,123159933731020),(1110,16980517037),(1117,131956026753228),(1119,1071983720276615337),(1121,56631157776457),(1122,47832447229983),(1123,108313439240333),(1124,382838957366747161),(1125,9002880402216092672153),(1126,382835107532316694),(1127,1071984270166614182),(1128,391843406298685460),(1129,72846082639502610793832584),(1130,17282012711237326575327518455906025508),(1131,9335151505514488570004),(1132,130304208306228),(1133,130306355789908),(1134,101715093651496),(1135,1053948428495978655),(1136,495453140528439366),(1137,1085491220154351817),(1138,119307279974472),(1139,101715093667880),(1140,101708449775640),(1141,101716972601368),(1142,9002984002601856114889),(1143,119309897769032),(1144,15101263953),(1145,125359358812263),(1146,163424406791147737239764647940),(1147,1053948428160475305),(1148,972894631259349140),(1149,132504104665257),(1150,132506252411081),(1151,30240126828564),(1152,139105000128621),(1153,16980517093),(1154,139104663273524),(1156,9335151505514488570013),(1157,1085473625820561577),(1158,16980590773),(1159,1099002018566676628),(1160,1139544861848248494),(1161,1139529467276443796),(1163,16980517069),(1164,8892402627246200119465),(1165,2072685),(1166,8302007728899599098006),(1167,1139534415481462938),(1168,16980476083),(1169,9335137996364538290345),(1170,7932928714643804045462),(1172,1040445326731427912),(1173,74357940935341590908985522),(1174,900803498021822473),(1176,3800484172986658922532),(1177,32989040255012),(1178,2150183033198643116711202311913476),(1179,1139531116677685405),(1180,76473561146694288360972484),(1181,34088551882790),(1182,75566866777478066511241399),(1183,3837377660034230853670),(1184,8486403092793753395252),(1185,76473634987712128990462130),(1186,132506252288153),(1187,1026930679088848965),(1188,833265998501306502),(1189,55531511914569),(1190,810733700538114069),(1191,12953444519),(1192,3726571104149598183449),(1193,8412616116498780954676),(1194,8412616117598292582454),(1195,1098978926540431524),(1196,40546200527283798821560506453423612054),(1197,8634116660276118233255),(1198,382836208453320729),(1199,8634058124478226407589),(1200,4058752127206357917734),(1201,8523296573793340145704),(1202,3837251568591855493145),(1203,7379400237759766667285),(1204,382835108740366361),(1205,3136194219649335025689),(1206,968391031027835033),(1207,722988418703555085364703068164),(1208,756683907134595081),(1209,9335097462319832473764),(1210,3800308532600386084889),(1212,1126004372998119578),(1213,30240126844950),(1214,8560320698775009263749),(1215,238708374114467845),(1216,7674638263315883761806),(1217,8892402629996791070865),(1218,1040437078246473768),(1219,120407194837140),(1220,9076811516241478590614),(1221,9076897086833086128283),(1223,113260906021007),(1224,554661822953447988318941921428),(1225,10134151238),(1226,9003024536098215329940),(1227,32644834507259970219966486),(1228,1026930676807311390),(1229,1026918033095172228),(1230,727940178934492589958258294790),(1231,463918595274170393),(1232,1026930678417924150),(1234,4665518777507808689520197888180360),(1235,9076811514592278274246),(1236,972895730301067411),(1237,55531042054164),(1239,1026930679088848916),(1240,9003038031501988372648),(1241,9076694401758298259591),(1242,972894629849899161),(1243,1080994217998917780),(1244,73752444818694071368491141),(1245,1085496166010257591),(1246,123709555318985),(1247,1085496166010257567),(1248,8412616116498780815380),(1249,8412525992278625779732),(1250,1085491219751690447),(1251,123709756735703),(1252,138552827691103),(1253,1139544858492838036),(1255,8523251547150365376687),(1256,1053948428026306705),(1257,9224227823600260079773),(1258,7674714824508743729288),(1259,101167217582213),(1260,1139542662422175892),(1261,139105000104165),(1262,1080981571735707719),(1263,1026937276695650388),(1264,124806919266468),(1265,1026930678283706420),(1266,1837535725022380082),(1267,8302021240249378193558),(1268,3837283095438514528273),(1269,604185468453016531105559781553),(1270,131956697014313),(1271,1080963976730959895),(1272,8449437547608159715461),(1273,8892402627797768069296),(1274,495453140528439334),(1275,876644),(1276,8191183131675536384150),(1277,454892702778163205),(1278,16979959973),(1279,138553767559273),(1280,8633945522391034986655),(1281,73753367372096930460573897),(1282,8302012213254752370740),(1283,9076870068535266418886),(1284,73752444949314401467441285),(1285,76169447894176891979350046),(1286,131954817966121),(1288,132504104665261),(1289,1135032463845400645),(1290,9335079421529151479956),(1291,1098995421160833093),(1292,98410451886102),(1293,65289669010057028514799751),(1294,76473192193778621632389288),(1296,16980566260),(1297,247610980104290664207699984388),(1298,1053948428160475281),(1299,14647012062339038109700),(1300,16980336821),(1301,1130537661184376980),(1302,34088551628819),(1303,34088551653395),(1304,968380035039142047),(1305,9999917124),(1306,1098984424232886436),(1307,247715573772001300),(1308,16980541627),(1309,3837386691973973729321),(1310,132504104542361),(1312,16980222149),(1313,247725470047715335),(1314,869295345544593567),(1315,9076667383459068944534),(1316,279253416822431769),(1317,1098997070630109205),(1318,12953452607),(1319,123709555286161),(1321,4990022472863264925714901640593543),(1323,3959873574),(1324,1040453574143418569),(1326,1098984424232886420),(1328,58830852235300),(1329,3837386676580274069545),(1330,1135025315879510148),(1331,30239858483222),(1332,247725470584791078),(1333,1031430430090764457),(1334,55531511914573),(1335,468430992672219143),(1337,486445941273698340),(1340,1139516820879220884),(1341,247715573772001288),(1342,486445941273698372),(1343,130618134431408136),(1344,1139516820879220900),(1345,468429892825489444),(1346,463926292258414633),(1348,139100368961684),(1349,1139467887108177988),(1350,132506252460233),(1351,16443154516),(1353,8781695141208057897161),(1354,72846340826363998915141768),(1355,3837283095438648746009),(1356,108312969494662),(1357,74357461157846294518423702),(1359,3837377657284981891077),(1360,1040449725718405270),(1361,9298118379386046660742),(1362,9335079428127228076200),(1363,1085496166010273969),(1364,8892344075504315957400),(1365,58830852235332),(1366,70730204196258027646017668),(1368,74357830281905344559374511),(1369,869295345544593583),(1370,7969961829224622252167),(1371,139104597409979),(1372,959372835784401053),(1373,3837386668332527419400),(1374,132504104714385),(1375,626472017819405322932090364102),(1376,3837386668333064380454),(1377,4058752127208975425609),(1378,70730573144651400432124101),(1379,9076798001593969074199),(1380,238707824627228694),(1381,1139529467276435661),(1382,9002839869819446263845),(1383,9003056070092773687460),(1384,981886983952621719),(1385,8486511180289758052453),(1386,1013428677307343007),(1387,1035950524204638342),(1388,4381498181901819714759600725065768),(1389,7969898764534845481093),(1391,106115221610655),(1392,3837377677628094857224),(1395,1067410293070250052),(1396,131404995559591),(1397,609136020532996765652469596294),(1398,51682885427231),(1399,391843405828882440),(1400,972878684850651271),(1401,1085491220154327241),(1402,9113515823514512384134),(1403,549707644132965457223742521478),(1404,959367887847833748),(1405,73753367372096930460377261),(1406,9003074085041173471396),(1407,9076770979996407218326),(1409,609136019573626447386241253544),(1411,40878466961410820634091620507504132230),(1412,51682885181459),(1413,5838725142),(1414,8892393620598513279152),(1415,1085491220154343625),(1416,52232909922324),(1417,106115624149145),(1418,47833453879321),(1419,132504104640681),(1420,1098997070630109317),(1421,9002898418264070848646),(1422,238708374383042582),(1423,9076798002144061571207),(1424,46733808017433),(1425,9335097462319832506541),(1426,16980590805),(1427,972894630990553221),(1428,1080994217999245484),(1429,132506252460177),(1430,74357719601440902302261449),(1431,9335137999112780685444),(1432,328780366661992465),(1433,70124818773587398310961287),(1434,1139528917520589001),(1435,1139548704904274066),(1436,1139516820744773780),(1437,1085497268139319472),(1438,8892393620597305114799),(1439,8523368657784919343254),(1440,1049465172316979241),(1441,15101313105),(1442,99516339667097),(1444,7969898764534979698823),(1445,9076798003793396162710),(1446,72846340934460285912645768),(1448,7932955736241568268438),(1450,1139529467276443844),(1451,8523224525002509721750),(1453,7969898764534040174742),(1454,8301940157860812103830),(1455,810740302977540228),(1456,9224227823600260079763),(1457,1098978926540431508),(1458,1098979476296318997),(1460,65289853509024612403519621),(1461,12953567281),(1462,8523251547150365376678),(1463,123709354016969),(1464,887308094182588581),(1465,1040457421293019305),(1466,9076870067985376010409),(1467,8634089656273023344775),(1468,131956831232073),(1469,51682885427225),(1470,47832447205383),(1471,12027736547755672788998),(1472,132506252386505),(1473,74356907868128918665355417),(1474,3837377684775725768740),(1475,15101264079),(1476,16980541659),(1477,184665178586120209),(1478,56630687899670),(1479,47832447107091),(1480,7969961814929628668051),(1481,131956697792617),(1482,9039945028248259469462),(1483,215421516141055859897210675204),(1484,7121267464103569645718),(1485,1139534415213011140),(1487,999917878961578119),(1488,8523409192380991725769),(1489,252563344724350999821138575364),(1490,262472003526792244406432153644),(1491,8634089656273022886021),(1492,8412679160296561352741),(1494,626473528607488226524034048150),(1495,178283313818643190094904737796),(1497,999917878961954963),(1499,454892702778335252),(1500,8560118009301034123397),(1501,3136194219649267900441),(1502,954848886466486293),(1503,7822122081783625695257),(1504,123709488234649),(1505,130303739011220),(1506,130305081458861),(1507,7969898769482647806085),(1508,5839118409),(1510,8560329705974398263431),(1512,17614096571487847391846150224063021060),(1513,7969952820925856006277),(1514,959382182505652357),(1515,391847256133115929),(1516,963883583378350217),(1517,3837377660034230853640),(1518,2150187984958800258232302042628102),(1519,463904850171043881),(1520,139625333820366856),(1521,382835107062530056),(1522,3837386668332997222408),(1523,604186074354943536044875022504),(1524,7859209275848755560580),(1525,896324638145159302),(1526,119687567270473414545522717),(1527,1139529467410686085),(1530,56630687752199),(1531,3837251556495415607321),(1532,454896551270432809),(1533,1035941177416278159),(1534,454910296507981849),(1535,860235361274994713),(1536,106115154444447),(1537,1013428127954239647),(1539,3837283095438514528281),(1540,17613609726801645310645872814238875652),(1541,15089828501747556081668),(1542,963883583378350231),(1543,7527046287531000856708),(1548,807168341448865030987638505513),(1551,32039965719552235623956508),(1554,1567303802917847068),(1556,8892344071106134736991),(1557,626465669999500045008774619288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1968621,get4 s1968621 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1968621 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23fa14ec4431849 0x332157c113040a 0xddc31940cd83f2 0x7d40e542d7866e) (w 0x2104159877c85f7 0xc0e4ec87a48567 0x163a18ac35f0649 0x7da18fc3cd07f6)) (q (w 0xc7c22584e502ae 0x238a0abc101079a 0x14e40ab43358a1a 0x10c02441578a7a) (w 0x11401f82608093 0x29b2024c04909ca 0xaca1bbc44b1506 0xe643e2439b9206))) (q (q (w 0xe6c3c288491062 0x128c02881e48887 0x15641d18165096a 0x20cc46088a70f8e) (w 0x14fc221884b0f0e 0x1a6439940518a6a 0x2a0c1eb82fd010e 0x81c26684cf063a)) (q (w 0x14dc29d8376810f 0x2984024808703ee 0xd40fc8051040e 0xc45af405180f6) (w 0xdde032842a810f 0x1a4a221c50d0aad 0x28438e84e502aa 0x382050c4610a62)))) (q (q (q (w 0xe240e0828f02aa 0xc6c5be85d9055e 0x28447f84cd05f2 0xabc26684cf1622) (w 0x28617c8b7d0bb2 0x38619d82311745 0x56429e815709ca 0xdf20abc10105f2)) (q (w 0xc5c2c383930cda 0x165a0e0c2f90402 0x8061188bdf0d1e 0xe3c13d80af0535) (w 0x80422c863306e2 0x11740e0831904f7 0x14ec0cf844b079a 0x55c0f8847f0a6e))) (q (q (w 0x7dc08882f90bb2 0x1ae434986ed0d7a 0x40434b86ad0012 0x1a344f2415783f2) (w 0xa6e19d83390462 0xa6c26f842504f5 0x7c40cf81c10632 0x14c414e845f0a7e)) (q (w 0x17640ab84cb0a36 0x1af40fb87230222 0x2435c86930dda 0x28408086970d5a) (w 0xbe45be82af00f6 0x28601a81f900a2 0x14c2070c4df01c1 0x1c420abca830a36))))) (q (q (q (q (w 0x55c26583d50a6e 0x44410382f90bb2 0x23fc0fc81f70e46 0xbe45be80a1040e) (w 0x14603d803500a2 0x14f4050c15d09c9 0x2422586b708fa 0x40408981f903ee)) (q (w 0xfec03284288203 0x67e118859682af 0x13945c684230479 0xf6c35080df0383) (w 0x2504303881683ef 0x8f61fa862f101e 0x9ee3bd8aa90f09 0xfd411c827f047a))) (q (q (w 0x162413282d509ba 0x7e438786d7133a 0x1ad429a853f0142 0xf4400e81f90dd2) (w 0x1bf40fb8003004a 0x1b8422586cb0dae 0x2c440fc84c70e1e 0x133426784610796)) (q (w 0x7436a899c8143 0x57447a86b7004a 0x14f4272859101be 0x7e4050847d0906) (w 0xac2050c4cf0c62 0x11ec1bb41f78d96 0x1c0c38783db08fa 0x1c000804903ee)))) (q (q (q (w 0x133c58884610142 0x203a050c1f9099a 0x229c413883f1502 0x1ec01a80a083ef) (w 0x264a050c9f700a2 0x16140ff82c706d2 0xf2c2f688ad13b6 0x1c0c365423986aa)) (q (w 0x114215896f07b6 0x11f423d84e5007e 0x114272423d8002 0x1b2c1fd806512de) (w 0x411e870f126a 0x248431f834880cb 0x19dc1d1816506b2 0x23643d688030caa))) (q (q (w 0x8f63b588111002 0x1dbc42082391091 0xecc4f583b88473 0x177c32c823906a2) (w 0x20a448188308473 0x1b5c49a823d0472 0x1184032853f0e1e 0x2c4426681f90bb2)) (q (w 0x14cc3194239899e 0x5742728421047a 0x8e40018025003a 0x194374853f0d6a) (w 0x13340fc85d908c2 0x2bd2001c4cf1622 0x282c523815d80a6 0x8e61d1816503ca)))))) (q (q (q (q (q (w 0x1e1c41987c71096 0x14d429f80031032 0xd403d80510142 0x702001c07b0a76) (w 0x28606d86cb0dae 0x7e447a813709c9 0x19438780a10046 0x2860fc8023079a)) (q (w 0xff209bc6470af9 0x28140ea41c181fe 0x1eb440180a102ca 0x203c3b588151002) (w 0x23bc0cb423d81ea 0x1ec41aa80a102ca 0x35c40d876f108a 0x263a050c0f5047a))) (q (q (w 0x7941db80cf0916 0x5940c98559068a 0x1eb440183590746 0x33e407876b1002) (w 0xc141aa8acd0091 0x206c3b788450382 0x33c32c80d7013e 0x14d40fc80a10996)) (q (w 0x14ec29b853f01ea 0x175c32e86a2813f 0x27c40c88b11066 0x14403d803501ea) (w 0x1a3431940038006 0x139419c80b3013f 0x112c35081550602 0x143440483d10a76)))) (q (q (q (w 0x1dac40a80650aae 0x2c4429a81f9101e 0x28626684cf08c2 0x28b2059c5c10af9) (w 0xc0404f80cf82aa 0x100c19984e4813f 0x941e8801d04c2 0x7ec04f86330d42)) (q (w 0x74130423d8a76 0x9fe5c786a1004a 0x9fc11885330479 0x1c3c374844b0e0e) (w 0xa7629d81f900ca 0x2434317835f0421 0x1e042ec884505ee 0x2c440508659053a))) (q (q (w 0x177c26684cf08c2 0xb640fa81c88143 0x7400f82650526 0x68c3508ba5004a) (w 0x7ec11e809f0cda 0x1ae413f822b0462 0x1bac22586bf0e0e 0x14ec60f870f0dd2)) (q (w 0x14fc05088bd00ca 0x13342678b1108c2 0xc7c5d1401f83f2 0x6c21640a18046) (w 0x846021896e8393 0x844272423d845e 0x1b1c34b815b045e 0xa761e684028423))))) (q (q (q (q (w 0x1954059c5650165 0x204440988d9102e 0xa362ef828c855f 0x1e5a158c5df11bd) (w 0x177c4ac42c78bbe 0xc5e2ef89be85b3 0x26ea1b4c5df1099 0x177c50043718bbe)) (q (w 0x3e2ef800e86ef 0x27421bec5df1439 0x177c488438f8bbe 0xf6e2ef8a24876f) (w 0x52009c5df0025 0x177c25940158bbe 0x108e2ef8abe8843 0x2a9a222c5df1589))) (q (q (w 0x177c55644478bbe 0x11fe2ef88f68893 0x2e9a241c5df16ed 0x177c4af44b38bbe) (w 0x14ce2ef895a8a1f 0x211229cc5df1759 0xb6a29ec7811672 0x1b2453381d70522)) (q (w 0x12411e8c1905fe 0x28418f823d96fa 0x28601182110e0e 0x7ec385829d0e1d) (w 0x14f40508007013e 0xf2c07a81f9055e 0x7c26f853b0a6e 0x72622f81c88143)))) (q (q (q (w 0x143460f8b971012 0x1dac40a855707fa 0x56c06d81f9101e 0x1e141af8848853b) (w 0x51432589030652 0x307c22f8425121a 0xa7432c853d07fa 0x7e427280db02b6)) (q (w 0x14400f80f50a6a 0x1ec29d8537000a 0xa7612a80030996 0x70460f81c90229) (w 0x22d20e4c1f902ae 0x19f448185770b46 0x18fc323864b065a 0x9840a28229121a))) (q (q (w 0xfd407a801b0042 0x1c1c11e40218cb2 0x72401082111746 0x132c29d853703f2) (w 0x3d429e829d09be 0x1ec0288003003e 0xa82010c255000a 0x100c216825d04b2)) (q (w 0x1bd4372870b071a 0x7ec234846708be 0x307c14d822b0726 0x3745c780cf013e) (w 0x14f4010800701fe 0x14400f80f503f2 0x132c29d8537000a 0x1ec14e84df0006))))))) (q (q (q (q (q (q (w 0x1a24067402184aa 0x155c28688090392 0x84407876b102a 0xc00f85350996) (w 0x14ec29b800500a2 0x75a010c25500f6 0x1a645d7825d14ae 0xa4c17d414583f2)) (q (w 0x19b40d181df03ae 0x5144b783330c66 0x2435c86990d66 0x75e0fc86930d8a) (w 0x1b8c06681c30541 0xcdc1158259015e 0x1a7c319866d0d1a 0x7fc19640cd83f2))) (q (q (w 0x196417b833304be 0x72c06581f48387 0x161c1158297015e 0x19b40d1826504c6) (w 0x75c0e18633019a 0x11741e6846308ca 0x132407a853d0896 0x36c00486b90d42)) (q (w 0x116415781f90046 0x84435086ad0d7e 0x139406d815b172e 0x841e580230142) (w 0xc29f801f03f2 0x14ec29b800500a2 0x67a004c25500f6 0xbdc07083370d1e)))) (q (q (q (w 0x51412f81ff065a 0x196429e844b079a 0x9fc29d853701ea 0x2fd434986c512de) (w 0x241188b8f03f2 0x1ec028801f0046 0x8612a8003000a 0xf344048335102d)) (q (w 0x203c3b588150896 0x14d40fc827f0042 0x14ec29b800500a2 0x241188bf500f6) (w 0x2052010c2550006 0x158c08a81c10a7a 0x2e3c5fa80210996 0x3d429d80090462))) (q (q (w 0x7e4028807b003e 0x2612a8003000a 0xa0a010c2ff05ad 0xfc4b740a185fe) (w 0x1acc60c84e5008a 0x100c27240458092 0xd441af876c8197 0x38612a8002819b)) (q (w 0x1c4c35086fb013d 0x14dc29d80650896 0x140fc8051117a 0x384004825500f6) (w 0x57c39640238046 0x14345e38af1032e 0x212c453887f06be 0xf344e488190f0e))))) (q (q (q (q (w 0x14403d84dd0046 0x3d40048255000a 0x7040e480448047 0x1b3438480ff021e) (w 0x1442258713183e 0x132c28d800503f2 0xdda022c25500f6 0xc415380a907b6)) (q (w 0x2d140e98325034e 0x14bc3d3881906be 0x212c3e3804508b6 0x95402880050f0e) (w 0x8c26580f50012 0x14fc12a807b0a76 0x2445e825500f6 0x5045c6887e8047))) (q (q (w 0x17c0ce81930a1a 0x2fd434986c512de 0x8c41af8b8f0ac6 0x20643c3884b114e) (w 0x14407a80230006 0x2412a800503f2 0x8e00787ec8013 0xd141a4815d03c9)) (q (w 0xc618281650746 0x232a022c1730689 0x7c00140658cba 0x14403d80050012) (w 0xadc3cf400384aa 0x263bd880f107e 0x99200fc3351061 0x235414f849b00e6)))) (q (q (q (w 0x9f405782030fb2 0x1a2c33689f5045a 0x1c6c2b081f10c66 0x2f7435386b10d86) (w 0x14dc389844b0dc2 0x36c272847d0a7e 0x1c26680ff01ba 0x95403d800503f2)) (q (w 0xc1ea83cf07ae 0x27240b2851880e7 0x27e06b87871066 0x1eb4286816503a9) (w 0x27c3b5880112a6 0x1dbc2ed884a813f 0x7fc0fb809f1006 0x1c4c34c80490466))) (q (q (w 0x1cc29f85370a76 0x1ec26e83d707aa 0x95400281f900a2 0x133407a80030ad2) (w 0x169406540738996 0x2f7204fc00702aa 0x1394118847d0a6e 0x7e40038155171e)) (q (w 0x80c1ca8ba4800f 0x8bc02482ff067a 0x1a64057c15b16fa 0x1c29b853b0e26) (w 0x252c26583d707aa 0x140fc807b00e6 0x2f1a003c00304aa 0xa02039c72d0a1a)))))) (q (q (q (q (q (w 0x20cc45387c702ca 0x32e06688650f0e 0x203c3b5844312a5 0x45c39540cb8196) (w 0x5945a48adb032e 0x251c3d888ef06aa 0x32c401876f1036 0x1f1a065c569079e)) (q (w 0x21943c388330472 0xe643d640d7819a 0x35e06b876b1002 0xc141aa8b65099d) (w 0x1dbc425881b0cb2 0x14fc06580d71006 0x1ec29a8051000a 0x32e001856904aa))) (q (q (w 0x1ca06bc1c1099d 0xa04509815f02c6 0x133c05781c080e7 0xadc3d3852f00e6) (w 0x13743c388a71392 0x32c003856903f2 0x1403d853b0006 0x7fc193407384aa)) (q (w 0x1265be804905ee 0xf5c1e7809f0d31 0x1c2402481c1099e 0x241af852f0e26) (w 0x140fc80510ef6 0x32c003851b0ad2 0x95403d853b0006 0x1e0a004c0730cb2)))) (q (q (q (w 0x19bc2368513093e 0xd7c2ac85570cfa 0x1cc0048865121a 0x15a429a84dd098e) (w 0x954002807b0006 0x307c12c8a828013 0x270c0e481c1171e 0x20244a98157085a)) (q (w 0x155c2ac850d0932 0x144004880f0ed6 0x15a429a800503f2 0xc06580070a36) (w 0x1e12a807b0a76 0x143b786810005 0x26003883f04aa 0x2426780f50781))) (q (q (w 0x14400388031096 0x1cf2003c00304aa 0x1cb2004c00f002a 0x4c39f4049802a) (w 0x21e2028c00f002a 0x228455583cf0886 0x14d400180070f02 0xe12a800500f6)) (q (w 0x1600180350ed1 0x2302003c2f106e9 0x42c266407386d2 0x27e17c8b7c80f7) (w 0x2be1788a1106ed 0x2c5c46040cb9182 0x54009802281b7 0x8542f885808047))))) (q (q (q (q (w 0xdcc4a640dd8b9a 0x38607a84c7101e 0xac407fc47f075d 0x3c00a8720821f) (w 0x51616e83b6822b 0x11fa0abc6590772 0x5761dc83b3073a 0x57e400810b0ed9)) (q (w 0x67e1aa83530009 0x1220d1c5c5159d 0x1ea2024c00f0026 0x163411d41c18a1a) (w 0x1dec085880e8387 0x143404988d28393 0x17342f685808397 0x75e1fd84e483ab))) (q (q (w 0x1daa0efc7db0f31 0x7c64a687630222 0x1c820ebc15b03ad 0x15540ca84830116) (w 0x8640d141958a1a 0xba414641a38cba 0x54414c41f585be 0x52c56441a18342)) (q (w 0x7e60d3828c83ef 0x52c0fdc1e9030d 0x23bc5ad88388423 0x70e0e18632845b) (w 0x8be1d483a70519 0x3fa119c35702b9 0x50427140ff834e 0x67c1ae881a8473)))) (q (q (q (w 0x20041ab8802833f 0x4c00b419f833e 0x73200bc00f002a 0x173c314423d834a) (w 0xc7c06b4259895e 0x2d5a06bc52d07ee 0x9f63958843061a 0x2208ac0130229)) (q (w 0xe74146427f8026 0x2d5c32788688503 0xa4e22180048507 0x14d4271814115b1) (w 0x1fd42868adb0526 0xa4e00187e5000a 0x33c14dc2b50475 0xcbc3ff429d971e))) (q (q (w 0xa7214fc00301ea 0x75c3508155171a 0x112c01886d70fce 0x14fc29b87ab0e1e) (w 0x1ff2018c7eb0a6a 0x48c19741d786d2 0x55406b878d0ffe 0x138402381d70fce)) (q (w 0x11841e8803109c6 0x2f2414f84cf099a 0x1f9446e82930fde 0xc3f580050fd2) (w 0x75e1228b6c8063 0x43e0e681a7021d 0x43c3de83731391 0xcbc3d3410f8a6a)))))))) (q (q (q (q (q (q (q (w 0x21841928213021e 0x4141978786821f 0x43e07a84c7021e 0x43c42586591395) (w 0x55c3c3410f81ea 0xcc40ba81a08527 0xa7e0ab8832853b 0x1ce14f815700e5)) (q (w 0xc149829d0062 0x1374018853f021e 0xa7e32c8b62853b 0x1120d0c0030341) (w 0x3940f040458486 0x8bc022872b01c6 0xc144ab85e30426 0x19640d0881b053e))) (q (q (w 0x20d43b7884b0f62 0xc426e810f053a 0x382087c53f0a6a 0x131c07a81f10306) (w 0x2002070c76b101e 0x206407081a102ba 0x43c40288030ed6 0x43e29a803109ba)) (q (w 0x2a406ac4a501a9 0x70a121c21304d2 0xce419d868d072a 0xcb413582428387) (w 0x4c05c81c305ee 0x1a5c22586d108b6 0x5d4395803d0d42 0x7920e1c35d0662)))) (q (q (q (w 0xbdc05d83390722 0x5fc196800f051a 0x2c10b80a7014a 0x69c0d481a50386) (w 0x19643c981d3039a 0x3d408280fb0212 0x68441f884b0f62 0x23ac1ae8151162a)) (q (w 0x14fc29a800309ba 0xcc40ba853b0a6e 0x206407081a0814b 0xcc40ba80a50ed6) (w 0x137429a810f033e 0xd7403940a58062 0x1cc5bd829280e7 0x1ce018835d014a))) (q (q (w 0xa32053c14b09c5 0x1cac11f80e5070e 0x8bc29c8045068a 0xc144ab85e30426) (w 0x138c0a0829f0cb2 0x11405387b0808b 0x2dec0cf881b1096 0x29401880730ede)) (q (w 0x20041198802808b 0x294022876b16f6 0x32c4e440458062 0x237401884dd02ae) (w 0x64a039c003008a 0x1caa052c07d02c6 0xc9419482170612 0x14fc3d880a5014f))))) (q (q (q (q (w 0x752065c84b0cb2 0x133c1e589470432 0x58c116841f1092 0x3d408b81270e56) (w 0x1cc3d8884b0196 0x11400188dd0062 0xb9c15840738a7e 0x38658983b90197)) (q (w 0x14fc03988030f5a 0x11400188dd0062 0x3961d0828080e7 0x2374018815701b5) (w 0x1ec206dc003008a 0x2d8c052881b15da 0x23744258659014e 0x11403980db0006))) (q (q (w 0x186455b40a58062 0x172409c827703ea 0x20e41fc8843048e 0x212427083f50396) (w 0x1cac425807d0cb2 0x20fc0528117024e 0x11446e803101b6 0x205a039c0730006)) (q (w 0x200c00188dd11f6 0xc6018804500e6 0x2d22022c2b90475 0x6c21440738a1a) (w 0x2f42052c3d1099e 0x8f439340a787a2 0x139401f842881b7 0x11643e6403f87f6)))) (q (q (q (w 0x2dcc2f08b74821f 0xdc43e241638cc6 0x574421417f8f62 0x192c33d884a833f) (w 0x9145ca8b571732 0x6860b2835b033e 0x69641f83711149 0x15641fc84990849)) (q (w 0xd6c0bf81a50342 0x9ea0d0c53f0a6a 0x133c0e1c4c70216 0x75629a803109ba) (w 0x1ebc47380e11035 0xc0ea81a10477 0x172443441a18a7e 0x2d5c5cc864f1092))) (q (q (w 0xfd41fc819f048a 0x64c04480da833f 0x1f6c0ef87b702ca 0x3d4088816906b6) (w 0x77e0ae822c81b7 0x14fc01880db099d 0x3d40c940db8342 0x24c0b284cf047f)) (q (w 0x14fc06d88730f7a 0x21f206dc35b0342 0x1dba003c22d000e 0x36c0ea422d82ba) (w 0x209c29a801e81b7 0x57c267401f9042 0x68406d801f03ab 0x156200fc0310626)))))) (q (q (q (q (q (w 0x239c0c940db8946 0x40422f842d00be 0x6a40ca87ef007e 0x4443c6823d039a) (w 0x59426784cb01ea 0x143f387f50f56 0xc4001801f006a 0x7e29b853f0a6a)) (q (w 0x1e941d180ff03c1 0x8bc57b40359092 0x10ac02f8193027a 0x156424c84a3096a) (w 0xd6c0b289f901ba 0xfc0ae8848807f 0xd6c0c0819f0566 0x307c0de853502ca))) (q (q (w 0xc418984c7079e 0x14ec29b84610796 0x5940ef801f077a 0xd6c0bf403f86b6) (w 0x212a01fc03f0a7e 0x44401a839b06e2 0xf3c29a81810062 0x133400f835b02ca)) (q (w 0x5945ae8007007e 0xd6c29f817f06b6 0xc11d835b034a 0x164c4bf40078a7e) (w 0xa64605801d004a 0x1324018800300ea 0x14ec29b84610896 0x23a41164035877a)))) (q (q (q (w 0xc2308c1f006a 0x7c1de853b0a6e 0x1ec116403f800e 0x23a40038031007e) (w 0xc4001803f00f6 0x1d62308c1e807f 0xfc3b6807b006a 0x14ec29b8031000e)) (q (w 0x1fa2003c01f077a 0x1eac3f388e715be 0xc29f8007000a 0x7e1198842800f) (w 0x138a01ac67d1095 0x9f201fc141000e 0x57441c407b82ba 0x64c044807b1186))) (q (q (w 0x3d40b487db007e 0xa0a01fc35b000e 0x72c424407b8b92 0xfc26740dd9072) (w 0x20c201fc35b034a 0xc474881b11f6 0xfe01f80ff8302 0x133c08582330edd)) (q (w 0xfc0ea803f0062 0x7a01fc0310626 0xfe40c082b316e6 0x57200fc3f5079e) (w 0xfd400f80dd06b6 0x17b432a8136803f 0x138206ec9db0b9a 0x7e01f8007003e))))) (q (q (q (q (w 0x1ec455485431855 0x212c3b788490296 0x138c11984c709ba 0xdc200fc007003e) (w 0x229441f810186ae 0x374418401f803e 0x3fe00f80fe826f 0x150c2a480810011)) (q (w 0x173c55487cf0a22 0x206c418895505e2 0xf2c26e84c7026e 0x52c3d78833007e) (w 0x1db427083f509c6 0x209c003801f01fe 0xdc43fe4007803e 0x143f387e911ce))) (q (q (w 0x43a003c003000e 0xf441e780a70d42 0x7e0c183728013 0xfe26380f503e2) (w 0x3fe41f83631321 0x20e4087c36301c1 0x3fe07f81c10f6e 0x150c0e984730f05)) (q (w 0x1e1c01f867d0a92 0x3fc3bd876503e2 0x303a01fc0f5098e 0x19f44de80271786) (w 0x112a013c50d011e 0x29421286a108be 0x15ac511408f814e 0x133c18e8461004a)))) (q (q (q (w 0x3fe4a287f4814b 0xfc09bc7ef0ffa 0x137404780a50386 0x5d404f83130006) (w 0x14dc29a88c50662 0x33c34186330a76 0xce426f814117ae 0xc400382f90d12)) (q (w 0x1ffc01387f4811f 0xfc3f7878d000a 0x133405380f50222 0x2f5c0a0808f0996) (w 0x14ec34480cf0672 0xc4c00184dd0a6e 0xcc40ba809f05f2 0x9e0038031118a))) (q (q (w 0x11649d80450d21 0x1141ca83930dbd 0x15bc2ba862d0416 0x21242f385ed1082) (w 0xeca01ac84b006a 0x19ac022808f8722 0x17c216845f183e 0x1b4401a8363047e)) (q (w 0x44c26486990d2e 0xfe45e481410006 0x55404f84e101ae 0xcc40ba802709c6) (w 0x1e0a01ac0070062 0x70c2a48543122e 0x1dec3b287870f0a 0x29e22383b4808b))))))) (q (q (q (q (q (q (w 0x17d40e682b1034e 0x1ffc3fe878d0cfa 0x11401a87ab0fd2 0x35c00484cf01ea) (w 0xc26e8bc907f2 0xcc40ba809f05f2 0x5542708b7b118a 0x1c018802709c6)) (q (w 0xd6189803e8013 0xee413a83630e81 0x21ec0a982f10b9e 0xa140e281c70192) (w 0x2dfc29880770452 0x1a9449d82350576 0x1a1436f870d0e46 0x1a8434c86930cd6))) (q (q (w 0x9414b86330142 0x2941e5846103fe 0xd4267831d0636 0xcc40ba82f909ba) (w 0x4dc002403f87ea 0xc004803f000b 0x13845bd88c5013e 0x9c27181550282)) (q (w 0x12004c0070062 0x132c2668295006a 0x138427181410012 0x5d4462802716f6) (w 0x1c19882f9013e 0x1600184dd0062 0x22f4003c35d02ad 0xc00287fb108a)))) (q (q (q (w 0x1762004c005102a 0xdc445c402785f2 0x24013882d108a 0xd5c4224031800a) (w 0x24013882d0062 0xe00180050ff6 0x25ca002cbd904ed 0x182c2cf4009842a)) (q (w 0xc62a480da804f 0x15fa01ac46d0ab1 0xa3201fc5ed0b9a 0x1f439640458bf6) (w 0x1f4c2bf40778112 0x226091832480fb 0x160c2bf80370fa5 0x28610d83ee813f))) (q (q (w 0x2962f783e10b01 0x33e43089e1013d 0x35e1468533004d 0x233c24781f50009) (w 0x9145ab807b0616 0x1ee4d983c4800b 0x1382088c56b099d 0x94267411387ea)) (q (w 0x135c0fa8b3a804b 0x3da09bc5cd0bda 0x3941d840f7852e 0x4f61ab82f10bea) (w 0xeca0a9c2b10765 0xa3a065c3b90196 0x8042704155840a 0x5a616083b682cb))))) (q (q (q (q (w 0xac20bfc2b103c1 0x60e1dc83b30e2e 0x1eda0c9c2b10769 0x1a6c581419595be) (w 0x5444bd419f868e 0x69648d88368343 0x211a0e0c6090271 0x274c14641c39712)) (q (w 0x68412d895c838b 0x71e30486288343 0x7561da89d3088d 0xfba0acc1591615) (w 0x15fc01c81df9482 0x19542f685c10afa 0x2c8c07242018aca 0x8b62b283b30772))) (q (q (w 0x8ee1f3821f0b05 0x143a11ec21f03bd 0x276c311866f0c12 0x15f41f08b7105da) (w 0x19542b285ed0afe 0x1da42dc877d0f0a 0x248c0c9423f8b52 0x1d943bd8243895e)) (q (w 0xbc412a88e902b2 0xec2135c2f10772 0x58e0b180e505ba 0x8fc2d4826b0f09) (w 0xc189877f0eea 0xac42fa8b0c847f 0x2272135c7bf113a 0x16e407f427b928a)))) (q (q (q (w 0x128431540ff84f6 0x19bc22383e10a1e 0x135c13dc57f0afa 0x19542b285ed13b6) (w 0x216a07fc5a901fe 0x8fa13ec7ef0402 0x131c001827d01fe 0x1fd42dc889c81ff)) (q (w 0xa0e4f687fc8503 0x2b54142cb891175 0x56428687c5137a 0x1954147c831114a) (w 0x28343f742938506 0xa4e1ac8292852b 0xa4c32a822d051d 0xa54141823f0b52))) (q (q (w 0x1f1207fc00301fe 0x20c2147c36301c2 0xd8c0ae828f02b2 0x8fc07f828f947a) (w 0x135c323827a81ff 0x9ee2f6865513b6 0x1fe4149c641116a 0x57441542958b52)) (q (w 0xd8c07087c102b2 0xc07f8877052a 0x16e43be40ff847e 0x16a43ba876904f6) (w 0x23742dc881082bb 0x16e43f2423f86be 0x8fc1be82959022 0x15f411e8808847f)))))) (q (q (q (q (q (w 0x15942f6827b0afe 0x131c0ae823f0caa 0x57607f80030b52 0x8b43e289ef1615) (w 0x15942ca835f02a6 0x1e1440b82830b52 0x57607f800302ba 0x1dac116c3630771)) (q (w 0x57407f8b1705e2 0x205c4758156847b 0x57407f823d04aa 0x8f62d4829282bb) (w 0xd7c11e81570ff1 0x5743bf88771026 0x1fda07fc0ff0006 0x5762f287fd0402))) (q (q (w 0x17b410d81df0af9 0xfe32a8565007e 0xbc401f822d0ef9 0x20c20efc5a9098e) (w 0x243e2815902c6 0x1e142b2836301c2 0x3862d481df1726 0x3845bc8a3d0efd)) (q (w 0x107c2de85b702ba 0x38600180ff098e 0x1dd43c2827b0ef9 0x1ff413d87f681ff) (w 0x9ec3df41638fde 0xa3c0b141df8f6e 0x16ac00185a901fe 0x3fe07080030b66)))) (q (q (q (w 0x38407f85b10005 0x3fe16281fc81c3 0x7120b1c0e3058d 0x86e331834f0496) (w 0x1482116c5cb04f5 0x8b4414423f895e 0x227213dc8211062 0x2294439828f845a)) (q (w 0x86c53f87a08527 0xbb403586710616 0x10841da8759088e 0x77e11681df0746) (w 0x22bc3e283a304ad 0x16e42d4823d03be 0x9f450641df8b66 0x86e2d9825510ee))) (q (q (w 0x5440a5827b03be 0x131c08584e30282 0xa5213ec0030b72 0x9544048817045a) (w 0x95450a87a0852b 0x2dec13d42998b72 0xa542dc80f514f2 0x65214ec00304fa)) (q (w 0x9f414a835103be 0x52c2dc815104f6 0xa7400184e30282 0x1e6411687a4832b) (w 0x16e4149801f0532 0x6860d0827a83bf 0x14d40c084dd1551 0x16e40ca84c70526))))) (q (q (q (q (w 0x3fc1db427d8006 0x1f1432a83a3076a 0x14fc0d0827d115e 0x16a4263821b047a) (w 0x65400185b30b72 0x1564219858281ff 0x19640ef85570646 0x15942d4859502a6)) (q (w 0xa4c2d9823d115e 0xb0c1db41a18b72 0x3ac59b890c83bf 0x6f40ef81e303ca) (w 0x165415883b50342 0x9f445787c50aca 0x60426e84c7047a 0x196429a85b30b52))) (q (q (w 0x65429f80ff052a 0x29a0d0c0030b72 0x165426b81bd8562 0x216c50687b70aca) (w 0x6842d985a910ee 0x3fc14a81950a7e 0x17cc08a40ff8006 0xe1c0d9867d0062)) (q (w 0xed422386710616 0x138c0a587ab0746 0x3fc3fa8b7b0fce 0x209c12187ae832b) (w 0xe8c3de41a185e2 0xd5c09e83b1161a 0x16a4271814b0342 0x77e0018b7b05e2)))) (q (q (q (w 0x9dc5dc804b012d 0x26841ab838f000a 0x2dec0ef887712c6 0x16a40c084dd0ad2) (w 0xed204bc2f10006 0x4f413d815904d6 0xc2d4822d161a 0x21d20efc29305e2)) (q (w 0x25c0ef8877007e 0x25e00185a9098e 0x5400780130e4d 0x77c48188748437) (w 0xc0ca80970b56 0x5141da409781fe 0x8cc5bd8830828b 0x25e07f80970ffa))) (q (q (w 0x203a0cac68917ad 0x60426381951552 0x77e26e80970a6a 0x8f63f78a8d0fe9) (w 0x68441042438a6a 0x16a40ef82430202 0x25c29f80ff0006 0x14d458b823c8203)) (q (w 0x40604b80ff0202 0x20c41ae8195102d 0x1ff43e282330196 0x25c29f80ff0202) (w 0x6545bd409781c2 0x205c01f881281ff 0x20aa080c5a913c6 0x131c1198829007e))))))))) (q (q (q (q (q (q (q (q (w 0x20c20cac0030b52 0x16c40ca81a18466 0xc2db85bd02ba 0x40407f84c7083e) (w 0x16f42db85b102ba 0x107c07084c70006 0x135c22340e1812e 0xd7410c80ce8203)) (q (w 0x33c58b88ae819f 0x196420f84c702ba 0xc2d485b70b7a 0x211a04bc09701c2) (w 0x276c311866f0c12 0x2f9c2be82a31482 0x19542f685650afe 0x16cc42088491086))) (q (q (w 0x3862d482550b72 0x20e441f88ef11f9 0x25c42480970ede 0x108c20481c282bb) (w 0x198c00185a9122e 0x44c2d14195812e 0x198c2d481950c72 0x206c00185ab1086)) (q (w 0x702089c09701fe 0x30a408941958812 0x210c07f8985107e 0x200c26e84c70b56) (w 0x25c41c800301c2 0x20fa089c15d0302 0x210426b81f5047e 0xc07087e90226)))) (q (q (q (w 0x25c42480971072 0x210401f88428227 0x107c2db85b11092 0x1fa42d484c70226) (w 0xfe04b800301c2 0x71a089c3e11271 0x17cc315415d8942 0x7d40ae88470952)) (q (w 0x210c486866f0ce2 0x16a42dc87e90b56 0xc2db8839007e 0x128431041c1812e) (w 0x19bc14688470c16 0xf842f689db09ae 0x210c2b285950afa 0x16a42de85b31072))) (q (q (w 0x276a0e1c5ed0cb2 0x1fa410c857f0c8e 0x70442085ed0386 0x196404b80030b52) (w 0xfe04b8849007e 0x14aa04bc5f50519 0x70631d8637035a 0x29ca0e1c6091659)) (q (w 0x2ac414641c78b5e 0x2bf20efc6470ce2 0x19c4022423d8b82 0x8fe2fc8676808b) (w 0x19f2031c0630315 0x1312022c67b008a 0x24f41c380f10a4e 0xcc05640f18616))))) (q (q (q (q (w 0x90e2808ba0815b 0x292135c4fb17dd 0x171c0ca40a58b96 0x9de32e8908832b) (w 0x2ac211dc65d0475 0x171c0e1427b8cc6 0x8fe32a823e8387 0x1f8213ec5b317c9)) (q (w 0x198432642938b76 0x31e1df80c6852b 0x1120abc36302ad 0xd7405740458caa) (w 0x1d61de8074815f 0x2b02067c65d019d 0x17240024299846a 0xa761038930800b))) (q (q (w 0x2b0a136c27704d9 0x10c06342778b5a 0x31e08282108087 0x25a14fc07115dd) (w 0x25e33d867d0ce2 0x19ec48b866f04fd 0xa9e25287508543 0xabe31f864b069d)) (q (w 0x2dcc002848f1819 0xd641b84005917e 0xade301813e8567 0xdf215cc9670ee9) (w 0x4143d142c386be 0x216c3f742c58efe 0x1fdc2d587f8858f 0x16dc3fb42d78c82)))) (q (q (q (w 0x1ff2163c85b058e 0x18e433c42dd941a 0x16dc2de87f685f7 0x10bc23583ee861b) (w 0xcce479889e863f 0xcd632c8a390519 0xd262db85ab10ed 0xd2443a85b11151)) (q (w 0x191c31c867a8693 0xd6e337867686a7 0xdce08e84bd1225 0xb861da82e1076d) (w 0x2af43a943758742 0xb8c1da4377911a 0x293a1c6c09706fb 0x16e441b43998a0e))) (q (q (w 0x152405b81e48737 0xecc0b483b8816f 0x2ee4154822682d3 0x198c583422784e6) (w 0x150c55443a7848a 0x1b8a1d7c88b0753 0x78a1dbc3890716 0x122424382d303f2)) (q (w 0x248430e88ce83c7 0x4c00a83c283f3 0x1772169c3eb07d2 0x170c4ec43bd8d2e) (w 0x124c289859d0386 0x11cc4458b87091a 0xd4c0e681d30a4a 0x7e3cd867d003e)))))) (q (q (q (q (q (w 0x2f0c46380e505c1 0x53c03143bf83a6 0x19ec1df8a2a80c7 0x8ac49d414f8cfa) (w 0x125402e43bf872a 0xeda02ec4150b4e 0x56c52143cd8d3e 0xf1c1e18b5482b7)) (q (w 0x12ac009800f002a 0x25142ae8b87100e 0x17d40de43d58a12 0x6f633d867d0ce2) (w 0xf5e07e810d0d3d 0x222a1f3c3f116a9 0xf5c1db41a98352 0x245c0d481cc876f))) (q (q (w 0x3d41db879b0062 0x195411e41a99112 0xfa617c8bf887af 0xec431585f501c9) (w 0x43608689fa87d7 0xfde17c82310675 0xc9a1fec6570379 0xb92109c35d0426)) (q (w 0xc8418884d9001a 0xf1c09a84d885cb 0xb4c00a800f0026 0x67a190c6570bf2) (w 0x19bc169440381ca 0x276a06ec9db01ba 0xf2c42744218cde 0x19f432485e709b2)))) (q (q (q (w 0x195c0d280f50cf6 0x1fd444e8281084b 0x3940534429901e 0x19f433d85f50ce2) (w 0x10a41ea83650cae 0x10a6481865702d2 0x1fa442080e10849 0x38621488030852)) (q (w 0x382212c3d50edd 0x1a1c5bd40e19206 0xa7a214c82715a6 0x70c43985151496) (w 0x228c413877b0852 0x19bc1a8835f0be6 0xd4c33e863f0c92 0x195c26e890d10ca))) (q (q (w 0x38441f889d0fea 0xd442f182248853 0x10a2217c3051502 0xc43d544299206) (w 0x4543f381511616 0x2434337886511d6 0x110e01887648867 0x2194066878302b2)) (q (w 0x17cc486866f0586 0x6f43da40cd8cfa 0x1166009800f002a 0x195c544857909b1) (w 0x21ea22dc90d0c92 0x54414f818900d6 0x195c50b83c088bf 0x117a1e0c90d0c92))))) (q (q (q (q (w 0x1eba230c1591702 0x11843c88211037a 0x16e406683c101ea 0x19f42f9843304da) (w 0x33632b88ad085e 0x18a422d80f508c1 0xcd422384a30c1a 0x3343be88290e4a)) (q (w 0x22b421782c30866 0x243433786710cae 0x10a4070867d0be6 0x3342128428819b) (w 0x2ec2a481e68587 0x7bc069874c83cf 0x1c4603818b0932 0x136441c83cb015a))) (q (q (w 0x2b63c986571702 0x179c0ff8689132d 0x194433b832b09c6 0x9b432b80ad0c92) (w 0x1ec40a888ad066a 0x20e2056c5b902b2 0x2b407a829f1702 0x604070881b06ce)) (q (w 0x19da056c4290fd2 0x169c323855f15ce 0x210c125860b0cc6 0x20e44a883f907ea) (w 0x244c26c85070796 0x2ec3d840d38cae 0x14d429f83f5092e 0x79a05dc4e309ca)))) (q (q (q (w 0x5040a587b1045e 0x211c251860d0176 0x12ec0dc86770be6 0x2ee14586570c92) (w 0x5cc11782af0cf5 0x84439587b10492 0x34c07a811f0266 0x16e419a80ad0176)) (q (w 0xb0c3f488410f26 0x10a4456826d0cae 0x15ca056c0cd01c2 0x2ee2dd820907a6) (w 0x209a056c9030159 0xff409e87bd02b2 0x29345eb40cd8cfa 0x20fc06680ac81a7))) (q (q (w 0x7d459e828c819b 0x17b432386710012 0x4dc06e40e18b9a 0x5ce32b8b8881bb) (w 0x189a0dcc65708b1 0x5cc0dc85f30956 0x1f5c17241e785e2 0xc44113801101ce)) (q (w 0x12ec33b86530c2a 0x6e2073c6570cde 0xf2433380e7122e 0x5640f3860b0596) (w 0x25c14582f109ba 0x2cc2073c3310cae 0xe941c641b983de 0x195c04b81590f5a))))))) (q (q (q (q (q (q (w 0x39c32b82a083cf 0x39e05680cd0466 0x17cc13f815908b1 0x243433e8ab30cde) (w 0x195c04b82f101ce 0x1a2427140e7815a 0x56407f8442845f 0x1eba0f3c3d503ce)) (q (w 0x2084415899f0062 0x172411981e70eda 0x183412c84a30c52 0xf541788657012e) (w 0x33405680e7000e 0x180c13b884281cf 0x7d43e786270b92 0x17cc25586770ce2))) (q (q (w 0x195c41c8173108e 0xf9a0f3cb811082 0x210a0fac6571632 0x5644cf881b1232) (w 0x1524249848d0f62 0x20e41ea876f01b6 0x23820f3cb8103ce 0x16b41fc88c30d0e)) (q (w 0x2b407381e68493 0x2b605680dd019a 0xfe458a40cd914a 0x4c1e184d081cf) (w 0x192409481191596 0x19ec436855d1712 0xc0a0f3c6570a12 0x22bc0d280f50206)))) (q (q (q (w 0x20c4283845e84ef 0xd4407a821109a2 0xf043d28a410c92 0x205c136890d10ca) (w 0x22bc3c2828504ee 0x79c14186570ffa 0x19f2142c0ad019a 0x5cc45d82a18bf2)) (q (w 0x5ce0568849050a 0x2b52142c509170d 0x84422f87c50a0e 0x1e941a880f51062) (w 0x205c13688650782 0x1ff4457878504ee 0x2b442482850506 0x1f12141c173019a))) (q (q (w 0xcc40ac836502a6 0x6240a080c282a7 0x40c0a787a48187 0x20c407280c301ea) (w 0x19f42fd881702a6 0x1dc443e80710c96 0x1ff432b867b0c92 0x277458a40c38f0a)) (q (w 0x195c46b415389ba 0x93420a85a6855f 0xd44201424d8c1e 0x93445a81531062) (w 0xabc099811f08a6 0x19c43b8828d0186 0x17ec31f86490c96 0x1e1433e867b06a6))))) (q (q (q (q (w 0xa0c42482850cae 0x30e06680ad02e6 0x34a099cb7910f9 0x1e14592867108fe) (w 0x2b406680c303ce 0x56406587c482a7 0x30c0a9881706ba 0x2b406181a1015a)) (q (w 0x205c06981a082a7 0x11fc33e85fd0426 0x195c33d864b0ce2 0xa140618785089a) (w 0x33605680cd02a6 0x5643e282b10289 0x33433e81a10bf6 0x212405680c30cae))) (q (q (w 0x38c09a40ad815a 0x141c25385528187 0x7d4565855c819b 0x51632b867b0c92) (w 0x195c16983211039 0x8fc00983c682a7 0x2d541b9812f0c92 0x220a097c2d302a6)) (q (w 0x22120a9c03f015a 0x5ce01f80ad0492 0x23fc18c815b0351 0x214410383bf05f2) (w 0x6f43dc415b807e 0x2b401f81a182b2 0x6f607a81888353 0x13740fb814b003e)))) (q (q (q (w 0x7e01f80ad0eee 0xb5400f8c010f71 0x198c3f8820704ca 0x202a00fc03f015a) (w 0x1c400f81e7954a 0x6a441182b30eee 0x5cc44387f10b6e 0xfc4378153110a)) (q (w 0x56c3dc41a9815a 0x56e01f87f102b2 0xacc3bb8071003d 0x6a4482815b1046) (w 0x21bc2db8173110e 0x2b401f87f1110a 0x2b401f883b02a6 0x5ce056803f111a))) (q (q (w 0x1dda0d4c5f50c4d 0x2bc087880b01fe 0x2b441d81590f72 0x8cc41d40ff807e) (w 0xfc05680ff1046 0xfc0568173111a 0x5ce456833481ff 0x16f40b241f58c16)) (q (w 0x404317416587f2 0x2c543bb81651016 0x3fc3f8886f07f2 0x2a5a0b2c0ad007e) (w 0x21bc2de815311e2 0x1ddc056803f0fe2 0x59441182b30a26 0x1374100888707f2)))))) (q (q (q (q (q (w 0xfc05680ff10de 0x20ec056803f111a 0x222a0b2c03f015a 0x1f3c31584a306b6) (w 0x19542f685cd05e2 0x3fc01f888d03ef 0x20ec056816502a6 0x54a07fc0ad007e)) (q (w 0x2b401f888502b6 0x56c48281a082b7 0x1f620adc0ad007e 0xfc3f882071236) (w 0x3941bb4165815a 0x7c035875305de 0x12bc0b288870b8e 0x208c2dc82b30eee))) (q (q (w 0x221407f815302b6 0x79c056803f0fe2 0x2b401f815b1046 0xfc44680ff045a) (w 0xfc056883b015a 0x1a7c1c986e2803f 0x208c06c8bd7046a 0x20404683570e52)) (q (w 0xfd41ff8511044e 0x1c5447083cb0452 0x1f64105820d0ade 0x222442884dd0626) (w 0x1ddc2f385cf05e2 0x36644285ab0ac2 0xfac3dc81591045 0x364405835d015e)))) (q (q (q (w 0x180c2e78b0d095e 0x22344a282f104b2 0x3fc0a9801f1076 0x1ee206cc03f015a) (w 0x4f441183af118a 0x221c0fa815d1016 0x9643e7894501b2 0x223417885cf161a)) (q (w 0xfc05684dd1076 0x36600f815301fe 0x36444681f71075 0x2b401f8153003e) (w 0x2b62e3815c803f 0x2db206ccbc50bf9 0xd7c4da40ff849e 0x19e0338c0a82a7))) (q (q (w 0x56e08380f90d41 0x576236846b0af9 0x59640985b11011 0x205a0d0c3f912c9) (w 0x55c42441e784ee 0x7a40c54157902e 0xe744bc41f78296 0x8364fe83348417)) (q (w 0x13ba113c28b02e5 0x2da11fc4b909f6 0xf3c555424982ee 0x9963048a06849b) (w 0x138213bc22b1811 0x16c128428388f6 0x2262142c59f0b3a 0x19542fe42af807e))))) (q (q (q (q (w 0xb9600f88808587 0x114422a84b70a02 0x2b1c21542ef8aae 0x2aa4437806d0316) (w 0x7b424c82ef095e 0x149c2ac87770ea6 0xbbc48f82e485df 0xbbc31a867a85df)) (q (w 0x30406842ef8cde 0x4ec00580290183 0x276414382a50556 0x19ec33e86550bfa) (w 0x11543dc82ef1656 0x19bc48681ab08a2 0xaac49b82e48557 0x277c4ed888c8557))) (q (q (w 0xaac00f88810a02 0x19bc592866f0aae 0x19bc59288808557 0x2cac44642ef803e) (w 0x63403683038ea6 0x21bc486880b0206 0xc440f783028623 0x140427d87770f36)) (q (w 0x155c33782ab05de 0x142428182e48557 0x362155c5570556 0xbbe33d867d0caa) (w 0x63403882330fc9 0x20243d6878f03d2 0x115c0bc8a528607 0x19541f682230076)))) (q (q (q (w 0xdfc1c180ab0cf6 0x19bc22881b70512 0xa32111c4bf0cca 0x632188c0e51536) (w 0x2e2c3f7431992e2 0xc4218cc3190ea2 0x3bc27c841b115a 0x88c00880eb036a)) (q (w 0x114422a84b70136 0x243404e84bf0cca 0x215420d409b8cde 0x1954008833f0baa) (w 0x159c0db8353076a 0xa1c14482eb0cf6 0x19f412b80d881df 0x115427580ef01ca))) (q (q (w 0x2cac1c7866f08a2 0x14042ac82330136 0x247c2ab850309f6 0xd0417740ef8a82) (w 0xe3c59580ef09f2 0x247c33784510136 0x13ec28184bf0cca 0x15042ac85570a02)) (q (w 0xf6c1da409b8466 0xb440fc8b5081df 0x106c07784b7131e 0x5dc0f284f900aa) (w 0x114422a81b30746 0xed202ac4bf0cca 0x111c2fa80ef81ca 0xe8400580c083f3)))))))) (q (q (q (q (q (q (w 0x28c1ed813b0052 0x12dc4db80d90bfa 0x6b433d865503f2 0x15404d81ab0cfa) (w 0x19bc486845108aa 0x140427d8503123e 0x1562a085590aae 0x26e405803f1019)) (q (w 0xee41d982a501c9 0xe6c3f940a386b2 0x224c3bc82330216 0x243404d85e7007e) (w 0x2c9433d86550146 0xb9402a867d0cde 0x1563378055164a 0xd1a04dc2331549))) (q (q (w 0x40417a869b1442 0xc1410e80e50762 0x28e1a8838f1502 0x306547809b8136) (w 0xf0a0d5c40709dd 0x2cd455a84491352 0x13ec5cd826b028a 0x1e720a2c0550972)) (q (w 0x195c07a8103029e 0x224c2dc81a5029f 0x51440687790fe6 0x7e62a280da828b) (w 0x74c4db84731116 0x3d4081879b0cfa 0x202c44285b9034a 0x51444087770fe2)))) (q (q (q (w 0x40e02a801f0182 0x5162a280db1119 0x1540a282a11115 0x516081801f1102) (w 0x151411f8bb3084d 0x12e427d826b025e 0x36c44c42238cca 0xa1e1ba8044847f)) (q (w 0x19540c681ed0eaa 0x1eec4068779029e 0x53e02a82230a92 0x1c43aa839910e1) (w 0x53c11f42d180d6 0x88c3bc87f305a2 0xa8444b414f80aa 0x40c0a28223029e))) (q (q (w 0x8cc00f80550182 0x40e1e78a7c8183 0x20320a2c48f0c4d 0xfc07a810b14f2) (w 0x8cc32c809a829f 0x224c2f688988137 0x203411987f30736 0x1de40a785e70136)) (q (w 0x26e060803f0cfa 0x53e2a285010355 0x1d643df83a30491 0x4140c681ef03d2) (w 0x6ae43a80710f42 0x1da43be81a50ed5 0x215c2a38b428447 0x88c0d283031012))))) (q (q (q (q (w 0x3041638aa503e2 0x156211fc2330136 0x1efc25682498a8e 0x6340f781e90eb2) (w 0x21d43d0872500e2 0x7c41118055047e 0x26c06082c7154a 0x26ac3fb42d18466)) (q (w 0x6ac16842eb8fde 0x7c411182eb047e 0x2a9416380c10136 0x36c0f341ab8466) (w 0x245c0f3423f8a8a 0xbac02a823f0e4a 0x26c55282c70446 0x27020f3c0c10466))) (q (q (w 0x30417581e7034a 0x79e1198aa5058e 0x7e43c1810b0045 0x3d40e989d908e6) (w 0x2a940d5867d03ce 0x26c11980c100aa 0x7340bb8ad08357 0x3c072813b04ae)) (q (w 0x26c2638055002a 0x17e406082330146 0x19ec338867d0bf6 0xbc054413b8caa) (w 0x5dc56881cf039a 0x1564252848509f2 0x1924338813b0a8a 0x19f433d85f90bf6)))) (q (q (q (w 0x195404d866500aa 0x1d0c5648744805f 0x5dc3c281870f12 0x19ec32484f90282) (w 0x156425284850cca 0x28c01781f103f2 0x30411981ab0caa 0x1fba09dc09b0a8a)) (q (w 0x6340e7c971125a 0xa843c141e78f0a 0x1d740f781e68447 0x19f42fc85ed002e) (w 0x4ec14381f10446 0x1954051802f00aa 0x5e06082330356 0xc0c1d1817704ad))) (q (q (w 0xbc0f880170ed6 0x6ac32a80a30136 0x179200bc0c10466 0x2f82017c2dd0402) (w 0x293c3a7406b80d6 0x151c0a087b500d6 0x11241e384ef09ea 0x4540098015001e)) (q (w 0x8cc02a89bd0fc6 0x26c00b85010cca 0xf0c22481f28147 0x5400788bb00a2) (w 0x26f2060c5010026 0x26c00b813b8a02 0x6ac3f187828357 0x15404d80170146)))))) (q (q (q (w 0x26e157888c802f 0x28e3f985b91125 0xfc44b86651705 0xf141e38b551116) (w 0x2e1c00a800f0786 0x1542868073137a 0x12da02ac01706b2 0x1545c3855d0826)) (q (w 0x5c1ac838f0566 0x225c01f888a80ab 0x154281809a80e7 0x15204dc0170566) (w 0x5e00b809b0a12 0x15045c384131115 0x1c9202ac5030aae 0x1d742f689e9079e))) (q (q (w 0x104c25b821b022a 0x26e24c8b870cfa 0x2f0404d802f058d 0x15428185570a82) (w 0x214c25688ba805f 0x155c5c38541005e 0xbe26385031782 0x5404dc3c31735)) (q (w 0x12b4259888b0026 0xf5456584b68357 0x2e1c2a081ab00aa 0x140c0178bc10aae) (w 0x1562818412805f 0x1541dc82f11175 0x140c0178363138e 0xab)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6980034645),(2,596756922851208703378961391785),(3,139101174407337),(4,9335097462319832473769),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,139103321989303),(15,2072663),(16,53880029634598),(17,981897982156111924),(18,46731727372293),(19,74357830281905344559308966),(22,586853704731496090487578239174),(23,9335065929424114614425),(24,132506252337311),(26,130307229204685),(31,16979255381),(33,3689691127350883926025),(34,16980418734),(36,138553096519884),(40,1035947774888738918),(42,76472860093845647604064409),(43,9076770979996205637767),(46,609136323133350497794323972231),(49,391835709717291015),(50,8449478080004806123673),(51,123615875086324775648419849),(53,184664628830322705),(57,9335034403677772824780),(58,3911128627875028705308),(59,1135000025098764425),(61,74356280539203979342659716),(62,4949482416688578056022604863799428),(63,9298064320797154025604),(67,98967322140813),(68,828761848245624985),(71,12953518143),(75,139104597450926),(77,76472860093849492270399620),(78,954862087519273109),(79,604184865318429938479321612437),(80,69218825511269061470003365),(81,1026938374059794518),(82,1085493418036633764),(83,132504104714426),(86,1085494517682479280),(87,1085473625216458911),(89,9003096605238333579460),(91,8301967182756440096913),(93,454917443333464069),(94,125908511531209),(96,68010121102126211715899494),(97,6641530511650326749316),(99,391859898906026009),(101,106115221495967),(102,1013431976244912329),(103,70126147101307336226414761),(105,7121235893818751361049),(106,8301967175058919112840),(107,609139345669368582630597296297),(108,8855504633850288939198),(109,132506252460239),(110,1139543212245557417),(112,9335183037310023884969),(114,106115691372716),(115,463918595274367001),(119,106115154444460),(120,5071206585475893846513996392784055),(121,7748447747163028619411),(123,3910984495092619059228),(127,8523251547150365376647),(128,1139543212245393585),(129,3984965150914137202761),(134,454892702778236933),(135,106114214781081),(136,454917993894551572),(137,76473561146694288360972489),(138,981897982156013608),(144,279253417023758361),(146,1139528917520195737),(151,626466878925328667387899576472),(153,131956832010345),(155,1139543212245508265),(156,1071984270166769830),(157,123709488210121),(158,9335137999112310808745),(159,495452590638030889),(162,8892393607403165769904),(167,9076811512392852299977),(169,972894630453878937),(170,2150098843603716500108249126813702),(171,1139542658462720052),(172,5838921759),(173,15089733919008555704326),(174,9003056068993060839629),(175,6715425574331791884309),(177,69822476674255792762953875),(178,1035937877538447412),(180,139104597057720),(183,5922721126927988574507789111590916),(185,139104395632814),(186,1491011),(190,963857191877664901),(191,8191223658023794983062),(193,1139516820946329759),(201,106114684649631),(202,1085494517682479270),(207,609136019684333933976354177192),(208,31435871731112847029379097),(209,1040457421158785193),(210,9334520931187173957652),(212,9335137999663073198253),(220,328778717394550801),(222,81915294171144),(224,1103503969194827933),(225,9076883578784056991945),(226,75564874290398735776342173),(227,486445391383175204),(228,1008905282778734613),(229,8892344063958369771673),(231,7379454317793766481929),(234,75566755925857045056839837),(235,8523251547150365376681),(239,626473529050466816413817823404),(241,4239536171769933726358021361344654),(248,810733705034899477),(249,72846304040972138493558980),(250,1139543212916793525),(251,391830211957825544),(252,132506252402895),(253,139627533044989972),(254,8781695141208258961583),(261,1126006022265561242),(262,139100369043621),(263,10773348923201055662084),(264,391830211957825556),(265,9002880402216092803241),(269,981897982156275784),(275,139104395681973),(278,1139543212245459137),(279,5838987286),(281,12953510057),(283,463901001544548359),(284,10134208599),(285,8560320698774204096645),(286,9003096605238333579428),(289,1040455223679312073),(292,123709488234655),(294,481942341511979081),(300,8892402623947866505385),(306,74357830281905344760897734),(309,1139534415213011077),(310,139102516584605),(315,2150098843603716459575852614696964),(317,8892375605650314944687),(318,463901001410486280),(319,981897982156128310),(320,125359359328361),(321,47834192273478),(322,609138438975003871658447847592),(326,12483674284),(327,9335137991966022180964),(329,3800484189480675614761),(330,70126220933327874010955926),(332,468430989786751023),(333,10847144917140509089798),(334,463926290647785513),(335,3210062261837581459476),(339,8301976199304294498320),(341,1139534415682822228),(344,106115691282591),(345,132504104657049),(347,1076416942568824873),(348,7379400274594278998037),(349,30239925592079),(353,9335156015163040694444),(354,8486204919017993052181),(355,125357748715625),(361,1031444175731146949),(363,126459139391593),(364,4949479939901214698630587385962646),(365,3910970979345934680080),(366,131954818482281),(368,1139544859096891537),(370,139102583947348),(381,139105000063203),(390,125355600715849),(394,869294244891926676),(395,132504104665247),(396,7379454313388203778068),(399,954878033323925636),(402,101167217803412),(407,1139516820946329748),(409,126459139850345),(410,139100369043628),(418,855785096552431766),(420,126459139653737),(422,8523251547150365401238),(425,2072803),(436,132504104657077),(440,132504104665271),(444,74357498236005667501957255),(445,7932955736791659724950),(446,132504104714415),(461,486444288650321940),(467,574474002033391393988452622470),(468,72846082653020557440966808),(475,262463237855265752723526688774),(477,67076786413621),(478,17282032914407886015162881710728724484),(481,108311694327940),(482,109411205955716),(483,116008275722372),(486,2150098844510337046311130433110020),(491,9335137998565105508516),(492,11953868503918762827780),(493,106115355779217),(494,11953940565911115702276),(500,454896551404675113),(502,1026937276964864197),(503,954875284611965060),(504,1026932878649892996),(505,1026937276964839556),(507,463901001746030614),(510,1139543211171651743),(512,12027664488512367419398),(514,12027736550504854511622),(524,963883583378350214),(526,1035945575865442438),(528,139104396026075),(529,76473634987720376200257734),(543,574473094970082798742581878982),(544,132506252411085),(546,8412697195593711812805),(547,132504104681649),(548,8043748802220925706372),(549,15053020595190753755202),(551,112709740839044),(553,113809252466820),(555,120406322233476),(575,106115355779241),(590,32039854998555396720312336),(610,981902380739747986),(617,118761551593620),(621,34088551882774),(632,999917878962077846),(635,1013428127551529110),(645,117111478493317),(655,8523368657784919367830),(660,1013428127148531847),(665,1040433780048076967),(691,131957436039342),(704,1062977070777794724),(714,9335097462319832539309),(716,8892393620047616409767),(720,118761551470739),(744,184661330094096391),(747,1135008823070081048),(752,131957435981998),(753,1098979476296319109),(757,1031430429822328980),(766,1080994217999302828),(767,1135039063399170220),(768,1135037413527748780),(771,72846230253987597116801177),(776,100067639189659),(777,131407076245678),(791,106115020226713),(801,7933050317332106633369),(826,138555311210682),(830,2072812),(842,30239120154649),(847,1823994134176776196),(848,1842008532686258180),(849,1098979476430561428),(867,3219749),(868,3252517),(871,3186983),(877,1769972931565568044),(881,1819512527466643500),(883,3984965149810598518789),(895,3252549),(900,3252551),(905,14610298737421724516418),(914,1026940575633997924),(915,900800198816596040),(916,954843394345042004),(917,105562915258500),(918,138548264091780),(923,131951194325124),(925,963850593599782998),(926,819735405523927094),(927,1035908187637710950),(952,1031448024021876937),(953,684627416702812184),(961,981897982155882520),(964,711654505246302225),(965,8892393620598848618670),(970,70126220906302428560302276),(985,30240126787609),(986,711649014467035166),(996,131957302001805),(997,8892362091551219982469),(999,9335137996365679403184),(1000,123155101302916),(1002,7932928714643804070023),(1004,59380540940324),(1006,9076798001593970114583),(1007,12953518129),(1009,123709488226505),(1014,810728206269186100),(1059,119860593524928),(1063,3984965149812410720297),(1067,3726625152843020312601),(1073,8560329705973257527462),(1075,7969898764532966408327),(1093,981901280825409620),(1099,981902380337037398),(1105,123159933731020),(1110,16980517037),(1117,131956026753228),(1121,56631157776457),(1124,382838957366747161),(1126,382835107532316694),(1128,391843406298685460),(1133,130306355789908),(1138,119307279974472),(1142,9002984002601856114889),(1144,15101263953),(1148,972894631259349140),(1151,30240126828564),(1152,139105000128621),(1153,16980517093),(1157,1085473625820561577),(1158,16980590773),(1159,1099002018566676628),(1163,16980517069),(1165,2072685),(1166,8302007728899599098006),(1167,1139534415481462938),(1170,7932928714643804045462),(1172,1040445326731427912),(1173,74357940935341590908985522),(1174,900803498021822473),(1177,32989040255012),(1181,34088551882790),(1183,3837377660034230853670),(1185,76473634987712128990462130),(1186,132506252288153),(1187,1026930679088848965),(1188,833265998501306502),(1191,12953444519),(1193,8412616116498780954676),(1194,8412616117598292582454),(1198,382836208453320729),(1200,4058752127206357917734),(1204,382835108740366361),(1205,3136194219649335025689),(1206,968391031027835033),(1210,3800308532600386084889),(1213,30240126844950),(1214,8560320698775009263749),(1216,7674638263315883761806),(1217,8892402629996791070865),(1219,120407194837140),(1220,9076811516241478590614),(1221,9076897086833086128283),(1223,113260906021007),(1226,9003024536098215329940),(1228,1026930676807311390),(1229,1026918033095172228),(1234,4665518777507808689520197888180360),(1235,9076811514592278274246),(1236,972895730301067411),(1237,55531042054164),(1239,1026930679088848916),(1240,9003038031501988372648),(1241,9076694401758298259591),(1243,1080994217998917780),(1244,73752444818694071368491141),(1246,123709555318985),(1250,1085491219751690447),(1251,123709756735703),(1252,138552827691103),(1255,8523251547150365376687),(1258,7674714824508743729288),(1259,101167217582213),(1261,139105000104165),(1263,1026937276695650388),(1264,124806919266468),(1265,1026930678283706420),(1267,8302021240249378193558),(1268,3837283095438514528273),(1272,8449437547608159715461),(1273,8892402627797768069296),(1277,454892702778163205),(1279,138553767559273),(1281,73753367372096930460573897),(1284,73752444949314401467441285),(1290,9335079421529151479956),(1292,98410451886102),(1293,65289669010057028514799751),(1299,14647012062339038109700),(1300,16980336821),(1301,1130537661184376980),(1303,34088551653395),(1304,968380035039142047),(1305,9999917124),(1306,1098984424232886436),(1307,247715573772001300),(1309,3837386691973973729321),(1312,16980222149),(1314,869295345544593567),(1316,279253416822431769),(1317,1098997070630109205),(1324,1040453574143418569),(1326,1098984424232886420),(1329,3837386676580274069545),(1330,1135025315879510148),(1332,247725470584791078),(1333,1031430430090764457),(1335,468430992672219143),(1341,247715573772001288),(1343,130618134431408136),(1344,1139516820879220900),(1346,463926292258414633),(1348,139100368961684),(1349,1139467887108177988),(1353,8781695141208057897161),(1354,72846340826363998915141768),(1355,3837283095438648746009),(1356,108312969494662),(1359,3837377657284981891077),(1360,1040449725718405270),(1361,9298118379386046660742),(1370,7969961829224622252167),(1372,959372835784401053),(1373,3837386668332527419400),(1374,132504104714385),(1386,1013428677307343007),(1387,1035950524204638342),(1392,3837377677628094857224),(1395,1067410293070250052),(1396,131404995559591),(1397,609136020532996765652469596294),(1399,391843405828882440),(1400,972878684850651271),(1401,1085491220154327241),(1404,959367887847833748),(1405,73753367372096930460377261),(1407,9076770979996407218326),(1412,51682885181459),(1414,8892393620598513279152),(1415,1085491220154343625),(1418,47833453879321),(1420,1098997070630109317),(1421,9002898418264070848646),(1422,238708374383042582),(1423,9076798002144061571207),(1424,46733808017433),(1426,16980590805),(1427,972894630990553221),(1428,1080994217999245484),(1429,132506252460177),(1431,9335137999112780685444),(1433,70124818773587398310961287),(1434,1139528917520589001),(1439,8523368657784919343254),(1440,1049465172316979241),(1441,15101313105),(1445,9076798003793396162710),(1446,72846340934460285912645768),(1456,9224227823600260079763),(1460,65289853509024612403519621),(1461,12953567281),(1463,123709354016969),(1472,132506252386505),(1474,3837377684775725768740),(1475,15101264079),(1476,16980541659),(1480,7969961814929628668051),(1481,131956697792617),(1485,1139534415213011140),(1487,999917878961578119),(1492,8412679160296561352741),(1499,454892702778335252),(1501,3136194219649267900441),(1502,954848886466486293),(1503,7822122081783625695257),(1504,123709488234649),(1505,130303739011220),(1506,130305081458861),(1510,8560329705974398263431),(1513,7969952820925856006277),(1514,959382182505652357),(1517,3837377660034230853640),(1519,463904850171043881),(1520,139625333820366856),(1521,382835107062530056),(1524,7859209275848755560580),(1525,896324638145159302),(1526,119687567270473414545522717),(1531,3837251556495415607321),(1533,1035941177416278159),(1534,454910296507981849),(1535,860235361274994713),(1536,106115154444447),(1537,1013428127954239647),(1539,3837283095438514528281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1968621 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c40a084db1061 0xecc00b81570722 0x12144e2802f06c6 0x140c02a85450ab6) (w 0x271c4de88ba805f 0x251401787e30a06 0x151c2ab402f805e 0x14043d987b500ab)) (q (w 0x5c39e802f0ee6 0x6ae003811482af 0x147c277854702f5 0x6aa0f3c5010cc2) (w 0x151c3da839712ea 0x1cf40178773138e 0x2c3c45d41ab802e 0x271c0ab87ed0356))) (q (q (w 0x5c0f3873f0a02 0x271c2248453005e 0x1f8c00941578a02 0x14044e381570357) (w 0x55c0d583c682af 0x3c09d8501138e 0x55e28089c7002a 0x6e0c5801b030d)) (q (w 0x2d820d5c3a306f5 0xb4c26841e78ce2 0x4c448742018cb6 0x150c15542238cbe) (w 0x95e1858446847f 0x2032143c5371185 0x8436d42a1803e 0x17b41eb40218e0e)))) (q (q (q (w 0xb4616983f0855f 0xd3a175c70507b1 0xbbe33281770746 0xbd628181671239) (w 0x3ee07d81090d3d 0x168c2ce82cb0acd 0xb2e0388be28213 0x2c7a181c65f09a1)) (q (w 0x150458f43118a8a 0xd0620882648643 0x2aea1a3c5ef0af9 0x1c40c6435b80e2) (w 0xdce2b2886286cf 0xf721bac5bd17ed 0x284059437788ba 0x2d2a050c655055e))) (q (q (w 0xbc413942af8a82 0x102c0f9437b86ba 0x17bc2e6862a8707 0x1124203800e871b) (w 0x8a1ccc4f5071f 0xebe4e389c50882 0xefe25184ab0045 0x20621e0c1e914f5)) (q (w 0xf4e26e83c98542 0xf5633281771311 0x9da1ebc4fb075d 0x95c1d843d985fe) (w 0x167c02d894884af 0xfc40c405b8b3a 0xf5e1eb880e87bb 0x2ca1a0c6610681))))) (q (q (q (q (w 0x199427c43e78bde 0x29bc11b43eb82ee 0x14041d78816846f 0x7121f8c2a1101e) (w 0x17d431b863d0562 0xd020e2c67d012e 0x17145e643418b82 0x105c59f43ff8aca)) (q (w 0x101e17989828807 0x28221f8c3f11031 0xf5c40b41298252 0x13445f5852a87af) (w 0x15042a280228827 0x106e16785668047 0x262b285c50011 0x1096019847107dd))) (q (q (w 0x2232141c4790505 0x73c0c444278b92 0x2b542a18048839f 0x198c20783788853) (w 0x12f408f84d8881f 0x8ec396865d07c6 0x212a217c565081e 0x10ce32e821d146a)) (q (w 0x12414684c31255 0x198c2ff81c304f6 0xcfc20d859e8887 0xc1433180f10652) (w 0x194c26080e90893 0x3ca229c3050cc6 0x3ce18283290686 0x167c079832302c5)))) (q (q (q (w 0x19241c083850ace 0x58e331828d08a6 0xb3c32980ed069d 0xa2c12581fd0cea) (w 0xf842f7858302c6 0x198c221844d08a2 0x1cb4217865d060a 0x170c2b2840f0476)) (q (w 0xb3c1a741638866 0x7f6331824b03fa 0x5420c8a030891 0x19742b28863091e) (w 0x130425e86490022 0xca21a1c4c301d2 0x521c2c305067e 0x3c2217c5ff0386))) (q (q (w 0x12f4324865d0aca 0xd0c2cf40f18982 0x198c07480f1070a 0x1062074c65d0aca) (w 0x17840b880151406 0x218c2cf834f091e 0x194c1c086730022 0x198c2b2830501d2)) (q (w 0x10ba078c28b0cba 0x27c2c1857f08de 0x47c071834d0646 0x19cc1c080f101e6) (w 0x3a4329898b0ce2 0xc142b286630512 0x17c446040e98cba 0xa3410e85950afe)))))) (q (q (q (q (q (w 0x3a432e85650496 0x15fc2f8841a81e3 0xd3c1a5828d0646 0x197418280e303fa) (w 0x167c431848f01d2 0x3ce331856501e2 0xc8e32e821d0659 0x2304089866f0029)) (q (w 0x5c407684190ca6 0xc8c146802703fa 0x218c2cf848f01e6 0x198c00880e901e2) (w 0x3a632e83050aca 0x87c11d809f13e1 0x27c19640ed8cba 0x19ea078c21f0476))) (q (q (w 0x10540fe856703be 0x93c431859f00b2 0x165432e83050cc6 0xfc39d40f38aca) (w 0x3c407480f30e52 0x3ce32e83050aca 0x14fc11c41139096 0xf1c3da821d05b2)) (q (w 0x168c1278a350e76 0x3a432e866300f6 0x1594182835101da 0x3b43e8407b8226) (w 0x15941d1835101fe 0x1ec08980e9060a 0x93c07883c480f7 0x1594331859f0b3a)))) (q (q (q (w 0x3b6074865d060a 0xdc04f840f0785 0x159410e83230b06 0x44e074865d060a) (w 0xfbc2be86170aa5 0x194c262852308a2 0xd3c289807b0702 0x26cc02c85e106aa)) (q (w 0x198c207824f10c6 0x3a432e83050aca 0x3cc074872d01da 0x15940788113051a) (w 0x106203dc65d060a 0x218c02c83c50476 0x1ec125860f03fa 0x3b407483050aca))) (q (q (w 0x3b632e8afa80f7 0x12ec16983470025 0x1641a783810ca6 0x1974182859b0832) (w 0x159413d80ed051a 0x3c6304866300f6 0x3ce127821f0e59 0x44e2c1897d0785)) (q (w 0x93c08985ed01e5 0x197407480f10b46 0x15f4331807b0aca 0x168c12781131532) (w 0x3a432e856501e2 0x44a078c66300f6 0x167412783c5043e 0x3a432e85650b3e))))) (q (q (q (q (w 0x1cda079c66300f6 0x44e32e8113043e 0x218c02c81fd0bc1 0xc142b28113049e) (w 0x166079807b01d2 0xf8c2be85ed02c5 0x1ec079805901e2 0xde202cc65d0aca)) (q (w 0xcb203dc663082e 0x19741e180371532 0x1cdc2f6872c81e3 0x3c42c1857d043e) (w 0x1ec074865d060a 0x250a02cc56500b2 0x87451a40e9897e 0x3fc078c65d01ca))) (q (q (w 0xd32079c30506a2 0x1cda07fc35101e2 0x3cc07f80e30bc6 0x197418283510bd6) (w 0x2122079c0590b82 0x16607980590b82 0x3ce3bb803f0ef1 0xcea043c08708e9)) (q (w 0x94207fc3390536 0x125c33180530592 0xf52089c59d0272 0x141c47641398a8e) (w 0x6ae0bb81aa82c7 0x9920efc39f03cd 0x12fc19041e78b82 0x876280838283fb)))) (q (q (q (w 0x68211cc5b715c1 0x17b405041a18b6a 0x8ee2da835a8143 0x78a0e7c181039d) (w 0x16c445b41e38916 0x16ac458424b90fe 0xfc460424f916e 0x1e1c085881884a3)) (q (w 0x29ac299837a84cb 0xa6e2b280ed0432 0xa6c169c03f1095 0xb6600185a904a2) (w 0x1e1c190c94504a1 0x25744194323807e 0x75a1a1c03f07ba 0x212c0ebc0e506ae))) (q (q (w 0xd0c13d828d0616 0xc2b285a9007e 0xb6412881ff042a 0xd5c13943478646) (w 0xfc419427385e2 0x83c00080fe869b 0x54446482f9052e 0xfc1ee83431066)) (q (w 0x1cbc36787310d8e 0xc2b482550b7e 0xc8c16c8589083e 0x914139884a8003) (w 0x16a401f83470002 0x992000c2510006 0x21c05240ff8566 0x6cc0be40878bde))))))) (q (q (q (q (q (q (w 0x3943e5834f070e 0x18f417684470442 0x16042be8b0d0c6e 0x17c430c80ee814b) (w 0xf2c0438049014a 0x12bc2d484dd099e 0x167c425803f01fe 0x16a402c8001007e)) (q (w 0x159433181c30006 0xac04a40a584a2 0xf2c303843b0b02 0x3fc57482f3099e) (w 0x12bc42586210b32 0x159400185a9081e 0x16400080a504a2 0xea43e3402b807e))) (q (q (w 0x19cc0d6820a812b 0x3be3398386814b 0x1cb406387cb0f0d 0x3bc0d981b50f8e) (w 0xb4c07280a50f4e 0xfc2f78049081e 0xa3418586630386 0x94413d802b0be2)) (q (w 0xae00185a90aca 0x992052c4290aa9 0x9441e584cf128a 0x96c19d40c7807e) (w 0xbe4001815112ba 0x1e1c28680a481df 0x1f1c063808701de 0x1ffc419881902b2)))) (q (q (q (w 0x412884af007e 0xd7c42540878056 0x15242048112814b 0xf9a063c4af0c12) (w 0x137404a40ef87c2 0x19740778049098e 0xc840ac87c7018e 0xc2d482510aca)) (q (w 0x40158833010e 0x150c2ac4001807e 0x167c15f82848057 0x14d427140878c4a) (w 0x8bc19c409582a2 0x212c05783d305f2 0x5643e3815104a2 0x445b85b30ffe))) (q (q (w 0xc8c1a6803f0006 0xfc119884a818f 0xfc45b85b30ffe 0x606380010006) (w 0xc000803f049d 0x22c42dc87fe818f 0x8cc1d58bc481ff 0xae30082890056)) (q (w 0x15641da82b10aa1 0x137431585f708a2 0xbc405684af0b52 0x407f80c71096) (w 0x44e01f82510006 0x182c089802b0091 0xbc43158259015a 0x16a401f884b01fe))))) (q (q (q (q (w 0x412884af0006 0x86403e4001818e 0xae2b2865d0346 0x137400283571095) (w 0x94401f8833007e 0x2ccc0698786800b 0x94401f884b05e2 0x1400185a9048e)) (q (w 0x131c01588190002 0x400185a9007e 0x16f43ff40058016 0x4002802b90fe) (w 0xfc4ff8003007e 0xa002c0010006 0x1f6000803f13fe 0x1f1c069810f0f0d))) (q (q (w 0xa6c178881902b2 0xac1d388331096 0x1374002807d0aca 0x94400185a9007e) (w 0xfc000824b0002 0xbc416340018006 0xf8406040039726 0x162410e83410486)) (q (w 0x340088098800b 0x1f6534825e801b 0x2661b7836d0671 0x31e25284ad0435) (w 0x87c10c831f010d 0x8f42b286610b3a 0x21e32e85c10166 0x140c44780011135)))) (q (q (q (w 0x150c2ab40b38a12 0x43e036876081a7 0x1dc2089c5bb17b5 0x12bc460417d8976) (w 0x141c04a85528347 0x226c0d18001111e 0x600088a6812b 0x68e09381170e59)) (q (w 0x65a03fc08b00fd 0x54c44741b58166 0x19444dc41538002 0x2cc45341298252) (w 0x23fa0a9c1530417 0x1cb2107c933076e 0x229a03cc08300f2 0x229a002c89b000a))) (q (q (w 0x20e460802b095e 0x5f428387950091 0xf8c0778083114e 0x16a4000888f0cb6) (w 0x22dc01580ff1182 0x22dc00287ff0b66 0x230407f802b0b66 0x58439640058ffe)) (q (w 0x54c425402b82d6 0x674094802b1136 0x142432f812b032e 0x1da041c0a5114e) (w 0x444d819d1722 0x3be1b08083111e 0x3bc07fc503114d 0x20c44780011136)))))) (q (q (q (q (q (w 0x4a607f819a81df 0x49c08b802b00ee 0x444d836101de 0x133203bc083111e) (w 0x229c281819701ea 0x223c000889b02d6 0x141443340ef8106 0x4a444d415382d6)) (q (w 0x4a6041888f0002 0x10120b0c3051249 0x10ac1e783d102de 0x1c4c364870913d2) (w 0x3240df81d882df 0x23c4215816f0902 0x1e9c297852d03d6 0x1f1c0918535072e))) (q (q (w 0x140c17a8197173e 0x1d840b08833114e 0x17c03c804f009a 0x54c43f80ef0252) (w 0x1ffc189886b117a 0xf40088077000a 0x223c000889b02d6 0x2e1201ec0a50106)) (q (w 0x27c413b88b10406 0xbdc318830105fe 0x6443f8339067a 0x504015839700fe) (w 0x6d43e3819d1722 0x229c1af83170a06 0x21ac45e884b1182 0x20c44780011136)))) (q (q (q (w 0x68c03b80050ffe 0x3fc0cb4005807a 0x1441985d702da 0x226c0c0803d0346) (w 0x16041888f0002 0x131c20f81810a25 0x224447888568033 0x19c0c640198032)) (q (w 0x196c11e402b830e 0x1362de8a96807b 0x139a033c4250559 0x140c1d740798296) (w 0x203a03fc80f0542 0x245c40c40838ab2 0xf2440780830046 0x203c2a083c88047))) (q (q (w 0x19bc4ed89528107 0x10b440c880f0556 0xefc3a4806d0106 0x20240118499096a) (w 0xe32011c3f1101e 0x28440c40838956 0xbc404183c907ae 0x5944f185bd0fca)) (q (w 0x8c40788031012 0x1fc40c402387e2 0x2f82011c0230ed6 0x8c40b407f80da) (w 0x2962488bfa8047 0x3263d281050f09 0x3be08089b1088d 0xd7c32c862f000e))))) (q (q (q (q (w 0xbc432c80ee81ff 0x1f6115807c81df 0x2c92091c9751129 0x1de2094c6571456) (w 0xf3c4b48871128a 0x213c1e581291102 0x2edc07a867d0bce 0x240c44980a31752)) (q (w 0x5c41282f90fe6 0xac43d987ba8147 0x5c412867d0bea 0xee41b18779076a) (w 0x174a051c0a305e2 0x36c314848d0b4e 0x29c44b82cf0946 0x18fc33782e3129e))) (q (q (w 0xd4c0b982270be6 0x19f45c0890d1206 0x48c3dd4129800e 0x253c1d28073032a) (w 0x19f40b9866f0be6 0x1de400b8825121a 0xe4400387f301fe 0x220400c8871076a)) (q (w 0x3fc3bc80070fe6 0x6411384468033 0x8c48181291126 0x20f4448889b0146) (w 0x25445340199132 0x7c03b878709ba 0x84c072890a80e7 0x23041ae865f060a)))) (q (q (q (w 0x7c0398833012b 0x25600f809480e7 0xfe404a8b151065 0x1e1c45b807310fe) (w 0x2302039c01f00ee 0x7c26e89c9015e 0xc1410981d680ef 0x54403b84e2812b)) (q (w 0x1e1c32f80951066 0x1ce039801f000a 0x1de1a880f10765 0x8441518a450f8d) (w 0x2ae43d38077044a 0x3d451a80050f0e 0xc1432f85e314ba 0x2a8a03bc83306a2))) (q (q (w 0x26544534095823e 0x299404a832b0072 0x226c182865f02f2 0x2be27d88a68147) (w 0xd2c351809500ae 0x226c25c86650146 0x20cc1a8830500ee 0xa7c43f40778cbe)) (q (w 0x2bc44d88a70a0e 0x28e07a80050f0e 0x2c425889d50561 0x17c43f87610f8e) (w 0x2bbc14f81ef03d2 0x1f1a057c8a711a2 0x7a443f88a70a52 0x3fe0c4818700e2)))))))) (q (q (q (q (q (q (q (w 0x229c294823b10fd 0x143c3832703fe 0x5240fd411f9136 0x1e1c057811f0f8e) (w 0x12e420188b7000a 0x1e9c05180af1136 0x197c07a8131012a 0x226a051c0050f0e)) (q (w 0x1e9c057814101fe 0x3d409880950146 0x1e1c3ff807715f2 0x151c4c44095800a) (w 0x5443e3889b114e 0x1e1c19c8a490282 0x191417b8391000a 0x1de1d98077012a))) (q (q (w 0x2560fe83110025 0x28e2b285c101d9 0xf62057c4fb138d 0x444740ed8602) (w 0x3bc1dc40019136 0x18f431b81d481df 0xe942f8878a81ff 0x98208fc3ad0562)) (q (w 0x5340aa88ff030a 0x24ec1fb83930286 0xa6415e41238462 0xe5415d8605046a) (w 0x4c63f188ba8253 0x226428089c7137a 0x21f446088a5003e 0x26415a80f682ab)))) (q (q (q (w 0x67a04cc33b0672 0x14042ae40f784ae 0x20b2c4af02c3 0x171c5a6416f802e) (w 0x2f4c269841d0052 0xf94283800b095e 0x5f620481f28053 0x2c2578ad70ab5)) (q (w 0x141c1f2802902fa 0x62c3c4874282fb 0x17c3e3814b03ee 0x2b5400b80190f0e) (w 0x5f45b484390116 0x141c59383e50052 0x5540b2816f095e 0x22e1b480228053))) (q (q (w 0x5540b2cb8102dd 0x26a4157838e82df 0x5c6332850102e2 0x5e40fe84f70025) (w 0x1cb20bcc6650a02 0x5bc0bc801702e2 0x141c47c40298052 0xa409d816482df)) (q (w 0x5c43f402982aa 0x4ee43980298052 0x17042f681010c55 0x5e61ab890a82cb) (w 0x226c000807300ed 0x3bc01488a680e7 0x1de0aa802306a2 0x3920bec01f0031))))) (q (q (q (q (w 0x25a0c2c155115a 0x7240d241958cae 0x1fd444e81951106 0x5e411682d70626) (w 0xa409d8077030a 0x7c448407782aa 0x554159807682f3 0x1864549817c80ef)) (q (w 0x19f41a983b50b8e 0x55409d818500ee 0x1de0c2815506fa 0x133a09dc01f1125) (w 0x273a0afc15f12aa 0x2ff445841858742 0xce4076833c832b 0x1fc2076c33102ea))) (q (q (w 0x22ea0cdc7ef079e 0x151c449419f894e 0xb0c33d41a38f7e 0x59c0cb41a58cfa) (w 0x1a4083818882cf 0x1fe0a4807e80d3 0x42c318811112d1 0x4461118022820f)) (q (w 0x271c4e284410229 0x66c54541978ffa 0x8c3fb830d020e 0x454337890d13b6) (w 0x1fbc3fe891703f2 0x1fc428187690a02 0x7c3f9819709f6 0x8a08ac7f50ffe)))) (q (q (q (w 0xd7c01141978612 0x6d62e280ce8337 0x8a0dfc3270045 0x4ac01141c98652) (w 0x75619680228257 0x4d20ebc3250045 0x4b401141358626 0x46e08d8022825b)) (q (w 0x8a08bc1170045 0x19640114127824e 0x7ae32f802283b3 0x8a0f9c65d0045) (w 0x85c01141f786ba 0x7f6182802283f7 0x8a108c3070045 0xc4c1b24213843e))) (q (q (w 0x8661898610842f 0x8a10fc9d70045 0x2784011422192da 0x8ae19780228447) (w 0x8a117ca810045 0x2a2401142339462 0x8f658d8022846b 0x8a122c90d0045)) (q (w 0x9b401142479452 0x276189809c849f 0x8a128cbd50045 0xc4c0f8406580ca) (w 0x1e003802283e3 0x8a044c0890045 0x33c0114257942a 0x96619a8022819f)))))) (q (q (q (q (q (w 0x8a097c313025d 0x89c011420d841a 0x5ce0b98022844f 0x8a061c3130185) (w 0x1684011425b862a 0x9b6181802284bf 0x8a078c0f10045 0xc4c13241838306)) (q (w 0x16602c802284cb 0x8a043c0870045 0x3bc0114005800a 0x1ce039802281df) (w 0x57a051c0a30045 0x7d4011415f8626 0x8e0da802283eb 0x174200ec01d099d))) (q (q (w 0x127c0cf414d829a 0x6d610881d4833f 0xa2139cb351095 0x269c0cf4029883e) (w 0x5c20cfc50117a6 0x9ca0b8c02904e6 0x271c00740298052 0x12e4332814f0a02)) (q (w 0x26c39640298052 0x140425c8ab50052 0x2bcc45a402982e2 0x22da04dc2430a82) (w 0x26c0604171966a 0x3060b8809b8fc6 0x38c21c804b0e6d 0x874550840b033e)))) (q (q (q (w 0x5bc0b186350182 0x140404d84a707be 0x286c57f404b8972 0x1ecc3c3409b881a) (w 0x2fa2060c8330f8e 0x46422741718a16 0x151c066419f8a16 0x9b459a80290182)) (q (w 0x58c31a809b033e 0x140425383df0972 0x104c00a409b82de 0x30c09a84f709e2) (w 0x140431a863f1632 0xe62060c09b0972 0x140404a817b055e 0x13dc4f380128187))) (q (q (w 0x2302066c40d0a02 0x6dc1448b290cfe 0x4d42958130826b 0xf0c06684ed15e6) (w 0x18d431f8b1909a2 0x2f425c85010186 0x2d2a098c09b0052 0x13dc00a85410182)) (q (w 0x1404008825f01c6 0x15409840118136 0x2692008c5010022 0xf0c57f81cb031e) (w 0x140404a81710e6e 0x26c2c480bd0972 0x12e02581190a16 0x13441e1816b0199))))) (q (q (q (q (w 0x142c08c804b0c6a 0x12e04d84b90a02 0x26c06684ed0aad 0x2e0439b40bd8a02) (w 0x4742808b27017a 0x300a05ec04b0022 0x2540618737095e 0x44593811d017a)) (q (w 0xa425c85010096 0xf941e140118136 0x135431a809509a6 0x140404d84b90022) (w 0x2d2c075852a8053 0x53c01480150a82 0x4426a86350c6e 0x4625c85010136))) (q (q (w 0x2e6a014c4011475 0x4433e826b165e 0x21cc14788a68097 0x4e4419409b907e) (w 0x223c45387c71136 0x2e1c52082d0817b 0x2e6c008826b138e 0x245c425401189f6)) (q (w 0x21242a28541108e 0x30e0a383bc8183 0x2e12041c2f10105 0x17b445340cd83fe) (w 0xac031815a81c7 0x18e07a81d48057 0xeb416680d51175 0xb8412c866f0bf2)))) (q (q (q (w 0x19540b482450cfa 0xc640f7875081ab 0xc6c0f4809881d7 0xbe40a488ff146e) (w 0x46601f80188133 0x14043f189bd02ad 0x13ec0be411d82fa 0xd8c08a4131970e)) (q (w 0x4e6017817c826b 0x13e20a3c63b02d1 0x2f7c3bf86610822 0x23c26d8141028e) (w 0x45409880f30a8a 0x23e1988139042e 0x1e120a3c91b0205 0x23c0a3877d026e))) (q (q (w 0x4743ba81310eee 0x183c02241378272 0x1df42b285c50b3a 0x53e0f889aa828f) (w 0x26dc0abc0f51355 0x53c33e80db02b7 0x198420881470ad2 0x1dd404781370efe)) (q (w 0x3cc2a28777023a 0x1e12047c1310272 0x16c43be877f0682 0x1dd4079808f0b6e) (w 0x23e098811d0272 0x19e2079c4a50ab1 0xec39440e181c2 0x69c0d780ab013a))))))) (q (q (q (q (q (q (w 0x9a423f826f0172 0x7940f080b705ce 0x32c2a4844d076a 0x2efc4fd83cc8077) (w 0x2764448bbd0f36 0xe9404e81c51119 0x5d40a081430076 0x15a41f681810662)) (q (w 0x158411b811d089a 0x16dc04781310252 0xbc4446403b85f2 0xec26d8391076a) (w 0x19c417d403b8262 0x99c23f80d90b46 0x11341da82f104e2 0x27620886610196))) (q (q (w 0x8a40a084270529 0x2741c8893b09b6 0xec443817d0822 0x4c43dc85490ad2) (w 0x1c43ef81128077 0xcc401d8115042e 0x23c3d9808f0302 0xec46d867c8077)) (q (w 0x173410b403b8262 0x2ae2a480f2813b 0x253c10b847f03c5 0x15642fd828b074a) (w 0x195433e804502d2 0xac423f83b4808b 0x19ec10b85fb0ce2 0x60419881690cfa)))) (q (q (q (w 0x85a05bc655011e 0x195418b85ed01c2 0x18ac04e83b88173 0x1f1425185ed0202) (w 0x23c0c08331016e 0x2ff406d88ae813b 0x464047809d0a8a 0x18244f9409d8076)) (q (w 0x16a41a48b930006 0x1fc079875a816f 0x42c2a2809d0132 0xee047803b0232) (w 0x15bc03a851d0775 0x179c43a8107099a 0xcc43cc867d008a 0x4642a2818108ee))) (q (q (w 0x42c43c80990f6e 0xec047813110de 0x2ac3a84045823a 0x21e404c87b703de) (w 0x4c4437808f0216 0x1d6022803b023a 0x745138bed0999 0x11403a818d163a)) (q (w 0x21e423b833102ea 0x47401d886f0216 0xed200ec08f0262 0x32c2d182b11292) (w 0x24a42b283ff0012 0x2e409982dd0cc2 0x1562004c0b70b52 0x1edc4b581ed054e))))) (q (q (q (q (w 0x4642a2801d0012 0x60401d886f007e 0x4741988131011e 0x4743d987b68013) (w 0xee08e887c803b 0x85c17888ad0325 0xcc400e803b062e 0xc3e7401d8302)) (q (w 0x80410d80039726 0x21c425c84fb138e 0x1dd201dc5a9003e 0xfc438802f003a) (w 0x2408e803b10de 0x15742748558803b 0x159432a815d0212 0x864074403b8cc2))) (q (q (w 0xec45d4045923e 0x19542b28661008a 0x4741988b930266 0x1c9201dc5a90012) (w 0xbc43e785b71712 0x16a400e85bd022a 0x2eec4cc40458012 0x35c0e081b30f42)) (q (w 0x247c45680450c72 0x198405087250a82 0x1f3c2db8009023a 0x16a42de811505e2) (w 0x142022c01d0076 0x1f3c02283490842 0x2408e803b05e2 0x16f408a85b10b52)))) (q (q (q (w 0x20c0504045803a 0x1463bf877d0f0a 0x277c44387cf0141 0x14401d804505e2) (w 0x16c42d4811d005e 0x742de81150b6e 0x37444c403b82fa 0x1112022c01f0276)) (q (w 0x13ec4e3812f0006 0xec022802f1736 0x4742de85b7022a 0xe00e85a90012) (w 0x1ddc11f87b30f71 0x41c2b7401d9116 0x1edc3df803b879e 0x21e412688aa808b))) (q (q (w 0x240c2f380450132 0xc085811d0cfa 0x156430f819280a3 0x1442a388ad0cfa) (w 0x253c013877e80a3 0x187414681030c6a 0x6b42f383530cf6 0x1df40a7867d0ab2)) (q (w 0x247c33788ad13b6 0x1443ba87830a82 0x4640018009023a 0x4e40048917003a) (w 0x7c0258018803b 0x290445d401d803a 0x245cd84fb138e 0x115a025c17d003a)))))) (q (q (q (q (q (w 0x13e4068804f010a 0x1f2406c81db03ba 0x6c40d983db097e 0x1df40ad814e809f) (w 0x7433e85f900a3 0x47402587770eea 0x6942fd805080eb 0x1d445d866f0cfa)) (q (w 0x7400487750eee 0x2c84028c11d0096 0x12dc027821680eb 0x2643df85590772) (w 0x17ec15286351156 0x19bc33e81a50cf6 0xcc445d8541123e 0x144085801d0012))) (q (q (w 0x68c2ac4083823a 0x19f42fc846d0f66 0x20e02884dd0106 0x12da01ac0350cf9) (w 0x19f42ac8635009e 0xd445d891f1712 0x21e404c404f8a8e 0x42c2b78045079e)) (q (w 0x1d2022c1070ad2 0x45402780450ada 0x25740418569176e 0x7400482f90216) (w 0x22340288003023a 0x4e40be804b003a 0x8ac09582e48007 0xc01781190336)))) (q (q (q (w 0x16a406789de8013 0x7643785bd022a 0x17b40dd800d01a9 0x95c1238bc30ce2) (w 0x1d4c122867d039a 0x1ee40f4806b0f36 0x1c40c480f50316 0x363bb886f022a)) (q (w 0xd444580311119 0x1c0068547047e 0x474001817d0012 0x7d40d482b0801b) (w 0x8ec16a8887076a 0x1c08a801d17ee 0x222c251811d10de 0x1ee411f8547006a))) (q (q (w 0x243bb800d0292 0x174a018c00302fa 0x17d4315862703ea 0x1c0c182b1075a) (w 0xdac13b8262808b 0x1141da80a705aa 0x221401882090406 0xcc40ba84a31206)) (q (w 0x222c0a1801d1112 0x1c08a8071047e 0x5243dc8547006a 0x243bb886f001a) (w 0x223408e800302fa 0x97c04a83c2801b 0x2e6c13584fb1482 0x91431f864902fa))))) (q (q (q (q (w 0x75a006c003001a 0x29fa00ec1f703f6 0xc0034031820a 0xae40758798800f) (w 0x28cc11a40458eea 0x1c9400783cf044a 0x19bc48188ad0be6 0x68a025c67d048a)) (q (w 0x1c40c485590292 0xfc26783cf0efa 0x12c45d85f908da 0x19f4122866f0012) (w 0x3400381150006 0x3d412b80c8807f 0x12c45d85f9007e 0x914337867d0012))) (q (q (w 0xfe003800d0006 0x151422680db0bf9 0x74c162404b8552 0x1e14054859d0476) (w 0x15642528489090a 0x12c2f682130aee 0x3d411a81ff0552 0x18fc1a9867d0012)) (q (w 0x4540068003048a 0xfc2a2844d000e 0x1e143ee81ce8097 0x242ac84a5090a) (w 0x914324863f023a 0xfc2a280070006 0xfc2a280db0096 0x13e42428012807f)))) (q (q (q (w 0x1edc2a380350ab2 0x73c39381ed0282 0x3d4096811b031a 0x24b4022875104ae) (w 0x21f201ac775022a 0x15642a2821b0be6 0x18fc33e8035018e 0xd6122866f0c92)) (q (w 0xfc01a85ed02a9 0xc08e80070cfa 0x3408c800d0012 0x1e35082ea8007) (w 0x66c11081eb0479 0x66c57840098256 0x6400484ff0256 0x76450c81c88013))) (q (q (w 0x59c3de8397000a 0x6640b688270282 0x452006c1270336 0x87c006403584f2) (w 0x24042ba400d8336 0x84c44e8281079e 0x96c00e864b03fe 0x49c0cd81d90392)) (q (w 0x220c00688e5114e 0x672006c0090032 0x49c0068503043e 0x12006c0190336) (w 0x7640e4401d805e 0x45c0cb8005007f 0x3400e819b0fa2 0x16c4531400d8032))))))))) (q (q (q (q (q (q (q (w 0x454011889c808b 0x16c42de85b7113e 0x12e0cd83b28047 0x66c1dc82f11149) (w 0x9842978042809f 0x7fc26689ab099e 0x10e0e481bf01ea 0x10e02181d90009)) (q (w 0x19404480cd1139 0xbdc31880430f3e 0x11419e833701be 0x21cc02781150462) (w 0x10e1c8819b02a6 0x106a027c20d0009 0x8a40c885a700ba 0xbdc328833709ea))) (q (q (w 0x7cc04f81bf0b82 0x105c330839102d6 0x26ac44e40518446 0x13c12d80f500a2) (w 0x21cc0118043113e 0x220c025819b02a6 0x8c16083b88047 0x229a011c19b0096)) (q (w 0x266c1dc4043845e 0x7f407887d50086 0x66c0058023104e 0x64004800d0096) (w 0x1400f8019003a 0x262558bc0800b 0x18ac33c8671088d 0x158454280288017)))) (q (q (q (w 0x15342a588a2801b 0x3940c280f6803b 0x8e4568097027a 0x1cf2014cb890a9d) (w 0x10e39580170006 0x1f42025c5cf0229 0x77a021c72d0086 0x151c00e404f861e)) (q (w 0x1461748114803b 0x45202ec2f10229 0x172408a40658b9a 0x20e1ab811480eb) (w 0x452042c1f70229 0x24408a408985be 0x2460498114811f 0x452040c0810229))) (q (q (w 0x85408a40938482 0x2360468114812b 0x94a04cc2750229 0x954112409d84aa) (w 0x28612a8216813f 0x10f2031c1ff00c5 0x2a52048c5050122 0x172047c04b011e)) (q (w 0x261a054c2d50226 0x6e40c487a701ea 0x12d4024876100da 0x229c2ac84a30956) (w 0x21403940498f8e 0x14d429f804880e7 0x226a024c89b02a2 0x79c45840ab89c6))))) (q (q (q (q (w 0x14c4c789ab013a 0x79408580830592 0xe8c11981ab05de 0x1e1c332884b1182) (w 0x137405e817705ea 0x1f1c41985470ca2 0x13e421884f280a7 0x2e604283b0816f)) (q (w 0x2f602880890519 0x17bc02e80650c55 0x2c404e40c78956 0x2c616485a6813b) (w 0x5fa064c2490f8d 0x15c57540cb8a8e 0x5b433283450c86 0x19841a9859c80af))) (q (q (w 0x19f2066c5c70816 0x1a066c0cd0c2e 0x1e2dc8375153e 0x33e07c82fd0639) (w 0x12a068c4a11145 0x12e3158627056e 0x1e7a06ac01f114d 0x1ef40e8896b03d2)) (q (w 0x25ea06bc01d0a4a 0x8a406b80b70282 0x1dec01a8099010a 0x239421a8033006e) (w 0x107c441843f07e6 0xa2019c827097e 0x296432b8029803a 0x229c45180770066)))) (q (q (q (w 0xccc330840b015a 0x20fc06a801901c6 0x16a4315846f083e 0x195c05680288067) (w 0xfcc199860114b2 0xe42bd82a90032 0x18ac237803301aa 0xa641f805d0b52)) (q (w 0x227c44e8165114d 0xce41f85b30b72 0x233401ac08501dd 0x13c3de814903da) (w 0x23404088830086 0x10ec3bd875709fa 0xa34048808f086e 0x209c199860b0816))) (q (q (w 0x5e403b85ed0bea 0x18a4014841f114e 0x20fc019805d0c56 0x8b419940298b52) (w 0xde30b86788067 0xcc45380cd02f1 0xa641f8029114e 0x188c451866f006d)) (q (w 0x17b432a834102ba 0x1594453817902ca 0x16dc02e889f113a 0xa443985bd0b62) (w 0xa6452883f0b52 0x1a019c9750069 0x9742b985710bd2 0x75404281ff01da)))))) (q (q (q (q (q (w 0x62c07a8041007e 0x1e7c0f48a370036 0x228442c84c7049e 0x18c417b8a2f03b2) (w 0x2e12003c1490672 0x108a00dc9ab00c6 0x21cc01ac40b0b8e 0x227400388830036)) (q (w 0xce417b86311206 0xcc44f86610d2a 0x7640bc83970292 0x111c025889e800f) (w 0x19e400586710b8e 0x2e20f809b03b2 0x227c2af86610385 0x2c2f387d90ae2))) (q (q (w 0x91c0ff88a30942 0x5e407a81d5122e 0x6e20f809b03b2 0xce33784a901a1) (w 0xd60ec86610069 0x76433c80330015 0x3430280208017 0x5341018231027e)) (q (w 0x1f640ff81bf010a 0x6c01a889f0ac2 0x7640bc801f1142 0x2c2f3841f0136) (w 0x3410880a6801b 0x1ef400585f50562 0x192c122400b800e 0x27c01c8250801b)))) (q (q (q (w 0x3401f81d5010a 0x1b40f7818d01ea 0x17d41588abd0eae 0x5e425c81d90bda) (w 0x512006c24f0f3e 0x3433e401b890a 0x2c43980070f7a 0x228c223801a801b)) (q (w 0x1924337867109de 0x8d200dc6790c7e 0xf3c2ba81ff02ae 0x6c2f385ed113a) (w 0x220c28b8917003a 0x1ef40058873001a 0x6040bc81d9000e 0x2e02e83b4800f))) (q (q (w 0x17d444e82b1176e 0x1ecc3de82f90bda 0x3633e80070216 0x1ef400683fd1105) (w 0x229401480070f66 0x33c0e380c2800f 0x81c1cd806b0dce 0x2af4041875700e2)) (q (w 0x192c1d0889d0046 0x2c9404b85e70bda 0x5e433288590cfa 0x209c1fe87bd0cae) (w 0xea006c82700ee 0x240c33e889d0bce 0x34441882700ee 0x22c01488a5000e))))) (q (q (q (q (w 0x1e4528007104e 0x3602e81350771 0x102c2e380cd0059 0x15d41e7887311ca) (w 0x81c44f867d0bce 0x494441800d053a 0x240c44e8179003e 0x1401482b3104e)) (q (w 0x6e45280070ef6 0x24fc130806105b5 0xe2410780fd04ee 0x81c5db807d0716) (w 0x3417c810d07d2 0x240c44e801b0f3e 0x228442c82b3104e 0x1dec00288a50052))) (q (q (w 0x1e41f88a7000e 0x9a00dc05d0771 0xdc200ec0750126 0x8c44b040218106) (w 0x4c00a80428047 0x2b9c311400f801e 0x182c00e80890abe 0x5c411401380ea)) (q (w 0x20c200ac83b0006 0x1c4248003002e 0x27142208846803b 0x140c0178029938e) (w 0x74003801f0032 0x42c48189ae805b 0xd6481801c8067 0x15642a08917108d)))) (q (q (q (w 0x7400f8019000e 0x1d34036842c806f 0x1c01b8499096a 0x2f201bc5b1003a) (w 0xe631086271682 0x183401c85e70205 0x21044a380370946 0xcc0b98227006a)) (q (w 0x20e4421876f0b62 0xb400e8007002a 0xde481815e806b 0x19bc48b81f904fd) (w 0xc00b8037048a 0x7c00c802d006a 0xb600e8007002a 0x7c00c85030051))) (q (q (w 0x72014c01d000e 0x1dbc00380150066 0x16404340338052 0x2d0c60340358bda) (w 0x21044a385b70026 0xcc0b9860b006a 0x20e4014876f0182 0x198400e8007002a)) (q (w 0x4e00f8019005a 0x128c20880b1092d 0x182c48b827f0a8a 0x9140b986470cde) (w 0xc0178017006e 0x7400380150026 0x7c00c802d0cc2 0x7c0b080188007))))))) (q (q (q (q (q (q (w 0x740038003095e 0x1c00f80190022 0x17c4028862a8007 0x43c215401180ca) (w 0x1d82009c499096a 0xc4254015896a 0x1e1a00ec3b5002f 0x1f1a00fc88f032a)) (q (w 0xa63c388330242 0xb644782cb0f0d 0xbe45b80e71065 0x2302019c1510155) (w 0xc12540358006 0xe6001820a806f 0x223a000c0030001 0xc43f403b8006))) (q (q (w 0x1c01c8556807f 0x10405083b28083 0xd400b801d00ba 0xd400580168087) (w 0x1f1c1cb8bde8017 0x2c025c8b71066 0xc00380430a8e 0x3401a40438002)) (q (w 0x47c18b400d802e 0x3400f802900ca 0xfc01a80170006 0x1e1a014c0430722) (w 0x22f445b88330246 0xdc00180290082 0x12c014404182ea 0x1c00080410a8e)))) (q (q (q (w 0x2af43b040298006 0x1e1c1fc80128083 0x156427d8019116e 0xd400180070aae) (w 0x10e0148037007e 0x3a025c0030f0d 0x15142a0804f8882 0x14242ab405189f6)) (q (w 0x15627d805480b3 0x10a030c0031065 0x10e014800700b2 0xfc00188c3116d) (w 0x18c028801880c7 0x14d40148035000e 0x1fc3b040298086 0x17405c40438f8e))) (q (q (w 0x9f2028c017006a 0x1c400188b716d6 0x12c01f806100a2 0x14600b8029000a) (w 0x6e042801b0069 0x92031c029002e 0xbfc371869f01f6 0xcf402386050522)) (q (w 0x114011827d066e 0x22f445b82310476 0xe440318071145e 0xc01d817500a2) (w 0x140258037007e 0x8e03080170052 0x1543d383c10f8d 0x1c01780190222))))) (q (q (q (q (w 0x1c401180610006 0xa4002804b007e 0x292c0c34025802e 0x1f1c3d3814903d2) (w 0xc5c25c84fb0222 0xd4001800700e6 0x2140f580050096 0xa40118025002e)) (q (w 0xdc401a402380c2 0x20c012c023002e 0x15a014c023002e 0x8c00b83590072) (w 0x7b4020402f8002 0xbbc05a809c806f 0x2941f5865100a6 0xdc3e3854703ca))) (q (q (w 0x99401683670282 0x401a80170006 0xec00380230662 0xa401f802f0096) (w 0x5c1ac8024805b 0x125430940258046 0x1e9c25a84071302 0xd9c0f681e90ec2)) (q (w 0xa4c45885f104ca 0xc00388b70f8e 0xe8401f803b0052 0xe7422383a301ca) (w 0xd400b8023005a 0x1e1a012c0250096 0x8c01a80170566 0x2bc02740298006)))) (q (q (q (w 0xdda016c4fb138a 0x3141ba8113040a 0x1c4c24e802b0dfe 0x13422e82830896) (w 0x641fc82870342 0xa40108071005a 0x1c43588bd116e 0xfc01a80170006)) (q (w 0x9601284c70046 0x94011808b0069 0x186c5e04023802e 0x22c42e0856500b6) (w 0xbcc3b0806f0152 0x8c33083b3003a 0xc000800d007e 0x12c0038017006a))) (q (q (w 0xabc004800e801b 0x341c884db0282 0x2714011866100c2 0x1c01a80b30002) (w 0xd415980030096 0x3a004c04b002e 0x20ca006c0d30a92 0x343e381590566)) (q (w 0x16401684410032 0xd400180b30012 0x2600380170096 0x4c11c80111161) (w 0x26414a805f07ea 0x151c15882290282 0xe443e3893b09b6 0x23fc0ff83b50f66)))))) (q (q (q (q (q (w 0x994000803f000e 0x240c080030076 0xd402e802300ea 0x2cac3b0400d802e) (w 0x1602008c96b03da 0xac404a85f100ce 0x150400e80110f8e 0x27fc0638341001e)) (q (w 0xc0048007001a 0x8c03a80010076 0x3600b803500ba 0xc00680211065) (w 0x1f1a006c017006a 0x18405087b3062e 0x340c08035002e 0x2fa007c0030012))) (q (q (w 0x1f1c2a381e5157a 0x18aa008c141006e 0x111c2f881ed002a 0xe8c1ce80e50f8e) (w 0x3c13d807b0022 0x17042b283410596 0x994006801f06ce 0x5c00380010076)) (q (w 0xfc0c08023006a 0xca006c0030012 0xfc01a800f8092 0x4600480190006) (w 0xb400c8bff0015 0xd40068009000e 0x20cc04183b88017 0xd400b805d0016)))) (q (q (q (w 0xcfc1da400b8006 0x81c45885c106e6 0xfec1b882f3077a 0x1a4584876107ea) (w 0x52c29f806b00f2 0x21ac0118589002e 0x44419801900e2 0xd40068009005a)) (q (w 0xfc00585bd000e 0x300441940138006 0xf430c859e802b 0x7fc11485c10aca) (w 0x2a41ba82631162 0x4c3e3801505aa 0xb400888330cc6 0x3400585bd00e2))) (q (q (w 0xd400b8003000e 0x26004803f0046 0x3b2005c0170036 0xec5c280bb0406) (w 0x64524802d0c62 0x22f40ac8149072e 0x22c401a808b00c2 0x1c00585bd0006)) (q (w 0x5c00480050096 0x1264064400d807e 0x22c402a803b10ae 0x1402580070016) (w 0xc3e3803f0012 0x3c00c4011802e 0xc01a8011001f 0x5c00480050096))))) (q (q (q (w 0x3c01a4011807e 0x24002804b007e 0x42007c003002e 0xd40458061001a) (w 0x732006c0170012 0x8a401383ab06fe 0x1f1c0a48695037a 0x22c3d383b50562)) (q (w 0x28c2b285c10cc2 0x7a425a80c88023 0x414018818d0ec2 0x1c4011800d0022) (w 0x184007802d0076 0x2c00180350116 0x24002804b000e 0x32a006c03f002e))) (q (q (w 0x6d40d381bd0282 0x7fc01887a701fe 0xdd43b08043073e 0xb5417982ed088e) (w 0x3c016803b001a 0x1c01a808b00c2 0x12c01f800b00e2 0xc00b8009000a)) (q (w 0x5845b78000800b 0x1c00188c1095e 0xa 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h41 h44 h58 h59 h60 h63 h64 h80 h81 h94 h110 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u62 := (R u64 (R u63 (R u60 Z3265 60) 63) 64)
  have u56 := (R u64 (R u63 (R u60 Z3269 60) 63) 64)
  have u48 := (R u64 (R u63 (R u60 Z3270 60) 63) 64)
  have u32 := (R u64 (R u63 (R u60 Z3271 60) 63) 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1968621 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4034,(R u1 Z3 1),(R u1 Z3 1)⟩,Z894,Z1787,Z2804⟩,⟨⟨Z177,Z4114,Z177,Z177⟩,(R u21 Z1052 21),(R u37 Z1971 37),(R (R (R Z3210 u94 94) u110 110) u128 128)⟩,⟨Z469,(R u57 Z1251 57),Z2254,Z3637⟩,⟨Z565,(R u85 Z1488 85),Z2590,Z3934⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4053,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z930 u81 81),Z1819,(R Z2906 u128 128)⟩,⟨⟨Z284,(R Z4135 u48 48),Z284,Z284⟩,(R Z1102 u150 150),Z2043,Z3327⟩,⟨Z496,Z1317,(R (R Z2299 u41 41) u173 173),Z3747⟩,⟨(R Z642 u5 5),Z1584,Z2643,Z3953⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4071 u32 32),(R u1 Z91 1),(R u1 Z91 1)⟩,Z969,Z1870,(R u121 Z2936 121)⟩,⟨⟨(R Z352 u69 69),(R (R Z4163 u56 56) u62 62),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1157 85),(R u121 Z2106 121),Z3471⟩,⟨Z512,Z1373,Z2409,Z3895⟩,⟨Z681,(R u37 (R u1 Z1678 1) 37),Z2674,Z3974⟩⟩,⟨⟨⟨Z147,Z4089,Z147,Z147⟩,(R (R Z1013 u28 28) u148 148),(R u37 Z1910 37),(R u121 Z3039 121)⟩,⟨(R (R Z429 u41 41) u137 137),Z1216,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3522⟩,⟨Z542,Z1434,(R u57 Z2490 57),(R Z3916 u62 62)⟩,⟨(R Z773 u80 80),Z1750,(R u101 (R u85 Z2742 85) 101),(R Z4009 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4038,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z899,Z1797,Z2838⟩,⟨⟨Z181,Z4118,Z181,Z181⟩,(R u85 Z1062 85),(R u101 Z1987 101),(R u64 (R u63 Z3221 63) 64)⟩,⟨Z474,(R u121 Z1271 121),Z2262,Z3645⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1506,Z2594,Z3940⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4057,(R u65 Z63 65),(R u65 Z63 65)⟩,Z936,(R (R Z1842 u44 44) u164 164),(R Z2910 u128 128)⟩,⟨⟨(R Z296 u69 69),Z4141,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1109 85),Z2049,Z3359⟩,⟨Z500,(R Z1337 u94 94),(R u101 Z2322 101),Z3769⟩,⟨Z648,Z1596,Z2647,Z3961⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4075 u32 32) u56 56),(R u1 Z104 1),(R u1 Z104 1)⟩,Z979,(R u37 Z1885 37),(R u121 Z2940 121)⟩,⟨(R Z375 u136 136),(R u85 Z1167 85),Z2135,Z3491⟩,⟨Z518,Z1390,Z2417,Z3901⟩,⟨(R Z692 u142 142),(R u101 (R u65 Z1704 65) 101),Z2680,Z3981⟩⟩,⟨⟨⟨Z156,(R Z4096 u56 56),Z156,Z156⟩,Z1026,(R u37 Z1914 37),Z3105⟩,⟨(R u65 Z441 65),Z1221,Z2201,Z3559⟩,⟨Z546,(R Z1446 u124 124),Z2541,Z3922⟩,⟨Z778,Z1755,Z2772,(R Z4019 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4042,(R u65 Z25 65),(R u65 Z25 65)⟩,Z908,Z1808,(R Z2856 u127 127)⟩,⟨⟨Z186,(R Z4124 u48 48),Z186,Z186⟩,(R u21 Z1077 21),(R u101 Z1997 101),(R (R u63 (R Z3237 u59 59) 63) u191 191)⟩,⟨Z478,(R Z1282 u81 81),(R Z2272 u124 124),Z3663⟩,⟨Z606,Z1553,(R (R Z2615 u59 59) u179 179),Z3945⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4061 u56 56),(R u65 Z67 65),(R u65 Z67 65)⟩,Z945,Z1846,(R u57 Z2927 57)⟩,⟨⟨Z331,(R Z4146 u62 62),Z331,Z331⟩,(R u21 Z1131 21),Z2055,Z3390⟩,⟨Z504,Z1341,(R (R Z2353 u48 48) u62 62),Z3794⟩,⟨Z657,(R (R Z1654 u94 94) u128 128),(R u60 Z2655 60),(R Z3966 u32 32)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4081,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z983 u81 81),(R u101 Z1891 101),(R u121 Z2944 121)⟩,⟨(R Z400 u80 80),(R u85 Z1171 85),(R Z2164 u110 110),Z3500⟩,⟨Z522,Z1421,(R Z2434 u127 127),Z3906⟩,⟨(R (R Z722 u94 94) u110 110),Z1727,(R Z2695 u124 124),Z3990⟩⟩,⟨⟨⟨Z161,Z4104,Z161,Z161⟩,Z1033,(R u101 Z1938 101),(R u121 Z3138 121)⟩,⟨(R u65 Z450 65),Z1226,Z2218,Z3602⟩,⟨Z554,(R u21 Z1456 21),(R (R Z2563 u58 58) u178 178),Z3926⟩,⟨(R (R Z800 u32 32) u48 48),Z1761,Z2792,Z4023⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4048 u62 62),Z35,Z35⟩,Z924,Z1813,Z2889⟩,⟨⟨Z191,(R Z4129 u56 56),Z191,Z191⟩,(R u21 Z1082 21),Z2011,Z3321⟩,⟨Z489,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2276,Z3670⟩,⟨Z615,(R u63 Z1573 63),Z2627,Z3949⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4067 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,Z957,Z1866,(R u121 Z2932 121)⟩,⟨⟨Z344,(R Z4154 u56 56),Z344,Z344⟩,(R u21 Z1142 21),(R u121 Z2093 121),Z3446⟩,⟨Z508,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2395,Z3825⟩,⟨(R Z669 u69 69),(R (R (R Z1658 u80 80) u94 94) u128 128),(R u60 Z2662 60),Z3970⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4085 u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,Z992,(R u101 (R Z1904 u69 69) 101),(R u121 Z2979 121)⟩,⟨Z406,Z1194,(R Z2168 u110 110),Z3506⟩,⟨Z531,Z1426,(R (R (R Z2485 u80 80) u110 110) u128 128),Z3910⟩,⟨(R Z748 u143 143),Z1734,(R u37 (R u21 Z2716 21) 37),(R Z3999 u48 48)⟩⟩,⟨⟨⟨Z172,Z4108,Z172,Z172⟩,Z1041,(R u37 Z1959 37),(R (R Z3206 u94 94) u128 128)⟩,⟨Z462,(R u57 Z1239 57),Z2222,Z3608⟩,⟨Z558,(R u21 Z1464 21),Z2583,Z3930⟩,⟨(R u21 (R u1 Z842 1) 21),Z1773,Z2796,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4035 u32 32),(R u1 Z5 1),(R u1 Z5 1)⟩,Z896,Z1788,Z2806⟩,⟨⟨Z178,(R Z4115 u48 48),Z178,Z178⟩,(R u21 Z1057 21),(R u37 Z1972 37),(R u64 (R u63 Z3214 63) 64)⟩,⟨Z471,Z1256,Z2256,Z3639⟩,⟨Z566,(R u85 Z1490 85),Z2591,Z3935⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4054,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z931 u81 81),Z1822,(R Z2907 u128 128)⟩,⟨⟨Z287,(R Z4136 u48 48),Z287,Z287⟩,(R u85 Z1103 85),Z2045,Z3328⟩,⟨Z497,Z1328,(R u101 Z2313 101),Z3749⟩,⟨(R Z644 u5 5),Z1585,Z2644,Z3954⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4072 u32 32),(R u1 Z92 1),(R u1 Z92 1)⟩,Z970,(R u37 Z1873 37),(R u121 Z2937 121)⟩,⟨Z353,(R u85 Z1158 85),(R u121 Z2109 121),Z3475⟩,⟨Z515,Z1375,Z2412,Z3896⟩,⟨Z683,(R u101 (R u65 Z1692 65) 101),Z2676,Z3975⟩⟩,⟨⟨⟨Z149,Z4090,Z149,Z149⟩,(R (R Z1014 u28 28) u148 148),(R u37 Z1911 37),(R u121 Z3040 121)⟩,⟨(R u65 Z434 65),Z1217,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3524⟩,⟨Z543,Z1437,Z2511,Z3918⟩,⟨(R Z774 u80 80),Z1752,(R u101 (R u85 Z2745 85) 101),(R Z4013 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4039,(R u65 Z19 65),(R u65 Z19 65)⟩,Z901,Z1799,Z2839⟩,⟨⟨Z182,Z4119,Z182,Z182⟩,(R u85 Z1066 85),(R u101 Z1988 101),(R u63 Z3225 63)⟩,⟨Z475,(R u121 Z1274 121),Z2264,Z3649⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1517,Z2606,Z3941⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4058,(R u65 Z64 65),(R u65 Z64 65)⟩,Z941,(R (R Z1843 u44 44) u164 164),(R Z2911 u128 128)⟩,⟨⟨(R Z297 u69 69),Z4142,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1112 85),Z2051,Z3372⟩,⟨Z501,Z1338,(R Z2325 u110 110),Z3773⟩,⟨Z651,(R Z1605 u127 127),(R u60 Z2649 60),Z3963⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4077 u32 32) u62 62),(R u65 Z116 65),(R u65 Z116 65)⟩,Z980,(R u37 (R Z1888 u5 5) 37),(R u121 Z2941 121)⟩,⟨(R Z376 u136 136),(R u85 Z1168 85),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3495⟩,⟨Z519,Z1391,Z2421,Z3902⟩,⟨(R Z695 u142 142),Z1712,Z2685,Z3983⟩⟩,⟨⟨⟨Z158,(R Z4099 u62 62),Z158,Z158⟩,Z1029,(R u101 Z1932 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u65 Z443 65),Z1222,Z2205,Z3560⟩,⟨Z547,Z1447,Z2551,Z3923⟩,⟨Z779,Z1758,(R (R Z2777 u56 56) u62 62),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4043,(R u65 Z27 65),(R u65 Z27 65)⟩,Z920,Z1809,(R Z2858 u127 127)⟩,⟨⟨Z187,Z4125,Z187,Z187⟩,(R u21 Z1078 21),(R u101 Z1998 101),Z3317⟩,⟨Z479,Z1288,(R Z2273 u124 124),Z3665⟩,⟨(R Z612 u80 80),(R u63 Z1566 63),(R (R Z2616 u59 59) u179 179),(R Z3946 u32 32)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4063 u62 62),(R u65 Z68 65),(R u65 Z68 65)⟩,Z946,Z1855,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z332,Z4148,Z332,Z332⟩,(R u21 Z1133 21),Z2056,Z3412⟩,⟨Z505,Z1355,(R Z2354 u62 62),Z3813⟩,⟨Z660,(R (R (R Z1655 u80 80) u94 94) u128 128),(R u60 Z2656 60),Z3967⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4082,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z985 u81 81),(R u101 Z1894 101),(R u121 Z2945 121)⟩,⟨(R Z403 u80 80),Z1180,(R Z2165 u110 110),Z3501⟩,⟨Z525,Z1422,(R (R Z2482 u110 110) u128 128),Z3907⟩,⟨(R (R (R Z723 u80 80) u94 94) u110 110),Z1728,(R Z2697 u124 124),Z3993⟩⟩,⟨⟨⟨Z163,(R Z4105 u48 48),Z163,Z163⟩,Z1037,(R u101 Z1941 101),(R u121 Z3150 121)⟩,⟨Z455,Z1228,Z2219,Z3603⟩,⟨Z555,(R u21 Z1458 21),(R (R Z2565 u58 58) u178 178),Z3927⟩,⟨(R (R Z801 u32 32) u48 48),Z1763,Z2793,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4050 u32 32),(R u1 Z37 1),(R u1 Z37 1)⟩,Z925,Z1814,Z2895⟩,⟨⟨Z192,(R Z4131 u62 62),Z192,Z192⟩,(R u21 Z1084 21),(R (R Z2032 u48 48) u56 56),Z3322⟩,⟨Z491,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2278 37),Z3689⟩,⟨(R Z616 u80 80),(R Z1574 u32 32),Z2639,Z3950⟩⟩,⟨⟨⟨Z87,(R Z4068 u32 32),Z87,Z87⟩,Z959,Z1867,(R u121 Z2933 121)⟩,⟨⟨Z346,(R Z4155 u56 56),Z346,Z346⟩,(R u21 Z1143 21),(R u121 Z2096 121),Z3449⟩,⟨Z509,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u63 Z2399 63),Z3854⟩,⟨(R Z670 u69 69),Z1659,Z2663,Z3971⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4086 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,Z993,Z1905,(R u121 Z2980 121)⟩,⟨(R u1 Z408 1),(R (R Z1206 u32 32) u56 56),(R Z2169 u110 110),Z3517⟩,⟨Z532,Z1428,(R (R Z2486 u80 80) u128 128),Z3912⟩,⟨Z762,Z1735,(R u37 (R u21 Z2719 21) 37),Z4001⟩⟩,⟨⟨⟨Z174,Z4109,Z174,Z174⟩,(R u21 Z1044 21),(R u37 Z1960 37),(R (R (R Z3207 u94 94) u110 110) u128 128)⟩,⟨Z463,(R u57 Z1242 57),Z2250,Z3613⟩,⟨Z559,(R u21 Z1467 21),Z2586,(R Z3931 u48 48)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1774,Z2797,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4036,(R u1 Z7 1),(R u1 Z7 1)⟩,Z897,Z1791,(R u63 Z2824 63)⟩,⟨⟨Z179,Z4116,Z179,Z179⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),(R u64 (R u63 Z3215 63) 64)⟩,⟨Z472,(R u121 Z1265 121),Z2258,Z3641⟩,⟨Z567,(R u85 Z1493 85),Z2592,(R Z3936 u56 56)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4055,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z932 u81 81),(R (R Z1839 u44 44) u164 164),Z2908⟩,⟨⟨Z290,(R (R Z4137 u48 48) u56 56),Z290,Z290⟩,(R u85 Z1106 85),Z2046,Z3351⟩,⟨Z498,(R Z1335 u94 94),(R u101 Z2317 101),Z3756⟩,⟨Z645,Z1587,Z2645,(R Z3957 u56 56)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4073 u32 32),(R u1 Z102 1),(R u1 Z102 1)⟩,Z971,(R u37 Z1879 37),(R u121 Z2938 121)⟩,⟨Z373,(R u85 Z1159 85),Z2112,Z3488⟩,⟨Z516,Z1388,Z2413,Z3897⟩,⟨Z687,(R u101 (R u65 Z1698 65) 101),Z2677,(R Z3977 u56 56)⟩⟩,⟨⟨⟨Z151,Z4092,Z151,Z151⟩,(R (R Z1015 u28 28) u148 148),(R u37 Z1912 37),(R u121 Z3041 121)⟩,⟨(R u65 Z437 65),Z1218,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3525⟩,⟨Z544,(R Z1444 u124 124),(R u121 Z2516 121),Z3919⟩,⟨(R Z775 u80 80),Z1753,(R u101 (R u85 Z2746 85) 101),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4040,(R u65 Z21 65),(R u65 Z21 65)⟩,Z903,Z1800,Z2842⟩,⟨⟨Z183,(R Z4120 u56 56),Z183,Z183⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1995 101),(R u63 Z3227 63)⟩,⟨Z476,(R u121 Z1277 121),Z2267,Z3651⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R Z1523 u32 32) u62 62),Z2610,Z3943⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4059,(R u65 Z65 65),(R u65 Z65 65)⟩,Z943,(R (R Z1844 u44 44) u164 164),(R u57 Z2923 57)⟩,⟨⟨(R Z298 u69 69),Z4143,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1128 u94 94),Z2052,Z3384⟩,⟨Z502,(R Z1339 u94 94),Z2336,Z3774⟩,⟨Z654,Z1637,Z2650,Z3964⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4079,(R u65 Z117 65),(R u65 Z117 65)⟩,Z981,(R u101 Z1889 101),(R u121 Z2942 121)⟩,⟨(R Z377 u136 136),(R u85 Z1169 85),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3496⟩,⟨Z520,Z1392,Z2426,(R Z3903 u32 32)⟩,⟨(R (R (R Z720 u80 80) u94 94) u110 110),Z1723,Z2686,Z3985⟩⟩,⟨⟨⟨Z159,(R Z4100 u62 62),Z159,Z159⟩,Z1030,(R u101 Z1934 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u65 Z447 65),Z1223,Z2215,Z3598⟩,⟨Z548,(R u21 Z1449 21),Z2560,Z3924⟩,⟨Z782,Z1759,Z2790,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4044,(R u65 Z32 65),(R u65 Z32 65)⟩,Z922,Z1810,Z2886⟩,⟨⟨Z188,Z4126,Z188,Z188⟩,(R u21 Z1080 21),(R u101 Z2000 101),Z3318⟩,⟨Z480,Z1296,(R Z2274 u124 124),Z3666⟩,⟨(R Z613 u80 80),(R u63 Z1571 63),(R (R Z2618 u59 59) u179 179),Z3947⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4065 u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,Z954,Z1859,(R u121 Z2930 121)⟩,⟨⟨Z334,(R Z4150 u56 56),Z334,Z334⟩,(R u21 Z1140 21),Z2057,Z3424⟩,⟨Z506,Z1358,Z2382,Z3817⟩,⟨Z663,(R (R (R Z1656 u80 80) u94 94) u128 128),Z2657,Z3968⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4083,(R u65 Z127 65),(R u65 Z127 65)⟩,Z989,(R u101 Z1895 101),(R u121 Z2977 121)⟩,⟨(R Z404 u80 80),Z1182,(R Z2166 u110 110),Z3503⟩,⟨Z528,Z1423,(R (R Z2483 u80 80) u110 110),Z3908⟩,⟨Z724,Z1729,(R Z2699 u124 124),Z3995⟩⟩,⟨⟨⟨Z164,Z4106,Z164,Z164⟩,Z1038,(R Z1957 u110 110),(R Z3155 u127 127)⟩,⟨Z459,Z1231,Z2220,Z3604⟩,⟨Z556,(R u21 Z1461 21),(R (R Z2567 u58 58) u178 178),Z3928⟩,⟨(R (R Z802 u32 32) u48 48),Z1765,Z2794,(R Z4025 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4051,(R u1 Z39 1),(R u1 Z39 1)⟩,Z927,Z1817,Z2897⟩,⟨⟨Z193,(R Z4133 u48 48),Z193,Z193⟩,(R u21 Z1085 21),(R (R Z2035 u48 48) u56 56),Z3323⟩,⟨Z492,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3742⟩,⟨(R Z617 u80 80),Z1580,Z2641,Z3951⟩⟩,⟨⟨⟨Z88,(R Z4069 u32 32),Z88,Z88⟩,Z962,Z1868,(R u121 Z2934 121)⟩,⟨⟨(R Z348 u69 69),(R Z4158 u62 62),(R Z348 u69 69),(R Z348 u69 69)⟩,(R Z1154 u151 151),(R u121 Z2100 121),Z3469⟩,⟨Z510,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2400,Z3866⟩,⟨Z671,(R u37 (R u1 Z1666 1) 37),(R u60 Z2667 60),(R Z3972 u48 48)⟩⟩,⟨⟨⟨Z139,Z4087,Z139,Z139⟩,Z995,(R u37 Z1906 37),(R u121 Z2981 121)⟩,⟨(R u1 Z414 1),Z1213,Z2170,Z3519⟩,⟨Z533,Z1431,(R (R (R Z2487 u80 80) u110 110) u128 128),Z3913⟩,⟨Z764,Z1737,(R u37 (R u21 Z2720 21) 37),Z4003⟩⟩,⟨⟨⟨Z175,(R Z4110 u56 56),Z175,Z175⟩,(R u21 Z1046 21),(R u37 Z1969 37),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩,⟨Z465,(R u57 Z1245 57),Z2251,Z3632⟩,⟨Z560,(R Z1470 u157 157),Z2588,Z3932⟩,⟨(R u21 (R u1 Z849 1) 21),Z1782,Z2802,(R Z4030 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4037,(R u1 Z9 1),(R u1 Z9 1)⟩,Z898,Z1796,(R Z2829 u56 56)⟩,⟨⟨Z180,Z4117,Z180,Z180⟩,(R u85 Z1060 85),(R u101 Z1986 101),(R u64 (R u63 Z3219 63) 64)⟩,⟨Z473,(R u121 Z1268 121),Z2260,Z3644⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1496 u94 94),Z2593,(R Z3938 u62 62)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4056 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z934 u81 81),(R (R Z1840 u44 44) u164 164),(R Z2909 u128 128)⟩,⟨⟨Z291,(R (R Z4139 u48 48) u62 62),Z291,Z291⟩,(R u85 Z1108 85),Z2048,Z3353⟩,⟨Z499,(R Z1336 u94 94),(R u101 Z2320 101),Z3765⟩,⟨Z647,Z1591,Z2646,(R Z3959 u62 62)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4074 u32 32),(R u1 Z103 1),(R u1 Z103 1)⟩,Z972,(R u37 Z1880 37),(R u121 Z2939 121)⟩,⟨(R Z374 u136 136),(R u85 Z1166 85),Z2117,Z3489⟩,⟨Z517,Z1389,Z2415,Z3900⟩,⟨Z691,(R u101 (R u65 Z1703 65) 101),Z2679,(R Z3979 u62 62)⟩⟩,⟨⟨⟨Z155,(R Z4095 u56 56),Z155,Z155⟩,Z1020,(R u37 Z1913 37),(R (R Z3050 u124 124) u127 127)⟩,⟨(R u65 Z440 65),Z1219,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3545⟩,⟨Z545,(R Z1445 u124 124),(R Z2537 u81 81),Z3920⟩,⟨Z776,Z1754,Z2753,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4041 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,Z906,Z1801,Z2851⟩,⟨⟨Z185,(R Z4122 u62 62),Z185,Z185⟩,Z1076,(R u101 Z1996 101),(R u63 Z3231 63)⟩,⟨Z477,(R u121 Z1280 121),(R Z2270 u124 124),Z3661⟩,⟨Z593,(R (R Z1524 u32 32) u62 62),Z2613,Z3944⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4060,(R u65 Z66 65),(R u65 Z66 65)⟩,Z944,Z1845,(R u57 Z2925 57)⟩,⟨⟨(R Z326 u5 5),(R Z4144 u56 56),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1130 21),Z2054,Z3385⟩,⟨Z503,(R Z1340 u94 94),Z2347,Z3793⟩,⟨Z656,(R (R Z1653 u80 80) u94 94),Z2651,Z3965⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4080,(R u65 Z118 65),(R u65 Z118 65)⟩,Z982,(R u101 Z1890 101),(R u121 Z2943 121)⟩,⟨Z398,(R u85 Z1170 85),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3498⟩,⟨Z521,Z1393,(R Z2432 u127 127),Z3905⟩,⟨(R (R (R Z721 u80 80) u94 94) u110 110),Z1726,Z2692,(R Z3987 u32 32)⟩⟩,⟨⟨⟨Z160,Z4103,Z160,Z160⟩,Z1032,(R u101 Z1937 101),(R u121 Z3137 121)⟩,⟨(R u65 Z449 65),Z1224,Z2217,Z3601⟩,⟨Z550,(R u21 Z1452 21),(R (R Z2562 u58 58) u178 178),(R Z3925 u32 32)⟩,⟨Z788,Z1760,Z2791,Z4022⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4046 u56 56),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z923,Z1811,Z2888⟩,⟨⟨Z189,Z4128,Z189,Z189⟩,(R u21 Z1081 21),Z2009,Z3319⟩,⟨Z488,Z1305,(R Z2275 u124 124),Z3668⟩,⟨(R Z614 u80 80),(R u63 Z1572 63),(R (R Z2619 u59 59) u179 179),Z3948⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4066 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,Z956,Z1865,(R u121 Z2931 121)⟩,⟨⟨Z335,(R Z4152 u62 62),Z335,Z335⟩,(R u21 Z1141 21),Z2060,Z3427⟩,⟨Z507,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u63 Z2394 63),Z3823⟩,⟨(R Z665 u69 69),(R (R Z1657 u80 80) u128 128),(R u60 Z2661 60),Z3969⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4084,(R u65 Z128 65),(R u65 Z128 65)⟩,Z990,(R u101 Z1898 101),(R u121 Z2978 121)⟩,⟨(R Z405 u80 80),Z1188,Z2167,Z3505⟩,⟨Z530,Z1425,(R (R (R Z2484 u80 80) u110 110) u128 128),(R Z3909 u48 48)⟩,⟨Z731,Z1732,(R u37 (R u21 Z2710 21) 37),Z3997⟩⟩,⟨⟨⟨Z165,Z4107,Z165,Z165⟩,Z1040,Z1958,(R (R Z3205 u110 110) u128 128)⟩,⟨Z460,Z1235,Z2221,Z3606⟩,⟨Z557,(R u21 Z1462 21),Z2580,Z3929⟩,⟨(R u21 (R u1 Z836 1) 21),Z1770,Z2795,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4052,(R u1 Z42 1),(R u1 Z42 1)⟩,Z929,Z1818,Z2901⟩,⟨⟨(R Z272 u5 5),(R Z4134 u48 48),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1086 21),Z2042,Z3325⟩,⟨Z495,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2296 37),Z3746⟩,⟨(R Z640 u5 5),Z1582,Z2642,(R Z3952 u48 48)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4070 u32 32) u48 48),(R u1 Z90 1),(R u1 Z90 1)⟩,Z967,Z1869,(R u121 Z2935 121)⟩,⟨⟨(R Z349 u69 69),(R Z4159 u62 62),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1156 85),(R u121 Z2102 121),Z3470⟩,⟨Z511,Z1372,(R u63 Z2401 63),Z3868⟩,⟨Z680,(R u37 (R u1 Z1672 1) 37),(R Z2670 u56 56),Z3973⟩⟩,⟨⟨⟨Z141,Z4088,Z141,Z141⟩,(R (R Z1011 u28 28) u148 148),(R u37 Z1907 37),(R u121 Z2982 121)⟩,⟨(R u1 Z420 1),Z1215,Z2188,Z3521⟩,⟨Z539,Z1432,Z2488,(R Z3914 u56 56)⟩,⟨(R Z771 u80 80),Z1749,(R u101 (R u85 Z2736 85) 101),Z4006⟩⟩,⟨⟨⟨Z176,(R Z4112 u62 62),Z176,Z176⟩,(R u21 Z1050 21),(R u37 Z1970 37),(R (R Z3209 u94 94) u110 110)⟩,⟨Z466,(R u57 Z1248 57),Z2253,Z3635⟩,⟨Z562,(R u85 Z1487 85),Z2589,Z3933⟩,⟨Z883,Z1785,Z2803,(R Z4032 u62 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
