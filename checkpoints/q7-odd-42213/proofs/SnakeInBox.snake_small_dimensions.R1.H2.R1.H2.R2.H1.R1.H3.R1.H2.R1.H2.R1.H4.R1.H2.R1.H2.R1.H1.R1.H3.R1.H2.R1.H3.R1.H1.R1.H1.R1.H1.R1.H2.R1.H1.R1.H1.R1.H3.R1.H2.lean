import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s1465720 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125354929586206) (lf 57349) (lf 57349)) (lf 7449600047) (lf 119311441748167) (lf 17114816699)) (node (node (lf 9961593105863934074886) (lf 16107724912) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 68723570860085) (lf 139103053652125) (lf 3449251)) (node (lf 963857191810515078) (lf 47834057990151) (lf 107598678076773038304280644) (lf 3408201)) (node (lf 1351843) (lf 16040845519) (lf 140203907735727) (lf 3375485))) (node (node (node (lf 4630683653) (lf 14362632278) (lf 4630683653) (lf 4630683653)) (lf 62125695672361) (lf 6376104027) (lf 1153060609606910172)) (node (node (lf 7674638256168252833928) (lf 15772336214) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1564735) (lf 69825364418639) (lf 3375385)) (node (lf 120407060603027) (lf 1477224662940811272) (lf 15973531814) (lf 3424597)) (node (lf 125355869642914) (lf 132506252353743) (lf 132507192107217) (lf 116557896908816))) (node (node (node (lf 2617434119) (lf 548904) (lf 2617434119) (lf 2617434119)) (lf 12550824083) (lf 68725987057755) (lf 141304358887647)) (node (node (lf 29139004465171) (lf 16108052592) (lf 29139004465171) (lf 29139004465171)) (lf 21475344444) (lf 140202699579551) (lf 3309863)) (node (lf 8117288054694580748428) (lf 1679437) (lf 62129722662989) (lf 3440993)) (node (lf 483373) (lf 14698586323) (lf 1007699) (lf 14227767320))) (node (node (node (lf 2751537159) (lf 15301640244) (lf 2751537159) (lf 2751537159)) (lf 12013854871) (lf 105181121517887267174711324) (lf 17249050849)) (node (lf 116558232961156) (lf 5167947781) (lf 141302345490593) (lf 3391797)) (node (lf 122608365592719) (lf 1695823) (lf 139104127590573) (lf 3244399)) (node (lf 11879686309) (lf 117112149942421) (lf 7852564565) (lf 116558702215196)))) (node (node (node (node (lf 1335429) (lf 139648580960286) (lf 1335429) (lf 1335429)) (lf 16040468655) (lf 118211661586583) (lf 68726792364093)) (node (node (lf 927837190414786694) (lf 17047249022) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094009373) (lf 9298154428528259072156) (lf 3358983)) (node (lf 153933305790484) (lf 13893165191) (lf 125909316706469) (lf 3539273)) (node (lf 1351717) (lf 1712209) (lf 140203773255855) (lf 3473789))) (node (node (node (lf 11074084997) (lf 15302156388) (lf 11074084997) (lf 11074084997)) (lf 62125695639569) (lf 14967087323) (lf 1153060608667254972)) (node (node (lf 82814444134824463330082835) (lf 125359358771296) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8523341871) (lf 123710025195679) (lf 3490073)) (node (lf 1286173) (lf 630851) (lf 7047258153) (lf 3359063)) (node (lf 1324083581831888902) (lf 123709085556881) (lf 1153054011731837104) (lf 9664552976))) (node (node (node (lf 9597689991) (lf 15033172008) (lf 9597689991) (lf 9597689991)) (lf 11363464594523139899412) (lf 68725718605853) (lf 1153061709118554334)) (node (node (lf 46731190542357) (lf 17047576702) (lf 46731190542357) (lf 46731190542357)) (lf 1597507) (lf 9371954918371161129118) (lf 3424553)) (node (lf 8117414157133615890572) (lf 7315497029) (lf 68726792429645) (lf 3539297)) (node (lf 1433773) (lf 14698569875) (lf 679987) (lf 876568))) (node (node (node (lf 22541666230281) (lf 16912449588) (lf 22541666230281) (lf 22541666230281)) (lf 12685107379) (lf 139103053766869) (lf 3162371)) (node (lf 17044108140551) (lf 55531042086981) (lf 123709622460577) (lf 3522869)) (node (lf 8191210140627843104910) (lf 7449731143) (lf 8855504637150434525356) (lf 3375473)) (node (lf 12684992677) (lf 990910679573217428) (lf 2105561) (lf 10469859356)))) (node (node (node (node (lf 1597575) (lf 1335348) (lf 1597575) (lf 1597575)) (lf 16040583343) (lf 999917878962077846) (lf 14020088513050138345532)) (node (node (lf 97316510998665) (lf 14227955796) (lf 97316510998665) (lf 97316510998665)) (lf 68723570810909) (lf 53332690034719) (lf 3391763)) (node (lf 1269787) (lf 7047012421) (lf 129757741613220) (lf 3260747)) (node (lf 55528894308389) (lf 6510223437) (lf 62129856946225) (lf 3383707))) (node (node (node (lf 11074183301) (lf 1925283) (lf 11074183301) (lf 11074183301)) (lf 97318457409680) (lf 14967070931) (lf 14093884496544902529118)) (node (node (lf 10403111059) (lf 138553498501216) (lf 10403111059) (lf 10403111059)) (lf 17114325179) (lf 140202833862863) (lf 3522845)) (node (lf 121506840682651) (lf 1695949) (lf 876643) (lf 3490135)) (node (lf 57727649128485) (lf 1008921229322190992) (lf 974965) (lf 10469212184))) (node (node (node (lf 13355835527) (lf 16107044904) (lf 13355835527) (lf 13355835527)) (lf 11363716799950764670996) (lf 68725987057741) (lf 1148555359906676926)) (node (lf 29139004465157) (lf 811075) (lf 193520556818524) (lf 3162411)) (node (lf 10551960982613777399822) (lf 15906513101) (lf 110016824868412175078228012) (lf 3457381)) (node (lf 1532079) (lf 12544308438262509879364) (lf 2056371) (lf 17046683672))) (node (node (node (lf 9195012228) (lf 14362001475) (lf 9195012228) (lf 9195012228)) (lf 16845889723) (lf 139103322218709) (lf 3227907)) (node (lf 10256777031044682629126) (lf 125907840311429) (lf 9445746397716005126304) (lf 3408193)) (node (lf 123705863954589) (lf 100949364644900102929432590) (lf 69826572574799) (lf 3482023)) (node (lf 15906218125) (lf 1761367) (lf 8389615707) (lf 10603487262)))) (node (node (node (node (lf 1089541) (lf 1597603) (lf 1089541) (lf 1089541)) (lf 3288719401) (lf 15101272279) (lf 141304224768221)) (node (node (lf 7674566190327676371080) (lf 139652204838996) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 103916332482716) (lf 69825498701903) (lf 3277077)) (node (lf 87421711769747) (lf 7047012361) (lf 16040648871) (lf 3440975)) (node (lf 88255274378863047984037892) (lf 6510223377) (lf 13577312605488510795824) (lf 3539327))) (node (node (node (lf 1543577607) (lf 16912769148) (lf 1543577607) (lf 1543577607)) (lf 3557187603) (lf 16846119067) (lf 14093884494345342271550)) (node (node (lf 1220629) (lf 131956697071716) (lf 1220629) (lf 1220629)) (lf 17114325151) (lf 122610245099679) (lf 3227941)) (node (lf 103914386137229) (lf 1794255) (lf 1925347) (lf 3293533)) (node (lf 10920940892388331929608) (lf 5704933395) (lf 1007735) (lf 327704))) (node (node (node (lf 7305658333200028598407) (lf 1597492) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1564839) (lf 68725718556701) (lf 17249067249)) (node (lf 83418980840616371454885892) (lf 1859779) (lf 123710025212121) (lf 3309867)) (node (lf 122606352326807) (lf 13758931085) (lf 139104396091597) (lf 3244397)) (node (lf 4094042157) (lf 12544308438262509764628) (lf 137454121795762) (lf 10469310492))) (node (node (node (lf 112710479126669) (lf 15301640259) (lf 112710479126669) (lf 112710479126669)) (lf 1548349) (lf 139103322218653) (lf 3318163)) (node (lf 10671546503) (lf 1026937276495052932) (lf 1876195) (lf 3522881)) (node (lf 303139) (lf 14027448463) (lf 17114734831) (lf 3252619)) (node (lf 7449485359) (lf 12618104422856248672278) (lf 17114833147) (lf 13087522846))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10604077086) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449468943) (lf 122610110881991) (lf 16846119099)) (node (node (lf 87420906365063) (lf 16912449603) (lf 87420906365063) (lf 87420906365063)) (lf 4094074925) (lf 9298167940976811344076) (lf 3482023)) (node (lf 13745439023113) (lf 12027664488512300269574) (lf 107598678076773038304280612) (lf 3424585)) (node (lf 1368227) (lf 14966972559) (lf 17114718415) (lf 3391869))) (node (node (node (lf 4630814725) (lf 15033172003) (lf 4630814725) (lf 4630814725)) (lf 7583703085) (lf 6241869907) (lf 1153060609606910140)) (node (node (lf 1204243) (lf 131955757547606) (lf 1204243) (lf 1204243)) (lf 4228341791) (lf 69825364418591) (lf 3408153)) (node (lf 102815008776339) (lf 1477237857080344584) (lf 130857051930790) (lf 3473749)) (node (lf 1026915284114751620) (lf 123709085573265) (lf 132507192107185) (lf 117657408552976))) (node (node (node (lf 4764917767) (lf 1597480) (lf 4764917767) (lf 4764917767)) (lf 33538661834789) (lf 53332555816989) (lf 141304358887615)) (node (node (lf 46732801122323) (lf 16912449643) (lf 46732801122323) (lf 46732801122323)) (lf 175926021685296) (lf 140202699514015) (lf 3326247)) (node (lf 8117414157133615939732) (lf 6241787981) (lf 62129722662957) (lf 3473761)) (node (lf 483375) (lf 14295916691) (lf 1007667) (lf 14362001432))) (node (node (node (lf 22541666164741) (lf 876596) (lf 22541666164741) (lf 22541666164741)) (lf 104465551376534) (lf 123709890978005) (lf 141304224686305)) (node (lf 1237015) (lf 6778691653) (lf 123709890961617) (lf 3424565)) (node (lf 7010483411371519295630) (lf 5436465223) (lf 130307497500845) (lf 3285391)) (node (lf 12685025453) (lf 121510599237829) (lf 7852564533) (lf 117658213859356)))) (node (node (node (node (lf 1597573) (lf 327715) (lf 1597573) (lf 1597573)) (lf 12819226791) (lf 999917878962176198) (lf 14020088513050675347548)) (node (node (lf 927837191354310790) (lf 117661971955796) (lf 927837191354310790) (lf 927837191354310790)) (lf 8389107757) (lf 1826911) (lf 3383707)) (node (lf 1261021641035644936) (lf 14430036103) (lf 129757741859012) (lf 3162443)) (node (lf 29140078370853) (lf 6510223439) (lf 9372026984762365821102) (lf 3506557))) (node (node (node (lf 13221568645) (lf 876579) (lf 13221568645) (lf 13221568645)) (lf 7583703057) (lf 14832853203) (lf 2089087)) (node (node (lf 10134659219) (lf 15033262176) (lf 10134659219) (lf 10134659219)) (lf 8523341855) (lf 123710025162959) (lf 3522841)) (node (lf 51129237069845) (lf 647235) (lf 7584161833) (lf 3408215)) (node (lf 1433767) (lf 132505178579089) (lf 1085498367919390896) (lf 131951059927056))) (node (node (node (lf 11208302727) (lf 15301640232) (lf 11208302727) (lf 11208302727)) (lf 11363716799950764785700) (lf 53332555767885) (lf 1153061709118554302)) (node (node (lf 29138736029701) (lf 138554572243056) (lf 29138736029701) (lf 29138736029701)) (lf 565315) (lf 1843297) (lf 3457321)) (node (lf 1302559) (lf 7315628109) (lf 68726792429613) (lf 3375461)) (node (lf 1532077) (lf 8043744303020015894674) (lf 111830139851395718072385586) (lf 1925144))) (node (node (node (lf 1677860873) (lf 17046683700) (lf 1677860873) (lf 1677860873)) (lf 12685107355) (lf 121510733455517) (lf 3187075)) (node (lf 47830836387863) (lf 55531042021381) (lf 9445746397716005191888) (lf 3277119)) (node (lf 8191210140627843072142) (lf 5302181903) (lf 9298240007368015970476) (lf 3408241)) (node (lf 11611185293) (lf 972894631594852500) (lf 2097368) (lf 131951865233436)))) (node (node (node (node (lf 1335443) (lf 548899) (lf 1335443) (lf 1335443)) (lf 16040452239) (lf 999917328870719638) (lf 114852565098911132447113276)) (node (node (lf 114908697043081) (lf 15772319828) (lf 114908697043081) (lf 114908697043081)) (lf 68723570745373) (lf 53332690001999) (lf 3522835)) (node (lf 17044376608787) (lf 4765294601) (lf 16040878279) (lf 3293515)) (node (lf 55528088969221) (lf 7583965261) (lf 13577312605488510992464) (lf 3408255))) (node (node (node (lf 13221666949) (lf 16107044899) (lf 13221666949) (lf 13221666949)) (lf 131953275027628) (lf 16846151899) (lf 14093884496544902529086)) (node (node (lf 12013723795) (lf 139653010145376) (lf 12013723795) (lf 12013723795)) (lf 140200551866527) (lf 123710025097375) (lf 3359007)) (node (lf 86322065875085) (lf 1679555) (lf 1007723) (lf 3539287)) (node (lf 10920688686960707141640) (lf 1728595) (lf 1007733) (lf 10603446296))) (node (node (node (lf 11208417415) (lf 16912449576) (lf 11208417415) (lf 11208417415)) (lf 1564851) (lf 53332555702301) (lf 17249067261)) (node (lf 46732801187861) (lf 1614019) (lf 1585320401457348688) (lf 3195179)) (node (lf 10551960982613777367054) (lf 14027432077) (lf 139104396091621) (lf 3506533)) (node (lf 1053944579064430754) (lf 12544200348022960848916) (lf 1859795) (lf 86871887822876))) (node (node (node (lf 86321394720901) (lf 14362894422) (lf 86321394720901) (lf 86321394720901)) (lf 12550824091) (lf 123709890928797) (lf 3252619)) (node (lf 10671546515) (lf 125908377182341) (lf 9445746397715736690848) (lf 3440961)) (node (lf 123705863954577) (lf 14027448519) (lf 69826572574767) (lf 3506545)) (node (lf 1433647) (lf 52232641372183) (lf 8389615675) (lf 10940039198)))) (node (node (node (node (lf 1409359877) (lf 14227767331) (lf 1409359877) (lf 1409359877)) (lf 62125695688745) (lf 15101272277) (lf 139105067180221)) (node (node (lf 7674638247921714299016) (lf 123159664394326) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 138551150198956) (lf 53332689936415) (lf 3293461)) (node (lf 102815008792731) (lf 5436383241) (lf 15973761222) (lf 3178833)) (node (lf 88255274414894044026257412) (lf 7583965201) (lf 13577312605488242360368) (lf 9663873040))) (node (node (node (lf 2617319431) (lf 17046683683) (lf 2617319431) (lf 2617319431)) (lf 11289668610479358230546) (lf 9224371956933029675162) (lf 115457101795695841518534718)) (node (node (lf 15944596496403) (lf 138553766936676) (lf 15944596496403) (lf 15944596496403)) (lf 140200551768223) (lf 140202699612319) (lf 3309861)) (node (lf 121508719730837) (lf 1925327) (lf 2056427) (lf 3318163)) (node (lf 10920940892388331913224) (lf 6107619411) (lf 974931) (lf 426008))) (node (node (node (lf 1122313) (lf 14227767348) (lf 1122313) (lf 1122313)) (lf 1564823) (lf 68725718491165) (lf 17249067233)) (node (lf 117108525670547) (lf 1613893) (lf 141302345490653) (lf 3326251)) (node (lf 122606352326799) (lf 15906611405) (lf 139104396091565) (lf 3309933)) (node (lf 7315267629) (lf 121510599237843) (lf 8389566565) (lf 10469408796))) (node (node (node (lf 112711552868493) (lf 15302418532) (lf 112711552868493) (lf 112711552868493)) (lf 4094124085) (lf 139103053717709) (lf 3326211)) (node (lf 118208171532423) (lf 1630279) (lf 1876069) (lf 3547567)) (node (lf 319523) (lf 14966972615) (lf 16175194319) (lf 3449251)) (node (lf 4228243495) (lf 12618104419007622332438) (lf 16980599003) (lf 116558836432926))))) (node (node (node (node (node (lf 1106053) (lf 131951999451166) (lf 1106053) (lf 1106053)) (lf 11879702695) (lf 119311441649815) (lf 9372081034554964132026)) (node (node (lf 96217938927759) (lf 16913031292) (lf 96217938927759) (lf 96217938927759)) (lf 4094074909) (lf 8265136760400524181660) (lf 3514795)) (node (lf 1261021641035644936) (lf 14430101703) (lf 107598678058756990325784612) (lf 3457353)) (node (lf 1466531) (lf 16040714383) (lf 17114718383) (lf 3416479))) (node (node (node (lf 9463472261) (lf 15033720928) (lf 9463472261) (lf 9463472261)) (lf 3288670225) (lf 6241869851) (lf 1153060609606779068)) (node (node (lf 1543675923) (lf 138552827412566) (lf 1543675923) (lf 1543675923)) (lf 8523341883) (lf 123710025195735) (lf 3424537)) (node (lf 120409073901723) (lf 1477237857751449608) (lf 7584161893) (lf 3490133)) (node (lf 125355399856260) (lf 132505178595473) (lf 141303419347121) (lf 123154966773776))) (node (node (node (lf 4765048839) (lf 14227767336) (lf 4765048839) (lf 4765048839)) (lf 29140480991253) (lf 68725718605909) (lf 140204578824415)) (node (node (lf 15944596496389) (lf 16913358972) (lf 15944596496389) (lf 15944596496389)) (lf 21475344432) (lf 9371954918371161194702) (lf 3375401)) (node (lf 8117414157133615939724) (lf 7315529805) (lf 68727060930637) (lf 3490145)) (node (lf 876603) (lf 14698602707) (lf 811091) (lf 15033171992))) (node (node (node (lf 1677795333) (lf 1925172) (lf 1677795333) (lf 1677795333)) (lf 1531963) (lf 139103322218715) (lf 17248952545)) (node (lf 17044108140563) (lf 5704818693) (lf 123709890961569) (lf 3473717)) (node (lf 8191075032088930599054) (lf 6376005711) (lf 139104127393965) (lf 3309935)) (node (lf 11879686285) (lf 119311307415701) (lf 7852433461) (lf 123155772080156)))) (node (node (node (node (lf 1204359) (lf 1335336) (lf 1204359) (lf 1204359)) (lf 11745419407) (lf 999917878962176150) (lf 14020088513050675347516)) (node (node (lf 44533509398537) (lf 123159530176596) (lf 44533509398537) (lf 44533509398537)) (lf 8389107741) (lf 53332690034775) (lf 3293455)) (node (lf 153933305790472) (lf 963883583311200390) (lf 129757741858980) (lf 3195211)) (node (lf 55528357437477) (lf 7583965263) (lf 1974385) (lf 3539325))) (node (node (node (lf 11074117765) (lf 1925155) (lf 11074117765) (lf 11074117765)) (lf 132503030849681) (lf 16846135515) (lf 69827243663423)) (node (node (lf 10403094675) (lf 15772418144) (lf 10403094675) (lf 10403094675)) (lf 11732696719070832476190) (lf 140202833862871) (lf 3293467)) (node (lf 51131384569877) (lf 745539) (lf 893035) (lf 3424599)) (node (lf 1368199) (lf 132506252353681) (lf 1153054011731607728) (lf 138548129792016))) (node (node (node (lf 13355786375) (lf 876584) (lf 13355786375) (lf 13355786375)) (lf 11363716799950764785684) (lf 68725987057749) (lf 1153061709118423230)) (node (node (lf 46730922074117) (lf 139654083887216) (lf 46730922074117) (lf 46730922074117)) (lf 581699) (lf 53332690051153) (lf 3506473)) (node (lf 52231030431767) (lf 14027432133) (lf 110016382146554406048989228) (lf 3391845)) (node (lf 1925293) (lf 1744981) (lf 2056419) (lf 16107044888))) (node (node (node (lf 2751602697) (lf 14227767363) (lf 2751602697) (lf 2751602697)) (lf 16845873339) (lf 139103053766813) (lf 3195139)) (node (lf 47830433718279) (lf 125908377247941) (lf 8302034753247350751392) (lf 3350935)) (node (lf 8191210140077751713934) (lf 7449862223) (lf 9298226494919463764140) (lf 3441009)) (node (lf 15906218149) (lf 990909030104334484) (lf 2056315) (lf 138548935098396)))) (node (node (node (node (lf 1597587) (lf 1597475) (lf 1597587) (lf 1597587)) (lf 8781505959783715618958) (lf 123709622509781) (lf 14020088509751603462204)) (node (node (lf 97317584773261) (lf 131955623329876) (lf 97317584773261) (lf 97317584773261)) (lf 139100906021021) (lf 69825498701911) (lf 3178773)) (node (lf 10404369013426501156891) (lf 7047094343) (lf 16040878247) (lf 3342667)) (node (lf 55528894341157) (lf 62128917192781) (lf 13577312605488510992432) (lf 3441023))) (node (node (node (lf 13221798021) (lf 16107462768) (lf 13221798021) (lf 13221798021)) (lf 1466419) (lf 14967070875) (lf 14093884496544902398014)) (node (node (lf 14161240211) (lf 15301697636) (lf 14161240211) (lf 14161240211)) (lf 12819226783) (lf 140202833862815) (lf 3522847)) (node (lf 103914386186381) (lf 1794253) (lf 1941739) (lf 3178845)) (node (lf 10920940892388331929636) (lf 5839167571) (lf 958547) (lf 286744))) (node (node (node (lf 13355901063) (lf 17046683688) (lf 13355901063) (lf 13355901063)) (lf 1466535) (lf 68725987057693) (lf 141304359002353)) (node (lf 46732801122309) (lf 1630403) (lf 193520556818512) (lf 3244331)) (node (lf 88521357615255) (lf 14832738501) (lf 132507057823949) (lf 3539301)) (node (lf 1417261) (lf 12544308438262509879316) (lf 1859763) (lf 10469269532))) (node (node (node (lf 112709673787525) (lf 15033172035) (lf 112709673787525) (lf 112709673787525)) (lf 16845856923) (lf 139103322218701) (lf 3260675)) (node (lf 118208171532435) (lf 954875284410613892) (lf 9445746396616225063072) (lf 3473729)) (node (lf 123705863938193) (lf 14966989007) (lf 13503521126143666798638) (lf 3539313)) (node (lf 3288719399) (lf 12618104422856248672326) (lf 8523833435) (lf 10603528222)))) (node (node (node (node (lf 4630585349) (lf 14228414548) (lf 4630585349) (lf 4630585349)) (lf 7583703087) (lf 123159866687700) (lf 141304224653533)) (node (node (lf 7674638256168252850316) (lf 125358687682646) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 138551150198940) (lf 69825498701855) (lf 3211543)) (node (lf 120407194837147) (lf 7047094281) (lf 15973761190) (lf 3375445)) (node (lf 125905692565637) (lf 62128917192721) (lf 13577312604388730732592) (lf 9664004112))) (node (node (node (lf 4764803079) (lf 17046986878) (lf 4764803079) (lf 4764803079)) (lf 1532083) (lf 1810525) (lf 141304358985967)) (node (node (lf 29138736029715) (lf 139653278580836) (lf 29138736029715) (lf 29138736029715)) (lf 175926021685296) (lf 140202699579599) (lf 3211559)) (node (lf 121508719730829) (lf 1794243) (lf 1941613) (lf 3375457)) (node (lf 385069) (lf 5839151123) (lf 974899) (lf 548888))) (node (node (node (lf 22541666164743) (lf 14362001460) (lf 22541666164743) (lf 22541666164743)) (lf 1368215) (lf 105180088500219139439820828) (lf 141304358904033)) (node (lf 117108525670533) (lf 5704884293) (lf 123710025179345) (lf 3309875)) (node (lf 122606218076311) (lf 15906480269) (lf 132507057627309) (lf 3342701)) (node (lf 4094009381) (lf 119311307530437) (lf 8389566549) (lf 10469531676))) (node (node (node (lf 112711552966797) (lf 1597547) (lf 112711552966797) (lf 112711552966797)) (lf 4094124061) (lf 121510330736797) (lf 3350935)) (node (lf 14429708439) (lf 5839118407) (lf 59930430971941) (lf 3211591)) (node (lf 417827) (lf 16040714439) (lf 16175194287) (lf 3187075)) (node (lf 7449468967) (lf 12618104422856248573974) (lf 16980598971) (lf 117658348077086))))) (node (node (node (node (node (lf 1204357) (lf 138549069316126) (lf 1204357) (lf 1204357)) (lf 12819243183) (lf 122609976631495) (lf 2072701)) (node (node (lf 113810124972175) (lf 17046683715) (lf 113810124972175) (lf 113810124972175)) (lf 8389107765) (lf 9298167940976811278492) (lf 3547567)) (node (lf 1261021641035644936) (lf 118211393151111) (lf 107598678076773038304034852) (lf 3490121)) (node (lf 1859747) (lf 8781650092566125265038) (lf 16040714415) (lf 3441021))) (node (node (node (lf 10000343173) (lf 15301640227) (lf 10000343173) (lf 10000343173)) (lf 7583703081) (lf 6376087579) (lf 1139548160517701820)) (node (node (lf 5570224147) (lf 139652339056726) (lf 5570224147) (lf 5570224147)) (lf 4228243487) (lf 140202833862875) (lf 3473689)) (node (lf 981886983952621714) (lf 1477237857751433224) (lf 62129454227497) (lf 3539285)) (node (lf 1368103) (lf 132506252353741) (lf 1153054011731837136) (lf 125353990062096))) (node (node (node (lf 79187223900077411688054791) (lf 14362001448) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 33538661720085) (lf 51133398294557) (lf 140204578824383)) (node (node (lf 29139004497941) (lf 17046683755) (lf 29139004497941) (lf 29139004497941)) (lf 21475328048) (lf 8265145767599913156766) (lf 3408169)) (node (lf 8117414155484147122316) (lf 6241755205) (lf 68727060930605) (lf 3514795)) (node (lf 10994736881380318609442) (lf 14430134419) (lf 811059) (lf 15301640216))) (node (node (node (lf 2751537157) (lf 16107044916) (lf 2751537157) (lf 2751537157)) (lf 12819341499) (lf 123709890977949) (lf 1157564759124345056)) (node (lf 47830433718291) (lf 6778560517) (lf 141302345474257) (lf 3506485)) (node (lf 8191210140627843104918) (lf 7449747535) (lf 9298240007368016167084) (lf 3342703)) (node (lf 15906250925) (lf 990910679573217476) (lf 8523800663) (lf 125354795368476)))) (node (node (node (node (lf 1335431) (lf 426019) (lf 1335431) (lf 1335431)) (lf 16040452263) (lf 972895731106496662) (lf 14020088513050675216444)) (node (node (lf 114909770817679) (lf 125358553464916) (lf 114909770817679) (lf 114909770817679)) (lf 68723570810925) (lf 69825498701915) (lf 3358995)) (node (lf 153933305774088) (lf 5436399685) (lf 125909249589412) (lf 3244363)) (node (lf 29139809902597) (lf 62128917192783) (lf 62129856946257) (lf 3359103))) (node (node (node (lf 13221601413) (lf 1335403) (lf 13221601413) (lf 13221601413)) (lf 132503030833297) (lf 14832853147) (lf 69826438225983)) (node (node (lf 14161191059) (lf 131956428636256) (lf 14161191059) (lf 14161191059)) (lf 12819325087) (lf 123710025162911) (lf 3326235)) (node (lf 10478164998020038606868) (lf 12175328519692063703106) (lf 909419) (lf 3473751)) (node (lf 26940786647049) (lf 1080987069898670284) (lf 1153054011597390000) (lf 139647641436176))) (node (node (node (lf 11208351879) (lf 1925160) (lf 11208351879) (lf 11208351879)) (lf 11363716796102272647188) (lf 53332555767837) (lf 1153061708313116862)) (node (node (lf 46732801155093) (lf 139654889193596) (lf 46732801155093) (lf 46732801155093)) (lf 680003) (lf 1585320401457348688) (lf 3522857)) (node (lf 10551960982613777399830) (lf 14832771277) (lf 110016824881924623630434348) (lf 3424613)) (node (lf 1433763) (lf 51132995510293) (lf 2056403) (lf 16912449560))) (node (node (node (lf 2751668233) (lf 14228676692) (lf 2751668233) (lf 2751668233)) (lf 12819325107) (lf 123709890928845) (lf 3219847)) (node (lf 10256524826167014998022) (lf 117111747289221) (lf 9445746397716005191840) (lf 3375425)) (node (lf 88521357631633) (lf 7449731087) (lf 1957999) (lf 3457393)) (node (lf 15906349229) (lf 990910679573102740) (lf 8523849851) (lf 139648446742556)))) (node (node (node (node (lf 873787397950718084) (lf 1335363) (lf 873787397950718084) (lf 873787397950718084)) (lf 1450033) (lf 14564384981) (lf 141304224768237)) (node (node (lf 6493974569610265067656) (lf 138552693194836) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 139100905906333) (lf 53332690001951) (lf 3227925)) (node (lf 10404369013426366930962) (lf 5436399625) (lf 15235342503) (lf 3359055)) (node (lf 55528894275589) (lf 7584096337) (lf 111225344864161882050265136) (lf 3506559))) (node (node (node (lf 1105927) (lf 16912449571) (lf 1105927) (lf 1105927)) (lf 3959857203) (lf 14698569883) (lf 14093884496544365527102)) (node (node (lf 7748434236364146507923) (lf 15772450916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 17114325167) (lf 140202699612375) (lf 3178789)) (node (lf 121506572230797) (lf 1695939) (lf 1958123) (lf 3277149)) (node (lf 10920940888539839889416) (lf 6107603027) (lf 958515) (lf 1335320))) (node (node (node (lf 13356032135) (lf 548916) (lf 13356032135) (lf 13356032135)) (lf 1466519) (lf 68725718556749) (lf 141304359002337)) (node (lf 83418980732527781374738436) (lf 1728707) (lf 193520556802128) (lf 3260715)) (node (lf 105014166282395) (lf 15906480325) (lf 132507057823917) (lf 3178861)) (node (lf 3288703013) (lf 12544308434414017740820) (lf 1728691) (lf 10940022812))) (node (node (node (lf 95118293082253) (lf 15033983072) (lf 95118293082253) (lf 95118293082253)) (lf 9224227824150620029082) (lf 123709890863261) (lf 3293443)) (node (lf 14429642899) (lf 1026932878448541828) (lf 1859683) (lf 3506497)) (node (lf 1335331) (lf 16040730831) (lf 13503584176538449985582) (lf 3359091)) (node (lf 4228259887) (lf 12617996332616565440534) (lf 8523833403) (lf 10603626526)))) (node (node (node (node (lf 2483200005) (lf 14362001443) (lf 2483200005) (lf 2483200005)) (lf 3288703017) (lf 1794139) (lf 139104127525053)) (node (node (lf 7674638256168252850312) (lf 14362173526) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 138551150084252) (lf 69825364451415) (lf 3277079)) (node (lf 102814874558611) (lf 1477237857751449668) (lf 15168225446) (lf 3391829)) (node (lf 94569074278532) (lf 101553901350691461298487312) (lf 141303419363565) (lf 9664102416))) (node (node (node (lf 1543626759) (lf 426024) (lf 1543626759) (lf 1543626759)) (lf 1466515) (lf 53332555817045) (lf 141304358985951)) (node (node (lf 46730922074131) (lf 16107044971) (lf 46730922074131) (lf 46730922074131)) (lf 175926021685296) (lf 122609976598687) (lf 3227943)) (node (lf 6936696433977169445004) (lf 1053962173398220994) (lf 68727060930661) (lf 3408225)) (node (lf 368675) (lf 14430150867) (lf 1007715) (lf 1597464))) (node (node (node (lf 1677795335) (lf 15033172020) (lf 1677795335) (lf 1677795335)) (lf 12819259559) (lf 105181121531399715726917660) (lf 17249050865)) (node (lf 85771907383428) (lf 6778626117) (lf 123710025179297) (lf 3375413)) (node (lf 122608365592731) (lf 8707854109071898083468) (lf 139104127590605) (lf 3211631)) (node (lf 7315365933) (lf 121510330785989) (lf 8389566517) (lf 13087506460))) (node (node (node (lf 43433863536647) (lf 16107044931) (lf 43433863536647) (lf 43433863536647)) (lf 8389107771) (lf 139103053717661) (lf 3416479)) (node (lf 14429642887) (lf 5839052807) (lf 59930162274341) (lf 3375433)) (node (lf 811043) (lf 13893165199) (lf 140203907735759) (lf 3219847)) (node (lf 4228243471) (lf 122610110882003) (lf 17114816731) (lf 123155906297886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a94468c77b0e81 0x18d246ac4d111a7 0xed41fc48d78bde 0x182c2e083d091b3) (w 0x16ec2e0863491b7 0x237e3c2874c91bb 0x23862ce85070ed6 0xfde1fe85bb07ed)) (q (w 0xff6350868b0e52 0x239624b88e3821a 0x932473c49707ed 0x12f420548e9819e) (w 0x23b63c8872891d7 0x1e143c148ef8dfe 0x182c479c73f11e3 0x114447bc4d111eb))) (q (q (w 0x18c00148f98a92 0x175428e48fb80ba 0x23fe2e7864891fb 0x5040a4826b024d) (w 0x240e47686a09203 0x12a419f490587f2 0x36c00b49078966 0x24261f383e90066)) (q (w 0xf52485c5f90c41 0x1e443c7490d876a 0x2446478876a921f 0x16d414280c70499) (w 0x3ac47349138b92 0x21ac329890a91cf 0x154c430491590d2 0x1bc248bc86710d2)))) (q (q (q (w 0x1dfc38649198f0a 0x24762fc86249237 0x1e3c48fc7910e79 0x172a491c4d51243) (w 0x17aa2e5c68b0eee 0x1dec37147778ca6 0x249e3c2871e924b 0x247c39449298e7e)) (q (w 0x24ae3a38744923f 0x24be26a892d8dee 0xaf4498c9190dc1 0x1dec39049338492) (w 0x24de257840c926b 0xfd449cc5c10c61 0x24f63c2873e9277 0x1bba49fc5f90c45))) (q (q (w 0x195c48e49418f22 0x3be34e80ee9287 0x16dc379892504a1 0xab234ec933057a) (w 0x24ce2e182370c62 0x92612885b70491 0x18a2128c7910ed1 0x1cf426a45b78aa6)) (q (w 0x1c4a4a3c68b128b 0x71c19786d90e76 0xdac1b7893a9293 0xf4c2da83d886d7) (w 0x71c33e86da87a7 0x24ee2e385048db7 0xfa24a5c2a10589 0x11f419f494d88fe))))) (q (q (q (q (w 0x24b4162494f88d6 0x254e3c286e092a3 0x1c944aac7470dcd 0x25661eb824f12af) (w 0xf5c3a887710e45 0x24a426b495b8a0a 0xac615881d292bb 0xb144a0c9410f1d)) (q (w 0x258649882c692bf 0x1c921ecc95d07b1 0x17944ac49638e8e 0x259e29e862892cb) (w 0x10ea4b4c5f50c69 0x11b419f496b8bf6 0x25be2e483d692db 0x1e3a4b8c6d9038d))) (q (q (w 0x25ce319825184a2 0x25d62148355067d 0x25de1e481210875 0x5a4bcc8dd07f1) (w 0x10323f9c7f30ff2 0x24943c347f984ba 0x183c4bec24d12f7 0x177c06384550522)) (q (w 0x253e4a7890892ff 0x183a4c0c77b0f0d 0x2584124498392f6 0xfa24c2c191044e) (w 0x223a4bac3eb12ea 0x15543e349878a1a 0x85c1c481910b56 0x1b8c16384d30492)))) (q (q (q (w 0x19fc34086f10e7e 0x199c19f87830f0e 0x10cc2f6860f0172 0x115424589750c7e) (w 0x9543d8840d0bb2 0x253c2ef828704ba 0x132c1df87cb0f9e 0x1f1a4c4c7bb0306)) (q (w 0x262e1f3898505da 0x14fc4c6c50d0f8d 0x24643c1498f8a7a 0x1b1a4c8c2c11233) (w 0x265637089938f0a 0x89c293824b036a 0x1dec37949978322 0x266e16389998d92))) (q (q (w 0xdec21ac4350989 0xfa24cec16b02c6 0xb1a4cfc5d90c32 0x180c2ec49a1844e) (w 0x11544c1824a9347 0x9324c1c5df0522 0x9542ec49a58b92 0x1f3432f87ce934f)) (q (w 0xb1c268822708aa 0x1ca434586ef0e7a 0x1f442f3849507ea 0xecc12c87b90ca2) (w 0x26a62f582fb134e 0x19fc0c486e10491 0x135417b873f0a1a 0xf9c24a83970066)))))) (q (q (q (q (q (w 0x18643e887cd0172 0x194c32f899f0c2e 0x17442e785eb050a 0x26b60b687b29357) (w 0x17241fa849704b2 0x1ca4371824d0b7a 0x1a2c34080ab015a 0x2e43c08787002e)) (q (w 0xf9c1f4860f0066 0x1f3c24385df08aa 0x26a42e785ed1356 0xc3419c837f06f6) (w 0x132c17d82d507e2 0xa1409480570306 0xcc05580169353 0x10cc1f383e9081a))) (q (q (w 0x269c4d5c3bf085a 0x1f0c18283bf067e 0x15c0c182d51352 0x1eec3e585170a32) (w 0x11ec4c587cc9353 0x25d405c89890cbe 0xcc42f582850f96 0x1ee41df87f9077e)) (q (w 0xb544d48331061a 0x1eec28b851900ae 0x16740c4898e8ff3 0xe5c113852b036a) (w 0x1f4424a84d09313 0x1dac4c487cd0cb2 0x1e0c33f86c70e7e 0x177c3dc82870c1e)))) (q (q (q (w 0x10f423f87c30f9e 0x17b44a78909060a 0x69c0c182d50b9e 0x17ac3e5851700ae) (w 0x262e3fc87b10f76 0x15d4197891b0ebd 0x11044c7c2a91237 0x183c46b863108a2)) (q (w 0x1a2c34087810f2a 0x16341fa87290e5a 0x199c2f384950bde 0xd841bd86510fa2) (w 0xecc1df87c3061a 0xa1c12c82550bb2 0x15c26582fb05aa 0x1f3c2ef87bd0f92))) (q (q (w 0xefc4a749a98f76 0x15c0c182d5061a 0x1bfc16d831e929f 0xe5c295868b07de) (w 0x5c3e6872901ba 0x11fc2f3849507ea 0x1f441d983c30cbe 0x95432885d91352)) (q (w 0x60c17d82d504b2 0x17ac28b851900ae 0xc143e1837b1316 0x1f2c3fc87b1129e) (w 0x1dbc4c447f98f72 0x262634086830d92 0x1cb24c5c43d07cd 0x26a63ca872d8ef6))))) (q (q (q (q (w 0x5bc3d88285058d 0xaac16249af82d6 0x26be4d787b31363 0x176415582751359) (w 0x1e3c1fa83b311ba 0x26bc377868b0e52 0x85c0f381d30462 0x179c3e585ad0b4e)) (q (w 0x14f44c649ad892a 0x6d42ce81890322 0x1a0434186c90ede 0x1c0a4c6c6f30dea) (w 0x26d63a089b38ef6 0x26e626a89b7864a 0x26bc3cd89bb80da 0xe5c113852b131a))) (q (q (w 0x9543dc89ad0f9a 0x1eec12e81ab04b2 0x26b60d38183092a 0x1f444dec2590c9d) (w 0x17e432449ad935a 0x26b62f489ac937f 0x19c24e0c06d0f35 0xc36a89c38ef2)) (q (w 0x271e28587c6938b 0x142c28781ed0ad5 0xfd42e4824e9393 0x1a2c33f87290dc2) (w 0x6440da86c50d8e 0x1dec36449cb8bc6 0x1a043a084d4939b 0x1c3a4e7c31f0e06)))) (q (q (q (w 0x270e19780031386 0x235c31882a90ae9 0x14f430649d18bde 0x275613a860493a7) (w 0x114447ac8f5099d 0x275e2e085b50a8a 0x276633f87830c1d 0x27224edc8f30c1d)) (q (w 0xdec4d649dd85e6 0x1f0c186837f06e6 0xbec16a87f9082e 0x1fe628b851900ae) (w 0x179c4d6c49507e9 0xb8c29e89c693bf 0xf4430589c785b6 0x1ca4345871d0f02))) (q (q (w 0x179c24a85ef07ea 0x278622685dd076a 0x272416d895d07a1 0x1f3c22685dd0f96) (w 0x1e14380495d8f82 0xf4418f89e38e3e 0x25743e382e30a4a 0x1f4432c87cd072e)) (q (w 0x1f3c2ee844d13c2 0x257617d87c1076a 0xfd44a3c9470e51 0x1f342f38495072e) (w 0x2574329865f0fa2 0xfc41da830d0662 0x145c02b82fb05aa 0x26ba4aec7f90f82))))))) (q (q (q (q (q (q (w 0x97c13087bb131a 0x145c3dc8227034e 0x4743d8425f872e 0x135c21e844f0876) (w 0x1c0c3d986810e82 0x1b44dd8325093a 0xbec12f879b0f72 0x194c3e887f90f82)) (q (w 0x176432f87cd072e 0xc1419f83c50bf6 0x25743e182d50f96 0x11b421d425f8a2e) (w 0x14ac3dc4261823a 0x97e32f87cd04be 0x89c18f89c70b39 0x271e3dc89af8a56))) (q (q (w 0x1a0434187030ede 0x145c17d87410e86 0x142a4f0c7cd072e 0xb6c17187c70abe) (w 0x279e2af850c93cb 0xb144f4c62f09a9 0x1d043b6859b13d7 0xc7c38186810de6)) (q (w 0x27943dc852b044e 0x1f0428b82fb04be 0xe5c32987d10ff2 0x74a12fc65f0f9a) (w 0x52414ac295052e 0xf4405c844f0f62 0x1c0433f871f07ae 0x1f1c2f08525063e)))) (q (q (q (w 0xd4c04789e50a16 0xebc1a6834f06a2 0x1f341cb87cb0996 0x25b6240896c86a7) (w 0x5c2b2803306bd 0x46c056833f03a6 0xa540a48145023a 0x17ec4bb49ed92da)) (q (w 0x1e4039833f002e 0x135a4f7c96d13da 0x1f341cb844f13c2 0x1ec40b789ee93c3) (w 0x224045835313c2 0xbec16a825f041a 0x1f2c28b80570306 0x1f0c18287f90f82))) (q (q (w 0x141212fc65f12ba 0x1d343dc83538322 0xc7c38087bb0cfe 0x279428587c70a4a) (w 0xbec1d7834d06a2 0x248431a49e18f9a 0xaac24e84d513df 0x19ee33e867a93e3)) (q (w 0x1ecc07e85e90819 0x25743e189f10cfb 0x1f341cb86530fa2 0x17042dd83b30cbe) (w 0x1714280425f84be 0x1c7c3a683d113e7 0x127433e49f58cfe 0x1c34337875f13a2))))) (q (q (q (q (w 0xecc2dd83b7065e 0x17743de87c907a2 0x19643e8858d089a 0xa1c3dd466f8f26) (w 0x27de11e85d88cfb 0xcfc0e983c50c06 0x1f1c28585550aae 0x27e63e582db05c6)) (q (w 0x19fc1c8838b0cdd 0x1e1c34087210f06 0x17bc2ee867d0c1e 0x135c22686590fa2) (w 0x1e0c33f873f13f2 0x60c16a867d0c1e 0x17743e183050a2e 0x25743fc87c1089a))) (q (q (w 0x1f3c32c87d10bde 0x1d0a337c1ab04be 0x1f3c26b87411312 0x145c0d387cd072e) (w 0x1fe43e087cf089a 0x97e12f87b90cde 0x19be380876b135d 0x1cc24aec73f09a1)) (q (w 0x19fc4ae47318e8e 0x6d24aec60f0f06 0x26be29389898322 0x1ca4345873d09a1) (w 0x27ee2f389f987ea 0x13424fec44d076a 0x19f430749ff889a 0x27fc39f867f0f06)))) (q (q (q (w 0x11342ee85ef0916 0x196432f87d10f9e 0x280612f87f90f82 0x1f0428b82fb138d) (w 0x1d0434087030ff2 0x133c3a186830ede 0x122c50087cd072e 0x17943dd49c784be)) (q (w 0x27842e283d69407 0x5bc0a489ed0172 0x1e6c38f89e500f2 0x26ec33f833f0992) (w 0x1764295866f0bf6 0x6ac12a87b9052a 0xbec16a8407072e 0x122c3e580570306))) (q (q (w 0x10f450087cd06f6 0x1f3c329844f0f62 0x97c50189c7089a 0x1fe43e084cb0a2e) (w 0xb5412f837b061a 0x17ec2ec425f80ae 0x113c06983d48cdf 0x15940e949bb8bca)) (q (w 0x18942fd85fd067e 0x271e4b682950c52 0x27863e581830356 0x132c4f2c41d0bd5) (w 0x27b63fc83f104be 0xa143e789c70f61 0x183a500c7cb050e 0x24f43704a038bde)))))) (q (q (q (q (q (w 0x28161cb84d4927b 0xe5c295898d058d 0x23cc26b498d844e 0x1f3c226860b140f) (w 0xd4429e833f0bf6 0x1f2c2d685a90712 0x27843e74a098bda 0x135c227844d0f62)) (q (w 0x17f43e749e185aa 0x14f40f3860d03a6 0x1d144f083890b4e 0x1bdc33f86850f06) (w 0x282410b82c70de2 0x14640d3898d0f9a 0x1fe43e085e50f96 0x1eec0d58a010f72))) (q (q (w 0x17b416a8183060a 0x17ac20082550bb2 0x145c4f687c304be 0x644294850484bf) (w 0x263620185ea8ff3 0x1c8434087870c15 0x264430749e187aa 0x280649882c093db)) (q (w 0xe5c26b4a09849a 0xdcc2ae833e9417 0x283616a85ad0b52 0x228a507c55d0b4d) (w 0x169a508c80511ce 0x26f2509c5ad03ce 0x15c16a830d06f6 0x28564c6864e937b)))) (q (q (q (w 0x28524c6c98d0c91 0x26f64de8a1584b2 0x26f250bc4170bd5 0x284c2b649bd8a32) (w 0x18040e94a198b4e 0x286e48c860c8c03 0x287614385df058e 0x169c10b853d10ba)) (q (w 0x266c0dc4a1f8b5a 0x1bc2958227050e 0x228c423885d1337 0x287e2f781a7143e) (w 0x1b34510c2270371 0xe5c19287070d0a 0x28960378a238a56 0x16b4513c8471146))) (q (q (w 0xc341b98a1e9453 0x146402b82d5114e 0x28ae29589b8943f 0xa1c516c5470c19) (w 0x1fc43fb81c7145f 0x28c41bf816c9463 0x1c4c13a86790db2 0x14bc2ec832f0c0a)) (q (w 0xeec4eb82a50552 0x18c416783b30b6a 0x1e3c3c183f511ae 0x1cfc345867f0e52) (w 0xcec1b0837b0e7a 0xc344f884d50672 0x181c17d82d5072e 0x19e624a85e70bde))))) (q (q (q (q (w 0x74a36cc0eb11c9 0x5bc08d87ab1426 0x16b410b82c691cb 0x1f6c3f5828713af) (w 0x13441cc845511ca 0x28c6377873d09aa 0xecc4eac9d50bb1 0x28c4345872907ea)) (q (w 0xcec1b9837b02da 0xbec16a830d0672 0x28c6265899d0c0e 0x1fdc519c06f0db1) (w 0x1ca45084a35907e 0x14f437785a70d16 0x28de1438a1d058e 0x28e64288a331009))) (q (q (w 0x28d451b82170b5a 0x28dc1bf8a30946f 0x95433c830d06e6 0x12540d5825904ba) (w 0xbec16a85ef0bce 0x287c28b80570306 0x23c435146798a32 0x177c518c10f0c2a)) (q (w 0x21ac0638455051a 0x74c29e811b0fde 0x16b450985a7040a 0x1c1a51bc8c90306) (w 0x28f63668a3b8e8e 0x9640b64a3f864a 0x288c4668a3704ba 0xdec03786d91012)))) (q (q (q (w 0x2154186837f06e6 0x69c17d82d50cf2 0x19e650f851900ae 0x1fec21c816f02cd) (w 0xd444f8833f0762 0x132c2d685a90712 0x6444c34a1f9126 0x19fc370824b0312)) (q (w 0x2874163853d0de2 0x51a51bc2870bbe 0x1dc0f7810f0172 0x10b433f81d30d46) (w 0xcfc3c186030872 0x1e8429e83510c1a 0x85c11285ad0b52 0x224c4bf87e1146e))) (q (q (w 0x1aaa4bfc2870bbe 0x290608786ab8d0e 0x1f8430680c70f1a 0x17bc2d48a1f0a7a) (w 0x6ca50fc2870bbe 0x1a94364810f048a 0x85c16386f30d02 0xa1c4bf85bd143e)) (q (w 0x96412a85d910b6 0xb5451188950356 0x14640d3818305f6 0x211403785ef0a2e) (w 0x100420184051132 0x17ac33c8305142e 0x6da122c9bd04be 0x219a33cc529147e)))))))) (q (q (q (q (q (q (q (w 0x25fe29e853f0b52 0x1f6a50fc2e307a1 0x24d43c34a3f8192 0xb6c30583d31487) (w 0x1774286850f0a7a 0x183c2e083d4948b 0x1a0434287870e4a 0xa523c6e30dce)) (q (w 0x292e3398a498ce2 0x22f2523c5dd148d 0x170c0c48191148a 0xa1c523824d0492) (w 0xf52526c44d0bba 0x1e1c2e486810e42 0x1774523860f049a 0x2946351810e949f))) (q (q (w 0x293442a4a538cfe 0x97c06789bd0a2e 0x264c38f4a55848a 0x14a41e981b71327) (w 0x180c0e94a5785c6 0x16a41a88557067e 0x17241ea4a598b5a 0x296e370871f049e)) (q (w 0x293a46ac8d5021d 0x33c2268a5d850e 0x29542f7824504be 0xc7c1c485a694ab) (w 0x14f429f84fd10a2 0x1a0438087870c16 0xf4c38f87210cfe 0x624522884b05c6)))) (q (q (q (w 0x10e405b44fd8bba 0x85c36581b294bf 0x219c3538a590d06 0x17644328a23021e) (w 0x20fc03781ab04aa 0x17ac20e8401060a 0x60c26582fb05aa 0xf3428b8519034e)) (q (w 0x296652a825f048a 0x20fc430806f14ad 0x212c51288b894c3 0x69c52c8a6094c7) (w 0x295412f8245089a 0x2986037810e94b3 0x17bc5224a6590aa 0x1c7c33f86a314ca))) (q (q (w 0x113428782db07a6 0x299e2948322948b 0x13f2534c06f14a1 0x1a8c5348a650bde) (w 0xb8c1e9871f0cfe 0x29640c48a4510c2 0x113428b851905f6 0x295412f89bd048a)) (q (w 0x85c4bf850089fb 0x1b341e881b90b8a 0x19fc342871f0e9a 0x14a419187010e0e) (w 0x2184171883f00de 0x1a1622685dd034e 0x67c19a81cb0c09 0x95417a85d910ca))))) (q (q (q (q (w 0x14f4286850b006a 0x181c0c185ef0c16 0x17741e6878310d6 0x46c0b3497f889a) (w 0x1fdc0e9816f148b 0xe6424e8a130f3e 0x135c26888670712 0x96443287db1446)) (q (w 0x60c037886b0356 0x13f4064844d034e 0x10144bf867f0e7e 0x17ac20e84010806) (w 0xbec34284cb079a 0x26f4122825f14aa 0x20fc16a85190a2e 0x12544fe424594aa))) (q (q (w 0xd41a682f489fb 0x25fe28685ab0d0b 0xcfc4fec3c51345 0x14d42ab855503a6) (w 0x25fe4bf850a94ab 0x60c0d5825514aa 0xd40cf4a59879a 0x1694286850b03c2)) (q (w 0x181c333818314b2 0x299a52cc4cb0c56 0x20fc4308a6580de 0x1c043c3860f050e) (w 0x1c7c390867f0d02 0x2182390c5dd07a2 0x33c52e4a6785c6 0x122c3a084d094bb)))) (q (q (q (w 0xecc381840d0d02 0x1bc29487210646 0x20fc4308a6704ba 0x1c862268a5d05f6) (w 0x16aa535c6db0ecd 0x422536c3890a7a 0x29643904a6f81c6 0x17bc28b851905aa)) (q (w 0x9142f4825f060a 0x296603787d88e43 0x1b22538c03505f1 0x1b3a468c4d711a2) (w 0x14fc42846cf8d0e 0xe5c295832494e7 0x1ba253bc06f14eb 0x27140e346878d0e))) (q (q (w 0x29e64da84d6938b 0x8941cc88d10365 0x23460378a230f56 0x215443580cf1499) (w 0x296e0678a5a949b 0x29ee0378a2310cd 0x62453ec2db0a1d 0x1c7c52d83d314ff)) (q (w 0x29ec0678a53019e 0x296e22685dd00de 0x170c523ca470499 0x297414380cf1503) (w 0x2a02541c5dd107e 0x2a0a52eca5d050e 0x1134526865914b6 0x33c2ee8a5c949b)))))) (q (q (q (q (q (w 0x29762ee8a4694b7 0x2932540c44d14b5 0x145c0d382fb0e42 0x97a526c24504be) (w 0x71a542c44d14b6 0x1bc4284a878daa 0x2a2e52183d49513 0x22e2546c5bf0a01)) (q (w 0x29d41918a8f8a52 0x1c3c1974a9180de 0x2a5648c86149527 0x1e0c1e885c10c1d) (w 0x2a2254bc67f0e3e 0x1dc43b74a89872e 0x167454cc7430edf 0x29e453a4a9b89ae))) (q (q (w 0x26d418f4a9d872e 0xb8c54fc52509ae 0x2a8e4258aa1872e 0x19644338397153d) (w 0x1c84435886114ce 0x9142268a4d150a 0x149418f472185f6 0x19644654a4d85c6)) (q (w 0x197c4664a9f8ca6 0x2632552ca9f119e 0x17f44fb498d8bf2 0x16b4509820503a6) (w 0x33c4354aa78306 0x1c1434186a7021e 0x215403785290646 0x2aa617d88bd05c6)))) (q (q (q (w 0x17fc25d811d0875 0x146450a8aa89557 0x2ab651288529553 0xbec0d38aaf954a) (w 0x2ac432988549563 0x2a940d382fb144a 0x2abc50a4aa99552 0x14640d382fb119e)) (q (w 0x2abe5128854942b 0x69c17d8aa50ca6 0x28944664ab1942a 0x69c17d850d0aa6) (w 0x1b843c286a29567 0x142a55bc10f156b 0x233455385530d0a 0x232442a8ab3144a))) (q (q (w 0x2ac42f5898d0802 0xbec16a8aa9142a 0xf3428b8519034e 0x18a40f4819e8d0b) (w 0x142c01a82f506aa 0xd3c04d88d0931b 0x234631485a9087a 0x141c50ac8df0e01)) (q (w 0x178417185291522 0x234429e85591172 0x6240d18029005a 0x157c4c648d1944a) (w 0xe7429288e0931b 0x23443ce88510456 0xa42f082e30136 0x68c531820d040a))))) (q (q (q (q (w 0x186c1ae835103a6 0x60c29e85650ab2 0x17f429d8189034e 0x1bc0648a56873b) (w 0x298c55088510fd6 0x10f44b6834f0b4e 0x68230dc2fb05aa 0x186c31488d183d2)) (q (w 0x14ec19f898d073a 0xb5412a85d90bf6 0xf340d3818305f6 0x14642f584010312) (w 0xe7612f83050a2e 0x214230dc227135d 0x298c1718a4d1522 0x13543a086810e06))) (q (q (w 0x1c2436781b691c3 0x23824c6ca910a52 0xb54538835f0712 0x93a4d7c3cd05f6) (w 0x29c6370871f12de 0x43c3518aa18cfe 0x1bc53d85e5019e 0x1354550873e9553)) (q (w 0x20fc1cb85e5019e 0x29c2550caa910a2 0xb6c5504a718bca 0x7ac24589af0a16) (w 0x6ac12e81d3081a 0x69c0c485170306 0xc1419f825f05f6 0x18642fd85fd05aa)))) (q (q (q (w 0x17a428b85d90a76 0x26be1ce865f04aa 0x10f417d8a251545 0x295c06487ea9543) (w 0x230445c806f12da 0x189c21e8aa110a2 0x5c01a850b11a2 0xb544d785cf078e)) (q (w 0xc1428b80570306 0x97c0c4839d0cbe 0x237c36348d1834e 0xcfc2af81a0935f) (w 0x185c0f685d9078a 0xb5412a88d10a6a 0xe7418285170306 0x23460148070873b))) (q (q (w 0x1bc53182e31319 0x1794067824e931b 0x2a863b8870494af 0x33c51f4aa98d4e) (w 0x9cc137816c947f 0x43a558c5fd0bb2 0x278c1eb4ab39552 0x5ac0b7879c93c7)) (q (w 0x19fc38f83d29573 0x135c287873f05b6 0x1f6422780c91546 0xb12551c397144a) (w 0x46c3fa4abb8de6 0x23840e9849d04ee 0x189c19f89e70aca 0x163417d85cf078a))))))) (q (q (q (q (q (q (w 0x213c14a82d512da 0x185c28688e092db 0x25b420685d90916 0x96412e82550bd2) (w 0x60c16a81ab138e 0x2a8c1cb858d060a 0x69c512884f0a2e 0x97c390868505f6)) (q (w 0x1ac3ce4685873a 0x2acc53a48e180de 0x234c26b496d80de 0x2a8e2b0850c938f) (w 0x2af628782db07ad 0xd3c50681e30c51 0x2632506c565154e 0x219c4c6ca630322))) (q (q (w 0x74c4f38a0d10a2 0x14ec2fd85fd067e 0xb542f482550bb2 0x10340d3818305f6) (w 0x6ac18285170a32 0xcfc4f3898c957f 0x197c460885110ce 0xb541e284010bd6)) (q (w 0x14344c64ac185f6 0x214443385d90c2e 0x69c2f5865f04aa 0x100c2028abe931b) (w 0x69c17d8ac1131a 0x18d24c6c3050a2e 0x1a144c64abf8b86 0x1a8a1cec25f073a)))) (q (q (q (w 0x26361eb8685924e 0xa560c44b07a1 0x1432334c66b0cd2 0x29c445d818914aa) (w 0x33c17d82d514ca 0x22ec52a850a8cd7 0x1c1433582db05c6 0x1a8c353867f0d06)) (q (w 0x95443480cf021e 0x214c037818305aa 0x232c18285170356 0xbec390839d155a) (w 0xb1a1cec25f034e 0x1dc4365466b8de2 0x2a92538c6a70e43 0x122c467864f144a))) (q (q (w 0x69c17d83f5135a 0x19fc5344ac38a32 0x16f452b86e1158b 0x1a845304ac7819e) (w 0x2b1c56187290d16 0x33c1da825910a6 0xf5c562871e9587 0x64445d850f05b6)) (q (w 0x17941da851710a6 0x21a45618189019e 0x2b0e12f839d114a 0x6240c8850f1175) (w 0x2b1e07183f6958b 0x1802564c68714ad 0x289441f46018a76 0x69c32c8acb90ce))))) (q (q (q (q (w 0x422566c86b05f6 0x38c567c3d50d0a 0xbec27e8acc95a3 0x5e40be8a56959b) (w 0x2b365408acc95a7 0x97c5668a8510b9 0x2a165618245073a 0x2b0e17d8a25108d)) (q (w 0x69c566caaf1549 0x2b5617d86530c0e 0x43c1eb831b09a9 0x1a2c350871d0e7a) (w 0x2b5424a89df0e52 0x33c2f282fb076a 0x2b5608e833e8637 0x1bcc56bc77b0d49))) (q (q (w 0x289256dc10915b3 0x2b0c4514add85f6 0x197c0d3831b1587 0x69c17d8aca8637) (w 0x2b7e05c81089597 0x2b2a4fdc49513f5 0x2a1432f839d0636 0x17e4325431b84be)) (q (w 0x2b2e1da89de950b 0x2b8645388e71011 0xf341ce831b13c9 0xb54186431b8996) (w 0xdcc1828a28873b 0x7bc14c4a2985f6 0x188414a826b15c7 0x2b962ec83db0c4a)))) (q (q (q (w 0x8042ba82a514d5 0x1faa535c6310c6a 0x1354063839911ca 0x1a2c350873d021e) (w 0x74c0ea8a6b0f1e 0x5b457285ed0bfa 0x1bc36c880502d6 0x219c42885e7092a)) (q (w 0x16b445f8833119a 0xd841bf837306f6 0xb5420e830d0676 0x17ac28b84cb05f6) (w 0x2a1412a825d07e2 0x15c0c181ab04b2 0x2812472c25f0a32 0x2ad41274ae78e7a))) (q (q (w 0x1940874ae9821e 0xc35280cb15d7 0x19cc3a086710d02 0x71c1cb86d509aa) (w 0x754512880b107e 0x14ec2fe852f03a6 0x176431882a50552 0x17041de88dd01da)) (q (w 0xfd41fb82cf0766 0x2b9c34587290f1e 0x69c17d85e7092a 0x97c0c182550a2e) (w 0xbec4728aaf955e 0x964542825f034e 0x28aa472c5190356 0xbec5574a2b872e)))))) (q (q (q (q (q (w 0x964542825f034e 0x1faa557c5190356 0x14a423f89cb018e 0x298c2f384950c52) (w 0x78c0f08aa303ce 0x85c11988cd10ce 0x14a406389ca83cf 0x20043e985e7092a)) (q (w 0x28d403786d91012 0x1a76063869c9397 0x18940b682951395 0x154c2e783db15ca) (w 0x69c0f385a7154e 0x964542825504ba 0xb1a0f3c2170306 0x1ca413c868b0dde))) (q (q (w 0x173c1ed89df0c4a 0x21544288aa70766 0xdfc1b9837b03ce 0xb5420e830d0676) (w 0x2a141f884cb05f6 0x145c10b805704b2 0x14640d585eb04be 0x74a0f3caaf11ca)) (q (w 0x17ec2fe833f141a 0x100451285d9112a 0x224c422841d060a 0x69c26582fb05aa) (w 0x60c12a85170a32 0x1f8c155869c91cb 0x9e414a81910ffa 0x2b94312889d02da)))) (q (q (q (w 0x169c2e783db0aa6 0x289410b88a3154e 0xdfc1b9837b1452 0xe74450885d114e) (w 0x2a144728417108e 0x79c12e825904aa 0x69c0c182fb0356 0x97c28b851900ae)) (q (w 0x19e20f3c5eb0636 0x289442243db8322 0x197c44a81a705f6 0x19e612f831b03ce) (w 0x103234ec1a71585 0x97434e88e5877e 0x1a7420b8a268d3b 0x69c17d848b092a))) (q (q (w 0x5bc0a449cb8cbe 0x1fac3d5829500ee 0x2e40638399087a 0x1cf408784d509a2) (w 0x17045354a0d8d42 0x1a2c394878f13be 0x79a506c1d5141a 0x179c5064a298bd2)) (q (w 0x1b644028833117e 0x31c5208732941b 0x46c1d987eb13be 0x5b450681d31562) (w 0x219c03786d9100a 0x11fc4844a0d90a2 0x277c48983b30fb2 0x1a2c33f87290dc2))))) (q (q (q (q (w 0xe5c26a873d0e7e 0xb5417d8add107e 0xd841bf837b141a 0xb541f8830d0676) (w 0x2acc5484a0d85f6 0x14944e74aa780de 0x298c5538851072e 0xcfc1f382db05da)) (q (w 0x14ec2fd86190172 0xdec20385d9133e 0xb54506869d144e 0x15c0d3818305f6) (w 0x19e44e5865f0a2e 0x9740d5825f03ce 0x2b34514825504b2 0x181c12f81a705f6))) (q (q (w 0x143a0f3c1e70ca6 0x2b64086461985e6 0x1a764cc81b28cf3 0x261a4cfc06f0219) (w 0x69c56e49878312 0x272e18d884504be 0x28724e7c2870c19 0x32c0874a0d844e)) (q (w 0xc47d86a51453 0x19cc3a086710d02 0x71c1b386d509aa 0xaa451b821f14d6) (w 0x206c46b8631054a 0x22642f7889110da 0x29b2339c8950cb2 0xb1c26a860d042e)))) (q (q (q (w 0x1b56377873d0f02 0x17241de80ed0ce5 0x1ca43c783f507ee 0x179c24a86d50d16) (w 0x196444c82870bde 0x21144e585df112a 0x97c28b851905f6 0xc6c44b824510b6)) (q (w 0xf6c447467383ce 0xb542d5897f0712 0x14a40db43db85f6 0x95452a48fb8322) (w 0x19fc36388fb111e 0x60c29e860d0f06 0xa1c03785df034e 0x6ac32c88990bde))) (q (q (w 0x23ec4c381b292ff 0xb1c37986810d92 0xa1c4bf83db042e 0xb540378add112a) (w 0x97c28b8519034e 0x79c44b824510b6 0xc6c339888b060a 0x50a18dc31b108a)) (q (w 0x15c1ce43db8232 0x25fe03b809c8ce7 0x9344c3c5c30c1d 0x272e33f86e10f06) (w 0x253e3398417129d 0x255635489550499 0x43251bc94707ed 0xbcc1f74a559552))))))))) (q (q (q (q (q (q (q (q (w 0x23ec05c88bb14db 0x1a2c35086c5021e 0x27ec00b8729087a 0xb541d983c3135a) (w 0x27542f3806f05f6 0x17a412c825502da 0x125440388e301c6 0x1bc54f8aa50db2)) (q (w 0xce41bf837b144a 0x15c0d3818305f6 0x231412f831b0a2e 0x27560f388a510a6) (w 0x1ca4370891313bd 0x1a84351868b0cfe 0xb544ea830c953f 0xbb445d49d580ae))) (q (q (w 0x1b2c12488fb158a 0xcfc33f86830dc2 0x43c4d586a30d4e 0x95414280c70bb2) (w 0xefc4a7806f0fda 0x214c4ea8305082e 0x69c0c182d5118a 0xc6c0f3851700ae)) (q (w 0x29c447d49d584be 0xbb403787e7021e 0x10f422a83e70fb2 0x25d419f80b912ba) (w 0x14ec2f689ab129e 0x95420685d90916 0xc1420b83bf04ba 0x15c0d3818305aa)))) (q (q (q (w 0x177c12f831b0a2e 0x13124d5c9d5050e 0x13161bd863f0866 0x1f4a553c73f09a9) (w 0x5c36c80ad02da 0x1f8c3ec803300de 0xbec16a890907d2 0x1fd2056c0570306)) (q (w 0x53404681af1572 0xb0416384d70492 0x1cfc3718109021e 0x19fc34086a30de2) (w 0x183c4ae87830f0e 0x177c265843d090e 0x2b41f3414d850e 0x17a412e8259029a))) (q (q (w 0x132c26285ed0b9e 0x19cc1bf83390662 0x79c18d89d51356 0x149442840ad84be) (w 0x5365488a63063e 0x2c40d7c1470fa5 0x5c0f581e901e6 0x534484c2f30a1a)) (q (w 0x180447383f7099a 0x85c2d58667144e 0x1ca43798705058e 0x1a9c34586810d06) (w 0xbec16a86a10d4a 0xfb416d80e30996 0x28da341c5cf087a 0xb5448484971512))))) (q (q (q (q (w 0x29ca382c0e305f6 0x18043828a6300de 0x132c17d8667144e 0x1c162e783ed0a7a) (w 0x29640a380950285 0x72c13a826d0462 0x1c1432c85ab0c0a 0x10f429e8683021a)) (q (w 0x17b429d860f0c1a 0x1bc3fa409581c6 0x2b8432c8a268d07 0x1a0e34182ab11ce) (w 0x16ac30281cb0ad9 0x5322b6c53b0cb2 0xb6c179856d1512 0x17241fd87a2829b))) (q (q (w 0xb4125809b0b7a 0x2a242b6850f0312 0xfb421e84d7011a 0x1a0c0798017029a) (w 0xb04163805b042e 0x1c0439f86e3021a 0x1a0439486a30de2 0x1e0c3c3868b0cfe)) (q (w 0xb5407180950f02 0x173c14385df05f6 0x9d405b8016811b 0x19642b6860505e6) (w 0x2562e885cf0a76 0x53617d83971421 0x5340b6813102d5 0xb1c26b8217012a)))) (q (q (q (w 0x19fc39486f10e7e 0x183c3c087830d16 0xfa41f5843d090e 0x2e404685e904b2) (w 0xce41bf8373015a 0x17b426286730662 0x60c26582d50b9e 0x145c28c8057034e)) (q (w 0x97c0d5831b03ce 0x26ac4ea82870bbe 0x284451287f4811b 0x1bbc345872911ce) (w 0x194415082b90582 0x69c2658667144e 0x624287889c815b 0x1b84364824b11f6))) (q (q (w 0x1bcc2de867f0d02 0x127416088d70de2 0x211c3fe806f0556 0xa1c2ef8517034e) (w 0x26b41d989a68263 0x1e3c57081310bce 0x4c628b82fb0e52 0x202442a8a33114d)) (q (w 0x16ac29e860d0bde 0x1bbc3c082c7042e 0x146417d81310d16 0x4c61b982870bbe) (w 0x6440a6c50f1179 0x17bc12588550312 0x16ac29e860d0b86 0x1bbc3c082c7042e)))))) (q (q (q (q (q (w 0x131614385df0dbe 0x8940b5816f0f5d 0x15b616082c70542 0x92c47d81890299) (w 0x19fc34086e10d92 0x38c2b686f10de6 0x16e42e085c307f6 0x22f43f7850b13a6)) (q (w 0x1b2408788fb018e 0x1e143bd87830d4a 0x177c14386f10de6 0x9400b414d80de) (w 0x5bc079809d013e 0x8943d782170ada 0x1154518456d858e 0x14f42b687ef018e))) (q (q (w 0x53416382170b56 0x21544538ae100de 0x177c1438183034e 0x53626287910e52) (w 0x5aa2b6c0c714c1 0x5bc086867f81c6 0x1a063d187e300de 0x1a0e12680b907d9)) (q (w 0x13442e483b3087a 0x1e1439f849513be 0x1e3437d86e90f06 0x23434081308d17) (w 0xdfc1bd82250ada 0x1e14351825f060a 0x16ac29e860d0f06 0x132c0f38667042e)))) (q (q (q (w 0xa1c2ef851906e6 0x1a2c42389d50bde 0x85c2d5853d0c1a 0xa1c16082c70542) (w 0x13143c887290bbe 0x79c333814d0bde 0xdcc1bf83050996 0x146412f831b06f6)) (q (w 0xbec16a80570a2e 0x152c535413193aa 0x211c42584950bce 0x15b629685ef1016) (w 0x1a062e483b30d05 0x277c44e806f11f5 0x10f4285856d0d02 0x1b24306860f0a7a))) (q (q (w 0x1e143bd86e10f06 0x17bc09886f10de6 0x1e44394878f029a 0x69c33384c50b1a) (w 0x145c02b82d505f6 0xc6c0f384cb0a32 0xdfc1b9837b06c2 0x177c143825f060a)) (q (w 0x17a41f3413193aa 0x173c0468129090e 0xbec0988659015a 0xc6c0f384cb0a32) (w 0xc141bd83390662 0x4c64ea828704be 0x2340638a89021d 0xdec28c86590ca2))))) (q (q (q (q (w 0x125442a414d84be 0x26c3d344c5908e 0x5c179802b005e 0x92c11a85d90786) (w 0x38c05c81b1012a 0x2994086810f0646 0x1ba4262822500de 0x14f430a878d0df6)) (q (w 0x85c0a686670b56 0xb1c26b84d10542 0x1a8c380873f0582 0xb5417d81830de2) (w 0x132c28c851700ae 0xce4198831b03ce 0x97c182837f06e6 0xb6c4ea85df050e))) (q (q (w 0x1fe445e40958262 0x62432c850d10aa 0x17bc29e824b015a 0x18542e185ed0b7e) (w 0x1b843a687830c1e 0x145c17d80950f0a 0xdec0f3825f0a32 0x27542ef8287060a)) (q (w 0x176204ac13105b6 0x23ea0a6c3c3047e 0x6c60378a65147a 0x1de407380ed1491) (w 0xcbc24a870f11c6 0x209c43c88b5113a 0x15b603781b1117a 0x1e443af878f13a1)))) (q (q (q (w 0x17bc38686d50efe 0x2154262832f0bce 0x15b4420884d108e 0x53400b82f30032) (w 0x234056858d0cb2 0x25422a84510882 0xa1c2ef813105b6 0xbec0c181a713aa)) (q (w 0x146428b805705aa 0xdec1b0831b03ce 0x27ea046c25f060a 0x29aa04ac4410776) (w 0x25743a3828b0f2e 0x27ec26885b50e8a 0x2b62f384950bde 0x4c606d8119016d))) (q (q (w 0x6400b83c3047e 0x1c3c3bc86710006 0x115422887db065e 0x39c0768095015a) (w 0x21ac24a88e301c6 0x29ec512806f0cb2 0x215c431883f146a 0x23442e8869101e)) (q (w 0xb5417d8183034e 0xc6c0f3825f00ae 0x43a046c30506c2 0x5bc3f680c7153e) (w 0x1b64118880702d6 0x1bc46785ad1426 0x2ab4429864f1196 0x22940d5825904ba))))))) (q (q (q (q (q (q (w 0xc14046824510d2 0x69c1bd837306fe 0x79c12f851905f6 0xb5450b830c811b) (w 0x2b65208748812b 0x122c4ba84d10172 0x97441f840d00de 0xb541868417077e)) (q (w 0x1f6c22a886500ae 0x26ac4348865129e 0x79c12f82d5061a 0x15c18d808d012a) (w 0x79e49684d6811b 0x9163a387530a0d 0x16b212fc7910d89 0xf0c4a6431b8cbe))) (q (q (w 0x16ae08e81428adb 0x177c14880d3148d 0x1a06500824a8ce3 0x1762341c53f0c15) (w 0xa6a139c27504e6 0x834044426b84d6 0x9d611282c68113 0x1bdc3a387451409)) (q (w 0x18343b887888537 0x265c30d85c30d96 0x1a2e29f82870bbe 0xa7614e81cb053d) (w 0x86c31882510b29 0x25f4306429f8ae6 0x1b2620c85ea8d4b 0x1c7a0d8c2e30361)))) (q (q (q (w 0xb6c1eb86d594a6 0x9244ca81b28dc3 0xa1c370850f0312 0x169c10b8553119e) (w 0x226406785e50b5a 0x43a370c85500de 0x6e436587710d4e 0x233411386cb8a56)) (q (w 0x1bc0d888bd0dc2 0x22641da8373019e 0x106420d88a7061a 0x22cc42a886b0bd6) (w 0xbec0d389bd0fa2 0x146428b805705aa 0xdfc56a41b1811a 0xb54483816b02ce))) (q (q (w 0x1b8e37982c68dc3 0x2334467899b10a9 0x22cc3308665034e 0x1ba63e881b1011a) (w 0xfba382ca3d0645 0x1ba4435470f85b6 0x1a2c4e488a88dd3 0x22c4456851710be)) (q (w 0xc8c16d83310ca6 0x6e436687470e0e 0x22bc295822700de 0x69c17d87c50cb2) (w 0x6c4374865b011a 0x17a4206830c8d17 0x15c16a86510b9e 0x1a2c0d886e90a32))))) (q (q (q (q (w 0x19463458672861b 0x18fc3288407134d 0x1ba40718517061a 0x2232186c2590362) (w 0x31c06787e5129e 0xb1a28bc08d115a 0x22c4143851715b6 0x196445782270ca6)) (q (w 0x6c4374865b0f8a 0x217c186868b011a 0x2340d886e90cb6 0x145e14682c6861b) (w 0x196c046830d1091 0x19c20d8c1b10dd2 0x1e443a5430d88b2 0x3cc091816c8c7f))) (q (q (w 0xaac31a4123855e 0x116452746518946 0x171c28146718522 0x183a374c24f0d17) (w 0x34c22c890d1486 0x22a383c5df0522 0x1bc365420d841a 0x1c7e03781b88d97)) (q (w 0x25cc2ca47458a56 0x1e0e22c83d48e9b 0x166a31fc63f0f1d 0x1a14083478f84a2) (w 0x1e8e27c851e820f 0x324083c10707ad 0x25364c0874e9213 0x103a4a7c4ab0815)))) (q (q (q (w 0x1ca24b9c0f7078e 0x12d4326425f84be 0x25d62f083d68e53 0x17bc22c8a8b0c1d) (w 0x26061be858a92fb 0x14724cbca150645 0x1dec3b6499b89f2 0x26b63b4859a9357)) (q (w 0x1d3a4deca430c25 0x2534281474f8ef6 0x176c2a5818d0c26 0x219448387f68ef7) (w 0x299c1eb490790b2 0x14fc306494d876a 0x15bc17d852293a3 0x91439249d3834e))) (q (q (w 0x1c963b88750848b 0x852381c9ab0e05 0xb6c1af4215810a 0x46c13b47518a7a) (w 0x26ae20a88e48ee3 0x146a4eac2db0a09 0x154c3114a018ade 0x2896026851e9423)) (q (w 0x244630589110b39 0xc9a513c5cd0c95 0x19ec0014a318736 0x24462f789108cf7) (w 0x5aa519c06d064d 0xadc1584a35810a 0x290638183248563 0x1eaa4f1c9e30645)))))) (q (q (q (q (q (w 0x1be2523c227044a 0xb0e16186f98df6 0xe6c2ce4a498f32 0x298e4d483f894a7) (w 0x17bc539c4a30ca2 0x7841194a7b8bce 0x1e6c11487cc9517 0x2a461cd879a8453)) (q (w 0x1e0a54fc2fb1401 0x146a554c5e501a6 0x1bec35a4aad89f2 0x91612283d08d6b) (w 0x1802328c5ef0ca1 0x2abe327864d0b02 0x257e32882ab12bd 0x18040e982b30c99))) (q (q (w 0x2ac617188ba8567 0x68e01681eb0345 0x222106c04f0419 0x6040d1404f809e) (w 0x68e29d86048113 0xbd21e5c2d70795 0xb4c17b42f585a6 0xbe616982f885ef)) (q (w 0x15a229dc5370b15 0x14d42b545698a6a 0x159e29a85668ad7 0x6920cfc181033d) (w 0x6040d041a58302 0x162e29b89808343 0x153a2a8c52d0aa1 0x14b42a6454f8a5a)))) (q (q (q (w 0x6a60bd81a88a9b 0xc0a11dc17d0475 0x14bc2bb4303859a 0x15d629785748aef) (w 0x66a0ccc1790331 0x178c3fc419b82f2 0x1e0e2ee87828c0b 0x19c2328c5e70ca1)) (q (w 0x5c4370467181a6 0x1fe62ed88f88dc3 0x27821b5c4a106d5 0x179c4af48f98bba) (w 0x19de33b800292bf 0xa336c66d0005 0x1a2402340038cea 0x19d634780a8808f))) (q (q (w 0x2a2344c6910151 0x1b440e340a98d26 0x1a4636981c68d1f 0x8ea0e3c6d7038d) (w 0x1c2c197423b8dba 0x1b46386832e8d27 0xcba369c711065d 0x1c5419746d78e26)) (q (w 0x1b7638b8370865f 0x1aca1b8c71906e1 0x1e4402346b38f22 0x19d63c88674808f) (w 0x1a2236ec7910db9 0x1d1c35446898f0a 0x1ac637d86b08d53 0x1a3a054c6fb0151))))) (q (q (q (q (w 0x1df4349468f8efa 0x19b63bf866c8d27 0x1b42348c77f0d21 0x1de434b46d18efe) (w 0x1ae63bc86b88d2f 0xa35fc7790d7d 0x1d8c0e340038ec6 0x1b4e3b186d2838f)) (q (w 0x1a6a346c73b0d19 0x1cec356469b8e76 0x1bee39d87388d5b 0x1b5a33bc73b0ced) (w 0x1bb435746d78e76 0x1b0e37686c28d5f 0x5a19bc337002d 0xb4c00b42d785ae))) (q (q (w 0x1bb640a801685a7 0x5a385c87d002d 0xb5400b42c98592 0xb6616c801685ab) (w 0x5a199c333002d 0x210c00b433d867a 0x1c4643d80168e1b 0x5a389c86f002d)) (q (w 0x222400b4715910a 0x1c6644080168e2f 0x5a39cc873002d 0x21dc00b473b8f7e) (w 0x1d8e42c80168e8f 0xcfa00bc7df002d 0x206419f4015802a 0x2e005833e8ef3)))) (q (q (q (w 0x1de2008c011067d 0x5dc376433f9062 0x1c2e417870a8ddb 0xb62164c8170591) (w 0x203438642d9830e 0x1c4641487108e1b 0x1c52389c81d0e25 0x20f438b47159072)) (q (w 0x1c6641a87188e2f 0x1cea39cc8210e71 0x20943a3473b8f6e 0x1d8e40887628e8f) (w 0xdaa00bc7d7002d 0x16f4499436b8bce 0x1ba60c886e88ef3 0x92a3bec1910a0d))) (q (q (w 0x1fb23bfc1911276 0x27123c2c285050e 0x63c3c8c239046e 0x1dfa0c7c249049a) (w 0x1dfe2f1895311be 0x116416389cb0de1 0x1efe06985e5050a 0x1a1c3a7868b0495)) (q (w 0x14fc306878d0f0e 0x1f7e2ef81910a4e 0x4240ac5db13a1 0x189240bc4a70962) (w 0x20862b4881983de 0x20c6115853f14a5 0x14b40ed83491291 0x292a421c5030a0a)))))))) (q (q (q (q (q (q (q (w 0xfe41fb83bd05fe 0xa1c14687da90b3 0x2086410862090df 0x44e11c81130ce9) (w 0x16fc37287250a05 0x178c29387df0496 0x18a233ac53f0322 0x170c33a487388fe)) (q (w 0x26640da46758fbe 0x21de071840e8fbf 0x23c428185bf0c15 0x270a43dc5db11be) (w 0xf4a43ec3b9076e 0xe5c19348818192 0x113c06483d8910b 0x23ce4798a0a9113))) (q (q (w 0x1a141e949338c2a 0x32449dc10f0d0b 0x29e41934981889e 0x249c4b7824c9387) (w 0x170c52e49c592a6 0x17e432649cb949e 0x14f42b7859493a3 0x293e0d381b493c3)) (q (w 0x25a2529c4810289 0xe541974969891e 0x173c2074a5d871e 0x124624884d094f3) (w 0x16524f4c9e90b35 0x6d2559c52d0a5e 0x9820dac17b02f2 0x9862fd84b9078a)))) (q (q (q (w 0x2ae61e380f5016d 0x27a63a4877513d1 0x3c607880030d3d 0x154636b875b0aa1) (w 0x10fc34fc48f09a1 0x124621f84909587 0x2b1605f80e50211 0x249c48788dd07a9)) (q (w 0x2b36268873f0e7a 0x1a6256ac2091515 0x110c34f40038006 0x1a7e1ad86248d33) (w 0x167256dc0bb0ced 0xc9a27fc1bb09fe 0x1c5a56ec06f05c6 0x2b86464800b0022))) (q (q (w 0x135a572c43d07a9 0x3a40864395872a 0x140c4134ae780ba 0x135a576c17902fe) (w 0x18344614aef889a 0x2052578c52d0a66 0x17cc30748158bde 0x7dc0fc863295e7)) (q (w 0x2bde2ba863095eb 0x1c6a57cc0210a0d 0x76c2a7471b8d26 0x85615a82148a9f) (w 0x299257dc2b913a1 0x140a57ec2cd0596 0x76430a4aff8a62 0x2bce13f8af283b3))))) (q (q (q (q (w 0x43a001c00301b1 0x1a82580c063019a 0x1bc0db4047808e 0x2be60c98af89607) (w 0x2c161a3834b0a0d 0x1cdc05f80bb08c1 0x2c1e54986d31496 0x14b42a786db0eb9)) (q (w 0x14cc29786308a9f 0x2c2e1a585009613 0x1882586c2790581 0x18c2587c5f90a7a) (w 0x126426a8b1186ce 0x2bfe2968afe9627 0x183258ac2a50581 0xe2c1924a8d951a))) (q (q (w 0x2c660528002962f 0xb0258dc03505a5 0x98a58ec27f0546 0x7c0db4b1f8356) (w 0x2fc05383d49643 0x540088710814f 0x15343054b238016 0x7660ed81d8964b)) (q (w 0x2c9e0c980630375 0x2ca60878a710375 0x2c6a595c5790a41 0x3f41314b1b8302) (w 0x2cbe3b08574965b 0x18ca598c2a70589 0x15fc4df4b338bee 0x21c1d2809c966b)))) (q (q (q (w 0x15ec1828386966f 0x2ce625f8087074a 0x2cee36b875b0a99 0x16ba59ec7670ae9) (w 0x234c0864b3f8a7a 0x9fc58a4b4189a2 0x86410f8970962b 0x15f40d5851c9687)) (q (w 0x2c0088738968b 0xc9a450c8a1002a 0x18da4dac4d5136a 0x1bac1564b478aea) (w 0x26de4db84d6855b 0x1d7c15285f7168d 0xf425a3c6d11292 0x1bcc1604b49876e))) (q (q (w 0x2b640874b4b95ae 0x18e42dc863695b3 0x18de16289410b73 0xc9a31cc6ab1601) (w 0xc8a5a6c6a71542 0x15bc3184b4f85ce 0xfac1aa82f696a3 0x5bc04c4b5387d2)) (q (w 0xce404383a5090e 0x26464c88a0296ab 0x14825abc65f142d 0x2b641624b598afa) (w 0x2b145808a4a96b7 0xb6c1914ae795ce 0x2d7e2f7895c96bb 0x4458d4b61893a)))))) (q (q (q (q (q (w 0x2d9600582f696c7 0x2d9e1f483eb06aa 0x15e432485cd0a39 0x173428d4b698cb2) (w 0x2da42bc808d0c92 0xa344f64b698cb2 0x286c16049ed88aa 0x126424786d696d7)) (q (w 0x12642478a9296db 0x2dc64cc82bc96df 0x2326464801515c1 0x2b863918aa114c9) (w 0x2dce2bd83050a41 0xfa25bac43d1385 0x21da5bbc3bf082e 0x24b4268487785f6))) (q (q (w 0x2dee329893e96f3 0x432547c52b151d 0x194c4e84a7194e2 0x2dfe22a84d096fb) (w 0x43c5c0c8d309a9 0x2e065c0810c9707 0x27d25c2c30b081d 0x2e1e2f0844d0a7e)) (q (w 0x230400a80110e31 0x151c54a82c69713 0x24641634a958516 0xb54235833e9717) (w 0x2b5c55d4b8d802e 0x134449483d4971f 0x2e4e48786329723 0x134234fc69f16f5)))) (q (q (q (w 0x10b40d14b959256 0x2e5e1e382d6885b 0x248626889210c61 0x28625ccc5ef0c61) (w 0xaec3254b9b8afe 0xaac31b4b9d8b02 0x2e8633385ea973f 0x14ea5d1c6590bd5)) (q (w 0xbec1904ba586ee 0x152417488da974f 0xba647889270bb6 0x9604f80250139) (w 0x146c5d4c1b10a39 0x2c16a4bab8c56 0xfac23784630156 0x13525d6c05507ce))) (q (q (w 0x17bc3a64baf8732 0x154c310474d8a7e 0x2ece3b7859a9763 0x28925dac53f1519) (w 0xa1c5da4a258096 0x247c1fc4bb58bc6 0x27643c94bb789a2 0x2a6426b4bb98bde)) (q (w 0x281c30a4bbb8b36 0x15cc2fb8948940f 0xfd42dc863506d2 0xfb25dec8ed121e) (w 0xac45424bbf8782 0x91617182449783 0x2f0e28d808d0a39 0x2a7c2dc4bc58ade))))) (q (q (q (q (w 0x2f1e24b84d4953f 0x143250fc5e1143d 0x13e42854bc989f2 0x235a5e6c53d1797) (w 0xefc2074bcf8bce 0x2f4e0d687a297a3 0x1342440c2e31101 0x13e45e149ef93de)) (q (w 0x18c25ebc56f17ab 0x3b433d4bd98ae2 0x2a4c197885901ce 0xbf41b586dc97b7) (w 0xdae48788ed0ae2 0x4ba36ecbd70c61 0x105c472412f8222 0x2f76046841291cb))) (q (q (w 0x2f425c9cb930f01 0xb8c1e94bd181fe 0x5640ae814097bf 0x11442a2893282b3) (w 0xa2c0ec82c682bb 0x24ce27c85d883b3 0xfa25f0c2870ce9 0x4225f1c3e70066)) (q (w 0x31c08446858d0a 0x32422783d297cb 0x2fa64ab824c97cf 0x13c25f5c8ed13bd) (w 0x19225f6c663075a 0x34c1264bef8af2 0x2fce0f6819e97e3 0x2a125fac47f0c4d)))) (q (q (q (w 0xd4a5fbc2bb0b0a 0xb1a168c2d10596 0x160c32443538df2 0x2fee343875497f3) (w 0x2ff6206837b081d 0x9325ffc4170819 0x24da600c5cb0dbe 0x11fc5bb49378832)) (q (w 0xfa41aa83ea9807 0x23ae18288ea980b 0x17aa5ffc4bd17fd 0x19942f54c078cb6) (w 0x13ce0b984f29813 0x302e20580550819 0x3022606c3bf082e 0x14c2074c0f8832))) (q (q (w 0x30462b1819e80a7 0xf5a277c17109dd 0xb2c16785e5019e 0x2fae5f5871c9827) (w 0x305621b842f07d1 0x42260bc53d17e9 0x306616582cf131a 0x143a60dc3c307d1)) (q (w 0x2fa41eb4c1d89f2 0x307e4a9824c97d3 0x13b2516c28b1459 0x13ca610c47702e2) (w 0xe6c2cd44f3896a 0x139c2f54c238456 0x309633085ea89cf 0x166a168c5e305a1))))))) (q (q (q (q (q (w 0xa1c1254c27844e 0x248e49185b89853 0x2f52615c65f0bd5 0x6242884c2d8af2) (w 0x30c624b84d0985f 0x142a619c3c50819 0x174c5f9c50f17e6 0x252e4a58262986b)) (q (w 0x132261bc47107cd 0x125c1fa4c39866a 0xfd261dc2cf059a 0x12c459a4c3d8946) (w 0x30fe35f81a8966b 0xb02620c1eb033d 0xe845cd4c43850e 0x1c4a5cdc65d0662))) (q (q (w 0x224c008800b002a 0x10341858b969127 0x1e40a04b978822 0x82429d4c4588ee) (w 0xd2c210832e988f 0x312e20d85ea9893 0x177422685ef11ed 0x313e01a819e989b)) (q (w 0x3146286850b03d2 0x154c2db86210b9a 0x35433d45b78cbe 0x5439d4c538186) (w 0x1f2e3e5800b0022 0x18840f7826703a5 0x11fc44a4c558c4a 0x315e06380cf0fd6)))) (q (q (q (w 0x2e26460800b1711 0x30a23c8c7910499 0x2584614c17902fa 0x14ac0da4c59850e) (w 0x203c2ef8c5898b7 0x30a62ef8c2898b3 0x257262ec75f0ae9 0xf5a62fc455051a)) (q (w 0x2d2c0844c6185c6 0x26de1cb89b69697 0x2d6e034822516b5 0x266a631c2e30a09) (w 0x24e41fc499b8356 0x3196034810e9273 0x2a12633c5531791 0x12543184c698af2))) (q (q (w 0xdf41ce4c6b8bde 0x254c6144c6d8a3a 0x30a44074c6f901e 0x5e40bd8b0298e3) (w 0x209c61688329607 0x14a44134c2d8a56 0x312c411857917aa 0x2c0c4d088330cb2)) (q (w 0x31d63638b0298e7 0xbf42508b110641 0x1d5c5e5869305b6 0x14a429588270a9a) (w 0x20ac40981bf00de 0x108c1a58c750a7a 0x17bc50185cb0c1a 0x5fc0be8c731076))))) (q (q (w 0x1c0436386f10bbe 0x1e3436f82870f26 0x203c6378c290d0e 0xc863da880b1036) (w 0x13e4588c5791755 0x202c581852b1066 0x203c56986e50e42 0x1b7c5694c6f8f6a)) (w 0xc73901e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1703885830509216145507382959587332),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(18,7674638256168252850309),(35,84929621543246900267909127),(39,113260906021007),(41,7969961829224420794503),(68,15302172813),(70,13356032097),(74,1153038616421261446),(83,102762974726246477106176019),(84,130869245464505973024653331),(86,194065480187912),(119,14462382474972792766470),(120,212945635287622766310694371332),(131,287227781813447321254958891016),(137,1022563257384520706310814203923),(145,999901932284960910),(151,10478448742390829391892),(152,64383048328718116948459667),(166,137454121820307),(172,67405731727066671241920652),(174,4612208498113080041532),(199,3434472669205577010996348624683282611283591174),(204,10773348923201055662084),(205,10773348927599370608644),(207,11544076420),(208,15302230181),(209,1144052860663316666),(210,15302172804),(212,161631296610310),(215,544750442628953971534915158044),(216,13356032126),(218,1333122667527872547),(227,14794766160564486242338),(236,14020966716627279904813),(243,176478126571600),(262,113260906135695),(266,8781442908838572581009),(276,1080943078694789144),(285,1819486138784964626),(290,287234733948715500241504845860),(292,1387141674136010772),(296,3137905),(303,2810153),(304,1139531116677685405),(309,138551150084251),(313,124258908332187),(314,175925887311889),(330,9335106447525364908189),(333,176479200354398),(334,16912982172),(335,2576168112700828905866535981408297),(342,14757962747159198941214),(344,1148546560659128482),(345,633902377769191254640641196191),(353,238048428654640),(356,80273342496835),(360,13134550210372281212969),(361,887298196832829572),(362,896305396087570564),(363,950348591616016516),(364,124804368744580),(372,15385147562958699274317),(378,116561924366468),(379,125358017388676),(380,125358554259588),(385,1468220762757849094),(390,562996686222671901),(397,1139543212849496240),(400,563014830446510115),(407,15053020595190753755202),(409,923326993851793540),(411,932334193106534532),(414,986377388634980484),(415,119860593524899),(425,29058629680),(437,124826276857163625293021263),(440,126941269766614630185615374),(458,1585329197751697485),(462,117661570228358),(485,981902380739747986),(489,1531274456545656852),(492,35062427851552446051024916),(493,66497856775239681491239059),(507,1540282755446259734),(510,1265563178176659478),(534,1144052860663341242),(538,9371954918370892693659),(584,1585320401255964703),(610,1144031959606616104),(627,123709890953425),(631,77379554490089514531545245),(633,77380661308242536426627217),(638,4686035998007800537158),(639,61150491679154695724429164440912732168),(651,175930249445405),(669,1144046262788145326),(678,13429734148748914294828),(679,2515296122367639808584604935618594),(680,2515288693821595319438654726225964),(691,1135039063399366828),(692,1080994217999302828),(693,1135039063399170220),(694,9335025395925070807187),(698,1648379043718479918),(699,1648386740299874350),(709,1144046262788087982),(725,66499000599473590939918484),(731,139104396026076),(732,1720444884026638398),(741,124826092412252981700476978),(768,1148555905367113890),(770,13134536697924198768681),(780,1031448573777313925),(781,10920981453922841731110),(795,572017632124321840),(796,1950105370647273477),(799,3137893),(808,1720444885033213983),(820,14351864145614343290884),(821,27917778992),(822,14499438098204019703812),(823,1139534965237235890),(824,563017029335293981),(825,117661570228391),(826,4612194980714644938793),(827,14942159955973048942596),(828,176473294159880),(829,15089733908562725355524),(830,8389107736),(831,8191210140627843006487),(832,4279923881266418958372),(833,114852565098911132782731356),(834,3394583752915957235732),(835,3547445),(836,126033542186047456325828627),(837,107598678076773038303895588),(838,3318031),(839,14352044302795457003554),(840,14499618255385133416482),(841,14352044320389790793794),(843,3252501),(844,1585336894333083677),(845,3318037),(846,11843025890646184722440),(847,9445881522749269713084),(850,309521886338974361763887595540),(852,3514649),(853,3547417),(854,3318043),(855,3350811),(856,3547421),(857,3383583),(858,3547423),(860,3252517),(863,3252519),(865,3350823),(868,17181712599),(869,4169180355983011160084),(871,3547433),(872,14499618272979467206722),(873,14794766178158820032578),(874,187468410421256),(875,14942340130748496445506),(876,3579060201952221798408),(877,15089914065743839068194),(878,115460864954007075964067934),(880,579423947990079194407487381654),(881,28186214448),(884,7221300425027028199148616788811796),(886,80273342496803),(892,3547457),(893,3318109),(897,3023177),(898,1337626268631859208),(899,4612235505416387600413),(901,80273342496875),(902,80273342496808),(903,990910679572709445),(904,1026900988382969956),(905,954843394345042004),(906,1134987379439861884),(907,1143994578694602878),(908,1080944183911415920),(909,12433582936723997425730),(911,10920940892388331929625),(912,3481897),(914,3481957),(916,9445881521098324426911),(918,3449175),(920,3514711),(924,963850593599782998),(925,80273342496792),(930,10920981424784978264089),(931,1008886589873487968),(934,2576175540341064627155385100779568),(935,3449189),(936,8117504253864033755205),(945,80273342496820),(951,3481969),(952,75564874335441879278280861),(955,17114833112),(956,7748667831708851914846762539794462),(957,2535603289261842429467074712936489),(958,881448370804924729786653646889),(959,126034354072493372836585513),(961,12544348966810663755796),(962,138548934582325),(967,14130714927699528908848),(968,3434472669205577010996348624683278762053255172),(977,15369552038),(991,562996686222655517),(997,119860593524760),(1007,11843278096073809510436),(1017,711649014467035166),(1020,4612235513113774637133),(1034,14020097521898996146236),(1035,9408893443614701092999),(1036,9445872513899875238061),(1040,77380587633869427754893516),(1048,13577366650333038419985),(1057,32519705015408352836630375904680141983094006906914),(1068,8052963399303364416781961557884932),(1079,10470006845),(1081,9445872506201682968733),(1083,972895731105456151),(1085,126035128867289459990429732),(1086,2150145892881844370974053398265860),(1088,12544240884268098887705),(1090,12101573076292473487368),(1092,35062427820024499074736153),(1097,981901280825409620),(1104,981902380337037398),(1124,1144034165945630846),(1128,11074084998),(1129,2892057),(1130,3579091739243838603272),(1131,14093884498194169839678),(1132,12618104422856248696854),(1133,940937193163764747767149928516),(1134,1720444882952806462),(1135,3416421),(1136,9663881225),(1137,3468379737509561810952),(1138,122060220833942),(1139,12618009843414641926169),(1140,93091568137790504300855321),(1141,1148536666665402575),(1142,3383639),(1143,2810185),(1144,3416445),(1145,209464549187676),(1146,309521886338974382107604516944),(1147,37783433390988083753369692),(1148,37783433354950489835978772),(1149,10920927384338228887560),(1150,15973376166),(1151,1153061708313116883),(1152,544759509646406076895413289100),(1153,2810137),(1154,10367601645863683375126),(1155,1013432525395492894),(1156,287227781813447323454183489544),(1157,1153061709319864540),(1158,12544308438262644121620),(1159,3383679),(1160,2576175539736601708340870654853168),(1161,1387154318519672857),(1162,1062970466795225140),(1163,1067421288924741684),(1164,3121473),(1165,277332120402534598015944507438),(1166,1153061709319733436),(1167,2892119),(1168,38387896309803697107091548),(1169,4685968444013859700798),(1170,3449141),(1171,3416405),(1172,2892117),(1173,3514721),(1174,2892097),(1175,176478126587984),(1176,2629941),(1177,137454323122354),(1178,3449173),(1179,1013428127752511638),(1180,945889557857612060775072587798),(1181,3394583752915957219336),(1182,2892085),(1183,1153061709319864508),(1184,3137857),(1185,1148557008301686972),(1186,226505905651792),(1187,188572754493520),(1188,2150158270771006118241827568320546),(1189,1441249748434731056),(1190,102767106905006482641027092),(1191,8302007728900404797638),(1192,23689936944),(1193,3416373),(1194,10367592619970448998420),(1195,2793781),(1196,287227781813447336650000859156),(1197,2353017036080758018233946767392788),(1198,37783433390982036238073916),(1199,572025877991653407),(1200,20737130544),(1201,3514709),(1202,25692699239112873404039188),(1203,1153060607593250925),(1204,14093884494344469831742),(1205,9335052421375286984858),(1206,4169401048307872243732),(1207,12544308434413078077460),(1208,14905446625006743552034),(1209,118761685827731),(1210,12544240880419607183380),(1211,9224371956933029240979),(1212,945889557857612051978509598742),(1213,3121461),(1214,314474553190377023139033096212),(1215,62870636653085369849487502),(1216,3579051193653321211912),(1217,37783433305389451108974621),(1218,4169419057209629024276),(1219,14020088509750529458227),(1220,89464348029142593159110694),(1221,972894631594852445),(1222,10367592633716290650132),(1223,2576143351784164678439316857831487),(1224,4686036008453496356924),(1225,2793769),(1226,2531625),(1227,1607842246274088968),(1228,2629929),(1229,15973785775),(1230,5152286701149998147341654684778638),(1231,153934379556886),(1232,175929444237353),(1233,1017933926403367090),(1234,11363716812595618291732),(1235,137454121795751),(1236,3137879),(1237,1013431976379195542),(1238,15200626083974682902576),(1239,2924841),(1240,175930383663135),(1241,3449161),(1242,3837359668177857445896),(1243,4169432588352093732872),(1244,3837359668177857462280),(1245,12544222866021097578525),(1246,103065538357668497993728060),(1247,1153061709319880926),(1248,79167588859913),(1249,3837359667078345818120),(1250,126034796722293547827896340),(1251,154487894016080),(1252,76171182126845240645615812),(1253,4612100396326377136148),(1254,3449129),(1255,14020088513050675347509),(1256,1153061709319749822),(1257,124252263604263),(1258,107601666485341776270606372),(1259,11807069261185844641852),(1260,15385147574505182036028),(1261,13023964333070359429180),(1262,623994323983116211369488777349),(1263,12618144956902162448454),(1264,13577880128860883583024),(1265,287233524321834030322677874696),(1266,140752522494164),(1267,1139536614974398628),(1268,1069618581506773910340428619824),(1269,106397278614312723568787504),(1270,4612235521360111583261),(1271,38387896309796550080167998),(1272,4686022498754461564959),(1273,107598678076773038304157764),(1274,1032477055597741123325957677124),(1275,137454121795771),(1276,35666890770370808653692998),(1277,4685909894469455069254),(1278,1017933926738911410),(1279,1585335794821480533),(1280,15168225391),(1281,14020097521899197399100),(1282,193521630584926),(1283,37783211994024354570174524),(1284,4279923881266418958356),(1285,193521630584924),(1286,4612235519711582265385),(1287,9445818464105330745517),(1288,9445872513900143747260),(1289,1153054011731607725),(1290,2924873),(1291,17181630677),(1292,633901471333153051283839123660),(1293,11843372712352948256828),(1294,563017030878797872),(1295,1531279404817883218),(1296,10920981455571303841800),(1297,4169401048307872350216),(1298,15167725703),(1299,1153061708313157822),(1300,1261037034399662085),(1301,4169401061503958065160),(1302,14020088513050675388461),(1303,114852565098911132782338093),(1304,12101573076290526912520),(1305,12101532530699741241361),(1306,67102393539577835217404049),(1307,3579091736498750930966),(1308,72541378852461533119168537),(1309,3514697),(1310,2695465),(1311,85767611424789),(1312,1661885442473639944),(1313,3121493),(1314,67102393593621030745907350),(1315,131951059410985),(1316,210560637960240),(1317,14647012050793696116740),(1318,12101573074642400837702),(1319,10921224649951651635236),(1320,228700096462856),(1321,76472122102460217629556876),(1322,180871340670984),(1323,11363577184513824161817),(1324,85763786219529),(1325,563000536660877337),(1326,123314603042287727034376258),(1327,75868175800576053846638739),(1328,153934379556884),(1329,14130737436900431904790),(1330,12101519014403300991001),(1331,125350030385204),(1332,228701170245652),(1333,63473212966842433723160152819062112290),(1334,8449599696438547349637),(1335,153941761531924),(1336,163279154626568),(1337,38387896309791051716222998),(1338,12101573072442370629640),(1339,12101573072442370629657),(1340,1130522268155822230),(1341,4686035992509906411542),(1342,125909249327173),(1343,125909248548901),(1344,563003285439946777),(1345,563000536660770841),(1346,1153061709319880894),(1347,14610298719827390726178),(1348,1080917242318888969),(1349,131953275027621),(1350,7708197100478817945883887129886780),(1351,131956697014313),(1352,79172421165080),(1353,14610298737421724516418),(1354,4612208498112744259629),(1355,126035128903311658865688636),(1356,3023201),(1357,34156139369260889183748144),(1358,4169401060404446437384),(1359,14094330355655180345406),(1360,3481929),(1361,1139536614974136484),(1362,141295700902000),(1363,228704928907344),(1364,12544348966810663952413),(1365,9408830389920510238877),(1366,15973785798),(1367,77380661380303427791585442),(1368,1135032458745126981),(1369,1657386792460812336),(1370,2531609),(1371,169876224376840),(1372,7932901679850289528979),(1373,28186230832),(1374,841868446055898499884641828884),(1375,14093884494344268267571),(1376,102762974748764479068676164),(1377,1585336894333083733),(1378,1261054626988498963),(1379,1540314091997552710),(1380,15975263202941212065817),(1381,12618144956902162473030),(1382,314471832406347153318309511188),(1383,35062243352584858605109268),(1384,45641229749455252426530836),(1385,1387155418031349785),(1386,131957435801765),(1387,3449113),(1388,176473294143496),(1389,1002751380351690879196421210116),(1390,99135754586077220890288153),(1391,153941627314198),(1392,12581134360319749333017),(1393,130304812990620),(1394,12544781329417523314708),(1395,983009019136208714960434618393),(1396,35060804348895833534660616),(1397,153933305774085),(1398,13135108664975164244003),(1399,1585335794821406800),(1400,1711506404651393084),(1401,1711436585662906427),(1402,14093884496544902029359),(1403,7748786679091591310113872567451694),(1404,881448370804924729784841445381),(1405,1153061709319749791),(1406,1477236207611355161),(1407,13134604256868827963428),(1408,1261054627659587589),(1409,1333122667058061337),(1410,107598678058756989990314020),(1411,1382790497486574173689316830798016512346079236),(1412,1720444884563615838),(1413,881448370657337264750505599044),(1414,21476384830),(1415,1153061709319733357),(1416,17114734818),(1417,115465402853049208513765455),(1418,175930384293947),(1419,12101532540046328512520),(1420,1703885830509216145508482672541700),(1421,108312969494662),(1422,175930249535519),(1423,104465551450262),(1424,89464347758918367367462917),(1425,8634103167071704154212),(1426,63145712906401119509957550318031568940),(1427,89464348029139843910148101),(1428,31433842382078812268691464),(1429,140203907399846),(1430,968378385436033183),(1431,1783487032539594798),(1432,175925082054687),(1433,14093884494345342009403),(1434,9445881522748665897167),(1435,72845418376549429549342860),(1436,1085485721589112977),(1437,2271899778577775274351287710793772),(1438,1837530228068040750),(1439,1153054009718079597),(1440,3579091739243838619656),(1441,14905446625006944854050),(1442,16175087791),(1443,4259615214973086965939501976721855833262358562),(1444,12544308438262912557124),(1445,279256163923705876),(1446,1265568675265019912),(1447,12101532542244747280389),(1448,14094388902452215595102),(1449,8412688192243149996164),(1450,41875570482603268438297033363745243272),(1451,139104395911381),(1452,132504440135846),(1453,279245718563225617),(1454,1477288986652753928),(1455,38388006981253793082736700),(1456,38388006981253792948256799),(1457,70730204155725630730969234),(1458,8634103167071704154309),(1459,579424855201029313284707827860),(1460,140203907596385),(1461,4612235521360849780796),(1462,122408425186410819356295234),(1463,119688342092277903713206338),(1464,163281637965872),(1465,132505581248678),(1466,8153929308272551559176),(1467,120960709206164),(1468,176478126587996),(1469,140204713017532),(1470,140204712902846),(1471,1585335794821480477),(1472,3579091732646768853000),(1473,3579091732646768836616),(1474,972895731106103431),(1475,1032479775865302696979031826500),(1476,1080983771162443888),(1477,25568968752),(1478,4482939947130961613721524744781852),(1479,18858098736),(1480,35062427860563493932122132),(1481,14056991008397483425854),(1482,235851754487900),(1483,8191327264454925795460),(1484,14093884498194169970782),(1485,77078319244941927860936911),(1486,9445881521099398045855),(1487,572017632124207135),(1488,1144052859925168344),(1489,17114734808),(1490,1144046262788169902),(1491,1477290084553752584),(1492,130857051938942),(1493,17114710242),(1494,38884482953724090928020864300525830295),(1495,193520556818449),(1496,9445872513900143747292),(1497,15680241429891131244592),(1498,940942028867029693286547226677),(1499,35666890770370808653692950),(1500,14130777986341454708796),(1501,34156213156237184021954608),(1502,309054892208587513470924364779689657658346083675635746),(1503,990912328840544404),(1504,77380661434355422365843618),(1505,15973761121),(1506,15167512673),(1507,1585320400987488287),(1508,15839568036),(1509,15839568068),(1510,15369535597),(1511,14093884498192559169598),(1512,972895731307823239),(1513,15369552007),(1514,15973785697),(1515,15368839265),(1516,115457101795695841719861327),(1517,3813588059840100953665745196412325225381961732),(1518,8191322758106854899809),(1519,1531279404817883156),(1520,563012082606710825),(1521,990910679573217413),(1522,1261037034668236822),(1523,12544222866020157857817),(1524,287227781813447340498492997652),(1525,12581251468754743345222),(1526,76473450434700800018350225),(1527,1153061709118578910),(1528,93091568137790504300855325),(1529,125909249589380),(1530,9335178530960543547549),(1531,1153061709319364767),(1532,1153061709118423247),(1533,2924853),(1534,972895731106570390),(1535,9408807868623838896278),(1536,2474746160557239841457292339200020),(1537,1139528917520195732),(1538,972894631594926228),(1539,17114603736),(1540,16175079640),(1541,999917878962176135),(1542,122060220833927),(1543,16175079639),(1544,1067479019526856836),(1545,1531270607046877209),(1546,986407079945396372),(1547,9335178518314481852525),(1548,4280027467904259899412),(1549,990910679572709523),(1550,15369535652),(1551,15385107008019447037972),(1552,68010268680583500598075549),(1553,1657386792662138897),(1554,16980386008),(1555,13577312605488242360361),(1556,169333179719715),(1557,16980517080),(1558,9408312410534836510755),(1559,129757741613093),(1560,1585320401323089951),(1561,999919528296767638),(1562,125908242956420),(1563,9335065929974743187652),(1564,9371954918370355814558),(1565,12618104424505515991071),(1566,103367843581518106952515615),(1567,218256145440774),(1568,11074117764),(1569,175930249560117),(1570,68009641239055374371422353),(1571,1144046262788145329),(1572,123314455468334038047637570),(1573,17181712597),(1574,4686036004055785652309),(1575,13221855397),(1576,129757741859005),(1577,123615801299355078483943430),(1578,633901773896631326170330546338),(1579,76473413523137769741950997),(1580,8389001251),(1581,1333127615330197539),(1582,1765472634030112814),(1583,4612235521360111845405),(1584,12544308443210312204308),(1585,107598678058756990325923876),(1586,1261030437329993745),(1587,139104396026020),(1588,1153061709319905470),(1589,115457101809206640400670807),(1590,1017931176885928070),(1591,140203101167651),(1592,20670554147),(1593,226505099862041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1465720,get4 s1465720 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1465720 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x172c2f78c6f1075 0x177c0bf817d18e6 0xc843da880f076a 0x1b9c4b18c6098df) (w 0x203c06785df15a6 0x1ed41da8c6f104e 0x9e44b343218642 0x7c42b4496795da)) (q (w 0x112c1ca456986ba 0x209c2a98832872b 0x188458182e30a56 0x17b41ea83d7087a) (w 0x1b9c2e5872112c6 0x33c56986df0dca 0xed40bf817d0f6a 0xc8441b880b0bca))) (q (q (w 0x2b4c3da4aed901e 0x316a637c80f18c3 0x89c63786e50e42 0x2bb432f880b1066) (w 0x1892576c321106e 0x19846254c6f88f2 0x20dc576881b18e7 0x11fc3ea4c758642)) (q (w 0x31de13c82850c4a 0x192c31285850529 0x1fc43ea82b908fe 0x43408780eb018e) (w 0x203c41681770d52 0x17e40378aed1036 0x30b20bbc321106e 0x5dc3668b0311f6)))) (q (q (q (w 0x5de037880f02f6 0x154c416c3e31795 0x14ac41388330b6e 0x203c0bd8b0311f6) (w 0x92a581c80b00de 0x209c2f1852912ce 0xe5c21e88330b6e 0x237c49584d509a2)) (q (w 0x2c0c36386cd12a6 0x202c0bb883b092a 0x5e40be85eb0f6a 0x20dc576881b101e) (w 0x5de63a88230642 0x11fc5fa85cf07d9 0x9e414280b90faa 0x92c12782db0a7a))) (q (q (w 0x5f42f185050a06 0x1a1c407817f02f2 0x259e39f88df0e92 0x13543a486cf1605) (w 0x20cc576881b072e 0x194c41d84950cbe 0x208c190883702ee 0x89c0d94b0398ea)) (q (w 0x93c1fc880b0206 0x243c36e85b30b82 0x1cf4367868711da 0x5e40be817b0e92) (w 0x125432f8833101e 0x20dc0bb86531076 0x2fd663a88230642 0x125432f8833140a))))) (q (q (q (q (w 0x20dc0bb86531076 0x281663a88230642 0x281441385271015 0x20dc0bb865f1066) (w 0x2e43874a058642 0x237c12785050e1f 0x10f430d86c712a6 0x5ec2f1896709a2)) (q (w 0x203c0bf817902fa 0x18b42a8859482f7 0xb141c783430bea 0x1dd426a84d10dba) (w 0x1b3c5fa890f0dea 0x6d441386c50e42 0x2814405822702f6 0x20ac40981bf1606))) (q (q (w 0x197c4198aed1036 0x5dc329883b092a 0x31d44118321106e 0x11fc31241778f6a) (w 0x5fe63b880e82f7 0x277a0dfc34308c1 0xc8658983630b82 0x3162316c23d0ee1)) (q (w 0x92a409c80b044e 0x203c0bc817d12c2 0x5dc40582270b62 0x2b4c4ab83d4904f) (w 0x189440d843d019e 0x194c413827902fe 0x203c40988370bf2 0x179c41d85bb0b62)))) (q (q (q (w 0x238a0bfc1770f6a 0x2cac07582fb00de 0xae412c848b0fe2 0x2eac2e6864b0c92) (w 0x5fc41986590af2 0x1ed440585e71076 0x33c530417782ee 0x1b9c354880f0f6a)) (q (w 0x5fe4078c611016 0x1bb43f8c30b17a1 0x10f45bb8be301b6 0x260c3c687d51406) (w 0xa1c61485ef0d0e 0x20dc411883b0bbe 0x5f432f86650cb2 0x206c20b83bf02f2))) (q (q (w 0x203c0bb881f02fe 0x207c0bf881b142e 0x2b4c407417982ee 0x5fe05c83ea82fb) (w 0x5de0bb8a17103d 0x208c1cb89e90589 0x20cc32986611076 0x1b3c37a817702f2)) (q (w 0x20cc11381b50e42 0x14ac638883702f2 0x20ca0bbc1791066 0x1c840da8179044e) (w 0x20cc29581770dca 0x316a0bbc80b02f2 0x1c840bc8833044e 0x206a0bcc80b0dca)))))) (q (q (q (q (q (w 0x1ed40bc817702fa 0x5e601a82f482ef 0x1ef20bec53d0b4d 0x195463441b59826) (w 0x1ed657e87bc8ddb 0x31123eac3bf17fd 0x14b4624480b82ea 0x44e0608112901f)) (q (w 0x20c23bec5e30ef9 0x115c17448138a4a 0x1a7e2fc869e85d3 0x271240dc33b1735) (w 0x14a456e481f8bca 0x209e2ee8a969047 0x27d22a8c52d0aa1 0x30643de482b8bc2))) (q (q (w 0x1ba62f186e89063 0x2d52419c5db1519 0x88c54a48378662 0xdae250836a9077) (w 0x1a7a49cc5e71271 0x179c635469f8ca6 0xdae1c6836a92c3 0x259e21f844b065d)) (q (w 0x27160bb80c515b5 0x27024fac01516c5 0x15a40a449c180de 0x65c12745698c52) (w 0x2a3632b89be940b 0x2a562ad822f0b5d 0x49a4abc9570491 0xd5c3144a9782e2)))) (q (q (q (w 0x14341aa817895a7 0xf5c629896695b7 0x2b760bb85e5143e 0x178c1278bfb0a09) (w 0x2bf615c864c95db 0x424481c90311b1 0x183c52187829607 0x1e0e2ee85c30b92)) (q (w 0x281e1cb853f140d 0x11d4591c8b71645 0x31545574b5588ca 0x129c4df858103de) (w 0x250c31085591646 0x20a445b8b3516aa 0x39c1fc4aaf8bf2 0xb7c2a0850096c7))) (q (q (w 0x229a5cdc5c50b6a 0x20225fac49d092e 0x2fd65fa87fd092a 0x26fa5fdc63d0bb1) (w 0x11dc27849bf8ca6 0x7f42cd4bff874e 0x16ec5ec4c1383ea 0x237c3744bd98b82)) (q (w 0x30a6145860e9833 0x18c23c7c78f0b71 0x2522616c5f5093e 0x31160bb849f0942) (w 0x23a2624c2c30f19 0xe8c00548e9846e 0x195c57d4c598752 0x20842b0862098b7))))) (q (q (q (q (w 0x31a62e983ec98c3 0x1342635c0eb0219 0x29aa638c4d50686 0x5dc0c74a6b82ee) (w 0x210e0bb8842831f 0x19b2334c1770cd1 0x5dc43e466d82ee 0x19ee0bb867a90fb)) (q (w 0x19da525c1771495 0x5dc4b8467782ee 0x1b6e0bb86da92e3 0x1a3a543c177150d) (w 0x5dc348468f82ee 0x71e0bb81c68d23 0x3c242cc17710b1 0x5dc5a340f182ee))) (q (q (w 0x25260bb8948968f 0x2b9a5a1c1771685 0x5dc5834ae782ee 0xe0bb8002960f) (w 0x153a58cc1771631 0x5dc5de454f82ee 0x2f6e0bb8bda977b 0x314a3c8c1770f21)) (q (w 0xe2c4a4417782ee 0x13e456d8bca98a7 0x31d62db855315b7 0xaac1604c779096) (w 0x2afe2de8abe98f3 0x282263dc4170f85 0x127431a85b3157e 0x24c41254c7d8556)))) (q (q (q (w 0x54401f867a9263 0x34409580c1029e 0x53c01f81508257 0x6fc0618177022e) (w 0x1a4c35787350256 0x13546388367065e 0x1bbc359852f09a2 0x25c201fc6f71256)) (q (w 0x292c3b041178cee 0x277c1b482ff0aea 0x20604081508257 0x2dda0a7cc7b0f81) (w 0x1344438886d087a 0x249c4958c3b036a 0x1bc437b803f11da 0x31f405c82c10dde))) (q (q (w 0x235c4b486350bee 0x54624e82ab0b72 0x2f5444781911089 0x64442341bf96ee) (w 0x6fc5ea85f7913a 0x1bdc49584d1087a 0x2afc34080b90582 0x127415585b90ade)) (q (w 0x28240a885e70b62 0x16c424e82ab157e 0x33c50441bf82a2 0x70c1cb8b468d5f) (w 0x11341b3803f0382 0x124426884d518e2 0xb0450486f71256 0x1abc3de85b90a5e))))))) (q (q (q (q (q (q (w 0x2afc0a885b1037e 0xb0201fc2ab093a 0xaac01f87990df2 0x5460bb832e807f) (w 0xc40168127028d 0x19dc35d41bf800e 0xe5c2cd41c18332 0x123421f8b908387)) (q (w 0x2c00887468d5f 0xcba3b0c8ad002a 0x11b43e54b918cf6 0xbf418f4c3b8902) (w 0x3dc2064c7d8716 0xd545694c7f878e 0x32060c8824e95a7 0x1f82548ca910f99))) (q (q (w 0x170c1864c83818e 0x7bc0a447078e0e 0x265c28041f183e2 0x1a4c39a845c932f) (w 0x93400f81c088bb 0x9344354c858496 0x321e30785c30bde 0x2c0a077c66d01dd)) (q (w 0x74414c4c8981d6 0x123454941d18392 0x179c4b44c8b8926 0x32360fc857492d3) (w 0x2fc62f2828517e1 0x2f0a647c2dd1721 0x2f3a648c5390a6e 0x1341ce4c93892a)))) (q (q (q (w 0x325e0c881ba992b 0x42a64cc0cf0215 0x151c4a44c9b8d56 0x26564ca824a993b) (w 0x2b1a64fc2fb0a41 0xbd2650c26305f6 0x313c2854ca38066 0x14d40e68c4f8a1a)) (q (w 0x10641ce41cd8a72 0x29be53782628a6b 0x98a652c28b1291 0x1ca2653c2a101c6) (w 0x1bc0dd4ca98572 0x14e02b80529957 0xb1a656c6db0ecd 0x14d42f54caf848e))) (q (q (w 0x2f0c0d6851b115a 0x147429b85390676 0x22b219dc5370a72 0x14e429b86611786) (w 0x19dc36045378676 0xa1c33a884e8a73 0x230429b88c510ca 0xcec64888ad0cca)) (q (w 0xcec0e688b68677 0xe5c24a84ce839b 0x14de067881e8677 0x213e2808a15063d) (w 0xb1a432cb79058d 0x290c50f48ad95b2 0x178c12548b78c16 0x26640dd48c18322))))) (q (q (q (q (w 0x92a50ac2c7118b 0x8458c4a43846e 0x33c171881e96f3 0xb8c2228b489923) (w 0x63410f81ba9693 0xe7e38d839e9963 0xf0c11f80f30261 0x39c05f810a8263)) (q (w 0xc9c1a384d68e37 0x2c2c26b4cb38722 0x2cca585c39105be 0x1bc1934b33854a) (w 0x13542208a5c996b 0x3b433d4cb789a2 0xa043064cb981ce 0xbfc5254cbb8be6))) (q (q (w 0x32fe22584d6997b 0x1672660c6910d79 0xa944b84cc38686 0x3745364cc58552) (w 0x2fc42e489ba94db 0x331e21e84d69377 0x26ee34389271375 0x332602e80ed0215)) (q (w 0xd961b683650b35 0x274262dc4b518b5 0xda45cc4ccb8cae 0x117a666c4a107ea) (w 0x193a369c6d30e6e 0x15e425a82b90cba 0x1cde15c86ec8c9f 0x2d62667c54b0c19)))) (q (q (q (w 0x7d40d44b598356 0x6da668c1b70376 0x17cc3064cd3808a 0x33560de81a88be7) (w 0x42a66bc593117d 0xed41eb83fb0626 0x217c62d886a99b3 0x8ea66dc7f710d2)) (q (w 0xbf4197423b8cee 0x92266ec2cd1972 0x333a66fc283032a 0xbf45c84ccf8516) (w 0x30fc5434ce185ca 0x33960d6851e99c7 0x6ea590c01b1641 0x172a673c01b003e))) (q (q (w 0x3342674c5330a62 0xa0c1244ceb8d7a 0x17d41974ced8316 0x16e431a836919df) (w 0x33ce041805899e3 0x86c0dc81fd0b2d 0x33de2bc8aac99eb 0x22a445e8c5b1001)) (q (w 0x1cd417e869299f3 0x2a1a22fc34708be 0x2a4a10dc2210436 0x290a110c457088a) (w 0xa9c54347358502 0x1b0c0d442a38546 0x3382521c2fd065e 0x334a670c2dd05fe)))))) (q (q (q (q (q (w 0x2bec4024cd3807a 0x10401c81b699f7 0xb02669ccd307f6 0x62c1238cfd998a) (w 0x1b4c1a58cc2848f 0x31060168c409987 0xd961b284211985 0x1472121c2430b95)) (q (w 0x18419145cb8af2 0x16145464cc385fe 0x34062b0819e99ff 0x2a342bc85831711) (w 0x218448b8bca9a07 0x74e0e681d2922f 0xa524eec1cd13b9 0x7344e44295839a))) (q (q (w 0x1b860e686e09393 0xac250cc1cd1431 0x73415942b1839a 0x2e0e6800a8567) (w 0x52008c1cd0021 0x73440b4015839a 0x2d9e0e68b66902f 0x2eb25b2c1cd16c9)) (q (w 0x73462a4bad839a 0x2f060e68bc098ab 0x27d262cc1cd18b1 0x29407741cd839a) (w 0x2c3b149f58f7a 0x341e113859c9a0b 0x6ac116857d0429 0x342e00a87149a13)))) (q (q (q (w 0x340e23284751a05 0x341600a80111a09 0x1c3201cc0390649 0x1fda686c00b002a) (w 0x1852687c7b3019e 0xf41fd4d11850e 0x344e2e1824a807b 0x342e00580111a15)) (q (w 0x345613d828312e1 0x345e3e280cf10bd 0x1f2a68ccd130c1d 0x16142c18c5508ea) (w 0x17e43db8a8d13a2 0x33c4334a8d8cae 0x34c3dd4d1b8f9a 0x1f1a68eca3f0f62))) (q (q (w 0x141a68fc861019e 0xa5448e4d218a7e 0x3ac08446578cae 0x2f960758be49a47) (w 0x50c03b811b03a5 0x1fd2692c2950292 0x74a693c85318b6 0x27d2694c2b5055e)) (q (w 0xe042634d2b81aa 0x189a263c9d1150a 0x4400b4d2d83e2 0x18a2697c00b002a) (w 0x130c3b04d3183d2 0x111c6704d338976 0x34360088d0c9a6b 0x70601182830381))))) (q (q (q (q (w 0x31c465c8363065d 0x125406684d51586 0x2ac3b14d37859a 0x34ee29e89969a73) (w 0x1d1a647c2e5191d 0x19ea69ec0f301f2 0x18ca69fc0bf019a 0x12cc6824d418ae6)) (q (w 0xe842784d438952 0x29140e94d458cc6 0x2bd415f4a459a52 0x35262b985949a8f) (w 0xad469482951a59 0x34b62e685d504c6 0xc7a66eccdd07e9 0xa444de4d4b8686))) (q (q (w 0x147a4decaa908b2 0x3b433b4aa998da 0x236469b83f498db 0x179c1da87311256) (w 0x35360758a7a9a6f 0xf5a6a7c3470da5 0x194c48e4d51991e 0x31be3308c6e923b)) (q (w 0x74a6a9c57d0a39 0x12cc6a2411f823e 0x35562b081d29a8b 0x322a6abc5851755) (w 0x1be43ba4d599496 0x24a6494833a9ab7 0x247c4ef4d5d943e 0x279c17a491f8676)))) (q (q (q (w 0x326e64d873293cf 0x357e2ee844d159d 0x5264ec5451939 0x31aa6b0c46708ee) (w 0x2e3c0864d638d56 0x3596035822b171f 0x359e4358ba310cd 0x27225a6cb4d0219)) (q (w 0x2a841924d6985ea 0x69c17d87a29ad7 0x35be2c282949adb 0x35c623284751a09) (w 0x1e446a3c2a91a8d 0x1a1c1248cdf032e 0x207c37887930e4e 0x35226b9c5e507ae))) (q (q (w 0x17c0854d75843a 0x35cc3518d7781da 0x35e61da82e31922 0xf5c4ad82430e39) (w 0x32e419742438bca 0x35f62508c8e9af7 0x4225c8c2ff1721 0x3e438a4d7f956a)) (q (w 0x15c44a44d8181e6 0x115c22289489b07 0x243c2b789609b0b 0xb6c5e64d8797aa) (w 0x36261d382f4979b 0xa8a5f4c5e517d1 0x8ac4564d8b9496 0xad41314d8d80d6)))))))) (q (q (q (q (q (q (q (w 0x13be25a84ee9b1f 0xed45f485c31af1 0x233a6bcc5e7019e 0x90c6b94d91980e) (w 0x42a121c5c70b86 0x3b4351872b007a 0xf5c6a783d4807b 0x9340e08a569a9f)) (q (w 0x18da0e0c0cf0bca 0x11e432b4d738ae6 0x11b415884c68caf 0x24fe49f86250ac2) (w 0x364e2f384a31911 0xb8c29b806b14a1 0x74a528c285019e 0x98c2ea823d1aa6))) (q (q (w 0x6d46a84d959a52 0x1cfc39e892706d6 0xed4357839709aa 0xe4c3694d518bca) (w 0x39c0768d508da7 0x10943444d519606 0xb8c17f845f0382 0x23b45f883d707ee)) (q (w 0x1a8c3508953124e 0x348c4188acf0b7a 0x17941da80eb1912 0xa5431241c1819e) (w 0x34743db8656884b 0x119462a445f9a2e 0x17e44e88a8d19fe 0x160c4df46898f6e)))) (q (q (q (w 0x2d445e148318986 0x6441718958951b 0x14f43be49598bca 0x2d4621e83cf0c52) (w 0x13c26cbc5870f95 0x28c26ccc37b06e6 0xe645194a3180da 0xed449483d49467)) (q (w 0x256c2e389589253 0x192c1c089d092b3 0xed46ae49d18bf2 0xe7410787a29abb) (w 0x326c46c4d9b8a76 0xfd46b681b69937 0x1b7c37288ed0e42 0x6ec35f821a9b3b))) (q (q (w 0x15bc2cb4d9f99a2 0x292c28d853d0436 0xb9417d830f0c52 0x24341eb83f5087a) (w 0x1b3c49388ed0eea 0x9e46cf86c70d8a 0x367452b8249046e 0x3b427c85e5076a)) (q (w 0x33c0378c9b01ce 0x64417189588437 0xb2c64749598bca 0x17342f68a8c94af) (w 0x12540378c9a951b 0x18826cec0cf0bce 0xd545e54da18abe 0x1741c78b069b47))))) (q (q (q (q (w 0x2edc26a83951586 0x1aac06683b5021a 0x2364476873d0e66 0x18921c7c4950bce) (w 0x1dc40e947338b9a 0x369e0f4819e9b4b 0x169a6d4c57b0b59 0x84c4ce4dab8af6)) (q (w 0x142c680850e9b5b 0x36be39f84ce9a03 0x262104c2091335 0x6ac6d24db1810e) (w 0x36b428f4da584c6 0x8f412a88fd03a6 0x2ad655a82489b5b 0x23126d9c52912b1))) (q (q (w 0x11b431248c5844a 0x15e42bd88c89b6b 0x36966948da49b6f 0x18a46dcc55b03a5) (w 0x36ee2e685fd168a 0x78c2d44dbd8c4a 0x3e41ce4dbf8ab6 0x6ac6a285211b2a)) (q (w 0x93a6a2c29502e2 0x18b40e94dc1957e 0xa5c2c08bc08c5b 0x250455f4581852a) (w 0x14340f085ae957f 0x7842864dc3989e 0x64412241e1989e 0xf344f242458bca)))) (q (q (q (w 0x132c32f8dc587e2 0x91629482449b8f 0x213a6e4cdb71785 0x2cac1c4853d05f6) (w 0x81c105831b0b52 0x13dc6df826703a6 0x197c58885790dda 0x213e5a281d28637)) (q (w 0x36ee23c8dbb18dd 0xf344f28d1d0f6e 0x2564067865f07e2 0x213a6e5c3b50a52) (w 0x2432427c5cd0bfa 0x213a6e6c43d0daa 0x1894314855b1052 0x1f1c68f806f1b9a))) (q (q (w 0x372e2f2865f1b96 0x1f443db85811a39 0x30f43d945818cbe 0x15f42908d4505f6) (w 0x11e42f383f10356 0x347414b87b7052a 0xed41f883cd13ca 0x33c39585810cbe)) (q (w 0x14a44ac82e30efe 0x35122c0c279076a 0x256614a82970afa 0xfec1fa80ed1af9) (w 0x8e467085e7076a 0x1a844a988ed049a 0x1794223810f0d46 0x20a41f88958888f)))))) (q (q (q (q (q (w 0xf5c22388a90fce 0x20046e686d507aa 0x1f1c68f8d9300de 0x21e44548aaf117a) (w 0x372c13c8581116a 0x16062f2865f076a 0x189429e843d0489 0x1602122c5f916f6)) (q (w 0xc6c4a145819b8e 0x197c4358b351ae2 0x253218dc85f1022 0x250e43085e10daa) (w 0x197c4a18dbb147d 0x1eec03787bb1022 0x138c6d58d70955f 0xbec471461f8c3e))) (q (q (w 0x1fdc29084a301d6 0xa544ac81ab0afa 0x17ac30f8943147e 0x1eec408865f07e2) (w 0x128469f880e8c3f 0x187c557480f81da 0x299c3dd806f0636 0x218429485e110be)) (q (w 0x5e218dcdc70b02 0x1734285850d15a6 0x5e62a9865f1422 0xc6e1e68c750635) (w 0x42469480870cfd 0x15ec5288a130f3a 0x139426c8d0d0fb2 0x11d4232847909c6)))) (q (q (q (w 0x18ea2c0c0cf101a 0x331424582bd03f2 0x19dc3c8817317da 0x170c11c81970f3a) (w 0x1f645f4824914a2 0x16046de895904f2 0x2104406884d07e2 0x337c38e890f0df2)) (q (w 0x179c01e87f50d0e 0x1aac6918d2710aa 0xf5c49386070e4e 0xed417185e5019e) (w 0x371c42487b90bd6 0xc6c63b883f0cbe 0x330c56e41f9879a 0xed451d896318fa))) (q (q (w 0x63a15ec2e30a52 0x35bc5e0418f99da 0x16066948b1e8637 0x5dc36788ed19a5) (w 0x18ee69588d88c3f 0x2f0233fc2590a41 0xa5c18d49438b0a 0x284614289848637)) (q (w 0x36c2528cafb0fe9 0x2e940e9853b00ee 0x17546d64aaf82de 0x18fc57f4add9a52) (w 0x2ef4377463f9612 0xfc4d882ab0506 0x2ca257fc4950bce 0x264c1eb4b1f80d2))))) (q (q (q (q (w 0x1cba175c2eb164e 0x29741fc85711766 0xed40bb8d2b12ce 0x12542f380cf0f7a) (w 0x1cac669472f887e 0x1cb466949678d8e 0x264e3cc87950d9e 0x264c31885731b05)) (q (w 0x1414141827b0b7e 0x1cbc4b388df0efe 0xf3c225843f15fe 0x64431f8227076a) (w 0x12542f285e70a4e 0x33ea2dfc0cf0f7a 0x3552397c48b092e 0x132c6e249938bfa))) (q (q (w 0x2cd66998afa95ff 0x189c2b08d290c59 0x18b62fc893e8c4f 0x24fe2af84810c41) (w 0x6d25dec6d71989 0x6d61da82cd17d6 0x2f0631085cd189d 0x2fa6076805d1935)) (q (w 0x27d25f5c9271a9d 0x1740864bed8086 0x7740d481b2987b 0x19dc15486c1198a) (w 0x3b408182c5058e 0x3341c786f70d9a 0x89c3038d37017e 0x2f5443041dd892a)))) (q (q (q (w 0x1bc5c1438f8ade 0x18429c81a898ef 0x1dcc30d81bb1826 0x231c0c882bd0d9a) (w 0x1ef406180d5117a 0x89c1cb852b019e 0x1a8c2de8c1e857b 0x1fac6918c89050a)) (q (w 0x161462d8657100a 0x22e427c8bab0f9a 0x20d42f283b51b66 0x33fc6818c549913) (w 0x346c644848b16fa 0x20d446688af0bf2 0x161c4cd4c8995fe 0x157c2b088c903a6))) (q (q (w 0x189431485fb0bfa 0x20f423c8295107a 0xbec520859699f7 0x313c3d1856f0a7a) (w 0x13e40e481ab1336 0x62453e85368b2f 0xa140878b290d46 0x290603782270a56)) (q (w 0x1ebc53ec175013d 0x84c1c4839b192a 0x8242cb87a30b0e 0x1fbc67d81ab1336) (w 0x13e43e8806f1482 0xed41f88db3117a 0x1f4267dc2270a56 0x2bfc4598cfb019e))))))) (q (q (q (q (q (q (w 0x7244a14cfb9912 0x34ce4148d038cae 0x242447181131a69 0x348c07586a1159e) (w 0x179467c87c700de 0xed46d988b510f2 0x36cc4548d330fce 0xbd461a4113876a)) (q (w 0x24260c280091266 0x195c14a8db50ec1 0x160c2fc893f1212 0x195e27c8bab0b0a) (w 0x41c67cca7f1651 0x1f4c3d8806f01d6 0x34ce113852b076a 0x129c26c8da10f95))) (q (q (w 0x316c6998a410d12 0x2eac2c186571b8a 0xf3408985eb09f2 0x912089c5f90bca) (w 0xed445488250636 0x1edc4a1845e848b 0x17e41228c6f052e 0xa5e68e8245819e)) (q (w 0x44c14b86571a39 0x33ec6448aff079a 0x20a45aa8c548227 0x11d469742979152) (w 0x1f943eb8c5508ca 0xa5c6d980d3048a 0x34ca122c5f9076a 0x37143448c5b1482)))) (q (q (q (w 0xf3432b84f90bca 0x161412286571a3a 0x122c4df8b7d0b06 0xf346448cfb0226) (w 0x264c314411395fe 0x3152122c2950c4a 0x2b3c5be8cff087a 0x349c0e080eb0916)) (q (w 0x20344268607076a 0x1ee42f288490bf2 0x706089885515fe 0x70414bc0cf0f71) (w 0xe5c63b41138226 0xdac67689488383 0x154370445f8d0e 0x195e2c387a31b36))) (q (q (w 0x34a44cd81ab0abe 0x364c0e488051782 0x20d445c87cd048a 0x1a2623c862b07e2) (w 0x2642ea8c950a3d 0x6ac3d38263010a 0xd741a88d291b1a 0x7bc13c82950662)) (q (w 0x11e431086251042 0x2d6a3ebc1711052 0xde43d3816b0542 0xde625984f10746) (w 0xa540e985650c51 0x20860d58d8e8acb 0x17f41bc8b230aca 0x11e43eb85d10bf6))))) (q (q (q (q (w 0x2faa1bcc1711052 0x326c35184a1093e 0x20041bc80e30216 0x21e43e3806f1b26) (w 0x179430383f1116a 0x132c1da8db30bce 0x195c4cd43798252 0x318414a8d290356)) (q (w 0x11e449f86251212 0x161c07c8d9a8acb 0x6ac15a899b04c6 0x6044f38d00856b) (w 0xbd468046578012 0x157c1ce80050faf 0x266c5e087a30b0e 0x242612281c90356))) (q (q (w 0x1a241bc84f90cae 0x36cc08983f1079a 0xde66e28479076a 0x1f1c344c06f1159) (w 0x1f9c45c8285044e 0x207c223890c915b 0x1bc08786a3124e 0x21fc3f587cd050a)) (q (w 0x330a223c5e5117e 0x6240c7850f05b6 0xa1415f82490552 0x2acc53087bd0f62) (w 0x1aac3438aa10ede 0x243439387230df2 0x22b427c85e5087a 0x89c29583b51b66)))) (q (q (q (w 0x69c3a2418f888e 0x1c9c17d86cf0f46 0x1bc29583d713c6 0x127c5f586c69327) (w 0x62410d81bb0942 0x1fa44c982db0a1e 0xed40378a410fba 0x13e42f385e50c0e)) (q (w 0x146a10dc2270a56 0x19ce29d851d0ce6 0xce41e580070fad 0x74414c89f70ce6) (w 0x188431285610abe 0x34c455141d189f2 0x365c4cd42998ac2 0xa645e081d30abe))) (q (q (w 0x86c0e885fb0bfa 0x13e432b8447031e 0xfc41e68379115a 0xed46d981130c56) (w 0x35720c7cdc50996 0x26c431d421b8b7e 0x1cf417f86f911da 0xed419d891f0e92)) (q (w 0xde624a80cf0bce 0x150c2a082a319e1 0x1df40bb8a4b1a56 0x1c944b383f511b2) (w 0x1c8c49388ed121e 0x14ac2f383b50e3a 0x1ef406a82e30322 0x2d42223c0c3019e)))))) (q (q (q (q (q (w 0x150e46f877f04f2 0xc5c3608c130351 0x186c0dd83f50cee 0x1b1c395876b12ce) (w 0xed42238a1f0a86 0x1ef406180d50bce 0x644113852b019e 0x18bc2cd444785c6)) (q (w 0x1dfc378876b057e 0x13c42b4838904f2 0x122c2518d0f02e2 0x2e468f82e3088e) (w 0x89c29580cf0f92 0x111e68e84791a36 0x11e422384f91211 0xfc41e68d1d0f6e))) (q (q (w 0x37140c780cf0226 0x23642138114831f 0x1ab433b80e70152 0x14f45028d751a2a) (w 0x1dbc01e86290486 0x9e413d868711da 0x1c9c38e8723124e 0x149417183d71af2)) (q (w 0x364c2f385e5076a 0xad42e88564807b 0x11e401e884b048a 0x18ac1f883cd0252) (w 0x1fd4420880d109a 0x21446e287b91b26 0x35e201ec113031e 0x4bc0b240a985c6)))) (q (q (q (w 0x343439380870d62 0x119423a84d9121a 0x74a08ac173087a 0xa642e885fd056a) (w 0x452097c4f903a2 0x17ac097843d15a2 0x36343ce80a91096 0x371401e87d9050a)) (q (w 0xf343dc8d930fea 0x18ac2f283b507e2 0x2144420880d109a 0x63c14b8113031e) (w 0x25b46b686ca807b 0x22f43e880a9844e 0x181c55283b51b66 0x44e32986611166))) (q (q (w 0x10fc6618c7d02a1 0x29d208ac3cf0896 0x12346478ce100c2 0x4541e884cf0926) (w 0x1dcc49389b31256 0x17941da876b0eda 0x54606183970a56 0x70c2b78bd50579)) (q (w 0x14ac113811302a2 0x2a944598887118e 0x44e32986610c0e 0xe2c0738c8f1319) (w 0x36745f486af021e 0x179c2f2806f18ee 0x22bc3e683b5092a 0x198468d88bf10fe))))) (q (q (q (q (w 0x117a0c7c03d0226 0x1dd43b482a50552 0x1f1c5eb81c30f1e 0x31dc113852b0f92) (w 0x112c21f8495072e 0x36cc0da85e51252 0x62459441b5876a 0x1bc67c899283a3)) (q (w 0x13e4113852b0bca 0x1f146d986611152 0xed43308113036a 0x1bfc0c5861e836b) (w 0x15c42a8832f0e12 0x1674225843f022a 0xed40a88379184e 0x89c29585e70c0e))) (q (q (w 0x86c1cb80cf0f7a 0x2c241288ab2822b 0x14ac2f38495022a 0x15c44d64115844e) (w 0x345a0a8c38d06d6 0x44c0c781b5022a 0x3542089c03d0cc2 0x340208ac4950bce)) (q (w 0x87468a418f85b6 0x213408a87b8836b 0x1984424865310aa 0xa5c0898851007a) (w 0x17844a6403d8226 0xfc44f2411389f6 0xf342658653022b 0x348c66d421b90d6)))) (q (q (q (w 0x1c9c35587bb0c0e 0x205c1ce42438226 0x69c2af8b7d0f46 0x35c4365891518aa) (w 0x2eac3dd85830b0a 0x217c121886109f2 0x204430383f10436 0x17e441f8867044e)) (q (w 0x7e401e886b0ca6 0x20446818d1c8487 0x90c10d885f0ca6 0x86e0fc803d10d6) (w 0xe5c24a8c770f75 0x24b45e3424390ce 0x28f444242519362 0xaf600d8ce7052f))) (q (q (w 0x218c12181dd0f75 0x33c20eec86710ae 0xfcc65c8393198a 0x2994658871b0cee) (w 0x1bc17581071046 0x17842f38227076a 0x1eec171852b1986 0x1aac367890f1542)) (q (w 0x44c393871d0e46 0x912083c85710c6 0x29fc49d411388f2 0xf34097843d1652) (w 0x20fc43382271022 0x174415a412f89f2 0x4bc121c5650226 0x1eec0378d930fee))))))))) (q (q (q (q (q (q (q (q (w 0xfc41e6810710c2 0x18ac433852b1022 0x20fc0ee885f0cc2 0xd4c3844107807a) (w 0x148a097c2271046 0x325462382051a5a 0x1e40ac8099013a 0x1e7c6a184b3010a)) (q (w 0x4bc1c4839b09e2 0x5c42b48279052a 0x219c315881107e2 0x28fc23c84fb0172) (w 0x240c635412f90be 0x4bc3fb84a301d6 0x19843dd85e700de 0x29f2097c1dd10be))) (q (q (w 0x161c109879f192a 0x8241c4839b0f46 0x44c2cb81ab1336 0x21843dd8d1d00de) (w 0x20441f88107025e 0x198443382270a56 0xf441f81dd10be 0x266a01ec1f90436)) (q (w 0x30fc15141078b0a 0xa0c01d8113854e 0xb1c162861b0376 0x64411386f90d9e) (w 0x24bc163412f8a4e 0x77656e858082b3 0x23fa0fccabf1411 0x10dc1e5421b8b06)))) (q (q (q (w 0x7e415f40b5816a 0x27dc05a8276854f 0xb6c40f42b5847a 0xde62f38c2c85d7) (w 0x21f2213c5251735 0x76c2a74437859e 0x117e2f18a04888f 0x3ba232c5e511d1)) (q (w 0x181c48b40ef8f7a 0x150e2ef8a2e88eb 0x34822a7c5e11691 0x177c4e745518bb6) (w 0x15a62ef8d108acb 0x28c22c0c5db0d05 0x316c59a45878a56 0x16fe22c87828b2f))) (q (q (w 0x26f230fc2cd19c1 0x14b464e463b8bbe 0x1a0e2f0895a8ce7 0x29aa356c2ff1485) (w 0x2acc1b246af9612 0x1ac62ed8a0686cb 0x189a356c2cd0d59 0x1bc5944627852a)) (q (w 0xe5c2b78bba8e37 0x1e3e17189748f07 0xb123eec48b1729 0x278428e48178dea) (w 0x1a9c0d3850d0ede 0x1c6c08786cb0312 0x89c295806f09f2 0x18a42fe8db88e37))))) (q (q (q (q (w 0x43a314c2950c4a 0x1744131487d80d6 0x34a451a8a44915b 0x23fe0d3894a91d3) (w 0x15de17e8cad0aed 0x3702481c11d02cd 0x1bc43cc890992a6 0xaac11382c5025e)) (q (w 0x243c48449178322 0xb02484c6ef0de2 0x1a45c741f983f2 0x247e5a181b280d3) (w 0x2eaa14bc2970375 0x13c2494c4f90b06 0x81c2d6492d82e2 0x17ac26c84dd18aa))) (q (q (w 0x19845f786ed0af2 0x3ac539492f8bf2 0x256e10e86da9297 0xac42ad8dbf0c45) (w 0x17e432a86ed0af2 0x26361a682f492eb 0xfd24c9c4f918a1 0x26b615584a3153e)) (q (w 0x15bc13182a10b71 0x38c28f85210baa 0x243c4ef83f905f6 0x20f24dec49511da) (w 0x172e0c181870b96 0x11fc2ad8da50ff5 0x197c4e7cdbd0c46 0x27845ac829493c3)))) (q (q (q (w 0x277c07180eb05f6 0x12542f3803d07f2 0xb04653810893c3 0x17544de86ef0d42) (w 0x111a4f1cb450356 0x9243748cb304f6 0x254c46f8aa10e92 0x1a8c35386ab0432)) (q (w 0x644294810f1652 0x22f443589e780de 0x26f436f4a0590aa 0x18a413c81ab0492) (w 0x281e2f3847f1b7a 0x26f415086a114dd 0x2d140d581f90baa 0x179c6de862904f2))) (q (q (w 0x14a44304a09892a 0x11fc5044a2f907e 0xc744a389de9413 0x135218cc4950632) (w 0x23b43a489df062a 0xc6408786a10d56 0x23b45634315892a 0xa8436f826305f6)) (q (w 0x7e412685d50a42 0x9e45a2857d0356 0xc6623f8dbd0c52 0x1a1c087891314b1) (w 0x2c4c4c7431d8d56 0x31c458488dd0c62 0xc74489c7490f32 0x170416783bb0632)))))) (q (q (q (q (q (w 0x28bc18a85c90b6a 0xc5624a85e70b1a 0x1bc4de86a1021d 0x2824314883f0356) (w 0x13524a3c5e708fe 0x23b449589df062e 0x331466f86df0dce 0x1f6433b828503f2)) (q (w 0x194420884d1096 0x43c07380ed00de 0x1aba4c7c4950212 0x92416385c303ae) (w 0x10f46de8279049a 0x1d244ef84d105fa 0x254c476890f0dee 0x1a8c35086a90d56))) (q (q (w 0x12542f3858d131e 0x1a6410c8b46931f 0x1d240d38cb10372 0x1aac48789bd0e42) (w 0xe2c1c886a10d4e 0x1f6c0378c77021e 0x20fc431886110ae 0x179c2c68947131e)) (q (w 0x278a4a3c315092a 0x11fc6de862904f2 0x243c357498f8bce 0xe2c34486a1043e) (w 0x1bc63b8285021e 0x16cc2f1884b0fce 0x1c8465886ae93c7 0xe2c35086a7121e)))) (q (q (q (w 0x21840378c77021e 0x16cc4c789e3107e 0x12542f3858d128e 0x8b43cf4315862a) (w 0x31dc1c483990b5a 0xc64314883f0afa 0x244a18cc49508fe 0x20fa489c2cf0b82)) (q (w 0xc744a3c10f00de 0xeec18c89130d56 0x279418a85c90b6a 0x12542f384cb07e2) (w 0x181c2c68975140a 0x198c62543158cbe 0x1ba218cc8b31132 0x254c46f83ad167e))) (q (q (w 0x85c11286a30f42 0x6440378b29021e 0x216c422888d0a52 0x8dc671431d911e) (w 0x1c8412788fb19a6 0x86410f895311da 0x2ca435186a10d4e 0x1bc2948191021e)) (q (w 0x178c42488a91156 0xc642f38c4b1152 0x217a18cc03d12ea 0xf418e83191896) (w 0x11e44ac8dbc8633 0x198e44687fb0fc2 0x217c037819115d1 0x16d462588491152))))) (q (q (q (q (w 0xf418e83190b92 0x111a18ac3150cbe 0x93c3748cb3046e 0x254c46f8aa10e92) (w 0x1a8c35386ab0432 0x178c037810f1652 0x312c29488250322 0x20a440887130cbe)) (q (w 0x4c004800f101a 0x163401e8607062a 0x135418b88fa862b 0x1c8449589df034e) (w 0x1b9437388ed137a 0x1ec414282490dbe 0xf43e087b7140e 0xc6624a85e70322))) (q (q (w 0xeec12786871225 0x178c2c683190b92 0x1f4424a85e70322 0x197c62589750f8a) (w 0x1ee43e387b70f82 0xc5601e83150f76 0xb1218cc9050211 0x35fc127431d9212)) (q (w 0x1aba223c23901ce 0x93c2e186e99626 0x254c487874919da 0x178c35186a10d56) (w 0x331418e49058322 0x178c13d82831686 0x2d0c33549098322 0x7e412482a512a6)))) (q (q (q (w 0x332403186771212 0x21fc45f8905021e 0x64422384950bce 0xa1423049058bc6) (w 0xb3c194832d13f2 0x18c37d8677059a 0x18fc594890900ba 0x24142938227130a)) (q (w 0x181c2f18191088e 0xca624a85e7007a 0xcb66628d7312e1 0xc661de80e70631) (w 0x118613d82830659 0x1e421fec3fd0211 0x178c66f8249032e 0x11860da84608c7f))) (q (q (w 0x2ca237dc9531831 0x89c03789058322 0x233445e89098a4e 0xca40e088b892b3) (w 0x279c45c4329892a 0x125c57d8800931f 0x24241cb8c770916 0xca44ac898f0ca6)) (q (w 0x118467e43298c0e 0x337c07680650cee 0x1aac3438109021e 0xc6426a87490df2) (w 0xfc442a84c50bce 0x11861cb884d1082 0x34342c9847b161d 0x192c4e884bb0ade))))))) (q (q (q (q (q (q (w 0x348c3fa82b915f6 0x1d243a186ab0ede 0x25662fc803d108a 0x13545e3848b14a1) (w 0x1494230865312b2 0xca44258851072e 0x1a9c2b78bb28653 0xbec08781a70a42)) (q (w 0x25b403783970d96 0x219c41f8a2f044e 0x22ba194c3150652 0x22a2230c89518e6) (w 0x11824acc88f18e6 0x263e01e89591212 0x27464228c731091 0x263c42d8c7310bd))) (q (q (w 0xc5401e832913a2 0x165c14a869e8653 0x20943ff87e517ee 0xec0d445978ca6) (w 0x93c2c787788077 0x254c37d890f13d2 0x149c36386c50d9e 0x6ea3bcc1910bc6)) (q (w 0x1af43bc861b0076 0xaa40e386910dd6 0x245c13d8283063a 0x6442f18527130a) (w 0x1af401d431d844e 0x125418e46eb8d22 0xc7448e87d0863b 0x9e414287b108fe)))) (q (q (q (w 0xf43e087c9130a 0xc7463987c4863b 0x1baa18ec03d0f82 0x1bae13d828303f6) (w 0x1ee43e3831d0f99 0xc5618a83290f76 0x154c2db882d0839 0xe2c5de431d9856)) (q (w 0x31dc2dc8c710653 0x1a84487849506f2 0x1bc08786ab0e92 0x20b610c89488ef3) (w 0x74c221868904ca 0x189414c87eb04f2 0x31c41c5843d048a 0x41c3978c7709a2))) (q (q (w 0x1de455288cd0bf2 0x1aac4a9874919da 0x20d4037810f0d46 0x13e4303887f117e) (w 0xc740548bd50ade 0x2b6a221c3f10996 0x154c2db831d1896 0xbec5ae431d8cbe)) (q (w 0x1f8462d82428e5f 0x223432b86610ff6 0x1c6c230424389f2 0xf41f88443063a) (w 0xf044fb4443862a 0x19dc68a824c8caf 0x1942e185b30552 0x43c31885b901da))))) (q (q (q (q (w 0x1aac343890f0212 0x135418c87490e7a 0xfc442a84c50bce 0x343218cc84d1082) (w 0x3432262c46908f6 0xa642af81d30cae 0x24a432984c50c42 0xe5c18c85f9020e)) (q (w 0x2f0c18e856f10a2 0x110c406884513a2 0xc5427c803d07e2 0x217c05488668533) (w 0x216c41f8c73063a 0xc5401e83f10532 0x12545be87d08533 0xb1426a82a10916))) (q (q (w 0x1dd43b986f91256 0x14ac1cb856f0b36 0x1f143e68bd5044e 0x1ee43e08c73063a) (w 0xf41f883150532 0xc5606d856c8533 0x186418cc03107dd 0x2064485444385e6)) (q (w 0x5ec3d8456d8bf2 0x11a423d87ca82f7 0xb040da82c48caf 0x3740a441b5998a) (w 0xdd404f471b80e6 0xab23bcc08702d6 0xab610e81c7838e 0x164a40cc20703a5)))) (q (q (q (w 0x35ac353490b8726 0x1ae43e806b0736 0x11fc234847b1a5d 0x88e1118cc4922f) (w 0x15bc29088fd1941 0x170446e86310542 0x243c4768495137a 0x11c423c87e0923b)) (q (w 0xb0411182c688e3 0xcbc2a0890a8447 0x109c549490b86f2 0x109e1fc88590776) (w 0x263e476849506d6 0x6d411181bd1a29 0x1d8a0dec677036b 0x36c1ed49bd81b6))) (q (q (w 0x9240eb82c687b7 0x178c64041d78506 0xc8c002818e93c7 0xbec1be839d0a56) (w 0xc743d184610a3a 0x5ea0c7c8a909f2 0x31520bdc279050a 0x1ecc15d85830cae)) (q (w 0x122c24b8b7d137e 0x17e401e87c10f6e 0x11fc21242bb8ca6 0x4400a82d2884b) (w 0xcfe17982ed067e 0x6f2230c1ab0c51 0x195e05e80cb00ba 0x195c0da8c6d0219)))))) (q (q (q (q (q (w 0x2f406586ef0d42 0x11860c1846093cb 0x2f406580ed0379 0xc9416f8b9093cf) (w 0xda45974a05864e 0x179c1fb893910b2 0x23b446f8426940f 0x238a213c6ef0de2)) (q (w 0x4aa504c05f05fe 0xeec1bc89690552 0x12542f3838b17b6 0x25a63368cea8257) (w 0x2822518c0ed1879 0x80446e4a3581da 0x179c503893907f2 0x109c17f81bc940f))) (q (q (w 0x109e65781ba837b 0x1a9c35487210dee 0x1bc2958a3d821a 0x31cc4578a41844e) (w 0x69c0c8818e9487 0x212429587450376 0x279c37989b3139a 0xa6401e83f10206)) (q (w 0x212411388ab10ea 0x31cc45788491486 0xb6c69d418f8532 0x13dc634862105f6) (w 0x178c294884f0a42 0x7242be8b451487 0x11fc314895908c2 0x1f94412831d00de)))) (q (q (q (w 0x30ac32f841b13a2 0x2e401e83f1031e 0x212a0c7c299018e 0x12542f38851037a) (w 0x89c51e41bd859a 0x1aac37b89130cae 0x243c584899f0d52 0xfe41dd83f7059a)) (q (w 0x195e47684950bce 0x2f406581bd151e 0x24e41b485e71612 0x23b424a83f7121e) (w 0x125449c856f17aa 0x279a0dec90f11da 0x125442088510536 0x1d2437c89e68537))) (q (q (w 0xe5c4da84d50596 0x25662958103092a 0x179c24a890f1612 0x32cc09584d493a3) (w 0x12545848a3b1256 0x91c668412b8bce 0x2c2409586f70d9a 0x1af433b85e7092a)) (q (w 0x91e06580bd0cda 0x247454681ab0c4d 0x315c4028247151e 0x274443f88350fd6) (w 0x23b424a80c70bce 0x40c07680eb121e 0x12544878b090536 0x277a0dec1bd0bce))))) (q (q (q (q (w 0x135214dc2cd059e 0x1cf4350810d1512 0x772313c1bd092a 0x1eac0b78d250392) (w 0xe5c41a87eb100a 0x134426a843d0732 0x1cf431380e301d6 0x18ac05c83f1037a)) (q (w 0xa6424a84cb018e 0x3b412341bd831e 0x1f9c0378a070a52 0x60c0d584250fb2) (w 0x243c48e829b151a 0x32c06385e711da 0x1e5c57b41dd892a 0x1cc43af85f503e6))) (q (q (w 0xfdc3368b070c52 0x2104426880d0fb2 0x1bc18b8a090716 0x32c06385e70c0e) (w 0x10f42c68495017a 0x134426a8c71021a 0x2a546ca4247892a 0x1e743fa829b88c2)) (q (w 0x3342313c80d0fb2 0x1e9a4e8c1910a52 0x20a43f388010536 0x1ed429c89d08537) (w 0x40c5d786270536 0xe2407180eb01da 0x134426a8247087a 0x1a8436286ff0e7a)))) (q (q (q (w 0x163432f831d03ba 0xfc40c78495037a 0xa6405e80cb018e 0x1af44e689d0831f) (w 0x90c33686f3111e 0xfc407580ed13ce 0x21b405e80cb018e 0x211403788951122)) (q (w 0x1bc2958a3d007a 0xf444a8845044e 0x25642958656837b 0x224443681bd13ca) (w 0x6f601e8895108a 0x128c471857d193d 0x1bc314846101d6 0xfc444684710cc6))) (q (q (w 0x77601e87e1103a 0x27844e782ab11b9 0x6ac12a825d052a 0x23b4487891d151a) (w 0x125432f85e7007a 0x15f413c89d68487 0xe2421e86291b7a 0x1bbc39e84d509a2)) (q (w 0x197c0ee84950486 0x20743f08845037a 0xa64063803d031e 0x6f62f38978831f) (w 0x776476890f140d 0x2212123cdb51125 0x8400d88610a4a 0x17041de80030dba)))))))) (q (q (q (q (q (q (q (w 0x179c51b83f905fe 0x1cf448788ed10ae 0xe5c26a87411366 0x14ac65a4003892a) (w 0x2c6441f80210537 0x1d044d9800301da 0x125442b839709aa 0xf442d8c7310be)) (q (w 0x263c1c789388007 0x125442b88630bce 0xcb21c7c90f11da 0x88c113828904fa) (w 0xe3c07689c5107e 0x1cfc39e86f911be 0x218c1cb84d50e92 0xc062849510ae))) (q (q (w 0xf442d8c7310be 0xbec16d8a648007 0x218437f852118d2 0x90c0d5857d168a) (w 0x11fc314883f063a 0x31cc42f881107e2 0xc433865f0172 0xf40c7885b0532)) (q (w 0x774350810c8487 0xb041528b42871f 0x1bdc366871f08e3 0x243c48e812b034e) (w 0x4ae03785e711da 0x1bbc238c471058d 0x2d0c4a8412b8256 0xa2413e84d1198a)))) (q (q (q (w 0x3b44e2812b025a 0xc740378a2f071e 0x215c43183f1107e 0x2ec0018867092a) (w 0x217c12187db018a 0xa6401e885b18e6 0x250c2124003831e 0x3162fc847f0ada)) (q (w 0x109a095c9770029 0x1352096c6f90d9e 0x1c243a48a7707e6 0xe5c1138a41025a) (w 0x21540c7c52b00de 0x22f2121cc731166 0x7242be8d531486 0x1bc3148461063a))) (q (q (w 0x90c42a8aa5119a 0x1fbc23f860707e2 0xa6405c883d018e 0x63c3ec42438006) (w 0x20d213ec0c70fd6 0xa26062880d031e 0x52c39b859704fa 0x9f63298c73018e)) (q (w 0x3163f288250189 0x125c03783971701 0x1fac3e987d901d6 0x25d2144c0c70512) (w 0x9f406282890b96 0x3163298c73018e 0x3c0c181871551 0xc062824284fb))))) (q (q (q (q (w 0x1a7c12340c58532 0x20745fb8831052a 0x2252121c6530bf2 0x2074446892f1482) (w 0x4bc2ad8894848f 0x30c426387490562 0x18b421e846d111e 0x132c18d8b7b0c4a)) (q (w 0x22441f88845048e 0x3ac32985f9103a 0x31c3f082430ff6 0xf400188990532) (w 0x11ec68240c5818a 0x315425d84c3025f 0x19543768bef173a 0x164a121c5f91022))) (q (q (w 0x157c3b788610a4a 0x15bc26a8d050e86 0xacc542848b0976 0x24542b68c550a7a) (w 0x21ac2fc88110c0e 0x11a40974247872e 0x90c5fb8867048e 0x4be43586531062)) (q (w 0x1d24355899f107d 0x125c075839709aa 0x217c001812f0fee 0x31401e885b18e6) (w 0x4bc4ba8866825f 0xc062881110d6 0x7745f683f48007 0x179c3de849f0776)))) (q (q (q (w 0x1a5406b412f91da 0x3492121c7bd0cd2 0x104511424782de 0xa2617f806107ee) (w 0x90c4fa83bd07f1 0x14ac01082bc8567 0xa141a989e88043 0xa244fa82b3037a)) (q (w 0x12542f388ed121e 0x841cb82510a56 0x125401e8945044e 0x1f143dc87cd072e) (w 0x1eec01e87c118e6 0x8600182990fa2 0x13dc634874b13a9 0x18a42308b45123a))) (q (q (w 0x244a0dec5e708fe 0x1844ef81b70d9e 0x4bc0d380ef05fe 0x1ef4476891d03ba) (w 0x314a077c4950bce 0x31c415482a5043e 0xb04163869909aa 0xfc07786ef0e7a)) (q (w 0x1ec406880c1050a 0x178c2948191037a 0xfc43dc831d0f8e 0x1f243db87bb0f7a) (w 0x2e463987c5092a 0x197c2c687d10532 0x8401e80030f82 0xe5c11381588043)))))) (q (q (q (q (q (w 0x3bc4ba87cc81df 0x17e43db87b902f6 0x1f143dd82bb0ca6 0xf43e0802118e6) (w 0x8ac3ce40038006 0x8f45714021844e 0x22b413186250c42 0x4be041809881df)) (q (w 0x5660c8868b1181 0x5ee3bf870f0491 0x98a0dec6db1679 0xf041f34251847e) (w 0x10d40b5428988d2 0xa66042877902c6 0x26fa15dc3c10bb1 0x17244ef42bd8afe))) (q (q (w 0xe3e55a810e863b 0x142a212c285018e 0x2954192442787c6 0xcfc2fd8bb0864b) (w 0x2f545e5857b07c6 0x2fba21acc2b0aa6 0x1bc6354469894e 0x64c17385048947)) (q (w 0x2ac06f41938a52 0x14e60c88424898f 0x156e52389c10375 0xcba2b6ca130561) (w 0x322a2bfc3910716 0x135a2cbc4d10722 0xb12229c39108a6 0x18b615486278432)))) (q (q (q (w 0x922116c22d03a5 0xb3c1fa46558172 0xb9c44242cf859a 0x18c65c465780ce) (w 0x1a6661a83e68cc7 0x15d631882010ae9 0x1c3e296852f19ad 0x322c26a831707ed)) (q (w 0x28a433b431788a6 0xd441a6850a88a7 0xf045554351875e 0x1d2e07c82628e6f) (w 0x23423bcc3bd16c5 0x126050809d0092 0x1f4e4e28aeb0ced 0x25b23a5c1ad0e95))) (q (q (w 0x34241234831831e 0xec1418cc0907b 0x6ec4c482c7054a 0x18b43678191058a) (w 0x17d45a3403b8df2 0x8dc34048ad8d5e 0x1a0610f8b43198a 0x1be4487862d1159)) (q (w 0x1d2439e82df05fa 0x14a426a89b51372 0x13fc44242df892a 0x2a843908397044e) (w 0x274c0e144ff8ede 0x1c043b58989063e 0x19aa456c3970d8e 0x2376142866b8efe))))) (q (q (q (q (w 0x1c8437b88ff0e89 0x23fe11386a70d52 0x244e29282e3170d 0xd3c271842f0905) (w 0x24760508149027e 0x1c3e45f83970e1d 0x22fa497c28716d5 0x194c32c88c3141a)) (q (w 0x2e3249cc5330a5a 0x103c0058011002a 0x105c1f48c05096e 0x224447287d5077e) (w 0x1f5605c80cf018e 0xbcc23588eb16c9 0x105c1f583e9180a 0x31c44887e9077e))) (q (q (w 0x3fc3e4870b019e 0x1f22475c0b901ee 0x227c43188eb0faa 0x24e42f547d5918e) (w 0x2c4405488be91d7 0x1724341493989f2 0x64429482e315da 0x250c49c88b49287)) (q (w 0x105c20c88911156 0x14c442687c911d6 0x106460348eb918e 0x1f5447588629273) (w 0x5438547d5913e 0x102a475c0110016 0x218a4a2c3bf082a 0x106461249518aca)))) (q (q (q (w 0x2ab24bcc89f12b3 0x296c43149898af6 0x13ae275843d131f 0x13b40ba8d650f51) (w 0x13ae2758665117e 0x1fa427583770a35 0xaac4c7843d08b2 0x174c07180fd1006)) (q (w 0x251420584111122 0x25e44618419060a 0x13ae44f87d50f92 0xbbc179846316c9) (w 0x30345d6870b17c6 0x20bc1df89ab128a 0x299442647a98832 0x218a4a2c9b305c6))) (q (q (w 0x25143c34979850e 0x177417d897915e2 0xaac5b549459186 0x14cc296897992f2) (w 0x3f4401898f9186 0x177420c89450822 0x3fc5cb49459186 0x271663f882f0e16)) (q (w 0x33c12481890a1d 0xa1c3c6868710c6 0x23ac17888630aca 0x3f449b8c330ba6) (w 0x22d44e2898f1006 0x1ea444885dd128a 0x14cc296841918fe 0x227c3ea87c91186))))))) (w 0x13ae44f895909d6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2072663),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(16,9664602161),(18,7674638256168252850309),(28,12101532530699875311623),(29,1072094461327090256055504338985),(30,16979255381),(31,572010483016966175),(35,84929621543246900267909127),(36,7674638258918038577292),(39,113260906021007),(41,972895731106242695),(52,2287612460463764455441),(53,4169432573504190054417),(64,47525377332660032134062992879830302726),(68,15302172813),(70,13356032097),(74,1153038616421261446),(83,102762974726246477106176019),(84,8449117745845933121556),(86,194065480187912),(90,117661972979867),(98,139094059819033),(119,77380587498733946981810326),(120,25994340227052891329839108),(131,17114636463),(137,3910993494594822594566),(138,140752522477655),(139,262463237744553761983627837444),(143,6420241645857810899091),(145,999901932284960910),(149,75566055071188231870718099),(150,130870057134768111030018056),(151,62870046294216368882516103),(152,117108659953811),(166,137454121820307),(167,119302783664152),(168,4685981958660562739248),(172,7221300425027028199148617258672169),(174,4612208498113080041532),(187,15089819494550180372486),(188,1139543212245549244),(189,567642167764628043597491691458048284762148),(190,1153054011731607661),(191,972894631594852373),(199,34155733464305881229500437),(201,13134604253569889935365),(204,10773348923201055662084),(205,10773348927599370608644),(207,11544076420),(208,15302230181),(209,1144052860663316666),(210,15302172804),(212,161631296610310),(215,544750442628953971534915158044),(216,13356032126),(218,14906410433264648798261),(222,33854018603818425759678508),(223,544759510679549850211432243333),(224,4169401061502011777044),(225,13577312605488242499632),(227,38085074311363110877102110),(230,981897982156251301),(232,49872027198066108823404552),(233,102266259734690),(235,1441321209106374676),(236,14020966716627279904813),(238,1022576859976990930252071092228),(240,129757741858993),(243,176478126571600),(248,8744747577974843482260),(252,38387674840762030773149716),(260,15369380015),(262,113260906135695),(266,8781442908838572581009),(269,1153061707239284943),(272,119688268305299409180672066),(273,14906410433264648798268),(276,1080943078694789144),(278,8892168410377017901201),(285,19949416080169151068422148),(289,25388475337673277540712452),(290,77380587539282836839481501),(291,626464157218677831915835392145),(292,1387141674136010772),(296,104464745939091),(303,2810153),(304,1139531116677685405),(309,138551150084251),(313,124258908332187),(314,175925887311889),(318,1753251),(324,1139531116745236676),(330,1139514621251829917),(331,279805884528780543951089467400),(332,345764107516461582118808967110381446242440),(333,12101573063096387575833),(334,16912982172),(335,2576168112700828905866535981408297),(337,1783483730783207455),(339,314471832295522556093642702868),(342,311995045965313444840839938078),(344,140200551743650),(345,465525885967543575225663612805292474023940),(346,75566202618122521378521275),(349,1126024166355148978),(350,1148557009375445199),(353,238048428654640),(356,80273342496835),(359,1540295950055694403),(360,13134550210372281212969),(361,887298196832829572),(362,896305396087570564),(363,950348591616016516),(364,124804368744580),(367,1416257951995223378942289717712379372384886792),(372,1878069770868924493),(373,15385471813333629181972),(378,116561924366468),(379,125358017388676),(380,125358554259588),(385,1468220762757849094),(390,562996686222671901),(394,1139529467276009619),(395,65803926046316848081207774373524717577),(396,8117540287062857785477),(397,9445881522745175720093),(398,12618144956902162350131),(400,7748752081750438591184983821000783),(402,3837283093786361249800),(404,2576128492271862548880960422141996),(406,1000293939306801620494588444716),(407,15053020595190753755202),(409,923326993851793540),(411,932334193106534532),(413,12987079847173117673559),(414,986377388634980484),(415,1031444175731146949),(424,8855468603955100655822),(425,29058629680),(434,61147003104702867452716371966354128924),(437,1860056472676393039),(440,126941269766614630185615374),(444,1720444884026613847),(455,2213847999418284015624),(458,1585329197751640141),(462,117661570228358),(463,2271892347914856037619194541916176),(485,981902380739747986),(489,1531274456545656852),(492,35062427851552446051024916),(493,66498779238544706425299091),(507,1540282755446259734),(510,3468379737509561810964),(530,238710573406298120),(531,8707894651365222981845),(534,1144052860663341242),(538,9445872508951535984737),(539,32039670540121858879045636),(545,8449626720235536687237),(547,35062058741003644666282003),(553,1002816059063739968965534875654),(558,2150173130585465956269840052797468),(559,11363649242107861958661),(560,9445872508950931628189),(562,11363577188362718978073),(564,9445881521099398455515),(568,14906410433264178659369),(570,1139518465381269556),(584,1585320401255964703),(593,1261055727171264537),(610,1139532216055480360),(611,85772041625732),(627,123709890953425),(629,123709957169238),(631,77380661308244735986753693),(633,77380661308242536426627217),(638,4686035998007800537158),(639,128452537766644901264826376),(651,175930249445405),(666,1013429226996031622),(667,15384967400829514850329),(668,3726481016211514793992),(669,1144046262788145326),(673,14020088513050473570349),(678,13429734148748914294828),(679,1531292599561445461),(680,107599010140684363212816420),(685,10921553434718440333348),(690,1711436586065690677),(691,1135039063399366828),(692,1711436585126035509),(693,1135039063399170220),(694,77380661380312225092722850),(698,7748786679091591310113872567451711),(699,311994441502511731064739053612),(703,15053020599039849799746),(704,14020088513050473963612),(707,1477242804748230673),(709,1144046262788087982),(715,980554900497293908461134422082),(725,66499000599473590939918484),(731,139104396026076),(732,1720444884026638398),(735,4612068857384486019092),(741,16174571646),(761,14020088509751603200059),(763,1026938368556441637),(768,1148555905367113890),(770,13134536697924198768681),(780,1031448573777313925),(781,10920981453922841731110),(783,32039855025580842439712786),(787,175926021578793),(788,77380587593326032367927453),(790,175930383654953),(795,572017632124321840),(796,1950105370647273477),(797,37783433354946641343717405),(799,6247244631740855176926266120110086),(807,140203907621023),(808,1720444885033213983),(810,1387190602873348132),(811,99136086640990143778201605),(817,123615875086324775648419849),(820,1751936540138848260),(821,31435797858561011438977065),(822,1769950938648330244),(823,1139534965237235890),(824,563017029335293981),(825,309519165997544756919495245870),(826,4612194980714644938793),(827,1823994134176776196),(828,176473294159880),(829,1842008532686258180),(830,8389107736),(831,15973531839),(832,8194407951708013086677504377561124),(833,257522057164249056065618214932),(834,3394583752915957235732),(835,3547445),(836,270242368672964628),(837,107598678076773038303895588),(838,3318031),(839,1751958533056086060),(840,1769972931565568044),(841,14352044320389790793794),(843,3252501),(844,8449599696438547742852),(845,3318037),(846,11843025890646184722440),(847,140204712763580),(850,309521886338974361763887595540),(852,3514649),(853,3547417),(854,32039855025575894637199399),(855,945824577910340334819348168748),(856,4612194980717128286268),(857,3383583),(858,3547423),(860,3252517),(863,3252519),(865,3350823),(868,17181712599),(869,4169180355983011160084),(871,3547433),(872,14499618272979467206722),(873,20605326109423714648438051064443846684),(874,187468410421256),(875,14942340130748496445506),(876,3579060201952221798408),(877,1842030525603495980),(878,115460864954007075964067934),(880,68009604521225754697244822),(881,28186214448),(884,7748752016770491319466175593431084),(885,3910993503941611020297),(886,140204713058494),(892,3547457),(893,126034501659974902867107860),(897,3023177),(898,1337626268631859208),(899,562997787881807901),(901,80273342496875),(902,80273342496808),(903,1657456611449176161),(904,1026900988382969956),(905,954843394345042004),(906,1134987379439861884),(907,1143994578694602878),(908,1080944183911415920),(909,66498779238544706290983045),(911,10920940892388331929625),(912,3481897),(914,3481957),(916,9445881521098324426911),(918,3449175),(919,1477290092405784584),(920,3514711),(921,1153060608063275196),(922,11363757363134139375652),(923,9408830389920711565469),(924,963850593599782998),(925,80273342496792),(930,10920981424784978264089),(931,1008886589873487968),(933,104465551319175),(934,2576175540341064627155385100779568),(935,3449189),(936,8117504253864033755205),(944,1008926177124515936),(945,80273342496820),(951,3481969),(952,75564874335441879278280861),(955,17114833112),(956,12618104422856248205331),(957,2535603289261842429467074712936489),(958,107598382910851808959569961),(959,126034354072493372836585513),(961,8818052631172173496368),(962,138548934582325),(967,1531279404348096532),(968,419247152002633912475140212974032112369668),(977,15369552038),(986,180326685499433),(991,562996686222655517),(997,119860593524760),(1001,122414069709916001290829830),(1002,8456593494),(1003,9335083949870743650436),(1006,235860210229340),(1007,11843278096073809510436),(1016,118761685950599),(1017,711649014467035166),(1020,4612235513113774637133),(1029,8301958157414907936913),(1031,21103705450969055714068750770836267029),(1033,1657393389933207569),(1034,14020097521898996146236),(1035,28454666288),(1036,860289795288826018),(1037,9408974517204422500559),(1039,15384967400829514850324),(1040,97868280225942),(1041,12101519022650443505689),(1043,15385147558010427047996),(1045,126034501659974905484714052),(1046,2150158270771006118241827769647145),(1048,34155733464315227883773977),(1049,940942028867007175288410374204),(1051,5111763974927156791759565879345288),(1053,563013732679778349),(1054,626470505776331263500281348241),(1057,3969690553638714945877731433676775144420655140),(1063,1139548710608666786),(1068,983027758704023976657954193412),(1074,436900847075950640),(1079,10470006845),(1081,9445872506201682968733),(1083,972895731105456151),(1085,126035128867289459990429732),(1086,153933305774097),(1088,12544240884268098887705),(1090,12101573076292473487368),(1092,35062427820024499074736153),(1097,981901280825409620),(1104,981902380337037398),(1110,69124439885191935344998891139249864745),(1115,309521886338974384306493497426),(1120,11363649245956354228265),(1122,11843278092225183096840),(1124,1144034165945630846),(1128,11074084998),(1129,2892057),(1130,3579091739243838603272),(1131,14093884498194169839678),(1132,12618104422856248696854),(1133,940937193163764747767149928516),(1134,31435797858557162812678173),(1135,3416421),(1136,9663881225),(1137,3468379737509561810952),(1138,122060220833942),(1139,12618009843414641926169),(1140,549697367230418014353709252753),(1142,3383639),(1143,2810185),(1144,3416445),(1145,209464549187676),(1146,309521886338974382107604516944),(1147,37783433390988083753369692),(1148,37783433354950489835978772),(1149,10920927384338228887560),(1150,15973376166),(1151,10367871892629395677209),(1152,544759509646406076895413289100),(1153,67103463518288104782012566),(1154,257522055503875433702671679496),(1155,1013432525395492894),(1156,4169419053360532889620),(1157,4549872033103966266778950729452905511210565698),(1158,12544308438262644121620),(1159,3383679),(1160,2576175539736601708340870654853168),(1161,15385147569556373119061),(1162,1062970466795225140),(1163,1139532216055480348),(1164,3121473),(1165,277332120402534598015944507438),(1166,343040685466027991641699281211697637982344),(1167,1000345016164209719624771862536),(1168,38387896309803697107091548),(1169,4685968444013859700798),(1170,3449141),(1171,3416405),(1172,17114636495),(1173,3514721),(1174,77379554490089513994674333),(1175,4612235521360849780789),(1176,11843332145867213127716),(1177,137454323122354),(1178,3449173),(1179,1013428127752511638),(1180,17114603735),(1181,3394583752915957219336),(1182,2892085),(1183,9445872513899338244253),(1184,3137857),(1185,3726683702385613021204),(1187,153935117754388),(1188,262470492037476332793191841836),(1189,38387896309791051716223001),(1190,102767106905006482641027092),(1191,8302007728900404797638),(1192,1711436586065690731),(1193,3416373),(1194,10367592619970448998420),(1195,1535760461839237140),(1196,16980386007),(1197,15089945617330315075628),(1198,37783433390982036238073916),(1199,572025877991653407),(1200,14093884498193632993367),(1201,3514709),(1202,25692699239112873404039188),(1203,1030001779834429645858621652999),(1204,6003850754157854623380473691291652),(1205,9335052421375286984858),(1206,4169401048307872243732),(1207,12544308434413078077460),(1208,1819512527466643500),(1209,118761685827731),(1210,140204713058466),(1211,9224371956933029240979),(1212,38388007008285837147070495),(1213,3121461),(1214,314474553190377023139033096212),(1215,62870636653085369849487502),(1216,3579051193653321211912),(1217,37783433305389451108974621),(1218,4169419057209629024276),(1219,14020088509750529458227),(1220,132506520772806),(1221,972894631594852445),(1222,116562259910788),(1224,4686036008453496356924),(1225,15839568061),(1226,10957888430329154650148),(1227,287234733948715503539032981512),(1228,2629929),(1229,15973785775),(1230,5152286701149998147341654684778638),(1231,153934379556886),(1232,175929444237353),(1233,1017933926403367090),(1234,11363716812595618291732),(1235,137454121795751),(1236,3137879),(1237,1013431976379195542),(1238,945889561510107924163786850335),(1239,2924841),(1240,175930383663135),(1241,3449161),(1242,3837359668177857445896),(1243,4169432588352093732872),(1244,3837359668177857462280),(1245,15976758422209103831069),(1246,7859020122464376094772),(1247,140204713033950),(1248,9664012297),(1249,3837359667078345818120),(1251,154487894016080),(1252,9298240002969432588484),(1253,4612100396326377136148),(1254,3449129),(1260,15385147574505182036028),(1261,13023964333070359429180),(1262,76171182104325592368906373),(1263,12618144956902162448454),(1265,11363649242107862130708),(1268,1069618581506773910340428619824),(1269,106397278614312723568787504),(1270,4612235521360111583261),(1271,38387896309796550080167998),(1272,4686022498754461564959),(1273,107598678076773038304157764),(1274,1106912743459423043588),(1275,137454121795771),(1276,35666890770370808653692998),(1277,4685909894469455069254),(1278,1017933926738911410),(1279,1585335794821480533),(1280,15168225391),(1281,14020097521899197399100),(1282,3657466509564609364549745593785629328673931268),(1285,193521630584924),(1286,4612235519711582265385),(1287,9445818464105330745517),(1288,4169419053360532922388),(1289,1153054011731607725),(1290,3837193009700259790856),(1291,17181630677),(1292,77380550699847784177729740),(1293,11843372712352948256828),(1294,563017030878797872),(1295,1531279404817883218),(1296,10920981455571303841800),(1297,4169401048307872350216),(1298,15167725703),(1299,1153061708313157822),(1300,1261037034399662085),(1301,4169401061503958065160),(1302,14020088513050675388461),(1303,15301681204),(1304,1261055727171215367),(1305,12101532540045590077457),(1306,51682885181447),(1307,3579091736498750930966),(1308,72541378852461533119168537),(1309,3514697),(1311,85767611424789),(1314,549697972062271710891632468118),(1315,131951059410985),(1316,210560637960240),(1317,1787965337157812228),(1318,12101573074642400837702),(1319,10921224649951651635236),(1321,76472122102460217629556876),(1323,32039855016569794759639046),(1325,563000536660877337),(1326,123314603042287727034376258),(1327,75868175800576053846638739),(1328,153934379556884),(1329,14130737436900431904790),(1330,12101519014403300991001),(1331,125350030385204),(1332,228701170245652),(1334,8449599696438547423365),(1336,163279154626568),(1338,12101573072442370629640),(1339,12101573072442370629657),(1340,1130522268155822230),(1341,4686035992509906411542),(1344,563003285439946777),(1345,563000536660770841),(1346,1153061709319880894),(1347,1783483730447679532),(1349,131953275027621),(1351,131956697014313),(1352,131951059673112),(1353,14610298737421724516418),(1354,9445872508950126370961),(1355,68010120971497080356036754),(1356,3023201),(1357,34156139369260889183748144),(1358,4169401060404446437384),(1360,3481929),(1361,1139536614974136484),(1362,141295700902000),(1363,228704928907344),(1365,9408830389920510238877),(1366,15973785798),(1367,42207857236267515614818081374884470920),(1368,1135032458745126981),(1371,169876224376840),(1372,7932901679850289528979),(1373,28186230832),(1374,841868446055898499884641828884),(1376,102762974748764479068676164),(1377,1585336894333083733),(1378,1261054626988498963),(1380,15975263202941212065817),(1381,12618144956902162473030),(1382,314471832406347153318309511188),(1385,1153060606586691772),(1386,131957435801765),(1387,3449113),(1388,176473294143496),(1391,153941627314198),(1392,12581134360319749333017),(1394,12544781329417523314708),(1395,119996218156275477900419097),(1398,257522057164172478927826354196),(1399,1585335794821406800),(1400,1711506404651393084),(1401,1711436585662906427),(1402,14093884496544902029359),(1404,881448370804924729784841445381),(1406,1153061709118423199),(1408,1261054627659587589),(1409,35666780058377316552851476),(1410,107598678058756989990314020),(1413,881519697723429898089327763533),(1414,21476384830),(1416,17114734818),(1417,115465402853049208513765455),(1418,175930384293947),(1419,12101532540046328512520),(1420,207993875794555024665588318212),(1421,108312969494662),(1422,175930249535519),(1423,31433842382078812268691473),(1424,10920940888539839766533),(1425,1026940575633997924),(1426,63145712906401119509957550318031568940),(1427,89464348029139843910148101),(1428,31433842382078812268691464),(1429,140203907399846),(1430,968378385436033183),(1432,175925082054687),(1433,1720444884563640379),(1435,72845418376549429549342860),(1436,1085485721589112977),(1437,2271899778577775274351287710793772),(1440,3579091739243838619656),(1441,1819512527466668073),(1442,16175087791),(1443,519972560421519405021911862392804667146284),(1445,279256163923705876),(1446,3837283092686849622024),(1447,12101532542244747280389),(1449,8412688192243149996164),(1451,139104395911381),(1453,279245718563225617),(1455,38388006981253793082736700),(1456,38388006981253792948256799),(1458,1026940575633998021),(1459,68916815471344631917691028),(1460,140203907596385),(1461,4612235521360849780796),(1462,122408425186410819356295234),(1463,119688342092277903713206338),(1464,163281637965872),(1465,132505581248678),(1466,8153929308272551559176),(1467,120960709206164),(1468,207994783005536658841307095046),(1469,140204713017532),(1470,140204712902846),(1471,1585335794821480477),(1472,3579091732646768853000),(1473,3579091732646768836616),(1474,972895731106103431),(1476,1080983771162443888),(1477,25568968752),(1481,14056991008397483425854),(1483,8191327264454925795460),(1484,14093884498194169970782),(1487,572017632124207135),(1488,1144052859925168344),(1489,17114734808),(1490,1144046262788169902),(1491,1477290084553752584),(1492,130857051938942),(1493,17114710242),(1494,4564077015301645584507787325751447),(1498,940942028867029693286547226677),(1499,35666890770370808653692950),(1500,14130777986341454708796),(1501,34156213156237184021954608),(1503,990912328840544404),(1505,15973761121),(1506,15167512673),(1508,15839568036),(1509,15839568068),(1510,15368822853),(1511,14093884498192559169598),(1512,972895731307823239),(1513,15369552007),(1514,15973785697),(1516,14093884491595489370191),(1517,465525886210949823445525536671426419040260),(1518,8191322758106854899809),(1519,1531279404817883156),(1520,563012082606710825),(1521,990910679573217413),(1522,10330568523584068886553),(1523,12544222866020157857817),(1528,1387155418031472669),(1529,125909249589380),(1530,1144031963700273247),(1532,1153061709118423247),(1533,9482775003198496850098),(1534,972895731106570390),(1535,77380144799411770892746909),(1536,2474746160557239841457292339200020),(1537,1139528917520195732),(1538,972894631594926228),(1539,17114603736),(1540,16175079640),(1541,999917878962176135),(1542,122060220833927),(1543,16175079639),(1544,1067479019526856836),(1546,986407079945396372),(1547,9335178518314481852525),(1549,990910679572709523),(1550,15369535652),(1551,15385107008019447037972),(1552,68010268680583500598075549),(1553,1657386792662138897),(1554,16980386008),(1555,13577312605488242360361),(1556,14020088513050675216429),(1557,16980517080),(1559,129757741613093),(1560,1585320401323089951),(1561,999919528296767638),(1562,125908242956420),(1563,9335065929974743187652),(1564,9371954918370355814558),(1565,1139532215585316888),(1568,1351821),(1569,175930249560117),(1570,2576128491667288936085707345477676),(1571,1144046262788145329),(1572,209461126332464),(1573,17181712597),(1574,4686036004055785652309),(1575,129757741858988),(1577,2150175605558518084890695901233196),(1578,77380587633858430155210914),(1580,1013429776952729733),(1582,1765472634030112814),(1583,4612235521360111845405),(1585,107598678058756990325923876),(1586,1261030437329993745),(1587,139104396026020),(1588,1022438075987951764),(1589,1261055726500126728),(1590,122406949266701350246432772),(1591,1139548159779242141),(1592,193520556818509),(1593,16980386005),(1594,139104396026068),(1595,3579091732647842619412),(1596,175930383761439),(1597,119311306506264),(1599,122060287959187),(1601,7822122094977765023765),(1602,419247151880939454853230208444748456411142),(1603,940927526516508338545509236756),(1605,119687567288493311217205314),(1606,1648379043718479921),(1608,15385039467769401614361),(1609,14093884498192760496190),(1611,89464348029142593159110664),(1612,10330559516384411435016),(1617,116561924366485),(1618,2535563670948496279326199804018734),(1620,1153061709118447775),(1621,10920940892388331913241),(1624,10920940921525658525704),(1625,12987985065750416695304),(1626,12101532530699741241369),(1627,1010265462141191375150966882370),(1628,15089828501747556081668),(1629,14020088509751603191861),(1630,14647106646730057334788),(1631,1585320400853270605),(1633,12101532534548031938567),(1634,1819524075560099884),(1635,193528878342224),(1636,10330568516986596392967),(1637,1148557008301703358),(1638,945889557857643590370040889423),(1639,14020088513050675290157),(1640,89471357805394803795492870),(1641,6937316980619277223369842771656711),(1642,161631229501446),(1644,56831393532352484726109964395704664084),(1646,465525886210949823445525554685822177042436),(1647,1387164214124453908),(1649,3910970977696532979718),(1650,15168225415),(1651,10920940892388331790341),(1652,15237542093418975084594),(1654,1387137825308483604),(1655,123315119627687931564097602),(1657,59847953106111429574983815),(1658,7464659628803211030386869069488136),(1659,140203907653830),(1666,119860593524788),(1667,13577312604388730732585),(1669,1135026966690889852),(1670,119860593524776),(1671,86867123093525),(1673,11363748355934951743524),(1674,1819512527668027438),(1675,123151745458197),(1676,940927521757207821935511511076),(1677,131948912222229),(1678,10469679125),(1679,125351037149205),(1681,1261055726500126740),(1684,105014904504479),(1692,680125466342883380),(1694,1008893737839919200),(1695,15089819494548301324294),(1696,115457101795695841719599151),(1699,115464222261428491102158895),(1700,111225861386506744799559727),(1701,12101532537847171039300),(1702,4686035992509906411545),(1707,17114611887),(1708,2150175607069896720337864199553028),(1709,3023169),(1711,37782510914158511343714324),(1712,1013431426018943123),(1713,1950106469487812616),(1715,118755712434228),(1716,76171182104325592301797508),(1718,15368511527),(1722,13577375657532561621039),(1723,1261055726097432583),(1725,2150158273491163044391430960373764),(1728,1134994527406293116),(1730,2535563671855448907461402672087084),(1731,15238041999026135244887),(1732,8892344070006422151300),(1733,262463237929012188374643032068),(1734,508939744919584785),(1736,1135030815652036732),(1738,8892105353934249648278),(1740,9445746396615621009568),(1743,6003873049170144345216839091027974),(1745,129757741818061),(1747,12684927108),(1748,1153054009718333616),(1751,1873550777609060432),(1755,1085498916467212414),(1761,9445818463007228575952),(1764,8892348576904248279137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1465720 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25e23d4c2ab125d 0x14b450b88910bba 0x23ae61288c30a66 0xaac31b82271099) (w 0x23ac2978665117e 0x122c25788030832 0x13ae44f87d509d6 0x122c5f1843d1681)) (q (w 0x103c205870b01c6 0xefc20b897317a2 0x16dc21e83d291d7 0x1a8c45f830f124e) (w 0x43c0e08b831186 0x22d4037852d189a 0x218c42680cf1286 0x2b942db492f8a62))) (q (q (w 0x230c35188bf124e 0xecc540810f11fe 0x200c07e84130bae 0x22d4497848b093a) (w 0x22442f280cf1286 0x14c4426806f11d6 0x10f42db492f90c6 0x14b462684d11186)) (q (w 0x11342db88c2928b 0x104c1d983d5087a 0x122c24e880301fa 0x1d2453b88bf128a) (w 0x1a9c35589271542 0x250c45a810f0d46 0x23ac44885e5019e 0x14c4497884d00de)))) (q (q (q (w 0x26941ea48eb90c6 0x254c493843d04f2 0x22d435185b702f2 0x21340378943021e) (w 0x224406785e50a62 0x25b4426417990c6 0x2a044618179117e 0x3f44728891019e)) (q (w 0x218c245849d1006 0x28ac45f453185f6 0x200e42685b700de 0x224421ac65f0869) (w 0x43c53b80cf117e 0x1d243a086ab1366 0x200c037843d09a2 0x200e17d8863109a))) (q (q (w 0xf9c06d830b05a5 0xefc20b8b7717c6 0x115421e88910fd2 0x177c3f4c8f7189a) (w 0x20bc29688031186 0x1fa2401c8630a66 0x1fa6299882f0a5a 0x1c3a0bccb5702f1)) (q (w 0xe5c29284d51532 0x1fa44618179117e 0x14c440188b50bc6 0x13ac45588eb10c6) (w 0x5e644f87d50f92 0x13ae45886651195 0x15320e1c52b0385 0x115435843498692))))) (q (q (q (q (w 0x14fc29385948a63 0x9344bd86128e1f 0xa442ef80d308b2 0x258c3988cd888b3) (w 0x149c28346138d52 0x1cc66ad85988a0f 0x17623eac25d0a39 0x21723f4c185030e)) (q (w 0x6ea401c85b007a 0x64403788fb03ea 0x14340f58c4e83eb 0x18442d98614913f) (w 0x43c00e83d28c23 0x249c3a486ab019a 0x11ac39b401d8e7e 0x3fc07b82d28c2b))) (q (q (w 0x43400d81088e6f 0x87c1458a148037 0xa2c13f8c4491d7 0x7645798a8691ef) (w 0x25162568cca925f 0xcfc4bcc46f07cd 0x26962eb8c04931f 0x23c44138af31949)) (q (w 0xb5c20549c58bba 0xa1401f49cf85aa 0x274e143803e93a3 0x8940368b710375) (w 0x275e5f0889493ab 0x2c444eb49e18af2 0x278432549d78b9a 0xc44b865b13ae)))) (q (q (q (w 0xeb411785ac93af 0x275444a87a10af2 0xa84158828717c2 0x644294865b103a) (w 0x216c001889713ae 0x216a4eac88f108a 0x225442289d797c2 0x4543298659112e)) (q (w 0xea08ac88f13aa 0x1abc36b87990d02 0x275c47582df0716 0x21b403785290322) (w 0x11043fc85e71122 0x17bc2f1828712ba 0xc44b87c1092a 0x223c44c884510b6))) (q (q (w 0x14e442d403b822a 0x2e6216fc7c100de 0x13c42b786818916 0x9d43d083ad0b4e) (w 0x14f421e87fb02e2 0x1bd40ac8a030ca2 0x254c46f88f1121e 0x179c36386c50e42)) (q (w 0x2f8444a82870bc6 0x1a1c3a781589123 0x14f42b2878d0f0e 0x8943d083ad0b5e) (w 0x178c44881bb042e 0x225414385ef0322 0x2f8444a866517c2 0x1f8442d8003112e)))))) (q (q (q (q (q (w 0x1bc08a889905be 0x14a401d888d0f82 0x233a01dc845111e 0x17143c7411596d2) (w 0x61c28f41599286 0x12dc68242df8306 0xd1c6a54891897a 0x27560308436868f)) (q (w 0x9f24ebc04501e1 0x60c28e49e187e2 0x10043f449e5830e 0xb7c2c585f90eee) (w 0x16344f0873913ca 0x73c00780090026 0x1be462188108803 0x1ce620088390e92))) (q (q (w 0x285c1df8bfb0b15 0x1c4c4f2827d05be 0x20e439c8a0b089a 0x614009858d0802) (w 0x73c0c3800f0012 0x2f0c5fd8a168803 0x162c1df8187030a 0x73c0c38bc305be)) (q (w 0x65408942df8b1a 0x1b2c5948711008a 0x89c29580a912da 0x1c343f980cf00de) (w 0x4c13180fd0ec6 0x60c0078009030a 0x207415087b7105e 0x2613e840105be)))) (q (q (q (w 0xe5c22689131b5d 0x4e0678158801f 0x2a616e854511b5 0x254c46f868b08bd) (w 0x2ca2089c1970bc6 0x301c2c54185844e 0xb7e3d1851d032f 0x163428e81970a3d)) (q (w 0x10640e781870306 0x2613e8009104a 0xe720c1c22b058d 0x3f447441879b32) (w 0x73e20c840a832f 0x2416b82d5095a 0x10063298a168457 0x117e16282270e19))) (q (q (w 0x122c6ab8c5516f9 0xe5c50584d5087a 0xcdc115876105b2 0x17e4004833d0666) (w 0x117c37b892b0ca6 0x1a2e4e48b2288bf 0x105c39d8a810e25 0x2d2c0bf87128e73)) (q (w 0x38c268873b089a 0x1ce4205840f0916 0xa1c16086f71256 0xb5c16a82d30ec6) (w 0x117c38a822b0ec2 0x24199833d066e 0x15a429f819882ff 0x1a1c478801b0496))))) (q (q (q (q (w 0x1cfc2e186b90d56 0x257415182270e92 0x177c41d886509a2 0xb4c385898b050e) (w 0x2a04389800905ae 0x130407187f30e76 0xb54205840f0916 0xcdc115876105ae)) (q (w 0x5fc004833d0666 0x8ac3b087390ec6 0x2419e8333066e 0x95c2ec401b8ec6) (w 0x17e400482d705b2 0x1c3200dc01b0e2a 0x1c4c1cb80cf18ee 0x104c207848b082e))) (q (q (w 0x1d8416b82d50036 0xcf419983370456 0x6e39d87630012 0x1cf44878bc50b71) (w 0xb6424e839709aa 0x6c38b87f30556 0x89c500863682ff 0x1c3400482d505b2)) (q (w 0x5fc3b081cf0916 0xb5419e87f30556 0x2416b8333066e 0x275a00dc01b0e2e) (w 0x29dc38f810d017e 0x2c0403781c10a56 0x1b3c4d9870d044e 0x13543a487410d56)))) (q (q (q (w 0x105c3b08713072e 0x104c20789370916 0xb2400d814b01fa 0xccc19b82d5067a) (w 0x6e1f8800905ae 0x1f2a054c4570151 0xcf419b83330036 0x33433b401b8012)) (q (w 0x83c29d414b817e 0xfaa0bfc51f0a36 0x16340bf4199882e 0x2419b82d505b2) (w 0x8ae0378c98841f 0xb4c16c858d1391 0xb2623983e68583 0x150c14781951a25))) (q (q (w 0x177445b445f8bc6 0x1c545f0870c8a87 0xcdc00d88a1007a 0x1ae6004833d0666) (w 0x6c450803d0581 0x2419e8333066e 0xb0435c87108583 0x19d434542c18ec6)) (q (w 0x30dc00b87150522 0xb642c6841b0592 0xccc19b82d705a6 0x1c4c3b18009067a) (w 0x367a00bc70d0582 0x1a8c363806f1992 0x1c2c05c86fb0e76 0xcdc00d88a10a56))))))) (q (q (q (q (q (q (w 0x644004833d0666 0x164a35cc70d0ec6 0x1dac67a8a750aee 0x21ec03786c70e02) (w 0x1ae41f6843d0e76 0x1c2c33a828f0502 0xb0438982d705a6 0xe5c00d88a10a56)) (q (w 0xccc19b80170ec2 0x83c3158009067a 0x14fc38687630322 0xb642c686070d16) (w 0xcf419b833305a6 0xc38a40178012 0xcdc00d88a1002e 0x5e004833d0666))) (q (q (w 0x43a107c4a51815 0xaea140c10d16f2 0x33540cd428f8bfe 0x19a433b86b70d82) (w 0x434020801f01ce 0x1bc38f81bb021e 0x183215dc2270a56 0xa4e36d86730526)) (q (w 0x254c5f880d312dd 0x2f433642c1924e 0xcde32d84ee85af 0xcf637888f10c21) (w 0xa3430889191341 0x23c44c388c089df 0x23c468c457792a6 0x644223459392a6)))) (q (q (q (w 0x29c40dd4611817a 0x124c17e88e28cd3 0x1a2e22884d68cdb 0x262235bc06f1701) (w 0x1bd44d046b9860a 0x14ac14381bb0e42 0x198446688cf044e 0x624625806f0cca)) (q (w 0x2322360c7d110aa 0x11f420788e506f6 0x4343f780e308d6 0x1bc35183bf084a) (w 0x177c14385928e17 0x10943f7847f119e 0x10f40c4870b0e27 0x1c2e3e8885500de))) (q (q (w 0x624389c43d0e25 0x1ce63e8885500de 0x3b4525859709ad 0x43c0868a29017a) (w 0x229c39c86a30e7e 0x10f444388c70e16 0x22cc3e8885500de 0x2e40c245978d82)) (q (w 0x63c0c2470b96ee 0x14ac03781890e73 0x1f4442a86c11166 0x1fa438588a68fd3) (w 0x21540c4806f0a56 0xc62385c5970fa2 0x69c34e4319806a 0x1ebc1318275044a))))) (q (q (q (q (w 0x49c0b7815702aa 0xa1c3f781470292 0xf0c1e083e1084a 0x5563e888550bae) (w 0x2e40abc287071d 0x233c34c815507d2 0x1bc38588cd0b6e 0x67c0e581e903d6)) (q (w 0x6242cb8319034a 0x2f2a0aac7d110aa 0xf860cf831983da 0x165e01883e5034a) (w 0x202436c82fb17a5 0x36dc090811d0e2e 0x181c3338bc30243 0x1a663e8806f1166))) (q (q (w 0x1a64552852b0e71 0x1bc21287ef1166 0x48446646998fa2 0x233c5e18157031e) (w 0xbb40a3869910e6 0x7ac18c83e30a12 0x22cc0cf81ed03d2 0x165c20b88a70d82)) (q (w 0x1bc0c484250fde 0x9d2090c8550fa2 0x15546e441eb918a 0xfb463483c10a16) (w 0x20dc404431985e6 0x9d463587af0a13 0x11f437886a30016 0x233418c871308d6)))) (q (q (q (w 0x181c0ab8287031e 0x1bc21287ef1166 0xc467418f8fa2 0x484014802d031e) (w 0x165c20b88a70d82 0x49a016c8550312 0x5240a383c102de 0x31ac284412187da)) (q (w 0x11ac23e86a30016 0x7ac3d781210e26 0xd45f08287119a 0x72c0f480070052) (w 0x6840d28529119e 0xb445e80890006 0x1b040c484250fde 0x1f440378417114e))) (q (q (w 0x142a016c59710aa 0xb40aa40898aaa 0x48625c8c32805b 0x49e1cc81e704e9) (w 0x556249838b146d 0x6620c7c3bf0331 0x6661df80350062 0x21aa0d0c35b1795)) (q (w 0x102a016c899005a 0x10420d2c51b0702 0x4320f3c37d0702 0x2a0f5c05f0082) (w 0x253a18cc47d08d6 0x1294206435b860a 0x56c0504509877e 0x2c409f45978136)))))) (q (q (q (q (q (w 0xa4412446998156 0x9ac0a446c1818e 0xe34369426b8282 0x1c2e2528c328da7) (w 0x267414c820519e5 0x172431d42058106 0x26ec39f42998b86 0x1aa4530463b8e92)) (q (w 0x2ea455640c98192 0xb6c46e471389f2 0x1ce627585ea8e2f 0x131c28447af8996) (w 0x118c20a83e917c6 0xa8c31344c7878a 0x2c740ec8ae7150e 0x1cfc37c86ab11e2))) (q (q (w 0x13044ff87f70e92 0x113443188570916 0x25245a18b308a13 0x12441c8838b0dae) (w 0x1d2457981d909ae 0x1aa435588f10dee 0x189e22685dd0d46 0x17c43058c290a99)) (q (w 0xe5c1c58a930a9e 0x1d6422685dd0722 0xb122f8c8f1124e 0x1d2437c81d90546) (w 0x2bcc5a185f109ae 0xa8e22685dd11e2 0x1cfc26b84910afd 0x3a433b867b0546)))) (q (q (q (w 0x2b9c5628b01133e 0x215c151c44d0c4e 0x8040e3449190c6 0x219c11381c3058a) (w 0x218c315850916d2 0x288c2a6457f8bba 0x292c3ab80410086 0x18b4305892f0d1e)) (q (w 0x215c2bf886b0bde 0x11340ec8af310c6 0x10da020c06f0bba 0x208c191838b0086) (w 0x1041718529143e 0x1074037899f014e 0x1aac4d9876f0922 0x1d043a1801d0df2))) (q (q (w 0x17741e688630e92 0x23c4493844d0996 0x18b45b68970803b 0x29e24a8b5e8083) (w 0x149443084f90c31 0xd3c682457f8332 0x267a2f8c42906ea 0x118c682461991a6)) (q (w 0x1d66109808a8c4f 0x257a10dc65b0435 0x1b44e147e9844a 0x20be20088688fe7) (w 0x21a4417800310b9 0x20ee0378980905f 0x216c28887bb05b6 0x26fa288c82f107e))))) (q (q (q (q (w 0x11b468284bd0b12 0x14443ed893f052a 0x18ac408891516f6 0x20bc40186530bf2) (w 0x24a4682451190d2 0x194c408824508da 0x16262158932848b 0x9bc1228c55090a)) (q (w 0x2df44df821103a6 0x20442af85611122 0x200c26586530bf2 0x74a122c869105e) (w 0x26fc133826f8422 0x368c448448596fa 0x2dec28881e9090a 0x18ac4088245122a))) (q (q (w 0x916434882f1006 0x200c122893910bd 0x200a122c869105e 0x1216434882f1272) (w 0x11b444882bd1a09 0x1e0c4df42bd8902 0xb0a288c86710d2 0x134434f874904f2)) (q (w 0x200c288848b1122 0x149c1508869105e 0x219c113824510c2 0x10f4242885f107e) (w 0x194c40885f918aa 0x172450f42c390d2 0x1f6c41d87ba8a23 0x315416182bd14ce)))) (q (q (q (w 0x216c32985f91022 0x914434882f1006 0xadc41f848510be 0xaf62368d04856f) (w 0x219c1cb88890f75 0xa543ed8a670dda 0x91443085e11022 0x2df4448869f10b6)) (q (w 0x200c15b894510be 0x2a142c28869105e 0x9164348653056e 0x21a215bc25d0a41) (w 0x271c43e42c38006 0x127449144858732 0x3ec07a89ce8b0b 0xb6c23a46ed972e))) (q (q (w 0x1b542278be71102 0x163441f806f10d2 0x282a23ac7db1a3a 0x113c23a8867015a) (w 0x1f6c41f806f1a3a 0x38c17d8324815b 0xefc20b88e50816 0x1adc43b89b888eb)) (q (w 0x14ac1cb84750916 0x105c1df806f10ce 0x11d6161885d107e 0x11d206fc00501bd) (w 0x2b442d84171856 0x2b6161885d10d2 0x1eea36ac9d51109 0x1b5450f40ad815a)))))))) (q (q (q (q (q (q (q (w 0x218432b886314ce 0x11d43dd46578a56 0x150432b847590b6 0x249c4d98bd510c2) (w 0x1cfc3a0856f0ae2 0x21ac26b8bbb1536 0xe5c41f852b048a 0x20fc433822710ce)) (q (w 0xf3c0f582808caf 0x1bc65a810f0e3e 0xe5c29588570f76 0x1b3c355883f044e) (w 0x1b563b689b30eea 0x14ac0568129184e 0xc0a3c1c83f072e 0x14ac526888500c2))) (q (q (w 0x1d0c4f54303872e 0x20be3848aa10df2 0x299c36886fd0605 0x218c42b843f0896) (w 0x2f54417847510c2 0x195c3c1856f0ae2 0xe5c161824510d6 0x91641f8867044e)) (q (w 0x69c28089af0371 0x148429e84f7042e 0xc0e2d38bc30b5a 0x15f431484810579) (w 0x118215ec8110af6 0xc0c290838916ea 0x2c3431143038cbe 0x1c2429e82a10df2)))) (q (q (q (w 0x234532899704c6 0x178418182fb080a 0x216c4308a2f14ce 0x1eec41f806f082e) (w 0x13dc2ea85cd1856 0x91432f82bd1786 0x21a4161885d015a 0x91432f82bd17aa)) (q (w 0x3412056c869015a 0x2172122c3a1074e 0x198400182bd8d92 0x2b643480ad10be) (w 0x1f6c4378a1b0a2d 0xc0e1cd8b4c8587 0x16bc2d681ef04dd 0x3f44d5426f84ce))) (q (q (w 0x1b742dd83d088eb 0x2f2c493890f05b6 0x218429e873f0e7a 0x177400788f5099e) (w 0xe5c05685ef089a 0x11344ed84ce801f 0x289c5e145a78bba 0x195e05a82728c47)) (q (w 0x218417d8a6714c9 0x1b76493854e8da3 0x61a007c00f10b5 0x13e4556851d00ae) (w 0x1bf652488d680af 0x34e23c1c98f1a09 0x1c2c10783e917c6 0xefc1ad878308c6))))) (q (q (q (q (w 0x3f4209420f882a 0x1d661c28758882b 0x1e0e032805f1495 0x139e42f84e309cd) (w 0x20be07582b90fed 0x132c19c8b69075d 0x20ee27385f1069e 0x1fdc16e8ba70829)) (q (w 0x20fc248806f003a 0x216c39f87411366 0x10f41c4841709ae 0x139c056842b0be2) (w 0x1a443398c5c803b 0x80c579860b1852 0x235c2dc85b106de 0x1ad4478890f02a6))) (q (q (w 0x134c3a4873f0e7a 0x54e2f7849d0556 0x54c101c0fd0fed 0x215c00e8c3301c6) (w 0x17c421e838910c6 0x2b441d886b083e 0x11ac437401d89ce 0x23642da885b1406)) (q (w 0x12542f3843d176e 0x5b404783b082a7 0xa840a980e302ce 0x23c4476890f11ae) (w 0x27c439f873d0fee 0x21742f3849509a6 0x17c421e8389003a 0xce427384cb069e)))) (q (q (q (w 0x20ec43585ef085e 0x102a00ec7bb015a 0x32d2047c417077e 0x54e0378a310502) (w 0x20fc0a98bd5145d 0x1d243a086ab1366 0x1eec047885d09ae 0xddc1b983cd0252)) (q (w 0x746828483090e 0x17c421e838910ae 0x139c2658607069e 0x1c6c437401d815a) (w 0xaac2dc428184f2 0x12fc682436f893a 0xcc461c442b8972 0xb9400f83d68923))) (q (q (w 0xb74560419b8336 0x139e2ba863489a7 0x2020cbc16f032d 0x4443468813006e) (w 0xcb4359876f0036 0x36c2b88573028a 0xa2c13f86ef0dea 0x26c4161863704f2)) (q (w 0x218c41f822716d6 0x218429f85db0bde 0xd6415580ad041e 0x2d9c3fb8be307ce) (w 0x12bc26d84e11a0a 0xefc1ad848b094a 0x181c50b8667041e 0x6e05688670c56)))))) (q (q (q (q (q (w 0x2ddc17b80ab0665 0x189a040c3bf17c6 0x23945d6808106aa 0xd6c00d81cf181a) (w 0x199c1df8811041e 0x18ac0568607142e 0x20606e89bc8037 0x303447280ab05a9)) (q (w 0x1aac4a34111811e 0x23920e7c4d10e92 0xbda107c8110e6e 0x14c07d87a30922) (w 0xf9c5f18b850616 0x11540e74053877e 0x1eec02980810fb6 0x199442f80ad0c56))) (q (q (w 0x122c05c801b142e 0x14c21e81ce80a7 0x199442f87bb0916 0x14e05c801b142e) (w 0x21bc5a582ab0405 0x3034472808101c6 0x1eec05680b900a6 0x3f45b087f680a7)) (q (w 0x21bc17988610bb6 0xc14682846b041e 0x10f4056808f11ca 0xdec2bd82b6839f) (w 0x73c2148d0517fa 0x14c60283eb07d2 0x285c00d866510be 0x3406f401b877e)))) (q (q (q (w 0x6e20b801a80a7 0xf9c04087371709 0x204420b8be316ee 0x11543ed83bf087a) (w 0x6c43584ad10be 0x4445bb4081815a 0x37e1df841717c6 0x206408843d0102)) (q (w 0x2f5427c80b317f5 0x14942bf88610ec6 0x2e40c782db063e 0x1d0435589b30212) (w 0x219c50583970e92 0x1eec1df85eb1746 0x105c040801b10d6 0xbec49c885f01c6))) (q (q (w 0x21ac0478c0d11ca 0x84429d408f8036 0xbc1ac82f48167 0x14fc4f9878e8223) (w 0x73e46f892705c6 0x16540fe838d1291 0x80e1138745196a 0x1284662834b0dad)) (q (w 0x2e64319860d0c1e 0x1a1c487878d06f2 0x83e2f785e70dbe 0xc8215bc0cb05ad) (w 0x135448788ed0bce 0x78c40c42d7892a 0xec44541e384ce 0x98c02781628077))))) (q (q (q (q (w 0x1f8a027c23d0236 0xc8642e87c3018e 0x1d6177807506bd 0x39607280e91b15) (w 0x98a074c3c91345 0xcb60d5899b0422 0x6040048c671069 0xd2e00b87188667)) (q (w 0x20d21e4c30b19c9 0xf1433740098012 0x136e33c89a08923 0x2152270c8ff021d) (w 0xce429d45758ca2 0x128c428457f8346 0x288445145b19146 0xa3c00845b5908e))) (q (q (w 0x19e44d8428f8b06 0x138603784e08b07 0x17c63e0803d0f85 0x189e422803d108d) (w 0x1a7a31ac55f1791 0x18d600886351b4e 0x191e2ec864704c5 0x19be4248c27115d)) (q (w 0x34e18680d30b7d 0xd2a1a4c75d0691 0xcfc28545bf97a6 0x229418687e28ce7) (w 0xc0a33cc88b10ba 0x1fec3d089c101d6 0xc0e42288950f82 0x219c3dd806b0f3d)))) (q (q (q (w 0xc0c68e83b512ca 0x219c295883e8607 0x214c18687d88d1b 0xc343f54691908a) (w 0x1a4429588951196 0x62433c83030d1a 0x78404b890105b6 0x1364285850d113e)) (q (w 0x74c326856309be 0x174411e82530e52 0x3840838647046a 0x106c32d8bab0796) (w 0x18d400881ad09f2 0x13418582fb0012 0xd2c2df805100aa 0xc0e1f08c1c84a7))) (q (q (w 0xc2c129841d067e 0x2252129c34b0b7e 0x1f0442d888d1062 0xe5c3f9430d908a) (w 0x217c3cf852b089a 0xf864348867107e 0x1e6c2268287024d 0x33c68b87b90f9e)) (q (w 0xc341da83e112ca 0x2294540889a861b 0xc34445885d0f86 0x78411a81890136) (w 0x301c3298bfb0a1a 0xf2c27c85eb1756 0xd641ab834d05b6 0xbec12980110606))))))) (q (q (q (q (q (q (w 0xd2c028804d0616 0xf9c23e80528607 0x2f2a185c5d7134a 0xc2c13182b10ac6) (w 0x6b40048303067e 0xd2c02a82530022 0xf9c23580528607 0x3072185c3c107d6)) (q (w 0x13e419f86731822 0xd741ac8bca861b 0x29d438181c286bb 0x8a63e689c10452) (w 0x1ee41148ad50135 0x11bc68642298ade 0x110462943e188c6 0x118e63884d109aa))) (q (q (w 0xa2c15f81db0c19 0x1534173831e83b7 0x14bc36b836b06ce 0xd9c01c8a4a86d7) (w 0xeec1de894906d6 0x1d745cc83f707ea 0x25c436d8a87188a 0x2e6201cc90f11da)) (q (w 0xf5a100cbcf0402 0x46c0b4436792ae 0xfde2e5800886d7 0x32ea23ac4af08e9) (w 0x106c16445bf8bbe 0x86e258821a8593 0x692258c5e118c5 0x78c13741a5860a)))) (q (q (q (w 0x34e14880d284df 0x23a20dec52f0379 0x13e416f45cb82de 0x55617e815485bf) (w 0x21622c9c5df0b25 0x89458f42cf859e 0x18d60048aae8ba3 0x1a233cc5e71295)) (q (w 0x2f42234069844a 0x15de2ed8576888f 0x1ea21b3c5e506cd 0x14a427f468d8bbe) (w 0x1a46292890a89ff 0x22b2359c5e71359 0x33c43446b58a4e 0x14f461747038f9e))) (q (q (w 0xb6c1e785690b26 0x5221e7c28711e2 0x1c66620826b03d2 0x11a238dc52d12a1) (w 0x24b2234c65d0bfe 0xcba32ec4670952 0x39c65c823b19d2 0x14cc0e2856501da)) (q (w 0x71665c832f0a5a 0x1d9c197849f09cd 0xe84591423b99de 0x250463c449f874e) (w 0x76c592452d8ca2 0x1be422685ef0bba 0x76e3c988f10f32 0xd7a299c391197d))))) (q (q (q (q (w 0x1c203ec07d0aba 0x16022aec007001a 0x106c19b45818bde 0x36c60d433788e6) (w 0xeec17086d68e53 0x139c1fc81dd0eca 0xb2e48788ed0596 0x1e3a170c6191415)) (q (w 0x14a464b44e7876a 0x1d763d188ba8c33 0x1d964a185c712c9 0x342a12fc25f0371) (w 0x2af23b3c33f12f2 0x2ca43518189124e 0x14ac11387a9821e 0x214c0378b111196))) (q (q (w 0x172a3f9c4f90f9e 0x15ec509851d04ba 0x20661d184b30cca 0x5c44998439037d) (w 0x51c38c80b504e6 0x8d43f682790062 0x93c2128249033e 0x2f2c0c48c4103da)) (q (w 0x243416d843d183a 0x1a8c4a9892707ae 0x214c03784f9021e 0x33c20c88a5076a) (w 0x225c05685e50f9e 0x6443b241bf8836 0x33c0df88bb1562 0x229444b83b5015a)))) (q (q (q (w 0x1f3c42984190836 0x1c9c2e38ac8837f 0x33c0c880131286 0x1f3c42980ad0027) (w 0x1a44467424f9176 0x19ec2c78363066e 0x1df41938a65100e 0x229416d8c6b1986)) (q (w 0x28ec3ba8b7707de 0x11cc46f890f0d52 0x1b1c36286cd0d9e 0x31c06586190fda) (w 0x230c1138869017a 0x6fc3e7806f1106 0x225c42988bb0a52 0x1eba193c0b9049e))) (q (q (w 0x21a2193c327037e 0x14a43e7806f120a 0xc9e19388531176 0x13d230cc853044e) (w 0x1fb40ba83ad08e6 0x21a411285390f5a 0x186446584eb064e 0x22ec3e7885300de)) (q (w 0x132c0df824f112e 0x15ac176850e849f 0xb7c0e48c4f033e 0x93c2c685d504aa) (w 0x31c3444327837e 0xb7a30cc7ed0f0a 0x4c438a832d035a 0x89c2c683270c32)))))) (q (q (q (q (q (w 0x21a442981bf049e 0x1b2a193cd810f9e 0x11cc5364691834e 0x93c11383270c32) (w 0x1f3c4348853037e 0x3ac2c18d90864f 0x1f3c0378327100e 0xc9e42981bf044e)) (q (w 0xbb425584a51a15 0x20e423982c901be 0x2ff43b344a5877e 0x131c063810501c6) (w 0x1bcc56b84a50fda 0x11d446788071362 0xc9c4528939077e 0x89c3e7806f10d2))) (q (q (w 0xc9e42981bf049e 0x2cb2252c6190159 0xa8407e89370bae 0x1bdc4d882c5100e) (w 0x1b2c08781a70d52 0x1bc49c88cf0e06 0xc9c44b8853044e 0x17943d444ab8f9e)) (q (w 0x14ac27085d510d2 0x214c03783b5044e 0x1c0c25588a50f9e 0x131e1278327112e) (w 0x5fa270c65b1951 0x89c2524583873a 0x179c1b288d8894b 0x23b43b788cf121a)))) (q (q (q (w 0x1a9c09487f3124e 0x8ac25286a30d42 0x38c43487030bca 0x12ac45283b5098e) (w 0x14ac1138327112e 0x93c3e788531106 0x132c0df87390996 0x25942e38682837f)) (q (w 0x474233843a8457 0x5942148482849f 0x1d2416b4327828a 0x13521b2c6a10d56) (w 0xf5a21dc4950716 0xda431885b30626 0x249c476890f1596 0xed421d873f0e7a))) (q (q (w 0x2a9a189c4950bce 0x18e4393443b924e 0xc4c08744839972 0xc4e0df88b106ca) (w 0x22c424584950229 0x278c45d4115837e 0x1a8c467895319ee 0x4242de85e705f6)) (q (w 0x188a1fecb0307fa 0xae4252c6590af2 0x1c0c08a83fc8957 0x45642980ad0f9e) (w 0x233c189843f14ad 0x249c5d183d7121a 0x43c07380ed0d46 0x1074381811500de))))) (q (q (q (q (w 0xf341f888c30f9e 0x17940df88b1076a 0x12c208ac853015a 0x249c39286b509ee) (w 0xc4e17181910e46 0xbec0d384ff0eb9 0x43c4b686cb0d4e 0x22c408a88cb044e)) (q (w 0x1c0c429806f037e 0x12e420a41158f9e 0x6fc45843fd878a 0xd8c22b839e887f) (w 0x208c53283d30a9e 0x1aac51d896318ca 0xe7e17187550ea6 0x14fc05485f30405))) (q (q (w 0x28ec17185290bc2 0x1c943c488df0ed6 0x2a63a989630a9e 0x2352101c5c5143d) (w 0x301405c84c780de 0x105c24588910b67 0x6c040886b11ca 0x1866071885b077e)) (q (w 0x32e402e80471461 0x357a023c0cd1a7e 0x7fc02383d50906 0x25245a182c503f6) (w 0xed42ee832f0dae 0x2bf2023c48d0926 0x21ac30586590bda 0x122c24a834510ce)))) (q (q (q (w 0x27fc57783950fee 0x258c39f878b1862 0xed426985dd124e 0x217440181150bba) (w 0x66c0d9405d90b6 0xb140fd806f143e 0x52c35d89711686 0x1aac36781d91462)) (q (w 0xf5442b88630df2 0x4542ee8af3076a 0x52e42e880310b6 0x32e45b482e110cd) (w 0x124c246886b065e 0x1d244ff848b092a 0x17442b88630296 0x4542ee83d5019a))) (q (q (w 0x216c42e83b51006 0x28c46ac89fe8297 0x1e343c586ab1256 0xf5405f80cd0296) (w 0x17741da885710c6 0x216c42e8803022a 0x34fc084414b80ba 0x124c24683f3065e)) (q (w 0x28c44ff8af3008e 0x1aac39f878b03b2 0x1c9c49389630df2 0x4542ee805d0296) (w 0x215c431885b1006 0x198c087404790ba 0x2e8c435405d8212 0x152c19e82c68297))))))))) (q (q (q (q (q (q (q (q (w 0x1a2a0cdc21f0516 0x124c246832f14ba 0x125410041b3996e 0xa4c6628d4083f7) (w 0x1bc448788f1145a 0x1b5c19782230dde 0x112422d828d0bde 0xa9462485f283ff)) (q (w 0x293c28e420184fe 0x140c38784f70ade 0x1e24367874f0ede 0x28b40c6878d0f0e) (w 0x17bc29f85db0a4e 0x1d2c0d688fc831b 0xa040a2876302be 0x10c0d4415f84f2))) (q (q (w 0x2c9c38f82cf07ea 0x1e343c086cf11da 0x108c03c815f102a 0x13b422e8c45120e) (w 0x204c1c483430f3e 0x4a42f388571a0e 0x10f420d87290996 0x1eec4af87f702e2)) (q (w 0x20442e852702a2 0x2a1c35f856f10b6 0x8040c688630ae6 0x2b42ed853f044e) (w 0xb3c07681a88087 0x6a2076c6bf0bce 0x3b447b834705fe 0x26cc593871f102a)))) (q (q (q (w 0x1db436788f111da 0x10c3ba876b0ed2 0x218c2b98a870d7e 0x8040c6852710ae) (w 0x2b42ed853f044e 0x1eec42d808110ba 0x1afc51881a88087 0x1aac3678a870e3e)) (q (w 0x1c3c3a687750552 0x63429388630086 0x176c29f82270402 0x20442e85e7015a) (w 0x2522021c7bb10b6 0x114424a829f02a2 0x215c431885f0882 0x217443585e70bde))) (q (q (w 0x10c16140ed8102 0x17bc42d852701da 0x89c4358201031a 0x10e05685db0a7e) (w 0x11541cb86d50b39 0x89c056853f0a4e 0x1f6c19b87f681db 0x1be4355851718d6)) (q (w 0x3ac26d41298f76 0x5d43fb886f02a3 0xe243cf84f509e6 0x4a43ba8d071026) (w 0x196c20d87bb00de 0x217402180ed10be 0x14fc293843d0102 0x10e42d8227015a))))) (q (q (q (q (w 0x3322076c41b180d 0x122c3bc867701b2 0x5c44b884ed0d36 0x1dbc3fb8b271a92) (w 0x257c35586cf11da 0x1e343c087890bce 0x24442c0885d0712 0x21ac0c682010036)) (q (w 0x13bc3ed847301da 0x215c431841b0f76 0x2b429f85db0a4e 0x2a6a06cc85b044e) (w 0x10c06c885f072e 0x89c056853f0a4e 0x26cc41187ba8087 0x14fc293859d0eda))) (q (q (w 0x47c3b140d9815a 0xdc039807703e6 0x292c0a181490db6 0xcbc13c827f0516) (w 0x2be405f843d0442 0x20ac2a788330172 0x249c46f88f1039e 0x149c42b88631022)) (q (w 0x2fe056853f0bb6 0x258c13f8d8507a1 0x13dc28087530152 0x15bc0fe8523086e) (w 0x1c3c0d382fb008a 0x2c9c38f8cb114ca 0x149c36387010ed6 0x1bc113853f0bb6)))) (q (q (q (w 0x28fc0ba80be808b 0x1e7c3dd8045039e 0xe4c1c6839b10be 0x218c53380d9072e) (w 0x176c29384fb10ae 0x11a022c227015a 0x10a023c3cd089a 0x20442d4043808a)) (q (w 0x15b43254045889a 0x15e423485cd048a 0x20633288111622 0x20b2054c04310ce) (w 0x249c38f8cb10a9e 0x14a43cc87930d9e 0x1b3465840bf80de 0x34fc15489490c26))) (q (q (w 0x8ec319837907e6 0x15bc0d380bf1732 0x176c294851b0a3e 0xbfc17d85ef00de) (w 0x1aac65c810a817f 0x25341cf87270326 0x13ec42b88631a7e 0x36603785db0086)) (q (w 0x8ec19786dd0f25 0x218c05f84f701b2 0x2fe17f804310ae 0x3662a484570a85) (w 0x25341fd80cd0389 0x249c47888ed0a9e 0x2fc53287010dfe 0x13ec53385db10ae)))))) (q (q (q (q (q (w 0x179c2f783b501b2 0x299447783f4817f 0x179c05f82fd0942 0x299c607885d076a) (w 0x2a44358c4b10b6 0x10c43384fb0cca 0xbf458b40a98996 0x3360218860817f)) (q (w 0x307208fc2ef07dd 0x69c0c487a30e5e 0x26cc4e681b91956 0x89c55d412980de) (w 0x89c3dd852b0252 0x57e41f804310c2 0x78444f81750091 0x14f43cf83890a1a))) (q (q (w 0x89c2ca8c230b36 0x20fc295804310c2 0x69c12f83f48093 0x14742f3862f05f6) (w 0x1242b78713155a 0x1bcc3b685170fb6 0x89c0af84f90252 0x1bc295804310c2)) (q (w 0xed441f87bb015a 0x1a220c6c41b10b6 0x1eec0568d1d10de 0xe7419886e08373) (w 0x2ab428e81ad04ba 0x145c3ed80490ade 0x14ac09486f30eda 0x13e411380ad0f76)))) (q (q (q (w 0xfc441f804310c2 0x21ac15587f70542 0x57e0af818d180e 0x1bf45b5880f1321) (w 0x17bc112806916b6 0xa9413f85dd0bce 0x636117822c80d3 0x14f42b78b930be5)) (q (w 0xeb40c685af0b5a 0x9fc15280690f3e 0x1eec42b881104ca 0x20fc0af88670cca) (w 0x2b42ee85e70bde 0x197440c8d0480d3 0x13c421e88f9147e 0x204429e8555120e))) (q (q (w 0x19e43fb817309f2 0x1994625885b076a 0x21ac3dd80ad0bde 0x57c43383ad0102) (w 0x219c33283ad1b86 0x34120e2c4f902be 0x155c2aa82311b52 0x73e27c865d1b86)) (q (w 0x264c44f8ca30291 0x7402b85a11796 0x6e40b881cf074e 0x2d140e2879f044a) (w 0x1a4054886109f2 0x17bc1da86790fee 0x204625886b10b6 0x19941f887bb015a))))) (q (q (q (q (w 0x7641f815f10ce 0x1f6c4378d1d12f9 0x303c42e4069815a 0x7415e4081803a) (w 0x6741788c1c8153 0x1c2c1828a451a0a 0x5c43768aad1336 0x1fdc2b784af01fa)) (q (w 0x1bcc3b689b10092 0x14ac0dc812909f2 0x1064408883f044e 0x6c42d808110ce) (w 0x2174054865b10d6 0x20fa00ec7bb003a 0x74024c8610086 0x2e8200ec08110ce))) (q (q (w 0x12744f740818b1a 0x217c02280ac8153 0x244c39f4045803a 0xaac054415f9416) (w 0xb6c5e58a668153 0x3f420783b307a2 0x18b45438ae70fee 0x1cfc37c86ab124e)) (q (w 0x14f40ef827f0e92 0x1eec626895d09a2 0x7442f885710c6 0x17bc245883f008a) (w 0x21ac00d885b0bba 0x177428441c5815a 0x73e00e885f015a 0x18641df8adf1809)))) (q (q (q (w 0x20fc3dd81cf10b6 0x224426887490d56 0x714245801d10be 0x16cc42d41c5808a) (w 0x217c44887bb039e 0x122c41f8045003a 0x15320e7c1c5080e 0x2b400e86070102)) (q (w 0x20427d86d08103 0x1d5c3fb842b0682 0x18b4543868f15ce 0x1be435589b304fe) (w 0x1d243a0895d03be 0x218c3dd89ff189a 0x11400e885f10ae 0x17bc0e2848b107e))) (q (q (w 0x21ac00d885b0bba 0x287a00dc0ad039e 0x10441d982fb15c2 0x218453380fd081a) (w 0x216c15187f7008a 0x215c431801b011e 0x1eec056801d10be 0x1040a54081907e)) (q (w 0x14cc57981d910ce 0x1cfc3c58a7713fe 0x249c4b186f91542 0x177402287270e46) (w 0x1fdc07e841105f6 0x218c047885b0546 0x2b400e885f10ae 0x71600d883f0f76))))))) (q (q (q (q (q (q (w 0x674694808d04c5 0xf4416d8c350a1e 0x175c1d985d3038a 0x20407e840d0822) (w 0x216c2ee82a30fee 0x20fc00d87bb011e 0x215c4318811008a 0x6e056801d10be)) (q (w 0x21ac5d18a9d10cd 0x217c00d885d13f6 0x2d0a040c06f003a 0x2bcc28b80bb0fa6) (w 0x23c44d98153021e 0x1cfc3a086f90d56 0xc4418784d70e92 0x2b442b886305fe))) (q (q (w 0x23e037801d10be 0x131c4b684951acd 0x2041d983eb0172 0x6c023885b10ba) (w 0x20600e885f015a 0x2f2c15d859f10cd 0x218435586cf17aa 0x23c26b85db0e92)) (q (w 0x215c2f58081061e 0x6c023885d05b6 0x20600e885f015a 0x17bc2f384950595) (w 0xcbc5d18cb910d6 0x10c17380bf10ce 0x2a8461a8861145e 0x37408786a10d4e)))) (q (q (q (w 0xf9c1f787db0172 0x10f4220845108aa 0x215c431806f0102 0x11c42d82db10ba) (w 0x7442f80ad0036 0x18241a94043907e 0x14ac65a8d070e12 0x115441f86d5044e)) (q (w 0x217c1cb8043015a 0xa6c41f4081803a 0x20450587411366 0x7442f83970086) (w 0xda40de404390ce 0x27bc4fc827f0552 0x176c490819b014e 0x20624a85e70bde))) (q (q (w 0x18b46678ccd168d 0x1be447888ed121e 0x176c3a4873f0e7a 0x2c52047c5e70bde) (w 0x2d1c4a487990df2 0x2c4c4d489de8177 0x125426a85e706c6 0x87c5c58cce82a7)) (q (w 0x18b20cec5db0516 0x331405d8bcf1282 0x110404781530dae 0x1fe442b88630102) (w 0x217c2f7819d092a 0x7ea040c0ad003a 0x7162f3862d1282 0x1bbc37b892b05ad))))) (q (q (q (q (w 0x30142358d04839f 0x18c08780b907d2 0x73c58a8a871496 0x2ec1b083651462) (w 0xecc1dd83bd038a 0x317c3ed819d0102 0x218c2f784950ff2 0x10c2c6885d10ae)) (q (w 0x6c41f804710b6 0x2b42ed801d10be 0x21aa031c0430296 0x18c4308ba31b0e) (w 0x7442f80ad0086 0x2f520a5c01b10ba 0x1d8c1e080110af6 0x6439483e905da))) (q (q (w 0x2c6421e87db07de 0x43c2688b7f0172 0x1a8439e8a31021a 0x21ac24a88570296) (w 0x10c03188611746 0x2b441f804710b6 0x6c42e801d10be 0x14c200dc83f00de)) (q (w 0x6c3dd4043851a 0x11e1c48a128037 0x15bc61381290ed9 0x14ac113839717aa) (w 0x219c41f80cd00c7 0x743dd885f1622 0x7c0d4891e819b 0x1b0c02e81c5162a)))) (q (q (q (w 0x2f6c3c1883f0002 0xe2c19786d71526 0x1cb4495877909aa 0x114437c86ab0d9e) (w 0x1e643ca87970882 0x2f0c2b789611242 0x21ac2f785e7092a 0x215c431885d019a)) (q (w 0x7442f87bb015a 0xf4436d83488003 0x16e42dd82a9143e 0x243c5e1856f1732) (w 0x1cf413f828b124e 0x27fc626895d0e7e 0x7442f8863001e 0x2b42f7885b0bba))) (q (q (w 0x182c5e68860801f 0x249c4788a1f07a2 0x105c42d85dd008a 0x143200fc0ad0036) (w 0x16ba066c55711a2 0x21842a1853d0bd2 0x8bc03b80a1019a 0x1e7c1e4819702de)) (q (w 0x2bbc43383890732 0x1a400f873f1416 0x216c2ee88110b76 0x1fdc24580ad0bde) (w 0x105c022800f093a 0x7442f801b0002 0x9fc37c804080d3 0x331431989910f32)))))) (q (q (q (q (q (w 0x66c4e1839116da 0x15bc41f8a2f00de 0x218c27d82e31786 0x17bc42d85dd10ae) (w 0x105c022800f015a 0x7442f87bb0036 0x23c46148cc4819b 0x17bc2ee879303b6)) (q (w 0x49c3cf414b8eb6 0x6e40ea828b032e 0x2ccc3198b43198a 0x218c4088b6d0296) (w 0x105c42d804510ae 0x122c05685ef0036 0x7442f849d0fee 0x26cc5d3414b907e))) (q (q (w 0x14cc682874107fa 0x217c1a0839105ba 0x6c20b885b003a 0x1fdc41f806f0296) (w 0x105c022800f093a 0x2f542b787bb0036 0x1ae42c6801d10be 0x20fa007c0cd10c2)) (q (w 0x3c433814b80c6 0x21ac03480cd10c2 0x43dd801d10be 0x740a5885e801f) (w 0x219c0af88610f76 0x11442d800f1622 0x6c0568001082e 0x122000c01d10be)))) (q (q (q (w 0x26e2007c00109f2 0x2ec024c38b05fa 0x6743fc83bb00d3 0x17bc24a8081038a) (w 0x217c056885710c6 0x1ada040c06f003a 0x122c41782b1008e 0x19645b48579094a)) (q (w 0x20fc517808110d6 0x7442f87bb1022 0x11e42e886710c2 0x2b45b48509107d) (w 0x105c42d801d10be 0x16ec00f40818036 0x217c4ff89ef0e7e 0x105c42d8045003a))) (q (q (w 0x2ee05685ef0036 0x243c16285bb15e9 0x1be4174801f138a 0x218c3a4873f0e7a) (w 0x105c42d804510ae 0x7e05685ef0036 0x3364088a131a51 0x3340a5c5130829)) (q (w 0x1fdc00f8aef0712 0x122c24e8499091e 0x7442f82a10176 0x6c20b885b0ba6) (w 0x21842ed808110d6 0x16b2066c0ad09f2 0xe643cf818d0296 0x7c3b88aef0712))))) (q (q (q (q (w 0x127424c848f0fee 0x2ec13c886f0916 0x7442f88111322 0x216c02285d30baa) (w 0x204435801b082e 0x2b427c88610bb6 0x5f4626401f8b9a 0x104c4e1848b0712)) (q (w 0x28bc046851500de 0x1fdc07e8b2d107e 0x217c066801f0556 0x1142e985d5003a) (w 0x21ac00d841710b6 0x13e443085db0102 0x299c00d85e9015a 0x219c023841710b6))) (q (q (w 0x6c00084f9001e 0x133419240018f76 0x32e433d8783146a 0x17d421086ae801f) (w 0x760338b4e8037 0x7e0e9860113ed 0x114426783450c15 0x11e220891a808b)) (q (w 0x1932033c5ef1305 0x20a469440818bfe 0xf0413480b6815b 0x20c59181d30e22) (w 0x20a40b18087010a 0x33607c87108177 0x130c591414b8262 0x52c05d415f8c2a)))) (q (q (q (w 0x5bc03b80730272 0x2c8a05dc079026a 0x1c4209ac4a90966 0x2c8a07ac0fb01ea) (w 0x2ea09cc4bf0972 0x2ee03b88291a52 0x164049c093070d 0x5ac183820b0422)) (q (w 0x1c4408e80fb0022 0x1cc0b783db0286 0x1e409c80850176 0x4dc07a816481f7) (w 0x1e40b7813901f6 0x59207ac08500e6 0x52a07dc1370296 0x134049417d80e6))) (q (q (w 0x1641b9809e809b 0x82c1088207009a 0x474008817d02d6 0x3ec1ed81430e22) (w 0x2ec039807902de 0x52c102404d810a 0x166039816f040e 0x852049c46b0b55)) (q (w 0x27a025c0910096 0x3d4042804b00b2 0xdd41c0813502be 0x5bc05d80931646) (w 0x1c42025c04d00f2 0x12e039804b0262 0x2b4026c14b02c5 0x20a402581d30236)))))))) (q (q (q (q (w 0x2c8c043807300ee 0x1e40b780bb0126 0x4cc0b7804c8097 0x12c06d87110106) (w 0x1dc4148d2900e6 0x13654080008097 0x227401e80599176 0x1e409a88a90272)) (q (w 0x12e3e3804b111e 0x25dc120813d0ee1 0x2c8c0e987110c06 0x20a404380850106) (w 0x12c039807900ee 0x5ac08c80cc80f3 0x1cc0b7807902d2 0x20a403b8d290096))) (q (q (w 0x22a454088ba8097 0x514127846d00f3 0x20a40e9826704e2 0x584042804b02de) (w 0x11b46b080788123 0x36c44780010f8e 0x2bd41b68d848127 0x243c15f88d70c66)) (q (w 0x2b63c687810df2 0xdb44a48d411675 0x2cea05dc8d70c66 0x2362066c949043a) (w 0x227406684a119ba 0x1cb415f8023126e 0x1e4c3ca86f9103e 0x2b42b280bb0f32)))) (q (q (q (w 0x22d4232824d0b92 0x2a0445485e510f2 0x2cea011ca5b08ae 0xafc2b2836d0b22) (w 0x1bc43c688d70c66 0x1b7c4a98687121e 0x2b40118248815b 0x21e445a8a5b08ae)) (q (w 0x179c49b889c8047 0x9e454088a90046 0x51445e88bb0bda 0x24c555896b0256) (w 0x2c8c20f809103aa 0xa8408c804b02de 0x2bc05c8161010e 0x43e380db111e))) (q (q (w 0x7bc17c835e8123 0xea40a2826703a6 0xa5452940939ac2 0x24c454804d1176) (w 0x36c44787c70122 0x464025816f1052 0x2272048c085010e 0x1e0455c890f1926)) (q (w 0x24e1508a03047e 0x177c04982b91179 0x358400088bb1152 0x50413c8295087a) (w 0x21c0428091027e 0x464025816f1052 0x123 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,52),(1,2072663),(4,1966243),(5,119860593524869),(7,556767917331556939934404151844797021306884),(8,119860593524871),(9,454910295165706265),(10,119860593524883),(11,80273342496881),(13,945824577762739350186345742380),(14,12101532542244747550725),(15,9408857406568056324258),(16,9664602161),(17,93804306273003612945032023758379995934051533145109146406605758484),(18,7674638256168252850309),(22,139649050722388),(28,2531928083851478400040800888374932200791233079876600053804),(29,125358688600148),(30,16979255381),(31,572010483016966175),(32,53171695959888906963146080612499423273),(33,563012082607071261),(34,940940819941250617650820399181),(35,20771459338869648335870904060812476462),(36,3837359668178327298056),(37,8412431456273702166628),(38,68725986992153),(39,510088727061811315073701036176),(41,10470203527),(43,77380034136963377419436192),(44,9298185888846746132505),(46,123622995624126564679229460),(49,1031386443584708633),(51,38388006895661207953637405),(52,95044101696332307155545814380199863582271922302713864),(53,4169432573504190054417),(58,71334740884036637108084869),(60,76170739359880547379093529),(62,72845898136035275568423069),(64,1153061707239350462),(68,1085493419445952708),(70,13356032097),(71,32245796141092947130034014981911542796086915121193),(72,37886872213816788212665607738293780580),(74,1153038616421261446),(83,38388006981253792948478012),(84,4686022498754461663263),(89,1144046262788145343),(90,117661972979867),(93,285857938298936282707408083334315654616395251412582444),(95,12101532540046865457160),(98,139094059819033),(100,1932090972137824281),(105,68725181423645),(108,4612235513112969232461),(111,999920077985456290),(114,262463237929012188375112933380),(116,1017933924859789459),(118,17114603733),(119,77380587498733946981810326),(120,25994340227052891329839108),(131,17114636463),(136,14228693133),(137,126034501659974902866935813),(138,138546787311701),(139,262463237744553761983627837444),(143,8117540287063461625989),(144,986407080079646870),(145,999901932284960910),(147,436899745416683537),(148,15533189891555936509977),(150,130870057134768111030018056),(151,62870046294216368882516103),(152,117108659953811),(154,8412728730136951906404),(156,8412719718539650654308),(166,137454121820307),(167,119302783664152),(168,34155364407820619358609416),(169,106390158148574576292544591),(170,53332153065494),(171,4611924729000525725704),(172,12544240880417660805140),(174,4612208498113080041532),(187,15089819494550180372486),(188,876630),(189,567642167764628043597491691458048284762148),(191,1144046261915730118),(193,175929444237329),(194,34155991511547983381561352),(195,77379554481079015601078406),(199,118211795779732),(201,13134604253569889935365),(203,67103315863271821324558481),(204,118211795525765),(206,563017030408970281),(207,11544076420),(208,125908914118852),(209,1144052860663316666),(210,1017932277471658191),(215,544750442628953971534915158044),(216,13356032126),(217,1010265462141191375150966825026),(218,14906410433264648798261),(222,4132570614954423861292),(223,16913277052),(224,4169401061502011777044),(225,13577312605487772336169),(226,4686035998007800225833),(227,38085074311363110877102110),(230,981897982156251301),(231,1445725305884565583),(232,49872027198066108823404552),(233,102266259734690),(235,1441321209106374676),(238,1022576859976990930252071092228),(240,129757741858993),(241,105016045478050),(243,1076479072627450006),(245,153934245339143),(248,8744747577974843482260),(250,89464348029142593092001817),(252,38387674840762030773149716),(253,115457101809206639528173615),(255,172884213976882448225985273544758719365149),(257,1531279405287702613),(260,15369380015),(262,113260906135695),(263,51344007512732112081928407584877281324),(269,140202833764559),(276,39881687884475678708628728667605352472),(277,257522056684620191652699734036),(285,67798375979971741878909431214751973442),(289,25388475337673277540712452),(291,626464157218677831915835392145),(292,1387141674136010772),(295,75566165760667020611018909),(296,104464745939091),(297,631421964034311507737614368900),(304,1139531116677685405),(309,76170443977821177584451724),(311,9445818447611515347106),(313,124258908332187),(314,175925887311889),(318,1753251),(324,1139531116745236676),(327,77077839562030470518947975),(330,1139514621251829917),(331,279805884528780543951089467400),(332,4612172453919945285661),(333,12101573063096387575833),(334,16912982172),(339,314471832295522556093642702868),(342,311995045965313444840839938078),(344,140200551743650),(345,465525885967543575225663612805292474023940),(346,75566202618122521378521275),(347,14499438108649850052614),(352,15385107021764349042717),(356,1013427028241186973),(360,13134550210372281212969),(361,887298196832829572),(362,896305396087570564),(363,15238595941778422685775),(364,124804368744580),(367,8855468603404807684262),(368,4169401060402500149270),(373,15385471813333629181972),(378,116561924366468),(379,125358017388676),(380,125358554259588),(385,631421964034311501689830654084),(389,986407079945732231),(390,8449590687589555871876),(393,6916581480729896099687284418674729),(394,1139529467276009619),(395,65803926046316848081207774373524717577),(396,995412629462950021),(397,9445881522745175720093),(398,12618144956902162350131),(400,117658213859349),(403,2810198823244299642069996929578658533418844300),(404,2576128492271862548880960422141996),(406,125906028191894),(407,15053020595190753755202),(409,16980418723),(411,1148541614333091997),(413,12987079847173117673559),(415,1031444175731146949),(421,131951194325124),(424,8855468603955100655822),(429,1013428677844287695),(430,15369609357),(434,1265581320789745743),(435,25692699239116721896062996),(437,67102393593621030745907342),(439,1720444884026662943),(440,126941269766614630185615374),(455,2213847999418284015624),(462,117661570228358),(484,15168364679),(485,981902380739747986),(487,126038965866607537734197269),(489,1531274456545656852),(492,35062427851552446051024916),(496,1013431426489106472),(507,1335422),(512,140204712845525),(530,238710573406298120),(531,8707894651365222981845),(534,1144052860663341242),(538,1139543212245557345),(541,187473242865744),(543,16912449632),(545,8449626720235536687237),(547,4280036467407671468051),(553,1002816059063739968965534875654),(556,37783433354946639397535773),(558,2150173130585465956269840052797468),(559,114859316620751259287593005),(560,9445872508950931628189),(561,7139717697535322645810782765695020),(562,11363577188362718978073),(564,140203907621083),(568,14906410433264178659369),(570,123709488275615),(578,436899743067701265),(584,1139534965237276850),(591,8892357587952733921380),(593,1261055727171264537),(594,140203907334241),(597,140203907080289),(600,13134550210374361849892),(610,1139532216055480360),(621,4169234399177667166216),(624,140204511600799),(627,1531279404482338836),(629,1157563651021733984),(638,4686035998007800537158),(639,15680241424942858838024),(643,881448370989410184922258546724),(648,1531279404817883187),(651,175930249445405),(662,572025877991751711),(665,193520556744781),(666,1013429226996031622),(667,15384967400829514850329),(668,3726481016211514793992),(669,1144046262788145326),(680,107599010140684363212816420),(685,10921553434718440333348),(686,1204361),(690,1711436586065690677),(691,1135039063399366828),(692,1711436585126035509),(693,1135039063399170220),(694,77380661380312225092722850),(698,14094456455344765075487),(699,126035128835757662777286697),(703,76776087835077566113726638),(705,9372026977614198063238),(706,4685968444012920029215),(707,1477242804748230673),(708,1126025815756857522),(709,1144046262788087982),(713,15385147558008749203492),(715,67405289081771194986889352),(723,37783433305411993446514748),(728,10331257662843178442777),(730,89469366052465440146636808),(731,139104396026076),(735,1711436585125765173),(741,67101729398243836627697809),(744,3837107434709196111889),(760,139102583947288),(763,1026938368556441637),(768,1148555905367113890),(770,13134536697924198768681),(776,35062575402969442786942995),(778,1148538315798208669),(781,10920981453922841731110),(783,32039855025580842439712786),(785,1153061708312854625),(787,139102583947304),(788,77380587593326032367927453),(790,175930383654953),(794,5152326322786561964697823422324872),(795,572017632124321840),(797,1589824000480419869),(799,6247244631740855176926266120110086),(803,77077839562028819506577558),(807,140203907621023),(808,1720444885033213983),(810,1387190602873348132),(811,1017931177758515355),(814,9445746396065931976861),(820,31433842382078812268707848),(821,31435797858561011438977065),(822,3579060206899621445640),(823,111230030850568061308371024),(824,563017029335293981),(825,8707894651365021622478),(826,4612194980714644938793),(827,1823994134176776196),(829,1842008532686258180),(830,8389107736),(831,15973531839),(832,14094316844858378993774),(834,3394583752915957235732),(835,3547445),(838,4686036011753104908319),(839,1751958533056086060),(840,6161721453767913840660),(841,14352044320389790793794),(843,3252501),(844,6936696433976968110220),(846,11843025890646184722440),(847,140204712763580),(850,309521886338974361763887595540),(852,3514649),(853,3547417),(854,32039855025575894637199399),(855,945824577910340334819348168748),(856,4612194980717128286268),(857,115465034364026844130983967),(860,132506520838351),(864,11363757328497979400217),(868,17181712599),(871,3547433),(873,2515298597341762042045660530229276),(875,14942340130748496445506),(876,3579060201952221798408),(877,1842030525603495980),(881,28186214448),(884,7748752016770491319466175593431084),(885,3910993503941611020297),(886,8191327264454925869188),(892,3547457),(893,126034501659974902867107860),(898,1337626268631859208),(899,562997787881807901),(901,1013430327178879126),(902,80273342496808),(904,1026900988382969956),(906,1134987379439861884),(907,59543433993680521085132829),(908,9298149895788083519636),(909,208915598884971),(912,3481897),(914,3481957),(916,990910679572783251),(918,3449175),(920,11843318662559812943920),(921,1153060608063275196),(922,11363757363134139375652),(923,968382232652865668),(925,80273342496792),(930,10920981424784978264089),(931,1008886589873487968),(933,104465551319175),(935,3449189),(936,8117504253864033755205),(940,131402243891334),(944,1008926177124515936),(951,3481969),(955,17114833112),(957,2535603289261842429467074712936489),(959,126034354072493372836585513),(961,1787965337627672585),(967,1531279404348096532),(968,419247152002633912475140212974032112369668),(977,15369552038),(986,180326685499433),(991,562996686222655517),(997,119860593524760),(1002,15973761175),(1003,9335083949870743650436),(1006,235860210229340),(1007,11843278096073809510436),(1012,4686035992507154948113),(1016,118761685950599),(1020,4612235513113774637133),(1029,8301958157414907936913),(1034,14020097521898996146236),(1035,28454666288),(1037,9408974517204422500559),(1039,15384967400829514850324),(1040,97868280225942),(1043,15385147558010427047996),(1048,34155733464315227883773977),(1049,940942028867007175288410374204),(1051,5111763974927156791759565879345288),(1054,626470505776331263500281348241),(1057,3969690553638714945877731433676775144420655140),(1063,1139548710608666786),(1083,972895731105456151),(1090,12101573076292473487368),(1097,981901280825409620),(1103,129757741858957),(1120,11363649245956354228265),(1128,11074084998),(1135,3416421),(1136,9663881225),(1138,122060220833942),(1139,12618009843414641926169),(1141,4612154417530397818888),(1142,3383639),(1144,3416445),(1145,209464549187676),(1148,37783433354950489835978772),(1149,10920927384338228887560),(1153,67103463518288104782012566),(1156,4169419053360532889620),(1159,3383679),(1163,1139532216055480348),(1165,277332120402534598015944507438),(1166,343040685466027991641699281211697637982344),(1170,3449141),(1171,3416405),(1172,17114636495),(1173,3514721),(1176,11843332145867213127716),(1177,137454323122354),(1178,3449173),(1181,3394583752915957219336),(1182,2892085),(1184,3137857),(1185,3726683702385613021204),(1188,262470492037476332793191841836),(1193,3416373),(1194,10367592619970448998420),(1196,16980386007),(1197,15089945617330315075628),(1198,37783433390982036238073916),(1200,14093884498193632993367),(1201,3514709),(1203,1030001779834429645858621652999),(1204,6003850754157854623380473691291652),(1206,4169401048307872243732),(1208,1819512527466643500),(1209,118761685827731),(1210,140204713058466),(1213,3121461),(1215,62870636653085369849487502),(1218,4169419057209629024276),(1220,132506520772806),(1222,116562259910788),(1225,15839568061),(1226,10957888430329154650148),(1228,2629929),(1229,15973785775),(1231,153934379556886),(1232,175929444237353),(1235,137454121795751),(1241,3449161),(1242,3837359668177857445896),(1243,4169432588352093732872),(1244,3837359668177857462280),(1248,9664012297),(1252,9298240002969432588484),(1253,4612100396326377136148),(1254,3449129),(1256,572010482547023901),(1257,572025878662783007),(1260,15385147574505182036028),(1262,76171182104325592368906373),(1265,11363649242107862130708),(1268,1069618581506773910340428619824),(1270,4612235521360111583261),(1274,1106912743459423043588),(1275,137454121795771),(1278,1017933926738911410),(1281,14020097521899197399100),(1282,3657466509564609364549745593785629328673931268),(1285,193521630584924),(1286,4612235519711582265385),(1287,9445818464105330745517),(1288,4169419053360532922388),(1289,1153054011731607725),(1291,17181630677),(1292,77380550699847784177729740),(1294,563017030878797872),(1295,1531279404817883218),(1298,15167725703),(1299,1153061708313157822),(1300,1261037034399662085),(1304,1261055727171215367),(1305,12101532540045590077457),(1306,51682885181447),(1307,3579091736498750930966),(1308,72541378852461533119168537),(1309,3514697),(1311,85767611424789),(1315,131951059410985),(1317,1787965337157812228),(1323,32039855016569794759639046),(1325,563000536660877337),(1327,75868175800576053846638739),(1329,14130737436900431904790),(1330,12101519014403300991001),(1332,228701170245652),(1340,1130522268155822230),(1341,4686035992509906411542),(1344,563003285439946777),(1345,563000536660770841),(1349,131953275027621),(1351,131956697014313),(1352,131951059673112),(1353,14610298737421724516418),(1354,9445872508950126370961),(1355,68010120971497080356036754),(1360,3481929),(1361,1139536614974136484),(1362,141295700902000),(1371,169876224376840),(1377,1585336894333083733),(1382,314471832406347153318309511188),(1385,1153060606586691772),(1387,3449113),(1388,176473294143496),(1398,257522057164172478927826354196),(1400,1711506404651393084),(1401,1711436585662906427),(1410,107598678058756989990314020),(1413,881519697723429898089327763533),(1416,17114734818),(1421,108312969494662),(1422,175930249535519),(1424,10920940888539839766533),(1425,1026940575633997924),(1428,31433842382078812268691464),(1429,140203907399846),(1433,1720444884563640379),(1435,72845418376549429549342860),(1436,1085485721589112977),(1437,2271899778577775274351287710793772),(1442,16175087791),(1449,8412688192243149996164),(1453,279245718563225617),(1458,1026940575633998021),(1459,68916815471344631917691028),(1460,140203907596385),(1461,4612235521360849780796),(1462,122408425186410819356295234),(1463,119688342092277903713206338),(1465,132505581248678),(1467,120960709206164),(1469,140204713017532),(1473,3579091732646768836616),(1474,972895731106103431),(1476,1080983771162443888),(1483,8191327264454925795460),(1484,14093884498194169970782),(1487,572017632124207135),(1489,17114734808),(1490,1144046262788169902),(1493,17114710242),(1498,940942028867029693286547226677),(1500,14130777986341454708796),(1503,990912328840544404),(1505,15973761121),(1509,15839568068),(1511,14093884498192559169598),(1513,15369552007),(1516,14093884491595489370191),(1518,8191322758106854899809),(1519,1531279404817883156),(1520,563012082606710825),(1521,990910679573217413),(1522,10330568523584068886553),(1528,1387155418031472669),(1529,125909249589380),(1530,1144031963700273247),(1532,1153061709118423247),(1533,9482775003198496850098),(1534,972895731106570390),(1535,77380144799411770892746909),(1536,2474746160557239841457292339200020),(1537,1139528917520195732),(1539,17114603736),(1540,16175079640),(1543,16175079639),(1546,986407079945396372),(1547,9335178518314481852525),(1550,15369535652),(1551,15385107008019447037972),(1552,68010268680583500598075549),(1555,13577312605488242360361),(1557,16980517080),(1561,999919528296767638),(1562,125908242956420),(1565,1139532215585316888),(1568,1351821),(1569,175930249560117),(1571,1144046262788145329),(1573,17181712597),(1575,129757741858988),(1580,1013429776952729733),(1583,4612235521360111845405),(1588,1022438075987951764),(1589,1261055726500126728),(1590,122406949266701350246432772),(1591,1139548159779242141),(1592,193520556818509),(1593,16980386005),(1594,139104396026068),(1595,3579091732647842619412),(1596,175930383761439),(1597,119311306506264),(1599,122060287959187),(1601,7822122094977765023765),(1602,419247151880939454853230208444748456411142),(1603,940927526516508338545509236756),(1605,119687567288493311217205314),(1606,1648379043718479921),(1608,15385039467769401614361),(1617,116561924366485),(1621,10920940892388331913241),(1624,10920940921525658525704),(1625,12987985065750416695304),(1628,15089828501747556081668),(1630,14647106646730057334788),(1633,12101532534548031938567),(1634,1819524075560099884),(1635,193528878342224),(1636,10330568516986596392967),(1638,945889557857643590370040889423),(1639,14020088513050675290157),(1640,89471357805394803795492870),(1641,6937316980619277223369842771656711),(1647,1387164214124453908),(1649,3910970977696532979718),(1651,10920940892388331790341),(1654,1387137825308483604),(1670,119860593524776),(1671,86867123093525),(1674,1819512527668027438),(1675,123151745458197),(1677,131948912222229),(1678,10469679125),(1679,125351037149205),(1681,1261055726500126740),(1684,105014904504479),(1694,1008893737839919200),(1696,115457101795695841719599151),(1699,115464222261428491102158895),(1702,4686035992509906411545),(1708,2150175607069896720337864199553028),(1712,1013431426018943123),(1713,1950106469487812616),(1716,76171182104325592301797508),(1718,15368511527),(1722,13577375657532561621039),(1723,1261055726097432583),(1725,2150158273491163044391430960373764),(1732,8892344070006422151300),(1734,508939744919584785),(1738,8892105353934249648278),(1751,1873550777609060432),(1761,9445818463007228575952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1465720 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2741a783751645 0x4fc0a081e30852 0xf444e40939052 0x12c09a8139064e) (w 0x2b6447816f02ca 0x11dc24080591151 0x594049813b015a 0x166447816f0096)) (q (w 0x2e0c45483a90269 0x25c04e805b0712 0x1f1c02c814503c6 0x122c04980b901b6) (w 0x5bc414809102ca 0x16607981190096 0x223c02dca810f8d 0x358459188a908fa))) (q (q (w 0x404381670852 0x58c04282951176 0x246414816f0232 0x1b5c662818b06cd) (w 0xfd46668bcf0c3e 0xed42f388ed121e 0x15943a883d68127 0x212c04987810e3a)) (q (w 0xed42f78a5b088a 0x227445e83410752 0x22a425784b5026a 0x36c44787c71502) (w 0x177c04881410172 0x21414a80011176 0x3cc0b381630916 0x5bc43c8829116a)))) (q (q (q (w 0x16408c80a30096 0x120403c408584f2 0x2c8c44787c71ac2 0x10a400080db010e) (w 0x51409f816702c6 0x46402c80850d32 0x169a02cc04b02de 0x17bc2458397050e)) (q (w 0x7c42b34079917a 0x11dc1d4835f01c2 0x5bc17c80791152 0x181c1e680590096) (w 0x163c6d740798b1a 0x11341ea88f9124e 0x22a444e89611a3e 0x122c03c81350272))) (q (q (w 0x21645e85ef0bca 0xbe403e80e104d5 0x24609a83ad08ee 0x21445c805b1152) (w 0xf3402c804b02de 0x5bc04840858c0e 0x183a048c0590096 0x244454844d050e)) (q (w 0x17bc30385e5079a 0x2274226833a8123 0x1e409a81391152 0x23c449580911172) (w 0x22f404287930f2e 0x2161cb843a80f3 0x9e40f981d70f21 0x1a1c0708149048e))))) (q (q (q (q (w 0xb9426a87490df2 0x20a445a808507ae 0x122c01b804b10f2 0xe5c24085e5079a) (w 0x12bc454816f0272 0x22ec68f803d113a 0x21602c871100f2 0x2461d5855906bd)) (q (w 0x120417c80851172 0x22ec01e889d0272 0x1e61e6804b00f2 0x2f6413c8a57103d) (w 0x1cf4070890f0292 0x347c1cb84d50e7e 0x22d424080911172 0x22f424580370096))) (q (q (w 0xf3417c83b9076e 0x164388816f0272 0xed444e84af1152 0x16c45d405980f2) (w 0x12bc454805900b7 0x16603c83b5113a 0x22a444e803d00b5 0xf602c84b50982)) (q (w 0x47a02ccb850695 0x45444b405b88de 0x168c0f04079914a 0x24600187ce810b) (w 0x30ca051c4a9049d 0xe0c0b140ad896e 0x3dc1a540cd82ce 0x11cc3f540e181fe)))) (q (q (q (w 0x451f8c8281eb 0x1c407c80cc81f7 0x2cdc04f8025026e 0xd9a012c3a5010e) (w 0xbb42b540cd876a 0x3fe27c8c1d0a1a 0x4562b2897b0491 0x1bda07fc19f01fd)) (q (w 0x2832064c9a10192 0xd46c441198bde 0x47e39882c6823b 0x1a1c396831d0495) (w 0x177c4b087990f2a 0x4ce0b787188257 0x31da09bc43518e9 0x18b402089490716))) (q (q (w 0x10413d84648083 0x1d2467685331586 0x1aa435589530dee 0x1bc067810f0d46) (w 0x2ccc31686da8083 0x243c37b823b19da 0x1aa41b2839112a6 0x43c63b86a30d42)) (q (w 0x4e624a85e700de 0x4ee3168d1508e1 0x243c4958c710475 0x4ec37786f7039e) (w 0x32c05e86770cf6 0x179c24a8a350272 0x10444b8417114a 0x1f3c09ec8c31106)))))) (q (q (q (q (q (w 0x15bc00085eb10a6 0x2c44467858d1786 0xf24452414389f2 0x1ca405c8b1b0272) (w 0x19cc1e0846b07d2 0x109402087ed112e 0x16342b7806f027a 0x233c46188830af6)) (q (w 0x142c28681891622 0x13e45e181430b3e 0x50e3e788530002 0x1fec62f83e3035d) (w 0x2ac07980b117ea 0x297c0a640ab81ee 0xbd40e683e507ba 0xd342f789d30156))) (q (q (w 0x227c01680351636 0x2c4428685af1326 0x21400085df0af6 0x52055c4f91786) (w 0x27f420e40b181d2 0x2c416982f30016 0x2ac2ab855503a6 0x2f0c2bd8b450996)) (q (w 0x2ae0008a8109f2 0xb40a3812b0fc5 0x14344c9889f0312 0x10e45b589ed0a7a) (w 0xf7419f89330bda 0xbec15083e507c6 0x2f4c02a8263083a 0x132c05581ad0792)))) (q (q (q (w 0x177c2bd8b110ade 0x2a0427c8bc3050e 0x222a055c5e90002 0x1e041e0890f12c2) (w 0x27f430185650bb2 0xb400581d30bde 0x2fcc044853d0aae 0x15bc0558bcb183a)) (q (w 0x2f0c2bd8b451622 0x2ae0008a8109f2 0x25c3f1816f0ff9 0x14409589d300ce) (w 0xd341d883c9144a 0x227c58d8189005a 0xbec285850d0b5e 0x9540e987a30aae))) (q (q (w 0x2ac11a823f047a 0x2c442b784cb0bd2 0x214143857b168a 0x454084f91786) (w 0x207420b827c80cf 0x19e0008a8100ce 0x142c28683e50e31 0x1e6c29e843d02de)) (q (w 0x1ec413a85650c1e 0x1e4c62f86f911e2 0x258424a87b30f32 0x1ee43e885ef13a6) (w 0x25e00082870bbe 0x2582055c14f0f82 0x2f0c2b787d11772 0xa1c2ef84f91622))))) (q (q (q (q (w 0x2472058c44d0002 0x14344c9889f11a2 0x12e43e540e989f2 0x3a42ab8555032e) (w 0x1ecc093879b02de 0x1ec43e189d30792 0x2142bd87b90fa2 0x2e406983cd0f6e)) (q (w 0x4143844d1396 0x15bc58880ab0162 0x50c27c8bc300ce 0x1bb42de868080cf) (w 0x258434387c30496 0x164c50187930f1a 0x274c3d982870bbe 0x1f0c1078248810b))) (q (q (w 0x2c6c1f483c90172 0x1ec433981310782 0x10f422684550f82 0x1f444e987b3010a) (w 0xa1c2ef87bd0f92 0xd40c481810002 0x2cea042c4f90a1a 0x2bc430684d506c6)) (q (w 0x110422888f11256 0x29c3c98797059a 0x177c4b084950256 0x2e41c740b18bde) (w 0x10943f1846b07d2 0x211c33983c100de 0x3a628681891116 0x103407bc4330345)))) (q (q (q (w 0x2c6c11f83c71266 0x2c407483c90e6e 0x7540428a81005a 0x6040c480350396) (w 0x167c285850d189e 0x50c14380670bd6 0x13ec2c68b110af6 0x13e45e1856f0002)) (q (w 0xe5c113811e805b 0x19e1798845112a 0x21663f814d1115 0x2c64518063108d) (w 0x682074c4f90792 0x13e422189dd05e6 0x1bd43b781c2824f 0x211444a82271342))) (q (q (w 0x214074834b024e 0x2f0c31e86410ade 0xb42f5866709f2 0x454082870996) (w 0x21140318894810b 0x2a0401681270287 0x2a040a1414b8002 0x2f464241438002)) (q (w 0x18543ec415f849a 0x239c50587f508aa 0x1b7c37388ed1256 0x13ec031884102be) (w 0x30520afc2870bbe 0x201430a816d00a6 0x57c428806f0db2 0xbec1818263046a))))))) (q (q (q (q (q (q (w 0x6b45e9805100aa 0x5340ea834b006e 0x2140a5814301fe 0x18f432186410002) (w 0x199c49484f91786 0x146265802d0bd6 0x2f4c07482fb1061 0x214c01688cb0002)) (q (w 0x534093834a80a7 0x18c429408589f2 0xb402888cb0287 0x1dac1e7882680a3) (w 0x89c14381c31396 0x2140a5c7c1089a 0x2f0c31e80010ade 0x132c2f5866709f2))) (q (q (w 0x1ee43e7802d0f9a 0x26cc18f416180a2 0xc2c0b1c76d05b6 0xc0c1cb852b0386) (w 0x145e9814b05f6 0x1ee41138161001a 0x24a402887cd0f9e 0x132c00085eb0cce)) (q (w 0xb427c8bc30ade 0x309c0b189c880a3 0x94c1cb852b066a 0xf343e680ab0f72) (w 0xb427c8bc30ade 0xbec184800d00a2 0x144265841d17a6 0x24a418687ca8157)))) (q (q (q (w 0x1f0c0a680970bfe 0x132c055834b083a 0xb427c8bc30ade 0x5204bc7cf00a2) (w 0x15fc2ff8929061a 0x72c0e484f9029a 0x17a4040401581fe 0x28e2055c2b90976)) (q (w 0x8d4055805302be 0x162c1298335051e 0x2f4c18480e905f6 0x75400a834b006e) (w 0x25c20e80ff0392 0x13e45e184cb0002 0x313a029c051005a 0x19145ee40978ad6))) (q (q (w 0x35a4198853b0c8e 0x8fc1e3832d0bb2 0x105c1e480e10696 0xb427c8bc300a6) (w 0x17a4326405380a2 0x180415883ff01d3 0x3fe27c8107003e 0x57e4658a811129)) (q (w 0x2a0450e85ef1131 0x8a40af80210286 0x311c10982fb0136 0x105c07f853b02fe) (w 0xd7402880091786 0x13e4265833106a2 0x2f2c2b1853d005a 0x14c1788c1d0052))))) (q (q (q (q (w 0x170c49841618002 0x177c1438a1d058e 0xa1c08f41638286 0x840b187cf1522) (w 0x62429e8bc30ade 0xbc45e58001183a 0x58e029802d09f2 0x2704523869d04e9)) (q (w 0x232c42887ab050e 0x460e818902c6 0xe7428f82f1034e 0xb427c80050662) (w 0x3a20b1c05302c2 0x28404d820d02b6 0x18041588a8b02c6 0xe7428f817f0356))) (q (q (w 0x30742b1802902c2 0xd7417883511796 0x2426584f90662 0x14c0028051005a) (w 0x2c055853a80a3 0x13e45e183850eb2 0xddc1d740e9800a 0x56c074809a82b7)) (q (w 0x3a626584f91786 0x1ee20adc15f0f99 0x19a0a5c7cf0296 0x52c0a182871502) (w 0x27745e1856f02b6 0x272458d850d0a7a 0x1c01684f900a2 0xb60008053000a)))) (q (q (q (w 0x1892028c107003d 0x24ac08f8279198e 0xe5c029c5990ee6 0x2a2c010c0e90042) (w 0x307429e8c410052 0x1f5c5e1856f1796 0x82033c4f9005a 0x1434551853d0466)) (q (w 0x19c58d802b005e 0x1f5c2f485cf078e 0xcc40f383810826 0x147c0bf81ab04ba) (w 0xf240168bc30ade 0x10bc077402189f2 0x1612015c16d04c2 0x89c42a87f50556))) (q (q (w 0x100c015839700a6 0x1fd2015c5fb0bd2 0x1664113885506de 0x1cf43a1890f0ede) (w 0x484245839709aa 0x124412b802b1866 0x14f42af87d70016 0x2cc0e48213189e)) (q (w 0x8418285190b16 0xb427c8bc30ade 0x189c03185f08043 0x15840f48b7a8057) (w 0xbe3bb80ff1546 0xccc27c802b0042 0x13e40174021805a 0x104428402b8666)))))) (q (q (q (q (q (w 0x79a017c00110fe 0xbc466405384ba 0x228c3e688950056 0xb400181790042) (w 0x534221834a8043 0x72462786170c3a 0xf241df81a50a76 0xae27c8417142e)) (q (w 0xb400180b10f85 0xbc200802a805f 0xb427c8bc30042 0x24ca010c02d026e) (w 0xf2458d823f078e 0x974207402b89f2 0xcc40028582805b 0x30744e481ed033e))) (q (q (w 0x1e1a017c4f91796 0x89c2b2852b0252 0x1f1445885ef00c7 0x10644598849115e) (w 0x32ac2e1899480cf 0x14ac143822700c6 0x1832031c0010bbe 0x2c62f7824912f6)) (q (w 0x22544668d1b050e 0x2c2059c0010bbe 0x6fa058c287019e 0x4643e8406380c6) (w 0x6640df80b300c6 0x30740c481ed033e 0x18e0008bcb0a7a 0x1ee442280b110a9)))) (q (q (q (w 0x199c0df85df00c6 0x14f400080670bd6 0x7b40cf81990312 0x1e92031cc1d1796) (w 0x14ac04d806780d6 0x1f144468351019e 0x84c4ac8849115e 0x27dc0e982091336)) (q (w 0x157c00585fb078a 0x3104000800909f2 0x7b40cf80290332 0xc1417d8c1d1796) (w 0x175c204826280d7 0x41c00f82b10362 0x13e403580630c56 0x2f2c60e81ed0012))) (q (q (w 0x190412e8410803f 0x146c28f80ff0bd6 0x14ac2e8406389f2 0x1f1444687a5019e) (w 0x14c20c8849115e 0x5fc5d283850136 0x146c0d58a8b00c6 0x664014801f0a3e)) (q (w 0x62462081ed033e 0x427c8bcb183a 0x72404b401f8012 0x2c5fd84910b16) (w 0x9743d183050812 0x38427c85eb04ae 0x89c067869080a7 0x22bc3e2888d0a3e))))) (q (q (q (q (w 0x18e20c84051092 0xbc403180530fa9 0x427c80e105e6 0x1c2c3334053803e) (w 0xbc400540638922 0x14ac2cb806680d7 0x1f1444684c9019e 0x68c3308849115e)) (q (w 0x17640f08c4f0396 0x26345cb83c706ae 0x1ac1a582f500e2 0x954031833f0222) (w 0x41e480090bd6 0x2eac28e8053003e 0x13e428d830505f6 0x14ac382874480c7))) (q (q (w 0x22bc3e2822700de 0xbec03184191092 0x13e428e851b034e 0x19ba031c01f05b6) (w 0xf4c14383b70da6 0x249c160881f07ae 0x33c2f288750e02 0x19e45788490a56)) (q (w 0xc8c17d86910a3d 0x14ac094876d00ce 0x223411380cf00de 0x105c42488af0f8a) (w 0x162a033c4f90832 0xac0e48a790c7a 0x17ac27c850d189e 0x122c5cf87fe8137)))) (q (q (q (w 0x2b461981211166 0x212445782270ec2 0x5fc0e4858a815b 0x2b43308c07012e) (w 0x17ac0f3809b06ae 0x14c031856f00ce 0xfc40bc801f05b6 0x7e010800109f2)) (q (w 0x287437885c3183d 0xa1c2ef82271342 0xf2c0038d6880a7 0xce4031c0850bb2) (w 0x14ec2bf8bd304aa 0x7240e5858b05be 0x17ac27c8661012e 0x226c001866680cf))) (q (q (w 0x19e1ab80668137 0x2b600080fb02ad 0x2f4c19880851ad1 0x72c2c5853b0afe) (w 0x143462780350392 0x13e404d866100ce 0x170c2b240678bd6 0x1e2c286824d0a7a)) (q (w 0x1c9c4b181890d0e 0x33c1da83d706ce 0x1b8a042c2870bbe 0x89c143852b0252) (w 0x212445787c50137 0x19c3bb865b1162 0xba033c5eb0002 0x49c19a83cb00a2)))))))) (q (q (q (q (q (q (q (w 0x1c00484f91392 0x30745e581ed033e 0xc330889a80a3 0x2ce29687fa8163) (w 0x25c0e581a300c5 0x9541ce83310672 0x147428d8bab035a 0x17ac058805100ce)) (q (w 0x68c4d3405189f2 0x25c00381cb0796 0xbc198833905ea 0x6b428d841b0a6a) (w 0x68a031c4f90a3a 0xf7404b89330396 0x25401783310672 0x199c12a841d09f2))) (q (q (w 0x6b428d805100c6 0x14d2031c4f90a3a 0x954499406786fa 0x72c003857f0796) (w 0xcc419c80971ad2 0x13e428f817f0356 0xd5c04b40958836 0x2542c581c9189e)) (q (w 0x2872017c4f9005e 0x162c0e48c4f0a7a 0x2124113800109f2 0x10fc45985ef115e) (w 0x22341ee85d8812b 0xb6c0e580850afe 0x95419889c9012e 0x25428f817f0356)))) (q (q (q (w 0x13e4031802f0f8a 0xbe000843f00a2 0xbb44ee80150695 0x13e416d8085111a) (w 0x165200ac43f0002 0x14f429581290eda 0x15bc5e980151796 0x564578849044e)) (q (w 0x7b40cf80050739 0x18e4948bcb183a 0xc8c3ff8d630e11 0xcfc037852b0156) (w 0xbec03182db083a 0x212445787c5002a 0xbc5d5892900a2 0xcd4181401589f2))) (q (q (w 0x19c00680051ad2 0x106c27c8bab1252 0x18e2538080801b 0x1e82040c00b1ad1) (w 0x161c06780fb02ea 0x1b343548a3b021e 0x4037852b036e 0x346c14380cc812b)) (q (w 0x211204bc001112a 0x2560008095010a 0x14ac11387df1341 0x25c04a87b90cfa) (w 0xd541a6818909e2 0x158c285850d05b6 0x106c004864d0c02 0x1c1c3d840958cb6))))) (q (q (q (q (w 0x238405640978f82 0xd5c2868189012e 0x2bc61a80990282 0x2d41e580070aba) (w 0x137c25a85d90116 0x25426e84d90c8a 0x964031808106ba 0x147c5e981a704aa)) (q (w 0x5420d865b001a 0xbc4948bab020e 0x10fc00f805109f2 0xc8a006c0010042) (w 0x1b1c38085b51ada 0x211c295806f0a6e 0x26c3e140159146 0x400688a3108e))) (q (q (w 0x36010843f003e 0x5242fd85fd152d 0x11e46378007028e 0x2b4c3f18ca305ea) (w 0x44400a8279050a 0x307200ac88b05b6 0x1bc295801503a2 0x89c20d888b019e)) (q (w 0x228c42387c31136 0x14400680030162 0x360108001003e 0x30ac2db842718e9) (w 0x1f9200ac4f90aa6 0x6241d884250266 0x16a42868dc30af6 0x1bc00084f903c2)))) (q (q (q (w 0x2dc169401f9092 0x365411e8273035a 0x7a017cb4503a6 0x34f401785570bd2) (w 0xf941f183dd05e6 0x14b43ff882505da 0x1f1427c8b111166 0x10fc20b889b050e)) (q (w 0x7e20d8001002a 0x5bc13588370631 0x1f9437c82750f4a 0xa42b284250f1a) (w 0x155c0c48c410062 0x2f2c60e8bf30a7a 0x14b403787ff003e 0x226c45982870bde))) (q (q (w 0x106c20b88490f8a 0x10fc27c8b110002 0x345c124401f802a 0x17bc2b2878d0d0e) (w 0x4459888d050e 0x1f4406788988053 0x1e04476890f0d66 0x9242e185c90aca)) (q (w 0xbe14385df0496 0x1aa432884a30fa1 0x14636f86e7121e 0x1b7c028890f0ae9) (w 0x17bc346402f805e 0x452017c02f114e 0x1fec68780518bde 0x4143802f1012)))))) (q (q (q (q (q (w 0x2c1bf8988805f 0xad2031c46706d6 0xa7424480818c06 0x13e427284d900c6) (w 0x1fbc68e805080c7 0x9aa028c001050e 0xa6422c408b82e2 0x1092028c00100a2)) (q (w 0x1f843e0884500de 0xa7415a85ed00a2 0xbc69480630116 0xc40e980290832) (w 0x155c0c081891882 0x30745f980890a7a 0x2d1458880011796 0x7c00a843f09f2))) (q (q (w 0x143408e8dc28053 0x13a42d08056805f 0xc6332841909c6 0x147c00582590101) (w 0x15c0c3829d0702 0x1427c826b09e2 0x222c059889880a3 0x1a8c470810e80af)) (q (w 0x1e6a031c0cf103e 0x1f0c3e887b30fd2 0x5d402b80630f72 0x413c829d02e2) (w 0x16b410b8a1c80af 0x17b4301806b0af6 0x14d43d140638002 0x9dc1e582590672)))) (q (q (q (w 0x14402b80631266 0x44416d80151622 0x1c11e8ca30a7a 0xc42aa82f5000a) (w 0xbc2ab81d30cae 0x106413e8b450cca 0x180c2c4403189f2 0x27dc136813e80a3)) (q (w 0x139402883cb0912 0x8f400386570062 0x15540e98ca305ea 0x44413e802f0aae) (w 0x13e45a284190cca 0x207c534402f802a 0x223414387c51a2e 0xa416d802f1092))) (q (q (w 0x5421f8001003e 0x1cdc07b8b96803f 0x142c28680350056 0x13e458881cb0aae) (w 0x8f44fe87608053 0xa462781d30aaa 0x5427c8b450d72 0xa600f8c09104a)) (q (w 0x9dc21885cb0539 0x34a4092860313ee 0x110c32b402b847a 0xdfc091816d0e8e) (w 0x1e94015876106f6 0x1e3412e86f904ea 0x159428e851b0e96 0x14f42aa859f047a))))) (q (q (q (q (w 0x2d1462781d31a52 0xa1c424882509f2 0x83c32a402b8002 0x14741e0856f07d2) (w 0x6b45e983090022 0x10943f287290e8e 0x21444682ed00de 0x143416d8189006a)) (q (w 0xac0ea85570a16 0x22ac43a85eb0bbe 0x14b43ff85ef1092 0x22cc3e280291136) (w 0x10fc14384f91622 0x7c6048001002a 0x8d41ef85d88023 0x624042824b111a))) (q (q (w 0x10b4285850d05b6 0x1e3434381cb0aae 0x177c459843d1406 0x92015c43f050e) (w 0x1443b0848702de 0x34a42aa85a5047a 0x1e940158c4f03a6 0x280c3c686f904ea)) (q (w 0x14b43ff8011087a 0x22cc14380291136 0x30243e288251092 0x10fc2ef801f0bd6) (w 0x345888b45002a 0x36010800109f2 0x22f440083b51a99 0xed453d4011913a)))) (q (q (q (w 0x7e14386b0802b 0x32c05e8cbd001d 0x44c3808884801f 0x149403282e70196) (w 0x965b681b48043 0x33142dd85c11a81 0x14dc66f878f1a2a 0x1bc44878953124e)) (q (w 0x112c0128b6d0dde 0xb8c1cb85e107b2 0x1e3c1dc8676804b 0x19437c8927036a) (w 0x26d43a4873f00be 0xe5c292802509aa 0x35dc31f402585c6 0xae3a184d48053))) (q (q (w 0x258c392878b1065 0x2f843dc402f8e46 0xc600687c70f76 0x177c2e485c10d49) (w 0xbc3c74035850e 0xd429f852505c6 0xbe29f8287019e 0x1fd42568c7910a9)) (q (w 0xa201ac47501be 0x14fc14385251aea 0x1465f08841109a 0x215419b8d230fe9) (w 0x1dbc01a884700a2 0x1e2437c86ab0d0e 0x2f8414380090f1a 0x301c42a405188e6))))))) (q (q (q (q (q (q (w 0x2f841438051102a 0xea45b240518836 0x31b466240578746 0x13b42458bcf07f2) (w 0x14942a8819500ae 0x179c16d8841109a 0x1d3c3c0890f11da 0x1be40c1879d0f0e)) (q (w 0x2f8414388150f1a 0x17bc34687f502e2 0xecc1e080ed10aa 0x2ddc1f483ef108e) (w 0x14405c80cb017a 0xbc422841b08e6 0x2892017c53f17c2 0x1e9c3a5812f0baa))) (q (q (w 0x122c1538d8d0542 0x5c419b8c21117a 0x11cc20d8729002e 0x3ac5c2889c80a3) (w 0x1bcc56b810501c6 0xd6402888011342 0xbdc00b80b9069a 0x177c1648be307d2)) (q (w 0x11cc20d8729044e 0x147200bc28700de 0x20841578a250c6a 0x175c0d680f90e96) (w 0x4d427640518ba6 0x1c4406e805b18b2 0x11cc20d872900a2 0xa6a028c33702e2)))) (q (q (q (w 0x2e44d983ef05b6 0x60c6c6839b0de6 0xf0402887a680af 0x22740a8880100ae) (w 0x11cc0378017077e 0x268200bc2870836 0xa1c028c06f15b2 0x212c00b888f019e)) (q (w 0x4018800d005e 0xbe10e8028802f 0xefc01a835b07c1 0x145c10e8029108e) (w 0x106c37c86ab0d0e 0xa440638841109a 0x211c3548be4806b 0x13841df86e70fea))) (q (q (w 0x10f442a83e7049a 0x205416d85c30bda 0x1e345da85650ad2 0x177c29280350eaa) (w 0xa44063853f0836 0x227201ac84b0fb2 0x2e6440084a108ea 0x7fc05d85710556)) (q (w 0x321c2de82370892 0x243c4a988f1049a 0x1bbc37885470a8a 0x89c2f7851700a6) (w 0x21e445a8c07117a 0x177c06382910cea 0x1f9a029c41b0002 0x4029805797c2))))) (q (q (q (q (w 0xc4004800d006a 0x2112018c001002e 0x1efc447403581a6 0xd601a8be1044e) (w 0xc401a80570fb1 0x5e00680170002 0x22742f880131115 0xc36480318c4e)) (q (w 0x6fc330800d0002 0x5c0df8c73002e 0x4c6398894802f 0xd600088b90f9a) (w 0x22e400080130f99 0x1b02029c89510a2 0x280c3f5878d0d0e 0x15e143843d08e6))) (q (q (w 0x280c00d8b0508b9 0x1c943c68ccd1962 0x1a1c476890f0e42 0x6e2f386df0dca) (w 0x259c0fa8cb1022d 0xfbc16d877f0d8e 0x92405c80cb017a 0x23342f3801b0e6a)) (q (w 0x6442f188bf10fe 0x14e41d98287079a 0x6e03783bf1146 0x16e0c8895302f5) (w 0x6c63584e11009 0x16c35187cd00de 0x173c143841b0996 0x1f3200dc3bf1146)))) (q (q (q (w 0x2e2410d88cd00ae 0x178c1e0801b08de 0x10f42bb401b8322 0x20c038406380b6) (w 0xd341ac809d0142 0x2f8c40282f702e6 0x178c02b8c7907ce 0x156c37882870836)) (q (w 0x1f343638cab042e 0x214454788b90322 0x2a3c00d80ed119a 0x214401a81bf00a6) (w 0x3d200dc8b90002 0x6c4a9805b0d82 0x106c1438a8f0f9a 0x64401a81bf00a6))) (q (q (w 0x5c42888b90002 0x11040344017801a 0x17bc05381c50ff2 0x864231401b892a) (w 0x125c58e82c7043e 0xcbc007805c806b 0x31c4220838b1526 0x28a46ac84d109aa)) (q (w 0x12c2007ca311966 0x1b94392844d0406 0x162029c6e712c6 0xc545f1805781c2) (w 0x4c44a405988fe 0x16e3e680011172 0x1a8c02ec0e3133d 0x232c143806317fa)))))) (q (q (q (q (q (w 0x14e43f5847f0632 0x22e45f18a8f00de 0x1faa034c3bf082e 0x2d4c03780db0a72) (w 0x105c1df806900ae 0x1cfc00740699172 0x1bc03186a30e02 0x178c0c884470a52)) (q (w 0x1ae33f8622801f 0x7d465585c71085 0x1cd44608441017e 0x237c2bb89b3139a) (w 0x178c37886f312a6 0x71a040c06f0322 0x2b5c49285b10e6a 0x28a46bd4085917e))) (q (q (w 0x2a8435480bf133e 0x1b94373844108a2 0xd40e3873515e6 0x86404287870e82) (w 0x6c04082c71886 0xa1c547806f11d6 0x1a445180c51196 0x178c0c887cd00b6)) (q (w 0x21fc45f88510002 0x5c00688b9115e 0x13541f984da8037 0xe5c03788311256) (w 0xa1c4d0889d0dee 0xfcc015405b97c2 0x1bc41884ff0cd2 0x22ec4528191072e)))) (q (q (q (w 0x305a015c05b044e 0xfb42ce82790b9e 0xb6c3ba847f1342 0x4b405c83210dea) (w 0x1bc0c284ff052e 0x17dc018889d072e 0x4113802b0006 0xae0068a8f0036)) (q (w 0x1f1c3e18be10121 0x400d800d0056 0x16e05f8a048057 0x1cd440a845f0559) (w 0x23c41638c4318d6 0x1c0437c86ab0d0e 0x178c223805b0e12 0x8414383970a4a))) (q (q (w 0x1a600f84410a7e 0x31ac40a85bf0559 0x1aac47882c71886 0xa1c38487010df2) (w 0x255408240858a7e 0x16c0738239017a 0x178c0348195010a 0x8414383970a4a)) (q (w 0x16e00f84410a7e 0x16fc2ce895b0365 0x1aac478876f0e92 0x2a4a034c6a30d4e) (w 0x2f4081878302aa 0x1a1c01782c6810b 0x32e40d987490df2 0x14fc01082870212))))) (q (q (q (q (w 0x1a44a98cde8043 0x16c04280210d46 0x14fc00f815d0882 0xe5c0628853050e) (w 0x1ee442385e30a4a 0xac42688411096 0x7e000801b001a 0xb1430d86eb0375)) (q (w 0x64437886c71342 0x1f02010c2270a4e 0x30c015c7b11806 0xaa017c0b90182) (w 0xae05c80d101aa 0x1f041218717031d 0xb8c335405b8172 0x18da034c2270a4e))) (q (q (w 0x1f44662857316de 0x1ef429e854116f6 0x2141718506810b 0x1a413c82831a2a) (w 0x1ef433b8a4b00b6 0x89c29381910bc6 0x2f843e7802b005e 0x63c17187c08057)) (q (w 0xa5a017c0b905b6 0x6443e3852700c2 0xac01787c7044e 0xfc40bc802111be) (w 0x343e38001003e 0x562015c7b90036 0x1f1c3e085270626 0x16e50887b0805f)))) (q (q (q (w 0xfc463d83bf00b1 0x1f3c015805b005e 0x1ee43e38be1044e 0x7c000801b001a) (w 0x2c1c085208057 0x103c205805704ba 0x2424000402f92e6 0x22f202dc02b0036)) (q (w 0x1a644788790082 0x2c8c042c4bd17f1 0xc6c34f862508da 0x16c03486530bf2) (w 0x5e40008009001a 0x16e015801f07e2 0x3432034c8410049 0x1a7c312846d010a))) (q (q (w 0x22632985f90636 0x2114044802510a9 0x3402d88411096 0x5e4000801b0012) (w 0x96015801f07e2 0x4b427f89e9102d 0x149c113839700de 0x33c447889900b7)) (q (w 0x11b404288928113 0x17e418d869f0c4a 0x33c42280890ca6 0x4004800d004a) (w 0x96015801b003e 0x1bec13c853d16f5 0x2162938021130a 0x223c3f382850191))))))))) (q (q (q (q (q (q (q (w 0x18ec5054085810a 0x21442287d9089e 0x5e4000801b001a 0x9407d801f07e2) (w 0x1a442a40858056 0x1f9a034c84b108a 0xa1402840898026 0x28443f040518112)) (q (w 0x2140348051111e 0x6c006802501f6 0x7c1f881790002 0xbec4b640258056) (w 0x274440080fd081e 0x41428985117a 0xc140174051877e 0xa241f3847b122e))) (q (q (w 0x278c2e3850505b6 0x149c010895311be 0x1443f385e30322 0x5e4000801b001a) (w 0x941df841707e2 0x1fba010c02b003e 0x8406387e700b6 0xac000801b001a)) (q (w 0xefc20b80588043 0xa84128870c805f 0x23426281f917c6 0x103c5fe8b850916) (w 0x27443fa80fd11ca 0x21542f18285018e 0x34010884b0fb2 0xbc1df84170002)))) (q (q (q (w 0x1004015801f004a 0x1f62010c01f004a 0x2f8c02b80db0086 0x961df841716ee) (w 0x9421e88f30ad1 0x214c540853f108a 0x21dc4db40259096 0x702021c06f05c2)) (q (w 0x2ddc06f80b90916 0xefc5478043087a 0x840128009082e 0x6c000801f0056) (w 0x2f8444b4009801a 0x4c45d4043911e 0x9400480431502 0x7c000801b001a))) (q (q (w 0x278a004c0210056 0x1714115401f956e 0x4c3e240219286 0xb6c0c7888c804b) (w 0x261433580b91a2e 0x226c11380010a4e 0x45f088b10006 0xbc009888c8057)) (q (w 0x226c01582850fca 0x45f088b10006 0x2445488490f8a 0x2600680170036) (w 0xeac2cb802700e1 0x1d845b3801780f6 0x2ce46ca88e5170a 0x85c0d380fd0242))))) (q (q (q (q (w 0x32ac0db87a50ffe 0x1bc4363827518f2 0x2094294806f00c6 0x22cc3e283bf0322) (w 0x285c27582871746 0x223420b8c2b0b1a 0x2400688a9004a 0x10fc14382748037)) (q (w 0x6ec39086f50006 0x14a40c8822500da 0xadc57640279152 0x147c35e823709ee) (w 0x330c17d8cd119c6 0x6dc0d381f514ca 0xae294819100de 0x42c66480e712d1))) (q (q (w 0xc64634851e805f 0x1d1c0398b37073a 0x2e405e8969006e 0xac16d82e7005e) (w 0x85c0d3816f0262 0x32ac0db8cb10ffe 0x1a8c363870118d6 0x14a40c888ab10ea)) (q (w 0x25fa015c06f1136 0x9ac3b0822f010e 0xbe0b7807300ea 0x4bc6ca81e5013d) (w 0x34f40d68083144a 0x1ffc0b7802f0e8e 0xf0429e88b30a5a 0xfb42b28b110786)))) (q (q (q (w 0xb6c2e180b918d2 0x1dfc4608249087a 0xac4a988f10b26 0x1e942948191104a) (w 0x10fc14387c5004e 0x22a4012888d0006 0x3400d889b0012 0x1d8405c8bbe805f)) (q (w 0xeac124843d05b6 0x254c2c9877f074a 0x10943f2802b005e 0x1f1421f806f050e) (w 0x1e94012888d0006 0x6c44d8529004e 0x3445481910012 0x286200dc0011092))) (q (q (w 0x9629a83310742 0x9e33880890f61 0xae44e80130f85 0x2ffc2458a631731) (w 0x17342e980a30016 0x148428f856f0af6 0x92005c5e702e2 0x1caa012c66500ce)) (q (w 0x61c1fd843d13b2 0x179c1da800b05f6 0x40401d81710056 0x17bc002800701c6) (w 0x312c000828704ba 0x303c00680090cca 0x303c004402f8012 0xdc013803a806f)))))) (q (q (q (q (q (w 0x42f78c4b001a 0xbe01780090cca 0xbc2ee85db111d 0x243328c4b001a) (w 0xc0158000805f 0xbc0df8c0f0076 0x243328c4b001a 0x312c6078626805f)) (q (w 0x2c3ec40378cca 0x211c0808671076a 0x342f58c0f004a 0x17bc002800701c6) (w 0x312c422825d0002 0xbc01b81bf0cca 0x2cac42a400b8012 0xdc2f5825d004a))) (q (q (w 0x140048665001a 0x4c3e8402f8016 0x945958037917a 0x97401d802b0006) (w 0x312c00685eb181e 0x1994000800b000a 0x2152002c02f0012 0x15e4513400b806e)) (q (w 0x96c01d800b1622 0x312c0068001181e 0x92017c0090cca 0x250c008402580aa) (w 0x14b201bc0cf0c56 0xdc42387f5050e 0x1f0c00a87b2806f 0xb643a58015806e)))) (q (q (q (w 0x181c012851f09ee 0x4017800501c6 0x17ac12e825b04ae 0x19946258c0f0076) (w 0xc2002c00d0012 0x52018c0010006 0x1428f80f309ee 0xec01881bf004a)) (q (w 0x3412e85eb181e 0x401780e31896 0x1600d80090cca 0x170c6a3864f0015) (w 0xa412687f50b7a 0x1a8c3c986871a46 0x139c64887270de2 0x211c42688411096))) (q (q (w 0x5614380cf0bca 0x2c8c24f8a0f0561 0x206c00985cd0c96 0x2c588857908d2) (w 0x243328001001a 0x2d41378144804b 0x1e9c01183ad00ee 0xa846948b5b03aa)) (q (w 0x10f42f78287019e 0x440b88a5b088a 0xbac3c940238c56 0x122c09a8b9900fa) (w 0x5c450984f10ade 0x127c09a89028053 0x24a017c171074e 0x159460087810472))))) (q (q (q (q (w 0xd7c4fb853d09ee 0x1c019826d0796 0x12c01e880b028a 0x6ac0e9811b009e) (w 0x122c25981351b2a 0xbc278865d0052 0x22d400881710046 0xa1c06785e510f2)) (q (w 0x9c2f3862b076a 0x115c222843d0bde 0x54015802514b6 0xc40df803b0002) (w 0x243328c4b000a 0x54009801b001a 0x3401d8031037e 0x6c33280011896))) (q (q (w 0x4c3fa40058012 0x6c6078004800f 0x303c2f840058012 0x33340bb823a8023) (w 0x179c66180d906ce 0x17bc60787c3076a 0x6443e487bd0b1a 0x1dfc3c9872b0e02)) (q (w 0x14a400881bf050e 0x1f1c00087c105c6 0x199462587b9001a 0x15b2008c0090036) (w 0x1734324864b09ba 0x19945d18b110af2 0x5400887d0802b 0x16004801b000a)))) (q (q (q (w 0x203441480131039 0x3400080050f6e 0x6c00486651896 0x1e1c3a78604800b) (w 0x5604781528023 0xa9431f893d08c5 0xa1c2ed81f90552 0x33140e78c428037)) (q (w 0x2f433d8677065e 0x17bc3fc801b0196 0x29c2208495146a 0x11a00dc5db050e) (w 0x7ec16b84d10ff2 0x17bc24a85e712c2 0x1e2c4958781121e 0x6e2ed801b199e))) (q (q (w 0x18b42318cb316d9 0x8e03788eb0276 0x96002808d0059 0x214c3e78013112d) (w 0x10f431440279176 0x27441558acd0fb2 0x203406785e5093a 0x113c31487d88053)) (q (w 0x1f62015c80d087a 0x8e42458bf1032e 0x1cfc54a80f109a2 0x19402f83890d0e) (w 0xf6439389270f3a 0x2f7c34284851276 0xfc401480070056 0x203417180cf0bca))))))) (q (q (q (q (q (q (w 0x1cca014c0131082 0xfc5668279087a 0x98c00382a1093a 0x175429084051042) (w 0xa45a2857d0356 0x4c40689750016 0x2a003c0cf0bca 0x20a442589750082)) (q (w 0xfc40bc800710f2 0x9e401f87b2800f 0x1eca014c625107a 0x2ce42dd85c10152) (w 0xa421e8c3b143e 0x28ec4b18a330f36 0x181405c8d1d0ea6 0x42e684f71286))) (q (q (w 0x82014c2e30a52 0x8617185290322 0x8468e8c3b0c51 0xa45e18b450af6) (w 0x1ee43e389750016 0x17ac00280070f6e 0x1e00680090002 0x2e23684811125)) (q (w 0x101401f88210ff5 0x1754399852104f2 0x11843148b450afa 0x1f743664021903a) (w 0x69c12e88fb0826 0xc145e185210ba6 0x8421e800b0af6 0x1bc44c85390fc2)))) (q (q (q (w 0x1f04447884512ea 0x140138007103a 0x2400085eb082e 0x1aac02e4007801a) (w 0x140c3fe87551b2a 0x188413c853d007e 0x2d1442784f70e66 0x11fc23086290392)) (q (w 0x1bc2f185390fc6 0x17dc45387c30a52 0xc4ba8847113a 0x240008005001a) (w 0x19ec585823a8007 0x32c46f890f1256 0x2ca436386c50d9a 0x178c0c884471956))) (q (q (w 0x12540248a350bce 0x31da005c06f0a52 0x16b43af8389056e 0x13dc0058217191a) (w 0x28d4024856f1786 0x42c68495027a 0x14a445288c31106 0x214c037800d1176)) (q (w 0x107413e80030f9e 0x2400385eb0996 0x1b644034021800a 0x129403582b905f6) (w 0x1bc01088cf0af2 0xc42987cf114a 0x132c003841d04fa 0xe00485eb000a))))) (q (q (q (q (w 0x2524231849b038d 0x11040fa8c430046 0x1bdc3a4873508a2 0x254c2bb87211542) (w 0x1a8c35386a90d56 0x1bc47582870bbe 0x7ac4b440078a52 0x86037852911f6)) (q (w 0x8c0fb80e5038d 0x1bd439a8c43058e 0x1c844a98a3b1256 0x267c01086c70d9a) (w 0xe3c05e80cb000e 0x9e294806f11d6 0x227443885f7050e 0x177c002800d108e))) (q (q (w 0xa60bc80010006 0x21b44228191004d 0x105c1438a81111e 0x17ac002800d0052) (w 0x5e400080030bbe 0x171c008860e804f 0xb8c02988c10b86 0x64422682870a52)) (q (w 0x9c3dc87c7029e 0x177c2f58005001a 0xc5a008c0010006 0x90c525896913ea) (w 0x1e1c01a874f0326 0x1b1c395873f12ce 0x177c2c9860f0de2 0x64412485290f7a)))) (q (q (q (w 0x17242e385c30b7a 0x9e14388c10472 0x1fc2b789b306e1 0x322c5e1838b017e) (w 0x1a5c63486930d1e 0x152c03082ff0d2a 0x140c12180d705b6 0x14a43de81930c0a)) (q (w 0x92405c85df0e6a 0x230411c85c70322 0x1154228843d050e 0x10741e680270882) (w 0x1f1c3e483f10996 0x17ac00887b9001a 0xa600280030002 0x2c8400e82190d59))) (q (q (w 0x28ec4b3824319ce 0x1d543a988df0d9e 0x114422a84410052 0x16f42e48239004e) (w 0x6443e482491182 0x14a40018001050e 0xf343dc800d0f8e 0xfc400284cb083a)) (q (w 0x2200ec5eb0022 0xe2013c0050956 0x351c66786af05fa 0x2f3c3068045054a) (w 0x1f442f784950bce 0x1e3401a87b3004e 0x243c550892b0de2 0x1b9437389530d0e)))))) (q (q (q (q (q (w 0x1634294801d0dbe 0x1ee43de80110bbe 0x143e4800d0f8e 0xc0048001050e) (w 0x1cfc3c986e8803b 0x32c18086768053 0x92438d89711292 0xa44a988f10e6a)) (q (w 0x6740e287f90882 0x177c143861112ba 0x6442f384950bde 0x52015c2cd0002) (w 0x23040de85c90656 0x14bc01489530e6a 0xac095819d0ff2 0x11040e285e70322))) (q (q (w 0x177c2f7828712ba 0x258200ac4950002 0x1b5c48d813b1282 0x114c09d4029838a) (w 0x73c1b28c77014a 0x1104014838b0cda 0x28d443c88b508a2 0x177c143801512ba)) (q (w 0x1bc24a85ef0002 0x6e00d884a802b 0x1634006884d1082 0xc008801d0bde) (w 0x5400480050002 0x24002858d001a 0xa600e80110006 0x71c36389530e69)))) (q (q (q (w 0x310c163802103ee 0x1c47580811452 0x644308806f0a52 0x215445e8887118e) (w 0xa1c00885df001a 0x7401480030002 0x14a44dc402b800a 0x200417d838900de)) (q (w 0x122c0358a130fea 0x15e425282b1004e 0xa41fb802b16d2 0x740048005001a) (w 0xbec1c48a36804f 0x1294158806b1426 0x3ac24b80090af2 0x1400e80270022))) (q (q (w 0x644003899e8053 0x215445e8887118e 0xc000800d0052 0x74013801101d6) (w 0x9c4e983f7000a 0xe00280010006 0x1442008c31917c5 0x14c3c3824b126a)) (q (w 0x414381910c1e 0x1429485dd089a 0x7454187b8803b 0x76002844d0bde) (w 0x1400e804d0f8d 0x1ed4010401d801a 0x64435186c70e02 0x24ac37a8022804f))))) (q (q (q (w 0x8436687211476 0x237c39a82d1000e 0x2f4065802712a6 0x1bc2948191071e) (w 0xca2010c2870bbe 0x257463b81f90882 0x122c0ea83410172 0x10346ca8b2316ce)) (q (w 0x3f4012812117fa 0x223c4008417077e 0xa1c01088791052 0x3400089d30bbe) (w 0x742f781790012 0x37416a4023800a 0x122c62f87d90262 0x484472840f16ce))) (q (q (w 0x2dcc4e987f501fa 0xefc01287f10002 0x212c42285db082e 0x240068023101a) (w 0x8e00e85ef000a 0x2d9c3cd822f002d 0x365413a88e50f96 0x1ecc37880fd0242)) (q (w 0x1eec5b989d300c6 0x1fc41df867d004a 0x53c3dc87c10a52 0x3401187b70f8e) (w 0x5e00e8009000a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,52),(1,256),(2,96),(3,46691668915619443778960721078902882329),(4,240),(5,1416249784221394860104821197916486787746045977),(6,229),(7,2408770422789261558507233556601688311562838041),(8,7969952822025702842501),(9,454910295165706265),(10,564539045921096644748103720985),(11,118206023835734),(13,2542457836846549040316076208501364436679065625),(15,30527332525343722908581896),(16,314474552821514207504747536409),(18,118761685926055),(19,125732011720937645415743492),(36,3837359668178327298056),(38,68725986992153),(49,8458299659199629899992081759641641),(60,138552828133500),(152,117108659953811),(156,172882053819105257271288357516956596903956),(157,14906410433264178602025),(171,4611924729000525725704),(188,876630),(222,4132570614954423861292),(238,1022576859976990930252071092228),(253,115457101809206639528173615),(292,1387141674136010772),(345,465525885967543575225663612805292474023940),(455,2213847999418284015624),(547,4280036467407671468051),(638,4686035998007800537158),(668,3726481016211514793992),(827,1823994134176776196),(835,3547445),(871,3547433),(906,1134987379439861884),(918,3449175),(925,80273342496792),(933,104465551319175),(957,2535603289261842429467074712936489),(959,126034354072493372836585513),(1016,118761685950599),(1120,11363649245956354228265),(1200,14093884498193632993367),(1204,6003850754157854623380473691291652),(1228,2629929),(1253,4612100396326377136148),(1257,572025878662783007),(1274,1106912743459423043588),(1306,51682885181447),(1344,563003285439946777),(1362,141295700902000),(1449,8412688192243149996164),(1465,132505581248678),(1505,15973761121),(1511,14093884498192559169598),(1521,990910679573217413),(1583,4612235521360111845405),(1641,6937316980619277223369842771656711),(1674,1819512527668027438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1465720 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x1f0c42380210001 0x140068017113a 0x36c38a401782f2 0x1fc45b9801116a6) (w 0x225c20b83bf004a 0x429c80130fda 0x1f3c00688bb00de 0x24001865f114a)) (q (w 0xc32f801710a6 0x8dc0de40138012 0x14a40248139003e 0x86410f849500de) (w 0xb6c68a877e802f 0x32c1f580270cee 0x2c10c80170172 0x28d429485d309ee))) (q (q (w 0x178c0c88447092a 0x25a44cc813a8017 0x15bc09c80cb0cee 0x178c223800b1786) (w 0x28d42f480010322 0x1f3c429806f0a52 0x22ec44188c300f2 0xc32f858d001a)) (q (w 0x4c24a83f10012 0x213400d400b800a 0x3400a88410bde 0x4c00580090b1a) (w 0x334c1594015800a 0x230412482e70b92 0x1b3c343877f0e5a 0x14a43cc87930f2a)))) (q (q (q (w 0x1dec0de40178322 0x2f8c008843d06c2 0x13dc3a585e90e76 0x15bc5e185d50ba6) (w 0x25840fd82a1054a 0x14a40988017179e 0xf343e387b30f62 0xc004858d001a)) (q (w 0x317c14389d30bce 0x17bc0028013092a 0x543dc800b0bbe 0x3544fa81dc8023) (w 0x183c4e582ff0f02 0x443e0844d09fa 0x242c680150f7a 0x274c2f78013092a))) (q (q (w 0x2c14385df000a 0x134002400b8002 0xc005858d154a 0x6440ab40118012) (w 0x215400080b900de 0x4444c83bf16a6 0x3445e858d154a 0x2400186590016)) (q (w 0x4143800e8023 0x22f42c68aa510aa 0x144638887001a 0x19640058011114e) (w 0x9a007c0090006 0x4341c78063014a 0x6440378529000e 0x2264007801910aa))))) (q (w 0x3445e80051502 0x414388c7110e 0x1964005858d154a 0x2c3e880090006) (w 0x17a400480030cb2 0x6 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h32 h36 h44 h64 h91 h92 h100 h115 h116 h122 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u90 := (R u124 (R u92 (R u91 Z1424 91) 92) 124)
  have u96 := (R u124 (R u92 (R u91 Z1427 91) 92) 124)
  have u84 := (R u124 (R u92 (R u91 Z1429 91) 92) 124)
  have u76 := (R u124 (R u92 (R u91 Z1430 91) 92) 124)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1465720 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3973,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1144 21),Z2198,(R u121 Z3144 121)⟩,⟨⟨(R Z323 u5 5),Z4096,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1507,Z2375,Z3333⟩,⟨(R Z560 u76 76),Z1783,Z2562,Z3653⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1998 101),Z2841,Z3873⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3998,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1195,(R u37 Z2278 37),(R Z3205 u122 122)⟩,⟨⟨Z405,Z4128,Z405,Z405⟩,Z1553,Z2399,Z3432⟩,⟨Z651,(R (R u36 Z1840 36) u44 44),(R (R (R u115 Z2645 115) u116 116) u123 123),Z3710⟩,⟨(R (R Z931 u84 84) u90 90),Z2045,Z2888,Z3907⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4020 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u121 Z1280 121),Z2332,Z3245⟩,⟨⟨Z465,Z4155,Z465,Z465⟩,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2427,Z3505⟩,⟨Z719,Z1905,Z2765,Z3760⟩,⟨(R u21 Z1046 21),(R u121 Z2096 121),(R u57 Z2924 57),(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R u36 Z151 36),(R Z4042 u90 90),(R u36 Z151 36),(R u36 Z151 36)⟩,(R u91 Z1381 91),Z2354,(R u124 Z3302 124)⟩,⟨(R (R Z509 u76 76) u90 90),(R u36 Z1725 36),Z2471,Z3564⟩,⟨Z770,Z1958,Z2797,Z3821⟩,⟨(R u85 Z1103 85),Z2152,(R u57 Z2954 57),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3980,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1159 85),Z2211,Z3178⟩,⟨⟨(R Z349 u69 69),Z4102,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u32 Z1514 32),Z2380,Z3340⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u115 Z1810 115),Z2577,Z3660⟩,⟨Z883,Z2011,Z2852,Z3877⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4002,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1201,(R u101 Z2304 101),(R Z3210 u122 122)⟩,⟨⟨Z429,Z4133,Z429,Z429⟩,(R u32 Z1562 32),Z2412,Z3437⟩,⟨Z671,(R u37 Z1874 37),(R u36 Z2663 36),Z3716⟩,⟨(R (R Z962 u27 27) u51 51),Z2052,(R Z2907 u116 116),Z3912⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4025 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1309 u28 28),Z2339,(R Z3258 u123 123)⟩,⟨⟨Z472,Z4161,Z472,Z472⟩,Z1659,Z2432,Z3510⟩,⟨Z723,(R u37 Z1911 37),Z2770,Z3764⟩,⟨(R u85 Z1060 85),(R u121 Z2109 121),(R u57 Z2928 57),(R Z3934 u76 76)⟩⟩,⟨⟨⟨Z158,(R Z4048 u90 90),Z158,Z158⟩,(R u85 Z1478 85),Z2361,Z3317⟩,⟨Z517,Z1729,Z2479,Z3570⟩,⟨Z774,(R u37 Z1970 37),Z2802,Z3826⟩,⟨(R u85 Z1107 85),(R Z2166 u122 122),(R u124 (R u92 Z3097 92) 124),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3984 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1170 85),(R Z2221 u123 123),(R Z3182 u64 64)⟩,⟨⟨Z391,Z4118,Z391,Z391⟩,Z1519,Z2386,Z3403⟩,⟨Z618,(R u36 Z1821 36),(R (R Z2593 u116 116) u122 122),Z3666⟩,⟨Z898,(R u36 Z2022 36),Z2863,Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4008,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1229 u84 84) u96 96),(R u101 Z2313 101),(R Z3232 u64 64)⟩,⟨⟨(R u65 Z443 65),Z4139,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1592 91),Z2416,Z3458⟩,⟨Z701,(R u101 Z1889 101),(R u37 (R u21 Z2719 21) 37),Z3722⟩,⟨Z1002,(R Z2059 u100 100),(R u57 Z2914 57),(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4030 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1314 u28 28),Z2343,(R Z3263 u123 123)⟩,⟨Z476,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3517⟩,⟨(R Z748 u16 16),(R u101 Z1934 101),Z2778,Z3780⟩,⟨(R u85 Z1066 85),(R Z2138 u44 44),(R u121 Z2941 121),(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4083,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,(R u85 Z1488 85),Z2367,Z3321⟩,⟨(R Z538 u27 27),Z1757,Z2485,Z3615⟩,⟨Z807,Z1983,Z2814,Z3830⟩,⟨(R u85 Z1112 85),Z2170,(R u57 Z3111 57),Z3961⟩⟩⟩,⟨⟨⟨⟨Z35,Z3992,Z35,Z35⟩,(R u32 Z1187 32),(R u124 Z2255 124),Z3187⟩,⟨⟨Z401,Z4123,Z401,Z401⟩,(R (R Z1547 u90 90) u96 96),Z2390,Z3417⟩,⟨Z645,(R u36 Z1828 36),(R u115 Z2639 115),Z3683⟩,⟨Z906,(R u36 Z2029 36),(R Z2883 u64 64),Z3886⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4014,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u57 Z1245 57),(R u101 Z2322 101),(R Z3236 u64 64)⟩,⟨⟨Z459,Z4144,Z459,Z459⟩,(R u91 Z1598 91),Z2421,Z3491⟩,⟨Z714,(R u101 Z1895 101),(R u101 (R u85 Z2745 85) 101),Z3747⟩,⟨(R Z1014 u28 28),(R u57 Z2074 57),(R u57 Z2919 57),(R (R Z3922 u76 76) u84 84)⟩⟩,⟨⟨⟨Z139,(R Z4037 u90 90),Z139,Z139⟩,(R u92 (R u91 Z1372 91) 92),Z2348,(R u124 Z3295 124)⟩,⟨Z484,(R u101 (R u65 Z1704 65) 101),Z2462,Z3524⟩,⟨Z757,(R u101 Z1938 101),Z2793,Z3813⟩,⟨(R u21 Z1078 21),(R Z2143 u44 44),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3943 u84 84)⟩⟩,⟨⟨⟨Z288,Z4087,Z288,Z288⟩,Z1500,Z2371,Z3326⟩,⟨(R u91 Z555 91),(R Z1762 u100 100),(R u121 (R u115 Z2516 115) 121),Z3619⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1988 101),(R u115 Z2837 115),Z3854⟩,⟨(R u21 Z1133 21),(R Z2193 u44 44),(R u121 Z3132 121),Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3975,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1145 21),Z2201,(R u121 Z3150 121)⟩,⟨⟨Z331,Z4099,Z331,Z331⟩,(R u32 Z1511 32),Z2376,Z3335⟩,⟨Z567,(R Z1791 u51 51),Z2563,Z3654⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1999 101),(R u115 Z2849 115),Z3874⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3999,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 Z1197 32),(R u37 Z2281 37),(R Z3206 u122 122)⟩,⟨⟨Z406,Z4129,Z406,Z406⟩,(R u32 Z1556 32),Z2401,Z3433⟩,⟨Z656,(R (R u36 Z1842 36) u44 44),(R (R u115 Z2646 115) u123 123),Z3712⟩,⟨(R Z932 u84 84),Z2046,Z2889,Z3908⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4021 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1293,Z2333,Z3246⟩,⟨⟨Z469,Z4158,Z469,Z469⟩,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2428,Z3506⟩,⟨Z720,(R u37 Z1907 37),Z2766,Z3761⟩,⟨(R u21 Z1050 21),(R u121 Z2100 121),(R u57 Z2925 57),(R Z3930 u76 76)⟩⟩,⟨⟨⟨Z155,(R Z4044 u90 90),Z155,Z155⟩,(R (R u91 Z1393 91) u123 123),Z2356,Z3304⟩,⟨Z512,(R u36 Z1726 36),Z2472,Z3566⟩,⟨Z771,(R u37 Z1959 37),Z2798,Z3823⟩,⟨(R u85 Z1104 85),Z2154,(R u57 Z2955 57),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3981 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1166 85),(R Z2217 u123 123),(R Z3179 u64 64)⟩,⟨⟨(R Z352 u69 69),Z4114,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u32 Z1515 32),Z2382,Z3341⟩,⟨(R (R Z589 u28 28) u44 44),(R u115 Z1811 115),(R (R Z2588 u116 116) u122 122),Z3661⟩,⟨Z894,(R u36 Z2016 36),Z2856,Z3878⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4005,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z1202 32),(R u101 Z2307 101),Z3211⟩,⟨⟨(R u65 Z434 65),Z4135,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1563 32),Z2413,Z3439⟩,⟨Z678,(R u37 Z1878 37),(R u36 Z2666 36),Z3718⟩,⟨(R u115 (R u91 Z980 91) 115),Z2053,(R Z2908 u116 116),Z3914⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4026 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1310 u28 28),Z2340,(R Z3259 u123 123)⟩,⟨⟨Z473,Z4163,Z473,Z473⟩,(R u37 (R u1 Z1666 1) 37),Z2435,Z3512⟩,⟨Z724,(R u37 Z1913 37),Z2771,Z3775⟩,⟨(R u85 Z1062 85),Z2112,(R u57 Z2929 57),(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4049 u90 90),(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1481 85),Z2362,Z3318⟩,⟨Z519,Z1732,Z2482,Z3610⟩,⟨Z775,(R u37 Z1971 37),Z2803,Z3827⟩,⟨(R u85 Z1108 85),(R Z2167 u122 122),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3989,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1171 85),(R Z2222 u123 123),Z3183⟩,⟨⟨Z392,Z4119,Z392,Z392⟩,Z1520,Z2387,Z3410⟩,⟨Z619,(R u36 Z1822 36),(R u115 Z2632 115),Z3668⟩,⟨Z899,(R u36 Z2023 36),(R Z2880 u64 64),Z3882⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4009,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1230 u84 84) u96 96),(R u101 Z2316 101),(R Z3233 u64 64)⟩,⟨⟨(R u65 Z446 65),Z4140,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1595,Z2417,Z3460⟩,⟨Z702,(R u101 Z1890 101),(R u37 (R u21 Z2720 21) 37),Z3724⟩,⟨(R Z1010 u28 28),Z2064,(R u57 Z2915 57),(R Z3919 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4032 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u92 (R u91 Z1368 91) 92),Z2344,(R u124 Z3291 124)⟩,⟨Z478,(R u101 (R u65 Z1692 65) 101),(R (R Z2459 u16 16) u64 64),Z3519⟩,⟨(R Z749 u16 16),(R u101 Z1935 101),Z2790,Z3782⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2139 u44 44),(R u121 Z2942 121),Z3940⟩⟩,⟨⟨⟨Z284,Z4084,Z284,Z284⟩,(R u85 Z1490 85),Z2368,Z3322⟩,⟨(R u91 Z550 91),Z1758,Z2486,Z3616⟩,⟨Z812,(R u101 Z1985 101),Z2815,Z3831⟩,⟨Z1129,Z2188,(R u57 Z3112 57),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3995,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1189,(R u124 Z2261 124),Z3193⟩,⟨⟨Z402,Z4124,Z402,Z402⟩,(R (R Z1548 u90 90) u96 96),Z2391,Z3418⟩,⟨Z647,(R u36 Z1831 36),(R (R (R u115 Z2641 115) u116 116) u123 123),Z3689⟩,⟨Z908,(R u36 Z2030 36),(R Z2884 u64 64),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4015,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1256 u27 27),Z2325,Z3237⟩,⟨⟨Z460,Z4146,Z460,Z460⟩,Z1599,Z2424,Z3495⟩,⟨Z716,(R u101 Z1896 101),(R u101 (R u85 Z2746 85) 101),Z3756⟩,⟨(R Z1015 u28 28),(R u57 Z2076 57),(R u57 Z2921 57),(R (R Z3923 u76 76) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4039 u90 90),Z141,Z141⟩,(R u92 (R u91 Z1373 91) 92),Z2349,(R u124 Z3296 124)⟩,⟨Z492,Z1712,Z2464,Z3525⟩,⟨Z759,(R u101 Z1939 101),Z2794,Z3816⟩,⟨(R u21 Z1080 21),Z2144,(R u57 Z2951 57),(R Z3944 u90 90)⟩⟩,⟨⟨⟨Z289,Z4088,Z289,Z289⟩,(R u32 Z1501 32),Z2372,Z3327⟩,⟨Z556,Z1765,Z2541,Z3620⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1995 101),(R u115 Z2838 115),Z3861⟩,⟨(R u21 Z1140 21),(R Z2194 u44 44),(R u121 Z3137 121),Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3977,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1156 85),Z2205,Z3155⟩,⟨⟨Z334,Z4100,Z334,Z334⟩,(R u32 Z1512 32),Z2377,Z3337⟩,⟨(R (R Z586 u16 16) u28 28),(R u115 Z1808 115),Z2565,Z3656⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z2000 101),(R u115 Z2850 115),Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4000,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u32 Z1199 32),(R u37 Z2285 37),(R Z3207 u122 122)⟩,⟨⟨(R u1 Z408 1),Z4131,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1557 32),Z2409,Z3434⟩,⟨Z660,(R (R u36 Z1843 36) u44 44),(R u36 Z2659 36),Z3713⟩,⟨(R (R Z933 u84 84) u90 90),Z2047,Z2900,Z3909⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4023 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1296,Z2335,Z3251⟩,⟨⟨Z470,Z4159,Z470,Z470⟩,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2429,Z3508⟩,⟨Z721,(R u37 Z1908 37),Z2767,Z3762⟩,⟨(R u21 Z1057 21),(R u121 Z2102 121),(R u57 Z2926 57),(R Z3931 u76 76)⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4045 u90 90),(R u36 Z156 36),(R u36 Z156 36)⟩,Z1447,Z2358,(R u124 Z3307 124)⟩,⟨Z513,(R u36 Z1727 36),Z2474,Z3568⟩,⟨Z772,(R u37 Z1960 37),Z2799,Z3824⟩,⟨(R u85 Z1105 85),Z2158,(R u57 Z2956 57),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3982 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1167 85),(R Z2219 u123 123),(R Z3180 u64 64)⟩,⟨⟨Z372,Z4115,Z372,Z372⟩,(R u32 Z1516 32),Z2383,Z3388⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z1813 u100 100),(R (R Z2589 u116 116) u122 122),Z3663⟩,⟨Z896,(R u36 Z2017 36),Z2859,Z3879⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4006,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1218,(R u101 Z2310 101),Z3226⟩,⟨⟨(R u65 Z437 65),Z4136,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1579 u27 27),Z2414,Z3447⟩,⟨Z690,(R u37 Z1882 37),(R u37 (R u21 Z2710 21) 37),Z3719⟩,⟨(R u115 (R u91 Z982 91) 115),Z2057,(R Z2910 u116 116),Z3916⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4028 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1311 u28 28),Z2341,(R Z3260 u123 123)⟩,⟨⟨Z474,Z4164,Z474,Z474⟩,(R u37 (R u1 Z1672 1) 37),Z2437,Z3514⟩,⟨Z743,(R u101 Z1932 101),Z2776,Z3776⟩,⟨(R u85 Z1064 85),Z2117,(R u121 Z2939 121),(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4081,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1482 85),Z2365,Z3319⟩,⟨Z521,Z1755,Z2483,Z3613⟩,⟨Z776,(R u37 Z1972 37),Z2804,Z3828⟩,⟨(R u85 Z1109 85),(R Z2168 u122 122),Z3105,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3990,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1180,Z2250,(R Z3184 u64 64)⟩,⟨⟨Z393,Z4120,Z393,Z393⟩,Z1536,Z2388,Z3412⟩,⟨(R Z642 u5 5),(R u36 Z1824 36),(R u115 Z2633 115),Z3670⟩,⟨Z901,Z2025,(R Z2881 u64 64),Z3883⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4010,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1235,(R u101 Z2317 101),(R Z3234 u64 64)⟩,⟨⟨(R u65 Z450 65),Z4142,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1596 91),Z2418,Z3467⟩,⟨Z705,(R u101 Z1891 101),(R u101 (R u85 Z2736 85) 101),Z3742⟩,⟨(R Z1011 u28 28),(R u57 Z2067 57),(R u57 Z2917 57),(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4033 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u92 (R u91 Z1369 91) 92),Z2345,Z3292⟩,⟨Z479,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3521⟩,⟨Z751,(R u101 Z1936 101),Z2791,Z3783⟩,⟨Z1076,(R Z2140 u44 44),(R u121 Z2943 121),Z3941⟩⟩,⟨⟨⟨Z286,Z4085,Z286,Z286⟩,(R u85 Z1493 85),Z2369,Z3323⟩,⟨Z551,(R Z1760 u100 100),Z2487,Z3617⟩,⟨Z818,(R u101 Z1986 101),(R Z2829 u51 51),Z3832⟩,⟨(R u21 Z1130 21),(R Z2191 u44 44),(R u57 Z3117 57),(R Z3963 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3996,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u32 Z1191 32),(R (R Z2271 u76 76) u100 100),Z3198⟩,⟨⟨Z403,Z4125,Z403,Z403⟩,(R (R Z1549 u90 90) u96 96),Z2392,Z3424⟩,⟨Z648,(R u36 Z1837 36),(R (R (R u115 Z2642 115) u116 116) u123 123),Z3707⟩,⟨Z928,Z2031,(R Z2885 u64 64),(R Z3900 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4016,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u121 (R u91 Z1274 91) 121),Z2329,Z3239⟩,⟨⟨Z462,Z4147,Z462,Z462⟩,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2425,Z3500⟩,⟨Z717,(R u101 Z1898 101),Z2753,Z3758⟩,⟨(R u21 Z1044 21),(R u57 Z2080 57),(R u57 Z2922 57),(R Z3926 u76 76)⟩⟩,⟨⟨⟨Z149,(R Z4040 u90 90),Z149,Z149⟩,(R u92 (R u91 Z1375 91) 92),Z2351,Z3298⟩,⟨Z503,(R u36 Z1723 36),Z2466,Z3560⟩,⟨Z763,(R u101 Z1941 101),Z2795,Z3817⟩,⟨(R u21 Z1081 21),Z2145,(R u57 Z2952 57),Z3947⟩⟩,⟨⟨⟨Z293,Z4093,Z293,Z293⟩,(R u32 Z1503 32),Z2373,Z3328⟩,⟨(R u91 Z557 91),(R u36 Z1770 36),Z2554,Z3644⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1996 101),(R u115 Z2839 115),Z3866⟩,⟨(R u21 Z1142 21),(R Z2195 u44 44),(R u121 Z3138 121),Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3979,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1157 85),Z2207,Z3158⟩,⟨⟨Z335,Z4101,Z335,Z335⟩,(R u32 Z1513 32),Z2379,Z3339⟩,⟨(R (R Z587 u16 16) u44 44),Z1809,Z2567,Z3658⟩,⟨(R u85 (R u65 Z875 65) 85),Z2009,(R u115 Z2851 115),Z3876⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4001,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u32 Z1200 32),(R u37 Z2291 37),(R Z3209 u122 122)⟩,⟨⟨(R u1 Z421 1),Z4132,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 Z1561 32),Z2411,Z3436⟩,⟨(R Z670 u69 69),(R (R u36 Z1844 36) u44 44),Z2660,Z3715⟩,⟨Z936,Z2051,(R Z2906 u116 116),Z3910⟩⟩,⟨⟨⟨Z113,(R Z4024 u84 84),Z113,Z113⟩,Z1305,Z2336,Z3252⟩,⟨⟨Z471,Z4160,Z471,Z471⟩,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2430,Z3509⟩,⟨Z722,(R u37 Z1910 37),Z2768,Z3763⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2106 121),(R u57 Z2927 57),(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4046 u90 90),(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1475 85),Z2359,(R Z3314 u96 96)⟩,⟨Z516,(R u36 Z1728 36),Z2475,Z3569⟩,⟨Z773,(R u37 Z1961 37),Z2801,Z3825⟩,⟨(R u85 Z1106 85),(R Z2164 u122 122),(R u57 Z3011 57),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3983 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1168 85),(R Z2220 u123 123),(R Z3181 u64 64)⟩,⟨⟨Z388,Z4116,Z388,Z388⟩,Z1518,Z2385,Z3401⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u36 Z1819 36),(R (R Z2591 u116 116) u122 122),Z3665⟩,⟨Z897,Z2019,Z2862,Z3880⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4007,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1224,(R u101 Z2311 101),Z3231⟩,⟨⟨(R u65 Z441 65),Z4137,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u91 Z1591 91),Z2415,Z3449⟩,⟨(R Z694 u16 16),(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2716 21) 37),Z3721⟩,⟨Z1001,(R Z2058 u100 100),(R Z2911 u116 116),Z3917⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4029 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1312 u28 28),Z2342,(R Z3262 u123 123)⟩,⟨⟨Z475,Z4167,Z475,Z475⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2456 u44 44) u64 64),Z3515⟩,⟨(R Z747 u16 16),(R u101 Z1933 101),Z2777,Z3778⟩,⟨(R u85 Z1065 85),Z2135,(R u121 Z2940 121),(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4082,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1484 85),Z2366,Z3320⟩,⟨(R Z533 u27 27),Z1756,Z2484,Z3614⟩,⟨Z805,(R u37 Z1974 37),Z2806,Z3829⟩,⟨(R u85 Z1111 85),(R Z2169 u122 122),(R u57 Z3106 57),Z3960⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3991,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1182,(R u124 Z2252 124),Z3186⟩,⟨⟨Z400,Z4122,Z400,Z400⟩,Z1546,Z2389,Z3415⟩,⟨(R Z643 u5 5),(R u36 Z1825 36),(R u115 Z2636 115),Z3680⟩,⟨Z903,(R u36 Z2028 36),Z2882,Z3885⟩⟩,⟨⟨⟨Z88,Z4013,Z88,Z88⟩,(R u57 Z1242 57),(R u101 Z2320 101),(R Z3235 u64 64)⟩,⟨⟨Z455,Z4143,Z455,Z455⟩,(R u91 Z1597 91),Z2420,Z3488⟩,⟨Z706,(R u101 Z1894 101),(R u101 (R u85 Z2742 85) 101),Z3746⟩,⟨(R Z1013 u28 28),(R u57 Z2070 57),(R u57 Z2918 57),(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4036 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u92 (R u91 Z1370 91) 92),Z2346,Z3293⟩,⟨Z481,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3522⟩,⟨Z753,(R u101 Z1937 101),Z2792,Z3810⟩,⟨(R u21 Z1077 21),(R Z2141 u44 44),(R u121 Z2944 121),Z3942⟩⟩,⟨⟨⟨Z287,Z4086,Z287,Z287⟩,Z1496,Z2370,Z3325⟩,⟨(R u91 Z554 91),(R Z1761 u100 100),Z2488,Z3618⟩,⟨Z830,(R u101 Z1987 101),(R Z2832 u51 51),Z3833⟩,⟨(R u21 Z1131 21),(R Z2192 u44 44),(R u57 Z3118 57),(R Z3964 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3997,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u32 Z1193 32),Z2276,Z3204⟩,⟨⟨Z404,Z4127,Z404,Z404⟩,(R (R Z1552 u90 90) u96 96),Z2394,Z3427⟩,⟨Z650,(R (R u36 Z1839 36) u44 44),(R (R (R u115 Z2644 115) u116 116) u123 123),Z3708⟩,⟨(R (R Z930 u84 84) u90 90),Z2035,Z2887,(R Z3901 u90 90)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4017 u84 84) u90 90),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u121 (R u91 Z1277 91) 121),Z2330,Z3240⟩,⟨⟨Z463,Z4154,Z463,Z463⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2426,Z3501⟩,⟨Z718,(R u101 (R Z1904 u69 69) 101),Z2764,Z3759⟩,⟨(R u21 Z1045 21),(R u121 Z2093 121),(R u57 Z2923 57),(R Z3927 u76 76)⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4041 u90 90),(R u36 Z150 36),(R u36 Z150 36)⟩,(R u91 Z1378 91),Z2353,(R u124 Z3301 124)⟩,⟨(R (R Z506 u76 76) u90 90),(R u36 Z1724 36),Z2468,Z3563⟩,⟨Z766,Z1957,Z2796,Z3820⟩,⟨(R u21 Z1085 21),Z2148,(R u57 Z2953 57),Z3948⟩⟩,⟨⟨⟨Z319,Z4095,Z319,Z319⟩,(R u32 Z1504 32),Z2374,Z3331⟩,⟨(R u91 Z558 91),(R u36 Z1774 36),Z2560,Z3652⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1997 101),Z2840,Z3868⟩,⟨(R u21 Z1143 21),Z2197,(R u121 Z3143 121),Z3972⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
