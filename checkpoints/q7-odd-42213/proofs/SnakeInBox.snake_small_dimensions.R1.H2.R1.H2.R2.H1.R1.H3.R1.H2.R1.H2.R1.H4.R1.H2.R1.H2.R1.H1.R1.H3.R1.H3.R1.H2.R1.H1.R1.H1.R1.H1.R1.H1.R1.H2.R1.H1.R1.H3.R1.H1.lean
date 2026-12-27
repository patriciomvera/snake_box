import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2612791 : Store4 := (node (node (node (node (node (lf 57349) (lf 16040468655) (lf 1531274456545771588) (lf 3227943)) (node (lf 9887797121270329483268) (lf 106115288719529) (lf 53332690034775) (lf 3277151)) (node (lf 153933775577110) (lf 12819292335) (lf 1639371844329504812) (lf 2080894)) (node (lf 12148121765) (lf 1794253) (lf 140754468831420) (lf 12148121765))) (node (node (lf 11074084997) (lf 62125695639569) (lf 1540282755446358086) (lf 3424565)) (node (lf 7674638256168252850316) (lf 12685107355) (lf 17114587355) (lf 3539303)) (node (lf 12550627475) (lf 141300197728417) (lf 69826438291503) (lf 12550627475)) (node (lf 1035927981531660455) (lf 15906611405) (lf 141304358904001) (lf 1035927981531660455))) (node (node (lf 13355835527) (lf 132504104607889) (lf 6241869851) (lf 3408193)) (node (lf 117110136283269) (lf 8389107765) (lf 9445746397716005191840) (lf 3252619)) (node (lf 999903581216882830) (lf 14295801989) (lf 13577312605488242360368) (lf 999903581216882830)) (node (lf 8560118005452542083208) (lf 14966972615) (lf 3350935) (lf 8560118005452542083208))) (node (node (lf 92919001325703) (lf 101716973625493) (lf 6510321741) (lf 3293515)) (node (lf 100615582834835) (lf 69823216705591) (lf 13208364209916567142438) (lf 116557896908816)) (node (lf 15100813457) (lf 15638077639) (lf 2089175) (lf 15100813457)) (node (lf 12685025453) (lf 14027448465) (lf 3424537) (lf 12685025453)))) (node (node (node (lf 1204357) (lf 8781505959783715618958) (lf 1531274456545771588) (lf 3457321)) (node (lf 9731956871) (lf 106115288703129) (lf 69825498701903) (lf 3440993)) (node (lf 101715094462613) (lf 1441187619047702576) (lf 16175177901) (lf 101715094462613)) (node (lf 30239724216359) (lf 5436448837) (lf 2089087) (lf 30239724216359))) (node (node (lf 13221798021) (lf 97318524493969) (lf 999917878962077846) (lf 3359031)) (node (lf 1812127763) (lf 4362575931) (lf 9371954918371161194702) (lf 3342701)) (node (lf 6241624097) (lf 9445602264933595480224) (lf 1144046262788341934) (lf 6241624097)) (node (lf 26940786663433) (lf 1695823) (lf 141304224555201) (lf 26940786663433))) (node (node (lf 7305658333200028598407) (lf 3959857203) (lf 14967087323) (lf 3522881)) (node (lf 1237015) (lf 139100906021045) (lf 23757373539) (lf 3375485)) (node (lf 6509830169) (lf 1468220762757849094) (lf 9445818464107210014896) (lf 6509830169)) (node (lf 1433773) (lf 16040714383) (lf 3547567) (lf 1433773))) (node (node (lf 92919001325701) (lf 103366442524820) (lf 123709890978005) (lf 3391829)) (node (lf 14429659287) (lf 11732696719070832541742) (lf 197919140266024) (lf 1474612)) (node (lf 123708011454617) (lf 14564335753) (lf 1761463) (lf 123708011454617)) (node (lf 12684992653) (lf 132506252353741) (lf 3244315) (lf 12684992653)))) (node (node (node (lf 872488965) (lf 62125695688745) (lf 121510330671253) (lf 3195179)) (node (lf 1187857) (lf 864792845495894168) (lf 12913288357932669026382) (lf 3539297)) (node (lf 101715094446217) (lf 1441187618913386528) (lf 16980484269) (lf 101715094446217)) (node (lf 56627600613383) (lf 6241755205) (lf 1720444884026638398) (lf 56627600613383))) (node (node (lf 2617319431) (lf 132503030849681) (lf 14564384921) (lf 3506487)) (node (lf 10403111059) (lf 8389107771) (lf 1585320401457348688) (lf 3375473)) (node (lf 1279072875734892570) (lf 46734412128261) (lf 62129856946257) (lf 1279072875734892570)) (node (lf 10920940892388331929608) (lf 6375989319) (lf 3162371) (lf 10920940892388331929608))) (node (node (lf 13745036271621) (lf 1482805) (lf 53332555817045) (lf 3342661)) (node (lf 47830433718279) (lf 139100905971885) (lf 15839592612) (lf 3506557)) (node (lf 35736342700049) (lf 13893165191) (lf 1007715) (lf 35736342700049)) (node (lf 3288703013) (lf 62127843434513) (lf 3326221) (lf 3288703013))) (node (node (lf 10268844169) (lf 1396149973036711974) (lf 139103322218709) (lf 3539285)) (node (lf 12282159251) (lf 106115691372719) (lf 132506789404841) (lf 123159530176596)) (node (lf 29139809902597) (lf 1044949476048404616) (lf 8523833435) (lf 29139809902597)) (node (lf 4228259887) (lf 132506252353681) (lf 3391773) (lf 4228259887)))) (node (node (node (lf 4630618117) (lf 62125695672361) (lf 120960574849172) (lf 3326251)) (node (lf 114910844559501) (lf 8254890043) (lf 15101321431) (lf 3408231)) (node (lf 7969822190145161576584) (lf 141300197744817) (lf 62129856897103) (lf 7969822190145161576584)) (node (lf 100617059377319) (lf 14027432133) (lf 141304359002353) (lf 100617059377319))) (node (node (lf 4764917767) (lf 106114751766673) (lf 1008925627905638552) (lf 3277119)) (node (lf 117110136283283) (lf 4362575917) (lf 1585320401457250336) (lf 3482023)) (node (lf 999887088542466190) (lf 1745093) (lf 62129722499121) (lf 999887088542466190)) (node (lf 97318121808009) (lf 14027448519) (lf 3252619) (lf 97318121808009))) (node (node (lf 9739988966106397196292) (lf 1387141674136125476) (lf 6241869909) (lf 3162443)) (node (lf 10256632912558071889926) (lf 69823350956091) (lf 1892455) (lf 3408255)) (node (lf 10805780625) (lf 1035945575865442438) (lf 811059) (lf 10805780625)) (node (lf 3020201997) (lf 62128917192721) (lf 3277079) (lf 3020201997))) (node (node (lf 1155085) (lf 855785096552431766) (lf 1135030266232520916) (lf 3473751)) (node (lf 7896026202252887867526) (lf 140200686117039) (lf 16175145129) (lf 1835104)) (node (lf 11611218085) (lf 745549) (lf 1711436586065559612) (lf 11611218085)) (node (lf 4228243471) (lf 5704933395) (lf 3178789) (lf 4228243471))))) (node (node (node (node (lf 155653) (lf 12819226791) (lf 1531274456545771588) (lf 3375401)) (node (lf 94567664820356) (lf 106115288719513) (lf 69825498701915) (lf 3318163)) (node (lf 153933305790472) (lf 17114325167) (lf 1639378441399271468) (lf 153933305790472)) (node (lf 12148056197) (lf 1794255) (lf 140754468700348) (lf 12148056197))) (node (node (lf 10000375941) (lf 62126769446929) (lf 1540282755446358038) (lf 3473717)) (node (lf 7674638256168252850312) (lf 104466222637210) (lf 14967038159) (lf 3211625)) (node (lf 14698111123) (lf 7121298999747529801888) (lf 69826438094895) (lf 14698111123)) (node (lf 1035923583082487942) (lf 14832738445) (lf 141304358772929) (lf 1035923583082487942))) (node (node (lf 11208417415) (lf 8855301943827497320616) (lf 6376087635) (lf 3440961)) (node (lf 810731505810817156) (lf 8389107757) (lf 9445746397716005126304) (lf 3449251)) (node (lf 1318945) (lf 1630279) (lf 13577312604388730732592) (lf 1318945)) (node (lf 8560118009301034107016) (lf 16040714439) (lf 3416479) (lf 8560118009301034107016))) (node (node (lf 10268778631) (lf 103915996881045) (lf 8389402717) (lf 3342667)) (node (lf 118207768879251) (lf 69823216672815) (lf 1071984270166769830) (lf 1179664)) (node (lf 15101075617) (lf 14027382921) (lf 2089143) (lf 15101075617)) (node (lf 11879686285) (lf 132506252353743) (lf 3473689) (lf 11879686285)))) (node (node (node (lf 1204359) (lf 1450033) (lf 186923151433796) (lf 3506473)) (node (lf 11745239183) (lf 101716973658265) (lf 69825364451415) (lf 3473761)) (node (lf 101715094462601) (lf 1441187619047702560) (lf 139104396091597) (lf 101715094462601)) (node (lf 56628003282983) (lf 6241787981) (lf 1720444884832075870) (lf 56628003282983))) (node (node (lf 7231862348606289805445) (lf 132503030849705) (lf 14564384981) (lf 3408183)) (node (lf 5570224147) (lf 68723839311931) (lf 1843297) (lf 3211631)) (node (lf 6241624077) (lf 9445602264933327044768) (lf 1080995317645164718) (lf 6241624077)) (node (lf 10920688686960707141640) (lf 5436465223) (lf 141303419248833) (lf 10920688686960707141640))) (node (node (lf 1122313) (lf 3557187603) (lf 14832853147) (lf 3547567)) (node (lf 30238247673875) (lf 106115557138605) (lf 15906709701) (lf 3391869)) (node (lf 4362346513) (lf 1468229558850871302) (lf 8892402629997261095088) (lf 4362346513)) (node (lf 1532077) (lf 8781650092566125265038) (lf 3383707) (lf 1532077))) (node (node (lf 10268778629) (lf 101167217803412) (lf 139103322218715) (lf 3424597)) (node (lf 100615582834823) (lf 106115691405495) (lf 16175145191) (lf 1490998)) (node (lf 123708011454609) (lf 15638143113) (lf 8523849851) (lf 123708011454609)) (node (lf 15906218125) (lf 16175079633) (lf 3277083) (lf 15906218125)))) (node (node (node (lf 2483101701) (lf 62126769446959) (lf 120960776315076) (lf 3244331)) (node (lf 44531361882121) (lf 1531963) (lf 123710025195735) (lf 3195235)) (node (lf 6789122479188201341064) (lf 106115691421857) (lf 1135039063399170220) (lf 6789122479188201341064)) (node (lf 56628540203047) (lf 7315497029) (lf 14093884496544365527102) (lf 56628540203047))) (node (node (lf 4764803079) (lf 106114751766697) (lf 15101272277) (lf 3522871)) (node (lf 84672462880915) (lf 35738221977645) (lf 12986944728738600452128) (lf 3408241)) (node (lf 1279072875734892556) (lf 178125984538628) (lf 62129856946225) (lf 1279072875734892556)) (node (lf 10920940892388331913224) (lf 7449731143) (lf 3187075) (lf 10920940892388331913224))) (node (node (lf 22541129293829) (lf 1387141674136125476) (lf 68725987057755) (lf 3211591)) (node (lf 47832447000599) (lf 864795044787683500) (lf 129757942939812) (lf 3539325)) (node (lf 53328528744465) (lf 15503909063) (lf 1007699) (lf 53328528744465)) (node (lf 4094042157) (lf 62128917192781) (lf 3326223) (lf 4094042157))) (node (node (lf 11342585993) (lf 1396149973036711958) (lf 139103322218701) (lf 3359063)) (node (lf 14429642899) (lf 12953575607) (lf 1974505) (lf 131955623329876)) (node (lf 1315075283132653572) (lf 1044953874094915720) (lf 8523833403) (lf 1315075283132653572)) (node (lf 7449485359) (lf 8855446076609906966672) (lf 3440925) (lf 7449485359)))) (node (node (node (lf 4630814725) (lf 62126769446957) (lf 990910679573102740) (lf 3178801)) (node (lf 114910844690577) (lf 4228341787) (lf 15101321423) (lf 3424615)) (node (lf 7969822190145161560200) (lf 106115557171377) (lf 62129856897071) (lf 7969822190145161560200)) (node (lf 96218610196615) (lf 14832771277) (lf 141304359002337) (lf 96218610196615))) (node (node (lf 10134560903) (lf 132504104607917) (lf 1794139) (lf 3309887)) (node (lf 99516071190661) (lf 68723839311917) (lf 1585320401323032608) (lf 3506545)) (node (lf 999903581619568790) (lf 14295801989) (lf 13577312605488510992464) (lf 999903581619568790)) (node (lf 6789194545579406164104) (lf 14966989007) (lf 3260675) (lf 6789194545579406164104))) (node (node (lf 9740061023700435124228) (lf 169328817643556) (lf 53332555767885) (lf 3195211)) (node (lf 10256777027746147745798) (lf 35738356211759) (lf 13208364209916567371846) (lf 3441023)) (node (lf 12953329817) (lf 14564253893) (lf 679987) (lf 12953329817)) (node (lf 7315365933) (lf 12396716465226540220432) (lf 3326231) (lf 7315365933))) (node (node (lf 1140957189) (lf 106115288719541) (lf 1135030266232520908) (lf 3490135)) (node (lf 1253401) (lf 17114341567) (lf 1941613) (lf 1884262)) (node (lf 99517145063557) (lf 745551) (lf 1711436585126035516) (lf 99517145063557)) (node (lf 7449600047) (lf 6107619411) (lf 3227941) (lf 7449600047))))) (node (node (node (node (lf 141838207991812) (lf 16040583343) (lf 186923151433810) (lf 3408169)) (node (lf 112161729912964) (lf 101717107875993) (lf 53332690001999) (lf 3375457)) (node (lf 1261025489527685128) (lf 1581121) (lf 16980517101) (lf 1261025489527685128)) (node (lf 810742502202318980) (lf 14631420108) (lf 139104060407996) (lf 810742502202318980))) (node (node (lf 11074183301) (lf 91882494582086001678942224) (lf 1540278906820018198) (lf 3506485)) (node (lf 7674638256168252833928) (lf 1548349) (lf 17114587351) (lf 3178861)) (node (lf 14698373275) (lf 9445602264933595545776) (lf 13503521126143398363182) (lf 14698373275)) (node (lf 1035927981531652230) (lf 15906480269) (lf 141304224686305) (lf 1035927981531652230))) (node (node (lf 13355901063) (lf 8855234388183685070992) (lf 6376087579) (lf 3473729)) (node (lf 954846693886673028) (lf 106115557187765) (lf 9445746397715736690848) (lf 3187075)) (node (lf 2214797329) (lf 56630687948871) (lf 132507192107185) (lf 2214797329)) (node (lf 385069) (lf 13893165199) (lf 3449251) (lf 385069))) (node (node (lf 11342520455) (lf 846777897163456660) (lf 6241820749) (lf 3178833)) (node (lf 10268893319) (lf 11732417495893935570990) (lf 1908841) (lf 1245208)) (node (lf 106113677861009) (lf 15638143175) (lf 1892567) (lf 106113677861009)) (node (lf 15906250925) (lf 15101206733) (lf 3490073) (lf 15906250925)))) (node (node (node (lf 9798992004) (lf 35737416622121) (lf 121510599237781) (lf 3522857)) (node (lf 13892722831) (lf 106115288604825) (lf 69825364418639) (lf 3490145)) (node (lf 119309428007063) (lf 11806208975238779502624) (lf 139104396091565) (lf 119309428007063)) (node (lf 30239321546759) (lf 7315529805) (lf 1720444884832075838) (lf 30239321546759))) (node (node (lf 1105927) (lf 106114751783057) (lf 15101272279) (lf 3424567)) (node (lf 10134659219) (lf 4094124085) (lf 53332690051153) (lf 3285391)) (node (lf 1279055281669750796) (lf 9445602263833815416992) (lf 1144045712428351662) (lf 1279055281669750796)) (node (lf 10920940892388331929636) (lf 6376005711) (lf 1157564759124345056) (lf 10920940892388331929636))) (node (node (lf 22541129293831) (lf 3959873587) (lf 122060556427418) (lf 3178821)) (node (lf 47830433718291) (lf 139101174472885) (lf 15906709669) (lf 3416479)) (node (lf 6509830161) (lf 14430101703) (lf 9445818464106941382832) (lf 6509830161)) (node (lf 1532079) (lf 1712209) (lf 3178761) (lf 1532079))) (node (node (lf 11342520453) (lf 103366241058964) (lf 139103053766869) (lf 3473749)) (node (lf 118207768879239) (lf 12953575611) (lf 1908967) (lf 116561118134336)) (node (lf 1351717) (lf 1044953874766020804) (lf 8389615707) (lf 1351717)) (node (lf 1433647) (lf 15101206673) (lf 3326235) (lf 1433647)))) (node (node (node (lf 4630585349) (lf 35737416605737) (lf 120960776315028) (lf 3260715)) (node (lf 82209907429036952849072136) (lf 4228358203) (lf 15101321435) (lf 3342691)) (node (lf 7969714099905612644488) (lf 106115691389105) (lf 1957999) (lf 7969714099905612644488)) (node (lf 56628540137479) (lf 5167947789) (lf 17249067231) (lf 56628540137479))) (node (node (lf 4764852231) (lf 97318390276241) (lf 14564368537) (lf 3211583)) (node (lf 99516071190675) (lf 4362575925) (lf 1585320401457348640) (lf 3441009)) (node (lf 10805797015) (lf 14295867589) (lf 62129856913489) (lf 10805797015)) (node (lf 97318121824393) (lf 7449862223) (lf 3195139) (lf 97318121824393))) (node (node (lf 22541666164741) (lf 169328817643570) (lf 6510321755) (lf 3227975)) (node (lf 47832446984211) (lf 1564735) (lf 15570862244) (lf 3359103)) (node (lf 53330676293657) (lf 14430036103) (lf 1007667) (lf 53330676293657)) (node (lf 7315267629) (lf 53331750395921) (lf 3457297) (lf 7315267629))) (node (node (lf 11342651529) (lf 1396146124410372118) (lf 139103053717709) (lf 3408215)) (node (lf 12282159239) (lf 140200686117047) (lf 16175145129) (lf 1736788)) (node (lf 1315079681447600132) (lf 1044953874766020744) (lf 2072701) (lf 1315079681447600132)) (node (lf 4228243495) (lf 5839167571) (lf 3490077) (lf 4228243495)))) (node (node (node (lf 9463472261) (lf 35737416572945) (lf 1761367) (lf 3375413)) (node (lf 7674566190327676371080) (lf 8254906427) (lf 17114603743) (lf 3457383)) (node (lf 1269787) (lf 106115557105825) (lf 69826572574799) (lf 1269787)) (node (lf 100616656707719) (lf 15906513101) (lf 141304359002305) (lf 100616656707719))) (node (node (lf 11208302727) (lf 106114751733905) (lf 6376104027) (lf 3350935)) (node (lf 117108257235077) (lf 8389140541) (lf 9445746397716005191888) (lf 3539313)) (node (lf 999903581619568782) (lf 1613957) (lf 13577312605488510992432) (lf 999903581619568782)) (node (lf 8560118009301034123428) (lf 16040730831) (lf 3293443) (lf 8560118009301034123428))) (node (node (lf 84122371432583) (lf 103916265447589) (lf 68725987057749) (lf 3244363)) (node (lf 10256777044238822162438) (lf 69823350956087) (lf 13208364209916567371814) (lf 3506559)) (node (lf 15100813465) (lf 15637995717) (lf 1666398938913718322) (lf 15100813465)) (node (lf 7315234829) (lf 15101206735) (lf 3375385) (lf 7315234829))) (node (node (lf 5167521805) (lf 101717107974313) (lf 1135030266232471756) (lf 3539287)) (node (lf 1261025489527685128) (lf 12819325111) (lf 68727060930637) (lf 1966192)) (node (lf 12148088997) (lf 181425459019852) (lf 139104127525053) (lf 12148088997)) (node (lf 11879702695) (lf 5839151123) (lf 3309861) (lf 11879702695))))) (node (node (node (node (lf 1106053) (lf 16040452239) (lf 186922681647172) (lf 3424553)) (node (lf 1216014783430647814) (lf 106115288703145) (lf 69825498701911) (lf 3408225)) (node (lf 153933775577096) (lf 35738356260897) (lf 16175177933) (lf 153933775577096)) (node (lf 1368103) (lf 1679437) (lf 1153060608667254972) (lf 1368103))) (node (node (lf 13221666949) (lf 106114751783081) (lf 1540282755446259734) (lf 3522869)) (node (lf 1204243) (lf 35738222026805) (lf 17114587343) (lf 3309933)) (node (lf 119859250946194) (lf 9445602264933595545760) (lf 140203907735727) (lf 119859250946194)) (node (lf 1384489) (lf 8707854109071898083468) (lf 141304224686273) (lf 1384489))) (node (node (lf 13356032135) (lf 3691421747) (lf 8255135771) (lf 3506497)) (node (lf 954862087049461892) (lf 139101174472891) (lf 9445746396616225063072) (lf 3219847)) (node (lf 4362346521) (lf 56630687883271) (lf 9445818464107210014928) (lf 4362346521)) (node (lf 163831125229612) (lf 16040845519) (lf 3514795) (lf 163831125229612))) (node (node (lf 9731907717) (lf 103366442524836) (lf 8389369941) (lf 3375445)) (node (lf 12282175639) (lf 11732696719620923932718) (lf 62129454243881) (lf 1376296)) (node (lf 123705863905425) (lf 14564237449) (lf 1892535) (lf 123705863905425)) (node (lf 15906218149) (lf 16174948557) (lf 3522841) (lf 15906218149)))) (node (node (node (lf 1089541) (lf 26941189333009) (lf 119311307415701) (lf 3162411)) (node (lf 11745222791) (lf 833265998702641304) (lf 12913153249393756520526) (lf 3514795)) (node (lf 101715631349909) (lf 1441187619047604256) (lf 16980484301) (lf 101715631349909)) (node (lf 56628540153895) (lf 5436448781) (lf 1720444884831944766) (lf 56628540153895))) (node (node (lf 1543577607) (lf 132504104607919) (lf 123709622509721) (lf 3473719)) (node (lf 10403094675) (lf 68723570860085) (lf 53332689952801) (lf 3342703)) (node (lf 1279072873855795212) (lf 1613893) (lf 1974385) (lf 1279072873855795212)) (node (lf 10920940888539839889416) (lf 7449747535) (lf 1157564758318907584) (lf 10920940888539839889416))) (node (node (lf 22541666164743) (lf 3691405331) (lf 1810525) (lf 3227973)) (node (lf 30238247673863) (lf 139101174472877) (lf 15839592644) (lf 3441021)) (node (lf 6510092321) (lf 15503843527) (lf 9445818463007429755056) (lf 6510092321)) (node (lf 12483674284) (lf 62128917192783) (lf 3244301) (lf 12483674284))) (node (node (lf 92919001391241) (lf 1499191) (lf 123709890928845) (lf 3490133)) (node (lf 118209782161559) (lf 140200686117051) (lf 15638257833) (lf 1572928)) (node (lf 29140078370853) (lf 972891882010476680) (lf 8389615675) (lf 29140078370853)) (node (lf 3288719399) (lf 16174948497) (lf 3375389) (lf 3288719399)))) (node (node (node (lf 2483134469) (lf 26941055115281) (lf 118761551593620) (lf 3309867)) (node (lf 82209907429036952849055752) (lf 4094124059) (lf 123710025162959) (lf 3359079)) (node (lf 7969822190145161576596) (lf 141300197744825) (lf 69826572574823) (lf 7969822190145161576596)) (node (lf 10846928735012546469894) (lf 7315496973) (lf 1153061708313116862) (lf 10846928735012546469894))) (node (node (lf 2617434119) (lf 132503030833321) (lf 15101272217) (lf 3244351)) (node (lf 117108257235091) (lf 68723839311925) (lf 12986944728738600452128) (lf 3457393)) (node (lf 855771900466610318) (lf 1679557) (lf 62129856913457) (lf 855771900466610318)) (node (lf 101716705222821) (lf 6375989263) (lf 3227907) (lf 101716705222821))) (node (node (lf 22541666230281) (lf 169328347856932) (lf 68725718605909) (lf 3342663)) (node (lf 47832446984199) (lf 35738356244535) (lf 15839297700) (lf 3383707)) (node (lf 53330676293649) (lf 15503777927) (lf 811091) (lf 53330676293649)) (node (lf 4094009381) (lf 62127843418129) (lf 3211543) (lf 4094009381))) (node (node (lf 6198790635083801870468) (lf 1396149973036613654) (lf 1008927827197329612) (lf 3424599)) (node (lf 14429642887) (lf 12953575599) (lf 1908905) (lf 1753174)) (node (lf 99517413531813) (lf 1044953874766004360) (lf 1711436586065690716) (lf 99517413531813)) (node (lf 7449468967) (lf 6107603027) (lf 3522845) (lf 7449468967)))) (node (node (node (lf 10000343173) (lf 62126769446953) (lf 52232641372183) (lf 3391797)) (node (lf 7674638247921714299016) (lf 8254873627) (lf 14967070935) (lf 3506535)) (node (lf 1270064576834265106) (lf 141300197728433) (lf 69826438291535) (lf 1270064576834265106)) (node (lf 127005875314855) (lf 15906480325) (lf 141304358904033) (lf 127005875314855))) (node (node (lf 13355786375) (lf 132504104607913) (lf 8255152219) (lf 3375425)) (node (lf 117110136316053) (lf 4094074925) (lf 8302034753247350751392) (lf 3359091)) (node (lf 999903581619536014) (lf 14295867589) (lf 13577312605488510795824) (lf 999903581619536014)) (node (lf 8560081976655523119240) (lf 14027448463) (lf 3326211) (lf 8560081976655523119240))) (node (node (lf 9731907719) (lf 103916265447573) (lf 6510321749) (lf 3260747)) (node (lf 10268893331) (lf 69823350956079) (lf 13208337187768711561254) (lf 3539327)) (node (lf 12953329809) (lf 13356277897) (lf 2089191) (lf 12953329809)) (node (lf 11879686309) (lf 16174948559) (lf 3408153) (lf 11879686309))) (node (node (lf 5167489029) (lf 101717107974297) (lf 1826911) (lf 3211615)) (node (lf 1261025489527685128) (lf 17114325179) (lf 68727060930605) (lf 2064508)) (node (lf 11342749829) (lf 1695949) (lf 140754468831452) (lf 11342749829)) (node (lf 12819243183) (lf 1744981) (lf 3326245) (lf 12819243183))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c0e1a284850841 0x1a262f086c30d11 0x108a382c56b0b1d 0xbe40e7470787ea) (w 0x19cc21342ef85de 0x95217cc5dd0b96 0x1b5c3394709848e 0x1c3636b86288e17)) (q (w 0x404139870f8bba 0x1b343654711848e 0x15dc38ac6870e27 0x6241384717896a) (w 0x184c0b981c705c6 0x16dc2d985b90bf2 0x40238cc0050b62 0x145c2c6471b81a6))) (q (q (w 0x1c7e282857e8e3b 0x108c390c70b0bb9 0x163c2aa82728e47 0x17142e386db0c62) (w 0x108a33bc6770cf6 0xfd420247258ab6 0x1ca636b86d48e4f 0x37e06f80e50019)) (q (w 0x1cae24b834d0851 0x1cb6060833b082d 0x156c397c2b504a9 0x1cce0ae81188e63) (w 0x1cd617682f7039d 0x1bd239bc15b0231 0x1be239cc6e5086a 0x1cf6372873b886e)))) (q (q (q (w 0x160a2f8c6cd0be1 0x1b5c333473f8b3a 0x108420187418ce6 0x1be40b186ee8e87) (w 0x1d0e1fa87428e8b 0x1d1e31086c30be5 0xafc3a4c2530266 0x1d3636686408e97)) (q (w 0x1b9a3a7c6c70cb5 0x1cfa3a8c6ef051a 0x1b5c3424753859a 0x12e43abc6d50eab) (w 0x172c35f855c8eb3 0x1afe14586e68abb 0x1bba3adc6c30c41 0x1d7637f87010b3a))) (q (q (w 0x1d7e34e86b90cf1 0xdf42f586ad0cbd 0x1d8e386861c8ec3 0x1a1c3b2c6cd0cd1) (w 0xfd425984030ecf 0x1dae28284ce8ed3 0x1084339c7550ce5 0x1db6347868c8eab)) (q (w 0x1d3430f476f8c8e 0x111c14f811e8ee3 0x111e3a886e4853f 0x17cc3b9c6c30cd5) (w 0x162a3bac1330812 0x1b442bc47778aa6 0xcd619a84128ef3 0x100a35fc6bf0dd1))))) (q (q (q (q (w 0xd54214440387ea 0x1df616e858e8ef7 0x18fa3bfc6d70c7d 0x175c06d47818e1a) (w 0x1e0e11981ce8baf 0x95a3c2c3eb098d 0x91c1294787848e 0x1ba405f86f484a7)) (q (w 0x1e2e28285868f13 0x99a2fac5c70be9 0x1b34359478d82fa 0x185c34186608f1f) (w 0x9a23c8c1c706fa 0xd5400647938172 0x141429385488f2b 0x1e6616685828f2f))) (q (q (w 0x17cc2e2866b0815 0xcaa3cdc45f025e 0x160a3cec15b05f6 0x170430c479f854a) (w 0x67413c4619838e 0xdcc1cc83748f43 0x176e2e085da8733 0x1baa3d1c6cd0c3d)) (q (w 0x1a3c31247a5850a 0x1bda3d4c66f0f4f 0x1d9c25d47ab8862 0x1ebe0cc82788f5b) (w 0x102a36ac77f0da9 0x1a3c337477f8f5a 0x161e27d85868f63 0x1a5a3d9c4990851)))) (q (q (q (w 0x15c42c746978dae 0x1ed628285468daf 0x101a3dbc4730979 0x185c0e347b98ab6) (w 0x57424e84c48c2f 0x143411b854e8f77 0x1ef623181328a1b 0x9543dfc75b0d9d)) (q (w 0x1f0623182c10af2 0x15e23dfc7bf0af1 0xce420b47c388c6 0x1f1e03881148f8b) (w 0x4623e4c14d096d 0xb7413847cb80e2 0x80c0fe83228f9b 0x1f463a686ca8f9f))) (q (q (w 0x1b0c32147d38616 0xce426a47d58c0e 0x1f662ad82548faf 0x16da316c6c30c59) (w 0x1430987db8d82 0x13540f385128fbb 0x79c0e147df899e 0x73a3f0c51303ca)) (q (w 0x1b0c30347e385a2 0x6b43f2c6b50c0f 0x1f8e16487e28fcf 0xdf400287db0cb9) (w 0x1fa600d81ae8fb7 0x15e23f5c76d0971 0x15e23f6c5c30d96 0x1fc625d87ef8e2a)))))) (q (q (q (q (q (w 0x9d23f9c1270281 0x10822e5c5cb0c52 0x13ec2674629890e 0x1fde12382708feb) (w 0x19ea2dfc5c10b7d 0x1fe631885c18d1e 0x19362d9864d0665 0x1fda3fdc37d0cb2)) (q (w 0x117c20247fd85ba 0x20062b585788fff 0x12d238ac7150975 0x1d9c25a47558eaa) (w 0x171436785769007 0xca2335c4050cd6 0xfd42104805854a 0x1f4e3e98578900f))) (q (q (w 0x202612a87710615 0x12d2405c7ef0969 0x1fe413a480d8ce6 0x179e2e485e68ff3) (w 0x12ea407c3d90971 0x1dcc3674811879a 0xcbc2bb840b1027 0x205626884d509f6)) (q (w 0x205e2bc85530809 0x17142e386cf0cde 0x122e2c6210c4a 0x18a22dbc5b90b6e) (w 0x16e61fa84050e82 0x80e10181fd0651 0x1aba2e3c0570209 0x1a9428046218c32)))) (q (q (q (w 0x14061be86590b66 0x18ca306c5c90c19 0xb542c646338b92 0x14ce10585330646) (w 0x71a313c5c90c4d 0x13ec2bb466f8fba 0x1abe2e282548d4b 0x9c2309c613038d)) (q (w 0x19741be47dd8ab2 0x206616281ce8cbb 0x15e240dc7d10af5 0x1ae435b481d8aa6) (w 0x150c40fc68b0d6f 0x1b342ef48218976 0x172435e46cd8c3e 0x1df22e4c6490a86))) (q (q (w 0x190c18748238aaa 0x209e34484ba904b 0x412414c51109a1 0x177a387c2770e1e) (w 0x16c4002482b8eca 0x1ae430445b38b66 0x16c2416c5e30c13 0x10922d8c0050c9a)) (q (w 0xfd4069871b0e42 0x20be22f84b48c9b 0x1092418c1490969 0x20ac08048338ff2) (w 0x20ac2024835880a 0x20e61978400906f 0xc8a41dc0cf0209 0x1b0c2f0483d82be))))) (q (q (q (q (w 0x40441fc6430bc3 0x121c40686289083 0x21161fa86289087 0xc443a6c74d0cd1) (w 0x21261238274908f 0x10921a0c34109a9 0x20fc082484b8ab6 0xb743e9484d8622)) (q (w 0x15542bc484f8ad6 0x187c365885184aa 0x1e9c12a45c38b86 0x19cc25c461f8bca) (w 0xce41bb46cb884e 0x214e19c84128f4f 0x2156368862510a1 0x16e242bc76f0975))) (q (q (w 0x1eb43ff485988be 0x1aba3d6c3f508be 0x2bc09c46af8582 0x1886310852490b7) (w 0x1d3e1be874f0cfd 0x1a3434786470621 0xb2c40c468d8976 0x21760c1826a9033)) (q (w 0x9da3b1c76304a9 0x12fa3c0c30f0f02 0x204c200485f8932 0x210642083108803) (w 0x218615e81470621 0x15e2357c4670d5d 0x119c39388139026 0x20b408348638582)))) (q (q (q (w 0x136c2a8859290cb 0x10942ab84da90cf 0xc9c116881890d3 0x119c393486b8656) (w 0x21be238841290db 0xc9c196823905dd 0x7960f2858090e3 0x119c409c8130809)) (q (w 0x28a43ac56b10e7 0x145c2c548778116 0x21ee233840490f3 0x1d0638387410809) (w 0x19ec270868f0d3d 0x3fe41b80fe8cf7 0x20de270875f0849 0x148628f85210f21))) (q (q (w 0x1ad243ec55709bd 0x137434d853d0d86 0x46c010826a8d6b 0x8bc19540218176) (w 0x145c33d84208237 0x21fe23385788cf7 0x49e09b8495024d 0x4de23983e5098d)) (q (w 0xc9c196823b0e69 0x1a7635c869c898f 0x1312440c4990989 0x45a441c3e3092e) (w 0xcaa442c119003e 0xb2c40c873503fa 0xcb411c8734910f 0x22c1044889864e))))))) (q (q (q (q (q (q (w 0x20644438735045a 0x1092104c8890596 0xbac0e7487d90fa 0x222e2828580910f) (w 0x21da446c0bf082d 0xe94042488f863e 0x16fe2df80049123 0x153a449c0890145)) (q (w 0x1b542c8489589e6 0x14f43c786688dab 0x61c16a82788cd3 0x225e28b853c8f1f) (w 0x192244cc0bb10b9 0x7f413c46498c96 0xf2e04683ca9137 0xcaa44ec3f510e9))) (q (q (w 0x31244fc1630e6a 0x1a6a450c00b000e 0xb1c0e7469b8d86 0x226c19546c3859e) (w 0xfd43a0489b85e2 0x228e2b5858c8e83 0x2296165823b0659 0x792395c42d0e55)) (q (w 0x57c44441e585a2 0x8260af82089113 0x122dec5bd0009 0x16ec00245b58b6a) (w 0x16ee30781c6800b 0x71a307c611038d 0x19641be41c78c2a 0x185632d837c8c23)))) (q (q (q (w 0xdf232cc65f06f9 0x198c1be465b8cc2 0x197e34a84c886fb 0x1752264c6930991) (w 0x1a3c2f245d58d72 0x17de32585f68bcb 0x18422ddc6c50b75 0x1b1c2da46118d8a)) (q (w 0x183e363860e8b6b 0x132230ac6c70c29 0x1b042fd44c98d8e 0x180636086008bf7) (w 0x1952325c6c10c9d 0x1ab4002464f8d82 0x71e35681c6800b 0x16f232ac6ad0cb1))) (q (q (w 0x1a0c32d45bd8d06 0x174e31e85d28cb3 0x17b22ffc63d0bfd 0x18f42e845ed8c7a) (w 0x92c124866e8ba3 0x96c12a81710c7b 0xfac27987a68cb7 0xfac19e83768cc3)) (q (w 0x170c320466389e6 0x3ac070800c8d07 0x1a3e319827281c3 0x5f413546938dbe) (w 0x1ab60bd826a8d2b 0x1c1a1f1c3e30979 0x1f942a146b98cee 0x88402b83d90366))))) (q (q (q (q (w 0x1b16178832a8d83 0x99a052c3cd0149 0xfdc3ed46c7804a 0x117c3bf47a787f2) (w 0x1f96415840a8eff 0x952453c45f020e 0x1ee63d187650f72 0x19be0c581910cdd)) (q (w 0x22a611c822d039d 0x1b5a455c0cb0b6d 0xf4c1be46d78906 0x87c18848ad879e) (w 0x22c62f386bc915f 0x32459c0f30165 0x22de03388b580be 0x176245cc8a90dc5))) (q (q (w 0x140a06ec0dd000a 0x12d22ecc6590d4e 0x120c36b86a78eae 0x93c13946d788a2) (w 0x15a437548bb8196 0x22fe24184b4917b 0x9ec13348c188a2 0x2316044813e9187)) (q (w 0xdba45fc455117d 0x11d419a48c786a2 0x128c24f8384866b 0x232e2aa82709193) (w 0xc8a449c05f1125 0x12ea466c2f304f6 0x33c45548cf87a6 0x234607b877a9157)))) (q (q (q (w 0x18e2469c45d0975 0xa5614a82e7038e 0x10a246ac5390975 0x15bc2bc44a38946) (w 0x3246cc2b111af 0x1632079c0f301ee 0x164246dc1f103e6 0x236a46ec1f103e6)) (q (w 0x7be0f881ef1196 0x199230dc5bb0c35 0x9c21edc3db0c22 0x9a2308c24d05c2) (w 0x74c2bd466584f6 0x232e15588d683a7 0x199246fc055020d 0xb341334665859a))) (q (q (w 0xc92471c27b11c3 0x15cc2c748e585ea 0xebc2c5458f85b2 0x20ea1d7c4890972) (w 0x2ac202483b809e 0x74e0ea81d28157 0x239e083882d0365 0x23a610682150c2d)) (q (w 0x6c2174c63905d1 0x163c3c846398faa 0x1784321830a8b1f 0x20fe41f81068fab) (w 0x10a236ac6d5061d 0x9ca475c0f31192 0x208e38687291046 0xca2476c2fb0b2d)))))) (q (q (q (q (q (w 0x10a2477c24102be 0xe12478c0c90686 0x11ea479c3df07ce 0x1a9c38248f58706) (w 0x20fe41f830e8d4f 0x1a8247bc56b1015 0xaf43e948f98c66 0x120c32e47d388c6)) (q (w 0x1dbc25a48fb8912 0x6c441681048edf 0x21ac1028818905b 0x8260af88890412) (w 0x12d2444c45d0969 0x8bc0e748fd88c6 0x1a2425c423b8476 0xe12480c10711ff))) (q (q (w 0x2e40064903869a 0x241e40f84b6920b 0xaec27f881b0621 0x208e16e88229213) (w 0xc3a412c5e11049 0x208e16e88230c7e 0x1012485c0b9082d 0x243e25a890d8ece)) (q (w 0x162a363c6c704d1 0xe123abc4b50eae 0xe0423c4911811a 0x74042447988fa) (w 0x22c00ec0a10146 0x20be0a7882e88fb 0x244e24d83dd0989 0x78c01183a30109)))) (q (q (q (w 0xd6248ac09d0146 0x11c420d49178782 0x19e435b853a8837 0x246e283854e9233) (w 0x19ce25a86730845 0x202a48ec5110b01 0x1d9443d82c10aa6 0x247e22e84b50d0e)) (q (w 0x2082490c5d11159 0x462491c22307b2 0x1740ac892581ca 0x249e28b859080bb) (w 0x207e2a0881f0975 0x24a645282ef064d 0x15ea495c3cd06e1 0x60426847158e2a))) (q (q (w 0xf34051492d8a12 0x30442e492f8116 0x24ce28e858a9263 0x24d606680d10b7d) (w 0x137a2fdc5fb0cb9 0x22a4191475f8ebe 0x10cc429493782be 0x1c2c34b88689273)) (q (w 0x24ee1fd867290d3 0xc4249ec4530902 0x13120e9c2bb03a6 0x110c202493f87d6) (w 0x34c2124443887a 0x104c01384149283 0x229e0a488a69287 0x117c3f2c7e50201))))) (q (q (q (q (w 0x55408049458292 0x252622f840a928f 0x252e24382dd0ced 0x119c15e84011001) (w 0x20be243882e8803 0x165a4a6c7a904a9 0x81c09f45278a4e 0xf3425f494f8b2e)) (q (w 0x167e2cf87ba92a3 0x16023ddc49d0b2d 0x19f24a9c511059e 0x56c193468f8d1e) (w 0x255e0ac87c692ab 0x25662ae861d04a9 0x1be0ac806f0225 0x256e32087651291))) (q (q (w 0x1df24aec21d061d 0x1414268495f8ad6 0x258e12e84d092c3 0x259635086330f99) (w 0x203a4b3c42b0669 0x1cd4191496982a6 0x25b6160825492d7 0x23424b7c35706e5)) (q (w 0xd543d949718932 0x44a4b9c43701da 0x91c4b6497581ca 0x25e624e84c292ef) (w 0x25ee282823f0a9d 0x144a331c06b0cc5 0x124c226497d83d6 0x25364a6840692ff)))) (q (q (q (w 0x9ca4c0c33906d9 0x2616123898385ba 0x16424c3c21f0a81 0xef42a447598eb2) (w 0x13cc4c049898a9e 0xc2a4c0c34d07be 0xeec1b7498b829e 0x3b42148063131b)) (q (w 0x26461f58376931f 0x1f120cfc19f0381 0x18c08c40b7816e 0x1e2a4c9c0eb0233) (w 0x16642bf478b8b4a 0x57408b49958a0a 0x5f405a826a932f 0x266e09082a29333))) (q (q (w 0x1a524cec27d04d1 0x103c26a499f84fa 0x2686033836e881f 0x21124d1c72504e9) (w 0x89c3c14845868a 0xf0c01f83588f07 0x1e424d2c36d06ee 0x6124d3c2e105c6)) (q (w 0xf841e540298052 0x26a62b587568797 0x2b442d49ab88ba 0x25fe235897e90b7) (w 0x26b61ee83e50709 0x1c34069872504e5 0x18f412a49af8e16 0x15ac16087c28c7b)))))))) (q (q (q (q (q (q (q (w 0x26c603881128f87 0x26ce10383c90a55 0x6ea3eac7d50201 0x179408341e183c2) (w 0x15c10e883e936b 0x1ab606086ac907f 0x702396c42b0e59 0x1ed20bdc17b003e)) (q (w 0x1ddc21147b58b4a 0x26de02b81068eef 0x20a23fcc7f90845 0x10ac3e248298302) (w 0x15ac243858a9373 0x26f622e87269377 0x1e324b5c15b12d5 0x41a4dfc287058a))) (q (q (w 0xbbc08d49c1828a 0x46e49488a51032 0x20e2494c3390831 0x10dc3c249c3889e) (w 0x27162d2871e8f0b 0x233a4e3c0750225 0xa344aa48cf88b6 0x2726114887692ab)) (q (w 0xebc1d585530c51 0x272e3d48404875f 0x14b24e6c34306e5 0xef62a4854f077a) (w 0x25f24e7c4711271 0x10b44b843a5874a 0x254e2ce895292e3 0x2da429c42b10a5)))) (q (q (q (w 0x10cc33040b7886a 0x198e21b86628cc3 0x26624bec42b1301 0x53c3e949818516) (w 0x46e2d0811a8fa7 0x1dfa41fc151107d 0xdfc47a477f8292 0x242610d890891eb)) (q (w 0x266637380730dc5 0x274637380650019 0x116e228845b06f9 0xa9420287a904b5) (w 0x274e2bf8581089e 0x268a4eac0d30e81 0x1c1a4ebc70d0e16 0x204a390c1010e42))) (q (q (w 0x1372409c5550ab6 0x33421147dd8fba 0x2c00380c693b3 0x185433f8490818f) (w 0x19fe06089048c2b 0x19fc20c835b0829 0x354127827486b7 0x7460e881748833)) (q (w 0x19fe07180b5022d 0x24ca482c19b0375 0x7542ec49338aa6 0x36a0eac53b0a82) (w 0xde1398271006e 0x36e02180470851 0x9c601d803f0851 0x162a4d0c33b1341))))) (q (q (q (q (w 0x1e424edc5710916 0x15fa4eec48b091a 0xe2c25a49df8a22 0x77c2a5438b8972) (w 0x16cc2e641e783ce 0x17f202dc05b0b9b 0x65a4f0c1730b7a 0x243a0cbc6130c02)) (q (w 0x1642300c48108a2 0x34c39049e3890e 0x142c1f3854693cb 0xc4416b88e893cf) (w 0x53c47e48e98616 0x9d42ac84dc91fb 0x27ae31989e98d2e 0x824f6c5050a9d))) (q (q (w 0x71c17449ef8512 0xba613e8266838f 0x19723e3c4310f8d 0x21424f8c4850902) (w 0x214638987a308ce 0x9ca356c27d0d59 0xd2a4f9c24701a6 0x1fda1a5c65d0c9e)) (q (w 0x15ac38e464f831e 0x27de2f3810293eb 0x138a4fcc4ff0f21 0x34c21349fb8686) (w 0x134401484ce93fb 0x27fe057800c8053 0x34c4114027804e 0x272411c48702aa)))) (q (q (q (w 0x39c3994a01810a 0xc22501c075086e 0x16d42eb47718ee2 0x1662e680588baf) (w 0x17361a380d710f9 0x10a243ec155061d 0x19bc0d64a0581d2 0xf40da81a2940f)) (q (w 0x6d628d87908347 0x282631382b70e11 0x27d616e89f50dbe 0x16f23b7c76f0621) (w 0x1c943494a0b9076 0xb74069895f0cee 0x1a4e24389fc8cef 0x217a392c8ab0201))) (q (q (w 0x24cc210485f885a 0xfb425f43ab8756 0x257e2b588789267 0x130a418c4631061) (w 0xb6430b49fd87da 0x5bc32d4a0d85be 0x154426e4a0f84b6 0x284e28b88791423)) (q (w 0x173250ac0710145 0x7ec26e45cd832a 0x55c4ae4a1783ea 0x2866020813892bb) (w 0x28c1e2808906b1 0x940624a1b86e2 0x163250ec66511c6 0x7440d84a1f85ba)))))) (q (q (q (q (q (w 0x542d841d1835e 0xec400a87fa9443 0x41a511c4250206 0x110c5114a25802a) (w 0x101420383910e0e 0xad412d4a2387ea 0x28a62d48582944f 0x16c244ac5051129)) (q (w 0x1fa6510818f0fd2 0x1572510c43712ad 0xc06c42998532 0xe4422d87fb0bb6) (w 0x1e3c49340d988a2 0x83c30944519426 0x5bc159825a841f 0x28ae17983268f1f))) (q (q (w 0x28b6123816f0e31 0x83a32fc5bf0cbd 0xe442d8420f842e 0x21a10bc405080e) (w 0xa24132408783f2 0x24fe21b893e83f3 0x96a517c3930bb1 0x1382518c16f057e)) (q (w 0xe4430a4a33831e 0x28de27584ce946b 0x157251cc5110309 0x1844107455d849a) (w 0x6a62db80590352 0xa62107c14d0975 0x15bc2ae4299849a 0x18460c581ac8abb)))) (q (q (q (w 0x1e0a51dc2db0c2d 0x168c1958327058a 0xb2c1774a3d85f6 0x1d427c8990947f) (w 0x29063c1832a9323 0xa344b581790385 0xc9c1758782851b 0x1e0c36242eb865a)) (q (w 0xbae17582c70d86 0x1f8c293c3030a4d 0xc0c0e746c584d2 0xade15b857a92d7) (w 0x1352019c0330849 0xacc30b4a4389de 0x16643624a45854e 0x264621b89908d8b))) (q (q (w 0xbfc2cb89b3027d 0x253a523c1cf0abe 0xba24a7ca470606 0x3ac3d04a4782fa) (w 0x8ac11b81ce8f43 0x292e10d81729493 0x73a499c4371265 0x85a17ec30105fa)) (q (w 0x8043f143018036 0x279c2c0854f149b 0x122285c50b07ce 0x1cca047c19b011e) (w 0x13e42a649e7886e 0xc0412b454d87d6 0xc0412d4a4f880e 0x6c15989e08603))))) (q (q (q (q (w 0x13e44d2854c94a3 0xa8c0e7454d847e 0x1f8c17e87ae934b 0x58c17542d185a2) (w 0x1e0c0e14a538b52 0x29560be89bf09ee 0x1cd24bac06112e9 0x8ce4aa832d0466)) (q (w 0xb3c1638783113d 0x221e178888692ab 0x279a512c1471449 0xf340ea49e780ea) (w 0x75e0eb817294af 0x324cbc0e7132d 0x1c02078c0f501e2 0x117c48640f58ac6))) (q (q (w 0x99a417c3f5105e 0x67417e817703c2 0x2d400680610f42 0xaf443941e18176) (w 0x13dc0bd47a18ad6 0x3c436387e30332 0x21ce1fa87a10dfe 0x2bc17e87af1349)) (q (w 0x1b1c17480c502ee 0x7841ff887305a2 0x267c1fa87a10dfe 0x3ac06241e181ea) (w 0x3d2168c0ad000e 0x1e8615285790ad6 0x21ec3d886d1133a 0x21ce33286ff08ce)))) (q (q (q (w 0x1ec436887a1148d 0x287437f846710f6 0x2b4168800d0176 0xfd4377887307fe) (w 0x206444387ae85a3 0x27fc15147a18596 0x1ebc13c81cf033a 0x1b1c1748177110e)) (q (w 0x1bbc43982d10f42 0x284a0bbc1e107ea 0x19e42e0869d0dba 0x5de0bb86e8833b) (w 0x7fc4e880ad04f1 0x13dc0bd81bd0382 0x6640be899f034e 0x5ee37f8a470fc6))) (q (q (w 0x5dc0dec27d0dd1 0x121c22e874082ef 0xb46415871a83c3 0x2502174c3f5080e) (w 0xec41d683b51232 0x1d7c4a043b58c2a 0x57401080de8ebf 0x12ac372873d0f43)) (q (w 0x21ec0a382d09057 0x279a168c3f50dca 0x126c1c2482b9056 0x98c482800c90e7) (w 0x241608980b50176 0x20d2415c0fb1055 0x2452486c6e5028e 0x18400649198112))))))) (q (q (q (q (q (q (w 0x271c48280b50176 0x25062508384920b 0x252e243894b0e0d 0x267637282a50fa9) (w 0x288a4d2c2230dc5 0x18c43b285e50b82 0x20ac16846318c56 0x324e3c6f90dd6)) (q (w 0x25d64ba811300d2 0x70c16d820b0619 0xe5c0ee84f70f22 0x1b443de88d90af6) (w 0x1ec403086490bee 0x2ec43d800d0ce2 0x24f433984850d2a 0x5f44c082bd029e))) (q (q (w 0xc3616883f508ba 0xe5c14f84850ec1 0x4c447e85790af6 0x17dc34386d10f7a) (w 0x180433887650f62 0x35415e814f10f6 0xfd44e3845d061a 0x37a186c1770dd6)) (q (w 0xc8c40c89051132 0x784380815b05f6 0x26fc3c1882b0df2 0x15e4152826683c3) (w 0x3fc0258a548ce7 0x1c0451e814301ff 0x1ec436886730ad6 0x5f41fa846710f6)))) (q (q (q (w 0x52407f46738dca 0x1b9433986f908ba 0xc3437783f503c2 0x340308a5481ff) (w 0x56c4c089750176 0x3fc06480d30dca 0x5dc375830d0dde 0x141427a84d081ff)) (q (w 0xc364ce826683c3 0x1a0418682dd0921 0xec423284590caa 0x51c326890d13ca) (w 0x1bba186c6e507ea 0x20ac186849191c2 0x1bfc0be86eb0956 0x13d63f1878c861b))) (q (q (w 0x1c2c2128343011e 0x3406f866700c2 0x26041fa80bb080a 0x2432047c45f0d2a) (w 0x23c24883f508be 0x1bfc0be830d0df2 0x135c3b28838811f 0x248c25d84fb0d0e)) (q (w 0x78437186fd07b2 0x5f40a7845f00de 0x7040cd84f480df 0x2ec006806109ee) (w 0x1be44c083f500de 0x12440be80c913ce 0x1bfc04780d30dca 0x5dc375817d01fe))))) (q (q (q (q (w 0x70c0fe84f480df 0x1d427b808f8382 0x20441b640ff82fa 0x179c19783430d22) (w 0xdf42e685be8337 0xe7c289430d8e06 0x23a1cfc4d509a2 0x61c0e0408f82fa)) (q (w 0x13d610084e28923 0x1c6a32ac9f70cf9 0x15542c64673904a 0xc32340c72904e6) (w 0x1b2a186c70b0d2e 0x1a5624283cf068a 0x12423b0c4fd13f1 0x1bc374449182da))) (q (q (w 0x1f8e0228a1880df 0x9dc45d803100b5 0x17740a886330206 0x1c1c4d789e50cfa) (w 0x138c37d403181a6 0x20ae00a8406904b 0x69c1fa80310206 0x19d43b2867d0bce)) (q (w 0x1bba018c0d30e0e 0xb46375828705a2 0x1bf441cc213061d 0xae43c586470c32) (w 0xec41be85e50552 0x119408087d5133a 0x34c21e81470c9a 0x113c37f86f90dca)))) (q (q (q (w 0x14544fd86fa8f17 0xc43c5890c8fab 0xc637280d307ea 0x1f9421e84650769) (w 0x1bf419784fb13ca 0x78426a84d1028e 0xfd427b803105ba 0x1bfc0be86e501a6)) (q (w 0x19340cd87e48063 0x10e427b845f128e 0xb4401884ab02aa 0x1bbc37586e501a6) (w 0x5dc20e83ff050e 0x1ba40d3806f0d7e 0x1be1a388368063 0x170434e86dd10cd))) (q (q (w 0x123428f84210cf2 0x2d40064177868a 0x141c19b84d28337 0xb46253894083c3) (w 0x20d21dac44908ed 0x144439a443d828a 0xd62288c581064e 0x147e1b983770772)) (q (w 0xdf23c5c51509c5 0x18c44f947e5926a 0x15ac431483781a6 0x134a431c6ff0062) (w 0x219e27b817f067a 0x1bea431c86301e9 0x1ec451148998abe 0x1874312870b0bca)))))) (q (q (q (q (q (w 0x1aba482c70911c3 0x218c375893d848e 0x40a431c0310dfe 0x6c00987b90bbe) (w 0x24124bac7db1283 0xb7c0cb490581a6 0xcf40cf851e832f 0xa1407080eb02fe)) (q (w 0x1352070c07509ee 0x55c49140eb867a 0x1ffc3d4872e833f 0x238412a47a9848e) (w 0x26060fe81a49247 0x13bc13a84910f0d 0x1246123863111c2 0xa524cec5670df5))) (q (q (w 0x14c433541f583ea 0x11741fa856b1376 0x1d9439486870962 0x11741fa84050cce) (w 0xf6425d4295890e 0x1b74228453182a6 0x170633c85c10d3a 0x1ffc22f81491005)) (q (w 0x158c3d486ea8cf3 0x200e48286ea8dbb 0x1d9e20287670961 0x1b8c1ec814d0f59) (w 0x158c37547ad847a 0x26be0698834920b 0x1f6a4ddc7a30e5d 0x1e2a3edc347068a)))) (q (q (q (w 0x20bc377478b8686 0x9cc4dd862a937f 0x271e3d486f89377 0x27de12382dd1375) (w 0x32407089f98dd6 0x1bbc4f38437083a 0x1d9452740e18b52 0x26fc37c49e78f46)) (q (w 0x1b0c14649bf81c2 0xf34371823d1392 0x56c25a84b1029a 0x1ffc22f87650d0e) (w 0x38437c8487137e 0x218c01883f509ee 0x88c18740e180ea 0xfd43d449bf82ae))) (q (q (w 0x166c36e86f89393 0x15d4070875d0e02 0x1b941fa803110c6 0x17262e4830881c3) (w 0x26ea36ec08d0145 0xad44a649bb848e 0x28ba4ffc24713f7 0x88c18485430566)) (q (w 0xddc1e683ed0dc6 0x190435989ff065e 0x26ec06b80d513ce 0xfd4246848b09ee) (w 0xc412388630aea 0x1ace37c82dd00ea 0x249c2c881870fa9 0x19d436c87fd100e))))) (q (q (q (q (w 0x3544f384f70c56 0xb7435986b901ae 0x166c2d287010dfa 0x218c1fa86f90e7a) (w 0x1e9412381a7088e 0x1ace372803101c2 0x8a611a8229039d 0x1b943d287a90d65)) (q (w 0xc40d380e1088e 0x1a3c38340e187ea 0x16a424386f8846b 0x1a3e2ba86ef0eba) (w 0x177c33a80330205 0x11944ba403381a2 0x1cbc486825b0496 0xfd447080fb056a))) (q (q (w 0x123401880e10d1e 0x1be42cd87010916 0x16f4506410390c6 0x95452882568d67) (w 0x1f5651282168f4b 0x27ec3d286250f62 0x69c1fa89e70bbe 0x33443180310d1e)) (q (w 0x289a3fec0e10206 0x1d9420382170036 0x136c35086990c4e 0x15642b386fb0a2e) (w 0x33420f86eb0ffa 0x1a3c1fa810301a6 0x169437e803101c2 0x218c37c859b0e02)))) (q (q (q (w 0x96c52588408207 0xdf415a81470bfe 0x1d9420384050722 0x4068803311c2) (w 0x1bf4246848b0206 0x1be42cd85a50e02 0x218c34781a707ea 0x1baa000c03101c2)) (q (w 0x1a3c01885631392 0x218c00084870e02 0xce06989048003 0x284a081c1470e41) (w 0x159c37d8927032e 0xa9c33386970e52 0x1e9412a84070566 0x1bf401881a707ea))) (q (q (w 0x1c042d486ef0b4a 0x443186f90b36 0x34c37580d1019a 0x1f54203419781c2) (w 0x18942f287b1054f 0x1d94153441f87ea 0x21e436f86d90bce 0x65c2aa85670df6)) (q (w 0x33406886eb083e 0x1bf41fa810301a6 0x1c042d486ef0b4a 0x443186f90b36) (w 0x159c375419781c2 0x136e1fa8678854f 0x3840008679032d 0x11cc1c2400187ea))))))))) (q (q (q (q (q (q (q (q (w 0x11ac1c240e188d6 0x1cf409b84c11226 0x6541a38832832f 0x1be439e81368bff) (w 0x244c24a83848f4b 0x1ff616b8a3a8fab 0xb3c16387351481 0x65a119c15b0466)) (q (w 0x65e37c86e502ba 0x1cf40cb87a50fa9 0x65e37c86e502ba 0x1cba3d2c8630002) (w 0x1e923eac44f1396 0x1ea437580f5105e 0x1e963d2803107ea 0x13dc1ec897b0df9))) (q (q (w 0x244e34384b3079a 0x1e9437784470465 0x443181a70dca 0xb4c150844c8f4b) (w 0x192c19949758b06 0x96c32e87b91282 0x40447084650bbe 0xad407d83f5121a)) (q (w 0x277c4ba464b828e 0x130c1ee83e5070a 0x1d9418087b89283 0xc4432083018f46) (w 0x58437182230f73 0xfd44e286fd1282 0xad4182800104a2 0x344066847f028e)))) (q (q (q (w 0x1c04246848b0c96 0x1bac37c88630ac6 0x17a24a0c0310f4a 0x4c4008811f0b6e) (w 0x179c2fb81070266 0x1f5420282490ce2 0x3340688941089e 0xfd4246848b0c96)) (q (w 0x1e940a38031056a 0x92637585630e02 0x107c31e801304b5 0xc4408382df0436) (w 0xc0432085df0616 0xad41fa89c50dfa 0x1c8406880cd0e02 0x25060a386f90ac6))) (q (q (w 0x4cc00981d913c1 0x189c2fb810704b6 0x113c20286710bce 0x1c8406680d11282) (w 0x218c0d383f50492 0x51c01882b50dd6 0x121c07a42498f4a 0x1bac12486791283)) (q (w 0x1c22124c7a507ea 0x8d4183867d0c4e 0x34c12389e50e0e 0x1cbc366871a860f) (w 0x1c224bac247028e 0xb6c3d186190566 0x20d42ef845b05ae 0x5544a384850e22))))) (q (q (q (q (w 0x1e944ba82488567 0xa0452942498062 0x218c12486ef12f7 0x269c15f87089377) (w 0xe441d887a30c2a 0x193438888350bbe 0x10ec0a2871b05d2 0x1b8c1f283dd070a)) (q (w 0x34c1fa89fd0986 0xf9637c816308fe 0x1c2411e82d51009 0x18cc31386e313e6) (w 0x20d42028671028a 0xfd40b183e5089e 0x1c221f2c0d30df2 0x1d0433e86270252))) (q (q (w 0x34c1f289e50e0e 0x437c89bb0dd6 0x92437780310f4a 0x117c3b289128063) (w 0xfd40af86e30ffe 0x250414082eb0286 0x117c0a488348253 0x4a437580d30c2b)) (q (w 0x1e9412486ef0062 0x643183f50002 0xd1c43485dd0201 0xfd4159403181a2) (w 0x136a159c0d3060e 0x1e7c3844307890e 0x108c227867d0c4e 0x160a3cfc3f50e82)))) (q (q (q (w 0x5c451647a5889e 0x17fe06b85fe900b 0x199c31982991009 0x95c0b8865f0ce2) (w 0x91c338862704aa 0x6a43d8882a8533 0x95c0d681af0c4a 0x181432782e1100a)) (q (w 0x63c12389e70c56 0x108c06484508353 0x114638586970e52 0x12ca302c95305dd) (w 0x1cd232fc32b0286 0xcb6193832d03ca 0x26da2e3c1530b8d 0x203c344882b82a6))) (q (q (w 0x1954383480f82a6 0x19c43138a0e8cab 0x18c413a486381a2 0x283a489c0d3048e) (w 0x26ee32a88e1009e 0xa62402c80504ad 0x21643a0803901aa 0xa661fa87ff08be)) (q (w 0xa624e4c7a50e81 0x437389cb890e 0x278637d855f0e02 0xa0c37582890dd2) (w 0x1fe24fdc1970dca 0x1c024ffc0d7031a 0x4373868f0532 0x157c4fd85a90df2)))))) (q (q (q (q (q (w 0xa2414186e90dd6 0x1b9a4fdc6fb0dca 0x27841534a198532 0xb3419649e18df6) (w 0x2784374832d82b6 0x226a4f0c9fb0dca 0x27840cb4a1d81ce 0x1a3c0008a1893c3)) (q (w 0x27843ae85a90df2 0x286637d82a70aea 0x145412281fd09c5 0x1adc26885410302) (w 0x2084345834309f6 0xf640a684b11086 0x2802048c20b0122 0x4fc25483bb06fe))) (q (q (w 0x2bc06f800d0112 0xa8c09286c704d2 0x1b8c45c80710472 0x1bf42ce841d0122) (w 0xb342d486f90b4e 0xb34191831909da 0x20a41fa873502b6 0x2864374845f09da)) (q (w 0x27ec37d86e50002 0x1be434785750eba 0xd2a048c9e10b52 0xf4c1d5853513b6) (w 0x272c22341fd8962 0x8e637282830dd6 0xc662678a3909a9 0x1baa1d5c2330dcd)))) (q (q (q (w 0x1bec24385670532 0x8e611c86e50756 0x1c2c394868703f9 0x199c3b2803903fb) (w 0xfd43ff88590e82 0xd9c0894039890e 0x117c01c4299822e 0x24411c85a70dfa)) (q (w 0x1be42d481968073 0x1c0201cc0390473 0x1bec01c83678abe 0x1b94144832c8073) (w 0x14d6031800c865b 0x1014333876503f9 0xfd43a080d70b72 0x60c26a41fd8df2))) (q (q (w 0x7f415345b9867a 0x169c37e86fb0b52 0x1a3c2d486f908be 0x2442ba832d0eba) (w 0x160a01cc0390dd2 0xca40db8a431386 0x6de36f8a128123 0x7f63fc80d50351)) (q (w 0x1b9c0c78197090e 0x1ba412385ff0002 0x1b9414186eb0512 0xcf44e6432d87ea) (w 0x42c08680df1066 0x56c168894f0192 0x1bac14486e9048e 0xf0c1b747f98506))))) (q (q (q (q (w 0xac122852b0132 0x42c084810d01be 0x165c26684cb0402 0xb443fc8329129e) (w 0x18142c0850f02b6 0x63c196870112a6 0x13641fa82830dd6 0x222c00086e70dca)) (q (w 0x1b940ad85108133 0x222c37e40998132 0x8cc372410989ce 0x26408486e7088e) (w 0x27fc0fe40998072 0x1bac085c18f048e 0xfd414482830dd2 0x43600086e70dca))) (q (q (w 0x437383f50215 0xd0c49585408217 0x1f3c314820b0346 0xbcc13c85c10646) (w 0x1ac428b84d901ce 0x36420341a388a2 0x18a42118347080a 0x1b9407385c1108a)) (q (w 0xfd437584510cce 0x4342d486f90216 0x284a06cc5a70dfa 0x1fa2085c6970e52) (w 0x1a1420184b107a6 0x117c08586030cce 0x18a4211834701aa 0x1b9c1fa818f033a)))) (q (q (q (w 0x24542c241fd8002 0x1b8c0d18089099a 0xcbc0a1814d079a 0x100c25a84b100c6) (w 0x199c342800d08be 0x238c22880bb016a 0x1ba40fe86eb0cca 0x1b941fa810d01b2)) (q (w 0x16a437c85a70dfa 0x1bf43d6828c81b3 0x1d42d486f90b4e 0x36427284e70dce) (w 0x169c3ae868f0dfa 0xe42ba86e50132 0x1ec43ff81968133 0x36612382550c4a))) (q (q (w 0x1b941fa82830dd6 0x18743868418821b 0x91c2ff82550352 0x28720d1c3f5031e) (w 0x1b940d186eb02b6 0x600086e7021a 0x1c0448283f501b1 0x1b0c15280390002)) (q (w 0x604c82cd0dd2 0xb3437482a50219 0x1a1c32f40d98132 0x153c3b28205079a) (w 0x121c22f87ff0a92 0x1bf411d82390a0a 0xeac27283f509ce 0x8ec3cb410d8dca))))))) (q (q (q (q (q (q (w 0xeac27284e70dfa 0x406c810d0e02 0x1b0c37282c70072 0x1c449740018132) (w 0x53434386e30962 0x117c3ff890f0eca 0x1a3c18f83210df2 0x1b9436180010b52)) (q (w 0xa3a000c09907ea 0x69c12880398ace 0x26637d800101f6 0x1b8c33885e71055) (w 0xfd43a2815f0ffe 0x20dc17986ea81b3 0x43606c832705aa 0xf9204cc0010132))) (q (q (w 0x1d9404841a3890e 0x8d40a1867505aa 0x91c0d189e50e0e 0xfd414086eb01a6) (w 0x195402584908123 0xbaa0d4c0d30346 0x1bac09481fd8e8a 0x24600080910352)) (q (w 0xd9a119c61507c9 0x1bec04c86e70122 0x26624386b88123 0x50c4f284870e89) (w 0x11cc48880a2846b 0x27f411cc3ed08d6 0xa3602580570dc6 0x1bac243814913c9)))) (q (q (q (w 0x23404e42eb84f6 0x11ac2398385010a 0x12c37183ed0b06 0x34c4f28655028a) (w 0x80e10184f4863f 0x4f404e80b11169 0x80c122808d027e 0xe14042834f07ba)) (q (w 0x1e64194846b08e6 0xbac37c831f08fe 0x222c13d86eb034e 0x1cd427685b91052) (w 0x42768829046a 0x1ba437d827b0dd6 0x8d415340b18122 0x20a439a8001064e))) (q (q (w 0x1ba437d80b109da 0x2c637d83670122 0x1b9c09ec2870f19 0x24604886e90162) (w 0xb340d380390df5 0x1c24153403981f6 0x51408385df0f46 0xe419588b900ae)) (q (w 0xa9437d80d90e6a 0xb3437482c7059e 0x200a01cc0010122 0x6a415340b18502) (w 0x1c0401c86e70162 0xa9416686e90abe 0xe637d80010122 0x434784db0df1))))) (q (q (q (q (w 0xe601c80918b52 0xb5437580d30131 0x57c45c8937119a 0x48406240998dc6) (w 0xbb415186c704d2 0x3ec1ff880f0132 0x1b8c02b89c08133 0x179c09f808d0353)) (q (w 0x10141c286710936 0x28a4227846b08e6 0x1be44e480c905e6 0xa3c06c83f5060e) (w 0x3ec0d386e9021a 0x14a41e542038002 0x21a43718343045a 0x20d41c28667028a))) (q (q (w 0x113c2358473080a 0x160c122c4d907ea 0x179c0d442eb8212 0x10141c28671011a) (w 0x28a4227846b08e6 0x145c17580c9027e 0xbcc194888b0dfa 0x80c23f89410df2)) (q (w 0x162406c810d051e 0x1ba407d81a707ea 0x63c489410d8002 0x1c042b186eb0353) (w 0x43600086e9021a 0x4101c7a513a9 0x9142c386b4851f 0xb542ac83290416)))) (q (q (q (w 0x145c318827704ea 0x1be43a2888b0dfa 0x63c147847f090e 0x1624084800101a6) (w 0x2643a28326848b 0x222c0c086fd110e 0x26613d800111c6 0x2644a087451455)) (q (w 0x43412286eb04f6 0x1d4c22789d48133 0x199a122c5630dd6 0xa3e202867113d6) (w 0x11fc147851511d9 0x113c08483f5048a 0x1bac0c780d30ea6 0x43404c87010ac6))) (q (q (w 0xa040fe40998002 0x410186eb0252 0x1be44bd86ea8213 0x408484870346) (w 0x43609e86e88213 0x42604c86e70212 0xfd411980d30f3d 0x1bac086813d81a6)) (q (w 0x1b9c08487010ac6 0xe404880010132 0x185443187fe8123 0xfac44a409987ea) (w 0x143c1f6847c8213 0x113c0a2857f0dc6 0x1ec410b840511be 0xc042ef8a0f0c4a)))))) (q (q (q (q (q (w 0x344066889b0636 0xb3c1fa89bb0192 0x26437c81a90dd6 0xa9437486c303da) (w 0x8ec084410d859a 0x7f627386fd0347 0x1ba0d1c2c70345 0xfd44708a0f0322)) (q (w 0x17944e0406f8a2e 0x22c312828d0dc6 0x226c09f8a0f0636 0x1bf403780c901a2) (w 0x1cd4086847f0346 0x6a437582cf01b2 0x7b404c86f903fa 0xa9416686e90d86))) (q (q (w 0xe404882c70002 0xe40d486eb01ea 0x24416686e90002 0x4a411a86ea8073) (w 0x255439a86f90656 0x416782a50162 0xb1c3c182cd0dd2 0x1c0409e890480df)) (q (w 0xb34374800100de 0xe604880390dce 0x16a434786790df1 0x600083f50072) (w 0xe63c381d70e11 0x502037c6cd04b5 0x437740918192 0x26611888768003)))) (q (q (q (w 0x10ec125838f0fb5 0x25343ba87430ed2 0x134c0f0832f08ee 0x5b40b886fb029e) (w 0x274c22782a50abe 0xfd41ff871f0b02 0x12ac27980010a0a 0x20bc38040b19282)) (q (w 0x1ba400080b101b3 0xa40ef84d08163 0x13cc28286f90212 0x25d40cb40298162) (w 0xfd401486eb0f52 0x1e2a014c6e90002 0x36437c40b1830e 0x401485a50b32))) (q (q (w 0xbfc4b540298dce 0x4363c7865a81b3 0x210406880cd0f71 0x24d4080412987ea) (w 0x68e32c8a0c827b 0x87c18788df0d65 0x19520d4c5e70c92 0x40a0ebc0d1009e)) (q (w 0x33449141df819a 0xd1c33d41fd8496 0x2101c4e70322 0xe342ec41df83be) (w 0x2792118c9870a7a 0x13c082423382aa 0x916313878e846b 0x8c2125c0cd0cdd))))) (q (q (q (q (w 0x19b431386b70f1e 0x1cba118c21f0ce2 0xa3612382dd0ee2 0x1722167c2470e5d) (w 0xbae32c85d9141a 0x150417582450d79 0x84c5224245843e 0xbfe34b8a3285d7)) (q (w 0x1ffc15a814f108d 0x1b9c01486fd043e 0xc6e1fa80010dd2 0x1baa0dac5190369) (w 0x40cb856312ea 0xc6c18fc6f90b36 0x218dc7010dd2 0x1dc412d4327905e))) (q (q (w 0xcb615a80008657 0x51c09443ab8dd2 0x437e821f0dca 0xeac01486e90dce) (w 0x159c14686ea8253 0xc6c37e821f0756 0xa437486e70002 0x276c1a282308757)) (q (w 0x199c38587290842 0x1fea1a2c51709ce 0x5de0bb832b02e2 0x52c1b780710dc5) (w 0x261c1888343079a 0x1c2c35b86410842 0x43430e86230f46 0xe4422c817705be)))) (q (q (q (w 0xd142038405065e 0x87c2ba83f50406 0x43628b84e70002 0xe4422789510489) (w 0x8c40ae8407080a 0x43423f848d0916 0x145c094873b065a 0x1be41d586fb09ce)) (q (w 0x1b9c2ba83f5064e 0xa437e831b0dd2 0x13cc0f040298002 0x4a60b38932821b) (w 0x4220b3c2851405 0xa1c52a41098b4a 0x3fe14580fe82ef 0x5ea0f0c4671025))) (q (q (w 0xfec300417b84fa 0x8c616088508407 0x9162a38a4d0b01 0x6c446780130619) (w 0x18343438419035a 0x19c433387650c66 0x63c1fa84050406 0xfd4487420389ce)) (q (w 0x14144b1888a84fb 0xa2e1c8834a850b 0x1c34340430d831a 0xcae06989f68637) (w 0xace00082b31209 0xacc193c3270e01 0x502159c6e50df2 0xf241e3888b0542)))))))) (q (q (q (q (q (q (q (w 0x151c524838501e2 0x424235847310ce 0x143417e89c50a0a 0x1bac12484e507d6) (w 0xacc00085a512ea 0xa8637486e50052 0x4380832b054d 0x12ac18f86e90dca)) (q (w 0x21ca17ec6e90566 0x107c12a432b892a 0xc0436c88790aaa 0x40c0ef80d1056a) (w 0x1dd2081c00107ea 0x16f4232833100fe 0x84c16c8a0d13ba 0x51c3dc830b0436))) (q (q (w 0xfd406883010c82 0xcb40fe864b0002 0x1c04081848b091a 0x1bec18f86fd0002) (w 0x1b9415984ab05fa 0x3d203fc2a10dd2 0x59c00086f9105e 0x271a081c02900fe)) (q (w 0x1bac00086e907ea 0x84c30741678206 0x256414685730436 0x13a435184c9056a) (w 0x1bf412381a709b2 0x269414641df8e02 0x249c23f82b50252 0x1bec2ff89e70db2)))) (q (q (q (w 0x35416e824903be 0x1f544e286fd13ee 0xa403f83f5048e 0x1ba400081670e02) (w 0x12ac18f81030dd6 0x1be2014c6e902ce 0x51c372407f864e 0x141427982448207)) (q (w 0x169401483eb0212 0x85a0efc07f02cf 0xc4446f81db0cd2 0x87c32485e70352) (w 0x239a0d4c4e70a2e 0x101c10b801b002a 0x87c27381a90ce2 0x3342b386fb0353))) (q (q (w 0x77c37e83f50e42 0x1b9c0eb87010002 0xa4375857502f6 0x3340d441d78dca) (w 0x139c28b803107ea 0xe340ed81a28063 0x191c4c3853d061e 0x21042f185e50d6e)) (q (w 0x145c27380310202 0x2674245848d043e 0x5ec373814703ae 0x1c0401480010aea) (w 0x1b940ef86fd0dd6 0x22144c9819a8063 0x9fc073815d132e 0x1fc3758029086e))))) (q (q (q (q (w 0x59c37c40318062 0x1b9438080d31296 0x19ca073c0310002 0xb74373821f028e) (w 0x1c0400080e70dfa 0xc6a0b3c0310dca 0x1c6c33985dd0a6e 0x9240a380d305ba)) (q (w 0x1b9407386fd02ce 0x39e38080010062 0x4a40e681ff024d 0x245404e81e30486) (w 0x2ec00680890146 0x1c44ab83ed016a 0xa2a093c15d086e 0x1df42038405087e))) (q (q (w 0x1c2c3948765100e 0x18fc320851d0a2e 0x1b8c0a5830f0daa 0x1ae406480d7024e) (w 0x1bf410f82dd07ea 0x25a0b3c3050dce 0x54227801912a2 0x17542038405042e)) (q (w 0xc3c32086450eca 0x35c09386e30296 0xc141fa80c901aa 0x10dc37386fd043e) (w 0xc34202401982ba 0x1d9413b8425080e 0x18fc320870d0e16 0x49c371814b061e)))) (q (q (q (w 0x1bec27685b901be 0x1bf410f830507ea 0x295c25f41278dce 0x18bc22784650d6e) (w 0x145c2738277051e 0x122c00c8127031e 0xfd40b3847f091a 0x1bf40ae843705ba)) (q (w 0x3fc0ef807f0dce 0xc4014857501ce 0x137a00cc7010002 0x98c362403191f2) (w 0x1414445828509a2 0x1664279850b05a2 0x1fe01480190dfa 0x62073c0d3032d))) (q (q (w 0x166c0734127920a 0x4c02c40e78df2 0x1fca02cc1b1035a 0x139c44c41678606) (w 0x55c30680588337 0xfd420282030ce2 0x1bec02cc18f043e 0x39c22f819b0abe)) (q (w 0x49c06980d501ae 0x1fc00086e70032 0x35e22f874081ab 0x1a4446782b90f21) (w 0x21042f382d705b6 0x87c0aa89470ce6 0x10642e6805881cf 0x199c319870b0d2e)))))) (q (q (q (q (q (w 0x63c1fa84050ce2 0x66c22f855f0df6 0x35c242848101ce 0x1fc00086e70032) (w 0x40202cc12701aa 0x179c0cb80d7828e 0x41fa84230cfa 0x16437c859b01aa)) (q (w 0x110c51a40e78032 0x3ec1fa82e9121a 0x1d940a3864d0762 0x65e0cb80d70bbe) (w 0x49c06a85890002 0x6402c86f90b36 0x15d40bd405981ce 0x39e07f86e481ab))) (q (q (w 0xa406a86eb01a6 0x1bac11980e6824f 0x164014800101aa 0x25401a808682f7) (w 0x12c4cc8223137e 0x175432383730ba6 0xd0c19784ad08b6 0xba441a85e30bca)) (q (w 0x10e40aa89470c9a 0xfd41ff841d0dca 0x69c07f84850956 0x92406a86eb09ca) (w 0x1fc02c81270052 0x177201ac17b0002 0x35c073407f8b96 0xfd4211867d0bce)))) (q (q (q (w 0xa402c81270002 0x1bac2c48196810f 0x164093800101aa 0x6401a86f90b36) (w 0x95a000c0870052 0x1564419401982e2 0xdc2014c0d30ebe 0x26fa01ac1050096)) (q (w 0x1660ab83d910ae 0x402043c1250899 0x22b43f540d58e46 0xff406680d481cf) (w 0x3fe17c810081ab 0x10cc18c80250835 0x49e27683390fae 0x13020abc6890201))) (q (q (w 0x16a43a281370656 0x4de21986ef0df2 0x12e20bdc5bf1159 0xbac1874197875e) (w 0x1f5a0d1ca0d0616 0x11d41c241a989da 0x14543bb41d788da 0x1a14271870b0e52)) (q (w 0x121c36584b90686 0x77e10d8a0c83b7 0x7f615482b90c2d 0x77e18581df0621) (w 0x7fe15682bf0c2d 0x68c0ef81c51489 0x275c05887768347 0x34c06b40b18d26))))) (q (q (q (q (w 0x1bba0e2c6ef054e 0x7142ee870d130a 0x7161b382a701a6 0x34c38587290161) (w 0x11c409b40b1890e 0xc1400084ab0dea 0x77e0a48100826f 0x4dc37c820381a6)) (q (w 0x177427780b08467 0xd9c09b86f90466 0x4de37482a7038a 0x49e00081270de9) (w 0xb8421183fd1009 0x91c13a818d090e 0x1c3438589f306ce 0x34c2ef85dd0f46))) (q (q (w 0x1b9c09386f903be 0x1ba4153813701a6 0xcfc1c241278dca 0x7160688234826f) (w 0x122c0efc3fb0845 0xb8c0c487f68467 0x8d6044809c8313 0x7d2121c46d0825)) (q (w 0x4020fac275057e 0x91c06981490c3e 0x92606985c6848b 0xc2037c06f020d) (w 0x156c41982750aae 0x10d419a40298052 0xa606980288063 0x2b4061427f831e)))) (q (q (q (w 0xa2e3b189f2850b 0x23a2146c28111c9 0x118425d428f83fa 0xa9e106830e8543) (w 0xa9a147c28f05b6 0x7a400e42a785be 0xa74172401d8142 0x11420f4c92710f2)) (q (w 0x104a14ec8790aa6 0x42a159c339086a 0x86c3fe42d1831e 0xa8216bc3110616) (w 0x15449a42a187a6 0x1ca4385819685b3 0xae410a8310832f 0x12d422a88ac85bf))) (q (q (w 0xb6c41c42e98972 0x7f632c82d703fa 0x10d403a84f706ed 0x167447642db8672) (w 0xbe615081fc85d7 0xdc217ec3e10db9 0x23a180c4f70672 0x1ca414e408f89ee)) (q (w 0xc0e27b87d6853b 0xdcc1dc80310709 0x10d403a82db0486 0x58426140318672) (w 0xddc01f836c861b 0x3441a384268637 0xc9e1fe89d8863f 0x1bba196c23d1079))))))) (q (q (q (q (q (q (w 0x186c11243318b4e 0xcd62df82e8844b 0x202a19fc7d90809 0xd160a484630582) (w 0xdfc1f3852d03cd 0xb1411d41c98392 0xd2e45284c7113e 0x25c41b085b90019)) (q (w 0xe46235893886c3 0x160c4ef836105a5 0x4d409181250852 0x12f4260816312fe) (w 0xe4437a412388d6 0x409186f6826b 0x15a437b4123826a 0xc4c3d786c2826b))) (q (q (w 0x437b42d38502 0xd861dc83848627 0x5a42d484c5140a 0xe46217847308d6) (w 0x11cc1c884970709 0x1264260439188d6 0x16a421781690722 0x48e24981228723)) (q (w 0xeae244851d0b21 0x179c08380150815 0xebe34387650d22 0xa21e3c2c10489) (w 0x266a014c195068e 0x543d34195858e 0x41c2058405005e 0x1aa428142c78202)))) (q (q (q (w 0x15b43b043478c32 0x91c14543c98ade 0x119c1fa88348517 0xff63a7848e87cb) (w 0x239a201c4f30fad 0x2202203c155043e 0xe6c260441b82c6 0x88c0a88310883f)) (q (w 0x10fe0a889b68873 0x110e2d1816312f1 0x1eca223c3ed10bd 0x15e2228c42f01d2) (w 0x139c168445788ae 0x18cc34e81b685a3 0x12043f241b78c5e 0x2f420b4459879e))) (q (q (w 0x8d602f8234817b 0x116e2bd87d1115d 0x962232c2bd028e 0x212212cc5c51026) (w 0x1b34082446b831e 0x10a2082c0d304a6 0xb0412d4253931a 0xd5c02f837088e7)) (q (w 0xb0c27f857a88eb 0xaf40a5831088ef 0x2f619d80bc88fb 0x2ac02783950b61) (w 0x237c08381330816 0x17942fa87b10202 0xb7412388088157 0x122e24388f68677))))) (q (q (q (q (w 0x26e2247c3bb07e5 0x206c23e4491815a 0x6740db89a28927 0x30a0dbc18f09ce) (w 0x1a6c3ee4007800e 0x117413e44958c66 0x11743f784b084fb 0x171c1ec88fe8937)) (q (w 0x27ac36444ad82a6 0x63403f44b18da6 0x6362ad883b019e 0x1b6a25ec3431465) (w 0x12562c686df092a 0x130627983e71235 0x8be11786c31115 0x12ea263c507146d))) (q (q (w 0xe6c23d415782ae 0x136e04481388997 0x1f2226fc51b038d 0x169c11744e387b2) (w 0x57c045801c845f 0x3a44ab401d845a 0x13be0b6861089d3 0x152c2a785a10a59)) (q (w 0x13fe09088b289eb 0x1132003c00b000d 0x2572005c413004e 0x1f643ff402785ba) (w 0x1d943488627089b 0xb7418745038d0e 0x7c01d800c8a17 0x3a439b450d815a)))) (q (q (q (w 0x65e24381968a1f 0x321a0c3410019 0x230a1a0c3410306 0x144644388190302) (w 0x133a0f0c1e10d5d 0xc4c37a4137826e 0x146610e847c8627 0x1e4228dc3e706ed)) (q (w 0xc2c2bd81f1071a 0x74e0e988cb0622 0xdfe1bf83810951 0xe060ad82890645) (w 0xe3646f81c50b6d 0x12a628284f309a1 0x14a6234846f0709 0xaf418487d11001))) (q (q (w 0xbb40ca430985ba 0xbb60b08446832b 0x222a178c2f10a21 0xb040f044478b4e) (w 0xd2e2d5834a83c3 0xbe2249c2bd0925 0x10dc1ba42f9829e 0x16ac0b4893e8a23)) (q (w 0x131e19b84c68a57 0x5a429584490f09 0x13b4075452b8b56 0x126420f888081d7) (w 0x14b6143832c883f 0x5460a882230a15 0x24e229bc4e7112d 0x10c4274454788d2)))))) (q (q (q (q (q (w 0x179c348819689d3 0x121c0db41978bba 0xe8c05041b781a6 0xe8e4f882e88143) (w 0x4622b7c5b70b7e 0xda08cc0ed0862 0xfe41be89a70bb6 0x41a01bc55b07ee)) (q (w 0x167a16cc10105b2 0x88c23e457f87d6 0x16060b287ca88fb 0x19da2c3c15511a5) (w 0x63c24a458d890e 0x212c139459189ce 0xc22139c70d0e16 0x119c427430988ce))) (q (q (w 0x166e1c689f08b33 0x53c15e84630d19 0x167e16e898a8b3b 0xfee24083fb0ea9) (w 0x170626783a10fbd 0x198c0e489910309 0x726279810d066e 0x118c15e81d30975)) (q (w 0x9041f7889283a7 0x74e0a781d28b8b 0x106a0f5c1eb1121 0x223c40c45c9885a) (w 0x1ba4144811a8b9b 0x174e40c86e88237 0x1ba22a6c3eb0a99 0x13ac49642cd859a)))) (q (q (q (w 0x996207826489d7 0x1fc2207c5a50f6d 0x1d9416087ff0aa6 0x176e22e84bb0d0e) (w 0x10122ffc0631249 0x14241de460188ba 0xbde18a873505ee 0x9f218ac5210c41)) (q (w 0x464006427d890e 0xdb2290c0210cfe 0x56c290461586a2 0x1ba230dc2890862) (w 0xf41b7427b84f6 0xfac2e4461f808e 0xec13c45c98b56 0x113c4944623807a))) (q (q (w 0x18c600f800c8c53 0xe32213c80d084d 0x118c232464b864e 0x44de86fe88cb) (w 0x195605c826c8c9b 0x1ba20efc48103bd 0x3a4251426984d2 0x21c451f886a8947)) (q (w 0x197e233866a8cb7 0x212334c2bd1139 0x216051809d03c6 0x197404ec51d0eb1) (w 0x115449d41e391f6 0x2ac3bc466b8902 0x19ce46f87248157 0x14c233ac163083d))))) (q (q (q (q (w 0x1cca33bc82b0d12 0x1bfa33cc6e90f42 0x105233dc00110da 0x21a005c46d0016) (w 0x1f8c1ac4087893e 0x10f61fa843c882b 0x1d5a24fc76d119d 0x10c4251467d8aa6)) (q (w 0xd344c744a3869a 0xfa61f4840e8d03 0x3344f880110b6d 0x41c41887bd01a2) (w 0x177c34385f50202 0x103e23185c310aa 0x1a261e984fd0e29 0x114e2b684531015))) (q (q (w 0x1c4c34888d50af5 0x210408085df0bce 0x53c2aa88088d1b 0x1ba2347c2b50fa6) (w 0x442de42898512 0x41c09980cf0196 0x179c2fb82d70202 0x205a16bc1470c92)) (q (w 0x71a349c6710da6 0x218418582130536 0x4c4324890905ae 0x71e15e81470bee) (w 0x119c34985f70265 0x99e13386e885af 0x1ba2135c26b0dd1 0xb2c37442c5858a)))) (q (q (q (w 0x2fe05f86e88597 0x30a136c26d0dd1 0x2d437440c384a2 0x2e605c86e8816b) (w 0x1ba205dc0bb0dd1 0x304374425f84be 0x98613086e88183 0x1ba2143c2870dd1)) (q (w 0x5f437442c98592 0x6060c086e882fb 0x6120c1c1830dd1 0x974374418584a2) (w 0x98e13186e884bb 0x1ba2185c88d0dd1 0x8437441e583ca 0x1a8e42e86e88043))) (q (q (w 0x1ba2332c6650dd1 0x82437446a99186 0x1abe39686e88413 0x1ba2359c99f0dd1) (w 0x19fc374435b86b6 0x31e12880c68cff 0x1ba235ac9ef0dd1 0x5dc37446ad8d5a)) (q (w 0x1ae652386e882ef 0x1ba218cc2510631 0x94409345b98b72 0x23e04786e8824f) (w 0xa121a5c34b0dd1 0x7e4374428584a2 0x1b1648586e883f3 0x1ba2363c7930dd1)))))))))) (q (q (q (q (w 0xe0437442f185e2 0xd061a086e88703 0x1ba2003c251000d 0x9440e446cb9262) (w 0x94629686e88393 0x1ba2290c5210dd1 0x1734374452d8c36 0x99613286e88b9b)) (q (w 0x1ba230dc6550dd1 0x196c37444eb89d6 0x13b407583188cab 0x15ac3e0465b9486) (w 0x116e15e845a8d9b 0x1b5602f89a10019 0xd02341c683115d 0x1b14276836d06ae))) (q (q (w 0xddc01f83408dbb 0x105a01fc6c506da 0x105e362800d0182 0x1c0200ec01d0ba5) (w 0x26e437b46df85f6 0x1c1e12386cc8dd3 0x1b4c3e184a50e01 0x1bdc123896d0c4e)) (q (w 0x1c861688684894b 0x158437e870109c6 0x1b8c2b284f30df6 0xdbc1b689d10daa) (w 0x2e4357800d06aa 0x259c1cd86ff094a 0x113c23f86f70856 0x104637b88c90822)))) (q (q (w 0xe6c1c244a58dd2 0x5a435a46d58892 0x1c2c2f0864a8d6b 0x163a325c63f0c86) (w 0x1ca434888bf0716 0xb7c2ee85e7032e 0x265437e4197854e 0x14f4273899c854f)) (q (w 0x161430c84fb03f6 0x21f415282a90dd6 0x22bc17483cf03fa 0x113c22a82a7043e) (w 0xb7c25a84b90716 0x1a4438088fd0dfe 0x178c2f381970d6e 0x65e06a864b071a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(2,220453289377796),(3,83572884037685),(5,9335052420825329868934),(12,1387137825644027909),(14,7674764375102713897012),(16,7969822190145161437236),(19,96718751479049957876768785),(20,3837386685925652897799),(24,1139538263369130137),(25,140193571217431),(26,693316547372087957579322564630),(27,51510160915636533330429421831242219544),(28,11364509430736402841604),(31,8560262144832692584500),(44,4169401060404111065105),(45,1475820599486753849348),(46,972878684850626695),(55,2213847999418753818632),(63,1265541735216627734),(66,62871669612198455084646532),(67,120960977658043),(71,1139511872137003060),(72,999903581216817175),(76,8892267488468502978696),(78,314470925711982435748956061728),(80,66800826302577616448790670),(82,6493974569610130817105),(85,309521885453427063433594142745),(88,1022608598670229528097451335705),(90,84122639949876),(91,14295441555),(92,117107988783156),(93,84122639835188),(94,118761551241349),(95,117108257234996),(96,117107988668468),(97,684629066775560245),(99,116558232870965),(106,423386195876323347),(107,153935990169622),(108,17114325164),(109,999917878961823879),(110,3173083187703512612868),(111,10268893316),(112,139103322218702),(115,129672347205793216497139744),(117,15503491205),(120,12282159236),(121,14429642884),(122,1499262),(127,3468379737510031597590),(129,10201079841),(130,215419702752330945951726510088),(132,139104395993264),(133,124826276857169123925016614),(134,16174915748),(140,968375085693083783),(141,9408924951215678365748),(145,9445872500154771898583),(147,1139537709519003701),(148,1013431976714248337),(154,1499222),(155,1062977070039736526),(158,15090697708020980457476),(168,96718751551107551914565649),(171,3579082725447983898646),(179,631416523462150734003139920014),(187,106114214592564),(189,34155733477832071730741252),(190,11342749748),(192,11611185204),(193,11074052148),(194,774711505958502453),(196,11437553313092724973609),(198,3062407236757427003399),(202,139101174456467),(203,982953711112097327789247823897),(205,140195316703273),(206,103670075013913113367658534),(207,34156139369260889183625233),(209,122113314269304000203890720),(212,15503892644),(218,34156250045217882449068076),(219,314470925933356879279032705049),(222,101717107875892),(226,10330568516987066195975),(227,130870869115802264971780121),(228,76775681912124103709630517),(232,732948758678933967724783665156),(233,940940827135494306750597283905),(234,7464233777429770646554098381996108),(235,139103053717710),(237,4706091006520444807941596649881622),(239,1540284404982276118),(240,8389304373),(241,8032148673971773452304461754515488),(242,1153060604707446836),(243,8892402627796626940069),(244,7748667836847487804650263450927150),(245,15905955972),(247,14094708658021262041135),(250,6287858957367055425590094073315350),(252,7121289979352054923316),(254,792315780617812745034083524640),(255,222105442885678),(257,1261061227816607769),(260,1153027619828146228),(263,1585320401323032593),(267,12544168821172006338564),(274,33852062992223840661471248),(276,102266461036689),(279,139104395731121),(280,229256563695669),(281,1540300897656692758),(282,936836693155217543),(284,76472860120850750009122952),(285,132504104681649),(289,1139531116745236676),(290,3579060196456274501657),(292,84628386433217748785111057),(293,2089303608274005592394035680698372),(296,7121298999746522914868),(297,65289927291495658212737160),(300,4612100396326377136164),(302,103916265316404),(303,103916265185332),(304,101715899752500),(305,103914923008052),(306,70125704383946569150660660),(307,103366442385460),(308,103366442254388),(309,101166076821556),(310,103365100077108),(312,999917878961578119),(313,15237402456538739040278),(317,106115288719412),(318,4686035998007800537120),(319,31435871731111196889522201),(322,684630166488514613),(323,106115288604724),(324,106115288473652),(325,3210012724991399206937),(326,77380661164111953510400169),(327,14906410399175895490592),(330,4686036006804564664405),(332,7268845915344198615188),(334,8377090783555639134359324038250583),(335,155039394127890),(336,1585329197751574560),(345,14765695129),(347,14020088505352482988085),(354,106115557187636),(355,841883854916015369390571913241),(356,139100906020916),(357,106115557072948),(358,139101174472756),(359,169329153204277),(360,124826276857168573564903465),(361,76471679385118693416771734),(363,562996686692286476),(364,15090697708021584494617),(365,117111948386457),(367,1441187617906696224),(372,15054128493344745832480),(373,1148557009174118593),(374,123709823836305),(375,140200686117036),(376,106115691372596),(379,633902075796035834799290048697),(380,871606505891877943168431824951),(382,932341890627543176),(383,124825649627337669183201321),(384,959381083128144008),(385,14295572644),(387,572010484829167641),(388,4686035991409254129712),(389,972894630654976052),(390,9445746397716005126289),(393,16980295892),(394,2576143351783574328584661903982636),(396,9335097444173997965365),(397,1044953874766004359),(399,12618036868861837647879),(403,1540282755445891091),(405,15101321420),(406,7121298999747529744529),(408,141304224686144),(410,871543943390403533061188796420),(413,4685765761687045447712),(415,12545173129390964834357),(416,1044952221337305140),(418,4612235510914549719065),(419,4575283464424686731308),(421,8892344059559383662644),(429,990909029365628980),(432,119860794851527),(435,1892478),(446,224306412503116),(447,1144037465621446861),(448,7121298999746992742452),(454,119996218165268932655783954),(456,1139534415212847257),(460,1044953874564694152),(463,1135039063063363748),(465,1010278768700028940587551522848),(466,138554573168781),(469,14093884491595690663998),(471,13023815693936053395461),(474,1008928926910283980),(478,633902075796053850299794063534),(483,4612122915423690072089),(484,4612240023311276949550),(485,1071978770998018193),(493,4132476041012858945552),(497,77380144799411771899838671),(498,4612077878326361006102),(500,9335137992517187469517),(509,3579082731498989207584),(510,3542202753600629358668),(512,4686035991410395086913),(513,16174981284),(515,279805884528767029303581024264),(519,309514329482546498868315684889),(520,67405768863744796868132919),(522,69521425946093487897444506),(523,972894630654820404),(524,1396163716931960851),(525,9445746394417134698689),(527,9445746394417134674080),(531,29319919527919614054105110),(540,11806425149670160539665),(542,3394592769461060812817),(543,1261043632543309841),(545,1148541614803255489),(547,139104395731132),(550,12545173132139743903797),(552,123709488152729),(553,4612122919274396745760),(555,14020088513048997437500),(556,2292152474295458435828991123447812),(557,37783101313557161721536544),(562,37783101313559910500605977),(565,11437445226701668032534),(569,169333179719716),(570,8560329696077518348423),(571,1711436585461579821),(572,138553499295956),(574,1441220607819128849),(581,38388006895682650913603616),(583,8855446084306689687696),(584,118211795411091),(585,4612172457769041264657),(586,314473646274736963220564008998),(589,37783433305411993446514748),(591,15827815375332706983968),(593,14430101657),(594,8228243269496607522871),(596,16980517028),(598,34155733495824480477560849),(600,115154243070420634778779670),(606,108206203155103788065808425),(608,140753663271088),(611,16175128781),(612,26374619235),(613,1135030266232520913),(621,8191075029339883053191),(623,311995046149961032312413405228),(625,12987016787982040137745),(628,118207768854673),(629,132506654711860),(631,89466598545457872397262889),(634,4888645092304779248445423617441966),(639,118210050556051),(640,4132561614353581309996),(641,1589824000480477237),(645,11806488200064608370720),(646,10134659209),(647,7969961819877632319624),(648,8560302674479888408712),(652,1441220604597706769),(653,8892375597402568556680),(655,70126184012817578937352326),(656,7969961814928219381812),(659,1153061708514443439),(660,123709890928846),(661,1085491219952836761),(662,118210453250100),(664,12987016787981905371153),(665,63474551769304308966083993069517905969),(666,84122438541444),(667,111225861386506744732450857),(675,15101288661),(678,5192893615155299817392524962046121),(686,15237573608719084118071),(695,7139687984253927686586307677569028),(703,1148550411231887513),(704,7969862735735947444369),(707,106390084249001693230407705),(710,38388006895679900658098201),(712,314473646385444449260585541673),(716,38388006841624610166202400),(717,5679314878105287374090942967652370),(718,563003285104500784),(719,11806488217657465602103),(728,342311506039324676),(729,213856219611140),(730,216055242866692),(731,218254266122244),(732,15570346036),(733,213858904293420),(734,222652312633348),(735,224851335888900),(736,1135039063063765188),(737,1878069770264739893),(738,1085473623806976135),(739,10330613552982870114321),(740,132506252402881),(741,1860016886029533206),(742,636364051456599902767356641332),(744,3350797),(745,106115557081140),(746,3481873),(747,3172948079714691497988),(748,4575283472122610548780),(749,4612122914325856165920),(752,3449113),(754,3514649),(755,3547417),(758,3350811),(760,3416349),(762,3514653),(763,3547421),(765,161084493905996),(767,972878685320454279),(768,1531292599292960850),(770,140204712665279),(771,3449129),(772,3481897),(774,3547433),(775,216057927548972),(776,89464348038147043567673380),(777,217707194990636),(778,8560262142083846406279),(779,222105241501740),(780,224854020571180),(781,959370085729984564),(783,972891881876021383),(784,33854018585804027250196524),(785,855785096552194183),(787,3547445),(788,14295400541),(790,3449143),(792,81923415285894),(793,3547447),(796,11843278096073809510408),(798,93089501958331363569483780),(804,3547457),(806,186923486994517),(807,11437445230550093045801),(810,77380661164109752943386676),(812,222657145061452),(813,1139537712472424501),(814,217709342736460),(815,563017030879060050),(816,132506252386440),(817,132506251894917),(818,1139516820878950452),(820,572025877991956545),(821,436899197472735254),(823,31131979875570177766735876),(825,14647975832660369211417),(826,9445746394417134674113),(827,4169401060402500149265),(828,8302007711854148780084),(829,22817726549),(830,38387453493361539474415648),(831,65289927187891973176582196),(832,7969961827575019020423),(833,309519165370242858526209024032),(836,37783101264017566625923104),(838,2535581004225182918266816932552726),(839,563003284097843253),(841,1945623764675502140),(842,34155954870289456265691158),(843,3383655),(845,3449191),(846,3481959),(849,101165002956852),(850,1711498158918287452),(851,38388006895683750760792096),(852,869298094457782324),(854,959367337286344756),(855,118211795263540),(857,100616656551988),(858,8302007716801951080500),(859,3481969),(860,103366375317556),(863,101715093651496),(864,279807093712985176152765308945),(865,139101174472878),(866,972894630654926900),(867,959370087072161844),(869,117110337478708),(870,572025878662783026),(874,122610379268302),(875,4685909893919564873760),(878,8523368656685273481268),(879,12953575550),(897,12618036870511105556559),(898,1720444885033271358),(899,572025878662799413),(900,169328817659957),(901,3383639),(902,3383607),(903,18740379517029239962648584),(904,2287643992258695602198),(905,3416445),(906,37782916796576829731733536),(907,37783433354953239219109920),(908,51510160846302822969162764022959882244),(909,1261055728110796825),(910,14093884496544566927422),(911,140754468872412),(912,106692389562949135944310825),(915,186923151450197),(916,3383679),(917,123709488226454),(920,169330361245749),(922,12953575596),(923,7969862735735947444360),(924,14563311640),(925,14563876960),(926,14563409944),(927,1148557007965921468),(928,423388948346871830),(930,10805313600),(931,2531613),(932,27807507699143586621947916),(933,27807249431213007027044364),(934,2793793),(936,101715093749800),(938,29319919527919614859722784),(941,3449141),(942,141295700901952),(944,37783101318059662709833774),(946,3416405),(947,3579091739247865643088),(949,139104396050628),(950,3514721),(951,29319919527907518755242016),(953,3449173),(954,27808430166961558508535820),(955,115465033918161135642271766),(957,999917878961684615),(959,436895898468384793),(960,19647332212727234408218646),(963,169328482099236),(964,84122639433780),(970,118210855846020),(973,3579051193653522546700),(974,9445881489759491457177),(977,3416373),(979,3136320334185749331972),(981,14563876950),(984,3514709),(986,9335137999664684212432),(989,1153061708313141438),(991,1391681012522254396),(993,1711437685778554933),(994,14497259668),(995,7932820611758193541265),(998,11437553318590417354790),(1003,15571001508),(1005,31133160660864922755940356),(1007,1135039063063625924),(1008,623994324093810174514053849224),(1011,13614165527149926465572),(1014,1878069772278267964),(1016,37783433305410893599178784),(1018,15570862189),(1019,1396149973036736550),(1021,405366852517666820),(1024,1711437685778513980),(1032,1585381974309830688),(1034,8560027909267785482325),(1038,1711436584052219964),(1039,279807698175895011507852148768),(1040,279807093712985204193264795680),(1041,38386973832963681350451225),(1042,1071984267951915110),(1043,1265564827779727392),(1045,1261061224729354257),(1046,257506036793998641153001570312),(1048,1585335794821480473),(1050,3394583760613008416790),(1054,7121298999747529801873),(1055,292768063391211537),(1056,2398346971950310694934),(1062,19647258394216945212899336),(1063,38388006873149807557795872),(1065,14765711573),(1066,1927609366165815349),(1069,999887088206897294),(1072,1441220604597764121),(1074,163279624413192),(1079,1139534415280120004),(1082,572025877857714236),(1084,14093884496544566927454),(1085,186925366026322),(1087,1711436586065502268),(1088,9445746394417134698656),(1089,77380144799408473029337248),(1092,12987070831177568526368),(1093,140754468872380),(1100,2089062),(1102,572025877991956540),(1104,116558434312327),(1105,1720444885033402430),(1107,436895897662726152),(1108,106115355779217),(1109,1787959290313760772),(1110,1837530776884428881),(1111,11806425149670160670752),(1112,3023129),(1115,9799082121),(1116,106115355779088),(1117,1396149973036507155),(1118,1761334),(1119,1585336894333083680),(1120,12987079838376621940768),(1122,8191210140627239051399),(1123,7969930302377627287687),(1124,14967038156),(1127,12987016787981436035104),(1128,122060287959175),(1131,1711436584052031547),(1132,208915598639163),(1133,1720444884831576111),(1134,1720444882952527919),(1135,1261030437799796741),(1139,31433842382078812738494472),(1141,972895730703843460),(1143,9445818439365111021713),(1144,999917878961037335),(1145,16175022289),(1146,138553499295951),(1149,1783495277937418316),(1150,1585335794821480513),(1152,3579091732647238639624),(1153,119861197504711),(1154,2089014),(1155,13614134027244725207072),(1159,3579091739247865643040),(1162,66800826099900788803485832),(1163,1035950524204638342),(1164,66800826099900788803436679),(1166,140754468438189),(1167,4612122919273994035232),(1168,1211530428679929937),(1171,14093884491596093440062),(1172,14765695124),(1178,1842020078028251140),(1180,15101296853),(1182,68725181440053),(1184,100611824279639),(1185,120960776315013),(1186,436895897662726166),(1188,186923486978116),(1197,176478126514244),(1199,14093884498193834369118),(1200,139104396050596),(1202,13245334237813953413158),(1203,139102651064525),(1204,12987016787982039588881),(1207,8560329700475564785799),(1208,15101255815),(1209,123709487784071),(1211,169333179736117),(1214,132505581297871),(1216,1035927981732978822),(1217,11437553318590417354774),(1220,9445818463007429746864),(1221,1441205211435089980),(1228,9194242064),(1235,38386715538020300621275180),(1236,38388006954232195318513696),(1237,38388006954232195318456352),(1238,15101280465),(1239,27808503967456348474703897),(1240,6789122479188201341073),(1241,131957436235919),(1242,235847391846408),(1244,14430150804),(1255,16980386005),(1256,80273543823400),(1261,1720444884026613847),(1262,38386900045993434027507756),(1265,14093884489946423287870),(1268,1022632168259496368033604354070),(1270,9445872508951737270448),(1274,38388006967746290789048373),(1276,819724955532304406),(1283,49183545469673846359423312498885017604),(1284,1950127362490687541),(1285,1002816058657857559997156835332),(1287,11363464594522871504902),(1288,13208422760010325221414),(1290,7674638256168789745806),(1291,13208337187768711503919),(1293,4706088545150464891001834642219144),(1295,14093884496544365289527),(1296,1013394038865428625),(1304,169328347815977),(1305,108202919607636518030991401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612791,get4 s2612791 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612791 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a41c284910e55 0x18c20fdc85308de 0xce43e2836f04e2 0xe144d68903092e) (w 0x214c2378469085a 0xb3422341fb83f6 0xe2e00086fe854f 0x1952234c2c110fd)) (q (w 0x1d9419f44918512 0x13cc267433f8f46 0xda2c7c3370a0e 0xde202840b0726) (w 0xe4e27b817d09a5 0x18c62aa89651421 0x18bc24a869d1421 0x63c16e84948c5f))) (q (q (w 0x6d60da8a108c97 0x18be0c7862f0c9d 0x1a0a1a5c1630695 0x193e23182c1029e) (w 0x195616084630b85 0x145c24389070a81 0x1bec371814d0442 0x1bdc37386f90dfa)) (q (w 0x26b446383848d3b 0xacc19c854708de 0x2f405b800d00c6 0xf8446346e9886a) (w 0xdbc02089148e47 0x1cb6276896e8e4b 0xdbc0eb84490995 0x3b41aa86810852)))) (q (q (q (w 0x4e2265c063086a 0xe6c3ef4139821e 0xacc27b803105b6 0x4e402e40318672) (w 0xfcc1c284490896 0x1f141dc80450082 0x2f405b800d0dd2 0x176159839b086a)) (q (w 0x37c377816509b5 0x1b5437f844b0c9e 0xe6c0eb83f3070a 0x4e637386fd0df2) (w 0x158c0d081cd02cd 0x1a7438080df0092 0xe0c1f083bb077e 0x1741b984e50272))) (q (q (w 0x1cb4227830b079a 0x3437484cb00c6 0xacc21a80bd016e 0x83a024c0310672) (w 0x1b8c343805d87b2 0x113c0ad87250caa 0x1bfc32786ef00c6 0x1be437e86e703ae)) (q (w 0xc4024836f06a2 0x2dc00680630dd2 0x1f1405e83390616 0xdda018c2b3086a) (w 0x2dc00640498a6a 0x105209cc435017a 0xb54347410f821e 0x43c39b81410dde))))) (q (q (q (q (w 0x11402086ff0df2 0x1124225846d06aa 0x18c1c2872d06e6 0xe6c3e2830b0272) (w 0x1241ef83eb0566 0x2dc21a80bd09e6 0x4da018c0310672 0x1baa020c47b0a0a)) (q (w 0xb04082848b01ea 0x1bfc37c86f70292 0xc43eb816d0dca 0x10a41f5804b09e6) (w 0x11b43e2801f050a 0xfac1ef80410892 0xce41b9836d0736 0x11622784f30062))) (q (q (w 0xce44b382430081 0x1532020c97d09e6 0x7c03b40498b56 0x124262816b0f8a) (w 0xfac0188339122e 0x1f12024c5ab0cc2 0x6e40c240b7803e 0x1bac3838700817b)) (q (w 0x15a42b086ff0df2 0x1060fd804103f6 0x152c36984fb056d 0x61423981b90c4e) (w 0xf0c02481e70dde 0xd641b180b711ea 0x113c27983390a3e 0x1bfc0b68041008a)))) (q (q (q (w 0x52424583668093 0x1241a785290df2 0x11422786ff0582 0x10437b80310dca) (w 0x79c05e854a8093 0x23cc01283c30a3e 0x1f1428281d7024e 0x13cc19c80490486)) (q (w 0x10437b8031008a 0x96279833909aa 0xc401280070f89 0x1852012c3390826) (w 0x32020c38507be 0x11619c80250d8a 0x11402083e70635 0x13cc01285b90672))) (q (q (w 0x11624389008083 0x52437288271055 0x1b9437c86e30dce 0xf341f787d702fa) (w 0x34209844f0636 0x1b142dc80410a8e 0x13cc0188339004a 0x14240c084d2804b)) (q (w 0xa8c092847a8083 0x149c0e785d30b1e 0x13cc02080250866 0xc92024c5a10672) (w 0x1c0205bc2610a8a 0x1bba05ec58d01b2 0x3205ec0bd0e6a 0x1acc35680d98172)))))) (q (q (q (q (q (w 0x15ac2438716820b 0x13ec07a84630292 0x1ce42798339099e 0x1bdc21986f907fe) (w 0x1ce2087c0250856 0x118c37c40bd817a 0x402092c0250866 0x13ec2bd86d30bce)) (q (w 0x55409282bd099e 0x43c375873901a6 0x10ac37b833909e6 0xffc01284330df2) (w 0x24a42e980b6824b 0x16842938597099e 0x11fc24387010092 0x1bac20180bd0aea))) (q (q (w 0xce42798041021e 0x10cc37c842b0dee 0xd2020c3ff004a 0x109c34883430bce) (w 0x13cc0a48463096a 0x209201ac6f701a6 0xd2024c187031e 0x1ce409286ef0082)) (q (w 0x10ac19c810f0dd6 0xffc01284330df2 0x1a440a98810806b 0xfbc37185c70bce) (w 0x100c0be86e7006a 0x1bdc08786eb01a6 0x1ce421986f90856 0x1be4231802507fe)))) (q (q (q (w 0x1bfa01ac0250866 0x13cc19c80350ed6 0x13cc19c876a806b 0x15ac24383448083) (w 0xf1c37540b78e02 0x1ce405b86ff0ac6 0x1bdc21986f907fe 0x10437f80350856)) (q (w 0x24e437c4025804a 0x19c48a87c4806b 0x151c4d684330286 0x1be401a8529011a) (w 0xc437281450dc6 0x3442d87c48083 0x234020808500be 0xd423785290656))) (q (q (w 0x151c4d681450dc6 0xc437286f90866 0x1ca43bb40418286 0x52402040858e16) (w 0x4ea020c0310dca 0x23623f84870dbe 0x96c05bc21103fd 0x16fc32c817111ce)) (q (w 0xba418f83cf08aa 0x57c0468901096a 0x1e8c0d384e700ee 0x1a4415085dd0e16) (w 0x1bfc09386fb0bce 0x12c08385df0caa 0x26cc0a040778dca 0x11fc38082eb0c0a))))) (q (q (q (q (w 0x26641ec8969008a 0xa1405380af00ee 0x1a4400f80070186 0x195437f81270bce) (w 0x12c02081070bbe 0xc437280250dfa 0x26643148530800f 0x9437e80310dca)) (q (w 0x1f141b58318808b 0x1140d383390012 0x12142ec85428013 0x14c44b4822108aa) (w 0x22dc371407787b2 0x28c4273800900ee 0x1adc3d18007008a 0x179c34882a10bc6))) (q (q (w 0x195437f81270df6 0x12c02081070bbe 0xc437280250dfa 0x22bc21c8998800f) (w 0x191c00386ef056a 0x12c02081070bca 0x9437e80310dca 0xa94069884c800f)) (q (w 0x88c4e8861b0dd6 0x194036817d020a 0x9437e86e71332 0x12c02080310dca) (w 0x190c2f0843e8013 0x4ac2ea8096808b 0x10e408386770bc6 0x11610f83d9008a)))) (q (q (q (w 0x101a032c2a10add 0x5b42b386fb09ce 0x1b94363861b0522 0x19203bc6ef034e) (w 0x17843b688df038a 0x22bc321864700cb 0x340538077054a 0x114371806700be)) (q (w 0x12c02086ef0012 0x9437e80310dca 0x22c0504009800e 0x57c2e9801d045a) (w 0x15ec29c81b2803b 0x118c273816d0976 0x9ec37f86fb04d6 0x1862022c6650ace))) (q (q (w 0xdf40f8824d0432 0x1a543878275105a 0x19e06984e7031e 0x1bec27680b106cd) (w 0x1bac069866b00ce 0x1a4415085dd0e1a 0x1b9402581070bce 0x9437e80410062)) (q (w 0x1b1c152804480cf 0x1b2c311800d0172 0x1a4403382f104f6 0x178c2f387130c12) (w 0x12c02081070bbe 0x9437e80310dca 0x1352004c009000e 0x2437384f702fa))))))) (q (q (q (q (q (q (w 0x1bfa003c339000e 0xd3438081d70d9a 0x91c20884290ac2 0x2b445e86f70856) (w 0x10ac42983390d8a 0x2600386f71372 0x15a413884a50dd5 0x10ac00f8009001a)) (q (w 0x1c37b89b910a6 0x34c0c7882c800f 0xbc413d82788013 0x19041e487ec808b) (w 0x62c28c82bd08b6 0x1bfc1d488650362 0x1bbc22784710a52 0x88400486eb008a))) (q (q (w 0x1bec01f84e50dfa 0x151c4d683390dba 0x1b94020804b0866 0x7ec37b80250062) (w 0x1b8c49c80070df2 0x3402f803b007a 0xc400f80c313a2 0x10cc3e280070df2)) (q (w 0x215200fc0070df2 0x1b940258041136a 0xb04209844f0062 0x7c362886f0dfe) (w 0x1c37c84330672 0xc7c46f8334800f 0x67406a85dd0d0a 0x7e2738487053a)))) (q (q (q (w 0x151c4d6861f082d 0x1c0400f86f90866 0xce40228563030e 0x1bdc2b386fb0dce) (w 0x10400381770ad2 0x9437e80310dca 0x11d200fc6cb01e2 0x1b8c27681db079a)) (q (w 0x121c0db84ad0df6 0xf62ee82028077 0x16d410c80550011 0x285c17386350c1e) (w 0x9d420c8559049a 0xf4386869704ee 0x1bec004c18f09ce 0xce401d87010abe))) (q (q (w 0x10437280250dfa 0xc400f86eb060a 0x32400381770dce 0x1bda01dc043005a) (w 0x36201dc03b01ee 0x2201fc9b90d5e 0x262738029036e 0xa637d84ed0b81)) (q (w 0x2e449482cd0012 0xfc37b80f90d8e 0x1bf419c80c90076 0xc1402086e5004a) (w 0x1b9c018801f0dd6 0xf201dc00702ee 0x13b42af87010162 0xc400f86eb0dca))))) (q (q (q (q (w 0xf400486fa807b 0x1b9401286fd01a6 0x7c37583050082 0x1c0bb86e70062) (w 0xfc252877a807b 0xf437b88530856 0x7e00f86eb0076 0xdbc2948351082d)) (q (w 0x1c19c8547135a 0xf649c803b8866 0xbe200fc01f0df2 0x1204021c6470d22) (w 0x40407f85e50bce 0x1bf402080d30d2a 0x1bdc00f86ef004a 0x1b9401e86f910a6))) (q (q (w 0x119437f405f8062 0x13ec373858300cf 0x133c2d7817d04c6 0x1bac2b184d51252) (w 0x1bec209836500be 0x9437e833906ae 0xf437c801f0dde 0xd6c1a180310dca)) (q (w 0x1dbc27e845880bf 0xaf4232859d0d1a 0x161402a86ff08c6 0x1be40b684cd080e) (w 0x1bf4377821f09ca 0xa841d1408d84ce 0x191c06680648143 0xa9445788410c86)))) (q (q (q (w 0x13dc373821f011a 0x1bbc01286fd0082 0x1be442986f7003e 0x19601886e5007a) (w 0x92a046c26309a9 0x22bc08081ad0552 0x19242f3860d05be 0x101c2a180550d7a)) (q (w 0x9942c2816d09f6 0x139c2ce86ff011a 0x1be437786fd043e 0x23c1ce87e0811b) (w 0x2b601283390726 0x159c375882306cd 0x1b9c10f808d0df6 0x1941b883cd015a))) (q (q (w 0x9437e83391252 0x1c02080310dca 0xf437c801f0dde 0x104c02f88530dee) (w 0x25043b7405f8672 0x1f6a032c269054a 0x1db420c84bb07a6 0x18fc32384810e1a)) (q (w 0x63c10f88af0ede 0x2341528268811b 0x9fc0c7882d00aa 0x236069821f09ce) (w 0x23441183670df5 0x113c02080650dd6 0x7c377821f00be 0xf437c80250dfa)))))) (q (q (q (q (q (w 0x166a032c0310dca 0x190c27e80cd0bc2 0x2184232876f1082 0x1c8c0eb86ff057a) (w 0x103433b800d0dc6 0xce403280c10172 0xf437c80070082 0xc4372805f089e)) (q (w 0x1bf400f86ef043e 0x1044468401f804a 0x10ac01f85690dd6 0x7c01fc6f71372) (w 0x7e02f803d0df2 0xe4c04783a10fc1 0x17c00f86e709ee 0x7e00380250672))) (q (q (w 0x1b8a01ec17d0605 0xd441b883e10cee 0x92413d86ea80bf 0x1a4402b85e700ee) (w 0xf341f084bb0dc6 0x1b9c227801f0082 0x1be401886e5007a 0x19601286fd0076)) (q (w 0x2084027805502f5 0x27c13d820b00ee 0x1b0413f86e30dd6 0xf141fd86fb09ce) (w 0x1941b88343069e 0x7ac02f8341014e 0x144c4dc81d70dee 0x60c0c0826104ba)))) (q (q (q (w 0x1bf419c87d702da 0x10401886e5004a 0x1be4227801f000e 0x13ec01e86e70076) (w 0x17e19c84cf0742 0x19624385171351 0x2203bc7230019 0x1bac14880d3060a)) (q (w 0x1be2004c6e50dce 0x1844309408d9282 0x1a4415482b90c1a 0x23425a81970ede) (w 0x2413d86ef043e 0x5b413089b90dee 0xc437280250dfa 0x1be4227801f0082))) (q (q (w 0x139401e86e70076 0x23602f84ed0df6 0x186c060840d00ed 0x19c2be81d704da) (w 0x1bf427d819f0dc6 0x9ec37784d7089e 0x1b9c00f80070672 0x23402f84e5007a)) (q (w 0xec37c80310dca 0x9437e8009004a 0x1be400f80410062 0x13b437d803d0076) (w 0xec37c803f00be 0x1bbc14380088077 0x179c323869105f2 0x80c34a866b0bca))))) (q (q (q (q (w 0x2637286eb01a6 0x13ec29e853709bd 0x22bc37f82a90b0a 0x191c430830f05be) (w 0x139c2f185e50d6e 0xf637e86ef043e 0x22bc0ba82a9140d 0x139c323860b05be)) (q (w 0x1db4050403f843e 0xe342de85fd007e 0x237c08082d9019a 0x9ec37386ef007a) (w 0x1bec004826f037a 0x97c00681a9005a 0x10406080b904c2 0x1bdc01886e5003e))) (q (q (w 0x9437e803b10a6 0xec01a803b1252 0x6440c58a0e8013 0x1a6436984e10c4e) (w 0x145c2b585c30af2 0xa2c375401f8582 0x168c2cb82d505ea 0x1a0c377801f0e02)) (q (w 0x1bfc1e083c30582 0xd422784710a52 0x13dc1a186fb0dce 0xdbc37b84e509da) (w 0x151c0fd89ad06ee 0x1bf419c86f90866 0x10401886e5004a 0x1bda00fc009000e)))) (q (q (q (w 0x1a2420740358ac2 0x9437e80350077 0x2402080310dca 0xb0422786ff003e) (w 0x4d201ec0090dfe 0x1c24375802900ca 0xb043e186d30c4e 0xce4227803d0e02)) (q (w 0x2402080250dfa 0xea014c6ff003e 0x1bfc37e86e50582 0x1bfc012804108c6) (w 0xa442986f70012 0xba2014c031003e 0xab410886910c32 0x1bc47385e7057e))) (q (q (w 0x139c02a817111be 0x1c0201dc6e50dce 0x21e437782a50e7e 0x156c2a9873104aa) (w 0xf3418083430842 0x1a4425a84b9089e 0x179c3d1870b0e52 0x1c02085df0bba)) (q (w 0x1bec01286fd003e 0xc40148009024e 0x8f4179883c807b 0xa9415a86ef0502) (w 0x1bbc169828c807f 0x262c380875d1436 0xa4c14d88790452 0x17b41e6811f053e)))))))) (q (q (q (q (q (q (q (w 0x4cc17484b90882 0x17d43b68641025a 0x187431287a30e52 0x144371803f04b6) (w 0x32437580130022 0xf4080871b020e 0xc2ba80070672 0x1bec01d84f7083a)) (q (w 0x7c3728029024e 0x9437e80410012 0x7d412d40038062 0x17740b687a30e1a) (w 0x80c38884d50bbe 0x158c375824701a6 0x10a01dc701060a 0x241410185e50bce))) (q (q (w 0xfe37e803d8dde 0x1b9c2ee818f0b95 0x13dc12380d30406 0xfc2b1803b0dd6) (w 0x1bec02080250672 0xc43728009024e 0x121c3808481090a 0xe014801f0006)) (q (w 0x75c1a6828504a5 0x1bdc4dc88530856 0xc419c800f0006 0xe0148009000e) (w 0x3242a088b101f9 0x10a428b80570442 0xeec37d86e70dc6 0x13b427b83cd07c2)))) (q (q (q (w 0x1c041b9836f09ca 0x10ac0eb8561069a 0x9437e833910a6 0x1c02080310dca) (w 0xbac01e403b8052 0xf0c21384870e02 0x2dc29e403d8686 0xf2c04085150266)) (q (w 0xdf432c85d90ba2 0x1adc3488a310542 0x178c2f385f10f46 0x19dc08086e30bbe) (w 0xc041b886e709ca 0xc2ba80070672 0x113c0eb866b007a 0x1bdc09386fb0d2a))) (q (q (w 0x2400f80290076 0x1bf401886e50082 0xf340ab403d804a 0x7c020844f007a) (w 0xba201ec0310dca 0x1c04243803f827a 0x10438d86eb0ac6 0x1bdc01886e50006)) (q (w 0x9437e801f0076 0x4ba021c6850bba 0x197429f8461072e 0x237438185f70d6e) (w 0x154c14f86910d16 0x21e417481e9115a 0x1c04243851713b6 0x1bac31d85eb0ac6))))) (q (q (q (q (w 0x24d42de80050b6e 0xc1406880cd01a6 0x121c28b8084800b 0xa9412286ea80af) (w 0x15c380873f0ac6 0xc0208005007a 0x1bec01286fd003e 0x1b940148009024e)) (q (w 0x1c2c01d86f70062 0x5ca002c0430e52 0x1a4412d82a10bf6 0x179c10f821b0f46) (w 0xad406b88410bbe 0x10c38581df007b 0xa409386fb0d2a 0xec37b80050dde))) (q (q (w 0x104004801f0006 0x9437e80310dca 0xec37b803300af 0x191a02fc0310dca) (w 0x145c0d189db01ce 0x17c380848700cb 0x34406689350b7a 0x1ca400286ef00ae)) (q (w 0x7c00180410086 0x49c37d80250dfa 0xa4004803b0dee 0x1b92002c0310dca) (w 0xec37b80310066 0x10c34a803c8087 0xc01286fd0082 0x1bdc01481270df6)))) (q (q (q (w 0x24377801f0076 0x77a01ec0310dca 0x194380803d0066 0x9437e80410dde) (w 0xc9c2de85bf0e52 0x1bec385831f0006 0x11fc0148009024e 0x7c01d86f7000a)) (q (w 0xfca019c0310dca 0x1b9c1dd8281065a 0x1b0c27284e706e2 0x1bac1a181ed142e) (w 0xb54069842105ca 0x2142a885530ae6 0xdfc28b887913c6 0x1bf437b84ab0e02))) (q (q (w 0x1ca434b870b08fe 0x1c6c482403d860a 0xf417486910bce 0x16fc2db86370066) (w 0xce4385831f064e 0x7c00180070082 0x49c37d80250dfa 0xc437280290012)) (q (w 0x1423f803b0dee 0x1774001803e800f 0x9437e80070d0a 0xc4372803b0dee) (w 0x10400f800508fe 0x161f8830c8007 0xcea003c1c70d25 0x256c2cf4009856a)))))) (q (q (q (q (q (w 0x102c1c482c6803f 0xfd40a389ae8067 0xe1201dc38b08ce 0xf62d4842d0246) (w 0x10b42d483dd0835 0xfc33a803c807f 0x273c18985a9085a 0xfe47884e0807b)) (q (w 0x45a020c5650df5 0x15e010804381be 0x1b9a02fc1651429 0x15b422b40658d72) (w 0x32c06785b280cf 0x1de2ad883480df 0x243a042c17d0dcd 0x70c373408d8cfa))) (q (q (w 0x2ec0c181f8811f 0x28633f800c813f 0xc8a053c0b504d1 0x2d413540ad85f6) (w 0x2de03a81768163 0x28205cc52d0ded 0x32050c4310232 0x150a05ec0e301da)) (q (w 0x3c00640c18336 0x4bc03c8081046a 0xf4c45684af0ba2 0x47409080c1079a) (w 0x22e412882a30dce 0x15ec15283810416 0x17dc0ad82fb0902 0x11dc33686b70ce2)))) (q (q (q (w 0x17437187b10da2 0x2e432687650d0e 0x3406f88c480f3 0x7b42e980a7013e) (w 0x17437180790ec2 0x1ec434386d111b2 0x11fc144864d0eca 0x56c17d84850902)) (q (w 0x1d9c14a87010172 0x17605c83f508ba 0x3940448595027d 0x1b8c17781650922) (w 0x17414a83d90e02 0x3405c80030dea 0x1e604f8289014e 0x1b8c45c81650159))) (q (q (w 0x17414a83d90e02 0xc37a80790396 0x17a03cc2890172 0x15ac243849b079a) (w 0x17c01886f480bf 0x1c0437188b90116 0x174c16282a50172 0x122a02fc2cd0dfe)) (q (w 0x2e40a68463054a 0x17c38082cd0dfe 0x27e144826880bf 0xa240b486b50085) (w 0xa243ce4043886e 0xf241d98754814f 0x11fc410881f0fe2 0x8041ec814d0b2e))))) (q (q (q (q (w 0x8243ce86e30416 0x1b9c0cd86f908c6 0x174c17781ed016e 0xb2c15282890dfa) (w 0x2e416686ff07ea 0x2de11d80a6815b 0x10c04f82c5015a 0x27c16280b6815b)) (q (w 0xcdc1b483a6816f 0x60c04180df0226 0x1a1c389857b09f6 0x15c379846309c6) (w 0xc437884790dc2 0x11fc25084a7070a 0x22a4100826b0b2e 0xbbc05b80a7063a))) (q (q (w 0xa9414480ad0ba6 0xb3437f82c50596 0x1be202bc043013e 0x15c021805f80be) (w 0xc37a4057813e 0xa643fa87148107 0x26c437183d9029a 0x37c0c1839e814f)) (q (w 0x29e37e86ff014e 0x45a056c6a301bd 0x29c056811306d6 0xa94144805f0b42) (w 0x15c19080430596 0x27c16686ff08c6 0x17fa021c0430df2 0x5a425582890e76)))) (q (q (q (w 0x10c05d80b5001a 0x12442e6807880af 0x1741e683d90dc6 0x18c02b86f902b6) (w 0x10c05d80b5001a 0x1bfa02ec0430f12 0x107402e805f8626 0x17602180bf0172)) (q (w 0x1e241c582950df1 0x2e4021805d0e02 0x53413e405d80ae 0x171408d86e30e02) (w 0x2ec37c800d02b6 0x15c37e8043016a 0x1e2402e80b90716 0x18437340438086))) (q (q (w 0x1762b5846880af 0x1b9a030c2d10c39 0x2c48140638382 0x1ed2005c35512ce) (w 0x1b9a03cc3eb09e6 0x10dc2bf409f89f2 0x2b613e838a814f 0x148205bc89d0715)) (q (w 0x19a41c540b98862 0x30643d8788817f 0x1b9a061c3e50715 0x89c37340cd846e) (w 0x35611e86e681a3 0x1b9a06cc23f0dcd 0x13c437340e589ee 0x3b614386e681cf))))))) (q (q (q (q (q (q (w 0x1b9a078c22b0dcd 0x1d4373407380e6 0x1a603486e680eb 0x1b9a07bc1bd0dcd) (w 0x5e437340f98332 0x3fe0bf86e681fb 0x1b9a036c06d0dcd 0x6fc37341058376)) (q (w 0x44e04284d4821f 0x236c1124119813e 0x1e15e80068237 0xe54054802f0b61) (w 0x1c2431287b11292 0x177c083802f01ba 0x1c22090c0a9067e 0x48406e81330e8e))) (q (q (w 0xcfc2ef8107005e 0x156c3ba41218152 0x4c00a80110e92 0x1dcc3ad844c8023) (w 0x4409081310be6 0x4e19f85df020e 0x1c343ad81890071 0x1c6201cc5ef0be6)) (q (w 0x48615f82ad0c5a 0xb1c47d85230b25 0x1bea092c949072a 0x61c0c9810f01ce) (w 0x18cc0c487f701b2 0x48436d81250ce2 0x16dc083804b02da 0x1bbc2de81ff05c6)))) (q (q (q (w 0x1ec409240e7856a 0x48630e86250e52 0x22b43bf839503c5 0x95c2df80e70dfa) (w 0x16f40ff82e30242 0xb8c12386d70b6e 0x39e15682bf0c26 0x1ca43fb81f70b25)) (q (w 0xb1c33886670c66 0x47c1bd8379088a 0x17a401c80e7025e 0xab415f861305c6) (w 0x20404984b28073 0x12ea049c5cf11f6 0x1a1c0978093071e 0x101433887650bee))) (q (q (w 0x41c01c8553053e 0x95a01cc5e9057e 0x17743d1870d0e32 0x1bc2fc80390bbe) (w 0x32c06782471156 0x52400982bf055a 0x3a43d584288073 0x33407881ce80df)) (q (w 0x1d404f83748127 0x39e2b08700819b 0x3c606783b10691 0x48619b84f30a35) (w 0x9aa092c2bd0b31 0x26040314127810a 0xec4211412b811e 0x125c1f1412d884a))))) (q (q (q (q (w 0x27c0428960826b 0x198c4b9800c826f 0x1c4c40e86008273 0x19e209ec45d0eca) (w 0x11c0954141886e 0x1cc047404780c6 0x524150407381aa 0x14ec10580a4828b)) (q (w 0x63c0da40a58a7a 0x54e15788d6828f 0x188204ec4890139 0x2c475415783e6) (w 0x10ac4b389431192 0x59622f80828017 0xfa409181350709 0x2437541358b4a))) (q (q (w 0x59e08180098ad2 0x3bc4fc416b81ce 0x126409a40ef8192 0x7ec37a4135885e) (w 0x12fc1f686e282e3 0x126400481430296 0x1be40b5842f089e 0x14da004c0e702ca)) (q (w 0x269c10c816f0fce 0x145c273818f0c5e 0x5ce198871e82d7 0x5c20b2c1650df1) (w 0x1bbc01e86ff08ce 0x1bd2004c1650012 0xe4080416588ce 0x52434883af0bce)))) (q (q (q (w 0x2e00586f48073 0x5c60e781950019 0x69408780fd01fe 0x354051808b0112) (w 0x26641e680e502be 0xe429884bb0dc6 0x9bc0a48009083a 0x1bf400580a381ce)) (q (w 0x159437c86e5117a 0x35642986f48017 0x4c404084451241 0xf4c1ec81d9002e) (w 0xb5c48f82590bee 0xb0406a86930bb6 0x1bf4004800b0dfe 0x2e37286f90292))) (q (q (w 0xc37a80a31179 0x159437e86f90dca 0x5c0018478802f 0x26240eb400b8016) (w 0x3640b9809f0a0a 0x27b200bc3050662 0x52425d83cd013e 0x28e20e80090072)) (q (w 0x1bd206ac2a5088d 0xcc406c80170146 0x39a00bc0e7060a 0x91c00b86ff0d9a) (w 0x2c37286f9117a 0x5e3df87088017 0x4433886270c79 0xb1c10d8213005e)))))) (q (q (q (q (q (w 0xf3c18880d7020e 0x233c25d86410bbe 0xc37a8503067e 0x1b940aa8009056a) (w 0x1be400586ef0dfa 0xeb43d880328023 0x12d425d86250bbe 0x1bd428182cf067e)) (q (w 0xad40aa8009004a 0x1e9a017c8bd0dde 0x102c25d801b0712 0x1d943488787080a) (w 0x6e2ef85e70f46 0x1be4372802f0021 0x634202400b8016 0x19cc2ef801b0eca))) (q (q (w 0x233c25a848911f6 0x402008c1490072 0x52419f80130bbe 0x1a7c24f87fa8027) (w 0x19bc04684dd0912 0x196c37d851709ce 0xcbc12b801902da 0x156c2ab83f907ee)) (q (w 0x1e8c3b284050816 0x1bd40a481e10dfe 0x4ba00cc2ad057e 0x2a433880810bee) (w 0x22b406e80330ba2 0x12d425d804f0912 0x40408388cf117e 0x642ef868711be)))) (q (q (q (w 0x52433b8013057e 0x107400486f50022 0xc37c86fd01ce 0x4a005c00b0dca) (w 0x1bbc004841d01aa 0x1b9437c81e10dfe 0x4600580030dea 0x2c0088305005d)) (q (w 0x1402005c6e50df2 0x12ec46083890912 0x1a4420585771112 0x177c2f387650e26) (w 0x5c45e40118ad6 0xb0400487010ad6 0x1584005803d0dfe 0x2e07381670dde))) (q (q (w 0x1bbc3a880750a1d 0x14ea009c00b0862 0x1ac409781d5072e 0x28cc35086970bee) (w 0x1bc09d8343023a 0x107423f84830912 0x5e074851709ce 0x5e00b8721096d)) (q (w 0x1ac40528a31006d 0x8c31986270eca 0x3435086990d2e 0x4ec1a180af1466) (w 0x107423f848900de 0x18bc16a80fb0012 0x2c074851709ce 0x161200cc14d0dc6))))) (q (q (q (q (w 0xe1409d801b8896 0x13ec1a383871192 0x954518853b054a 0x64168861d0d62) (w 0x1b8c2748071018e 0x56c2518017029a 0xb5417182e101d2 0xa0c37582470c5e)) (q (w 0xffc2ba800b0012 0x1ba00bc51709ce 0x12dc519847f0686 0x1a5c2b4876d0dd6) (w 0x8842a086b10d76 0x10742c086e3029a 0x139c00584310012 0x3a400540198a2e))) (q (q (w 0x8c00b80188047 0x7740b7874a802f 0x18bc123816b134e 0x12f200cc51709ce) (w 0xcdc36d836f0d36 0x120c2b883850b16 0x12bc030402f8876 0xbc4d380191462)) (q (w 0xa0c375862f0946 0xf6437180710b02 0x5c1e683cf07a6 0x10c400485170046) (w 0x1bec07384e70016 0x1bbc00980830dfa 0x11fc03740178df2 0x159400b4019883a)))) (q (q (q (w 0x15a451986ea802f 0x1ca44af80190686 0x1f0c28b86c90d2e 0x51a00cc4e70016) (w 0x15e42bd806709fa 0x1a64369847702a6 0x1bac38482310c4e 0x1bd42b184e70582)) (q (w 0x4c00c87010062 0x1bf400580090df6 0x1be400b86ff0aca 0x53c19d80e6802f) (w 0x5c00cc8bd056a 0x25dc37540178df2 0x17436985690c4e 0xe4437f85610e02))) (q (q (w 0x7ec37a800b0dde 0x38409486e28047 0x1bfc395814b0932 0x2c4fa80ef0676) (w 0x39c01182b50dfa 0xd4c2284023802e 0x5c00580230df6 0x1c1c37f4017917a)) (q (w 0x200450486d28047 0x38409a402f856a 0x9601280168063 0x112c1da809108d5) (w 0x1c2430e871f0e1a 0xa944798207040a 0x153c2a483bd0982 0x13cc1178505088e))))))))) (q (q (q (q (q (q (q (w 0x1bbc00b85a7004a 0x8c00986eb0df6 0x15a438086f90dd6 0x159437c80190ac2) (w 0x220c0e483848027 0x5c0b4852b0b56 0x66009800b0862 0x3bc3958031002d)) (q (w 0x22f2005c0130016 0x1bbc00586ff005e 0x158400487010032 0xd3406640098aca) (w 0xd82005c43107be 0x5742288881083e 0x1bfc00183128027 0xa40b240178012))) (q (q (w 0xa200cc0170aea 0x1c9c37a40238aea 0xa61608578804b 0x1b3c3b980230049) (w 0x15ac01480090dee 0x263808019002e 0x1bd200cc023002d 0x241400b8019127a)) (q (w 0x120422940098012 0x6645585e8802f 0x8e2d182fb0f75 0x4da009c1230025) (w 0x2415340258012 0x24164888a8053 0xc6004834a805f 0xce15e814f109d)))) (q (q (q (w 0x145c325403788c6 0x118c01980e68073 0x17638689e88067 0x18600486bf0dc9) (w 0x23c1c280870125 0x2140058075021a 0x4aa005c009013e 0x2a033c00d00d2)) (q (w 0x1b94255800308f2 0x2e37b8061004a 0xdd41cc809b091d 0x23c031804701b6) (w 0x39403a80b900ce 0x2404280b10aca 0x1bdc00580610862 0x1c02005c6e50956))) (q (q (w 0x9637f86eb006e 0x1e54481801b0165 0x1c41f7812106ea 0x6e27984310a0a) (w 0x93c02680530bad 0x1c3430387cd0356 0x87431f86430f02 0x6c013c6e3004e)) (q (w 0x98412e80bd029e 0x63c254816d0306 0x1c0416e85650df6 0x2c01286eb0012) (w 0x564013401b8ac2 0x1bec050818f0286 0x15940b6818305ba 0x1bfc2b084a90e02))))) (q (q (q (q (w 0x6c37580090066 0x6e37286f70016 0x18c2012c4e70071 0x145c012818f09ce) (w 0x1bf4012c5650df6 0x1bdc375800b01ce 0x10c377400b8036 0x24005801b8dca)) (q (w 0x9e09e86868017 0x74a019c2bd11fa 0x19c43d886490da2 0xe2c15e80170c9a) (w 0xcc2428027029e 0xc37a838b057a 0x2e004801b0016 0x5e38986a509a1))) (q (q (w 0x7bc08d83d50629 0x1b642858587143e 0x5c320862b0d0e 0xaec35386d70912) (w 0x55442782dd0556 0x6e004856b010a 0x21400d84a90dfd 0x1bf427980030dea)) (q (w 0x15400c401b8012 0x7c14b80a9023e 0xe243cd88a7128a 0x12ec24483db071e) (w 0x52436b845f096a 0x282a00cc2dd107e 0x18cc2f3828f1176 0x6434883af0c92)))) (q (q (q (w 0x117c16e81490036 0xd200cc0030dea 0x6e00186f50076 0xc37a838b0069) (w 0x6400d8700803f 0x1bd404288148033 0xa437f84f30006 0xb0c09e401b8012)) (q (w 0x52422f85df0022 0xe1404381ce8023 0x159427a85070a12 0x57c1f782fd0132) (w 0x20ac02586e30482 0x11e42798149020e 0x1bac00c86ef0052 0xc25586fd0016))) (q (q (w 0x1bfc2b5801b0022 0x1bbc22f86fd0052 0x2b437b86eb0032 0xc37a800b0292) (w 0x1bdc06980c28023 0x1bac0a485610033 0x1bd400887010016 0x1dc03f40118006)) (q (w 0x1d340fe401b8202 0xebc00a88cf1292 0x41c06580cf00b6 0x5622f815501ae) (w 0x191c34888cf03f9 0x55400a85e50bce 0x541e7809c802b 0xb7436b845f00b2)))))) (q (q (q (q (q (w 0xc37a86ef02aa 0x25241978112802b 0x1b8c29886870eca 0x1bd4076807308be) (w 0x2407280850006 0x117c003801e804f 0x9c37780150e02 0x1bac00186f50016)) (q (w 0xa843fd40158022 0x1db41d5894911be 0x191c39487650bc2 0x1b5c31f86410c86) (w 0x87c0a482dd0a16 0x9c00f8700804f 0x1bac00880150dde 0x7e00186f50016))) (q (q (w 0x5141a482ff0d09 0x22ac2da88fb0ca6 0x6c24480cb019e 0x145c0c784e7011a) (w 0x117c00780eb0df6 0x6e0a480030dea 0xb3439a83171239 0x145c04640298012)) (q (w 0x159409d86fb08fe 0x3cc00680af0052 0x9b413388a10036 0x1b8c0af82cd0292) (w 0x1bdc2b087010cee 0x3ec00186f508be 0x2240b840298012 0x23423f813f0116)))) (q (q (q (w 0x3cc2b286fb0a2e 0xa40c081830e6a 0x7c2b0815f0e02 0x5241c586ff0dee) (w 0x1bd422f86770dc6 0x1bac00880150006 0x1a00fc0090016 0x1642003c45f004e)) (q (w 0xb542b286fb0a2e 0x6343d340278276 0x243c1c383af0a3a 0x11fc46488311356) (w 0x9a014c14908be 0x9b407980c5015e 0x107407d80030036 0x13fc006401b8012))) (q (q (w 0xca409f88a90112 0x60c130873501e6 0x8240af801b0302 0x1bd422f86770dc6) (w 0x2aa00dc0090006 0x16b4014801b054a 0x14bc25585890ad6 0x1bbc2ba845f0292)) (q (w 0x39c00186f5000e 0x2c00a86eb003e 0x2c0a480190022 0x1e37580030dea) (w 0x2d2005c00904f5 0x2405d40118012 0x660048182802b 0x79200dc0090ba5))))) (q (q (q (q (w 0x24060401f8012 0xa600486a8804f 0x742010c0090041 0x2427540338012) (w 0x76004801c806b 0x21201bc0090089 0x2402140398012 0x11600486be8087)) (q (w 0x3da026c00901d9 0x2405840538012 0x16e004806480b3 0x502030c009024d) (w 0x2408c40638012 0x3944b980668013 0x19601c804500b2 0x1be42d2842f0025))) (q (q (w 0x1c041838b0dee 0x4e37e86e50dfe 0x11c37c83eb0a21 0x11402c806700ae) (w 0x27c01c84d9000e 0x1c37c40478dca 0x50c3e386e280af 0xaf4184884f043a)) (q (w 0x38c377870108ce 0x10c2b081390022 0x1dcc0138a2080b3 0x200410e86cf0dc6) (w 0x37c23382bd0612 0x9e37b83f50cc6 0x16401380a70e01 0x20c009804700ae)))) (q (q (q (w 0x1bf437280430dde 0x3400881168027 0x862ff802101be 0x9e1c580410ded) (w 0xfd4004832f0801 0x1572004c55f0e02 0x14940ab86ab0992 0x1ca438288a3091a)) (q (w 0x200410682150d92 0x2423382bd0612 0x10437b83f505ba 0x157c3808083004e) (w 0x10c37780130df6 0x492004c6fd0dca 0xc37a80138206 0x8040e7402781f6))) (q (q (w 0xbc03c8109003e 0x15c01386ff0b4a 0x4a00fc0e70012 0xec37b402781f6) (w 0x2400f80030dea 0x23bc00e8004803f 0x1724377400587e2 0x1200ec057003e)) (q (w 0x1b8c23f80058b56 0xbdc233843d0e82 0x1bdc37a80d30062 0x1bfc2d5858909e6) (w 0x13643778003007a 0x2402b801f003a 0x113c21e86e2805f 0xcac2618005800a))))))) (q (q (q (q (q (q (w 0xd426387450e6a 0xfac37b86fb01a6 0xc37a86ef0b56 0x7c00e8007005e) (w 0x110a017c00900ae 0xfac17d849d000a 0x15c37786f50e02 0xbc37b800901a6)) (q (w 0x1bf4001801d003e 0x19437240058dd6 0x8e2004c56500ae 0x1b8c10582ed02c2) (w 0x40c0a8850b1332 0x7607d803d0dde 0x7e1e883b70129 0xff403e83d7012d))) (q (q (w 0x14410b401f803e 0xbb43718223003e 0x324067872b01c2 0x15542a985711306) (w 0x175445d871d124e 0x191438687290eca 0x74081863f0c82 0x1bfc01e86ef05ba)) (q (w 0x135200ec0fb083a 0x1b4079842906be 0x257c23f89710256 0x9c377804d085a) (w 0x1c01c80e5003a 0x2400186f50df6 0x1b6200fc057000a 0x15ac233801f002e)))) (q (q (q (w 0x39437a86fb003a 0xe400280070006 0x262b2800900ae 0x5e00480250009) (w 0x15c37f803d0dde 0x1b9402186ee803b 0x17407884e0803f 0x9628b86970216)) (q (w 0x135c079835d0851 0xcc0b6800f09a2 0xfe4204400f835e 0x13c02a83330b7a) (w 0x943018667001e 0x13f432886570bf2 0x186430b85bb09f6 0xb8420e84770aee))) (q (q (w 0x15ac0c7849505c6 0x145c2338499085a 0x14004801f09ce 0x15c00b86f5003a) (w 0x1a5c01f400f8006 0x126400786c90962 0x139c28b818f085a 0x1040048057000a)) (q (w 0x11403a80628013 0x5e02b800f8dca 0x1cc37184670879 0x760728039009a) (w 0x34c00e80130ddd 0x17c00b80fb0dee 0x4e04180030012 0x20c02f821f0611))))) (q (q (q (q (w 0x2400280030026 0x96333867a802f 0x145c273802780ba 0xbe37b80d3031e) (w 0x228c1a185150091 0x1c34394827304ee 0x10c37280d3004a 0x4c041805f0dee)) (q (w 0x5c00180090dde 0x8cc3b0865e8067 0xfd42b5870b025a 0x1bdc02186e501a6) (w 0x1bbc002808300be 0xb8400b80030012 0x13b4012803305c6 0x10c372802f0df6))) (q (q (w 0x4c04186f70dde 0x2600b80050012 0x5e37b801381ce 0x74012c03b0ddd) (w 0xe2c37c800f01a6 0xc37a8007002e 0xac1d284d6801f 0x18e423e401d867a)) (q (w 0x288408a86e30096 0x57402186ef043e 0x102403d85b08057 0x17c43b284190266) (w 0x18fc32084fd0e1a 0xfd423e814b0926 0xbe1c582bd08ce 0x1b8c1f689190251)))) (q (q (q (w 0x444006802d005e 0xe2c06f802b0022 0x8402186ef043e 0x1ac00e400d82ba) (w 0x127400680150032 0x14bc000818f09ce 0x1bd4380873d1132 0x2437c86e5002e)) (q (w 0x3c0028003000e 0x1bd401286f68003 0x3600980010006 0x340118515004d) (w 0x1bd437d818f09ce 0x437b80d3001e 0x2437c80130e02 0x157c0018007000a))) (q (q (w 0x637580090e02 0x158c00040058ad2 0x1bdc05f8082800f 0x2600080f5000a) (w 0x3e4082850d006d 0xc376801b01a2 0x14c030805b0072 0x1c02006c0090002)) (q (w 0x1c02007c6f9052a 0xa9400386f7016e 0x34002800100b6 0x1600286f6800f) (w 0x1bba006c009003d 0xc1c37c40098012 0x2c002800d0062 0xc37a80010012)))))) (q (q (w 0x277429984ee801b 0x1834394829d0052 0xa9415882c309fa 0x21d432f86710cce) (w 0x139c00781630cf6 0x16242b5800d0dfa 0x1bec004800b000e 0x107402f80010ace)) (w 0x1400186f507ea 0x101ea 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h15 h28 h36 h44 h58 h59 h64 h78 h79 h114 h123 h124 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u14 := (R (R (R Z3958 u60 60) u78 78) u124 124)
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u100 := (R (R (R Z4111 u36 36) u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2612791 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1159 85),(R (R Z2138 u44 44) u58 58),Z3501⟩,⟨(R Z270 u5 5),Z1425,Z2383,Z3754⟩,⟨(R (R (R Z588 u10 10) u28 28) u44 44),(R u79 Z1596 79),(R (R Z2776 u50 50) u53 53),(R (R Z4166 u60 60) u124 124)⟩,⟨(R u114 Z927 114),(R u101 Z1891 101),(R (R Z3206 u122 122) u125 125),(R u114 Z927 114)⟩⟩,⟨⟨(R u65 Z64 65),Z1201,(R (R Z2191 u44 44) u59 59),Z3566⟩,⟨Z403,(R u85 Z1481 85),(R u79 Z2424 79),Z3792⟩,⟨(R u79 Z656 79),Z1648,Z2824,(R u79 Z656 79)⟩,⟨(R Z984 u81 81),(R u101 Z1939 101),Z3299,(R Z984 u81 81)⟩⟩,⟨⟨(R u65 Z127 65),Z1228,(R u37 Z2285 37),Z3615⟩,⟨Z505,(R u14 Z1519 14),Z2484,Z3854⟩,⟨(R u79 Z776 79),(R u114 Z1758 114),(R Z2884 u64 64),(R u79 Z776 79)⟩,⟨Z1039,(R u101 Z1995 101),Z3328,Z1039⟩⟩,⟨⟨Z175,Z1328,(R u14 Z2344 14),Z3668⟩,⟨Z541,Z1566,(R Z2619 u59 59),Z3907⟩,⟨(R u79 Z812 79),(R u100 Z1850 100),(R u123 (R u121 Z3037 121) 123),(R u79 Z812 79)⟩,⟨(R u85 Z1104 85),(R u100 Z2044 100),Z3434,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1180,(R (R Z2142 u10 10) u58 58),Z3512⟩,⟨(R u79 Z331 79),Z1432,Z2390,Z3760⟩,⟨Z594,(R (R Z1628 u28 28) u64 64),(R u114 Z2792 114),Z594⟩,⟨Z941,(R u37 Z1906 37),Z3211,Z941⟩⟩,⟨⟨(R u65 Z71 65),Z1214,(R Z2218 u105 105),Z3572⟩,⟨(R u1 Z417 1),(R u14 Z1503 14),Z2429,Z3817⟩,⟨(R u14 Z687 14),Z1656,(R Z2854 u117 117),(R u14 Z687 14)⟩,⟨Z995,Z1958,Z3306,Z995⟩⟩,⟨⟨Z139,(R u57 Z1242 57),(R u101 Z2304 101),Z3619⟩,⟨Z512,Z1533,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3873⟩,⟨(R u14 Z790 14),(R (R Z1787 u33 33) u36 36),Z2907,(R u14 Z790 14)⟩,⟨(R u85 Z1060 85),(R u101 Z2000 101),Z3339,(R u85 Z1060 85)⟩⟩,⟨⟨Z181,(R (R Z1337 u89 89) u122 122),Z2356,Z3708⟩,⟨(R u79 Z545 79),(R Z1579 u15 15),(R (R (R Z2671 u36 36) u50 50) u60 60),(R (R Z4047 u60 60) u124 124)⟩,⟨Z822,(R u100 Z1862 100),(R u123 (R u121 Z3041 121) 123),Z822⟩,⟨(R u85 Z1110 85),Z2051,Z3445,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1189,Z2161,Z3519⟩,⟨Z353,(R Z1445 u124 124),(R Z2406 u15 15),Z3764⟩,⟨Z605,(R (R Z1632 u28 28) u64 64),(R u114 Z2797 114),Z605⟩,⟨Z946,(R u37 Z1910 37),(R (R Z3236 u59 59) u64 64),Z946⟩⟩,⟨⟨(R u1 Z91 1),Z1218,(R u100 Z2258 100),Z3578⟩,⟨(R u65 Z443 65),(R u14 Z1510 14),(R (R Z2456 u44 44) u64 64),Z3826⟩,⟨(R u14 (R Z694 u10 10) 14),Z1730,Z2862,(R u14 (R Z694 u10 10) 14)⟩,⟨(R Z1014 u28 28),(R u37 Z1969 37),Z3317,(R Z1014 u28 28)⟩⟩,⟨⟨Z152,Z1288,Z2330,Z3641⟩,⟨Z521,Z1544,(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3878⟩,⟨Z794,(R u100 Z1798 100),(R u57 Z2923 57),Z794⟩,⟨(R u21 Z1077 21),Z2021,Z3380,(R u21 Z1077 21)⟩⟩,⟨⟨(R u100 Z185 100),(R (R Z1363 u28 28) u59 59),Z2367,Z3715⟩,⟨(R u79 Z550 79),Z1584,Z2680,Z4115⟩,⟨Z897,(R u100 Z1867 100),(R u57 Z3117 57),Z897⟩,⟨(R u21 Z1131 21),Z2057,Z3452,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1195,(R (R Z2168 u105 105) u122 122),Z3525⟩,⟨Z395,(R u21 Z1456 21),(R u79 Z2415 79),Z3786⟩,⟨Z616,Z1641,Z2812,Z616⟩,⟨Z967,(R u101 Z1932 101),Z3292,Z967⟩⟩,⟨⟨(R u1 Z103 1),Z1222,(R Z2272 u124 124),Z3610⟩,⟨Z495,(R u14 Z1514 14),(R (R Z2460 u44 44) u64 64),Z3830⟩,⟨(R u79 Z772 79),(R u114 (R u100 Z1752 100) 114),Z2875,(R u79 Z772 79)⟩,⟨Z1027,(R u101 Z1985 101),Z3322,Z1027⟩⟩,⟨⟨(R Z163 u36 36),(R (R Z1313 u10 10) u58 58),(R u14 Z2336 14),Z3661⟩,⟨(R Z533 u15 15),Z1557,Z2594,Z3882⟩,⟨(R u79 Z808 79),(R Z1817 u97 97),(R u57 Z2927 57),(R u79 Z808 79)⟩,⟨(R u21 Z1082 21),Z2031,Z3427,(R u21 Z1082 21)⟩⟩,⟨⟨Z247,(R Z1388 u89 89),(R Z2378 u78 78),Z3721⟩,⟨Z562,Z1588,(R u100 Z2692 100),(R (R Z4138 u60 60) u124 124)⟩,⟨(R u114 Z922 114),(R u37 Z1875 37),(R (R Z3181 u58 58) u64 64),(R u114 Z922 114)⟩,⟨(R u21 Z1143 21),(R u57 Z2074 57),Z3488,(R u21 Z1143 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1166 85),(R (R Z2139 u10 10) u44 44),Z3508⟩,⟨(R (R Z294 u69 69) u78 78),Z1426,Z2385,Z3756⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),(R u79 Z1599 79),(R (R Z2778 u50 50) u53 53),(R (R (R Z589 u10 10) u28 28) u44 44)⟩,⟨(R u114 Z929 114),(R u101 Z1895 101),(R (R Z3207 u122 122) u125 125),(R u114 Z929 114)⟩⟩,⟨⟨(R u65 Z66 65),Z1202,(R (R Z2193 u44 44) u59 59),Z3568⟩,⟨Z404,(R (R Z1496 u89 89) u125 125),(R u79 Z2426 79),Z3794⟩,⟨(R u79 Z657 79),Z1653,Z2826,(R u79 Z657 79)⟩,⟨(R Z985 u81 81),(R u101 Z1940 101),Z3300,(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z128 65),Z1230,(R u37 Z2287 37),Z3616⟩,⟨(R Z506 u78 78),(R u14 Z1520 14),Z2485,Z3861⟩,⟨Z777,Z1765,(R Z2885 u64 64),Z777⟩,⟨Z1041,(R u101 Z1996 101),Z3331,Z1041⟩⟩,⟨⟨(R u100 Z176 100),Z1331,(R u14 Z2345 14),Z3670⟩,⟨Z542,Z1571,(R Z2643 u113 113),(R (R Z3915 u60 60) u124 124)⟩,⟨(R u79 Z813 79),(R u100 Z1851 100),(R u123 (R u121 Z3038 121) 123),(R u79 Z813 79)⟩,⟨(R u85 Z1105 85),Z2045,Z3436,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1182,(R (R (R Z2143 u10 10) u44 44) u58 58),Z3514⟩,⟨(R u79 Z334 79),Z1434,Z2394,Z3761⟩,⟨Z599,(R (R Z1629 u28 28) u64 64),Z2793,Z599⟩,⟨Z943,(R u37 Z1907 37),(R (R Z3232 u59 59) u64 64),Z943⟩⟩,⟨⟨Z87,Z1215,(R u100 Z2251 100),Z3574⟩,⟨(R u1 Z421 1),Z1504,Z2435,Z3820⟩,⟨(R u14 Z691 14),Z1657,(R Z2855 u117 117),(R u14 Z691 14)⟩,⟨(R Z1010 u28 28),(R u37 Z1959 37),Z3310,(R Z1010 u28 28)⟩⟩,⟨⟨Z141,(R u57 Z1245 57),(R u101 Z2311 101),Z3620⟩,⟨Z515,Z1537,(R u114 Z2579 114),Z3874⟩,⟨(R u14 Z791 14),(R (R Z1788 u33 33) u36 36),Z2908,(R u14 Z791 14)⟩,⟨(R u85 Z1062 85),Z2009,Z3341,(R u85 Z1062 85)⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z1338 u89 89) u122 122),Z2358,Z3710⟩,⟨Z546,Z1580,(R u114 Z2674 114),(R (R Z4062 u60 60) u124 124)⟩,⟨Z823,(R u100 Z1864 100),(R u57 Z3106 57),Z823⟩,⟨(R u85 Z1112 85),(R u100 Z2054 100),Z3446,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1191,(R (R Z2164 u105 105) u122 122),Z3521⟩,⟨Z366,Z1447,Z2409,Z3767⟩,⟨Z612,Z1635,(R Z2803 u117 117),Z612⟩,⟨Z954,(R u37 Z1911 37),(R Z3237 u59 59),Z954⟩⟩,⟨⟨(R u1 Z92 1),Z1219,(R u100 Z2260 100),Z3579⟩,⟨(R (R Z455 u89 89) u105 105),Z1511,(R Z2457 u44 44),Z3827⟩,⟨(R u14 (R Z697 u10 10) 14),(R (R (R Z1735 u33 33) u36 36) u50 50),Z2863,(R u14 (R Z697 u10 10) 14)⟩,⟨(R Z1015 u28 28),(R u37 Z1970 37),Z3318,(R Z1015 u28 28)⟩⟩,⟨⟨Z153,(R (R Z1309 u10 10) u28 28),Z2332,Z3644⟩,⟨Z522,(R Z1547 u78 78),(R u114 (R Z2590 u113 113) 114),Z3879⟩,⟨Z795,(R u100 Z1799 100),(R u57 Z2924 57),Z795⟩,⟨(R u21 Z1078 21),Z2025,Z3390,(R u21 Z1078 21)⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z1364 u28 28) u59 59),Z2369,Z3716⟩,⟨(R u79 Z551 79),(R u79 Z1585 79),(R u114 (R u100 Z2685 100) 114),Z4120⟩,⟨(R (R Z906 u17 17) u50 50),(R u100 Z1868 100),(R u57 Z3118 57),(R (R Z906 u17 17) u50 50)⟩,⟨(R u21 Z1133 21),Z2061,Z3454,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1197,(R Z2169 u122 122),Z3545⟩,⟨Z399,(R u21 Z1461 21),(R u79 Z2417 79),Z3787⟩,⟨Z617,Z1643,Z2813,Z617⟩,⟨Z968,(R u101 Z1933 101),Z3293,Z968⟩⟩,⟨⟨(R u65 Z116 65),Z1223,Z2276,Z3611⟩,⟨Z499,Z1515,(R (R Z2461 u44 44) u64 64),Z3831⟩,⟨(R u79 Z773 79),(R u100 Z1753 100),(R Z2880 u64 64),(R u79 Z773 79)⟩,⟨Z1036,(R u101 Z1986 101),Z3323,Z1036⟩⟩,⟨⟨(R Z164 u36 36),(R (R (R Z1314 u10 10) u28 28) u58 58),Z2340,Z3663⟩,⟨(R Z534 u15 15),Z1558,(R Z2615 u59 59),Z3883⟩,⟨(R u79 Z809 79),(R u100 Z1846 100),(R u57 Z2928 57),(R u79 Z809 79)⟩,⟨(R u21 Z1085 21),(R Z2034 u36 36),Z3430,(R u21 Z1085 21)⟩⟩,⟨⟨(R u14 Z258 14),Z1421,(R Z2379 u78 78),Z3722⟩,⟨Z565,(R u79 Z1589 79),Z2753,(R (R Z4151 u60 60) u124 124)⟩,⟨Z923,(R u37 Z1879 37),(R (R Z3184 u58 58) u64 64),Z923⟩,⟨(R u21 Z1144 21),(R u57 Z2076 57),Z3491,(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1170 85),(R (R (R Z2140 u10 10) u44 44) u58 58),Z3509⟩,⟨(R (R Z298 u69 69) u78 78),Z1428,Z2387,Z3758⟩,⟨(R (R Z590 u28 28) u44 44),Z1606,(R u114 Z2790 114),(R (R Z590 u28 28) u44 44)⟩,⟨(R Z930 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3209 u122 122) u125 125),(R Z930 u81 81)⟩⟩,⟨⟨(R u65 Z69 65),Z1205,(R (R Z2194 u44 44) u59 59),Z3569⟩,⟨Z405,Z1500,(R u79 Z2427 79),Z3810⟩,⟨(R u79 Z660 79),Z1654,(R Z2829 u53 53),(R u79 Z660 79)⟩,⟨(R Z988 u81 81),(R u101 Z1941 101),Z3304,(R Z988 u81 81)⟩⟩,⟨⟨(R u65 Z129 65),Z1231,(R u37 Z2291 37),Z3617⟩,⟨(R Z507 u78 78),Z1527,Z2486,Z3866⟩,⟨(R u14 Z788 14),Z1782,Z2889,(R u14 Z788 14)⟩,⟨(R u21 Z1044 21),(R u101 Z1997 101),Z3333,(R u21 Z1044 21)⟩⟩,⟨⟨(R u100 Z177 100),(R Z1335 u89 89),(R u14 Z2347 14),Z3689⟩,⟨(R u79 Z543 79),(R Z1574 u15 15),Z2647,(R (R Z3937 u60 60) u124 124)⟩,⟨Z820,(R u100 Z1852 100),(R u123 (R u121 Z3039 121) 123),Z820⟩,⟨(R u85 Z1106 85),(R u100 Z2048 100),Z3437,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1187,Z2156,Z3515⟩,⟨(R u79 Z335 79),Z1437,Z2399,Z3762⟩,⟨Z601,(R Z1630 u64 64),Z2794,Z601⟩,⟨Z944,(R u37 Z1908 37),(R (R Z3233 u59 59) u64 64),Z944⟩⟩,⟨⟨Z88,Z1216,(R u100 Z2254 100),Z3575⟩,⟨(R u65 Z434 65),(R u14 Z1506 14),Z2437,Z3823⟩,⟨(R u14 (R Z692 u10 10) 14),Z1658,(R Z2858 u117 117),(R u14 (R Z692 u10 10) 14)⟩,⟨(R Z1011 u28 28),(R u37 Z1960 37),(R Z3311 u124 124),(R Z1011 u28 28)⟩⟩,⟨⟨Z147,(R u57 Z1248 57),(R (R Z2325 u105 105) u125 125),Z3632⟩,⟨Z516,Z1539,(R u114 Z2580 114),Z3875⟩,⟨(R u14 Z792 14),(R u100 Z1796 100),Z2910,(R u14 Z792 14)⟩,⟨(R u85 Z1066 85),Z2011,Z3351,(R u85 Z1066 85)⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z1339 u89 89) u122 122),Z2361,Z3712⟩,⟨Z547,(R u79 Z1582 79),(R u114 (R u100 Z2676 100) 114),Z4068⟩,⟨Z883,(R u100 Z1865 100),(R u57 Z3111 57),Z883⟩,⟨Z1129,(R u100 Z2055 100),Z3449,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1193,(R (R Z2166 u105 105) u122 122),Z3522⟩,⟨Z378,(R u21 Z1449 21),(R u79 Z2412 79),Z3774⟩,⟨Z613,Z1637,Z2806,Z613⟩,⟨Z956,(R u37 Z1912 37),(R u123 Z3243 123),Z956⟩⟩,⟨⟨(R u1 Z101 1),Z1220,(R u100 Z2264 100),Z3608⟩,⟨Z488,(R u14 Z1512 14),(R (R Z2458 u44 44) u64 64),Z3828⟩,⟨(R u79 Z751 79),(R u100 Z1749 100),Z2865,(R u79 Z751 79)⟩,⟨Z1021,(R u37 Z1972 37),Z3319,Z1021⟩⟩,⟨⟨Z155,(R (R (R Z1311 u10 10) u28 28) u58 58),(R u14 Z2333 14),Z3645⟩,⟨Z528,Z1553,(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3880⟩,⟨Z796,(R u100 Z1800 100),(R u57 Z2925 57),Z796⟩,⟨(R u21 Z1080 21),Z2026,Z3395,(R u21 Z1080 21)⟩⟩,⟨⟨(R u100 Z187 100),(R (R Z1365 u28 28) u59 59),Z2372,Z3718⟩,⟨(R u79 Z555 79),Z1586,(R u114 Z2686 114),(R (R Z4121 u60 60) u124 124)⟩,⟨(R (R Z908 u17 17) u50 50),(R u100 Z1869 100),Z3158,(R (R Z908 u17 17) u50 50)⟩,⟨(R u21 Z1140 21),(R u57 Z2067 57),Z3456,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1199,Z2170,Z3563⟩,⟨Z401,(R u21 Z1462 21),(R u79 Z2418 79),Z3789⟩,⟨Z618,Z1646,Z2814,Z618⟩,⟨Z970,(R u101 Z1934 101),Z3294,Z970⟩⟩,⟨⟨(R u65 Z117 65),Z1225,(R u37 Z2278 37),Z3613⟩,⟨Z500,(R u14 Z1516 14),Z2482,Z3832⟩,⟨(R u79 Z774 79),(R u114 (R u100 Z1754 100) 114),(R Z2881 u64 64),(R u79 Z774 79)⟩,⟨Z1037,(R u101 Z1987 101),Z3325,Z1037⟩⟩,⟨⟨Z172,Z1325,Z2341,Z3665⟩,⟨(R Z538 u15 15),Z1560,(R Z2616 u59 59),Z3885⟩,⟨(R u79 Z810 79),(R u100 Z1847 100),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u79 Z810 79)⟩,⟨(R u21 Z1086 21),(R u100 Z2042 100),Z3432,(R u21 Z1086 21)⟩⟩,⟨⟨(R u14 Z262 14),Z1422,(R Z2381 u78 78),Z3724⟩,⟨(R (R Z586 u10 10) u28 28),(R u79 Z1591 79),Z2767,(R (R Z4162 u60 60) u124 124)⟩,⟨(R u114 Z924 114),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3204,(R u114 Z924 114)⟩,⟨(R u85 Z1156 85),(R u57 Z2080 57),Z3495,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1171 85),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3510⟩,⟨(R (R Z326 u5 5) u15 15),Z1431,Z2388,Z3759⟩,⟨(R (R (R Z591 u10 10) u28 28) u44 44),Z1609,(R u114 Z2791 114),(R (R (R Z591 u10 10) u28 28) u44 44)⟩,⟨Z936,Z1905,(R Z3210 u122 122),Z936⟩⟩,⟨⟨(R u65 Z70 65),Z1213,(R (R Z2195 u44 44) u59 59),Z3570⟩,⟨Z406,Z1501,(R u79 Z2428 79),Z3816⟩,⟨(R (R Z669 u69 69) u78 78),Z1655,Z2841,(R (R Z669 u69 69) u78 78)⟩,⟨Z989,Z1957,Z3305,Z989⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1239 57),(R u37 Z2296 37),Z3618⟩,⟨(R Z510 u78 78),Z1530,Z2487,Z3868⟩,⟨(R u14 Z789 14),Z1785,Z2906,(R u14 Z789 14)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1998 101),Z3337,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z1336 u89 89) u122 122),(R u14 Z2348 14),Z3707⟩,⟨(R u79 Z544 79),(R Z1577 u15 15),Z2654,(R (R Z4031 u60 60) u124 124)⟩,⟨Z821,(R u100 Z1859 100),(R u123 (R u121 Z3040 121) 123),Z821⟩,⟨(R u85 Z1109 85),(R u100 Z2049 100),Z3439,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨Z35,Z1188,Z2158,Z3517⟩,⟨(R u79 Z343 79),(R Z1444 u124 124),(R Z2404 u15 15),Z3763⟩,⟨Z603,(R (R Z1631 u28 28) u64 64),(R u114 Z2796 114),Z603⟩,⟨Z945,(R u37 Z1909 37),(R (R Z3234 u59 59) u64 64),Z945⟩⟩,⟨⟨(R u1 Z90 1),Z1217,Z2256,Z3577⟩,⟨(R u65 Z437 65),Z1507,Z2444,Z3825⟩,⟨(R u14 (R Z693 u10 10) 14),Z1712,Z2859,(R u14 (R Z693 u10 10) 14)⟩,⟨(R Z1013 u28 28),(R u37 Z1961 37),(R Z3315 u124 124),(R Z1013 u28 28)⟩⟩,⟨⟨Z149,(R u57 Z1251 57),Z2329,Z3635⟩,⟨Z520,Z1541,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3876⟩,⟨(R u14 Z793 14),(R u100 Z1797 100),Z2911,(R u14 Z793 14)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2019,Z3375,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z184,Z1341,Z2366,Z3713⟩,⟨Z548,Z1583,(R u114 Z2677 114),(R (R Z4076 u60 60) u124 124)⟩,⟨Z894,(R u100 Z1866 100),(R u57 Z3112 57),Z894⟩,⟨(R u21 Z1130 21),(R u100 Z2056 100),Z3451,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1194,(R (R Z2167 u105 105) u122 122),Z3524⟩,⟨Z379,(R u21 Z1455 21),Z2413,Z3784⟩,⟨Z614,Z1639,Z2811,Z614⟩,⟨(R Z957 u17 17),(R u37 Z1915 37),(R Z3261 u125 125),(R Z957 u17 17)⟩⟩,⟨⟨(R u1 Z102 1),Z1221,(R u100 Z2267 100),Z3609⟩,⟨Z489,Z1513,(R Z2459 u64 64),Z3829⟩,⟨(R u79 Z771 79),(R u114 (R u100 Z1750 100) 114),Z2866,(R u79 Z771 79)⟩,⟨Z1026,(R u37 Z1973 37),Z3321,Z1026⟩⟩,⟨⟨Z158,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2335,Z3651⟩,⟨Z532,Z1554,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3881⟩,⟨Z797,(R u100 Z1801 100),(R u57 Z2926 57),Z797⟩,⟨(R u21 Z1081 21),Z2027,Z3424,(R u21 Z1081 21)⟩⟩,⟨⟨Z188,(R (R Z1366 u28 28) u59 59),(R Z2377 u78 78),Z3719⟩,⟨(R u79 Z556 79),(R u79 Z1587 79),(R u114 (R u100 Z2689 100) 114),(R (R Z4130 u60 60) u124 124)⟩,⟨Z920,(R u100 Z1870 100),(R (R Z3179 u58 58) u64 64),Z920⟩,⟨(R u21 Z1142 21),(R u57 Z2070 57),Z3458,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1200,Z2188,Z3564⟩,⟨Z402,(R u21 Z1467 21),(R u79 Z2421 79),Z3791⟩,⟨(R (R Z644 u5 5) u15 15),Z1647,Z2823,(R (R Z644 u5 5) u15 15)⟩,⟨Z971,(R u101 Z1937 101),Z3298,Z971⟩⟩,⟨⟨(R u65 Z118 65),Z1226,(R u37 Z2284 37),Z3614⟩,⟨Z501,(R u14 Z1517 14),Z2483,Z3833⟩,⟨(R u79 Z775 79),(R u114 Z1755 114),(R Z2883 u64 64),(R u79 Z775 79)⟩,⟨Z1038,(R u101 Z1988 101),Z3327,Z1038⟩⟩,⟨⟨(R u100 Z174 100),Z1326,(R u14 Z2342 14),Z3666⟩,⟨(R u79 Z539 79),Z1562,(R Z2618 u59 59),Z3886⟩,⟨(R u79 Z811 79),(R u100 Z1848 100),(R u123 (R u121 Z3036 121) 123),(R u79 Z811 79)⟩,⟨(R u85 Z1103 85),(R u100 Z2043 100),Z3433,(R u85 Z1103 85)⟩⟩,⟨⟨(R u14 Z265 14),Z1423,Z2382,Z3752⟩,⟨(R (R Z587 u10 10) u44 44),(R u79 Z1595 79),Z2768,(R (R Z4165 u60 60) u124 124)⟩,⟨(R u114 Z925 114),(R u101 Z1889 101),(R (R Z3205 u122 122) u125 125),(R u114 Z925 114)⟩,⟨(R u85 Z1157 85),Z2117,Z3496,(R u85 Z1157 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
