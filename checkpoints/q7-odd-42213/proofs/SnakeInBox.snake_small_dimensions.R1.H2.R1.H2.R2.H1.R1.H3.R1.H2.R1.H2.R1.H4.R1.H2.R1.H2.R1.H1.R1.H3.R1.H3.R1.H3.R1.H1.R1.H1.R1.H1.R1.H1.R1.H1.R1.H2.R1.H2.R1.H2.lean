import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2711946 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136354743648356) (lf 57349) (lf 57349)) (lf 12819226767) (lf 101553901283135817486237712) (lf 2040021)) (node (lf 95117487743109) (lf 1548349) (lf 136903762026697) (lf 3162391)) (node (lf 17593863946248) (lf 9445602264933595480224) (lf 53332690051153) (lf 3342685)) (node (lf 99517413499013) (lf 972891882211819716) (lf 7315693645) (lf 1638472))) (node (node (lf 13221568645) (lf 106114751783057) (lf 8855378520966094717072) (lf 8188166204)) (node (lf 369322658980085779) (lf 103916399665309) (lf 14832853147) (lf 3227941)) (node (lf 120409073885339) (lf 125907840344261) (lf 9445746396616225063072) (lf 3211631)) (node (lf 1035927981531652230) (lf 7315529805) (lf 69826438291503) (lf 131953475846196))) (node (node (lf 10134560903) (lf 3691405331) (lf 990910679573102740) (lf 140754603065534)) (node (lf 117108525670533) (lf 11732696719070832541742) (lf 105180088500219139439820828) (lf 3244337)) (node (lf 35736342732817) (lf 56630687948871) (lf 61029942616135) (lf 136349106503696)) (node (lf 1417261) (lf 5436465223) (lf 1144045712428351662) (lf 125357211287616))) (node (node (lf 84122371432583) (lf 34088551759894) (lf 122060287959190) (lf 1157561459784024256)) (node (lf 118207768879251) (lf 35738289143856) (lf 69825498701903) (lf 3211591)) (node (lf 123705863905425) (lf 963883583378350214) (lf 130857387475110) (lf 1277980)) (node (lf 1433647) (lf 16040845519) (lf 132507191877809) (lf 126458065109076)))) (node (node (node (node (lf 1106053) (lf 139653412798566) (lf 1106053) (lf 1106053)) (lf 35737416622097) (lf 123709085573265) (lf 1745077)) (node (lf 1216014783430647814) (lf 4094124061) (lf 136904298930329) (lf 3293463)) (node (lf 88520954912905) (lf 46734412161093) (lf 53332622934096) (lf 3342687)) (node (lf 56628540203047) (lf 972891882211819656) (lf 132507057823917) (lf 1867876))) (node (node (lf 11074183301) (lf 11879686289) (lf 5704933395) (lf 69827243663455)) (node (lf 86321931657363) (lf 103915996946589) (lf 53332555817045) (lf 3211559)) (node (lf 119859250946194) (lf 125907571875973) (lf 57731139264549) (lf 3187075)) (node (lf 96768164659336) (lf 14027432133) (lf 13503584176538181550126) (lf 116560447045686))) (node (node (lf 13355835527) (lf 32988906012708) (lf 47834326425623) (lf 141304358969585)) (node (lf 7822230220957885309060) (lf 140200686117047) (lf 123709890928845) (lf 3178813)) (node (lf 53328528744465) (lf 12027736546106405347334) (lf 56631493189671) (lf 98966247473176)) (node (lf 4094009381) (lf 7449731143) (lf 62129856946225) (lf 139650862661696))) (node (node (lf 13490004103) (lf 12752183446) (lf 119311441764553) (lf 3227907)) (node (lf 118209782145171) (lf 35738154827808) (lf 12913288357932669026382) (lf 3162443)) (node (lf 1008894837687255184) (lf 1646665) (lf 66528037642343) (lf 109961632350236)) (node (lf 4228243495) (lf 62127843434569) (lf 1085498367919390896) (lf 123159664394326)))) (node (node (node (lf 1089541) (lf 62126769446957) (lf 132506252353741) (lf 1007707)) (node (lf 6493974569610265067656) (lf 4362575917) (lf 9150593986187708924056) (lf 3326235)) (node (lf 972865490711134356) (lf 46734143692805) (lf 53332488618016) (lf 3309923)) (node (lf 12282355879) (lf 181425459019852) (lf 1957999) (lf 2080894))) (node (node (lf 1105927) (lf 12953460881) (lf 12470404365078758055954) (lf 69827176546398)) (node (lf 117108525670547) (lf 69823350956091) (lf 53332555767885) (lf 3162411)) (node (lf 8117288054694580748428) (lf 1026932878649892996) (lf 57731139018789) (lf 1179664)) (node (lf 11812520072) (lf 14832738501) (lf 140203907735759) (lf 126456051843126))) (node (node (lf 1122313) (lf 103915996881045) (lf 47834259308566) (lf 141304358904001)) (node (lf 30238247673863) (lf 864796144299327662) (lf 1008927827197329612) (lf 3309887)) (node (lf 10625756967207516209168) (lf 113812943986823) (lf 468430992672604198) (lf 116558433779736)) (node (lf 12685025453) (lf 7449731087) (lf 508967238281003088) (lf 125357748158536))) (node (node (lf 110511187370117) (lf 4094124083) (lf 136904298930391) (lf 3318163)) (node (lf 963870386017198226) (lf 141300197744801) (lf 123710025162959) (lf 3342667)) (node (lf 1315079681447600132) (lf 44535120453641) (lf 62129454227529) (lf 125354795368476)) (node (lf 7449600047) (lf 62127843418185) (lf 1007715) (lf 139652339056726)))) (node (node (node (lf 4630814725) (lf 11216124826914795126800) (lf 123709085524113) (lf 8255283293)) (node (lf 1204243) (lf 4094009373) (lf 8255152219) (lf 3293473)) (node (lf 1270046982634954770) (lf 55531042021381) (lf 8302034753247350751392) (lf 3178861)) (node (lf 15503646887) (lf 14631420108) (lf 69826572574799) (lf 116560312827956))) (node (node (lf 2617434119) (lf 3691421747) (lf 6174711890) (lf 141304358887647)) (node (lf 99516071190661) (lf 69823216705591) (lf 6510321693) (lf 3309867)) (node (lf 1318945) (lf 56630151028807) (lf 468429893160960036) (lf 123154966773776)) (node (lf 1433773) (lf 14832738445) (lf 140203773255855) (lf 109964048269376))) (node (node (lf 40133315338245) (lf 34638307581975) (lf 119311441649815) (lf 141303956119745)) (node (lf 47832446984199) (lf 35738356260913) (lf 53332690034775) (lf 3195205)) (node (lf 106113677893777) (lf 127008023109831) (lf 15973802150) (lf 126454038577176)) (node (lf 12684992653) (lf 14027448463) (lf 508966138500743216) (lf 139651399532616))) (node (node (lf 13490069641) (lf 12819341499) (lf 136903762043033) (lf 3211529)) (node (lf 18143619768329) (lf 141300197630113) (lf 140202699579599) (lf 3227987)) (node (lf 15369347237) (lf 468418346611163144) (lf 1941613) (lf 139648446742556)) (node (lf 16040468655) (lf 62128917192777) (lf 811059) (lf 136354475212896))))) (node (node (node (node (node (lf 155653) (lf 139653278580836) (lf 155653) (lf 155653)) (lf 16040583343) (lf 123709085573321) (lf 2039989)) (node (lf 95118293082253) (lf 35738222026805) (lf 119311307448473) (lf 3211543)) (node (lf 2147688456) (lf 1153027620231053472) (lf 53332690051105) (lf 3211615)) (node (lf 1026919682631049348) (lf 7969930299079227113608) (lf 7315693613) (lf 1736788))) (node (node (lf 10000375941) (lf 132504104607919) (lf 8855446076609906966672) (lf 8188035132)) (node (lf 10134659219) (lf 106115557138605) (lf 14967070875) (lf 3309861)) (node (lf 102265051635858) (lf 112713432342661) (lf 6913040483) (lf 3285391)) (node (lf 11879637157) (lf 6241755205) (lf 61029808201775) (lf 139650057355316))) (node (node (lf 11208302727) (lf 11289668611578937106450) (lf 1761367) (lf 140754602934462)) (node (lf 7822122132367603810436) (lf 106115691405495) (lf 123709890978005) (lf 3326257)) (node (lf 53328528777233) (lf 56630151012359) (lf 57731273252903) (lf 139647641436176)) (node (lf 3288703013) (lf 6376005711) (lf 1974385) (lf 126456722931776))) (node (node (lf 9731907719) (lf 105015642742935) (lf 118761685827734) (lf 3162371)) (node (lf 100615582834823) (lf 35738289143840) (lf 69825364451415) (lf 3227975)) (node (lf 123708011454617) (lf 1035941177416278150) (lf 62129454243941) (lf 98966515908636)) (node (lf 3288719399) (lf 16040714383) (lf 141303419117745) (lf 131955623329876)))) (node (node (node (node (lf 1204357) (lf 139654083887216) (lf 1204357) (lf 1204357)) (lf 62126769446959) (lf 123709085556937) (lf 2039929)) (node (lf 113261375774854) (lf 35738221977645) (lf 136903761928345) (lf 3326231)) (node (lf 119307817394313) (lf 55530505183301) (lf 53332622934048) (lf 3162467)) (node (lf 56628540137479) (lf 972891882211803272) (lf 132507057627309) (lf 1884262))) (node (node (lf 13221666949) (lf 16174686381) (lf 6107619411) (lf 69827243663423)) (node (lf 99516071190675) (lf 851282596235411612) (lf 6510321755) (lf 3227943)) (node (lf 1286173) (lf 117111747289221) (lf 59930162520133) (lf 3219847)) (node (lf 11812520100) (lf 14832771277) (lf 140203907735783) (lf 117659958689846))) (node (node (lf 11208417415) (lf 4026966066) (lf 52232641372183) (lf 141304358969569)) (node (lf 1237015) (lf 140200686117039) (lf 123709890928797) (lf 3309885)) (node (lf 53330676293657) (lf 12027736550504854511622) (lf 61029808136231) (lf 100065759117336)) (node (lf 7315234853) (lf 5302181903) (lf 62129722695761) (lf 116561655005256))) (node (node (lf 84122371432581) (lf 12282282134) (lf 136903762043093) (lf 3252619)) (node (lf 118209782145159) (lf 106115691421857) (lf 12913288357382577635406) (lf 3195211)) (node (lf 1351717) (lf 44535120453701) (lf 62129454243913) (lf 116558702215196)) (node (lf 3154436111) (lf 62128917192783) (lf 9445818464107209818288) (lf 125358687682646)))) (node (node (node (lf 2483101701) (lf 62126769446929) (lf 123709085556881) (lf 1007675)) (node (lf 7674638256168252850316) (lf 4362575901) (lf 1794139) (lf 3178785)) (node (lf 972861642219094152) (lf 55530236715013) (lf 123710025179297) (lf 3342691)) (node (lf 11745419399) (lf 1695949) (lf 69826572574823) (lf 100067638165556))) (node (node (lf 1543577607) (lf 16174817457) (lf 1744981) (lf 69827176546366)) (node (lf 86321931657349) (lf 35738356211759) (lf 6510321749) (lf 3195179)) (node (lf 8117414157133615939732) (lf 1026937276964839556) (lf 59930162274341) (lf 100065222246416)) (node (lf 11812503688) (lf 15906480325) (lf 140203907735727) (lf 131953610063926))) (node (node (lf 40133315338247) (lf 103366241058964) (lf 51682885550102) (lf 141304358772929)) (node (lf 47830433718279) (lf 1144019871287689390) (lf 1008927827197264028) (lf 3326271)) (node (lf 88521223381137) (lf 127008023060679) (lf 495453140528185382) (lf 117657945423896)) (node (lf 15906250925) (lf 4058707078566841466894) (lf 508967238281003056) (lf 126457259802696))) (node (node (lf 13490004101) (lf 4228341811) (lf 123709622509721) (lf 3326211)) (node (lf 963870386017198214) (lf 106115557105825) (lf 140202833862871) (lf 3178833)) (node (lf 1315106069726666756) (lf 468418346611163204) (lf 66527500738633) (lf 126454307012636)) (node (lf 4058562945784431820814) (lf 44535388905489) (lf 1007699) (lf 125359358771296)))) (node (node (node (lf 9463472261) (lf 12953460911) (lf 132505178546321) (lf 8255152189)) (node (lf 1812127763) (lf 95507501207548606221221916) (lf 6376087635) (lf 3326241)) (node (lf 1270064576834273307) (lf 11953940561512800755716) (lf 9445746397716005191840) (lf 3244397)) (node (lf 15503515783) (lf 1679437) (lf 69826572574767) (lf 117659824472116))) (node (node (lf 4764917767) (lf 3959857203) (lf 5704925252) (lf 141304358887615)) (node (lf 117108257235077) (lf 69823216672815) (lf 6241820749) (lf 3326251)) (node (lf 18143888220177) (lf 56630687899719) (lf 486445941139210276) (lf 125353990062096)) (node (lf 1532077) (lf 15906480269) (lf 1144046262788341966) (lf 116561118134336))) (node (node (lf 40133852209157) (lf 34088551858214) (lf 122609976533143) (lf 141303419248833)) (node (lf 10256632912558071889926) (lf 35738356260897) (lf 69825498701915) (lf 3227973)) (node (lf 123705863938193) (lf 118211393151111) (lf 130857387475110) (lf 131951596797976)) (node (lf 15906349229) (lf 14966972615) (lf 132507192107217) (lf 117661971955796))) (node (node (lf 13490135177) (lf 12685107355) (lf 123709622493385) (lf 3227913)) (node (lf 17593863946248) (lf 869299194305052832) (lf 1144037465621479630) (lf 3277139)) (node (lf 12148056197) (lf 468418346611146760) (lf 7584194661) (lf 1474612)) (node (lf 12819226791) (lf 53331750363153) (lf 679987) (lf 139653010145376))))) (node (node (node (node (node (lf 155655) (lf 131956831289446) (lf 155655) (lf 155655)) (lf 16040452239) (lf 132505178595529) (lf 1876181)) (node (lf 112710479126669) (lf 4362575931) (lf 136904298930377) (lf 3227927)) (node (lf 88520954929301) (lf 1153027620096835744) (lf 53332689952801) (lf 3293535)) (node (lf 1368103) (lf 936859236700815496) (lf 13429734148748914294828) (lf 1753174))) (node (node (lf 11074117765) (lf 132503030849681) (lf 5839167571) (lf 7248511036)) (node (lf 10403111059) (lf 106115557138589) (lf 122060556427418) (lf 3326245)) (node (lf 119857237680274) (lf 125908377215173) (lf 194620404039779) (lf 3342703)) (node (lf 11879637129) (lf 7315497029) (lf 13503521126143398363182) (lf 105565330604086))) (node (node (lf 13355786375) (lf 1482805) (lf 52232641470535) (lf 1153061708313116862)) (node (lf 7822230220957885309074) (lf 140200686117051) (lf 123709890977949) (lf 3309875)) (node (lf 53330676293661) (lf 56630687883271) (lf 61029808365639) (lf 85772107743256)) (node (lf 4094042157) (lf 7449747535) (lf 62129856946281) (lf 131954281152576))) (node (node (lf 10268778631) (lf 104465886920854) (lf 122060220711062) (lf 3187075)) (node (lf 118207768879239) (lf 292768064666468384) (lf 69825364418639) (lf 3293511)) (node (lf 123708011454609) (lf 1035945575462789254) (lf 66527500755045) (lf 100066027552796)) (node (lf 4228259887) (lf 1712209) (lf 1153054011731837136) (lf 136353669906516)))) (node (node (node (node (lf 1204359) (lf 139654620758136) (lf 1204359) (lf 1204359)) (lf 62125695688721) (lf 132505178579145) (lf 17181909208)) (node (lf 26940249612297) (lf 35738221977629) (lf 9150593986187843240136) (lf 3195163)) (node (lf 720660063086346376) (lf 42336097181701) (lf 436900847076114464) (lf 3195235)) (node (lf 1324087980348203014) (lf 745549) (lf 131957301805228) (lf 1966192))) (node (node (lf 13221798021) (lf 106114751766673) (lf 5839151123) (lf 69827243532351)) (node (lf 117108257235091) (lf 1564735) (lf 6241869909) (lf 3309863)) (node (lf 51131384602653) (lf 125908377182341) (lf 59930162520101) (lf 83572547584016)) (node (lf 96768164659336) (lf 15906513101) (lf 132507192058063) (lf 123157516910646))) (node (node (lf 13355901063) (lf 3557179428) (lf 51682885648454) (lf 141304358969537)) (node (lf 30238247673875) (lf 140200551866551) (lf 123709890863261) (lf 3211583)) (node (lf 53330676293649) (lf 118211393167559) (lf 495453140528414790) (lf 105563317338136)) (node (lf 7315365933) (lf 7449862223) (lf 62129722695729) (lf 117661166649416))) (node (node (lf 9731907717) (lf 104465886920854) (lf 119311441764505) (lf 3260675)) (node (lf 819738705199775878) (lf 141300197744829) (lf 123710025195735) (lf 3244363)) (node (lf 55528894341157) (lf 57729259987013) (lf 66527500755017) (lf 117658213859356)) (node (lf 7449468967) (lf 53331750412305) (lf 1153054011731607728) (lf 126458199326806)))) (node (node (node (lf 4630585349) (lf 11215908654132681342992) (lf 132505178579089) (lf 8523833435)) (node (lf 7674638256168252850312) (lf 4094074925) (lf 6376104027) (lf 3211553)) (node (lf 972865490711134344) (lf 55531042086981) (lf 141302345441489) (lf 3211625)) (node (lf 15503581351) (lf 1794253) (lf 62129856897103) (lf 105565196386356))) (node (node (lf 2617319431) (lf 16174686353) (lf 51132995625029) (lf 69827176415294)) (node (lf 99516339658901) (lf 69823350956087) (lf 53332555767837) (lf 3244331)) (node (lf 8117414157133615939724) (lf 1630279) (lf 486445941139456068) (lf 109960827043856)) (node (lf 385069) (lf 13758931085) (lf 140203773452495) (lf 136351656640566))) (node (node (lf 40133852209159) (lf 1499191) (lf 122610110881991) (lf 141303956250849)) (node (lf 47832447000599) (lf 1144019321196298414) (lf 995415378645057692) (lf 3350935)) (node (lf 106113677893785) (lf 118210990497927) (lf 131407143297191) (lf 123155503644696)) (node (lf 12684992677) (lf 14027448519) (lf 508967238280806448) (lf 131954818023496))) (node (node (lf 10268844169) (lf 4228341787) (lf 136903762043081) (lf 3350935)) (node (lf 963870385950048390) (lf 141300197728433) (lf 140202833862863) (lf 3211601)) (node (lf 12148121765) (lf 360328107062231048) (lf 66528037642313) (lf 131951865233436)) (node (lf 11879702695) (lf 62128917192781) (lf 1007667) (lf 126458870415456)))) (node (node (node (lf 10000343173) (lf 11879702673) (lf 132506252353681) (lf 7315628093)) (node (lf 3422740499) (lf 106115557187765) (lf 4501428942933745877018) (lf 3178789)) (node (lf 102814874558611) (lf 11953940565911115702276) (lf 9445746397716005126304) (lf 3309933)) (node (lf 127005875364007) (lf 5436448837) (lf 62129856700463) (lf 125356405981236))) (node (node (lf 4765048839) (lf 3557187603) (lf 6174711876) (lf 140203773386943)) (node (lf 117110136316053) (lf 11732417495893935570990) (lf 6241820701) (lf 3178801)) (node (lf 35736342732825) (lf 47833655336967) (lf 129757741613220) (lf 126453501706256)) (node (lf 1532079) (lf 8707854109071898083468) (lf 1080995317645164718) (lf 117660629778496))) (node (node (lf 40133852274697) (lf 34088551858198) (lf 122060287959238) (lf 1157564758855909600)) (node (lf 10256777044238822162438) (lf 35738356162593) (lf 53332690001999) (lf 3293509)) (node (lf 123708011454621) (lf 127007486173319) (lf 15503769766) (lf 136349643374616)) (node (lf 15906218125) (lf 16040714439) (lf 141303419363537) (lf 123159530176596))) (node (node (lf 7379382255801213173892) (lf 12819325083) (lf 136904298930389) (lf 3326217)) (node (lf 2147688470) (lf 1153027620231151792) (lf 1144036915530088654) (lf 3178845)) (node (lf 15369412773) (lf 119310502125705) (lf 7584194637) (lf 1490998)) (node (lf 11745419407) (lf 62127843385361) (lf 67076786634802) (lf 126459138850916))))) (node (node (node (node (node (lf 141838207991812) (lf 136354877866086) (lf 141838207991812) (lf 141838207991812)) (lf 1450033) (lf 132506252353743) (lf 1876149)) (node (lf 918828891648401540) (lf 4094124085) (lf 123709622395033) (lf 3277079)) (node (lf 119307817394327) (lf 1613893) (lf 53332555735073) (lf 3318163)) (node (lf 30239724199943) (lf 972888033719779464) (lf 132507057823949) (lf 1835104))) (node (node (lf 13221601413) (lf 12953460909) (lf 6107603027) (lf 2089087)) (node (lf 84672462880915) (lf 106115557073053) (lf 1810525) (lf 3162407)) (node (lf 119859250954395) (lf 117111478853765) (lf 1876069) (lf 3252619)) (node (lf 11879620745) (lf 7315628109) (lf 13503584177088541343790) (lf 109963377180726))) (node (node (lf 11208351879) (lf 33538661834789) (lf 52232641470487) (lf 140203706269886)) (node (lf 7822230218758660702340) (lf 106115691372719) (lf 121510733455517) (lf 3326259)) (node (lf 35736342700049) (lf 12027664488512367419398) (lf 61029808365607) (lf 1245208)) (node (lf 7315267629) (lf 6375989319) (lf 62129856946257) (lf 136352327729216))) (node (node (lf 110511187370119) (lf 12752183462) (lf 123709622509781) (lf 3195139)) (node (lf 118209782161559) (lf 35738289045536) (lf 12913153249393756520526) (lf 3342663)) (node (lf 864779649611399312) (lf 1035945575865442438) (lf 57731273498697) (lf 105563585773596)) (node (lf 7449485359) (lf 53331750412361) (lf 1153054011731837104) (lf 139652204838996)))) (node (node (node (lf 9798992004) (lf 35737416605713) (lf 114912724066449) (lf 1040507)) (node (lf 2951695233922430500872) (lf 4362575925) (lf 9150562459341049888920) (lf 3293467)) (node (lf 7969714099905612644488) (lf 55531042054213) (lf 53332622835744) (lf 3228003)) (node (lf 1324114368627269638) (lf 745551) (lf 130307430383788) (lf 2031736))) (node (node (lf 7231862348606289805445) (lf 132504104607917) (lf 6107586579) (lf 69826438225983)) (node (lf 99516339626131) (lf 35738356244535) (lf 6241869853) (lf 3326247)) (node (lf 6936696433977169445004) (lf 954875284611965060) (lf 55531981545509) (lf 85771570872336)) (node (lf 11141415048) (lf 14027432077) (lf 132507192058031) (lf 125356540198966))) (node (node (lf 13356032135) (lf 4026966052) (lf 51682885648406) (lf 141304358904033)) (node (lf 47830433718291) (lf 140200551833775) (lf 121510330736797) (lf 3277119)) (node (lf 10625612834976674545680) (lf 127007486189767) (lf 495453140528414758) (lf 109961363914776)) (node (lf 11879686309) (lf 6375989263) (lf 62129722499121) (lf 123158724870216))) (node (node (lf 10268778629) (lf 4228358203) (lf 123709622509769) (lf 3293443)) (node (lf 963853893275631750) (lf 141300197744817) (lf 140202833862875) (lf 3293515)) (node (lf 55528894275589) (lf 40136939708425) (lf 66528037642341) (lf 123155772080156)) (node (lf 4228243471) (lf 53331750395977) (lf 1153054011597390000) (lf 131955757547606)))) (node (node (node (lf 2483134469) (lf 11216124835161333678124) (lf 132506252353737) (lf 8523833403)) (node (lf 7674638256168252833928) (lf 4094074909) (lf 6241869907) (lf 3244321)) (node (lf 972865490711117960) (lf 46734412128261) (lf 9445746397716005191888) (lf 3228009)) (node (lf 12282290311) (lf 1794255) (lf 62129856897071) (lf 109963242962996))) (node (node (lf 4764803079) (lf 132504104607889) (lf 50583239802948) (lf 69826371108926)) (node (lf 117108525703317) (lf 69823350956079) (lf 6510321741) (lf 3260715)) (node (lf 8117414157133615890572) (lf 47834058006599) (lf 486445941139456036) (lf 116557896908816)) (node (lf 163831125229612) (lf 15906611405) (lf 140203773452463) (lf 139650191573046))) (node (node (lf 13745036271621) (lf 34638307680279) (lf 122610110881943) (lf 141303956250817)) (node (lf 47832446984211) (lf 1581121) (lf 1826911) (lf 3178821)) (node (lf 123705863938201) (lf 127007083520135) (lf 15973802182) (lf 125354526933016)) (node (lf 15906218149) (lf 16040730831) (lf 508967238012370992) (lf 136352864600136))) (node (node (lf 110511187435657) (lf 4501284810151336230938) (lf 119311441666201) (lf 3178761)) (node (lf 1253401) (lf 141300197728417) (lf 140202699612375) (lf 3293521)) (node (lf 11611185285) (lf 468414498119122952) (lf 13282160193960349040712) (lf 136349911810076)) (node (lf 12819243183) (lf 53331750395921) (lf 811091) (lf 131956428636256)))) (node (node (node (lf 11074084997) (lf 16174686383) (lf 8855446076609906966728) (lf 8188166236)) (node (lf 5570224147) (lf 106115557187741) (lf 14967087323) (lf 3195173)) (node (lf 120407060603027) (lf 117111747322053) (lf 9445746397715736690848) (lf 3342701)) (node (lf 127005875298439) (lf 6241787981) (lf 69826438291535) (lf 126455917625396))) (node (node (lf 9597689991) (lf 3959873587) (lf 14832804037) (lf 140754603065566)) (node (lf 99516339626117) (lf 11732696719620923932718) (lf 6241755165) (lf 3211569)) (node (lf 53328528777241) (lf 56629748359175) (lf 1892455) (lf 131951059927056)) (node (lf 12483674284) (lf 1695823) (lf 1144046262788145326) (lf 123158187999296))) (node (node (lf 9740205138888510980100) (lf 30239925518358) (lf 999917878962077846) (lf 1157564758855909568)) (node (lf 100615582834835) (lf 35738221944865) (lf 69825498701911) (lf 3342661)) (node (lf 106113677861009) (lf 127008023044231) (lf 130857387475110) (lf 139648178307096)) (node (lf 8707709976289488437388) (lf 13893165199) (lf 141303419363505) (lf 125358553464916))) (node (node (lf 86321394720901) (lf 104466222637210) (lf 123709622493337) (lf 3293455)) (node (lf 1677901832) (lf 1153027620231151776) (lf 1843297) (lf 3293533)) (node (lf 15369281669) (lf 119311039013001) (lf 7584194605) (lf 1572928)) (node (lf 16040452263) (lf 62128917192721) (lf 2040037) (lf 131956697071716))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1132407c33b0899 0x94a408c34109ba 0x204e05f81810552 0x205605f817b04a5) (w 0x113a40bc60f0c69 0x17cc21b4819884a 0xb2c0df481b8c3e 0x17cc31a481d858a)) (q (w 0x208611c824a903f 0x5ca411c4f908b9 0x198c33288258d3a 0x35407e4827800e) (w 0x20ae2c986329053 0x4c409b827b0251 0x20b62fa825c84f7 0x3a417c5fb089d))) (q (q (w 0x8e412e48318162 0x20d621284389067 0x20de05580b9001d 0x20e6278834d08bd) (w 0x1f3a41dc5230a99 0x1f5a41ec48b0912 0x1f5e41e87f9090e 0x1d743a784850ea9)) (q (w 0x1cac375475d8fae 0x1fe60b187868faf 0x194c28d483d822a 0x21062b485d6907f) (w 0x1dfa41ec83d0f7d 0x20f608a883d02c6 0x1ed2421c5f70899 0x17dc29c48458c1a)))) (q (q (q (w 0x1ee424187ba908f 0x212e0cc855c9093 0x118a426c3530ab9 0x183c318484f86a6) (w 0x214e2f9863090a3 0x109421d4855889a 0x1e04243878690af 0x216e307863290b3)) (q (w 0x183c42ec2b50c69 0x21862b287f290bf 0x1d82346c72b0d19 0x21963bf886382aa) (w 0x2f43b54867822a 0x89c0df48698ec6 0x21b611c824c90d7 0x7ae0f781eb04b5))) (q (q (w 0xc12437c31f0881 0x121c3b748718466 0xab417348738ed2 0x19c6338868890eb) (w 0x1bba344c2330bcd 0x6dc1c886b90e0e 0x21e60cb826a90ef 0xf2e1e583d110a9)) (q (w 0x3a43dc23305f9 0x5d4129487d86aa 0x6dc33a86ba90ff 0x220616482688d77) (w 0x1e62342c7270d09 0x1e6643480b5016e 0xe62434c5930c6d 0xe22441c4c7099e))))) (q (q (q (q (w 0x1a2a442c3870752 0x73c0df468b8cea 0x133c0588440910f 0x15bc3ab4889863e) (w 0x6642af488b8eb6 0x22360c882648abf 0x6ca447c2cd037d 0x5543df48918466)) (q (w 0x55c3c3489382ae 0x225e30a8634912b 0x6da44cc5fb0875 0x7ec16a46b98d72) (w 0x66c0d8489b84f2 0x227e0cc826a913b 0xf6c24f83b10731 0x129224fc51f0a42))) (q (q (w 0x164431b411f823e 0x89c0ba81b29143 0x229611983029147 0x3a453c22b0bdd) (w 0x22ae07288a981c2 0x22b60d981d70bcd 0x22be07180df001d 0x6c2458c4df0a1d)) (q (w 0xa5c31148b38466 0x189245bc4b9116b 0x133c43748b98af6 0x1fbc32487f09177) (w 0x188c312860f0af6 0x14360a1850c917b 0x45245fc0510715 0x183c31148c180ee)))) (q (q (q (w 0x231615a825a9187 0x231e05980a9001d 0x92a464c0b3022d 0x1f5c39048cb8bf6) (w 0x233e2d288cd8722 0x137c46285f510b9 0x23463938668918b 0x16340e981d70365)) (q (w 0x1c46886ec91a7 0x8e412448d18722 0x235e39386ec91ab 0x113246cc5f10a6d) (w 0x1b40d948db89be 0x237e15a82e691bb 0x96a470c5f904b5 0x7f404548e38472))) (q (q (w 0x19ce33a867291cb 0x10dc33ac5f70a69 0x23a6057800e91cf 0x109422648eb817e) (w 0x23be307861e91db 0x10ea478c2b511c5 0x12d421c48f38bee 0x23de16182fe91eb)) (q (w 0x18fc22ac4550c19 0x23ee301877a91f3 0x23f63e0830f0f71 0x1eaa47fc2ad11c5) (w 0x10e42fd842504b6 0x61422a82ad0966 0x2406140830088ab 0x240e3d7857b0f65)))))) (q (q (q (q (q (w 0x11562aa84550c81 0x18fa482c3f90a21 0x179222ac55508aa 0x1152483c5ed03a6) (w 0x18043c144558332 0x1794483858e9213 0x115622a89089217 0x137c486c0d508a5)) (q (w 0x24462bf8620921f 0x2082489c30f086d 0x245e3e48915851e 0x12cc48cc28f0c45) (w 0x1ad40db491b8c1e 0x1c334866b0d6b 0x1ee434487d4923b 0xc3c2bd878506a6))) (q (q (w 0x109421e85790aaa 0x1a48fc4b30872 0x1e22334c66b0cd2 0x12cc30f891b123e) (w 0x1a24405466b8c1e 0x10e2344c5790af6 0x12cc48fc61f0be6 0x1a2640186891243)) (q (w 0x248e0a483ff0a21 0x23ec33585550d11 0x19ac3db89170bfe 0x19ae0cc88fb0bfe) (w 0x1a2612685fb0871 0x115622a866b1211 0x179c2f683ad0b1d 0x1f442bd87d48cd7)))) (q (q (q (w 0x1e5c187879c922f 0x249e35d8724924b 0x1e9a494c0cb01f9 0x187a495c7af061e) (w 0x180c492492d874a 0xd4c30789190bfe 0x17ec21b49258966 0x6643c982b504b6)) (q (w 0x12cc48c8925030a 0x6fa492c6030c1e 0xab4319492f832a 0x24ce2bd861e9263) (w 0x24d630787d10faa 0x10f449a830f0f11 0x10f249ac4b30cae 0x12cc49a88fd91fa))) (q (q (w 0x249422a83530bfe 0x24d62fa824a924b 0x10f248cc919051e 0x24e64018937861e) (w 0xfe41b9493b8fb2 0x24ec32688fc927b 0x12cc1a98919124a 0x248247ec5ff08aa)) (q (w 0x17c429a493f8af6 0x250e32b877e9283 0x6fa376c6ed0721 0xc3c1b94945853a) (w 0x6fa4a3c57107f2 0x188a4a4c2a90542 0x52c482494b8be6 0x19243ca87a1129b))))) (q (q (q (q (w 0x180c3cb87a30c9a 0x115425988fd124a 0xb423cac3530e8e 0x12d448248fd8376) (w 0xfe41ff8734924b 0x253e2fa86348e6b 0x198e3328663000d 0xbea332c0d508a1)) (q (w 0x12d428549518502 0x255609f850a92a7 0x23b24abc2c90c81 0x32c229495989be) (w 0x2576307893292b7 0x193432b87f10fde 0x1e6c3f589190f7a 0x257e2ff86030966))) (q (q (w 0x257c4b0c4b31069 0x258e212866492bf 0x142a22ac95f08a9 0x1e5422a495f89ae) (w 0x22f42ff87ea88ab 0x169415889268f2b 0x22f6318863503e2 0x1e0a4b2c23904bd)) (q (w 0x17ec12f445588aa 0x20c049496788a2 0x25ae2fa862292d3 0xa5c125496d8496) (w 0x11024b8c23912df 0x137c285432d865a 0x1156300845492e7 0xb4a492c1451249)))) (q (q (q (w 0x23143be4975823a 0x1832462c785030a 0x236c3c849778916 0x24243c28425066a) (w 0x195c4a3878c92f3 0x17fc3c487810efe 0x230c3c84947866a 0x251c4bec28f12f7)) (q (w 0x25e41a989090966 0x25e649385a4928f 0x25fe2bf82950c41 0x1f5e1c887d70e05) (w 0x7f404844eb89d6 0x1ef414787949303 0x1bc00747958966 0x261603d81169307))) (q (q (w 0x1e524c3c4b30871 0x1e564a3864d12c2 0x24224c4c2970ecd 0x39c3be47958f2a) (w 0x9824c5c47908c2 0x191c23082ad0196 0x262e23c81851316 0x1e324c6c57b0f11)) (q (w 0x135c284878107f2 0x262e32484b31316 0x1e0a4c7c3f90a11 0x1e541a986011316) (w 0x23ec22a8555128e 0x251e26f87908f2b 0x1e424a2c2a31289 0x25643de498b918a))))))) (q (q (q (q (q (q (w 0x262e19a898b0f92 0x262c3dd88c50fcd 0x262e25988c2918b 0x1e0c49dc4b31276) (w 0x50c28549918502 0x9f416a49938972 0x231c0aa813305fe 0xfe425c8508932b)) (q (w 0x1f9c3f1876b09be 0x1e8a4cbc7db0f96 0x1e6e14b879b12b2 0x1e6c3bc89590ed9) (w 0x26444ca89971276 0x134431f890b118a 0xe4c1cb83db07aa 0x17fc23c848b06c2))) (q (q (w 0xcd430186010c1a 0x115427f8555009e 0x11560cc81950f2a 0x1fec268c4890c19) (w 0x18fc1ed83608f2b 0x1e5430688f90916 0x24343d64795809e 0x12143ae87e90332)) (q (w 0x135c1ed836106d2 0x182c30688f90c7e 0x11542aa804f066a 0x1fc44b187e68ebb) (w 0xcd4306847108fa 0x1d743af87fb0f6e 0x6642aa84550f2a 0x1d7614782e888fb)))) (q (q (q (w 0x11f43c8864b0f0d 0x17e429b447d88aa 0x1e6e25e88348f2b 0x23162f683ad0bcd) (w 0x114447cc5f70a99 0xbfc1108944921b 0x8b440e493b8606 0xa944acc2ff060a)) (q (w 0x26561fe83789323 0x10e24cbc5930c61 0x240774999897a 0x13c422e499b8016) (w 0x267e276845c933b 0x3a4d0c0e908c5 0x73c12949a381d2 0x13cc32149a5860a))) (q (q (w 0xa9c0df49a78592 0x148c2a749a9853e 0x1b6639586d89357 0x26b630784bd0c45) (w 0x9aa4d7c15d0609 0x94a4d8c04d009e 0x135428b49b382d6 0x26de1ee85be936b)) (q (w 0x26e62cf85a110ed 0x4524ddc5f70aa1 0x164c4d549bd8086 0x27061118302937f) (w 0xc0c18282c71351 0x6fc4d488f69387 0x23de4e1822f0446 0x14824e2c5f10a99))))) (q (q (q (q (w 0x13c428f49c78816 0x131428d49c9880e 0x1c446449cb89da 0x273e2bd8620939b) (w 0x44229dc57b0a75 0x18324e8c115003a 0x7d418149d38caa 0xb1c11781be93ab)) (q (w 0x275e17f83050586 0x11420cec19d04cd 0xcec22949d99376 0x277616181be93b7) (w 0x11824efc2c904cd 0x7c12949e188ce 0x194c4d349e3803a 0x1f8c2c987e093cb))) (q (q (w 0x27a619d845093cf 0x1572443c1f7110d 0xff41bd49eb808a 0xc0c0fc864093db) (w 0x105c2f649ef903a 0x19ce339800693e3 0xbfa4f9c4ed08bd 0x25124fac281055a)) (q (w 0x67c13549f78446 0xc0c163894493f3 0xb3c44749fb860a 0x27f625e8624911f) (w 0x9aa4ffc1ff04cd 0x1182500c26903f6 0xab41324a0389e6 0xa044d94a05830a)))) (q (q (q (w 0x281e2c886469367 0x1542504c88f04d1 0x283619d8a0b8a46 0x3c2507c4170711) (w 0x30a078c0f3001a 0xaaa079c00d0012 0x1832155c1b9037a 0xd5c5074a11890a)) (q (w 0x285614987649427 0x1b6a50bc2930ed1 0xc6c46bc39111ae 0x286e2bd857d1433) (w 0x275e4fd89f713ad 0x27de151822f0609 0x20e2023c04711c9 0x1954508483988de))) (q (q (w 0x2276034889c91cb 0x22b24fdc5671419 0x158c4df48ad8456 0xf2e27283ca937f) (w 0x1a337c66f000d 0x19b400346678cce 0x19b635881b6800f 0x6da358c6b3036d)) (q (w 0x1b1412141b78d6e 0x90e36382428d67 0xe4235bc6e90721 0x1bbc1c846c58dd6) (w 0xe4637883908d8f 0x10c2374c6f90861 0x1c3c29244318df6 0x1bbe38985248dd7)))))) (q (q (q (q (q (w 0x1492378c70d0a49 0x1c2c29246f98e22 0x1a0639486808a4b 0x19b2353c7290d4d) (w 0x1ca435b466d8e52 0x149639485248d6f 0x199a34fc72b0d3d 0x1cac35846678e56)) (q (w 0x1b1639586c48d63 0x19ea378c72b0de1 0x1c9c350467b8e4e 0x1aae39386aa8d43) (w 0x1b8a36dc7270db5 0x1c9c38b46e38e4e 0x1ba639386e88df7 0x1a375c7270dd5))) (q (q (w 0x1c8c0db40078e46 0x19fe383867e836f 0x1a62347c7070d1d 0x1c1c36e46998e0e) (w 0x1b9638386e48dbb 0x1bfa37bc7070ded 0x1c1c38246ff8e0e 0x19be383866e8e0b)) (q (w 0x1b4a363c7070d8d 0x1b5435246d38daa 0x1a4636a86908d4b 0x19f2357c6d50d5d) (w 0x1b5434d467d8daa 0x1b0e36a86c28d37 0xe62121c6d50485 0x19c50946d589ea)))) (q (q (q (w 0x1c2e193800e8e0f 0x1c3611e823b1239 0x1c3e20b83290715 0x60a388c4ef0da9) (w 0x2274389c1af039e 0x16ac2f347178336 0x10b419e86688e47 0x3a393c44f08a6)) (q (w 0x15bc3ce472981c6 0x15bc3d9472b8f42 0x15cc3c0479d8f5e 0x15d43e847a18f12) (w 0x15cc3d3489d8ade 0x15bc4024a0d8f5e 0x65c0074a1d8aca 0x13d42038516943f))) (q (q (w 0x99c16688869443 0xb360cc81b1035e 0x16ac511c1990ab1 0x289e1658302944b) (w 0xbfc110822d13b9 0x164431949dd860a 0x14dc2f8861e9453 0x10a421388d09457)) (q (w 0x28be1fc837a945b 0x92a518c4b50879 0x8840df4a339132 0x3343344221845a) (w 0x28de15682fa946b 0xe4244bc4db112d 0x1a1a51cc3eb07ea 0x10f251dc0dd000e))))) (q (q (q (q (w 0x90412e4a3d874a 0x24a2520c0cd147f 0x12a421b4a438272 0x12a426d850a948b) (w 0x292629785fc948f 0x292e3be82c90f21 0x17f2526c5fb04b9 0xd34411452b8a56)) (q (w 0x148c2c9854c949f 0x294e2fa825a94a3 0x17f21fac3f50a21 0x34451a4435886a) (w 0x29562c985d0946b 0x144252bc1590e61 0x183c4e74a598966 0x19b4364829a94b7))) (q (q (w 0xbec164865c8d93 0x12cc5154a5d860a 0x6dc3674a5f8af6 0x298e1378a61857e) (w 0xcc61da80270661 0xa24532c6130c45 0x268e07589a294cf 0x29a60f281e70c65)) (q (w 0x294e0f281e314a6 0x29ae20086b70de5 0x1182536c35308b9 0x16ac31f4a6f88d2) (w 0x29ce164864294e3 0x1b0c1c84a758ca2 0x7940f182608d87 0x29e629185fc94ef)))) (q (q (q (w 0x239a53dc1c50c49 0x299253ec581062a 0x250430f4a7f850a 0x1542540c581073a) (w 0x78c4d54a838076 0x148c29b4a8583ce 0x10f418a8a2c950f 0xe45414a898872)) (q (w 0x1b0633486c09507 0x14d2545c5ab0bd9 0xb2417e4a8d8a46 0x2a4635d871e951f) (w 0x2a4e15886170c69 0x16ac54ac3530aad 0x2a662918a82952f 0x138428783c50c61))) (q (q (w 0x160c0e286209537 0x2a7e15882e2953b 0x14b630c852d0bf9 0x3a550c9410c41) (w 0x236454e4aa3805a 0x71c53d4a9d8b06 0x191c2d5866094f7 0x11a44274aa58c86)) (q (w 0x2aa62708634954f 0x18fa555c6170c65 0xe8440d4aad8b62 0x1c742c24aaf873a) (w 0x15e42f74ab18d8e 0x2ad62d585589567 0xb9a54fc285153d 0x1b3c1604ab7856e)))))))) (q (q (q (q (q (q (q (w 0x1b3e14088c28583 0x2ae61aa80eb08c5 0x190a55dc31f0705 0x109c21b4abd911e) (w 0x2b0640e8642957f 0x20743204ac38ca2 0xdda562c651045e 0x160430f4ac78626)) (q (w 0x2b2e2348a6c9593 0xe22566c33508bd 0x10341cc4acf86a6 0xf0c2854ad1880a) (w 0x138426d86c695a7 0x138426d86ec95ab 0x29162138a4495af 0x142a56cc57b0bb1))) (q (q (w 0xfdc2884adb8966 0x2b7625c850a87ef 0x2b7e1178223037d 0x1192570c1590609) (w 0x239a571c0cb066a 0x2b9625988e78af6 0x1e443b089910e61 0x2b9e1a683989323)) (q (w 0xe2a112c2250125 0x184430f4ae98646 0x2bb614882e895d7 0x2bbe4428333070d) (w 0x2bc61c480210701 0x16f2579c3330701 0x2bd6321863f0406 0x1e2a57bc0410705)))) (q (q (q (w 0x3ac22f4af98b26 0x16c44854afb86aa 0x2bf61eb85be9217 0x143a361c6c30431) (w 0x2bfe1f38373078e 0x14d2580ca8505cd 0xd1a581c30b0b02 0x1b7438e4b05807a)) (q (w 0x206a583c5850636 0x1442584c581062a 0x62412d4ad395a6 0x62c12f4b0b8566) (w 0x1ad43378a35161b 0xf042a64b0f8d72 0x1b40074b11878a 0x1c842d3406380c6))) (q (q (w 0x25400d809280db 0x2c4e0c882668037 0x5c258ac4f708b9 0xc6421e4b178396) (w 0x155c23e85589633 0xa3c3104b1b8c4e 0x2c7e1ee8362963b 0x1324590c4c30731)) (q (w 0xf6c22d83609647 0x4fc56e4b25809a 0x1c34380da964f 0x1a1e32b860c800f) (w 0x143a594c4810c19 0x992595c14907f6 0x100c28f4b2d8196 0x2cc62c98850965f))))) (q (q (q (q (w 0x174a599c3db06cd 0x2e408b4b358af6 0xa8c4d24b3780e2 0x18ca4d2c653103a) (w 0x183c2c98553140a 0x2b162d58ac49673 0xd8a59dc30f06ed 0x118423184f1008a)) (q (w 0x10e02189ea967b 0x22e24f5c5870bdd 0x39c23048b9851e 0x2d061fc850e967f) (w 0x2cc5a1c06b022d 0x2d1e0738462968b 0x27be15389ef1351 0x11845a4c3db06c5))) (q (q (w 0xce42a64b4b88c6 0x207417f4b4d8b2a 0x45a5a8c9f7169f 0xc6a5a9c1110082) (w 0x203a5aac6630dae 0x32c13281851376 0x15b440b89db055a 0x11542ac49bb8676)) (q (w 0x80c4ff44558aae 0x2d5e1f085bc93ff 0x19ca5acc5990c61 0xf4a5adc0cf01a6) (w 0x166419b83cb8796 0x2d7635086ec87a7 0x27b25afc30f0a71 0x105c2f74b6180ba)))) (q (q (q (w 0x265602e899496c7 0x2d9629185630a6d 0x2d9e25584d90a15 0x29ee1488a7b05d1) (w 0x2da623784170a3d 0x2dae24a849b0871 0xc1417f827d110d 0x2dbe076846096db)) (q (w 0x3f25b8c06f1191 0x52c07e4b73827e 0x105c237851696eb 0x304193844096ef) (w 0x2dee20e851c96f3 0x2df62da834f0aad 0x19125bfc17d04a5 0x44a5c0c5b109ea))) (q (q (w 0x16d42b04b8380f6 0x2db65b682528ac3 0x5ca579caf115e5 0x102428f4b858d42) (w 0x11841ed84628813 0x2e1e03a810c87b7 0xb8a5c4c3591045 0x9f43214b8b851e)) (q (w 0x122432c860c971b 0x2e460ae851c971f 0x2e4e22e804d08c1 0x118a251c4a30251) (w 0x1740804b958096 0x2e6626f885e972f 0x216a5cdc2390bf9 0x2ac0534b9d8b26)))))) (q (q (q (q (q (w 0x5041744b9f81c2 0x1c3e038870e9743 0xb822c6c1dd0b19 0x13bc2524ba3856a) (w 0x2e9e03d8388974b 0x972488c2911221 0x2eae11c8ba9856a 0x17b25d6c60f0bf9)) (q (w 0x1fc0974baf880a 0x2ece0c281aa9763 0x17b25dac16b0a79 0xd8c22e4bb78b62) (w 0x55405a81329773 0x2ef60cd81ae9777 0xe2a5dfc4d708c1 0x6640d74bc1882e))) (q (q (w 0x38c03381149787 0x2f160f685a680cf 0x2d1a5e3c2c904c9 0x1ec08a4bc9808a) (w 0x9fa5e6c4871797 0xecc1994bcf823a 0x242a5e8c38115e2 0x242e3278393080e)) (q (w 0x16fa5e9c82f04bd 0x86c4354bd583f2 0x2f5e212845090d7 0xe2c1ee804506cd) (w 0xaec43b4bd98702 0x7b40c64bdb8572 0x14d25eec54d0aa2 0xe8c1b94bdf8af6)))) (q (q (q (w 0x2f862be83f10c3e 0x2f8e1bc80f90a1d 0x1cc25a6c56b1699 0x52c3a34be5829a) (w 0x100c205839897cf 0x15b42ba880497d3 0x354417825c97d7 0x1c36386824a905f)) (q (w 0x1a5f6c60f116d 0x93c11c823d0032 0x2e1435a40078496 0x2fbe0e58624970b) (w 0x2fc610283e30b79 0x2fbe14a8bef0491 0x36412f803d08a1 0x2fd621289e897e7))) (q (q (w 0x230a5fbc2c71625 0x3ac43c4bf9894e 0x2236163888c97f7 0x452429c853089d) (w 0x16ac3204bc99792 0x2ffe1d2837297fb 0x1912600c1750355 0xc0a601c59109ae)) (q (w 0x137c3184c0582c6 0x16143104c078c1e 0x302e09d81029813 0x27dc4a2881d1381) (w 0xb2445249c196a2 0x15641ee836093ef 0x38c032810c96a3 0x2ebe2d88bae981b))))) (q (q (q (q (w 0x303e0cd83570ab9 0x2c6a608c1770365 0x121c4c24c138b56 0x43403d848c930b) (w 0x12c41fa4c158222 0x305e0af830287eb 0x17f260cc07b021d 0x11c43064c1b8c2a)) (q (w 0x307e259896c983b 0x213a610c06f022d 0x11dc4274c2381c2 0x11043028330984b) (w 0xeec2c64c27826e 0x308e23b8c228b1b 0x2882383c4870e0d 0x15945054a218c9e))) (q (q (w 0x30a62b289aa9417 0x1c3a615c5651531 0xa945dd470f890e 0x29462b18a509777) (w 0x2c22543c565150d 0x345a54b098976 0x1c5e0048716985b 0x2702564c39f1591)) (q (w 0x15bc5ef49c18ca2 0x2a760e18a9c97bf 0xf4a576c21115d9 0x2c06443d389ca) (w 0x1a438b40c5818a 0x1c5e25d8a7c8193 0x2aba53ec39f1501 0xfa41e94a818976)))) (q (q (q (w 0xe1c0158aee87a7 0x2abe05184628057 0x30be25484b10721 0x95c33986ef0bf9) (w 0x205c19e833b01ae 0xc3c188844d089e 0x30c62128437084a 0x244a619c16f0499)) (q (w 0x193c5bd4c35884a 0x30de37b871c96f7 0x30e621680cf08a1 0x23842a74c3b8676) (w 0x3a470c1e703ca 0xcec2a64c3d80ca 0x3fa620c523187f 0x11ec28b4c4381aa))) (q (q (w 0x17dc21c4c45882e 0x3126067844e988f 0x312e0328197035d 0x13a2626c34111a1) (w 0x97a274c6c50e06 0x10da381c0d70482 0xde2627c4bb125a 0x314619b88ed0786)) (q (w 0x4425a1c0b91685 0x45a629c0e10156 0xdca62ac47f02c6 0x50c2884c578676) (w 0x316e25c83fb18b3 0x1e1262ec1ff0351 0x12e43124947928e 0x1ffc2b987d498bf))))))) (q (q (q (q (q (q (w 0x23644e74c61913a 0x1cc40a1876091b3 0xffc1fd87d498c7 0x10f41888a2c98cb) (w 0x319e30e857d0872 0x1472634c4f308c9 0x1422635c411099a 0x175a636c4970936)) (q (w 0x2d62637c1e303da 0x13bc1cc4b598be6 0x31ce0cc89de98e3 0x117a218c49b0861) (w 0x267a24dc041008a 0x138c318499f86a6 0x20b43194c758c2a 0x138c2728876905b))) (q (q (w 0x31e62b9837298ef 0x142a63dc23b0495 0x21da63ec50f073e 0x1ab40c74c7f87ce) (w 0x18143f54c818cde 0x29ac10788769907 0x19da642c50f18fa 0x632643c05f0cc6)) (q (w 0x175a644c6b50d56 0x19408a4c8b87f2 0x22bc647c00f191b 0x324e0a28adc9923) (w 0x153a4d7c9a9135d 0xaec4714c958bf2 0x3a42304c978312 0x326e039800e9933)))) (q (q (q (w 0x7e0d8801f0355 0x32760b184730a41 0x43e072849b021d 0x126e35b86fd0981) (w 0x1ac11080810121 0xd8c2d584208443 0x74c1804c9f87aa 0x7b447141d383b6)) (q (w 0x12b45ed887710b6 0x328614a82870976 0x166431883c30ba1 0x3296187843a9947) (w 0x329e27283370899 0x32a60cd835f0ab9 0x32ae26e84d90dd9 0x25b2656c1e70b49))) (q (q (w 0x223c3234caf897a 0x32ce18488d09963 0xc9c05d84830881 0x8e406a825c996b) (w 0x32e64a38816996f 0xd2265dc04506c1 0x9aa65ec6ed0dc6 0x137c6184cbf81ce)) (q (w 0x28c08b4c318c1e 0x164c59a4cc1822a 0x33162bf88769987 0x45a62ac0bb18a9) (w 0xcd44ad4cc78176 0x17ec332495b84da 0x10b42fe4cc984be 0x333637585fc9997))))) (q (q (q (q (w 0x113a667c0b30219 0x12c4de4cd181ae 0x3840568112937b 0x3356073811499a7) (w 0x96a66bc3c311a1 0x73429b4cd9929e 0x158c6614cdb8392 0x337625989189987)) (q (w 0x2cb266fcb931771 0x3644ec4b2d855a 0x1a8435a49d9868a 0x12b430f4ce182e2) (w 0x13c5ca4ce38c22 0x33962cb8876972b 0x215a673c60f0c41 0x15ec5b24ce9861e))) (q (q (w 0x15ac5f1845299d7 0x2e725f1c3f90676 0x19bc3564ced856a 0x12ac4dc4cef97ba) (w 0x33ce26f850899e3 0x2dc0884cf587f2 0x33e61f885d899ef 0xd8a030c0610229)) (q (w 0x16c51a40498092 0x33f6259893699f7 0x17f24ddc4df1375 0x25441254cff813e) (w 0x14e458b853492a3 0x13842cf8630962f 0x340e1878a329a03 0x2afa682c4e311a1)))) (q (q (q (w 0x341e1878abf895a 0xcec21584e30899 0x342e11e8a3a9a13 0x86402d80550d81) (w 0x34361588aaa8d83 0x1462687c1ed0d75 0x106428c4d1188de 0x184424a861e9a27)) (q (w 0x143c2558a389a2b 0xa1c3104d178a16 0x71443b4d198c26 0x347602683609a37) (w 0x347e291830f17bd 0x1742690c21105c1 0x215a691c5d7038e 0x52c5c54d25860e))) (q (q (w 0xdc01a8cc89a4f 0x9d408d4d2981aa 0x34ae35886a884eb 0x15f430f839f0ba1) (w 0xf0c1e383729a5b 0x34ae695818e9a5f 0x34c615b82b10d71 0x313a4e2c9c51055)) (q (w 0x3041964c4f884a 0x34ce05a8c14865b 0x265c69ac5f10a9d 0x12dc1fb4d378b26) (w 0x34e60f885d687ef 0x276269dc0d90cd1 0x7c42a749d98316 0x2ec0894d3d83d2)))))) (q (q (q (q (q (w 0x350623b8b829a7f 0x17626a1c3e50705 0x11dc5e54d45839a 0x33de0aa8cf69a8f) (w 0x175a423c30f108d 0x11426a4c3cd0786 0xd142284d4b997a 0xb826a6cb5b0ce6)) (q (w 0x353e359827304e2 0x214224cc4990bf9 0x13942268d518792 0x35560a3805e9aa7) (w 0x12b46abc6110c45 0xf0425486ec9ab3 0x143c2268c7d0a16 0x160c3104d5b884a))) (q (q (w 0x357e13986b29abb 0x358626284cd0731 0x2826b1c2ad10b5 0x2904120813b04ea) (w 0x1a4433e867300be 0xc3c18c8d290722 0x20a46218b6b0746 0x19941e384390876)) (q (w 0x90606a8819084a 0x9d638c86131811 0x1e1a348c6130c41 0xad43194c0982ba) (w 0x541b78b549acb 0x541b78a189acf 0xdbe22880ff078e 0x10ec1d1881916d6)))) (q (q (q (w 0x93a6b4c4250872 0x7c415e4d6b8c3a 0x35be33786b29adb 0x13943078c4f0721) (w 0x52c2884d7189c6 0xa2c0b6824e9ae7 0x3f401b8d549aeb 0x19f45ad845101fe)) (q (w 0x8f42918bac8cfb 0x3fc01b86730692 0x1bb45ad86e308a2 0x10e41d184e50722) (w 0x10ec187831916d6 0xa446ae4bad884a 0x27453c83489aab 0xe4437686730dc6))) (q (q (w 0xec428860f0792 0x357635286ee94f3 0x1a42450c8a10ab5 0xcdc4684d77850a) (w 0xc06d4d798622 0xe8c6178a190d16 0x28144344c2f8952 0x67c2ae4d7b9a6e)) (q (w 0xb0c16381be9afb 0x1cc26c0c2691aff 0xf242e84d8382c2 0x18541c84d858782) (w 0x18dc31a83c91b0f 0x357c1e486c69b13 0x362e2fa894f0c62 0x363630b826f0c69))))) (q (q (q (q (w 0x1be26c7c5ab0aad 0xcdc19d8d918d8e 0x1b5c1a085249b27 0x17f46c9831b1432) (w 0x17f2292c3a30c36 0x12b43764d938df2 0xe8c5aa4d958976 0x2225aac4390876)) (q (w 0xe94312408983de 0x36662fa861e9b2f 0x366e184833d1af1 0x364a4bac975014d) (w 0x28fa314c6290b26 0x269417f4a3f81ae 0x8fc2fe49a582c6 0x58c3b746138c26))) (q (q (w 0x196c4eb4d9382aa 0x367606589e893af 0x18926cfc2b30d71 0xa6a4d9ca2b1366) (w 0x1864295429b99b6 0x18665ed84e88a57 0x28ae32986510fed 0x3686152815d10e1)) (q (w 0x26ca6d1c21b1351 0x8e45f949b38af6 0x3696151881c97e7 0x2d3a6d3c303060a) (w 0x369c10d8227128a 0x36a603d8bc09b4f 0x1d826d5c6070f11 0x6444a24c099812)))) (q (q (q (w 0xc14113881c9b5b 0x14c1bc4daf85fe 0x36c6106814e80a7 0x36ce0bc85890a79) (w 0x1ad26dac03306f1 0x6ca6d8c6971b62 0xb0c4354db782f2 0x36ee18282ff1b73)) (q (w 0x5ca6deca8317b9 0x181c3d74dbf8a66 0x370e2fa82489b83 0x3716299853d0f5d) (w 0x1ae26e3c549031d 0xe1a6e4c2830516 0x7a42a94dcb80f6 0x373e6e186229b9b))) (q (q (w 0x64400789491029 0x121c03d8a0e9ba3 0x37561e386649ba7 0x36a26ebc33d08a1) (w 0x148c29c4da9890e 0x375e06c8dd68a73 0x1cc26ecc8950ec1 0x99a6edc76102a6)) (q (w 0x258c3be4ddd911e 0x125427483c70e8e 0x174a6efc8350976 0x25846ef4de18c3a) (w 0x125425d84e89bbf 0x1e026f1c961106a 0x2614086805118a2 0x110c21980b5182a))))))))) (q (q (q (q (q (q (q (q (w 0x2f5c0658dd90c16 0x25846f18761078e 0x314641a84bd1bbe 0x1e2a6efc2350361) (w 0x9ac44f81850aa6 0xf1c1e68bd70196 0x20d425d849509d2 0x223c4a4887e9bc7)) (q (w 0x25846f142cf859e 0x37c6e8487f98a2 0x2d4167826904ce 0x303605a8157181a) (w 0x314603d84870225 0x36ba43fc87f0ef5 0x1e1a4f7c65313de 0x6fa6e8c8350966))) (q (q (w 0x35a210fc21f0456 0x9061208de381aa 0x1dfa6f2c15d0efd 0x37446f28de793de) (w 0x72c4124de98ec2 0x6431086630a66 0x28cc125824f0bea 0x1d1c412c0d3019e)) (q (w 0xf1c6f4828f17ae 0x13fc43f849509d2 0x37a641a84bb1ba2 0x37a26f5c15d13dd) (w 0x1e926f4c835097a 0x1d824f7c76513de 0x379e27f8dd91bce 0x37b60b181570ecd)))) (q (q (q (w 0x379e6e88de71bd1 0x5ac31085791b89 0x92c12783070bea 0x21fc14784250876) (w 0x15343c54dc59bce 0x32c12585f9113e 0x13a41e383cd08a2 0x374427f8495084a)) (q (w 0xa3c41a84bb1b8a 0x1e2a6e2cde710fe 0x12f46e24dd1913e 0x24546f34dc5906a) (w 0x17f243fc87f1b8a 0x12f443f4dc59b8e 0x2f7243fc791106a 0x22043bf4dc78a46))) (q (q (w 0x292c1344de78196 0x35440c4de98efe 0x18fa6f8c7471bdf 0x4e460a4df387ba) (w 0x37de43c800e9beb 0x1eb43d2815d13dd 0x23a416749ef8256 0x9ac0cb87611026)) (q (w 0x12f43be8a0904d2 0x21fc41a88190196 0x23a643f8df10ef6 0x10cc3b788951a65) (w 0x1dca44ac60b0886 0x303444f87690676 0x25242db8556981b 0x1d9419d8b7f0f62))))) (q (q (q (q (w 0x314460687a71256 0x37dc3b24c0d866a 0x303405a80ab0172 0x12f406584250876) (w 0x10ec6bc8780981b 0xec065842518a2 0x303406b84ad0976 0x34ce05a8760981b)) (q (w 0x21d2606c4bd181a 0x303444a4d79840e 0x2064212844d0196 0x22563bd8835097a) (w 0x30363c089130f11 0x21fc4b0889511d1 0x23a600c8b54912b 0x12b42fe852f0a49))) (q (q (w 0x10ec22680190c36 0x1496436824b0872 0x366c310853316a9 0x10ec2fa823d0032) (w 0x3564212824b049e 0x1d926fbc03b051e 0x186c52449ef93de 0x27bc0658de89493)) (q (w 0x21fc40c89611332 0x212c3c549ef884a 0x37de6fb844c9bd3 0x10944f782390a49) (w 0x1cba292c89510fe 0xe624f7c15702c2 0x37dc40c44138826 0x21fc21288950a4a)))) (q (q (q (w 0x82c17345258f22 0x7a40c7487f8566 0x37de3818a3f112b 0x99a6fcc31106ed) (w 0x2d6c6b84dfb8332 0x1e346758cbc9bfb 0x3c4eb830f0062 0x360405287870f12)) (q (w 0x4cc0b581750efa 0xa945bf8253102a 0x183c62784e509c6 0x9bc14d4dff8a4a) (w 0x1df214dc523173a 0x11440ba80cb1b02 0x1d841528dff04a6 0x109421d8439094e))) (q (q (w 0x352a6ffc79b1812 0x1e344e7829b1bfa 0x275c18783190062 0x181c3c38789001e) (w 0x109405780bf0efa 0x313c27286c70d96 0x149460484e30c1e 0x10ec3a38dff0ec2)) (q (w 0xa6e3cd8961084a 0x1dfc14d82410e8d 0x1b2e051800e8537 0x371214dc29b0ef5) (w 0x97412f862d0576 0x17f42a286f893af 0x363434882730a56 0x32f2139c60f0c62)))))) (q (q (q (q (q (w 0x14ae6cd85fd0a8a 0xf2436386d11ad9 0x1a46212844d0c62 0x1a4406b82570a55) (w 0xec1e486c704e6 0x12b421d844d0c62 0x205c41a88190976 0x95e29284250c1e)) (q (w 0x95a295c1851a6d 0x196c6d0429b8536 0x12f429d87610f1a 0x1e243c08c0d061e) (w 0x2dfc0b58787130a 0x14ee3fc842504a6 0xa0415289ad0ec1 0x34cc29284df0a76))) (q (q (w 0x1dec3bf829b0f36 0x14ee0cb88b28537 0x6a212bc29b04ad 0x19a0c9c19300ca) (w 0x1abc6b84067890e 0x152c0f6803d031e 0x1094228882d04c2 0x1a46188843a8537)) (q (w 0x10ea416c3111965 0x1aa43628667062e 0xf242a581ed031e 0x35c31b8cd90c2a) (w 0x113401d82b510ba 0xc5e2928819084a 0xdbc21283190cf9 0x313c2128d7109c6)))) (q (q (q (w 0x10ec12b85250c1e 0x181c3c48ca5084a 0x37021b7c4250e8e 0x10946fe843b0632) (w 0x199e1b7874b0a4a 0x1d5c3ac8c2b1b8d 0x37f418c8daa8cfb 0x10ec6b886af0cfa)) (q (w 0x181c2258525084a 0x199c1b780cb113e 0x149415a829a86df 0xa6c06a87468537) (w 0x18ca14dc36f04ae 0xc3c6d5436f8b36 0x19f64c287808ccf 0x1e6c6ec86670f0e))) (q (q (w 0x149426f84250876 0x1e6c3b049858536 0x1094333843a981b 0x261405a8c0c8ccf) (w 0x20b421d429b8536 0x31443f94985884a 0x2f2a606c6070fa2 0x21ce6ec876910e6)) (q (w 0x303418c84ad14f1 0xe8c212844d0196 0x321466d82e494f3 0x148c31b85a11372) (w 0x18ac0c689aa85cb 0x21a4172418d856e 0x27429185fd031a 0x12a41d180db185e))))) (q (q (q (q (w 0xf0434286ab197a 0x305409c850f1ab6 0xe8c53c84ff0952 0x110c21988350876) (w 0xec0658a930c16 0xa6c40c8425089a 0x199c07b852504ae 0x32c25e887281b7)) (q (w 0x2d441a89611032 0x36e14d866701b6 0x6363a5889f0eb1 0x2d6c6b786ef1835) (w 0x33c188830f1b36 0x2a4c19d818d10ae 0x1094226803b0196 0x149412b829b1032))) (q (q (w 0x2746c540db81b6 0x12b465e85450bfa 0x214462783c9106a 0x1094226803b0c1e) (w 0xa6c06d85251032 0x1dec12b829b062e 0x212c4db8a2281b7 0x27a419a8de8831b)) (q (w 0x1724170425788a2 0x18844bf8d310c66 0x216a14dc60f051e 0x32b417042e59a62) (w 0x72c0b943178c66 0x12a6147824f0c42 0x3742315c65b11ed 0x112c315878d1672)))) (q (q (q (w 0x12a43bf82570196 0x36c2128311061e 0x1b2a12bc5250c1e 0x19f45e68067139a) (w 0x1d8412b878110b2 0x1a9426f84bd1bb2 0x139427183a30722 0x29a417040678a4a)) (q (w 0x20d4033885684af 0x1df429284df0f0e 0x72c00c8dbe80cf 0x12a61478621049e) (w 0x31da333c59b0ba5 0xa1c5ce85931b9a 0x112c412897f1ba2 0x18ac6b4878d0196))) (q (q (w 0x1d843bf8bad1bca 0x10944cc80670e8e 0x35c435284a9189e 0x36c42b85250c1e) (w 0x1df429284df0f0e 0x9cc25482bc80cf 0x1b1436386a10d9a 0x183c62784ad1b2a)) (q (w 0x21441e4843b03e2 0x205c21c8425089a 0x19c06d8525084a 0x9ce0aa8c1480cf) (w 0x12a635886cd0579 0x19f600f81830355 0x5ca365c1730499 0x209612586cd8392))))))) (q (q (q (q (q (q (w 0x18b42fe8ca50ddd 0xcec4eb825d0d5e 0x21a611c84250896 0xe44439c39f06e5) (w 0x1a4406b8673105a 0x10945f9886908a2 0x139427180db00ce 0x15241a446918a4a)) (q (w 0x1ab431686e50bfa 0x112c4eb825f04ba 0x64468462d89ca 0x35c21d824d0746) (w 0x1394348862d08a2 0x10945f9823909c6 0x18b603380db0a4a 0x19a435a82bb1b11))) (q (q (w 0x363400c81c90ce6 0x10ec1d18007049a 0x18b4476881901ae 0x10945f9823901ee) (w 0x1e03380db0a4a 0x19c003862d1be1 0x270a003c4250872 0x554033cdbb1b46)) (q (w 0x14965a8855c81b7 0x1e3a316c9b70ab1 0x21a6003869191f6 0x23460ab84890221) (w 0x223a017c58d005d 0x23b613381a903a2 0x22ba4ebc0070f1d 0x19640334a7982f6)))) (q (q (q (w 0x7343644b3982ba 0x25125d6c1f116a3 0x135c5034bcb97ee 0x2fde2598972979b) (w 0x28c00480e30185 0x30361b383848187 0x13a260ac5af0ab1 0x5243a04c1b9baa)) (q (w 0x30ae1d083728e83 0xbea617c13d01f9 0x25044994c5182b2 0x30c62598c30990b) (w 0x94a656c06f1879 0x301a659c0b51292 0x29a43334cd98b26 0x34de06a8bf49a67))) (q (q (w 0x2eca6a5c593187d 0x2d942a7820702d6 0x164c291857b166a 0x2ece04c800e966b) (w 0xe125dec0691779 0x19344044d5b8666 0x137c40b4d698f86 0x165c0c4854e9adb)) (q (w 0x33162be8cc49adf 0x18ca389c7130361 0x31bc6404d7183da 0x17641e285d29903) (w 0x362e0a38b969b13 0x19a6cdc48913a5 0xc8429e4da182ba 0x16cc3354da38b0e))))) (q (q (q (q (w 0x6fc4978c149b57 0x36fe01b8cbc9b77 0x273a12bc2b704ad 0x25062bd830f1282) (w 0x14d62bd830f0a69 0xa3c6e0c9351639 0x199a6e3c8691b8b 0x15407f46678416)) (q (w 0x28cc299824e9b9b 0x183c3108869051e 0xa3c32a864b1016 0x15ec6e34dd190d2) (w 0xf541b34dc79ba2 0x275a6e8c3870716 0x16442ad4dc79b8e 0x371e6e387889bab))) (q (q (w 0x14f26f4c04d001d 0xbc6f8c17f0652 0x5ca017c17f0652 0x6642924dfd8d46) (w 0x380600c8a329bff 0x2a605480b3191d 0x323e4eb85ff1b8d 0x1e1a6e3c14d0801)) (q (w 0x33744344c8f991e 0x26c40074c8f991e 0x6bc0fa81a09c07 0x19643bf41f58366) (w 0x323e64789d70f0e 0x381625d84ad10ed 0x10ea4d6c2971359 0x17f44368e078a5e)))) (q (q (q (w 0x38263078239084a 0x298a51bc281146d 0x32dc705c25f03d2 0x2a4654885849c1b) (w 0x99a647c961191d 0x127c6d442ef85de 0xba224fc4171ba6 0x38460a38e0f8426)) (q (w 0x17ba709c4110a41 0x340c3c44e15881a 0x38663bf8e17851e 0x1ca25facbf50f15) (w 0x21a2394c1151982 0x1e044eb85ff1c32 0x386664789d71422 0x1e1a70dc0d50ef9))) (q (q (w 0x1dfc4348e1d99ba 0x17fc3f94e199c32 0x38862ff87889c3f 0x30d2711c8210f59) (w 0x80c3354c35897a 0x389e4d48dae9c4b 0xc12473c4bd11cd 0x389a714c1551352)) (q (w 0x86c1814e2782aa 0x2d5a713ce270596 0x277c53989570322 0xc0c0dc8e2492af) (w 0x1da25abc15d135e 0x1f3c5ab8e259332 0x6c25abc233084a 0x38ae0cc884b06fa)))))) (q (q (q (q (q (w 0x323c5ab8a110f0d 0x33a429389d71c32 0x109459c8e2496af 0x1f646f58e249c5b) (w 0x1f3c71687a71c12 0x275c70c8869084a 0x30240334e0999d2 0x255a712c9ad0ede)) (q (w 0x255e71287fb18e6 0x20844368a490871 0x255c3d6823910ae 0x10945ab8e091422) (w 0x21a44eb8e19191e 0x275c7108425130e 0x1fcc5c7875692af 0x29260aa8e2693af))) (q (q (w 0x24725abc3451899 0xcd46ea418b8316 0x6341018264923b 0x10ea626c1991446) (w 0x323e1268b550032 0x4da6cfc2af1b3d 0x15c5ad4dd58502 0x101c20883989c13)) (q (w 0x28cc474824e9c33 0x3896009824e91d3 0x17624cdc99b0305 0x1a464d4e2785be) (w 0x2e3e5c787869937 0x38b62ab833508a1 0x35ee22780cb1af5 0x6c2717c5ad0bd9)))) (q (q (q (w 0x15bc3c44e3190d6 0x15bc3f94e338f1a 0x16dc2ac4e358fee 0x1ec4978e309c6f) (w 0x18b6316855c9c73 0xe625aac23d16a9 0x386c40c4e3b880e 0x21b436688209c7b)) (q (w 0x1ffc2b487fc8d9b 0x6fc4978e369c7f 0x10162028e2e925f 0x26e2090c1210949) (w 0x38be31a86310562 0x1ca271bc6c71a61 0x8ec43b4e41939a 0x39161058dc89c87))) (q (q (w 0x267a672c59519c9 0x13dc232499f88de 0x39262368b3e9c8f 0x334a432c12b10c9) (w 0x5743154cd388da 0x27de32889f68c57 0x127a017c073005d 0x194c4d2449f890e)) (q (w 0x23860c488e0934b 0x2aaa6fbc0051bed 0x159c6204e4b8572 0x359e01b8d669883) (w 0x32ba110c15f0441 0x15bc4d94caf852e 0x3936197853c9367 0x40a727c57112ad))))) (q (q (q (q (w 0xf7468e4e5180ba 0x3476511884b113e 0x16a2729c1cd0ba5 0x1441c245a9924e) (w 0x18dc16d89349cab 0xcd45eb4e578c62 0x200c2b288089cb3 0x218643087f49cb7)) (q (w 0x236e46d83350ab9 0x113272ec8af113d 0x15943ac4e5f8a82 0x15943b84e618eae) (w 0x15cc2b287d29cc7 0x1f442b687fc9ccb 0x287471f4e659cca 0x1dc42b78774943b))) (q (q (w 0x399e0cc8ddc9c7f 0x1e320c6c2030319 0x15a43e94e698ad2 0x8f41264e6b8faa) (w 0x93c0b7870c9cdb 0x16bc2f64d759aea 0xa601484409cdf 0x39c617182ad04d1)) (q (w 0x39161718e4505cd 0x30409b4e739a62 0x70c2ec4e7580fe 0x1344254e778396) (w 0x75c0c14e799bfe 0x1dfa73dc1ab003e 0x6dc1604e7d97ce 0x39fe0fb81be8583)))) (q (q (q (w 0x4f46178b2d05c5 0x3a061088d30985f 0x156a617c28d185d 0x18c4156859112b6) (w 0x137c46d85f3103e 0x6360c68a2291b7 0xba24adc1d5037d 0x1272740c2e31d02)) (q (w 0x3a0e271842b0c2a 0x40c3c0805d0e61 0x3a040da8dc89d0b 0x1a3408d41b59ce6) (w 0x7241378d2a9b93 0x310c41081e91a52 0x8e44368cb704be 0x70c1744c4381aa))) (q (q (w 0x114a694c28b049e 0x39ce06c825f007a 0x1742740cde50ecd 0x164442a4e878aea) (w 0x21564258a23066a 0xb8a46dc19911b5 0x236c3be4e898296 0x3a3636b831c9d17)) (q (w 0x1102502c0cb1409 0xff40294e8f8e16 0x3a46215844e80a7 0x10b46684e9389c6) (w 0x3a564c1811699a3 0x3a74bc0df113d 0x3a6e0568e998176 0xe6274ec01702e5)))))))) (q (q (q (q (q (q (q (w 0x17ec4074e9f975e 0x23f60dc88fc9d43 0x39aa601cc031219 0x102c28b4beb97d6) (w 0x58c24f4e6b88f6 0x3a8e15c86b8893f 0x35ea752c1450ec1 0x9a26bdc9970be6)) (q (w 0x7c42d24ea78196 0x17cc40f85a58c62 0x113c01d8cbc9d53 0x4b44104eab889a) (w 0x3ab62c98c74825b 0x1dfa46dc8db0f15 0x390c125485d90ba 0x2f605e877a9c87))) (q (q (w 0x1dea5bfcb7f0ef5 0x29407a4eaf8c12 0x34ee06b8d3a81eb 0x27ec36281ed00d9) (w 0x5418e406d9882 0x32aa758c37906e6 0x1ab2759ceb10db6 0x18143c446ad8dca)) (q (w 0x3ade2ba87d89d6b 0x1e9a75cc5650f11 0x1e0275dc7b30aea 0x15a43ad4ebd8aea) (w 0x15b43c04ebf8eb2 0x1dcc2b487749d83 0x3ade75b880a9d87 0x1f6275ecebd0f19)))) (q (q (q (w 0x1e5a762c8090ada 0x209a3cbc79f0ada 0x34a4127823d01a6 0x1e7e146824b01fa) (w 0x1e7c712ce250205 0xb0c133479f851a 0x15bc3e04e319c62 0x17e469e4ec78f8a)) (q (w 0x293652689e89d93 0x274408a80ad1879 0x2b1e02d8ac6987b 0x3b2e069834508a5) (w 0x33ba624c42d1891 0x344a677c33b1876 0x4f43b04d1382b6 0x1e7e09e879e9d9b))) (q (q (w 0xd82767c17d0ef5 0x3b462ab8559009e 0x3b4e30b82b90c69 0x3b562b8830f15c9) (w 0x32cc10e89810351 0x1d40a9807f02f6 0x8760738c2482a7 0x2606279846f08b9)) (q (w 0x188a038c0711a7d 0x119c22e4c258966 0x18de26b86369967 0x2e4269fc0cb01fd) (w 0x2bc40074ed78cb6 0x232e465843895e3 0x210a76cc5791639 0x143a421cb110786))))) (q (q (q (q (w 0x26c41b04edb829a 0x157413585ad08b2 0x6244d549b18ab2 0x27560fd89d49dbb) (w 0xde276fcb9306c5 0x342a770c10115c6 0x92c019805b0472 0x23a2685c0fd0206)) (q (w 0x1cc2474c5fb047a 0x13bc5394ee3828e 0x11bc1a6845c9dcb 0x3a46c04ee789e2) (w 0x3bae00f800e9dd3 0x2bc2776c30f1519 0x100c1a68afb1932 0x2cba1a6c4f108de))) (q (q (w 0x1022201c46f09e2 0x27cc1cc440989e2 0x4445a988a893e7 0x213e076884e95e3) (w 0x100e2018a431071 0x315a192c3250a79 0xd642ab4a438ad6 0x247422645b58b6a)) (q (w 0xa1463b491d90a2 0x29fc35a4afb8522 0xcc5444b2f94f6 0x2a2658c80fd0206) (w 0x45c3c080770e61 0x363c0278ab480ef 0x3bbe255839098af 0x10e401980151459)))) (q (q (q (w 0x28b607e8103087a 0x1ef2778ca7705cd 0x33942e84ef3800e 0x5744d482fe9deb) (w 0x3be626b88509def 0x14f277dc47113a5 0x92c0b585f51db2 0x260a76cc28f049e)) (q (w 0x3a5c0cc81af1896 0x3bf614782489897 0x147a77fc28f05c1 0x132c28c4f0188e6) (w 0x10ac24a844c9e07 0x21ce1d188729e0b 0x173e2bd85cf1d61 0x139a783c3a70935))) (q (q (w 0x129c31247d78fae 0x2d242314f098882 0x2d2623680e71c92 0x3c2618385331e11) (w 0x10e2785c3c710ed 0xd8c2324f0d8852 0x3c461ea83629e1f 0x25da4e3c4c9138d)) (q (w 0x252c21c4f138cae 0x194c2798f009e2b 0x1b7c35281729e03 0xde404682149e2f) (w 0xc242be881a9e33 0x153c582854c9037 0x2bae2558aea960b 0x3c6e2fa861b0495)))))) (q (q (q (q (q (w 0x1e560b787951865 0x110278ec6591421 0x13cc4f04f1f8996 0x3c8e2bc88ee9e43) (w 0x3c9625e894b1331 0x2dbc1ee82c90c89 0x2dbe32984f306c6 0x15e42c68dd50c41)) (q (w 0x206e25d881a8b1b 0x15742ab81ff0b7d 0x3c9e3718b049bab 0x221e17f88870609) (w 0x370a794c4b30a11 0x370e4bf829502da 0x21da795c29712d9 0x12bc14482991a66))) (q (q (w 0x13642844f2d897e 0x11fc78f4f2f87f2 0x3cc62788b929e3f 0x20fa799c4ed1725) (w 0x193c538483f82c6 0x3cde2f984509e6b 0x3ce66a4859910a1 0x1aec66282990c41)) (q (w 0x3cf62f989129e77 0x3cfe440804b13bd 0x23bc6518f2d139d 0x187a796c57b0c1e) (w 0xa0c63d4f3d9e7a 0x3d0e07188789e83 0x2c027a2c4bd126d 0x2bca580c5231a7a)))) (q (q (q (w 0x211c21b4f47869e 0x16c02a8cee908f 0x3d2625b851099df 0xb40144f4b87de) (w 0x25c1ec80908053 0x17d44e74f4d82b2 0x155c1f0845c9e9f 0x26761ac899c9ea3)) (q (w 0xba2709c4c91c25 0x4027a9c1cd038e 0x20ca080c05501a2 0x30f40884f55855a) (w 0x28c052812e987b 0x3d6614b824e9eaf 0x3bf2250c4a10251 0x382c12e4f5b8472))) (q (q (w 0x3d761ce831c9c17 0x11825d0c2931741 0x14c44014f5f89da 0x215c183824f1db2) (w 0x3d86147880d000e 0x7d27b1c2330355 0x1de27b2c1af172a 0x2dc78f4f67816e)) (q (w 0xe2c20588d29e3f 0x93a7b4c3291be2 0x2a2a7b5c1c50386 0x2a042884f6d8c9e) (w 0x162c70a4a818966 0x385607084628b17 0x3dbe1c9839709a5 0x37541c983d71e8d))))) (q (q (q (q (w 0xa043104f478aae 0x15ec6618207060a 0x8140454f718c1e 0x3dce13c82d4840b) (w 0x6fa7bac5991c09 0x18544cb4f778406 0x1b8437186c515ae 0x14842768e18932f)) (q (w 0x3b9c1cc4f798a36 0x17b40ed8f769ef7 0x2c827bbc2790bde 0x119c7bc89c91c26) (w 0x179411185c09643 0x237611888dc9c27 0x38a27bcc9a90601 0x18327bec155144e))) (q (q (w 0xaec3644f7f88ea 0x384c2f74f818572 0x19f60dc867c9c27 0x21424cbc9971609) (w 0x196460e4f838b22 0x3e1e20689ea9f0b 0x2c527c4c4f31e69 0xf8c1024edf9dbe)) (q (w 0x16c02a8668840b 0x3e2e236845c87c7 0xd8259fc477167d 0x292262bcd8f18ae) (w 0x267c1cc4d8f8ca2 0x3e3e3288a709f1b 0x208a7c0c2b51f01 0x73c733482387aa)))) (q (q (q (w 0x27162c989c4839f 0x2c32286c3ff0a19 0x7fc2ae4b0d9506 0x16ee2dd85bf06a6) (w 0x18d2733c03d1911 0xf241b945a58b4a 0x3e4627083e70c62 0xd2a7c9c14b05d1)) (q (w 0x3e561b9837b006e 0x13847cbc3e70a11 0x187c5d688509f33 0x183c40b88c304de) (w 0x3e6e0728d46975b 0x9aa7cec35f08c5 0x336c6704f9f81d2 0x3e86060883099c3))) (q (q (w 0xaf27d1cd3d0c65 0x7c46c688770522 0x1b44307863510a2 0x6145054fa58d8e) (w 0x2e5e0a48b969f4f 0x14627d4c9a905f5 0xf8c3764fab82b6 0x3ebe10185be9f5b)) (q (w 0x3ec619389a3154d 0x9e01383b5065d 0xc3c2bd86751949 0xf061e08842876b) (w 0x74613c81d11cfd 0x40c33ac01310d9 0x156c592826c9087 0x7c44934b258332))))))) (q (q (q (q (q (q (w 0x31d440b85a51b1a 0x377a493c60f09c6 0x1943894ca580ea 0x11e430185250012) (w 0x17dc6de448b8916 0x35f2292c453089a 0xd7c6be471386ae 0x27e607189f89afb)) (q (w 0x15826c6c96f0ed1 0x24720cfc19f06ba 0x21442a087590332 0xd760038425089a) (w 0x17241e68495119d 0xb8431a863303ce 0x230c3078b1d074e 0x120c0384541851e))) (q (q (w 0xc7c206838a80e3 0x7941d088768ac3 0x29fc17482e30c4a 0x9bc5a84dbd94f6) (w 0xdc01a896696a3 0xd24356889492cf 0xc5c1d388cc8d5b 0x125430788c30c42)) (q (w 0x205c1e6860f0c46 0x2f1441d48cd90b6 0x56c5bd4bc59416 0x143c2558c7e96f7) (w 0x97a63ecc7d0a16 0x30aa63fc25d112a 0x21cc33788ef061a 0xc362d089b90d72)))) (q (q (q (w 0xa4417081c70c41 0x184c2a3825a9857 0x138c1868447047e 0xcec40b8a3f149a) (w 0x10ac186425b93b2 0xae43178cd1101e 0x96e19d89d904b6 0xf142c2831306e5)) (q (w 0x2ffa186c6c707a6 0xc4e43988ef0742 0xc341e28db50cd1 0x1134215842d10ee) (w 0x31dc38f885108a6 0xc3635c86bb0d6a 0x205c223c1f110a1 0x8860dd82208a8f))) (q (q (w 0x127a309c4c91cd5 0x58c780449f8cb6 0x203e2b98b3a8c5f 0x352a1acc3591ea1) (w 0x7447bb48738ad6 0x27660718bc883a3 0x211a356c03d0d59 0xacc7784847861e)) (q (w 0x29360398f68947f 0x173a59dc56f1e59 0x2dbc1b245cd8b9a 0x173e058886e86cb) (w 0x30025b7ceb90f15 0x37ec1618d7f10d6 0x15b43d84bc98332 0x34941c34bff8f4e))))) (q (q (q (q (w 0x38fa6a5c00f009a 0x352c52680b31332 0x1ec08a8cc1022e 0x2ce2438007084a) (w 0x181c7194a4d82c6 0xbbc7754d4b800e 0x66444f8da10146 0x14fc0648c430f3a)) (q (w 0xbbe4458a1d0e56 0x102c5ad8e590709 0x37c418d88d30dbe 0xc1c1b4801100e6) (w 0x359c5eb46df8a4e 0x109421c83a301fe 0x39a43c5472b90ae 0x386c469cdeb189a))) (q (q (w 0x31c04c80a30e56 0x109421c83a30dbe 0x314177852710ae 0x1c5268d4b0866) (w 0x2fcc06b8c8e818f 0x32c626874b0472 0x1c75f8527084a 0x28640008cbc81af)) (q (w 0x35c5eb8819078e 0x3afc3a484ad0a7e 0xe8c1778527018e 0x1c6f588570872) (w 0x10cc0628369084a 0x1caa062cd4b149a 0xf1c50c40c79c36 0x2f5c39588190006)))) (q (q (q (w 0x1e742938e1b01af 0xe8c1b480070482 0x109421c84ad0876 0x186c2c6853c85df) (w 0x574436882102d6 0x222c3a287490e96 0xc1c253879b05de 0x2934003843b0872)) (q (w 0xbbe2128d4b018a 0x6360cc818d04cd 0x28622c6c0cb11a5 0x206400183c716d6) (w 0x1c2c68bd70e56 0x109421d84390746 0x2664761458d8a4e 0x163621280070b1a))) (q (q (w 0x186e0cc89df0319 0xda430d858d1d7d 0x16360038a4d05de 0x5746d082ed0265) (w 0x38fc00780a504ce 0x1e6c064889f0332 0x10e4253858d143a 0x1c6a580c505de)) (q (w 0x5dc6bf40c9884a 0x28745e18dfb0b1b 0xbbc0648073005e 0x3b62017c0c5000e) (w 0x181c3b140c59a4a 0x27bc1478e0e8193 0x1d9c71f87750192 0x2cc3cd81570272)))))) (q (q (q (q (q (w 0x1dfa059c02f000e 0x35a064c02f018a 0xe8c29888e901a6 0x3564127824b10ae) (w 0x3b1c445828f1232 0x2cc1b480070192 0x227c3ce402f805e 0x32650e80cb01aa)) (q (w 0xe8c2568dbf01fd 0xda421288570872 0x20641e38a1d0a7e 0x2cc44580c917ae) (w 0xbc3bd8607000e 0x11342728d94805f 0x36a419a8307086e 0x2ce01784251ba6))) (q (q (w 0x1d2c3a4860f1735 0x1b12064c4250166 0x313c24980d789ca 0xd3c307839906ba) (w 0x1bec0648c4b1096 0x170c2bb87150de2 0xda4303853f0a4e 0xbbe0178da3000e)) (q (w 0x14c679a8b7d18e1 0x13bc79a461b8ebe 0x1d8e6928da88dbf 0xbc6d182ef0c36) (w 0x1edc7ad87c885df 0x127c74b80b30f46 0x313c06b40b3805e 0x1d7c30780c906ba)))) (q (q (q (w 0x1c1e383800e8c37 0x1d7c00787130191 0xd72383c02f0e0e 0x1d7c30d80c909c6) (w 0x2ad2059c7070166 0x2cc064cf6d0346 0x105c177816b02fe 0x15dc38a86f10df6)) (q (w 0xda4003802f0b86 0x2ce303853f0a4e 0xbbe3d18c430f6d 0x35a063c527018d) (w 0x183c6f78c4f09c6 0x2ecc06340d78f26 0x5fc059819b0332 0x3654272891c818f))) (q (q (w 0xd7621280d70d12 0x323c13685f51261 0x10945eb80cb01a6 0x1bc66bf8dfa8c37) (w 0x164404c861b0ef5 0x288c3898335001e 0x1bec38a835d1096 0x1c29385c30aee)) (q (w 0x1f2230dc53f06d2 0x1e8c1778f610de2 0x5fc06480c70c36 0x105c305816b02f2) (w 0x2cc303853f005e 0x3d847b187c8818f 0x32651281990f46 0x182c064853105dd))))) (q (q (q (q (w 0x368c05986070a7e 0x26ba063c02f018e 0x1e943b2865b0466 0x35c0ca80c5195e) (w 0x1c5405980c70c0e 0x149c01785c30aee 0x310c29f8369000e 0x1c5430380c701ae)) (q (w 0x149c01785c30aee 0x2cc29f8369000e 0x313c00c831a8193 0x3241ae860f10ae) (w 0x15dc38a86d90df6 0x1c293802f0b86 0x2cc303853f06d2 0x2cb45eb40b3818e))) (q (q (w 0x288c19a859110b6 0x2cc42581990193 0x302428e40b3818e 0x12f4063c4ff0cb6) (w 0x109426b8439094e 0xc50c885681af 0x357c138831685df 0x121c6ec8518862f)) (q (w 0x12b421c435d89fe 0x12ec21c4531884a 0x37bc5eb83c709d2 0x1edc06a842509fe) (w 0x1d1c3b1802e8c37 0x1b64120877c8db3 0x150c381872a8e0f 0x150e06a8bd7000e)))) (q (q (q (w 0x2d8a381c4c51dad 0x223c389c5890456 0x193c27787158c86 0x129c25e835c8e57) (w 0xbbc18b824286bb 0x1c843e185fd018a 0x1b1436380d70dd6 0x354c75583910dda)) (q (w 0x1094404860f189e 0xbc20b85c306d2 0x95424980b30a4e 0x2bec13a42438e0e) (w 0xb942d086b71372 0x181c3bd42758d8e 0xc5e3bf80c505cb 0x1d8e017841701ae))) (q (q (w 0x1d8c40cce5f10a1 0x1e441218425000e 0x90e01787070e56 0x258c3a48f5b0e99) (w 0x1e4c06287a48e0f 0x69c1c283350e0e 0x5f40b583210466 0x186c3af40c59b46)) (q (w 0xc86017864f0a62 0x3a7c30dc2410f6d 0x1c1e0178f870486 0x3e1c3838e9f0ebd) (w 0x1c1e1908243005e 0x2cba120c2410f49 0x51c37d8a3f1b2a 0x150c1e3873d0aee)))))))))) (q (q (q (q (q (q (w 0x1c06a8def0cca 0x21d43224543884a 0x1ccc2d884f5028e 0x186c12085430732) (w 0x170c29382430166 0x3143a38369005e 0x1c1c1038233046a 0x316190802f082e)) (q (w 0x8cc06b8f8313e1 0x1df211ac4170cb6 0x9d2120c5271bc6 0x1d3442f82b51856) (w 0x9043a58759046a 0x183c2988c4f1aa6 0xbc2e18425018a 0x1e8a059c0b30a4e))) (q (q (w 0x3163058f610c0e 0x1f246d089990ef1 0x8d60598425018a 0x368c7c381a304cd) (w 0x1c4c44787150daa 0x2cc121802f046a 0x196c06287c88167 0x2ce01780b30c9e)) (q (w 0xc5c06b88191d55 0x183c2988c4f1aa6 0xda421280070166 0x374a059c02f082e) (w 0xbc212844d066a 0x105c1ae40c58166 0x35e26b80b3005e 0x35c21b83071b51)))) (q (q (q (w 0x2cc0178425018a 0x1594062c7890167 0x395206bc0070f16 0xcd442b80ff060e) (w 0x2b147b6423597ae 0x8cc7b687908483 0x90e06b802f082e 0x31a0e9cd6303a5)) (q (w 0x74c2c783b71df2 0x302420b85ef0166 0x8cc4f885910f36 0x31e27f802f0cb6) (w 0x339c58e82850d65 0x93c6a741d38c1e 0x18742c281c70396 0x1c642fe82ef03a6))) (q (q (w 0x365435b86c70dd6 0x313c21c87c11bc6 0x10942988d530c1e 0x2d6c18c885683a7) (w 0x354c5848391046a 0xbc20b84250a62 0xda406381d30db2 0x14fc059802f0b86)) (q (w 0x38f2059c6d901ae 0x29c432084d7111e 0x1b6401785ab0c9e 0x31e059879101ae) (w 0x13fc3db8c1b1bdd 0x2c2429886d9084a 0x90a062c0c50166 0x30043d141d38166))))) (q (q (q (q (w 0x6640e987c91ec2 0xbc30580c50456 0x2ce06380b301ae 0x2cc2d5864f120d) (w 0xbc20b80d7018e 0x1b7c70c8906805f 0x6ca059c64f0b56 0x17bc208832f0042)) (q (w 0x8ac2c48db302f2 0x8632780b31cca 0x1e2a059c5ab1649 0x223c05980c59d82) (w 0xbc010864f157a 0x1a059c433000e 0x315c3c5802f1d82 0x31e017844309ea))) (q (q (w 0x35e063864f0c7d 0x1e6c3b4856d0ee5 0x131409041d3800e 0x3cd42d8839903a6) (w 0x35c2d981bf018e 0x1c01784330042 0x123c0ab81d281af 0x110c305851d0a2e)) (q (w 0x3cd406b864f0822 0x74e0178433018e 0x5ac0be886d0f2d 0x161c0e983b10a7a) (w 0x3cd47328bff01ae 0xbc00380b3018e 0x31e3298b908167 0x1e3206bc02f0f01)))) (q (q (q (w 0x1c06b85750166 0x35e08c8e828167 0x1a0becd910bf9 0x32442541d39d7a) (w 0x3244c287a68193 0x109448e8d5309c6 0xc60cd8031047a 0x3262218d1d0f6d)) (q (w 0x1b1a11ac4431a39 0x329c48e824389c6 0x183c62785fd0df2 0x32401882350f4e) (w 0x66c293853f084a 0x24746a982428063 0x183c62785fd0df2 0x66c293853f084a))) (q (q (w 0xbc05980310472 0x181c3bd80b30f22 0xc601780070f42 0x20b2064c7a1000d) (w 0x12b45eb817d013a 0x109442b843906da 0x2760038573189e 0x1c941c884e30b49)) (q (w 0x110c6ff877c82fb 0x10946eb8031005e 0x272018c02f0f02 0x14fc2128d530c1e) (w 0x2cc3c840318062 0xc601787810062 0x1e2a04ecd8702f9 0x1e04003856d0062)))))) (q (q (q (q (q (w 0x72c46a402f805e 0x23ba018c29519ce 0x183c6628f3b0982 0x2ce35b86fd0722) (w 0x5f630884950c45 0x6ec0de85bd1961 0x340748f0e837b 0x1eec01787bc846b)) (q (w 0x196c43842438f8e 0x194440e887a84eb 0xc5e072800e85df 0x9c6138826f04b9) (w 0x2e4a190c0b904a5 0x1074112432f89e6 0x10242098520844b 0x2dac3eb435d9396))) (q (q (w 0xec61e38d5086db 0xf161e283c310a1 0x10260f481f10aa5 0x104e1bc8f5d06ed) (w 0x8e412e89f50495 0x12563258c1c886f 0x304227ac4cb16f1 0x38ac4d8451d80e6)) (q (w 0x8c462845438332 0x5fe0bf81b28c37 0x2a2a359c03312cd 0x2ac70146d58ca2) (w 0x10a441646d98172 0x1be621e8439084e 0x1bf623980e11405 0x2c0c25d85f71225)))) (q (q (q (w 0x1c4e0cc8e308e0f 0x13641c88a391e91 0x45a38acd1709ba 0xeec2c7472b816e) (w 0x336c67341dd83ba 0x137c2a347498b06 0x25c01f82048ec7 0x343c39247938126)) (q (w 0x14245e685d68f2f 0x20b63278c448f47 0x230242bc2131741 0x52c52c485f82be) (w 0x27346608de890e3 0x29f41bd4875822a 0xcac220430b8616 0x23060398ae88657))) (q (q (w 0x188a469cf5319cd 0x247630788ef16a2 0x3e7c00f8d7d001d 0x1442498c1990466) (w 0x79c2a949679b7a 0x242c59141e783c6 0x1bc0894985905a 0xe8430f49f58176)) (q (w 0x5fa501c4b70a12 0x2b8c2a84a3f80e6 0x29362fd85f704be 0x11dc6a389cd1155) (w 0x29c611986d4939b 0x31c2545c05b06f5 0x3446e64a219442 0x2b8e2c88d62956b))))) (q (q (q (q (w 0x1882574c4cb1f55 0x2bee1f8857d1c4e 0x122591c39715e9 0x27043bd404987be) (w 0x25164a2877a87bf 0x24b2120c4170481 0x334587492d8746 0x3ccc79883989383)) (q (w 0x8fc15c8276964b 0x24b443b42778c2e 0x21dc1b78ab0965b 0x2d4640b8633079a) (w 0x207e40f8b5917b5 0x3a5becfb1070d 0x3947ce4b919f3a 0x137c6a98eaa9743))) (q (q (w 0x2f5e4d481689767 0x3c4c3c04bf385fa 0x152c4874c018f1a 0x306e27b8b228a97) (w 0x22cc44881fb12b5 0xc1413c81d106fe 0x195c119860d0606 0x256e70d80fc83a3)) (q (w 0x7463c081d10f19 0x1f720fdc1fb0341 0x30ae5f687e90f36 0x1e143c189611811) (w 0x22b42c74c2b9856 0x22b6206837f0bb6 0x3dfc5948f1d1855 0x60c4484c2b8cae)))) (q (q (q (w 0x742625c00900d2 0x1fea615c7811856 0x3c743f887e712c2 0x2ca632b8f7f1652) (w 0x1a40d08bd7151d 0xe125ebcf1d00f2 0x163c6258b330766 0x2f5c44881d71586)) (q (w 0x22b473d85ed03fe 0x195c3068f7f0466 0x2fca1c2cc130bfe 0x1e121d9c41b103a) (w 0x75454788ad92b6 0xdfc2d988910766 0x2ca41c285ef0bce 0x8cc7bf860d1856))) (q (q (w 0x4e460087811e3a 0x1d1c122865703a2 0x7463c688fb1802 0xc440b8a0317b5) (w 0x23840f9437f8c1e 0xaec0f585a10312 0xece4218a34870b 0x6242f3ca5303e5)) (q (w 0x256e15d81eb0b42 0x47e27b811f10f9 0xafc547c2871041 0xd0450186c70da2) (w 0x113c22985f30856 0x35412f8189196e 0x2bf8472 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,66527433515093),(13,7674638256168252850309),(15,11812520069),(16,631422266118165427859403776105),(19,116561655931021),(20,990910679572848773),(21,68916741666347340694462600),(23,123703179010133),(24,69822679785517),(33,15503270023),(35,13825794191),(36,126457260597391),(41,4169432575156477370375),(48,7969714099905612619911),(49,9799082121),(51,1153027619761160349),(54,2555860939762476901350322098241609),(56,959377231817392261),(59,7969714099905477804048),(68,1216014784571498502),(78,123315119578146137243762764),(84,7969714102104837243029),(89,2576145823130181102813050780991534),(94,117108257234996),(97,7822243731756700311687),(98,126457259958377),(99,77077323035185856701276317),(100,1026930674324136021),(107,698236568946338024480699547666),(109,1153027619761135769),(120,117659959230615),(121,954848893111279751),(122,963870386218524806),(128,328793011515498503),(135,67103352950413652806238343),(143,631415919036265033522105000068),(144,999920078253678749),(150,418865005472260125),(169,815237854485684357),(190,6376087612),(191,125905893654661),(197,255033179546521786635035754500),(198,139654084747447),(201,792729752691744903),(206,127006345191599),(207,1148544912465518727),(218,14905541230836763238432),(219,220455974060076),(222,77077876473537964384149687),(231,1148544910854856869),(232,136902150586440),(233,1080973869852581973),(238,15906668685),(243,468430990793383983),(245,30239925592079),(250,1035927980860309638),(253,1035932929870848134),(258,16040190086),(270,1040449724912951449),(271,16174760113),(272,7121222419309793493125),(274,72846082454832482526281868),(282,69521425950597087592112275),(288,9408924972110761763009),(289,9150598488138068787264),(299,572024227247915055),(301,314470321507367581710836752428),(312,33539064520726),(313,5030592243528567753653036837421204),(314,1085491218207965344),(315,571990141984759834),(317,66498963579883003948712076),(333,1819524076029878325),(341,103915929854108),(351,2555838655028122767142953408700441),(352,4648863265240792809516),(358,140203236188296),(359,9408699765738161021076),(370,1876020),(375,1148550409084174508),(389,468429891751714824),(390,21103705473250162626593763159357898796),(393,572014332448677958),(395,968358042658816132),(400,846776246755074181),(402,1062975420436652196),(405,8117540287063461625989),(406,8449599696438547423365),(407,1148541614534877319),(408,125357748953229),(422,1013428127551529143),(428,127008090284239),(430,633893310309008311799382253713),(434,42373807876991340385280623517013000326),(438,3542202751401538994252),(439,572024230469156911),(447,38386973864502624180953141),(450,4685941425712012869679),(456,224306412503116),(472,8523472967),(473,14646962521644095184919),(474,508963939276202057),(480,468430991934496847),(482,8523489359),(485,38387453479846891496267846),(489,572019280922140745),(493,118761685901462),(495,1148550409083945012),(497,1787969185918369801),(506,508960089911697440),(507,53331481591825),(513,9445746393866841956377),(514,9445818460256972906672),(516,468430990793498671),(521,802216581217963555740656402436),(536,14757823148216879308818),(538,4501446957881608413234),(539,9445602248431994576918),(547,69825297113135),(554,136905171460193),(574,1121523314164293758),(581,9187519005580168839321),(586,140204444491991),(588,441403896880578610),(589,29017651170518961356374044),(591,1085491218744877209),(592,121508518387858),(593,122608030015634),(596,2361467000100808409132),(616,140754200305817),(628,4649011904371877331020),(629,4649007398023202455628),(634,8302007727800288780421),(646,4169401061505434361873),(654,110512731168901),(658,88859885128365020432351286),(661,6161784539901053427806),(662,4021845122763840700453),(664,6107619413),(666,4169432590551519764553),(668,468430992873914404),(669,1085473625350406279),(672,572013232131653685),(673,1085494518353420464),(675,8523595823),(677,314470321470447071964445335577),(687,130857387475127),(688,8892303538159263228040),(709,9445818445962918887597),(710,869299743725232261),(722,110621398517234025747955790),(724,38085258954455229361668140),(730,140203236450511),(733,9372026984761090752713),(742,802219301633099083632540696625),(743,66498890031623881197068435),(755,38387453335714109019439118),(777,9445746397715535339721),(780,237713202851774116047855476780),(781,869299194304897169),(788,1000293939306824141793743487026),(789,1085491218207924381),(790,1144046262251012262),(791,9408852905719489896601),(795,122604070223934),(817,213856219611140),(818,391858252256043033),(819,4685981960860726730799),(820,218254266122244),(821,9445818464106672685228),(822,213858904293420),(823,222652312633348),(824,3318039),(825,224851335888900),(826,30240126607365),(829,3252489),(830,1026919682899566758),(831,3318031),(832,3186967),(834,3252503),(835,136905372664001),(836,50583239565348),(837,3350807),(838,3219739),(839,3318043),(840,983092),(844,3318049),(845,3350817),(847,3219749),(848,3252517),(850,3350821),(851,3186983),(853,3252519),(854,3763487111394867273767),(855,3350823),(856,216057927548972),(857,47832446869511),(858,217707194990636),(859,213861052039244),(860,222105241501740),(861,224854020571180),(864,2271810629665761341908344792809481),(865,277325772508900886745327173648),(866,216060075294796),(867,222657145061452),(868,19345063877848428137775132),(869,10773348928149529133060),(870,1315106070464995332),(871,12684615772),(873,3350847),(874,9408924972109620846768),(876,896316943308628117),(877,3252549),(878,3318085),(879,1148550411634614491),(881,3252551),(882,3318087),(884,14647120165776485146642),(885,218259904036963),(886,217709342736460),(887,224307217989731),(888,127006546518188),(891,3318097),(892,414377900197355526),(893,3252585),(894,1148541614467260563),(895,3318109),(897,72846082666534104833990813),(898,3318111),(899,468429892288618569),(901,959377234770149510),(902,2213848004917117108228),(903,8892362091551219982469),(904,140202833862860),(905,127006546518152),(906,1837530776884404256),(907,57181383336013),(913,9445881516151260635312),(915,14647138180724011745284),(916,7969817686545534091396),(917,7969952794534623781000),(922,900799097895395409),(928,9150233644883486449689),(932,572014334059495469),(942,35737685065760),(945,69825498636335),(969,8818480512723420586124),(970,486445941139087365),(971,1652882090032988199),(972,689132662241525788),(973,5839167517),(974,8855464076159304409142),(975,3689740663647176466457),(976,125357748330601),(977,631406848181408223436445712432),(1003,3542202753600629358668),(1020,106113677860960),(1031,4464566976134219612168),(1032,463924093772251215),(1033,99517413433477),(1034,103366241001605),(1035,8523595838),(1036,4685945929314257789010),(1037,62128111853641),(1038,140200686117036),(1039,314470925601283958557255327788),(1040,4026982453),(1041,1148536666665394383),(1042,10773348928149529075716),(1043,3689546993467687747588),(1044,47832447057945),(1045,572024230469492798),(1046,77077913344508114606137545),(1047,423386197889835033),(1048,959353042293014660),(1049,34088551882774),(1050,6174728277),(1051,99516071190662),(1052,1013428127551529110),(1053,495453140528439366),(1054,7969682573058013659200),(1055,77077323035185857238147225),(1056,4464621033075656753200),(1057,247727118711201797),(1058,1153040264077443126),(1059,3837377681477190885412),(1060,8006751703236677795904),(1061,15503769783),(1062,127008023060646),(1063,571993588077110152264798060678),(1064,8523726942),(1065,572017632124526614),(1066,1040432127760121943),(1067,62126769283089),(1068,119307280056392),(1069,8523726910),(1070,864760955631550519),(1071,7969898769480768733329),(1072,8486529217774857560160),(1073,106113677860892),(1074,88521223381056),(1075,7969682573058013397020),(1076,57180443811892),(1077,12953534641),(1078,3691421732),(1079,8117540287063462060180),(1080,436895898468360217),(1081,4685981958111545188425),(1082,65289410746611903988179080),(1083,3320765255823988736044),(1084,12282151047),(1085,1153054008711561404),(1086,968384434159108228),(1087,508942495712141344),(1088,140200686051478),(1089,121510330744989),(1090,972890232944377992),(1091,9445602263833949544608),(1092,7969952819276588228755),(1093,8855464059666629992472),(1094,106115154436246),(1095,140200551833772),(1096,132504104501384),(1097,725165861937872960),(1098,1324114369768120326),(1099,69825498669118),(1100,5704810547),(1101,1144019321397624999),(1102,1026930674324349033),(1103,15503646870),(1104,8523287566048020906046),(1105,106115020202120),(1106,1153054008711561376),(1107,1153054011597389997),(1108,968358042658717828),(1109,118207768879236),(1110,117659958247449),(1111,100615582834820),(1112,572010484829126688),(1113,132504104517768),(1114,67076383744029),(1115,67076719288349),(1116,508962289404616757),(1117,7969952819276588228756),(1118,314473646348514927369418973228),(1119,972891882211803145),(1120,972891882480279685),(1121,8523579452),(1122,1153054011731583152),(1123,86321931657350),(1124,7969714102104837128325),(1125,50583239622709),(1126,4685977453959947206716),(1127,33854018585810625662386222),(1128,9187491944945446731924),(1129,571992890830856224),(1130,32989040255012),(1131,178676679950412),(1132,4169450606599497809956),(1133,824228557643063383),(1134,106113879122053),(1135,571992890495336480),(1136,468430989786751023),(1137,34088551882790),(1138,136905372737737),(1139,4169432590550647210013),(1140,30226281761150422068125702),(1141,99516339626118),(1142,9408690758537899704456),(1143,8523710556),(1144,571992890495377446),(1145,6644473924),(1146,53332018872349),(1147,9445818439364641030301),(1148,495453140528291910),(1149,2039860),(1150,105565935550637),(1151,105007051874342),(1152,9445602264932790042685),(1153,1080989267109191734),(1154,508960090381426720),(1155,1153054011731607725),(1156,2039892),(1157,1148550411433287887),(1158,4058752127208035762198),(1159,4685909891719534927897),(1160,67077793128493),(1161,454914145604223049),(1162,4362526773),(1163,1080989268317151304),(1164,6174548021),(1165,572010484694786101),(1166,38386789261939053112442908),(1167,7248511061),(1168,7248552021),(1169,508960090381033489),(1170,4169401056556357263389),(1171,314470623664981465878099370028),(1172,10133700633),(1173,8412616117598292582454),(1174,8187912261),(1175,140203236212908),(1176,1085494518219284663),(1177,67077793423452),(1178,8254881845),(1179,55531511914569),(1180,9371972879434899955785),(1181,9445602264933125587089),(1182,4169432588350818664516),(1183,62129185759317),(1184,4169432590550647251004),(1185,141303956250688),(1186,106115557081140),(1187,139652338819167),(1188,103915996954781),(1189,6174695484),(1190,4169401060404647960601),(1191,69825297104947),(1192,7121298993148848414770),(1193,436900846605959197),(1194,436900847075696665),(1195,6980034645),(1196,9445881489759759761553),(1197,572013781216280623),(1198,69826572492892),(1199,122602056810528),(1200,6510272597),(1201,391859901523484697),(1202,30240126844950),(1203,29319845731931171823517728),(1204,62870636653085369849487502),(1205,6174507059),(1206,6174507061),(1207,3557179421),(1208,3691421725),(1209,572010485164728352),(1210,628931575443754630663082508435),(1211,140754200109209),(1212,33854018585804027250196524),(1213,17046405180),(1214,139644151275573),(1215,67077793030189),(1216,1148541614467653830),(1217,84122438541446),(1218,77077913358020562889908425),(1219,6510256210),(1220,864776894657568821),(1221,69825498619964),(1222,15301746797),(1223,508960090515800137),(1224,77378373713788221008347152),(1225,53332622417937),(1226,4169432575156477435921),(1227,172882219972599780439410026393037781434440),(1228,5704925213),(1229,68916667735239912647229591),(1230,1040455223477985487),(1231,1040455223679312073),(1232,972895730301067411),(1233,118209782145156),(1234,77077322904563873509220500),(1235,9445881507353758015671),(1236,106115557081245),(1237,495453140528439334),(1238,69824693051421),(1239,9445746381770133455005),(1240,8892371094352361349286),(1241,6678387953955746127964),(1242,5192853998655932791576339200704668),(1243,1144046262788087982),(1244,38387490413869084560539692),(1245,55313042265356193239851081),(1246,972869339471618183),(1247,572019281996062758),(1248,2089231806845254059076751081005060),(1249,9445602261084499345565),(1250,4685981958661636407358),(1251,77379554463064067738771616),(1252,77380144799408473029337248),(1253,77379554476576516559077533),(1254,968384431541952665),(1255,67077793423420),(1256,972865490711134341),(1257,136905372737752),(1258,1153027619224346784),(1259,9187505475531980931096),(1260,7969961814378463568007),(1261,463922444504735766),(1262,9445602263833748177041),(1263,140200686051494),(1264,1013431976379195542),(1265,103366240837765),(1266,1148541614467588279),(1267,8855473099851636269140),(1268,463918595878494230),(1269,9445818459157528420528),(1270,4169432575156343152648),(1271,1013398437112283152),(1272,9445818464106471563440),(1273,68010047315149916877668502),(1274,972894627769270405),(1275,1148550409084133536),(1276,127005875183751),(1277,463926292795432998),(1278,59379332644893),(1279,16040517807),(1280,12282355862),(1281,67076719624269),(1282,100609542119447),(1283,140202632265839),(1284,140200014872726),(1285,544992186539229222),(1286,8412616117600708796470),(1287,8892344072204908544136),(1288,140754200305865),(1289,72846304040972138493051015),(1290,819740898450972726),(1291,900805692213436477),(1292,30226466255621554296102916),(1293,34156176199688195116933124),(1294,1080990369707925609),(1295,100616522317956),(1296,77077913344508664361976012),(1297,15973802167),(1298,140203907670199),(1299,9445881489758954578080),(1300,131400163344446),(1301,1157565304919687264),(1302,3394583758416938008601),(1303,4169432588350818648072),(1304,53332018757661),(1305,46733808074805),(1306,1787959290313760772),(1307,869291495843684413),(1308,1837530776884428881),(1309,3173083187703512612868),(1310,59929558425677),(1311,125907571703941),(1312,34088551653395),(1313,4169428079254102941764),(1314,53332421550148),(1315,572010485097603104),(1316,1153061705292685465),(1317,106115690905654),(1318,67103315556994605969236006),(1319,1148536666665377993),(1320,572019281996062790),(1321,69822679752751),(1322,4685981960860727042128),(1323,106113677893648),(1324,53332018855968),(1325,69826572492860),(1326,614090803299736137216784990368),(1327,4169432590551452655652),(1328,4648867771589467684908),(1329,4648867771589669011500),(1330,6174507067),(1331,6174498845),(1332,69827176046639),(1333,33853243727977340482420752),(1334,1040453574210543817),(1335,999917329072070806),(1336,1148550411634475201),(1337,1153061707239137463),(1338,1148550411030372535),(1339,30239858483222),(1340,824258248685330583),(1341,50581897322528),(1342,57181383303245),(1343,6174548027),(1344,53332018831392),(1345,468430992672219143),(1346,468430992873758767),(1347,544994935452770340),(1348,3726656680789526446105),(1349,3837283095438514397189),(1350,486445941273698372),(1351,3959873589),(1352,33853944789819433645621292),(1353,69825297129531),(1354,130857387614409),(1355,1148550411634532553),(1356,468430992873545735),(1357,572024229395554336),(1358,57181383041069),(1359,69823350923296),(1360,486445941139210300),(1361,108312969494662),(1362,77078171625947843949756606),(1363,1040449725718405270),(1364,572024229395554366),(1365,69826370846779),(1366,1153061708514443471),(1367,972895730300788883),(1368,33853944789827131569438764),(1369,1153054009718079597),(1370,40135865606151),(1371,571992890025566240),(1372,972895730502393991),(1373,65289853509026811628535944),(1374,1153061707239055532),(1375,6107603012),(1376,1153061707239137452),(1377,1148550411030372524),(1378,1148550411634352305),(1379,3837377671030823395333),(1380,67076987953229),(1381,1040453574143418569),(1382,999917878961684551),(1383,8523368657784785150088),(1384,132505782591689),(1385,53332488609824),(1386,1824027674583752780),(1387,1783495277937418316),(1388,508963939276161072),(1389,53332622876704),(1390,53332622442525),(1391,132504104681649),(1392,9445602263833278390417),(1393,16040583295),(1394,4169432590551452655684),(1395,981902929958609095),(1396,68010268680586249578455185),(1397,7248552027),(1398,62126769414176),(1399,68916741666347340694356100),(1400,7969961801733610045572),(1401,68916741666351189388239046),(1402,9445881515601102094542),(1403,65289669010057028514799751),(1404,126452360945775),(1405,36876406930823545530884129),(1406,1144046262788169902),(1407,3837359659931050475552),(1408,3837386693622905561120),(1409,468429893161033801),(1410,807170154911494033511581073480),(1411,277331515718200808123054522372),(1412,6778691661),(1413,463906499438460975),(1414,3837386691972967055367),(1415,2089231806845254059076751080964100),(1416,468430992672694351),(1417,12752183471),(1418,1148538315999994054),(1419,88255422209552704338296836),(1420,55531511914501),(1421,140204444598503),(1422,67077457584181),(1423,1076486768202145926),(1424,9445818456958974992544),(1425,9445881515601102094555),(1426,1013428677844238471),(1427,53332622417945),(1429,436900845800595473),(1430,36875558263498165526577196),(1431,1783476034336047136),(1432,69826572509278),(1434,572019282063188069),(1435,7969898762884168753285),(1436,1121520015226888349),(1437,572023680713662493),(1438,69521536635570077278847113),(1439,999917328266616985),(1440,508960090515644448),(1441,7969808679346279424133),(1442,7969714102104837202053),(1443,972895730301067417),(1444,69521167687169556727668870),(1445,8486475169636828758150),(1446,508963389319012425),(1447,9445881489759759859872),(1448,2576168109980266115307515287126060),(1449,972865490711117959),(1450,247613700556333182251805229060),(1451,31133160660864922755940356),(1452,572019281391935567),(1453,1842020078028251140),(1454,161084493905996),(1455,3837377684775725768740),(1456,4169432575156343218193),(1457,9445818463006959935664),(1458,508966138433806372),(1459,53332421566496),(1460,77380144799411771564171424),(1461,6376087637),(1462,77378373745324965554774164),(1463,126459139006569),(1464,972865490979594373),(1465,53328260309014),(1466,53330676228118),(1467,77380144799411771899830473),(1468,8117540287063193264261),(1469,77077913344508114605678737),(1470,571993588077164205908774281352),(1471,125906699059252),(1472,9445881516150522241214),(1473,972888030699503764),(1474,3689610048812018343940),(1475,720660063086346385),(1476,1148544913069760719),(1477,35738289086496),(1478,1153061707239088283),(1479,136902150922336),(1480,8523368657780892385412),(1481,122060287959175),(1482,118761685573767),(1483,436889297707253777),(1484,572010484829003831),(1485,549493036112338997),(1486,69826572509246),(1487,968373436022988947),(1488,1040450275608043655),(1489,571992890830938160),(1490,1148541614803345562),(1491,972891882211819673),(1492,571992890495352854),(1493,571992890495377430),(1494,4685896383669029208092),(1495,9445881516149314232496),(1496,56825417187140972093513861),(1497,314467601165960484968708276296),(1498,129757741613093),(1499,9445881516149381390512),(1500,69521425955105635424600198),(1501,8117436686676624883865),(1502,127007083233415),(1503,118761685434463),(1504,8892344072204908527752),(1505,127005875273864),(1506,7423673912400549873440004898406470),(1507,1148524020133838998),(1508,127006546518197),(1509,106115557154997),(1510,140200484135007),(1511,855787295844049043),(1512,71637267500358471861739718),(1513,423386197419933718),(1514,1144046262788145329),(1516,72241804197143180798927044),(1517,38386715538020300621275180),(1518,88859885128367218314625030),(1519,544997684097597508),(1520,4501514517922796085318),(1521,34155954870293305093595161),(1522,79171347292193),(1523,83569393803297),(1524,123709689569481),(1525,1080990367828877417),(1526,69825498357789),(1527,50581092057133),(1528,131957436235919),(1530,1035875748755873814),(1531,572010484829167648),(1532,14832099388),(1533,14429905031),(1534,1153061708514517182),(1535,8486403093895547002934),(1536,1121502420355907656),(1537,5192928265382676990855906528378902),(1538,9445746381771072995481),(1539,69826371133527),(1540,106113677393948),(1541,15944596463624),(1542,569517103277397695814928760966),(1543,15503794311),(1544,96768634192005),(1545,140204444623079),(1546,132506654728358),(1547,9445602264932789985425),(1548,7969898751338826875028),(1549,9445881515601102069975),(1550,140754200305879),(1551,53332018692149),(1552,972865490711117957),(1553,1040449724912705683),(1554,67076719550524),(1555,544758907139040309621623595156),(1556,544996034964398118),(1558,8486475169636828758163),(1559,6752255964253524303897),(1560,4685909891720541708343),(1561,55528894382085),(1562,454911396825079837),(1563,2990417),(1564,47833453633555),(1565,463918595274121235),(1566,972894628239057046),(1567,4058752127208774099017),(1568,495452590638293065),(1569,459414994439020569),(1570,77380144799411771899814089),(1571,6644531285),(1572,51682885181459),(1575,67076048461901),(1577,7969961813278951940243),(1578,8301994206003068993669),(1580,436899746758762513),(1581,53331213131793),(1582,1076457079710187656),(1583,59380137951261),(1584,1080989268317249641),(1585,85771571437601),(1586,1080973868241920017),(1587,34156176177170197047123974),(1588,1148541614467629206),(1589,77380144799411770892746909),(1590,53332421533776),(1591,508963937866604583),(1593,140203236270263),(1594,69826371084375),(1595,38386900045993434027507756),(1596,4464566973385440542788),(1597,4027015221),(1598,29319919442335276604948512),(1599,10847144912743133528070),(1600,279805884713302022934367354884),(1601,117662039179350),(1602,4169450606599498072132),(1603,2656412220204165152772),(1604,2140065532221906542598),(1605,4169459613798484222000),(1606,972865490711134343),(1608,7969817686545534173316),(1609,53332622712861),(1610,495453140528029734),(1611,572013781216305199),(1612,999917878961954963),(1613,13490077833),(1614,77379554481079565961142425),(1615,631421661064923781390836826246),(1616,38386826250011039647588405),(1617,4686022496006420889679),(1618,132502292471953),(1620,15503908999),(1621,1783478785128718412),(1622,10268852361),(1623,5704687645),(1624,1148548761762848940),(1625,1013431976379195590),(1626,990909029500002437),(1627,391847256133115929),(1628,1144031961619898430),(1629,963883583378350217),(1631,118209782268057),(1633,572019281996062768),(1634,4169455102501000265774),(1635,7969952794534355206277),(1636,3210048751038498021398),(1637,549493036447842323),(1638,14647264289761727758386),(1639,5903665252851260653701),(1640,51682885427219),(1641,968391028141875336),(1642,7969961814378463568008),(1643,28715308994614063085436932),(1644,572019281996030039),(1645,468429893160902701),(1646,53332018733109),(1647,8486502191785355886792),(1648,2109620692288642715478819879559172),(1649,7248502869),(1650,34156250045217882449068076),(1651,8523710524),(1652,55531176370249),(1653,62129320009764),(1654,572019281995767863),(1655,257522661627167865630718369801),(1656,314470321470447075264389660716),(1657,572010485164728400),(1658,4685981954812607651913),(1659,7969952812676565639318),(1660,4169450606597887303728),(1661,14647043587536429703177),(1662,55531847458889),(1663,549493033964593171),(1664,572024229798355023),(1665,454910296508039221),(1666,314465485176787228646323568644),(1667,55531444805705),(1668,572013783632502857),(1669,3173168776439746789401),(1670,69826370871355),(1672,68010268698601747599925408),(1673,68010268698602296885616785),(1674,7248535643),(1676,7248240693),(1677,27203708975711765798461486),(1679,4464621029227231879241),(1680,508942496182009901),(1681,508967238012370989),(1683,436884902144024601),(1684,35737685041184),(1685,3763397025106856566790),(1686,549501284328996941),(1687,468426593351049284),(1688,1819524072808636460),(1689,4686022496006420889647),(1690,554003234286264358),(1691,3800421139085892444185),(1692,4169432579004298559535),(1693,1787976884513071108),(1694,468430992672546863),(1695,10133643272),(1696,968384431072133268),(1697,7969898772232433369169),(1698,4169432579004164341805),(1699,968384431541919894),(1700,508963938873499696),(1702,123616465476733266517180420),(1705,69824827506767),(1706,67076987822125),(1707,6174761020),(1708,6107603004),(1709,564564738657337360201624387716),(1710,161085299392611),(1712,123709890871453),(1714,572024230267854903),(1716,9482747976646218530880),(1717,59929625272356),(1718,69825498636350),(1719,4169432591651031146543),(1720,572024227046481959),(1721,436899746759057433),(1722,3726535069854014488582),(1723,7248289851),(1724,105015239254048),(1725,55313042229327946379411543),(1727,106115691372716),(1728,106115154411670),(1729,123705863905296),(1730,508966138500735047),(1732,508966138500735024),(1733,328798508603850769),(1734,900805692213338162),(1735,1148550409083920537),(1737,869283249036984348),(1739,50582702825532),(1740,7248511027),(1741,136905372737689),(1742,680100174420918345),(1743,1819489987813892140),(1744,1153045212618481821),(1746,1148524020670898357),(1747,1153061705292882080),(1749,77380661380306725386969260),(1750,869298644213735591),(1751,1153061705292939424),(1752,8032113996839893140672429026410520),(1755,125905893957768),(1756,106115691372721),(1757,132506654818476),(1760,59377990467637),(1761,62129185398829),(1762,7248289845),(1763,6815166954715201037145109479039009),(1764,1769964135472398363),(1765,972888033719779481),(1767,50581561843748),(1768,69521204585161854402232454),(1770,1144046262251274438),(1772,88520954478620),(1773,88520953921552),(1774,140200014872742),(1776,4169459613798215688240),(1778,123705863938112),(1779,140200013987863),(1781,140202833617053),(1782,1013398437112578076),(1783,423386199433338905),(1785,1153061707239252167),(1786,614085967227608346375146864673),(1787,1324114371378864147),(1788,3837305613436785328133),(1789,15503704247),(1790,1819509227992162308),(1792,382838957232398341),(1793,109413689081988),(1794,3431477246563149266988),(1795,454917993894920229),(1796,15089828479207433445385),(1797,38083524775852071021019158),(1798,20937105661722705870220209271324483606),(1800,508942496047505425),(1801,633902075796053849198806286529),(1802,972895730300821651),(1803,1026867449184133173),(1804,132506252427473),(1805,100061396803607),(1806,123151007096885),(1807,136904230862944),(1808,2039908),(1809,1008906378532061237),(1810,270245116848054277),(1812,9445602257236074406041),(1813,1040450824424579248),(1814,1071983710746329110),(1815,314473646016437503046470606892),(1818,8855464099249048592480),(1819,38386715538020300755558444),(1820,8523301091694270054553),(1821,1085491219885859020),(1823,8855464061865653248028),(1824,65289410674554309950251144),(1825,27203708975711215707078700),(1826,14905478154053499658272),(1827,1148538315932745878),(1828,999917329071923353),(1829,69826370822199),(1830,71335072920924164893999236),(1831,508962289069236297),(1832,40134322102289),(1833,4169459613796068098093),(1835,4685968442362645880865),(1837,9371981942711529709673),(1838,127005875183748),(1840,8486529178192438960152),(1841,8412417925680926089244),(1842,1035953272043544681),(1843,2619698896935045136423),(1846,3557064723),(1847,9445818460257039810735),(1848,824241199543451680),(1849,423386197420032007),(1850,66498779238544706290983045),(1851,508963937866588197),(1852,1040449175090028695),(1854,105563317608481),(1856,1013415480079679516),(1858,109960826716185),(1859,4464621033075992297545),(1860,436884902144081945),(1861,1040401339421220918),(1862,14315123807345938309124),(1863,66498890031621678616952966),(1864,51683154124822),(1865,69825095983126),(1866,7969714099905478410374),(1867,127005875183763),(1868,959350843269857414),(1869,117108257235078),(1870,1315106069726666765),(1872,463922444504735795),(1873,14905541203348301398060),(1874,85768417058849),(1875,12752183319),(1876,110621398472192531379150926),(1878,572019281995980887),(1879,1744948),(1880,802216581217963559589350285382),(1881,17281992426353354334483322461829537862),(1882,1744996),(1883,9372026963314640625769),(1885,8855337975369738035254),(1886,131954818097257),(1887,8855473066865884733464),(1888,109959283810407),(1889,8855473069064907989020),(1890,9371981927318366920809),(1892,468430990323638319),(1893,463922444504342535),(1894,85766269313049),(1895,15369281588),(1896,1071983719270170824),(1897,69825297080375),(1898,508962289740324937),(1900,125907235250229),(1901,436900846270685201),(1902,4058752127208975163439),(1903,631418941461512557183219908808),(1904,549710361042796223809450090504),(1905,79169199546393),(1906,9445881507354026451127),(1907,123709488226505),(1908,968380035039068307),(1910,3984965150914137202761),(1911,1837521980522872908),(1913,7896071221203576725568),(1914,2292179711696996144672912345350188),(1915,9445746381771072979101),(1917,136905372737751),(1918,35737685082148),(1919,35738289086512),(1921,68010268680586249578479773),(1922,51133398310982),(1923,32946770778245046251143196),(1924,65289853238753650522161189),(1925,28715308972093318854197292),(1926,6174711827),(1927,69521425950597087591841926),(1928,1035942826683719814),(1930,6174711868),(1931,1463724857429893124),(1932,50512773408518054708769997407696289825),(1933,8255152181),(1934,136904298799297),(1935,1013427027301343385),(1936,1148541614467752086),(1937,15905841244),(1938,5704744989),(1939,982957640490018032547256713288),(1940,53332622876752),(1941,6174449693),(1943,4169401060405856100425),(1947,67625804152854),(1948,572019282062991408),(1950,486444291267928137),(1951,140200686051463),(1952,4362559541),(1953,12282175623),(1954,55531042054173),(1955,628946084029572758929575321798),(1957,53331481927712),(1958,62569032400989367489888392),(1959,62129185456179),(1962,105007051874326),(1963,6936696433976968110220),(1964,3557064733),(1965,35737819324452),(1967,1013430327178879126),(1969,132504104517796),(1970,8486475169635620913288),(1971,9371905340287721914396),(1973,3557171245),(1975,123160135065756),(1976,77378373619194486019907685),(1977,1144019321397625006),(1978,314470926228486768960565788716),(1980,77378373754329416970010781),(1981,1013429777355866313),(1982,9445881489758954430617),(1983,140754200223945),(1984,38385719337267581029810204),(1986,136904298913985),(1988,1148550411634614487),(1989,999917329072046233),(1990,8523409190181297291465),(1991,1148550411634589889),(1992,38387896246746154290192452),(1993,436884902009765913),(1994,807168341448901064183173947460),(1995,436900847076106313),(1996,572010485164662857),(1997,968384431541919879),(1998,1040450275608019079),(1999,118209782268051),(2000,117108525670534),(2001,38387896273771601955930159),(2002,38386863166017186210226230),(2003,752167665137393734),(2004,7121298993149788815517),(2006,27203708975718360653381641),(2007,1144046262788145343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2711946,get4 s2711946 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2711946 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c1a368c28714c9 0x14cc5834a65874a 0x21b448f843d0032 0x97c0f4818a960f) (w 0x11820c5c2391066 0x13244374b2989ee 0x314c7cd800e90df 0x34466b4b33966e)) (q (w 0x10a42138015073a 0x254c07e85110206 0x4fc25a88f51462 0x28c65698a88896b) (w 0x9fa544c4771665 0x3502569c1bf103a 0x5a2599c0ab01c2 0x23760bd881511ba))) (q (q (w 0x25bc14b84b912d5 0x2cde0738d4692d7 0x332a5ebcbc91439 0x14742c74bf3847a) (w 0x8cc5b18a3f1182 0x2af2460c4170cb6 0xedc2c74abd89e6 0x30ae23788c0876f)) (q (w 0x162a625c29719cd 0x1c4c606458b845e 0xc8c1c9800900e6 0xe62606cc2b082e) (w 0x2e061648ee51702 0x278c3bd4c2b8cb6 0x1fc401787e693c7 0x31460178782989b)))) (q (q (q (w 0x2d8c28e8a3f0b1d 0x1e34606865b0466 0x15e41838bb48a3b 0x1db4017876a947f) (w 0x2d8c25e8f22976b 0x2ed462882330fb6 0x3684606cc4d0cb6 0x2e0632d8b810cb6)) (q (w 0xf845ec843f1889 0x196c11989f1080a 0x2e041cc847b082e 0x17040cc8f6287c3) (w 0x2d8c2c781b903ae 0x181432d823313e2 0x2e041f08c2b072e 0x3d7c1cc43e18f1a))) (q (q (w 0x1016237834d1346 0x3a44d08f5f15cd 0x10141f0443f88de 0x268c6c043e18a3a) (w 0x21ba202c65b0b16 0xbc3f0486f88f6 0x162c3784b818fda 0x196c051886f1702)) (q (w 0x2e0423d8aba8de3 0x3c02680410e26 0x3ba026c4170de2 0x58c05184fd1e7e) (w 0x11ec30989c710de 0x3be1ca83930cb6 0x13f602580411165 0x196c6d089f71819))))) (q (q (q (q (w 0xa046738c4c8c27 0x35fc28982fd1586 0x2d8c2c5857917a2 0xd9c11989eb0c26) (w 0x196c026853f09fa 0x1360778393082e 0x27c42c58a090b81 0x196c119889f111a)) (q (w 0xf84202804d0726 0x1363c0878d0a3a 0x19a077cd1910ed 0x72c127406782b2) (w 0x13f614a8ce707c3 0xa244dc8f2715ad 0x14444618ac90532 0x1fb43f585230aca))) (q (q (w 0x138426d84df0c1e 0x3c46e82fa8a27 0x14765fd826901d2 0xa2415689b90c65) (w 0x230c28e8ac90532 0x1b3c3c587890a22 0x8cc5e486070a26 0x136c09f860f01ee)) (q (w 0x100461b85848a27 0x144c4aa43a18742 0x144e3bd804d0f1a 0x3a4451837d08c9) (w 0x14740078d7f1932 0x1d845fd82a5102a 0x1e3411984d7128e 0x3dc3138781009a)))) (q (q (q (w 0x147416b8bac8a3b 0x1e0a289c77b0a26 0x1a429d451d8c12 0x144c259851c8a77) (w 0x20dc6a045138ef6 0x6060c083208a3b 0x11dc28e835508c5 0x2d4088451d81ce)) (q (w 0x2e0a2e0c13918c6 0x142c25984b90f32 0x14744a3885f0b82 0x1706313877b0e8e) (w 0x12e43cc82730ed5 0x28dc46142738966 0x2d46318237102e 0x9cc28581391bea))) (q (q (w 0x189c4a385c10906 0x7443bd87470a3a 0x9ce3c6804d0f02 0x8cc03d8a790365) (w 0x12cc25c876a8a3b 0x1d1c28e82728b83 0x1dec3c0878d0a26 0x1f72139c04d0f0e)) (q (w 0x277c3c84513800e 0x194443d451d9b5a 0x9cc28e87910592 0x3fa139c77b0f1a) (w 0x88c17e451d81ba 0x182625b8cf08c0f 0x184e32b864d0b7d 0x2f0a20fc3d7083d)))))) (q (q (q (q (q (w 0xf741be8bd5039e 0x66442585591c56 0x183431d8fae839f 0x212c2ac81cf07ba) (w 0x18320e7c19904ce 0x39e47d784590c76 0x212c2ac889f07ba 0x1f0222cc19904ce)) (q (w 0x1f143dc87bd1c9e 0x1df40e784588d9f 0x11662bd8f3c839f 0x107a378cad50369) (w 0xa4435d43af875e 0x1e664d18b90883f 0x1fae23a83531e8d 0x115422e860d0c72))) (q (q (w 0x180442fc47506a6 0x23662bd88d8911b 0x3c2250c4a1025d 0x1e1c0e78655183a) (w 0x3c63c381cf1b36 0x274c47284711cf1 0x227c3c381cf01e2 0x266c5e140f18efa)) (q (w 0x227c1a9837d0456 0x122c2ae85431362 0x180c2ff81990c1a 0xc321bec1cf0efa) (w 0xdf219bc8bd066e 0x1e0a245c1cf1286 0x122a2a1c28f184a 0x1e0c301877b1236)))) (q (q (q (w 0x19243c880f10c02 0x3052078c37d039e 0x136474841cf832a 0x122e2d7845486fb) (w 0xcaa2d7c57b1909 0x2dd2195c3991106 0x19263bf80f101aa 0x180445ec9610f05)) (q (w 0x363422c877091bb 0x12cc3a389771492 0x18043c1864d195e 0x180c3bd82390bfe) (w 0x1166609878d01e2 0x36606c833d08a5 0x33ca077c97f01dd 0x183c30f89570b96))) (q (q (w 0x242425984590f22 0x2fb43b645cb8f0a 0x8cc3bd848b1c52 0x30c43f786030cae) (w 0x172c0e884590f22 0x116648480f10e8e 0x1d1a245c4bd1169 0x1e3222cc459171e)) (q (w 0x10945cd45cb9b36 0x14a446a46578c1e 0x1d1a294c28f0cae 0x1d1a2e5c7870b96) (w 0x255a32bc64b09a2 0x242432b87910a52 0x1e42294c77b01e2 0x1d4c268864b14b6))))) (q (q (q (q (w 0x172c3c38529051e 0x14a63018e210ef6 0x17fc03d88751e8d 0x122c3b38ded0d9e) (w 0x17fc3bd87910c1e 0x134424486030c96 0x170c3c385290e9a 0x116448484330b96)) (q (w 0x23ec66e89088917 0x116622c877f0916 0x122e15a863708b9 0x13465d580cb08c9) (w 0x1bc0d7816b1df9 0x118423e80e1001e 0x1e4458d863908ba 0x11e430680f10472))) (q (q (w 0x155433e447d9952 0x23c2294c9b717aa 0x14a42e5c559030a 0x189c2ff877b1baa) (w 0x172c23e465781e2 0x18dc23045cb81e2 0x155400f800f01c2 0x172c2c885df0916)) (q (w 0xd6423e82b50cae 0x1d1c23c860d1952 0x116407886030ef6 0x11e4343877e803f) (w 0x11f600f84590e8e 0x1ee22aac5291ba9 0x19343e087c51daa 0x115423e885f0aaa)))) (q (q (q (w 0x183430189090866 0x11e41ac801f0bfe 0xed21acc4590e8e 0x38423043b58ae2) (w 0x7e00f877e88fb 0x364c4638b7115e1 0xc3c2b888e70ede 0x275c3fb87eb0f9e)) (q (w 0x7c7c286870c9a 0x18342ff8ca906b2 0x10cc22c874708f2 0xc5c230401f9212) (w 0x369449d435988fa 0x12cc4ae445992b2 0x2a8478488d888fb 0x3ebc2ad45cb8af6))) (q (q (w 0x177e25e861e8ab7 0xe1a301c0d50f09 0x1db2021c3570086 0xd721abc7bd0526) (w 0x11c43de415b82b6 0x11f43c6435d8f7e 0x18de632873e870f 0x18b232bc5991989)) (q (w 0x14fc0c28d2b03c2 0x1b3e48a87be8cfb 0x19243de8cdd0fb5 0x3c436788fb003e) (w 0x1774579464991f6 0x184c30645dd8aae 0x7fe2ab855d03fe 0x10e00483330085))))))) (q (q (q (q (q (q (w 0x1e430685dd0845 0x18042ab8af307ae 0x213c32443338bfe 0x7fc1998aef0016) (w 0x9542ab8af307ae 0x10c00f80f701e2 0x38b2021c5ff0c02 0x1fa43ee80d5084a)) (q (w 0xcce00f80f108aa 0x108e3f489630fb9 0x14a22aec2d70c91 0x170c294c60d0c9a) (w 0x25842ae87bb03a2 0xccc1a78369048a 0x17fc19a83530846 0x1576078801f11f6))) (q (q (w 0x170c47d82450a51 0x1f6c66e87bd03a2 0xd4c19984230aba 0x18040218335069e) (w 0xda400f80f111f6 0x18e43c840438bfe 0x115432685548667 0x9140e885c30c1a)) (q (w 0xe4c2ff836911f6 0x304c27d44238086 0x19241a9888d08ba 0xe541c985ff0c02) (w 0x23ea1cac4230086 0x108e07883950d9e 0x108c0ff86010ab9 0xe5402183930fd2)))) (q (q (q (w 0x117424583328847 0x7fc30685910f7e 0x3c42118353152a 0x10e1ca80430726) (w 0x1dfc47d891501e1 0x972021c0431e3a 0x114422783c70d5a 0x23ec1b482390a7e)) (q (w 0x7fe078801f01aa 0x12143f489870fb5 0x97602184750902 0x97406a81ff04bd) (w 0x7c07888fb0472 0x1ef449981d0803f 0x1fa43ed84b319ba 0x11d4240848511f6))) (q (q (w 0x7c2f983690086 0x7fc212878283ff 0x7e0218481003e 0x120424288dd0fb9) (w 0x258470f41ff8086 0x7c021848503fe 0x7e02184750f0a 0x10e078897111f5)) (q (w 0x20ca0ffca5b0f11 0x33f43c4425d946a 0xcce300878304bf 0xe562ff801f0f02) (w 0x1e1a211c23115c1 0x4e428d44559f0a 0xad44618b8b094e 0x3a0428d4475851e))))) (q (q (q (q (w 0x11d64ce84751ac2 0x183c23a84d710b9 0x11c447d80f10caa 0xed43e244758ec2) (w 0x24543dc87c10f76 0x23ec00f80f108ea 0x2e2c3bf40f188aa 0x190c28d82ad0272)) (q (w 0x192c2798b891ac2 0x11c447d80f10f22 0x1e1c30084550ec2 0x1e1402183950bfe) (w 0x3c635b8e8c8087 0x1e0a1cac6590f0d 0x1804710804319d2 0x1e0200fc01f0f02))) (q (q (w 0x337a021c64b1422 0x13cc22ac45d1be6 0xe4c1eb89b488eb 0xf5e5918af50c7e) (w 0x174c01e81e31911 0x121678e877e8903 0x174c2ec839f19c9 0x10e0218790873f)) (q (w 0x1352245c3071db1 0xe4c28b851f02ae 0x58c7b84393872e 0x7c3c544fb8cb2) (w 0x14a67a7824a8a2f 0x92c31085331131 0x1e24147860f049e 0x1e0424280430bfe)))) (q (q (q (w 0x1cca021c78311f6 0x10a2aac7b31c22 0x11f40e840438c02 0x15763bf80430f0e) (w 0x34044ae84b7132d 0x177630785630a46 0x7c3f080430fba 0x15744f387dd180e)) (q (w 0x1a1c0e88043003e 0x15762ff87890efe 0x37422eec5930bb9 0xa943bd4613864e) (w 0x116622c877a8c73 0x19262bd857d1d61 0x142200dc1f90035 0x2dc45d41f989ba))) (q (q (w 0x133c23485ce8cab 0xa94410877a8b9f 0x29dc69c42a58502 0x1b3e02d80fe8d5b) (w 0x3e923a9c5330879 0x2ca3b6c81717b6 0x392c69684e50576 0x183c63a885110b6)) (q (w 0x17dc703824c8fd7 0x33ec07e484f8bf2 0x114788485d8206 0x12404189690122) (w 0x217e4698d308093 0x1dea43acc3b1f59 0x13dc76f40b5816a 0x34a47214397872e)))))) (q (q (q (q (q (w 0x223617182e903ca 0x341245ac4ab0a15 0x234e18984531872 0x23662cd8a690bad) (w 0x46a46ec28718f5 0x111411e80a112de 0x1c9c334868f09c6 0x236446e86b50d72)) (q (w 0x183c4bf88d306e2 0x46e2ba83d300aa 0x34a233ccdc90cf1 0xfc41bd4727827a) (w 0x208c31748d3925a 0xaa6154877a9047 0x1dea0bac1750ef5 0xa743bd48139026))) (q (q (w 0xa8e151877a853b 0x1dea129c2530ef5 0x2fc3bd4815902a 0x2be057877a817f) (w 0x1dea055c0ab0ef5 0x5ec3bd40b98172 0xa86150877a82f7 0x1dea0c1c2450305)) (q (w 0x228c3bd425184a2 0x239e4a4877a9147 0xaaa49dc93b0ef5 0x26443bd4245848a) (w 0x250e5b6877a8557 0x1dea4a4cb9f0ef5 0x2eec3bd4837906e 0x255e629877a92ab)))) (q (q (q (w 0x1dea4accb430ef5 0x26cc3bd4963934a 0x26465e5877a92d3 0x1dea4cbcda70ef5) (w 0x54c3bd42cf859e 0x23ae475877a82a7 0x1dea190c3210ef5 0x2a243bd46d98db2)) (q (w 0x26965eb877a9337 0x1dea0c0c1810ef5 0x2264619477b9666 0x17ec12643198632) (w 0x226600a80130876 0x37f24d8c473072d 0x34cc07749b38d8e 0x183c2bd8ca319c6))) (q (q (w 0x1f5a4dac56f1612 0x183c3198817079a 0x275e51a80fe936f 0x302a4f5ce01049d) (w 0x128c59149f780ba 0xea429e41298252 0x346a1d4c5870bde 0x174c68a826f14d2)) (q (w 0x214442d8ce71946 0x3a2c3c60f1a5a 0x215c39d45ef981e 0x21dc18a85ae9423) (w 0xc562bd8ce31c0a 0x3a2d7c2cf1bf5 0x99c40a80a50096 0x2b3a025c2cf04d2))))) (q (q (q (q (w 0xa3c2944a3788de 0x2fa44cf8b2294ef 0x267e279851f16d2 0x200425e86050fc9) (w 0x29e63078a5b0c46 0x20c220fc285083d 0x13145bd483196f2 0x11a452744ef89de)) (q (w 0x116c0d2826a949f 0x16441c583810bd2 0x15e41cc8631063e 0x183c26b828f19ce) (w 0x9b429587fc834b 0x205c62582ad0af6 0xda40268405143a 0x2cc4202878c8a57))) (q (q (w 0x1804302852b100e 0x135c051800b1d5e 0x11bc55783531932 0x3e9c135440590de) (w 0x101440688031012 0x28c4f286010c0a 0x11bc5578353066a 0x15ec2c3440590de)) (q (w 0x1342b28b348a57 0x1ddc3b887730ef2 0x173c5578353080a 0x1804437860506d2) (w 0x1dca202c9e508de 0x742c387130b26 0x1dc471f84410af6 0x170c00784f5064e)))) (q (q (q (w 0x1dda2e7c369009a 0x1de2318c00f09ea 0x3c27a85cf13ca 0x11bc55c86050c62) (w 0x3d3c4b745cf8c02 0x3abc14b89e51006 0x173c3028369009a 0x18044f2880c8c63)) (q (w 0x263462546318c62 0xda40268eaf0e27 0x201e31885cf0c0a 0x18c453c88c10f19) (w 0x3c2e78eaf052e 0x18042378ab9100e 0x173c202843e8b9f 0x2cc40d2878c880b))) (q (q (w 0x135c773846f0f16 0x102c3bf879109da 0x268421f84f306a6 0x10142378eaf1932) (w 0xef42bc8dc0834b 0x3abc147800f0046 0x21bc202877f063e 0x11bc55c81a50816)) (q (w 0x59c32f851a8047 0xe2c20b8419037a 0x13b4252801d0246 0x32d419383990882) (w 0x3b9c237860109ea 0x3c01181a5080a 0x3e340d2846f1572 0x118a011cee70046)))))))) (q (q (q (q (q (q (q (w 0x59e1aa812395ee 0x69641082970ec1 0x20c443741bd8efa 0x11bc205831f02ce) (w 0x3abc01181bc82cf 0x2b9c231416782ce 0x2c9407681bd9ebe 0x20e44f943bd88de)) (q (w 0xef2202c35508de 0x6f2011c1670046 0x8c0b3846f0146 0x3c07284048047) (w 0x8c0b38cb5015a 0x8c5928e8e8047 0x1292011c46f02ce 0xe642768461014a))) (q (q (w 0x11bc0b38ee70046 0x13242618f7a8047 0x257440240238046 0x1faa0b3c8090ffa) (w 0xbc432341bd980e 0x2f6c42d42f18c7e 0x10160af83de877b 0x344a205c4f70c7d)) (q (w 0x16ec54a4419894e 0x10f44968b06887f 0x2c1a252c60f0966 0x1dda276c91f147a) (w 0x128409b45bb976a 0x18bc1d5883e8943 0xe9c2c245cf89e6 0x18c61478623163a)))) (q (q (q (w 0x181a3f5ca9b10ed 0x148c29a46078ca2 0x159c77645358ad6 0x201e76a85dc8acf) (w 0x238a0a1c14314b1 0x45a41cc1ed03e2 0x5d440e483f816a 0x18862fa86209183)) (q (w 0x18921d5c3ab09a5 0x180c3d544d3852e 0x32e43c846039c36 0x26864d18268931b) (w 0x16541a088f90899 0x137c42948f989ba 0x217e42f82e290a7 0x1b4c22780d50579))) (q (q (w 0x276467809d0856 0x1faa15ec3fb1db5 0x12dc25581c7153e 0x2c740a5825705d2) (w 0x71e307828f1186 0x225a369c4db1169 0x2ac43368ad5088e 0x16147cc87190e3a)) (q (w 0x72c2e944478c3a 0x174e14582110492 0x280c13781cd088d 0x205c61284b311de) (w 0x38146ab44478c1e 0x122c519471d90ee 0x2fc09b47eb851e 0xfe479449f380fe))))) (q (q (q (q (w 0x29e60e188d4947b 0x1742544c3f91d0d 0x35ac3444a9b87d2 0x23646378d349543) (w 0x3a42324aaf8b26 0x109c1848b5c9577 0x10e421e801902e6 0x61c3644ac98d12)) (q (w 0x61e068827104c2 0x98647180391065 0xe7621e839d1459 0xc522d3c5a71609) (w 0x24446bb86671946 0x94a516c57b0c1e 0x3e443764acf8c72 0x2bc60b5853895c3))) (q (q (w 0x203a57bcd2f1f2d 0x2c5c00080130696 0xe4436286a50dc2 0xd2e2fb8b5f084e) (w 0x2082407c61d0879 0x2f43c14b058502 0x2c5e0bd8252960f 0x34aa58dc17b001d)) (q (w 0x35c44714b2384c2 0x52c3ae4b258576 0x2cce3e2875b0fee 0x34b468682b718ed) (w 0x24442c98b9d1662 0x13941e54b358c1e 0x344a1e5c3c50b3e 0x2f3c4974b4388de)))) (q (q (q (w 0xad42a0492f903a 0x334068866296bb 0x3fc01a8c7e81a3 0x1a7435380d112ca) (w 0xc475146a78d9a 0x12cc3d446cd8576 0x2db6259878296bf 0x31625b8cd190d71)) (q (w 0xbc3d54b8187fe 0x26025c4c7ad0f52 0x8e4353498186a6 0x11cc0b18c209717) (w 0x28a651485ea9723 0x2ada5cdc06f115d 0xe4442f841f14d2 0x5341fb86d30d8e))) (q (q (w 0x3174320441f8c1e 0x217e05c8b168da7 0x1e1405c8b910f0d 0x58c4ab800e956f) (w 0x1e1455b878708e6 0x2b4e0928ad2956f 0xc12578c30f15e1 0x3232111c65b0446)) (q (w 0x3943c3816308e6 0x2b3a55bc785156e 0xa8c0c04acf816a 0x2e4646188028303) (w 0xc5a31bc7350c6d 0x69c13f810d014a 0x5d440e82fb10d6 0x18e40aa8acf162e)))))) (q (q (q (q (q (w 0x317432340a5816a 0x207422b894505ea 0x5ec0378c21162e 0x384072800f0302) (w 0x16e41b14457932e 0x16de32384650b6e 0x1cd626b8c630a15 0x266c4a282ed0b6e)) (q (w 0x69c40e82fa85db 0x1d4176825302ea 0x170422b810d00ca 0x69e7578997014a) (w 0x16f2092c4f70249 0x191c232835b06be 0x21ac10d827f024a 0x228c40e412585f6))) (q (q (w 0x94417a819284ff 0x19413f8125128a 0x2e4055800f01ca 0x4960528997034e) (w 0x117a0c9c6370a21 0x64a0d3c87d12be 0x4140d342518272 0x5d40c08253020b)) (q (w 0x1dec09c881d05d6 0x4940af825108ee 0x69e75780a50b82 0x1dec09c80b90209) (w 0xbcc369410588ee 0x5ec58b894505ee 0x4146a080e5001e 0x9443bd807b034e)))) (q (q (q (w 0x2942e0812502be 0x21f457740a59d5e 0x1ec44882e502f6 0x1cd2092c77b08ee) (w 0x10146c78ac30b82 0x3abc0528175034f 0x2adc3c280a51122 0xd8c1628bfc84a3)) (q (w 0x385459483db024e 0x25241ef8d8f0216 0x944032800f01c2 0x3abc05281250ca2) (w 0x69a085c785156e 0x1e14052810b0302 0x1f62052cab71d5e 0x252c40187e71226))) (q (q (w 0x5ec448410b9186 0x60649b8788824f 0x17040d3c7810f06 0x4944488ecf04a3) (w 0x9fe55b87851d5e 0x2d40aa88ab0219 0x49e3c2812704fe 0x1e043b08c5b0e61)) (q (w 0x1d4757812502aa 0x3abc092825084ff 0xeec09b425185ca 0xf942f483b70b1e) (w 0x5d40df82030a22 0x18e4567811d05f6 0x2ac4a482e504a2 0x1bc0328233001e))))) (q (q (q (q (w 0x2adc3c2812704fe 0x1e0c42387888407 0x5d46dd8e650f02 0xb94567811d02d6) (w 0x80c0078c631292 0x1bc0328eaf024a 0x1e1455b812700ea 0x49655b8eaf16da)) (q (w 0x18e40aa894312a9 0x13fc32e85c1016a 0x49e3058eaf094e 0x80e58b83171a81) (w 0x64e09c815f0325 0x1f9c3f189e71915 0x68c31641818302 0x49c2888c63159e))) (q (q (w 0x1e040c0821b0462 0x8c4172863718c2 0x6067578127040e 0x25ea0c9c1930609) (w 0x49c0c081930502 0x60630584ff0cba 0x80c14089691721 0x266c17281050f1a)) (q (w 0x49409381810ef6 0x1a4455b8785014a 0x4160738a00814b 0x182092cb1f0c8d) (w 0x17044b4406182be 0x49e3ee87df0fc6 0x1e340c0c9690f11 0x49c0038e350b82)))) (q (q (q (w 0x64e5b68968824f 0x5d458b892f0bdd 0x1f7c0038a1d18c2 0x15bc0c985128347) (w 0xf7c0d1878d014a 0x3abc129896302aa 0xbba0c9c0a505ca 0x49a0d1c78d02ea)) (q (w 0x2940c981a30b86 0xb94757825312c6 0x3abc09341938d22 0x68e5bf80a50d22) (w 0x941dc8423010d 0x250c0dd8955025e 0x960aa8253110e 0x940c988fb0cb9))) (q (q (w 0x31443c740258346 0x23ec75780a5010f 0x1f72012c0250347 0x4e45fb42039d5e) (w 0x205c15682fb014a 0x251c1198eaf0f06 0x943c380a50886 0x64e0c987910326)) (q (w 0x940c9816304e9 0x64e7578086804b 0x1c1728dab18c1 0x1e3c01282a3014a) (w 0x944cb82f3128a 0x2874003425191f6 0x2941728e390f1e 0x9d647d829d0546))))))) (q (q (q (q (q (q (w 0x25142d982e50cd5 0x94413a8adf0546 0x1e0a128c025053a 0x94612882759d5e) (w 0x143213fcc630f0d 0x1f9c39b85c109be 0x18e40528eaf0ed6 0x68c3c342038406)) (q (w 0x1de45c08742858b 0x80c16284b31316 0x9440d186390502 0x110c4c64203804a) (w 0x57c49d82ad0f0e 0x9440d180a50406 0xb544ea8ca48407 0xa743c682370606))) (q (q (w 0x57c1018251004a 0x25cc75785c08407 0x1e1c3c880a50c72 0x68c101827f04a2) (w 0x49a101c0250c72 0x18e40528eaf05ca 0x9410186510346 0x49e101864d0f1e)) (q (w 0xa0475785c112f5 0xb1409380250c72 0x49c4c88024824f 0x1a093cb07004b) (w 0x170441a42038ad2 0x9405e80b50f0e 0x9605281a3024e 0x2964068ec5000d)))) (q (q (q (w 0x19342ff8a490ee1 0x19345248760824f 0x36c3be41a38f36 0x25841ca40db8ec2) (w 0x944d680db81b6 0x200c29a8042846f 0x8dc3fd88090bfe 0x202a021c1a3003e)) (q (w 0x10c4d687fb1b36 0x23d406d80250346 0x1e42021c42501b6 0x7c3c581a319b2) (w 0x3004618879081b7 0x2e3c02181a301b6 0x36e219855c8087 0x1f643268a491b19))) (q (q (w 0x11e406d80250472 0x68e16b80430f0a 0x200c7b2816b19d5 0x25dc03d864d1ad2) (w 0xb5c2ff80db0346 0x10c3c28479003e 0x1eda06dc2551802 0x18320d1c7d9166e)) (q (w 0x10c3c284790c9a 0x13ec40387ac846f 0x17fc59b87b10f5e 0x36c11b81a3003e) (w 0x68e02187851802 0x276461689d1001d 0x7c0d187a701ce 0x36c021878508f2))))) (q (q (q (q (w 0x10cc16b855c8347 0x8de021878508f2 0x1de42bd84b309a5 0x220411b88030ff6) (w 0x17fc600802501ce 0x1e140d1816302aa 0x193442242378086 0x1ebc3d688070f6e)) (q (w 0x58c2ff82370f62 0x7c60080db0346 0x182c021878508f2 0x1cec0a1877081b7) (w 0x17fc40141438bfe 0x50c09581271daa 0x50e06d8ed507f2 0x1a1a0d1c6871015))) (q (q (w 0x8de021878508f2 0x1dd20a1c1430f1a 0x11e432686871492 0x11e40d180430f0a) (w 0x3a0d1c0430f0a 0x7c61689d100c2 0x22aa030c15f08f2 0x49c3bc8061168a)) (q (w 0x1e1423c81a31daa 0x57c06d83690086 0x1860128caf0286 0x88404b83d90115) (w 0x1ac0af81b9045a 0x196432687fa824f 0x202c29a88028287 0x36c2ff801f1012)))) (q (q (q (w 0x1fcc29a87f68347 0x7c0d184750fea 0x17fc06d836908f2 0x10c3c280610286) (w 0x10c3c284790d0e 0x13342088c9c8087 0x8dc1c3804280c3 0x1e1c27d878c81b7)) (q (w 0x10c06d801f0f16 0x10e3c18e21046e 0x10a06dc6050f5d 0xa5c62f40438c02) (w 0x68e0bc81a88287 0x3942318e030ef9 0x218a110ccd3001e 0x8840128821052e))) (q (q (w 0x3a110c0e5022a 0x16d41cc422d9846 0x2b143918a71075a 0x8de2d586510816) (w 0x156419a81851991 0x9462d580d50aae 0xa7674b8cad0599 0xb163208d791189)) (q (w 0xe62137c26f1555 0x39c50442cd910a 0x77e11781de85ab 0x25e2117c4731045) (w 0x79438642eb879a 0xba401982e30e4e 0xbb6146810301fa 0x15ac1fc857b14a9)))))) (q (q (q (q (q (w 0xbce2be8a5485df 0xbd6133819111cd 0x230c25684bb136d 0xbde3c38791005e) (w 0x1e143c0847700ed 0x1e245b7800719fa 0x2d475782e50f06 0x5345f387610d22)) (q (w 0x13d203bc139028a 0x3d5c250431788f6 0x20e0dd82a90106 0x1d411481750365) (w 0x216461a87828377 0xb944ac8eaf0f12 0x3d0c09c8785001e 0x6ec50480df05aa))) (q (q (w 0x3a114c74700ee 0x16ea154c76102a6 0x3abc0a9876f11f6 0x282406f8229001e) (w 0x3d0c03b81bb05aa 0x16ec13f40778e8e 0x23b4073826305ea 0x1bc190810d11f6)) (q (w 0x4e405c817b1d5e 0x3abc2dd848c82a7 0x44403d82cf11f6 0x9fa086c269021a) (w 0x444167810d08e6 0x3c06f82690156 0x4367a1813902a6 0x1dc08681410e61)))) (q (q (q (w 0x21c3c240778e8e 0x4367668076810f 0x65c40980af001d 0x9a41358a09059e) (w 0x23ec0c9410d821a 0x81400d41538f0a 0x4a41cb86470a2a 0x4c413d88e70542)) (q (w 0x13cc4f98b4316f6 0x32c200dc07f017e 0x4ba094c4f30b72 0x358409488e70096) (w 0x1fc041888f0036 0x3a4075800f017e 0x4343c38ee302a6 0x1d8409c80770296))) (q (q (w 0x146a00dc077027a 0x67c31e863b1ac2 0x380c5de855f091e 0x2fc47580b502ea) (w 0x37ec167888f1d5e 0x12e00d801f0272 0x6c02580a30b5d 0x1d8409e87468097)) (q (w 0x1e0c23f895880ef 0x3c0a0802f0e62 0x4e43b0878f0f0a 0x1dc4fc80df00ee) (w 0x12e00d801f0096 0x1dc00780bf0b5d 0x12c07380e901d6 0x2f9c3c3404b8036))))) (q (q (q (q (w 0x16ba051c04b0107 0x28e00d80a3016a 0x28c0258ea50f0d 0x1e1200dc01b113e) (w 0x28e3c1804b805e 0x11fc2448473010d 0x5040358730821b 0x45c06f8761001e)) (q (w 0x1ae09c811116a6 0x20dc06189bd04d5 0x4e4086806b017a 0x1e143d0886880d7) (w 0x2344172878f0f06 0x444239848708fe 0x1ae09c806b016a 0x1ae03580e702a5))) (q (q (w 0xaa2061cbe50f0d 0x37c0618787028a 0x1e1a086c06b01c6 0x2d4752412980d6) (w 0x4bc5c380c2825f 0x43403581390252 0x3c05780a680d7 0x2fc5d840af902a)) (q (w 0x9f405780e9001e 0x3b8c09c82d705a6 0xbdc140802f0f0a 0x1ac3a382ad09fe) (w 0x278c04840af8036 0x7dc074800f00fe 0xa040578a010402 0x13fc09c82ad05ee)))) (q (q (q (w 0xbc3c28bfb1dc6 0x2be00d806b0e8e 0x2dbc1128a2d0f19 0x2fe3c4819d03fa) (w 0x1fc05f88e71029 0x99c074800f05ca 0x1e145fd80af04d2 0x1d1c7718139005e)) (q (w 0x9d400d879100d6 0x1cb40a587388037 0x51c0a68754815f 0x1ac00d8082817f) (w 0x6e03580770d22 0x1e0a035cb6b09cd 0x16c08d40c38046 0x3fa08dc44b021b))) (q (q (w 0x1bb437c83e31506 0x2dac5a684290612 0x15d46238439087a 0x4be6b9874a8253) (w 0x22d20a0c2610df1 0x943a3414782fa 0x2be05f80ae829b 0x271a05fc0c10655)) (q (w 0x13e4536415388f6 0x67e237899e8327 0x181a0ddc4730b9d 0x193c55e41f78596) (w 0x49e004812683fb 0x3b72100c01f1549 0x15c44a042058b42 0x8a62cd8656844b))))))))) (q (q (q (q (q (q (q (q (w 0x95a131c5651789 0xd041e542578c1e 0xaa62b48d7a84eb 0x96a165c57d0b99) (w 0x15cc185425b8ada 0xb561c78926859f 0x372a0dec0070379 0x16847d142f588ee)) (q (w 0x42608481b285ef 0xc260aa8d7f1f51 0x21ea185c6510f21 0xfec1bc43218592) (w 0x159c4078d028657 0x203c519435b861e 0x9921afcaa10a66 0x187429b43878332))) (q (q (w 0xe56126824f0bf2 0x32ca1d6c1911351 0x119c01184f306ca 0xee627e84a886cb) (w 0x14441e1817d12cd 0x2bac47784ea82fb 0x10ac6a687248777 0x30ec19d806d04c6)) (q (w 0x3b4c1e4809c8797 0x1d8c603890f1406 0x183c26f8b991ada 0x20bc19d8894813b) (w 0x1aac06c8bd308a6 0xf2606a8e930dda 0x1bb421683e301fd 0x9321ecc0d51d26)))) (q (q (q (w 0x68a1edc0ff0026 0x3e7c00741a38456 0x17ec5aa422b80de 0x10ec1d1831a880b) (w 0x115e03989a28847 0x40a22fc417146d 0x163413340af815e 0x22646fc4489835e)) (q (w 0xa3471282ec891b 0x19ba247c13d05db 0x236443b44a19e1a 0x183c25b84e10a02) (w 0x1d6402187c2899b 0xd545a344d3803e 0x11dc0738113118e 0x120c30944f580f6))) (q (q (w 0x165454d44fb8012 0x25c01f80928a1b 0x19942a48964807f 0x21a04bc5f701aa) (w 0x31dc1e440878cb2 0x15f42bf82890b36 0x1e0446188ef037a 0x1df475e878d0ec2)) (q (w 0x8542be8cf88513 0x19b438086bd0982 0x194c3c845138d76 0x1b1c11f86288a2b) (w 0x2cec1e483d90166 0x1e041448761097e 0x1e340de859b0b32 0x1b2211fcebd1d26))))) (q (q (q (q (w 0x176413881c5021a 0x15f41f888d319ce 0x166c2cc860f0936 0x8a2086ce93037a) (w 0x43446188ef04e2 0x6f4749823f0256 0x1df475e878d0f02 0x196c27f82d70a2a)) (q (w 0x21c30187850866 0x1e3a043c6590f1e 0x25c4012410d8cb2 0x200a11fc0870e8e) (w 0x196c40585cb0c0a 0x9c605b847f0ca6 0x9c4144c281184d 0x1de423f84cb016e))) (q (q (w 0x1d1c0b18eb7189a 0x43432980870cb6 0x296c75a4271847e 0x11fc26580b70512) (w 0xbc3c687830ec2 0x8fc13887850513 0x21c32d874702c6 0x2ca043c77d021a)) (q (w 0x2ce46184af097e 0x3152056c0ad0221 0x37c056410d80de 0x2b40868c90815b) (w 0x17e4143824a815b 0x25fc2c38d2d061a 0x183c2c9833b10e6 0x14fc5f5878d0f02)))) (q (q (q (w 0x216c57c878c847f 0x1e0419d840884e3 0xc3632d823f10b6 0x14545f585930f0a) (w 0xc321ecc78b0cb6 0x1fbc402823f0b42 0x145432d8beb07b2 0x205c46e84a8847f)) (q (w 0xc36307897f0a8e 0x183c189811b11a5 0x25fc46e8c768237 0x3af43a3811b0c1e) (w 0x8fa1ecc7810b86 0x59411883031bf6 0x1df415683fd0e62 0xf64592836f11b2))) (q (q (w 0x1e1c363829b0efe 0x110c27189470236 0x1d1c2e18ebd0c4e 0x46e3c083d30c1e) (w 0x183c4bf88dd10ed 0x2c7402e8512847f 0x234c30f8c4b1a32 0xf4c11f857d1406)) (q (w 0x8fe2a3860f12fe 0x93c2e3801906f5 0xf8c334828f163a 0xf664bf86b50952) (w 0x34c1ec8a930619 0x8fc1c68e930792 0x21442a388171892 0x1e0430783d30236)))))) (q (q (q (q (q (w 0x170c0e98ebd0e8e 0x11fc3fc80ac8237 0xac40598f06847f 0x230c2a08b1d04ae) (w 0x183c11f877f051e 0x138c4a387830f0e 0xf4c221862710aa 0x33d4255837e8167)) (q (w 0x2194144878709be 0x1df44b88b5d0ec2 0x2cc1e9811b0b86 0x1e042e181d30236) (w 0x281413840b38f16 0x1e0419d890d0aa6 0x15a42c9853f0b86 0x6f43be411b8166))) (q (q (w 0x46c05985690b26 0x46e46e86b08167 0x39c1328b951695 0x1960328220837b) (w 0x3ae0cb80eb04c9 0x3fa0e9c28b1a41 0xc0a01bc0370076 0x220c5bc403b8592)) (q (w 0x2c54263811e8443 0x4ca08fca4f0442 0x4ce140828f1126 0xb3211fc0e71705) (w 0x29a0c9c193162a 0x178420540a7823a 0x66465f411d8bc6 0x806156820084e3)))) (q (q (q (w 0x172c4e789350179 0x38c0cb8bc6817b 0x44c0738e228513 0x2202166c2971d36) (w 0xa5c41087ad01ce 0x2df2186c0250ede 0xb244d0437f86a6 0xe0e1d58382871b)) (q (w 0x60a032c00900c9 0x6c40d782270912 0x3a6c08943ab8332 0xf4e66387288793) (w 0x442115c1990455 0x6640d840a98152 0x20604081268223 0x2982093c01910d9))) (q (q (w 0xf662bd8dc31a32 0xf1e22883c7089d 0x22021f8cbe10c31 0x168442d40df81be) (w 0x143864451856e 0x122661d83e2800b 0x20ec4288d3d1e15 0x183c29189b90c66)) (q (w 0x160c0b68536898f 0x144e302886082db 0x14560658f550c85 0x2cfc07383631c8d) (w 0x16246ad453589ee 0x13dc7238ac30082 0x34004887d0732 0xb2407540098bb6))))) (q (q (q (q (w 0x1061888826801b 0xbc2075c1d50305 0x60e1ef85b109f2 0x14de17e88c104a5) (w 0x28222a4c24503ed 0x32c4b24107820e 0x6a4007818513ea 0x17aa2abc46d19a6)) (q (w 0x1624453455d843e 0x159e20383928abf 0x15c6279832f1771 0xc8c26a853503e9) (w 0xd5443e8bc11546 0x105c2378ba700f6 0xf2a191c1570dfa 0x2c0c56383790782))) (q (q (w 0x148c2b6833b19de 0x20ec3cb82628797 0x7403e42639416 0x306c0dd8398803b) (w 0x10840408ac080fb 0x11cc31781bb06b2 0x1162040c4f3045e 0x8bc03e442182ca)) (q (w 0x11660b1830480fb 0x1ea43d8835b0f5d 0x14d60ae8c6a89ab 0x8be11789b10731) (w 0x11441d81a30ead 0x391c64f8591066a 0x13cc27787030816 0x28cc14081de808b)))) (q (q (q (w 0x162429e8307004e 0x9e3d484d502f2 0x3de20d1c1bb045d 0x231471d41bb82ba) (w 0x16ac36f82330daa 0x11fc0b180ac83bf 0x7643c9855c815b 0xc0c1618d7f03b6)) (q (w 0x7660b2841d13ba 0xe620edc3a90731 0x58c4e489cb00c2 0x6ac44d8c0480c3) (w 0x8be1198459015a 0x147c28d84c317d1 0x54e0a9871108f6 0x75c00481a10355))) (q (q (w 0x9042798ac30b16 0x17b42d98baf16c6 0x242004c4170466 0x21041038095075e) (w 0x287a048c59117e2 0x391204ac26b02ee 0x3bcc3dd41778cde 0x1ea400387aa83af)) (q (w 0x9ae0e28d448483 0x1c6a0bbca4102ed 0x1e02161c1730d42 0xb943c443af99fa) (w 0x33741d7c3af0987 0x146e69489c089df 0x1e0a24cc4970931 0x2b3419544ef89de))))))) (q (q (q (q (q (q (w 0x2e5c02e84d70196 0x46c35f455d9656 0x1d7469481e50432 0x1dfa10cc14b1a4e) (w 0x28fc21e44ef89de 0x162e344857f9242 0x31a2277c4ef0f0d 0x2d34318458d8196)) (q (w 0x1a7435286b70e3e 0x12ec0e585f902e6 0x371478d824b049e 0xa3c6ac89eb1232) (w 0x16742eb45af86b6 0x1adc33683e90416 0x93c0e581730d3a 0x89440d8f411b8a))) (q (q (w 0x16bc1478d59100a 0x16765f5828f13d6 0x17e44bf8b4d1365 0x3564125824f0bea) (w 0x311a2d7c81b13d6 0x14365a6850d0c3a 0x79c1b588f30a9d 0x33941cf85d103c6)) (q (w 0x2b24256861d1c0a 0x23742d782950a1a 0x1f0c3e28d1f1036 0x15320f3cbeb0b3a) (w 0x17e44748ce50686 0x93c25d81cb1436 0x24645198dc50496 0x1f5453b89eb1e82)))) (q (q (q (w 0x1f4c5f5828f1ab2 0x3a520f3c1e70f72 0x11cc05a8157021e 0x13cc37e87610687) (w 0xa4c3b0436b9e4a 0x13cc37e834306d6 0x130a1a1c4ef03ce 0x1ff2112c78d044a)) (q (w 0x130a1b5c2e5076a 0x94a1b5c36b1a3e 0xb9447587ff15e2 0x20143d9877517f6) (w 0xa4c1408beb06d6 0xb6c42e86b486d7 0xf8c08144c38566 0x16d643f859d8d6a))) (q (q (w 0x319c37c8ce3073d 0x16d416f8ab50a1a 0xa4414284c31482 0xb7e5f5836b0f16) (w 0x290417388e10b39 0x89416f878c85cf 0x12c0f383430e8e 0x143437c41e789de)) (q (w 0x1dfa112c4bd156a 0x79e3c1878103ce 0xa3c519848b09a9 0x3c6c161863085bf) (w 0x27ac6818919049e 0x170c0fe81c1051e 0xb7a161c4ef03ce 0xb0e14782c31042))))) (q (q (q (q (w 0x27ac6e2835f14c9 0x1e9c0fe81c11466 0x79c2e182c31042 0xbc3c2828f09de) (w 0x285479241fd89de 0x159c2b842c38eca 0x13cc0f3864f08e6 0x193c32142df89de)) (q (w 0x2e34168434389e6 0x13142058ba50b66 0x2eda168c4f30c9e 0x3b3c1d48399080e) (w 0xd8c2c6436b8c9e 0x1d1c31f85b101fa 0x6c5fd84f30c9e 0x7f40f384ef0efa))) (q (q (w 0x16c42f5439f85be 0xb7c3a343a98b1e 0xdac1d4839885bf 0x3b8c1038c6b083a) (w 0xb4417182e10272 0x13cc3278643055a 0xb8447e834285c3 0x7f40f38f250ec2)) (q (w 0xb7c1cf825509de 0xb86556839883fb 0xd0e327813918d6 0xb441a182e70f15) (w 0x190c12a84f3055a 0xa143b084f30c9e 0xb7c0fe82910526 0x1e041cf84ef03ce)))) (q (q (q (w 0x1e0c277804b018a 0x79e0f68c88818b 0x2d3a062c0c50efd 0x32b466741fd844e) (w 0x3406f80e7001e 0x1d843be82d182aa 0x1e8a16fc025195e 0x502173c2fb040e)) (q (w 0xa0417382ad0a1a 0x1e3425983f91042 0x9465788630f0e 0x1e043c582df17d6) (w 0x89c5694141818a 0x64412981b311d6 0x277c074817b13c6 0x344c88881071a))) (q (q (w 0x12cc0948a3c85bf 0x1e043c387470f1a 0x6ca0a0c1410f16 0x1d82173ca09012a) (w 0x8cc7be8025195e 0xd0e06281410ca2 0xb241908b131351 0xdae328874b0e8a)) (q (w 0x1d842ae8a5711ed 0x15b4657836b0efa 0xa0460f438d8ca2 0x19441c687b10642) (w 0xe7e1728756871b 0x2074164855f0f5d 0x296426b83e50c86 0xaaa1d4c65115b6)))))) (q (q (q (q (q (w 0xea409c8149027e 0xe343138cfd073e 0xefc0ed438d8ca2 0x21b4564878902d6) (w 0x8cc11c8bef19fa 0xe342598651072e 0x5041a1860b0922 0x3b3c0ed43a9818a)) (q (w 0x194411987570306 0x295c1554183872e 0x15b42ae84b50ec2 0xea467e81830f16) (w 0x12443288627071a 0x3140a083430c16 0x17420a0c7870f02 0x18740638ce507ca))) (q (q (w 0x143456484a7095a 0x1d9440d85af052a 0x23741ad8caf0f66 0x31e279865314e6) (w 0x32bc0638deb0ee5 0x18e46d740c797d6 0x1be20c1c65302ba 0x3ec2868c471506)) (q (w 0x17479284bd0276 0x3ee3d987330eca 0x1d2a0edcc1b05bd 0x60c0ed87b101f6) (w 0x1f45f580c70842 0x1644f640c78ca6 0x14347028ac881f7 0x1e343c581891a3e)))) (q (q (q (w 0xa1c32182ad11c6 0x76e3298821052a 0x1d6c3ac8d1f073d 0x194c03e80c703b6) (w 0x3140a084f317d6 0x8961128f2480fb 0x89452681891521 0x3c9414c8a671332)) (q (w 0x12f421e891f074a 0x89409d873c844b 0x1f43b08f451d0a 0x31c0ed81830842) (w 0x5043298beb09e6 0xdaa03ec781018a 0x269c01340c7995e 0x1f42798ac30ca6))) (q (q (w 0xb82013c0c50282 0x238c0658185008a 0x14d40dd82ad1066 0x194c3ac89710e8a) (w 0x13cc56181b90466 0x162472640458346 0x14d458787890022 0x1e2c3b0818906b6)) (q (w 0x190c1568a4111c6 0x21b40b5897111ba 0x194c0138239008a 0x13cc56180210382) (w 0x86062814100fa 0x3cc0fd801d0351 0x5d421082fd0a6e 0x9453a81830546))))) (q (q (q (q (w 0x7606282330ca6 0x2b0c00e80210f01 0x3140a084f300fa 0x281c645401d8f06) (w 0x28ba010c2fb040e 0x3bd2013c1270cea 0x11625584b70c3a 0x1e1203ec1551191)) (q (w 0x15b43e740c5800e 0x1e1400389610fea 0x740518783003a 0xde44968874803b) (w 0xcec1fc88f91486 0x3ce1468e708147 0x4ee11c8bef09d9 0x5062e183690966))) (q (q (w 0xc6a0d1c3b301f9 0x72c29981b99e2e 0x27ac1278a330976 0xda414789191b8a) (w 0xc8a0e0c77f003a 0x11bc20b851f0726 0x72e279864f16ee 0x169a0e0c1c10f05)) (q (w 0x1ec72041db8e4a 0xb020fdc48702ae 0x81e46e824b1d92 0x89656d83c30739) (w 0x3c9214cc14b14b2 0x2c6c0fa42ab8526 0x3c52072c0e501c2 0x39408980b5142a)))) (q (q (q (w 0x89216fc07b08ee 0xb7c3a5812f0296 0xaa097c7ad16be 0x11dc172823f0db2) (w 0xe743a3422580f6 0x12cc288850b0786 0x4bc11287870036 0x4be3bf81c1003a)) (q (w 0x8963a384b50ec1 0x376a16fc0150a71 0x14440be83ff0526 0x12cc4cd81390a16) (w 0xf0c5b5887685c3 0xfd42858aed0a22 0x20c2598a7f10fe 0x35bc67042e185c2))) (q (q (w 0xc6e2918bdf0032 0x70400e82e10f0d 0x2dac55842e1825e 0x144453d89210786) (w 0x45409c8a810a16 0x95403d847701ca 0x12cc14c87470966 0x11dc07284608533)) (q (w 0x1b8c0ed432380f6 0x148c5808b2f0d76 0x135c1e183230eb2 0xda4285851114f6) (w 0x189c2598a7f000e 0x39408a41db84aa 0x4e4041807b08ee 0x39614c825503b6)))))))) (q (q (q (q (q (q (q (w 0xa64072814b1461 0x7417087870966 0x3143bf812f0382 0x360c42b8dd881cb) (w 0x743a384ff1336 0x239a08ac1c101ca 0x204c1298cb113fe 0x1064312412f91d6)) (q (w 0x153a14cc55503b7 0xa44672854d0902 0x148c6718d770532 0x1ebc16189031612) (w 0x1d8214cc5c30f62 0x3264007817b025e 0xb94155829917f6 0x76a097c46f09e6))) (q (q (w 0x38443c487310af6 0x2a1a0edc46f09e6 0x1e2c3c4857b0636 0xb943b081db050a) (w 0x7408a812f0556 0x4563bf81c101ca 0x743c681cb0e8d 0x4e44948460825f)) (q (w 0x4bc3c6864f033e 0x74279846f022a 0xd5c4fe40e581ca 0x20fa08ac60b0b76) (w 0x394062412f82ae 0x3941728b6e81cb 0x252c4c340e58382 0x3943c141c18966)))) (q (q (q (w 0x6bc02781f481cb 0x72e2e0850a809f 0x55403e88ab0151 0x10da0edc47700f6) (w 0x2d7c2c541f58196 0x12cc2bf886c8533 0x1e22161c7870532 0xc6e3c682e1927e)) (q (w 0x1e1a191c93f0ead 0xb0e161831b8636 0xd0e2b489610fd9 0xd5e3fa82030fd1) (w 0x11bc0cf815d07ad 0x194c017878509e6 0x67e072801d0586 0x282404a82270211))) (q (q (w 0x11dc0738b37047e 0x5e46ee409581be 0x15e42a7853d030a 0x109c496861f19ca) (w 0xa5418385f30bee 0x70421e8987050e 0x186c39e41098966 0x12cc60f89230502)) (q (w 0xb243c687470212 0x186c1d681b08213 0x1e1a0bcc23100f2 0x162a084c0950212) (w 0x32bc3b741b18b82 0x3940cf81090362 0x12cc4914109803a 0x15a416481790e7a))))) (q (q (q (q (w 0x25604a8ebf0f1a 0x1fd404a8caf1d85 0x3943c681090ad2 0xc3204ac19f003a) (w 0x2cfc09c84d70396 0x39400e82d1166e 0xd7c30d873a8213 0x307c49089230502)) (q (w 0x5e619182c90966 0x14a41238f1b0869 0x15ec5ef8a87123e 0x5e43fa87f30a46) (w 0x32bc499877082f3 0x1e1c2e084390be6 0x1e3404a810902f2 0x3944f2819f01ca))) (q (q (w 0xd0c0628095833e 0x12c04a878d06ae 0x4261728095812a 0x11bc1eb41798636) (w 0x5e4329818309e6 0x2560728095003a 0x2540848a1d0189 0x3a9c07e40958f06)) (q (w 0x3f47048102818b 0xc0c10d8ef68213 0xa545c2417982ba 0x60e410886d11ba) (w 0x6cc0d580690341 0x1e1a0cfc23303ee 0x25400e877d0282 0x37c07382e68283)))) (q (q (q (w 0x95411980c700f6 0x7540838dca818f 0x1ec06f81b31546 0x194416483030a76) (w 0x157c56141078466 0x2b6c52c84d707ca 0x41c73087550ca2 0x31c3c28367000e)) (q (w 0xc8400e853b175e 0x194416483030272 0x3940a080950466 0xb241818139018a) (w 0x25432882330282 0x13400440c581ca 0x741b480c50096 0x39404a86510b86))) (q (q (w 0x23040cf40098f06 0x9cc328823305fa 0x5a2062c3690b86 0x16cc2f689f10836) (w 0x9432883df128a 0x2411980c50c72 0x2600e80e5012a 0x385a00eca770f11)) (q (w 0x2563bf87810fd6 0xd4c17a83290459 0x64a062c84d0336 0x31e1a9807b08ee) (w 0x1e405740e58e8e 0x68c35a40af80a2 0x61447182b305b6 0x7240b580af035e)))))) (q (q (q (q (q (w 0x3d043be882110da 0xd4c42580c701ca 0x2be00480950efe 0x38743df89610f79) (w 0x260402540af815e 0x25604a80af0012 0x1d3c3ad8ed50ead 0x396639877c815f)) (q (w 0xbea083c0950012 0xfe4640414182aa 0xa040e04193804e 0x4e451e84d70042) (w 0x12cc2ba83f90a22 0x98478681928043 0x820cdc57511c6 0x2429f819b055a))) (q (q (w 0x41c3c684b3012a 0x240a010c7870f02 0x25463989210532 0x49c353419b8012) (w 0x8e43a3843d033f 0x6c6259853f0a4e 0x248421e857b033d 0x6c419182390966)) (q (w 0x31c3c6853f0336 0x863c380090042 0x1e120cdcc730f59 0x843c3819f92c2) (w 0x142426b8f8e8043 0x1e1c36a83e50966 0x25400480210466 0x77c06380808043)))) (q (q (q (w 0x1a9a040c7470ca6 0x11941da8335091a 0xab441980cb0f1a 0x8e404087810c86) (w 0x194c0ef84f3020e 0x8402589810a7e 0x1d3a040c009012a 0x202083c75b0aea)) (q (w 0x12c0ef89811d7a 0x2404a80210ca6 0x1ee476a87c08043 0x1ffc49287708103) (w 0x2d40c040958fa2 0x15ec50b86248303 0x12cc0c0809519fa 0xfac48b83ba812b))) (q (q (w 0x21c44a68adb1502 0x110c04a80af0296 0x2bdc1a540958966 0x1ffc3838913061e) (w 0x110c63080950faa 0x82c6c440958966 0x5c434e86b70cda 0x64671862519b6)) (q (w 0x297c572857b0a5e 0x29fc3ab888b0e2e 0xfac1ce40af8966 0x12cc057814b10e2) (w 0xb9404a80c70f1a 0x25601080090a7e 0x1f14172893f0f81 0x2563c38021012a))))) (q (q (q (q (w 0x2540108a97075d 0x90204ac7870012 0x2540cf40af941a 0xb9417040958f0e) (w 0x31e3c380210f1a 0x1b5409c83e514b1 0x31c119878707be 0x2560108009012a)) (q (w 0x1e243c083b50f19 0x8400482e51302 0x2540178785012a 0x4e409a8114818f) (w 0xbc3058243058a 0x193c20885e50af2 0x2ff40ee827d04f2 0x241c2f2821f076e))) (q (q (w 0x242c1cc8411118a 0x1b7c3278f8905ca 0x8400480c70b56 0xed43a740c7812a) (w 0x4e4742875b0eae 0x207411382a3060a 0x13cc4c0864305ca 0x194c02581df0842)) (q (w 0x8404a80c7004a 0x1aea010c7830012 0x1c54694820b11ba 0x12e147814b1f26) (w 0x19a2029c33d00a5 0x2d0204ac6ab1bee 0x2b62063cf4b1956 0x1a8c0e481731b62)))) (q (q (q (w 0x19bc436882111ba 0x60a08ac97119a2 0x34ec41986ad07b2 0x5c61358a62826b) (w 0x3c3433486d10d69 0x67e0418b408303 0x17cc2168a0316ad 0xdf422784530022)) (q (w 0x9a2008c0cb115e 0x1d4c49041b181ce 0x193c5fe41c18966 0x188c0e6861e8397) (w 0x1f040128756839b 0x77e4eb86b483bb 0x11b47c58b930249 0x7de0658f54824b))) (q (q (w 0x1182092c461024a 0x1dfa0fbc64303ee 0x8b63be821b922a 0x21f211fc0211d5e) (w 0x146c5ba424799a6 0x9e60a582391616 0x19ba14cc05d0d81 0x174c16c8d9f000a)) (q (w 0xab432285911916 0x135c11c817710fe 0x1d1a0bbc14b1682 0xb0e01082a39c92) (w 0x1d3a0dec46d0379 0x8fa0cfc75b033e 0x39c43c42c38586 0x67c162c0211692))))))) (q (q (q (w 0x1d5411f82c309ae 0x342a0cfc23f058a 0x1e040a58443051e 0x67e0cf80211d5e) (w 0x52c26b8b410f01 0x67c3c342c38f1a 0x198457a419f8efe 0xb160108a4f0c16)) (q (w 0x1ec038824708c5 0x1d82123c46901ce 0x110441882d192d6 0x11a455c850b094e) (w 0x1dfc1238083063e 0x3abc1cc82c509ae 0x293c30586611836 0x1e1c010823f033e))) (w 0x21dc157877c833f 0x51c3c081e51e96 0xa3c3ae8d2905c6 0x58b)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2213848004917117214724),(3,66527433515093),(4,140203169316985),(6,1148536115432972423),(8,55314001631156014957707351),(13,100609676443681),(14,125351909400629),(15,2040039),(16,17114497145),(17,123709488275657),(18,12953264180),(19,34155991763769905492959237),(20,990910679572848773),(21,68916741666347340694462600),(23,123703179010133),(24,69822679785517),(27,4764934151),(29,9445881489759424348320),(31,7674638256168252833927),(32,247613700224278273177409437702),(33,16711688345),(34,2292169807874229059308969219538988),(35,13825794191),(36,569512871704852527901645709457),(37,4169401057655331921945),(38,8301904128510815764552),(39,1035937327917334664),(41,4169432582853260091399),(48,633898146196754211055391187097),(49,9799082121),(50,7969961830873352577159),(51,1153027619761135761),(53,12913153249393488076878),(54,2555860939762476901350322098241609),(56,959377231817392261),(59,85772108046369),(62,7969862720892540354693),(64,68916151280416604151259200),(65,123155503390753),(67,9482639881464035418294),(68,1216014784571498502),(72,2676414771986299827947284596106957898243694672),(74,14647174209519822618628),(75,3800475183379724541977),(78,38387527302857481381142553),(81,2474733777530254063821882286219289),(82,76775940166527386445865045),(83,842259452048605331),(84,972865490979594390),(85,84122639949876),(86,1013427027100229785),(87,68916667879370495026470966),(89,7379269653164534194229),(90,86321931657268),(92,84122639835188),(94,65289853261278248077926460),(95,8043753310768690602117),(97,123709488177236),(98,1040457422434017433),(99,14610330266468010762272),(100,1026930674324136021),(104,1751930493294796804),(107,698236568946338024480699547666),(108,423386198628032519),(109,117110202990646),(111,1148524020133732499),(114,140203236270134),(117,1026924629963341877),(119,302091525724938987123352444974),(120,30226466282644251840389124),(121,6752183906659486400541),(122,963870386218524806),(125,4169432575156343152645),(128,328793011515498503),(130,118209782341785),(131,8855337958877063618584),(132,1842020078498029585),(133,9371972926721147764796),(134,1013427027099984005),(135,67103352950413652806238343),(136,127005875372168),(138,36173425657616649038577295208904347911976659238916),(141,216057592004652),(142,9408924965513020973233),(143,77077101647232625978974365),(144,999920078253678749),(145,65289927296000907242143879),(146,42373807869563700703033718322045050933),(147,37936842579973),(148,299615645461923311531781070873),(150,418865005472260125),(151,8302007697010741805108),(153,544741073306273501966554865717),(154,65965495154242394463224557189533704196),(157,4132485050410734116917),(160,7121298999746992775321),(161,59380137893917),(163,53332421345312),(166,12952436760),(169,9445881507353623863456),(173,77379554481080116186423441),(179,9372026979814159990876),(182,468429893160837165),(184,311995045891603033039141576750),(186,11611185204),(187,2854842492203634170592453975385132930286272516),(188,1153045212618539165),(189,11074052148),(190,3579096242846150656032),(191,125905893654661),(192,27808430036345073612931076),(193,450390202863960068),(195,1298227737636726419469286296985607),(197,255033179546553311831286497284),(198,139654084747447),(201,18777455063629803637305957958277021702),(205,9408879932264049016886),(206,127006345191599),(207,77077876473539064499798137),(209,1787959292192882713),(210,10469433397),(211,125358554284124),(216,118210252169369),(218,14905541230836763238432),(219,220455974060076),(220,30225949719762042494427140),(221,77379554359468629979152541),(222,69521167687169557197676697),(224,55531847458853),(227,572010483352510489),(229,1148550411634614462),(230,8188035117),(231,16175128751),(232,136902150586440),(233,508942496181952557),(235,7896161332229927927872),(236,77380144799395826497880209),(237,968384433756545177),(238,1026875694917255192),(239,17531453733450004876558340),(243,4095438422831675006982),(245,30239925592079),(250,9445602248438437044277),(251,77380661294731738013425717),(252,436899747228942415),(253,1013420429359161497),(254,9445881489759759900832),(255,125352849317948),(256,9408879932265995960383),(257,544997684231725141),(258,4685941425715099918383),(259,311992325771538848582786785324),(268,4132507557412479377424),(269,12885352501),(270,1040449724912951449),(271,16174760113),(272,7969952819826344042629),(273,8892344059559652221088),(274,702645111263764535),(276,4685981962510329921594),(277,8523364136589280223366),(278,12886392885),(279,633902075796004300256049397913),(282,69521425950597087592112275),(283,1148550411634532545),(287,140200618934393),(288,7896161326732369788982),(289,9150598488138068787264),(290,103915594154037),(291,968391031363395737),(296,9408924972101499543577),(297,103365100077108),(299,69823350931503),(301,314473344080171035315707240492),(302,14646994047942407692292),(303,125350835822665),(304,34088551882759),(305,20937795382504471522075606384950853676),(309,508963937866719277),(311,69826370838587),(312,127008022913177),(313,7121267437711665987636),(314,69825901289551),(315,571990141984759834),(316,255044966942251959987462152196),(317,66498963579883003948712076),(319,123155772473377),(324,1148524020133732487),(332,277320633504121257557170995209),(333,1819524076029878325),(334,140203236188313),(336,103916399468596),(337,999917329071923224),(338,106115556941879),(340,55313042265361691200700503),(341,5704785949),(350,436900845800923153),(351,2555838655028122767142953408700441),(352,4648863265240792809516),(353,8855441568055161266201),(354,60453006032466338183028768),(357,97927160843884165281136689),(358,37222765414830631040042417282471075869),(359,544991085417013256),(360,10469777461),(362,38387527302854182846308396),(367,3837386693620959092741),(370,1876020),(373,33854018585813373099032620),(374,292763114984939545),(375,4685981958111746596937),(376,1148548761762930849),(377,4685981958661636489293),(378,968384434092408985),(379,4686022491058282971183),(388,58337423097466038848299161),(389,141303418986622),(393,572014332448677958),(394,279805884676431074228246528044),(395,1013427027636887685),(396,55531041890309),(402,1062975420436652196),(405,3837359656632313847816),(406,8449599696438547423365),(407,1148541614534877319),(408,125357748953229),(409,136904499273801),(411,95043827664779390999753114497966447920022712966561836),(422,1013428127551529143),(428,999917878961709188),(429,463926292661215285),(430,9187455935386055524416),(434,5172583969359257645680422563233926),(438,3542202751401538994252),(439,572024230469156911),(446,53332421566486),(447,69823436044575708728975496),(449,4543806986609765380815212155994248),(450,4685941425712012869679),(451,127006345191574),(456,224306412503116),(458,468429892825292836),(462,3394583760066339667993),(464,277331515718223329419927584784),(469,8523422688884007436341),(470,869298644213620893),(472,8523472967),(474,62129185661001),(476,38385756239764577105387566),(478,38387453461827544915828780),(480,468430991934496847),(482,8523489359),(483,47834259382294),(484,7969952790685863182470),(485,2555883225403340968844076329123865),(489,7969952807179208827016),(492,38085332736920228326711342),(493,238718269719232517),(496,59927410679853),(497,1787969185918369801),(504,1360499282022127567580832341248758076752191532),(507,53331481591825),(513,9445746393866841956377),(514,30226281761146573642842116),(516,468430990793498671),(521,802216581217963555740656402436),(527,572010484225024017),(529,97926681156481205154676740),(536,14757823148216879308818),(543,9372026980363044241609),(547,38387527293850282596409417),(552,69825901109295),(554,77380661330763833635692744),(555,968384433085407369),(556,9445746381770938777753),(559,8892371098751414640776),(570,77380661330765482903134408),(574,572019281861812309),(578,136904298799168),(580,14647178713120658104329),(583,35737684910105),(586,140204444491991),(588,53882311630898),(589,29017651170518961356374044),(591,1085491218744877209),(592,1824008432324231172),(593,122608030015634),(594,314470623480486995295358853164),(596,2361467000100808409132),(602,436895896790343705),(611,314468205850280762412575965228),(614,2576145825548291046007184241934380),(616,67103315980346163873636405),(617,136896043286552),(628,4649011904371877331020),(629,4649007398023202455628),(634,968384433085456537),(637,69521130793681957050974341),(638,8523259949),(649,8486511197329034125408),(650,9445881505700194476085),(651,2039910),(654,84023517546405530666336262),(658,88859885128365020432351286),(661,572019282465849445),(662,4021845122763840700453),(664,6107619413),(669,1085478024068391047),(672,572013232131653685),(673,954830197721931829),(675,8523595823),(676,9408924951216685023285),(677,314470321470447071964445335577),(683,4361245480440631997371145244827701),(685,76775645023129110087983270),(688,8892303538159263228040),(696,77077507516135194125517000),(707,572019282465882216),(722,110621398517234025747955790),(724,38085258954455229361668140),(736,116558702321757),(741,65289853238760249941073980),(750,38387564200851428122214472),(751,67077457747997),(755,38387453335714109019439118),(772,38387490413872933992087596),(780,237713202851774116047855476780),(781,869299194304897169),(784,7248248883),(789,1085491218207924381),(790,1144046262251012262),(795,1080973871396167761),(796,106115556941876),(804,802219301633189160023604404294),(810,7969952819276588228761),(817,213856219611140),(818,391858252256043033),(819,4685981960860726730799),(820,218254266122244),(822,213858904293420),(823,222652312633348),(824,3318039),(825,224851335888900),(828,1193503383168974875),(829,3252489),(830,76775645023047735891517446),(831,3318031),(832,3186967),(834,3252503),(835,136905372664001),(836,50583239565348),(837,3350807),(838,3219739),(839,3318043),(844,3318049),(845,3350817),(847,3219749),(848,3252517),(850,3350821),(853,3252519),(855,3350823),(856,216057927548972),(857,47832446869511),(858,217707194990636),(859,213861052039244),(860,222105241501740),(861,224854020571180),(865,277325772508900886745327173648),(866,216060075294796),(867,222657145061452),(868,19345063877848428137775132),(869,10773348928149529133060),(870,1819524072674353205),(871,40133852315653),(872,6174498869),(877,3252549),(878,3318085),(879,1148550411634614491),(881,3252551),(882,3318087),(884,14647120165776485146642),(885,218259904036963),(886,217709342736460),(887,224307217989731),(888,314470925711986937148620578848),(891,3318097),(893,3252585),(895,3318109),(898,3318111),(901,959377234770149510),(902,2213848004917117108228),(903,8892362091551219982469),(904,140202833862860),(905,1026890541612572701),(906,1837530776884404256),(910,25692551701192929574240300),(917,7969952794534623781000),(928,9150233644883486449689),(932,572014334059495469),(945,69825498636335),(950,38386863166017186210226220),(970,486445941139087365),(972,8523368657783106977924),(973,5839167517),(974,8855464076159304409142),(975,3689740663647176466457),(976,125357748330601),(1003,3542202753600629358668),(1013,125899786166325),(1027,38387564200851428122214485),(1032,463924093772251215),(1035,8523595838),(1036,4685945929314257789010),(1037,62128111853641),(1039,314470925601283958557255327788),(1040,4026982453),(1042,10773348928149529075716),(1044,47832447057945),(1045,572024230469492798),(1046,77077913344508114606137545),(1048,66498890031621679220957318),(1049,34088551882774),(1051,84122639843380),(1052,61026586763311),(1054,7969682573058013659200),(1057,247727118711201797),(1060,8006751703236677795904),(1061,15503769783),(1063,55531981676597),(1064,8523726942),(1065,572017632325853206),(1066,1040432127760121943),(1069,8523726910),(1071,103364361756724),(1073,106113677860892),(1074,88521223381056),(1075,7969682573058013397020),(1078,3691421732),(1079,1013427027905683604),(1080,436895898468360217),(1083,3320765255823988736044),(1084,12282151047),(1085,1153054008711561404),(1086,968384434159108228),(1087,508942495712141344),(1089,121510330744989),(1090,972890232944377992),(1092,7969952819276588228755),(1094,27203708975713964955967520),(1097,725165861937872960),(1099,69825498669118),(1100,46732801024005),(1102,1026930674324349033),(1103,15503646870),(1104,8523287566048020906046),(1106,1153054008711561376),(1108,968358042658717828),(1109,118207768879236),(1110,117659958247449),(1111,100615582834820),(1112,572010484829126688),(1113,132504104517768),(1114,53332622925856),(1115,67076719288349),(1116,508962289404616757),(1117,7969952819276588228756),(1118,14227873879),(1119,972891882211803145),(1121,8523579452),(1125,50583239622709),(1126,4685977453959947206716),(1127,33854018585810625662386222),(1130,32989040255012),(1131,178676679950412),(1132,4686022496006152257583),(1133,824228557643063383),(1134,483381),(1135,571992890495336480),(1136,468430989786751023),(1137,34088551882790),(1138,136905372737737),(1139,103915527053364),(1141,86321663098932),(1143,8523710556),(1144,571992890495377446),(1148,4169432591650964299855),(1149,2039860),(1151,105007051874342),(1152,9445602264932790042685),(1153,1080989267109191734),(1154,508960090381426720),(1156,2039892),(1157,1148550411433287887),(1158,4058752127208035762198),(1159,4685909891719534927897),(1160,67077793128493),(1162,4362526773),(1164,6174548021),(1165,572010484694786101),(1166,38386789261939053112442908),(1168,7248552021),(1173,8412616117598292582454),(1174,8187912261),(1176,1085494518219284663),(1178,8254881845),(1179,55531511914569),(1180,9371972879434899955785),(1182,4169432588350818664516),(1187,139652338819167),(1188,968358592548855860),(1190,4169401060404647960601),(1191,69825297104947),(1192,7121298993148848414770),(1193,436900846605959197),(1195,7969961801733610037300),(1197,572013781216280623),(1198,69826572492892),(1200,6510272597),(1202,30240126844950),(1203,29319845731931171823517728),(1205,6509994013),(1206,6174507061),(1207,3557179421),(1208,3691421725),(1210,628931575443754630663082508435),(1214,139644151275573),(1215,67077793030189),(1217,84122438541446),(1218,77077913358020562889908425),(1219,6510256210),(1220,864776894657568821),(1223,508960090515800137),(1225,53332622417937),(1226,4169432575156477435921),(1230,1040455223477985487),(1233,118209782145156),(1234,72543961761470703555387444),(1236,106115557081245),(1237,495453140528439334),(1238,69824693051421),(1239,9445746381770133455005),(1242,4686017992406323601461),(1243,4685905389770248912958),(1244,38387490413869084560539692),(1245,55313042265356193239851081),(1247,572019281996062758),(1249,9445602261084499345565),(1250,4685981958661636407358),(1254,968384431541952665),(1255,67077793423420),(1257,136905372737752),(1261,463922444504735766),(1264,1013431976379195542),(1267,8855473099851636269140),(1268,463918595878494230),(1269,46733271146501),(1271,1013398437112283152),(1274,972894627769270405),(1275,40134120775697),(1277,463926292795432998),(1281,67076719624269),(1284,140200014872726),(1285,544992186539229222),(1287,8892344072204908544136),(1288,8412363878087015276573),(1289,72846304040972138493051015),(1292,30226466255621554296102916),(1294,1080990369707925609),(1296,77077913344508664361976012),(1297,15973802167),(1298,140203907670199),(1299,9445881489758954578080),(1300,633898146602546530435076145214),(1301,1157565304919687264),(1305,46733808074805),(1306,1787959290313760772),(1308,1837530776884428881),(1309,3173083187703512612868),(1312,34088551653395),(1314,53332421550148),(1315,572010485097603104),(1317,106115690905654),(1319,1148536116775346377),(1320,572019281996062790),(1321,69822679752751),(1323,106113677893648),(1325,69826572492860),(1326,614090803299736137216784990368),(1328,4648867771589467684908),(1330,33853944789817235360546820),(1332,69827176046639),(1333,33853243727977340482420752),(1334,1040453574210543817),(1335,999917329072070806),(1339,62129185497141),(1340,270246217769164845),(1342,57181383303245),(1344,53332018831392),(1345,468430992672219143),(1346,468430992873758767),(1348,4464621033075992436809),(1349,3837283095438514397189),(1350,486445941273698372),(1351,3959873589),(1352,33853944789819433645621292),(1353,69825297129531),(1354,130857387614409),(1356,468430992873545735),(1358,57181383041069),(1359,69823350923296),(1360,59929088401444),(1361,108312969494662),(1363,1040449725718405270),(1364,572024229395554366),(1366,1153061708514443471),(1367,4685981958661636489263),(1368,33853944789827131569438764),(1369,1153054009718079597),(1370,40135865606151),(1373,999917328065290387),(1375,6107603012),(1377,1148550411030372524),(1380,30226540074124146104508460),(1381,1040453574143418569),(1384,132505782591689),(1386,1824027674583752780),(1387,1783495277937418316),(1388,508963939276161072),(1389,53332622876704),(1390,53332622442525),(1392,8032148676692114832385104281149508),(1393,16040583295),(1395,981902929958609095),(1396,68010268680586249578455185),(1397,7248552027),(1399,68916741666347340694356100),(1401,68916741666351189388239046),(1405,36876406930823545530884129),(1406,1144046262788169902),(1407,3837359659931050475552),(1409,468429893161033801),(1410,12684025909),(1412,6778691661),(1414,3837386691972967055367),(1415,2089231806845254059076751080964100),(1416,468430992672694351),(1417,12752183471),(1420,55531511914501),(1422,67077457584181),(1424,9445818456958974992544),(1425,252558508504491642501588156455),(1426,572024226576769071),(1427,53332622417945),(1429,436900845800595473),(1430,36875558263498165526577196),(1432,69826572509278),(1433,72543814182997471216967728),(1434,4685981958661636546625),(1436,1121520015226888349),(1438,69521536635570077278847113),(1440,508960090515644448),(1444,69521167687169556727668870),(1445,8486475169636828758150),(1446,508963389319012425),(1448,2576168109980266115307515287126060),(1449,972865490711117959),(1451,31133160660864922755940356),(1452,572019281391935567),(1453,1842020078028251140),(1454,572013232131596341),(1455,954863183070994486),(1456,4169432575156343218193),(1457,9445818463006959935664),(1458,508966138433806372),(1459,53332421566496),(1460,77380144799411771564171424),(1461,6376087637),(1463,126459139006569),(1464,1819513626642726956),(1465,53328260309014),(1474,3689610048812018343940),(1476,7896161326732369723446),(1477,3763586181239612317700),(1481,122060287959175),(1483,436889297707253777),(1484,572010484829003831),(1485,100615582834825),(1486,69826572509246),(1488,1040450275608043655),(1489,571992890830938160),(1491,972891882211819673),(1492,571992890495352854),(1497,314467601165960484968708276296),(1503,118761685434463),(1504,8892344072204908527752),(1510,140200484135007),(1512,71637267500358471861739718),(1513,423386197419933718),(1518,88859885128367218314625030),(1521,34155954870293305093595161),(1525,1080990367828877417),(1526,69825498357789),(1527,50581092057133),(1529,549493036447866899),(1530,1035875748755873814),(1531,572010484829167648),(1532,14832099388),(1533,14429905031),(1535,8486403093895547002934),(1537,5192928265382676990855906528378902),(1538,9445746381771072995481),(1539,69826371133527),(1540,106113677393948),(1544,96768634192005),(1547,9445602264932789985425),(1548,7969898751338826875028),(1554,67076719550524),(1556,544996034964398118),(1559,6752255964253524303897),(1560,4685909891720541708343),(1561,55528894382085),(1565,463918595274121235),(1566,972894628239057046),(1567,4058752127208774099017),(1568,495452590638293065),(1569,459414994439020569),(1572,51682885181459),(1573,69826236555293),(1574,9371959417022582866041),(1575,67076048461901),(1576,123709286195287),(1581,53331213131793),(1584,1080989268317249641),(1585,85771571437601),(1590,53332421533776),(1591,508963937866604583),(1593,140203236270263),(1595,38386900045993434027507756),(1596,4464566973385440542788),(1597,4027015221),(1598,29319919442335276604948512),(1599,10847144912743133528070),(1601,117662039179350),(1603,2656412220204165152772),(1604,2140065532221906542598),(1605,4169459613798484222000),(1609,53332622712861),(1610,495453140528029734),(1611,572013781216305199),(1612,999917878961954963),(1613,13490077833),(1616,38386826250011039647588405),(1617,4686022496006420889679),(1621,1783478785128718412),(1622,10268852361),(1623,5704687645),(1625,1013431976379195590),(1626,990909029500002437),(1627,391847256133115929),(1629,963883583378350217),(1633,572019281996062768),(1634,4169455102501000265774),(1638,14647264289761727758386),(1640,51682885427219),(1641,968391028141875336),(1642,7969961814378463568008),(1644,572019281996030039),(1646,53332018733109),(1651,8523710524),(1654,572019281995767863),(1657,572010485164728400),(1658,4685981954812607651913),(1659,7969952812676565639318),(1662,55531847458889),(1663,549493033964593171),(1664,572024229798355023),(1667,55531444805705),(1668,572013783632502857),(1669,3173168776439746789401),(1670,69826370871355),(1672,68010268698601747599925408),(1674,7248535643),(1676,7248240693),(1681,508967238012370989),(1683,436884902144024601),(1684,35737685041184),(1685,3763397025106856566790),(1686,549501284328996941),(1688,1819524072808636460),(1689,4686022496006420889647),(1691,3800421139085892444185),(1693,1787976884513071108),(1694,468430992672546863),(1695,10133643272),(1697,7969898772232433369169),(1700,508963938873499696),(1705,69824827506767),(1706,67076987822125),(1710,161085299392611),(1712,123709890871453),(1714,572024230267854903),(1718,69825498636350),(1722,3726535069854014488582),(1728,106115154411670),(1730,508966138500735047),(1733,328798508603850769),(1735,1148550409083920537),(1739,50582702825532),(1740,7248511027),(1742,680100174420918345),(1744,1153045212618481821),(1752,8032113996839893140672429026410520),(1755,125905893957768),(1756,106115691372721),(1762,7248289845),(1763,6815166954715201037145109479039009),(1767,50581561843748),(1770,1144046262251274438),(1772,88520954478620),(1773,88520953921552),(1776,4169459613798215688240),(1778,123705863938112),(1779,140200013987863),(1781,140202833617053),(1782,1013398437112578076),(1783,423386199433338905),(1789,15503704247),(1794,3431477246563149266988),(1797,38083524775852071021019158),(1798,20937105661722705870220209271324483606),(1800,508942496047505425),(1801,633902075796053849198806286529),(1804,132506252427473),(1815,314473646016437503046470606892),(1819,38386715538020300755558444),(1828,999917329071923353),(1829,69826370822199),(1832,40134322102289),(1833,4169459613796068098093),(1835,4685968442362645880865),(1837,9371981942711529709673),(1838,127005875183748),(1841,8412417925680926089244),(1842,1035953272043544681),(1843,2619698896935045136423),(1846,3557064723),(1847,9445818460257039810735),(1848,824241199543451680),(1849,423386197420032007),(1850,66498779238544706290983045),(1851,508963937866588197),(1854,105563317608481),(1860,436884902144081945),(1861,1040401339421220918),(1865,69825095983126),(1868,959350843269857414),(1869,117108257235078),(1870,1315106069726666765),(1872,463922444504735795),(1874,85768417058849),(1876,110621398472192531379150926),(1878,572019281995980887),(1879,1744948),(1881,17281992426353354334483322461829537862),(1882,1744996),(1883,9372026963314640625769),(1885,8855337975369738035254),(1886,131954818097257),(1888,109959283810407),(1890,9371981927318366920809),(1893,463922444504342535),(1896,1071983719270170824),(1897,69825297080375),(1904,549710361042796223809450090504),(1905,79169199546393),(1908,968380035039068307),(1911,1837521980522872908),(1917,136905372737751),(1919,35738289086512),(1921,68010268680586249578479773),(1922,51133398310982),(1926,6174711827),(1927,69521425950597087591841926),(1932,50512773408518054708769997407696289825),(1934,136904298799297),(1935,1013427027301343385),(1936,1148541614467752086),(1941,6174449693),(1943,4169401060405856100425),(1947,67625804152854),(1948,572019282062991408),(1952,4362559541),(1954,55531042054173),(1957,53331481927712),(1958,62569032400989367489888392),(1964,3557064733),(1965,35737819324452),(1967,1013430327178879126),(1971,9371905340287721914396),(1973,3557171245),(1975,123160135065756),(1977,1144019321397625006),(1978,314470926228486768960565788716),(1982,9445881489758954430617),(1983,140754200223945),(1984,38385719337267581029810204),(1986,136904298913985),(1988,1148550411634614487),(1989,999917329072046233),(1993,436884902009765913),(1994,807168341448901064183173947460),(1996,572010485164662857),(1998,1040450275608019079),(1999,118209782268051),(2000,117108525670534),(2002,38386863166017186210226230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2711946 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4c64984b902f9 0x54002829882fb 0x161f38aff1dc2 0x9e2149c9150ef9) (w 0x52c42188210506 0xa66757802084f3 0x1ecc3a580bd01b5 0xab432340bd88ce)) (q (w 0xa3c05e82d99066 0x32cc1ee8f210196 0x2f601082a30042 0x1d345a482d90f49) (w 0x32c1978beb017a 0x119c2b883dd1e42 0x67c75780211966 0x1941b140bd8042))) (q (q (w 0x112170c46d1f16 0x1d1a173c82111ba 0xb8605e802105c2 0x38465682f1022d) (w 0x19423083dd1d36 0xbc63a5846d1f16 0x1d1c010846d0249 0x2f401082e105e2)) (q (w 0x2460488646824b 0x49601082a30249 0x532170c3dd0c8d 0x1df205ec0bd024a) (w 0xf7479080cb05b2 0x67c23385711966 0x172c39d41258042 0x132c57480c1065a)))) (q (q (q (w 0x3dc03b80fc85b3 0x1dfc1478d8b05b2 0x1e343c080cb08ce 0x2f45f581251346) (w 0x15c465983d51e42 0x3abc0cf802108ce 0x25ac3b240778042 0x17419541258f5a)) (q (w 0xbc60b8824a85b3 0x25940f4823907f2 0xb9c482430397d6 0xde42ec80f91ed6) (w 0x119436b83350c92 0x8421980cb01a2 0x20ca068c02707f2 0x189c3c580d10606))) (q (q (w 0x1dc5f580bd05ae 0x1e043c6877d0f0e 0x190c0fb8a4a81a3 0x189c06884670ca6) (w 0x242068c0770042 0x1d8452b873100c6 0x1e2c1fc896b172e 0x8d478780cb0f0e)) (q (w 0x34400682c9017a 0x1fc7a6409180ee 0x2e5c398823100c6 0x2aec232800f0196) (w 0x2f44b582e10ec2 0x34403b800d0592 0x1e043c687870122 0x3413480e906ca))))) (q (q (q (q (w 0x3dc01080d10592 0x18e14c8077017a 0x1de48181430ec9 0x843a5860503b6) (w 0x3b444483988123 0x293c23481db023e 0xf643c440bd8042 0x7a43c682d70c4e)) (q (w 0x1814065883312ca 0x8c0cf80910042 0x2dcc3b040918042 0x2e4c05e80cb0122) (w 0x29bc011819f08d2 0x1dba048c0630042 0x2f404887ad12e2 0x67c2348b9314de))) (q (q (w 0x24603180210046 0x88401182d10f0d 0x293c53780911346 0x3abc010806308d2) (w 0x80441940638042 0x11b423080cb0efa 0x5f2048c02100c6 0x80469340bd828a)) (q (w 0x18c3a387a501a3 0x4040bb40ed8122 0x64a0a2c0270296 0x5de52088e304c2) (w 0x182c33081450efd 0xabc0028876828b 0x7940e181471e96 0x52c7ad8d27051e)))) (q (q (q (w 0x5160a287c51666 0x3b40a280d10f71 0x18c0108acb0e8e 0x82048c7870122) (w 0x244076cc610c0a 0x24601080631596 0x155c15682f90c85 0x144425380291066)) (q (w 0x2e84565863700ee 0x1f430284610196 0x1bc08b815f0272 0x11b403183590176) (w 0xb343b740778042 0xd64037807d00ee 0x18c010846d1742 0x3c645a040778122))) (q (q (w 0x1ac41e68d850d7e 0x34642e888390b52 0x2ee1fc857b15b2 0x16442eb81e505e1) (w 0x8e416b86270c8e 0x14fc0bb82ad07f2 0x84565878100c6 0x1df43a3878d00c6)) (q (w 0x3b43c380770122 0x1de01080631596 0xab411686530c85 0x3c84065877d1066) (w 0x318203bc02100ee 0xa8c03b40918c0a 0xf8c1bb40ed8042 0x3b40688062828b)))))) (q (q (q (q (q (w 0x18c63987870efe 0x3042e540d180ee 0x1e3414787610f12 0x1d1c3028199185e) (w 0x3c844d18c730efe 0x1dc72480d108ce 0x2b2c048802100c6 0x84757802100c6)) (q (w 0x21f44448ae680c7 0x293c2348221023e 0x1cc452b804880ef 0x8cc7be874705b2) (w 0x1192024c3350ca2 0x1df43c080490a2a 0xb440318ac30ca2 0xab441981248093))) (q (q (w 0x117406580770c86 0x1e1c024846914de 0x84031823f0ca2 0x25940c285588093) (w 0x8423684610196 0x34a415980048123 0xa3c69382e9058a 0x1d1c3bf87810296)) (q (w 0x16ac2e1877d0122 0x845658063046e 0x2592024c0490f0e 0x1247574091946a) (w 0x18145b740498042 0x3992068c0210092 0x1dca076c0210c0a 0x117403b896b1cc6)))) (q (q (q (w 0x47e01084690c0a 0x8456586050f41 0x862024c04901a2 0x110c00284eb057a) (w 0x79403185c30c4e 0x51c69482e905c6 0x39243a38f4b051e 0x392404187810042)) (q (w 0xbf2002c0490042 0x194456182c9054e 0x25ac3bf87610466 0x1e1c0248063000a) (w 0x12e407e8744800b 0xf940108e490a22 0x51e328803a81a3 0x1efc3aa82ed0edd))) (q (q (w 0x5a413f814701a2 0xe2c20d8ad1023a 0x3c03b832700e6 0x2e4c22e8c990196) (w 0x18c002846914de 0x1602480211c92 0x84289811f01d9 0x1240318a25000a)) (q (w 0x15c2002c0211d5e 0x193c2338023155a 0x8403180051f12 0x334c74c8116800b) (w 0x39c1c381bc8093 0x33dc05f88a880c7 0x1d402440bf88da 0x126236813918c6))))) (q (q (q (q (w 0xa5402280bb1d69 0x84313882111ba 0xfe428483f905ae 0x8b41b48ebd0f1a) (w 0x1e1c00284d70efa 0x22a05dc00509e6 0xfe01f8093144e 0x19441198f7d0e8d)) (q (w 0x12e4024850a8117 0x1d1c3b0846d00ca 0x1426b80210116 0x1e1a045c22d0176) (w 0xfa068c00509e6 0x19441198a57010a 0x2cac3b08731082a 0x2ec068808b12d6))) (q (q (w 0x13dc1cc84d7045a 0x1e6201fc00509f2 0x39c0cc89f51f3e 0x843a3819f08da) (w 0x3e7a045c00509e6 0x186c13d89a90322 0x18c3a340bb810a 0xda4010808b0592)) (q (w 0xb0c3bf4063807e 0x22e002806306d2 0x24c13d80471f3d 0xf94118808502b2) (w 0x3e84595850f0e7e 0x135c5a087751106 0x1427c84f70732 0x2ea023c00d0042)))) (q (q (q (w 0x1d8439888831f42 0xb2402381390292 0x844b5808b001a 0x1427c84f70732) (w 0x13cc3c38063007e 0xa745a4400d800a 0x843a38bfb008f 0x1b0a031c03f06d2)) (q (w 0x143c45a81e507ce 0x20c74482e91a52 0xe6c279877f051e 0x170c27c84f70732) (w 0x135c59580f7001a 0x13cc3c38063000a 0x26a41684063800a 0x194417e80d11626))) (q (q (w 0x3403182c90466 0x360108eaf007e 0x1d2a01fc0830e99 0x91c14940639042) (w 0x843bf87810e8e 0x1ec2b04083801a 0x32d422d8382810b 0x135c56e407180e2)) (q (w 0x11b403280bf0ed2 0x8400284f909ee 0x1c4007408b801a 0x22c18f807b19a6) (w 0x842368065017e 0x13e427b839909e6 0x1a44424071800a 0x11a445d80771f42))))))) (q (q (q (q (q (q (w 0x3404180710e9e 0x1427c84f70732 0x15ec0a140698042 0x1a43a286050eae) (w 0x8404180710f1a 0x6a40b58dce80d3 0xa5c25c80e1195a 0x11c3b48b4b0342)) (q (w 0x1947be80850a92 0x13dc1cc802108da 0x1944006800509f2 0x18a023c2370466) (w 0x5a43a28147052e 0x15841c0807900ee 0x1d3c234831f081a 0x20c0348233008e))) (q (q (w 0x13dc1cc84f30042 0x11e006800509f2 0x1dfa031c28f1311 0x195401f40699d4a) (w 0xfe034878108d2 0x11b403280bf0091 0x84023803f0e8e 0x13e427b839909e6)) (q (w 0x84757800d000a 0x11e0068780807f 0x143c1f288bf0205 0xc7c234803f09ae) (w 0x1427c84f70732 0x48a023c0470042 0x1dc45d8831081e 0x1cc4234831f099e)))) (q (q (q (w 0x4fc0a487810ec2 0x11c27c84f70732 0x340028021007e 0x1600284f30f0e) (w 0x2fb43b0400d8f22 0x24dc0e48ac8807f 0x12cc7cc86891196 0x102023c0050f22)) (q (w 0x12cc786843d126e 0x11e02387808083 0x64a024c1d31a55 0xa0c13b882b0136) (w 0x23c401c82b50c2e 0x1e0a032c2391752 0x164c0bb4047808e 0x102034ce4b0572))) (q (q (w 0x1a6c1c84041956a 0x1de073874680e3 0x242203cca8301b9 0x1d7a041c78f0966) (w 0x20c3c3408b9ece 0x24e2ff801c8107 0x1e3c0418efb0f1a 0x2ee25987508137)) (q (w 0x1f9a05fc20d0bad 0x6418e40d18966 0xa7c251813081db 0x2c0ac8e7500fe) (w 0x3b4126407f8182 0x45e1888a8a8183 0x3dd208ec33909cd 0x36e44e1411f8b36))))) (q (q (q (q (w 0x4c67c2878e8247 0x20e04d877f0106 0x186239865b00c1 0xaec0f58c6f0bcd) (w 0xa1c14a86b48137 0x51e32d81d8827f 0x1cc0d98aa31781 0x32b403e4073801e)) (q (w 0x1f605480e11156 0x69a054c2871989 0x1e3c041846b0bfe 0x59e00f816682b3) (w 0x17fc3c882ef0f11 0x20c2ff81670f1a 0x135c4c741678f1e 0x7c041864d08aa))) (q (q (w 0x5660b381590f1e 0x1eea0b3ce7d1209 0x5640b340818102 0x5663c0878d0106) (w 0x25f43e0895d0f91 0x5a6300878e82cf 0x1f9a0bec95d0f11 0x20c2ff817d1272)) (q (w 0x64e3c681690f1e 0x67e3ee89370fe5 0x11d20d0c5ff092a 0x6840c941a78c96) (w 0x5643c7808302d2 0x10c3bf41598f02 0x17fc48c80808327 0x206300878d0086)))) (q (q (q (w 0x1fdc3df88b90fe5 0x17fc02180830102 0x1e32040c1590f1e 0x69c2ff804302ce) (w 0x11e400f80830102 0x1f7a021c1590f1e 0x1e22040c7e70bba 0x2043c88443100e)) (q (w 0xda422185ff0a2e 0x3dfa040c7870c02 0x2464040877f0cb2 0x1e34021878f0106) (w 0x1dfc3268f7e8103 0x24643c780430102 0x28e417940438106 0x742040c4db15aa))) (q (q (w 0x17fc3bf85c30666 0x67a0acc78f0086 0x1a1c0e8860108e2 0x274c3df41678b86) (w 0x17fc0ac816706ba 0x1e3c02180830886 0x10c04189188087 0x8f407681448087)) (q (w 0x1bb436d896f1eb2 0xb1c0ce4083897e 0x12a2076c1990c5a 0x51627188170a8e) (w 0xa5406a82391c19 0x59e5f98b0e82b3 0x67632d8e6f0375 0x26120cfc8cf10a1)))))) (q (q (q (q (q (w 0x132c41641a18c0a 0x6a602b866e834f 0x175c324859511ad 0x120c39541bb8bb2) (w 0x197409182fe837b 0x54e32981528247 0x2422021c0430f09 0x746021878f0f36)) (q (w 0x1d60b0807507a5 0x1e0a0b0c1d10ec1 0x52c45841d182d2 0x2a441041d387f2) (w 0xbcc26d84e101de 0x183c64b83f90ad6 0xdf45ab40a99662 0x8e406a890f07b6))) (q (q (w 0x1d1a077c4df1892 0x7663c781938326 0x22f20bcc65902f1 0x5a63c3804302d2) (w 0x36841568cb70f61 0x134c3e1865902f2 0x34dc3be4179803e 0x1e3c0b0816902f2)) (q (w 0x1dfa021c1d10086 0x5840b480431672 0x10e3c081d90f1e 0x10c0b484850f1d) (w 0x10c049878e8087 0x152c5e940438f1a 0x1e22049c4df10a6 0x1e0400f878b06b6)))) (q (q (q (w 0x17fc0e8816911ca 0x3aca021c78f0086 0x137403641618a02 0x371c284406d89b2) (w 0xaec5c241698a16 0x14cc3748ae082f3 0x183c25b84ab0a5a 0x235411c88c319ce)) (q (w 0x9c034817883a3 0x72475e878d02ee 0x10c11c8369049a 0x242034c7870f22) (w 0x2c9409f80919a56 0x30cc0e4860f050e 0x5e611c8ab5049a 0x79464541d980d2))) (q (q (w 0xfe40bb81711072 0x1a42b981d91016 0x24435a41718086 0x5c40bc87fa8123) (w 0x20e404d406980d2 0x328c363409b8472 0x15ec35c84b70956 0x5c6307828712ba)) (q (w 0x1a641080690e8d 0x79415781010121 0xba446a82e30386 0x294c59141779086) (w 0x52c15a88f111be 0x40443f80908387 0xa2c14181c31016 0x5de0a5884302ee))))) (q (q (q (q (w 0x5de0bb8b5d0ff5 0x23c404d82610091 0x1d7c1fc82b500ca 0x5dc083875b0eaa) (w 0x126021836900d2 0x322a032c0a90f19 0x10c2b6883911c2 0x196032879080d3)) (q (w 0x18745b081290181 0x161c0a88d2d0af6 0x68c4b8860f1662 0x1a6435a86db1042) (w 0xe142c98e4b0d72 0x26e02182390ada 0x26a054c1c51ca5 0x164c41080a919da))) (q (q (w 0x15b403287f70ff6 0x5ca032c0430092 0x5ca054c8d514b6 0x9c11c824d02e2) (w 0x2cc2060c6b50d42 0x30405440818102 0x348c35a86a1004e 0x164c0348e4b07f2)) (q (w 0x1943ad87550ebe 0x12602180490ada 0x3fc1bc803701b9 0x8f44a783e309be) (w 0x12a434283f90496 0x2362032cc7b0d6a 0x1a61fc8065126a 0x2a63b98a230ec9)))) (q (q (q (w 0x39dc12485f512fd 0xde2034c3f900d2 0x3e52060c055006e 0x1b8c44b8d6d165a) (w 0x183c143813f0952 0x1a4135859b0b32 0x2364254410787f2 0x41c137860f10b6)) (q (w 0x1e341fc806904d6 0x63475d40698092 0x124034836917d6 0xe8c7ca40698086) (w 0x6d437884e10dca 0xfe44a681d31682 0x1e32083c78d0296 0x10c03481070aea))) (q (q (w 0x1541bc40698f22 0x2abc0324107867e 0x15b41fc85931a46 0x12a45ce40658086) (w 0x2abc691806504de 0x10c2b683f90b26 0xe9c37840658f1a 0x164c4a68b411512)) (q (w 0x1943c6814b0086 0x1e1c02480690f22 0x1445640498e8e 0x2082032c0430092) (w 0x1e143be806982b2 0x1431380650296 0x1e12032c0430092 0x1dfa094c043000a)))))))) (q (q (q (q (q (q (q (w 0x4a4025878b18e6 0x1963c680650092 0x2fbc35a8a6104b9 0x3cda0acc2390da2) (w 0x122405180c701f2 0xfe45f1837909b2 0x1e3419d80430ada 0x19402480050f0a)) (q (w 0x37436740498086 0x1243c340658006 0x10ac4bf83f08093 0x19944ed8f37169a) (w 0x15d406a8cb7012e 0x27a2051c33b0086 0x276a0bbc5fb1bce 0x20a0dac33b1806))) (q (q (w 0x1d1a041cf2b095e 0x36c42ec40498092 0x32ac3688bef0afa 0x53c02981150a06) (w 0x9c4b881350d2e 0x3cba029c3f90472 0x2a745b841158956 0x3c436d8a850596)) (q (w 0x5437686c70376 0xa5c685401586f2 0x2c9446e809081e3 0x183c4bf81011086) (w 0x1cc4264807e8203 0x2641cc800f0ec2 0x28ec4f08f5f1f3a 0x3f402a805b0196)))) (q (q (q (w 0x119c4ce8e510206 0x2a426b8f0280ff 0x23642df885107ca 0x26630781e10b36) (w 0x3c4080807f0f15 0x56c398407f8f22 0x119c07887610996 0x1dfc32f828f1c22)) (q (w 0x1fe021860b00fe 0x1a6409380fb02a1 0x237455a86b90122 0x2c9401889710aea) (w 0x1e44054c0430c1e 0x35243eb40f189fe 0x8a4254885114d2 0x23742be84af136e))) (q (q (w 0x6ee3078c4b1e56 0x135c4ca83351965 0x12a434c881702a2 0x23742ba84ff0d72) (w 0x183c4bf81bb0132 0x267409c80430aea 0x13fc03f80f10f16 0x24204cc79108ce)) (q (w 0x3c64108ab5052a 0x1d84253815b1dc5 0x4f432f87911186 0x182c04c82d7051e) (w 0x1e1403f84670086 0x2665ae80a880ff 0x10a40b98d5d0bf9 0x16c51d823d1cda))))) (q (q (q (q (w 0xed407e810300aa 0x4043c1860f12fe 0x1eda054c04900fe 0x40c02d8b8b031a) (w 0x2a440487e7076a 0x602054c04900fe 0x236406083b11c0a 0x15d41fe8995022e)) (q (w 0x10c46e860f12fe 0x3ce41b688508183 0x1a5408d8a690b36 0x15d440d80c102a2) (w 0x1e0c021860f12fe 0x25fc04c85750376 0x2a403f80430c1e 0x1e0a04cc04909fe))) (q (q (w 0xb741588f390e3a 0xa3c2a08afb04ae 0x15d4307897f0132 0x2a4021804900fe) (w 0x5441f480708133 0x49c07d8117157e 0x1fac0c687b71716 0x206c65783b51006)) (q (w 0x2a404c88090fce 0x12403f857509fe 0x23740ef40718086 0x31ec5c2824e80ff) (w 0x271430a811c8133 0x2a62c982b51aca 0x3062a68e670a9d 0x17c412582db1055)))) (q (q (q (w 0x395c05480c10bf2 0x343435c87050aea 0x1022054c5930086 0x26c2548aaf06e2) (w 0x23740818d0b051e 0x183c4bf8b9d0aea 0x1940b940fb8086 0x1a4c34f868100cb)) (q (w 0xcfc0a8824d0d2a 0x34f420483fd0bf2 0x26c25481bb155e 0x15ec307897f173a) (w 0x15d407d85930b0e 0x2a204dc04311ba 0x3ec307897f08a2 0x26e27f87910136))) (q (q (w 0x2a614a893512fd 0x4a4038809b0091 0x82c2e480c080e3 0x26e2fc82071dfe) (w 0xda402180b30f21 0x13f420484a881f7 0x1c2080c8dd173a 0x27dc39940fb81f6)) (q (w 0x27dc39e41178eca 0x45c639811d8ee6 0x8c401d877c822f 0x1c4621811702ca) (w 0x37ac02480fb0ca6 0x92a08bc0fb0092 0x37143bf41298c42 0x45c30287890af6)))))) (q (q (q (q (q (w 0x45e02180fb0042 0x37ac0bb896f0e5d 0x1df209ec2d70e66 0x13fc03881170146) (w 0x594118803b0092 0x28c07d8653027a 0xcec4ca804909fe 0x10c2ba8071022e)) (q (w 0x17e45a6849a8077 0x2464125857d1e0a 0xcec2ba80071b8a 0x20a051c28f0086) (w 0x4a42fc857b169a 0xcec2ba800712de 0x28c3b340838086 0x1dfa041c0630106))) (q (q (w 0x20c09584ff0146 0x1c402484ff0076 0x216a01dc78d022e 0x13f44dc88770812) (w 0x15b413a8d090626 0x12602188dd0676 0xdda01dc03b0e8d 0x4c2fe8c7f0892)) (q (w 0x60c3758001024e 0x4fc355886d0472 0x11c3ed40719042 0x40a041c0430fba) (w 0x10a02ec05d0292 0x3ee3c280a3801a 0x3aa208bc9310efd 0x4f63748431071e)))) (q (q (q (w 0x17f409e800301e1 0xa1c09f81b70dd6 0x8e408d87211042 0x3c63078b250062) (w 0x15cc066817903a1 0xf142d240cd8086 0x46e189837915aa 0x46a078c43301e1)) (q (w 0x1aec02a803d0e4a 0x259415c86cd1a56 0x3c42b980cd1066 0x10c59280310866) (w 0x104436403d8c1e 0xc41b4803d0106 0xf601d85c30f0e 0x10614a858319cd))) (q (q (w 0x1e1201ec03d0ef9 0x1e1c0e3878b022e 0x23fa01ec03b007a 0x2ad4041c3011a56) (w 0x20a066c2a511ba 0x302446e8ab50502 0x1d9c410865b0466 0xc44b884ff0076)) (q (w 0x332041c60f164a 0x2c94018865b0466 0x20c6f2877f0c1e 0x20e01d803d16ba) (w 0x196c2f68ae30339 0x20e041877c819b 0x18ac49881470239 0xec3c2877f0466))))) (q (q (q (q (w 0x34fa01ec083007a 0x1ad411e826d07c6 0xab415884fd0496 0x95c3c581990a82) (w 0xdc1bb40f1851e 0x14cc1f185731aea 0x93c35a8a91047a 0xe9c12b84fd0496)) (q (w 0xa3c461860f163a 0x3c401e41178086 0x310c3be403d8106 0xbac40b4083807a) (w 0x13f446e84a910b6 0xf446d878681e3 0x3d643b0403d8106 0x4740cc81ab02d6))) (q (q (w 0x1dfc119862b028e 0xf601d8083007a 0x170c2a082b1022d 0x1e1201ec03b007a) (w 0xf407d4083801a 0xf601e87908237 0x16ac1288a230ef9 0x46c01d878b007a)) (q (w 0x17f421784c6807b 0x62c0c185231606 0xe14018860f0d9e 0x46e02182390ada) (w 0xfbc2838a9111dd 0x3e40938c3306f6 0x1ad40d1811b146a 0xc411c856d070a)))) (q (q (q (w 0x126208ec043151e 0x345447788510a8a 0xce41f986c71522 0x49c619837706f6) (w 0x68c51a80f902a2 0x1ae435a811b0d32 0x8e42b6838511ba 0x3e602189710062)) (q (w 0x295c01f411b823a 0x16040838064807f 0x182456a88ef07de 0x19c4350885b102e) (w 0x15b435c86b50952 0x19602184fd11ba 0x19c41f1807901fd 0x17e417b86b90d6a))) (q (q (w 0x10c2b68e6d049a 0x17e4156895080f3 0x1942d082f710b6 0x183c2b6803f00f2) (w 0xec2e1811b0466 0xf427e88dd00ba 0x3e201fc7870086 0x28a202ec4ff0b86)) (q (w 0x124c68a85791c32 0x205c382859f09ce 0x183c25486b910b6 0x3024480406589fe) (w 0x34f42fc896f0496 0x1942d0885b055a 0x13f446e865b09fe 0x17411980430ada))))))) (q (q (q (q (q (q (w 0xfe01e803b007e 0x205c382859f00d5 0x17625486b910b6 0x2c8201fc03f0efd) (w 0x3ea032c65b02ba 0x237408b403f807e 0x3ec01d85c3007e 0x1b7402a8412807f)) (q (w 0x15634e86a30cc6 0x15444f4803903cd 0x9342fc85fb187e 0x10c19d856d02e6) (w 0x1b3c0e4818a8073 0x30ec06a886d1042 0x79c2a8406b91ba 0x93414a85f9187e))) (q (q (w 0x16c1bb8019049e 0x237419d856d0002 0xf84094405b8086 0x15401c8079852a) (w 0x237403583cb00b6 0x30ec2b680070676 0xfc02485c30086 0xe63a3803d0076)) (q (w 0xee41081c910d9 0xf61458a791745 0xb3c27284df0c31 0x25435980d904c2) (w 0x1c40b786b505aa 0x2c9443688dd1042 0xcda01fc0430c1e 0x183c5488c770ae6)))) (q (q (q (w 0x9d412d83bc80ab 0x15b4684833b0626 0x584750405b8086 0x1c19d896d0496) (w 0xdca035c0430ada 0x1c61f784b71b2e 0x95c15883a700a9 0x1564668ce71186)) (q (w 0x1e9c3d88a950f55 0x147207cca2301b3 0x5cc11e80010026 0x1e2a083c24f0496) (w 0xf6a06cc0d91446 0x28e42ec411781ba 0x171c2e4808e8237 0x3f40198102823b))) (q (q (w 0x2fe1ff80be828f 0x17a0adc00301b9 0x141433d8103028e 0xc08b416195ae) (w 0x1ee449887a6822f 0x1efc49887ac82cb 0x12c4281881e82ef 0x210c522843b087a)) (q (w 0x1e0c0bccb8b024e 0x61426b88a08303 0x62e15a88f109a2 0x3fc028837f0ef9) (w 0x14655380cb08d2 0x63620288250499 0x1b74250809f0845 0x63434e86a30cc6))))) (q (q (q (q (w 0x2f742cf8346813f 0x1aa435c86e50182 0xd450540c18d62 0x30454c803701fe) (w 0x51c06781a88183 0x27a0c6c0fd0206 0x3f408188990066 0x21442e388ee813f)) (q (w 0x1ba421884ab18da 0x5cc37580030bfa 0x4fc0db81710d42 0x21b411c84fd11ba) (w 0x6763078b251042 0x1fc51a803512c9 0x208409f88dd0122 0x30cc09e8ccc806b))) (q (q (w 0x67439080350006 0x237409f86b1036e 0x2c94410823909fa 0x2a9c3c540918c1e) (w 0xf6c61980cb1906 0x2c9411c84fd006a 0x5c40bc419d8c1e 0x2c9441084fd0122)) (q (w 0x13f404884a50c1e 0x30cc0c085768123 0x4fc01a86fb0122 0x8e44108b25033a) (w 0x24627e80390c1e 0x1e2c028c0510f09 0x24601c87810122 0x225c11484cd11dd)))) (q (q (q (w 0x56a0b8c85b102e 0x5840a380fd0d0a 0x214405f850515ae 0x12a42cd88d91a5a) (w 0x13f446e860f02e2 0x29942708b58817f 0x70449680191432 0x24845508427087a)) (q (w 0x2443c189870966 0x66307803909fa 0x11a4553845706fd 0x1e043c587850efa) (w 0x23741dc40918072 0x137c3b1881702b7 0x660e380191886 0x1dfa0b0c0430106))) (q (q (w 0x1e2c621879101ca 0x1f9a072c01902c2 0x28943c641718042 0x1e443be804b02f3) (w 0x5840728c430f16 0x17c03f40198032 0x12e2918c33161a 0x1fe02185690101)) (q (w 0x8e44ad85650095 0x1e0a025c0430062 0x12c040c7890c0a 0x68c03f8149094a) (w 0x1ad435d86b90cee 0xc411c895b0cda 0x12e0218083151e 0x12c0218569017d)))))) (q (q (q (q (q (w 0x148c17b80c080ff 0x181429f878916de 0x12c02184fd11ba 0x12e01c80190c1e) (w 0x10f4213892d1561 0x12cc4908aa10382 0x13f403f8783130e 0x12c3078d010072)) (q (w 0x12e02180830032 0x71c03fc8dd0581 0x3e4c694827903ca 0x12c147814b1a4e) (w 0x3bc0ad404b8032 0x137c0e388171406 0x20a205fc60f0ec6 0xf6c15f81590a06))) (q (q (w 0x3544b281890472 0x78c6f040c1817e 0x165c225854f0a16 0xa542fc86bb17ba) (w 0x2d6c009824f049a 0x3f408181470d5e 0x10c46e85690e2a 0x3be25b8eee81cb)) (q (w 0x184424e8c490231 0x46a08cc4d90856 0x8540778119198a 0x1ae4336868f0d7a) (w 0x3254125411b8d76 0x15a4283804518de 0x1162cb804311ba 0x1d9c397823114b9)))) (q (q (q (w 0x496021860b024a 0x1dfc525861b0e61 0x25b414080bf0292 0x23740a4811b008a) (w 0x3944b5856911f2 0xa0409280430182 0x13fc08d804512da 0x15a447c85c312d6)) (q (w 0x52409c804311ba 0x6402580c101ca 0xf0428740458152 0x17e45ee40a989ba) (w 0x4c287824d0896 0x4245ad86f30802 0x12ac07786b70d5e 0x3f40698103096e))) (q (q (w 0x366412640e58152 0x15e02b80130742 0x2d6c64383f70721 0x1364225826300ae) (w 0x2a4072850b0a22 0x34c08188dd017e 0x15e02180fd019e 0x15c054c5651d69)) (q (w 0x3044b080bf02e2 0x5bc1ca40578086 0x39607786731d6a 0x1aa42a685a30d61) (w 0xd0440885250bee 0x140c7658c4901ca 0x3044b080bf02e2 0x10c03c805711ba))))) (q (q (q (q (w 0x3960b782de8183 0x17c11e86790141 0x111407f80e5190e 0x17e1a284d90896) (w 0x100408c868d0de9 0x17c2848a7d14d6 0x237405f896b04c6 0x7e202fc04300f2)) (q (w 0x3ad4291805f1622 0x258405f81710182 0x10c03c80570292 0x258405f81710152) (w 0x12c01c80450086 0x79403f40458032 0x349c7c98d2904f2 0x2fc022828f0296))) (q (q (w 0x6ea00cc0190096 0x38143c1404592e2 0xd659280348097 0x1e0202bc0790c1e) (w 0x14601c878b00a2 0x1e430788430069 0x28ec11e8cfe806b 0x1e0c04f8899109e)) (q (w 0x40c019803500a2 0xe4041860f01fa 0x16fc06c40338086 0x56c3eb81e1077e) (w 0x15f4257885b10a2 0x11467388c30b8a 0x1e4313829712e2 0xd62e180430106)))) (q (q (q (w 0x2144044811d11dd 0x1ba4218838f092e 0x63c2fe815111c6 0x1bbc33f86990d56) (w 0xc0008013002e 0x1aec35c86b5036e 0x21b459280571866 0x237403c860f0472)) (q (w 0x20c2198091008b 0x6401980350086 0x10fc3c240518072 0x32841df87810f16) (w 0x15c0938045087a 0x10c04186271042 0x2a82022c0350b86 0xf142ea808f1d3a))) (q (q (w 0x21440f78b6b09ce 0x29a42cd836f02a2 0x1a7c35887090d2e 0x374341868b0d0a) (w 0x418c889901fe 0x237403c860f0006 0x1fe4da804280bf 0xefc0f085bf01f1)) (q (w 0x216c42887d702b6 0x189c256811f0976 0x10c04188dd00f2 0x6e2044c5c30f16) (w 0x23bc344843d0afa 0x1e0c02f807f0112 0x1e401a8051008a 0x10c01c80190106))))))))) (q (q (q (q (q (q (q (q (w 0x1a9408340358066 0x161438c871f0d02 0x1f340b287d2808b 0x5dc20b8d1080a3) (w 0x7c442884d700a2 0xe9c25384af136e 0x25c467388c301e2 0x1e343c58083052e)) (q (w 0x214202fc0430f0a 0xf1404783cf07a2 0x85c09e813b1942 0x1a6435e85fd02a2) (w 0x4c00b87250dde 0x1ad433681b70006 0x15c61986bb0d72 0x8e4410886d164a))) (q (q (w 0x20c46e80790c1e 0xe09c805f0086 0x105c3bf82330199 0xc3b0805102ee) (w 0x1e343c5878500be 0x20c0198139006a 0xe02180390032 0xd1a00bc0c30f09)) (q (w 0x1b9412c85530762 0x60c366800107b6 0x5ca000c23912b6 0x93434f868b022e) (w 0xd1c2fc86e10dce 0x56c1d880371a7a 0x2e7403c80010202 0x15a42c985870af6)))) (q (q (q (w 0x602180830086 0x12fc0228565098d 0x25c44618ce7095e 0x10c46e8079052e) (w 0x1f2c03287688067 0xd63c380c30f72 0x1dfc119865b0601 0x26dc09c82ad0f0e)) (q (w 0xa0425684bb0346 0x256c410813b0d6a 0xd446e80790472 0x43c687850066) (w 0x1e941a68d60806f 0x2da428c865b0ece 0x1e1c3c0841708de 0x135c614809f0272))) (q (q (w 0x168442d885103d2 0xcc01a803700ba 0x10c3c2807911ba 0x10c04180010f1a) (w 0x600c80390006 0x1ff2001c0b30085 0xce06d8325070e 0xcc3f083871711)) (q (w 0x5cc00980ff0196 0x2d4437682ad0d42 0x354c2bc816b0c1e 0x339c52d85fb097e) (w 0xa5c4b78f591186 0x237462181450886 0x4e021802f00f2 0x3fc06980cf0cd1))))) (q (q (q (q (w 0x176410a818d011a 0x1ad43368a7d0d7a 0x328c699849b0d72 0x15ec2b7895d0f2a) (w 0x183c02188dd00f2 0x237462181450102 0x4c021802f00f2 0x1fea001c7870006)) (q (w 0x4e3fa87bf0336 0x1ee43ec8c730f4d 0x31cc40140338fa6 0x15ec19280db0ffa) (w 0x3d64094816b0af2 0x54c3c84035852e 0x1dfc01a80379812 0x4c01781710066))) (q (q (w 0xe0218c430006 0x4e3dc804d0f4d 0xce3bf804d0ef9 0x10c62180358f0e) (w 0x400c80390006 0xae41ed81668007 0x35404b8c970062 0x1163078239196e)) (q (w 0x112c2fc83db0d95 0x1a8435d81011a7a 0x15ec376839111ba 0x2cc44bf85871a5a) (w 0x15a45ce8ead0b26 0x11402182750c1e 0x24b42c08a8c809b 0x114026803480a3)))) (q (q (q (w 0x13a422740358086 0x12bc25f8de7078e 0x1164b78f2b0bf6 0x240a026c7d90f4e) (w 0x1341928803008a 0x4a40b585790af6 0x1362e182971eb2 0x1ee43ec8deb0ed1)) (q (w 0x15c01b877e80af 0x80c0b88787009a 0xde01a80690086 0xcc3fd80450f59) (w 0x28ac45240458086 0x1efc3fd8a4b1812 0xdc3c680450066 0xc01a80690086))) (q (q (w 0x600c80390002 0xd22001c57b1895 0x10ac749844d01a6 0x262019c38f09c6) (w 0x1bfc01984c113d6 0x25fc3cf857d0dca 0x230c52d8ce70536 0xd6147860f04ae)) (q (w 0x15ec0b583250f11 0xa3c6e2824f0af2 0x1e04021802f02e2 0x2cd201ac0350f0e) (w 0x92a01bc0430ad2 0x37147a080790136 0xdc0218569051e 0x130201ac915006a)))))) (q (q (q (q (q (w 0x1aec37387010066 0x95c0178f4100f2 0xa3c4618ce7074e 0xce3c3848f0086) (w 0x1df43c581790f21 0x32dc15681ca806f 0xdc3c587910f1a 0x401a80330f0e)) (q (w 0x1c32019c0390032 0x5bc43b84e31d96 0x3d0403c824f1522 0x339c1d3827508a2) (w 0xde01a828f1186 0x132c3c88a21034d 0x1e343b0886f08f6 0x87c26b8120808b))) (q (q (w 0xd440d6844d0732 0x15841c48197066a 0x2c420b8c9b001e 0x1d8423d83170f1a) (w 0x123c3c080450efa 0x93c25385fb02d6 0x5c448a89190496 0x1e1c021828f005e)) (q (w 0x6401a8033006e 0x1e02019c0390002 0x95c04c4035802e 0x3714519824f0a66) (w 0xd414789eb00f2 0x1e1c00080390066 0x601980fb0032 0x1d1a00cc0210f21)))) (q (q (q (w 0x284c38540018002 0xce23d8c9b1782 0x1c01ac4251031 0x38c3878360806f) (w 0x1e1c3f7889f115e 0x288c425827107ba 0x3dcc22c40398002 0x116119865b180a)) (q (w 0x73c0228b5d0efd 0x1360008043000a 0x19f42ac85911c95 0xf44788261030a) (w 0x3ac117403d856a 0x8cc32d810d08b2 0x17603d845e80af 0x41388b5d0ef9))) (q (q (w 0x1162032c0a300bf 0x8cc32d8045048a 0x9c4021800500c2 0x1943bf80458002) (w 0x1863c587850f1a 0x1961d883c518f1 0x7fa030c0610f0d 0x9c40004069851e)) (q (w 0x1a403040798efa 0x206389876080ff 0x2040ab807d0efd 0x1e1403f800108e6) (w 0x1e1c3c280a300c2 0x1f1402687a480c3 0x134022878c809b 0x1e14030803900be))))) (q (q (q (q (w 0x1e14002878b0f22 0xf403c40398086 0x1e0a002c043000a 0x1f4000403d935a) (w 0xf4026c761008b 0x4239877f02c6 0x170c0308605000a 0x28c3c587850072)) (q (w 0x2002c7870f0a 0xcc005877d1cba 0x1e9c02080548017 0x15041568dfb0f5e) (w 0x143c3828f0016 0xbc3c1878d0086 0x2e02180050f0e 0x224c014806317f1))) (q (q (w 0x22bc03783d3035e 0x11fc0cc889f015a 0x1e92014c0010f0e 0x189c3c3802900ae) (w 0x2b43e240298002 0x43c380290f66 0x227c5cd88b28053 0x1f8c5c482430332)) (q (w 0x110c305800b0052 0x140008787005e 0x127c3bf400b8086 0x1e8402140298002) (w 0xc401f87b88067 0x201cc00b000a 0xcc01c403d80ae 0x1e1c5ae803d0052)))) (q (q (q (w 0x1e0c3c6800b0c4e 0x10c0028787005e 0x4056877e8017 0x1d82019c77d0053) (w 0x58c001807b037a 0x1e1c3bf87890166 0x10c03480050002 0x1e1c01787830016)) (q (w 0x1e42001c043000a 0x1e42005c001053a 0x2141a783990dbe 0x5c423f807b141e) (w 0xe60218001005e 0x1e442d5890b1da1 0x1e1c00184430072 0x7600e878d000a))) (q (q (w 0x10c01781710066 0xe600287870006 0x4ca01ec16302a5 0x132c67b8b5301ea) (w 0x58c14b87790116 0x110c07b87c91042 0xbc0b8825508fe 0xfe00087870086)) (q (w 0x43c3803d0efd 0x2dc1988136807b 0x18c6f684cb1e3e 0x44108281052e) (w 0x58c0fe845880ab 0xf402a8b050ca6 0x5c400e8039007e 0x43c3802f0006))))))) (q (q (q (q (q (q (w 0x1eca001c043000a 0x200ec0430166 0x25c43b34039987a 0xa01ec001016e) (w 0x1e1c01787830c0a 0x682001c043000a 0x1623f80850e22 0x1df2001c0030f15)) (q (w 0x8ac089403f843a 0x2e8474d877d01ce 0x156000878508da 0xc745800b0ef9) (w 0x2e48a80550a7e 0x1563c2846d0089 0xfe40298135018d 0xc00080f70aea))) (q (q (w 0x15d401340538086 0x14e021800300a6 0xc1202bc00b0efd 0x1e0202fc2330616) (w 0x218c02f878d00a6 0x3ec410828112e2 0x402b853f0016 0x382c065886680bf)) (q (w 0x6f2030c2390002 0xa54030406982aa 0x1ec24189711042 0x17e005805f0002) (w 0x1e42030c1230f6d 0x17c02b877d18e6 0xdd41d880ee80bf 0x53c1fd805919e6)))) (q (q (q (w 0x1aec00080f718fa 0xc43b186b90d32 0x16609384df1da6 0x1644248c190f71) (w 0x219404a8bd30196 0x1d9c410813f1a56 0xf44b887630062 0x8e473984330002)) (q (w 0xf600184df1da6 0xbec17f82330cb9 0x208443182ad0502 0x13fc3058971102e) (w 0x402184df0c4e 0x17c005803d00b3 0x1e9201ec53f0006 0xc02f84df10aa))) (q (q (w 0x2e005803d0a7e 0x442037c03d0ef9 0x8cc037889f1736 0x72037c00b0002) (w 0x17c26f806f10aa 0x7601e853f0006 0x181403d83ab0ef9 0x2c000803d003a)) (q (w 0x760aa80448017 0x218c3b080550001 0x22dc00080570016 0x17c307853f0006) (w 0x1eec61887b88017 0x33743e4403d9732 0x8401e80458fce 0x14fc00187850086))))) (q (q (q (q (w 0x84022403d8016 0x313c5d940458086 0x1eec3de84250a62 0xda4022860f16ba) (w 0x2c29f8003007a 0x116021800d007b 0x11c1a9818b0efd 0x14fc001800b007a)) (q (w 0x10a01ec0450086 0xa00cc00b0032 0x16401e404580b2 0x1e1400c853f0006) (w 0x8cc57e8a9480ab 0xb40d781b3032a 0x221457982f515de 0x11dc062807b06a6))) (q (q (w 0x401e8055008e 0x2c010853f0006 0x246c3d4402d8086 0x2c01688550f4a) (w 0x6429f800309be 0x16b465d40198f0a 0x3adc4258a231166 0x22cc076403d8332)) (q (w 0x66401e807b00ab 0x1f9c3f887b7000e 0xb4021800b0042 0x111a01ec0010032) (w 0x1e9c5af8cf50a4e 0xb442a87a9015e 0xc01e84df0086 0x15201ec00b0a7e)))) (q (q (q (w 0x10c00580210332 0x1ea202ac00100f6 0xc01e805512c2 0x64016800b0a7e) (w 0xfc02340198f0a 0xc005802d0032 0x2e00080430a7e 0x7ca00cc9150f85)) (q (w 0x7ac47088390812 0x2012016c2390312 0x25c402987731b1e 0x2c00088090fa6) (w 0x363c3c6403d85ae 0x382c69d80270ec2 0x25c416b82390002 0xec4108791027e))) (q (q (w 0xf42b6833b005a 0x9e10d87810086 0x58c23f81f50071 0x9c3c380870002) (w 0x9e3c282550436 0x69200cc00b0031 0x9c03d821b00d2 0x2e6c01c40278002)) (q (w 0x1e2a016c00107a6 0x273c03640398016 0xf619d89db1e6e 0x2a0c125823b1911) (w 0x27ec58181ed007a 0x1e04291816d1882 0x1c4035403d851e 0xf43c0803f8676)))))) (q (q (q (q (q (w 0xe40218ec1051e 0x367201ec0270efe 0xab412582650bf6 0x1df4016813905c6) (w 0x11fc14789fb030a 0x1e1c3c08eb50002 0x9c3bf8039007a 0x14e013877c807b)) (q (w 0xa3c4b384b71119 0x143c1f68dda80ab 0x2f45b3805509ba 0x4241802d0272) (w 0x84c002877480ab 0x15e0fd89ef0ef2 0x2842002c0050f21 0x15c002878d14ee))) (q (q (w 0x4e4147860505d2 0x1e1c2418075005a 0x14c01e877f00aa 0x316c39e40058002) (w 0x6ca01ec7d30ee6 0x32b41198d8103aa 0x4164887b01be 0x6d43c040578ca2)) (q (w 0x305c01e80570196 0x2c1648d8f0ca2 0x1e1c3c882330002 0x40028053015a) (w 0x276c5e6890c807b 0xb2406587810676 0x89c60840578072 0x32b400780571412)))) (q (q (q (w 0x15e000828901be 0x50c14080610ef1 0x3d2c2be80710272 0xfe447c893d002a) (w 0x1f64405833b022a 0x182c01e80571012 0x1e1c01384330016 0x40028053015a)) (q (w 0x5fc00740158086 0x8cc14480df195a 0x547328beb1d8a 0x14005804300a6) (w 0xd9c6a140158002 0x32d42538f6f0a22 0xa2406f800f064e 0x1e1c03d80690016))) (q (q (w 0x120c0168139015a 0x264c3a1403d8002 0x57c01e89470ef2 0x2b43c38483005a) (w 0x5403d80690efa 0x1e140008005004e 0x1ee4018825a800b 0x10c60387c30f4a)) (q (w 0x160c6848876802b 0x2ffc3d3803f04ea 0xa3c01c8b1d1526 0x1d8c50180151732) (w 0x183c021800b09be 0xec02d4015800a 0xee3d287b9004f 0x1394271812d0935))))) (q (q (q (q (w 0x230c40b82e3074e 0xf615a828f19ce 0xee001803b0866 0xc01d80490f4d) (w 0x1b1200ac005002a 0xc4c29286a91a12 0x1e9c428833b0b3e 0x137c02c87b117fe)) (q (w 0x1e0201dc00b0086 0xc3c38033004e 0x5416b80050076 0x1db434780d6802b) (w 0x3b4c3668d010c12 0x640188cd11042 0x137c3078635180e 0x10430488c28033))) (q (q (w 0x1e9406d828f1526 0x301c50180190f62 0x183c00584df116e 0x10cc01e877e804f) (w 0x9e3be8005004e 0x1e32018c0590ef9 0xc43c3849f0102 0x1814002802700d2)) (q (w 0x56000801500f6 0x1e02013c9bb0f01 0xc600280390092 0x137c56e88650ecd) (w 0x120c016813900aa 0xa43c340338002 0x5401880050066 0x12bc63b8e2e8053)))) (q (q (q (w 0x82410782b10b02 0xba41718ce71186 0x1d8439887890c1e 0x7ec03a80630052) (w 0x4e401980030f0e 0xc42418605005a 0xa60008015000a 0xc60a083ad04c9)) (q (w 0x9e02180270071 0x14ec27d88af0791 0x2b743b982a90f1a 0x1ec034802d0272) (w 0x1e1c26f80270906 0x10c0058029015a 0x1e140008015000a 0x5605287e6800b))) (q (q (w 0x2c00280090f21 0x2d743e140278086 0x643d440298f62 0x22dc5018029006e) (w 0x10c002800b09be 0x1e1a00cc0270c1e 0x1400c802998a2 0x1143d840198086)) (q (w 0xb600c80270016 0x1643d480350481 0x1402184df005a 0x10c01480270032) (w 0xa5c6e74019800a 0x6cc184816b0ef2 0x22cc11981911b6e 0x202c0688cdd0f92)))))))) (q (q (q (q (q (w 0x80c3c3807b1cb6 0x31344048015000e 0x14004860b0fce 0x400c80430016) (w 0x564b087e08013 0x10c3dd803503ad 0x2c00a854309be 0xa4004860f000a)) (q (w 0xa013c0050086 0xe002800b002a 0x2fb400880310ed5 0x8cc0028d6d055a) (w 0x6426f82a90f1a 0xc00480430002 0x10c26f8037004e 0x10c01480030012))) (q (q (w 0x132001c785000a 0xc000847710c6 0xc00e8000800b 0x11c23680098ec2) (w 0xc0218bed000a 0xc006822d0002 0x11cc3c340058086 0x344b88008801b)) (q (w 0x8b400280030002 0x2efc4a940058efa 0x4e412380e70f06 0x423b807b19aa) (w 0x263b08003000a 0x246ec80f31079 0x1ec66a813909ea 0x400280e708ee)))) (q (q (q (w 0x21e45a440098006 0x39c021800b008e 0x460018001000a 0x29c134819105a5) (w 0x2c59e40159f3e 0xc000800501ce 0x335409c8e708017 0xc000800501ce)) (q (w 0x2400887868033 0x37641468018803b 0x740058cd5107a 0xc000800501ce) (w 0x4400680090022 0x600180010012 0xe6208d091371 0xb92002c0011d5d))) (q (q (w 0x447d40098002 0x36000814c8017 0x4606a80930139 0xe7200cc0050f05) (w 0x12cc285851109c2 0x4129401d8296 0xa600080aa804f 0xa82016c0010171)) (q (w 0x447340318002 0xd600089488067 0x1b2201bc00112ad 0x47c040398002) (w 0xf6000891c8077 0x269201fc001106d 0x413940418002 0x11600080b48087))))) (q (q (q (q (w 0x23aa023c0010c71 0x40c340498002 0x960008024809b 0x6a029c00102f5) (w 0x40ba401b8002 0x15e000885e80ab 0x77202cc001025d 0x302429040018002)) (q (w 0x384a02dc4a7097a 0x16c47785790806 0x17e23784170cb6 0x1863e1801f0485) (w 0x12ec25687d7033d 0x1a602b800e80c7 0x1e0420f8ddb1399 0x2f467e8aa90ec2))) (q (q (w 0xad43c487470c1e 0x1ae00c877d0012 0xa4016887d0055 0x2423b807b0226) (w 0x341c58489b68057 0x1ae0358786805b 0x64035801d0f0d 0x134334401d8efe)) (q (w 0x2c240e6803b15ae 0x2c6425a860f1186 0x13401d8a40809b 0x12d430788c3039a) (w 0x25d40198068809b 0x39c0d88105008a 0xce5fd86270e8e 0x11dc03d803f0225)))) (q (q (w 0x6fa01fcbfb01ce 0xd4013827d00aa 0xa602b800f0052 0xa414085c10215) (w 0x1d1c0d88105007e 0x10cc3138bfb0066 0x6c56d40298012 0x257467e8a6a8067)) (q (w 0x12cc4388a81083e 0x291c01984e10f12 0x6401480090036 0x1e143bf8787003a) (w 0x3b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,125351036977176),(1,314467903544975824368878174252),(2,213),(3,66527433515093),(4,229),(5,249),(6,1581080),(8,4685977451212644474905),(9,68009456595949507293216822),(10,628938526804151435324902506643),(11,123708547711060),(12,84),(13,12281454625),(14,123158188253270),(15,2040039),(16,17114497145),(17,123709488275657),(18,1581209),(19,12617810068),(21,968390481607336086),(22,38387121447460214558761022),(23,123703179010133),(24,12685107357),(25,824212064431677505),(27,972895727750684819),(28,2361457992901016780828),(29,4685756755037546446876),(30,4685887361076544520220),(31,118210990366873),(32,8855464082210779242601),(33,869295341517537352),(34,10537345173),(35,12953559197),(36,10537312390),(37,7821838364903041515564),(38,2576116112871654212063492095533081),(39,1035937327917334664),(40,549496336056885325),(41,1351813),(42,1417381),(44,1013428673951506568),(45,633893310161398318313763479637),(46,8892371098751414640793),(47,345766932450557846314201711638442744127513),(48,8301998720050673795136),(49,2576143349063712662940124556410926),(50,4686017985807777341508),(51,1153027619761135761),(57,72846082639502609317249158),(59,118209782145048),(87,68916667879370495026470966),(93,954846690396577816),(97,123709488177236),(100,1026930674324136021),(135,67103352950413652806238343),(152,123709488111736),(180,6815166954715680715542520490688577),(190,125352849317980),(201,16710631448),(230,8188035117),(235,7896161332229927927872),(257,544997684231725141),(258,4685941425715099918383),(271,16174760113),(273,8892344059559652221088),(274,702645111263764535),(288,7896161326732369788982),(303,125350835822665),(341,5704785949),(394,279805884676431074228246528044),(422,1013428127551529143),(438,3542202751401538994252),(474,62129185661001),(574,572019281861812309),(611,314468205850280762412575965228),(661,572019282465849445),(685,76775645023129110087983270),(707,572019282465882216),(736,116558702321757),(751,67077457747997),(772,38387490413872933992087596),(819,4685981960860726730799),(891,3318097),(928,9150233644883486449689),(932,572014334059495469),(974,8855464076159304409142),(976,125357748330601),(1035,8523595838),(1064,8523726942),(1066,1040432127760121943),(1069,8523726910),(1083,3320765255823988736044),(1102,1026930674324349033),(1143,8523710556),(1153,1080989267109191734),(1160,67077793128493),(1173,8412616117598292582454),(1198,69826572492892),(1217,84122438541446),(1237,495453140528439334),(1239,9445746381770133455005),(1243,4685905389770248912958),(1245,55313042265356193239851081),(1247,572019281996062758),(1267,8855473099851636269140),(1281,67076719624269),(1294,1080990369707925609),(1320,572019281996062790),(1325,69826572492860),(1334,1040453574210543817),(1359,69823350923296),(1369,1153054009718079597),(1389,53332622876704),(1397,7248552027),(1412,6778691661),(1427,53332622417945),(1432,69826572509278),(1457,9445818463006959935664),(1458,508966138433806372),(1484,572010484829003831),(1486,69826572509246),(1491,972891882211819673),(1512,71637267500358471861739718),(1530,1035875748755873814),(1531,572010484829167648),(1533,14429905031),(1554,67076719550524),(1617,4686022496006420889679),(1633,572019281996062768),(1644,572019281996030039),(1651,8523710524),(1654,572019281995767863),(1662,55531847458889),(1667,55531444805705),(1688,1819524072808636460),(1706,67076987822125),(1770,1144046262251274438),(1783,423386199433338905),(1794,3431477246563149266988),(1819,38386715538020300755558444),(1829,69826370822199),(1843,2619698896935045136423),(1908,968380035039068307),(1917,136905372737751),(1934,136904298799297),(1954,55531042054173),(2002,38386863166017186210226230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2711946 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x3a014c053001d 0x2fec02a80531dd2 0x156006801c806b 0x1340e6803b102d) (w 0x4ac30784b3184a 0x9416b82250f12 0x6402a801d0012 0xd402480268077)) (q (w 0xd6023877d17f6 0x5f2026c0430ef9 0xd42e0804d0012 0x2412f40358866) (w 0x7400c803b006a 0x763c787850f0e 0x7201ac0090f11 0x2e643e0401d8016))) (q (q (w 0x2e643bf403b8012 0x1bdc0b44055803a 0x280c69886090006 0x2144158859f0e92) (w 0x137c2b28523102e 0x143ef40038c1e 0xc3d7801b17ee 0x21543d740038012)) (q (w 0x15e00484df0ffa 0x215426f8adb0fc1 0x143be84df0036 0x140eb40038006) (w 0x243e084430aca 0x1a442a87c280d3 0xe26f80030f4a 0x6c0028bf70fc9)))) (q (q (q (w 0x7400187c70f6a 0x132001c00b00aa 0x3243ef404d86d2 0x21543f040558012) (w 0x26ec26f805519fa 0x110c02680af0086 0x34008878f0012 0x2c001801d000a)) (q (w 0x2bac5018fa48007 0x137c2b78ca314b6 0x1eea006c57b0c1e 0x11f401d40119732) (w 0x80c02b40118022 0xee00488010fbe 0x904428885513cd 0x137c221856f000e))) (q (q (w 0xcc3da40438b86 0xec02187c70fca 0x74002801109be 0x2572008c00b0006) (w 0x9416b80010176 0x37bc3ef40018012 0x11f43c140338012 0x1a019c4df0066)) (q (w 0x20043ef87af0082 0x19c3a040078012 0x1f943da877715b6 0xcc003800d164e) (w 0x170c26f86270cba 0xc00880050002 0x33643fe4001803a 0x2cc43f040078012))))) (q (q (q (q (w 0x7c00384df08fa 0x7400180050002 0x38401440018f0e 0x1ec0158355009e) (w 0x11cc0118417174e 0x1e2b280508007 0x16408780371305 0x36239804502ae)) (q (w 0x1e02001c05d0005 0x343c187611e8a 0x401a881709ae 0x412a8003056a) (w 0x1e04156802c8007 0x1dc3c1803f04d2 0xc00084ff0efa 0x1e343c28005006a))) (q (q (w 0x943bf40038e8e 0xdb2001c7470006 0xf3400084ff1612 0xad401a885b102e) (w 0x30c000400d8032 0x14c01880268023 0x124039800f043e 0x3c0748014801f)) (q (w 0x11bc31387610092 0xaac3be8bfb0002 0x38da007c2d70022 0x24ac0168d0700ca) (w 0x355400084ff0f4e 0x560048b090c1e 0x341c15b806510ed 0x13fc3c0802d061e)))) (q (q (q (w 0x2c243078d550002 0x6400a801b153e 0x3e0068035001e 0x16c1198ab311dd) (w 0x1dfc00084ff0cb6 0x44000841708de 0xae42634011801e 0x1c00084ff136e)) (q (w 0x1e29187490c1e 0x1c0318f450079 0xc3c68382bb00ca 0x427f8781005a) (w 0x3c0088019006a 0x406187a0800f 0xd4c02f40158012 0x196c1198b6317a2))) (q (q (w 0x189c23784170efe 0x24219800109fe 0x1c2b980150f02 0xe0078003006a) (w 0x26ba003c00f0efd 0x196c0ae80470446 0x4c7a287610466 0xc00780010022)) (q (w 0x1e1400c8007006a 0x477d878f0f1a 0x62001c78d0f0a 0xc003c001005e) (w 0x1e0a001c00b0f1e 0xab45ce400f97ea 0x464d5818504ce 0xc3d78ced0ff9)))))) (q (q (q (q (w 0xc543d440138012 0x166c1428291000a 0x240c2c38ce71946 0xc2e187af0f3a) (w 0x1e3c00680090c1e 0xd4c2ad8266801b 0x189c50e834d0332 0x2400185c30002)) (q (w 0x199c7028016802b 0xd42bd895d1946 0x400a8a9f1222 0x34307801b0006) (w 0x328c333804a802b 0x244401a857b12ba 0x1400a889d153e 0x183c006801b0006))) (q (q (w 0xa006c78f0012 0x563c582b5173a 0x363c2800b0019 0x164c2b4852b0069) (w 0x13c46ea40178006 0x170c313835314da 0x1e2c000846f0006 0x641da87808037)) (q (w 0x5c01a80030036 0x3400587c6802f 0x1e1400080170262 0x1e3c78007001b) (w 0x399a00ac01f0029 0x26fc15b82b10422 0x1ec45288b9d1986 0x1c00f8013002a)))) (q (q (q (w 0x296c00140138006 0x5e3008006802b 0x177c01c81c916c9 0x542c982051c96) (w 0x1eec030857b0ac6 0x3422180010f82 0x2600480030c1e 0x3406a800f0f01)) (q (w 0x40c980091e3a 0x1c00b877d003e 0x158c00840018026 0x1e2c00180010b26) (w 0x1e44003801f006a 0x400280208003 0xb0f1e 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h15 h20 h28 h44 h58 h59 h62 h64 h79 h92 h116 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2711946 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4145,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1169 85),Z2034,(R u122 (R u121 Z2975 121) 122)⟩,⟨Z285,Z1500,Z2263,Z3422⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1656,Z2437,Z3749⟩,⟨Z926,(R Z1865 u116 116),(R u62 Z2770 62),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z65 65),Z1216,Z2060,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z429 u10 10) u137 137),Z1532,(R u101 Z2311 101),Z3491⟩,⟨Z654,Z1750,Z2487,Z3820⟩,⟨(R Z988 u81 81),(R u37 Z1908 37),Z2824,Z4046⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1251 57),(R Z2165 u105 105),(R (R Z3259 u123 123) u125 125)⟩,⟨Z503,(R Z1579 u15 15),Z2351,Z3547⟩,⟨Z791,Z1782,Z2600,Z3915⟩,⟨Z1076,(R u37 Z1959 37),(R Z2858 u117 117),Z4071⟩⟩,⟨⟨Z172,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2219 u105 105) u123 123),(R Z3316 u126 126)⟩,⟨Z542,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2390,Z3644⟩,⟨Z821,(R Z1813 u97 97),(R (R Z2646 u113 113) u123 123),(R (R Z3940 u15 15) u79 79)⟩,⟨Z1129,(R u101 Z1998 101),Z2895,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4153,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1190,Z2046,(R u122 (R u121 Z2982 121) 122)⟩,⟨(R (R Z326 u5 5) u15 15),(R u62 Z1510 62),Z2268,Z3428⟩,⟨Z602,Z1723,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3757⟩,⟨Z954,(R Z1869 u116 116),Z2792,(R (R Z3973 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z69 65),(R u84 Z1220 84),(R u57 Z2074 57),Z3225⟩,⟨Z486,Z1543,Z2330,Z3500⟩,⟨(R (R Z670 u69 69) u79 79),Z1754,Z2545,Z3866⟩,⟨(R (R u84 Z1036 84) u92 92),(R u101 Z1932 101),(R Z2832 u53 53),Z4054⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2185,Z3295⟩,⟨Z511,Z1586,Z2366,Z3598⟩,⟨Z795,(R Z1788 u33 33),Z2610,Z3923⟩,⟨(R u21 Z1081 21),(R u37 Z1970 37),Z2863,Z4078⟩⟩,⟨⟨(R u84 Z177 84),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2251,Z3321⟩,⟨Z554,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2406 u15 15),Z3661⟩,⟨(R Z825 u79 79),Z1818,Z2652,Z3949⟩,⟨(R u21 Z1140 21),Z2017,(R Z2908 u116 116),Z4124⟩⟩⟩,⟨⟨⟨Z35,Z1197,Z2051,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z400,(R u62 Z1515 62),Z2275,Z3449⟩,⟨(R Z614 u92 92),Z1727,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3773⟩,⟨(R u84 Z967 84),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2806,(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨Z88,(R u84 Z1225 84),(R Z2086 u33 33),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z492,Z1557,Z2340,Z3517⟩,⟨Z719,(R Z1761 u97 97),Z2557,(R (R Z3897 u15 15) u79 79)⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),(R u101 Z1936 101),Z2840,Z4058⟩⟩,⟨⟨Z141,Z1331,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3299⟩,⟨Z520,(R Z1600 u79 79),(R Z2376 u126 126),Z3611⟩,⟨(R Z801 u15 15),Z1798,(R (R Z2618 u59 59) u179 179),Z3929⟩,⟨(R u85 Z1104 85),(R u37 Z1974 37),(R (R Z2880 u64 64) u184 184),Z4106⟩⟩,⟨⟨Z182,(R u21 Z1452 21),Z2255,Z3326⟩,⟨(R Z561 u79 79),Z1642,Z2413,Z3670⟩,⟨(R (R Z904 u17 17) u20 20),Z1825,Z2659,Z3953⟩,⟨(R u21 Z1144 21),Z2023,(R u57 Z2923 57),Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1205 u20 20),Z2055,(R u62 Z3166 62)⟩,⟨Z406,(R u62 Z1520 62),(R u37 Z2284 37),Z3473⟩,⟨(R (R Z639 u5 5) u15 15),Z1732,Z2483,Z3810⟩,⟨(R u84 Z971 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2814,Z4039⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1239 57),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3245⟩,⟨Z499,Z1566,(R u62 Z2345 62),Z3524⟩,⟨Z777,Z1771,(R (R Z2565 u58 58) u178 178),Z3909⟩,⟨(R u85 Z1060 85),(R u101 Z1940 101),Z2852,Z4067⟩⟩,⟨⟨Z154,Z1358,Z2205,Z3309⟩,⟨Z532,Z1608,Z2383,Z3633⟩,⟨Z817,Z1808,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3933⟩,⟨(R u85 Z1110 85),(R u101 Z1988 101),(R (R Z2885 u64 64) u184 184),Z4113⟩⟩,⟨⟨(R u84 Z186 84),(R u85 Z1475 85),Z2259,Z3352⟩,⟨Z570,Z1652,Z2425,Z3701⟩,⟨(R u84 Z922 84),(R (R Z1843 u44 44) u164 164),Z2753,Z3960⟩,⟨(R u85 Z1159 85),Z2028,(R u57 Z2927 57),Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4147,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1170 85),Z2042,(R u122 (R u121 Z2976 121) 122)⟩,⟨Z287,Z1501,Z2264,Z3424⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R Z1657 u92 92),Z2439,Z3752⟩,⟨(R Z934 u81 81),Z1866,(R u62 Z2771 62),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z66 65),Z1217,Z2061,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R u65 Z434 65),Z1537,(R u101 Z2317 101),Z3495⟩,⟨(R (R Z665 u69 69) u79 79),Z1751,(R u57 Z2490 57),Z3823⟩,⟨(R u84 Z1016 84),(R u37 Z1910 37),Z2825,Z4049⟩⟩,⟨⟨(R u65 Z117 65),(R Z1256 u17 17),Z2170,(R (R Z3260 u123 123) u125 125)⟩,⟨Z507,Z1580,Z2356,Z3551⟩,⟨Z792,Z1784,Z2604,Z3917⟩,⟨(R u21 Z1077 21),(R u37 Z1960 37),Z2859,Z4072⟩⟩,⟨⟨(R u84 Z173 84),Z1384,(R (R Z2220 u105 105) u123 123),Z3317⟩,⟨Z546,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2394,Z3645⟩,⟨Z822,(R Z1814 u97 97),Z2648,Z3944⟩,⟨(R u21 Z1130 21),(R u101 Z2000 101),Z2905,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4164,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1191,Z2048,Z3052⟩,⟨(R (R Z352 u69 69) u79 79),Z1511,Z2269,Z3430⟩,⟨Z609,Z1724,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3765⟩,⟨Z956,(R Z1870 u116 116),Z2795,(R (R Z3974 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z70 65),(R u84 Z1221 84),(R u57 Z2076 57),Z3226⟩,⟨Z488,(R Z1551 u126 126),(R u62 Z2332 62),Z3501⟩,⟨Z671,Z1756,Z2547,Z3868⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),(R u101 Z1933 101),Z2837,Z4055⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2188,Z3296⟩,⟨Z512,Z1588,Z2368,Z3603⟩,⟨Z796,(R Z1791 u33 33),Z2613,Z3924⟩,⟨(R u21 Z1083 21),(R u37 Z1971 37),Z2871,Z4103⟩⟩,⟨⟨Z178,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2252,Z3322⟩,⟨Z558,Z1635,(R Z2408 u15 15),Z3663⟩,⟨Z883,Z1819,Z2653,Z3950⟩,⟨(R u21 Z1141 21),Z2019,Z2909,Z4125⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1202,Z2052,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z403,(R u62 Z1516 62),Z2276,Z3469⟩,⟨(R Z615 u92 92),Z1728,Z2468,Z3774⟩,⟨(R u84 Z968 84),(R u101 Z1889 101),Z2811,Z4034⟩⟩,⟨⟨(R u1 Z90 1),(R u84 Z1226 84),Z2117,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z496,Z1558,(R u62 Z2341 62),Z3519⟩,⟨Z720,(R Z1763 u97 97),Z2560,Z3902⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),(R u101 Z1937 101),Z2841,Z4061⟩⟩,⟨⟨Z148,(R (R Z1335 u89 89) u92 92),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3300⟩,⟨Z521,(R Z1603 u79 79),(R Z2379 u126 126),Z3612⟩,⟨Z814,Z1799,(R (R Z2619 u59 59) u179 179),Z3930⟩,⟨(R u85 Z1106 85),(R Z1983 u167 167),(R (R Z2881 u64 64) u184 184),Z4107⟩⟩,⟨⟨(R u84 Z183 84),(R u21 Z1458 21),Z2256,Z3327⟩,⟨(R Z563 u79 79),Z1646,Z2414,Z3689⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z1839 u44 44) u164 164),Z2661,Z3954⟩,⟨(R Z1154 u151 151),Z2024,(R u57 Z2924 57),Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u84 Z1213 84),Z2056,(R u62 Z3168 62)⟩,⟨(R u1 Z417 1),Z1521,(R u37 Z2287 37),Z3475⟩,⟨(R (R Z642 u5 5) u15 15),(R Z1735 u33 33),Z2484,Z3813⟩,⟨(R u84 Z972 84),Z1905,Z2815,Z4040⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1242 57),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3246⟩,⟨Z500,Z1571,(R u62 Z2346 62),Z3525⟩,⟨Z788,Z1773,(R (R Z2567 u58 58) u178 178),Z3910⟩,⟨(R u85 Z1062 85),(R u101 Z1941 101),(R Z2853 u117 117),Z4068⟩⟩,⟨⟨Z156,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2214,Z3310⟩,⟨(R Z533 u15 15),Z1609,Z2385,Z3635⟩,⟨Z818,Z1809,(R (R Z2643 u113 113) u116 116),Z3936⟩,⟨(R u85 Z1111 85),(R u101 Z1995 101),Z2888,Z4114⟩⟩,⟨⟨(R u84 Z187 84),(R u85 Z1481 85),Z2260,Z3353⟩,⟨(R (R (R Z587 u10 10) u44 44) u140 140),(R Z1653 u92 92),(R Z2432 u79 79),Z3703⟩,⟨(R u84 Z923 84),(R (R Z1844 u44 44) u164 164),(R u62 Z2764 62),(R (R Z3964 u15 15) u79 79)⟩,⟨(R u85 Z1166 85),Z2029,(R u57 Z2928 57),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4150,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1171 85),Z2043,(R u122 (R u121 Z2980 121) 122)⟩,⟨Z288,(R u62 Z1504 62),Z2266,Z3425⟩,⟨Z592,(R Z1658 u92 92),Z2444,Z3755⟩,⟨Z936,(R Z1867 u116 116),(R Z2776 u53 53),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z67 65),Z1218,(R u57 Z2067 57),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u65 Z443 65),Z1538,(R (R Z2325 u105 105) u125 125),Z3496⟩,⟨(R (R Z666 u69 69) u79 79),Z1752,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3825⟩,⟨(R u84 Z1021 84),(R u37 Z1911 37),(R Z2829 u53 53),Z4050⟩⟩,⟨⟨(R u65 Z118 65),Z1288,Z2181,(R Z3261 u125 125)⟩,⟨Z508,Z1583,Z2359,Z3560⟩,⟨Z793,Z1785,Z2606,Z3918⟩,⟨(R u21 Z1078 21),(R u37 Z1961 37),Z2860,Z4075⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z1388 u89 89) u92 92),(R (R Z2222 u105 105) u123 123),Z3318⟩,⟨Z547,(R (R Z1630 u64 64) u160 160),Z2399,Z3649⟩,⟨Z823,(R Z1815 u97 97),Z2649,Z3945⟩,⟨(R u21 Z1131 21),Z2011,(R Z2906 u116 116),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4166,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1192,Z2049,(R (R (R Z3103 u92 92) u116 116) u123 123)⟩,⟨Z370,Z1512,Z2270,Z3443⟩,⟨(R Z612 u92 92),Z1725,(R (R Z2459 u64 64) u176 176),Z3767⟩,⟨(R (R Z957 u17 17) u20 20),(R u37 Z1875 37),(R (R Z2803 u117 117) u126 126),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z71 65),Z1222,(R u57 Z2080 57),Z3227⟩,⟨Z489,Z1553,(R u62 Z2335 62),Z3505⟩,⟨Z687,Z1758,Z2548,Z3895⟩,⟨(R (R u84 Z1038 84) u116 116),(R u101 Z1934 101),Z2838,Z4056⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3297⟩,⟨Z515,Z1592,Z2370,Z3608⟩,⟨Z797,Z1796,(R (R Z2615 u59 59) u179 179),Z3925⟩,⟨(R u21 Z1085 21),(R u37 Z1972 37),Z2872,Z4104⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z1393 u89 89) u123 123),Z2253,Z3323⟩,⟨(R Z559 u79 79),Z1636,Z2409,Z3665⟩,⟨Z901,Z1821,Z2655,Z3951⟩,⟨(R u21 Z1142 21),Z2020,(R Z2910 u116 116),Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1203 u20 20),Z2053,(R u57 Z3117 57)⟩,⟨Z404,(R u62 Z1518 62),(R u37 Z2278 37),Z3470⟩,⟨(R Z616 u92 92),Z1729,Z2478,Z3794⟩,⟨(R u84 Z969 84),(R u101 Z1891 101),Z2812,Z4035⟩⟩,⟨⟨(R u1 Z91 1),(R u84 Z1227 84),Z2122,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z497,Z1560,Z2342,Z3521⟩,⟨Z721,Z1765,(R (R Z2562 u58 58) u178 178),Z3906⟩,⟨(R u21 Z1044 21),(R u101 Z1938 101),Z2849,Z4062⟩⟩,⟨⟨Z150,Z1341,Z2201,Z3307⟩,⟨Z522,(R Z1605 u79 79),(R Z2380 u126 126),Z3613⟩,⟨Z815,Z1800,Z2639,Z3931⟩,⟨(R u85 Z1107 85),(R u101 Z1985 101),(R (R Z2883 u64 64) u184 184),Z4110⟩⟩,⟨⟨(R u84 Z184 84),(R u21 Z1461 21),Z2257,Z3328⟩,⟨(R Z564 u79 79),Z1647,Z2416,Z3690⟩,⟨(R u84 Z920 84),(R (R Z1840 u44 44) u164 164),Z2664,Z3957⟩,⟨(R u85 Z1156 85),Z2025,(R u57 Z2925 57),Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u84 Z1214 84),Z2057,(R u62 Z3178 62)⟩,⟨(R u1 Z420 1),Z1527,(R Z2299 u173 173),Z3488⟩,⟨Z650,(R Z1737 u33 33),Z2485,Z3816⟩,⟨Z980,(R u37 Z1906 37),Z2816,Z4042⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1245 57),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3257⟩,⟨Z501,(R Z1574 u15 15),(R u62 Z2348 62),Z3545⟩,⟨Z789,Z1774,(R (R Z2590 u113 113) u116 116),Z3911⟩,⟨(R u85 Z1066 85),Z1957,(R Z2855 u117 117),Z4069⟩⟩,⟨⟨Z159,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2217 u105 105) u123 123),(R Z3311 u126 126)⟩,⟨(R Z538 u15 15),Z1614,Z2387,Z3639⟩,⟨Z819,Z1810,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3937⟩,⟨(R u85 Z1112 85),(R u101 Z1996 101),Z2893,Z4115⟩⟩,⟨⟨Z189,(R u85 Z1487 85),Z2261,Z3359⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R Z1654 u92 92),(R Z2434 u79 79),Z3742⟩,⟨(R u84 Z924 84),Z1853,(R u62 Z2767 62),(R (R Z3965 u15 15) u79 79)⟩,⟨(R u85 Z1167 85),Z2030,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4151,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1182,Z2045,(R u122 (R u121 Z2981 121) 122)⟩,⟨(R Z296 u69 69),(R u62 Z1507 62),Z2267,Z3427⟩,⟨Z598,Z1712,Z2450,Z3756⟩,⟨Z953,(R Z1868 u116 116),Z2791,(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z68 65),(R u84 Z1219 84),(R u57 Z2070 57),Z3211⟩,⟨(R (R Z455 u89 89) u105 105),Z1540,Z2329,Z3498⟩,⟨(R (R Z668 u69 69) u79 79),Z1753,Z2541,Z3854⟩,⟨(R u84 Z1027 84),(R u37 Z1913 37),(R Z2830 u53 53),Z4053⟩⟩,⟨⟨(R u65 Z126 65),Z1293,Z2183,(R (R Z3263 u123 123) u125 125)⟩,⟨Z509,Z1584,Z2362,Z3561⟩,⟨Z794,(R Z1787 u33 33),Z2607,(R (R Z3919 u15 15) u79 79)⟩,⟨(R u21 Z1080 21),(R u37 Z1969 37),Z2862,Z4076⟩⟩,⟨⟨Z176,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2250,Z3319⟩,⟨Z548,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2404 u15 15),Z3651⟩,⟨(R Z824 u79 79),(R Z1817 u97 97),Z2650,Z3946⟩,⟨(R u21 Z1133 21),Z2016,(R Z2907 u116 116),Z4123⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1196,Z2050,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R Z376 u136 136),(R u62 Z1513 62),Z2273,Z3447⟩,⟨Z613,Z1726,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3769⟩,⟨(R (R Z959 u17 17) u20 20),(R u37 Z1879 37),(R (R Z2804 u117 117) u126 126),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨Z87,Z1223,(R u57 Z2083 57),Z3231⟩,⟨Z491,Z1554,(R u62 Z2339 62),Z3506⟩,⟨Z718,(R Z1760 u97 97),Z2551,Z3896⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),(R u101 Z1935 101),Z2839,Z4057⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3298⟩,⟨Z516,Z1597,Z2373,Z3610⟩,⟨(R Z798 u15 15),Z1797,(R (R Z2616 u59 59) u179 179),Z3928⟩,⟨(R u85 Z1103 85),(R u37 Z1973 37),Z2875,Z4105⟩⟩,⟨⟨(R u84 Z181 84),(R u21 Z1449 21),Z2254,Z3325⟩,⟨(R Z560 u79 79),Z1641,Z2411,Z3668⟩,⟨Z903,Z1822,Z2658,Z3952⟩,⟨(R u21 Z1143 21),Z2022,(R Z2911 u116 116),Z4129⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1204 u20 20),Z2054,(R u57 Z3118 57)⟩,⟨Z405,(R u62 Z1519 62),(R u37 Z2281 37),Z3471⟩,⟨(R Z617 u92 92),Z1730,Z2482,Z3795⟩,⟨(R u84 Z970 84),(R u101 Z1895 101),Z2813,Z4038⟩⟩,⟨⟨(R u1 Z92 1),Z1228,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z498,Z1562,(R u62 Z2343 62),Z3522⟩,⟨Z723,Z1770,(R (R Z2563 u58 58) u178 178),Z3907⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1939 101),Z2850,Z4064⟩⟩,⟨⟨Z152,Z1353,Z2203,Z3308⟩,⟨Z528,Z1606,Z2382,Z3632⟩,⟨Z816,Z1801,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3932⟩,⟨(R u85 Z1109 85),(R u101 Z1987 101),(R (R Z2884 u64 64) u184 184),Z4111⟩⟩,⟨⟨Z185,(R Z1470 u157 157),Z2258,Z3351⟩,⟨Z565,Z1648,Z2420,Z3694⟩,⟨(R u84 Z921 84),(R (R Z1842 u44 44) u164 164),(R Z2670 u20 20),Z3958⟩,⟨(R u85 Z1157 85),Z2026,(R u57 Z2926 57),Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u84 Z1215 84),Z2058,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u1 Z421 1),Z1529,(R u101 Z2304 101),Z3489⟩,⟨Z651,Z1749,Z2486,Z3817⟩,⟨Z982,(R u37 Z1907 37),Z2823,Z4043⟩⟩,⟨⟨(R u65 Z115 65),(R u57 Z1248 57),(R u122 Z2160 122),(R (R Z3258 u123 123) u125 125)⟩,⟨Z502,(R Z1577 u15 15),(R u62 Z2349 62),Z3546⟩,⟨Z790,Z1775,Z2594,Z3914⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1958,(R Z2856 u117 117),Z4070⟩⟩,⟨⟨(R Z164 u20 20),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2218 u105 105),(R Z3312 u126 126)⟩,⟨Z541,Z1620,Z2388,Z3641⟩,⟨Z820,Z1811,(R (R Z2645 u116 116) u123 123),Z3939⟩,⟨Z1128,(R u101 Z1997 101),Z2894,Z4116⟩⟩,⟨⟨Z284,(R (R Z1496 u89 89) u125 125),Z2262,Z3388⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R Z1655 u92 92),Z2435,Z3747⟩,⟨(R u84 Z925 84),Z1862,(R u62 Z2768 62),(R (R Z3966 u15 15) u79 79)⟩,⟨(R u85 Z1168 85),Z2031,(R u122 (R u121 Z2974 121) 122),Z4144⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
