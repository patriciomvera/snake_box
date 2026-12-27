import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2749552 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 83572547584016) (lf 155653) (lf 155653)) (lf 53328528744465) (lf 15503843527) (lf 69826438094895)) (node (node (lf 92918464454789) (lf 1925283) (lf 92918464454789) (lf 92918464454789)) (lf 57727649128487) (lf 8781650092566125265038) (lf 2089087)) (node (node (lf 46732801155093) (lf 17047249022) (lf 46732801155093) (lf 46732801155093)) (lf 8781505959783715618958) (lf 16711950553) (lf 3227941)) (node (lf 101715094462601) (lf 4228341811) (lf 193520556703776) (lf 3539285))) (node (node (node (lf 4630585349) (lf 10939990040) (lf 4630585349) (lf 4630585349)) (lf 811043) (lf 118761216065672) (lf 16040730801)) (node (node (lf 112709673787525) (lf 11275165736) (lf 112709673787525) (lf 112709673787525)) (lf 792726454291169416) (lf 14027432081) (lf 141304358969569)) (node (node (lf 117108257235077) (lf 138552827412566) (lf 117108257235077) (lf 117108257235077)) (lf 3691421747) (lf 123709890977949) (lf 3211569)) (node (lf 12550643867) (lf 4228341815) (lf 59930162274341) (lf 3539297))) (node (node (node (lf 2617319431) (lf 10940022812) (lf 2617319431) (lf 2617319431)) (lf 99517145063557) (lf 1679437) (lf 2040037)) (node (node (lf 44533509398541) (lf 138550545711156) (lf 44533509398541) (lf 44533509398541)) (lf 3288702989) (lf 186922681532436) (lf 3416479)) (node (node (lf 47832447000599) (lf 16644882534) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 53332690034775) (lf 3391803)) (node (lf 121506572181645) (lf 175926021586976) (lf 13208364209916567142438) (lf 3342697))) (node (node (node (lf 13745036271623) (lf 12080021539) (lf 13745036271623) (lf 13745036271623)) (lf 88859811084653856798556166) (lf 8707854109071898083468) (lf 8389615675)) (node (node (lf 82814444134824463330082835) (lf 14362001475) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228259887) (lf 122060220711062) (lf 3211543)) (node (lf 14429642899) (lf 104465886920854) (lf 15101321423) (lf 3342663)) (node (lf 12819030159) (lf 11953868503918561476612) (lf 1958123) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 98965710602256) (lf 1335429) (lf 1335429)) (lf 10805813393) (lf 15503777927) (lf 16040911055)) (node (node (lf 11342520453) (lf 16912769148) (lf 11342520453) (lf 11342520453)) (lf 10920688686960707141640) (lf 1513254010252525584) (lf 1720444884026638398)) (node (node (lf 46732801122309) (lf 126458065109076) (lf 46732801122309) (lf 46732801122309)) (lf 3288703017) (lf 9150593986187843240088) (lf 3375401)) (node (lf 6789122479188201341064) (lf 12685107355) (lf 9445746397716005191840) (lf 3473751))) (node (node (node (lf 78582687194285503361908741) (lf 10201096216) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 29140078370853) (lf 745551) (lf 140753462198448)) (node (node (lf 112710479093893) (lf 139649252048936) (lf 112710479093893) (lf 112710479093893)) (lf 483373) (lf 15101206673) (lf 17249050849)) (node (node (lf 117110136348821) (lf 15033262176) (lf 117110136348821) (lf 117110136348821)) (lf 3691405331) (lf 139103322218709) (lf 3375413)) (node (lf 12550627475) (lf 8523341871) (lf 13134568226422339960868) (lf 3424613))) (node (node (node (lf 4765048839) (lf 10469531676) (lf 4765048839) (lf 4765048839)) (lf 6641602578041397330052) (lf 7315497029) (lf 2072789)) (node (node (lf 114908697043081) (lf 116560447045686) (lf 114908697043081) (lf 114908697043081)) (lf 11879686309) (lf 1540282755446358086) (lf 3547567)) (node (node (lf 10256777027746147745798) (lf 2031851) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1396149973036711958) (lf 69825498701903) (lf 3375425)) (node (lf 8117414157133615939732) (lf 175926021586976) (lf 15973802150) (lf 3211631))) (node (node (node (lf 22541666164741) (lf 548899) (lf 22541666164741) (lf 22541666164741)) (lf 100616656707719) (lf 7449747535) (lf 114248139091603012690067514)) (node (node (lf 1220629) (lf 15301640259) (lf 1220629) (lf 1220629)) (lf 4228243471) (lf 119311441764505) (lf 3424537)) (node (lf 14429905047) (lf 101717107875993) (lf 17114587355) (lf 3260747)) (node (lf 999887088542466190) (lf 13758931077) (lf 13429720636300764741676) (lf 3391869)))) (node (node (node (node (lf 1597575) (lf 117657408552976) (lf 1597575) (lf 1597575)) (lf 15100813457) (lf 14564253893) (lf 140203773452495)) (node (node (lf 11342651529) (lf 100066832859176) (lf 11342651529) (lf 11342651529)) (lf 10920940892388331913224) (lf 15101206735) (lf 140754603065534)) (node (node (lf 117108257235091) (lf 138552693194836) (lf 117108257235091) (lf 117108257235091)) (lf 97318524493969) (lf 6376087579) (lf 3522857)) (node (lf 7969822190145161576584) (lf 139100906021021) (lf 6913040483) (lf 3211615))) (node (node (node (lf 13221568645) (lf 123155503644696) (lf 13221568645) (lf 13221568645)) (lf 55528088969221) (lf 1794253) (lf 1007715)) (node (node (lf 918828892453707908) (lf 116560312827956) (lf 918828892453707908) (lf 918828892453707908)) (lf 1532077) (lf 6107619411) (lf 3187075)) (node (node (lf 7822230218758660702340) (lf 139653010145376) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 169328347856932) (lf 139103322218653) (lf 3506485)) (node (lf 1286173) (lf 12819325111) (lf 61029942616135) (lf 3359079))) (node (node (node (lf 13355786375) (lf 123155772080156) (lf 13355786375) (lf 13355786375)) (lf 56628003282983) (lf 14832771277) (lf 1745077)) (node (node (lf 7674638247921714299016) (lf 126456051843126) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12684992677) (lf 12617996332616565440534) (lf 3211529)) (node (node (lf 118207768879251) (lf 17047576702) (lf 118207768879251) (lf 118207768879251)) (lf 105015777091751) (lf 12913288357382577635406) (lf 3522881)) (node (lf 12819112091) (lf 581699) (lf 57731273498665) (lf 3482023))) (node (node (node (lf 9740061028098481635332) (lf 14228414548) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 127005875298439) (lf 7449862223) (lf 25502392442)) (node (node (lf 29139004465171) (lf 876611) (lf 29139004465171) (lf 29139004465171)) (lf 11879702671) (lf 16711885015) (lf 3244315)) (node (lf 18143619751945) (lf 136901614280873) (lf 17114587343) (lf 3211601)) (node (lf 999903581216882830) (lf 8412670172895966150788) (lf 15906676909) (lf 3506557)))) (node (node (node (node (lf 1089541) (lf 16644177936) (lf 1089541) (lf 1089541)) (lf 123705863905425) (lf 118761216065732) (lf 17248936173)) (node (node (lf 42333143965709) (lf 117659019165736) (lf 42333143965709) (lf 42333143965709)) (lf 97318121824393) (lf 1712333) (lf 140203706269886)) (node (node (lf 86321931657349) (lf 126458199326806) (lf 86321931657349) (lf 86321931657349)) (lf 11879686313) (lf 14967070875) (lf 3260715)) (node (lf 1270064574820999186) (lf 1135011022429913260) (lf 59930162520101) (lf 3408225))) (node (node (node (lf 13221798021) (lf 15771828248) (lf 13221798021) (lf 13221798021)) (lf 88255274378863047984037892) (lf 1925327) (lf 811059)) (node (node (lf 13892706439) (lf 126455917625396) (lf 13892706439) (lf 13892706439)) (lf 1925307) (lf 186922681647172) (lf 3260675)) (node (node (lf 30238247673875) (lf 16644866148) (lf 30238247673875) (lf 30238247673875)) (lf 169328347742228) (lf 9298167940976811344028) (lf 3424567)) (node (lf 88521223397525) (lf 140200551833775) (lf 61029808136231) (lf 3506535))) (node (node (node (lf 13355901063) (lf 16644276252) (lf 13355901063) (lf 13355901063)) (lf 30239724199943) (lf 13758931085) (lf 16711884985)) (node (node (lf 1204243) (lf 138550679928886) (lf 1204243) (lf 1204243)) (lf 15906218125) (lf 999917878962077846) (lf 3326221)) (node (lf 100615582834823) (lf 855785096552431766) (lf 123710025162959) (lf 3293509)) (node (lf 10403111055) (lf 1630403) (lf 909419) (lf 3539315))) (node (node (node (lf 92919001325703) (lf 15033720928) (lf 92919001325703) (lf 92919001325703)) (lf 8486322024707295297670) (lf 14966972615) (lf 17249050813)) (node (node (lf 29139004497941) (lf 2031811) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 123709622493337) (lf 3391773)) (node (lf 1261025489527685128) (lf 1116994424628740264) (lf 1585320401457250336) (lf 3391829)) (node (lf 2214830097) (lf 56630687883271) (lf 9298226494919463764140) (lf 3408255))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 85771570872336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6509830169) (lf 13893165191) (lf 13503516619794991923246)) (node (node (lf 9731907717) (lf 2031651) (lf 9731907717) (lf 9731907717)) (lf 26940786647049) (lf 1712209) (lf 1720444884832075870)) (node (node (lf 29139004465157) (lf 117661971955796) (lf 29139004465157) (lf 29139004465157)) (lf 1450033) (lf 15101272217) (lf 3309861)) (node (lf 119309428007063) (lf 4228341787) (lf 123709890896033) (lf 3359063))) (node (node (node (lf 2483200005) (lf 92369177608216) (lf 2483200005) (lf 2483200005)) (lf 1351843) (lf 118761216049288) (lf 17248919729)) (node (node (lf 95118293082253) (lf 15771959336) (lf 95118293082253) (lf 95118293082253)) (lf 828755251310133384) (lf 1843409) (lf 17249067233)) (node (node (lf 117110136316053) (lf 139652339056726) (lf 117110136316053) (lf 117110136316053)) (lf 3959857203) (lf 121510733455517) (lf 3244337)) (node (lf 14698127515) (lf 8523341883) (lf 13134568226422340206660) (lf 3309923))) (node (node (node (lf 4764803079) (lf 92369446043676) (lf 4764803079) (lf 4764803079)) (lf 125905424130181) (lf 5436448837) (lf 2040021)) (node (node (lf 44532435656713) (lf 139650057355316) (lf 44532435656713) (lf 44532435656713)) (lf 7315267629) (lf 990910679573102740) (lf 3449251)) (node (node (lf 47832446984211) (lf 138553901154406) (lf 47832446984211) (lf 47832446984211)) (lf 34638307680295) (lf 69825498701915) (lf 3522875)) (node (lf 121508719730829) (lf 21475344432) (lf 13208364209366475784230) (lf 3178861))) (node (node (node (lf 22541666164743) (lf 12080930868) (lf 22541666164743) (lf 22541666164743)) (lf 100617059377319) (lf 1695823) (lf 8523833435)) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (lf 7449485359) (lf 123709622509781) (lf 3277079)) (node (lf 118209782145171) (lf 101717107974313) (lf 17114603743) (lf 3162443)) (node (lf 14966513807) (lf 11953940561512599404548) (lf 1941613) (lf 3277179)))) (node (node (node (node (lf 1597573) (lf 100065222246416) (lf 1597573) (lf 1597573)) (lf 15100813469) (lf 118211393151111) (lf 16040911023)) (node (node (lf 92919001391241) (lf 17046683683) (lf 92919001391241) (lf 92919001391241)) (lf 10920940892388331929636) (lf 15101206735) (lf 14093884496544365527102)) (node (node (lf 83417800140907063963435012) (lf 14227955796) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3288702993) (lf 1794139) (lf 3408169)) (node (lf 7969714099905612644488) (lf 12819325083) (lf 9445746397716005126304) (lf 3490135))) (node (node (node (lf 9463472261) (lf 13087473688) (lf 9463472261) (lf 9463472261)) (lf 55528357437477) (lf 12175328519692063703106) (lf 130857723101360)) (node (node (lf 112711552966797) (lf 100067638165556) (lf 112711552966797) (lf 112711552966797)) (lf 876591) (lf 5839167571) (lf 17249018081)) (node (node (lf 117110136283269) (lf 15772418144) (lf 117110136283269) (lf 117110136283269)) (lf 92484965266054652776169490) (lf 123709890928797) (lf 3391797)) (node (lf 14698111123) (lf 69823216705591) (lf 129757741613220) (lf 3457381))) (node (node (node (lf 79187223900077411688054791) (lf 13087506460) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 8412526040113556504708) (lf 5167947789) (lf 2072757)) (node (node (lf 114910844559501) (lf 117659958689846) (lf 114910844559501) (lf 114910844559501)) (lf 12685025453) (lf 1540282755446358038) (lf 3358983)) (node (node (lf 10256777044238822162438) (lf 16912449643) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1396146124410372118) (lf 69825364451415) (lf 3408193)) (node (lf 8117414157133615939724) (lf 21475229728) (lf 130857387475110) (lf 3285391))) (node (node (node (lf 22541666230281) (lf 1335363) (lf 22541666230281) (lf 22541666230281)) (lf 127005875314855) (lf 6375989319) (lf 2072701)) (node (node (lf 15944596496403) (lf 15302418532) (lf 15944596496403) (lf 15944596496403)) (lf 7449600047) (lf 15101272279) (lf 3490073)) (node (lf 118209782145159) (lf 136901614297257) (lf 140202699579599) (lf 3293515)) (node (lf 999903581619568790) (lf 14295801989) (lf 13429788191944845393964) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 123154966773776) (lf 1335443) (lf 1335443)) (lf 88521223381137) (lf 13356277897) (lf 140203773452463)) (node (node (lf 1155085) (lf 11274838056) (lf 1155085) (lf 1155085)) (lf 101716168335525) (lf 123709085573265) (lf 140754602934462)) (node (node (lf 99516339626131) (lf 139652204838996) (lf 99516339626131) (lf 99516339626131)) (lf 11879702697) (lf 12765696389844703002650) (lf 3162411)) (node (lf 7969822190145161560200) (lf 103915996946589) (lf 106993846205060452603936802) (lf 3293535))) (node (node (node (lf 13221601413) (lf 125354526933016) (lf 13221601413) (lf 13221601413)) (lf 55528894341157) (lf 1925325) (lf 1007699)) (node (node (lf 9731956871) (lf 117659824472116) (lf 9731956871) (lf 9731956871)) (lf 1925293) (lf 5839151123) (lf 3195139)) (node (node (lf 7822230220957683957892) (lf 126459138850916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 169328347856916) (lf 121510330736797) (lf 3522869)) (node (lf 1279039888305635348) (lf 140200551866551) (lf 61029942616103) (lf 3408231))) (node (node (node (lf 11208351879) (lf 125354795368476) (lf 11208351879) (lf 11208351879)) (lf 30239321546759) (lf 15906513101) (lf 1135043460841767092)) (node (node (lf 7674638256168252850316) (lf 12214689846) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11611185293) (lf 122610110881991) (lf 3326217)) (node (node (lf 10268893319) (lf 16913465468) (lf 10268893319) (lf 10268893319)) (lf 105015777091735) (lf 123710025195735) (lf 3547567)) (node (lf 10805764239) (lf 680003) (lf 197919140266024) (lf 3359091))) (node (node (node (lf 84122371432583) (lf 14362001443) (lf 84122371432583) (lf 84122371432583)) (lf 6715398561535624495238) (lf 14027448519) (lf 208915598884972)) (node (node (lf 46731190509587) (lf 1925187) (lf 46731190509587) (lf 46731190509587)) (lf 16040468655) (lf 14564384921) (lf 3277083)) (node (lf 10330320810210796666888) (lf 136901614280857) (lf 9371954918371161194702) (lf 3244369)) (node (lf 1318945) (lf 1630279) (lf 16980484301) (lf 3539325)))) (node (node (node (node (lf 872488965) (lf 138548129792016) (lf 872488965) (lf 872488965)) (lf 303139) (lf 972891882010476680) (lf 16040960209)) (node (node (lf 9887797121270329483268) (lf 123156577386536) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 101716168335497) (lf 14027432081) (lf 17249067261)) (node (node (lf 99516339658901) (lf 14362173526) (lf 99516339658901) (lf 99516339658901)) (lf 11879686289) (lf 122060556427418) (lf 3309867)) (node (lf 1270064576834273307) (lf 1135011022429913244) (lf 59930430971973) (lf 3440993))) (node (node (node (lf 7231862348606289805445) (lf 16644243480) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517413531813) (lf 1794243) (lf 679987)) (node (node (lf 927837190414786694) (lf 12080472116) (lf 927837190414786694) (lf 927837190414786694)) (lf 1053944579064430754) (lf 186922681647124) (lf 3293443)) (node (node (lf 47830433718291) (lf 138553766936676) (lf 47830433718291) (lf 47830433718291)) (lf 12685058213) (lf 9298154428528259072156) (lf 3473719)) (node (lf 121506572230805) (lf 17114325175) (lf 13208364209916567371846) (lf 3539303))) (node (node (node (lf 13356032135) (lf 138548935098396) (lf 13356032135) (lf 13356032135)) (lf 56628540203047) (lf 15906611405) (lf 140754200232120)) (node (node (lf 1543675923) (lf 139650191573046) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488437388) (lf 122060287959190) (lf 3522833)) (node (lf 118207768879239) (lf 104465954168998) (lf 140202833862871) (lf 3342661)) (node (lf 12819062927) (lf 1613893) (lf 876643) (lf 3252619))) (node (node (node (lf 10268778631) (lf 15302156388) (lf 10268778631) (lf 10268778631)) (lf 1384489) (lf 16040714439) (lf 16980484317)) (node (node (lf 46731190542357) (lf 16912449603) (lf 46731190542357) (lf 46731190542357)) (lf 12819226767) (lf 16711885013) (lf 3440925)) (node (lf 1261025489527668744) (lf 1116994424628740248) (lf 193520556818464) (lf 3424597)) (node (lf 53328528777233) (lf 12027664488512300269574) (lf 1957999) (lf 3441023))))) (node (node (node (node (node (lf 1106053) (lf 10939924496) (lf 1106053) (lf 1106053)) (lf 6509830161) (lf 15503909063) (lf 13503584176538449985582)) (node (node (lf 92919001325701) (lf 2031779) (lf 92919001325701) (lf 92919001325701)) (lf 57727649128485) (lf 53331750412305) (lf 1720444884832075838)) (node (node (lf 46731190509573) (lf 123159530176596) (lf 46731190509573) (lf 46731190509573)) (lf 3288719401) (lf 136904298930329) (lf 3211559)) (node (lf 101715094446217) (lf 11585104751532957909018) (lf 9445746397716005191888) (lf 3408215))) (node (node (node (lf 4630683653) (lf 98966247473176) (lf 4630683653) (lf 4630683653)) (lf 1368227) (lf 647245) (lf 17248690353)) (node (node (lf 112710479126669) (lf 16644374568) (lf 112710479126669) (lf 112710479126669)) (lf 828759099802173576) (lf 15101206673) (lf 17249050873)) (node (node (lf 99516339626117) (lf 125359358771296) (lf 99516339626117) (lf 99516339626117)) (lf 3557187603) (lf 139103053766813) (lf 3309873)) (node (lf 120407060603027) (lf 4228309039) (lf 13134568226422340206628) (lf 3375461))) (node (node (node (lf 2617434119) (lf 98966515908636) (lf 2617434119) (lf 2617434119)) (lf 99517413499013) (lf 7315529805) (lf 2039989)) (node (node (lf 44533509398537) (lf 12214362166) (lf 44533509398537) (lf 44533509398537)) (lf 7315234853) (lf 1761367) (lf 3457285)) (node (node (lf 47832446984199) (lf 139653412798566) (lf 47832446984199) (lf 47832446984199)) (lf 34638307581975) (lf 53332690001999) (lf 3277119)) (node (lf 6936696433977169445004) (lf 21475344416) (lf 131407143297191) (lf 3309933))) (node (node (node (lf 13745036271621) (lf 12214255651) (lf 13745036271621) (lf 13745036271621)) (lf 96218610196615) (lf 5436465223) (lf 8523833403)) (node (node (lf 10403111059) (lf 15033172035) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 14564384981) (lf 3375385)) (node (lf 12282159239) (lf 101717107974297) (lf 140202699612375) (lf 3195211)) (node (lf 14966841487) (lf 14295867589) (lf 68726792429645) (lf 3309947)))) (node (node (node (node (lf 1204359) (lf 13087408144) (lf 1204359) (lf 1204359)) (lf 10805780625) (lf 127008023044231) (lf 17114718415)) (node (node (lf 10268844169) (lf 17046986878) (lf 10268844169) (lf 10268844169)) (lf 10920940888539839889416) (lf 1712335) (lf 141304358756543)) (node (node (lf 86321931657363) (lf 15772319828) (lf 86321931657363) (lf 86321931657363)) (lf 3288670225) (lf 6376087635) (lf 3424553)) (node (lf 7969822190145161576596) (lf 104466222637210) (lf 9445746397715736690848) (lf 3539287))) (node (node (node (lf 10000343173) (lf 116558433779736) (lf 10000343173) (lf 10000343173)) (lf 29139809902597) (lf 1695949) (lf 140753461969072)) (node (node (lf 918828891648401540) (lf 12080144436) (lf 918828891648401540) (lf 918828891648401540)) (lf 10994736881380318609442) (lf 6107603027) (lf 1157564759124410592)) (node (node (lf 6641530511650192507012) (lf 16644833376) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1482805) (lf 139103322218701) (lf 3424565)) (node (lf 14698373275) (lf 69823216672815) (lf 1892455) (lf 3506533))) (node (node (node (lf 10134560903) (lf 116558702215196) (lf 10134560903) (lf 10134560903)) (lf 1368103) (lf 7315496973) (lf 1876181)) (node (node (lf 6493974569610265067656) (lf 123157516910646) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686285) (lf 1540278906820018198) (lf 3383707)) (node (node (lf 10268893331) (lf 16913358972) (lf 10268893331) (lf 10268893331)) (lf 1396149973036613654) (lf 69825364418639) (lf 3440961)) (node (lf 8117414157133615890572) (lf 1597507) (lf 15503769766) (lf 3309935))) (node (node (node (lf 9739988966106397196292) (lf 1597603) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 127004935774343) (lf 7449731143) (lf 208915598884972)) (node (node (lf 29138736029715) (lf 15435874371) (lf 29138736029715) (lf 29138736029715)) (lf 11879702695) (lf 136904298930391) (lf 3522841)) (node (lf 7896026202252887867526) (lf 136901614297241) (lf 14967038159) (lf 3342667)) (node (lf 999903581619568782) (lf 15369543813) (lf 16980484325) (lf 3441021)))) (node (node (node (node (lf 1597587) (lf 125353990062096) (lf 1597587) (lf 1597587)) (lf 123705863938201) (lf 14564335815) (lf 140203773255855)) (node (node (lf 15944059559941) (lf 13087604776) (lf 15944059559941) (lf 15944059559941)) (lf 92919941079177) (lf 14027448465) (lf 1153061708313116862)) (node (node (lf 117108525670547) (lf 123159664394326) (lf 117108525670547) (lf 117108525670547)) (lf 11879702673) (lf 14967087323) (lf 3195179)) (node (lf 1269787) (lf 139100905906333) (lf 1876069) (lf 3318163))) (node (node (node (lf 11074183301) (lf 126454038577176) (lf 11074183301) (lf 11074183301)) (lf 55528894275589) (lf 1695939) (lf 1007667)) (node (node (lf 11745239183) (lf 123157382692916) (lf 11745239183) (lf 11745239183)) (lf 1532079) (lf 6107586579) (lf 3227907)) (node (node (lf 7822230220957885309060) (lf 15301697636) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1387137825643986964) (lf 139103053652125) (lf 3359031)) (node (lf 1279039888305635340) (lf 17114325179) (lf 57731273252903) (lf 3424615))) (node (node (node (lf 13355835527) (lf 126454307012636) (lf 13355835527) (lf 13355835527)) (lf 56628540153895) (lf 14832738501) (lf 17249018073)) (node (node (lf 7674638256168252850312) (lf 15772074038) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906218149) (lf 122609976533143) (lf 3178765)) (node (node (lf 12282175639) (lf 17047683198) (lf 12282175639) (lf 12282175639)) (lf 101717107859607) (lf 140202833862875) (lf 3178821)) (node (lf 12819112087) (lf 811075) (lf 197919140249640) (lf 3391859))) (node (node (node (lf 92918464454791) (lf 14362632278) (lf 92918464454791) (lf 92918464454791)) (lf 8486322024707362447522) (lf 14966989007) (lf 25502392428)) (node (node (lf 46732801122323) (lf 1597547) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 136903762043033) (lf 3293467)) (node (lf 1261025489527685140) (lf 136901614182553) (lf 1843297) (lf 3342673)) (node (lf 2214830105) (lf 56630687948871) (lf 16980484269) (lf 3359103)))) (node (node (node (node (lf 1409359877) (lf 85772107743256) (lf 1409359877) (lf 1409359877)) (lf 319523) (lf 114362498449544) (lf 17248936145)) (node (node (lf 86321394720901) (lf 125355600674856) (lf 86321394720901) (lf 86321394720901)) (lf 101716705222793) (lf 15101206733) (lf 141304359002337)) (node (node (lf 117108525703317) (lf 15772336214) (lf 117108525703317) (lf 117108525703317)) (lf 11879653521) (lf 123709890978005) (lf 3326251)) (node (lf 1270064576834265106) (lf 1135011022027194524) (lf 59930430971941) (lf 3490145))) (node (node (node (lf 1105927) (lf 138548666662936) (lf 1105927) (lf 1105927)) (lf 95119098552453) (lf 1925339) (lf 1666398938913718322)) (node (node (lf 1187857) (lf 15772057652) (lf 1187857) (lf 1187857)) (lf 1417261) (lf 1531270608053633044) (lf 3326211)) (node (node (lf 30238247673863) (lf 139653278580836) (lf 30238247673863) (lf 30238247673863)) (lf 12148056213) (lf 9298167940976408625308) (lf 3506487)) (node (lf 103914386186381) (lf 17114325167) (lf 13208364209916567371814) (lf 3211625))) (node (node (node (lf 7305658333200028598407) (lf 139648446742556) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 56628540137479) (lf 14832738445) (lf 8523849851)) (node (node (lf 1812127763) (lf 14227767363) (lf 1812127763) (lf 1812127763)) (lf 1433647) (lf 118761685827734) (lf 3522835)) (node (lf 118209782161559) (lf 104465954168982) (lf 15101321431) (lf 3211591)) (node (lf 14966546575) (lf 55531042086981) (lf 1007723) (lf 3449251))) (node (node (node (lf 11342520455) (lf 15436374118) (lf 11342520455) (lf 11342520455)) (lf 26940786663461) (lf 13893165199) (lf 16980484285)) (node (node (lf 29138736029701) (lf 16913031292) (lf 29138736029701) (lf 29138736029701)) (lf 16040583343) (lf 14564368537) (lf 3490077)) (node (lf 84122774184073) (lf 1116994424494424216) (lf 1585320401457250336) (lf 3473749)) (node (lf 6509830173) (lf 12027736546106338197510) (lf 69826438291535) (lf 3506559))))) (node (node (node (node (node (lf 1204357) (lf 92368640737296) (lf 1204357) (lf 1204357)) (lf 10805813401) (lf 14430036103) (lf 17114718439)) (node (node (lf 10268778629) (lf 16912449571) (lf 10268778629) (lf 10268778629)) (lf 57727649128457) (lf 53331750395921) (lf 1720444884831944766)) (node (node (lf 46732801187861) (lf 125358553464916) (lf 46732801187861) (lf 46732801187861)) (lf 3288719377) (lf 16711884953) (lf 3309863)) (node (lf 119309428007061) (lf 12819341499) (lf 8302034753247350751392) (lf 3424599))) (node (node (node (lf 4630814725) (lf 100065759117336) (lf 4630814725) (lf 4630814725)) (lf 1351717) (lf 745549) (lf 140753462198480)) (node (node (lf 112711552868493) (lf 138549740404776) (lf 112711552868493) (lf 112711552868493)) (lf 828759099802157192) (lf 1712273) (lf 141304224751841)) (node (node (lf 117108525670533) (lf 126458870415456) (lf 117108525670533) (lf 117108525670533)) (lf 3959873587) (lf 123709890928845) (lf 3227955)) (node (lf 120409073885339) (lf 8523341879) (lf 13134550210374361710628) (lf 3391845))) (node (node (node (lf 4764917767) (lf 100066027552796) (lf 4764917767) (lf 4764917767)) (lf 125905692565637) (lf 5436448781) (lf 2072805)) (node (node (lf 82209907429036952849072136) (lf 13087719478) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7315234829) (lf 52232641372183) (lf 3514795)) (node (node (lf 10256632912558071889926) (lf 2031723) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 1396149973036711974) (lf 69825498701911) (lf 3350935)) (node (lf 8117288054694580748428) (lf 175926021586976) (lf 15973802182) (lf 3342701))) (node (node (node (lf 22541129293829) (lf 12215148598) (lf 22541129293829) (lf 22541129293829)) (lf 127005338443943) (lf 6376005711) (lf 8255135803)) (node (node (lf 84672462880915) (lf 15033983072) (lf 84672462880915) (lf 84672462880915)) (lf 7449468967) (lf 136903762043093) (lf 3408153)) (node (lf 14429642887) (lf 136901614297269) (lf 14967070935) (lf 3244363)) (node (lf 855771900466610318) (lf 15369609413) (lf 68726792429613) (lf 3375485)))) (node (node (node (node (lf 1335431) (lf 116557896908816) (lf 1335431) (lf 1335431)) (lf 15100813465) (lf 8486466157489704943750) (lf 17114718383)) (node (node (lf 11342585993) (lf 98967321215016) (lf 11342585993) (lf 11342585993)) (lf 10920940892388331929608) (lf 14027448465) (lf 140754603065566)) (node (node (lf 99516071190675) (lf 16644735060) (lf 99516071190675) (lf 99516071190675)) (lf 11215841098488869093392) (lf 8255168603) (lf 3457321)) (node (lf 7969822186296669536392) (lf 103916399665309) (lf 9445746396616225063072) (lf 3391835))) (node (node (node (lf 11074084997) (lf 117657945423896) (lf 11074084997) (lf 11074084997)) (lf 55528894308389) (lf 1679555) (lf 140753327751344)) (node (node (lf 918828892453732493) (lf 13087703092) (lf 918828892453732493) (lf 918828892453732493)) (lf 1433773) (lf 5704933395) (lf 3162371)) (node (node (lf 7822230220957885309074) (lf 138553498501216) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1387137825643986964) (lf 123709890863261) (lf 3473717)) (node (lf 981886983818403986) (lf 11732696719070832541742) (lf 57731273482279) (lf 3539301))) (node (node (node (lf 11208302727) (lf 117658213859356) (lf 11208302727) (lf 11208302727)) (lf 30239724216359) (lf 14027432133) (lf 1876149)) (node (node (lf 7674566190327676371080) (lf 125356540198966) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906250925) (lf 1540282755446259734) (lf 3178761)) (node (node (lf 100615582834835) (lf 17046683755) (lf 100615582834835) (lf 100615582834835)) (lf 11437260579116744491030) (lf 12913288357932669026382) (lf 3506497)) (node (lf 10805797015) (lf 565315) (lf 130857387475110) (lf 3342703))) (node (node (node (lf 9740061023700435124228) (lf 14227767331) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 127005875364007) (lf 5302181903) (lf 208915598884972)) (node (node (lf 46730922074131) (lf 15436636262) (lf 46730922074131) (lf 46730922074131)) (lf 12819243183) (lf 123709622509721) (lf 3195163)) (node (lf 1253401) (lf 101716973658265) (lf 17114587351) (lf 3178833)) (node (lf 999903581619536014) (lf 117111747289221) (lf 15906676941) (lf 3473789)))) (node (node (node (node (lf 873787397950718084) (lf 126453501706256) (lf 873787397950718084) (lf 873787397950718084)) (lf 123705863938193) (lf 14564253833) (lf 9372022478413690945710)) (node (node (lf 24740957921293) (lf 116559507521576) (lf 24740957921293) (lf 24740957921293)) (lf 101716705222823) (lf 15101206733) (lf 1153061708313116862)) (node (node (lf 117110136283283) (lf 125358687682646) (lf 117110136283283) (lf 117110136283283)) (lf 97318390276241) (lf 14832853147) (lf 3244331)) (node (lf 1270046982634954770) (lf 851282596235411612) (lf 59930162520133) (lf 3375457))) (node (node (node (lf 13221666949) (lf 10201423896) (lf 13221666949) (lf 13221666949)) (lf 88253503491431971867082756) (lf 1794255) (lf 811091)) (node (node (lf 13892722831) (lf 125356405981236) (lf 13892722831) (lf 13892722831)) (lf 1925295) (lf 1744981) (lf 3252619)) (node (node (lf 1237015) (lf 15772450916) (lf 1237015) (lf 1237015)) (lf 1387137825643986964) (lf 9298167940976811344076) (lf 3408183)) (node (lf 1279039888305586188) (lf 12819292335) (lf 56631493189671) (lf 3457383))) (node (node (node (lf 11208417415) (lf 15771861020) (lf 11208417415) (lf 11208417415)) (lf 56627600613383) (lf 15906480325) (lf 17249018041)) (node (node (lf 7674638256168252833928) (lf 16644489270) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12684992653) (lf 122060287959238) (lf 3293453)) (node (node (lf 14429659287) (lf 139654889193596) (lf 14429659287) (lf 14429659287)) (lf 105015642742935) (lf 15101321435) (lf 3227973)) (node (lf 14966841505) (lf 1614019) (lf 893035) (lf 3424627))) (node (node (node (lf 9731907719) (lf 15033172003) (lf 9731907719) (lf 9731907719)) (lf 8486285992611741450374) (lf 16040730831) (lf 17249050845)) (node (node (lf 15944596496389) (lf 2031683) (lf 15944596496389) (lf 15944596496389)) (lf 11745419407) (lf 15101272277) (lf 3326235)) (node (lf 1261021641035644936) (lf 833265998702641304) (lf 193520556818512) (lf 3375445)) (node (lf 53328528777241) (lf 56630151012359) (lf 15906480301) (lf 3383707)))) (node (node (node (node (lf 2483101701) (lf 10200834072) (lf 2483101701) (lf 2483101701)) (lf 417827) (lf 118760544960648) (lf 17248936113)) (node (node (lf 95117487743109) (lf 126455112319016) (lf 95117487743109) (lf 95117487743109)) (lf 828759099802173604) (lf 123709085556881) (lf 17249067257)) (node (node (lf 99516071190661) (lf 16644751446) (lf 99516071190661) (lf 99516071190661)) (lf 797232803100295312) (lf 139103322218715) (lf 3178801)) (node (lf 10537361555) (lf 1564735) (lf 57731139018789) (lf 3514795))) (node (node (node (lf 1543577607) (lf 139648178307096) (lf 1543577607) (lf 1543577607)) (lf 125905692598437) (lf 1053962173398220994) (lf 2072825)) (node (node (lf 26939175837705) (lf 16644472884) (lf 26939175837705) (lf 26939175837705)) (lf 3288703013) (lf 1531270608053633044) (lf 3350935)) (node (node (lf 47830433718279) (lf 15772467302) (lf 47830433718279) (lf 47830433718279)) (lf 846777897163456660) (lf 1826911) (lf 3522871)) (node (lf 121506572230797) (lf 1144019321196298414) (lf 13208337187768711561254) (lf 3309929))) (node (node (node (lf 1122313) (lf 11275624488) (lf 1122313) (lf 1122313)) (lf 88858040197222780681601030) (lf 15906480269) (lf 8389615707)) (node (node (lf 5570224147) (lf 14228676692) (lf 5570224147) (lf 5570224147)) (lf 3288719399) (lf 999917878962077846) (lf 3178773)) (node (lf 12282159251) (lf 101167352037526) (lf 140202833862863) (lf 3227975)) (node (lf 14966841499) (lf 55531042021381) (lf 1941739) (lf 3187075))) (node (node (node (lf 84122371432581) (lf 1335403) (lf 84122371432581) (lf 84122371432581)) (lf 22542605918217) (lf 16040845519) (lf 1153060608667254972)) (node (node (lf 46730922074117) (lf 17046683715) (lf 46730922074117) (lf 46730922074117)) (lf 16040452239) (lf 136903762026649) (lf 3522845)) (node (lf 101715631349911) (lf 1531963) (lf 1585320401457250336) (lf 3490133)) (node (lf 2214797329) (lf 14430101703) (lf 69826438291503) (lf 3539327))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1322334c5dd0cd1 0x1e6a4acc3f50a8a 0xcfa3cdc6e90fba 0x91609282450726) (w 0x256e0928241067d 0x132a4aec65d0d0d 0x18cc25c495f8956 0x18cc34349618cda)) (q (w 0x7bc02c848092c7 0x259617782f30ac2 0x259e03d8087002d 0x133a4b4c7eb0f4d) (w 0x5e437286cd0f06 0x25b6080833292d7 0x15ac26b496f8642 0x25ce3fb878292e3))) (q (q (w 0x1b944bac7f70e69 0xc840ba834912ef 0x1fa24bdc10112f3 0x25fe3cc897d8fd6) (w 0x17944c0c57b0cda 0x1a4417c83609307 0xe441ca82bb0772 0x5040ba49858cfe)) (q (w 0x26264b986e4930f 0x18d41a4498b8996 0x1b1c3fd873d0d0e 0x26363c3878b0d86) (w 0x263e2b08557087d 0x12ea4c8c63b0995 0x55c26d49938956 0x265e3fb87f4932b)))) (q (q (q (w 0x44c0e249998fce 0x54c00b499b833e 0xffc26c499d829a 0x3ec0b9499f8ab2) (w 0xd4413c49a183ea 0x192c4a949a385ea 0x6424d3c645134b 0x16442dd49a9841e)) (q (w 0x22fc27d88b09357 0x141c27e890e935b 0x20ec27d882c935f 0x140c49649b1935e) (w 0x140441849b38a0e 0x1be24dac9b31076 0x26de3cc86f98fd6 0x1e0c4dcc7f70eed))) (q (q (w 0x1bea4dec4c91377 0x6dc4dfc72d0fba 0x1fac3a5432f865e 0x270e3f087649383) (w 0x1fd44e2c7f70f2d 0x1b343e9863c938f 0xdbc1b988a48fa7 0x272e1de82ba9393)) (q (w 0x136a4e6c7dd0e59 0x13cc48a49cf8ade 0x1f443c449d18a06 0x25d439449d38f6e) (w 0x275e1dd835c93ab 0x1e644ecc7eb0ef1 0x27164e2878293b7 0x1b3439449dd8992))))) (q (q (q (q (w 0x278613585cc93bf 0x10142e649e3880a 0x279e3cf879c93cb 0x270439549e98e9e) (w 0x27b620284dc93d7 0x1bec4f7c7dd0ef5 0x136a4f8c1b7097e 0x18cc34149f38aba)) (q (w 0x223c1ba88be93eb 0x101c26f49c99392 0x1a1a4fbc56f09bf 0x1fdc3a449f9874e) (w 0x27f6251842093f7 0x51a377c7e10ddd 0x25d43a441478dc2 0x27fe10381e68dc3))) (q (q (w 0x28063a689cd0671 0x141c45f4a038782 0x281e1f284c2940b 0xd1a504c20703d1) (w 0x128c2c74a0b8e6a 0x283e1908334941b 0x284644b8123111d 0x1914509c63f1181)) (q (w 0x22fc091890e942b 0x1bf636386fc942f 0x286631f8649121d 0x10ac38d87950ed5) (w 0x18fc45f4a1b855a 0x101c00b4a1d8c96 0x288611d833e943f 0x1c7615686bf0e39)))) (q (q (q (w 0x1322511c40709b9 0x18e42d34a2592c6 0x28a62b78994944f 0x1082515c2070315) (w 0xaea516c41f089e 0x1fac3954a2f8592 0x221447c80169463 0xda41ba88d691f3)) (q (w 0x14d42f9867e9467 0x28de3cf8730946b 0x28ee19a8a398efe 0x28fe1908a3d897a) (w 0x29062798507123d 0x290e3d587d10ef9 0xaea522c5a7097a 0x27ec3fa4a478766))) (q (q (w 0x29263cf877e93f7 0xa8a50fc3d9143d 0x137a525c223044a 0x8540c54a4d8aa6) (w 0x29463fb87b0949f 0x189a529c6630d0d 0x14b42c24a558bda 0x296631d84bc94af)) (q (w 0x163238dc71b0559 0x162252dc20f0ac6 0x9b41524a5d8a2e 0x298623d861694bf) (w 0xd7a531c4570c4d 0x115421f4a6584d6 0x16342c784790a2a 0x29a60d2851a94cf)))))) (q (q (q (q (q (w 0x29ae2fa83190c5d 0x1cda536c9630995 0x29be39583490d82 0x55c43a88e31339) (w 0x8941af8866933b 0xa9c16a862894e3 0x29d60e880e694e7 0x29de0ac814f002d)) (q (w 0xf1253cc90111b6 0x27343f64a7b8dc2 0x29fe3ee87ec94fb 0xce453eca7d0ce1) (w 0x2a0e2998a069503 0x108a542c08d0315 0x26644fc4a8780be 0x25d43f34a898cba))) (q (q (w 0x19741d38671068e 0x20941b388269517 0xdb41b988aa951b 0xe9c1a34a8d951a) (w 0x4640868016951f 0xe9c53d83469523 0x27064e087e89527 0x1fac3854a95878a)) (q (w 0x64a54bc28b0e56 0x29dc4b38a998232 0x4344b34a77829e 0x259e53b8191031a) (w 0x1d3253bc69f1225 0x15ca54dc70d0fba 0x79c23c8a9d8a32 0x12642114a9f83de)))) (q (q (q (w 0xcc2551c3e51543 0x9ec1bb4aa594fa 0x2aa60fe8a92954f 0xcca555c69f107d) (w 0x270c3e44aad8c76 0x2892557c6030856 0x1b0c36387fb0f16 0x151c1a387390e7a)) (q (w 0x1f743c34a25874e 0x2ace26487fb1563 0x289431a863b13f2 0x1f7439c4a258a8e) (w 0x1a1c1a387398ff6 0x2ade3ed86b4956b 0x1c3255cc0030e2e 0x2adc3b3470d8fba))) (q (q (w 0x19c255bc42b0006 0x19c255dc6c10fd2 0x2afe2c08abd92fe 0x19ba560c3210661) (w 0x1f6c3b34ac38fd2 0x2b1e2a384c8958b 0x146a505c6cd1415 0xf22564c1a30a4a)) (q (w 0xc841a34acb874e 0xe441ca82ba959b 0x2b3e11785a68723 0xefa568c9c70d0d) (w 0x2b4e0f781e90716 0xd1a35ec6bf0d79 0x168a35fc4b90c76 0x1e9c56ac4b90c6e))))) (q (q (q (q (w 0x15da3d3c6c10ef2 0x2b663fe8ad793ce 0x1e2a56dc9730fcd 0x2b7e39e8add8f3e) (w 0x2b8636687830991 0x1b34571c7e70ce1 0x1974572c4c90f06 0x1a9441f883d0a8e)) (q (w 0x101441784ab0d3e 0x2b9e321882d07e6 0x2b9632e84ab15c9 0x2b32574c405105d) (w 0xe9c55a4aeb874e 0x2bbe08384ba95db 0x20f4578c65d0ce1 0x1e0c36687e70c7e))) (q (q (w 0x12ac1f985470992 0x1602579c643105a 0x2bcc574497f92fe 0x15bc3474ae9907e) (w 0x12ac57ac82f15e7 0x2be620a862c95ef 0x1cf45664afb852e 0xe7c264878b0d8e)) (q (w 0xfcc135882715ea 0x190c4168af7049a 0x1a4429f8645104a 0x17145738ae90d1e) (w 0x15ec4f483c495eb 0x2bd41dd827295ef 0x16c112869105ea 0x2b9e5748ae70b8a)))) (q (q (q (w 0xd324eec9dd0af5 0x13243c586c70e7a 0xfcc45984ab0282 0x22ac2b7839f0a7e) (w 0x25ba574c24d0c8a 0x2bd639a86cd0e52 0x276c2bd4afd868e 0x1e64101857a95ff)) (q (w 0x232a580c7790d82 0x12ec31d84ab15fa 0x4041cf853f1602 0x2ba61268ae90ade) (w 0x1a4257ec4ab0991 0x2ba657385c515d2 0xf12580ca950ce1 0x2c161998b0393d6))) (q (q (w 0x1f9c36687351599 0x2c1c20288b2960f 0x11cc2fb843e960f 0x2c261ec862d0c52) (w 0x2ba62e28ae90d1d 0x15ea585c5f70c4d 0xd443484b0d957a 0x18b41678626961f)) (q (w 0x2c4e4e2857a9623 0x171457483bb0d21 0x196c269868e95d3 0x189c58885f889a7) (w 0x243458482ba962b 0x2c2c21f4b098c86 0x190c20a890d0576 0x15a458482970cb6))))))) (q (q (q (q (q (q (w 0x9cc1da868f08f2 0x16c11283d905ea 0xbb414b82729613 0x2c2658486909617) (w 0x2c4258bc4150c4d 0x190c48682bb082a 0x1a441a883b30cb6 0x17141128b0904de)) (q (w 0x270433743b395d2 0x80c5494ae98796 0xdc44598b098642 0x93411288cb04e6) (w 0x2c6e56f834a9633 0x2c760a08321099e 0x1b045614b1f8a8e 0x189c3a585e31587))) (q (q (w 0x105457c83030796 0x232458488b0882b 0x2be6126826b06e2 0x136a376c6c90dd9) (w 0x129c4074b098ace 0x18a42f18ae9061a 0x240a590c65d0c5a 0x15fc29f854709b6)) (q (w 0x189c36384830f3a 0x2ba41e585e30e9e 0x80c1aa8b210606 0x197457c889706ee) (w 0x191432186591226 0x1e761d98ae70b8a 0x19742e282030829 0x1e7432189130cb6)))) (q (q (q (w 0x232a20ac3b315ce 0x12ec255879d880a 0x1d2c1018aca95f3 0x2c8618187e90d82) (w 0x2c8433685e3162d 0x178c3144b178cba 0x28941d38b069643 0x196c58b8b210cda)) (q (w 0x22ac2e2824d07e6 0x2c1e32e864504d6 0x2c1c51284051631 0x99c02d824d07e6) (w 0x2c1e13586451156 0x230a58bc0fb1089 0x1fb2583c645160e 0x18cc25d4b1993de))) (q (q (w 0x1fb43bf8b218ce2 0x1cb439886c30d8e 0x2c1c080896f0d8f 0x1fc45248af88e5b) (w 0x1cb446d865d0ce2 0x1cb6583810104d6 0x1ad635b86b50005 0x8bc35bc6411279)) (q (w 0x12ea3bfc6c70672 0x18ec57cc6c30ef6 0x1b1c33883330fda 0x1cb43bf88a8960f) (w 0x105457381010766 0x12ec4dd8ac69647 0x4045834b258956 0x197420a8ae7164f))))) (q (q (q (q (w 0x120c3134b239646 0x18b422985f89653 0x6840f54b2b8c52 0x166c2d0828c965b) (w 0x12e42bd866d02e2 0x1c243bb87970fce 0x2c9456387830d9a 0x197445984ab0a8e)) (q (w 0x223c46188b7080a 0x9341f986450c82 0x2b962a38ae482e3 0x1afa597c06b02f1) (w 0x2c8c0b846bf8ef6 0x2b9c1d984150e5a 0x1b0c39a86be82e3 0xece3f387ed0d9a))) (q (q (w 0x18aa20ac71d0f9d 0x1cb624186bf8bc6 0x1c4239ac4490cd9 0x1b2439f47118d92) (w 0x283e0808a0e8e7f 0xab2364c6c90e65 0x1b1c19947339572 0x404591c6351573)) (q (w 0x2cc64478b27964e 0x12ea38bc7170559 0x18c42d14b339632 0x1d9e3b3842a966b) (w 0xe3e1c9838f0575 0x254259bc9c10ce9 0x18cc3384b398d3e 0x1b043bc87e90972)))) (q (q (q (w 0x1a7c35289569677 0x15a40d1851a967b 0x1cac3f586e6967f 0x2d0e08083349683) (w 0xf2258bc101162d 0x6841c64b458e9a 0x2d261b3835c968f 0x5e25a5c6350d0d)) (q (w 0x1b9a4bbc34d12ee 0x2d3e25e8b4d93b2 0x1abe35886af0005 0x24ea358c19f03d5) (w 0x2d463208a15045e 0x13345a9c9730e51 0x2d562558141141e 0x1a5a387c7d10e1d))) (q (q (w 0x2b1c29f8957167a 0x1a5e2e283f30992 0x1e0c36687290671 0x23641a8869716af) (w 0x40425583f316aa 0x261c4c484cc96ab 0x1a5a5acc4ab0282 0x12ac56389570776)) (q (w 0x4041018b5911b2 0x7dc2bd469787e6 0x2d7658d84cc96b7 0x1a1a5afc1410642) (w 0xe7c1dd89570a8e 0x80c0ba813706ba 0x1ca43fd8b430c6a 0x1e1c36686c30dca)))))) (q (q (q (q (q (w 0x2d5434b81010f06 0x236413588a716a2 0x24842558a1516be 0x1014573824d07e6) (w 0x1b0e09b84ce8d2f 0x1e5c36689d70f06 0xeec34c47878af6 0x230c3c3853f1687)) (q (w 0xfcc593820315ca 0x1e1e32b86450b8a 0x1e1c5aacb271165 0x19145aa47878c8a) (w 0x2d8634f88c296ab 0x2d5459388ab144a 0x9341f986450f0e 0x2d561b389d68f0f))) (q (q (w 0x2d8e25d8b4d02e9 0x5e25b2c5690d31 0x1e1c5734b67827a 0x1a5e34b8171080a) (w 0x1d34374c7dd0dd1 0x2b1a5b4c1750f0f 0x2d8a589c5471626 0x8945854b6b8956)) (q (w 0x2db62558ac69617 0x105234bc63f0d2d 0x1a1c17586030746 0xc841a544158d06) (w 0x2dc6202890296df 0x2c025b9c63b0999 0x29da5bac65d074e 0x195c1ae4a77963e)))) (q (q (q (w 0x244c4ae839f163f 0xc0c3964b778d3e 0x1f9c1e5857f0cde 0x2dda396c7490f2e) (w 0x1e0c3fa84cf026e 0x19742a3872d0d9a 0x232434f89130406 0x171412683f314ee)) (q (w 0x5c432288b115ce 0x5c631f86971222 0x2dc2366ca7b1599 0x136a0b8c69702e2) (w 0x190c0b846978a7e 0x1cb631a867082e3 0x1cac3f48a778666 0x2b9e3cc86c18d82))) (q (q (w 0xcca35fc3030d7d 0x28de0ba86eb146e 0x2dc626789c50afd 0x22a25bbc31b01a5) (w 0x39a5bcc8990a8e 0x2df608a8b7b833e 0x29da5bfc3b50d31 0x16025c0c7f10e62)) (q (w 0x2e0e1e489e993d2 0x33a5c2c1550311 0x81c4b34b8780fe 0x1fdc3bb8aef10b6) (w 0x89459e8b6d0f06 0x1e0e255850706da 0x24824b3c20710b5 0x196c31f89110f06))))) (q (q (q (q (w 0xf641f984050a0e 0x5c41b68643142a 0x2bb61908aec8f07 0x2aa25c4c7f70e11) (w 0x1cf45754aa98642 0x2e2e5b6878b0f3e 0xdd432d4b8d92ae 0x2e461398b8f8a0e)) (q (w 0x2e2c4ab869105ea 0xfcc112824d1242 0x28540b885c500b6 0x190c488878311b2) (w 0x2e325c5c4050c7e 0x2e2c20289210d3e 0x18fc32188d91222 0xfcc1268a150f06))) (q (q (w 0x2e2e103818c8f07 0x41c55c4b8d9522 0x2e4e5c6885c9573 0x2c4c07481f30319) (w 0x4dc55c8b93164a 0xfcc112824d16ba 0x12ac190805b07b2 0x2672592c6550cae)) (q (w 0x81c5c68193010e 0x2c9455c884f1522 0x5c402d83d9044a 0xc8432a86570f06) (w 0xfcc1268a249523 0x2a4432189031226 0x2e34554884c944b 0x894126891302ae)))) (q (q (q (w 0x195c321805b07b2 0x2ae442e4a918caa 0xc841268aed1553 0x16c32b8655171a) (w 0x2aa2576c22507b2 0x2e3429f8aed0cba 0xf64112815709b6 0xc8432a865700b6)) (q (w 0x1e0c0b88a251522 0x236c572879c944b 0x1e0c1f98a251192 0x3a425d479d8c86) (w 0x75c4b1818d144b 0x2c1a548c39f0a7e 0x136c4278aa9820e 0x1f743fc877b1522))) (q (q (w 0x19c43f487ed0fd6 0x7f4580477b95ca 0x1dfa548c84d0fd3 0x1dec5c988a9020e) (w 0xfcc1cf8b8d1522 0xf6432b86550c86 0x244c55c8b928ef7 0x2c7c3bd86350cba)) (q (w 0x195c32183d902aa 0x2c0c198477b8caa 0x1e74135877a8eff 0x1e0c0b8805b044a) (w 0x10ac4e187908ef7 0x2745c3479d8aa2 0xe261c483989387 0x64a576c2f70175)))))))) (q (q (q (q (q (q (q (w 0x141c1ba8b018122 0x2e1e18683ca964b 0xd3c5c6cadf0999 0x1dee34f877a869f) (w 0x1e0c1f98ae516c1 0x101445986431162 0xe723bdc6450ef6 0x196a158c39b0562)) (q (w 0x8945c8439b8a0e 0xe763bd817100b6 0xe6a5c8c15506b9 0x1dec0b88b9386da) (w 0x2e5632e89f882e3 0x19045954b978a8e 0xece1d9866c9733 0xadc176866b1731))) (q (q (w 0x1dec0b8839d055e 0x2caa0b8c5c50f06 0x18fc3208273055e 0x196c1b683751616) (w 0x89449889510a0a 0xdb41ba8272873b 0xe7434882f50736 0xcca1cec05b044a)) (q (w 0x158c347477b93aa 0x22d2585c5c50f07 0x20c44668915163a 0x934347853f1616) (w 0x17140b8864507e6 0x171458785c515e6 0xeec58e88cc95e7 0x14044da8915116a)))) (q (q (q (w 0x1914348868f0a7e 0x934579865b09a6 0x134e0b885c507e6 0x19142558b5f1185) (w 0x101449186431226 0x93441f88db07e6 0x17140b8839d09a6 0x2c2e280865a95e7)) (q (w 0xc0c22b8a870511 0x128c3168627162a 0xce439587eb0e16 0x24f4489822f0202) (w 0x18fc32086430cb2 0x19144618b0b12a2 0x24c4579826b1152 0x9341ce84d3107e))) (q (q (w 0x161a1cec1710b8a 0x1aac49844d38aba 0xf2a395c39d02e2 0x1a7c3954a8796d2) (w 0x7d41e5439d873a 0x2bce1038b248e57 0x19c2587c36d1721 0x114c3144b2b9632)) (q (w 0x18c434544538c5a 0x3ec4c9468b8b76 0x2da605a80d496bf 0x2e4627584a30835) (w 0x1ea25ccc7dd0ff5 0x2e6e3378a7f94fe 0x13725cec55309ad 0x58c47c4b9f82c6))))) (q (q (q (q (w 0x257c4dd84ba9743 0x2e962b186929747 0x1974599cb330ce1 0x2ea64e984cc974f) (w 0xd7a5d5c7eb0f65 0x286a5d6c05900b6 0x16fa5d7c5fd0bfe 0xbd413b4bb18c6e)) (q (w 0x2ed602781909767 0xd7c1ae8bad1765 0x16fa5d9c15d09ba 0x1e2c31c879f0f72) (w 0x163a1a7c4cd069e 0x2ede296878b892e 0x179425f8b190ce5 0x1f743d44b1987ba))) (q (q (w 0x19cc53f85a48f53 0x168a5dcc5e70456 0x277c3fa4a439486 0x1ed65cc87b493bf) (w 0x263a3fac9b90fe9 0x1eda4c7c8af117a 0x2eac3bc47b78fa2 0x26e6248858c8ef3)) (q (w 0x29c25ccc55d0b19 0x2eae5d98a7182ba 0x1ec25d9c52f0b1d 0x21c54c47b19712) (w 0x14fc1cf895c9713 0x2ef651c84be9777 0x6323d5c7d10f55 0x196a5dfc191005a)))) (q (q (q (w 0xfcc2e64bc18d56 0x13325e2c24d1787 0xf6c20d4bb19762 0x2f2627184da978f) (w 0x2f2e016802f067d 0x1732517c2ef145d 0x128c3164bcd80a2 0x1af635e8002979f)) (q (w 0x7ba5e8c27106bd 0x2cc06a4bd3816a 0x291e1dc8a4697ab 0x2f5e1ae82f506bd) (w 0x16f25ecc9fb0d11 0x156c26d4bdb8b22 0x1d463a9875097bb 0xedc1ac82f703dd))) (q (q (w 0x2f86523835c97bf 0x12025f1c4a901ad 0x15c1ad4be5816e 0x29c61a08a7097cf) (w 0x6325d1c4ab1745 0x19743424be982aa 0x2fb620489fc97d7 0x2fbe1a4839f0d25)) (q (w 0x2b143ab4bf18c6a 0x275a562c3e30856 0x272c3494bf382aa 0x1a4a4e5c60716fe) (w 0x2bb25fac2bb076a 0x89413a4aed80a6 0x185e2f0861684eb 0xfc2207c3d9081d)))))) (q (q (q (q (q (w 0x13ac4cf43f187ae 0x9ce1128272933f 0x9da13cc22504f1 0x177c2fc4277844a) (w 0x92611182488bf3 0x268a125c2230495 0x178453049a3844a 0x2d4631f8b5094c3)) (q (w 0x28ba5fbc36517e5 0x1aac5854a2f8446 0x17ae2eb85ea97f3 0x97a2f4c5d70bd1) (w 0x874130425f843a 0xcae10f832a84c3 0xfea1f1c3cf07c5 0xf441fe43fb87a2))) (q (q (w 0x8de10d823687fb 0xf82302c5d90c09 0x176430143e1879e 0x164e2ed85928c07) (w 0x27da11cc21b0471 0x1f452f49f782ce 0x29e64468a7894bf 0x288a4e1c2131385)) (q (w 0xc645394bfb89e2 0x299e1eb8a6694e7 0x25925d7c5d9175d 0xd045d542f185e2) (w 0x1aee35d800292cb 0xa359c6b30005 0x1b1401440038d72 0x12e365804a8053)))) (q (q (q (w 0xab2070c6dd01c1 0x1c5415646b98e26 0xab638c82ac8d8b 0xe12195c7270655) (w 0x1d0c1c246cb8e82 0x1b763b1842a870b 0x10aa389c7650855 0x1dac21547158ed2)) (q (w 0x10ae3b6842a8e33 0x164a289c78f0a25 0x1f5431e45938f46 0x1d063eb863c8e4f) (w 0x19a231ec7d90c79 0x1f9433447438fc6 0x12e3fb804a8cd3 0x144a365c7eb0d95))) (q (q (w 0x1fac39345138fd6 0xa63e880288e4f 0x1baa3a0c7dd0e81 0x1d4c37f46eb8f3e) (w 0x1b6e3a986da8dff 0xe12070c75301c1 0x1f7c35c43858ea6 0x1b763ef86dc8d73)) (q (w 0x1b12359c7e10d65 0x1f8438946c58fc2 0x1c063ed87008e27 0x1d7a3a9c7db0ead) (w 0x1f6c19547578fb6 0xe3e580028657 0x1c52156c7cb0559 0x1e5436b47158f96))))) (q (q (q (q (w 0x1bd63ca86f48daf 0x1e4a3acc7950eb1 0x1e5435d475f8f2a 0x1c663ca87188d77) (w 0x1b4a37bc7470ded 0x1d1c36c46d38e8e 0x10d621a80168db3 0x5a1ebc3d7002d)) (q (w 0xf3400b474791ea 0xf661ec8016879b 0x5a217c42f002d 0x225400b443b8876) (w 0x1d9647580168ec7 0x5a3b4c8df002d 0x240400b476b91fa 0x1e3e47180168edb))) (q (q (w 0x5a3c9c8c7002d 0x20ac00b479591de 0x1e8e47380168f3f 0x5a3e5c8af002d) (w 0x212c00b47d1901a 0x5600a843e802f 0x10fa3eac86d087d 0x4421f400b8016)) (q (w 0x10fe44087d48023 0xf323a3c87f0e8d 0x8842c943cd90d6 0x164e42f87628443) (w 0x1da23b1c87b0ec9 0x22243b5476590e2 0x1dae446876c8ed3 0x1e4a3b6c8750f1d)))) (q (q (q (w 0x21f43ca478f90ce 0x1e56410879e8f27 0x1f2a3cfc8790f45 0x20143e847a390c6) (w 0x5e42080168f97 0x1f461178a270661 0x1cca3eac07b17d9 0x8b43ebc3250646)) (q (w 0x1f423ecc3390666 0x23e23e8ca3112d2 0x25240058011002a 0x128c1f684228fb7) (w 0x5640a788f88fbb 0x1f8639f83488fbf 0xb2412547e38ffe 0x1f961368a5f0546))) (q (q (w 0x1fae08881210b25 0x175c16184491435 0x16123fbc5a50b4e 0x2544f848058922) (w 0x26344af409587be 0x5640a787a2901b 0x210613585c89057 0x19b2425c75507c1)) (q (w 0x25a44be85a50c62 0x12bc2568ab690cf 0x21b65a684c090d7 0xcca43fc06310d5) (w 0x220651889d914b2 0x1cca44acb23160d 0x1ad2128c25104ae 0x150c52942578272))))))) (q (q (q (q (q (q (w 0x231e06e8198915f 0x52a46fc25517b5 0x1cca0a5c0030dc6 0x86c14548e3864e) (w 0x159c56448e7843a 0x67c0b080e691d7 0x1140a548ef8226 0x5e414780ff01de)) (q (w 0x1c4447386ed02f6 0x12ec034887e91cf 0x1af243fc0fb02f6 0x15ea47ac06900c6) (w 0x150c45788fd938e 0xc9c09c83489203 0x94c127871d0d7a 0xa4414782310456))) (q (q (w 0x289e19483488457 0x23d41154a538272 0x150c2bd422b94a6 0x265c4b184ba91eb) (w 0x15ec3cc879713b2 0x2ade2b287da94b3 0x5d2564c11311f1 0x16fa075c13901d6)) (q (w 0xffc4b84b0784aa 0x15b42b387da9647 0x2fb631a83469757 0x35a5fec2530695) (w 0x2f525ffc09d0106 0x4f412b4bd580ee 0x137e0b384de84af 0x1e72600c5dd0cd9)))) (q (q (q (w 0x288a601c6710cbe 0x15b426c4a2382ce 0x301e3308670980b 0x2f565ff8bd511f1) (w 0x30260b0816711f1 0x243a5d0c16b1741 0xb8c3424c0b8ca2 0xf3c25c4c0d85c2)) (q (w 0x5a426e4c0f87a6 0x1b743e185ea9823 0x1ae438f4c138bae 0x16a601285a88e3f) (w 0x1dbe24486dd0edd 0x1d6a60ac2c30bd5 0xf3c01283e10d7a 0x305e27284da8eb7))) (q (q (w 0x1a4a60cc69b0d1d 0x176c2d24c1b8776 0xe041958716983b 0xb8416f834c8657) (w 0x30062eb8c008703 0x1e9e2f283dd0f4d 0x19b260fc6070c55 0x2cd62f28443166a)) (q (w 0x2f6a610c0470b7d 0x5ea611c2e305be 0x309e0348c2581fe 0x12ec26083dd10d5) (w 0x12c3724c29981e 0x11ac23885ba8097 0x30860228c2088e3 0xd22391c6b50e45))))) (q (q (q (q (w 0x27944a24c2b8c72 0x30be2c885a2985b 0x12222d4c2310b51 0x1f1a618c429084e) (w 0x30ce2eb8c150e3a 0x30d62ee85d90d05 0x171a61bc6511221 0x30ee3038c39880a)) (q (w 0x1a0a61ec4a70839 0x30fe2a4857f08d2 0xf1260ec5d71839 0xe41eb4c418746) (w 0x2d9e0318b669887 0x12ea622c0230519 0x1d8a06fc0ef01be 0x311e00580150022))) (q (q (w 0x1a62624c2c30ce9 0x192c61b4c4b8c0e 0x31363758174986f 0x310a2e7c6070b9d) (w 0x5a41b042238446 0x3bc35a87729887 0x18c0358c290912 0x1dcc2444c4f981e)) (q (w 0x143c2d0866c98a3 0x1ad443587670972 0xa4414780df008a 0x309c6008c4f02f2) (w 0x1dd2287c467181e 0x111c04d84890db2 0x313e33286848db3 0x34a629c60d0d1d)))) (q (q (q (w 0xf6262ac0b7092a 0x1f3c3014c57802a 0x316e241842098b3 0x31762bd879b02f1) (w 0x135c26e853f026e 0x129c40a4c5f89ca 0x318e30385c898c3 0x319618283090e35)) (q (w 0x319e305826f0b91 0x5400580110ed9 0x265c3434c69923a 0x8245ea4c6b8e92) (w 0xc0c25388ef17ab 0xf12636c30d1032 0xab43a283af875e 0x1e643a8897d180e))) (q (q (w 0x251c44185810f42 0x247a637c309060a 0x21fc4874c7198da 0x5a437689ef182e) (w 0x197c33887f30fda 0x23dc4a388830f3a 0x319243fc53f123e 0x6d41c185510ebe)) (q (w 0x1fcc3a886ff078a 0x109c2f284470cea 0x216443f855188ce 0x220c637846718e2) (w 0x1d7e46b8939128e 0x21fe3d087510795 0x1d2c1e54c6f8b02 0x143c6054c718f4e)))))) (q (q (q (q (q (w 0x25f4374870d166a 0x1d2c3a689d912d2 0x1d7c63788830796 0x1d441d7450f9272) (w 0xc1415687450f42 0x15ec3cc897d180e 0x143c1848883128e 0xebe43f857a855b)) (q (w 0x286a156c50f055a 0x1e643a887a71882 0x1ea456a450f8f42 0x110c33687ed13de) (w 0x143c2c0876f0bca 0x251c4418c17121e 0x3102287c65d11ee 0x143a3a2cc071382))) (q (q (w 0x14fc18683050612 0xa3a287c5430a92 0x2a6e1e4875f9536 0x239c56ac7f315e1) (w 0x243c638876f00d6 0x251c43f8c170b02 0x150c2a4853f11ee 0x247c46b81690a1e)) (q (w 0x24e4156865d161a 0x67407b81b2855b 0x319432f86f50d76 0x2d9c0758c070ce2) (w 0x1e6437686ff12fa 0xc9c1c240eb8f42 0x19c436287f30742 0x122432f85110ee2)))) (q (q (q (w 0x160423385510f3a 0x220c636885901d6 0xc3448f88f7128e 0x216207bc309060a) (w 0xab2075cc6d01d6 0x300a07bc93901ee 0x1d2c4b4897d166a 0x21fc2c084670796)) (q (w 0x24e407b88f7128e 0x251c44180ea81ef 0x15ec43f857b11ee 0x3ae156891f01ee) (w 0x8c403485a90051 0x160435a8443088e 0x1ea44f38a5316ce 0x1fbc3f8873f0dda))) (q (q (w 0x179433687f30fda 0xc1418487171436 0x8ac2f2842a8053 0x25d44be870d0cda) (w 0xf243a4874b0e9a 0x19742a485430052 0x27e2014c745074e 0x197401480f791fa)) (q (w 0x251c44182ad01d6 0x171a014c93911ee 0x5a427040eb8c0e 0x2552115c4050a7e) (w 0x129c40c42ad9876 0xe16181830d0c5e 0x1e644be8af10559 0x250446b822b0af6))))) (q (q (q (q (w 0xeca115c9390ba2 0x286c2f1890f07ba 0xc14184838518be 0x251c44182870502) (w 0xe9c32e840511ee 0x25542a185490e8a 0xa062e889411876 0x16042fd85e31651)) (q (w 0x25f44f386850cda 0x1d243a5874f132e 0xa0407b42878cba 0x19741d382870792) (w 0x8ac61d89550d5a 0x15d401485d11282 0xa649c866b123e 0x8ae203816b09b9))) (q (q (w 0x1f6c24c83e50835 0x135c26e8565009a 0xf12140c4071646 0x12b425c428798d6) (w 0x1ba43a683c4855b 0xece3c3817a870b 0x1f6a287cbd90791 0x309a288c5350a4a)) (q (w 0xa44d345518dda 0x30245d584d88053 0x1d163d8828e8b53 0x174446f846d0b7d) (w 0x3423d8c2550b22 0x10823f7c0d703a6 0x12643ed487f880a 0x80c01448e7891a)))) (q (q (q (w 0x2a5654a8af08053 0x15ea594c8fd12b9 0xe140bc4b3588ce 0xece1d983c89757) (w 0x1a3a5ecc65d1619 0x302e34f8c098c0e 0x1c62620c3bd0d25 0x1d9a62fc5490a86)) (q (w 0x29622a1c5490a86 0x282c3844c6b81f6 0x31be3ff868898db 0x164412a87450b7d) (w 0x5a44eb47458ba2 0x31ce243858098e3 0x315e1ff840718ad 0xd2263ac31501a5))) (q (q (w 0x108a63bc74912ea 0x31ee24d8c7987d2 0xf2a63ecb370795 0x15b426b49c19382) (w 0xfc420f4c7f87fe 0xbe41394c81945a 0x2d12139c5cd0b8e 0x159c26b42f98dd2)) (q (w 0x31ee0418c7a968b 0x320e03b84a70841 0x321621080310831 0xd32643c3f10831) (w 0x276c25d4c8992ea 0x15ea645c57b13b7 0x13420d4c8d93ce 0xfa424d841a991f))))))))) (q (q (q (q (q (q (q (q (w 0x17ec5ed4c918106 0x32564ec84b89927 0x1362014c6450051 0x1a0a64bc40702d6) (w 0x1a0a4e3c57b138e 0xed43484c998cba 0x326e18d83150576 0x34a64ec60d1629)) (q (w 0x1a4264fc315016a 0x18b2650c60f077a 0x166c25c4c9b9936 0x329611b85a69947) (w 0xaea653cc230791 0x18ac5bf83190626 0x11c6238857e9953 0xfea654c6071951))) (q (q (w 0x1d643e243fb8092 0x12e23e2c5e907c6 0x2582655c7ad1492 0x25f44ec85e507ba) (w 0x2cd659a858092c3 0x309238fc71f061d 0x96c1a34c2580ca 0x9741a54cad874a)) (q (w 0x11a423285ba995f 0x34a238c47108d3 0xf2a015c0d50056 0x98c1ad40d38616) (w 0xfdc12e85be9963 0x32ce2b284d687ef 0x32d61ef80ff0981 0x1a042e3839d0b91)))) (q (q (q (w 0x14f42188538873b 0x14f60fe857a8a73 0x2ea65bc5611371 0x155c0f581e905f6) (w 0x1c9c3fc40bb886e 0x21c08f81929973 0x5340a985929977 0x2b743fe8684997b)) (q (w 0x13bc0ab89f2997f 0x2f360278bcc9983 0x330e1af804f031d 0x27162bd89c50995) (w 0x1fe2662c15d09b5 0x2574663c65d1576 0x332e3198b0c9993 0x15ec3cc89d915de))) (q (q (w 0x333e0ae84dc999b 0x642668c69f0cb5 0x1cc1068cd382a6 0x634026819299ab) (w 0x2c3431989c499af 0x336e0ab818c99b3 0x1d56357875507c5 0x35a4bfc97f0ce9)) (q (w 0x4642c94cdd8146 0x5c42e44cdf821a 0xedc5874ce18b8e 0x33961f98b6c99c7) (w 0x164a673c1130b25 0x2d22095c12b022e 0x2b442bd4be797ce 0x33a64e985be95a3))))) (q (q (q (q (w 0x9da675c1950365 0x128c3174ced85da 0x1ed63da868499df 0x2712673c12519cd) (w 0xf2a678c5410962 0x96c4714c499892 0x238e1a6834914a6 0x13ac679c4a30b19)) (q (w 0x143628684ba99eb 0x33de10e821f068d 0xcca67cc1410999 0x31343984cfb8642) (w 0x21b64368174989b 0x2a6267ec1f516e9 0x7dc2c04a99810a 0x3406101817499ff))) (q (q (w 0x2632681c0fb0981 0x33e2682c547074e 0x14f2683c3d307a2 0x28e41994d098a8e) (w 0x1a5417f81ee9a17 0x34364b98ac685ff 0x343e25184eb0b09 0x344609383eb0985)) (q (w 0x162a689c2110b0d 0x10042e34d158952 0x28a2308c6111a2f 0x1f4c5714d1989d2) (w 0x2b8e1ea83d30642 0x346e306855f0d29 0x347600a800b0799 0xcca68fc6a314b5)))) (q (q (q (w 0x41c1994bbd977a 0x348e2b186949a43 0x349630685710d29 0x161a643cc85190d) (w 0x1f843c64d278946 0x34ae043818a9a53 0x1372696c6c90f5d 0x139c26d4d2f87fe)) (q (w 0x34ce0808b589a63 0xcca69ac20d1509 0x27ca69bc7d30e52 0x22c0c449f389da) (w 0x41c5de4d39841a 0xf1269dc3cf07a6 0xc341e44d3d98ee 0x35062028a2c9a7f))) (q (q (w 0x224c11785d10b4d 0x19041ba88ad11d2 0x302c32d88ed0c8a 0x23b61ea83cf0d3e) (w 0x2e526a1c38b0d25 0x2e526a2cadd0ffa 0x23fc6a3c65d1972 0xf541e9853f0ac6)) (q (w 0xe9c3424d498642 0xf440a084d09a97 0x15744704d4d87a6 0x3546108858c9a9f) (w 0xa826a9c40b09b1 0x13c426e4d55863a 0x13b426e4d5780ae 0x356620685cd00ae)))))) (q (q (q (q (q (w 0x13726abcd570b99 0x8542c44d5b80ae 0x2bf44dd8c0e9abb 0x26ee1e8864311ba) (w 0x2e526afc20b0b11 0xe9c1a44d618a7e 0x20a26b2c3211ac7 0x25cc3d58d0711da)) (q (w 0x14fc60787770efa 0x23b632189bb11ba 0x26ee1f8848d0845 0x3526b3c4830aed) (w 0x1ec0c542f185e2 0x157427584de9ad3 0x35b624e85869ad7 0x106a28cc51914b9))) (q (q (w 0x162a52ec49707ce 0x83c2c74d6f8946 0x267c52680109ae3 0x35ce2ad8584949b) (w 0x23ce47980111a39 0x1f7268ec15b1aa5 0x29745264d53810e 0x293603d815b080e)) (q (w 0x161a52ec1f502e9 0x155c4794d758ac2 0x197457148f38ac2 0x14bc69d884895c7) (w 0x191445683211aef 0x22b26bcc52711ba 0x1aac6b84d7b8c8a 0x5046944d719af2)))) (q (q (q (w 0xe9c6a783211a9a 0x2314414856311fe 0x35c429685850a7e 0x353646288f70d56) (w 0x353e2938d7711b9 0x23ec6a78d490b09 0x23dc19086ab1a9a 0x82c2c34d49918a)) (q (w 0x35246bd4d4d8a5e 0x5046b24d4991ee 0x35462b18d509a9f 0x190c46e81011779) (w 0x23dc1e783d31052 0x35c646288ad0642 0x21243218d3b11b9 0xc8447b8d71042a))) (q (q (w 0x163432288c5115a 0x1aac47b8d4911e6 0x4441e6484991ee 0x1404251884891e7) (w 0x80c699484991ee 0x34ce27d882911ba 0x34ee1138a310661 0x31ba6a4c7f10ce9)) (q (w 0x355c1394c6f8e7e 0x4844794d57880a 0x28a4593882891e7 0x18fc47d8ae311fe) (w 0x13c44628645115a 0x2b8c32188dc95c7 0xf4c2a38d4695c7 0xc8442488e507aa))))) (q (q (q (q (w 0x141c6994d47918a 0xf446a388ff11da 0x238442488e5118a 0x23ea424cd7b15c6) (w 0x35a424c8490c7e 0x18b2462c4a1014a 0x1a6c65048ed891a 0x23c4434871e95c7)) (q (w 0x212642488f68e3f 0xf12434c2270b55 0x75c0c848f183fa 0x351e25184229a67) (w 0x21246b8c36d11ed 0x35e613582a29aef 0x35ee0ac807b0321 0xd82661c1591985))) (q (q (w 0x2b9447d4d7d8776 0x196c31f869f11fe 0xf4432188dd0a0e 0x21246b888f711ff) (w 0x63c04889649aff 0x57411589ed11e6 0x23842748d771092 0x5741ae48f39afe)) (q (w 0x325a6c1c8491b03 0x108a6c2cd7b03ae 0x276404887991ace 0x2eb40b88c0f04ee) (w 0x57426d84dd0a7e 0x360c17a884909ea 0x35fc4708d7711ee 0x21240ae835f11ba)))) (q (q (q (w 0x23cc6bf88e11aee 0x303e2828bc091e7 0x23944248d6786da 0x24421148f391e6) (w 0x23ce47988f69aef 0x63a6bfc20f0319 0x333a018c031006e 0x104c6994d8780a2)) (q (w 0x5745cf835d09b6 0x36141e6441386da 0x57401884131b06 0x104e47985071092) (w 0x239420988ff11c1 0x642209c8f717f2 0x157c62948f38122 0x6960d280e691ff))) (q (q (w 0x104e4248d710825 0xfc2629c0890545 0x34ce20c8c8508ae 0x32726b8c101130d) (w 0x3276351842d0922 0x1d926c1c9910695 0x2434008800b002a 0x36261da8b469b0b)) (q (w 0xc6c18a82bb071e 0x14bc05281c69b17 0xe8406d87329b1b 0x1cce1a38cad0696) (w 0x108c23d8051081d 0xeb450d4d8f8832 0x19744c04d918756 0xa9c17682a29303))))))) (q (q (q (q (q (q (w 0x16fc173825e9b27 0xdac32d425f8b76 0x2f962478be49b2b 0x1af24e3c65d138d) (w 0x1e526cbc0f50212 0x20e40058011002a 0x122c24b80109b33 0x367652386909b37)) (q (w 0x25d40a089910691 0xe1c15d4d9f92e6 0x1f5e3eb83329b43 0x622515c1531455) (w 0x2ff411c4da3811a 0x1c5c35d8701028a 0xb1433a4da58e36 0x369e4be8a310662))) (q (q (w 0x29b26d4c46507f9 0x222a6d5c3a70a8e 0x87c1984dad8d3e 0x21845818daf8436) (w 0x191455288609607 0x36c632e821b043e 0x36b46d886a5110d 0x323664687309b5b)) (q (w 0x9ac1ad4db19b5e 0xe161c281749b67 0xeca5d4cba90b7d 0x2c3a1d9c06b061a) (w 0x5641af4db5873e 0x2441534db784d2 0x12a410c80d49b73 0x27d64fa84ca9b77)))) (q (q (q (w 0x1a426dec06b02f5 0x1ce43424dbf8c0e 0x151c3414dc1874e 0x19144414dc38cba) (w 0x21845188dae9b8b 0x18344764dc79b8a 0x21bc321888291db 0x3726575888a90df)) (q (w 0x141c2bb84831b1d 0x1a4c1ed86070a7e 0x29244f384b90d22 0x36bc44587311b5a) (w 0x87467b839f15d6 0x12ac6e28861098a 0x181c1ce4cf790de 0x87434f8dc8873b))) (q (q (w 0x2e926e4cdc510c2 0x2b344458dcb873e 0x372467b887715d6 0x220c6e28861043a) (w 0x33dc6e3873699ef 0x371e282865a99ef 0x33dc4328b931105 0x2e4c6d688829727)) (q (w 0x1cc452484ba9727 0x28ee51d84ba99ef 0x404255821b043e 0x2e4c40f8dc510c2) (w 0x140c506421b90de 0x21be2818b00843f 0x622506c0911709 0x279c3dc4b018122))))) (q (q (q (q (w 0x2e4e36487ba970b 0x2b1a6d6c0910315 0x30fe61f84650c66 0x21da581cdc51605) (w 0x1a4c29f855b1b62 0x86c4398b03073e 0x2192581cdc510c2 0x4dc1a9839f069a)) (q (w 0x156c5ee865b0d26 0x86c439821d09da 0x219627a8a28843b 0x21dc5818203103e) (w 0x36bc3948975043a 0x86c4398dc510c2 0x1b2456a421b8d3e 0x37144308daf043b))) (q (q (w 0x18fc443821b1116 0x207e1f9841e8437 0x18ba430c15113d9 0x220a439c5f3093a) (w 0x104c414421b8436 0x8861ea82208827 0x104a1eac36717cd 0x1a6c6df48299a0e)) (q (w 0x2186279886090ef 0x35023eac5030fa9 0x140c6a9488389e2 0x222e10b8d8c910f) (w 0x3272526c4f31499 0x143f24b038872 0xa0627282808fcb 0x2521d9c1ff0765)))) (q (q (q (w 0x7dc6354095820a 0x4bc003813497cf 0x4d62e888de825f 0x32023f2c07d0fc9) (w 0x206246fc41f006e 0x23e2635c8a5011e 0x72a64ec8a500fa 0x2b3a22cc45508b2)) (q (w 0x1b241984acf8b22 0xa2a6a0c3211a0f 0x174461182eb18da 0x1aea611c13504aa) (w 0xd2c0128c2101b6 0x25a44ba83350b4e 0xc8438587091462 0x8bc2c883411092))) (q (q (w 0x1c2610d82550ba2 0xf8432f84af0c79 0x842248c150d76 0x1ebc2d385a50fee) (w 0xa3414580431a82 0x1ae43ac87c30e12 0x1ec41a088490e36 0x164412a85d10b7e)) (q (w 0x176411783211846 0x18f2384c21b026a 0x18f225ac667096a 0x1d4c33083e110d6) (w 0x86c22487671826 0x1abc256884a87c3 0xf8433384b50c7a 0x169422482c30e12)))))) (q (q (q (q (q (w 0x21246a087af0b4e 0x4d42ec87b10682 0x16fc14680430516 0x86c2c882550ba2) (w 0x12d611a833487c3 0x360a3aac21b0ea9 0x163a3acc97512e6 0x34b42d347b1894a)) (q (w 0x26244af4c13866a 0x2cca60ac1751313 0x1c8a599c6350c76 0x1c7e10d830f0e3e) (w 0x1612391c937188d 0xa8a611c4a309ee 0x4ca623c07904d2 0x153a099c00d000a))) (q (q (w 0xd2a2a7c7130f22 0x12e2389c1430652 0x1cd64be89d90e6a 0x86c35786df0215) (w 0xdbe1b78b008217 0x1b7e0a8810f0319 0x2992309c6130d31 0xc84545479186d2)) (q (w 0x50c0a2810a98db 0x14bc2c54d2d8282 0x157c2c54d41893a 0x7fc0694d538916) (w 0xc8463b83c281a7 0xb5c6d04c77874e 0x28240e381c905f6 0x1140a442fb83d6)))) (q (q (q (w 0x136a0a4c349068e 0x10145ce4a0982c2 0x360e10881e8973b 0x286a6c6c76107f9) (w 0x368610d854b0a9a 0x2a4b6c32312d9 0x306a24fc49f0926 0x86c20a4daf8d3a)) (q (w 0x2ebe10d8bae882b 0x9423ecc21b0fb1 0x86c3fb42518436 0x1abe10d86ae8fef) (w 0x1aca001c21b0005 0x86c43546b38436 0x1af610d86bc90d7 0x1aea35ac21b0d69))) (q (q (w 0x86c38d46bb8436 0x1c7610d871c8e37 0x1ae238bc21b0e2d 0x86c36246b98436) (w 0x30a610d8c288d8b 0x286a0a5c21b0295 0x86c1954a1b8436 0x319610d8c648657)) (q (w 0x30ca3adc21b0eb5 0x86c12b4c338436 0x238e10d88e284af 0x3642399c21b0e65) (w 0x86c3eb4d918436 0x365e10d8d968faf 0x27ca10dc21b1b49 0x13a448f4da582d2))))) (q (q (q (q (w 0x13fc41744e99076 0xa92274c4e909ce 0x20b26d8c07904d2 0x24426dfc90309ea) (w 0x46447c4dc58d4a 0x1c1c1304dc9821a 0x1aec38d4dcd8d76 0x1dbc1858a1a9b9f)) (q (w 0x374e31f883c9ba3 0x2c12274c4e91b7d 0x8bc44c4dbf8202 0x185c3154dd5922e) (w 0xb54164862a9baf 0x1b3e35786ce9bb3 0x1aec3814ddb80de 0x151c52c42398472))) (q (q (w 0x37762a08c8a8e07 0x30526efc5470d11 0x12643134de18282 0x1af42154de38be6) (w 0x36c02384651bcb 0x257c2bb802507ba 0x279c25d84b90992 0x1fec3fe89d91562)) (q (w 0x11962a384ab0ff2 0xf2c6f3c3a118c9 0x58c26d4de9878a 0x37b611783349bd7) (w 0x37be152802f053d 0x4046f8c0f91099 0x37d61b28bd69be7 0xcc419980230471)))) (q (q (q (w 0x91e12385aa8473 0xe5a0a3c6b3028d 0x17321cbc2af056a 0x2a12206c26d081a) (w 0x36c0854a8589e6 0x15142a087669bef 0x37ee17186029bf3 0x29da6fec36b06b9)) (q (w 0x29de4be8a31020e 0x130a6ffc2d9015d 0x38061f5812109fa 0x380e19081410691) (w 0x38163b3875707f9 0x64a703c15d06bd 0x2b32704c19101c6 0x2ebc3424e0b84aa))) (q (q (w 0x383e11783389c1b 0x8bc3858a311581 0x5043ac4e118516 0x363635e8d8c8eb3) (w 0x1b0e1b083f30d85 0x132a709c1190311 0x15c5da4e158286 0x1aac2548626976b)) (q (w 0x177c2f08ce11256 0x38660ae81909c2f 0x386e02c805515a5 0xacc18f8e171291) (w 0x4341ec4e17856e 0x3876109818b0232 0x17844958ce11291 0x172414b8bf89c3f)))))))) (q (q (q (q (q (q (q (w 0x387c70b85e11292 0x387e0aa89a89c2f 0x108a710c0910a06 0x77c0e44e23811e) (w 0x15ec07481f303bf 0x10cc4868537112a 0x14f442b8575087a 0x279c321853f129a)) (q (w 0xe641cf83c30e9e 0x1914348868f117a 0xc0c15c85e10566 0xae64a4869f0c7e) (w 0xae449586a10f05 0x243215cc9490bc2 0x253445e8433964e 0x10f631f86450c86))) (q (q (w 0x24aa3c1c9eb0785 0x190c486492b8d56 0x389e21e89489c4b 0x2bc2714c6a50cb5) (w 0x38b63a58e2b92fa 0xd7a717c3a70786 0x2532718c37502aa 0x2354181863f1c5e)) (q (w 0x252471388391c62 0x384215cc2b912a2 0x38462e88255045e 0x22f2718c08d0841) (w 0x24dc7088e338c8a 0x228c70b893f0606 0x10cc4a649378c82 0x20e445e863f0c86)))) (q (q (q (w 0x24dc46a836d06ce 0x55459388388867 0x25341af88bd121a 0x10cc31f86450c86) (w 0xae615c893711aa 0x2522219c4a70c4d 0x13cc71842b98572 0x1b3e367806c926f)) (q (w 0x2ec61fc81451761 0x2e92708c2030791 0x3d40a34e358776 0x13c14c82769c6f) (w 0x356e02d8d5a8533 0x252271cc39f078d 0xc0c1e54e3b8c8a 0x38fe32a8bb49c7b))) (q (q (w 0x24346908857040e 0xd0415b8279052e 0xc8470b874b1462 0x252471d88bd0572) (w 0x38fa42bc9490c86 0x9e442b8e3d03e6 0x252470b82b70682 0x136a42bc2b9052e)) (q (w 0x13d40c88b1f03ae 0xadc70b829902ba 0x215c46a82b9052e 0x237c0c74e3b9292) (w 0xa5c32182b70532 0x385c1348e3b081e 0x235415c86410872 0x23540aa894910ae))))) (q (q (q (q (w 0xe6c4a4850710ae 0xa5e15c82971292 0xa5e14b8e271071 0x10ca14ccb271299) (w 0xadc18f85df0bc2 0xa62219c2b3052e 0xa664a484330d4a 0x9dc18f850719a9)) (q (w 0xa5c13a82b306da 0x252470b82b9056e 0x252471982991072 0x380a13ac9491c4a) (w 0x9d4314429794f6 0x1a2214cc5df0bc2 0xe9c68289910fc6 0xa62159c5470282))) (q (q (w 0x1a7c14c42b78d4a 0x7cc66d891c8573 0x22542c0854701d2 0x2bc43f889e70aee) (w 0x120c3218655121a 0x178413a82990c56 0x254415b894d0bbe 0x9d632288bd0572)) (q (w 0x22f412a8c6d1671 0xdd41b988d51146 0x338449f827506da 0xadc4a682990bc2) (w 0x2baa13ac2991256 0x10f441c4299849a 0x151c2bb427584ea 0xae625584b8856f)))) (q (q (q (w 0x1f8a18fc1550061 0x5045ca898d1322 0x27541984433874e 0x10f61908e0b0873) (w 0xcc22efc22f0661 0xc9c1a345e18646 0x15242fe86828fc7 0x157427185869073)) (q (w 0x1ae43e148578a56 0x1f0e35d8c648d73 0x169a451c15f16f9 0x1c7245ec23107be) (w 0x13ac26948d585ce 0x243606f814a89a7 0x247638b82530d69 0x1af2495c65f0cd9))) (q (q (w 0x19ba49fc13b027e 0xd8c1ae494d8cc2 0x263610183c492a3 0x161a53dc1411745) (w 0xe8c38d4b3989ee 0x12ac39a4b7d8752 0x28ae0398a2a99b7 0x384a70bc11b06dd)) (q (w 0x51435a4e13810a 0xf0c13e8acc9c4b 0x2ec612e8bb084fb 0x389e17282eb0b79) (w 0x5260a480030dc5 0x36b2371c2051a7d 0x42435a4d3f89e6 0x9d613a89489c67)))))) (q (q (q (q (q (w 0x2526031813f02ed 0x376a71dc3b10719 0x158c6d74e3d8086 0x1af41fc84cc9b5f) (w 0xbdc13b4e3f927e 0x35f41dd81ef00a6 0xf7425c4e418416 0x211c6be885c9c87)) (q (w 0x39062b18e409c8b 0x1534264846d1931 0x1be0ff806e9c8f 0x35423e80b3081d) (w 0x128c2844e49883a 0x1322725c41f083a 0x1a8c34a4e4d9b52 0x393e30385630776))) (q (q (w 0xa32728c5e70cdd 0xf3c3aa4e538092 0x39564eb88c28eab 0x153432e8cdb0855) (w 0x8cc19c4e578a96 0x1be021806e9cb3 0x396e10786a9043d 0x106272ec6a31add)) (q (w 0xc9c38d4e5f8946 0x17b62f6862e9cc3 0x3112138c2710b99 0x8c1484c45803a) (w 0x176c3e94e63803a 0x8a419c45db8bba 0x104c0848e369ccb 0x399e331842a9c6f)))) (q (q (q (w 0x39a6344868708da 0x172735c413028d 0x1d4c1f14e6d8166 0x85410f43e38e2e) (w 0x39be281818c8ea7 0x11c738c0db1cd5 0x1c5c33387d29ce7 0x39d631a866c8ccf)) (q (w 0x1d4a029c05304ed 0x10c7294e778a62 0x39e601f828c9ca7 0x39e273dc6a91ced) (w 0x394e72984cd008a 0x162273cc20b1add 0x8941ad4e7d8a62 0x5541078e6e9cff))) (q (q (w 0x289e0a18a269cdf 0x261215dc2750575 0x9d4533498584ea 0xe4613a839094cf) (w 0x2c521c7c275071d 0x9d44e54b1584ea 0x28be13a8a2e9397 0x2fd2523c275148d)) (q (w 0x9d45f04bf584ea 0x2e13a800a97c3 0x52008c2750021 0x9d4654401584ea) (w 0x326e13a8c9a9953 0x293262bc27518ad 0x9d46ce4a4d84ea 0x362e13a8d8a9b3b))))) (q (q (q (q (w 0x127a6cdc2751b35 0x9d417d449f84ea 0xbee19387d284eb 0x7f421584430b01) (w 0x94209810b0d7a 0x3a060a687688fa7 0x1e8a17dc66105f5 0x5941ac4e838016)) (q (w 0x3a1e1d2871a9d0b 0x1e3a744c4a30b09 0x1da2745c00b002a 0x366c0058e8d802a) (w 0x39f26cdc4970916 0x351a73ec20f0a06 0x447414e8f8122 0x369c11c4e83802a))) (q (q (w 0x8fc2f885aa9d23 0x2c00a85929d27 0x3a5e6508bf49d2b 0xaea74cc5910b49) (w 0x4044134e9b877a 0x11245624e9d9156 0x97e610825e9d3f 0x20f2750c6350661)) (q (w 0x83c4374ea38ce2 0x2c0088e8c9d4b 0x36b62818dac9d1b 0xcc411c82bf0785) (w 0xe942db82608473 0x16de26383490696 0x22d2753c21510dd 0x19c2754c8310202)))) (q (q (q (w 0x2444fe4ea19d42 0x7fc4014eab8a06 0x3a3e2818e8e9d5b 0x209217fc3bd05fd) (w 0x3abe58b881d020e 0x20ca758c20b0b15 0x1332759c8b70202 0x60e09b8183103e)) (q (w 0x2142309c3bd0c25 0x19fa40fc207041e 0x81c5804eb58722 0x3ae610388429d6f) (w 0xa924d4c5031351 0xe3c5104ebb863a 0x275a510c3b9148e 0x140c0c74ebd826e))) (q (q (w 0x82c7574ebf8122 0x3b0e03081789d83 0x3b1608681190f3d 0x3b1e18983190575) (w 0xec415d4ec98542 0x11ec3474ecb876e 0x3ad223dc40f08f2 0x385a30dc61b0c1e)) (q (w 0x129c4044e17840e 0x73418883909d6b 0x3b3624d80a501ae 0x3b3e5ff83f11c91) (w 0x39e213ac19f04e9 0x197c2894e798ac6 0x3b4e1ef86b49da3 0x38da76ac2330661))))))) (q (q (q (q (q (q (w 0x18a276bc0470202 0x31a76cc6070632 0x4474a40c7860e 0x3a2e0088e8a9d2b) (w 0x9d276dc2691d09 0xb9c1304275829a 0x3b762818d7a84c3 0x32c26b4c5031ad1)) (q (w 0x256c122838f1d96 0x57c0b2879e9963 0x3bc07f86bc9dbf 0x9d600982749dc3) (w 0x390a4d4c0911351 0x55475f4ee393b2 0x35c169824a9dcb 0xb141984ee797fe))) (q (q (w 0x1a146fd83c29dd3 0x1aa4248858a9bf7 0x3b2c59682ba8b17 0x3bb61b48e209dd7) (w 0x373a777cc0d0785 0x378a778c0f50212 0x21ce1c8887305e6 0x36b2517c3b1145d)) (q (w 0x9843444ef3842a 0x46c7534261959a 0x35fe0aa8d7e9d4f 0x19144424ef59366) (w 0x191445a4ef790c6 0x3bd677a8ef9925a 0x3bee0b2815f11f1 0x8ec77ececb06b9)))) (q (q (q (w 0x3bec5ef838f067e 0x22fa5efccb10c8a 0x82c5ef8eff97f2 0x3c060748ef70a7e) (w 0x3c0e42c80fb1075 0x3bd47808eaf0c8a 0x151c77c80e90a8e 0x230c3508c1a9deb)) (q (w 0x3bdc1058bdf117e 0xaec072838c9e03 0xcfc4ad823b11f2 0xd6c1318269071e) (w 0x28864aa8a2112a2 0x2882782c6a11615 0xf6c20e4a218c8a 0x3c2634f86929e0f))) (q (q (w 0x288446183bb117e 0x3c0a785c53f1dee 0x3c36322895517ee 0x3c3e4618bf31d5d) (w 0x3a477a8f0b1e1a 0x2f7e1058bde9deb 0x2f5c1ae838f03bd 0x15842ab87db0a5e)) (q (w 0x82c6588bdf1df6 0x2c0441d41df9dee 0x3bec5ec81f30406 0x254c0ef892d1962) (w 0x3bd40748ef70c96 0x271473989dc83bf 0x3b941b7892d03e6 0x3c0c07d810502aa))))) (q (q (q (q (w 0xd0425581df10b2 0x41632280e91dea 0x2c9441241df9dfe 0x3a45ec81f30406) (w 0x3bd40ef88b51426 0x3c32082c105117e 0x3c020efc0e91442 0xdbe46180e90ac6)) (q (w 0x3952510c1551ca9 0x1e5c4b9895f026e 0x20941018bd78af6 0x77c1b788b51442) (w 0x3c3c77b8ef5020a 0x41677b810503be 0x151c0efc2031619 0x12ac4ed8d0886df))) (q (q (w 0xf7404c89f093b7 0x12ac5d389a69443 0x324c34c4bdf820a 0x2e8c3bb853f14a2) (w 0x250432789390976 0xeec1ad824d04d6 0x25544eb84ab026e 0x1c0a5efc10517be)) (q (w 0x19145ef47038406 0xb44165829e97bf 0x18fc1ab83870732 0x151c5d14399917e) (w 0x2e8a649cbf9116a 0x4dc45f8c931e16 0x1072658cbdf020a 0x1a7c348847b0c42)))) (q (q (q (w 0xd464988c3054e 0x9ac3d1802d006e 0x13141cc835b04d2 0x32c40718137117e) (w 0x314a1cccbdf020a 0x38c0aa8131006a 0x4c65ef8cb1096e 0xa9c4318b471d8d)) (q (w 0xd5c3d1802d006a 0x32c4071813104d2 0x23ca098cbdf0732 0x20940f983578a0e) (w 0x22d42a3870314b2 0x22fc1ae839f17f2 0x39545ef8131020a 0x2852098cbdf0262))) (q (q (w 0x306a1ccc4ab174e 0x22d45eb87038a7e 0x28144128f0503ea 0xe64461869f0cb6) (w 0x2f7c09888bf108a 0xd8c45f4105820a 0x416082813186d6 0xa8c071804d02d9)) (q (w 0xc4c14f4363867e 0xcee442833b071e 0xe667638c9d0549 0x221413d81a101ca) (w 0x2f5e0478eba91e7 0x7140e4845d015a 0x8ec19e88f391e6 0x82c19d895b06c6)))))) (q (q (q (q (q (w 0xbd40f6433b9d4e 0x17ec2e3827905ee 0x1ffc266868507e6 0x1cf439f80e515ba) (w 0x93402b834d02da 0x20ec219853f0676 0x13142558ea70416 0x235c1d381370cba)) (q (w 0x3a47528f028677 0xcee255833b174e 0xd8e0a6815311f1 0x2f7e2a38d4512bd) (w 0x17c63581ff1755 0x9ec1c78313054a 0x11641f84bab910a 0x2f7c19d892c88b3))) (q (q (w 0xcee08288d7026e 0x1f6a649c60b0b91 0xbd40f74cb18a42 0x22141c78bab05ee) (w 0x6840cf839885ef 0x32721ccc88504f6 0x9ec19f82a30226 0x2e43ed4d4592b6)) (q (w 0x72447c845d0a42 0x82c19e80e7038a 0x82c1cc81e9067b 0x14fc17b8d4512b6) (w 0x3a9c41d81410866 0xe6646b83a70416 0x3b841948ed30979 0x12ac2c883f90e4e)))) (q (q (q (w 0xcf419f4e7393b2 0x2b4c47c8113033e 0x39cc4a0826704da 0x395c56e8767099a) (w 0xd3439b873d0f4e 0xbdc4ad8399049a 0x10cc29f854b0a9a 0x82c753883b0282)) (q (w 0x197434088490956 0x3ada17bc8d7074e 0x2f7c0a0883b0236 0x41446b82f7125a) (w 0x342449642f78676 0x3c0c3f88ebf13ce 0x21645d3867101d2 0xcec32e84ab05ee))) (q (q (w 0x35045818cb085ef 0xaea19dc6a31cba 0x158c19d433d9b12 0x19ac2ca83998416) (w 0x261a684c2f712aa 0x12ac25e8b4d969a 0x16c1ed8e4a9b13 0x44c13c8d89193a)) (q (w 0x12dc19f8d4501d2 0x20ec46b827b098a 0x364c1c74d4592b6 0x2441b1824112b6) (w 0x312450d4e4b910a 0xe844be87a70e9e 0x25dc72ec6e70dd6 0xa7c02f824d02f2))))) (q (q (q (q (w 0x39ce18982dd1b26 0x9341f98ce919f1 0x2eaa752c2a51902 0x17c14a81791cba) (w 0xc4c73982411d4a 0xb742ca84ab096e 0x25042c88885071e 0x33c4442838f0c26)) (q (w 0x80c4e285450a7e 0x38c64e42dd8956 0x8ec18c833f054e 0x74c4794bab84f6) (w 0x327414a80e30602 0x39cc4a085911d4a 0xef4309860f0626 0x12ac25b8bab067a))) (q (q (w 0x4dc2ca888504f6 0x14fc2a282dd12b6 0x142410189c519e2 0x131425b8e4b1076) (w 0x212409b892d0956 0x297c56441d391ae 0x8ec18c833f1a8a 0xa564ad8885067a)) (q (w 0xa92479c11316f5 0x327414a831304ca 0xb744ad88f311f2 0x20ec28481410406) (w 0x212413d84b71c2e 0x74c49684c511ae 0xbdc4aa81051a12 0x83c65d836283a7)))) (q (q (q (w 0x9962ba883b136a 0x3ec14ac1f516c5 0x996255813704ca 0xb7625d81f51699) (w 0x21642558f031076 0x297c13289a894bf 0x74c08288d710b2 0x12e41f98f0684cb)) (q (w 0x120c4b989ef099a 0x19d44bf87e70fda 0x3292564c1fd0956 0x1dbc33880950c62) (w 0x29242c087ab0fe2 0x2cec25c87990efa 0xc1c1e34b4d83fa 0xbec50d83a51757))) (q (q (w 0x20643d087970ea2 0x329624184a70b02 0x301c2df825b1435 0x1e143c4897d0f6e) (w 0x10744a083f3099a 0xf6c2cb8ca51952 0x17946fc8701169a 0x151456485e30bce)) (q (w 0x12ac4e28cf10a7e 0x2440fe888504f6 0x255442c8265125a 0x74c52f884905ee) (w 0x2d3217bc10511ae 0x37e438086b507be 0x150425585e70bca 0x1f4c25c4ac98a8a)))))))))) (q (q (q (q (q (q (w 0x1fc44f789e70976 0x151456486750fda 0x31a3e9c4ab0a82 0x1b4438d846f00e2) (w 0x1aec40c8483194a 0x34e42f3841d0d66 0x289433a83db07be 0x27644be87a71676)) (q (w 0x197c33083f30db6 0x27743d087990c62 0x12ac3e9857b161a 0x2440b781fd04f6) (w 0x212442c8265125a 0x50c09b81d314be 0x41446b82f7028a 0x31e2b087da80e3))) (q (q (w 0xa520e9c5610b15 0x99641d88591e06 0x257a14ac5690fb5 0x269a17bc5471a0a) (w 0x27644c9407180e2 0x193c49c446f8e6e 0x1b6e1ed8b3a8b17 0x24e2038c0710b15)) (q (w 0x25cc268458b8c8e 0x1f4e0a6878e89a3 0x1af2564c38f0679 0x2d364ac842b1762) (w 0xcfa684c14d0ec5 0x37e269cc11b071e 0x10b44dd4d458d6a 0x1c270bc40f1377)))) (q (q (q (w 0x32ac2d340718c8a 0x1d063a087ec9957 0x1f826e5cdcb0691 0x36323f0c7810c72) (w 0xd3467c8e4b8092 0x1ebc3d2873f12e6 0x1cdc1a44e5d8282 0x5dc0378cf89ce7)) (q (w 0x5043758add02ea 0xfe412e834e80df 0xc9c65c8c4e869f 0xea44ae4c4f8cca) (w 0x1bc39e8a529973 0x29445a6406f8d7a 0x9746744ea592e6 0xbda674ce3f07f2))) (q (q (w 0x14bc00a4ea78282 0x3a45d34eb78a42 0x230c1078b251d77 0x2c3275fc4ab1e0a) (w 0x197409b819103e6 0x12e2769c54717be 0x2d8432d4a439486 0x22d476988bf1dcb)) (q (w 0x22fc50280911d7e 0x1c446081051156 0x3b4e0388efe9d7f 0x31245d8839f11c5) (w 0x29443f888b90d26 0x1a7c3a8873f12e6 0x1e043bb8a49073a 0x2f7c46188490972))))) (q (q (q (q (w 0x3fc4e2853f117e 0x22ac0a0820316c6 0x3b4c45a88c1020a 0x1c475f88250956) (w 0x33a62c88ce891c7 0x33a477ac39d1171 0xf746fc842b0d6a 0x151407780ff11c6)) (q (w 0x80c67889c516c6 0x230c45f88490956 0x50476988b517be 0x4144558ebf104a) (w 0x22da471c0711182 0x22fc4718bdf8c82 0x1c445f863f00e2 0x265c17d8e0c80e3))) (q (q (w 0x290c3bb85e70bca 0xbee32e85910972 0x10ac3698ee100dd 0x153417d83dd07be) (w 0x5041a7880d0a96 0x269c255883b074e 0x235c13d89c91092 0x1be0388371020a)) (q (w 0x180c3a482591911 0xbee1d386851bf6 0x2ac41a6804919f1 0x1b4e3ff87fb0e7e) (w 0xbea471c65d1655 0x1f34369865d0282 0xf7421587191dc2 0x12ac47184b90976)))) (q (q (q (w 0x20342a5854d1092 0x41446b8141074e 0xdc413d89c91076 0x24e403789a700e2) (w 0x297a037c07106e2 0x2554496866b0732 0x272403789a706e2 0xdc408288d704f6)) (q (w 0x1f842d3406f80e2 0x329465442fb8972 0xe6644285e30b2e 0x219c2d287371855) (w 0xaf411b82fb0732 0x3974309838f067a 0x1c0435a8ce91282 0x22144248df90856))) (q (q (w 0xbdc4aa893904ca 0x2d8c07f80ef19e2 0x12ac4e285450a7e 0x20ec10188d70282) (w 0x1c41b8827b1392 0x290a11bc06f020a 0x17941ee87371856 0x50425582370f4e)) (q (w 0x235c13d89c91076 0x1c41b88939020a 0x1fcc3a880d2846f 0x179c4bf86750ede) (w 0x27142a28cf11436 0xbee10181410956 0x292431887f10cd9 0x17941ee84b91486)))))) (q (w 0xe841d282fa867b 0x41446b8849046e 0x20ec49c806f067a 0x9ec03889c906e2) (w 0x1c41b889a50956 0xdf 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(20,8412530502476195242009),(21,7674638256168252850309),(24,7969880750134456926341),(37,84929621543246900267909127),(41,1035923583082487951),(55,564555368042947902978929631284),(56,55616823179208596810014772),(74,30528513261074680861827077),(93,68010157747887788702957702),(99,1117016417613070540),(105,175924880547857),(111,1531270604228059155),(112,130869245464505973024653331),(117,17114652870),(123,4686022487209387941920),(130,6752269496495165317172),(133,163423802254450952530827460612),(149,7859128219301800099880),(151,954862087519273109),(152,101717107875892),(153,954862087519248519),(154,13208364209366676987945),(163,19949268380100378662846468),(164,51509329287318229683920247373133037572),(165,25994340335139282386731012),(184,1121523314164293729),(193,846810231062345665898338771026),(210,986374640124461203),(233,1139534415548506272),(239,563017030140936217),(269,28317776298909169624835092882556359134184931999748),(270,20737679485),(271,1153045214430232729),(272,222108194734179),(273,108312969494662),(277,118761685704839),(284,53175367061162517051377537936527605766),(290,828761848849604741),(291,1062975419295572101),(292,810742502202318980),(293,1026919682631049348),(296,2150190453584585897409895756611588),(299,14647012062339038109700),(303,7261830578286269596025549368918039),(304,520002970203373528736757681221962320642054),(306,9150287705670396035094),(312,127006882062471),(313,1040440377788924038),(314,67103500276666613709832339),(315,1035923583082487942),(316,1035927981531652230),(318,96725502829749450922336293),(320,1148554258851471495),(323,572024229194088480),(330,1148554259388285132),(331,3210012722242485747737),(332,1396207702229049397),(342,186923084324932),(344,138551150149788),(345,4685968444013389733913),(347,1585336894333050960),(348,186922815889476),(349,102266259734690),(366,26297272892436123134140436),(376,4564057206446336809721012212007047),(379,4685909891720541560854),(380,154485544845344),(383,9445881505701805949078),(399,7969880750136470216837),(405,262462330902642123870004674578),(407,16020111946448388237721612),(413,631425591512791666821495521437),(414,4612154448319676563533),(423,257522661221316971963724513287),(427,9187307303958264094870),(433,136349710737540),(439,4686036011752366989337),(448,1396146124343336982),(450,279240770760917012),(452,1135011022027194523),(455,851279847053607069),(456,1139514621251829917),(459,103915929854108),(461,140754199969945),(462,17114800359),(471,53332622573600),(473,279245718563225617),(486,80273342496835),(490,1121500773102297223),(491,887298196832829572),(492,896305396087570564),(496,59488956659663841706005026728650768388),(497,262473514278206863475046973444),(504,1026937276964839556),(507,108202698242201285713911815),(509,1468220762757849127),(510,1468229558850871302),(518,127008022798471),(519,1035945575865442438),(521,548888),(522,945824577910286286126261583916),(533,15053020595190753755202),(535,923326993851793540),(537,4686035996358532849689),(538,932334193106534532),(540,170977615298596),(541,986377388634980484),(542,3800308532601191473188),(543,119860593524899),(553,140753461944496),(556,564564738251436910443236638852),(562,7768477347008829157950831796592706),(564,13208337187768711651407),(567,170979897286676),(568,886471457437845056170932953120),(573,9445881510102470025350),(591,1013429776952729733),(602,11363649242107861958661),(616,15237433991083321770006),(617,1013430876867526816),(623,122060287959175),(628,1121515609998917656),(646,1531276106215890964),(647,4685968442362444513312),(648,1139547059999326365),(649,15385134048311459332122),(652,9445746396066468855963),(668,1135030266232471708),(670,193520556818461),(673,119688342092277903713206338),(679,311992929976338370547801489474),(680,15975263196342934249477),(709,16980574308),(713,756685010740740136),(724,9150557956290641444996),(731,51513548110229806642901560589598130182),(743,140203236311206),(749,227056332455986),(751,1387164214124494889),(752,169328750534692),(756,1639370194458083372),(757,1639378441399271468),(758,1153060608197394608),(764,1135037413527748780),(769,1648378493358686254),(770,1648386740299874350),(776,17114652879),(779,1144045712428351662),(781,633902378470244115926519922845),(798,1945622115810689074),(819,8377615646859404097766704512614444),(820,14905536733288342437946),(837,7748766872050519959116362566647870),(843,118761685434463),(855,1751936540138848260),(856,8191210140627708854419),(857,1769950938648330244),(858,1787965337157812228),(859,139654687866980),(860,1643872141999194156),(861,1823994134176776196),(862,1842008532686258180),(863,130855843242033),(864,229256563433492),(865,103370500236976676494098519),(866,1769972931565568044),(867,169882935795732),(868,3547445),(869,15385134030717125541914),(870,279253417023815712),(871,19948161548430509430849540),(875,3318029),(876,2988723844902211919876),(877,229261395861589),(878,14352044320389790793794),(879,65289927187903518518485139),(880,2629943),(881,1441205211233591313),(884,3449113),(885,3514649),(886,3547417),(887,3219739),(890,3318043),(891,3350811),(892,3416349),(894,3514653),(895,3547421),(897,140754602614879),(900,886396201694690895436865437737),(902,3449129),(903,3481897),(904,3547433),(905,1396163716931960851),(906,14794766178158820032578),(907,1783483730447679532),(908,14942340130748496445506),(909,1819512527466643500),(910,1842030525603495980),(911,1176501089039917271056484411686916),(913,1026940575633997924),(915,1878068121400131634),(917,175925081907225),(918,25502392371),(921,421967749342159458715783104809592705564676),(922,15385147574503101579341),(924,3137847),(927,3547447),(928,1715938534814793778),(929,14757962780698666025018),(930,31133566412661804285370376),(931,80273342496875),(936,3547457),(937,1153045214430208153),(938,3689691126247949647876),(939,3252551),(940,15237433991081509568537),(941,3099395315889445421062),(943,11843278096073809510408),(945,1026900988382969956),(946,954843394345042004),(947,14610298737421724516418),(948,1134987379439861884),(949,1143994578694602878),(950,963850593599782998),(951,32039854998555396720312336),(956,2941269),(957,170977615298580),(959,279252317310844960),(961,20737146928),(963,2629913),(965,9445746396616225038496),(967,819735405523927094),(968,1040432130579177622),(969,1035908187637710950),(970,684627416702812184),(973,2892057),(974,311992929939422362203222278210),(975,1008886589873487968),(977,810728206269186100),(980,3449189),(981,3481957),(984,9445746396616224669841),(986,1616862093402554430),(987,3481959),(993,262463237744567271133242507268),(994,4021840609817492029444),(997,657604719426961424),(1000,15385052987364913618985),(1001,6715303976595386040374),(1002,127008693756039),(1003,6247244621162274576897000062631940),(1004,6247244621162274576897001472032774),(1005,136354073264332),(1006,1031448024222597253),(1007,1116993323170717828),(1009,1396149973305188390),(1010,8523422683936004055175),(1012,563017030140674077),(1013,7859069664260307075112),(1015,7674638251220450508936),(1018,3137877),(1019,484579372508127609298420768501293839138852),(1026,9445746397716005191887),(1030,38386863152510234679238678),(1039,88520954478620),(1044,188022327369783),(1045,6752319063033396625460),(1052,14093884496543895789647),(1056,130857387352233),(1060,1491011),(1061,1747442840008957956),(1067,8302003224201131196573),(1072,127008022667411),(1074,140204444410009),(1076,129757741613093),(1077,262468981064678267941168398340),(1078,3136252754899148914708),(1079,8301863588420205617300),(1081,77380587521260192999424157),(1083,140204712976574),(1087,1040450275608494216),(1088,1878047778421514260),(1089,1121523315238346888),(1091,125909182128261),(1093,8301958157414907936913),(1098,68725181423636),(1105,117110270566547),(1111,1720444883154198590),(1118,107598235323386772274356229),(1122,7563957791726800871560),(1123,1270064574820999191),(1130,15089936610131060293671),(1135,8412688191692588884104),(1139,16644784337),(1141,139102919516317),(1142,140754602811568),(1143,118209647976595),(1144,175928370511901),(1145,99516339634323),(1146,1585336894333083680),(1148,136349240836228),(1150,210562987048992),(1151,140754602959055),(1152,572010485097414688),(1158,6896232216620433909786073026838532),(1166,17613609726801645310645872814238875652),(1173,208915598770267),(1179,968388282382753937),(1183,15089828501747556081668),(1188,10330568516986596392967),(1190,208915598770235),(1192,855784546662424726),(1196,12618036870511105556559),(1197,6936804533563372576901),(1198,1720444885033271358),(1199,1540282755446382614),(1200,1878069770868924493),(1201,1720444882952806462),(1202,69521204589656107308613785),(1203,1134995627052072988),(1204,3416421),(1205,28412966809682178847457288),(1206,1387155418434150425),(1207,1387155418165714969),(1208,1148536666665377990),(1209,3383639),(1210,3383607),(1211,18740379517029239962648584),(1212,18740379584583234373206036),(1213,25691961310803128658108438),(1214,3416445),(1215,563009333559427104),(1216,4686036004055785652256),(1217,37783433323428041827393568),(1218,5192928284428129117191315299475606),(1219,10330568524683647590420),(1220,1265563178176782358),(1221,1265563178176757782),(1222,175928370511897),(1223,1013432525396541492),(1224,1540282755446104086),(1225,186922815889428),(1226,122060287959193),(1227,3383679),(1228,3137917),(1229,6936791011218812985484),(1230,84122774044758),(1231,123709488226454),(1232,10330559503190271901704),(1233,1035932930072174726),(1235,1482876),(1236,1013411082570768534),(1237,13208364209916567396422),(1238,119309091897396),(1239,14563876948),(1240,14563311640),(1241,14563876960),(1242,14563409944),(1243,2892061),(1244,9445746397715736682656),(1245,8412688191693192757380),(1246,1535779155818987590),(1247,2531613),(1248,25568870432),(1249,7674552683927042113669),(1250,3579091736498884837398),(1251,4686036005155297280032),(1252,101715093651496),(1253,9445881510652762488994),(1254,3449141),(1255,140202229817494),(1256,119307280056406),(1257,2941271),(1258,2548021),(1259,140200082071702),(1260,3416405),(1261,4685909891720541347860),(1262,3579091736498885148704),(1263,3137845),(1264,127006882062505),(1265,127008022913193),(1266,15503909030),(1267,3514721),(1268,176478126473248),(1269,2629941),(1270,127008090284182),(1271,3449173),(1272,25692699239101327122530316),(1273,136904298913942),(1274,115465033918161135642271766),(1275,140202229817479),(1276,1720444884831944759),(1277,3137857),(1278,123709555261576),(1279,7010469897823791005838),(1280,176475173322772),(1281,2287634982310930284564),(1282,119309092462644),(1283,990910679573176468),(1284,122060287959187),(1285,1860020734655873062),(1286,6789226070776395014292),(1287,11363577185613537116185),(1288,6198795141428650868776),(1289,136901278269492),(1290,16711122996),(1291,1116976830227316788),(1292,2072660),(1293,262470492037476332793191841836),(1294,2072628),(1295,968383332164452484),(1296,250089580634926449253391958033),(1297,14497276039),(1298,186926976639058),(1299,1396163717401862163),(1300,140202229817497),(1301,7969700589106596290695),(1302,118761014739080),(1303,105015642824869),(1304,3416373),(1305,101716168220726),(1306,1153060606586618013),(1307,1955580069388444942356),(1308,2793781),(1309,3136315816840482029588),(1310,25692699239112873404039188),(1311,25692699239113973116993556),(1312,14563876950),(1313,32644834507279763442909252),(1314,257522057164249056065618214932),(1315,1148522920622260386),(1316,3514709),(1317,101166412488840),(1318,1031448024155627655),(1319,68010047053911997807755400),(1320,3383655),(1321,1396149973036507155),(1322,1153060608801546448),(1323,77380587521269540660576461),(1324,38386973864499874327953428),(1325,9445881507353825247385),(1326,1261023840260243476),(1328,1144045712428294318),(1329,1153052360450875589),(1330,1040432681274646678),(1331,77379554463061318557016224),(1332,999920078253432979),(1333,1153060606787821737),(1334,115465033918152339079282710),(1335,1391646373409341462),(1336,968375087236669593),(1337,9445804923617285578888),(1338,860276049581342867),(1339,1878069769794920477),(1340,9371635123209427206198),(1341,3468379745757912309780),(1342,20737663098),(1343,3121509),(1344,563017027187671060),(1345,972894631258988692),(1346,7932820611758193541265),(1347,216190375977730068),(1348,1715941285405900855),(1349,572025875844186150),(1350,1121498015665127448),(1351,1396185707164614694),(1352,64078824386743373780385854),(1353,571987392601571360),(1354,69827377479712),(1355,11400556238304780271652),(1356,65288783422205409042309253),(1357,31434358922440823179313160),(1358,9371954918370892693659),(1359,628941247698974383220416757902),(1360,118761014722696),(1361,118761551667336),(1362,563017027187785764),(1363,833265998702510121),(1364,563017029335293981),(1365,1157562003633455128),(1366,169330361147412),(1367,274854729019115366590001463342),(1368,3449175),(1369,1724930340168548422),(1370,38387896201690914952200230),(1371,9408956492909435797708),(1372,562996686222671901),(1373,27985420410),(1374,23690453114),(1375,563017030140821536),(1376,169328482099236),(1377,229256563998828),(1378,262473514794756239832709087236),(1379,12618144956902162448454),(1380,9408654724793481052317),(1381,1441221703438303264),(1382,1396149973036736550),(1383,107598235332395619655786537),(1384,4686022487209387999264),(1385,76774980719648480066453646),(1386,28992069757),(1387,235851754487888),(1388,210562987049040),(1389,3121495),(1390,3514711),(1391,2810167),(1392,1860038328989663302),(1393,17114833071),(1394,4686035998007800537158),(1395,194072191344660),(1396,563017030878756896),(1397,1396185707164639270),(1398,113260906021007),(1399,1531270608053510173),(1400,25502408829),(1401,1121489226485145748),(1402,1400666217047826457),(1403,53332622688288),(1404,231452902572052),(1405,77380034082905885890650279),(1406,1540282755446382662),(1407,187473242865696),(1408,6789163015433339715732),(1409,1148556458747240655),(1410,279252317310812180),(1411,108202698242201285109932073),(1412,120411020517526),(1413,140754200305848),(1414,563017030140936224),(1415,136901949841561),(1416,140753461969069),(1417,4685909891720340357152),(1418,9445868003702574022860),(1419,810733700538114069),(1420,37783433323421443952320532),(1421,1544764912113598486),(1422,28412966809694825110355993),(1423,1157562006184059030),(1424,1711554783766814740),(1425,140202229817551),(1426,1121489226686472340),(1427,68725181423641),(1428,4686035998008270110752),(1430,8191210155471317213334),(1431,10330361346455935041553),(1432,6641584539998018142233),(1433,68725181407252),(1434,193520556695584),(1435,21542969452),(1436,8302034753247149424800),(1437,229256563695684),(1438,141303955308668),(1439,140202498285725),(1440,2531609),(1441,140203706269879),(1442,120411020517574),(1443,104466222637213),(1444,1121500773102297238),(1445,1720444882952634419),(1446,267918644895784199447479418080907264428498130846236676),(1447,1265558230038773780),(1448,136897519493157),(1449,2810165),(1450,1148554806459539606),(1451,188569801228308),(1452,26297272838392927807021076),(1453,1585320401456832537),(1454,26297162157928486757777430),(1455,1531271707766267929),(1456,1157562005512503348),(1457,3136315805293932101652),(1458,140203706245310),(1459,10330424401798990340103),(1460,7674638264415596716168),(1461,3210116292387652419604),(1462,12618144956902162473030),(1463,1396146124611698710),(1464,29319919505397767626555414),(1465,1540278906014556182),(1466,69827377422368),(1467,7674624745369370738828),(1468,9371909852130196578344),(1469,86321730322579),(1470,1819524075560099884),(1471,140203706269883),(1472,235303877386260),(1473,436893148481191968),(1474,2941281),(1475,175924612169745),(1476,7969822190145430036613),(1477,7969822188495894134932),(1478,1400667318371532822),(1479,140754199847065),(1480,1013428126947508360),(1481,2941237),(1482,1720444885033271351),(1483,14093884498192760496183),(1484,9445746394417134698656),(1485,196271215165548),(1486,1040455223679320279),(1487,972895730301067411),(1488,1117010917370028164),(1489,423386199433068564),(1490,140754602959038),(1491,572025877857714196),(1492,257522661627167870579594543126),(1493,1441185968773398545),(1494,109413756493959),(1495,314470321470415540720478142508),(1496,108211478896886720403791879),(1497,77379554463061318959366301),(1498,7969822193993922060423),(1499,9445872500154570481824),(1500,37783433336941040000933929),(1501,1720497666020860029),(1502,3136315825087020679188),(1503,7969822190145161576581),(1504,136904298922168),(1505,15503507527),(1506,15502729255),(1507,972891882009985093),(1508,1013431976379195542),(1509,846777897163235461),(1510,15503270023),(1511,140753462108336),(1512,1040432681274491015),(1513,8191210148874247389329),(1514,9150521906049991196817),(1515,101166412513425),(1516,572025878663118880),(1517,13208364209916567396390),(1518,1148541614534877334),(1519,136901278072884),(1520,9408668240540165488790),(1521,8301827554674377588872),(1522,1071978770998018193),(1523,38386973864499874327928857),(1524,7969822202790015082644),(1525,1720444885033402430),(1526,1396183508611162150),(1527,93701196901639454791712790),(1528,93701196901639459355156502),(1529,140200082071705),(1530,9445881505701738938530),(1531,140200014946457),(1532,16711950520),(1533,136903627292807),(1534,11437229051169969717255),(1535,7674638256169058181253),(1536,25502392427),(1537,7707627648060377677519267037806658),(1538,972895730905170070),(1539,25502392379),(1540,140754603008222),(1541,140204444541150),(1542,1720444884831576111),(1543,136904298659993),(1544,118761685827767),(1545,257522057164172478927826354196),(1546,28412966877236173258014740),(1547,122060220833942),(1548,140204713033950),(1549,140754602934455),(1550,1603340298196131876),(1551,1148547662855405744),(1552,13208337187768711176199),(1553,1153045214564942037),(1554,10330559504839539302405),(1555,10330559509787811454981),(1556,841831266974903526344485814276),(1558,1144032513993195622),(1559,13134568226422474448964),(1560,184724061036560),(1561,37480722140567033904218156),(1562,210015244607582),(1563,12147720276),(1564,15973802199),(1565,17114652887),(1566,108864805675144),(1567,7748752081750438496603893685411872),(1568,140754602934447),(1569,118210252169382),(1570,10920940888539839766533),(1571,6789226070776663449735),(1572,1711543788650209312),(1573,140203236507838),(1574,1391629878721429524),(1575,38387453497858540018556983),(1576,1783469987894755344),(1577,828755251310133381),(1578,932341890627543180),(1579,8043748802220791185540),(1580,1837529677708247086),(1581,118760544469073),(1582,3579091706258489786376),(1583,122408425186410819356295234),(1584,125358352138256),(1585,17114652838),(1586,1819512527466668073),(1587,15503646895),(1588,981902380337037398),(1589,136348636086288),(1590,572025875844210726),(1591,1400689310483333182),(1592,140202162454711),(1593,1585320400316006417),(1594,7674633752568625479820),(1595,571987392802979862),(1596,972891882479747205),(1597,118761014304901),(1598,68726724886560),(1599,14497276111),(1600,8412688191692588777604),(1601,118760544542855),(1602,118761216065669),(1603,8412688191693260423366),(1605,3579091735399373209620),(1606,169881056821280),(1607,7969930297429825085575),(1608,972890232742617221),(1609,15503581350),(1610,229253879316548),(1611,999917878961954951),(1612,1720444885033402462),(1613,9445881514500113580177),(1614,1116972981131706408),(1615,936844940499099788),(1616,17181958319),(1617,12544276920213017632850),(1619,886461786031288140784453672992),(1621,31435797993682746101760036),(1622,1396172513025081391),(1623,11437445226701466550279),(1624,9150598491985956929693),(1625,1148538315999994054),(1626,1531279404347629573),(1627,1153045214162182304),(1628,1720444885033271343),(1629,7969822201690503454853),(1630,756688860172288040),(1631,1544804499364626494),(1632,15101255833),(1633,7969822202789545279623),(1634,999917878961954969),(1635,25703735421),(1636,69827377741886),(1637,563003286044172320),(1638,37782510954692559136620573),(1639,972895730301067417),(1640,140204444418232),(1641,7969822190145161461895),(1642,972878684850626695),(1643,7969822190145161560199),(1644,4612122919274128080918),(1645,15385147574503235821645),(1646,62870636653085369849487496),(1647,6198813158030546354216),(1648,136905171460193),(1649,136901480013977),(1650,12618469232568678670421),(1651,6678478045741919027240),(1652,4560643967680010727371968083118813301836931076),(1653,1279107508472094740),(1654,1035925232349929606),(1655,140753327890608),(1656,436899197472735254),(1657,1153045214564909216),(1658,1153045214564901024),(1659,169880251416596),(1660,12617964804669589348377),(1661,169328482099220),(1662,572025875844014105),(1663,1585320400517308441),(1664,1261061223655587860),(1665,1531270607113789465),(1666,12655038445049581330454),(1667,238047824592932),(1668,8412404431376664789092),(1669,187470289715220),(1670,15237582615368918777926),(1671,1153045214564942039),(1672,990910679572783237),(1673,8302034753247350751377),(1674,9445746397716004733073),(1675,15973802191),(1676,140202162692249),(1677,1153061707440578750),(1678,8191327264457945718919),(1679,1148541614534819993),(1680,1387155418031472669),(1681,1153061708313141438),(1682,140754602811582),(1683,1013431976714764448),(1684,1544768760739938326),(1685,7969714099905612644485),(1686,215421516141055859897210675204),(1687,118761685901462),(1688,1121518367436087446),(1689,8744783630414852522182),(1690,972861642219094161),(1691,4501446951832146821140),(1692,55617266207344130883035289),(1693,229259247788082),(1694,279253416822439958),(1695,7932861148003331915924),(1696,9445746397714998100125),(1697,1153061707239088283),(1698,2150175607069896720337864199553028),(1699,123709555245192),(1700,28723617900),(1701,1720444884832075831),(1702,8302034751047790600349),(1703,11437553330685045284889),(1704,9445881507353825247377),(1705,9445881507354093674656),(1706,761199607497760904),(1707,1121523315238158504),(1708,1121523315909517447),(1709,118761685573767),(1710,77379554490089514531528857),(1711,9445746397716005191837),(1712,1720497661725876279),(1713,1396185707164614678),(1714,1396185707164639254),(1715,136904298651801),(1716,8301755493232384573575),(1717,15101255815),(1718,8302034753247350726816),(1719,1153045214564941984),(1720,84628017489329076144701465),(1721,77380661308244735987212496),(1722,8302025743848535875744),(1723,972891881876037785),(1724,8523224525001905701000),(1725,7969822202790015082631),(1726,140200014823574),(1727,8302007711856162185364),(1728,968378385838825625),(1729,8302034716959037333646),(1730,981901280825409620),(1731,7969961814377993674887),(1732,26297272829385728552280084),(1733,9408654726442077364369),(1734,30830486412040401280090116),(1735,8818579613909079687364),(1736,2576128490155799620174094440783916),(1737,828758550046343304),(1738,1153058408301519017),(1739,15089819494550180372486),(1740,981897982155882520),(1741,1135030815786934396),(1742,9445881514498435940514),(1743,15237433991081979469849),(1744,2576128491667288936085707345477676),(1745,6789122479188201341073),(1746,136904298913975),(1747,1878069767647412269),(1748,1468229559052197894),(1749,115465033918153988346667030),(1750,8301796029477522948244),(1751,140204712927415),(1752,6789226074625289691271),(1753,1040435979876753577),(1754,136901479833663),(1755,828762948092764295),(1756,828759099802157209),(1757,8301827550826086908040),(1758,10330361346455935025169),(1759,3136225744847934586905),(1760,1400689311288770615),(1761,14093884498193632993367),(1762,1157562007659970644),(1763,1153058408905506969),(1764,1116979029519540358),(1765,93701196901641104059154454),(1766,252559716987521837668862312452),(1767,262463237744553761983627837444),(1768,2150158271677774314969489413120046),(1769,136899399221272),(1770,8412679160296561352741),(1771,76775497444674020832575662),(1772,130855843766437),(1773,19948751844240868136501252),(1774,29319808824936074953621524),(1775,14093884489946423287870),(1776,28412966877248818111520788),(1777,140754468847821),(1778,262470492037476332790507159556),(1779,14905446627756126642217),(1780,14906410421715883860000),(1781,999917878961954963),(1782,11363649242107862130708),(1783,828759099802173573),(1784,7822122094977765023765),(1785,954848886466486293),(1786,824258249356419222),(1787,163423802254450953630540414980),(1788,119687567288493311217205314),(1790,1121500773102198934),(1791,1067465272343003277),(1792,120960574496901),(1793,11437373172956055117849),(1794,262474119257666047147430658054),(1795,968375087236694169),(1796,7969822190145161552008),(1797,11437445230550093045801),(1799,1387164214124421140),(1800,1441205211233648665),(1801,55616823422432118175875205),(1802,12617996332616565317651),(1803,4665518774787688751439276456067204),(1804,65289927187904618030112904),(1805,76774980796214072717869191),(1806,4381493223491685054086858595696774),(1807,8302007711856162185352),(1808,1013411083510423705),(1809,972891881876037777),(1810,119989097627488584571437060),(1811,13208337187768711503919),(1812,139104932790456),(1813,27985436797),(1814,21542985853),(1815,69827377422384),(1816,972891882010124433),(1817,119989023840511190087385094),(1818,140754602959031),(1819,25691666153874806527926278),(1820,175934678630432),(1821,103366643867802),(1822,21460868448531279285133316),(1823,8296352310013454361379438493581316),(1824,77077507516117049029140630),(1825,1531279404348096589),(1826,6125021676485269176348),(1827,115465033918169381509677135),(1828,569517103277352646072343863432),(1829,30830486412040402689474564),(1830,846849518089057877544720277510),(1831,140203236532407),(1832,1711436586065633325),(1833,846840451219166216171825692679),(1834,6789226076823037657140),(1835,8458775002182810373307018299220034),(1836,1387164214124453908),(1837,139103322210457),(1839,123709555261636),(1840,14905446623357811671084),(1841,10920940892388331790341),(1842,1387137825308483604),(1843,123315119627687931564097602),(1844,8276168942867201469388755357417534),(1845,1992356458997280194564),(1846,7305658333200229924999),(1847,1013411083510292628),(1848,1992356458997481521156),(1849,1873531533537984534),(1850,208915598770227),(1851,1153060607928541337),(1852,1153061707440685213),(1853,139103321694361),(1854,9445872500154972741785),(1855,104465954168995),(1856,9297848146914723266684),(1857,981897982156111924),(1858,855785096552431751),(1859,14905446627756328017964),(1860,1153045214564942040),(1861,981897982156128310),(1862,1135026966690889852),(1863,123708212846745),(1864,69292256571961899991645889225044410374),(1865,125907236135081),(1866,981897982156013608),(1867,1153061707238965410),(1868,13134568226422474448932),(1869,1148522920823586978),(1870,6715425574331791884309),(1871,269902968788186869195096997892),(1872,1711537191580508196),(1873,1711506407067435032),(1874,37726193094674034116331834788630563544042649567236),(1875,4685909891720541560857),(1876,8264952076524132671509),(1877,123708347064473),(1878,702640708921819161),(1879,810733705034899477),(1880,9445746397716005126301),(1881,8412526029114077519893),(1882,114911045124112),(1883,1013431426018943123),(1884,756693258352263196),(1885,671106171855872082),(1886,140200082071575),(1888,8301845569623112196117),(1889,10330320810210796642311),(1890,8264848494286016135264),(1891,102266461036706),(1892,6862949995027451101320),(1893,105015642783906),(1894,42041298004417267048426539611791171720),(1895,313097664906103861118466553564010214727816),(1896,15385147559110341443610),(1898,1387164214124494893),(1899,3136266277794537988117),(1900,9445881513402145546409),(1901,855785096552456327),(1902,8301863596116787011719),(1903,1008906931979452512),(1904,15089819494548301324294),(1905,1878056575655624781),(1906,9187451427394019115060),(1907,4624904427097079454608499936469128),(1908,1387168612171005997),(1909,549700692219197857197966205078),(1910,123707340431513),(1911,14094753694022032146479),(1912,2150145887743171664255145149112326),(1913,8301796027828255506580),(1914,1148554806257565748),(1916,15033172020),(1917,136351724003460),(1918,828762948294164630),(1921,1116978479696093205),(1924,140204444467390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749552,get4 s2749552 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749552 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ec40c8c6b1aa9 0xbee2e58940846f 0xe660bb80210979 0x19b217cc2f902f1) (w 0x1e043f984b91d3e 0x1be327806e8b2f 0x202425286ab0b19 0x22fc28081f303fe)) (q (w 0x82c3558cf28b4f 0x3abc29f88bf0a02 0x22d413d80711392 0xe7423d461380de) (w 0xf6c20c842300a2 0x1ddc35084b90946 0x184c2198d9f1186 0x209426284ab0a02))) (q (q (w 0x414455827b1392 0x1bc45a8071117e 0x2e8c29f85a68c27 0x504255861316c6) (w 0x22ac13d89c9104a 0x1bc45a8071020a 0x169e03788bf142a 0xe9c46186a11749)) (q (w 0x41445585a7073e 0x169e03788b5117e 0x22e2309c5311abd 0x1ad467486d39816) (w 0x22fc19e8df90856 0x151429f82f71186 0x3fc07789c50a82 0x12ac101814116c6)))) (q (q (q (w 0x1fc45f886708e03 0x1e9e3c08a490e7e 0x12e41ed8e931d2d 0x1c0445b869f0f4e) (w 0xbdc46188631092 0x50425589c50a7e 0x272441288bf0406 0x1bc455827b00e2)) (q (w 0x22fc50985a7020a 0x1ff4345406f80de 0x13243c48add0f6e 0x1c61fa854d0bfa) (w 0x32c2082c10f11f1 0xf9c2d545a78a5e 0x157c3ed45ef8bde 0x15c414a468b8aaa))) (q (q (w 0x1c061da8ec6852b 0x20ea3d3c235147d 0x1f8603787cd964e 0x26a40c9803706c5) (w 0x26cc048820f1d1e 0x3bba01bc5750fc2 0x2e341a447e18752 0x3aac19083a707e6)) (q (w 0x1bc25587cd1466 0xf6c0748bbc90cf 0x3a3c10a8dad0642 0x4dc3e688e39466) (w 0x12ac554885910ce 0x1bc35189550cba 0xd8c0c84037806e 0x26cc04882151532))))) (q (q (q (q (w 0x29246a447cd8aea 0xde01b895290cf 0x3a024d2c3f30991 0x11cc20749b382a6) (w 0x172a509c41f0846 0x1aac01b4a5f8bf6 0x4dc5378332806f 0x2aa602c876894df)) (q (w 0xfb415386230b55 0x16aa311c0890486 0x23e2595c24307da 0xf9c20e4c2b833e) (w 0x327402a80b90022 0x26441994c8991f2 0x32765188e909323 0xcc460383a50435))) (q (q (w 0x1b244be8da70692 0xc843c687850e7e 0x1d4436482388437 0x1e143648e908473) (w 0x2ec46cb4ca58f1a 0x2b7438c83330442 0x395c3938cdb0f6e 0x1cf42a6854b1462)) (q (w 0xd2440687370e76 0xc84255865d074e 0x1f3647187cc8443 0x37f2471c6e702ed) (w 0x35e45094ca99d96 0x1f7c0ac824307da 0x2162658c09106d2 0x33a607481071de6)))) (q (q (q (w 0x19d23e9c1530fa5 0x25f459d83310b42 0x35126a4c3211462 0xd2c266895f0092) (w 0x4246a487370f0a 0x235c190889501ea 0x23dc255813702aa 0x12226aacb271076)) (q (w 0x15dc3ba8d5f840a 0x25642a08d970af6 0x3d42558b4d1762 0x11ac7254b4d8212) (w 0x12ac266895f0696 0x2bf46d485769b5b 0x12dc3294da99bf2 0x188a6fdc06f065a))) (q (q (w 0x86c04283ed0306 0x225407a810906c6 0x12ac09b815511ae 0x1654593883b11ee) (w 0xc6411f8db89bfb 0x8fe442836917c2 0x3b2447382431911 0x7bc0d081a3033e)) (q (w 0xd2c1cf824d03d6 0xfe464e87370692 0x86c4af84cd0a7e 0x221447b827b0956) (w 0x225408480f50b2a 0x32261908ab910b2 0x110c22288670971 0xd1411c85969c1b)))))) (q (q (q (q (q (w 0x131c2dd85c10c62 0x18142138e0d0aee 0x1e643d98cad169a 0x32743e789590e6e) (w 0x32240a28d97194a 0x3d42ca88f704f6 0x81c04888950212 0x2164593883b0956)) (q (w 0x165e03783211572 0x3a4c14a8b7f0575 0xa4c13384110bde 0x25043038c6301d6) (w 0x81c580818b0b2e 0x2ae407488590122 0x8fc46b8321112a 0x1a0441d8dfb1bfa))) (q (q (w 0x254c49686ad164e 0xa4e01b806f110a 0x10465788adb12bd 0xc0c39b8d3b054d) (w 0xe9c0428c770692 0x2334498879f0642 0x10462a384108b83 0x22545a680f51b59)) (q (w 0x1cdc3c287990f66 0xcf46a480190642 0x104449e876b11b6 0x54c0a685c10956) (w 0xdd4037869f02aa 0x170609b816f0826 0x1702318c3211b59 0x2be22e0c293006e)))) (q (q (q (w 0x2bc402387ed1c6e 0x19ba356c4ab15ca 0x25f439383310b32 0x3a444a45999462) (w 0xdd42838091031e 0x2bc454486ac95f3 0x1ba544c5470822 0x17062e0829315f2)) (q (w 0x20c257cc7b517b5 0x17040378037164e 0x1ab635684109913 0x1bc59383411556) (w 0x1fe45cb8aaa9a77 0x2c9c69d88271a92 0x3224593883300de 0x1706149806f0b82))) (q (q (w 0x276a555c20706ad 0xc42114c89820e 0x2eb420789bb08e6 0x141c048818f11be) (w 0x131425b815514ca 0x2aa269dc29306ea 0x2bcc07188df0232 0x3482554c0910a0e)) (q (w 0xc8451ccaef1472 0x216c25b8aa89bf7 0x12ac03788d91bf6 0x23646fd885b1556) (w 0x170403784ab1a76 0x2cf2554c29306ea 0x40409b8c150a8e 0x2aa441e820300de))))) (q (q (q (q (w 0xa4c01b85c1125e 0x34ee2a38c8a9557 0x4042558dfd92ae 0x20f471bc20300de) (w 0xdc2e0892f1552 0xa4c1b58aab13ae 0x28c472c8a1a9557 0x2d8a725c3a1074a)) (q (w 0x40455588d90282 0x20f4101806f0956 0xdc2e0892f1552 0x384a01bc2930c82) (w 0xbb413c4293840e 0x2aa615382a30b83 0x2e5c02282390ffd 0xc8463682f7074e))) (q (q (w 0xd2a11cc89501ea 0x5943b44aab849a 0x11f420d4e5782be 0x17a635c85e888fb) (w 0x1ae657781f715fd 0x39761b48e211259 0x8841a485990e6d 0xe9c190865d0956)) (q (w 0x88409b87cc8443 0x235c1908ab910b2 0x254c47b84ab1cba 0x2fca2ccc92d00de) (w 0x20ec2cc895506d2 0x3aac5338e8e8b33 0x85401b89b50946 0x166446b8dfb10b2)))) (q (q (q (w 0x20ec49684ab00de 0x1f361da8b2c8b33 0x3552596c4910fb5 0x355603784ab067a) (w 0x14fc4e581831551 0xfb4121895f0be2 0x355449c821b1656 0x640a98091110a)) (q (w 0x23dc110895506c6 0x55446b889501ea 0xdc03784ab026e 0x26645cb418392a6) (w 0x2a244aa499995e2 0x12dc11f86529397 0x1ad43ae8da8847f 0x2d3431881450d66))) (q (q (w 0x1cdc3c287990f66 0x3d42558d49067a 0x318a19ec8950212 0x2504075860715f6) (w 0x62c19e89390b2e 0x216407482071602 0x8fc46b8dfb112a 0x23dc01b832d0956)) (q (w 0x60c048895300de 0x39342bb41838d02 0x16640c189ca847f 0x60e03789531076) (w 0x254c2cbcb2700dd 0x292457741838306 0x194e24c862e8b33 0xe8c1d4830b1b41))))))) (q (q (q (q (q (q (w 0xe161c28a87182a 0xdc4e5c36b1615 0xdd46074a898306 0x155c2978d9895f7) (w 0x32dc595c58d0b1e 0x37ec4da881d0946 0x15d403784ab104e 0x8860a082209a93)) (q (w 0xdc0378b271a91 0x3526544818315f6 0x158c679c50119e5 0x36667578ba69aab) (w 0x12ac41f820b065a 0x35240c18afb00de 0x39365d388da9b53 0x39346fd822110b9))) (q (q (w 0x4042558a891092 0x3524105806f1b52 0x36a66998cee8443 0x209c6fd820b1039) (w 0x2bec03784ab1512 0x38e2544cd490306 0x5ec0db8ba5017e 0x1e043a886ed0dfe)) (q (w 0x404423880b15de 0x39365a0896e9c73 0x8442558e391ae2 0x2a240f98e350416) (w 0xdc0378d490442 0x17c1f9841c8443 0x5dc67c84a907b6 0x1bac56e881b097a)))) (q (q (q (w 0x1cdc39e81ff13b2 0x5041d38e0312f6 0x12ac4ab89cb11b2 0x2bec41e8101006e) (w 0x3482544c06f0306 0x216c3738d499462 0x33cc0f9820b02ea 0x38d446c83210282)) (q (w 0x2bec41e81010ac6 0xdc03782211512 0x26d42c442218306 0x38e60d181c69513) (w 0x2c3a72ec4ab19ed 0x274c5ed4e818776 0x14fc2fd824d12be 0x1a4c348835b026e))) (q (q (w 0x20d2348c3bb13ae 0xeec348835b04d6 0xe6c4da86ad107e 0xd0401b806f0cb6) (w 0x20ca356c18306d6 0x19041b586ad0736 0x165e2cb80370306 0x2e3c418833d104d)) (q (w 0x1bc4248183006e 0x1ab65c78830867b 0x3a8a748c641119d 0x1cdc2db8bf10e82) (w 0x14fc3598c9d0e0a 0x86c266895f07f2 0x42407a83210956 0x17c4317421b912a))))) (q (q (q (q (w 0x20045fa84a7063a 0x7cc102853f05fe 0x2d3470685810aee 0x329464e87990f66) (w 0x20fc10d8137028a 0x2e3c4108833106a 0xc8411c889501ea 0x9ec25586ad1d22)) (q (w 0x1bc4248183006e 0xe7441f421b867a 0x1ab47488239171e 0xdc13d833d0436) (w 0x2c9c03788490306 0x86e2cb822100de 0x60c01b8b8f1079 0x12ac69d42398436))) (q (q (w 0x24bc3488e3685ff 0xdc1b582390442 0xa9219ec1830436 0xd6c20b8d79145e) (w 0xcf44a1826b13c2 0x86c01b836b1b2a 0x150472540378306 0x25ec37383dd08d6)) (q (w 0x35c46c48b591bc2 0x23ec01b88d90282 0x8e4101806f0202 0xde110821b125e) (w 0xdc110c6411275 0xa9201bc1830436 0x60e13589e1082e 0x86e1fc83f51bc9)))) (q (q (q (w 0x297a11cc20b1aa9 0x352439b433d87e6 0x4641a488590b2f 0x26a4437813706c6) (w 0x235c19083a7041e 0x23e22dbc06f1c42 0x2c04709810d1b6e 0x2164348c155040e)) (q (w 0x1bc356c92d1912 0x68422c47418b6e 0x1894763805b083a 0x364c15382a30722) (w 0xa944ba829888b3 0x92c19a83190e52 0x43447c8459044e 0x81c5808e1301d2))) (q (q (w 0x235c19082f7026e 0x12dc64488590e82 0x221401b806f065a 0x16dc49685950122) (w 0x21bc08c88588533 0x28c410783631a42 0xc841d383490e6e 0x131409b8cb111ae)) (q (w 0x235a22cc9a90a06 0x24b431187df05ee 0x12ea2dbc459026e 0x16e417d462393b2) (w 0x1a2412683f30bf6 0x1fe41a382fb96da 0x3a431187370f0a 0xc841d382071602)))))) (q (q (q (q (q (w 0x322442c86ad11ae 0x116449685470956 0xa6449c85b71272 0x365c199429980de) (w 0x1c543a183a1069e 0x28c477187270856 0xc8401b866b0956 0xc84739859100de)) (q (w 0x28c4199434f80de 0x1a6c4aa44598642 0x20ec01b82990b6f 0xdc354892c8533) (w 0x1d061ef87a68d5b 0x16da3a1cd970d7a 0x16de35680370a8e 0x9843bb85b91a19))) (q (q (w 0x12ac23284b90d12 0x1c141d3827b15d6 0x42417b81450d66 0x1cda3d3c06f01ea) (w 0xab2437c4ab192a 0x21bc3d388af0fea 0x2b7c56347a7874e 0x11940388e6904c2)) (q (w 0x1bc13d84ab0856 0x8dc18e8ee68feb 0x2ad4102824d1032 0x142c331890111ce) (w 0x1c143d383dd0fea 0xe9c0a28d970d66 0xcb434d895505ee 0x81c04888f7006e)))) (q (q (q (w 0x1ab46fd88590642 0x12ac14c883b1466 0x1bc08480f50b6e 0x34a44af486f8b2a) (w 0x164412d866692f7 0x1e641a38ed5047e 0x276439f86c912e6 0x8fe19087810eee)) (q (w 0x2db434485b904c1 0x162a130c973132e 0x982333c03710de 0x1cfc3598aeb0e0a) (w 0x28fc3c08777046a 0x5141d384ab097a 0x8da437c2f70286 0xcd42878227040a))) (q (q (w 0x3734394860105be 0x9ec575824d04c2 0x1acc38283a70642 0x116439b423791ee) (w 0x12ac2158071046e 0xf7c35e83dd074e 0x51413d806f10de 0x1c617b814311ee)) (q (w 0x1c411bc23f0975 0xf7c35e86b50ec2 0x1bc13d84ab10de 0x50c0a283a711ee) (w 0xbec575407185ee 0x116439b87850ff2 0xdc34d8955074e 0x20ec519806f0d5a))))) (q (q (q (q (w 0x8fe33385b70532 0x404130caff1325 0x1ab42db82998406 0x305211fc06f047e) (w 0xfcc62d42fb8406 0x5ec5b6857f00be 0x276437689730f32 0x15d428487810eee)) (q (w 0x116625b816f098a 0x143e29882151511 0x1bc08385b790b2 0x14fc41d823f006e) (w 0x3bb441d4601925a 0x33dc6904667925a 0xc8428786ad90b2 0x12ac300866711ae))) (q (q (w 0x20ec11f803700de 0x1f6a287c92d0a7e 0x1f6a300c51f0a5a 0x2edc2c48cb70a3e) (w 0x2d72333c20f136a 0x25024d4c25d07f2 0x297e4d48a2f9812 0x2ec41d083a51b9d)) (q (w 0x29441a48ed50c62 0x1ddc39f86c912e6 0xc8447b84b90f02 0x12ac11f8c1b11ae) (w 0x18c6037810901ea 0xf746fc8a5f0d69 0x23dc07a81090c62 0x255460d88d70642)))) (q (q (q (w 0x1bc29f823f0a8e 0x1cfc5f746318956 0xc8425584bd0f02 0x255429f8c1b11ae) (w 0x297e037823f0a8e 0x19a40cd80e10c79 0xd3c4d483a10d6a 0xdc33584ab0b22)) (q (w 0x1bcc517806f0642 0xf7c6fc87190e2a 0x37ec3188a5f07ba 0x15042a288f70956) (w 0x151c4aa8c1b11ae 0x386037853f047e 0x25044d58cad0c09 0x1cfc52889551812))) (q (q (w 0xf7425c87810eee 0xc8447b87cf0856 0x131c0a281430e86 0x255460d88d701c2) (w 0x143c2a385450a82 0x23dc03784ab0a7e 0x28cc71040e1847e 0x1e3439f8d6511ae)) (q (w 0x66e037895512be 0x3840cd8daf006d 0x2eda1a7c92d1076 0x16da287c92d136a) (w 0x1e343648d210ac6 0xd3c46b832112be 0x8fc01b806f0336 0x66e49680e11076)))))))) (q (q (q (q (q (q (q (w 0x24b40cd813719d1 0x1f6a1a7c06f1076 0x184c2dbccb70aae 0x20ec10789b50a1e) (w 0x39a457e4613925a 0xf7c4b989970d7a 0x34845de872907ba 0x5140a1861310b2)) (q (w 0x3bb446b8321074e 0xdc03784ab12aa 0x38441d823f11ee 0x66e1a7819b125a) (w 0xdc0cd8daf1259 0x1ab42b18e7c8c27 0x66c30988d70642 0x8fc01b806f0956))) (q (q (w 0x66e1a7892d1076 0x32241a7c20710b1 0x28cc348461392aa 0x216439f8d6511ae) (w 0x25544af8c890f1a 0xda4506463180de 0x41c1a7463d81d2 0xd3e5d1863d00de)) (q (w 0x1aec4d488771281 0x23dc25580f50212 0x3b5438d83330642 0xe7c1d083a50d92) (w 0xc844af897b0f1a 0x1bc318834f11ae 0x66c070883b006e 0x1ff46188ad6869f)))) (q (q (q (w 0x1fd448088af040a 0x1dd41d387a707ba 0x42435d87071b2e 0x3b32318c06f01ea) (w 0x514318463d8a6a 0x3a43098b011466 0x1bc4aa813711ee 0x1a4403888d68c63)) (q (w 0x1bc4aa8c8910b2 0x25540388a328cd3 0x1c631886690c62 0x181c318cde30529) (w 0x11142bb46699812 0x276411987990bd6 0x17ae25c8a431956 0x1e242bb87b708d1))) (q (q (w 0x10ac75289590f2e 0x1e5c61885768d5b 0x2bf44ee8973040a 0x142c473841d07e6) (w 0x17ac1ed83dd0d5a 0x12ac33489410b22 0x8fc47b80370cd6 0x1dd4037810901ea)) (q (w 0xe8474345eb8f8e 0x1c404885ea8d5b 0x2c0451981451b2e 0x1bc47b80e9026e) (w 0x1bc0838859040e 0x12ec3bc8bda8bd7 0x29cc15285fb049a 0xc6476c89410122))))) (q (q (q (q (w 0x235c5198be10bea 0x12ea383c8850956 0x12ac38383211a16 0x4dc11f803700de) (w 0x66c1a785eb00e2 0x20ea038c83b01c2 0x16da070c92d0cce 0x83c4da80e10a1e)) (q (w 0x2162070c92d1076 0x162a0cdc5311472 0xda038c03700e2 0x2c021a7c9390c8e) (w 0x21cc51a450f8c26 0x74c6b785570fb6 0x16de1058531110a 0x17ae496823f006e))) (q (q (w 0x25b45be8bab0e39 0x1bac518874f1cb2 0x184e0fa81010dce 0x5d40bd8065127d) (w 0x288421587190c26 0x15340fa81010956 0x33ac6c146138a96 0x4dc3c080b70dfe)) (q (w 0x14b413284bb0fb6 0x20641088d150a3e 0x23dc255853f0c26 0x21640fa810102de) (w 0x3b2c135836084cb 0xe5c6f18a6b0c2e 0x1f6c24e85f30cfe 0x22146b781d30aae)))) (q (q (q (w 0x29ac76541d39b5e 0x1bfc0d9819503d6 0x1f6c3c085610922 0x74c28f852d0976) (w 0x74e42c88850956 0x6dc05f8b7d0781 0x1b2437f817b1cb2 0x1e0435d87510dda)) (q (w 0x7d408084bb012a 0x4fc0e982111032 0x99460a81370276 0x12ac6d7895503a7) (w 0x8fc47b8037065a 0x7d4037892d0202 0x99603885eb10b2 0x12ea1cbcecb06c1))) (q (q (w 0x404255854708b2 0x235c132820300de 0x17cc4c2445980e2 0xa5429a82fb026e) (w 0x11644aa8c1b0a7e 0x40411f8885006e 0x235c132806f00e2 0x306c29f86b888b3)) (q (w 0x116442c8c8912aa 0x994037823f0956 0x9961a7807111ae 0x14fc2a38c1b12a9) (w 0x20640ff8b62869f 0x504255853f1a2a 0x25ba22cc92d0416 0x5044af878d0d92)))))) (q (q (q (q (q (w 0x34845a08d708a6b 0x11622f5c32103ea 0x404255892d0336 0x17ac42c85350642) (w 0x14d67268d0088b3 0xdc132814108b2 0x1bc0388101047e 0x1c4352803680e3)) (q (w 0x8fe1b58a64806f 0x10aa132c5050b19 0x1ad41ee875d046e 0x1d0443786b30d7a) (w 0x5141d385470956 0x39a211bc2f70286 0x41c42e446588ca 0x50408085348c27))) (q (q (w 0x199e52883e08a6b 0x26a235ccb1b0995 0x16643984707828a 0x9341f98b5c8e2b) (w 0x199a3a1c5c90b8e 0x16943d787a50e22 0x16961908591045e 0x383a333c201165d)) (q (w 0x8046de47759462 0x1e9e253862e8ef3 0x1f1e080846f1c05 0x257a3fac5fb19c1) (w 0x21de117887396ae 0x172a4bdc54b0855 0x1c5419c49858c12 0x26a65a382ba8e2b)))) (q (q (q (w 0x208a506c5011199 0x2fe445a4a218a0e 0x239c3048626945f 0x19ee292867b0fb6) (w 0x43446f840911f1 0x61e0c28119030e 0x290e0a282530d71 0x3634212842908c9)) (q (w 0x622232c1091b2e 0x1ec47c4a5f80f6 0x2a2602b85cc94e7 0xf8256bc0911495) (w 0x25a438787b7117a 0x8bc2c887370e76 0x9bc4d44adf8642 0x128c2f6426f86c2))) (q (q (w 0x261620089848bdb 0x1b24440859f0671 0x2b1a440c78d0f0a 0x3b2c13749a99cd2) (w 0x2c06683878c84df 0x8bc51d8465158e 0xc842a38a43074e 0x119617b81430956)) (q (w 0x8bc0808e5d0671 0x2cbe67b83389637 0x1f6a5a6c31516d1 0x7240e681a30156) (w 0x26a25acc51116af 0x1af43948973132e 0xc842558741066a 0x151c1d3880d0286))))) (q (q (q (q (w 0x26a60438a728e83 0x146a334c69b0cd1 0x182468b4a73834e 0xaec0d38e3a96bb) (w 0x19ec3ed867f0bea 0x28746448859146a 0x2d7431f8955110a 0x2c6c07041a798ce)) (q (w 0x18fc50e81a70beb 0x1f1c23280e0834f 0x16b40d388d7074e 0x255450e88f7128e) (w 0xbb431441a78c7e 0x21641c8860b1926 0x19f458d80e11912 0x255450e8885034e))) (q (q (w 0x2f446e441a78c7e 0x81c1378b57030e 0x2d7425b888502aa 0x2c6c41d8c8910b2) (w 0x61e49c8955125a 0x24b40c3846511ad 0x69c35486770cf2 0x23dc49c866912aa)) (q (w 0x16b431f8a1d128e 0x69e1018c8a830f 0x39c425d426f8202 0x25cc5248e5312be) (w 0x1ebc3d287ad0e22 0x9be255854704de 0x12ec3c086c91c1d 0x2b7c70544658956)))) (q (q (q (w 0x18a61d385d10c17 0xe9c69089d51c15 0x123474146778642 0xe543078d9c8cf3) (w 0x174474c467b8722 0x9be084826e8cfb 0x25cc3878e53028d 0x1ca439783df064a)) (q (w 0xce443b8a451a6e 0x104c11785470956 0x27ec5a547a59636 0x1f1e14a8c1a8f5b) (w 0x11940838859146a 0x18fc34d8939117e 0x2164083871490ef 0x221425588770cf6))) (q (q (w 0x18fc45f8939045e 0x19ee31f89550d36 0x12ac3d286351475 0x1c562c885d1045e) (w 0x11c61089d3158d 0x3b2c4ff47a59ce2 0x2dc06780a3037e 0x27141028819011a)) (q (w 0x149447387db0f4a 0x178c0aa82070cfe 0x1c54084826f0cfa 0x216451a82991076) (w 0x221425585471912 0xd042c885d1045e 0x20ec73b8858837f 0x17d2292c101020e))))))) (q (q (q (q (q (q (w 0x1dd43c241bf837e 0x51c1928a3a8beb 0xf7c2fa8ac7008e 0x1644255822f148a) (w 0x8bc4398b1b0ba2 0x1bbc0cb41478a8e 0x144c45787710746 0x11a43b784890cc6)) (q (w 0x1edc3cb87fd0aee 0x1e244b98add040a 0xf744af89c50f0a 0x3d41378acf0f4a) (w 0x32240a381010212 0x12ac354892d0a8e 0x174411788f7128e 0x2345a6426f8b22))) (q (q (w 0x8142bb88190906 0x257c4b989c50f2e 0x1e9441d8391040e 0x51c58d88590212) (w 0x23dc25585471912 0x51e2c885d1110a 0x22fc234c4651271 0x51c49685250c7e)) (q (w 0xd0433d826f037e 0x18fc4a08939117e 0x12ac51d4147830e 0x2a5c76a41bf8642) (w 0x6fc08487330612 0xc8412a8adf0e0e 0x8bc2e8814711ae 0x23dc45f89391282)))) (q (q (q (w 0x12ac0c3863f128e 0x61e0fa8850828f 0xcf20a3c647028d 0x18fc452426f849a) (w 0xe8c5d74147828e 0x3a6a19ec6870d06 0x3b2c0f74489876a 0x1496242857e8a27)) (q (w 0x17d61b681550321 0x394a331c36d17d1 0x1daa33dc70b0f0a 0x62c043807b16f6) (w 0x15a474a467f840e 0x1dc603181788e2b 0x84c5c4882b0321 0x141410a858e8eeb))) (q (q (w 0x20ae1908d208f4b 0x398a439cecb161d 0x14b44c748778e22 0x1414353858f04ca) (w 0x116446b46a7841e 0x24b434e80e11b5e 0x263e3c1833881c3 0x2c124e9c9971695)) (q (w 0x2d2c19947ad8f5a 0x1d243a589971462 0x117c6ff49d58786 0x29162758b9c9477) (w 0x311a3e9c1550fa5 0x1a7447f4a9786d2 0x23fe2e88ace8d3b 0x36c2567c3751b71))))) (q (q (q (q (w 0x82c42b4adf86d2 0xd5e1ba835690af 0x17b25abc6ab19e5 0xf4c43545ed8d52) (w 0x21ae1618c3287a7 0x1b3a085c4130215 0x104c6fb46cf8826 0x2e761e88d8c96d3)) (q (w 0x2b1211cc6ab0471 0xf447024ac5879e 0x186e34d861a9757 0x377210dc3d10435) (w 0x17442d24bb78962 0x2ef61d58c4e8b4b 0xf8231ec08f0c79 0xf4473443e1845e))) (q (q (w 0x105661a841487a3 0x9d2414c8291b59 0x30d41e84275821a 0x265c35e8afd07a3) (w 0x1d240a2814312e6 0x2f461d383c3101a 0x1d0214cc5470531 0x8dc437859f084a)) (q (w 0x5142a383411092 0xdac413423785ee 0xdd46e3474186ea 0x35ec762818c90df) (w 0x263a5edc20702aa 0x363c313498f873e 0x2f8633e83db0bc6 0x2fa6528870f07c1)))) (q (q (q (w 0x2fbe02f83db1a8d 0xfcc317829d0841 0x132424c85f31d7a 0x1a6c1a787c705f6) (w 0x12ac440829912aa 0x251c29a88d700e2 0x142431f86471272 0x20ec26284b7125a)) (q (w 0x12ac0e942998c7e 0x251c22c88d711ee 0x16dc42c81f50aea 0x22fc41d81470d52) (w 0x51c14c858b0c7e 0x25520e9c63f117e 0xa642ba81d301c2 0x38631f88bf028e))) (q (q (w 0x2552063c557018d 0x1a4442c8c8913ae 0xda431f88bf125a 0x3bb40708155028e) (w 0x1a520e9c14701c2 0xa6630688ed0e02 0x1a3c288861b14d5 0x28d414a82991d2e)) (q (w 0x255434d8ae30722 0x1c413d8885046e 0x37ec42c8947028e 0x22fc0e988d7125a) (w 0x18fc2c5863f0956 0x66c72d80e0846f 0x12ac45f8321046e 0x192c31f81d311ae)))))) (q (q (q (q (q (w 0x66e33589a681c3 0x74e7658bd31dd5 0x35fc5df8d7b0209 0x140c1b28155041e) (w 0x125c245800a820b 0xbee01e88f8846f 0x26e21a7c1a303d5 0x1eb41e244598abe)) (q (w 0x7f4101881c8b17 0x1ac0ff82f88b6f 0x51e325814685f3 0x211a30dc07f0315) (w 0x230a380c8ab020e 0x3b8c3a547ad8c26 0x151c25583c317a2 0x31bc65647c7874e))) (q (q (w 0x1b2a440c3a70bfe 0x1c5c0cc874b0cca 0x8141858901078a 0x18f476748ed8de2) (w 0x18f62538209011e 0xbda4dcc3f91cd5 0x1ef44aa86b3028a 0x9ec4a085d30cd2)) (q (w 0x3d44a3807111ee 0x20ec0a38a330212 0x19a631f80e10202 0x183c1de86310d29) (w 0x2d6474b46318d36 0xe4451a82950532 0xa66442869b0c62 0xc0c476863d1031)))) (q (q (q (w 0x23dc25b89390f8e 0x131408480f5110a 0x81c14c8955074e 0x251c08388590642) (w 0x20ec0a38a3301d2 0x18c631f80e10202 0x220431885950ba9 0x1f0414c89550a8e)) (q (w 0x16b43838d970d6a 0x9ec07484ab0cd2 0x3d44a3807111ee 0x28cc19082070212) (w 0x20ec0838859028e 0x24b431f80e10202 0xa62038c63f117e 0x21640a380e9040e))) (q (q (w 0x384080883b020e 0x4dc28742998c7e 0x24b4080883b01d2 0x1cfc6b288d68a1f) (w 0x143c265878d0d22 0x12ac14c89550a8e 0x41c42c892d028e 0x38445f81011076)) (q (w 0x1c632580710c7e 0x1c40838e7b10b1 0x18fc07081011076 0x1c60cd863f117e) (w 0x35d2070c60f0c4d 0x2f0c56341478916 0x5943b5419b92e6 0x9ac523835a8533))))) (q (q (q (q (w 0x143e10a81328917 0x22142eac6430ec9 0x183e0098009001e 0x5d2318c0711431) (w 0x313419a463d9316 0x18f2325c3250276 0x1f5a31ec4b30276 0x19a672c8339046a)) (q (w 0x5d2348cb7d0789 0x8941af46958f36 0x11b62368b9c8f37 0x33a3dec79b1df9) (w 0x127e0d181d9093e 0x15843e0c0b703dd 0x7bc23a80d48f8f 0xbbc15d4881816e))) (q (q (w 0x262e4fd83ca91db 0x172a519c6431191 0x1a0c1cf85fb0d86 0x151c0cd863312c6) (w 0x27820cdc99712e6 0x8f46bc46c387b2 0x57c36183531d96 0x10c5ce496382ca)) (q (w 0x274105849e8087 0x29ae1838e10893f 0x23e2191c3230665 0xafc1e54ac7822a) (w 0x2df470842bf8672 0x1dc609f877095c7 0xa225acc1411b55 0x1ce453642298452)))) (q (q (q (w 0xe9c6b28d0514db 0xe8c6324bd18a8e 0x525e9c3cb078a 0x15140214c3194d2) (w 0x25cc0bc84cb099a 0x12cc70a40438dda 0xda40a78a648967 0x30d605980ce9867)) (q (w 0x87a5fec14517f9 0x83c623c6a90a52 0x313e38e8c58989b 0x177a3c1c7830bbd) (w 0x40c25a4c598642 0xce4192875a896b 0x5d45a08cfa864b 0x7dc07c8a368eb7))) (q (q (w 0x28c44b98990946f 0x26460ba86e70dca 0x22040f38a9d03dd 0x15047524881816a) (w 0x2d060a08666953b 0x1c443648c451bd9 0x8bc2d2867d0f5e 0x169612a83210ba2)) (q (w 0x173251bc321146d 0xe7443e4aab9556 0x316e0a0875a988b 0x380a071c0e30259) (w 0xc141e4412d8ef6 0x1dea633c3a50ef7 0xc5415d477b8752 0x32560fb898698df))))))))) (q (q (q (q (q (q (q (q (w 0x327627e808d0845 0x8bc2ef83250fa1 0x3296034893e864b 0x265c4b98c3f0afd) (w 0x15ec6af8576987f 0x1a0c17586029957 0x132c0238baa85d7 0x123c74a46038992)) (q (w 0x50c7124cb18936 0xfcc2638aaa99d3 0x3f407686bc9557 0xa660af829899d7) (w 0x1c5c35d8ce9195d 0x2a657c3a10d5a 0x1aea679c48d0932 0x169449e4cf781fa))) (q (q (w 0x5045e84d05928a 0x18c1fc896a9a0f 0x8144014d0b827e 0x27ac2ef4d0d83fa) (w 0x22424f5c1fd0796 0x2d2a68ac8a9074e 0x2d2e4cb8b0f073e 0x5146e682350661)) (q (w 0x1b245668a270692 0x1372513c3210e7e 0x13c44f64d1789ea 0x8bc5cd8c1c9a53) (w 0x252a5cdc5dd0bae 0x190c485863f164e 0x246c63888d2983b 0x307445d4d37929e)))) (q (q (q (w 0x34dc469894706ce 0x138c26b4d37906e 0x13cc2b78cc489c7 0x246c469894f1a6e) (w 0x34ee1b68d809a6f 0x175c3448ac30ff1 0x34ec1cf85d90bba 0x57434b863f1296)) (q (w 0x1776469894709ea 0xd7234bc169133d 0x251a561c39f02d2 0x2ab425d4d3b8c8a) (w 0x355608081749a93 0x34ec45d8c1d128d 0x246c69b85dd106e 0x126430b8dd88bbb))) (q (q (w 0x247248dc2af085a 0x178c337491d849e 0x34de355892e983b 0xaea226c44d0135) (w 0x7a46dd838b0636 0x12445a687c7016e 0x2bc4488438b8432 0x1d9428d80149a77)) (q (w 0x246c4dd81d703a2 0xd5c0488791047a 0x2b7c2838acf0c82 0x1a0431f83190a72) (w 0x21c40aa8ca90362 0x17d4103884d06ba 0x2bec0aa836b0122 0xdac0aa89d71226))))) (q (q (q (q (w 0xeb412d8af883a3 0xeb628f8e8883af 0x235c19085971ac9 0xbf617e83be8b2f) (w 0x22ca1dfc05b06c1 0x247a3c8c8b100e2 0xffc26b4acf8c62 0x20162ac880495bf)) (q (w 0x2b7e2ac84eb15bd 0x2c1eb8c571cbd 0x2be62758011002a 0x13026afc5530759) (w 0x1bb407f817b0042 0x35be3cc89d90f42 0xf5a6b8c523167d 0x5d26bac16b02c6))) (q (q (w 0x379200ec179003a 0x740bc8c730082 0x279c529834d0a8a 0x1d3c4ba8d9f0dd2) (w 0x33c41e287490e9a 0x301c38b401d8282 0xfc61440419892 0x294e65a817502f6)) (q (w 0x1f2a6bdc08d1011 0x335c0468087029a 0xf4a66bc193031a 0x130425d803f0042) (w 0x1dba6bfc17502f6 0xf6426b4d81860e 0x277e4ef86849b07 0x362646580711191)))) (q (q (q (w 0x1b243f9863f1a75 0x22c474089131c1e 0x241c53288970c8a 0x34ee074836d0c82) (w 0x34ea6c6c39d1225 0x5c41af4d3b82aa 0xe7c1038a909b27 0x34ec0aa8b0f031a)) (q (w 0x363431f89110cba 0x141c1b68c0f120a 0x34ee31f89109523 0xdb42a38bf31225) (w 0x330c2878bb49b1b 0xd741af82f504ee 0x143e1b6850515f6 0x2c7c489839f1991))) (q (q (w 0x36344d8865b0d3e 0x241469d836d02de 0x191454881550a1e 0x2a441b689648a1f) (w 0x5bc28784e91206 0x5bc28784e903a2 0x13a63508e3483a3 0x35e2287c1ff170d)) (q (w 0x13b45e0496586d6 0x10b42278dd69523 0x4b6190812c889f 0xa8c54b80850d85) (w 0x1b0e619836904d6 0x173254bcc0b12ad 0x2ed643a8405044a 0x330e190821d0bbd)))))) (q (q (q (q (q (w 0x1e3a6bcc521087d 0x1e8c5388d8d98da 0x4c004800f0c8a 0x36326cec63f1112) (w 0x1e8c4448d9d06da 0x2400986450c7e 0x330c2c94d8d801e 0x19043c7876315ae)) (q (w 0x3c004801314e2 0x1e4c12a8d8c94e3 0xdb42c98d570f1e 0x3c004801306ea) (w 0x191453887a29b1b 0x22346c6863f1112 0x3c004801310ca 0x29c634f839a90cb))) (q (q (w 0x10f611783a70879 0x1e3c1b687d30f35 0x1e6e00780090026 0x1a942c98cc31111) (w 0x24009839b15ae 0x10f42c947d3801e 0x2400987d306ea 0x1e8c446879b001e)) (q (w 0x4c004800f0c8a 0x2b045c98708887b 0x182c44483a10bce 0x16942e8822f00e2) (w 0x4c004800f0f46 0xdb42c9878f0baa 0x21d421e8a7106ea 0x24007864510ca)))) (q (q (q (w 0x277c560443d8026 0x183c03888890cba 0x1f4c1ba8593045e 0x1e6c2e483a70bf6) (w 0x10f443e8c45111a 0x1e8c4328875044a 0x2400788850c8a 0x190443d443d8026)) (q (w 0x10f64108885087a 0x35b2305c52f1af1 0x4240a4460f8a5e 0xde23cdc32101ea) (w 0x38ca3e9c18d1a7e 0x12bc25d482181ea 0x1e2e293878a895f 0xfee2de83fb0b75))) (q (q (w 0xc843948be90e5d 0x16f65a98cf88b77 0x1622432c52b0985 0x5a46be487d8a3a) (w 0x22360ff8dbc9113 0x34f24efc16903a5 0x3fc35d4ad78642 0x28c0e24b5381de)) (q (w 0x219627c88649727 0x137a5f4c3691b6d 0x154c26f4c458ab2 0x30263518c089987) (w 0x34fe087811f0ed9 0x53e0a781590ed9 0x329a0acc0ed0d65 0x1162653c5911c4e))))) (q (q (q (q (w 0x14844898d850d42 0x1166280852f0a56 0x25ba6b6c0771869 0x321a2dec4ab0b7a) (w 0x25f47504d798802 0x1e843cc86c91b1b 0x1b1c59983369b3b 0x25f439685de866f)) (q (w 0x8145c345df9462 0x1cb65188d8c8d8f 0x2e1e2c885d108e1 0x192e076822f0c95) (w 0x286a6c6c6431225 0x2dba6cfc959194e 0xc2c3564b6f84aa 0x2a2654482729b57))) (q (q (w 0x36b629985230015 0xce2609c5911825 0x3b0c1874daf81f2 0x1b1435d8721027e) (w 0xf2c1e282e10e36 0x9d610382749b63 0xe260e383890399 0x304a6dbc1f90795)) (q (w 0x154c26d4c13845e 0x36f62028e5e9b73 0x39b2432c11d10c9 0x2cc54f888105da) (w 0x2a7e2958b389103 0x248259cc0e91c1d 0x2346a34dcd8aba 0xc147084dcf8a06)))) (q (q (q (w 0x1a4c1a984da860b 0x80c6fc83ae86a7 0x301c45d8b5318ca 0x12ec07786b512fa) (w 0x375e45689d90956 0x1dc46eb896117bd 0x12dc0b788b30a12 0x13c41018c270aea)) (q (w 0x375e45f87a10dda 0x2f626ecc5f70ca5 0x35ec4124ddd8a8e 0x2a6f0c2050406) (w 0x3a0a62bcc5707fe 0x378e28a847508a2 0x25cc3ac8bc5099d 0x36d445547598282))) (q (q (w 0x27e632e89f90d0e 0x2a345e2ccc71729 0x14fc4618a2f02de 0x1a9c1328a5b1182) (w 0x83c28285750946 0x1a9e2fd8d2284cb 0x34aa132c6ab04c9 0x1ed409a4d238232)) (q (w 0x2cde59b8db68f6b 0x270a695c55d1165 0x11f6043848f08fa 0x1ed2247c3bb1155) (w 0x1eec39f825517da 0x190c4584135826a 0x2fb62508c9e8f6b 0x136c0b381611b05))))))) (q (q (q (q (q (q (w 0x55c0b483769b07 0x2af655e85769bef 0x2d8a6ffc3271239 0x22cc45884ab1d5e) (w 0x179c6c84e03904a 0x25f44b0834d0cda 0x16fc3dd87b30e7e 0xfcc09b85d10b22)) (q (w 0x135c26d88b71162 0x22ec45686410c86 0x16fe12a8a150cba 0x1e8a3ddc4850aed) (w 0x13cc6624d9182c2 0x11e0238b68998b 0x12e4264895f004a 0x1e5c4ec89730976))) (q (q (w 0x12ac2a385770f32 0x378c2c18b5696d3 0x123a2c1c8b5117e 0x18ec651448f8282) (w 0x2fc41a4866d1356 0x1cfc4ec897d14a2 0x16043d087990f2e 0x22ac40488b7040a)) (q (w 0x5a425388b10c82 0x120c20288b90c86 0x1a4c1cf8a150b06 0x136c09b868f0bf6) (w 0x32cc1f988bf1bc6 0x328e1ce88be9357 0x301c62483070e39 0x25f44b0842b0792)))) (q (q (q (w 0x1e642a283078ea2 0x12ac2c089dd0f42 0x22ec4568eb5040a 0x142c2c18a150906) (w 0x378c45f8693073e 0x1e6238ec9ab1166 0x8142c087a1060e 0x22e41fa84a71012)) (q (w 0x22ec456871d1946 0xe7c28585830906 0x26ac4598de30d26 0x22fc3da88bf142a) (w 0xc1e45f8641116e 0x22ca00ec2030039 0x5045f8471d89e2 0x166c33683bb1156))) (q (q (w 0x22ec255806f0972 0x25f46eb888f0e3a 0x1e843cc873f13b2 0x281441282030b02) (w 0x190432188b71162 0x378c2418693060e 0xc1e45f8a150b06 0x22aa38ec4f1117d)) (q (w 0x1c7426d816916ea 0x285418388c31bc6 0x1c762c18203117e 0x151c2be8e2b0f31) (w 0x120c101871d1166 0x285418388c30b06 0x151c4fc471d917e 0x1e5c4cb8825142a))))) (q (q (q (q (w 0x281627a89949357 0x20942c089ab1166 0x28145b488b29357 0x7f442285231162) (w 0x230c38e88251356 0x160c6f18483060e 0x139c26b4307917e 0x1144183867889cf)) (q (w 0x19b432e8b60860f 0xdc45b84b90b36 0x190c45886410956 0x367a01bca151176) (w 0x12ac28589610ba2 0x14dc6038c49116e 0x22b432186411162 0x28542ba866b1176))) (q (q (w 0x25cc3d0875112fa 0xdc447879714a2 0xc1c3cc89d912fa 0x80c241858108a2) (w 0x7c233cc8bf0b06 0x66c09b839f15da 0x230c33386e30a2e 0x123460588091d06)) (q (w 0x1d442288de3094e 0x16043cb87a10dda 0x22fc2c182030906 0xdc44786791172) (w 0x25f44ec88ab060e 0x80c24185810f32 0x1dd201bc8bf0b06 0x6c45b44517811a)))) (q (q (q (w 0x230c32188b10a72 0x19ac24180370d3e 0x22fc50a85830aea 0x2b645cb4037860e) (w 0x160c2418b610a8e 0xdc18388bf142a 0x11cc2738536806f 0x2092273c451086e)) (q (w 0x1cd229cc203140a 0x352c1a48baf0c76 0x301c5b0865d074e 0x265c32188b11892) (w 0x1e5c3a8873f12fa 0x22b42c087a10f32 0x4dc28583070906 0x22ac26b84051172))) (q (q (w 0x14e427884db02d2 0xdc45984e71d06 0x285433585830aea 0xde2288de3117e) (w 0xc1e2b3856d1d05 0x34d2228c0251589 0x315c26c44e782ae 0x199e2528d508b07)) (q (w 0x118233cc223083d 0x136a230c3e90152 0x15ac60c471d82d2 0xbac34347758c1a) (w 0x1a1e0398c3485d7 0x16224d5c20913bd 0x293a4efc58d006e 0x59c6c84a4f823a)))))) (q (q (q (q (q (w 0x2b6632188be958b 0x2bb62a985591d05 0x1b8a5b0c5231c71 0x2ab45774b69874e) (w 0x1e843648107155b 0x320260cc79913b2 0x20f2651c091080a 0x5626a8c8a706ea)) (q (w 0x101433c415981fa 0x30fa33cc4f310c2 0xb2c4764c3f8a8e 0x126c6b648ed870e) (w 0x36460fe8b0c9adb 0x133c264863704bd 0x9c212fca5112e6 0x49401d42718812))) (q (q (w 0x225c03888988c6f 0x2ae40838b329b3f 0x254c55c88589667 0x247a6ebc90f117e) (w 0x3a526f1c90f00e2 0x36da702c51d0a4e 0xf5c20f4e0d861a 0x111450d4e1387b2)) (q (w 0xf2c1e2867505c2 0x19ba222cc49180e 0x1f6a161c3c30586 0xd3228ec51d0a4e) (w 0x2e362558141171a 0x2b3a70ac1a103d9 0xb1c2264e218c7e 0x53e0ae814e858f)))) (q (q (q (w 0x1f1a226c5671409 0x13ac40247c78422 0x345e0ae8d16940b 0x293a6dec4eb1b79) (w 0x17646274a4f89f2 0xf8619083e0989f 0x2be20e9c20903a5 0x115c227443f887e)) (q (w 0x2be62168d78889f 0xbe2609c5d11825 0x15841c542f9861a 0xaae1558d808717) (w 0x1f4a5b5c0fb16d5 0x28c419247d389e6 0xaae1558dd0864b 0x1e6a020cc010081))) (q (q (w 0x3004222479b8826 0x35e608a8a06888b 0x360641e81011181 0x19d439685e310d1) (w 0x1142434c97d07b6 0x114625c84bb1802 0x15d4281881f0b0d 0x230c3d68b2e903f)) (q (w 0x14842ab8eb0965f 0x291e52386929ba3 0x3022228ccdb08a1 0x298c58a4c098ac6) (w 0x10ac2a582ea94c7 0x10fa175ce670f9e 0x36f45ae8a4507ce 0xf64667878e887f))))) (q (q (q (q (w 0x2d7632f86708f9f 0x27123d8c6ab0f61 0x2bda6dec2030282 0x1aec1908da70d5a) (w 0x276425c80251a5a 0x27143cc81450286 0x3896255857b1916 0x389e0a8815b0f3d)) (q (w 0x153a6b6c0a51ad9 0x14846ae454f8a1a 0x16cc65f8cf89abb 0x3fc4714cbf8b6a) (w 0x2eac5ce8cdb00d2 0x336c1618a1a91c7 0x1e343c2875112fa 0x95412988e319f2))) (q (q (w 0xd342a6854b049e 0x50425583a70866 0x261c5a98de884a7 0x238e37687510ee2) (w 0x2e7603480ff02ed 0x18d41a182c31239 0x31d248ec329064e 0x24741a64c758952)) (q (w 0xd0442483a70692 0x1a4c59e8952923b 0xd3a719c9570776 0x2ea1a7c569040e) (w 0x2ee6cd84a50a32 0x83c05d81331ad1 0x155c43e40bb865a 0x14141078d9b0267)))) (q (q (q (w 0x21f66a78dcc8a33 0x1cf456e853f14d9 0x230443e8141074e 0x2bd46b2487d907a) (w 0x190c26d8911026e 0x2d5a536c4ed0aba 0x156c3498bdd03aa 0x13b453689570d42)) (q (w 0x2bd60ea869294db 0x13b46988db90a75 0xdac53688d89a63 0x196a6b4c8a71aa2) (w 0x37362ba85011a6e 0x36ca6b4ca151ad2 0x1c0b6896306d6 0x14043558d94800f))) (q (q (w 0x2d5c43e895682db 0x17ac42d820b0472 0x35441ba836b11b2 0x244450a89a7114e) (w 0x35a44908dcd0c86 0x21f60ab81908bd7 0x258e2e485fb1a95 0x1466282851914b5)) (q (w 0x146405d8d5d1b35 0x141452d8563142a 0x14660fc8a028177 0x158c6e3817f16ad) (w 0xc3428c40bb8176 0x2d44211808d1036 0x14bc22a885b020e 0x17ac6cd8e8d0b1e)))))))) (q (q (q (q (q (q (w 0xe9c1b988c10a0a 0x2ec4ab836d11b2 0x2ec2ab8b568177 0x2ee1078505196e) (w 0x366c74685270b1d 0x32dc05d89110266 0x2ee585820f0a0a 0x146640d83f31c61)) (q (w 0x2ee2ba8d370175 0x280e20c8455190d 0x13341ee846b0a9d 0x292451f8d6512be) (w 0x12ac0a0897512e6 0x283c49087290e62 0x2d446c0893b14da 0x252c4d38641142a))) (q (q (w 0x20f42f5857511f6 0x11ae32189110176 0x28c46f680fd07c1 0x1cec3db870f0e6e) (w 0x2fbc25e454f8696 0x1e1437689d902ee 0x12ac1f984cd0f1a 0x5a472b8921190a)) (q (w 0x3604251883d026e 0x190c48880bb0c8a 0x11ae23588d90a02 0x20c51fca671a8d) (w 0x296e2518c850422 0x17ac44686230dcd 0x248425586451b02 0x190c488846b13e6)))) (q (q (q (w 0x26f2311c0bb107a 0x280c29f84bb07e6 0x206c10887b116ae 0x27cc49084ab0c46) (w 0x19146c084a308d6 0x190432189110176 0x14ac68840bb8a02 0x68c290851a88d7)) (q (w 0x1cfc3a8827c8c47 0x139e27984e684fb 0x80c3818ebd1829 0x13c441e8d811242) (w 0x1914321891114e2 0x2ec497869f19a2 0x1e8461f470386d6 0x254a3d8c6e50dda))) (q (q (w 0x181c67049bd8176 0x29b61ce895294cf 0x8825f7c64112a5 0x29b44a182218ba2) (w 0x229a536c8a712a6 0x1e02110c9530442 0x1dda2a8c93f0aa2 0x12f625e8a3d1696)) (q (w 0x24bc2a384ab034d 0x2ac46724b4b937a 0x1a241ed87fb0832 0x18742fd8db5097a) (w 0x196c6708a1516a2 0x2d2c41e850706da 0x250c2a389530956 0x2db225ec9bd125e))))) (q (q (q (q (w 0x1d4455886e30a32 0x36d434487ff0ff6 0x196c670861d0bf6 0x151c4a9850706da) (w 0x360228cc9bd125e 0x229c25e8519134e 0x8844a18a6d12ae 0xf445b6422191b2)) (q (w 0xf744b989970d7a 0x37b451e872907be 0xf4611785470956 0x34d440d82050efd) (w 0xc8411783d101d2 0x5140a186451182 0x20f44068507026e 0x254c47d8ea7074e))) (q (q (w 0x29b44ab8547114e 0x88611089bd125e 0x8861108bef1275 0x1b240bb827f141d) (w 0x257c35c878d0dda 0xc8425581410202 0x9fe1ef85ba82ef 0x254a1e8ccad195d)) (q (w 0x10e225ec8a716a2 0x1ae625e88c10642 0x1cbc3878de70515 0x252c08486bb1582) (w 0x382c0df828b91f6 0x229c12a82210d72 0x12ac46083210e0e 0x3d40df46b9897a)))) (q (q (q (w 0x6fe46084bd0d72 0x151c1f985cf12ad 0x1c4c25984cd049a 0xcd4394897512e6) (w 0x24bc255814301ea 0x2a5a259c321137a 0x26f4497853f0a8e 0x2f0c57e44bd92a6)) (q (w 0xc8419a872912e6 0x377a35cc943097a 0x173c2e589570bf6 0x25cc4cb8afd07e6) (w 0x203625e89bd125e 0xd1440687290661 0x257a406c24d0642 0x12f4190880d1602))) (q (q (w 0xd1a406c8c11286 0xa2e190828b0872 0xa3402f8507083d 0xf6c39781710e1e) (w 0xa2c51e83350d72 0x254c11084b3101a 0x20f419084ab1486 0x6fc4a184bd02ee)) (q (w 0x26f449788a71182 0x1914453895316a2 0x181c64d417792a6 0xfe40a28ba8837f) (w 0x7cc1868a9a8517 0x63c0c6881b00be 0x2e142c044399a6a 0x12f650a89528967)))))) (q (q (q (q (q (w 0x69a35cc5690d25 0x24bc255883d1b02 0x69e25e832d137a 0x10e45d6804f11bd) (w 0x338c1af824d04ee 0x19041b688a702aa 0x2cf428c8db50a0e 0x12dc0d3836d0736)) (q (w 0x229c0bb88d90442 0x151c71941a792a6 0x26f449781a70a7e 0x17d20bbc17711b2) (w 0x4dc1ab41a78a0e 0x254c4de892f17a2 0xd5c4a9422182ee 0x88446c815502ee))) (q (q (w 0xe6c4a9883d167a 0x5dc13d8d51107a 0x29c441e422192a6 0x254c0bb827b1aa2) (w 0x3a44ed89668873 0x26f44978137031e 0x5dc13d8d51107a 0x24428389c512a6)) (q (w 0x88421c89570a8e 0x254c4de892f0956 0x26ca110c83d02ee 0x216a21cc1f31712) (w 0x141c1ab843903fa 0x20f413d8d5103e6 0x26f4497895302ee 0x1c0c6fe42218442)))) (q (q (q (w 0x12ac101853511b2 0x5dc4a989bd125e 0x254c50a82210202 0x56c0a887688443) (w 0x10e64de892e86af 0x220220dccf30835 0x188461c45198ae2 0x2aa464282a70a6b)) (q (w 0x17d42028aa88beb 0x13bc0a88bdc8beb 0x18c02587708c43 0x12e07f8ee1127e) (w 0x12c25d855116c5 0x319470882e505d2 0x80c21587191436 0x12e2a085450956))) (q (q (w 0x230c34f8c1b1155 0x14fc2a388bf11c6 0x1e044ec87990af6 0xb9610188ad1176) (w 0xf747598641117d 0x5bc17284bb0972 0xb9645888b30956 0x1d9c45f89591de9)) (q (w 0x1e5c0cb89731da2 0x1dec2bd88c30f32 0x1ad438d86f11bf2 0x1bb4624877116a6) (w 0x80c45688bb0ea2 0x3fc07780fb05ca 0x88460384ab0976 0x65e45987911162))))) (q (q (q (q (w 0x230c2158e3f0da5 0x151c2a28541117e 0x1e343d0857b0a7e 0x80c45688bb032e) (w 0x12ec07f80ef05ca 0x65e45888b30956 0x279c3b88d450af5 0x65c3f987f10dda)) (q (w 0x22ec25d80ef01fe 0x22cc2558203115a 0x5d20cbc2e51162 0x1504263842b1dc2) (w 0x15ec603804b0a8a 0x1e643f88c490ee2 0x276452487510dda 0x88417281970f02))) (q (q (w 0x22b445d88b10f22 0x5ea025c8b30406 0x31f20cbc175194a 0x347a172c3090bce) (w 0x117c2fc42e98946 0x151c65c42d985b2 0x15463518c2288bf 0x12a369c6dd1095)) (q (w 0x4fc5a9404b896e 0x1bc610185808dbb 0x22d2381c4e906ed 0x13c428089ad0096) (w 0x17ec32e8d4a8ef7 0xfcc2e785cb1186 0x28543c287f9099a 0x1e462a384328b9f)))) (q (w 0x5044bb8e3d1719 0x230c1cf8f08901b 0x2dac712853f0f22 0x22ac50a81410406) (w 0x425c8ad1176 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(3,41376907135313369987450112353240137861),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(14,262472607989657013525521047569),(20,8412530502476195242009),(21,7674638256168252850309),(24,7969880750134456926341),(27,121510062096436),(32,14611532850166615097376),(33,589437682971393781237757212902465940373508),(35,21460351885657318893985796),(37,64684172614145092874477593),(41,1035923583082487951),(55,6235476935654773530676),(56,16979255381),(74,30528513261074680861827077),(93,138555177050236),(99,136354543165644),(105,175924880547857),(111,1531270604228059155),(112,1153061708178784431),(113,6641530511650326749316),(117,17114652870),(123,4686022487209387941920),(130,1117016414928412825),(133,15717068780756244143063044),(149,7859128219301800099880),(150,3210012722242485690388),(151,954862087519273109),(152,101717107875892),(153,9445746396066469290144),(154,38387453520386983515840553),(163,1013430876934627488),(164,51509329287318229683920247373133037572),(165,25994340335139282386731012),(167,824242854582845526),(172,14499438108649850052614),(182,136904298651817),(184,1121523314164293729),(187,1134999473396310101),(193,8523373144340304363689),(195,1008892084880678937),(203,1012719580152844817852717539348),(205,124830114095222515898785879),(210,986374640124461203),(211,1121496923267866760),(223,9445881510651822882961),(232,1121512867729973332),(233,67102135271651103778979985),(235,314473646274736963223181254703),(239,563017030140936217),(269,262474421489161483201370275844),(270,20737679485),(271,1153045214430232729),(272,138546787311701),(273,108312969494662),(276,89462466222551896017911816),(277,118761685704839),(283,123709689569413),(284,140204444491933),(287,1121523313090568342),(290,828761848849604741),(291,1062975419295572101),(292,810742502202318980),(293,1026919682631049348),(296,2150190453584585897409895756611588),(297,28318010490767807072321678096759002824201119932434),(299,14647012062339038109700),(303,8377363106487111451337596602859560),(304,3579091736499086163988),(306,1121520014354227252),(311,127001042673703),(312,15503646855),(313,1040440377788924038),(314,999920074092650643),(315,1035923583082487942),(316,1035927981531652230),(318,15975159621249495539749),(319,765078077844845233383405953065),(320,1148554258851471495),(323,572024229194088480),(325,257522661627167870578587910151),(329,6789163013784072274053),(330,140204377366732),(331,3210012722242485747737),(332,1144014920800567422),(341,262470492148165809932799000625),(342,186923084324932),(344,138551150149788),(345,4685968444013389733913),(347,1585336894333050960),(348,186922815889476),(349,102266259734690),(351,11807303344999421444116),(353,14020966716627682312237),(355,1207024624592855044),(364,138554371768461),(366,26297272892436123134140436),(370,563005481778749472),(372,140202833805465),(373,8276168942867201505423600160178242),(376,4564057206446336809721012212007047),(379,4685909891720541560854),(380,279245718563242001),(381,136349240819719),(382,1144045709810942134),(383,4685909891720541372436),(386,11806353090425982885913),(387,1004420928095289396),(399,7969880750136470216837),(401,169328750534676),(402,1032473428561937776667439472646),(405,262462330902642123870004674578),(407,16020111946448388237721612),(411,562996686222557204),(413,631425591512791666821495521437),(414,7748194942240954539450896461873196),(423,9408825870374407446678),(425,77380661294731738014490807),(427,9298127371192272715900),(433,136349710737540),(439,4686036011752366989337),(448,1396146124343336982),(450,172881056431560997871109804573648106979345),(452,623988277361513036796581281932),(453,68009715035036669172654216),(455,851279847053607069),(456,1139514621251829917),(459,824253300950188182),(460,841883854657747412419073966085),(461,140754199969945),(462,17114800359),(470,9445872500154973249752),(471,53332622573600),(473,279245718563225617),(479,896320791733518471),(486,80273342496835),(488,421967749342211455522458759613479662010372),(489,32039670540121858879045636),(490,1121500773102297223),(491,887298196832829572),(492,896305396087570564),(496,886454532439467932373360123908),(497,262473514278206863475046973444),(504,1026937276964839556),(507,108202698242201285713911815),(509,886463599641382996314285588558),(510,1468229558850871302),(518,127008022798471),(519,1035945575865442438),(520,4686035998007800537110),(521,548888),(522,115457101795687044351639596),(525,8043753302521682133125),(533,15053020595190753755202),(535,923326993851793540),(537,4686035996358532849689),(538,932334193106534532),(540,16912449632),(541,986377388634980484),(542,1335320),(543,127008962781399),(546,940931148534549566186618109984),(550,136903896260761),(551,9371981930071911170222),(552,567654133250253927688188317675075574317134),(553,140753461944496),(556,75263934301227324539912276),(559,14093884498192760496175),(560,8707854109071897763973),(562,3726634162789711945748),(564,74961812923264520769839124),(565,1013428677709635717),(566,4095636590559383044100),(567,170979897286676),(568,886471457437845056170932953120),(573,9445881510102470025350),(574,65289632094028340084744325),(580,140200551743650),(581,77077544224957611994587298),(583,77076068467364532108599319),(591,68007870329103000978653317),(599,186922681139219),(601,197368847400992),(602,11363649242107862032389),(606,16912449588),(616,15237433991083321770006),(617,1013430876867526816),(623,122060287959175),(625,1013431976379195590),(627,118207768854673),(628,140204444491959),(646,1531276106215890964),(647,175924612112401),(648,1139547059999326365),(649,67102135271651103980306574),(651,534845714311305616931012354100),(652,304930057332491587581295972818287269576839),(654,1117016417478811854),(658,12986944728737727643665),(666,127008023126193),(668,75263823593752275607519265),(670,193520556818461),(673,119688342092277903713206338),(679,2089338269688743300257584777469974),(680,1148541614937571541),(705,67103426741923787264245910),(709,4685896367175616430100),(713,756685010740740136),(715,74960116002953724585811990),(716,1932090974889484317),(722,3984960646211910934569),(723,1117016417478754461),(724,9150557956290641444996),(731,85772108308513),(733,93393320049403090404974596),(734,3210116313280386867225),(735,2776744983852405424431067417084369179519647785),(736,1035927981732978822),(743,69124906672789640593372766039225827350),(746,1121476580557750356),(749,227056332455986),(750,7181353014),(751,1878069770868662313),(752,169328750534692),(756,32947139744644019507281964),(757,1135044010395533352),(758,139103590686896),(759,15369609380),(762,4381532844222956603405091321462917),(764,1135037413527748780),(768,1139547060267884750),(769,6936846558568276579038940627583052),(770,1648386740299874350),(773,1013431426018992285),(775,8302034751047588905117),(776,17114652879),(777,9371648620261259255829),(779,1144045712428351662),(781,65287897906426778783719557),(784,1148541614467260563),(785,123709958086813),(788,38387195256953955764576297),(792,2072663),(795,59244043621148172366184581),(798,3468379716618840866835),(805,30528586917451534510006291),(809,140753327726768),(817,9187451426842921345172),(819,1153061707440652433),(820,762603104460553606615871422470),(827,38387195184879868917915677),(828,8523364126693675565190),(829,125732122554547016065908743),(830,13134568225872583925796),(831,76774759246118059324375166),(835,7674566194725924208775),(837,1148554259522642124),(840,14906410433264178528288),(842,1589788262325731348),(843,123709488226487),(846,140204712927439),(851,1153061707440439407),(854,1819512527802261548),(855,1751936540138848260),(856,8191210140627708854419),(857,1769950938648330244),(858,1787965337157812228),(859,139654687866980),(860,140754602909886),(861,1823994134176776196),(862,1842008532686258180),(863,130855843242033),(864,229256563433492),(865,8523220013705361375385),(866,1769972931565568044),(867,175928370339857),(868,3547445),(869,15385134030717125541914),(870,279253417023815712),(871,885524789128048197636),(873,262470492258846274375257702404),(875,3318029),(876,2988723844902211919876),(877,229261395861589),(878,122406949352292283289100309),(879,65289927187903518518485139),(880,2629943),(881,1441205211233591313),(884,3449113),(885,3514649),(886,3547417),(887,3219739),(888,193520556703769),(890,3318043),(891,3350811),(892,3416349),(894,3514653),(895,3547421),(896,6715425576530815139861),(897,77078208492392950309126296),(899,3800421137435417001991),(900,886396201694690895436865437737),(902,3449129),(903,3481897),(904,3547433),(905,1396163716931960851),(906,9408843893572164190248),(907,1783483730447679532),(908,14942340130748496445506),(909,1819512527466643500),(910,122060287959223),(911,1176501089039917271056484411686916),(913,1026940575633997924),(915,1878068121400131634),(917,175925081907225),(918,229256563433508),(921,421967749342159458715783104809592705564676),(922,15385147574503101579341),(924,3137847),(927,3547447),(928,1121498023382663192),(929,71939609054690740957233174),(930,31133566412661804285370376),(931,80273342496875),(936,3547457),(937,1153045214430208153),(938,3689691126247949647876),(939,3252551),(940,15238050988080897646617),(941,2029380556482165260308),(943,11843278096073809510408),(945,1026900988382969956),(946,954843394345042004),(947,14610298737421724516418),(948,1134987379439861884),(949,1143994578694602878),(950,963850593599782998),(951,32039854998555396720312336),(952,10330568516987066195975),(954,140204712845519),(956,10330613552982870097937),(957,9187455928786032599065),(959,279252317310844960),(961,3726521555206640369705),(963,2629913),(965,9445746394417000456352),(967,819735405523927094),(968,4686035998007800291353),(969,1035908187637710950),(970,684627416702812184),(973,6287759928510736227634058669236230),(974,311992929939422362203222278210),(975,1008886589873487968),(977,810728206269186100),(978,77380439947315850935247001),(979,140753327489169),(980,3449189),(981,3481957),(982,9371756723147742289941),(984,10367642179909597126688),(986,136901277941812),(987,3481959),(989,1585320401457242129),(990,101167352086678),(992,8191286718314249896081),(993,262463237744567271133242507268),(994,4021840609817492029444),(995,1013423728363749521),(997,657604719426961424),(998,9408839379524223475862),(999,534855082711522775972787028022),(1000,15385052987364913618985),(1001,614083245963778481402508656788),(1002,127008693756039),(1003,6247244621162274576897000062631940),(1004,6247244621162274576897001472032774),(1005,136354073264332),(1006,1031448024222597253),(1007,1116993323170717828),(1008,1720550988039798831),(1009,1396149973305188390),(1010,8523422683936004055175),(1012,563017030140674077),(1013,7859069664260307075112),(1015,7674638251220450508936),(1018,136904700715105),(1019,484579372508127609298420768501293839138852),(1026,9445746396616225120463),(1030,970198123108223836540858628934078569350561796),(1039,8302034753246813429788),(1040,14647097636781151133702),(1044,56830784619348350871457587738250985476),(1045,1387155418165714973),(1052,14093884496543895789647),(1056,130857387352233),(1060,1491011),(1061,5050770655888806756851442419925017),(1067,1013428127954239645),(1072,127008022667411),(1074,1013427027301343385),(1075,22885146732),(1076,1878126947084050485),(1077,4575283464424686755886),(1078,3136252754899148914708),(1079,1153058408905384089),(1081,1121496924073246873),(1083,15975348768584748933125),(1086,7969961814928219381896),(1087,1040450275608494216),(1089,1121523315238346888),(1091,125909182128261),(1092,140202162446502),(1093,8301958157414907936913),(1094,1261030437329993745),(1098,68725181423636),(1105,117110270566547),(1111,1720444883154198590),(1118,107598235323386772274356229),(1122,7563957791726800871560),(1123,1270064574820999191),(1130,15089936610131060293671),(1135,8412688191692588884104),(1137,8782545827966774614565968322756633),(1139,16644784337),(1141,139102919516317),(1142,105016045478050),(1143,118209647976595),(1144,175928370511901),(1145,99516339634323),(1146,1585336894333083680),(1148,136349240836228),(1150,210562987048992),(1151,13134545706772720951337),(1152,572010485097414688),(1158,6896232216620433909786073026838532),(1165,1144040762948034725),(1166,63144820938417884861338463624692416516),(1173,208915598770267),(1179,968388282382753937),(1183,15089828501747556081668),(1188,10330568516986596392967),(1190,208915598770235),(1192,855784546662424726),(1196,12618036870511105556559),(1197,6936804533563372576901),(1198,1720444885033271358),(1199,1540282755446382614),(1200,1878069770868924493),(1201,14094352895096008949815),(1202,9187518980837935972488),(1204,3416421),(1205,28412966809682178847457288),(1206,1387155418434150425),(1207,1387155418165714969),(1208,1148536666665377990),(1209,3383639),(1210,3383607),(1212,18740379584583234373206036),(1213,1010197459362780702218998349890),(1214,3416445),(1215,563009333559427104),(1216,4686036004055785652256),(1217,37783433323428041827393568),(1218,15503843494),(1219,10330568524683647590420),(1220,1265563178176782358),(1221,25703088160),(1222,175928370511897),(1223,860216669107421204),(1224,28412966733120985182158868),(1225,186922815889428),(1226,122060287959193),(1227,3383679),(1228,572025878663061559),(1229,6936791011218812985484),(1230,84122774044758),(1231,123709488226454),(1232,10330559503190271901704),(1233,1035932930072174726),(1234,1540340480276619346),(1235,1482876),(1236,136349710696585),(1237,67103315912816914985099409),(1238,119309091897396),(1239,14563876948),(1240,14563311640),(1242,14563409944),(1243,2892061),(1244,255041944849045820856086970372),(1245,8412688191693192757380),(1247,2531613),(1248,25568870432),(1249,7674552683927042113669),(1250,3579091736498884837398),(1251,4686036005155297280032),(1252,101715093651496),(1253,1153058408905498793),(1254,3449141),(1255,140202229817494),(1256,119307280056406),(1257,1860056471401119795),(1258,4685896367175616561172),(1259,140200082071702),(1260,3416405),(1262,3579091736498885148704),(1263,77379554490087313092378676),(1264,127006882062505),(1265,127008022913193),(1266,15503909030),(1267,3514721),(1268,176478126473248),(1269,30528955852337957577236509),(1270,127008090284182),(1271,3449173),(1272,25692699239101327122530316),(1273,136904298913942),(1274,115465033918161135642271766),(1275,140202229817479),(1276,945861452287818527794860376116),(1277,3137857),(1278,123709555261576),(1279,7010469897823791005838),(1280,176475173322772),(1281,8412710711890688999622),(1282,1153045214430683343),(1283,990910679573176468),(1284,122060287959187),(1285,1860020734655873062),(1286,1121515616441466934),(1287,11363577185613537116185),(1288,6198795141428650868776),(1289,8486475169086804394118),(1290,16711122996),(1291,1116976830227316788),(1292,2072660),(1293,262470492037476332793191841836),(1294,2072628),(1295,968383332164452484),(1296,1121515615501484056),(1297,14497276039),(1298,186926976639058),(1299,71946534327728328598774704618162470952),(1300,140202229817497),(1301,7969700589106596290695),(1302,118761014739080),(1303,1121497474365390900),(1304,3416373),(1305,136901412159542),(1306,1153060606586618013),(1307,3578916077418162888726),(1308,382851051860410397),(1309,130302598054029),(1311,77379554463061318556713096),(1312,14563876950),(1314,127008694296791),(1315,9445881505702342918306),(1316,3514709),(1317,101166412488840),(1318,1031448024155627655),(1319,8301994186211859808392),(1320,3383655),(1321,6896712543703828602035422833614868),(1322,1153060608801546448),(1323,77380587521269540660576461),(1324,38386973864499874327953428),(1325,1153045214161674373),(1326,1261023840260243476),(1327,6789122479188201341063),(1328,1144045712428294318),(1329,9445868003702574022853),(1330,1040432681274646678),(1331,140204444541025),(1332,999920078253432979),(1333,11806353090425982754833),(1335,5571195963677308502036),(1336,140204444156057),(1337,999920078253678749),(1338,860276049581342867),(1339,1878069769794920477),(1340,9371635123209427206198),(1341,3468379745757912309780),(1342,20737663098),(1343,3121509),(1344,563017027187671060),(1345,972894631258988692),(1346,7932820611758193541265),(1347,216190375977730068),(1348,1040440377788924055),(1349,572025875844186150),(1350,1121498015665127448),(1351,1396185707164614694),(1352,136904298913976),(1353,571987392601571360),(1354,69827377479712),(1356,65288783422205409042309253),(1358,37726193094674034116344214189023417346791640809476),(1359,8302034749398522790045),(1360,118761014722696),(1361,118761551667336),(1362,563017027187785764),(1363,833265998702510121),(1365,93700273843785612973760562),(1366,12545173125540526399508),(1367,274854729019115366590001463342),(1368,3449175),(1369,1724930340168548422),(1370,38387896201690914952200230),(1371,9408956492909435797708),(1372,562996686222671901),(1373,27985420410),(1374,563017030140936272),(1375,563017030140821536),(1376,169328482099236),(1377,118209849516095),(1378,968372886065676340),(1379,9150544413602230616196),(1380,9408654724793481052317),(1381,1441221703438303264),(1382,1396149973036736550),(1383,16980574422),(1384,4686022487209387999264),(1385,76774980719648480066453646),(1386,28992069757),(1387,279253417023766550),(1388,14295662644),(1389,3121495),(1390,3514711),(1391,15101255887),(1392,1860038328989663302),(1393,1000352270494106862064731783193),(1394,4686035998007800537158),(1395,194072191344660),(1396,563017030878756896),(1397,1396185707164639270),(1398,8302039254097393516596),(1399,1531270608053510173),(1400,25502408829),(1401,1121489226485145748),(1402,1153061707238875287),(1403,53332622688288),(1404,8523422701530337902799),(1405,136904298537113),(1407,187473242865696),(1409,1148556458747240655),(1410,279252317310812180),(1411,108202698242201285109932073),(1412,120411020517526),(1413,140754200305848),(1414,563017030140936224),(1415,136901949841561),(1416,140753461969069),(1417,4685909891720340357152),(1418,9445868003702574022860),(1419,810733700538114069),(1420,37783433323421443952320532),(1421,3726634162789711945753),(1422,28412966809694825110355993),(1423,1157562006184059030),(1424,1711554783766814740),(1425,140202229817551),(1426,1121489226686472340),(1427,68725181423641),(1428,4686035998008270110752),(1429,5192853996842175082208334248607768),(1430,1117016417277452492),(1431,76773431076026304839696420),(1432,6641584539998018142233),(1433,68725181423645),(1434,193520556695584),(1435,563009330270674961),(1436,1387190605624811561),(1437,229256563695684),(1438,141303955308668),(1439,140202498285725),(1440,84628386433217748785111057),(1441,140203706269879),(1442,120411020517574),(1443,104466222637213),(1444,1121500773102297238),(1446,936844940499099784),(1447,1265558230038773780),(1449,14942245541958624911366),(1450,1148554806459539606),(1451,136904298971296),(1452,115465033918153988346667033),(1453,1585320401456832537),(1454,25502392411),(1455,1531271707766267929),(1456,8080633258976881049740),(1457,3136315805293932101652),(1458,140203706245310),(1459,10330424401798990340103),(1460,11806488217656794357777),(1463,11437445226701668032534),(1464,29319919505397767626555414),(1465,1540278906014556182),(1466,69827377422368),(1467,7674624745369370738828),(1468,9371909852130196578344),(1469,86321730322579),(1470,1819524075560099884),(1471,140203706269883),(1472,235303877386260),(1473,436893148481191968),(1475,886471457400942560273295024160),(1476,7969822190145430036613),(1477,7969822188495894134932),(1478,26297272838396777641328665),(1479,140754199847065),(1480,1013428126947508360),(1481,56825896815999337094086801),(1482,1720444885033271351),(1483,14093884498192760496183),(1484,9445746394417134698656),(1485,4612167960768899620905),(1486,10330559509787341668357),(1487,972895730301067411),(1488,1117010917370028164),(1489,423386199433068564),(1490,140754602959038),(1491,572025877857714196),(1493,32040297760945562395926534),(1495,314470321470415540720478142508),(1496,108211478896886720403791879),(1497,77379554463061318959366301),(1498,15503482966),(1499,3579078225700204052500),(1500,37783433336941040000933929),(1501,1720497666020860029),(1502,4685968444562810036279),(1503,7969822190145161576581),(1504,136904298922168),(1506,69827377741879),(1507,972891882009985093),(1508,1013431976379195542),(1509,846777897163235461),(1510,15503270023),(1511,140753462108336),(1513,14906410433264178503712),(1514,9150521906049991196817),(1515,101166412513425),(1516,572025878663118880),(1517,67707815720622023597301856),(1518,1148541614534877334),(1519,136901278072884),(1520,484604630456770552901839503439006729052196),(1521,8301827554674377588872),(1522,1071978770998018193),(1523,38386973864499874327928857),(1524,100616656593031),(1525,1720444885033402430),(1526,923334141616988300),(1528,93701196901639459355156502),(1529,140200082071705),(1530,9445881505701738938530),(1531,140200014946457),(1532,16711950520),(1533,136903627292807),(1534,11437373169107428777991),(1535,7674638256169058181253),(1536,25502392427),(1537,7707627648060377677519267037806658),(1538,972895730905170070),(1539,25502392379),(1540,17114652897),(1541,140204444541150),(1542,1720444884831576111),(1543,136904298659993),(1544,118761685827767),(1545,31133566403653505653219348),(1546,28412966877236173258014740),(1547,122060220833942),(1548,194069506990109),(1549,140754602934455),(1550,208923115102330),(1551,1148547662855405744),(1552,13208337187768711176199),(1553,1153045214564942037),(1554,10330559504839539302405),(1555,10330559509787811454981),(1556,841831266974903526344485814276),(1557,1116979029653635204),(1558,1144032513993195622),(1559,13134568226422474448964),(1560,8191345273908451582099),(1561,1040432130579177619),(1562,7674566190327542120583),(1563,12147720276),(1565,17114652887),(1566,108864805675144),(1567,124834577955048838641868832),(1568,140754602934447),(1569,118210252169382),(1570,1013428677844263047),(1571,1139534415078359193),(1572,1711543788650209312),(1573,140203236507838),(1574,139103322153113),(1575,4095636594410358423596),(1576,1783469987894755344),(1577,828755251310133381),(1578,932341890627543180),(1579,981902929958592674),(1580,1387164214258737193),(1581,3209981195944173182996),(1582,3579091706258489786376),(1583,122408425186410819356295234),(1584,125358352138256),(1585,17114652838),(1586,1819512527466668073),(1587,1441182120482775072),(1588,981902380337037398),(1589,136348636086288),(1590,572025875844210726),(1591,837766849014022289),(1592,140202162454711),(1593,1585320400316006417),(1594,8301823051074750234764),(1595,571987392802979862),(1596,972891882479747205),(1597,118761014304901),(1599,14497276111),(1600,8412688191692588777604),(1601,118760544542855),(1602,118761216065669),(1603,8412688191693260423366),(1604,4685909891720541544477),(1605,3579091735399373209620),(1606,169881056821280),(1607,7969930297429825085575),(1608,972890232742617221),(1609,15503581350),(1610,84628386433217747979804692),(1611,999917878961954951),(1612,1720444885033402462),(1613,9445881514500113580177),(1614,959381082993795217),(1615,936844940499099788),(1616,17181958319),(1617,571997214891525551188339794052),(1619,108210667240147478122979360),(1620,9187302802008508219542),(1621,12988021090698943643724),(1622,1396172513025081391),(1624,981899629007347752),(1625,1148538315999994054),(1626,1531279404347629573),(1627,1153045214162182304),(1629,7969822201690503454853),(1630,756688860172288040),(1631,21103969147055726286027391160130265113),(1632,15101255833),(1633,1013430327178879111),(1634,122060220588185),(1635,25703735421),(1636,69827377741886),(1637,563003286044172320),(1638,37782510954692559136620573),(1639,972895730301067417),(1640,140204444418232),(1641,7969822190145161461895),(1642,972878684850626695),(1643,7969822190145161560080),(1644,4612122919274128080918),(1645,15385147574503235821645),(1646,62870636653085369849487496),(1647,6198813158030546354216),(1648,136905171460193),(1649,136901480013977),(1651,6678478045741919027240),(1652,14647106643980540108804),(1653,15089733919008555704326),(1654,1035925232349929606),(1655,140753327890608),(1656,436899197472735254),(1657,14631444613),(1658,1153045214564901024),(1659,122406174444903459155230726),(1660,12617964804669589348377),(1661,169328482099220),(1662,572025875844014105),(1663,1585320400517308441),(1664,1261061223655587860),(1665,1531270607113789465),(1666,628943061603883831368224251945),(1667,4685909891718528278553),(1668,8412404431376664789092),(1669,31133308234798268361678855),(1670,85771571437601),(1671,1153045214564942039),(1672,990910679572783237),(1673,8302034753247350751377),(1674,1144014372185038888),(1675,1121514518004293785),(1676,140202162692249),(1677,1153061707440578750),(1678,8191327264457945718919),(1679,1148541614534819993),(1680,1387155418031472669),(1681,7969714102104837243013),(1682,140754602811582),(1683,1013431976714764448),(1684,136904701567126),(1685,1013432523785158708),(1686,215421516141055859897210675204),(1687,118761685901462),(1688,5111783782270053769316954046431382),(1689,8744783630414852522182),(1690,972861642219094161),(1692,55617266207344130883035289),(1693,136903425753172),(1694,279253416822439958),(1695,7896021699202881994838),(1696,9445746397714998100125),(1697,1153061707239088283),(1698,2150175607069896720337864199553028),(1699,123709555245192),(1700,1531393203801333780),(1701,1720444884832075831),(1702,8302034751047790600349),(1703,11437553330685045284889),(1705,9445881507354093674656),(1706,10330559516384881221654),(1707,1121523315238158504),(1708,1121523315909517447),(1709,118761685573767),(1711,9445872500154771898583),(1712,1720497661725876279),(1713,1396185707164614678),(1714,1396185707164639254),(1715,136904298651801),(1717,15101255815),(1718,923325895078453383),(1719,1589817399853654021),(1720,140202431127709),(1721,77380661308244735987212496),(1722,7932987261437885997188),(1723,972891881876037785),(1724,8117540287063461699731),(1725,810732054760554512),(1726,140200014823574),(1727,6896712543703238274698767224741908),(1728,9297969744653746610197),(1729,999917878961782916),(1730,981901280825409620),(1731,7969961814377993674887),(1732,1139528367697477686),(1733,9408654726442077364369),(1734,139654687866964),(1735,8818579613909079687364),(1736,563017030140936221),(1737,75264155563090213136941153),(1738,1153058408301519017),(1739,15089819494550180372486),(1740,54407417951426280979865682),(1742,194072191344676),(1743,1139528367697362984),(1744,2576128491667288936085707345477676),(1745,6789122479188201341073),(1746,136904298913975),(1747,1878069767647412269),(1748,633894217187840461862312919216),(1749,14905446627756126642193),(1750,995412629462950021),(1751,1387137824704405529),(1752,3568500365629886830936063148034636856047058948),(1755,175925081907217),(1756,1013430327178879126),(1757,8301827550826086908040),(1758,3579091736498885025817),(1759,3136225744847934586905),(1760,1400689311288770615),(1761,14093884498193632993367),(1762,1157562007659970644),(1764,1116979029519540358),(1765,93701196901641104059154454),(1767,123708212715665),(1768,1153045214363517085),(1769,136899399221272),(1770,8412679160296561352741),(1771,9298276022417515315250),(1772,140751247114413),(1773,19948751844240868136501252),(1774,572025878663061536),(1776,810723255983177761),(1777,139104865665236),(1778,262470492037476332790507159556),(1780,14906410421715883860000),(1781,999917878961954963),(1782,11363649242107862130708),(1783,828759099802173573),(1784,7822122094977765023765),(1785,954848886466486293),(1786,824258249356419222),(1787,968375636791197847),(1788,119687567288493311217205314),(1789,382851051994652701),(1791,2150098842696874520912291057254404),(1792,120960574496901),(1793,529902416524112844646766608406),(1794,8302030245798761267240),(1795,968375087236694169),(1796,7969822190145161552008),(1798,175924612145169),(1799,1387164214124421140),(1801,7969723103255637049476),(1802,8191210155471317213326),(1803,4665518774787688751439276456067204),(1804,65289927187904618030112904),(1805,76774980796214072717869191),(1806,4381493223491685054086858595696774),(1807,8302007711856162185352),(1808,2072790),(1809,972891881876037777),(1810,20771337609746078179427951922915835932),(1811,8265109703064537825376),(1812,139104932790456),(1813,27985436797),(1814,21542985853),(1815,69827377422384),(1824,77077507516117049029140630),(1825,1531279404348096589),(1826,6125021676485269176348),(1827,115465033918169381509677135),(1828,569517103277352646072343863432),(1831,140203236532407),(1832,1711436586065633325),(1834,6789226076823037657140),(1836,1387164214124453908),(1838,169880385658900),(1840,14905446623357811671084),(1841,10920940892388331790341),(1842,1387137825308483604),(1847,1013411083510292628),(1850,208915598770227),(1852,1153061707440685213),(1853,139103321694361),(1855,104465954168995),(1856,140204444147865),(1857,981897982156111924),(1858,855785096552431751),(1861,981897982156128310),(1863,123708212846745),(1864,136901412290614),(1866,981897982156013608),(1867,1153061707238965410),(1870,6715425574331791884309),(1872,1711537191580508196),(1875,4685909891720541560857),(1876,8264952076524132671509),(1878,702640708921819161),(1879,810733705034899477),(1881,8412526029114077519893),(1883,1013431426018943123),(1884,756693258352263196),(1885,671106171855872082),(1886,140200082071575),(1888,8301845569623112196117),(1889,10330320810210796642311),(1890,8264848494286016135264),(1892,6862949995027451101320),(1893,105015642783906),(1898,1387164214124494893),(1899,3136266277794537988117),(1901,855785096552456327),(1902,8301863596116787011719),(1903,1008906931979452512),(1906,9187451427394019115060),(1908,1387168612171005997),(1912,2150145887743171664255145149112326),(1916,15033172020),(1917,136351724003460),(1921,1116978479696093205),(1924,140204444467390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749552 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd22440c3271a79 0x23064ba897316e6 0x28521f7c3ef0985 0x1ffc6a549679b32) (w 0xd345c6873f0b62 0xe9c0a084ab197e 0x1c643df85d292ef 0x197439b8cdb0ba7)) (q (w 0x173c66d8baa8f7f 0x1efc1a6824d0092 0x504255827b115a 0x10cc2a5854d074e) (w 0x285432e89771172 0x12645d806f1156 0xbac6a5832711a9 0x336c3fe82c30692))) (q (q (w 0x2b743a487e70e7e 0x23045c6878d0f0a 0x15344bb8049099a 0x22b432e8433074e) (w 0x22c403784ab142a 0x20940a088bb0c86 0x230a024c8ab04ca 0xe62175c0491812)) (q (w 0x1c5c38d86b516a6 0xca419383430586 0x97412d85af0e4e 0x170a1a1c97d13b2) (w 0xd2c1cf86390d4e 0x18d46e54399869a 0xbac45c83990686 0x1d4439f86ed0f6e)))) (q (q (q (w 0x33e43c687850f12 0x12ac3558a15115a 0x22ec32188b100de 0x22ac13288250282) (w 0x33ba024c0491186 0x27f469982eb853a 0x28bc28086410946 0xfcc32186ab0aea)) (q (w 0x12635589cb0092 0x28ba1ccc31b18dd 0x99402485750e06 0x170e1058bb28b5f) (w 0x37442e18cb71d05 0x16bc46189670416 0x128c56c88b10956 0x1aac024888f0ef6))) (q (q (w 0x277a024c265104a 0x13b43558aed0416 0x2fe2132c0491166 0x16be02488b31bee) (w 0x22ac5ba8af51185 0x34c42d78a9106d6 0x277c2c281f304ca 0x13b450a866b15da)) (q (w 0x99635580491166 0x115422d82eb1a8d 0xbac2ae858485d7 0x2a4413286ab09da) (w 0x34aa132c0491166 0x37dc26d45af8092 0x13b41328bf90b5e 0x12625180491166))))) (q (q (q (q (w 0x31e2132cac509b5 0x14fc5e245af8112 0x28544618ac509b6 0x173c2b782648b9f) (w 0x28b418384d684cb 0x173e29f8ad0860f 0x16ba353cb751429 0x14e22d7c00b19e6)) (q (w 0xffc2d786a70ace 0x22402488b5060e 0x8f4764430784ca 0x1a4c1da89a30912) (w 0x334459185af0aca 0xc1c461869f073a 0x218c13280050112 0xdd40ab829284cb))) (q (q (w 0x80c0fe8825108a 0x173a149c049116a 0x22d458f84db073e 0x5a450a865d0092) (w 0xdac1498d951dca 0x230a149c2651156 0x14fc1cf868d1992 0x1e8c0b18deb163e)) (q (w 0x9944558d950456 0x1372132c293142a 0x15ec101882502ae 0x230c5ca87fd13ce) (w 0x285402488b50ade 0x304445542938a7e 0x3bc12842938526 0x22d40ef882484a3)))) (q (q (q (w 0x230c32e853f0092 0x22d20efca150ade 0x2854461853f17b2 0x3872183c56f0092) (w 0x21141dac407011a 0xc1c10281fd1012 0x135402488b510c6 0x2da20efc1df0526)) (q (w 0x2652149c7ff0ea2 0x17f42df430783be 0x230c1d381351202 0x190432d88b70d3e) (w 0x77c447834106ee 0x12445a82650406 0x22aa09ac307104a 0x22e40ef81350e3a))) (q (q (w 0x4d60ef84d7080a 0x77e21684370a6d 0x4d4132c04b0f69 0x2602183c049116a) (w 0x22dc461859b0a8e 0x28541b5864119a2 0x1bc02488b50406 0x4d445986431162)) (q (w 0x135645d8307111e 0xc7425382091c91 0x230c404839d011e 0x5043c8801d1c06) (w 0x22c426a88ab1096 0x285445688bb0c86 0x12445a820302de 0x223c1ed81351166)))))) (q (q (q (q (q (w 0xfe46ed4307860e 0x1bb400e88c102f2 0x3fc3c087771096 0x12ac5b180ef0972) (w 0xe7432188b91162 0x22ac0a087911186 0x22d410188ad1176 0xc1c09a88b30092)) (q (w 0x12e226aca1504f6 0x230c255854715fe 0xdac3218cd11162 0x12445a820309aa) (w 0xc1e18381351166 0x135618489c11ca1 0x1d243a789e7187d 0xc1c132888e8a6f))) (q (q (w 0x99602488b5026a 0xfcc42288df15e5 0x19742a38ae51b22 0x22c450a8265104a) (w 0x12445a81351166 0xb2401a824a860f 0x237c0b882a50546 0xc1c53888c28a73)) (q (w 0x99441283750b2a 0x12cc583430797be 0x107c21183f30906 0x1c4c45e86ba8967) (w 0x1d2c39b87ab1bd2 0xf6c25c8b3b0efa 0x174412a828b0966 0x29c445c8a8d0b22)))) (q (q (q (w 0x7f46ee88c3073a 0x209445688bb108a 0x12445a8a1504ca 0x12ce09a88b30956) (w 0x1b3c35d86ad0dc5 0x2ec445e87130bce 0x16442e882550b46 0x2e5c461839d1172)) (q (w 0x25cc52889970f56 0x1ddc3be87510e7e 0x22b445d84b90f02 0x12445a8a1504ca) (w 0x4d445988b10956 0x190c183888f17be 0x2cfc46145a380be 0x11cc24c8ae51d06))) (q (q (w 0x108c2d7c3f3006e 0x28542d183db083e 0x4d44598049116a 0xc1c4478bdf0966) (w 0x168e02f86431162 0x8142a388fd13f1 0x145c53888091186 0x12cc2d188ab151a)) (q (w 0x22c4183888f17be 0x285402488b50c86 0x99441281351166 0x16bc458430780be) (w 0x285456c841f0846 0x4d44598049116a 0x71c16b80ac8a2f 0xde01b84990392))))) (q (q (q (q (w 0x230c32e854701ed 0xfcc3a288b9073a 0xc340cf80370832 0x35ec04680870f46) (w 0x145c6f0807b030a 0x285402488b5040e 0x4d44598a8d060e 0x22dc13288251392)) (q (w 0xa4c5cb40378c82 0x22f43e1828e815b 0x16442e88bb10e26 0x230c1ce88b904aa) (w 0x1eac3f88b97180e 0x1c444b98a51132e 0x1ddc3be8a490e7e 0x22c425584b90f02))) (q (q (w 0x22dc01b83db15b2 0x22d445688bb0c82 0x4d44598a150092 0x2a3441289c9060e) (w 0x209201bc84504ca 0x11a07bc26514e2 0x12e425d895f07be 0x12ac57289d91562)) (q (w 0x27e445887f90ff6 0x151c13288250c86 0x4d44598049116a 0xdc07b88c3142a) (w 0x3774772403797be 0xdc0fe81351166 0x11e02488b5142a 0x2a7207bc3a711e1)))) (q (q (q (w 0xebc06c85d112c2 0x1e8c45c87490e96 0xe74706830d012a 0x12cc03d8d7b010e) (w 0x12ac6ee88b71186 0x22ec32188b10c82 0x6c409a88b3115a 0x11c54689c903fa)) (q (w 0x209402488b5006e 0x30ba01bca1504ca 0x16c44e3404794fe 0x395209ac54715ca) (w 0x2714455813706d6 0x80c09a84ab1b7a 0x2094025888f00de 0x12445a8a150a0e))) (q (q (w 0xdc27888b3135a 0x3bc40641c79176 0x22ac5b1801d01fe 0x131c784839f0776) (w 0x22b42da81c70a7e 0x1bc09a88c30956 0x80c45d804b111e 0x13c44598507104a)) (q (w 0x12445a8037135a 0x2fc41a141c7942a 0x2e343a8873f0dda 0x1334455878d0f0a) (w 0x3c241cf848f0776 0x4d446188ad0d3e 0x22ec025888f00de 0x12ac0e389dd0a7e))))))) (q (q (q (q (q (q (w 0x22cc28388250406 0x285401b89ad09e2 0x314a037c049116a 0x3b6c0af87a3047a) (w 0xeec135823f0916 0x12c447886306d6 0x2c4c461806f1172 0x141c41282030956)) (q (w 0xdc27888b3135a 0x302a09ac049116a 0x22ac6de81c78a7e 0x12ac58988c3026a) (w 0x80c27888b3135a 0x22d401b8507104a 0x4d603788b90092 0x1e446de81c71185))) (q (q (w 0x285428388251156 0x26b42558049116a 0x22e401b84f11166 0x4d41f989e100de) (w 0x12c447806f1172 0x13c428389ad104a 0x22fc02488b5006e 0x1260518b76806f)) (q (w 0x922025ce510829 0xf9c443891b1d1e 0x11142c0406f8bde 0x2a7a0e3c1fd026b) (w 0x2952132c5630416 0x311400842938d52 0x9436942d79986 0xc9c1d586ca860f)))) (q (q (q (w 0x6f464f43438cca 0xeae05a820903da 0xde220ac6a914ad 0x122e0c5818d0116) (w 0x1d8a247c1531a11 0x67c15d87230a32 0x27fc0f781a10346 0x28c247820910f6)) (q (w 0x2e5c49e44b3814a 0x21ec7658489119e 0x145e3218938898f 0x14662ab85610e45) (w 0x15862b685670e45 0xbc2064c0c90901 0x32c24042f18926 0x32e49e86150602))) (q (q (w 0x36f2028c0510191 0x2d2449c40c98956 0x2c9c01b89c5026e 0x3244678ecb0406) (w 0x12ac29f80a310f6 0x158448b80711276 0x241c0528519124a 0x1cc3b140c98a2e)) (q (w 0x8240f384b3033e 0x123c05285610a32 0xc0604e80c91066 0x7743b1810d01cd) (w 0x324419848f0166 0x2bc449e40c9813a 0x1fe44be887b0912 0x28c0648301098e))))) (q (q (q (q (w 0x146449280711276 0x158448b8517120e 0x70c5a340c9814a 0x1c8c15d876314d2) (w 0x21ec05b80b50166 0x32404e80a50146 0x249417b80ca8387 0x15c467891705e2)) (q (w 0x5940b3804d00b2 0xaec09b87230ec6 0x38540f781a3033e 0x82443d81c303da) (w 0x241c04e80a50146 0x245a02bc0c90a2e 0x123c0b388331d4e 0x11cc249805d124a))) (q (q (w 0xbd4177805101aa 0x3b2c46782bb05fa 0x14643d8489127a 0x36843ab825b07f9) (w 0xb0c1a6876719f2 0x1cfc4be87351562 0x1ffc3fc87fb0ea2 0x152c24085fb0d0a)) (q (w 0x249432e84330926 0x1c42558ea71276 0x123c0b38833122e 0xdfc70d8ad3026e) (w 0x24d42318051056a 0x3b2c467839f11d2 0xf443d8489127a 0x14842808586807b)))) (q (q (q (w 0x24f475389251272 0x24940648209094a 0x233c28b89071d4e 0x15c244893d1d96) (w 0x294391887b0146 0x123c0b38833122e 0xf439181a303d2 0x241c04e80a50412)) (q (w 0x28c02b80c90a2e 0x24e43228eb2807b 0x1404711889c80a3 0x23a449a8253094a) (w 0x24e4038893b0cba 0xd241938ea7124a 0x20cc48b805108de 0x7a409b848f02c2))) (q (q (w 0xf43b180d9033e 0x145c1f889070412 0xe7c064809d014a 0x122449e8ecb119e) (w 0xf643d80a300ae 0x1d8c07381c10a35 0x2dc05981db0e46 0x32402b803d03c2)) (q (w 0x2b0201ec0a5013a 0x35b2028c6c904fa 0x15ac55b40578412 0x32629383ee80bb) (w 0x180a065c3291bfd 0x1ec66940d99c8e 0x2484110891081cf 0x37b413f8c1282cf)))))) (q (q (q (q (q (w 0x9542a741c18642 0x7762f187a68387 0x313a0f0c1011745 0xc840e14253975e) (w 0x9f62ab86228387 0x9fe2b28a69143d 0x136a15ac4490f89 0x149c50342ef8aca)) (q (w 0xbde67484cc85e3 0x291a17ecb3514a5 0x101464243018ab6 0x2814271853a86ff) (w 0x10b421b83ff0ab2 0xdc58b8df087df 0x140c0438d4688df 0x14542c7447387d2))) (q (q (w 0x1341ac44818b1a 0xf6420c4359809e 0x58e0b581631aea 0x4400a83d70831) (w 0x2b7c0b18db918ae 0x13dc178449389d6 0xb16162833885e3 0x59a259cb27104d)) (q (w 0x74441644c789e2 0x14566ce857a89c7 0x217228bc35509b9 0x2ec4974519999a) (w 0x153e03889148a4f 0x2ea1bbc32d06ed 0x57469445598c7e 0xa601480368ac3)))) (q (q (q (w 0x1e7a0fdc1fb17b1 0x204c64184a7190a 0xce4518874b0a1e 0x40420284f1173e) (w 0x158441845a3845e 0x190c48245618b46 0x249446685610b47 0x280428745618c82)) (q (w 0x41c4c745af8202 0x2f6c0aa8851163e 0x16bc418836d061a 0x26d41b6839b0b6b) (w 0x190c48285af1062 0x38222d7c4a71026 0x21e418f8e13041a 0x8340d3431f811a))) (q (q (w 0xc7c21141a7811a 0x16d41388813011a 0x20c44da836d0736 0x1904492822f0b5e) (w 0x5dc5938905119a 0x245413d890500e2 0x17ec35f41778ac2 0x383a18fc72b0cde)) (q (w 0x16be07c8561843a 0xe120bbc64302ed 0x20c475481ff1632 0x1974196892911ca) (w 0x18746bb43858956 0x2e3c28382231082 0x204c1c286c31866 0x190c5eb87e5120a))))) (q (q (q (q (w 0x18fc293826b065a 0x24541b5839d1262 0x24944f1823f026e 0x226c43c88cd0c82) (w 0x191401b417782ee 0x2a0bbc177070b 0x14044c2827d0b86 0x2a2dac6ab0946)) (q (w 0x16d22dfc52f0a42 0x38322e7cbf906aa 0x20744008a770e96 0xc340ff8a868c07) (w 0x20542d788028c2b 0xdc75786030c2a 0x16bc426460386da 0x296c30184e3120e))) (q (q (w 0xdc5fc85cf0a02 0x1aac32186410c8a 0x1c042b045af826e 0x19044678645006e) (w 0x28fa2b0c6431192 0x6040bf85cf8946 0x9cc280865b154e 0x1435585af0c8a)) (q (w 0x2e9a2d7c55904f6 0x2ec44c86158956 0x5a432188970c7e 0xdac41188970202) (w 0x191401b864306da 0x2252311cbf90b5e 0x191457d80371d3a 0x2ec31188911192)))) (q (q (q (w 0x16be32185af0c7e 0x16bc311c39d11b5 0xe740b688a88ccb 0x1a1633285af02db) (w 0x1cc442e84ab0b31 0x30b419c85b51246 0xdb41aa883f0202 0x190c1ce89130b5a)) (q (w 0x2fe43228037045e 0x1994342839d127a 0xa622ccc6410b5e 0xa663118599073a) (w 0x16be3228b27006d 0x2ec41386431192 0x16d60bb86431b12 0x3564311c1610f1d))) (q (q (w 0x16d60bb85990b6a 0x6040bf85cf1511 0x16d457d8505181e 0x180a2dac1770d56) (w 0x164c3b2860b0422 0x2d5c2c2815f07b2 0xdac3558645026e 0x1e52301c0590946)) (q (w 0x4dc3b6876503c2 0xdc301815f0a7e 0x101402c836d0c8a 0x17342e480bb0c12) (w 0x190c320863f0cb2 0x2fe41aa82990b32 0x5da0f0c1770b6a 0x9f46c2429997f2)))))))) (q (q (q (q (q (q (q (w 0xdc080846f0b86 0x8bc59388968b33 0xdc10e85990672 0x190c2518af90946) (w 0x140431f80bb0c82 0x2c9c48345998d56 0xdc32186410b32 0x248a2ccc63f0176)) (q (w 0x5b449e89131636 0x190c320839d0b32 0xdac0bb8645006e 0x5dc0f089f30532) (w 0x3abc7608b2a82db 0x128c57c821d0672 0x2ec1ce883f136a 0x20cc271822f0c7e))) (q (q (w 0x359c320816d1046 0x1aac32280370c86 0x5b614c836b02ee 0x232431f85af0175) (w 0x7860bb864302da 0x1e94290852f1d15 0x19042518af90ac2 0x2bec44886ab0c86)) (q (w 0x18fc05d839d11b6 0x5b40f088270a0a 0x151c2bd416d82ee 0x3a2a0bbc7f113ce) (w 0x188a0f0c48d0932 0x21fc1bf84dd009a 0x13c4202856703c2 0x13c420284d71196)))) (q (q (q (w 0x391c025404d9196 0x29244b989970fe2 0x197425584b90eee 0xf6c519804b8a8e) (w 0x190446785ad0832 0x13460588db03c2 0x2b94519429982da 0x302c46d829907e6)) (q (w 0x11b214cc16d009a 0xf7c4e3813b027e 0x2b940258203138a 0x141c46488270956) (w 0x36220cc54709f6 0xadc3cb8973132e 0xfcc1ee8c870906 0x23242558ae50096))) (q (q (w 0x12e2a388cf11a6 0xa6428584310c86 0x16b460588db0832 0x1340b68641119e) (w 0xe7457c857281b3 0xa660b685750c82 0xa6420c8a6711b5 0x190446785ad03c2)) (q (w 0x36402684c502da 0x15a446d41e18c86 0x190446785ad0832 0x78406c804d02da) (w 0xe7402588da81b3 0x784285843101b2 0x19042d6804d0c86 0x18fc46c404b82da))))) (q (q (q (q (w 0x1c125404b8096 0x105c18c8a4b12ca 0x60c5328059080a 0x9ac32d85070b9a) (w 0x12c322864106d6 0x80c4c58dc2800f 0x13659389131206 0x8bc6e1872d0ff1)) (q (w 0x20cc41f80d9905e 0x77433741839046 0x19741868177101e 0x244c48188970406) (w 0x60c0268303164e 0x1c32280370c82 0x5b467085fb073a 0x141c31f864302ce))) (q (q (w 0x364419404d8cb6 0x2c9c41f836d1046 0x33dc19c40d986da 0x1bb43648bd30ee2) (w 0x8bc3ff864b0ea2 0x240c44b8dc30406 0x241c48588dd1226 0x59c02680d909c6)) (q (w 0x12c32280370c82 0xe7431f8643000e 0x1e0b68ce10bf6 0x13600384f10cb5) (w 0x12c0b681710a2d 0x1c026865913ca 0x1363218896800f 0x345a06ccb271b19)))) (q (q (q (w 0xdb40b6815d1b26 0x5a45a441778096 0x25720c1ca95073e 0x138a0eec98d13f6) (w 0x78632e890306de 0x53c0c68a75161d 0x27b20a7c82f0eda 0x375419c429982c6)) (q (w 0x1db40a78c3301d2 0x1b244cb8dc3105e 0x197433887f30fce 0xdc13886570c82) (w 0x10f414c85fb0c8a 0x19540b68ce10c3a 0xa640b3804b000e 0x195432186a50096))) (q (q (w 0x10f40b68ce10c3a 0x554417414f800e 0xfcc0b88ae506be 0x53c1bf8c8502ce) (w 0x190c352804b09c6 0x338430e86550cae 0x7820a7c00702da 0x58a0b8c167164e)) (q (w 0x13144f6837f176a 0xdc30e814f02e2 0x1914321865519c2 0x1c352804b02da) (w 0x191406c8036829f 0x1c34f814f167a 0x3a40aa8b8a82c7 0xdc1178895165e)))))) (q (q (q (q (q (w 0x37bc53c41718956 0x5c4454826b047e 0x74467089230c3e 0x20fc1b6864302ee) (w 0x2cf4025864502c6 0x53c320893d02da 0x1c32a80070d3e 0x1c45938220800f)) (q (w 0xe140a7c83f0097 0x53a0b1c9230a0e 0x21720b6c6ab10de 0x14e459282071472) (w 0x53c1ba80910c82 0xdc190816d1262 0x248c2558007096e 0x248a0b1c64502c6))) (q (q (w 0x53e3228037029e 0x248c72e8cfb000d 0x19fa0b6c645006e 0x1cdc3c28829026e) (w 0xc8403882210e5a 0x42407a80070b5a 0x190449e822f0a0e 0x53c0b680e90f5a)) (q (w 0xdc0b188a91246 0x2d7409a414f8c8a 0x18fc593895682c7 0x17d20b6c645006e) (w 0x24465187e50cf2 0xd040b6883f06ea 0x13c432284b7000e 0x1c1a08d57029e)))) (q (q (q (w 0x53e6c68641029e 0x1c620b6c3831435 0x299c0a741718882 0x25f43a78c4882ef) (w 0x22020f0c6e70dd6 0xe740a7423f8742 0x2c140118ce884e3 0xd04424877f1a7a)) (q (w 0xb7c51342b78642 0x190c41642df8786 0x9344cb896286df 0x19745788a8b0fce) (w 0x1aea20bc0070642 0x3b5435681450046 0xd2c38983310666 0x212439f86c9159a))) (q (q (w 0x9c2011c3210682 0x34ea198c385082e 0x149a1a5c3310c86 0x59a20bc3310c7e) (w 0xd2c25b863f0662 0x11b64108df88833 0xcd4022c0450f35 0x1cfc3648d6515d6)) (q (w 0x359219ac321074e 0x14fc09b86890e72 0x12e61d384d709ba 0x359219ac3350ffd) (w 0x2bc43f9873f008a 0xd1a271c3a718da 0x1161908349008a 0x136a198c3311ba5))))) (q (q (q (q (w 0x7cc29f8a991c4e 0x19745498ab510a2 0x1724293824d1572 0xdd431f832119c2) (w 0x1c13883a709ea 0x14fc19a86888a2f 0x89c1ec815109b6 0x12e42e2829f1bde)) (q (w 0x1aac28b85fb0c3e 0x196c2068271074e 0xdc198837509ea 0x13141a580070c8a) (w 0x241214fc43d0832 0x32c1a643318a9e 0x32e1a088490692 0xe7400383a7029d))) (q (q (w 0x1460288ad4866b 0x6fa206c1571809 0x129c4cc814f0d3e 0x105c00382051002) (w 0x2c4424441bf887a 0x105c5ba81768833 0x5de41781bf000e 0x1a1a0dfc6411065)) (q (w 0xfcc57244b9841a 0x2341ce8421029e 0x190448384170a0e 0x4440c5439d82ee) (w 0x2341f5848f07ae 0x123e27f820d193a 0x123a27fc3a700a1 0xe74320848f887a)))) (q (q (q (w 0x6d21cec1770972 0x1d2c0f386f9032a 0xc0c16683cb0912 0x54c059807301aa) (w 0xe12039c093041a 0x123c48384ab1bf6 0x7f45ba814f00e6 0xe74320803d10a6)) (q (w 0x5dc20b843d000e 0x22740568270807b 0x205420b8007053e 0x1b1a01ec03d0c82) (w 0x120c20b820513d2 0x302a039c29f113a 0x1cc63040ad8ad2 0x245a01ec641007a))) (q (q (w 0x31a201ec03d0c82 0x181c229862d08ea 0xc0c34f8c0b015a 0xf40288783029e) (w 0x1c190829f1132 0xb7a039c335070a 0x31b402887ff0ea2 0x9c41a08849172e)) (q (w 0xf420b80070b5a 0xf61c2833500e6 0x14600383411aad 0x59a01ec29f007a) (w 0x190c01e829f00a2 0xef40f6403d8c7e 0xe3c5c94051816a 0x44c0cf80511592))))))) (q (q (q (q (q (q (w 0x7140518ac880e7 0x3adc1ec40ad80a2 0x8dc64241778b7e 0x1cfc5ce891c846f) (w 0x1e343a487e70dca 0xe9c0a08cf91182 0x2e74065429f8956 0x10245e6841e8197)) (q (w 0x33c16680b085bf 0x19743f440b181aa 0xb362788898819f 0xc1638d83a50609) (w 0x240a09cc1391a01 0x131a19ac4fb09e2 0x7dc17e439d89f6 0x2414025891485fb))) (q (q (w 0x2c9c1598902877b 0x59c01e8007029e 0x240a0a7c3850c7e 0x299c0a742b3964e) (w 0x105e1de87f5029f 0xe1401e814f0779 0x171c30e8c8688a7 0x141f882de88eb)) (q (w 0xa6c23a865a85bf 0x190c16f82730b9a 0x9ce00383410c82 0x32040058b4508a5) (w 0x321c2fd847704e6 0x9ce32086430b8e 0xb7e1c284170079 0x24140a084ab0e85)))) (q (q (q (w 0xe141908ce1122a 0x241220bc03d000e 0x53a229c9150b7a 0x114c0a7c4170bf6) (w 0xf41c283f3080a 0x9ce3218273000e 0x10ba20bc64302cd 0x220c112808902c2)) (q (w 0x1f9416f89e513da 0x19041c2832d0c86 0xa6c441416184e6 0x9cc32182df13ca) (w 0x37046b2416182c2 0x190c1de42258cba 0xf400383411aae 0x355c0a78161070a))) (q (q (w 0x58400383410c86 0xc0c3558bce829f 0x5041128c770bf6 0xe1431f80bb007a) (w 0x8744b74161800e 0xf400381611206 0x18fc0a780bb070a 0x2aac3ac416184e2)) (q (w 0x16f44b7872912ea 0x190c0b042718642 0x173414d8a9082c3 0x8dc3218c811aae) (w 0x5842028641148a 0x53e0a780070682 0x13c427d82b30079 0xe1431f814f073a))))) (q (q (q (q (w 0x1c138834a829f 0x1e0a78385007a 0x160201ec641120d 0x3ba4337414f8d2a) (w 0x11bc1cf812c82c3 0xdc3218239174a 0x363a138c6a10c8a 0x75425f8db907b6)) (q (w 0x33bc2f186730c66 0xe7c1e0853b0606 0x1a4c34781f305d6 0x190c0038b570b0a) (w 0x140425186a10cd6 0x1484008817683ab 0x754501860b05d6 0x19042518b030b0a))) (q (q (w 0x19ac35086430a02 0x29243a587f30ac6 0x25bc3988a310d92 0x75632280370202) (w 0x2f74237839f14dd 0x343c58181770d26 0x156c32084d7080e 0x754481833510e2)) (q (w 0xc84138863f0176 0x1a8432280370c86 0x33d457a8bdc82ef 0x1423d41d58ab6) (w 0x363c50182eb07e2 0x158c251868f0b0a 0x28340eac64103aa 0x190c2ba800702ee)))) (q (q (q (w 0x7520bbc36b0d42 0x15d40038177136a 0x1a8458586a10c86 0x7561b8803682ef) (w 0x2f3a138c65d15d1 0x11e423f89fd053a 0xabc2fc8cee84e7 0x321c58a8a6105e6)) (q (w 0x15746c742df8946 0x29841798cef08ae 0x1aac31f864105be 0x128c280800702ee) (w 0x298c14e8d4685d7 0x36a214ec4a30c5a 0xa7430b82f305d6 0x1aac00382730c82))) (q (q (w 0x18fc2518bf90a02 0x2ea139c64302ee 0x1d041d3863f152a 0x9cc5ab8bc103e6) (w 0x2bec41f40bb8a02 0x2b5a05dc1770176 0x7d47564177874e 0xc841d38b0484e7)) (q (w 0xbae1f98bc6853b 0xaa123c2cf048d 0x325441143358732 0x2a0a1a5c0e91422) (w 0x13946bc4371823a 0x15c438a439d8a66 0x114e2b887c0877b 0x381212dc25b0699)))))) (q (q (q (q (q (w 0x115e2c6858f0abe 0x381474a85550b11 0x115e3c584570922 0x8da206c3ff0819) (w 0x2d742224237948a 0x11be28088a4888b 0x280a23ac129006d 0x190410f84a30b9e)) (q (w 0xe6c0bf818108ae 0x191438141818a0a 0x127420a421f97f2 0x115e6568716882b) (w 0x19145988a291045 0x15bc74b447789e2 0x190c23b889688f3 0x12e466f8a8488ef))) (q (q (w 0x210c40384a1014a 0x55c0f981fd040a 0xe7c5878d1488f7 0x2c9c411847b152a) (w 0x11dc4548643112e 0x376a23bc385114e 0x5ec06e803f0036 0x1bfc0db81b302ea)) (q (w 0x14343ce447b8dda 0x4dc5aa8b7888ff 0x5d45ad848f9122 0x1d3c37489e7192a) (w 0x2d6a248c8990e9a 0x78450d87a10a8a 0xe841a58cf10dda 0xb841ea88910282)))) (q (q (q (w 0x12441e283cb073e 0x4ac41188430b6e 0x224c0748a110252 0xdc25b88991142) (w 0x37e400d86b483c3 0x2d6c0db813f0276 0x1e6437e817502f6 0x3e43608b810dce)) (q (w 0xf5636086e68697 0x15042a282c102d9 0x14f40db81b305c2 0x1e6437e83c50796) (w 0x5b63608b810e96 0x324424eccbd1a69 0x10b40038a2b081e 0x81440381fd1086))) (q (q (w 0x12e60b78a2108ee 0x37e419087071041 0x4dc0aa89c51122 0x131e25588a11126) (w 0xc84712870708d9 0x131c0c6446d8956 0x11b4448836d1d72 0x224c1c28b33112a)) (q (w 0x1c44f84411142 0x22643218897114e 0x5bc51084b908ee 0x131e3228b308973) (w 0x229c25c84d79046 0x15ea25cc643112e 0x2cc40ba8987091e 0x1e643c086ed0406))))) (q (q (q (q (w 0x123e44c899313b2 0x4d227dc11b006d 0x1e043a88893176e 0x25cc4ac8a490fe2) (w 0x1c44f84ab0eee 0x22644c989d90f32 0x225401b413581d2 0x4d40fe88430236)) (q (w 0x12e4074848f1046 0x229c23b8643112e 0x210c0fe8162826b 0x256444a80370236) (w 0x1d444b987990fe2 0x1e043bb89d91492 0x229c44984ab1326 0x58e0748007113e))) (q (q (w 0x1bf42c08447036d 0x5b43608b810f32 0x284408e884303fa 0x22844498163112e) (w 0x3a520b1c0e9114e 0x137c0ad8d2f0ace 0x3a520b6c8970fd6 0x11de27a844d081a)) (q (w 0x60c25ccb751121 0x34720c1c84303fa 0x22a41778e950ad6 0x43c2c9815b0306) (w 0x225401b811f0236 0x58c44c84f502da 0x46e0748135114e 0xbbc74a856b0b05)))) (q (q (q (w 0x119c23f416390be 0x110c4ec87a10af6 0x5d40a786e70dda 0x1a040b1813710da) (w 0x131410188a11126 0x58e0b484b8829f 0x13642058ce70305 0x58c5848e950ada)) (q (w 0x2c9c01b814f1152 0x80c0748135114e 0x53e026811b1046 0x1ae20b1cb49006d) (w 0xf141cf816d8d3e 0x210c10180370922 0x3a424788971ae2 0x31cc23d87f28307))) (q (q (w 0xbbe3a58799038e 0x60c1a586c1084a 0x224c2858d711086 0x225c44c82031142) (w 0xbba0c1c0e9091e 0x80c1a586c1084e 0x7c40dc81ee85df 0xeec14b88908373)) (q (w 0x164c05c81b9073e 0xbbc4218127022a 0x80c07488a11126 0x350a093c57108c6) (w 0xe7c0f881af0d3e 0x210c05c8491078a 0xdc094812b022e 0x60c74a8571024e))))))))) (q (q (q (q (q (q (q (q (w 0x123c44b88990406 0x111c0f0411781d2 0x224c17781b70b02 0x225c44c82031142) (w 0x1b9c37c80e9091e 0x109442186ed0f42 0xf5401b81e10252 0x49e074848f112e)) (q (w 0x45c094cddd1151 0x22640938175026e 0x53a08bc20301d2 0x208c08b84c5059a) (w 0x45e09a88a70236 0x4d426384771045 0x83430d411b914e 0x349435c8e94824f))) (q (q (w 0x190c08d88968257 0x53e66589dc8237 0x335a0c1c65f1619 0x3774448820506da) (w 0x81c1de88a91332 0x2ccc4218b271046 0x225c1c28b271442 0x45c09a88a70c86)) (q (w 0x270a0d7c11b1132 0x288451541b99962 0x208c0fe88430b26 0x6e410288070406) (w 0x2dc32181df04ea 0x45c0d78575086e 0x81440381fd1086 0x3320dcc2031046)))) (q (q (q (w 0x22a20efc1ed11da 0x22441c3899902da 0x5b642f88730576 0x78634c861d0d71) (w 0x22443838cad0e3d 0x7841cf83bb0786 0x301c3388b790c6a 0x1cdc3cc87f10aee)) (q (w 0xae459d8a490e96 0xec06b83db0906 0x5b415e82d10596 0xe3c01b889501ea) (w 0x2740e281df016a 0x227c42f801900fe 0x210c0d18807000e 0x62a00cc8990956))) (q (q (w 0x32f404688230a0e 0x201c0f988970032 0x3a541018823040a 0x229c0dc864303fa) (w 0x6bc08d8117026a 0x2f400c849c82db 0x190c44b81b11d72 0x1794243897e8033)) (q (w 0x227444a846d017b 0x22443228641006e 0x288400c8663100e 0x5bc75c8643112e) (w 0x1c44f88a11126 0x13200cc1b11132 0x6674a801909ae 0x1a7c24684191a49))))) (q (q (q (q (w 0x2f62026c85f0c1a 0x6402688a916f2 0x45c08d81af02da 0x349200cc8a7026a) (w 0x25d422b404d8d3e 0x1d2431a8661056e 0x23c43f48891057a 0x4ac1cf83bb0912)) (q (w 0x227c42f88a10d3e 0x22641c28129000e 0x46c0b680191086 0x32200cc8a7026a) (w 0x1ae2064c4f90242 0x1fcc59041178776 0x1bfc0db411b8f02 0xe4c01b41298236))) (q (q (w 0x4d611d80368257 0xda0b6c373006d 0xd9c01b41af848a 0x48e09180368373) (w 0xda0efc33f006d 0x256c01b41e19336 0x496092803683db 0xda089c113006d)) (q (w 0x47c01b410f821e 0x7c63288036823f 0xda11dc64f006d 0xd9401b42418482) (w 0x9d6196837c848b 0xde214bc32d06f5 0xcb412442b7865a 0x92e196824a8493)))) (q (q (q (w 0xda158c32d0561 0xe3c01b42cb934e 0xb465e58036859b 0xda177cbf7006d) (w 0x30dc01b433f91de 0xd9665d80368697 0xda1b3cd8b006d 0xcb409743738dbe)) (q (w 0xde66fa8036825f 0x3aba1bdc951006d 0x2b2401b437d865a 0xe3e4798036870f) (w 0xda1c9cd39006d 0xcb40714105820a 0xef619687d281c7 0x375a1c4c32d0711))) (q (q (w 0xcb46c0440b865a 0x109631b80368833 0x1ba213c32d1d81 0x34fc01b406f865a) (w 0xcb6196848a88af 0xda039c073006d 0x128406b4037815a 0x243c0038908815b)) (q (w 0x64403d845688c7 0x1d2c6db4457831a 0xdc02882cc88db 0x11de6888ac6806f) (w 0xd7223dc4e51645 0x18c44a9447f848a 0x123e3198d908917 0x12462038c8f09b9)))))) (q (q (q (q (q (w 0x3804088843d07b1 0x10f4217449d82de 0x12e60b78e010222 0x2f24071802d0845) (w 0x124425c81f10aba 0xbc4275849707ca 0x2a016c49710ae 0x2f2407181cf0a36)) (q (w 0x38e693802d15be 0x7c20e7c64311f1 0x38e275855d01c6 0xf5c26e817d1721) (w 0xb427582d7093a 0x5bc21e81111c02 0x38c251885682fb 0xfac0e740e382fa))) (q (q (w 0xb407182d70986 0x39428d40e389d6 0x38c00a855309b6 0xb6275802d15be) (w 0xb43218adf0a39 0x17bc6dc800a805b 0x38e27587dd005e 0x39628f852d18ad)) (q (w 0x2fe20bec20b1a81 0x18e458341cf82da 0x88216bca51068e 0x27646a4422180e2) (w 0x56c0c543479462 0x240a1f2c07b09e6 0x95463644918c86 0x22bc2f087f6892f)))) (q (q (q (w 0xe7c36487a90786 0x1fcc3f687e11072 0x19c43a587f9161e 0x16442e885df105e) (w 0x240c48b8dd5164e 0x197447086430c82 0x247c44c84971196 0x2464003891e893b)) (q (w 0x359c465449d893a 0xa3401088fe8973 0x16ec38787ab051b 0x174412a8c590e5e) (w 0x246444c8dd50972 0x5bc05d8917000e 0x190448f81cf123e 0x138c44a40bb923e))) (q (q (w 0x190c4818385039f 0xf1a25cc91f02de 0x290466844c39c5a 0xdd425c84c79246) (w 0x290471444b9923e 0x12e4490891f06ea 0xc6422783f08973 0x5546718ca90062)) (q (w 0x2445f48a1319a2 0x21d452086410c86 0x12e44658375000e 0xe7c26143f1923e) (w 0x204418681f306ba 0xdb41f88899041a 0x248a227c155123e 0x247c1b6844f17e6))))) (q (q (q (q (w 0x7cc5ba84c6889f 0x113e22788cb123e 0x113c0b68a770921 0x213c48f8db70e96) (w 0x834408830d040e 0x2482227c3f11132 0x247c22784918c7e 0x23fc01283e0889f)) (q (w 0x247a012c3211bda 0xe8438443e19d02 0x1ca44ba8a51159a 0x9542d28c590bce) (w 0x245c1f088cb0973 0x226448f80071232 0x3884490849d1246 0x2ee1f880bb122a))) (q (q (w 0x2ea1f0c8691675 0x267205dc91f0c82 0x113c520845706ca 0x2ee48f80bb02da) (w 0x38321f8c2d901ad 0x18645b2444f8ea2 0x1641df44578d72 0x65c3b88cea80b3)) (q (w 0x25cc2a389f4832f 0x6445243bf932e 0x1a8c349449d9136 0x1a8c68d44c38ac6) (w 0x135e32188a4898f 0x343a271c6411149 0x732286c6a90aba 0x1120e6c09d024a)))) (q (q (q (w 0x1aa468740458202 0x13042218d7e8a2f 0x6631f80188a37 0x26641104539914a) (w 0x111623384448a9f 0x12ac4ec897d08a1 0x168439644518442 0x154e4be86751676)) (q (w 0x17cc51a80e10721 0x18141fd40e18932 0x14321fdc75d0f92 0x2d5c45245318a62) (w 0x14e444d855d0416 0x157e62b89708a73 0x30e06180c50795 0x1c3558b0305bd))) (q (q (w 0xb7c2aa85848ac3 0x10c625184310a42 0x138c26b85611d29 0x11bc25184310b86) (w 0x1aac0038d9f09c6 0x127429c84d7114a 0x10c626b85391b3e 0xb7625580fb05b9)) (q (w 0x8844528b330709 0x10c442184d7112e 0x225c083838488df 0x1276218884309ae) (w 0x18ec3198a7d1a41 0x12fe5c08a49097e 0x13c410f818117b9 0x226400c889b0d56))))))) (q (q (q (q (q (q (w 0x2684411418188de 0x22442cf8c2106da 0x1f8441583390cd2 0x604454821d0cba) (w 0x1fe41ed8d4700be 0x12fc3a586e70f66 0x229c1c28bf914ee 0x6431f889b093a)) (q (w 0x1c44f859109e2 0x138c44e88931142 0x10c442184d7112e 0x66452846f1132) (w 0x20b20c0cc471bc5 0x378a10fcdf306fa 0x1d447c4431989a 0xd8203ac0190102))) (q (q (w 0x41c25f446f82be 0x12fe31f891e893b 0x1f02174c50305d1 0x15243dd44d7841a) (w 0xa9e153801889c7 0x14e60a8815b11f1 0xe1a2aac0b311f1 0xd9e5a6836719ba)) (q (w 0x622b0c15314bd 0xa8c00c407980f2 0x7ac0598c2a8547 0x98c166456783de) (w 0x15ae0988e7f06b6 0x20ea2b8c0830199 0x15de1778573870a 0x14a235c4f708d5)))) (q (q (q (w 0xeec0f7837b016a 0xd041398e450ac6 0x15dc0fa868103e6 0x4c44eb40539c82) (w 0x58c496405380a6 0x15dc10180530776 0x9dc05a857080a7 0x3b7c04e816519da)) (q (w 0xd6c0dc892c82c7 0x7b20b1c3bb02c6 0xeec0b181310ad6 0x58e42888131dbe) (w 0x58c0f6c3bb0985 0x7fc10181f500a6 0x393c029c1f30aee 0x1c101892c82c7))) (q (q (w 0x1c41d805302c6 0x5a029c2ef00a6 0x20c200bc79f03fa 0x3b720b1c5b7030e) (w 0x1f6a0c3c24503e6 0x10bc21a843b070a 0x5bc21e811f021e 0x61e12281871cde)) (q (w 0x2142139c04f06bd 0xe4c686881303f2 0x62403f802f06f2 0x10f412281f3023e) (w 0xbe0aa818702de 0x6241398b7b0f3d 0x368a1bcc24509f6 0x7e4409837b848a))))) (q (q (q (q (w 0x554017837910a2 0x12f2217c18703e6 0x241419889150c2a 0xcc426289d08663) (w 0x48c087801719aa 0x7e4409842f01d2 0x7cc498837910a2 0x5540c3824500a6)) (q (w 0x141c42c4053805e 0x43c686801719aa 0xbc0c3824509f6 0x234686401783fa) (w 0x14c00b81f30312 0x1f2a0c3c24502aa 0x61c1bd827316f6 0x14c10280170312))) (q (q (w 0xbc0aa824503e6 0xb4424f81c4802f 0x13c61a402f813a 0x20041018812809f) (w 0x7fc102883080a7 0x3be41018572830f 0x129401541c5802e 0x2fe477d4273816a)) (q (w 0xedc1ad82ed04e6 0xbe092802e84e7 0xb3401783851df5 0xbc5fc8884805f) (w 0xbe0e281f304e6 0x71400b8bf91075 0x7fc5fc881884e7 0x714017827384e6)))) (q (q (q (w 0x9ce13981c4805f 0xd6406380a51869 0x2cc0248ecb03a6 0x23e2168c4a9110a) (w 0xd7476581af071e 0x9cc1c2888505a2 0xbe0f981c5005e 0x71642c81f51075)) (q (w 0xbe00b802f070a 0xbc0dc80170389 0x6e400b883a84e7 0x4ac0e64017805e) (w 0x23e2176c56703a6 0x327c16681cd009e 0x169c17680c7014a 0x13e25483610f8e))) (q (q (w 0x31540ed85a70395 0xb34051831b0092 0x76e25483b71d96 0x76c0e68efb009d) (w 0x31d405280c6809f 0x12a416683ab016a 0x3bec70a833485db 0x169c06387c7016e)) (q (w 0x722198c4a90a5e 0x13c0e4c19f0226 0x20640ed82ed0662 0x6e4139801703fe) (w 0x6e444281f3005e 0x5c101892d005e 0x23e200bc02f0372 0x1a8c6b9402f8c7e)))))) (q (q (q (q (q (w 0x18fc2d78768809f 0x23e43b283d7087a 0x76e1eb88850c86 0x17aa017c02f0ed1) (w 0x13cc20642738c7e 0x14e0c3805285db 0x354a0c3cae50441 0x57c5bd43318d46)) (q (w 0xd8666d822086b3 0xcd2180c6a30601 0x175c2f443358012 0x75e2ff81d686f3) (w 0x2aba145c25d0515 0x13cc1da437b8bb2 0xc1e1e78306871f 0x285a039c01300e5))) (q (q (w 0x377411043b5944a 0xf5e32e87e0879f 0x6201bc209006d 0x103632d837586ea) (w 0x6218bc3170031 0x8f400c43198632 0x4d609a8018847b 0x621b5c36b0031)) (q (w 0xc4c00c431d863a 0xc4618880188627 0x62045c08b0031 0x24400c408f811e) (w 0x21604280188123 0x62040c0810031 0x90400c407d80fa 0xda61b480188483)))) (q (q (q (w 0x62098c1310031 0x99c00c426384c6 0x9b6136801884cf 0x62135c26b0031) (w 0x22400c42438486 0xa6e14d80188113 0x62134c2690031 0xa9400c41d583aa)) (q (w 0x661508018854b 0x92213bc27b04ed 0x9ec13a424984f6 0xa8613d837684eb) (w 0xbf213dc27b056d 0x24420f40fb81f6 0xbf60478c3c856f 0x303a1bbc5071901))) (q (q (w 0xf6415b441f86ea 0x141c0b7843d03b6 0x141c47c41db91f2 0x190425c8762856f) (w 0xbc1b6816d0f1e 0x76c47c80070f26 0x264c2f08ef087b3 0x27bc1eb84ab0cf6)) (q (w 0x1fe43b68bb90d92 0x16443f987ed0e96 0x177c3e7822f0ba2 0x190424b876315e2) (w 0x19740ed8747079a 0x1d943c9869f0ed6 0x5bc003843d0c86 0x23e415b83d90cb6))))) (q (q (q (q (w 0x76e47c8385005e 0x76c3ca8b27005d 0xade47c802f8baa 0xf360ff80d30d21) (w 0x3f407686b50081 0x263417082030cd2 0xadc1c288f88083 0xc7410b8be287af)) (q (w 0x381a04ec09d07b3 0x20406b442f86d2 0x2b2040c09f062e 0x12bc35d40ad863a) (w 0x30a43aa443596a6 0xc379819d0852 0x26a001c0dd007e 0x150c1548579090a))) (q (q (w 0x2bbc22583d30006 0x1b543988a491a06 0x52c35786b512de 0xd1c373817b007e) (w 0xe06e81011832 0x52c0db89bf12dd 0x1b9c0bd803f0006 0xe06e8101068e)) (q (w 0x6c197863b13e1 0x2ab200fc01f0042 0x6cc37d89ef139a 0x1b9c0bd801f0006) (w 0x1362001c101068e 0xaea010c1571482 0x333a04dc3190626 0x63c06ecdc9080e)))) (q (q (q (w 0xda404884f302ba 0x62c13d80908553 0x1fc4750432f831a 0x10a63c08a490d92) (w 0x5ca21dc0910841 0x7cc67a41739842 0x14fc26d813702ee 0x1aac1c28273172a)) (q (w 0x383c1f1427389da 0x2cc13b43e39cca 0x125e03c83d6887b 0x6346c3810d07ad) (w 0x344224fc15d0322 0x148c13f44af9b5a 0x9fe23d84af1966 0x12e60a9814d07ad))) (q (q (w 0xf5a261c09b0c55 0x103203ec08900fa 0x9b42e545238d3e 0x356c13c426d8812) (w 0x70e0a081c28813 0x2a82124c91b0491 0x9ec08f43e787ce 0x92a2a1c18b0322)) (q (w 0x16c00c80d105a6 0x129c641831d00aa 0xbd413b4055800a 0x3b2c0f2804881a3) (w 0x64403c8ec483cb 0x170415142d3831a 0xc6415342f5854e 0xe40aa82f48acf)))))))) (q (q (q (q (q (q (w 0x13140028a130062 0x141c0488375000e 0x190c70b83768063 0x244003864104d2) (w 0x189421040398a0e 0xa9c01c82f500b6 0x2441ba80070546 0xe1201cc507081a)) (q (w 0x16c15282c90496 0x1c64089bb081e 0xe4283809106ea 0x131401886410c86) (w 0x18a45ed88cc8063 0x2ccc4288a711262 0xe1449289050442 0x1c49386410c86))) (q (q (w 0x241201cc5070062 0x16ec3d78643117a 0x9544948c590046 0x1c49385d10b22) (w 0x5b44668641124a 0x24b4018803906da 0xe62cd86748063 0xc2463286ad0fc5)) (q (w 0x5b6134835e80b7 0xb261d485ff17d5 0x621bbc4af07ad 0x33cc63c456b847a) (w 0x15962b28cc48ae3 0x324a136c60704d9 0x541eb457384ce 0x147c005c00b0022)))) (q (q (q (w 0xc4c30b40118a5a 0x18ba00ac6530c4e 0xf5a28fc5f10632 0xbd2296c887149a) (w 0x14ec2b284db02fe 0x287c6a3822307d2 0x156c21d8091080e 0x85431084a309d6)) (q (w 0x10f605a843c82ff 0x1e603c8085056d 0xb3e16782d5054d 0x4c4134816b06bd) (w 0x136e018891482d7 0x38621c9c1350725 0x1054005453b86d2 0x131c35c800a8acb))) (q (q (w 0x2dc00545778d46 0x160e35184788af3 0x66433083270d95 0xc3c39086ef0d8a) (w 0x2400783d68333 0xe4c1c340098026 0x384005400f9392 0x4e34d877511d6)) (q (w 0x42070c4a309a5 0x5fc2c640118eea 0x343c00884eb0946 0x2a008c55b0d46) (w 0x5fe106834f08a6 0x160a1c9c1350acd 0x114e35180090a3e 0x14bc290855f0015))))) (q (q (q (q (w 0x1a8c68784eb0012 0x25f459044d38ab6 0x136c418451f93b2 0x64c0a6807889b7) (w 0x28c18b80d68a43 0x99c15240a38412 0xeec1ad42678626 0x14fc5bf42a584d6)) (q (w 0xc5e05a82768627 0x79a093c157024d 0x68c01b4317862e 0xad433a41a38ad2) (w 0x57423f42b59b4e 0xde6224837888ff 0x1a8c34e83ad0ac9 0x188429643ad8ab6))) (q (q (w 0x2cec60383788893 0x4e21bcc97d0cea 0xd0442486bb16a6 0x14b62f88cee8273) (w 0x67c06b807f056d 0x2ac25083990166 0x1f340f781d303d6 0x1fe104815502fe)) (q (w 0x1492055c15502fd 0x4840ed417f8a8a 0xade0488aa283b7 0x1daa250c29b06b9) (w 0x352292c10d0232 0x157e10488c50af2 0x12540054565863a 0x6f45f6800a8acf)))) (q (q (q (w 0x2d44d581e70ada 0x5a41c88395076e 0x6f600488eb0412 0x2dc024856d0a25) (w 0x241048169092a 0xe46103887c83cf 0xe563a886c9057d 0xe9c1e286e10089)) (q (w 0xc841018dbe808b 0x11414e4495874e 0x31ac2b28818808b 0x2a0c3ed451391ce) (w 0xa04591827f08ee 0xf5a140c00909ca 0xdac32d44779146 0x298426145659192))) (q (q (w 0xec476584990bee 0x2c241ae800b076e 0xdac0b484dd1a5e 0xec600484f1000e) (w 0x254a1a9c3530cb5 0x2400944998c92 0x72c0cf83d68027 0x17cc052805708c2)) (q (w 0x129c47582090fb6 0xf9469183d688c3 0x13cc0ab89ec87cb 0x15b63c3850e8987) (w 0xf5c6f581e51885 0x31ec02b8c9f04ee 0x79c104800b014a 0x22320f2c009094e)))))) (q (q (q (q (q (w 0x2c240f2456d8ada 0xb4a0f2c00702d2 0x13d41ba820702ae 0x15e6052800a85a7) (w 0x2a2c1c20b01c1 0x82c19886a302fa 0x357c402800a8663 0x165a20ac6a9082a)) (q (w 0x10522c4c13702ba 0x13a20ac4ef0aba 0x69462b404f8946 0x163653e8cfa834b) (w 0x2a2b5c0890ad5 0xa0423d827f0a66 0x106a13fc00909ca 0x2241f5843707fe))) (q (q (w 0x27644864281895e 0x126220dc7991ade 0x160221bc6e70d82 0x1d3c3d0857b088a) (w 0x1b9c37586ed12fa 0x4dc4e7895488f7 0x3e42728a37053a 0x292428d44af8406)) (q (w 0x160439886e708ce 0x306441583470af6 0x80c4a384af121e 0x14fc5ec44af81f2) (w 0x5a43248c1712a6 0x305c551805c8a67 0x29740bd813700be 0x13942998955086e)))) (q (q (q (w 0x12bc46b80f90406 0x1b241ca87d680bb 0x1e04170803f003e 0x23c41e58d5502f6) (w 0x1d2c37384670a36 0x30641a3857b0b02 0x23dc4a3805d121e 0x126200fc0f90406)) (q (w 0x176101803f96ea 0x137408a839d0349 0x235c1158ba107ae 0x13944aa828100ba) (w 0x2400f885904fe 0x9c22183d280bb 0x283c25d84c10b02 0x1bb451889d90f42))) (q (q (w 0x2b8a013c1010dce 0x138c2218c5f0556 0x13042bd858111ea 0x1d3c3d082bf12da) (w 0x1bac3768a3113b2 0x45608082030dce 0x1d441ca8c5f15c5 0x16043c08487018a)) (q (w 0x52c20d80df0af6 0x35540bd806100ca 0x13144758513022a 0x40410188f7128e) (w 0x255424a8b2712a6 0x243c59389530026 0x20ec00f885900ba 0x1b9c6aa405d925a))))) (q (q (w 0x7dc08083470006 0xb1c000819c8007 0x1cac63286d70dea 0x19d4338865f1c1a) (w 0x1fcc0d981b7180e 0x2e043a586c90dfa 0x19244a986c11b5e 0x3e43268939045e)) (w 0x20ec4a3885903ee 0xc05d125a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,74961665925843059054149685),(1,2576128492271714992937270824378393),(3,2040039),(4,163),(5,14631420108),(7,77075441197039722376364072),(8,631418941572175005024387276840),(9,140204712845469),(10,633902075611559374769184415784),(11,12281348129),(12,792724804889280552),(14,262472607989657013525521047569),(15,9150553387809693212697),(16,999917328065044566),(17,130870131137938629398536230),(18,7261984144513478249273217291558953),(19,46691283527549217285781548218777280518),(20,8412152194057900466201),(21,7674638256168252850309),(22,15101255893),(23,1121476580557750325),(24,123155570753623),(27,631416521395984781813470076980),(28,1711436584924782661),(30,136903425556564),(31,1117009814099517472),(32,4237577200328290599518554441311771257332768774),(33,589437682971393781237757212902465940373508),(34,4685860351023115575328),(35,14056905430107952029764),(36,7674624745370176069774),(37,47834460495897),(38,140204444344510),(39,1148541614803321047),(40,9408839372927153684625),(41,123155504037921),(42,68916741364570427304091688),(43,112710479126663),(44,109414159147143),(45,122112945239815046927032358),(46,9150593985084169560104),(55,76775276079250882472124469),(56,16979255381),(57,77077212075463598836686900),(58,1116972981668618280),(60,689131016530862120),(62,9799016488),(63,5172564151739347336643929349169205),(64,7674624745369370665000),(66,84121834528808),(68,9195003944),(69,84122371432488),(71,9731907624),(72,10268778536),(74,30528513261074680861827077),(77,102266460979240),(78,8301741978034516303912),(81,7674624743720103247912),(85,77076548127799228436258961),(86,7563885725885284810792),(88,515044717463179285298995593348),(93,14362550358),(94,4612140935321233915921),(97,175927296401417),(99,136354543165644),(100,1013427027905290373),(101,51513264173823492832552645276297535510),(103,572025878662856733),(104,1035932928863944745),(105,175924880547857),(108,9372067455029289066521),(110,74961370777921387094024341),(112,123709823836320),(113,8449622213886458642565),(114,9335065932723656384674),(115,972878685320454279),(117,17114652870),(123,1441221706256932893),(125,7140250064340820585500926894383129),(130,1117016414928183348),(133,15717068780756244143063044),(135,84122639949876),(137,86321663205428),(138,5699671567436211146699230538833937),(139,140754602909879),(141,237502900903956),(143,84122639835188),(145,117108257234996),(146,86321663090740),(147,7969961797884983779461),(148,4612068841989846761484),(149,103915459944500),(150,3210012722242485690388),(151,954848893111279669),(152,101717106917416),(153,9445746396066469290144),(154,95118829191208),(156,1002816060207582233216747094020),(163,1013430876934627488),(164,51509329287318229683920247373133037572),(167,4612122919274128392224),(172,14499438108649850052614),(176,114859316620756203868667949),(177,123155772538913),(179,138552828133500),(181,968374534258720808),(182,828762946817548328),(184,14942785995908504469570),(185,59488632143586669407084212438557589511),(187,571987392802848790),(190,1153045214564819101),(191,12986944724889436946449),(192,9335169517714041733273),(193,563003286044237856),(195,572010484829167686),(203,1012719580152844824450391343129),(204,38091780363806244116705954388864715132207609561104),(205,124830114095222515898785879),(209,77077101404006355901227060),(211,136901479833745),(215,828757449729155124),(220,136901614297140),(222,9335020879133048807569),(223,136899399024664),(224,31133566480215799031472148),(225,31133566489222998286213145),(226,136349912072225),(227,7708187255893969360900892949757981),(228,8117414157133615882292),(230,66497856775238581174181940),(231,38388006846139204574289944),(232,1121512867729973332),(233,67102135271651103778979985),(234,136901613223976),(235,38387896246749454301323311),(237,959350843269857414),(238,4686035998008270110745),(239,846777896022474804),(240,6936696433976699617332),(242,75263602232825044387635241),(243,968387731620339857),(246,17114603703),(248,1744948),(253,4686035998008269840401),(269,262474421489161483201370275844),(270,20737679485),(271,954848893110493205),(272,8322211925),(273,108312969494662),(274,4686036005152478371862),(276,89462466222551896017911816),(277,118761685704839),(283,8523409190731657035909),(284,140204444491933),(285,1876020),(286,95118829854760),(287,32439284269078),(288,90718635196456),(289,125905155432488),(290,101717107744820),(291,1031432078687051909),(292,76775275971131501166633001),(293,1026915284114505781),(296,144296839109091881226960008858410225410052),(297,2576140869556192473976843096408108),(299,14647012062339038109700),(301,11437445230550092996630),(303,8377363106487111451337596602859560),(304,3579091736499086163988),(305,100617059360808),(306,1148541614333493405),(307,1040432680737505320),(308,100616522227752),(309,127005875298344),(310,140203235794984),(311,127001042673703),(312,572025879400939552),(313,115461603265173915722768424),(314,1116994422614433833),(315,1035923583015108649),(316,1035927981531652230),(317,1116994424627699753),(318,15101288605),(319,1148554258851471517),(323,572024229194088480),(325,31435871780660140451487751),(326,59156649663194098976360092661241380869),(329,1139541562978214096),(330,140204377366732),(331,1116994424628510773),(332,69823436044572958741774468),(333,101716033871912),(334,571987392802848788),(335,2576175536713327825010979210862617),(336,833265996822650921),(337,828753601908244520),(338,1148544910922014760),(339,828759099466383400),(340,9150553435095673544744),(341,262470492148165809932799000625),(342,186923084324932),(344,138551149953077),(345,7896161295393939169305),(346,1032556845329006955364299980804),(347,972894631258955816),(348,186922815889476),(349,102266259734690),(353,14020966716627682312237),(354,1387168612170965012),(356,1720444885033345071),(357,1015860),(358,851275997957562420),(359,1067454278367510568),(360,5030594710340632617528804766785671),(361,75263897380715929820463144),(363,8377402720568368475406257415856166),(364,138554371768461),(366,391859900516638745),(367,5192925808245597766650114080407756),(370,563005481778749472),(372,17114603673),(373,972891877848703045),(374,14430101657),(375,140200014716980),(376,123709353992340),(378,69520023849405603923410984),(379,983027757560271791546584981508),(380,279245718563242001),(381,136349240819719),(382,108864805675048),(383,4685909891720541372436),(384,9408852905717812002978),(386,8194885793540530644027615652159513),(387,32039855012066195602448405),(392,97318524297256),(393,140203705983071),(395,4665424676533369262663500282511401),(396,11879686184),(398,11879456808),(399,940931151596866730951564304409),(401,169328750534676),(402,1032473428561937776667439472646),(405,262462330902642123870004674578),(406,5030572426814613989120105539313717),(407,614083548195143309218762883125),(408,9408852909568586104989),(410,7674683292164526555269),(411,562996686222557204),(413,631425591512791666821495521437),(414,7748194942240954539450896461873196),(415,118208037281844),(417,1878070867561734170),(421,8322187316),(423,9408825870374407446678),(425,77380661416332226555732151),(427,9298127371192272715900),(428,100615851245715),(432,1878068120661958733),(433,136349710737540),(434,7969822190145161437236),(435,631412290155629643059306758196),(436,101717107744808),(437,136901614297128),(439,136899398893592),(440,972894631258988697),(441,65289927187891973176582196),(442,136901614051368),(443,7969952819823391162502),(444,15385147562408473378860),(445,33551455035463848864268334),(446,702645110458195989),(447,1040450275608494213),(448,1396146124343336982),(450,2039860),(451,9408623198495906701364),(452,623988277066311086771828523061),(453,68009715035036669172654216),(455,64987105338097116107686033),(456,7969961814928018055304),(457,828757448319205416),(459,824253300950188182),(460,102266460979345),(461,140754199969945),(469,67103057689934427164221585),(470,1148557008301654231),(471,53332622573600),(472,1144051208979669032),(473,279245718563225617),(474,12544902946952722399284),(478,614083245963688405561469206581),(479,15237582622516415488022),(486,14906410433264178372625),(487,572010484829167648),(488,421967749342211455522458759613479662010372),(490,154489772744724),(491,9798992004),(492,8301741978034784763944),(496,1878126947084181557),(497,51177427961324990265688692989437837316),(498,534855082637753817925822873746),(499,125908578574472),(503,9445867996554876018844),(504,623993417067295968429570400392),(507,108202698242201285713911815),(509,7951590967784583843016944327966766),(510,1468229558850871302),(516,8486475169635620995239),(517,9298276022415903858738),(518,1153058408301273128),(519,1035945575865442438),(520,4686035998007800537110),(521,548888),(522,1139534415548571801),(523,138555176960124),(524,9297843628468399939605),(527,136904298405928),(530,59243416400315122732539956),(531,8301759996277893275669),(532,187475121578020),(533,15053020595190753755202),(535,968374536339922984),(536,1139547060267827353),(537,4686035996358532849689),(538,122416283404793580322078724),(540,16912449632),(541,972891882010124328),(542,1035919733248090153),(543,127008962781399),(546,114859759342599131370111008),(548,1148543814162112665),(550,136903896260761),(551,238047019114513),(552,126035018150788523193180238),(553,9408870925616027402280),(555,140203639136446),(556,75263934301227324539912276),(559,14093884498192760496175),(560,626472621396754305722191421585),(561,14227914836),(562,3726634162789711945748),(564,74961812923264520769839124),(565,123709353599109),(566,228701640040465),(567,104465886920851),(568,886471457437845056170932953120),(569,123708816695429),(570,117108525670452),(571,959367336481046660),(572,1153061706769203362),(573,1265580221277945888),(574,65289632094028340084744325),(575,968378385771470900),(576,9445746396066469249184),(580,140200551743650),(581,16644014167),(583,563003286044172317),(584,136903559970902),(585,68010010390135471145762948),(587,689131016531509288),(588,16644743292),(590,562996687229329437),(591,534855083523314630902953484420),(592,7010586998560726786088),(601,6715299458698818535477),(602,11363649242107862032389),(604,10268893316),(606,16912449588),(607,16980295766),(609,15503909017),(611,140202833731774),(616,15237433991083321770006),(617,140202833797277),(618,4612235513110284541984),(619,8191286718313780134033),(621,123159664394264),(623,122060287959175),(627,118207768854673),(628,140204444491959),(637,86321931657268),(639,572025875844210729),(646,139103322210519),(647,175924612112401),(648,1139547059999326365),(649,1117012564891729936),(650,4612122919271846412320),(651,1139534415682830551),(652,5152118314705556767108463350685728),(654,1117016417478811854),(655,229256563695636),(656,534845713462633789051562795048),(657,1148554808673902632),(658,9371653138708589232254),(659,138555176222816),(662,1153047413789163693),(664,139103322169501),(665,74961333875426038406455328),(666,127008023126193),(667,11843381705806361255968),(668,1117010915356762244),(669,65289927183388373549121576),(670,193520556818461),(673,5030572426814613989120104733909033),(679,572010484829167671),(680,1148541614937571541),(681,1878069770868924469),(682,1116972981668667524),(684,16711950460),(687,8043717261627418091656),(688,828750302635262087),(690,77380439906779047920058408),(691,119860794851473),(693,792728653314170920),(694,22541666254865),(696,981903479780999301),(697,15503581224),(699,140202833707198),(700,981897979001708685),(705,123709823836317),(708,614083244893736702591654862877),(709,4685896367175616430100),(710,563017027322028052),(721,136904230830164),(723,1117016417478754461),(724,9150557956290641444996),(731,85772108308513),(733,93393320049403090404974596),(735,1013431426018943109),(737,9445746394416664912029),(743,9445746394416060563592),(745,262475026394806660183716544552),(749,227056332455986),(750,7181353014),(751,1878069770868662313),(752,169328750534692),(758,139103590686896),(759,15369609380),(768,1139547060267884750),(775,8302034751047588905117),(776,17114652879),(777,9371648620261259255829),(779,1144045712428351662),(788,38387195256953955764576297),(798,3468379716618840866835),(817,9187451426842921345172),(819,1153061707440652433),(820,762603104460553606615871422470),(827,38387195184879868917915677),(829,125732122554547016065908743),(830,13134568225872583925796),(837,1148554259522642124),(843,123709488226487),(854,1819512527802261548),(856,8191210140627708854419),(857,1769950938648330244),(858,1787965337157812228),(859,139654687866980),(860,140754602909886),(861,1823994134176776196),(862,1842008532686258180),(864,229256563433492),(866,1769972931565568044),(867,175928370339857),(868,3547445),(870,279253417023815712),(876,2988723844902211919876),(877,229261395861589),(878,122406949352292283289100309),(881,1441205211233591313),(884,3449113),(885,3514649),(886,3547417),(888,193520556703769),(890,3318043),(891,3350811),(894,3514653),(895,3547421),(899,3800421137435417001991),(900,886396201694690895436865437737),(902,3449129),(903,3481897),(904,3547433),(905,1396163716931960851),(907,1783483730447679532),(908,14942340130748496445506),(909,1819512527466643500),(910,122060287959223),(915,1878068121400131634),(917,175925081907225),(918,229256563433508),(921,421967749342159458715783104809592705564676),(924,3137847),(927,3547447),(936,3547457),(937,1153045214430208153),(939,3252551),(941,2029380556482165260308),(943,11843278096073809510408),(947,14610298737421724516418),(951,32039854998555396720312336),(952,10330568516987066195975),(956,10330613552982870097937),(959,279252317310844960),(965,9445746394417000456352),(968,4686035998007800291353),(974,311992929939422362203222278210),(981,3481957),(984,10367642179909597126688),(987,3481959),(990,101167352086678),(998,9408839379524223475862),(1000,15385052987364913618985),(1002,127008693756039),(1004,6247244621162274576897001472032774),(1005,136354073264332),(1007,1116993323170717828),(1012,563017030140674077),(1015,7674638251220450508936),(1039,8302034753246813429788),(1040,14647097636781151133702),(1060,1491011),(1072,127008022667411),(1074,1013427027301343385),(1075,22885146732),(1077,4575283464424686755886),(1083,15975348768584748933125),(1087,1040450275608494216),(1092,140202162446502),(1093,8301958157414907936913),(1098,68725181423636),(1105,117110270566547),(1118,107598235323386772274356229),(1120,15237402456538739040278),(1123,1270064574820999191),(1135,8412688191692588884104),(1137,8782545827966774614565968322756633),(1139,16644784337),(1144,175928370511901),(1148,136349240836228),(1165,1144040762948034725),(1173,208915598770267),(1179,968388282382753937),(1183,15089828501747556081668),(1188,10330568516986596392967),(1190,208915598770235),(1196,12618036870511105556559),(1198,1720444885033271358),(1199,1540282755446382614),(1200,1878069770868924493),(1204,3416421),(1205,28412966809682178847457288),(1209,3383639),(1210,3383607),(1212,18740379584583234373206036),(1213,1010197459362780702218998349890),(1214,3416445),(1215,563009333559427104),(1216,4686036004055785652256),(1217,37783433323428041827393568),(1220,1265563178176782358),(1222,175928370511897),(1224,28412966733120985182158868),(1225,186922815889428),(1227,3383679),(1228,572025878663061559),(1231,123709488226454),(1234,1540340480276619346),(1236,136349710696585),(1239,14563876948),(1240,14563311640),(1242,14563409944),(1243,2892061),(1244,255041944849045820856086970372),(1250,3579091736498884837398),(1251,4686036005155297280032),(1252,101715093651496),(1257,1860056471401119795),(1258,4685896367175616561172),(1259,140200082071702),(1260,3416405),(1262,3579091736498885148704),(1267,3514721),(1269,30528955852337957577236509),(1271,3449173),(1275,140202229817479),(1281,8412710711890688999622),(1284,122060287959187),(1285,1860020734655873062),(1292,2072660),(1293,262470492037476332793191841836),(1294,2072628),(1295,968383332164452484),(1297,14497276039),(1300,140202229817497),(1302,118761014739080),(1304,3416373),(1305,136901412159542),(1307,3578916077418162888726),(1309,130302598054029),(1312,14563876950),(1315,9445881505702342918306),(1316,3514709),(1319,8301994186211859808392),(1320,3383655),(1324,38386973864499874327953428),(1326,1261023840260243476),(1333,11806353090425982754833),(1336,140204444156057),(1337,999920078253678749),(1341,3468379745757912309780),(1344,563017027187671060),(1349,572025875844186150),(1351,1396185707164614694),(1354,69827377479712),(1359,8302034749398522790045),(1361,118761551667336),(1362,563017027187785764),(1368,3449175),(1369,1724930340168548422),(1373,27985420410),(1374,563017030140936272),(1375,563017030140821536),(1376,169328482099236),(1377,118209849516095),(1381,1441221703438303264),(1383,16980574422),(1387,279253417023766550),(1389,3121495),(1390,3514711),(1391,15101255887),(1392,1860038328989663302),(1395,194072191344660),(1397,1396185707164639270),(1399,1531270608053510173),(1400,25502408829),(1403,53332622688288),(1409,1148556458747240655),(1412,120411020517526),(1422,28412966809694825110355993),(1423,1157562006184059030),(1427,68725181423641),(1428,4686035998008270110752),(1429,5192853996842175082208334248607768),(1430,1117016417277452492),(1433,68725181423645),(1435,563009330270674961),(1436,1387190605624811561),(1437,229256563695684),(1438,141303955308668),(1440,84628386433217748785111057),(1441,140203706269879),(1447,1265558230038773780),(1449,14942245541958624911366),(1452,115465033918153988346667033),(1455,1531271707766267929),(1456,8080633258976881049740),(1457,3136315805293932101652),(1458,140203706245310),(1459,10330424401798990340103),(1460,11806488217656794357777),(1463,11437445226701668032534),(1464,29319919505397767626555414),(1466,69827377422368),(1469,86321730322579),(1470,1819524075560099884),(1471,140203706269883),(1472,235303877386260),(1473,436893148481191968),(1475,886471457400942560273295024160),(1476,7969822190145430036613),(1478,26297272838396777641328665),(1484,9445746394417134698656),(1485,4612167960768899620905),(1489,423386199433068564),(1491,572025877857714196),(1501,1720497666020860029),(1502,4685968444562810036279),(1503,7969822190145161576581),(1514,9150521906049991196817),(1520,484604630456770552901839503439006729052196),(1522,1071978770998018193),(1523,38386973864499874327928857),(1525,1720444885033402430),(1530,9445881505701738938530),(1532,16711950520),(1533,136903627292807),(1534,11437373169107428777991),(1535,7674638256169058181253),(1536,25502392427),(1537,7707627648060377677519267037806658),(1539,25502392379),(1540,17114652897),(1542,1720444884831576111),(1546,28412966877236173258014740),(1549,140754602934455),(1550,208923115102330),(1551,1148547662855405744),(1553,1153045214564942037),(1554,10330559504839539302405),(1555,10330559509787811454981),(1560,8191345273908451582099),(1565,17114652887),(1567,124834577955048838641868832),(1568,140754602934447),(1569,118210252169382),(1572,1711543788650209312),(1573,140203236507838),(1574,139103322153113),(1576,1783469987894755344),(1579,981902929958592674),(1581,3209981195944173182996),(1582,3579091706258489786376),(1583,122408425186410819356295234),(1585,17114652838),(1587,1441182120482775072),(1589,136348636086288),(1592,140202162454711),(1593,1585320400316006417),(1595,571987392802979862),(1599,14497276111),(1603,8412688191693260423366),(1604,4685909891720541544477),(1605,3579091735399373209620),(1606,169881056821280),(1611,999917878961954951),(1612,1720444885033402462),(1613,9445881514500113580177),(1614,959381082993795217),(1615,936844940499099788),(1616,17181958319),(1619,108210667240147478122979360),(1621,12988021090698943643724),(1622,1396172513025081391),(1626,1531279404347629573),(1627,1153045214162182304),(1632,15101255833),(1634,122060220588185),(1635,25703735421),(1636,69827377741886),(1642,972878684850626695),(1644,4612122919274128080918),(1652,14647106643980540108804),(1653,15089733919008555704326),(1655,140753327890608),(1656,436899197472735254),(1657,14631444613),(1660,12617964804669589348377),(1661,169328482099220),(1662,572025875844014105),(1663,1585320400517308441),(1666,628943061603883831368224251945),(1667,4685909891718528278553),(1669,31133308234798268361678855),(1673,8302034753247350751377),(1676,140202162692249),(1679,1148541614534819993),(1681,7969714102104837243013),(1686,215421516141055859897210675204),(1689,8744783630414852522182),(1690,972861642219094161),(1693,136903425753172),(1694,279253416822439958),(1698,2150175607069896720337864199553028),(1699,123709555245192),(1701,1720444884832075831),(1702,8302034751047790600349),(1703,11437553330685045284889),(1712,1720497661725876279),(1713,1396185707164614678),(1714,1396185707164639254),(1717,15101255815),(1719,1589817399853654021),(1720,140202431127709),(1726,140200014823574),(1729,999917878961782916),(1732,1139528367697477686),(1734,139654687866964),(1735,8818579613909079687364),(1736,563017030140936221),(1739,15089819494550180372486),(1744,2576128491667288936085707345477676),(1745,6789122479188201341073),(1746,136904298913975),(1747,1878069767647412269),(1749,14905446627756126642193),(1751,1387137824704405529),(1752,3568500365629886830936063148034636856047058948),(1756,1013430327178879126),(1757,8301827550826086908040),(1758,3579091736498885025817),(1762,1157562007659970644),(1764,1116979029519540358),(1767,123708212715665),(1768,1153045214363517085),(1772,140751247114413),(1773,19948751844240868136501252),(1774,572025878663061536),(1777,139104865665236),(1778,262470492037476332790507159556),(1781,999917878961954963),(1785,954848886466486293),(1788,119687567288493311217205314),(1789,382851051994652701),(1796,7969822190145161552008),(1798,175924612145169),(1799,1387164214124421140),(1802,8191210155471317213326),(1807,8302007711856162185352),(1813,27985436797),(1815,69827377422384),(1825,1531279404348096589),(1827,115465033918169381509677135),(1832,1711436586065633325),(1836,1387164214124453908),(1840,14905446623357811671084),(1841,10920940892388331790341),(1842,1387137825308483604),(1850,208915598770227),(1852,1153061707440685213),(1853,139103321694361),(1858,855785096552431751),(1864,136901412290614),(1885,671106171855872082),(1886,140200082071575),(1889,10330320810210796642311),(1893,105015642783906),(1899,3136266277794537988117),(1903,1008906931979452512),(1917,136351724003460),(1921,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749552 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x228c1158c7f06ed 0xfc46b40c589ca 0x80c13f8955018a 0x6000892d1076) (w 0x7e41d801f1259 0x6f40f3851108c1 0xa742b688d71032 0x2c9c4a9801312aa)) (q (w 0x7c42c81010406 0x24b441d8001121e 0x36e43ed400180ba 0x2a009c4eb133e) (w 0x7e275899f1b72 0xb3201fc0090575 0x245fa405d8012 0x37e0048c9a818b))) (q (q (w 0x3b2a0a5c00918ad 0x241c341a58012 0x79e0048396837b 0xe2a0e9c00903a5) (w 0x246c141f78012 0xa06004848884ff 0xe6215dc009148d 0x241c742bf8012)) (q (w 0xa660048298858f 0xc02166c0090925 0x2423c43018012 0xde0048036868f) (w 0x287a072c00901c9 0x241b343778012 0x46004801086cf 0x26a007c009001d)))) (q (q (q (w 0x240d1409b8012 0x26004807e8347 0x22415382231a8d 0x9f4005407f87ae) (w 0x16ac2528a3a8447 0xfb4121803b0846 0x39450142438112 0x128c323855d0a2e)) (q (w 0x4072c4eb005a 0x89c2f782cc84fb 0x19745ba8a8111ae 0x20ec016890f0202) (w 0x2552113c0010946 0x13ac121822708a6 0x9f42518953025e 0x4be000802d038a))) (q (q (w 0x5a462184a11a8d 0x127446b839f07b6 0x254c2758b75152a 0x243c42c81c504fa) (w 0x1fa113c001005a 0x31040628a090632 0x101c351855b052e 0x89c4aa804f1406)) (q (w 0xb425184eb025e 0xd542b540c58002 0x37641eb807f003e 0x3141808deb0632) (w 0x1a8c0278a03080e 0x4bc11389550ab6 0x401684eb0946 0x316202823680ff))))) (q (q (q (q (w 0x4be03f85310001 0x235c34b85a70b05 0x4bc4a9865d0b1a 0x40403f84d312aa) (w 0x20ec000802d121e 0x185c34b88d680ff 0xa4c4a082f30cee 0xb448785ed087e)) (q (w 0x2554251885900fe 0x4be00084eb075a 0x4dc202855d09c1 0x243c3148d651282) (w 0x89e03f8001005a 0x235c34b86010a19 0x383c3948975044e 0xeb44aa812f1272))) (q (q (w 0xb4487810109d6 0x4be03f883b0002 0x2dd454a8ac311ad 0x254c0e2807f04ea) (w 0x4dc0714227825e 0x27dc5048b6f07ae 0x13ac67d872912ea 0x20ec016890f0202)) (q (w 0x1a8c1f7855b00fe 0x25041138955025e 0x91a071c001087e 0x37ac29683d707da) (w 0x38c46b8301192e 0x2554351855b09d6 0x235a071c001044e 0x24e44a081c10e3a)))) (q (q (q (w 0x25542ad80e31876 0x243c08084eb044e 0x1fc41d8001005a 0x35340b4801280ff) (w 0x19742c688d70aba 0x134c4aa827d12a6 0x243c080807f0946 0x20ec000802d09d6)) (q (w 0xd601a824a8003 0x86262853f0041 0x28a203fcd1912a9 0x40c0a440e389e6) (w 0x1fa081c32101e2 0x12640fe800116ea 0xc84205407f90b2 0x1b240818cfa825f))) (q (q (w 0x2a2c3f9825d0e7e 0x40e19083a715e2 0x243a0a4c6010829 0x7f4262807f008a) (w 0x18aa03fc95510b2 0x1ef430b85f70632 0x55c1b4842f04c6 0x7f4299422785da)) (q (w 0x21c124423790b2 0x21aa121c3e70bde 0x23c41e5838315e2 0x1fcc653867d0366) (w 0x29443d586fd0e96 0x1cbc3988a310d92 0x8bc2e88e0f0e52 0x243c08382431272)))))) (q (q (q (q (q (w 0x1f6c2208227046e 0x1fc46b8b0911ce 0x13cc4aa815705da 0x21640fe89410002) (w 0x6ce071800080ff 0x24b400080e300fd 0x52203fc0010986 0x21640008589133e)) (q (w 0x38e03f802d121e 0x2446a383db0939 0x243c42c800109e6 0x38c4a9807f005a) (w 0x7c03789388293 0x1fcc36481491c1e 0x1624071895315e2 0x2164083800112aa))) (q (q (w 0x1be03f802d121e 0x24e40e08cc511ad 0x1bc2ad80110892 0x243c08380011282) (w 0x4642c807f005a 0x21843ea837f11f1 0x13cc03f84a30022 0x43403c40118002)) (q (w 0x23e2037c191031a 0x1ee03d818506b2 0x4341bb8a2d0b51 0x81c0ab83bd1a46) (w 0x1fe00084f30022 0x13cc24683ff0875 0x244154807e81c7 0xdda03fc0110002)))) (q (q (q (w 0x84c70484211712 0x2da440c808d094e 0x9ec54789750e92 0x441a0832104aa) (w 0x62a0a4c00109e6 0x348c24f807b01ba 0x5742798011040e 0x25540a488d70002)) (q (w 0x6cc4a0892d00fe 0x1574307801280f7 0x1ec10a84ef02ae 0x24e2008c0010022) (w 0x42009c55307c2 0x5ea000c0010986 0x2c9c482401188f6 0x1fe0e888c880f7))) (q (q (w 0x3763d986610e11 0x23620a4c31b03a5 0x15920c2c8c90966 0x241427686ab04e6) (w 0x242459389428367 0x52c02f85708383 0x282426c817b005e 0x1524584802709be)) (q (w 0x296409b813d0a7e 0x252c20c83a712f2 0x80c278891112ae 0x2dd448940278c7e) (w 0x9e0138203164e 0x190c01383b10309 0x331c0d9413d8c7e 0x2b7c00a41b39226))))) (q (q (q (q (w 0x15742c282df08b6 0x1c25186410d56 0x6ca00ac4f10c7e 0x4f42938643164e) (w 0x4543bc413d8c7e 0xc42d81e51036 0x23ec48889570832 0x13142ee813d09e2)) (q (w 0x190c31f8027030a 0xa1431c81728007 0x2a0419987d90506 0x203c18481e5043e) (w 0x1b24528850f0796 0x1f9c1d487510dda 0x2bc432e8a950fe6 0xc593891311ba))) (q (q (w 0x704101813d09e2 0x61426285dd000e 0xe321863f004e 0x2fe4013cda50541) (w 0xc293864300f6 0xe000863f027a 0x6dc116844b07c5 0x207419c8323093a)) (q (w 0x20040f2821f0b6e 0x73c41383b10d8e 0x13c42628643105a 0x1bfc3648751106e) (w 0x1f9c4cb82c90fe6 0x20f441f865d0ce2 0x45600388350c7e 0x2fe401680270029)))) (q (q (q (w 0x400181151062 0x5618c856a8007 0x282420482a1005e 0x15bc4fb8ca106a6) (w 0x1a7c32d8007068e 0xe000800309e2 0x9e46884ff1285 0x251448481cf1285)) (q (w 0x40c1c8884c805f 0x104c26289131222 0x7f4022411582de 0x4544ab839110b6) (w 0x1314003816f005e 0x13d404883750c86 0x22541c88612808b 0xbc08a8045039e))) (q (q (w 0x18fc0b78007098a 0x13d41ba86430122 0x18fc1d888d8805f 0xbd448d8034808b) (w 0x1134511818f0016 0x1904048800702ae 0xd627a837501c6 0x57458f8bbb1989)) (q (w 0x2bc43f38997006a 0xbc02284f5081a 0x14fc2928518806b 0x14ec662818f03e6) (w 0xd446d815d0456 0x190c017807f008a 0xbe27a809106ea 0x2fec58f80d106bd))))))) (q (q (q (q (q (q (w 0x1c0ae836d0736 0xb1c1f68356806b 0x23425389370846 0x3dc49d881b10b6) (w 0x1edc3a4802516d2 0x25d451889690e1e 0x95457587370e76 0x2a92012c94312ae)) (q (w 0x179c11785df01ba 0x2c1218d05127a 0x13fc4a282ed089a 0x13d40038321004a) (w 0x139a012c02f0c7e 0x90c40588cf1672 0x1d44364800b0d8e 0x19c43f982ed089a))) (q (q (w 0x9446d88d90cba 0x13d4003802f006a 0x14fc19e40258c7e 0x12b41ee8cc50466) (w 0x2bbc26088cd066e 0x265c4f78103020e 0xb4c3f387ed10a2 0x2494482865d15e2)) (q (w 0x107c3218931124e 0x104c00384c50c82 0x18fc012852702de 0x13fc6608930805f) (w 0xbc012863f0a4e 0x11466088cc808b 0x28a4012802f006a 0x6000800309ea)))) (q (q (q (w 0xe1aa843d03dd 0x15c012c0c71a25 0xd61ea8174805f 0xdea022c2011d85) (w 0x1ec44cb83bf08be 0x80c01a40578dca 0x50423d8178806b 0x448f88f711ae)) (q (w 0x42068c83b0406 0x1b9a06ec20301f2 0x1bf40db40e39c56 0x35c419840f79702) (w 0x5f42bb41038a56 0x662083c6a30776 0x28c44be80ed02c2 0x89439b812d05c6))) (q (q (w 0x5046a783a718ee 0x5ea08ac65d0642 0x1d404e412d87aa 0x74a03ac15f1df6) (w 0x1aa4611409d8aae 0x3da09ecde30a52 0x19449f842b0132 0x38c0bd854d0a96)) (q (w 0x2dc28e40f781f2 0x206410880250162 0x351c55183eb01ee 0x2ccc52e890f09ee) (w 0x38c0bd805f0946 0x151c496813d12a6 0x3e447b89470a7e 0x247c41d81c510b2))))) (q (q (q (q (w 0x9ac0f340b18002 0x235c0a08a3681c7 0x4f434d892d1836 0x14fc41d8001123e) (w 0x3de058895510b2 0x33fc06184470edd 0x1bf44f3874b036e 0x151406e8b810d82)) (q (w 0x147206ec0f90a82 0x243c32685511606 0x5ec37389d916be 0x20ec07c8001123e) (w 0x641a88692827b 0xc6467782d5059e 0x199a00cc6a30576 0x24e4232890f09ee))) (q (q (w 0x1ac40c831b0a5a 0xaec09e805f0032 0x448f8c5b11ae 0x66351883b01f2) (w 0x3dc4a980dd125a 0x21640e280b112aa 0x448f894711ee 0x247a058c53f1076)) (q (w 0x2c9c48740dd8916 0x128c1058a9f01ef 0x20ec48f8547125a 0x405880dd0a7e) (w 0x37e45738c72827b 0xafa0b0c0650d6a 0x20641048bd50f9a 0x4dc09f813b02c2)))) (q (q (q (w 0x228c23d817b02ea 0x251c47b8c5b11ae 0x35c447382030a7e 0x20ec06e8b27121e) (w 0x247c058813d12aa 0x80c23d41618002 0x5d605e842a82e7 0x144c0b98179127e)) (q (w 0x1504101894711ee 0x4f44aa8d710a8a 0x243c3268939123e 0x405880dd164e) (w 0x5ce41d816101fa 0x34423d8ebd02f1 0x80c47b817304ea 0x406e813d12aa))) (q (q (w 0x33ac0ba40d19076 0x1cb43a5406180c2 0x157c11783030796 0x17c03088190a26) (w 0x24e4473816101a2 0x2c9c487864d1ae2 0x23dc10185410a8a 0x37441d891f128e)) (q (w 0x4f44aa80010162 0x459380dc81a3 0x3444968103121e 0x14fc058813d12aa) (w 0x323433440b19076 0x2b3a068c58b0752 0x2b9c29e413d8002 0x3e4058813d12a6)))))) (q (q (q (q (q (w 0x32620b0c83b10b2 0x265c3a587f3063e 0x19a43948a310d92 0x2ccc487864d1272) (w 0x255432e858b0752 0x24b4251894711ee 0x4fc09e895302c2 0x2c40e280f91322)) (q (w 0x20ec000891f10b2 0x3e42b1801881f3 0x58449681c510b2 0xc745ea4019827a) (w 0x406e40f9894e 0x30fc728825281bb 0x265c4f387f31932 0x19a439487310d92))) (q (q (w 0x19741d483a31306 0x251c47b895503ba 0x80c4c8813f0306 0x24e4000891f0162) (w 0x374593890f0c9a 0x80c008413d9076 0x1d3c02083ca8023 0x1b9c3758a3112fa)) (q (w 0x86c57040418406 0x18ec6d889830e92 0x60c19983230c6a 0x264409f80410276) (w 0x30c2bf40418406 0x1cc451889e70e96 0x194020894082c3 0x251c00881611cb2)))) (q (q (q (w 0x4f46b8851311ee 0x448f82030032 0x243c32689390162 0x4641d80dd164e) (w 0x235c008826b1af9 0x264409e813718b6 0x448f80b10406 0x9d44eb40119076)) (q (w 0x235c09b813d0022 0x247c1018c5b1322 0x46058883b0002 0x1d2c1388a310589) (w 0x1aec38b83cd0616 0x272020c0650d6a 0x206425185130146 0x1c5c15e87bc80cb))) (q (q (w 0x19413a80690d6a 0x4fc096805f0082 0x23dc4c8863d026e 0x64000891f128e) (w 0xa7446b8011125a 0x20ec2c583a30752 0x1064aa80b101ba 0x2064635807500c9)) (q (w 0x1a6235847680cb 0x206410582d101ee 0x10cc46b806504ea 0x7fc000891f12aa) (w 0x374058883b0082 0x1d600c8011125a 0x1e343648e650fb1 0x243c4ea895f0752))))) (q (q (q (q (w 0x5945ea80690606 0x252403a813702be 0x10cc46b806507aa 0x128c00c894711ee) (w 0x448f8011125a 0x206406e89550162 0x10641d804103fe 0x243c0838a7b11ad)) (q (w 0x128c48f82650ac6 0x64058883b0002 0x460208011125a 0x2862020c7510185) (w 0x19641d80110202 0x66c35d87490799 0x250402b826b008a 0x235c101894711ee))) (q (q (w 0x121403040578f22 0x15c10d8c5d16e2 0x3b407e894711ee 0x255432e89830306) (w 0x2c41018001123e 0x404487864d1272 0x1944a9883b0022 0x10ac29b83cc80af)) (q (w 0x15c09f893f0d76 0x251c47b80f91032 0x260c0c180ed01fa 0x24e405882030cba) (w 0x235c00c88a30c9a 0x255403289530f22 0x4044878001123e 0x1dc202bc83b0022)))) (q (q (q (w 0x2df450d86bb0f62 0xea41d1805709aa 0x19740ee81831306 0x23dc101806512a6) (w 0x3b407e80b1128e 0x404487864d1272 0x247c4aa883b0022 0x31c54f40578002)) (q (w 0x24b425182f10416 0x243c074801900ae 0x15e41d80110202 0x247c10180b119b1) (w 0x20ec03289530002 0x9ac00a88f880c3 0x2d0a00ac26d01c6 0x1a614a87db0c1a))) (q (q (w 0x1c5c4a6859d0bc1 0x26341e580d305c2 0x1d44364897d04be 0x15fc3d087990f2e) (w 0x1104215821b090a 0x1c1400a894100d2 0x235c0ac86b51146 0x4dc0a0813f127e)) (q (w 0x251c47b851300c2 0x2c40c180ed01fa 0x24e4000891f0406 0x35c403289530c9a) (w 0x20ec0088101121e 0x145200ac0570032 0x193449c8015045e 0x2c40088101121e)))))))) (q (q (q (q (q (q (q (w 0x20ec101806512a6 0xbc43458102802b 0x243c02b8015125a 0x6400880e90202) (w 0x10444aa40119076 0x6603c8188802b 0x155202bcab30d05 0x34d40f781110242)) (q (w 0xe9c66480dc80c3 0x448f89550a8e 0x1a608881da80cb 0x228c00c40758166) (w 0x4741b48155040e 0x21640fd84988033 0x8141e7890f0032 0x448f89550a8e))) (q (q (w 0x6603288d70022 0x322442c810d01f1 0x8340c48191135e 0x247c0aa80191032) (w 0x235c1b489550002 0x66008809100ca 0x7f42a3830d075d 0x48417d80d0813b)) (q (w 0x206469a80e90222 0x26bc3268939013a 0x23dc0fe8c89121e 0x247c4aa8547128e) (w 0x440aa80190002 0x62a00cc06511ae 0x26bc451811d1352 0x2761038155121e)))) (q (q (q (w 0x61c00a8ed71129 0x6442c809d0442 0x25540088001123e 0x286200ac06511ae) (w 0x2840564019896e 0xb6c2f1897e80cb 0x20404f823d0906 0x2d40d6803e8103)) (q (w 0x135c0f781eb0fb6 0x26dc0da409f841a 0x33424180930b02 0xae0ca81d90056) (w 0xac028838d007d 0x1940408281013e 0xc744a9808b041a 0x1f6c05380ac8057))) (q (q (w 0x2d40d481ab007e 0x83426b81ef03d6 0x18745b2403f8116 0x123c4ee4051822e) (w 0x36ac1e5406583fa 0x8bc1bc4081878a 0x14543cc82e10612 0x8842bd8af7075e)) (q (w 0x1ab433087e88127 0x2b5a04fc7191436 0x369c25a86ad19d2 0x1c64040874b1462) (w 0x150419080bd1bf2 0x1a419640818a8a 0xac106805506c6 0x251c47b80811032))))) (q (q (q (q (w 0x24e400088d7123e 0x644a980910c9a 0x4427e82b7052a 0x3c40ce402b802a) (w 0x1b2437f8333036a 0x26437a86750fe6 0xc8404f86ad0bca 0xc2c2364055874a)) (q (w 0xc8402a80819b4e 0x3274019836280ab 0xc7425380610fde 0x2502030c819041a) (w 0x25d4631871b195a 0x8cc11a86610d76 0x50c0a28749049a 0x23c4366877f0fd2))) (q (q (w 0x247c4a388f715ae 0x24e446b83210002 0x644a988590c9a 0x33a42684099802a) (w 0x10ec11a87e707e6 0x12c44738aa50ce2 0x247c47b850b0cbe 0x13f446b83210002)) (q (w 0x28632689390022 0x250425a80f107a1 0x312c39f86c90d82 0x12142be87a10f32) (w 0x23dc38b80a100aa 0x448f8015128e 0x254c32689390642 0x235c1d083a5073e)))) (q (q (q (w 0x254c46b83210102 0xac04c839f00c2 0xadc14a80190562 0x4427e80150122) (w 0x1a40c9401990b2 0x2064046820d19aa 0x6413d89eb061a 0x13f446b832110b2)) (q (w 0x6632689390022 0xd8c04383eb0845 0x81c6b8832f11ce 0x13f400a8019023a) (w 0xfac23e40198022 0x35c419787db06c6 0x206442c811d06e2 0x640f9820503fa))) (q (q (w 0x6600a801109fa 0x1fb422189ef0571 0x16041d084450556 0x1d2c3cc83c50796) (w 0xae2a285410442 0x25f459d85530569 0x15ea02ac8950212 0x23dc02a87990056)) (q (w 0x88446b8321128e 0x448f8019121e 0x534140803e8057 0x129c04680f90146) (w 0x13345b783fc807f 0x368c6cb81370ec2 0x151401f827b17fa 0x12ac00a88f70a7e)))))) (q (q (q (q (q (w 0x4bc103889501d2 0x81440c80111bc6 0x1543c287370056 0xc8400c890f0442) (w 0x186000891f11ae 0x9ec2898569007d 0x1844af81370312 0x206404680550f0a)) (q (w 0x3a4103802b040a 0x378c1108895025e 0x235c1908019121e 0x448f80150022) (w 0x5541b489d68033 0xae00880150032 0x8340c5807501a9 0xc0c04684a702aa))) (q (q (w 0x1d2c70683cb1032 0x13f442c81fd0e5a 0x24e4015822f0022 0x6432489530c9a) (w 0x6400884b7013a 0x114431a8054807f 0x2064363874b0bbe 0x14fc2a085450012)) (q (w 0xac59988590022 0x247c01f890f0442 0x6400a83bb0002 0x10743c289a48013) (w 0xc6c1c484550026 0x234055855f014a 0x2404982051032 0x554103834f11ce)))) (q (q (q (w 0x5400c80110776 0x225407484ab1bc6 0x8840158b3310b2 0x448f803f121e) (w 0x36ec03a832c8013 0x83c27c831d0116 0x1e2c0998b2c8027 0x83c27c86a31a3e)) (q (w 0x2dc28e8586802b 0x22c6dd801303c6 0x7e440c84a9063a 0x254c00a895516ea) (w 0x13e446b820f189a 0x4e0088009125a 0x31c5b08b2d0b0d 0x85427c80c90066))) (q (q (w 0x5608e88650a56 0xd8c5278b7b00f1 0x474004892d002a 0x4e00988590022) (w 0x169c4cb8d61103d 0x372467d84030e52 0x24496801101d2 0x3074315401590b2)) (q (w 0x1cdc18185fb12fa 0x4dc6b18c77044a 0x243c24e8015065e 0x1aa44a9865d0026) (w 0x83c17485cf12aa 0xf6c21d88d70642 0x140c04884a30846 0x4e004892d0022))))) (q (q (q (q (w 0xda428180911c3d 0x2449680110026 0x6ec05c81e88027 0x113c3f940159b92) (w 0xd8c00a40198ce2 0x197400c40158232 0x4107818112a6 0x2449680110026)) (q (w 0x6642c881912aa 0xf0c4d4839f0d61 0x1fcc0aa87510316 0x13fc578801511ae) (w 0x4c40f85a7061a 0x8540d884a30a06 0x244968e7b12a6 0x90c23440158022))) (q (q (w 0x247c0748dc90faa 0xdc448780130002 0x255440c8015018e 0x2449680190a06) (w 0xd644d4402b8022 0x235c015818b0067 0x31c239836309fe 0x25542818013002a)) (q (w 0x39ec4a982151032 0x44004892d0032 0x255427f8012802b 0x5410c818112a6) (w 0x40088009125a 0xf6c6e7401991ae 0x7dc28e890f093a 0x21640c0895302aa)))) (q (q (q (w 0x86404680190002 0x44004892d002a 0x24e41178a808057 0x3a4015802507ce) (w 0x4c00c81550316 0x197404684a50a06 0x5410c818112a6 0x40088009125a)) (q (w 0x37240c9401992aa 0xbc6e4402599aa 0x5540fb818b0b4e 0x140c009802504f6) (w 0x5410c808d094a 0x640088009125a 0x4c17480108027 0x1032004c009125a))) (q (q (w 0x2ec41740118a0e 0x563af8e0c8027 0x66103852100dd 0x10aa012c2070cc5) (w 0x1e643d98197170e 0x7fc08a402b8dce 0x50421981770a96 0x275c0af83d6805f)) (q (w 0x132201fc9d702ca 0x8a2030c4cb1372 0x1b1c399805b00da 0x1d2c39b870b0da2) (w 0x95402a86bb0d66 0x2c9c25583210e0e 0x20b202ac10901ea 0x190c004405b80fe))))))) (q (q (q (q (q (q (w 0x1b6000890300d3 0x400482b30921 0x168a036c06d096e 0x1cfc56e87ff16b2) (w 0x1b40048d4f0e7a 0x1d629f869280df 0x1e600480691a75 0x9743c680411bb5)) (q (w 0x2c74267896b16e2 0x2c220821b00ea 0x3b41cf804d0d72 0xd456b8cf101fa) (w 0x242c48289130406 0x212403c80691212 0x1c036806f0282 0x28cc00440358012))) (q (q (w 0x15640044035806a 0x8e46f94041806a 0x5040bb875b1226 0xd4034800900da) (w 0xbc22c884c80df 0x1bc0f981f50b1e 0x1a448585010946 0xd4004806d0082)) (q (w 0x377201ac0091466 0xfa420e40418406 0x14044800b081e 0xeec01f8cf3009a) (w 0x1be1b58007022e 0x140448280411226 0x196c31f86431222 0x1b4000803506d6)))) (q (q (q (w 0x12c03640358012 0x149a01ac03500eb 0x5da03cc8d91a0e 0x1b403a8a330282) (w 0xbc466407f8012 0x1fc10181f51252 0xd435586a500f2 0x1d46c6800900da)) (q (w 0xbe00480350d3e 0xd43528001082d 0x377403640798012 0x190c03d407f80f2) (w 0x2401a86ab00fe 0x3b7c3de407980f2 0x129c0478bff0146 0x80c0b18053063a))) (q (q (w 0x1aac0b7807903e6 0x24017836b006a 0xbc06c8b3c805f 0xbe00480350d3e) (w 0x1c321863f0381 0x70c01e40358012 0xbc004806d0096 0x61201ac069006a)) (q (w 0x5bc00080351b12 0x10469d403580d2 0x242a382030126 0xf6034806d005e) (w 0x8746d785c31099 0xb7c4838167045e 0x1aac28086410c7e 0x1c00089050946))))) (q (q (q (q (w 0x1a43408009005e 0xfd402b403d807a 0xf202bc54d0bfa 0x242201ec06d0096) (w 0x3632025c0070c86 0x60a03cc009007a 0x18fc004407b8a82 0x206320800880ff)) (q (w 0x342c2a283070671 0xac51883250fa2 0x204483822f0ba2 0x45c026800b0882) (w 0x1a7c01a804b0776 0x80c03d800900f2 0x2374000807f02ce 0x1a4036802f1216))) (q (q (w 0x244c27489048057 0x2401a802b00d2 0x1f42015c075007a 0x3712017c96917c2) (w 0x151c1d380111992 0x1a4489882d00b6 0x401580130012 0xd4291836e806b)) (q (w 0xd601589b10012 0x16ec3d7870f0519 0x174456080230e5e 0x9543208907045e) (w 0x1a4484890b00b6 0x4c0048007006a 0x2fe2011c0010056 0x244a01ac0090542)))) (q (q (q (w 0x286429384ff05d2 0x1a4416805b083e 0xac004802309b6 0xf6c15c40238002) (w 0x14c3f682fd13de 0x61c1e78af107e6 0x4c011822109b6 0x6fa01ec0010056)) (q (w 0x2caa025c0090056 0x209c67d881d084e 0xdac10e842d1666 0x2fe4251850105be) (w 0x1c41f803d0d56 0x8c1108071096e 0x2401580010026 0x32aa01ec04b0b2a))) (q (q (w 0xae2026c7731bf2 0x8841ee85e510ce 0xfe417b882680a7 0x2564026882100de) (w 0x22543c287990212 0x20dc25584130aa6 0xf434f8007106a 0x2402580530442)) (q (w 0x401580130046 0x16e000802b09b6 0x209c6fd82391039 0xf402d8bf906d6) (w 0x4c01180090956 0x13201ec0010056 0x1e6433d89591042 0x12ac02985530f0a)))))) (q (q (q (q (q (w 0x20dc23285d1045e 0x4c0118221007a 0x1c41a804b0002 0x16e01584130012) (w 0x1a625185c305bd 0x240038001005d 0x103a017c5d1045e 0xe7c02f842100b2)) (q (w 0x1d2c38583c10522 0x85c400830d005e 0x1a45818b2b03e6 0x26d435580350946) (w 0x11941be805b09b6 0x165401e822f0ba2 0x12dc00388350096 0xac009802300e2))) (q (q (w 0x1ada017c0090002 0x2440c981f3079e 0xbc00483750a0e 0x4c110889501d2) (w 0x29c401180010056 0xd6017800906ea 0xf600386411265 0x2b6c030404b8012)) (q (w 0x2435b854715e2 0x225408480f50956 0x401580130442 0x15202cc04b0046) (w 0x12c02c84ff129e 0x88401a88950826 0x8c000802b0026 0x29c41b68e908097)))) (q (q (q (w 0x176c3f38c0080b3 0xf402c832100aa 0x2401a88950096 0xbc01884ab0826) (w 0x401580130442 0x237c01240358046 0x26641f9885511a2 0x141c04881871912)) (q (w 0xc425b8007128a 0x88401a8595005e 0x401580130046 0x208462840258012) (w 0xfe455e8895040a 0x61c2a38057079e 0x88425584130cba 0xd4017803100a6))) (q (q (w 0x401580130046 0x3a400c8612807b 0xdd42838221112a 0x4c011802f0012) (w 0x9401e80010056 0x205c0d380268033 0x1c40048007128a 0x401580130046)) (q (w 0x2e6c0264025805e 0x17444ac867b1042 0x1e643638025004f 0x154c44a874b0f0a) (w 0x12ac2098019045e 0xbc01880530442 0xac0098023006a 0x1a7c00840198002))))) (q (q (q (q (w 0x46004802f0032 0x141c2538d8f01bd 0x9c34f8007102e 0x1e6415c86c707b6) (w 0x2254214874b0f0a 0x64008822f0aa6 0x24018803500a6 0x8c25582210826)) (q (w 0xbc000802b0026 0xbc27f841e800f 0x8c11080070012 0x46000802b0026) (w 0x14bc00cccb70015 0x9610a87530902 0x14140088b33108e 0xac00980230442))) (q (q (w 0xe6c1b684a30002 0x2401780070d56 0x37ec012885c8023 0x4c01184ab11b6) (w 0x128c28280010056 0x1c355839b06da 0xba40088009005e 0xd6a000c02f000e)) (q (w 0x126c2b3400784c6 0x4605983d68013 0x13dc17881470445 0x7a011c20b0a56) (w 0xe1200fc1690c1e 0x450e40258002 0xae4ba82d6804f 0xd341a4824f1cc1)))) (q (q (q (w 0xc600081f0805f 0xd600089c91075 0xf61eb808505e9 0x282a025c0010475) (w 0x1fa41e287490c6a 0x1fc40e3404d83fa 0x156392830e80a7 0x15e000820906cd)) (q (w 0x4e46038c490609 0x1d44376897d16ce 0x80c3d087991ade 0x16e110849080b3) (w 0x17e03b808307ad 0x6ba030c0010255 0x40ef40698002 0x1be00081e080db))) (q (q (w 0x43a03ac00108e9 0x408f40778002 0x1fe00082ca80f3 0xbba02ec00100b9) (w 0x41da40818002 0x21e000833e8107 0xcaa045c0010695 0x4014408f8002)) (q (w 0x24e00083648053 0x34b204cc0010215 0x41b9409d8002 0x29e00081bc8143) (w 0x1092055c0010209 0x425e40ad8002 0x2ce00081128163 0x6e205ac0010489))))))))) (q (q (q (q (q (q (q (q (w 0x401b40b98002 0x2ee00084fa806f 0x1ca061c0010245 0x409240738002) (w 0x32600081cc818f 0x2722066c00103a9 0x412040d18002 0x37600081c881b3)) (q (w 0x4c200bc001002d 0x409a40df8002 0x3e000800e81c7 0x5aa076c0010725) (w 0x40d140f18002 0x6000847e81eb 0xaa07bc0251259 0x1dc0c6402b84aa))) (q (q (w 0x39c04984b907ae 0x39e0e28b748127 0xf5a07ec02712a5 0x169c73c40c7818e) (w 0x406351839f098e 0x661058dd10031 0xd0c37b88c71ac5 0x40e50d842b064e)) (q (w 0x16e0b3805b1bc5 0x41613f8079024d 0xa00cc5c30031 0x2044aa40038422) (w 0x4267818ba6820f 0x1461dd805111cd 0x2bc06c83eb0075 0x3b4103820d0972)))) (q (q (q (w 0x24415b8093031e 0x243a01dc0c309fa 0x2ec1f240af8062 0x30e2798157010e) (w 0x1dc03c837711bd 0x12c2798091031e 0xa9c29a887e80f3 0x54429c80d9007a)) (q (w 0x344048807902b6 0x1dc008407989e6 0x139c25380d50a86 0xc0c40c820d011a) (w 0x235c1d383c916d2 0x274a008c15709e6 0xac54783f30042 0x954008874912ea))) (q (q (w 0x235c1d384c31282 0x12dc41d8079125a 0x7f406188588023 0x130c4a0402183e6) (w 0x12dc03c80110ba2 0x24b441d80211272 0x254a008c0af0096 0x24b446b820316ea)) (q (w 0x279c07d4021804e 0x1d343a789d90dd2 0x84008402b8e96 0xf5c03481a48023) (w 0x37c0b4808706ba 0x26a40c7402181e2 0x2d405d8b7b1482 0x1fa03bc83b02ba))))) (q (q (q (q (w 0xe7c03b8859019e 0x152000c83b0002 0xf1c1648c5f0182 0x2afc3a587f9088e) (w 0x254c32e851f0252 0x9ac15e80271282 0x5a41ae835f034a 0x21647818ac317ce)) (q (w 0x5bc01480df0042 0x23dc49680170002 0x2bc00883410bba 0x4a2000c91f0096) (w 0x2cc0634011812e 0x601280008043 0xea013c04b1271 0x2ba01dc83b006a))) (q (q (w 0x202ac0010a9e 0x23c39340778916 0x36c3cc85ff0bce 0x271c4c08b29138a) (w 0x243c25582ff0af6 0x19742a385910062 0x235c00b8939128e 0x214151408f8096)) (q (w 0x9ac1af87df01b2 0x235c068808f1282 0x15400080771076 0x37c1348e8480ab) (w 0x1540208076810b 0x22a020c0250002 0x62202ac0010442 0x2d410381550066)))) (q (q (q (w 0x3aec6c888d710b2 0x243c41d84ab0a9e 0xce32e80010a8e 0x271459486dd16f9) (w 0x80c25582e505fe 0x23dc4a38939121e 0x151c02a80310066 0x9402580410002)) (q (w 0xffc2df400181ee 0x353407083d7190e 0x128c275820b010e 0x24e2019c04b1ad6) (w 0x8a020c04b004a 0x2e45fc402380ea 0x6445df849680ab 0x34410781570142))) (q (q (w 0x2e6203ac00109de 0x1aa427784a3041e 0x206203bc0010162 0x1574717830d020a) (w 0x1dc00084ef004a 0x2b0c54a407580ea 0x9446b8017016a 0x20ea03ac07700ea)) (q (w 0x4e0098075004a 0xa62019c55d0065 0x1d625184eb018a 0x42ba80e50871) (w 0x42ba8439097e 0xb401980e680ef 0x32a016c16f0002 0x1cfc376897d0586)))))) (q (q (q (q (q (w 0xce3ff87f90ea2 0x94009802d00ed 0x1574275801e805b 0x7e46b80010416) (w 0x383440c80750005 0x1fcc62180df0ea2 0x2a54578839f1586 0x235c00b801f10b2)) (q (w 0xb401280010aba 0x1794336400380ee 0x14042518018803f 0x4001891f0d56) (w 0x15467e88ca8033 0x1dc00c884f0002 0xe0018013123e 0x83c41d89b50125))) (q (q (w 0x20ec06880010aea 0x401180e68027 0x9bc5f5401982de 0x25d44cb88c1069a) (w 0x2b3c00c8952805b 0x37c46b8003098a 0x16e45f540198026 0x25d44cb88c1069a)) (q (w 0x1c941e6830e80ab 0x394472187190786 0x1543a487e70eee 0xe9c0a0804103ae) (w 0x152c2a684ab0cba 0xf6203bc0030866 0xc7414d862b05b2 0xfcc40c85cb0952)))) (q (q (q (w 0xb9c5658b8d03fe 0x2fac2fd837b181a 0x10cc2a5854d01ce 0xb43f3801f0e92) (w 0x251c47b80771282 0x37c46b8141074e 0x254c32e8019121e 0x1314009816f159e)) (q (w 0x12c02080010006 0x33e412c83fc8117 0x1cfc558834d0206 0x22c3ff87f90ff6) (w 0x394400f87670eae 0x1dc4a0802d0fce 0xb74219854d0a96 0x251c00c890f0956))) (q (q (w 0x19741d3814111ee 0x131456789530082 0x4c06f88d70006 0x16cc2d88b8c8117) (w 0x368439f825a811f 0x23c6a58bbd0ffe 0x1543f38e51003e 0x19741d381410b22)) (q (w 0xc21984ab0082 0x1f9c00f85d280ab 0x152c02a8941005a 0x6448784330a9a) (w 0x2b3c4a9865d0116 0x37c46b8141074e 0x4c00184c50082 0x1da00cc8f7128e))))) (q (q (q (q (w 0x1ce41c0405580aa 0xf0c1e6830f181a 0xe9c00181410cba 0x7c72887190e4a) (w 0x250401687490fce 0x10cc2a6854b00aa 0x251c0208141074e 0x243c03f865d11ee)) (q (w 0x7e00980030062 0x1b41ae80d91df5 0x172016c0850042 0x82016c02d000e) (w 0x1a40368efb02da 0xb40d280e300c2 0x12ac084801f11ae 0x1fc0b78031121e))) (q (q (w 0x4e00180130032 0x6626284310001 0x23406b82d90c55 0x12c254883b041e) (w 0x20644cb8d4b0bf6 0x2bc4181830d0fce 0x197400088d71c5e 0xc00980190162)) (q (w 0x441d80ab1076 0x67c4458c308033 0x7e2d38bd50166 0x6840e58a730af1) (w 0x7c18a82bf00ba 0x14fc2fd8be50b4e 0x10cc1f98d4b1032 0xa7c251803305f2)))) (q (q (q (w 0x39c1058023121e 0xe9c56789530cba 0x251c00984c50002 0x6446b814102de) (w 0x391c4bd401f8006 0x25cc4cb836112ba 0x4fc3a4874b0d7a 0xbe41e480ff01de)) (q (w 0x1974255830d0766 0x197414340238442 0x5245ea402d8442 0xce06480dd1df6) (w 0x15602e83b70755 0x74c70a83351df5 0x169c05b8049034a 0xb429f80550066))) (q (q (w 0x23dc4a380231032 0x12ac084820b002e 0x4251822102de 0x8e4c481788003) (w 0x1aec1ef8b4f184d 0x12ac09f813b16a6 0x30540318b52805b 0x1dc45a940238046)) (q (w 0x36841b08b630dce 0xe8c5be802d0046 0x197426a84ab0752 0x402080030442) (w 0x7c00b8031121e 0x4c4a388f70032 0xd2000c0250006 0x41fd4003819a))))))) (q (q (q (q (q (q (w 0x28c18880a68027 0x20ec01880788033 0xfdc009401f923e 0x301c38d86c5086a) (w 0x276465a89d912fa 0xe841e240238b22 0x1e642388012805b 0x164465380230d8a)) (q (w 0x2b2009c203005a 0xddc0a580d90152 0x142c15683db083a 0x1bc424184850f3a) (w 0x27644b089e70af6 0x1f410187b30f72 0x34c00940238002 0x15ec2388c028027))) (q (q (w 0x1d3c4be896113ce 0x80c2c880130e96 0x166c49540138002 0x25f44ec879d055a) (w 0x29aa019c00112c2 0x12140194035874a 0x1e84019c57b0de2 0x10d412b80450dda)) (q (w 0x1c5c38d89d9196a 0x34c101802d006a 0x4e412b80448083 0x1c5c02086e7184a) (w 0x34c01680350e36 0x279c01940418406 0x4c020874b0e9e 0x21c07c88190046)))) (q (q (q (w 0x80c48f89471092 0x7c46b8031121e 0x2f52009c02701fa 0x134c49640198032) (w 0x448f89550026 0x6c23386d88027 0x33fc2bd82c1017e 0x1b9c3cc872b02f6)) (q (w 0x251c28f81290056 0x21640b78f03038a 0x9e42b5401b921e 0xd1c62083770632) (w 0x13c50184071412 0x13ac2ad86a30946 0x4c00d892d0096 0x9c07e85ad0062))) (q (q (w 0x448f8955003e 0x53406c803c8027 0x81c2b0818906c6 0x20ec04880030176) (w 0xd8c06c82f4803f 0x8e41d800302a6 0x1d442a2879900a5 0x46c645851f1492)) (q (w 0x1ec25580e90106 0xfd4032402b83fa 0x4435640338a8a 0x4619480f31a7a) (w 0x1c1c3c286351575 0x4410d86b5099a 0x2f438c876719d2 0x7f403d84ab012a))))) (q (q (q (q (w 0x8c6d140118066 0xac0088819041a 0x2124496801f10b2 0x251c2d6802701fa) (w 0x20ec048800311ae 0xba4009803b121e 0x46000883b12aa 0x1e144be80391675)) (q (w 0x5141fc828b099a 0x11a00fc4ab0b22 0x17944bf86750886 0x7c05e8de48047) (w 0x2d8c07780ff19e2 0x36f42a282030282 0x2400c401f8956 0x31ac10480f500e6))) (q (q (w 0x3a429f801f1032 0x21241018b631b7a 0x12ac0a08955128e 0xc448782dd10b2) (w 0x9c07e88d70026 0x2552004c0010022 0x82c000804b0676 0x2164004892d0ac6)) (q (w 0x19ac018890f05ba 0x235c008895501fa 0x1a004c0010026 0x1b2003c0df0772) (w 0x247a008c02100ba 0x244aa80df18e2 0x408340138002 0xfa00cc0091076)))) (q (q (q (w 0x4004895501be 0x1a4c30f82a6803f 0x25541dd80df1686 0x4dc5d1853f0002) (w 0x5bc781808913ae 0x7c00280d90022 0xc448780df000e 0x64009800912aa)) (q (w 0x30ec4a040058002 0x44aa891f000a 0x1e6436d841c800f 0x239c0a7857b07e6) (w 0x312c5b281fd0a7e 0x3b4007828110b2 0x20ec001809104ce 0xec23184c500b6))) (q (q (w 0x144a08607000e 0x1e5a001c00112aa 0x72004c7a10086 0x3d422b8819073e) (w 0x17dc69984010016 0x242c084830c56 0x15d40b78509128e 0x3fc07482dd10b2)) (q (w 0x5042628b6301de 0x181c23182030956 0x402589551282 0x15cc5bf80a70136) (w 0xb7442c89550c0e 0x118c2558dbd0a7e 0x235c00380030062 0x400289411092)))))) (q (q (q (q (q (w 0x1460489408007 0x4001892d12aa 0x255415289408007 0x4002800301be) (w 0x93c0264003804a 0x286a002c003074a 0x19c432f800782fe 0x25f44f385e5180e)) (q (w 0xc343a5874f166e 0xc0fe82e51c1a 0x129c02f80568013 0xd40698006801f) (w 0x80c678823f18e6 0x1e84375874f0282 0x9448740078dda 0x319c00140118062))) (q (q (w 0xa40038b408027 0x24b2003c04b0006 0x66001804b0052 0x20ea000c00112a9) (w 0x20ec52080011452 0xa00cc019123e 0x129c02b401d8d8e 0x22f404c401f811a)) (q (w 0x27644b487131326 0x743a4874b12ea 0x12ac2c882550516 0x372010c0110006) (w 0x272013c06f08ba 0x9844e287a110ee 0x4400184ab0af6 0x18440b8800a8053)))) (q (q (q (w 0xae1cf86ad16ca 0xbc4c98e6319d1 0x37e44ba89d90e1a 0x1d243a5874d0e32) (w 0xac5c183c9090e 0x181c01485410a8a 0x81417280211282 0x6c400f8819061a)) (q (w 0x88447b8939128e 0x12c00880031076 0xcc011809e8043 0x88403d82e5000a) (w 0x8e001801103fa 0x12c25383f1183d 0xafc18983ae8053 0x181c014c0290606))) (q (q (w 0x23410680231282 0x7f400280091032 0x23dc4a3802110b2 0x20ec11080711272) (w 0x24b400c804b0022 0xa22010c00111ae 0xd14388823100ce 0x15ec4e287a119d2)) (q (w 0xe7c38b86990a7e 0x251c3718013005a 0xb94186860711ee 0x12ac00f8819040a) (w 0x4400189390442 0xac1a440138096 0x15146fc8e7519d2 0x15ec2cd83df0a82))))) (q (q (q (q (w 0x25f44b089e70572 0x1d2c3a7897513b2 0x81417280130e92 0x23dc4a3801f1032) (w 0x17444a086070442 0x12c00180111272 0x23410680288027 0x7f400280091032)) (q (w 0x2504303801310b2 0x251c41d80210ba2 0x884038893911ee 0x446b892d0032) (w 0x1602580110006 0xae467c805f05d5 0x120c3c0878d033e 0x20642c088e3006e))) (q (q (w 0x164284853f01d2 0x6c6de8b63000e 0x140b782030282 0x6426282210956) (w 0x24b449c88f7128e 0xc008800111ae 0x172002c04b0062 0x1e0528027193e)) (q (w 0x11bc0cf815f062d 0xeec0078209001a 0x94414740098006 0x1c344c98cb5180e) (w 0x1d2c3a689d912fa 0x2064035830d003a 0x23dc4a389410012 0x5c040883b05ca)))) (q (q (q (w 0x4400182211272 0x82400340098096 0x3bc6a24007801e 0x264c65a87710af6) (w 0x1d3c4ec86e913ce 0x206400e874b0e9a 0x18440058441000e 0x251c004860716ca)) (q (w 0x5c040883b11ee 0x441dd80511272 0x2772003c04b0006 0x312c075853f07e6) (w 0x1c2e889410956 0x20ec00d80170776 0x24e449680050102 0xc00080190442))) (q (q (w 0x1602580310022 0x2064035830d0029 0x954174883b0cce 0x30ec42c89410ba2) (w 0x13ac49c84d30d46 0x1446b804b0006 0x9dc44440078002 0x325c03a8301055e)) (q (w 0x1427580010ab6 0x3a003c0070006 0x206410b856300e6 0xb7442c810105f2) (w 0x247c174883b0282 0x7b4008800311ae 0x940008005000e 0x0)))))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  intro h28 h30 h32 h44 h46 h58 h59 h64 h79 h100 h116 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2749552 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3895,(R u1 Z5 1),(R u1 Z5 1)⟩,Z795,(R u100 Z1797 100),Z2826⟩,⟨⟨Z179,Z4008,Z179,Z179⟩,Z996,Z2009,Z3211⟩,⟨⟨Z475,Z4102,Z475,Z475⟩,Z1180,(R u100 Z2266 100),Z3491⟩,⟨Z599,(R u21 Z1458 21),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3715⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3921,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R u1 Z849 1) 21),(R (R u100 Z1869 100) u116 116),(R u120 Z2895 120)⟩,⟨⟨Z286,Z4028,Z286,Z286⟩,(R Z1038 u116 116),(R u120 Z2053 120),Z3296⟩,⟨⟨Z500,Z4131,Z500,Z500⟩,(R u57 Z1239 57),Z2359,Z3546⟩,⟨(R u79 Z647 79),(R u32 Z1554 32),Z2560,Z3764⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3942,(R u1 Z91 1),(R u1 Z91 1)⟩,Z923,Z1905,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z369,Z4048,Z369,Z369⟩,(R u21 Z1079 21),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3331⟩,⟨⟨Z522,(R Z4151 u60 60),Z522,Z522⟩,Z1341,Z2383,Z3591⟩,⟨Z715,(R u32 (R (R Z1627 u28 28) u30 30) 32),(R Z2619 u59 59),Z3800⟩⟩,⟨⟨⟨Z146,Z3983,Z146,Z146⟩,Z959,Z1957,(R u57 Z3112 57)⟩,⟨⟨Z429,Z4083,Z429,Z429⟩,(R u21 Z1131 21),(R (R Z2222 u105 105) u123 123),Z3424⟩,⟨(R u79 Z551 79),(R (R Z1393 u89 89) u123 123),(R u79 Z2417 79),Z3651⟩,⟨(R u79 Z767 79),(R Z1734 u36 36),(R u101 (R u85 Z2742 85) 101),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3901,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u79 Z805 79),(R u100 Z1801 100),(R u120 Z2838 120)⟩,⟨⟨(R u100 Z183 100),Z4014,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1010 u28 28),(R (R Z2034 u36 36) u56 56),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z479,Z4117,Z479,Z479⟩,(R u32 Z1193 32),Z2272,Z3508⟩,⟨Z612,(R u85 Z1481 85),Z2484,Z3721⟩⟩,⟨⟨⟨Z61,Z3926,Z61,Z61⟩,Z894,(R u37 Z1879 37),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z291,Z4033,Z291,Z291⟩,(R u21 Z1046 21),(R u120 Z2057 120),(R u120 Z3304 120)⟩,⟨⟨Z504,Z4135,Z504,Z504⟩,(R u57 Z1251 57),Z2367,Z3563⟩,⟨(R u79 Z656 79),(R u32 Z1562 32),(R Z2567 u58 58),Z3778⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3947,(R u1 Z104 1),(R u1 Z104 1)⟩,Z930,(R u37 Z1911 37),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z392,Z4054,Z392,Z392⟩,(R u85 Z1103 85),(R (R Z2191 u44 44) u59 59),Z3339⟩,⟨⟨(R Z534 u15 15),(R Z4157 u60 60),(R Z534 u15 15),(R Z534 u15 15)⟩,(R (R Z1364 u28 28) u59 59),Z2390,Z3614⟩,⟨Z720,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3820⟩⟩,⟨⟨⟨Z155,Z3989,Z155,Z155⟩,Z970,(R u37 Z1961 37),Z3129⟩,⟨⟨Z459,Z4087,Z459,Z459⟩,(R u21 Z1143 21),Z2253,Z3434⟩,⟨(R u79 Z557 79),Z1428,(R u79 Z2424 79),Z3666⟩,⟨(R u79 Z772 79),(R u100 Z1751 100),(R Z2776 u56 56),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3908,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u79 Z812 79),(R u100 Z1846 100),Z2849⟩,⟨⟨(R u100 Z187 100),Z4018,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1015 u28 28),(R u120 Z2045 120),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z489,Z4122,Z489,Z489⟩,Z1214,(R u37 Z2291 37),Z3515⟩,⟨Z616,Z1536,(R u57 Z2490 57),Z3752⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3931,(R u65 Z65 65),(R u65 Z65 65)⟩,Z899,(R u101 Z1891 101),(R u57 Z2923 57)⟩,⟨⟨(R Z298 u69 69),Z4039,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1062 85),(R u57 Z2076 57),Z3318⟩,⟨⟨Z509,Z4140,Z509,Z509⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2371,Z3569⟩,⟨Z671,(R u79 Z1591 79),Z2600,Z3784⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3952,(R u65 Z118 65),(R u65 Z118 65)⟩,Z943,(R u101 Z1933 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z402,Z4058,Z402,Z402⟩,(R u85 Z1107 85),(R Z2196 u59 59),Z3352⟩,⟨⟨Z542,Z4161,Z542,Z542⟩,Z1372,(R Z2408 u15 15),Z3619⟩,⟨(R u79 Z753 79),(R u37 (R u1 Z1672 1) 37),Z2651,Z3830⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3996,(R Z165 u36 36),(R Z165 u36 36)⟩,Z982,(R u37 Z1972 37),(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64)⟩,⟨⟨Z465,Z4091,Z465,Z465⟩,(R u85 Z1158 85),(R u100 Z2257 100),Z3445⟩,⟨Z576,Z1435,(R u79 Z2428 79),Z3690⟩,⟨(R u79 Z776 79),Z1763,(R u120 Z2792 120),Z3878⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3915 u60 60),Z35,Z35⟩,Z821,(R (R u100 Z1865 100) u116 116),(R u120 Z2887 120)⟩,⟨⟨Z262,Z4024,Z262,Z262⟩,Z1021,(R u120 (R u100 Z2049 100) 120),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z496,Z4126,Z496,Z496⟩,(R u120 Z1221 120),(R u101 Z2317 101),Z3522⟩,⟨(R (R Z640 u5 5) u15 15),(R Z1548 u96 96),Z2548,Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3935,(R u65 Z71 65),(R u65 Z71 65)⟩,Z906,(R u101 Z1896 101),(R u57 Z2927 57)⟩,⟨⟨(R u79 Z344 79),Z4043,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1073 85),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3323⟩,⟨⟨Z515,(R Z4145 u60 60),Z515,Z515⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2378,Z3575⟩,⟨Z698,Z1597,Z2613,Z3791⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3958 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,Z953,(R u101 Z1938 101),(R u122 Z3094 122)⟩,⟨⟨Z406,Z4063,Z406,Z406⟩,(R u85 Z1112 85),(R Z2218 u105 105),Z3380⟩,⟨Z546,(R Z1388 u89 89),Z2413,Z3639⟩,⟨(R u79 Z761 79),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2716 21) 37),Z3841⟩⟩,⟨⟨⟨Z175,Z4000,Z175,Z175⟩,Z988,(R u101 Z1995 101),(R u122 Z3197 122)⟩,⟨⟨Z471,(R Z4098 u60 60),Z471,Z471⟩,(R u85 Z1168 85),Z2262,Z3452⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1442 u96 96),(R (R Z2457 u44 44) u46 46),Z3708⟩,⟨(R u32 Z791 32),Z1785,Z2804,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3896,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u32 Z796 32),(R u100 Z1798 100),(R Z2829 u56 56)⟩,⟨⟨(R u100 Z180 100),(R Z4011 u60 60),(R u100 Z180 100),(R u100 Z180 100)⟩,Z1001,Z2011,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z476,Z4114,Z476,Z476⟩,Z1182,(R u100 Z2267 100),Z3495⟩,⟨Z601,(R u21 Z1461 21),Z2476,Z3716⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3922,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 (R u65 Z862 65) 85),(R (R u100 Z1870 100) u116 116),(R u120 Z2900 120)⟩,⟨⟨Z287,Z4029,Z287,Z287⟩,(R Z1039 u116 116),(R u120 (R u100 Z2054 100) 120),(R u120 Z3298 120)⟩,⟨⟨Z501,Z4132,Z501,Z501⟩,(R u57 Z1242 57),Z2362,Z3547⟩,⟨(R u79 Z648 79),(R u32 Z1557 32),(R Z2562 u58 58),Z3773⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3943,(R u1 Z92 1),(R u1 Z92 1)⟩,Z925,(R u37 Z1906 37),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z371,Z4049,Z371,Z371⟩,(R u21 Z1080 21),(R Z2165 u105 105),Z3333⟩,⟨⟨Z528,Z4152,Z528,Z528⟩,Z1352,Z2385,Z3596⟩,⟨Z717,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R Z2620 u59 59),Z3810⟩⟩,⟨⟨⟨Z149,Z3984,Z149,Z149⟩,Z967,Z1958,(R u57 Z3117 57)⟩,⟨⟨(R u65 Z434 65),Z4084,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1133 21),Z2250,Z3427⟩,⟨Z554,Z1422,(R u79 Z2418 79),Z3661⟩,⟨(R u79 Z768 79),(R Z1735 u36 36),Z2753,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3902,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u79 Z807 79),Z1809,(R u120 Z2839 120)⟩,⟨⟨Z184,Z4015,Z184,Z184⟩,(R Z1011 u28 28),(R u100 Z2042 100),(R Z3237 u59 59)⟩,⟨⟨Z480,Z4118,Z480,Z480⟩,(R u32 Z1196 32),Z2276,Z3509⟩,⟨Z613,(R u85 Z1487 85),Z2485,Z3722⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3927,(R u65 Z62 65),(R u65 Z62 65)⟩,Z896,(R u37 (R Z1888 u5 5) 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z293,Z4034,Z293,Z293⟩,(R u21 Z1052 21),(R u57 Z2067 57),(R u120 Z3307 120)⟩,⟨⟨Z505,Z4136,Z505,Z505⟩,Z1256,Z2368,Z3564⟩,⟨(R u79 Z657 79),Z1566,(R (R Z2590 u113 113) u116 116),Z3780⟩⟩,⟨⟨⟨Z113,Z3948,Z113,Z113⟩,Z934,(R u37 Z1912 37),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z395,Z4055,Z395,Z395⟩,(R u85 Z1104 85),(R (R Z2193 u44 44) u59 59),Z3340⟩,⟨⟨(R Z538 u15 15),Z4158,(R Z538 u15 15),(R Z538 u15 15)⟩,(R (R Z1365 u28 28) u59 59),Z2394,Z3615⟩,⟨Z721,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R Z2643 u113 113) u116 116),Z3823⟩⟩,⟨⟨⟨Z158,Z3991,Z158,Z158⟩,Z971,(R u37 Z1969 37),Z3158⟩,⟨⟨Z460,Z4088,Z460,Z460⟩,(R u21 Z1144 21),(R u100 Z2254 100),Z3437⟩,⟨Z558,Z1429,Z2425,Z3668⟩,⟨(R u79 Z773 79),(R u100 Z1753 100),(R Z2777 u56 56),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3909,(R u65 Z31 65),(R u65 Z31 65)⟩,Z814,(R u100 Z1848 100),Z2850⟩,⟨⟨Z247,Z4020,Z247,Z247⟩,Z1017,Z2046,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z491,Z4123,Z491,Z491⟩,(R u120 Z1215 120),(R Z2299 u46 46),Z3517⟩,⟨Z617,Z1543,Z2511,Z3755⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3932,(R u65 Z68 65),(R u65 Z68 65)⟩,Z901,(R u101 Z1892 101),(R u57 Z2924 57)⟩,⟨⟨(R u79 Z331 79),Z4040,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1064 85),(R u57 Z2080 57),Z3319⟩,⟨⟨Z510,Z4141,Z510,Z510⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2373,Z3570⟩,⟨(R (R Z694 u30 30) u46 46),Z1592,Z2601,Z3786⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3953,(R u65 Z126 65),(R u65 Z126 65)⟩,Z944,(R u101 Z1934 101),(R u122 Z2998 122)⟩,⟨⟨Z403,Z4059,Z403,Z403⟩,(R u85 Z1108 85),Z2201,Z3359⟩,⟨⟨(R u79 Z543 79),(R Z4165 u60 60),(R u79 Z543 79),(R u79 Z543 79)⟩,Z1373,Z2409,Z3620⟩,⟨(R u79 Z755 79),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2672 u36 36) u56 56) u60 60),Z3833⟩⟩,⟨⟨⟨Z172,Z3997,Z172,Z172⟩,Z983,(R u101 Z1985 101),(R (R (R Z3183 u30 30) u46 46) u58 58)⟩,⟨⟨Z466,Z4092,Z466,Z466⟩,(R u85 Z1159 85),(R u100 Z2258 100),Z3446⟩,⟨(R Z586 u28 28),Z1436,Z2429,Z3691⟩,⟨Z777,Z1765,(R u120 Z2793 120),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3916,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 (R u1 Z836 1) 21),(R u100 Z1866 100),(R u120 Z2888 120)⟩,⟨⟨(R Z270 u5 5),Z4025,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1023,(R u100 Z2050 100),(R u120 Z3292 120)⟩,⟨⟨Z497,Z4127,Z497,Z497⟩,(R u120 Z1224 120),(R (R Z2325 u105 105) u125 125),Z3524⟩,⟨(R (R Z642 u5 5) u15 15),(R Z1549 u96 96),Z2553,Z3760⟩⟩,⟨⟨⟨Z87,(R Z3937 u60 60),Z87,Z87⟩,Z920,(R u101 Z1898 101),(R u57 Z2928 57)⟩,⟨⟨(R Z349 u69 69),Z4044,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 (R Z1075 u69 69) 85),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3325⟩,⟨⟨Z516,Z4146,Z516,Z516⟩,(R u122 Z1332 122),Z2380,Z3577⟩,⟨Z704,(R u79 Z1598 79),(R Z2615 u59 59),Z3792⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3959,(R u65 Z130 65),(R u65 Z130 65)⟩,Z954,(R u101 Z1939 101),(R (R Z3103 u116 116) u123 123)⟩,⟨⟨(R u1 Z408 1),Z4064,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1128,(R (R Z2219 u105 105) u123 123),Z3399⟩,⟨Z547,(R (R Z1389 u89 89) u123 123),Z2414,Z3641⟩,⟨(R u79 Z764 79),Z1712,(R u37 (R u21 Z2719 21) 37),Z3854⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4002,(R u100 Z176 100),(R u100 Z176 100)⟩,Z989,(R u101 Z1996 101),(R u122 Z3201 122)⟩,⟨⟨Z472,Z4099,Z472,Z472⟩,(R u85 Z1169 85),(R u100 Z2263 100),Z3454⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1443 u96 96),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3710⟩,⟨Z792,(R Z1787 u36 36),Z2806,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3899,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u32 Z797 32),(R u100 Z1799 100),(R Z2830 u56 56)⟩,⟨⟨Z181,(R Z4012 u60 60),Z181,Z181⟩,Z1002,Z2020,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z477,Z4115,Z477,Z477⟩,(R u32 Z1187 32),Z2268,Z3500⟩,⟨Z605,(R Z1470 u30 30),Z2482,Z3718⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3923,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R u65 Z868 65) 85),(R u37 Z1873 37),(R u120 Z2905 120)⟩,⟨⟨Z288,(R Z4031 u60 60),Z288,Z288⟩,(R Z1040 u116 116),(R u100 Z2055 100),(R u120 Z3301 120)⟩,⟨⟨Z502,Z4133,Z502,Z502⟩,(R u57 Z1245 57),Z2365,Z3550⟩,⟨Z651,(R u32 Z1558 32),(R Z2563 u58 58),Z3775⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3944,(R u1 Z102 1),(R u1 Z102 1)⟩,Z926,(R u37 Z1908 37),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z372,Z4051,Z372,Z372⟩,(R u21 Z1083 21),Z2170,Z3334⟩,⟨⟨Z532,Z4153,Z532,Z532⟩,Z1358,Z2387,Z3610⟩,⟨Z718,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z2639,Z3816⟩⟩,⟨⟨⟨Z152,Z3985,Z152,Z152⟩,Z968,(R u37 Z1959 37),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z443 65),Z4085,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1140 21),(R u100 Z2251 100),Z3432⟩,⟨(R u79 Z555 79),Z1423,Z2420,Z3663⟩,⟨(R u79 Z770 79),(R u100 Z1749 100),Z2770,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3905,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u79 Z808 79),Z1811,(R u120 Z2840 120)⟩,⟨⟨(R u100 Z185 100),Z4016,(R u100 Z185 100),(R u100 Z185 100)⟩,(R Z1013 u28 28),(R u120 (R u100 Z2043 100) 120),Z3247⟩,⟨⟨Z486,Z4119,Z486,Z486⟩,(R u32 Z1199 32),(R u37 Z2287 37),Z3510⟩,⟨Z614,(R (R Z1496 u89 89) u125 125),Z2486,Z3724⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3929,(R u65 Z63 65),(R u65 Z63 65)⟩,Z897,(R u101 Z1889 101),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R Z296 u69 69),Z4036,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 (R Z1059 u5 5) 21),(R u57 Z2070 57),(R Z3313 u96 96)⟩,⟨⟨Z506,(R Z4138 u60 60),Z506,Z506⟩,Z1288,Z2369,Z3566⟩,⟨(R u79 Z660 79),Z1571,Z2594,Z3782⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3950,(R u65 Z116 65),(R u65 Z116 65)⟩,Z936,(R u37 Z1915 37),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z400,Z4056,Z400,Z400⟩,(R u85 Z1105 85),(R (R Z2194 u44 44) u59 59),Z3341⟩,⟨⟨(R u79 Z539 79),Z4159,(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R Z1366 u28 28) u59 59),Z2399,Z3616⟩,⟨Z723,Z1659,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3824⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3992,(R Z163 u36 36),(R Z163 u36 36)⟩,Z972,(R u37 Z1970 37),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z462,Z4089,Z462,Z462⟩,(R u85 Z1156 85),Z2255,Z3439⟩,⟨Z562,Z1430,(R u79 Z2426 79),Z3670⟩,⟨(R u79 Z774 79),(R u100 Z1754 100),(R u120 Z2790 120),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3910,(R u65 Z32 65),(R u65 Z32 65)⟩,Z816,(R u100 Z1849 100),Z2852⟩,⟨⟨Z258,Z4021,Z258,Z258⟩,Z1018,(R u120 Z2047 120),(R Z3261 u125 125)⟩,⟨⟨Z492,Z4124,Z492,Z492⟩,(R u120 Z1218 120),(R u101 Z2304 101),Z3519⟩,⟨Z618,Z1546,Z2541,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3933,(R u65 Z69 65),(R u65 Z69 65)⟩,Z903,(R u101 Z1894 101),(R u57 Z2925 57)⟩,⟨⟨(R u79 Z334 79),Z4041,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1066 85),(R u57 Z2083 57),Z3321⟩,⟨⟨Z511,Z4142,Z511,Z511⟩,(R (R Z1312 u28 28) u58 58),Z2375,Z3572⟩,⟨(R (R Z695 u30 30) u46 46),(R u79 Z1595 79),Z2604,Z3787⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3954,(R u65 Z127 65),(R u65 Z127 65)⟩,Z945,(R u101 Z1936 101),(R u122 Z3090 122)⟩,⟨⟨Z404,Z4060,Z404,Z404⟩,(R u85 Z1109 85),Z2214,Z3372⟩,⟨⟨(R u79 Z544 79),(R Z4166 u60 60),(R u79 Z544 79),(R u79 Z544 79)⟩,Z1375,Z2411,Z3632⟩,⟨(R u79 Z756 79),(R u37 (R u1 Z1678 1) 37),(R (R (R Z2673 u36 36) u56 56) u60 60),Z3835⟩⟩,⟨⟨⟨Z173,Z3998,Z173,Z173⟩,Z984,(R u101 Z1986 101),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64)⟩,⟨⟨Z469,Z4093,Z469,Z469⟩,(R u85 Z1166 85),Z2259,Z3447⟩,⟨(R (R Z588 u28 28) u44 44),Z1440,Z2435,Z3696⟩,⟨(R u32 Z789 32),Z1782,(R u120 Z2794 120),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3918,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 (R u1 Z842 1) 21),(R (R u100 Z1867 100) u116 116),(R u120 Z2893 120)⟩,⟨⟨Z284,Z4026,Z284,Z284⟩,Z1032,(R u120 Z2051 120),Z3293⟩,⟨⟨Z498,Z4128,Z498,Z498⟩,(R u120 Z1227 120),Z2356,Z3525⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1552 u96 96),Z2554,Z3762⟩⟩,⟨⟨⟨Z88,Z3938,Z88,Z88⟩,Z921,(R u101 Z1901 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z353,Z4045,Z353,Z353⟩,Z1076,(R (R Z2141 u44 44) u58 58),Z3327⟩,⟨⟨Z520,Z4147,Z520,Z520⟩,(R u122 Z1334 122),Z2381,Z3578⟩,⟨Z705,(R u79 Z1599 79),(R Z2616 u59 59),Z3794⟩⟩,⟨⟨⟨Z139,Z3960,Z139,Z139⟩,Z956,(R u101 Z1940 101),(R u57 Z3106 57)⟩,⟨⟨(R u1 Z417 1),Z4081,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1129,(R (R Z2220 u105 105) u123 123),Z3410⟩,⟨Z548,(R (R Z1390 u89 89) u123 123),(R u79 Z2415 79),Z3644⟩,⟨(R u79 Z765 79),Z1729,(R u37 (R u21 Z2720 21) 37),Z3861⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4004,(R u100 Z177 100),(R u100 Z177 100)⟩,Z990,(R u101 Z1997 101),(R u122 Z3202 122)⟩,⟨⟨Z473,Z4100,Z473,Z473⟩,(R u85 Z1170 85),(R u100 Z2264 100),Z3456⟩,⟨Z593,(R Z1446 u96 96),(R (R Z2459 u46 46) u64 64),Z3712⟩,⟨(R u32 Z793 32),(R Z1788 u36 36),Z2823,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3900,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u79 Z804 79),(R u100 Z1800 100),(R u120 Z2837 120)⟩,⟨⟨(R u100 Z182 100),Z4013,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1008,Z2026,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z478,Z4116,Z478,Z478⟩,(R u32 Z1190 32),(R u100 Z2269 100),Z3505⟩,⟨Z607,(R u85 Z1475 85),Z2483,Z3719⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3924,(R u1 Z45 1),(R u1 Z45 1)⟩,Z883,(R u37 Z1875 37),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z289,Z4032,Z289,Z289⟩,(R Z1041 u116 116),(R u120 (R u100 Z2056 100) 120),Z3302⟩,⟨⟨Z503,Z4134,Z503,Z503⟩,(R u57 Z1248 57),Z2366,Z3557⟩,⟨Z654,(R u32 Z1560 32),(R Z2565 u58 58),Z3776⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3945,(R u1 Z103 1),(R u1 Z103 1)⟩,Z928,(R u37 Z1909 37),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z378,Z4052,Z378,Z378⟩,(R u21 Z1086 21),Z2188,Z3337⟩,⟨⟨(R Z533 u15 15),(R Z4156 u60 60),(R Z533 u15 15),(R Z533 u15 15)⟩,(R (R Z1363 u28 28) u59 59),Z2388,Z3613⟩,⟨Z719,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3817⟩⟩,⟨⟨⟨Z153,Z3986,Z153,Z153⟩,Z969,(R u37 Z1960 37),(R u57 Z3124 57)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4086,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u21 Z1142 21),Z2252,Z3433⟩,⟨(R u79 Z556 79),Z1424,(R u79 Z2421 79),Z3665⟩,⟨(R u79 Z771 79),(R u100 Z1750 100),Z2771,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3907,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u79 Z810 79),Z1817,(R u120 Z2841 120)⟩,⟨⟨(R u100 Z186 100),Z4017,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1014 u28 28),(R u100 Z2044 100),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z488,(R Z4121 u60 60),Z488,Z488⟩,(R Z1205 u56 56),(R u37 Z2290 37),Z3512⟩,⟨Z615,Z1532,Z2487,Z3735⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3930,(R u65 Z64 65),(R u65 Z64 65)⟩,Z898,(R u101 Z1890 101),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R Z297 u69 69),Z4037,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1060 85),(R u57 Z2074 57),Z3317⟩,⟨⟨Z508,Z4139,Z508,Z508⟩,(R (R Z1309 u28 28) u30 30),Z2370,Z3568⟩,⟨(R Z669 u69 69),(R Z1579 u15 15),Z2598,Z3783⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3951,(R u65 Z117 65),(R u65 Z117 65)⟩,Z941,(R u101 Z1932 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z401,Z4057,Z401,Z401⟩,(R u85 Z1106 85),(R (R Z2195 u44 44) u59 59),Z3351⟩,⟨⟨Z541,Z4160,Z541,Z541⟩,(R Z1367 u59 59),(R Z2406 u15 15),Z3618⟩,⟨(R u79 Z751 79),(R u37 (R u1 Z1666 1) 37),(R (R Z2645 u116 116) u123 123),Z3825⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3995,(R Z164 u36 36),(R Z164 u36 36)⟩,Z980,(R u37 Z1971 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z463,Z4090,Z463,Z463⟩,(R u85 Z1157 85),Z2256,Z3443⟩,⟨Z565,Z1434,(R u79 Z2427 79),Z3689⟩,⟨(R u79 Z775 79),Z1756,(R u120 Z2791 120),Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3911,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z818,(R u100 Z1853 100),Z2858⟩,⟨⟨Z261,Z4023,Z261,Z261⟩,Z1020,(R u100 Z2048 100),(R Z3262 u123 123)⟩,⟨⟨Z495,Z4125,Z495,Z495⟩,Z1220,(R u101 Z2311 101),Z3521⟩,⟨(R (R Z639 u5 5) u15 15),(R Z1547 u96 96),Z2547,Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3934,(R u65 Z70 65),(R u65 Z70 65)⟩,Z904,(R u101 Z1895 101),(R u57 Z2926 57)⟩,⟨⟨(R u79 Z335 79),Z4042,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1068 85),Z2117,Z3322⟩,⟨⟨Z512,Z4143,Z512,Z512⟩,(R (R Z1313 u30 30) u58 58),Z2376,Z3574⟩,⟨(R (R Z697 u30 30) u46 46),(R u79 Z1596 79),Z2610,Z3789⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3956,(R u65 Z128 65),(R u65 Z128 65)⟩,Z946,(R u101 Z1937 101),(R u122 Z3091 122)⟩,⟨⟨Z405,(R Z4062 u60 60),Z405,Z405⟩,(R u85 Z1110 85),(R (R Z2217 u105 105) u123 123),Z3378⟩,⟨⟨(R u79 Z545 79),Z4167,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1384,(R u79 Z2412 79),Z3635⟩,⟨(R u79 Z760 79),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2710 21) 37),Z3837⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3999,(R u100 Z174 100),(R u100 Z174 100)⟩,Z985,(R u101 Z1987 101),(R u122 Z3196 122)⟩,⟨⟨Z470,(R Z4097 u60 60),Z470,Z470⟩,(R u85 Z1167 85),(R u100 Z2260 100),Z3449⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1441 u96 96),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3707⟩,⟨Z790,Z1784,(R u120 Z2795 120),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3920,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 (R u1 Z847 1) 21),(R (R u100 Z1868 100) u116 116),(R u120 Z2894 120)⟩,⟨⟨Z285,Z4027,Z285,Z285⟩,(R Z1037 u116 116),Z2052,(R u120 Z3295 120)⟩,⟨⟨Z499,(R Z4130 u60 60),Z499,Z499⟩,(R Z1229 u96 96),Z2358,Z3545⟩,⟨(R u79 Z645 79),Z1553,Z2557,Z3763⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3939,(R u1 Z90 1),(R u1 Z90 1)⟩,Z922,(R u101 (R Z1904 u69 69) 101),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z365,(R Z4047 u60 60),Z365,Z365⟩,(R u21 Z1077 21),(R (R Z2142 u46 46) u58 58),Z3328⟩,⟨⟨Z521,Z4149,Z521,Z521⟩,(R Z1335 u89 89),Z2382,Z3579⟩,⟨Z706,(R Z1601 u96 96),(R Z2618 u59 59),Z3799⟩⟩,⟨⟨⟨Z141,Z3982,Z141,Z141⟩,Z957,(R u101 Z1941 101),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z421 1),Z4082,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1130 21),(R Z2221 u123 123),Z3412⟩,⟨(R u79 Z550 79),(R (R Z1391 u89 89) u123 123),Z2416,Z3645⟩,⟨(R u79 Z766 79),Z1732,(R u101 (R u85 Z2736 85) 101),Z3866⟩⟩,⟨⟨⟨Z178,Z4007,Z178,Z178⟩,Z992,(R u101 Z1998 101),(R Z3208 u125 125)⟩,⟨⟨Z474,Z4101,Z474,Z474⟩,(R u85 Z1171 85),Z2265,Z3458⟩,⟨Z597,Z1447,(R (R Z2460 u44 44) u64 64),Z3713⟩,⟨(R u32 Z794 32),(R u100 Z1796 100),Z2824,Z3886⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
