import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s2754284 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 7084410014100092207262) (lf 3326251) (lf 9518817198302440767492)) (node (lf 3691241495) (lf 16040714439) (lf 3539303) (lf 3691241495)) (node (lf 56628540153895) (lf 69825364451415) (lf 12080021539) (lf 56628540153895)) (node (lf 11437260579116744491030) (lf 811091) (lf 589891) (lf 11437260579116744491030))) (node (node (lf 4764803079) (lf 1728707) (lf 3244349) (lf 4764803079)) (node (lf 120407194837147) (lf 6107603027) (lf 3416479) (lf 120407194837147)) (node (lf 1925307) (lf 140202699579599) (lf 589864) (lf 1925307)) (node (lf 9224227824150620029082) (lf 17114816699) (lf 15033172040) (lf 9224227824150620029082))) (node (node (lf 4899282953) (lf 56630687948871) (lf 3457353) (lf 4899282953)) (node (lf 4362346527) (lf 1540282755446358086) (lf 10469310492) (lf 4362346527)) (node (lf 16040583343) (lf 1603336999258325028) (lf 117659824472116) (lf 16040583343)) (node (lf 106115557073053) (lf 3162371) (lf 14362116182) (lf 106115557073053))) (node (node (lf 1812127763) (lf 5436448837) (lf 3473751) (lf 1812127763)) (node (lf 303139) (lf 16980336797) (lf 98966650126366) (lf 303139)) (node (lf 3959857203) (lf 68726792429613) (lf 12214648886) (lf 3959857203)) (node (lf 34638576148511) (lf 3473689) (lf 17046683748) (lf 34638576148511)))) (node (node (node (lf 1597575) (lf 4362592305) (lf 3309873) (lf 1597575)) (node (lf 5838921751) (lf 53331750412361) (lf 3211631) (lf 5838921751)) (node (lf 26940786663461) (lf 123710025195735) (lf 14227767331) (lf 26940786663461)) (node (lf 12953510069) (lf 2056403) (lf 14362001475) (lf 12953510069))) (node (node (lf 10134560903) (lf 55531042054213) (lf 3473729) (lf 10134560903)) (node (lf 846764701413228684) (lf 6107586579) (lf 100065222246416) (lf 846764701413228684)) (node (lf 7315267629) (lf 8265145767599913156766) (lf 819240) (lf 7315267629)) (node (lf 68723570860085) (lf 139105000063164) (lf 1925192) (lf 68723570860085))) (node (node (lf 95118293049477) (lf 113263053914246) (lf 3195211) (lf 95118293049477)) (node (lf 6509830173) (lf 122060220809414) (lf 13087506460) (lf 6509830173)) (node (lf 26941189333009) (lf 1612345298024710182) (lf 12080472116) (lf 26941189333009)) (node (lf 139100905971885) (lf 3252619) (lf 138552827412566) (lf 139100905971885))) (node (node (lf 696339) (lf 1679557) (lf 3440993) (lf 696339)) (node (lf 1351717) (lf 16980385997) (lf 13087522846) (lf 1351717)) (node (lf 12282405043) (lf 15906480301) (lf 12885450816) (lf 12282405043)) (node (lf 69823216672799) (lf 3490079) (lf 17046683750) (lf 69823216672799)))) (node (node (node (lf 4630585349) (lf 12953559217) (lf 3522869) (lf 4630585349)) (node (lf 118209782210711) (lf 15101206735) (lf 3342703) (lf 118209782210711)) (node (lf 1333091880732508168) (lf 140202833862871) (lf 835619) (lf 1333091880732508168)) (node (lf 12886393012) (lf 2056315) (lf 1597540) (lf 12886393012))) (node (node (lf 1122313) (lf 97926090784102505085681668) (lf 3178821) (lf 1122313)) (node (lf 105014032031895) (lf 14698602707) (lf 116557896908816) (lf 105014032031895)) (node (lf 8707709976289488437388) (lf 1585320401457250336) (lf 16912449576) (lf 8707709976289488437388)) (node (lf 68723570810925) (lf 140204511707358) (lf 123159530176596) (lf 68723570810925))) (node (node (lf 113811198713999) (lf 1477224663142137864) (lf 3211601) (lf 113811198713999)) (node (lf 88521357631633) (lf 999917328870719638) (lf 123155772080156) (lf 88521357631633)) (node (lf 11215908654132681342992) (lf 909419) (lf 105565330604086) (lf 11215908654132681342992)) (node (lf 9298023808194401697948) (lf 3416479) (lf 15033262176) (lf 9298023808194401697948))) (node (node (lf 434181) (lf 5436465223) (lf 3391845) (lf 434181)) (node (lf 55528088969221) (lf 14295867549) (lf 123155906297886) (lf 55528088969221)) (node (lf 1387141674136125476) (lf 13503584176538449985582) (lf 117660629778496) (lf 1387141674136125476)) (node (lf 106115691307167) (lf 3424553) (lf 139654889193596) (lf 106115691307167)))) (node (node (node (lf 9463472261) (lf 680003) (lf 3506487) (lf 9463472261)) (node (lf 32437673631771) (lf 14027432081) (lf 3252619) (lf 32437673631771)) (node (lf 1433773) (lf 140202833862815) (lf 12214255656) (lf 1433773)) (node (lf 94905178124558541550665754) (lf 8255135803) (lf 16913031292) (lf 94905178124558541550665754))) (node (node (lf 4899020805) (lf 56630151028807) (lf 3342663) (lf 4899020805)) (node (lf 1318945) (lf 186922681647172) (lf 138548129792016) (lf 1318945)) (node (lf 4228243495) (lf 6913040483) (lf 12080144436) (lf 4228243495)) (node (lf 103916399665309) (lf 8523849825) (lf 15772319828) (lf 103916399665309))) (node (node (lf 7674638256168252850312) (lf 12175328519692063703106) (lf 3473749) (lf 7674638256168252850312)) (node (lf 123708011454623) (lf 16980386011) (lf 15771861020) (lf 123708011454623)) (node (lf 12953460881) (lf 1925347) (lf 116560447045686) (lf 12953460881)) (node (lf 35738356244535) (lf 3383707) (lf 835684) (lf 35738356244535))) (node (node (lf 1237015) (lf 14027448519) (lf 3359079) (lf 1237015)) (node (lf 1368103) (lf 1135026967093543068) (lf 15771877406) (lf 1368103)) (node (lf 1396149973036711974) (lf 1958097) (lf 12885778496) (lf 1396149973036711974)) (node (lf 140200551866527) (lf 3162411) (lf 140200551866527) (lf 140200551866527))))) (node (node (node (node (lf 1106053) (lf 9371810785588751548590) (lf 3178801) (lf 1106053)) (node (lf 5838725143) (lf 13893165199) (lf 3178861) (lf 5838725143)) (node (lf 56627600613383) (lf 52232909938719) (lf 12214255651) (lf 56627600613383)) (node (lf 12819292339) (lf 811059) (lf 1597512) (lf 12819292339))) (node (node (lf 2617434119) (lf 1859779) (lf 3277119) (lf 2617434119)) (node (lf 1286173) (lf 5704933395) (lf 3383707) (lf 1286173)) (node (lf 128655344124076) (lf 122609976598687) (lf 14227767336) (lf 128655344124076)) (node (lf 1548349) (lf 2072701) (lf 819272) (lf 1548349))) (node (node (lf 86321394720901) (lf 56630687883271) (lf 3490121) (lf 86321394720901)) (node (lf 6509830175) (lf 1540282755446358038) (lf 98966515908636) (lf 6509830175)) (node (lf 8781505959783715618958) (lf 1612349146651181126) (lf 123157382692916) (lf 8781505959783715618958)) (node (lf 139101174472877) (lf 3187075) (lf 14362132566) (lf 139101174472877))) (node (node (lf 945853788618670227) (lf 7315529805) (lf 3490135) (lf 945853788618670227)) (node (lf 319523) (lf 15101239501) (lf 100066161770526) (lf 319523)) (node (lf 3557187603) (lf 13429788191944845393964) (lf 15772074038) (lf 3557187603)) (node (lf 69823216705591) (lf 3490073) (lf 876646) (lf 69823216705591)))) (node (node (node (lf 1597587) (lf 11806208975238779502624) (lf 3375413) (lf 1597587)) (node (lf 47832447049751) (lf 53331750395977) (lf 3244399) (lf 47832447049751)) (node (lf 22542605918217) (lf 140202833862875) (lf 14362001443) (lf 22542605918217)) (node (lf 1499317) (lf 2056371) (lf 14362894422) (lf 1499317))) (node (node (lf 13355786375) (lf 55530236715013) (lf 3506497) (lf 13355786375)) (node (lf 1302559) (lf 14430150867) (lf 105562780467216) (lf 1302559)) (node (lf 7315234853) (lf 1843297) (lf 835624) (lf 7315234853)) (node (lf 68723839311925) (lf 2089087) (lf 16912449608) (lf 68723839311925))) (node (node (lf 87420906365063) (lf 40136939708425) (lf 3244363) (lf 87420906365063)) (node (lf 4362346513) (lf 122060220809366) (lf 10469572636) (lf 4362346513)) (node (lf 35737416605737) (lf 1612349146650951718) (lf 15772057652) (lf 35737416605737)) (node (lf 139100905971869) (lf 3293443) (lf 139652339056726) (lf 139100905971869))) (node (node (lf 237573) (lf 1941709) (lf 3473761) (lf 237573)) (node (lf 29140078370853) (lf 15101173917) (lf 10603790366) (lf 29140078370853)) (node (lf 12550840499) (lf 1957999) (lf 13087801408) (lf 12550840499)) (node (lf 96114251527134608856825886) (lf 3178789) (lf 16913358972) (lf 96114251527134608856825886)))) (node (node (node (lf 303109) (lf 869299194305052832) (lf 3359031) (lf 303109)) (node (lf 819742003734659206) (lf 123709085573265) (lf 3482023) (lf 819742003734659206)) (node (lf 1333091880732491784) (lf 123710025162911) (lf 16912449571) (lf 1333091880732491784)) (node (lf 4228358203) (lf 8389615707) (lf 835651) (lf 4228358203))) (node (node (lf 2751537159) (lf 112163408068740) (lf 3227973) (lf 2751537159)) (node (lf 8191075032088930599054) (lf 14430134419) (lf 117657408552976) (lf 8191075032088930599054)) (node (lf 3288719399) (lf 15101321425) (lf 17046683688) (lf 3288719399)) (node (lf 95509714816837451367415836) (lf 140204511707326) (lf 14227898452) (lf 95509714816837451367415836))) (node (node (lf 7674566190327676371080) (lf 745549) (lf 3342673) (lf 7674566190327676371080)) (node (lf 106113677910173) (lf 6376087635) (lf 10469802012) (lf 106113677910173)) (node (lf 11879702673) (lf 876643) (lf 12214362166) (lf 11879702673)) (node (lf 9298023808194401632412) (lf 3482023) (lf 15772418144) (lf 9298023808194401632412))) (node (node (lf 696325) (lf 6376005711) (lf 3457381) (lf 696325)) (node (lf 88253503491431971867082756) (lf 16980287645) (lf 10604019742) (lf 88253503491431971867082756)) (node (lf 103366241173668) (lf 17114718415) (lf 123158187999296) (lf 103366241173668)) (node (lf 140200686117039) (lf 3457321) (lf 140200686117039) (lf 140200686117039)))) (node (node (node (lf 13221568645) (lf 811075) (lf 3522871) (lf 13221568645)) (node (lf 10404368998033204142098) (lf 15101206673) (lf 3449251) (lf 10404368998033204142098)) (node (lf 1532077) (lf 140202699612375) (lf 12885426216) (lf 1532077)) (node (lf 12819341499) (lf 17114833147) (lf 17046683715) (lf 12819341499))) (node (node (lf 2751602697) (lf 56630687899719) (lf 3375433) (lf 2751602697)) (node (lf 2214846493) (lf 14295908548) (lf 139647641436176) (lf 2214846493)) (node (lf 7449468967) (lf 15705333954) (lf 13087703092) (lf 7449468967)) (node (lf 139100906021045) (lf 8523849793) (lf 138552693194836) (lf 139100906021045))) (node (node (lf 7674638256168252833928) (lf 1695949) (lf 3539285) (lf 7674638256168252833928)) (node (lf 106113677893777) (lf 15101288605) (lf 138548935098396) (lf 106113677893777)) (node (lf 864788446912544912) (lf 2056427) (lf 117659958689846) (lf 864788446912544912)) (node (lf 35738356211759) (lf 3375385) (lf 876644) (lf 35738356211759))) (node (node (lf 3691175955) (lf 14966989007) (lf 3408231) (lf 3691175955)) (node (lf 30239724216359) (lf 1826911) (lf 138549069316126) (lf 30239724216359)) (node (lf 1396149973036711958) (lf 1958065) (lf 15772155968) (lf 1396149973036711958)) (node (lf 140200551833775) (lf 3244331) (lf 140200551833775) (lf 140200551833775))))) (node (node (node (node (lf 1204357) (lf 1581121) (lf 3211569) (lf 1204357)) (node (lf 3691175943) (lf 16040845519) (lf 3244397) (lf 3691175943)) (node (lf 56628540203047) (lf 52232641437727) (lf 12885426211) (lf 56628540203047)) (node (lf 12819292311) (lf 679987) (lf 14227767363) (lf 12819292311))) (node (node (lf 4764917767) (lf 1613893) (lf 3375425) (lf 4764917767)) (node (lf 4093878299) (lf 6107619411) (lf 9664004112) (lf 4093878299)) (node (lf 3288703013) (lf 140202699579551) (lf 14362001448) (lf 3288703013)) (node (lf 35738222026781) (lf 8389500989) (lf 835656) (lf 35738222026781))) (node (node (lf 95118293082253) (lf 98530627489893313900199942) (lf 3539273) (lf 95118293082253)) (node (lf 2214830097) (lf 1540278906820018198) (lf 100066027552796) (lf 2214830097)) (node (lf 1450033) (lf 1612349146651181094) (lf 12080414772) (lf 1450033)) (node (lf 139101174472861) (lf 3195139) (lf 14362173526) (lf 139101174472861))) (node (node (lf 237587) (lf 7315497029) (lf 3539287) (lf 237587)) (node (lf 417827) (lf 16980386005) (lf 105563719991326) (lf 417827)) (node (lf 3959873587) (lf 16980484301) (lf 138550679928886) (lf 3959873587)) (node (lf 34638307647519) (lf 3522841) (lf 1925222) (lf 34638307647519)))) (node (node (node (lf 106662426886276) (lf 12953575613) (lf 3391797) (lf 106662426886276)) (node (lf 118208171532435) (lf 53331750363153) (lf 3285391) (lf 118208171532435)) (node (lf 1333091880732508196) (lf 123710025195679) (lf 15033172003) (lf 1333091880732508196)) (node (lf 1581239) (lf 1728691) (lf 15033983072) (lf 1581239))) (node (node (lf 13355835527) (lf 55531042086981) (lf 3522881) (lf 13355835527)) (node (lf 86441664369572614550798358) (lf 14698586323) (lf 13087408144) (lf 86441664369572614550798358)) (node (lf 7315365933) (lf 6510338129) (lf 876584) (lf 7315365933)) (node (lf 35738221912093) (lf 8523735103) (lf 17046683720) (lf 35738221912093))) (node (node (lf 96217938927759) (lf 1477220814650114056) (lf 3293515) (lf 96217938927759)) (node (lf 6509830161) (lf 118211594469526) (lf 116558702215196) (lf 6509830161)) (node (lf 35737416572945) (lf 1925227) (lf 138550545711156) (lf 35737416572945)) (node (lf 139100905906333) (lf 3326211) (lf 15033204832) (lf 139100905906333))) (node (node (lf 434205) (lf 1679501) (lf 3514795) (lf 434205)) (node (lf 55528357437477) (lf 16980385949) (lf 116558836432926) (lf 55528357437477)) (node (lf 12148170899) (lf 69826438291535) (lf 12885491776) (lf 12148170899)) (node (lf 106115691405471) (lf 3375401) (lf 17046683755) (lf 106115691405471)))) (node (node (node (lf 565253) (lf 565315) (lf 3408183) (lf 565253)) (node (lf 270359) (lf 14027448465) (lf 3391859) (lf 270359)) (node (lf 483375) (lf 140202833862863) (lf 17046683683) (lf 483375)) (node (lf 4094124083) (lf 8389615675) (lf 1597542) (lf 4094124083))) (node (node (lf 4899020807) (lf 1630279) (lf 3293509) (lf 4899020807)) (node (lf 8191210140627843104910) (lf 8043744303020015894674) (lf 123154966773776) (lf 8191210140627843104910)) (node (lf 4228259887) (lf 15101321377) (lf 100067638165556) (lf 4228259887)) (node (lf 106115557187741) (lf 140204511576254) (lf 14227914836) (lf 106115557187741))) (node (node (lf 7674638247921714299016) (lf 745551) (lf 3375445) (lf 7674638247921714299016)) (node (lf 123705863954589) (lf 1827035) (lf 10469818396) (lf 123705863954589)) (node (lf 12953460909) (lf 1941739) (lf 13087719478) (lf 12953460909)) (node (lf 9298023808193998979228) (lf 3514795) (lf 138553498501216) (lf 9298023808193998979228))) (node (node (lf 696373) (lf 7449731143) (lf 3506533) (lf 696373)) (node (lf 11544076420) (lf 16980222109) (lf 10604036126) (lf 11544076420)) (node (lf 1499191) (lf 17114718383) (lf 12885721152) (lf 1499191)) (node (lf 140200686117023) (lf 3506473) (lf 140200686117023) (lf 140200686117023)))) (node (node (node (lf 13221798021) (lf 1614019) (lf 3391803) (lf 13221798021)) (node (lf 87421711769747) (lf 1728595) (lf 3187075) (lf 87421711769747)) (node (lf 1925293) (lf 122610245099679) (lf 548904) (lf 1925293)) (node (lf 12819325107) (lf 16980599003) (lf 14227767368) (lf 12819325107))) (node (node (lf 4899086345) (lf 47833655336967) (lf 3408201) (lf 4899086345)) (node (lf 35736342749213) (lf 1761367) (lf 86871887822876) (lf 35736342749213)) (node (lf 7449600047) (lf 1603340847750594628) (lf 12080185396) (lf 7449600047)) (node (lf 139100906021021) (lf 8523620417) (lf 139652204838996) (lf 139100906021021))) (node (node (lf 188435) (lf 1794255) (lf 3359063) (lf 188435)) (node (lf 123705863938193) (lf 16980336853) (lf 139648446742556) (lf 123705863938193)) (node (lf 1466419) (lf 1941613) (lf 123157516910646) (lf 1466419)) (node (lf 35738356211743) (lf 3408153) (lf 1925220) (lf 35738356211743))) (node (node (lf 5838659603) (lf 16040730831) (lf 3457383) (lf 5838659603)) (node (lf 56628003282983) (lf 69825498701911) (lf 139648580960286) (lf 56628003282983)) (node (lf 1396146124410372118) (lf 1712305) (lf 138551351017536) (lf 1396146124410372118)) (node (lf 140200551833759) (lf 3260715) (lf 140200551833759) (lf 140200551833759))))) (node (node (node (node (lf 1597573) (lf 35738356162593) (lf 3244337) (lf 1597573)) (node (lf 5838659591) (lf 1712209) (lf 3342701) (lf 5838659591)) (node (lf 56628540137479) (lf 69825364418591) (lf 589859) (lf 56628540137479)) (node (lf 855784546461073558) (lf 1666398938913718322) (lf 14228676692) (lf 855784546461073558))) (node (node (lf 4765048839) (lf 55530505183301) (lf 3440961) (lf 4765048839)) (node (lf 10537361549) (lf 5839151123) (lf 98965710602256) (lf 10537361549)) (node (lf 4094042157) (lf 140202699514015) (lf 15033172008) (lf 4094042157)) (node (lf 68723839311931) (lf 16980484285) (lf 876616) (lf 68723839311931))) (node (node (lf 112710479126669) (lf 98531217821735768159698950) (lf 3162443) (lf 112710479126669)) (node (lf 4362346525) (lf 1540282755446259734) (lf 105563585773596) (lf 4362346525)) (node (lf 35737416622121) (lf 13208364209366475784230) (lf 12080431156) (lf 35737416622121)) (node (lf 103915996946589) (lf 3227907) (lf 15772336214) (lf 103915996946589))) (node (node (lf 434195) (lf 1712333) (lf 3318163) (lf 434195)) (node (lf 811043) (lf 15101239453) (lf 10603749406) (lf 811043)) (node (lf 3691405331) (lf 16980484269) (lf 139650191573046) (lf 3691405331)) (node (lf 69823216672815) (lf 3244315) (lf 16912449638) (lf 69823216672815)))) (node (node (node (lf 73733) (lf 12953575585) (lf 3473717) (lf 73733)) (node (lf 118208171532423) (lf 12396644407632502292496) (lf 3309935) (lf 118208171532423)) (node (lf 1333088032240467976) (lf 123710025162959) (lf 819235) (lf 1333088032240467976)) (node (lf 1581237) (lf 137454121795762) (lf 819267) (lf 1581237))) (node (node (lf 13355901063) (lf 55531042021381) (lf 3547567) (lf 13355901063)) (node (lf 105014166282391) (lf 14295916691) (lf 9664266256) (lf 105014166282391)) (node (lf 12685025453) (lf 6510223393) (lf 1925160) (lf 12685025453)) (node (lf 68723839311901) (lf 140203773386943) (lf 117661971955796) (lf 68723839311901))) (node (node (lf 113810124972175) (lf 1477224663142154248) (lf 3342667) (lf 113810124972175)) (node (lf 6510092321) (lf 122060220711062) (lf 117658213859356) (lf 6510092321)) (node (lf 11215841098488869093392) (lf 893035) (lf 139650057355316) (lf 11215841098488869093392)) (node (lf 7084401006900703232156) (lf 3350935) (lf 15033221216) (lf 7084401006900703232156))) (node (node (lf 696349) (lf 1695823) (lf 3375461) (lf 696349)) (node (lf 55528894308389) (lf 16980287693) (lf 117658348077086) (lf 55528894308389)) (node (lf 1482805) (lf 69826438291503) (lf 116561118134336) (lf 1482805)) (node (lf 140200686117051) (lf 3408169) (lf 17047576702) (lf 140200686117051)))) (node (node (node (lf 4630814725) (lf 581699) (lf 3473719) (lf 4630814725)) (node (lf 153933775552520) (lf 15101206733) (lf 3539315) (lf 153933775552520)) (node (lf 10994736881380318609442) (lf 123710025097375) (lf 12080021544) (lf 10994736881380318609442)) (node (lf 8254906427) (lf 8523833403) (lf 1925187) (lf 8254906427))) (node (node (lf 2751537157) (lf 47834058006599) (lf 3211591) (lf 2751537157)) (node (lf 8191210140627843072142) (lf 1744981) (lf 9664512016) (lf 8191210140627843072142)) (node (lf 7449485359) (lf 123709957996704) (lf 105565196386356) (lf 7449485359)) (node (lf 139101174472891) (lf 140203706269886) (lf 14227955796) (lf 139101174472891))) (node (node (lf 7674638256168252850316) (lf 876623) (lf 3391829) (lf 7674638256168252850316)) (node (lf 123705863954577) (lf 15101288661) (lf 10469859356) (lf 123705863954577)) (node (lf 11879686289) (lf 1958123) (lf 12214403126) (lf 11879686289)) (node (lf 1564735) (lf 3547567) (lf 139653010145376) (lf 1564735))) (node (node (lf 5704687645) (lf 7449862223) (lf 3539301) (lf 5704687645)) (node (lf 12080947332) (lf 1135030266031079580) (lf 10604077086) (lf 12080947332)) (node (lf 34638307581975) (lf 1958125) (lf 12885737536) (lf 34638307581975)) (node (lf 140200551866551) (lf 3522857) (lf 140200551866551) (lf 140200551866551)))) (node (node (node (lf 1105927) (lf 1630403) (lf 3522875) (lf 1105927)) (node (lf 102815008792731) (lf 5839167571) (lf 3219847) (lf 102815008792731)) (node (lf 1925295) (lf 140202699612319) (lf 1597480) (lf 1925295)) (node (lf 12819325083) (lf 17114816731) (lf 14362001480) (lf 12819325083))) (node (node (lf 40134926016521) (lf 56629748359175) (lf 3424585) (lf 40134926016521)) (node (lf 2214846481) (lf 52232641470535) (lf 10469269532) (lf 2214846481)) (node (lf 12819243183) (lf 1603340847750594596) (lf 116560312827956) (lf 12819243183)) (node (lf 139101174472885) (lf 8389402689) (lf 123159664394326) (lf 139101174472885))) (node (node (lf 679955) (lf 1053962173398220994) (lf 3408215) (lf 679955)) (node (lf 123708011454621) (lf 14698586269) (lf 10603528222) (lf 123708011454621)) (node (lf 3691421747) (lf 68726792429645) (lf 12214632502) (lf 3691421747)) (node (lf 69823350956087) (lf 3424537) (lf 16912449636) (lf 69823350956087))) (node (node (lf 2080563207) (lf 14966972615) (lf 3506535) (lf 2080563207)) (node (lf 30239321546759) (lf 53332690001951) (lf 327715) (lf 30239321546759)) (node (lf 1396149973036613654) (lf 130857723101360) (lf 139650862661696) (lf 1396149973036613654)) (node (lf 140200551768223) (lf 3309867) (lf 140200551768223) (lf 140200551768223))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb0a2f9c23b0581 0x7cc09145f5853e 0x128423841ef83de 0xf6422e82c683e7) (w 0xbfc2fbc09707b6 0x17ee17f82c68bf3 0x11722fec3210591 0x17fe21d845d8946)) (q (w 0x10641a4838302f9 0x118c1e983d508fa 0x8ec08082c708c2 0xf56251841287a7) (w 0xe241d8460187b6 0xc5c186825e8c07 0x18161c282c2861b 0x181e045815f02f5))) (q (q (w 0x13ea2fdc0830bf5 0x18262ea857d01b2 0x7b60f681f10245 0x11820f8c3390685) (w 0x115a305c47d0926 0xc4c165460d8942 0x18461cd83a88c1f 0x1132309c41302f1)) (q (w 0x45c12c83ff08ce 0x45c1e784008c2b 0x1036250840c8803 0xb3a0fbc1f70245) (w 0x128c23c46178626 0x45a30dc46f0c33 0x13a400643ff87fe 0x18760ef817889d3)))) (q (q (q (w 0x187e1f8849b084d 0x11a421fc49b087d 0x188e1cd83b08c43 0xfec312c499078d) (w 0x72409146278002 0xfc624d83f08c53 0x112a0ddc1bb0c51 0x189612c80010c4a)) (q (w 0x10f2314c15f02e1 0x5e2315c4570942 0x734091462d82be 0x3bc1a041bd837a) (w 0x2cc0cf82028c5f 0xf3c1e6419f816e 0xae41c0833c8407 0xf361e8845708e2))) (q (q (w 0x11b423143cf887a 0xe3a22bc41907a3 0x8a42b6439d873a 0xe7c19444718aea) (w 0x18ce1d081228c63 0x17e231ac45702f9 0x11b422145f98106 0xf9231bc3f50887)) (q (w 0x8a415c43e587ae 0x18ee03784c28c73 0xf1e1e483c70001 0x25a1e4c3d90c25) (w 0x10412643d98076 0x14f411485448c27 0x100620084908c7b 0x18fe2af82290aad))))) (q (q (q (q (w 0x190626080410995 0x4441fbc3d707ed 0xf5c20d4643888a 0xf5e1eb84108837) (w 0x45a208c627022d 0x112c12c43fb87f6 0x71c0dc81228897 0x189e0f9843c8373)) (q (w 0xfba322c06f0995 0xef429b464783e6 0x110624984408c93 0x1d431d464b87c2) (w 0x193e0ae81728c9b 0x1946020803d0949 0x131a329c08102fd 0x25a32ac0cf0192))) (q (q (w 0x18341ee46578c02 0xf0c1e080008cb3 0xf0e0c6857c8783 0xfca32dc1e90ca5) (w 0x19761f083f38926 0x15f231ac6350589 0xd6c319465f877a 0x198604280968c67)) (q (w 0xf7a2fcc0c30bf1 0x7740bf43df8936 0x198e1cd83b28937 0x19962b8818d0ab5) (w 0x16f2333c08309c5 0x10404b4669877a 0x19b6077810e8cd7 0x15a325c64b012d)))) (q (q (q (w 0x10426f466f82ae 0x104336467189d6 0x128e25183ec8ce7 0xaac16544138826) (w 0x60422b82c48ceb 0x74408d81d48303 0x44431b824c83a3 0xaea0eac0410452)) (q (w 0x195c32944578556 0x19de0ef86378102 0xd0a33cc0410221 0x131233dc2c50702) (w 0x13402c467d80de 0x18ae31582508cff 0x1a0615883090591 0x1a0e020803b095d))) (q (q (w 0x6d60da81c10245 0x932342c3190769 0xe041a446278c4e 0x17fe2ff824c8d0f) (w 0xe0c236847f0691 0x606162818108c6 0x14ec2a5830d09c1 0x118e249847c861b)) (q (w 0xcda23ec291066d 0xc3c19b46898626 0x128c23c468b8522 0x11ce249847288f3) (w 0x20d0c09f0341 0xc4416742038406 0xfe01f82508927 0xd120fbc1fb03ed)))))) (q (q (q (q (q (w 0xc4416541fb8672 0x10b6217842c8947 0x1a3611d83390691 0x6de0e181b70245) (w 0x70e2b281af0989 0xedc1da83750c65 0x179c0d784d48d1f 0x16ac0d784ca8d23)) (q (w 0x48c0fc83b48d27 0x8a42ef46958c66 0x87c12446978b56 0x88e111833a843f) (w 0x8ca124c2210569 0xd3c1b14233843a 0x91610b8244856b 0x3ca123c217048d))) (q (q (w 0xd441b840f381c2 0x8c610a82308677 0x19da1b1c08b0935 0xf2c00043718182) (w 0x61e280008797 0x45a1e2c3f9022d 0x10740cc411787fa 0x66620f819887f3)) (q (w 0x9621fec44704b1 0x113412c441d8892 0x9662278258883f 0xe1a223c495070d) (w 0x12841fc4387892e 0x111e250844687f3 0xfa21f1c46d07c5 0x10bc0cc43e988da)))) (q (q (q (w 0xf1624e83c48333 0x21fec49d07f9 0x127c20e4001893e 0x10be24c8432883b) (w 0x10d208bc48d022d 0x119c1e5443388ce 0x107e233841e8797 0x32110c2210019)) (q (w 0x147c006421d843a 0x11262c8800c886b 0x32226c5830019 0x15ac006444f8b0e) (w 0x11b62cc800c88cf 0x32246c58b0019 0x165400644958aaa 0x12662c6800c892f))) (q (q (w 0x3224ec53b0019 0x1324006449f895a 0x2e005825e801b 0x97a003c00704bd) (w 0x22c0bd40098012 0x106c0bd425f83ba 0xc2c18a80088943 0x4a41328614895b)) (q (w 0x132619f8341069e 0x147e29e823b0a8d 0x188c1da81410401 0x8f41e3453b8736) (w 0x155616182c7054e 0x15ae2f082290b59 0x160e27581dd0aad 0x8c22c3c0790599))))) (q (q (q (q (w 0xa8431244318862 0x40c208458b8546 0xe6c1da458d81fa 0x165603d83c68b23) (w 0x7ea030c0610135 0x5ac0d0409b8202 0x25c0bb81108343 0x3c40b2841082ef)) (q (w 0x18a2ccc10f02f2 0x2740b682b3011a 0xfdc1f2817680c7 0x1a40428202811b) (w 0x5ea04ec09700e6 0x5ea0b6c07b02ce 0x20404b4177870a 0x189608083488c2b))) (q (q (w 0x1941e546778672 0x2400584668d33 0x8a4128469b800e 0x7d4109469d8082) (w 0xcc03f80968d3f 0x1656042859480ff 0x1a860398069078d 0x64c0f581170845)) (q (w 0x86410a82b8822f 0x108e1b3861083d7 0x1a7a351c06f098d 0x120c15a469f81a6) (w 0x100a1fec34f07fa 0xad2201c151078a 0xbcc26e42b58252 0x85c10a86128d4b)))) (q (q (q (w 0x1aa61a9833e8d4f 0x1aae07180e1021d 0x1ab61af822d0799 0x1abe27283250afd) (w 0x7ea358c0250691 0x1ac2099c1370266 0xbcc2b740238046 0x1ace19284fa8d63)) (q (w 0x5e2131c2630569 0x101c0a881350c9e 0x49408480f1078e 0x1acc2f8410981d2) (w 0x193e19c833c880f 0x1252359c041021d 0x1ad600380090016 0x5f4042807b0001))) (q (q (w 0x100c0a88165080a 0x1ade0fe84fa880b 0x1aa235cc041049d 0xa3412846a9869e) (w 0x198601986608d77 0x134a35ec013021d 0x15ec34d46bf80de 0xd3c1a9833c8d37)) (q (w 0x1b06040817c86a7 0x1b0e15d826905ed 0x108a362c3730c45 0x9ac30841c98392) (w 0x2cc053805684d7 0x12c0048323052a 0xa5402b404b811e 0x55410940a7809e))))))) (q (q (q (q (q (q (w 0x2ce0fa80d30d1e 0x34e0a3814b07fd 0x1a3a0aac2a10571 0x11e408846c783de) (w 0xf8422082508d93 0x1b36115824c8d97 0x4041a08647021d 0x40408746cf8672)) (q (w 0x195e32b817e8da3 0xae2369c1e307fd 0xf6c30683d502ee 0xd2236ac09707ba) (w 0x40419c809b04ea 0x59c0f2841084eb 0x204360817f02ca 0x434094833e8daf))) (q (q (w 0xfdc0f986d701da 0x1b5e240847b0836 0x79419d80ed0801 0x5fc04d810f02ca) (w 0xf5430c83f30d82 0x40404083db07c2 0x1b6611a82ce8803 0x180432d46db80f2)) (q (w 0x1b4a36ec081012e 0x52407885990796 0x106c1fb8111021e 0x1b4e13380568293) (w 0x8ca36fc3bd0b59 0x14370c2bb04d2 0x40436b809a8dc7 0x188c1b585a50672)))) (q (q (q (w 0x1b962c085a70a0e 0x1b7a373c00b0899 0x19c41df85ab0dca 0x1042ab8033006e) (w 0x188c0a086948dcb 0x5b2374c1c90b22 0x1ba436f46018c02 0x168c37283bf0b56)) (q (w 0x2372c0410b52 0x9d4122843700ca 0xce408086d70692 0x16ac17986410b4a) (w 0x141c0198037077e 0x602085810b4e 0xbd400380090dcd 0xc6c190806f0c82))) (q (q (w 0xefc2d586df0b52 0x155c33880010b3a 0xc9436f40018082 0x168c0c586e50002) (w 0x16aa000c0410ada 0xefc2dd4245877e 0xfcc1048110886f 0xd741e6464187c2)) (q (w 0x6ec1b383a8879b 0xbc04946718246 0x1b8c36bc2cb0592 0x1592373c2ab0dcb) (w 0x2c11046eb877e 0xbd41c780070012 0x88c0b5837305c2 0x159429d839b0c46))))) (q (q (q (q (w 0x1bc2628563077e 0x1fc35046ed8316 0x1a861de856680ff 0x62c37385590dda) (w 0xaec112824c8ddb 0x8d404b83e10882 0xaac16582c900f2 0x158c37486ea8ddf)) (q (w 0x1bae0c586ed0d42 0x1bac376c18b0aa1 0x9a400382328dd7 0xc6c19086f18576) (w 0x1a8415585630de7 0xbd435a46f58aa2 0x1a842b1831b0642 0x1bc26283bf0aca))) (q (q (w 0x62c2a886f50ab2 0x1bbc2d246b58dd6 0xedc0eb817f0202 0x23c164821f06e6) (w 0xf6c1ea81750dce 0xaac1658079012e 0xef437785ac8dd7 0x4042da46eb8dd6)) (q (w 0x25c1ed83d502fe 0x120237ac1dd0102 0x1be60bc86f78836 0xe3c1b5815d03f6) (w 0x7fc34746fb8762 0x1bfe0e381b90dfb 0x13b42dc86e9086d 0x180404b44378dea)))) (q (q (q (w 0x19a2300c595078e 0x15ba21bc6eb086e 0x421b856d0dde 0x164412244378d6a) (w 0x1ba4122466983ae 0x19a432b808109d6 0x1b7c2d485a50202 0xf942ca80968cd3)) (q (w 0x3c4076848107f6 0xa2c0aa841e8dbf 0x44434e80d30512 0xf8430683f30882) (w 0x1a7220fc22907ba 0x1b3c22282470512 0x82407681d5011a 0x2742ca843907f6))) (q (q (w 0x107c04b866100e6 0x76c0ec8229083f 0x11dc104808c8dd7 0x1b3c28846ef86a6) (w 0xdac1a346f581c2 0x10ec1db86190b26 0x85c10d86a70b36 0x77c37786f50dd6)) (q (w 0x13d21a3c22903ae 0x1bae2f385e50dd2 0x110419e82630d39 0x5e420a841703e6) (w 0x180424283fb02ca 0x8a419c86cf01e2 0xfb2131c657010a 0x4440b283c98792)))))) (q (q (q (q (q (w 0x1804076826307f6 0x21411486cf01e2 0x187c10542638cae 0x4540a381b30222) (w 0x3b4300842104c6 0x21411486cf01e2 0x1bac2f441158cae 0x1bc0b783bf022a)) (q (w 0xd1c1de86570102 0x10f430681ea8367 0x7ec12341eb8d4e 0x110c04e824d0872) (w 0x11bc23a83e50c32 0x95c1a8835308ee 0x195c04282290366 0xd020d9c1eb068e))) (q (q (w 0x38407386ab0c8e 0x18441e683dc83d7 0x135404081cb012e 0x17a403786eb0bce) (w 0x6cc08083bf077a 0x6ce334822903d6 0x1ba40eb863709e5 0xef42ef85e10b22)) (q (w 0x17620fdc5dd077e 0x6cc0fd82578202 0xe2c0e381728367 0x1bc26383b50d1e) (w 0xe2c1c686fa83f7 0x20427286ff02e6 0x3a40fd81d70cae 0x15fc2bb82230d9e)))) (q (q (q (w 0x1bc26385750af6 0x1a74310833083f7 0x1b3c36f809a868f 0x78c0f383ad0aee) (w 0xf362bc85690a0a 0xfdc0a481090221 0xdbc04d84810836 0x15dc367826301da)) (q (w 0xf3432b807b010a 0x7ec1dc857d0396 0x15d42bc85690a0a 0x15da084c06f098e) (w 0x15b423881090202 0x1ad400084370366 0x16f419284ec8213 0x77c0ee84570293))) (q (q (w 0x115c1de81488367 0x8940d986570102 0x160c19285ac8367 0x25c11a858683f7) (w 0xfd422283e30c26 0x5241558111011a 0x5d40ee820903f6 0x16b419284ea811b)) (q (w 0x87c00186e083f7 0x52415582cd04fe 0x23432b80790102 0x13ca046c1b3077a) (w 0x77c0ee85e1064a 0x17a42f286f28293 0x4041de85b50556 0x9d4200408d811a))))) (q (q (q (q (w 0x25c1ed85770c32 0x15e428286af0102 0xc8c177869a8367 0x40436e84e5063a) (w 0x6cc1dc857d0aee 0x404685750ade 0x184a046c1090d6a 0x121c12382b5079e)) (q (w 0x13da0d9c2290872 0x18da104c5ed064a 0xc94273426383ba 0x76c20f436f8b36) (w 0xf3611481eb03b2 0xfdc088814b0b31 0xa2434e84450836 0xcc21e7c22903d6))) (q (q (w 0x6cc220828b08d6 0x8a412381d50c26 0x51c32141b38872 0x6cc14483cf0d3a) (w 0x6ce32b808500f6 0xf8407883f3021d 0x2140d9809d0406 0xf3408a865700f6)) (q (w 0x8a40f5806f077e 0x456144834680f7 0xae20d9c28b0661 0x183423581b30b16) (w 0x91c309843d0882 0x1cc04e8439022a 0x3fc080822903d6 0x162a04ec16f00f6)))) (q (q (q (w 0x45614482b900e6 0x110423482510366 0xf741f083df0c1a 0x7ac03d80ff013a) (w 0x7ec104836f0452 0x94203dc2fb02de 0x1a9c0d98353022a 0x110423485a50452)) (q (w 0x40407f860d03e6 0xf741f083df01c6 0x77404080970cae 0x195a03dc2fb00f6) (w 0xc94279808104ae 0xef403d81490bc2 0x9c4200857680f7 0xf84220824d04a2))) (q (q (w 0x14143578081012e 0xc8c34d409d8af2 0x7a436a4115863a 0xbd408a84e50102) (w 0x131c04e83b90afa 0x15d42b6847100de 0x1ad4084808d00f6 0x1b241a440018002)) (q (w 0x25a03dc3390202 0x17ba046c1110cba 0x2761ab835b0762 0x14a000c18f0001) (w 0x10c00d804f04f2 0x454119869b0592 0xaac15d826905be 0x63c32a84e50956)))))))) (q (q (q (q (q (q (q (w 0x33406180cf0172 0x26c09b84048037 0x106c1fb86190222 0xcbc34e84450876) (w 0x1b3c08080f101da 0x10411480cd019e 0x15a428285770dda 0x15b42b780cf0af2)) (q (w 0x63c00d80cf0aea 0xd6411140018002 0x14e03c817e8037 0xeca084c3bf0b91) (w 0x15c208ac37503fe 0xeca084c0010212 0x6ec0fc861106ee 0x98c27781150ce2))) (q (q (w 0xe6c0c5855b0202 0x33c2e385c30212 0x42b8859f0082 0x4241de85ca8213) (w 0x13ba000c0010ae2 0x104c08741098102 0x60c78000826f 0x1aea0a4c439048d)) (q (w 0xd7c19e41b3807a 0x122419d41d5844e 0x16400c80568413 0x15e18d82c88033) (w 0x126a02cc12b01e5 0xdac1a240f38102 0x91e140821e8447 0xd7419e42578762)))) (q (q (q (w 0x11402d42898672 0xcbe34385f28517 0xd1e1ae828706fd 0x155403e80870405) (w 0xd0a1afc44b04b2 0xd221b7c2c70c16 0x186433d43cd8c16 0x22416243cf88ba)) (q (w 0xec05f861487bf 0xfd61ba83b6817f 0x10061b98315076d 0x101610d82170c49) (w 0xeda209c319076d 0x119220fc373064e 0xe6c08a44218942 0xa4e1498336886f))) (q (q (w 0x9fe165827f0599 0xb2a134c2690575 0xdcc1db42cd8642 0x11ae1b583428873) (w 0x11c623f84430c25 0xbe164802f0595 0x10ec30c84050b25 0xba202c041049a)) (q (w 0xf404b44758556 0x121e1c4802e890b 0xdfa24dc41b0cb5 0xac401744a1827e) (w 0x139e0d581708957 0x16e14c804700b5 0x154c10a82170809 0xb22202c51d0b02))))) (q (q (q (q (w 0xac416544f7843e 0x15560a6820a8aa7 0x1b122bcc3110761 0x2c2274587862a) (w 0x164e2dc8009000e 0x6e40d0c1f90341 0x55c0a981230c66 0x8ec085824c8b33)) (q (w 0x72c263410b8d1a 0x17b60fb86628b37 0xf54044860502f5 0xac402b45f388ba) (w 0x38407284e680af 0x1a3430582c689cf 0xefc28646018476 0x10411d85f88c3f))) (q (q (w 0x38407186b28c43 0x190e11483408c6f 0x191e176806f097d 0x191e32382e50a11) (w 0x197608780410a0d 0x2240be841707e6 0x13fc07080e501c6 0x19c60c586698a06)) (q (w 0x191c28684ff0002 0x145411a84928a1b 0x5f430e834900f2 0x39407183d50c32) (w 0xfb432e40e581ce 0x384071851101ca 0x141427f818b0a06 0x63c282861f031e)))) (q (q (q (w 0x142a070c50d0a26 0xeda070c0e10ce2 0x139c28040e38446 0x63428240e581c2) (w 0x13fa072c40d01ca 0x19a2073c5070c6e 0xfbc07340e581ca 0x1d428040e581ca)) (q (w 0xbcc25f40e781c2 0x1424070850100da 0x386072851301ce 0xaea072c375036d) (w 0x141c02081eb044a 0x39c28482ab0a1e 0x386070850b09fe 0xd22073c29b0d11))) (q (q (w 0xaac16641b78db2 0x12e068804a83d7 0x18ba111c2af0dc5 0x1ac34c42af8672) (w 0x8c20842cd81c2 0x5c409a819300ba 0xf5c316817d021a 0x4040af841b07ee)) (q (w 0x49c0b8413581c2 0xfdc1eb8135021a 0x432093c10102be 0x404099813d0792) (w 0x1741e541358136 0xd040be80150046 0xfbc1f681f307aa 0xce40ba840502be)))))) (q (q (q (q (q (w 0x56070810101de 0x5d4202800f024d 0xe4c15183868047 0x99415a83cb0462) (w 0xcfc26480110496 0x8401184770682 0x120c00a810f021a 0x10141ff83c50866)) (q (w 0x4041a4827502ea 0x3bc0af81350672 0x46070809b06a2 0x1761cc82a9070d) (w 0xe54118858b070d 0x99422583fd085e 0xa84218412781c2 0xe6402e83870782))) (q (q (w 0x9940948011024e 0x11dc1a0833f0496 0x9d40ba84050046 0x84086809b06a2) (w 0xce40808349021e 0x18ac15c402181c2 0x15fc37484e48047 0x15ec17d82fd05fe)) (q (w 0x49e00d838e80bb 0x15b402e808907a5 0x146c2a885770002 0x4f617685730316) (w 0x1104239810b0681 0x18e422a84590c32 0x1a8a085c339053e 0x15ca118c56f027a)))) (q (q (q (w 0x1bb2125c00105ca 0x195402e85f70112 0x8ec09e82e50ae6 0x1042bb82310496) (w 0xd1a02ec51b0ada 0x44c127833f028a 0x4f61f9844108e6 0x64e0c9819502f1)) (q (w 0x76134801d0465 0xce40cac23b0685 0x8ce11d82c48463 0xa6014802b059d) (w 0xae04183030585 0x92e04180c1012d 0xf02132c0e10b19 0x3842c542a381c2))) (q (q (w 0x80e07082028553 0xf2a15ac0e1078d 0x3841ff42c581c2 0xe1e07083fa868f) (w 0x34a1c9c0e10789 0x38420140d381c2 0x1fe070807e8733 0x165208bc0e1022d)) (q (w 0x3841af43c181c2 0xb5616a832881c3 0xd7e2e080ef0a49 0x2c00380090931) (w 0x80c12c43c58ba6 0xf2606d8212878f 0x18640be83830689 0x3960728662868b))))) (q (q (q (q (w 0x1d41e5c06d0999 0xff6313833c87f7 0xffe0af808902f5 0x100e1aa835b0751) (w 0x40431644118bd6 0x10c60808652885f 0x13da219c0750a95 0x65222ac4750556)) (q (w 0xecc2f741958706 0x10bc1d6809a88b3 0xeb61f683d50c32 0x11ce08080ef021a) (w 0x4d409681a9068d 0x18640b8833f002a 0xfbc1f6840d03e6 0x57c2f580ef021a))) (q (q (w 0x158c201854b0202 0x5140c68211031e 0x14bc2ee8339069a 0xd6c155838e802b) (w 0x542f2410d86b2 0x4b61538446802b 0x4d60d181ab0821 0x15e20bbc17707bd)) (q (w 0x992108c35706b6 0xaba132c16102c6 0x8ec19742af8452 0x80408083250b8e) (w 0x54090811f0ac6 0x186422e85e505f6 0x3bc0c5854a865f 0x109c19783f10226)))) (q (q (q (w 0x1042ee8145084a 0xefc30885ea865f 0x33c197820b0346 0x542bd814506aa) (w 0xd6c1d983b103ae 0x68e29785a906ae 0xcbe06080830bed 0x14bc2d4823b0082)) (q (w 0xec417d831909f2 0x68c2e982110b8e 0x542bd835706b6 0xdb407041a38bca) (w 0x8c4152822b044e 0x7cc30c82c10682 0x4f41f783ed08c2 0x152c02080ef0226))) (q (q (w 0x165c1a683570316 0x14bc0d185ef028a 0x16a411d85dd0672 0x10403d40e18bca) (w 0x13e209ec5e5028a 0xbec183833701ae 0x17bc09e856301c2 0xdf40ad852f0346)) (q (w 0x4742d4823b0bba 0x3862f2811f002a 0x15ec0d183bd0bdd 0x3842e9811f802a) (w 0x4f6000843281c3 0x4d4086815d02e1 0x10340f982af0b72 0x514077811307de))))))) (q (q (q (q (q (q (w 0x3842e385dd0bca 0x16a429780410af6 0x1e430b410d802a 0xf54218817f09f2) (w 0x1ec088823507da 0x62c2b1810103be 0x174c020810d0a96 0x177407085c7023e)) (q (w 0x15ec0a2852f0b52 0x68c2f785e5002a 0xd6c18c83b0802b 0x40409b40e186ae) (w 0x158c21780ef0082 0x75c0c7818d0a96 0x17742f2852f0b52 0x47e0778170821b))) (q (q (w 0x158c08083ad0cd9 0x4d60c7818d0a96 0x73c179813d0b71 0x4090811d0806) (w 0xb6016821e823b 0xd6c086813508b1 0x17742f2852f06ae 0x11a421f86b8821b)) (q (w 0x33c08e83310476 0xa1c2f283330ba6 0x541aa835706fe 0x16a4020810d0af6) (w 0xcba00ac2fb0a5e 0x3842e384f90476 0x17ac1df85d30422 0x17bc04e82fb002a)))) (q (q (q (w 0x104086857b0bca 0x16e200ac52f0b52 0xbb426c82e500de 0xef41dd85d30bd6) (w 0x104086857b002a 0xcf200ac52f0b52 0x5c202cc34100b2 0x5940bc409d82c2)) (q (w 0xa1c11a86b881c3 0x4761148154821b 0x44e076814b0225 0x486078822f0681) (w 0xad209ac04104a1 0x97a09bc38701fe 0x22e17f808b0c0a 0x173c26a82ed0bcd))) (q (q (w 0x55611682b8827b 0x1a6a0adc1bf0b35 0x15320b0c2db05d6 0x68e2a1864d05da) (w 0x2ce05981c10d1d 0xd1a0dfc0750a2d 0x3c35e421182ca 0x8b600a85ec844f)) (q (w 0x134a0fbc01503ed 0x6a404e422f85da 0x296052820a813b 0x7ba0d4c2ed0b9d) (w 0x5409141ef802a 0x7b600a81ec8247 0x6e20dec0150379 0x540da41b9802a))))) (q (q (q (q (w 0x6ee00a81ba836b 0x1a128c0150d29 0x540044007802a 0x2e00a800a8013) (w 0x1ba2157c0150959 0x5402542c1802a 0xcc600a86f08097 0x1bfa199c0150d8d)) (q (w 0x542cc434d802a 0x5600a80e486ab 0xd1a072c0070939 0x2c24a41db83b6) (w 0x2c2364357800e 0x2c004849686b3 0x24072435b800e 0x1a3a1bec00b06db))) (q (q (w 0xbb432643f183ee 0x1c00584348807 0x45608a82508823 0xcfa1fac1ff07e9) (w 0x5ac29d44278672 0x1c004835882d7 0x7e60fc812286b3 0x1d42a6443383fe)) (q (w 0x10fe0d784c0886b 0xd0222cc0750a85 0x37c27244698672 0x364271446d81aa) (w 0x198c14283288907 0x24006449d8b22 0x1042006c0070016 0x241ab44118012)))) (q (q (q (w 0x120e241855c86af 0x12b603480730405 0x1a320aac60d02a9 0x137225fc2330c16) (w 0x1bc26844c980de 0x139e03784bc89b3 0x682024c0490151 0xf7a0d0c1230c66)) (q (w 0x4fc05b43cd879a 0x4fe2568258816f 0x13de16d82eb0015 0x13e627081f50769) (w 0x71626181c50a6d 0x25a27fc5ff07bd 0x1bf412845018d96 0xbec17f84f88a07))) (q (q (w 0xb6c27b836c89f3 0x6540bd436d85d6 0x1194230841b08c6 0x188c0eb836b0466) (w 0x4e408b41958b22 0xeec2b6411782fa 0x13de1df85ce8273 0xf1a282c3bf0b99)) (q (w 0x17d21e3c2430482 0x7640ed44218842 0xc7c193835683b3 0xd5e30c802083b7) (w 0xd5a01fc28d007d 0xcfc23b846f07ee 0xa360af833901de 0x164200ac20d0029)))))) (q (q (q (q (q (w 0x8361cd83b3050a 0xd5e2a2863d0215 0xf62283c05d0a6d 0xf4c29e43d9819a) (w 0x14d428b85098112 0xbf4285c18f0a8e 0x150a286c075031a 0x63c201450f831e)) (q (w 0x143403a84038a1e 0x143e0c685188a1b 0x14461cd818f0a9d 0x63c2a784f90a15) (w 0x143403a851102ea 0x63c0c6853489f3 0x100c03a84f90a17 0x1bc260440380ea))) (q (q (w 0x8b2286c2ed09f3 0x6f60de81cd06ea 0x73620180750a0d 0x2c00380090899) (w 0x22404184828807 0x144e0a9867e8a23 0x153a28ac0750a79 0xddc116452f877a)) (q (w 0x14ee06384d0845b 0x151a116c3670459 0x6fc28a807506ae 0xc7c1938402837f) (w 0x100e019809686af 0x5c21adc31f06b5 0x86415440eb81d6 0x86619282c082e3)))) (q (q (q (w 0x682015c2a50055 0x5a40b541a18372 0x5ae10b83c682d3 0x82059c1f50165) (w 0x8a4085402181de 0xaa60c581be8217 0x188a0edc1db0229 0x82160c2fb06d6)) (q (w 0x61a1e3c61907e6 0x1bdc1a441878716 0x73404486a08a2b 0x158e35081cc8a97) (w 0xf440b583010585 0x5fc20a841902aa 0x18d20aac1010302 0x5ae04483cd0706))) (q (q (w 0x17a40c0c101097d 0xef429985ad0bc2 0x73414f854b0ac6 0x6042e743018316) (w 0x2242d0829f0b9a 0x62c18085270aba 0x42c2b04301837e 0xf360c5855f0aae)) (q (w 0x2c004825109d1 0x188c1b98375000e 0x72421b81a084a3 0xbec17f8250897f) (w 0x3d4002824884a3 0x10840ae8173071e 0x12fc24e81d704a2 0xaf40e582e105ea))))) (q (q (q (q (w 0x9260e4839b056e 0x1352210c01b0112 0x22426584d30302 0xa7c1e6842100de) (w 0xd5a0c0c301037e 0x10dc08a81bb04d6 0xd5e0e4839b09d6 0x130428c801b0491)) (q (w 0x62c28c806f0112 0x6060c08301037e 0x119420d84310b9d 0x75c31182fb0bea) (w 0xf1424e84f106e6 0x22417082f5097e 0x149c2ae82bd09b2 0xc040df81810316))) (q (q (w 0xbb4154867c8303 0x55426a42498302 0x1a404484d709a6 0x13e414f807300de) (w 0xbb412484c903be 0xb0a0aac1cd0302 0x118c1e8809b0582 0x139a124c4170832)) (q (w 0x5fc1b181d70d0a 0x134c26a81010492 0x73414f806f0112 0x13e40c5867d0736) (w 0x6040df815505da 0x2de05b819e82ab 0xfa421280a50159 0x29605e841907aa)))) (q (q (q (w 0xc2c157800b01c9 0x1bc26a40bd862a 0x60617684cc81cb 0x67e17282f309a1) (w 0x164a0dfc18d0ab1 0x320e6c2d905d2 0xbcc006c2dd05de 0x60617281808493)) (q (w 0x6960d281ad068d 0x17da0d6c46d098d 0x932154c035047a 0x21c201426184c2) (w 0xabe0658484810f 0x188a160c0890ccd 0xbbc1be42c3864e 0x18b2185c2dd0603))) (q (q (w 0x47a0f3c1e701f6 0x186400843cd82be 0x3d607a81728023 0x1272201c27b06fd) (w 0x1b426a442185ba 0x1b417984c6886f 0x127603684c488db 0xe9e1d3812f0805)) (q (w 0x1a92201c06d098d 0x1b426e44bf80da 0xbcc036800c8993 0x135e04483d8801b) (w 0x22e1ea845d0115 0x152e166848f0675 0x1a3a1c7c2ad071d 0xd9c16e81ef0652))))))))) (q (q (q (q (q (q (q (q (w 0x7ba194c0150c22 0x83400ac0150846 0x7be19582bd0652 0x4be1b3812f06fd) (w 0x4bc0e781bd0321 0x188c13d820d0336 0x642097c00d06e6 0x3410681f703de)) (q (w 0x7bc097861106ce 0xdcc1d38622825f 0xbbc0e782dd06fa 0xd9c17986110336) (w 0x4bc210819103ee 0x4be19582bd03de 0x8020e7c06d0981 0xb0a08cc1190236))) (q (q (w 0xdf4006811b86e6 0x4bc17782dd0236 0x11dc1fb8226801b 0x404077828d084e) (w 0x7be0c684c4825f 0x7de27186210aad 0x118c08780370041 0x134c20b83ad01de)) (q (w 0x404036817d09ba 0x73c21b808902be 0x1b40f7403785e6 0x151a01bc2f3006e) (w 0x153c17e850b0a12 0xde00680370a2e 0x73e34684790cd9 0x3425f83bd08d9)))) (q (q (q (w 0x14bc29b41ef806e 0x36006803703de 0x145201bc64b049d 0x7be31a817d0702) (w 0x7bc17d83850329 0x65611d810107a6 0x9bc0ae838f0821 0x123c0eb833b02f6)) (q (w 0x4ec166841b0cc6 0xdbc300846506d6 0x2241cd82a9058e 0x6c11d8175080a) (w 0x137a113c5290672 0x89c17d82ff022a 0xbbc1cd81950982 0x22417986550392))) (q (q (w 0x2640694115831e 0xfa416680a5015a 0x3cc32b84190066 0x4041ab82ff03ba) (w 0x45429085a70996 0x22402e82f30caa 0xce0ba818f080a 0x1644106835b09e9)) (q (w 0x5741568126814b 0x75c2f9817b04a2 0xf6c1ea808b014a 0xe6c2958041012e) (w 0xbcc32a81c905de 0x16940c7808900ba 0x76c0fb40338066 0x7241cd818b0a32))))) (q (q (q (q (w 0x22c0c585608117 0xda019c2ef0066 0x8ec02083d3065a 0x190432b408b8112) (w 0xe140f740a5812e 0x22c2d640ad82d6 0x17a417984dd0192 0x159c0c5800c8117)) (q (w 0x3401985330116 0x22e37b809a8067 0xef402ec18f00b9 0x92a006c00d0066) (w 0xc9c1fa40338082 0x3c41158340822b 0x5ae0fa841e82bb 0x2b20cac06d0a85))) (q (q (w 0x76e08080ad8112 0x7be080823b0159 0x176006805d0329 0x2940cac1010b9d) (w 0x149c00680890082 0x3417984d1018e 0x1b40c5854283ef 0x134402e81f70aba)) (q (w 0x342d0800d05e6 0x7bc2da400d85ca 0x6fc00681550a46 0x1760aa800d0b3a) (w 0x55400681db0a45 0x6f41e541f78476 0x62c116853f0752 0x16742da81f70ab2)))) (q (q (q (w 0x15bc1de85bd0736 0x340aa85b100ba 0x606036818080bb 0x6420dec5870399) (w 0x7dc2da41cd82de 0x7de00681550b3a 0x172113c307065d 0x14fa02ec1550302)) (q (w 0x156402e81818316 0x360aa800d03ee 0x7e202ec1ef0b39 0xd6a08ac41f022a) (w 0x54c09141f7864e 0x56e0ad81c482a7 0xcea0e2c36b0461 0xd0c1a4849101fa))) (q (q (w 0x7e615382bf0406 0x8ae1a882310bc5 0x1a3420e813b0411 0x184a104c22b0462) (w 0xb340d2422b8476 0x8b601c86cc834b 0xd4a128c2ab0591 0x186c354427b8452)) (q (w 0x7c61a880ef03e2 0x5f209bc0fb026d 0x19c03881370782 0x5542a0428d82be) (w 0x2410f42a78a7e 0xa5c1be42a984f2 0xa4e1878292852f 0x2b2156c0030125)))))) (q (q (q (q (q (w 0x3aa15fc1070486 0xe3416440eb8362 0xb0e12382c88363 0xbf62ad81550ab1) (w 0x99217fc3bb0b75 0x11bc089811f02ba 0xc9e19c83ed0816 0x8cc13b807103f1)) (q (w 0x117430c83cf058e 0x1040e78103064e 0x16dc2c281ab0a46 0x16ec11d83390756) (w 0x15ba081c5b3037a 0x40e08181bd831a 0x75411982d30411 0x9cc0f9845d0c32))) (q (q (w 0x25c01b83dd07b6 0x7e611d83390bee 0x73a081c1030301 0x3e429f85230082) (w 0x7f434281870316 0x40c03c808309da 0xeca081c5b50b66 0xc9c0c38619038a)) (q (w 0x16ec0fc81ab00f2 0x6342b780cf001a 0x73c27680f903fa 0x14fc29180410bf2) (w 0x16c42da823b0316 0x16dc2c283ab0206 0x3417f41038b66 0x40c2de818d0ade)))) (q (q (q (w 0x14f409a85168207 0xdf20c0c53f0c7a 0x87a0e2c3210636 0xf1c207420984f2) (w 0x19d2139c15f0816 0x36434442778622 0xe0c18981b685a7 0x1cc16241b780f2)) (q (w 0xc4c27442ff80d2 0xca618882c8864f 0x17c2196c309005d 0xd06006832f877e) (w 0xd0e2f481ef0b59 0x132200ec01d0575 0xbcc197435385ce 0x175a197c06d09ba))) (q (q (w 0xa14164435785ce 0xa0414282ce86b7 0xe1602086d0850b 0x5ea1abc35709b9) (w 0xc242a94117822e 0xe9e0c283b6871f 0x128c0c282c3076d 0xf061888389090e)) (q (w 0xdf429f82eb0c99 0x6141428675071e 0xc441e083b50762 0x96c12e82f6850b) (w 0xf0616b837c85ef 0x14da1e3c3bb0a9d 0x42c29e43d38776 0x342a643e98a8e))))) (q (q (q (q (w 0xb3c1ea80528817 0x49a029c23507da 0x540c841278306 0xaac2a6839b024e) (w 0x83418d8300824f 0x49e2a681270b22 0x49e093840b0a81 0xdf20c1c2850321)) (q (w 0xbd417081c50d8a 0x49c153853f0c76 0x193429f41278a9a 0xa9e093852e850b) (w 0xc06155827f0661 0x934210c22508ad 0xf842208041046a 0xb7418080790cd6))) (q (q (w 0x14fc29e84c30192 0x102c2a085170c9a 0x63432440c98a9a 0x153c00280030126) (w 0xc8c1854427824e 0x32416486e1084e 0x14fc15582dd0602 0x102c2a0854d0c9a)) (q (w 0xc8c17a837c8193 0xd22180c2e1059e 0x542185c33908e2 0xc04204807907b2) (w 0x444270813305fe 0xf941fb86190cb6 0x14e4222843b0836 0x8d402086cf01da)))) (q (q (q (w 0x4ce080830b047e 0x7b423b849b09c1 0x5461ae8367067a 0xdfc1c4835b06f9) (w 0x84c0a883a905c2 0xa1c25380db02b2 0x8d40998181007e 0x14fc080863d0616)) (q (w 0x56c17982f50a16 0x151419c82a70a6e 0x145c06480a30a8e 0x153c2a6840b0a82) (w 0xa5a01fc53d024e 0x53408840a38522 0x36e01f81a28193 0x150c06d82e50a7d))) (q (q (w 0xdb201fc54d007e 0x60c1e340db8d16 0x1852093c03f0a6e 0x28c16984e10176) (w 0x39c2534133871e 0x2e405d80c509c2 0x3160998079012e 0xa1206dc0df01b5)) (q (w 0x1a2c06d837d05c6 0xb2408683368267 0x43609983090562 0x153c1c1831101c5) (w 0x10c408081e902fa 0x36427080810a8e 0x18641ea810d041e 0x3141f0844107b6))))))) (q (q (q (q (q (q (w 0x145c02080db0986 0xca2062c1270a16 0xc441c48487048e 0x316062853c81b7) (w 0x145c29e81ef0a15 0x314071c5410a8e 0x49e17183c0821b 0x4da099c08309c1)) (q (w 0xc94059415182ca 0x8fc00b82c482b7 0xe641a483470366 0x4441c18167024a) (w 0xfcc220817d070a 0x7840f283d50c32 0x19ac32b83db07c2 0x204080853d0082))) (q (q (w 0x151c10285490a72 0x150c0ad84e10186 0x145c28580e3018a 0xe7c2558256802f) (w 0x9a436181c500ae 0x5c155803f0746 0x1bc29f415b818a 0x38c00b84c302b6)) (q (w 0x153c1dc803e802f 0x4342a14017802e 0x27c0544017802e 0x15c255821e813f) (w 0x38e15482ce80af 0xd601c80350569 0xf4a01cc6030bf9 0xa12086c03f002e)))) (q (q (q (w 0x56e2a182d705b6 0x22427081fd0a69 0x56c05141818106 0x9e401c40a38a86) (w 0xefc051403984fa 0x28e00b8537007e 0x56e12e830908a9 0x188a0c1c1590791)) (q (w 0xcda0d1c3730642 0x5c415c40a38146 0x53403d41b380e6 0x3360668484838b) (w 0x15ca0f2c06d099d 0xe720f4c3bb0772 0x30425e41ed8562 0xb5c17184108427))) (q (q (w 0x1ac04382b484d3 0x21e1de834080d7 0xe213cc2b10659 0x57c01040398642) (w 0x9f617584108043 0x1682092c125067d 0x3c139428583de 0x4041d68629021e)) (q (w 0xc44017400f81de 0x1fc015844a805f 0x106435683e307a2 0x99c344402b882a) (w 0x5bc0ba819080ff 0x3bc2ef4191840a 0xa5e03684da84e7 0x37c1ac8039066d))))) (q (q (q (q (w 0x37e18882db05d6 0x6460c8857d052e 0x5cc057811903a5 0xe41c583a1066e) (w 0xd641d883b7003a 0xb9c17182d7048e 0xaac128867508ea 0x7601f818f0622)) (q (w 0xfa0e9c06f09b5 0x644001819b01ea 0x159404981190402 0x5040578185041e) (w 0xe241598603076a 0xc4416783290362 0x16ec17581d281eb 0xc441d8824708ea))) (q (q (w 0x121c10f411981ea 0xc4412d80f50232 0x195c08085e681eb 0x2040ee85310076) (w 0xe419b80b90aca 0x46627d831106b2 0x12e408c818b0869 0xe419b80dd01aa)) (q (w 0x37c2dd83590afa 0xe618882e705b6 0x37e33a838f05f1 0x36e1da80db076d) (w 0x7208cc311030a 0x4642b282f90322 0x76188803901be 0x7416b806f0b75)))) (q (q (q (w 0xcda00ec03909b6 0x7407a803984ce 0x183c27d401d8622 0x3d617384da81bf) (w 0x46629881ef0bcd 0x3b41f781f30c85 0xe0c0b281370226 0x37a076c17b02fe)) (q (w 0xd6206fc0790102 0x56e171868b02b6 0x56c2e481190b55 0x179c0f785aa82b7) (w 0x6462f8801d0b92 0xd2411a833504a1 0xce40bf841708c6 0x37c2f385df0202))) (q (q (w 0x77c08c85c90556 0x14c40c8853102b6 0x32c04640df8b56 0x1e432b415b8076) (w 0x1a2418980b9059e 0xdc4143823509f6 0x1a5c08081350616 0x14c402085e70bbe)) (q (w 0x172400e85f103be 0x37c2dd85ab0232 0x6dc27d40df8886 0x404218817f02f2) (w 0x37c20c847f0bce 0x172400e85f103be 0x7629885ab0232 0xc4c169807f01c5)))))) (q (q (q (q (q (w 0x2041c784fb0c12 0x37e2be832b00f2 0x105c1f982730709 0x15340af80df02fa) (w 0x15f40f785c9031e 0x762988101003a 0x118c1f980710041 0x63c01f4021882e)) (q (w 0x38e010817c81bf 0x762f3801d0b55 0x159208cc18b007d 0x1d408c41358786) (w 0x3d208cc01d0aca 0x16ec0c5854d00da 0x7600e85650232 0x17c0b68197088d))) (q (q (w 0xfac1c982a302ca 0x193c009812b00b2 0x4e0f9833908d2 0x1662f3810b0bbd) (w 0x17e1cf831f0769 0x16629880590b55 0x133a07ac12102e1 0x63c2a0411985da)) (q (w 0x19e2095c57100ea 0x8a09bc0d3026e 0x2540764023851e 0x25603980690082) (w 0x95412982a10045 0x25404b808100c2 0xf9420d8229029a 0xf9c256845300de)))) (q (q (q (w 0x7640398069056a 0xbfc02083f70226 0x19e408085c28047 0xe540b281990046) (w 0x42e281d9026e 0xfdc08980750a82 0xbfc03980690082 0x62c2ad40238b12)) (q (w 0x1d42a0802300c3 0x69c09b80608047 0x17142c482ff0046 0xfdc08980750a82) (w 0x8e03980690082 0x3fc0bf82070cf1 0x62c2ad80850cc2 0x106c03a85410046))) (q (q (w 0x462011c3f707ca 0x16fc01185c900de 0x8e03a85410002 0x133c00082ed0b7d) (w 0x172403a806f0a82 0xe040ea80f480c3 0x184c13880250c72 0x111422d84770d3a)) (q (w 0x8a42e2812b0046 0x75409f402580c2 0x522042c339047e 0xe0431c4095895a) (w 0x53404640ed83aa 0x1074228828f0196 0x21404a802701da 0x1a74309811d04e2))))) (q (q (q (q (w 0x4222845b08ee 0x18409580250046 0x162402080750a82 0x93a011c2290b8a) (w 0x122c20e803504c2 0x28a012c33b0912 0x5da013c2e3017a 0x17da01ac3d508ba)) (q (w 0x18617d83190266 0x145a042c15702a5 0xc32046c54507d2 0x9c171854f044e) (w 0x2e403083c6804f 0x5c29b803f004e 0x14fc28f85170082 0x60421c4027811a))) (q (q (w 0x49c29c854f03f2 0x9c05180b9021a 0x151c2a2808d0a7e 0x14f428b8041007e) (w 0x9c0628540804f 0x1860028092804f 0x9c2a183bf007d 0x1b8200bc0170a6e)) (q (w 0x11433740278556 0xb6141802c807f 0x5a046c31508f9 0xb9c0f240a380ee) (w 0x31603a8016817b 0x16ba076c06d002d 0x78c1fc40f58046 0x4c2086c39702ca)))) (q (q (q (w 0xee42f0411981d2 0x49e1dd8574823b 0x16ea095c16702a1 0x5a099c5c900b2) (w 0xec1cc4137831e 0x38e08080e28077 0x4fe17983b90bcd 0x4a40f381930075)) (q (w 0x84007810f069e 0x3bc0978473075a 0x84217400f8202 0x43e0c685568077) (w 0x4a62d2800f0b45 0x7ec03c81eb08a9 0x4a4360817d0b5a 0x168c0af81010042))) (q (q (w 0x6342ab85a50a42 0x4dc102859d0b3e 0x4be03a859c8253 0x168c290808901c5) (w 0xadc0af81290b4a 0x43e0878137025e 0x4a071c15f01c5 0x62400b41298836)) (q (w 0x4b60b1812c825f 0x16ea0a4c31107e1 0x1d42de415180ea 0x16c40b7845882a7) (w 0x58e1dd855082af 0x17520b2c3b90af9 0x40c2ce416d803a 0x5c603a856e8207)))))))) (q (q (q (q (q (q (q (w 0x5b2000c001002d 0x62c00b41778776 0x40e08185ae82f3 0x164a062c18f0189) (w 0x16420c0c2e105ea 0x62618d81ed033a 0x2d20c8c3bb0ae5 0x68205ac04d03fe)) (q (w 0x2a605a80a9008a 0x4220b0c1610d45 0x1c11041098112 0x146c21f85308327) (w 0x15c40d784ce832f 0x18e432c80968333 0x3d607a85c08337 0x64a0cec3bf0a61))) (q (q (w 0x1d429141938012 0x6be087856c834f 0x131a0d8c4070ce9 0xa341c341b785ce) (w 0x5f407d8175080a 0x3ac0af808907aa 0x43c09c41d382be 0x36e18880da8273)) (q (w 0xcac1dd82e502d9 0xa4c16d827c83c7 0x66042801883cf 0x115405984f90a45) (w 0x148a042c32502d6 0x2140ba80c50dce 0xc6c1908330810b 0xbc420841fb8556)))) (q (q (q (w 0xa94101825904de 0xe441cf8447025a 0x1b40eb84c10766 0x63c00b815f07fe) (w 0x14ac15f852d0a3a 0x7cc22081d5045a 0x119422f84610836 0x14c41b782c706d6)) (q (w 0x7ec292800d0476 0x14ac2948339021e 0x148a096c50f05f6 0x20409680c5818a) (w 0xc9426f818d0a32 0x137c17d80b2825b 0x18c2059c5fb058e 0x50c1d9804d00a2))) (q (q (w 0x7040da833306ea 0x5f40eb80f90306 0x564044815f07fe 0xf9406684a5026e) (w 0x8ec05984650836 0x1494044810f0a56 0x63c07640518a4e 0x14602884c10167)) (q (w 0x63c00b82e7034d 0x144059c0b30982 0x21428c40518a1e 0x146028812d031a) (w 0xbcc260806d01bd 0x149c1dc80c50a62 0x14605980510a66 0x9a2042c3890575))))) (q (q (q (q (w 0x9a2059c337062a 0x4a2059c0b30522 0x2b4232845f020a 0x62c28c83df057e) (w 0x8ec14f8075002e 0x8a4295852d0a3a 0x33606e81e6818b 0x41408383d50025)) (q (w 0xabc32b83dd07b6 0x33425286510196 0x146c296851d09f2 0x1484295822900a2) (w 0x149c00b818b0a32 0x4e028851b077e 0xde419b80d509f1 0x20425184df0c06))) (q (q (w 0x62c28c801300f2 0x75c1888529002e 0x14cc1df852701b6 0x1d4028851b0776) (w 0x148c29480c50a4a 0x2bc03040138a42 0xbc01380db030a 0xeec29980b304ee)) (q (w 0x148c15580510a36 0x9c1728530804f 0x18628680278a46 0x184009c0130a61) (w 0x4a013c027056e 0x492009c525001a 0xb34204814f06c2 0xd4212846f0416)))) (q (q (q (w 0x13040cb84df03ba 0xf432880dd01ae 0xafc05681f9020a 0x14428d851d0112) (w 0xce429880b90476 0x107c13440358a56 0x374328403d83fa 0x20c03681f90982)) (q (w 0x62c00b803d09be 0x2e429480350a32 0x147429080130166 0x14c41dd85330a56) (w 0x14428d8525001a 0x12841d94013804e 0x6ec051402786ea 0x9ac1cd8267004e))) (q (q (w 0xbd426082ef0a46 0x146c1de853306ca 0xd6009852700a2 0x68c22a80770a45) (w 0x14cc18d82e10982 0x149c028851b077a 0x5c00685250026 0x188c2c881410376)) (q (w 0x14940d184110636 0x146c1de8533001a 0xf6009852700a2 0x108c00d81890245) (w 0x16443118141007a 0x14cc0d184110636 0x149c028851b077a 0xd400685250026)))))) (q (q (q (q (q (w 0x149c028851b033a 0xc9428140138026 0x97418d8056806b 0x1460fe805e807b) (w 0x5a02bc1c7002d 0x5bc07b406182e6 0x28e0b781d080ef 0x5a056c1cb002d)) (q (w 0x6ec00b40b38372 0x18e0318016818b 0x5a066c1c9002d 0xd3400b40df8432) (w 0x3de1aa801681db 0x5a082c169002d 0x2a400b41078342 0x2a61c2810e802f))) (q (q (w 0x1d40f282f30b5d 0x2a2092c1370247 0x170c292840f07e6 0x4dc1af82050cca) (w 0x27400883ec8153 0x4042e0835f0ce6 0x43c292815f01d6 0x81433280a90b86)) (q (w 0x4609b81250b92 0x27608086f90135 0x2a62da81550b85 0x5e00b80b50165) (w 0xec2059c06d09a5 0x4da05ac39f0636 0x16cc2da808101c6 0x55402c41258a46)))) (q (q (q (w 0xb8c16b869a80b3 0x4600885708253 0x156a096c42d0aa9 0x87a084c2c10212) (w 0x50612e868104f2 0xd2a002c0050559 0x1d42d941438db6 0xb9417683fa829f)) (q (w 0x169c13d85da82ab 0x5be0aa813682d3 0xb9407a81ef0151 0x78430340a98026) (w 0x167c17280f482e7 0x48c000417d8026 0x48e009817d0b7e 0x41a0bec6f70c49))) (q (q (w 0x60e28980f70516 0x626191831d0789 0x84a011c0230b3d 0x30427840c7818e) (w 0x33c29d418b819e 0x63e17384c4819f 0xaea0c0c2f30301 0x113a0cbc21d0442)) (q (w 0x64a0cec19700ea 0x3409141938016 0x62618981888343 0x5a04ac2170129) (w 0xd44012401781a2 0x4c0f7844c804b 0x6740bc41a7892e 0x69e0d384950373))))) (q (q (q (q (w 0x13a2049c0af0125 0x32c060849f01ce 0x126409b84670172 0x69c24680130002) (w 0xc9c16740cb833a 0xc2c11a80790102 0x11340cb844f0452 0x69c24680010932)) (q (w 0x12540808449033a 0x29400984970372 0x119c22680410196 0x6e424a8101026e) (w 0x2960ce84970026 0x10cc05880570091 0x1c0524049815e 0x504003c00b0012))) (q (q (w 0xea005c0390d16 0xf1201cc00f03be 0xf40f5803b85e2 0xee190803a80af) (w 0xa0437083a70009 0x2be12882ab08aa 0x15742e680e30025 0x173c01d80af0122)) (q (w 0xee02b8079007a 0x1b840028049083d 0xec17883c500ae 0xec0bc803d0556) (w 0x34c0ec80e08077 0x99c01340498296 0xe6c1b2826b018a 0x15e03a85b4804f)))) (q (q (q (w 0x68c17482d9000d 0x179c0f785648123 0x2c603a8558815f 0x74a062c67d0ab1) (w 0xb8c00340cb82e6 0x39e16b800681c3 0x1fc16b868b000d 0xb5c070407f81b2)) (q (w 0xc5c00340d98d16 0xbac00340e185ae 0xe2424382c28297 0x4c20b9c3b5076e) (w 0x17c00340a38146 0x13c00341318802 0xc940b9403f807e 0xc6c003419783ea))) (q (q (w 0x9c05a8006833b 0x28400b40b58346 0x9c0ce4017863e 0x1592050c5910346) (w 0x57c075419d8d6e 0xdac0eb841281d7 0x6e616e8006834f 0x12ba0ddc39f0661)) (q (w 0xa5400340c98192 0xbc416f80068383 0x7261908438838f 0x8436080790361) (w 0x177c0af810101c6 0x13b2010c5650bce 0x4fc21b40e3824a 0xbcc05941258bd2))))))) (q (q (q (q (q (q (w 0x12fc010413f8bbe 0x4c09f8175001e 0x10421086ce8043 0x494010811d01de) (w 0x16f2010c013021e 0x15c0a780750072 0x8600980210073 0x15e0c682f30939)) (q (w 0x159c02b83b90269 0x6fa02bc021031a 0x8402b80ef80ea 0x173400785d68043) (w 0x36419a86e4801f 0x157202bc2ab00fe 0x63402b85cf001e 0x3c01c80ee801f))) (q (q (w 0x592007c0130042 0x3c2bf84030d62 0x860078171056e 0x5c401cc06d036d) (w 0x3e00780210ae6 0x1b84198800503d5 0x65c0c6803d0556 0x1d40714005801e)) (q (w 0x3c00280ef032e 0x7240c281ea800b 0xaac01e81cd0662 0x3c00281710043) (w 0xcbc007c3bd000b 0x3c0a9403d800a 0x6a421b400f807a 0x5dc036819e807b)))) (q (q (q (w 0x175a02bc00f000a 0x15e007805706a6 0x54c0bb815502ad 0x3e002800f00ae) (w 0x179a010c2050041 0x6041e54057877e 0x3c01080750346 0xefc0a8407f800a)) (q (w 0x14007802100fe 0xbac13680a280ff 0xdec001800900ee 0x180c12b837706e6) (w 0x61425184930712 0x5cc04881cd0292 0x1fc0ab81410622 0x3c00282050042))) (q (q (w 0x161ea80ca8007 0x260fe82eb0261 0x1722007c0890ac1 0x6342b040218246) (w 0xc00840778aee 0x1fe0018021077e 0x16bc03f80bd0b7d 0x3d4009407f8006)) (q (w 0x167c001807f056e 0xc0d0407f8006 0x188c1b981b88123 0x2440bb40a385de) (w 0xc0d080ae817b 0x6bc1dc807f0026 0x157417282fc8197 0x1fc001803d03de))))) (q (q (q (q (w 0xb9c26a403d8026 0x1d403685b501c7 0x3d606580ef8b9e 0xc1c1438483066d) (w 0x1042fb803705f6 0xde0f7855d0476 0xb5c070847d000d 0x42405880e185c6)) (q (w 0x157400180370a22 0xde03f801303de 0x38427180bb031d 0xdc058811d8172) (w 0x3d40f785510aba 0xde065807f0026 0xdc065c10f0399 0x3d610281cc806f))) (q (q (w 0x7dc16a4037806e 0x5417780a3041a 0x45c1e685d8802b 0x10341ea80eb000a) (w 0x178c00983dd07b6 0x57c01b807f001e 0x11c36940058ac2 0x17c0da8007009a)) (q (w 0x13d434f816b03ea 0x12dc05c80c302b2 0x135400284d70cd6 0x16d400a80af00da) (w 0x17a42b0800f00ea 0xdc00980030aee 0x1312002c32b00fe 0x138c0b5806d038e)))) (q (q (q (w 0xdc0f785670c42 0x1544058807f0026 0x4c03f800503de 0x422007c0ef000b) (w 0x157c0fc851101c2 0x2c42ae8405023a 0x2bc00781ef0aa2 0x1fc0018005007a)) (q (w 0x160098041006e 0x12007c3bf015d 0x1da002c0cb01ea 0x1200ac00502ea) (w 0x2440b28037831a 0x11e05d81b6807b 0xf401b80390ae5 0xf614c80068073))) (q (q (w 0xe4026c3bd0179 0x7cc317858e8073 0x85410d822b087a 0x6f202fc01300fe) (w 0xe4057c00500ea 0x6342ba4039809a 0x2c620f81c6809b 0x15fc27284c703fa)) (q (w 0x188401c8005006e 0x6f4036807f0026 0x15a200ac015000a 0x4a205ec005031a) (w 0x15fc00281fd083e 0x2ec26340c38072 0x20c02381f88177 0xb940b680c309ca)))))) (q (q (q (q (w 0x1dc02680370ae6 0x1040de80bd002a 0x140ba801300fe 0x2ba00ac1af0072) (w 0x15a00ac015056e 0x5403684d505e6 0x21c00a40378b6a 0x46c124404780fe)) (q (w 0x2c2026c4bd09b6 0x13417984fb033a 0x1884036800502ea 0x4c00a8037077e) (w 0xc081804700fe 0x99408f4037800a 0x11e1fb83d70226 0x16d42e7806d01c5))) (q (q (w 0x24059404d806e 0xe42f085cd09e6 0xd22004c037000a 0x8cc01283810276) (w 0x117430c83cf0882 0xf84182830300ce 0x30401985f707b6 0x10400a80090106)) (q (w 0x1fc026823b0026 0x11ac1d940098072 0x1e402381870902 0x7c419c81f900e2) (w 0x1040e780f90476 0x71c26840258356 0x5b401280b901c2 0x14420f800705de)))) (q (q (q (w 0xc081835703fa 0x134004806d000a 0x4c01c8015006e 0xb9c25e402580fe) (w 0x28c0b6403389e2 0x3042fb81f905f6 0xd5c01280330106 0xc004806d0206)) (q (w 0x10400a8039000a 0x13411d8013006e 0x1d4026805f00fe 0x132c1798244800b) (w 0x2600a800500da 0x2404883bf0265 0x132a001c0150006 0x142d082e700da))) (w 0x1d4002859d0006 0x7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,53332085735465),(1,53),(3,14631420108),(5,123709958054048),(6,2072663),(7,76169041687461465793503273),(8,14362001472),(9,40),(11,9408825853331977150516),(12,7674683292164526555269),(13,227),(14,16913277052),(16,14362312790),(17,963825851366547497),(19,140204712763444),(20,122060220211335),(21,423332035787267096031237719812147538821151),(22,1630351),(23,1148541614467727495),(26,140202162356383),(29,9408848402120197775456),(30,119860794867857),(31,539804728798096553353736855697),(36,1000349247404609903721594560550),(37,539806844418294389203784573063),(41,89770933429067899971493926),(44,8322211925),(45,7563957791726800871560),(46,7821883405848862449705),(48,103366039732276),(49,968361341596360756),(53,983009019209995691255138590738),(61,31133566412661804285370376),(66,16846069956),(67,139644487000129),(69,11474370266437979136041),(70,140202833731744),(73,7047475979810050818182),(74,3763523147339181645830),(77,13208364209366676987945),(78,33249260523579137388331049),(79,6936818032816711508108),(80,1148557007630352436),(82,9798992004),(83,7637744768021773295756),(84,1139534415144755255),(86,139100905775156),(90,1148557009174061108),(91,5152281742740121750094793346826382),(93,864776894657339423),(95,1261038134985220113),(98,116560447635510),(99,86871888109601),(100,89465823638070697329475592),(102,140204712501300),(103,123155771826209),(105,14905446628855839596585),(108,123709488275616),(109,140202833797310),(111,1148557007630098484),(112,123709353623711),(114,10469818453),(115,123709354000588),(118,9408839380623667994676),(121,1396151622304055327),(123,9408636702147627589684),(129,117661972750420),(130,77078356052838589326934068),(131,9408623198495705374772),(132,117659959279639),(133,3800484190580992712745),(134,15385156547615750807578),(137,10920927390935567114248),(138,140201625485471),(140,8707709976289488240677),(142,1013427026360975393),(144,13134536697925339521029),(145,16980295766),(147,105561640116324),(149,262463237633895815541051154436),(150,130868618329269355401183249),(151,12953509940),(152,1148541613729366175),(155,1581108),(156,8523849800),(158,68176566812700),(160,15101288663),(161,108207052178212438113828887),(165,123709689544861),(173,2398292924906894180369),(174,13134536697924534214661),(176,1013423178741620800),(177,864791192537112630),(180,23891632213),(182,16912449632),(183,16980385985),(185,140202632470718),(187,138546988712001),(188,1499188),(190,11474338738489728098345),(193,631412290081838163164841181236),(196,1004420928095117408),(197,123155906043937),(200,1008911878171107424),(201,119860929085644),(202,1008859096780447783),(204,7896071240446439505981),(205,30528513261097221051564040),(209,140204712845519),(210,32038969482772916761501702),(211,1148541610708820031),(214,8301899612812734611484),(215,589888),(217,102762605759835960655773702),(220,139102516789452),(221,1148555907984670926),(224,119860794851473),(225,9297978754048064987190),(226,255046176052570540550318596104),(236,14905446628856175190060),(237,463918595073040425),(241,123709353353281),(244,123158188253309),(246,1139534965237276850),(247,463918595274367017),(249,3416421),(252,20937876489859058136833828505998508040),(260,14027382918),(264,14905446623357811671084),(273,1745043),(277,12101528030948740333609),(279,139103321227292),(280,13208364209366677250121),(290,138544975249473),(291,16040648838),(293,1261055728781877256),(296,122060220833990),(303,11437373174605322534943),(305,2398324448454615752712),(314,13208332683068297371689),(315,1148541614467752086),(319,118211594543254),(322,8264605268565895340073),(324,1603411766384828484),(354,1823994134176776196),(379,138553499181212),(382,1139528367697477686),(389,31133566426180850846867494),(408,119861063336142),(413,1648386740299874350),(417,1143983580423577641),(418,124833028351988749761298454),(433,11437373174605322436639),(450,10920936402533539455012),(490,3383607),(497,3514649),(498,3547417),(505,3481897),(506,140202632143007),(510,32644723813290777401393160),(514,1491011),(525,3547447),(534,3547457),(536,11437445230550092947487),(544,3481929),(545,3514697),(554,122060220833998),(555,14430150852),(561,3481959),(570,122060220833927),(620,123155772080213),(627,86871888273438),(635,123153691754561),(639,26297162171447533185196040),(640,2951807851951869313032),(642,123153691738177),(643,139101106339892),(677,38085258846362240429563910),(693,139646433140805),(705,819741998432395327),(769,140203706269907),(774,3416405),(777,1477220814650114089),(780,3383655),(799,100061262946358),(802,10469679176),(811,2287643984012358369288),(815,1135012667737473121),(827,13208332683067693391913),(828,1333105625097642022),(833,9664012297),(834,1148555359033999519),(837,123709488226464),(838,13208332683068834390054),(840,1134992874849968189),(841,1134992872836702269),(854,1878069770868924493),(863,10469802069),(871,31133566403654604560826376),(875,8191322758107861598354),(877,122060219670551),(878,4685720713594600153096),(883,999917329071915166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2754284,get4 s2754284 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2754284 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x16171808d01cd 0x6e2004c00d0ba9 0x1642ce401585de 0x3f434640258b3e) (w 0x5ec07d82108067 0xc097403782fe 0xc09b85728073 0x1361ea8344808f)) (q (w 0x60a028c00302f1 0x4da02bc00301a2 0x164010405f8006 0x186001806080b3) (w 0x18a033c0030159 0xc06640638006 0x1c600180de80db 0x203ac00301d9))) (q (q (w 0xc07b40018006 0x1fe001850680ef 0x41a041c0030209 0xc013408d8006) (w 0x24600180a0804f 0x5a050c0030169 0x62c13140038006 0x1742d7401789e2)) (q (w 0x2361fa808c80bb 0x432051c05f0aa1 0x50c02640998132 0x2b602f856e809b) (w 0x132057c05f0aed 0xa5401e404d8c32 0xbdc22a403d80aa 0x2c6000801280ab)))) (q (q (q (w 0x1e411a817d02fd 0x2ce08082cb0592 0x294021809f0031 0xbcc0bb401981a2) (w 0x2c40c840438162 0xb441c68060813f 0x12d40a6815b00f2 0x23c05b804a80c3)) (q (w 0x34414a804f0032 0x18c0c4823500c2 0x1b3c00b830b01d2 0x168400380410452) (w 0x175403382e105ea 0x1442ae8101013e 0x10c2d885cf0756 0x4c05885730b9a))) (q (q (w 0xaac13f80148033 0x195c03c84d90b62 0xeec2ea85a10082 0x33c2e781df0202) (w 0x4c05885730032 0x64028855c8033 0x40436e40198162 0x6602f80188087)) (q (w 0x6600c80b10b7d 0x17c1dc865f001a 0x12c00480188097 0x8ba004c05f03d2) (w 0x2417285b300de 0x17c09340198bbe 0x14c03d40198032 0x69404c80d28097))))) (q (q (q (q (w 0x51c11f8065058a 0xe1433c867701e2 0x105420b83f308c6 0x167426684310202) (w 0x5d420285b50b6e 0x10c09e404f83be 0x2419584cb0082 0x304172804f00de)) (q (w 0xcac0b6801305da 0x139c276404f8012 0x14e195816d05ca 0x12c40a6804b0cf1) (w 0x2c080804101ae 0x12e18985b50b3a 0x40432b86db0615 0x1a0c322822901ca))) (q (q (w 0x12c00580b901ae 0x13c029831305ca 0x640ef801305da 0x1fc004832b02da) (w 0x24195816d02de 0xb9402880c4809f 0x24195816d05da 0xcac0b68123009e)) (q (w 0x14e1dd804f8012 0x252030c1130255 0xf84220824d04e2 0x25c021850101fe) (w 0x8a404080410dba 0x183435681b28087 0x1961dd80ac80c7 0x19402183bb09c9)))) (q (q (q (w 0x10e02f80190272 0x10c05c868b0295 0x504009804f05ce 0xc3c19840658012) (w 0x13c02182ab0dce 0x240a0801302ea 0x31c05d84e48087 0x10e02f80650086)) (q (w 0x5140f9828906fd 0x2bc33b807b08f6 0x82422b82250776 0x11d422a82350502) (w 0x2b2032c01304a2 0x1941dd81ad00de 0xc4c00580d70d06 0x17c00980430156))) (q (q (w 0x6602780190012 0x13c02f805102c5 0x14c00840198032 0x78c00440198032) (w 0x9405482fc8087 0x2402183bb003a 0x2ba004c019057a 0x640d780a303de)) (q (w 0x2602880090026 0xebc003808303d9 0x28404881a3004e 0x1b408a80148033) (w 0x660388018802b 0x96009814d02b5 0x2013c0090b59 0x702006c013001a)))))) (q (q (q (q (q (w 0x34403b805700b6 0x6bc00682448087 0xbc049404f8b42 0xaac13b80d901b6) (w 0x1a0c064402f8446 0x51c2a540538026 0x37426586930416 0x26c13a824300a6)) (q (w 0xfcc23184250cee 0x3041b1841707aa 0x4042c084eb0b06 0x4c00485a30aae) (w 0x35c01284ae80a7 0x167c044800500a6 0xb942d28101005e 0x4c2ab804f004e))) (q (q (w 0x162ce8051035e 0x2013c0870001 0x242eb85670686 0x9c009404f8026) (w 0x9c01c857e804f 0x9e00485d7009e 0x201cc32500a9 0x4c002800f801e)) (q (w 0x15740ca8016809f 0x14020804f00a7 0xbcc007404f8026 0xec2df40558026) (w 0x1542ae85cf03de 0xee0098005004e 0x104027800d00a5 0x4a006c013000a)))) (q (q (q (w 0x7bc2df400f801e 0x3c2ae80390b9e 0x1401d800d002a 0x360288013004e) (w 0x4c2a881ef0aed 0x11c058800f80be 0x36028800d000a 0x16d400981ef0001)) (q (w 0x9e15e8000802b 0x16c400a85590206 0x360098005001a 0x5615583350dad) (w 0x94425d82350389 0x36400a831301ae 0x17a41a182230b96 0x4c2f080410ace))) (q (q (w 0x142de80510012 0x98a00ac009001a 0x40402080398182 0x69c105403b8026) (w 0x1864214809b008f 0x53433c83ed07e6 0x66405c80d70966 0xec27782e701c2)) (q (w 0x170c2e080210202 0x4c01782050ab6 0xe0c0ae80608043 0x7cc1ea83f304be) (w 0x92c1ee83db07c2 0x13d42ec80c104c6 0x4c0f785e30082 0x75c17181308077))))) (q (q (q (q (w 0xf8c0a6842b0416 0x2e406b8097096e 0xec17380e10d22 0x10404481ef0152) (w 0x9bc0dd403b8026 0xdac19d83b10c06 0x4c00482310066 0x89404286848067)) (q (w 0x110c105822b03ae 0xcc240847f085a 0x53418c806b0916 0x11c11840338026) (w 0xf6c1f186190856 0x35c254814d0066 0xb9c07081c3098a 0x15840fc810900fa))) (q (q (w 0x157c172801d023a 0x10401780210076 0x860048013080a 0x180c079836b0115) (w 0x75c02580b309da 0xce4080831102e6 0x16d42d9855900ba 0x3400a80050042)) (q (w 0x15fa00ac0510026 0x86004801500be 0x2b4017800f0021 0x5400680050042) (w 0x904015400580a2 0x4c00281db0862 0x3e0138012801b 0x2e414e80790335)))) (q (q (q (w 0x10400582c9059e 0x13f2008c013000a 0x8d400883130072 0x1042b381010616) (w 0x175c2d6856b00a2 0x242f485e1001e 0x242bf80050026 0x4c00085a0801f)) (q (w 0xda408c86ce802b 0x29c02180070062 0x4c0688077008a 0xe01a80750006) (w 0x53433c806307dd 0x8e411f8003096a 0x1bc185801709a2 0x15740b682290202))) (q (q (w 0x1042e685d10b9e 0x1415e80150002 0x10402940038026 0xc19280130002) (w 0x6402882bd002a 0x2ca000c00f0036 0x4c1db860303ae 0x401385728007)) (q (w 0x35435f40018026 0x404020826309e6 0x2e42af85a30bb2 0x442003c013000a) (w 0xb1401e80490d06 0xb4123801f0052 0x4840bf8079059e 0x59c136841b02d2))))))) (q (q (q (q (w 0x64c24083ed08de 0xdec04d804d013a 0xc059836b06e6 0x5cc0eb83390202) (w 0x2fa00ac0050026 0x111425b84f507ca 0x135430980dd01aa 0x8a4008806f046a)) (q (w 0x50420280150b4a 0x144188800b000e 0x12a200ac0050026 0x37422283a5025a) (w 0x8d4262861307fa 0xce4020801100de 0x542b085570c7e 0x7405c81d7000e))) (q (q (w 0x6c00c800b02e6 0x3c00080510622 0x582003c0050026 0x15d419c800306e6) (w 0x3c02885510622 0x1400080070aee 0x428280588003 0xefc1424003800a)) (q (w 0x402c80030046 0x16427b80050026 0x155a001c0050002 0x1442af855b0216) (w 0x4c00280030002 0x14000805909ee 0x15d4085856c8007 0xc00085710aee)))) (q (q (q (w 0x1702001c013000a 0x1400980010046 0x17640f785a2800f 0x12005c013000e) (w 0xfa007c0130216 0xb6c18c808d05d6 0x32008c0dd0536 0x4427585830182)) (q (w 0x1bc01284cb095e 0xc2d685a70112 0x3c0808175080a 0x402c80070016) (w 0xe0098009000a 0xfbc08981d9006d 0x8f41628063082a 0x13fc0348073046e))) (q (q (w 0xa7c02c82290082 0x2c0ba84050002 0x1c00180890bc6 0xc2d280050026) (w 0xc028855e8007 0x1400980070216 0x140288556800b 0x1442b040058006)) (w 0x15b2001c003000a 0x15c42bb8575001e 0x2f80010006 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h28 h44 h58 h59 h64 h81 h92 h110 h116 h120 h124
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u120 (R u116 Z2678 116) 120) 124)
  have u114 := (R u124 (R u120 (R u116 Z2684 116) 120) 124)
  have u100 := (R u124 (R u120 (R u116 Z2690 116) 120) 124)
  have u84 := (R u124 (R u120 (R u116 Z2691 116) 120) 124)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u116 (R u92 Z3087 92) 116) 124)
  have u122 := (R u124 (R u116 (R u92 Z3093 92) 116) 124)
  have u128 := (R u124 (R u116 (R u92 Z3096 92) 116) 124)
  have u108 := (R u124 (R u116 (R u92 Z3098 92) 116) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2754284 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1600,Z3525,(R (R u1 Z18 1) u5 5)⟩,⟨(R u12 Z518 12),(R u101 Z1996 101),Z3792,(R u12 Z518 12)⟩,⟨Z945,Z2394,Z3983,Z945⟩,⟨(R Z1367 u59 59),(R u57 Z2926 57),(R Z4079 u100 100),(R Z1367 u59 59)⟩⟩,⟨⟨(R u1 Z92 1),(R u101 (R u65 Z1703 65) 101),Z3601,(R u1 Z92 1)⟩,⟨Z648,(R u57 Z2070 57),Z3875,Z648⟩,⟨(R u85 Z1073 85),Z2425,(R (R Z4022 u84 84) u100 100),(R u85 Z1073 85)⟩,⟨Z1496,(R u121 Z3144 121),(R Z4105 u100 100),Z1496⟩⟩,⟨⟨(R u12 Z161 12),Z1782,Z3656,(R u12 Z161 12)⟩,⟨(R u12 Z783 12),(R (R Z2191 u44 44) u59 59),(R Z3943 u84 84),(R u12 Z783 12)⟩,⟨(R u85 Z1170 85),(R (R Z2565 u52 52) u58 58),Z4040,(R u85 Z1170 85)⟩,⟨Z1540,Z3317,(R Z4125 u114 114),Z1540⟩⟩,⟨⟨(R u1 Z417 1),(R u37 Z1906 37),Z3721,(R u1 Z417 1)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u110 Z2365 110),Z3964,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u57 Z1242 57),Z2771,(R Z4058 u115 115),(R u57 Z1242 57)⟩,⟨Z1565,Z3436,(R Z4147 u114 114),Z1565⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u64 Z1615 64),Z3550,(R u65 Z27 65)⟩,⟨(R u12 Z522 12),Z2016,Z3820,(R u12 Z522 12)⟩,⟨Z990,Z2409,Z3995,Z990⟩,⟨(R u92 Z1421 92),(R u121 Z2940 121),Z4083,(R u92 Z1421 92)⟩⟩,⟨⟨(R u65 Z116 65),Z1726,Z3617,(R u65 Z116 65)⟩,⟨(R Z718 u74 74),(R u57 Z2083 57),Z3902,(R Z718 u74 74)⟩,⟨(R u21 Z1080 21),Z2430,(R (R Z4026 u84 84) u114 114),(R u21 Z1080 21)⟩,⟨Z1507,(R (R Z3206 u122 122) u128 128),(R Z4109 u100 100),Z1507⟩⟩,⟨⟨Z290,(R (R Z1814 u100 100) u115 115),Z3663,Z290⟩,⟨(R u12 Z790 12),(R (R Z2217 u108 108) u123 123),Z3948,(R u12 Z790 12)⟩,⟨Z1188,(R (R Z2618 u52 52) u59 59),Z4044,Z1188⟩,⟨Z1544,Z3322,Z4131,Z1544⟩⟩,⟨⟨(R u12 (R u10 Z463 10) 12),(R u110 (R u101 Z1936 101) 110),Z3760,(R u12 (R u10 Z463 10) 12)⟩,⟨Z883,(R u110 Z2369 110),Z3968,Z883⟩,⟨(R u121 Z1265 121),(R u120 Z2795 120),Z4065,(R u121 Z1265 121)⟩,⟨Z1572,Z3465,(R Z4153 u115 115),Z1572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u92 Z1643 92),Z3570,(R u1 Z39 1)⟩,⟨Z557,(R u120 Z2045 120),Z3825,Z557⟩,⟨(R (R Z1014 u28 28) u52 52),Z2414,(R Z4003 u115 115),(R (R Z1014 u28 28) u52 52)⟩,⟨(R u92 (R (R Z1441 u76 76) u84 84) 92),Z3105,(R Z4088 u114 114),(R u92 (R (R Z1441 u76 76) u84 84) 92)⟩⟩,⟨⟨Z141,Z1734,Z3632,Z141⟩,⟨Z762,(R u121 Z2102 121),Z3907,Z762⟩,⟨Z1128,(R (R Z2457 u44 44) u46 46),(R Z4032 u84 84),Z1128⟩,⟨Z1518,(R (R Z3258 u123 123) u128 128),Z4115,Z1518⟩⟩,⟨⟨Z336,(R (R Z1844 u44 44) u52 52),Z3690,Z336⟩,⟨Z805,(R Z2222 u123 123),Z3952,Z805⟩,⟨(R Z1206 u56 56),(R u37 (R u21 Z2716 21) 37),Z4050,(R Z1206 u56 56)⟩,⟨Z1549,Z3331,Z4135,Z1549⟩⟩,⟨⟨(R u12 (R u10 Z473 10) 12),(R u37 Z1959 37),Z3776,(R u12 (R u10 Z473 10) 12)⟩,⟨Z899,(R u110 Z2373 110),Z3972,Z899⟩,⟨(R (R Z1310 u28 28) u58 58),(R Z2830 u56 56),Z4069,(R (R Z1310 u28 28) u58 58)⟩,⟨Z1587,Z3510,Z4167,Z1587⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u37 (R u1 Z1677 1) 37),Z3578,(R u65 Z62 65)⟩,⟨Z621,(R u120 Z2053 120),Z3854,Z621⟩,⟨(R u85 Z1060 85),Z2418,(R Z4018 u84 84),(R u85 Z1060 85)⟩,⟨Z1470,(R u57 Z3124 57),Z4100,Z1470⟩⟩,⟨⟨(R u12 Z156 12),Z1771,Z3651,(R u12 Z156 12)⟩,⟨Z777,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3916,Z777⟩,⟨(R u21 Z1140 21),(R u57 Z2490 57),Z4036,(R u21 Z1140 21)⟩,⟨Z1532,(R u64 Z3267 64),Z4119,Z1532⟩⟩,⟨⟨Z404,(R u37 (R Z1888 u5 5) 37),Z3712,Z404⟩,⟨Z813,(R u110 Z2358 110),Z3956,Z813⟩,⟨(R u120 Z1228 120),(R u101 (R u85 Z2745 85) 101),Z4054,(R u120 Z1228 120)⟩,⟨Z1554,Z3341,(R (R Z4141 u114 114) u115 115),Z1554⟩⟩,⟨⟨Z512,(R u101 Z1985 101),Z3784,Z512⟩,⟨Z936,(R u110 Z2380 110),Z3976,Z936⟩,⟨(R (R Z1363 u28 28) u59 59),(R u120 (R u116 Z2891 116) 120),Z4073,(R (R Z1363 u28 28) u59 59)⟩,⟨Z1595,Z3517,Z1595,Z1595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1601,Z3545,(R u65 Z19 65)⟩,⟨(R u12 Z519 12),(R u101 Z1997 101),Z3810,(R u12 Z519 12)⟩,⟨Z946,Z2395,Z3985,Z946⟩,⟨(R u92 Z1368 92),(R u57 Z2927 57),(R Z4080 u100 100),(R u92 Z1368 92)⟩⟩,⟨⟨(R u1 Z102 1),(R u101 (R u65 Z1704 65) 101),Z3610,(R u1 Z102 1)⟩,⟨Z671,(R u57 Z2074 57),Z3881,Z671⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2426,(R Z4023 u84 84),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1500,Z3158,(R (R Z4106 u100 100) u114 114),Z1500⟩⟩,⟨⟨Z284,Z1785,Z3658,Z284⟩,⟨(R u12 Z784 12),(R (R Z2193 u44 44) u59 59),Z3944,(R u12 Z784 12)⟩,⟨Z1180,(R (R Z2615 u52 52) u59 59),Z4041,Z1180⟩,⟨Z1541,Z3318,(R Z4126 u115 115),Z1541⟩⟩,⟨⟨(R Z455 u74 74),(R u37 Z1908 37),Z3722,(R Z455 u74 74)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u110 Z2366 110),Z3965,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u57 Z1245 57),(R Z2777 u56 56),Z4060,(R u57 Z1245 57)⟩,⟨Z1566,Z3437,(R Z4148 u115 115),Z1566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1627 u28 28),Z3563,(R u65 Z32 65)⟩,⟨Z531,Z2022,Z3821,Z531⟩,⟨Z992,Z2411,Z3997,Z992⟩,⟨(R u124 (R u92 Z1424 92) 124),(R u121 Z2941 121),Z4084,(R u124 (R u92 Z1424 92) 124)⟩⟩,⟨⟨(R u65 Z118 65),Z1728,Z3618,(R u65 Z118 65)⟩,⟨Z724,(R u121 Z2093 121),Z3903,Z724⟩,⟨(R u21 Z1083 21),Z2435,(R (R Z4027 u84 84) u115 115),(R u21 Z1083 21)⟩,⟨Z1513,Z3211,(R Z4112 u100 100),Z1513⟩⟩,⟨⟨Z331,Z1822,Z3665,Z331⟩,⟨(R u12 Z794 12),(R (R Z2219 u108 108) u123 123),(R Z3949 u100 100),(R u12 Z794 12)⟩,⟨Z1193,(R (R Z2619 u52 52) u59 59),Z4045,Z1193⟩,⟨Z1545,Z3325,Z4132,Z1545⟩⟩,⟨⟨(R u12 (R u10 Z470 10) 12),(R u110 (R u101 Z1939 101) 110),Z3761,(R u12 (R u10 Z470 10) 12)⟩,⟨Z894,(R u110 Z2370 110),(R Z3969 u100 100),Z894⟩,⟨(R u121 Z1268 121),Z2806,Z4066,(R u121 Z1268 121)⟩,⟨Z1577,Z3488,Z4159,Z1577⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z1656 u128 128),Z3572,(R u10 (R u1 Z43 1) 10)⟩,⟨(R Z559 u76 76),Z2046,Z3830,(R Z559 u76 76)⟩,⟨(R (R Z1015 u28 28) u52 52),Z2415,Z4013,(R (R Z1015 u28 28) u52 52)⟩,⟨(R u21 Z1449 21),(R u57 Z3111 57),(R Z4089 u115 115),(R u21 Z1449 21)⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z1761 u100 100) u114 114),Z3635,(R u12 Z149 12)⟩,⟨Z772,(R u121 Z2106 121),Z3908,Z772⟩,⟨(R u21 Z1130 21),(R u110 Z2463 110),(R Z4033 u84 84),(R u21 Z1130 21)⟩,⟨Z1525,(R (R Z3259 u123 123) u128 128),(R Z4116 u114 114),Z1525⟩⟩,⟨⟨Z401,(R u37 Z1875 37),Z3696,Z401⟩,⟨Z806,(R u37 Z2287 37),(R Z3953 u114 114),Z806⟩,⟨(R u120 Z1218 120),(R u37 (R u21 Z2719 21) 37),Z4051,(R u120 Z1218 120)⟩,⟨Z1550,Z3335,Z4136,Z1550⟩⟩,⟨⟨(R u12 (R u10 Z474 10) 12),(R u37 Z1960 37),Z3780,(R u12 (R u10 Z474 10) 12)⟩,⟨Z904,(R u110 Z2374 110),(R Z3973 u114 114),Z904⟩,⟨(R (R Z1339 u74 74) u122 122),(R u120 Z2840 120),Z4070,(R (R Z1339 u74 74) u122 122)⟩,⟨Z1588,Z3512,Z1588,Z1588⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u37 (R u1 Z1678 1) 37),Z3579,(R u65 Z65 65)⟩,⟨(R Z640 u5 5),(R u120 Z2057 120),Z3861,(R Z640 u5 5)⟩,⟨(R u85 Z1062 85),Z2420,(R Z4019 u84 84),(R u85 Z1062 85)⟩,⟨(R u85 Z1475 85),(R u121 Z3132 121),Z4101,(R u85 Z1475 85)⟩⟩,⟨⟨(R u12 Z158 12),Z1773,Z3652,(R u12 Z158 12)⟩,⟨(R u12 Z778 12),(R (R (R Z2167 u74 74) u108 108) u122 122),Z3917,(R u12 Z778 12)⟩,⟨(R u21 Z1142 21),(R (R (R Z2537 u81 81) u114 114) u115 115),Z4037,(R u21 Z1142 21)⟩,⟨Z1533,(R u64 Z3268 64),Z4122,Z1533⟩⟩,⟨⟨Z405,(R u101 Z1889 101),Z3715,Z405⟩,⟨Z817,(R u110 Z2359 110),Z3959,Z817⟩,⟨(R Z1229 u84 84),(R u101 (R u85 Z2746 85) 101),Z4055,(R Z1229 u84 84)⟩,⟨Z1558,Z3432,(R Z4142 u114 114),Z1558⟩⟩,⟨⟨(R u12 Z515 12),(R u101 Z1986 101),Z3786,(R u12 Z515 12)⟩,⟨Z941,Z2382,Z3979,Z941⟩,⟨(R (R Z1364 u28 28) u59 59),(R u120 (R u116 Z2892 116) 120),Z4074,(R (R Z1364 u28 28) u59 59)⟩,⟨Z1597,Z3521,Z1597,Z1597⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1606,Z3546,(R u65 Z21 65)⟩,⟨(R u12 Z520 12),(R u101 Z1998 101),Z3813,(R u12 Z520 12)⟩,⟨Z954,Z2400,Z3987,Z954⟩,⟨(R u92 Z1373 92),(R u57 Z2928 57),Z4081,(R u92 Z1373 92)⟩⟩,⟨⟨(R u1 Z103 1),Z1712,Z3614,(R u1 Z103 1)⟩,⟨(R u10 Z677 10),(R u57 Z2076 57),(R Z3900 u84 84),(R u10 Z677 10)⟩,⟨(R u21 Z1077 21),Z2427,(R Z4024 u84 84),(R u21 Z1077 21)⟩,⟨Z1503,(R u64 Z3173 64),(R (R Z4107 u100 100) u115 115),Z1503⟩⟩,⟨⟨Z287,Z1787,Z3660,Z287⟩,⟨(R u12 Z788 12),(R (R Z2194 u44 44) u59 59),Z3945,(R u12 Z788 12)⟩,⟨Z1182,(R (R Z2616 u52 52) u59 59),(R Z4042 u114 114),Z1182⟩,⟨Z1542,Z3319,Z4127,Z1542⟩⟩,⟨⟨(R u12 (R u10 Z460 10) 12),(R u37 Z1911 37),Z3724,(R u12 (R u10 Z460 10) 12)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u110 Z2367 110),Z3966,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u57 Z1248 57),(R u120 Z2793 120),Z4063,(R u57 Z1248 57)⟩,⟨Z1570,Z3439,(R Z4149 u115 115),Z1570⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u92 Z1633 92),Z3564,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z551,Z2029,Z3823,Z551⟩,⟨(R (R Z1011 u28 28) u52 52),Z2412,Z3999,(R (R Z1011 u28 28) u52 52)⟩,⟨(R u124 (R u92 Z1427 92) 124),(R u121 Z2944 121),Z4086,(R u124 (R u92 Z1427 92) 124)⟩⟩,⟨⟨(R u65 Z127 65),Z1729,Z3619,(R u65 Z127 65)⟩,⟨Z747,(R u121 Z2096 121),Z3905,Z747⟩,⟨(R u21 Z1085 21),(R u64 Z2443 64),(R Z4028 u84 84),(R u21 Z1085 21)⟩,⟨Z1514,(R u64 Z3220 64),(R Z4113 u100 100),Z1514⟩⟩,⟨⟨Z334,(R (R Z1842 u44 44) u52 52),Z3668,Z334⟩,⟨(R u12 Z795 12),(R (R Z2220 u108 108) u123 123),Z3950,(R u12 Z795 12)⟩,⟨Z1199,Z2700,Z4048,Z1199⟩,⟨Z1546,Z3327,(R Z4133 u114 114),Z1546⟩⟩,⟨⟨(R u12 (R u10 Z471 10) 12),(R u110 (R u101 Z1940 101) 110),Z3763,(R u12 (R u10 Z471 10) 12)⟩,⟨Z896,(R u110 Z2371 110),Z3970,Z896⟩,⟨(R u121 Z1271 121),Z2823,(R Z4067 u100 100),(R u121 Z1271 121)⟩,⟨Z1582,Z3508,Z4160,Z1582⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R u37 (R u1 Z1666 1) 37),Z3574,(R u10 (R u1 Z44 1) 10)⟩,⟨(R u12 (R u10 Z566 10) 12),(R u120 Z2047 120),Z3835,(R u12 (R u10 Z566 10) 12)⟩,⟨(R u21 Z1050 21),Z2416,Z4015,(R u21 Z1050 21)⟩,⟨(R u21 Z1452 21),(R u57 Z3112 57),(R Z4090 u115 115),(R u21 Z1452 21)⟩⟩,⟨⟨(R u12 Z150 12),Z1765,Z3639,(R u12 Z150 12)⟩,⟨Z774,Z2112,Z3909,Z774⟩,⟨(R u21 Z1131 21),(R u110 Z2465 110),Z4034,(R u21 Z1131 21)⟩,⟨Z1529,(R (R Z3260 u123 123) u128 128),(R Z4117 u115 115),Z1529⟩⟩,⟨⟨Z402,(R u37 Z1879 37),Z3707,Z402⟩,⟨Z807,(R u110 (R u101 Z2304 101) 110),(R Z3954 u115 115),Z807⟩,⟨(R u120 Z1223 120),(R u101 (R u85 Z2736 85) 101),Z4052,(R u120 Z1223 120)⟩,⟨Z1552,Z3337,Z4139,Z1552⟩⟩,⟨⟨(R u12 (R u10 Z475 10) 12),(R u37 Z1970 37),Z3782,(R u12 (R u10 Z475 10) 12)⟩,⟨(R (R (R Z932 u81 81) u84 84) u114 114),(R u110 Z2375 110),(R Z3974 u115 115),(R (R (R Z932 u81 81) u84 84) u114 114)⟩,⟨Z1341,(R u120 Z2841 120),(R Z4071 u114 114),Z1341⟩,⟨Z1589,Z3514,Z1589,Z1589⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 (R u65 Z1692 65) 101),Z3591,(R u65 Z71 65)⟩,⟨Z645,Z2064,Z3866,Z645⟩,⟨(R u85 Z1064 85),Z2421,(R Z4020 u84 84),(R u85 Z1064 85)⟩,⟨(R u85 Z1484 85),(R u121 Z3137 121),(R Z4103 u100 100),(R u85 Z1484 85)⟩⟩,⟨⟨(R u12 Z159 12),Z1774,Z3653,(R u12 Z159 12)⟩,⟨Z780,Z2170,Z3940,Z780⟩,⟨(R u21 Z1144 21),(R (R Z2562 u52 52) u58 58),(R Z4038 u100 100),(R u21 Z1144 21)⟩,⟨Z1536,(R u64 Z3274 64),Z4123,Z1536⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R u101 Z1895 101),Z3716,(R u10 (R u1 Z408 1) 10)⟩,⟨Z818,(R u110 Z2361 110),Z3960,Z818⟩,⟨Z1235,Z2753,Z4056,Z1235⟩,⟨Z1559,Z3433,(R Z4143 u114 114),Z1559⟩⟩,⟨⟨(R u12 Z516 12),(R u101 Z1987 101),Z3789,(R u12 Z516 12)⟩,⟨Z943,Z2388,Z3980,Z943⟩,⟨(R (R Z1365 u28 28) u59 59),(R u120 (R u116 Z2904 116) 120),Z4077,(R (R Z1365 u28 28) u59 59)⟩,⟨Z1598,Z3522,Z1598,Z1598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1614,Z3547,(R u65 Z23 65)⟩,⟨(R u12 Z521 12),Z2011,Z3817,(R u12 Z521 12)⟩,⟨Z956,Z2401,(R Z3993 u100 100),Z956⟩,⟨(R Z1393 u123 123),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4082,(R Z1393 u123 123)⟩⟩,⟨⟨(R u1 Z104 1),Z1724,Z3616,(R u1 Z104 1)⟩,⟨(R u110 Z706 110),(R u57 Z2080 57),Z3901,(R u110 Z706 110)⟩,⟨(R u21 Z1078 21),Z2428,(R Z4025 u84 84),(R u21 Z1078 21)⟩,⟨Z1504,(R u110 Z3204 110),(R Z4108 u100 100),Z1504⟩⟩,⟨⟨Z288,Z1791,Z3661,Z288⟩,⟨(R u12 Z789 12),(R (R Z2195 u44 44) u59 59),Z3946,(R u12 Z789 12)⟩,⟨Z1187,(R Z2617 u52 52),(R Z4043 u115 115),Z1187⟩,⟨Z1543,Z3321,Z4128,Z1543⟩⟩,⟨⟨(R u12 (R u10 Z462 10) 12),(R u110 (R u101 Z1933 101) 110),Z3756,(R u12 (R u10 Z462 10) 12)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u110 Z2368 110),Z3967,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u57 Z1251 57),(R u120 Z2794 120),Z4064,(R u57 Z1251 57)⟩,⟨Z1571,Z3445,(R Z4152 u115 115),Z1571⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u92 Z1638 92),Z3568,(R u10 (R u1 Z37 1) 10)⟩,⟨Z556,(R Z2035 u56 56),Z3824,Z556⟩,⟨(R (R Z1013 u28 28) u52 52),Z2413,(R Z4001 u114 114),(R (R Z1013 u28 28) u52 52)⟩,⟨(R u124 (R u92 Z1433 92) 124),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4087 u114 114),(R u124 (R u92 Z1433 92) 124)⟩⟩,⟨⟨(R u65 Z129 65),Z1732,Z3620,(R u65 Z129 65)⟩,⟨Z756,(R u121 Z2100 121),(R Z3906 u100 100),Z756⟩,⟨(R u85 Z1104 85),(R u64 Z2455 64),(R Z4029 u84 84),(R u85 Z1104 85)⟩,⟨Z1516,Z3257,Z4114,Z1516⟩⟩,⟨⟨Z335,(R (R Z1843 u44 44) u52 52),Z3670,Z335⟩,⟨(R u12 Z796 12),(R (R Z2221 u108 108) u123 123),Z3951,(R u12 Z796 12)⟩,⟨(R Z1205 u56 56),(R u37 (R u21 Z2710 21) 37),Z4049,(R Z1205 u56 56)⟩,⟨Z1547,Z3328,(R Z4134 u115 115),Z1547⟩⟩,⟨⟨(R u12 (R u10 Z472 10) 12),Z1958,Z3775,(R u12 (R u10 Z472 10) 12)⟩,⟨Z898,(R u110 Z2372 110),Z3971,Z898⟩,⟨Z1288,Z2824,Z4068,Z1288⟩,⟨Z1583,Z3509,Z4161,Z1583⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 (R u1 Z1672 1) 37),Z3577,(R u1 Z45 1)⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R u120 Z2051 120),Z3841,(R (R (R u12 Z590 12) u28 28) u44 44)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2417,(R Z4017 u84 84),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u21 Z1462 21),(R u57 Z3118 57),Z4092,(R u21 Z1462 21)⟩⟩,⟨⟨(R u12 Z155 12),Z1770,Z3644,(R u12 Z155 12)⟩,⟨Z775,Z2117,(R Z3911 u115 115),Z775⟩,⟨(R u21 Z1133 21),(R (R Z2486 u108 108) u128 128),Z4035,(R u21 Z1133 21)⟩,⟨Z1530,(R (R Z3262 u123 123) u128 128),Z4118,Z1530⟩⟩,⟨⟨Z403,(R u37 Z1880 37),Z3708,Z403⟩,⟨Z812,(R u110 Z2356 110),Z3955,Z812⟩,⟨(R u120 Z1224 120),(R u101 (R u85 Z2742 85) 101),(R Z4053 u100 100),(R u120 Z1224 120)⟩,⟨Z1553,Z3339,Z4140,Z1553⟩⟩,⟨⟨(R u10 Z478 10),(R u37 Z1972 37),Z3783,(R u10 Z478 10)⟩,⟨(R (R (R Z933 u81 81) u84 84) u114 114),(R u110 Z2379 110),Z3975,(R (R (R Z933 u81 81) u84 84) u114 114)⟩,⟨Z1358,(R u120 (R u116 Z2886 116) 120),(R Z4072 u115 115),Z1358⟩,⟨Z1592,Z3515,Z1592,Z1592⟩⟩⟩,⟨⟨⟨Z88,(R u101 (R u65 Z1698 65) 101),Z3596,Z88⟩,⟨Z647,(R u57 Z2067 57),Z3868,Z647⟩,⟨(R u85 Z1068 85),Z2424,(R Z4021 u84 84),(R u85 Z1068 85)⟩,⟨(R u85 Z1487 85),(R u121 Z3143 121),(R Z4104 u100 100),(R u85 Z1487 85)⟩⟩,⟨⟨Z160,Z1775,Z3654,Z160⟩,⟨(R u12 Z782 12),Z2181,Z3941,(R u12 Z782 12)⟩,⟨(R u85 Z1157 85),(R (R Z2563 u52 52) u58 58),Z4039,(R u85 Z1157 85)⟩,⟨Z1539,(R u64 Z3280 64),Z4124,Z1539⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R u101 (R Z1904 u69 69) 101),Z3718,(R u10 (R u1 Z415 1) 10)⟩,⟨Z819,(R u110 Z2362 110),(R Z3963 u84 84),Z819⟩,⟨(R u57 Z1239 57),Z2770,(R Z4057 u114 114),(R u57 Z1239 57)⟩,⟨Z1560,Z3434,(R Z4146 u114 114),Z1560⟩⟩,⟨⟨(R u12 Z517 12),(R u101 Z1995 101),Z3791,(R u12 Z517 12)⟩,⟨Z944,Z2389,(R Z3981 u84 84),Z944⟩,⟨(R (R Z1366 u28 28) u59 59),(R (R u120 Z2909 120) u128 128),Z4078,(R (R Z1366 u28 28) u59 59)⟩,⟨Z1599,Z3524,Z1599,Z1599⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
