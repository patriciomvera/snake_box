import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2544196 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15301640227) (lf 57349) (lf 57349)) (lf 3959857203) (lf 1108007568553951382) (lf 141304358985967)) (node (node (lf 110512261243017) (lf 15301640259) (lf 110512261243017) (lf 110512261243017)) (lf 139100906021021) (lf 1144036915530088654) (lf 3162411)) (node (lf 10404224882845128286226) (lf 98530627489893313900199942) (lf 909419) (lf 3375461)) (node (lf 26940786663461) (lf 5302181903) (lf 9445818464107209818288) (lf 105563317338136))) (node (node (node (lf 4630814725) (lf 12215189544) (lf 4630814725) (lf 4630814725)) (lf 846776247694688404) (lf 68725987057741) (lf 141304358969537)) (node (node (lf 82814444134824463330082835) (lf 15772336214) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 140200686117051) (lf 1876069) (lf 3350935)) (node (lf 4362330129) (lf 40136939708425) (lf 110016382146554406048989228) (lf 3375473)) (node (lf 4094042157) (lf 62128917192783) (lf 1859795) (lf 10940022812))) (node (node (node (lf 4765048839) (lf 12886392896) (lf 4765048839) (lf 4765048839)) (lf 16711590057) (lf 139103322218701) (lf 3162371)) (node (node (lf 12147925139) (lf 139653278580836) (lf 12147925139) (lf 12147925139)) (lf 1597507) (lf 1612345298024710182) (lf 3424585)) (node (lf 1351843) (lf 1044949476249731208) (lf 62129856897103) (lf 3473789)) (node (lf 7449600047) (lf 123709085556881) (lf 8523849851) (lf 1490974))) (node (node (node (lf 22541666230281) (lf 109964048269376) (lf 22541666230281) (lf 22541666230281)) (lf 16845889723) (lf 69825364451415) (lf 3473689)) (node (lf 100615582834835) (lf 125907840344261) (lf 136904835915977) (lf 3490135)) (node (lf 6641602578041397330052) (lf 7315628109) (lf 9372026984762365821102) (lf 109960827043856)) (node (lf 35737416572945) (lf 14832787605) (lf 1711436586065559612) (lf 11275624488)))) (node (node (node (node (lf 1335429) (lf 1925155) (lf 1335429) (lf 1335429)) (lf 12282388627) (lf 6241869907) (lf 9445881521099734106334)) (node (node (lf 112710479126669) (lf 16107044931) (lf 112710479126669) (lf 112710479126669)) (lf 139100905971869) (lf 6510321745) (lf 3309867)) (node (lf 119859250946194) (lf 113812943986823) (lf 1958123) (lf 3506533)) (node (lf 1333091880732491784) (lf 14027448519) (lf 1007699) (lf 117657945423896))) (node (node (node (lf 11074117765) (lf 123156577386536) (lf 11074117765) (lf 11074117765)) (lf 9076653868811560468630) (lf 12839492374438441861148) (lf 141304224751857)) (node (node (lf 14161191059) (lf 15033262176) (lf 14161191059) (lf 14161191059)) (lf 140200551866551) (lf 1603340847750348836) (lf 3522881)) (node (lf 6509797393) (lf 1477224663142154248) (lf 139104396091597) (lf 3482023)) (node (lf 15906250925) (lf 62127843385361) (lf 16712130791) (lf 13087506460))) (node (node (node (lf 13355786375) (lf 14362787926) (lf 13355786375) (lf 13355786375)) (lf 16711491737) (lf 14832738461) (lf 3252619)) (node (node (lf 12147957909) (lf 16107044971) (lf 12147957909) (lf 12147957909)) (lf 811075) (lf 131407143297191) (lf 3162443)) (node (lf 1351717) (lf 1695949) (lf 69826438291535) (lf 3383707)) (node (lf 12819226791) (lf 132506252353681) (lf 8523833403) (lf 13422362654))) (node (node (node (lf 84122371432583) (lf 126456722931776) (lf 84122371432583) (lf 84122371432583)) (lf 35738222026805) (lf 105785658228184424664121374) (lf 3326235)) (node (lf 118209782145171) (lf 15369609413) (lf 136904835899593) (lf 3178845)) (node (lf 56628003282983) (lf 14027432077) (lf 62129722499121) (lf 9664552976)) (node (lf 91882494649641645491191824) (lf 14094467220) (lf 139104127525053) (lf 1491107)))) (node (node (node (node (lf 1597575) (lf 16107462768) (lf 1597575) (lf 1597575)) (lf 1387141674136125460) (lf 14832853147) (lf 9445881518900173848766)) (node (node (lf 113261375774854) (lf 16912449603) (lf 113261375774854) (lf 113261375774854)) (lf 9298023808194401632412) (lf 140752589668572) (lf 3391797)) (node (lf 990895282651873428) (lf 127008023109831) (lf 68727060930661) (lf 3424615)) (node (lf 10994736881380318609442) (lf 14966972615) (lf 679987) (lf 10201423896))) (node (node (node (lf 13221798021) (lf 13087703092) (lf 13221798021) (lf 13221798021)) (lf 12953510057) (lf 139103322218715) (lf 141304224686273)) (node (node (lf 1220629) (lf 138553498501216) (lf 1220629) (lf 1220629)) (lf 1581121) (lf 1062977070778040484) (lf 3293509)) (node (lf 6510092313) (lf 114912455614601) (lf 139104127590573) (lf 3252619)) (node (lf 15906349229) (lf 132505178595529) (lf 17114783959) (lf 125354795368476))) (node (node (node (lf 13356032135) (lf 1491051) (lf 13356032135) (lf 13356032135)) (lf 1116998272919339160) (lf 1826911) (lf 3416479)) (node (node (lf 6641530511650192507012) (lf 16644964464) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1859779) (lf 9076843046387410583718) (lf 3293515)) (node (lf 55528894308389) (lf 1794255) (lf 132507192058063) (lf 3506559)) (node (lf 16040452239) (lf 6107619411) (lf 17114816731) (lf 15435874334))) (node (node (node (lf 110512261111943) (lf 16644571200) (lf 110512261111943) (lf 110512261111943)) (lf 68723839311925) (lf 140202833862871) (lf 3227943)) (node (lf 1253401) (lf 1630279) (lf 136905372803241) (lf 3318163)) (node (lf 96218610196615) (lf 15906611405) (lf 1657386792661942320) (lf 139647641436176)) (node (lf 132503030849681) (lf 1540282755446358086) (lf 1139548160517701820) (lf 1335363)))) (node (node (node (node (lf 1409359877) (lf 16912769148) (lf 1409359877) (lf 1409359877)) (lf 12148170917) (lf 1810525) (lf 141304359002337)) (node (node (lf 936845489248256136) (lf 125357748158536) (lf 936845489248256136) (lf 936845489248256136)) (lf 69823350956063) (lf 1859683) (lf 3522869)) (node (lf 6509813789) (lf 8486430125394151096454) (lf 68727060930605) (lf 3178861)) (node (lf 1925295) (lf 14966972559) (lf 2023635) (lf 138548666662936))) (node (node (node (lf 2617319431) (lf 15772057652) (lf 2617319431) (lf 2617319431)) (lf 16711606441) (lf 139103053766813) (lf 141303956119745)) (node (node (lf 10182728842672787832836) (lf 15772450916) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1441187619047702576) (lf 1892455) (lf 3293511)) (node (lf 303139) (lf 936859236700815496) (lf 9298240007368015970476) (lf 3375485)) (node (lf 4228259887) (lf 123709085556937) (lf 16577650871) (lf 139648446742556))) (node (node (node (lf 40134925950983) (lf 16912924796) (lf 40134925950983) (lf 40134925950983)) (lf 12819341499) (lf 69825498701911) (lf 3178773)) (node (node (lf 47830433718279) (lf 17047683198) (lf 47830433718279) (lf 47830433718279)) (lf 55530236715013) (lf 136904835916005) (lf 3359063)) (node (lf 125905692598437) (lf 6241787981) (lf 140203773452495) (lf 9663922192)) (node (lf 62125695688745) (lf 1728659) (lf 2072701) (lf 2031646))) (node (node (node (lf 110511187370117) (lf 13423370312) (lf 110511187370117) (lf 110511187370117)) (lf 68723570810909) (lf 1008928926708973774) (lf 3424553)) (node (lf 1677893641) (lf 47833655336967) (lf 9150634525732254580904) (lf 3473761)) (node (lf 127005875364007) (lf 1695823) (lf 141303419347153) (lf 10939990040)) (node (lf 132504104607889) (lf 122609976533143) (lf 1720444884832075870) (lf 14362001443))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15302156388) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3557187603) (lf 1108003719927611542) (lf 141304358887647)) (node (node (lf 6198790635083801870468) (lf 15302418532) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 106115557073053) (lf 1843297) (lf 3195179)) (node (lf 10404369013426501156891) (lf 98531217785703672605851654) (lf 876643) (lf 3391845)) (node (lf 1333091880732508196) (lf 7449862223) (lf 9445818464106941382832) (lf 10201096216))) (node (node (node (lf 10000343173) (lf 105564391079976) (lf 10000343173) (lf 10000343173)) (lf 12282388647) (lf 68725987057693) (lf 141304358904033)) (node (node (lf 10134659219) (lf 16644751446) (lf 10134659219) (lf 10134659219)) (lf 106115691372719) (lf 1603340847750594628) (lf 3375425)) (node (lf 6510092319) (lf 44535120437257) (lf 139104396091621) (lf 3408241)) (node (lf 7315267629) (lf 62127843418185) (lf 1728691) (lf 98966515908636))) (node (node (node (lf 9597689991) (lf 1491011) (lf 9597689991) (lf 9597689991)) (lf 16711590041) (lf 123709890863261) (lf 3187075)) (node (node (lf 86321931657349) (lf 131956831289446) (lf 86321931657349) (lf 86321931657349)) (lf 565315) (lf 1612349146650951718) (lf 3457353)) (node (lf 1368227) (lf 647245) (lf 62129856897071) (lf 3506557)) (node (lf 11879702695) (lf 132506252353737) (lf 8389615707) (lf 12885426206))) (node (node (node (lf 40133852274697) (lf 117660629778496) (lf 40133852274697) (lf 40133852274697)) (lf 12550824091) (lf 52232909938719) (lf 3490073)) (node (lf 100615582834823) (lf 15369576645) (lf 136904835915945) (lf 3539287)) (node (lf 8412490009117514285188) (lf 14027432133) (lf 9372022478413690945710) (lf 123154966773776)) (node (lf 62126769446953) (lf 14161584277) (lf 1711436585126035516) (lf 12080021539)))) (node (node (node (node (lf 1597573) (lf 1335403) (lf 1597573) (lf 1597573)) (lf 6863008549520194945170) (lf 104576584825608357357961242) (lf 9445881521099734106302)) (node (node (lf 918828891648401540) (lf 16107724912) (lf 918828891648401540) (lf 918828891648401540)) (lf 139100905906333) (lf 1585320401457348688) (lf 3326251)) (node (lf 1286173) (lf 127008023060679) (lf 1925347) (lf 3539301)) (node (lf 97318121808009) (lf 14966989007) (lf 1007667) (lf 123155503644696))) (node (node (node (lf 13221601413) (lf 16644374568) (lf 13221601413) (lf 13221601413)) (lf 12953510069) (lf 12839492372788972978204) (lf 141304224751841)) (node (node (lf 12013723795) (lf 15772418144) (lf 12013723795) (lf 12013723795)) (lf 140200551833775) (lf 130307766132933) (lf 3547567)) (node (lf 6510092317) (lf 1477224663142137864) (lf 139104396091565) (lf 3506545)) (node (lf 12684992677) (lf 62128917192721) (lf 16712130775) (lf 109961632350236))) (node (node (node (lf 13355835527) (lf 15033876576) (lf 13355835527) (lf 13355835527)) (lf 864791196094234776) (lf 16980353181) (lf 3293443)) (node (node (lf 10537312389) (lf 16108052592) (lf 10537312389) (lf 10537312389)) (lf 1614019) (lf 9076870068535266394310) (lf 3195211)) (node (lf 29140078370853) (lf 1679555) (lf 69826438291503) (lf 3408255)) (node (lf 11745419407) (lf 8855378520966094717072) (lf 17114833147) (lf 14362001438))) (node (node (node (lf 92918464454791) (lf 12885778496) (lf 92918464454791) (lf 92918464454791)) (lf 68723570860085) (lf 123710025195735) (lf 3211553)) (node (lf 118209782145159) (lf 13758931077) (lf 136904835899561) (lf 3277149)) (node (lf 56627600613383) (lf 14832738501) (lf 1657386792662171728) (lf 131951059927056)) (node (lf 97318524493969) (lf 120960373522580) (lf 1153060609606910172) (lf 12885426211)))) (node (node (node (node (lf 1335443) (lf 2031651) (lf 1335443) (lf 1335443)) (lf 1387137825643986964) (lf 16846151899) (lf 9408965512754617893054)) (node (node (lf 792713258540826760) (lf 16913031292) (lf 792713258540826760) (lf 792713258540826760)) (lf 1564735) (lf 1153045214564942032) (lf 3424565)) (node (lf 990895282651824268) (lf 127007486173319) (lf 62129722662989) (lf 3457383)) (node (lf 1433773) (lf 16040714439) (lf 1666398938913718322) (lf 15771828248))) (node (node (node (lf 7231862348606289805445) (lf 109963242962996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12953510041) (lf 123709890977949) (lf 141304224555201)) (node (node (lf 29138736029715) (lf 139653010145376) (lf 29138736029715) (lf 29138736029715)) (lf 35738356260913) (lf 1044961022799544484) (lf 3342661)) (node (lf 6510092305) (lf 128107132035269) (lf 130307497500845) (lf 3449251)) (node (lf 15906218125) (lf 114912858284177) (lf 17114783927) (lf 131951865233436))) (node (node (node (lf 7305658333200028598407) (lf 1925302) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1116998272785121432) (lf 53332690034775) (lf 3547567)) (node (node (lf 1237015) (lf 138554572243056) (lf 1237015) (lf 1237015)) (lf 1613893) (lf 9076870068535266164902) (lf 3342667)) (node (lf 55528088969221) (lf 1794243) (lf 132507192058031) (lf 3539327)) (node (lf 8781505959783715618958) (lf 5839151123) (lf 17114816699) (lf 876574))) (node (node (node (lf 84122371432581) (lf 138551351017536) (lf 84122371432581) (lf 84122371432581)) (lf 68723839311917) (lf 140202833862863) (lf 3309863)) (node (lf 1677910037) (lf 47834058006599) (lf 132506789159081) (lf 3375457)) (node (lf 127005338443943) (lf 14832738445) (lf 1657386792527724592) (lf 85772107743256)) (node (lf 97318390276241) (lf 1540282755446358038) (lf 1153060608667254972) (lf 1597603)))) (node (node (node (node (lf 4630585349) (lf 17046683683) (lf 4630585349) (lf 4630585349)) (lf 12685058213) (lf 68725987057755) (lf 141304359002305)) (node (node (lf 936845489248239752) (lf 16644636744) (lf 936845489248239752) (lf 936845489248239752)) (lf 69823216705567) (lf 6913040483) (lf 3277117)) (node (lf 2080579601) (lf 8486466157489704943750) (lf 62129722466349) (lf 3244399)) (node (lf 1532067) (lf 16040714383) (lf 2056419) (lf 139648178307096))) (node (node (node (lf 4764803079) (lf 131953475846196) (lf 4764803079) (lf 4764803079)) (lf 16711606425) (lf 15101305037) (lf 141303419248833)) (node (node (lf 86321931657363) (lf 131956697071716) (lf 86321931657363) (lf 86321931657363)) (lf 12953559217) (lf 61029808136231) (lf 3342663)) (node (lf 319523) (lf 8560226109437932765320) (lf 9298226494919463764140) (lf 3391869)) (node (lf 7449485359) (lf 132505178579145) (lf 17249018089) (lf 1335326))) (node (node (node (lf 22541666164741) (lf 17047142526) (lf 22541666164741) (lf 22541666164741)) (lf 12685107379) (lf 53332690001951) (lf 3211543)) (node (node (lf 47830836371475) (lf 139654889193596) (lf 47830836371475) (lf 47830836371475)) (lf 11953832472922519257092) (lf 128108608659657) (lf 3408215)) (node (lf 125906229502117) (lf 7315529805) (lf 140203773452463) (lf 9663963152)) (node (lf 35737416605737) (lf 14698602707) (lf 68726792364093) (lf 16912449566))) (node (node (node (lf 110512261111941) (lf 14362894422) (lf 110512261111941) (lf 110512261111941)) (lf 95509714830349899919622172) (lf 1144037465621479638) (lf 3457321)) (node (lf 1261021641035644936) (lf 56629748359175) (lf 9150666052579047833768) (lf 3490145)) (node (lf 127005875298439) (lf 6376005711) (lf 9445818464107210014928) (lf 92369177608216)) (node (lf 7084346957107568115856) (lf 135804653068439) (lf 1720444884832075838) (lf 14362632278))))) (node (node (node (node (node (lf 1106053) (lf 15435874339) (lf 1106053) (lf 1106053)) (lf 12282405043) (lf 1108007568553853078) (lf 140204578824383)) (node (node (lf 86321394720901) (lf 15436636262) (lf 86321394720901) (lf 86321394720901)) (lf 139101174472877) (lf 53332690051153) (lf 3244331)) (node (lf 120407060603027) (lf 118211393167559) (lf 1007723) (lf 3424613)) (node (lf 1333088032240467976) (lf 7449731087) (lf 9445818463007429755056) (lf 13087473688))) (node (node (node (lf 11074084997) (lf 13087604776) (lf 11074084997) (lf 11074084997)) (lf 12819292311) (lf 68725718491165) (lf 141304358904001)) (node (node (lf 10403094675) (lf 125359358771296) (lf 10403094675) (lf 10403094675)) (lf 140200686117047) (lf 1603340847750594596) (lf 3408193)) (node (lf 4362313753) (lf 1477224663142154308) (lf 132507057823949) (lf 3441009)) (node (lf 11879686309) (lf 62128917192781) (lf 1126035161941164210) (lf 12215091228))) (node (node (node (lf 10134560903) (lf 1597622) (lf 10134560903) (lf 10134560903)) (lf 16711688361) (lf 139103322218653) (lf 3195139)) (node (node (lf 10537345173) (lf 16644882534) (lf 10537345173) (lf 10537345173)) (lf 581699) (lf 128108608413863) (lf 3490121)) (node (lf 1466531) (lf 745549) (lf 69826572574799) (lf 3539325)) (node (lf 12819243183) (lf 123709085524113) (lf 8389615675) (lf 548894))) (node (node (node (lf 40134926016521) (lf 123158187999296) (lf 40134926016521) (lf 40134926016521)) (lf 16845856923) (lf 69825364418639) (lf 3522841)) (node (lf 118207768879239) (lf 13490495621) (lf 136905372803301) (lf 3359067)) (node (lf 8412526037914533249156) (lf 14832771277) (lf 1974385) (lf 125353990062096)) (node (lf 62125695639569) (lf 14765670596) (lf 139105067180221) (lf 12080930868)))) (node (node (node (node (lf 1204359) (lf 1925283) (lf 1204359) (lf 1204359)) (lf 1482805) (lf 14967087323) (lf 9445881521099733975230)) (node (node (lf 96216999387271) (lf 2031683) (lf 96216999387271) (lf 96216999387271)) (lf 7084401006900703232156) (lf 1153045214564942032) (lf 3178801)) (node (lf 121508719730829) (lf 118210990497927) (lf 2056427) (lf 3359079)) (node (lf 11342749833) (lf 16040730831) (lf 811091) (lf 125354526933016))) (node (node (node (lf 11074183301) (lf 12215287860) (lf 11074183301) (lf 11074183301)) (lf 12282405017) (lf 12839492374438441746460) (lf 141304224751809)) (node (node (lf 14161207443) (lf 131956428636256) (lf 14161207443) (lf 14161207443)) (lf 864796144299327662) (lf 130307497435301) (lf 3178821)) (node (lf 4362280977) (lf 114912455614661) (lf 132507057627309) (lf 3359091)) (node (lf 11611185293) (lf 101553901350691461298487312) (lf 16712130743) (lf 117658213859356))) (node (node (node (lf 11208417415) (lf 15302312036) (lf 11208417415) (lf 11208417415)) (lf 1116998272919437480) (lf 139103053652125) (lf 3326211)) (node (node (lf 12147990677) (lf 2031723) (lf 12147990677) (lf 12147990677)) (lf 1630403) (lf 9076870068535266394278) (lf 3244363)) (node (lf 55528357437477) (lf 1794253) (lf 110620845065368920025317422) (lf 3441023)) (node (lf 16040452263) (lf 8855446076609906966672) (lf 16980599003) (lf 15033171998))) (node (node (node (lf 110510650499207) (lf 15772155968) (lf 110510650499207) (lf 110510650499207)) (lf 35738221977645) (lf 140202833862875) (lf 3277089)) (node (lf 819738705199775878) (lf 15369543813) (lf 128108474212521) (lf 3293533)) (node (lf 10846892702916925472774) (lf 15906480325) (lf 1657386792662171696) (lf 16644177936)) (node (lf 106114751783057) (lf 14765555860) (lf 1153060609606910140) (lf 12886237248)))) (node (node (node (node (lf 1597587) (lf 2031779) (lf 1597587) (lf 1597587)) (lf 1387141674136010772) (lf 14967070875) (lf 141304359002361)) (node (node (lf 936828446616682632) (lf 17047249022) (lf 936828446616682632) (lf 936828446616682632)) (lf 69823350956091) (lf 140752589668560) (lf 3473717)) (node (lf 2080612377) (lf 127008023044231) (lf 62129722662957) (lf 3506535)) (node (lf 1532077) (lf 13893165199) (lf 2056439) (lf 131951596797976))) (node (node (node (lf 1105927) (lf 117659824472116) (lf 1105927) (lf 1105927)) (lf 16711688375) (lf 16980353243) (lf 141303956250849)) (node (node (lf 29139004497941) (lf 126459138850916) (lf 29139004497941) (lf 29139004497941)) (lf 4362592317) (lf 1062975421309026468) (lf 3211591)) (node (lf 10625756967207314882576) (lf 128106595131529) (lf 139104127393965) (lf 3187075)) (node (lf 8707709976289488437388) (lf 132506252353743) (lf 16577781975) (lf 16644276252))) (node (node (node (lf 1122313) (lf 16107618416) (lf 1122313) (lf 1122313)) (lf 1531963) (lf 69825498701915) (lf 3383707)) (node (node (lf 47830433718291) (lf 139654083887216) (lf 47830433718291) (lf 47830433718291)) (lf 55530505183301) (lf 9076870067985174806694) (lf 3359055)) (node (lf 29140078338053) (lf 1053962173398220994) (lf 140203907735759) (lf 83572547584016)) (node (lf 1450033) (lf 1761491) (lf 16846119099) (lf 1925150))) (node (node (node (lf 92918464454789) (lf 139650862661696) (lf 92918464454789) (lf 92918464454789)) (lf 33538661785629) (lf 140202699612375) (lf 3375401)) (node (lf 13745439023113) (lf 56630151028807) (lf 136904835670185) (lf 3408225)) (node (lf 127005875314855) (lf 15906480269) (lf 132507192107217) (lf 10200793112)) (node (lf 132504104607917) (lf 1540278906820018198) (lf 2089087) (lf 13422362659)))) (node (node (node (node (lf 2483200005) (lf 17046986878) (lf 2483200005) (lf 2483200005)) (lf 12685058197) (lf 53332555816989) (lf 141304358969585)) (node (node (lf 1204243) (lf 139651399532616) (lf 1204243) (lf 1204243)) (lf 11732417495893935505438) (lf 15504023779) (lf 3211583)) (node (lf 4362330137) (lf 1646665) (lf 68726792429645) (lf 3285391)) (node (lf 1053944579064430754) (lf 1712209) (lf 2056403) (lf 10469228572))) (node (node (node (lf 2617434119) (lf 16644472884) (lf 2617434119) (lf 2617434119)) (lf 12953493657) (lf 16980386013) (lf 9482770506747171700928)) (node (node (lf 10268876947) (lf 16644866148) (lf 10268876947) (lf 10268876947)) (lf 17248559281) (lf 1612349146651181126) (lf 3375433)) (node (lf 417827) (lf 1044945627757707400) (lf 1957999) (lf 3416479)) (node (lf 4228243495) (lf 114912724066449) (lf 140754200477928) (lf 11274616862))) (node (node (node (lf 40133852209157) (lf 12885450816) (lf 40133852209157) (lf 40133852209157)) (lf 12685107355) (lf 69825498701903) (lf 3375385)) (node (lf 47830836371463) (lf 11953940561512599404548) (lf 136905372803303) (lf 3424599)) (node (lf 125905692565637) (lf 6241755205) (lf 131407143362735) (lf 12214992912)) (node (lf 62125695672361) (lf 14430134419) (lf 1711436586065690716) (lf 17046683678))) (node (node (node (lf 110511187435657) (lf 15033172035) (lf 110511187435657) (lf 110511187435657)) (lf 106115557187741) (lf 1144037465621479630) (lf 3506473)) (node (lf 84122707067016) (lf 56630687948871) (lf 9150666052578913616040) (lf 3514795)) (node (lf 6715398561535624495238) (lf 6375989319) (lf 9445818464107210014896) (lf 98966247473176)) (node (lf 8855301943827497320616) (lf 1108007568553951430) (lf 1720444884831944766) (lf 15033172003))))) (node (node (node (node (node (lf 1204357) (lf 15436374118) (lf 1204357) (lf 1204357)) (lf 12148170899) (lf 6376104027) (lf 140204578693311)) (node (node (lf 95118293082253) (lf 1597547) (lf 95118293082253) (lf 95118293082253)) (lf 139101174472861) (lf 6510338141) (lf 3260715)) (node (lf 102265051635858) (lf 127007486189767) (lf 1941739) (lf 3457381)) (node (lf 1333091880732508168) (lf 100949364644900102929432590) (lf 1007715) (lf 109961363914776))) (node (node (node (lf 13221568645) (lf 117659019165736) (lf 13221568645) (lf 13221568645)) (lf 12282290327) (lf 12839366271999406604316) (lf 141304358772929)) (node (node (lf 12013707411) (lf 126458870415456) (lf 12013707411) (lf 12013707411)) (lf 140200686117039) (lf 1603336999258325028) (lf 3440961)) (node (lf 6509797401) (lf 1477220814650114056) (lf 132507057823917) (lf 3457393)) (node (lf 12685025453) (lf 62128917192777) (lf 17114800375) (lf 105563585773596))) (node (node (node (lf 11208302727) (lf 13423263816) (lf 11208302727) (lf 11208302727)) (lf 16711688345) (lf 16980353229) (lf 3227907)) (node (node (lf 10268876933) (lf 139653412798566) (lf 10268876933) (lf 10268876933)) (lf 680003) (lf 127008828350631) (lf 3539273)) (node (lf 1859747) (lf 12175328519692063703106) (lf 69826572574767) (lf 3359103)) (node (lf 11879702671) (lf 132505178546321) (lf 8523833435) (lf 1597470))) (node (node (node (lf 40134926082057) (lf 125357211287616) (lf 40134926082057) (lf 40134926082057)) (lf 1548349) (lf 69825364418591) (lf 3195163)) (node (lf 118209782161559) (lf 125907571875973) (lf 132506789388489) (lf 3391835)) (node (lf 1368103) (lf 15906513101) (lf 62129856946257) (lf 126453501706256)) (node (lf 91880723694654925561987088) (lf 14765670548) (lf 141304224653533) (lf 1490979)))) (node (node (node (node (lf 1335431) (lf 16107044899) (lf 1335431) (lf 1335431)) (lf 1387141674136125476) (lf 16846135515) (lf 9445881521099197104318)) (node (node (lf 113811198713999) (lf 2031811) (lf 113811198713999) (lf 113811198713999)) (lf 9298023808194401697964) (lf 123709958095056) (lf 3375413)) (node (lf 990878240020267148) (lf 127007083520135) (lf 1941613) (lf 3408231)) (node (lf 8560081976655523119240) (lf 14027448463) (lf 811059) (lf 126454038577176))) (node (node (node (lf 13221666949) (lf 105565196386356) (lf 13221666949) (lf 13221666949)) (lf 16711606453) (lf 15101305051) (lf 141304224686305)) (node (node (lf 7748434236364146507923) (lf 16644833376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1144019321196298414) (lf 1062977070778040516) (lf 3227973)) (node (lf 6509764625) (lf 110514274869385) (lf 139104127590605) (lf 3391859)) (node (lf 15906218149) (lf 123709085573321) (lf 17114783975) (lf 123155772080156))) (node (node (node (lf 13355901063) (lf 15436529766) (lf 13355901063) (lf 13355901063)) (lf 1116992775226982552) (lf 9298167940976811278492) (lf 3350935)) (node (node (lf 12147925125) (lf 2031851) (lf 12147925125) (lf 12147925125)) (lf 1728707) (lf 8781695141208057757862) (lf 3260747)) (node (lf 29139809902597) (lf 1695939) (lf 140203907735783) (lf 3473791)) (node (lf 16040583343) (lf 1728595) (lf 16980598971) (lf 15301640222))) (node (node (node (lf 110511187370119) (lf 131954281152576) (lf 110511187370119) (lf 110511187370119)) (lf 35738221977629) (lf 123710025162959) (lf 3211559)) (node (lf 963870385950048390) (lf 8412634141899923931268) (lf 136905372803273) (lf 3211615)) (node (lf 10847144907794593103878) (lf 13758931085) (lf 13577312605488510795824) (lf 138548129792016)) (node (lf 132504104607919) (lf 1761367) (lf 1153060609606779068) (lf 1597475)))) (node (node (node (node (lf 873787397950718084) (lf 16912449571) (lf 873787397950718084) (lf 873787397950718084)) (lf 12685058227) (lf 9224371956933029675162) (lf 141304359002353)) (node (node (lf 936845489248256140) (lf 123158724870216) (lf 936845489248256140) (lf 936845489248256140)) (lf 69823350956079) (lf 140752589652176) (lf 3506485)) (node (lf 4362330141) (lf 7896134315035445444742) (lf 68727060930637) (lf 3539303)) (node (lf 1532079) (lf 16040845519) (lf 2023651) (lf 16644243480))) (node (node (node (lf 1543577607) (lf 123157382692916) (lf 1543577607) (lf 1543577607)) (lf 12282306713) (lf 14832853149) (lf 141303956250817)) (node (node (lf 29138736029701) (lf 15301697636) (lf 29138736029701) (lf 29138736029701)) (lf 4362592305) (lf 1062977070777794724) (lf 3227975)) (node (lf 1335331) (lf 1044949476249747652) (lf 8855504637150434525356) (lf 3219847)) (node (lf 3288719399) (lf 123709085573265) (lf 16577781943) (lf 138548935098396))) (node (node (node (lf 22541666164743) (lf 2031798) (lf 22541666164743) (lf 22541666164743)) (lf 4228341787) (lf 53332690001999) (lf 3391763)) (node (node (lf 47830836387863) (lf 16913465468) (lf 47830836387863) (lf 47830836387863)) (lf 42336097181701) (lf 132506789404901) (lf 3178833)) (node (lf 55528894341157) (lf 5436448837) (lf 140203907735727) (lf 85771570872336)) (node (lf 35737416622121) (lf 1794259) (lf 9372081034554964132026) (lf 16107044894))) (node (node (node (lf 110510650499205) (lf 13422362691) (lf 110510650499205) (lf 110510650499205)) (lf 68723570810925) (lf 140202699579599) (lf 3408169)) (node (lf 1677910025) (lf 56630687899719) (lf 8855486620552901755048) (lf 3440993)) (node (lf 100617059360903) (lf 8707854109071898083468) (lf 132507192074417) (lf 10200834072)) (node (lf 132503030833297) (lf 1540282755446259734) (lf 69826438225983) (lf 13423108168)))) (node (node (node (node (lf 4630683653) (lf 98967321215016) (lf 4630683653) (lf 4630683653)) (lf 12148056213) (lf 68725718605853) (lf 141304358969569)) (node (node (lf 1543675923) (lf 123159664394326) (lf 1543675923) (lf 1543675923)) (lf 106115691405495) (lf 8634112179769926238370) (lf 3277119)) (node (lf 6509813785) (lf 44535120453701) (lf 68726792429613) (lf 3342703)) (node (lf 3288703013) (lf 62127843434569) (lf 2056371) (lf 10469269532))) (node (node (node (lf 4764917767) (lf 139650057355316) (lf 4764917767) (lf 4764917767)) (lf 16711688373) (lf 15101304989) (lf 9482770506746634698944)) (node (node (lf 10537312403) (lf 138553766936676) (lf 10537312403) (lf 10537312403)) (lf 1153027620231151792) (lf 1612349146651181094) (lf 3408201)) (node (lf 811043) (lf 1044949476249747592) (lf 69826572574823) (lf 3441021)) (node (lf 7449468967) (lf 132506252353741) (lf 2056315) (lf 12080021534))) (node (node (node (lf 40134925950981) (lf 13087801408) (lf 40134925950981) (lf 40134925950981)) (lf 12819325107) (lf 69825498701855) (lf 3408153)) (node (lf 10256524826167014998022) (lf 13758963909) (lf 132506789404873) (lf 3473751)) (node (lf 125906229436549) (lf 7315497029) (lf 8855513644349823500462) (lf 105562780467216)) (node (lf 62126769446957) (lf 14698569875) (lf 1711436586065690684) (lf 11274616867))) (node (node (node (lf 110512261177481) (lf 15033983072) (lf 110512261177481) (lf 110512261177481)) (lf 139101174472891) (lf 1144037465621446862) (lf 3522857)) (node (lf 1269787) (lf 56630687883271) (lf 893035) (lf 3539297)) (node (lf 1384489) (lf 7449731143) (lf 8892402629997261095088) (lf 12215058456)) (node (lf 1466419) (lf 999917328870719638) (lf 1720444884026638398) (lf 15033720928))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfc246ec2f707e1 0x17f246fc2fd08ae 0xa9c0ce48e18b82 0x16242fe42a18542) (w 0x2396313849691c7 0x1c8c381c73d0e05 0x22e1b7808a91cf 0xff222dc45b07ed)) (q (w 0x1b62474c5b108ee 0x23b635e88eb8e92 0x23be17b832707ee 0x1bd4478c73d0e75) (w 0x14fc2fd46f58bba 0x16642ce860891e7 0x148c01782ee91eb 0x17342f583e507ce))) (q (q (w 0x97408448f787ae 0xfca47cc10f0226 0x2fc00b48fb8b22 0x23f61f283e7005e) (w 0x17ac47fc59d07cd 0x240e2e585ea9203 0xffc20085b50631 0x241e3a48746920b)) (q (w 0x17842fe89098e72 0x1012485c5c108ce 0xc141ffc3ff0b32 0xb941f4440588de) (w 0x1c8a487c0cf121b 0x15ac2ee891191e2 0x245605a82109227 0x240a22dc0d708b5)))) (q (q (q (w 0x18ac43249178c2a 0x18e443949198c5a 0x17aa48dc9191162 0x126c25e491d8b2a) (w 0x172c30d85ee923f 0x1a9639e86a49243 0x248e310861510e5 0x248c46d862d10e9)) (q (w 0x24962e585ee9247 0x1cb632a872d0b25 0x16f2493c6270921 0x1ccc34949298c2a) (w 0x236430d88708d27 0x1b7a495c92311ae 0x219a496c7130e52 0x24be411887109d6))) (q (q (w 0x1a3a498c4ed095d 0x1bf437d49338caa 0x24d635286908df7 0x24de32886910425) (w 0x17e249cc30b0805 0x24f61f8893b8b12 0x17b249fc2df07c9 0x1d2435145ed8b96)) (q (w 0x199e39b86669283 0x37a4a1c7490e71 0xb7c1f640df8cb6 0x25161e184968cb7) (w 0x1c344a3c7490e41 0x252e29185f29293 0xd1c34486f10da1 0x30400b494d8322))))) (q (q (q (q (w 0xe041c2893c929f 0xe1618680168703 0x1a2e0c8864f0d15 0x129a49ec3d507cd) (w 0xa242f749518b1e 0x25562e7819c92a7 0xd524abc44b07cd 0x1a424acc4370892)) (q (w 0x223c00b495b8e7a 0x14a42f9488f902a 0x2fc1f6495d889a 0x6724afc2df0892) (w 0x25043a342a98552 0xe1616683849283 0x1c324b0c50f0be5 0x259638089638e92))) (q (q (w 0x1d1a344c6890321 0x259e2b88947928e 0x104424849698bfe 0x10341b583548823) (w 0xf7c082841692d7 0x195438684bc820b 0x1eec3e3801692db 0x5f40cb820a8f77)) (q (w 0x82e0a18245047e 0x844349c6930e7d 0x108c13c85e10f8f 0x256447e496f816a) (w 0x2566399873e91fb 0x8544b8c6930bc1 0x253e067894e92e7 0x8824bac4230bc1)))) (q (q (q (w 0xd941488341004a 0x5c16f83ed088e 0x168c1eb83d906aa 0x25e620785a492ef) (w 0xb7c00b8355040e 0x25dc1f483e705ca 0x32c1f64977929e 0xd5400b844905be)) (q (w 0x25ee47e83d707b2 0xd5432dc4490cb5 0x25ac1f3497d87ae 0x14ec2bf496b87d2) (w 0x1df4117877e92ff 0x8ec121882c9303 0x25ac48249819302 0x1a96352873a920b))) (q (q (w 0x260e348873d0ced 0x1dca4c2c2e30965 0x3344be49878256 0x64c0cb897711fa) (w 0x25c4107497782fa 0x25da4b8c2790846 0x50c11f8241045e 0xbc051801692ef)) (q (w 0x104c1f283e70802 0x24124bec3d5081e 0x92c10580ab014e 0x175a055c3d50446) (w 0x92c0be8621032e 0x48c3ba420b8286 0x8d44c4c781120b 0xf5447e498b8efe)))))) (q (q (q (q (q (w 0x1440a182cd062e 0x263e20c83e4931b 0x1d3436ec7330db9 0x26024c9c3f11323) (w 0x1ccc3604995841a 0x182237bc6f7132f 0x1cc432349998b96 0x14e24cdc0030d0a)) (q (w 0x267625784b3035e 0x1c9433cc7330cf1 0x1bd637a848a933f 0x1b324d0c2ed1339) (w 0x11641f849a38e62 0x269e29784ae934b 0x26a6140828b0339 0x19324d5c151094d))) (q (q (w 0x81c057464d8c9e 0x1d4437d848a815f 0x1b8637e86e08c9f 0x60a4d6c0770681) (w 0x17342d249af82a2 0x26ce2e085e09363 0x26d6426851110a9 0x26de2c181a90af5)) (q (w 0x13144dcc5a90b79 0x15ec4db853a9377 0x26f62e9819c936f 0x1b6636c845b0f81) (w 0x1b124dfc11f0f85 0x270633e86c58dfa 0x78c1d381870652 0x199632986649387)))) (q (q (q (w 0x191e32486470005 0x19260e481c3057d 0xc9a4e2c0671385 0x1a2c38f49c780ce) (w 0xd7e1af85dc9393 0x67233fc6530cfd 0xe9c194417382e6 0x1a624e6c0671397)) (q (w 0x266c0c846538ca6 0x273e097875e9337 0x6424e8c3a70649 0x161c25146858d0a) (w 0x1b36366834693a7 0x2302393c7290e4d 0x234a45fc8bf0c2a 0x2352469c6150c3a))) (q (q (w 0x234e46988db0c52 0x2356348873d0cbd 0x26ba46dc7030d7d 0x19fc0c249d583c6) (w 0x21bc03389cb0d8e 0x19da4e5c8611046 0x1ca436149d78e06 0x276e29884b093b3)) (q (w 0x277609881270f4d 0xa4efc58b0bf9 0x19ea320c6430c82 0x14344de46438e52) (w 0x26f62e5860a8cf7 0x218c4f0c2351091 0x279606b87c093c7 0x7042a682951391))))) (q (q (q (q (w 0x21ba4e4c5f90bfa 0x4c44df49e78262 0x26ec4f5c62d13d3 0x4c441149ed9316) (w 0x27c6098884093df 0x16a4166830712ed 0x25de26384c500a2 0x20824f9c22f02f9)) (q (w 0x1f224fac241045e 0x25c4e787d7138a 0x18741f3810d023e 0xbc42ce85d70c22) (w 0x262c26481670b52 0xe441c4835113da 0x43602882cd062e 0x16f24e2c2ed0965))) (q (q (w 0x271429d857f0c7e 0x169430983d9002e 0x85c10d8291021a 0x132426285a9047e) (w 0x27b40a1894f098e 0x65c0c989f50906 0xd240e181c90396 0xb3418b83910712)) (q (w 0x436028819912ee 0xf5447e823f0521 0x50c166810d0622 0x65c0c989ed00a2) (w 0x81c076410d8332 0xdac1aa840f0b4a 0x25ac1f383e90802 0x131c2d4831107aa)))) (q (q (q (w 0xb340a18051129e 0x25fa0e5c19902f2 0x184c00b863f138a 0x81e2cf8219040e) (w 0x16742bf86130c7d 0xc40af83e90a76 0x15fc09889ca842f 0x58c1ec83e9095a)) (q (w 0x8840a48217002e 0x16a417885bd040e 0x131c26484c502ce 0x9040a1894f1316) (w 0x7240c9848313da 0xe241a4810d0386 0xb340e583170722 0x8fc028819912ee))) (q (q (w 0x1440a1824113e6 0x6660a88184821b 0x2ac2d2897d0415 0xb344298841048a) (w 0x4c41ea80510286 0x131c2d4830b0622 0x2ae08689ed1316 0x50c166897b062d)) (q (w 0xb4c4e841c380a2 0xd24183899d108e 0x1af42b2885305e2 0x143c13c85de8393) (w 0xb8c4bd84af0f4a 0xb3439c81c9062e 0x131c26280510286 0x1b620e4c85313da))))))) (q (q (q (q (q (q (w 0x2620e5c84905e2 0xca43ae81d500aa 0x211c1d3812f0ae6 0x70c1ca8389060e) (w 0x26d42ef82790f4a 0x1af439087390392 0x17042b281cb0caa 0xbc44c589ed10b2)) (q (w 0x27c204cc0ab10a6 0x262c04c88550c6e 0x2ae04380968133 0x8440e4c58b0bc1) (w 0x72e32886910e76 0x70e0e1830b1319 0x81e42d862113e1 0x8d404cc0991316))) (q (q (w 0x82c4df898a8417 0x85e11a88728417 0x82a10cc2ed07d9 0x262a10dc98b0262) (w 0x19c0cc42418262 0xf6410485a48523 0x1b7c22d87be898f 0x20ec4e686c30e52)) (q (w 0x20bc419881f0c6e 0xbc4120820b106a 0xc1c188810d1316 0x90608f87be8417) (w 0x82c0ba80991059 0x1e8a04cc9bb021a 0x86c41c81c3024e 0x2642de810d1316)))) (q (q (q (w 0x25204cc5a9098a 0x8ec04c410d80e6 0x70e3a4867482eb 0x1772105c3d912ad) (w 0x5d43e0421b8a22 0x116e11d87c082eb 0x98e13282630b49 0x26412381231081)) (q (w 0x9dc2ef417582ea 0x8ec0ba42658a32 0x8ec42d40998132 0x436042810c82eb) (w 0x1e9a147c25d051d 0x1b6c1fa44c584f2 0x194611d88408a77 0x19562fc89470ad9))) (q (q (w 0x1f72348c54703b2 0x18e443a86c3823a 0x1b664dd80991166 0x1b6636c81750f35) (w 0x61a39dc2d307d9 0x8ec42547a3933e 0x1b6430f8099103f 0x4743e648339376)) (q (w 0x188441cc865106b 0x187c04c88330f16 0x1f3236cc9bb0db2 0xf541f4483381ae) (w 0x119c14c85fc9077 0x25ae2c784a491fb 0x1a6438289778426 0x1d1439f86ab0e66))))) (q (q (q (q (w 0x160c1b3857c8d33 0x25ee03381868afb 0x25f617b846707ed 0xfd44bfc58d0979) (w 0x26ee29f85f8931b 0x1d324b3c9670bf1 0x127426849cb8e66 0x6724e7c5a909b2)) (q (w 0x256438249d18ab6 0xff24f6c5df12b3 0x11ac1fe49f388de 0xf7420149f587b6) (w 0x27e62dc80e913ef 0x223a4fdc3d50805 0xa0c0ce49fd81d2 0xb4c25a49ff84fa))) (q (q (w 0x177c4a1870c9403 0x250e24d8511097e 0x1582501c0d70f85 0x6b40894a058726) (w 0x15242a5894c940f 0x253e166894e9413 0x282e2b689490979 0x1332506c8ed064d)) (q (w 0x1ccc3924a0f893a 0x284e39085709423 0x250e2e0853f1285 0x12f250ac8e70ad9) (w 0xee424b4a178b0e 0x1c12220c4411433 0x24cc3a347058e66 0x24ce4e587108e8f)))) (q (q (q (w 0x1c4a4b3c5c112cd 0xed424a47138e52 0xed423784949397 0x11ac21984909437) (w 0x70e0e1870c8867 0x1352386c5110bbd 0x28760b3853d05e2 0x1b02383c7290e0d)) (q (w 0xbc426846c19422 0x284621e85f28e53 0x134250fc2d3094d 0x24442b94a218092) (w 0xb4c1954a238bba 0x289e1d4832a944b 0xa514c367092d 0x11ac1ff464d8c9a))) (q (q (w 0x288e2e08a229457 0x242a516c0650655 0xaac154490b8532 0x15c436083288553) (w 0x12fa155c3a90a7e 0x1407746c18936 0x7843b540ef800e 0x1aac354476b83c6)) (q (w 0x1aae01481128d53 0x28be17b849b0981 0x182a518c5bf0be1 0x1ccc3884a338cf6) (w 0x1cce21e83e68e23 0x28d629282e1095d 0x9fe142827f0339 0x28de3af81e510dd)))))) (q (q (q (q (q (w 0x17ea51cc4ab0bd5 0x170447e4a3b8b82 0xd1c4d186ae947b 0x183c2ca86109347) (w 0xa40d681628c1f 0x22e015808a8c23 0x175a308c1410c21 0x14242b1450d8a1a)) (q (w 0xc6e166831a8ac7 0xc622afc5090abd 0xb4424f4319859a 0xc5e1668316893f) (w 0x5f2177c2cb05dd 0x14242b0417d8286 0x14de28385368ac3 0x58a283c5070a71))) (q (q (w 0x5040b041638282 0x5960a0816482c3 0x281229cc5ab0b79 0x13fc29045d78a12) (w 0x5b609d816c8a43 0xb720b7c13b02dd 0xb1418042dd8586 0xc0e16283028603)) (q (w 0x153216dc2c305b5 0x35c4be454d8a02 0x23de1a988f692fb 0x28221c0c4650701) (w 0x192c0014a058a02 0xe32280028c97 0x642050c6570141 0x1a0c0c846458d02)))) (q (q (q (w 0x64634381908caf 0xd1a340c6c9068d 0x1b3c1a346838d96 0x1b2636883468d0f) (w 0xe1a1a3c6d3068d 0x1b9420543878daa 0x102e373840a8d97 0xe1a2c9c72f0b25)) (q (w 0x1d2436543878e92 0x28639e80a08d97 0x164a205c73d0815 0x1bf433145938e7a) (w 0x191639a86448cc7 0xa340c7350d01 0x1cdc32b40038e6e 0x1a0e39b86828caf))) (q (q (w 0x1aba338c7310ce1 0x1cc435b46af8e62 0x64638e81908d6f 0x1ac2343c71d0d0d) (w 0x1bc435c46b18de2 0x1b3e37886ec8d73 0x1b22325c6f10c95 0x1a8433446c98de2)) (q (w 0xd3e1a780168cd3 0x5a167c2cf002d 0x1fbc00b42cb8596 0x1b4644380168d43) (w 0x5a160c2c1002d 0xb4400b42cd859a 0xd2e1a5801685a3 0x5a1a9c353002d))))) (q (q (q (q (w 0x220c00b46d3904a 0x1b9643c80168dab 0x5a373c85f002d 0x225400b46ed9126) (w 0x1bf644580168de3 0x5a38ec87b002d 0x221400b472f908a 0x1cd63c280168e63)) (q (w 0x5a39bc87f002d 0x1ea400b473d9062 0x5600a8354802f 0xd523a4c7f306a9) (w 0x441aa400b8016 0xd5640687488023 0x1a8224fc147093d 0x202c3684137826e))) (q (q (w 0xb063f882c08d43 0x1b4a168c14705a1 0x200c36a46d18fc2 0x1b563fb86e48da7) (w 0x1bb2372c7ed0dcd 0x207437846e79032 0x1bc640886fc8ddb 0x1cba37ec7fb0e39)) (q (w 0x201c398471d8fd2 0x1cc63bc87348e5f 0x1cf239ac7ff0e6d 0x1e8400b47378fca) (w 0x1cf61a688f6802f 0x12d23a4c15112ed 0x54425447858a1e 0x5444a8820e8953)))) (q (q (q (w 0xf6417282ce8f43 0x1ea621e83e707da 0x1ede13782710f6d 0x1f8610182011335) (w 0x1f9610a8211029e 0xf0c27382e30681 0x256c38187a08fdf 0x4400a888e8f43)) (q (w 0xb2a3f8c8cf0016 0x223a3f9c0e301c2 0x83a3fbc0e301c2 0x1cfc329870512d6) (w 0x54428885df0e8a 0x202e2db84d09007 0x203623684730021 0x14dc408c1b10bdd))) (q (q (w 0x20761b6859d1033 0x10f448083e707da 0xf0c279833e904b 0x18340e782ac89e7) (w 0x191a418c5cb1332 0xfcc1fb83d305f2 0x206640c85ea908b 0x11cc42fc3b50919)) (q (w 0xf941b6881890f3 0x21fe4cf857290f7 0x79403083ab0312 0x1a5438384a48757) (w 0x200c10785871107 0x17ca442c51102a2 0x162c44248878896 0x161c2ee48039006)))))))) (q (q (q (q (q (q (q (w 0x221638188f1094a 0x14da445c3a70655 0x6a44aa4893835e 0x266a44ac5f30bde) (w 0x183247bc16902d6 0x14f42b649518b96 0x25de2ce840292ab 0x266e29e84510c11)) (q (w 0x60e09d81390305 0x267e22580cd07cd 0x17ba504c3090671 0xc144744a3f86e2) (w 0x290e223893e9483 0x126c522c53f0979 0x4400a86e4948f 0x1dc04d4a498016))) (q (q (w 0xa6c2fe4a4b810a 0x4fc25288008537 0x8ac42b4a4d8272 0x14442514a4f90e2) (w 0xb24440889114a3 0x47c3ce48918586 0x29562e0870c94a7 0xfac1b7802b05dd)) (q (w 0x178252bc0cd0226 0x47c3ec4a598b8a 0x297605883e894b7 0x17ea4fec0eb13f9) (w 0x1a320dcc1b90376 0x1b5a0ddc1e90c8a 0xc2c1fe41e98d02 0x193435946d78b6a)))) (q (q (q (w 0x1ace161801f05b6 0x129252fc6171331 0x4e40c245038a06 0x274c2ee4a618276) (w 0x13024e9c51d06ae 0x128a01fc03d007e 0x19c0c24a638936 0x141428085f894cb)) (q (w 0x29a62a7860e94cf 0xfaa01fc49b007d 0x12642524a6b87aa 0x29be033832894db) (w 0x177a281c4ff0a05 0xb2a538c51f0342 0x443694a738062 0x62253ac00b002a))) (q (q (w 0x24e253bc15300b6 0x504539493987aa 0x29264368a488283 0x29ce42a81f90eb9) (w 0x17ea38dc71b0a99 0x112c3ce4a798b92 0x1d5c225876e94f7 0x1dbe30b89248eaf)) (q (w 0x133253ec0150599 0x1bf253fc55302f2 0x228400a800b0022 0x2a0637b832a9143) (w 0x2a0e35189070bf9 0x27f62dc89fd0801 0x16e418680eb0805 0x2a1e2e785f0950b))))) (q (q (q (q (w 0x7d40f782a11465 0x16741f241ef8c4a 0x2a2616c83269467 0x1fc2545c9d70309) (w 0x25642514a8d888e 0x14741ab85dd151f 0x2a4e0d184a49523 0x17e236bc3d50dad)) (q (w 0xeec3f84a958a7a 0xdac1774a978762 0x169254cc3e707d2 0x2c17746078c0e) (w 0x117422a86cc9537 0x29844eb84a688ab 0x14e24ebc139027e 0x18542f64a618c3a))) (q (q (w 0x2a7611788468bdb 0x1bd2540ca810915 0x8fc4f44a9f8b82 0xc141868a7c9543) (w 0x5400886f094fb 0x1b419f4aa39196 0x5144d88354954b 0x5f2553c2d1059a)) (q (w 0x5f626884cb039a 0xcda24fc50b093d 0xfa2285c33f004e 0x73c2af4aa98182) (w 0x28fe51f85ec9557 0x15b2556c40f0a19 0x1c9c25286c10302 0x2ac62e085f8955f)))) (q (q (q (w 0x182a559caa114b5 0x111c4814ab58aae 0x18742de4ab78a52 0x168c1104ab98b4e) (w 0x169c49446118c22 0x2af61c685609577 0x2afe16a851d0945 0xc02560c36d05dd)) (q (w 0xc9443b43018082 0xff2561c2c50586 0x1b642664ac588ea 0x1b662d385f50996) (w 0xc5a563c2710bbd 0x2b26027839107f2 0x12520b1c2e302c5 0x17044894acb875e))) (q (q (w 0x170432a4acd8a7e 0xe4418d46558a7e 0x2b462d989bc959f 0xfb2569c62f0bd5) (w 0x148c2f54ad5887a 0x2b66255881895af 0x2882155c2f70555 0x16241f94a21808e)) (q (w 0x144454785e295b7 0x186c4de4a8f84e2 0x2b7e03782ce95bb 0x100c20083910631) (w 0x150417a84bc95c3 0x2b8e29f85fe85eb 0x58a572c29908be 0x56c258416385ca)))))) (q (q (q (q (q (w 0x2642664ae78a4e 0x127425840998996 0x136424e84ae95d3 0x58e0b183ec95d7) (w 0x2482576c17b139d 0x262577c2870896 0x2bc62d484d9093a 0x211406a80d90c99)) (q (w 0xe1a579c6cd068e 0x23ac2a282f30702 0x24b425e4381920e 0x294624d8a50870f) (w 0x26ec4a3c9470ad5 0xb4c1f24af58a7e 0x2be61ea83e495ef 0xaaa57dc2e307c9))) (q (q (w 0x18c51342ab80c6 0x23ac4b1898c80c7 0x289e35e8328931b 0x129257ec0eb13f5) (w 0xf0c24a4aff8936 0x2c0e24e85a49603 0x1242582c2711005 0xbc1f34b078c72)) (q (w 0xf0c2464b0987ca 0x32c17283ec9617 0x11bc1d7848e961b 0x2c462da8402961f) (w 0x2c4e16482c31355 0x17ca58ac1af02c1 0x156426a4b17850e 0x2c6614385ee8ab3)))) (q (q (q (w 0x17c258dc2e307d1 0x194c3854b1d8896 0x10041c88402963f 0x2c8e2d584009643) (w 0x842592c4ef1571 0x11f2593c72d0d1e 0x24f2594c4030722 0x13844dc4b2b8896)) (q (w 0xf9c1b583e8965b 0x1a5438384a6965f 0x2cce23b8b229663 0x12f259ac43f0921) (w 0x13742de4b379266 0x13644dc4b398b52 0x2cf621d83ec9677 0x2cfe30f85a70b79))) (q (q (w 0x10025a0c3d507f9 0x4225a1c3fd009e 0xdb429b4109882a 0x16ac1ea8b42968b) (w 0x2d2631a85bc968f 0x148c2584b4b8b56 0x1360268402969b 0x239e25188e70ad5)) (q (w 0x16f25a7c53302c1 0x240456a85990956 0x1824555860c96a3 0x290a5a9c5a71557) (w 0x3144ab4b5587aa 0xd025acc3d516af 0x15543074b5b8762 0x16542ce8b4296bb))))) (q (q (q (q (w 0x2d86319849096bf 0x10425b1c43f07cd 0xb8c1f64411882a 0xf9a5b2c0c9082b) (w 0x6cc2834b6787b2 0x2dae1ec8b1a96d3 0x2db623685d1082d 0x2dbe1c5838d0c1d)) (q (w 0xf945b8c59d0bd5 0x125a5b9c36306ce 0x10fc24b4b758876 0x2de61ed8b4296ef) (w 0x12f438a86c51585 0x2dce1b28b7296f7 0x83a5bec1e30ae1 0x23b45614b7f84e2))) (q (q (w 0xb1c43b83a711ba 0xb1429f8b7a91db 0x31449e4b7b8592 0x2e0e17183369703) (w 0x2e1618283b109ce 0xff25c3c17f09f1 0xb8c57c4b898632 0x2e3614982289717)) (q (w 0x12ba5c7c3db0801 0x2c542574b918b42 0x2e4e2d08b158966 0x2e56421823b1119) (w 0x124a5cbc0bd16d5 0x18bc4a54b99873a 0x2e6e2dc82289297 0x172c29186170bd5)))) (q (q (q (w 0x2e7e21e83e4973b 0x2e8621e86191205 0x29125d1c34d08f9 0x5ba522c2c9058a) (w 0x6b40b04ba58ce2 0x1de03b8338974f 0x58249cc5b51271 0x12bc0d58ba98062)) (q (w 0x2eb609889049757 0x2ebe14386310be5 0x2a1e0ce89a9150d 0x2c00880150e61) (w 0xee40084bb18f26 0xaa45684bb3875e 0x6c412c819c95a3 0x2a8a5dac5ef0bd6))) (q (q (w 0x842465c8cb0016 0xf6c56247e18fc2 0x9e44ba4aa38b62 0x9dc2f049758b82) (w 0x2ede21d893e958b 0x60a5dcc5110949 0xbdc0f184c10386 0x13642728805101e)) (q (w 0x2dfa5ddc13f0276 0x1f9a5bfc139027a 0x27041954bbd8476 0x28bc49683f6977f) (w 0xbc41fb492d85ee 0x29344ac85dc9783 0x29924acc8010a22 0x204a532c1390276))))))) (q (q (q (q (q (q (w 0x287c1f54bc3845e 0x283e0bc8a0e943f 0xfca5e2c5c11035 0x129c400493b9276) (w 0x4e41a082d305c6 0x5409b4bc7827e 0x1f9a5e4c00b0022 0xf5458d4bc39786)) (q (w 0x2f362d089849797 0x2f3e2a785af1379 0x2f4628782670be1 0x17045e9c4590bf1) (w 0x13341c9831697ab 0x2f0c5bf87e297af 0x112421b8bc897b3 0x3cc1fb48099012))) (q (q (w 0x2f6e11a88129793 0x1f9c4ad8bd90fd6 0x169c31085bc97bb 0x2f864ad8bd897bf) (w 0x1fac5f1c2350fcd 0xf1c2778bc697cb 0x1fd402a875b101e 0x29940c281e103c6)) (q (w 0x19dc09c813b0306 0x2dfc40986950e0e 0x1f7c5ee8bc30fc6 0x2f6c3f588130472) (w 0x8ec409475b8fce 0x1d6e3ad87770fce 0x25825e3c367095d 0x6cc29b496184ce)))) (q (q (q (w 0x2eec3fa4bdb86ea 0x16f42d687e69777 0x2f763ad88170c56 0xfaa5f3ca650fe9) (w 0x112c58e8be98b3a 0x2c439d4beb8f3e 0x2f8c09887ea97db 0x1dda5eecbdd0ffa)) (q (w 0x19da5decbdd177a 0x13a45dd4937926e 0x4c43bb4bbb977a 0x2c449b4bdd8476) (w 0x4ec407882513aa 0x1f8c4008139027a 0x70c51749379786 0x13743fa880514ca))) (q (q (w 0x1ff4315893709de 0x4ec5dd880117ba 0x1ddc5de875b102e 0xb4c5f549378476) (w 0x2c405a82670a1e 0x84c1078a4d094e 0x1c5c38786530e06 0x1fd44008805145e)) (q (w 0x4ec27a84eb09c6 0x1f8c09f8139027a 0x2ef43ad88171786 0x24dc11a87ea8eb7) (w 0x8ec3bb875b0fbe 0xe2c24b475b8fce 0x29361ac842a926f 0x204a507c5b7141d))))) (q (q (q (q (w 0x2a145f3475b8eb6 0x31405f8777026e 0x26cc20c893d1612 0x25c43f387450f3e) (w 0x2f842e086530cee 0x1ff440d827116fe 0x18a431a861d102e 0x1fe41ea8139027a)) (q (w 0x4de5e187e30eb6 0x61425383210981 0x1a544b186430e0e 0x4fc09c813b0d1e) (w 0x2c44ab879e8277 0x83c109881704de 0x1fd4402813b16fe 0x139427784dd1002))) (q (q (w 0x4e409e81370a72 0x1fe41ea8bc30fc6 0x8e43f341378eb6 0x4de09b813f8fbe) (w 0x1d6c3fc84f10a71 0xc8609b87eb0c6e 0x275c10982d314b9 0x1fd440280670276)) (q (w 0x13bc26e87771002 0xf5429c824709ca 0x1fac31b83210fbe 0x1f8c09c813d026e) (w 0x4de3ad87f91786 0xe9c0338bbf14c9 0x29045e289588277 0x1ff409d87f509d2)))) (q (q (q (w 0x112c404843f102e 0xf9c3cf82d30832 0x1f8c05880b507d2 0xf5409b880f1786) (w 0x14e4109875b0ff2 0x1d6c3fc8139027a 0x1ff209ccbc30fc6 0x205c09c862b0262)) (q (w 0x4e65f187eb17b2 0x4dc40781e317c9 0x4e434a86430306 0x8ec3bb4137827e) (w 0x26ea09bc7e7026e 0x4dc40941399266 0x4ee5ca8782826f 0x2c8a09ec37516d1))) (q (q (w 0x185c5e7413f87aa 0xc8631188788307 0x2cca04cc5a90131 0x16a4581475b87aa) (w 0x1e0e2dc8afc8eef 0x28fa39ec4350e79 0xd64548479f8b96 0xe0623283808fbf)) (q (w 0x11ee23d835108fd 0x11fe267859709a5 0x274a267c6150f3d 0xe7c1c044d386b2) (w 0x1e7e05189f68703 0x6ea3f1c49b1355 0x1f9e09b826b04ee 0x112c06688ff12a5)))))) (q (q (q (q (q (w 0x1fd65ed81128fd7 0x1fe636686af05b5 0x1ff60b580570309 0x2102400c36d0be5) (w 0xf1424b4805845e 0xf4c06a83f49013 0x84a409c2f7101f 0xbdc25e48179662)) (q (w 0x21e645c8a749037 0x2dda45cc0d507e5 0x11a247fc63b0786 0xfd2234c6830dde) (w 0x144c25146ef85ee 0xf9a4a9c58d05aa 0x1444566494f929e 0x135428489d092b3))) (q (q (w 0x24dc24845098b5e 0x274630a8998926f 0xffa4e9c7030e91 0x27d24ebc0450092) (w 0x1da4fbc5b50616 0x11842fc407785ca 0x118c1f94a3f8b8e 0x1aec181446381ae)) (q (w 0x1184232894c8d77 0xedc0054a5d826e 0x16841f54a658782 0x2a4631485bc94eb) (w 0x4dc4e44afd8b56 0x281609b8a049393 0x23da3f2c1370fc9 0x4dc32048f7826e)))) (q (q (q (w 0xe09b80028c83 0x191a326c1370c99 0x4dc3254647826e 0x1a2609b86888c97) (w 0x1a12345c1370d15 0x4dc3224685826e 0x195e09b86568c8b 0x21120c8c1370321)) (q (w 0x4dc4a64845826e 0x6ee09b81ba929b 0x2bca359c1370d65 0x4dc3f04af3826e) (w 0x1f862d4884e826f 0x2ee05d80c3111d 0x2934375c6870dd5 0xe44206847c949b))) (q (q (w 0xbec260447d8806 0xc2c113847e85f7 0x15fa260c4e11272 0x5b20d2c1af034a) (w 0x27420b6c6850ce2 0xe9c4b449d18b4e 0x2c8e1d385709607 0x5400580110e69)) (q (w 0x19341a348ab9156 0x16e407484009663 0xdac4004b3387ba 0x20060a8821286d7) (w 0x2da60d981b10225 0x109a0b9c14302e5 0xafa213c6810dd2 0x37a340c1b10352))))) (q (q (q (q (w 0x65c14640df8006 0xaa430946e98326 0xb9406383ec8c27 0x119c06b83f296ef) (w 0x2e560a8818896ff 0x28025ddc5c111e5 0xf545c44a018292 0x25325dec5ab168e)) (q (w 0x8d44294bbf8a32 0x2f1617b83249787 0x1aea512c0671449 0x14442b646bb8c9a) (w 0x12c45d484ae979f 0x2f661e985929753 0x2b725eec2ed0969 0x2941664add8b5e))) (q (q (w 0xf545cf40a5805e 0x2f8e1ea8b0897c3 0x238c46e4be5887a 0xae25f3c8eb120e) (w 0x80c47b4935926a 0x8ec4294beb8402 0x2fbe033818890a7 0xc62026c0510099)) (q (w 0x150c4a64bf180a2 0x26bc0e186c097e7 0x2fd647586ee8d83 0x2812339c64b0ce5) (w 0x60425f4bf78836 0x606381871115fe 0x1d044b18705155d 0x2abe24d87390e7e)))) (q (q (q (w 0x2fe646e858d1035 0x2fee1d384590915 0x1c342b682b311e5 0x1c4c47887210e9e) (w 0x14fc288870f12c6 0x31422748f38b82 0x23725fec3e507d2 0x11e45a94bff8b22)) (q (w 0x1454289894c9803 0x301655785dc9807 0x206a4c9c9931375 0x264c3a6858d0e22) (w 0x264e17b853f1376 0x1f523c9c8530f25 0x1f565e1886d023a 0x1e4a429c151041d))) (q (q (w 0x250415c47938faa 0x12c18c47d59776 0x126c0a88bb88097 0x2506016816090db) (w 0x6ec5dcc201041d 0x15242fc47e78fce 0x2dc16d445d88ba 0xf4423083f09787)) (q (w 0x191438c4c0785ee 0x5340ed81888e33 0x7a60f483ac9813 0xcaa1d6c29514f1) (w 0xf142474a7980ce 0x35406c864c9817 0x171413585de981b 0x2532608c94d181f))))))))) (q (q (q (q (q (q (q (q (w 0x1a121d0c41b0742 0x17044dd4c138a8e 0x15c40d1856a982b 0x306632b866e982f) (w 0x306e14b82950d11 0x8623c9c793119d 0xf242c042198196 0x190432c80b8919f)) (q (w 0x6f40e084be8173 0x19661d3848a837b 0x307602b80d901f5 0xdee1c1837b0ae1) (w 0x11941f8837f1561 0x6240db816e8707 0x1840c44c1f830a 0x308e02081849843))) (q (q (w 0x1a6a612c56b1191 0xcda0c8c27b0322 0x1a1213dc4df0786 0x5ec26844df974a) (w 0x6400e81888d37 0x2e963378c1e803b 0x309e0a5826d0429 0xd1a14dc5c90535)) (q (w 0x68c0c445c98b8e 0x61c0df856e9853 0x16cc114418783b2 0x1e9414388408adf) (w 0xa943f682a89857 0x7643424c2d8f26 0x30b42b74c2f83ba 0x148c27384b68adf)))) (q (q (q (w 0x2ee61358bb8985b 0x308a618c58b0bb9 0xdc0c2403b8076 0xde01d83f5007a) (w 0x12d401dc029174d 0x30ce47b84be974f 0x9d60a582750429 0x30d62d982a50c19)) (q (w 0x30de17c8059064d 0xa8261cc53102c1 0x1e4c0ce42a18f26 0x26863c989a0833b) (w 0x26724d4c7931351 0x1e4c4ff499d8f26 0x26de3c989b693ff 0x9fa154c7930551))) (q (q (w 0x1e4c005427f8f26 0x22563c988948017 0x52008c7930021 0x1e4c40640158f26) (w 0x7be3c981ee901b 0x29f254dc7931535 0x1e4c5da4a7d8f26 0x2b463c98ad0976b)) (q (w 0x2a1a5d9c7931765 0x1e4c5324a878f26 0x184e3c9861294cb 0x37a0b9c79302e5) (w 0x15ca04fc13b013e 0x5438e479383c6 0x443974c3b8016 0x178a61ec00b002a))))) (q (q (q (q (w 0x9b43444c3f84e2 0x22429b4c4184d2 0x310e08985f1010e 0x25444de839708f1) (w 0x311e0d585f2988b 0x30ea205c5c30815 0xa7c0ce4c3b8022 0x31262a18570853f)) (q (w 0x17ea14fc2a3053d 0x18bc42f4c4b8a8e 0x31360dc82b890bf 0xfc2627c5470ad9) (w 0x852506c2f7141a 0x8bc40a4c51856a 0x138c5eb84d098a7 0x249630a892497af))) (q (q (w 0x1fc262ac5530999 0x125a62bc3b70782 0x316e3178c598792 0x31761c082f3144d) (w 0x67262fc53f142d 0x12042464c618a62 0x17ac1a4834d06ce 0x6e46274c639032)) (q (w 0x313e0cf856c8373 0x12da5dfc517177d 0x3132632c52505c2 0xe2418d4c4d852e) (w 0x11fa633c33d0682 0xbdc5234c698a7a 0x31b617c8b3098d7 0x289a637c5970965)))) (q (q (q (w 0x289e29f82f7131a 0xe1a290c7190a41 0x264c17b88dd0b0e 0x1c661df8496870f) (w 0x2f5a638c11b0ed9 0xbf45984bd78b52 0x24cc5714b3185fe 0x2b8e1788c689267)) (q (w 0x7ce0f981eb0339 0x31a629e84990999 0x24ac3198459115d 0x213a639c5d910e2) (w 0x14fc1c34c758476 0x31de4d485ee870f 0xfc254aca950131 0x139442a4c798dc2))) (q (q (w 0x13a44264c7b909a 0xa1c4904c7d908e 0x14de220853698ff 0x25420f7c57703dd) (w 0x15de2e5860b072e 0x161212fc25f0b49 0x19c46174951878e 0x3152640cc1f0312)) (q (w 0x9d43f246498c92 0x8fc11a882c84eb 0x8544b0874898ab 0x320e27485bc92c3) (w 0x58246ac8d501f5 0x30e42594c858356 0x57c2594c39895e 0x156c56e4c8785ce)))))) (q (q (q (q (q (w 0x322606b87d895bb 0x9fc14282a115b9 0x2c00886d484ff 0xb844d34add802a) (w 0x322e21c85ee934f 0x154c2a883550339 0x166c2e685cf0132 0x672646c5290a56)) (q (w 0x277c1094c8f8a56 0xa2c2ab8ad09923 0x4943d7428b9352 0x173421c85f09927) (w 0x325648385f88873 0x2ba263acc750f1d 0x8ec42a4ae989ae 0x2a5264cc795192f))) (q (q (w 0x15b254ac59b0b7e 0x156c5684c9b8e46 0x157e2af89bc993b 0x17ac514ca291031) (w 0x285650a8afe993f 0x26c04a81c703f9 0x19dc36d8036838f 0x19fc36e803683fb)) (q (w 0x3182650c7530e9a 0x11342f54c618b9e 0x2bc43c7444d8a5e 0x2ea2651c53d0a7e) (w 0x2062652c5eb0b36 0x31842f94ca786ce 0x157a630c9a90bde 0x964146455f8aee)))) (q (q (q (w 0x329e65385ea9953 0x276e2988c4713b5 0xe7c1c085451425 0x311e1698c389427) (w 0x6400e89c11115 0x762228c608033 0x2fca4e0c55b141d 0x52c1074bf38a82)) (q (w 0x32b649a82149957 0x2c02632c4e718c9 0x16dc53f4b018c6a 0x118e1e8846294ff) (w 0x37a309c5b30c25 0xb1435d40df8276 0x323626e8c8c8d77 0x2efa145c6170515))) (q (q (w 0x13fc601461789fe 0x2cc61628b30977f 0x31725f9c50117e5 0x299c4e44c03873e) (w 0x31763158b2c9393 0x17bc2f985cf191d 0x8e43bf49a99352 0x318a657c249191f)) (q (w 0x2102658c5cd0862 0x14fc35d4cb3848e 0x256c64846bb8a8a 0x32d60a782129923) (w 0x19dc33a89071921 0x4c43b94c9182a2 0x1cc07e4cb78256 0x32e63148b3880e7))))) (q (q (q (q (w 0x2ba624e8bab15d1 0x4400a800b05a1 0x32ee2cd85ee9757 0x251265ec5bd0fb1) (w 0x4743ec4cbf887a 0x330e2de889a9983 0x32f62db811d1979 0x32f4314862f115d)) (q (w 0x1c0c4b04cbd8262 0x33024b0c15112b6 0x2a4265eccbd09ba 0x16dc65e879709ba) (w 0x274a548c2b10496 0x4743de49d392b6 0x234462e88ac997b 0x22f462e88a4998b))) (q (q (w 0xcfc36e8bc0998f 0x25a42ff839d0e9a 0x17fc2a384de8bff 0x9b415a8c9113aa) (w 0x1aea2ffc1e304d2 0xfdc1f9893b07a6 0x85434788eb120e 0x15c07b805b0bfe)) (q (w 0x17fe0a8831d00aa 0x19dc648895b18a1 0x78c2ff86bb8312 0x274c64d45ff82a2) (w 0x80c050874a92d3 0x19342fd810307a6 0x17c41a385bf0cd2 0x2864b4850f0a26)))) (q (q (q (w 0x274c18183d30a75 0x31045df86b90c96 0x9a415a80a10a8e 0x25a2050c1e304ce) (w 0xa5414b85f7177e 0x16c050410383c6 0x49408e805701ee 0x2efc2c58c4a8143)) (q (w 0x256c4e989070426 0x2840c486770cea 0x11940818cad04d2 0x1ebc22585ff08c2) (w 0x3174454887d1166 0x5440f1831d0972 0x11442ff40a1824a 0x1db421e83c5091e))) (q (q (w 0x28446688af11b2 0x3302050c12d0972 0x331c05080f79252 0x16f2050c5b7198a) (w 0x234445681038c56 0x225c3158cc28a77 0x312c08188b28bef 0x129c16c864b1882)) (q (w 0x162c2c78203056a 0x8545898503183a 0x1c0c48386630426 0x19dc33a867d12b6) (w 0x5442fb80670312 0x312c52e45ff83c6 0x162c10082b50bfa 0x309c10982150a26))))))) (q (q (q (q (q (q (w 0x19d44ad89d3120e 0x198e03381890cee 0x2334446889b11b2 0x17fe0f181510bfe) (w 0x19a645e81031149 0x14ec05080f70bfd 0x20a2050c5b70cd2 0x20da07bc82b0206)) (q (w 0x3dc050883d0206 0x2862db8a910262 0x22ca2ffc11d0fad 0x22a443e88970cc6) (w 0x2b72331c15103c6 0x20640c485cd00ce 0x24dc4b08b730cee 0x198c315843d092e))) (q (q (w 0x198e0a885ff03c6 0x1f3421e8a291741 0x198c2e58615023a 0x1ae608e87ce8cc7) (w 0x4c466084e10cc6 0x4743df4663997a 0x2a4405086630f7f 0xe601c816e8143)) (q (w 0x32442a384df13a9 0x9a413682b51606 0x145460c416f83c6 0x1c9c4ea87930072) (w 0x1a5414a82970c86 0x1640b78215195a 0x1aec1d381e302a2 0xe60f1815108b2)))) (q (q (q (w 0x2ec40b7c5cd1031 0x10f424b893716e6 0x1e5c5d6878b0c56 0xac41258a910142) (w 0x9b62ce8af68143 0x241c2878a950be1 0xad633b867513a6 0x6bc2f3802d02c5)) (q (w 0x26142de84af1872 0x13642d4849d05c6 0x4c4081883482c7 0x179e05084d90b52) (w 0x135c2918ae91295 0xac42f382528cc7 0x179e482878a84a7 0x1e5c2d484d90206))) (q (q (w 0x2a9a050c0a104a6 0x13442638b09061e 0x29240bc85cd07ae 0x24a41c683bd157a) (w 0x13842de862d0c52 0x2fc10542538b52 0x16f431689be8417 0xef605085a909c2)) (q (w 0x112c4d48cbb0c91 0x21543f487a51856 0x49c4df862d046a 0xb6433946498b52) (w 0x3ec4458c1f01aa 0x197c33b86bf183a 0x328454a467380ce 0x2c7422c82b51902))))) (q (q (q (q (w 0x248c13385910402 0x258410a82130a1e 0x112c339895b13a6 0x219c4ee806702a2) (w 0x176442e886110d6 0x258433942b58972 0x211c3d281510896 0x18b411a8843109a)) (q (w 0x12e43248127056a 0x192611a882e856b 0xad615a86bb905a 0x15da494c11f0fad) (w 0x9b44d54577854a 0x143c133858f163a 0x1c0c4e982150426 0x544225867312b6))) (q (q (w 0x2174430886713ba 0x1afc561867284db 0x1f241d38a7b12c2 0x9b431687cf02a2) (w 0x904494811f024e 0x12e41de82b509ba 0x246c4dc426d8142 0xb6453c42b58bb2)) (q (w 0x19bc24b8003073a 0x307407d8c1f01aa 0x258432f86770d7e 0x219c21e806702a2) (w 0x246c42e886510c2 0x5bc61d43bd8bb2 0x10f424b893716e6 0x246c1de82351096)))) (q (q (q (w 0xad426e86bb0bb2 0x1764136891b165a 0x208a136c0a10972 0x19ce41083bd846a) (w 0x1aee26c89bf0569 0x15742e6852f1875 0x112c63085ef0be6 0x1fa409387a51856)) (q (w 0x2bc435d862d046a 0x19cc13684d9056a 0x112c58b426d8142 0x9fe13f89208ce7) (w 0x1dfc35dc2350f01 0x9b6050826d0fd3 0x1aaa2a9c5530b05 0xb8c4c28c39005a))) (q (q (w 0x160e24e844b09b6 0xbb44e2802d07d9 0x248652d87968d57 0x18cc65f49b984da) (w 0x28a64b088bc93ab 0x225615f81ed1129 0x258432f8c8901f5 0x275445e889b00ce)) (q (w 0x10f4415883d0cc6 0xf143b646638c66 0x10f43ec84970236 0x275643888af0c66) (w 0x1c1c19585690951 0x84c001869505b2 0x307c06a82010cde 0x307407d81891902)))))) (q (q (q (q (q (w 0x54432f86770d7e 0x223446688bd1452 0xa8c44a4a2980ce 0x1db43da828718c2) (w 0x28a43ec811b022a 0x10f442b88150972 0x226c43888af0c66 0x22bc33188d113aa)) (q (w 0x1e5c41588711372 0x286050826d107a 0x9b62e588111205 0xa8e16282c71349) (w 0x1dd2331c1790339 0x111c5d848118232 0x307a2bbc577086a 0x32c08949b9829e))) (q (q (w 0x136c4c24a29810a 0x119c56d4a5d893a 0x4c44384a7b91fa 0x2eb44df4a918472) (w 0x2a4654880a0952b 0x21c2546c4351519 0x2b0e11c8aa79982 0x2845488239115d)) (q (w 0x2b6e64685ee9523 0x2a4654889f11095 0x16742e68a430fe1 0x2bde1d1856a95d3) (w 0x215c2d484e30205 0x2a460508a911586 0x2a44118824510ad 0x144c57b4a918142)))) (q (q (q (w 0x1b32561ca3f068e 0xfcc42283d112a6 0x2bde47584590702 0x842581c36305dd) (w 0x8e43cb4b178402 0x2860508a910efe 0x311a548c5a90205 0xe4c18b8327000a)) (q (w 0x13644e784cd05e2 0xc742d488a5093a 0x276e4ed8ca4939f 0x1f625e0c44b18ed) (w 0x20744804c1988ce 0x2076225895707da 0xd5400880150595 0xfaa60ec2ed05d2))) (q (q (w 0x2c54d8015059e 0x31b254dc3550022 0x309e195832905aa 0xfc2620c2ef17d1) (w 0x1c6a162c2c5058e 0xfdc49d884506fe 0x1c6e0a88c1e858f 0x1b341f583a31449)) (q (w 0xfcc42283cf07a2 0x11945cc8c26944b 0x2e925ccc45108c2 0x16744ab4ba58006) (w 0x1ed4143844b0bde 0x2a9c05080b50162 0x312e08f87c0988f 0x23ac1f983cf12ad))))) (q (q (q (q (w 0x19c39d888a98a3 0x7b404781d28e77 0x2a1c3f881790aba 0x226c2c187f50872) (w 0x224043829f0e76 0x1af4097876d0226 0x8c44158c8918a2 0x22bc46882870896)) (q (w 0x215c40a87b518e6 0xac462386330c62 0x28405880b5154e 0x1f32047c83d010f) (w 0x8e442541ed94f6 0x138e2718a910873 0x914271823913e1 0x2cec41244e3811e))) (q (q (w 0x1ca41fa455d8c56 0x2c42ae81ec8b07 0x22920f6c90711d6 0x1ca626c818902a2) (w 0x6240b38151139d 0x19a239dc82912f6 0x1cec2fb8163172a 0x3cc05041638e52)) (q (w 0x1af407c81628bef 0x78c2fb81ed0cea 0x157445688651052 0x16a405080b107de) (w 0x23c65c84e3011e 0x255c09887a682c7 0x2d405883f3079e 0x7b607988eb08b2)))) (q (q (q (w 0xf641eb83550599 0xc1c18782e505be 0x138419f834107ce 0x19bc38d82dc867f) (w 0xd7432080030d5a 0x27344458bfb05f2 0x1bcc35e867500ce 0x94c510833e8bef)) (q (w 0x16841728099059e 0x13841f383ed0416 0x4bc3af85f710c2 0x1e9c43788230896) (w 0x12e4098885d0fda 0x2dc05a85a90162 0xb3a0f6c1ed0166 0xf642688a210286))) (q (q (w 0xfb4013832f0b42 0x16a4270833f07ce 0x2840f6824a84a7 0x32e40b184e3011e) (w 0x8d44254163811e 0x2bda197c55d03db 0x21342258a2511b6 0xa8c11a87a51042)) (q (w 0x2bc41fb837f14ce 0x23ac22c893b0a7a 0x211a19fc32f120e 0x18b4596837f846a) (w 0x19a419f82c68cd3 0xfcc49d88e30382 0xa8c48384590972 0x2dc079832f11d6)))))))) (q (q (q (q (q (q (q (w 0x2082151c0b1016a 0x12e411a88430bee 0xcfe11a8854858f 0xcbc151837f058e) (w 0x2cb405980b70162 0x2b6c5d742a38c5a 0xad43d28c2b0896 0x18b415184dd046a)) (q (w 0x2d404781630562 0x15720b1c4e30142 0x4c432442a39972 0xad605882a3106e) (w 0xf64196869b059d 0xf9c12982e50b42 0xb1e27085a907da 0x28404782b51059))) (q (q (w 0x31020b1c163011f 0x44c5148c430112 0x4743ce42b58896 0x9b464e8bc0865b) (w 0x1f72197c5cb0896 0xa8c45984e3823e 0x2840b180b1010e 0xcbc09887ec82c7)) (q (w 0x1ffc197455d95de 0x157452945f78f5e 0xa8c05a85f7016a 0x11e22aec6150162) (w 0x2f5a2fbc349069a 0x92c5e08173001e 0x2cb424e8af10ab6 0x17bc140826d15de)))) (q (q (q (w 0x5ce2e586150896 0x17dc0b98cb91031 0x17bc14088311096 0x15743d2844b15de) (w 0xa8c0b185cb0c2a 0x28405a80b107de 0x20da043c0870b52 0x21c04741638482)) (q (w 0x11841e883f2811f 0x2e609d80b882e7 0x15cc2b8851b1825 0x9063668c2f0746) (w 0x37632380dd1089 0x262228dc08f0f2d 0x156e151878b048a 0x1641fb803d1385))) (q (q (w 0xf4c1f9403d85f2 0x6204fc0b9013e 0x4ac04f4019803e 0x48c22c88eb007a) (w 0x192a00fc1e30032 0x83c60d80590406 0x54428a82b90312 0x328c15a878d04ce)) (q (w 0x2df43c987550ee6 0x1a3c39081330256 0x6400f86a30cea 0x1e4409d80b103c6) (w 0x1aec3ca83a7063a 0xa8c3c5855b0ef6 0x146c3cd877d0162 0x23c3bf808f0142))))) (q (q (q (q (w 0xf622589868033 0xa8c3c58779058e 0x1dfc596862d0f02 0x2c428d80190f0e) (w 0x146c65c808f0142 0x186c2bb827e8033 0x1e0202cc5af0ef2 0x1de402c832f130e)) (q (w 0xa8c3c5877f0c2a 0x146c00c80a10162 0x45c3ec4019811e 0x314047c7b500b3) (w 0xe5c247409f8032 0x13f426a839d183a 0x15451080490656 0x16dc071817b01fa))) (q (q (w 0x1561f682d3063a 0x2df2050c02b11f1 0x1b141d4853d0e56 0x12402a876d09aa) (w 0x20ac07e817b00d2 0x16842db87f7111e 0xf5c3da80a1046e 0x10f41f683e707b2)) (q (w 0x89c2c140b991a2 0x9fe2db80fd01a6 0xae4353899700a9 0x223c0bd82290526) (w 0x20ac0f185b70fee 0x1b6c13f405591a2 0x9c27e88bd0f42 0x8dc415805505da)))) (q (q (q (w 0xf5c16980b904de 0x168c1e785a107b2 0xc7421e83e707da 0x15604f8019115e) (w 0x1354008839b00a5 0xb7c03780e302f6 0x205444d87a9061e 0x1ccc56a85a107ae)) (q (w 0x6402a809f0b6e 0x8cc4384053915e 0x215c41e801900a6 0xb3c1658b9e80a7) (w 0x44005801506aa 0x24dc39e83bf00ab 0x18bc21e8945092e 0x214a029c053013f))) (q (q (w 0x2fb410a40b992d6 0x14c457427f8f42 0xad61778b9e80a7 0x125c6318b730b3a) (w 0x18ac62e80c709b2 0x16a41518103087a 0x260c10a42c79972 0x14c163881e865f)) (q (w 0x1f92029c01907de 0x24d4429451b806a 0x139c5c88b1a8ab7 0x1aca2aec52305c6) (w 0xf922bbc2150406 0x16be21a858387ae 0x298a2fbc1270f69 0x4543cb461b85a6)))))) (q (q (q (q (q (w 0x19a611988568c93 0x19be1e7858d143d 0xabe0c98195055d 0x51c1aa83d70b49) (w 0xb3c12f4145828a 0x5400580111062 0x31142e5814508f2 0x1d740328a0c828b)) (q (w 0x4344278821108e 0xfb41e782d31582 0x112c0628b570b02 0x96415686e9038a) (w 0x16f427284ef09e2 0x114465c823b0b4e 0x2ffc429410d93a2 0x1c2c380865311d6))) (q (q (w 0x211c0a8826f15fe 0x31ec42788210f4a 0x13bc27885651966 0x17bc287844b105a) (w 0xe641c5810d0bda 0x5142aa89d108a2 0x139439e849f188a 0x16f465c823b09de)) (q (w 0x169c2e5848307de 0x96c2d2410d956e 0x2e74136849f051a 0x60c622843507ae) (w 0x69c2c041458b96 0x2f040a241478a56 0x26f421a85570bde 0xfaa0a2c5cb188a)))) (q (q (q (w 0x2c00882cf01a2 0x14bc60e8355002a 0x2c2456083e48307 0x8d441041a78bd6) (w 0x214c2c889a4838b 0x1c2c380865311d6 0x96e11a877e84b3 0x16f212fc2350f49)) (q (w 0x8d4625428d89de 0x91c1ccc25b055b 0x14ae2d687e088f3 0x17b651781c30331) (w 0x69a351c44b1631 0x2ae20d3c5950b32 0x2a844ca46a789ca 0x1c6e11f88048d67))) (q (q (w 0x852394c2d30951 0xe5c2c0473b963e 0xfaa3f0c3b510be 0x5123f6c4b51282) (w 0x212c3ff85b30552 0x215a0a2c3ef04da 0xb6425347f5845a 0x14a454d415382a6)) (q (w 0xad216cc73d1202 0x2fe215ac43d1612 0xb3c5cf48058a7a 0x30741aa800b002a) (w 0x10f45b0846d101a 0xf92406cba10a5e 0xd5400888318596 0x167406380bd16e6))))) (q (q (q (q (w 0x318c41284971962 0x2034653485f887a 0x20362e5843d11ca 0x217a445c0a301a1) (w 0x1ed242fc43d126e 0x8bc0a246498c92 0x256c38180b8828b 0x19c0a881890cee)) (q (w 0x8ec117878b106e 0x229441481e31096 0x99c481850f115a 0x91c12d44cf899e) (w 0x236e3288780906f 0x172c64f48e3906e 0xad2163c43d058e 0x2dcc24b49358b3a))) (q (q (w 0x250664f859d056a 0x2e7a4abc43d013e 0x17bc560896b8b3a 0x33e10e80cf1422) (w 0xb624c3c11d0fa1 0x33a16cc43d126e 0x8ec42640cf887a 0x270e35c878c937b)) (q (w 0x10f46538b731269 0x273e2ca8102926b 0x274621e8b510e65 0x28362e68a390b5d) (w 0x28442f784ab12d5 0x2dc45cf496b887a 0x287e21e8c1d0306 0x44510c355059d)))) (q (q (q (w 0x82c10c859d089a 0x10f460e8a1f173e 0x17bc4b589ce943f 0x1644377496b887a) (w 0x273e095879c8ddf 0x240c133850f0171 0x2e62e581510bde 0x25842f580b117d1)) (q (w 0x1e9c08c87c29207 0x273e09189ce944b 0x1ef20f8c1f10339 0x16241c347bd8246) (w 0x28cc2f743879326 0x211406d80dc9327 0x295c308811281b7 0x10ae375842a81bb))) (q (q (w 0x54442985770f41 0x17e40e0854c8aef 0x184606283ec8a9b 0x12d425b849d09f5) (w 0x624169850f0292 0x7940328a2d0ae6 0x19043564065863a 0x1bae09388108c83)) (q (w 0x28fa408c0c50f39 0x13b41a048458a7e 0x3092516c2e30102 0xb72517c4ff0a02) (w 0x6e19483250036 0xcee27682e30675 0xb3a519c4ed1309 0xbdc4e34a398016))))))) (q (q (q (q (q (q (w 0x119c2c488dc94af 0x298e48388eb11fa 0x1dd206fc3d301bd 0x31c5c94a67822e) (w 0x172c30c8c9e94f7 0x12419b4a87887a 0x203442f40498682 0x203621e8633126e)) (q (w 0x217e1d883bb0015 0xfda544c05d1511 0x22e2548c0d905fe 0x291444443d387a6) (w 0x36417f898c9113 0x2a6e0c683409173 0x12a2550c1e51841 0x8823d0c7a117a2))) (q (q (w 0x2f72449c5f11126 0x18c44384ab782be 0xe1c43746318c52 0x2344639838695ab) (w 0x1764495889b118a 0x2b544304adb8c62 0x18b456ac45910d2 0x17644958adb1232)) (q (w 0x19a443846318c62 0x2b6e11d8cb29233 0x48c3ec4af19232 0xfdc01f80de95ef) (w 0x1c3c3a588fd11ba 0x17ac48185bf0db6 0x17c06f45bf85ee 0x62446e83f7007e)))) (q (q (q (w 0x258c5318be70566 0x1c0412c867f11d6 0x116417b81510e16 0x37e57b88ae807f) (w 0x112c12cc12b0f49 0xace169850f0b7e 0x129c0a98aff0c52 0x11641c3803f10aa)) (q (w 0x213442d849b02a2 0x213c4168821108e 0x37c11d8abb1096 0x13e247ecaf101e2) (w 0x432481c8fd15b6 0x54c159410d8c52 0x116401f87e315fe 0x126c0a8810d10b6))) (q (q (w 0x213c4168821108e 0x15940788c7b1096 0x13e427b86290476 0x43648182b111fa) (w 0x2192159c9bf0f01 0x20b645784f983da 0x23f64348235109d 0xe1a23cc4790565)) (q (w 0x215442d890388b2 0x43423c892094c7 0xdfc4304479905a 0x58e0b1877c905b) (w 0x1e3a3bec1310ef5 0x2eb423c4af18262 0x133c40c4b19821a 0x4943d7844b028a))))) (q (q (q (q (w 0x2c64457884b0f16 0x11e4158810d0b96 0x133e322868c828b 0x143c169803d0b7d) (w 0xfc57f84a702a6 0x1e6c24d815108b2 0x1df457881310f1a 0x1e6c4818794807b)) (q (w 0x31ac0e18188807f 0x13dc29d81e30387 0x14ee41a878a894f 0x43423c8145007a) (w 0x1854314803e807b 0x43423c81310f2e 0x43423c8af1007a 0x16b425388b2807f))) (q (q (w 0x54403386150c52 0x20a4457884b0f16 0xf401f88a7114a 0x1f2201ec10d08f2) (w 0x4c43c3403f8246 0x43423c803d112e 0x120201ec10d02c6 0x12342ce82b50692)) (q (w 0x10f449a8cb118c6 0x1f8c1918b7c821b 0x19fc38187210312 0x31ac38b870f12c6) (w 0x23440a8853f03c6 0x22f4415887111b2 0x2034543810d0c56 0x69c2de410d87de)))) (q (q (q (w 0x4343cb862b028b 0xf421e809f09ee 0xf43178956821b 0x120c0d380f682c7) (w 0x19243ec40f7887a 0x2e6223ccaef0647 0x258436281530166 0xe1c38787150e06)) (q (w 0x10f423c88d918d6 0x2334446806701e2 0x291c46c44798936 0x256c38189630172) (w 0x78c0c486770cea 0x23440a8847910e2 0x19c17b843d117a 0x2e621e80f7028a))) (q (q (w 0x78c0a880670385 0x22f441588d111b2 0x2e431586190c62 0xf4086816309ee) (w 0x3de31589568173 0x2e601e80b9118a 0x69c081809f09ed 0x10f405c889b0c56)) (q (w 0x1efc4c040b9807a 0x3dc41e410d905e 0x1e5a01ec03d0172 0xf44ca803d0fea) (w 0x3de2fb88ae8173 0x2e605c803d0fd6 0x212a0a2c6b30079 0x2e40a28163845e)))))) (q (q (q (q (q (w 0x8b449040b9807a 0x69e457814590ae 0x70e05c803d0c52 0x298a0d3c1a70079) (w 0x69c30a8163045e 0x2e601e80b90386 0x231401e822f109d 0x2a7401e40b98172)) (q (w 0x209205cc0b91136 0x2e401e80cf05b2 0x17ec1338a30807b 0x14543648c1b0572) (w 0x28fc1d1839f0a1e 0x1c843a78b7d0ada 0x1c5c4b187130d52 0x23640f1853f18d6))) (q (q (w 0x20ac462887111a2 0x2234466889b117a 0x18ac319862f0c32 0xf605c843d007a) (w 0x6200fc01f0071 0x2bdc43881450cd2 0xf201cc8af007a 0x2e601c86291672)) (q (w 0x1fac00c80c51039 0x6411d8258828b 0xf401c80b9028a 0x69c1218cb6834f) (w 0xf401c80b9028a 0x58e0b18018828b 0xf401c8145103e 0x58c40f8038828b)))) (q (q (q (w 0x224a0b1c039007a 0x16742d18b1d06da 0x334144899f07da 0x6465b81a78896) (w 0x214400f41c3807a 0x14f45be87211302 0x12e42dd823b0132 0x16844de83a701e2)) (q (w 0x7c09187d6803f 0x2874591401f96ae 0x1afc39189af064a 0x1e8212cc3a70cee) (w 0x20fc0f182590e06 0xb4c00f88d3117e 0x2d5c1f6859d0b42 0x176422580c5034e))) (q (q (w 0x1ef44e786150b52 0x2e40b181c3007a 0x211a00fc039028a 0x58c0e1801f0476) (w 0x6200fc0390172 0xf401c801f0e36 0x7e00f803915b6 0x2ce406782c70031)) (q (w 0xf41f7862b0546 0x293c00c4039803e 0x21c205cc7971982 0x2e401e40cf824a) (w 0x10f44a040b98072 0x1e5a0b1c01f028b 0x27c00f41a7954e 0xe43fa416382c6))))) (q (q (q (q (w 0x58c30c80530172 0x7e01e801f0906 0xe646483a7145d 0x2cb205cc4dd1571) (w 0x58e36b84c10c06 0x140c3838741158d 0x70e28284ff02a2 0x8d4435811d0fa5)) (q (w 0x9663c88851119a 0x964428823b1199 0x247c4b2850284b3 0x692144c50102a2) (w 0x64c1a483bb0ac6 0xfb453d83e48547 0xb6608b87c0858f 0x2672192c23b0f4a))) (q (q (w 0x66c08344798b2e 0x10c621884908337 0x1d62253c0d301f5 0x1d7a260c12d023a) (w 0x140626087c30236 0x10c20cdc0130335 0x11b461a450388d6 0x3c411a83228a0b)) (q (w 0x8d411987968647 0x18cc2e686a30646 0x251414285368647 0x10f401e85ef0bd6) (w 0x8c411580190c66 0x17ac49b81828a6f 0x14dc115843d0d46 0x13ea0c1c6330646)))) (q (q (q (w 0x8d415d8c1d0fc2 0xa142f287ed13b6 0x8ac2cd82310646 0x167421e8afb0c66) (w 0x1db40ea82aa850b 0x234414f8895057e 0x1e5c46288d91136 0x17cc4b5894b0a62)) (q (w 0x167421e8afb050a 0x18cc11580190b96 0x24dc57442858306 0x6421e803d046a) (w 0x8c40c182850456 0x8d440a403d8c66 0xa1631989568307 0xff201ec1830079))) (q (q (w 0x3443994183860a 0xd52155c3d517ca 0x10f4143836b126e 0x4c3fd8be10556) (w 0x27e416542ab8c66 0x255c5aa8a8514fa 0x18cc1ea8be117ca 0xaee11a88a30646)) (q (w 0x19c0cc81b70311 0xaac15d41b782a2 0xaae191803d0456 0x2f944fe846f143d) (w 0xc8c11a88a307aa 0xf411582ab0c66 0xaae4418800807b 0x198a0c1c46f0305)))))))))) (q (q (q (q (q (w 0x50e24e84d50286 0x9ea15dc46f1595 0x232c61e82cb14fa 0x9ee00880150016) (w 0xc6201ec2330079 0x2f82191c3890022 0x4400a83550596 0xf2a298c3c114ca)) (q (w 0x11ac298809f16e6 0x10f424b8491126e 0x110402a45318c66 0x18cc29882bb0a06) (w 0xaee2ca897680ab 0x12da220c00501d9 0xb2a298c2e309da 0xfc229bc0eb01d2))) (q (q (w 0x1d322dfcab115c6 0x14fc32a874b0302 0x606288849b182a 0x1922f2c2771955) (w 0x136425940658752 0x17de5f9856a8be7 0xfda301c1e30fa9 0x18c6475898d1336)) (q (w 0x2c52319c6351671 0x8ec38e464989ca 0x3c00480130cab 0x9c415c4663902a) (w 0x198e33187788d1b 0x2532359c361084d 0x1a4c4ba437d86fa 0x1b261c483188d27)))) (q (q (q (w 0x1c7236bc43b1431 0x2444747178472 0x1c7238dc00f0026 0x9e44014779845e) (w 0x79e26781e68efb 0x133e316828706d5 0xc0625f83010979 0x4c25ec2350e39)) (q (w 0x1c6c3d0c00f0012 0x1ef608e87ba8e37 0x1efe00780090026 0x2d023e9c43f07d9) (w 0x1efc33147d788de 0x2400987a10dca 0x1ef437247a1801e 0x198c00780090026))) (q (q (w 0x1efe09280168f7b 0x1f86235842f0921 0x4c00487a1111d 0x16ac4474009801e) (w 0x100c073871c801f 0x1eec08e8bb1001e 0xd2c1a782cd06a6 0x442007c009059e)) (q (w 0x8bc44740e781fe 0x44632a888e81ff 0x253218fc31f0945 0x7342b042f585ea) (w 0x29220e6c4d10996 0xd4c00784a3846a 0x1e86004834f0696 0xb34201824701d9))))) (q (q (q (q (w 0xd3c0078a49059e 0x16ac004834b06a6 0x5f2007c88f0f42 0x13a44ce417d89c2) (w 0x1fb621f83e48f43 0x86c61885870555 0x1b4c28881510d32 0xb442b285d90f42)) (q (w 0x10641f480b10696 0x2416582cf07ca 0x195632a80d08557 0xf9415586e70896) (w 0x83416782cb07d2 0xd4c56e888f0012 0xaae004834b069e 0x1fd600482cf1061))) (q (q (w 0xcdc19e807f0799 0x1fee27a888e80ff 0xb34165856500fe 0xd2c1a7835315ba) (w 0x1fe15586d10012 0x34404087fb0679 0xb2c1f4807f087e 0x83456e82cf059a)) (q (w 0xd3c3fa82ab0da2 0x1fe00483530696 0x1cda040c5a902f9 0x1fc438e807f045e) (w 0x241a5834f06a6 0x1444575887880ff 0x6ac503417d8a1e 0x1b465b484b50557)))) (q (q (w 0x1fb43bc865507d1 0x195600482cb059e 0x17040be898f0de9 0x73426c801f0dce) (w 0x240c22c872f0b52 0xb2c16885650dda 0x1c5c18e82cf059a 0x22ac1d3800f1142)) (q (w 0xd4c1a5834f0caa 0x1c720bec07f0012 0x2ff439881310946 0x22ac16782cb0bb2) (w 0xd4c1a7834b0caa 0x4a38012 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(4,163),(5,119860593524869),(7,118207298977924),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,1139537711398584407),(13,99143871148963304418385990),(14,77380587539285585618550941),(15,1139536063473451095),(27,103374078441400680801665031),(28,1657456611449118793),(29,98967322140813),(30,139103321989303),(31,109957672927297),(36,1044949476249731207),(37,1035941177416278159),(38,1108003719927357575),(41,9372085527155850346583),(42,139103322169537),(44,16643530781),(49,12101573059248096747537),(50,500950148459655933253255014664144809173009),(57,689133216293068933),(59,936859236700397701),(63,657599221734449224),(64,616563963369035775440288284806),(67,76473081297118850762317849),(69,108313439240333),(71,16644276289),(76,9187550532977523703905),(79,16980517089),(80,66498963746516190161420421),(82,7342691439533838475398),(85,7674638263315883761806),(87,7748447747163028619411),(92,140204444623079),(93,1116979029519540358),(103,136352326983705),(109,983027757818548728225922801668),(110,564567156213756615689453674644),(111,16644833345),(115,990895282651824155),(119,117659959222405),(123,136354475507737),(127,824258247410106500),(129,1139547611433074913),(130,9224371956933029240979),(132,122608030015634),(134,136902084034612),(136,84122438516868),(155,51177427936563469212387987540404125700),(156,13245334269153927553118),(157,548888),(158,138554573168781),(159,136904097587350),(160,108312969494662),(161,609138438938101360918879723692),(162,9445872508401713160392),(163,77380587593335930254500013),(169,13134536697924534214661),(176,810742502202318980),(177,9408961000907109638327),(178,1026919682362613892),(182,32038674249289998237229062),(183,77380587588826833874542796),(185,1540300897656692758),(186,139654688088190),(190,9372067466025009971313),(192,38388006967746293205286953),(193,9076811512392852299977),(195,911213333594141958286417928200),(200,307041168638452088749129302044),(204,10920927384338228887560),(205,10940022939),(206,102266259734690),(210,8892402627796626940069),(211,16644571288),(219,89464237222577361268318233),(220,115465993148859566883962927),(221,277330607695589446404865884176),(222,1612345298024652847),(225,4612167959117216260137),(226,136902151045160),(227,594274090083926928477748560008),(228,1711436584052031539),(229,15385147558008749203476),(230,628947897750361596845895565510),(243,262462633281657466569179332624),(244,2271892347914856037619194541916176),(246,136904231624800),(247,77078097884012491241300130),(248,8892168410377017901201),(249,837766848812695697),(254,15348082927576656674823),(259,9482747950257939423257),(261,16979828883),(267,1135044007576961088),(268,125908846616709),(269,14020088513050473963612),(288,539068416266718458408634578121970246172713),(297,9187519001181518635156),(300,107),(301,136902150914072),(303,136902150946844),(305,1108009767241474203),(306,14020088513050473570349),(310,1153061709319733421),(314,51177427936563469212387985891740778502),(317,4564081967666118052877509807964262),(319,1032535088169139764695795048484),(322,1139536065151434945),(324,3948067158065498464297),(325,77078356138405333248000157),(326,1153058410315260105),(327,9298023808193998979227),(328,89464237222577360865640473),(333,1720444882952609823),(335,869299743725289634),(336,1148524020670759074),(337,628946386297930151885490462885),(340,1148522920622260386),(341,990887036851560596),(342,136902150463513),(343,139650796011693),(345,105563317608512),(346,9335079445721226248392),(349,138003139313814),(352,80273342496835),(354,188022797295683),(355,70126147137333933349601433),(357,887298196832829572),(358,896305396087570564),(359,950348591616016516),(360,124804368744580),(364,12214345757),(365,1459208065542299652),(366,1459221259950268420),(375,1026932878649892996),(378,3991987215781190081523141789265487285484634156),(381,13208332681418627137543),(384,886463599641378489965073776712),(385,12027736546106405347334),(395,963883583378350214),(396,1035941177416278150),(397,1035945575865442438),(399,107598382897339361682595911),(400,1148550411231920335),(401,8486484173537817460935),(402,136899667894337),(406,85766269272089),(407,1337602078234935316),(413,8449545644995675234440),(415,136905305366640),(419,15053020595190753755202),(421,923326993851793540),(423,932334193106534532),(425,986377388634980484),(426,119860593524899),(431,14020088513049064480837),(437,1153060606586691772),(445,1657386791655301168),(446,2150170653798176453410861072367660),(447,136902621012040),(448,15237582624165011775561),(449,115465033918169381509677135),(450,7933005284632488460420),(451,4685981958111276752969),(460,136902150914145),(464,170159960956085300133604519592278347857964),(469,34156139337704901708029969),(470,1720444884026400827),(478,1121496923804008488),(489,1540282755445891091),(511,122060220711062),(514,1013428127551529110),(517,126035128804232467466305562),(520,140752589643931),(522,125908846977172),(531,262472305979671133941301526556),(533,307041169708493860410606764060),(536,1153060607929073883),(537,1153045214363574429),(540,136904231428192),(544,819738705199775877),(550,9445872513899338244253),(554,119688342092277903713206338),(557,16711360542),(558,14093884496543895789647),(561,1540281106178498585),(564,2555846082366163931527589801771038),(572,76171440408285519812329668),(573,139653010940118),(574,628947897160025248592247275670),(575,1071984270166769830),(591,15436906723),(593,1121476580557750397),(595,1261090910469521416),(596,13134568224770857803817),(606,1121502419886325892),(608,9664208921),(610,7084252354570109820981),(611,1126035161940942995),(615,9335174010317412245661),(617,14021128846212858519629),(623,32040297616812779986280454),(625,139646433239065),(633,8892344063958369771656),(636,136904230830144),(640,12886081561),(641,1153060607929049303),(642,77380661420837475651690679),(643,1135039063399170220),(644,631419243840446821342454792354),(645,1044949476249747589),(646,1144052860663316666),(653,51178016225478991900676069276831260692),(656,277331515939669825596911108140),(661,16712130662),(664,1062975419631083684),(667,7932987261437885997188),(668,140754200363223),(669,123155503644737),(678,7748786679091591283086777245089855),(681,77380144830941916288123055),(684,77078097838972647616594086),(685,250083535267882063511752671273),(686,1139543212245459092),(687,633902378470275652120437309614),(688,1144046262788145326),(689,1144045712428351662),(695,77075773310498890396647488),(699,8458527406315127535696094236581894),(702,9445818464106941358256),(705,14765744324),(713,1878068121400131634),(727,16980336836),(735,63477573957288181621832027826392064082),(740,123315119627687931564097602),(747,1144046262788087982),(754,11363757328498919055401),(755,123155503390744),(758,255046176679795866753950859272),(761,9187519006130528878756),(763,61146779985817524438604509915531132972),(767,131948912058393),(769,314474553079777614144354091049),(771,77078097816453000413569202),(775,1153061708313116862),(776,120959433679001),(777,77078245444448234050519202),(779,309519165997544756919495245870),(781,1603389776487833701),(792,8377269068686499480202566817071126),(793,136905372786913),(800,1463706163987136516),(801,3481897),(802,1751958533056086060),(803,1787965337157812228),(804,616566985794377865346520776836),(805,1823994134176776196),(806,1842008532686258180),(807,1724931989905834064),(808,136902083813440),(809,3547445),(810,1121520012072370308),(811,1769972931565568044),(812,12987016787982040137801),(813,112713432014996),(817,1335320),(818,3547417),(819,3219739),(820,16644579481),(823,13135072653769861390372),(824,3252519),(825,1153060608667033757),(828,3449129),(829,1148555905367113890),(831,3547433),(832,1153051809688305837),(833,14499618272979467206722),(834,1783483730447679532),(835,14794766178158820032578),(836,1819512527466643500),(837,1842030525603495980),(838,11806479192865823432752),(840,38387896287284599256899625),(841,11400659863431165681693),(844,14056905428455328612372),(845,74357498236005667501957255),(848,80273342496875),(849,1153060609606557853),(850,3121473),(851,140204444623077),(852,3547457),(853,1044961022799741061),(855,3252549),(856,3318085),(857,269902968640626434001976442908),(859,3252551),(860,125351036985369),(861,1121496922730266648),(864,33249260523574189116170278),(865,139646432976921),(866,3514697),(868,1035942826683719814),(869,124826092304153396034289690),(870,14610298737421724516418),(871,3318109),(872,69219342092158518741409940),(873,1026900988382969956),(874,900800198816596040),(875,140752589529289),(876,9408961004756541432034),(878,3449175),(880,3514711),(882,864771401797632064),(883,1134987379439861884),(884,864795044384989340),(885,10201341981),(887,12618036865012607639574),(888,1080944183911415920),(891,2892105),(893,3514721),(894,963850593599782998),(897,3416421),(898,3449189),(899,3481957),(902,14020088513050473963580),(904,3449191),(905,3481959),(907,1121489225746792580),(908,1153054010859290829),(909,1581219),(910,100065357119620),(915,3481969),(916,13134969048988199067689),(918,1860053722890649650),(919,1035908187637710950),(920,684627416702812184),(921,139103322128532),(922,1008886589873487968),(925,1607818055877165076),(926,1153060609002791112),(931,3137845),(932,107605761626495690282967060),(939,995374690807808016),(941,1148554808607236246),(949,1080943079768596521),(951,1148557009375428796),(955,9224493560170953719986),(956,1121495822816559236),(958,4612194980714175078429),(961,118210789040263),(962,1031448572636463213),(969,13577312604387119996969),(975,1108003719121903763),(976,623997044287571273169042481348),(977,1661854653530554376),(980,9335065921724982919302),(987,1134992872366907445),(989,80273342496798),(990,1573027),(991,5756041750219114160153),(995,1715904446934171668),(1001,123708212748436),(1002,314474553079777614144354091056),(1003,1108009217821368518),(1007,4612235513113841639501),(1008,140752589643991),(1009,13134545706772720951337),(1010,51177427936563469212387987541813526534),(1011,419248647505922664539475915849179544715280),(1012,136899398729752),(1013,140754468380829),(1014,123709152592029),(1015,1085493419378811016),(1016,136354073264332),(1017,7268841412844082880644),(1019,1116993323170717828),(1020,262470492037476336092465086468),(1022,10920936384940078211079),(1024,11363649242107862130708),(1025,4612194980714644938793),(1026,108211479504872670568833097),(1028,1153045214430568593),(1029,8560329705973257527462),(1031,1540278906014343187),(1032,84122638991388),(1033,12618036865012607426579),(1035,30528992813381748808515604),(1036,77380587633869427754893516),(1037,13208364209366475923529),(1039,136904231297120),(1042,9445872508401713160340),(1046,136902620020800),(1049,1008859098927800343),(1050,123151745294361),(1051,16711688216),(1052,123158187999257),(1053,14430011540),(1058,14093884491596093415511),(1065,11363649245956354228265),(1071,1085487370991116421),(1078,107599010140683813456879657),(1085,633901773896658357116427010258),(1087,1337631218984419376),(1090,15385147566807594008612),(1091,1153060608666992797),(1092,1612420616517640259),(1093,6641530511650326749316),(1095,136349240836228),(1096,1603420021110743107),(1104,981902380337037398),(1109,1008926177124515936),(1116,15237506057473787895815),(1125,1080983771162443888),(1127,77380144857966263972266129),(1130,1391626030229389320),(1133,136902083084312),(1134,12618036868861838114889),(1135,12618036870511105556559),(1136,1720444885033271358),(1137,16710631448),(1138,1148541614803255489),(1139,34156213174253781957345348),(1140,1148536116574019782),(1141,3383639),(1142,60450460408816211336028227),(1143,31133308234815862963617800),(1144,3416445),(1145,108505778346419773397311553),(1146,1153061708313116883),(1147,2150190453584585897409895756611588),(1148,8117549263472565567628),(1149,1540282755446104086),(1150,136904633532480),(1151,1085491218744877213),(1152,1153060608667254932),(1153,4685981958111478079561),(1154,83569393803288),(1155,3383679),(1156,3137917),(1157,38388006873161902521286687),(1158,115462211010693),(1159,115462211281029),(1160,3121521),(1161,37783433377478385121067088),(1162,11363464594523139842073),(1163,1148557009912430812),(1164,16644251712),(1165,1157562001754161216),(1166,1153060609405583580),(1167,1612349146651205702),(1168,16644243553),(1169,1157562001888608320),(1170,1148557009912299708),(1171,1148541614937571521),(1172,131948912320537),(1173,141295700901952),(1174,31133566520765789206003734),(1175,1049444273005002792),(1176,8707894651363880632489),(1177,13245334264205454065726),(1178,77380587588826834210005192),(1179,140752589652175),(1180,127008023060630),(1181,115465033918161135642271766),(1182,14765711508),(1183,120960373596361),(1185,38388006967746293205008422),(1187,1724940787072729168),(1188,3023207),(1190,262470492037476332793191841836),(1191,8117513257767505510534),(1192,77380144848956864083656849),(1193,13134590742770001485897),(1194,1657456062096048176),(1196,38388006967746293205270608),(1197,3416373),(1198,9445872508949925167261),(1199,112713432014995),(1201,3383655),(1202,2941285),(1203,38388006967750141026107440),(1204,279807698323486957053413761044),(1205,9445872513349582594236),(1206,1860047126156558406),(1207,37783433305389451108917273),(1208,37783433305389451108974621),(1209,37783433282875301464145940),(1212,9076816019291618558130),(1213,10920801280799883444249),(1214,103367843513964111937658905),(1215,1612349146651058246),(1216,16710533144),(1217,2531625),(1218,1044961022799585444),(1219,126450682830873),(1220,105563317608472),(1221,136899399000088),(1222,15237506057473788264470),(1224,3137879),(1225,1153060607593316540),(1227,3449161),(1228,9445881522749001547998),(1230,76171182117838041390874820),(1232,76171182117838041390874757),(1233,11990861078954968186946),(1234,12618144956902162448454),(1235,9335097462319832735945),(1236,77380587593326032367927453),(1237,13134536697924198768681),(1238,8560226109437798129797),(1239,10920927384338698674214),(1240,9335160511064878760114),(1241,1711437685778513980),(1242,1080989267109322861),(1243,633901471333153050184327495884),(1244,732949363068061302342146899973),(1245,14093884496544566927454),(1246,136904499732580),(1247,105559626350617),(1248,9408884439714383716527),(1249,125354526933057),(1250,1044961022799282309),(1251,12101392913613734617113),(1252,7748194942241286616875219410231340),(1253,1153054010859307215),(1254,99136086609449551411879961),(1255,10469777473),(1256,9445872513349582594196),(1257,15385071001762416369684),(1258,9335169504511982567449),(1259,122060220211335),(1260,3481929),(1262,105563586043929),(1263,1720444882952634419),(1264,136903560536150),(1265,136903559659584),(1266,100061396803607),(1267,1080969471202172953),(1268,12885696537),(1269,1157564209166032921),(1270,1607853794636169276),(1271,864783493941755929),(1272,105565330874393),(1273,9076811512392852299974),(1274,1108009218089869510),(1275,1040455223679312073),(1276,118210789040275),(1277,135254360244374),(1278,9150584977888808198276),(1279,869298643609600157),(1280,1062975421307985957),(1281,864738961506115607),(1282,314470321470415540720478142508),(1284,7674777890300112208007),(1285,34156213174254881468891184),(1286,9445872504553489531099),(1287,8781695141208258961583),(1288,1153060608667295932),(1289,4685981949314176983088),(1290,34156213174254881670037540),(1291,1612356293946564678),(1293,1153054010859249871),(1294,9076838540031285583911),(1295,633901773121827541579378098328),(1296,65894242622850078675615876),(1297,38388006967749041380261936),(1298,105563586043968),(1299,314470925933311839435676106760),(1300,990895282651799685),(1301,1013430327111630998),(1302,1031438677367398553),(1305,1031448572972048548),(1306,8892375604550803497161),(1307,8855301925678172479529),(1308,65894242622850079749456006),(1309,1720444885033402430),(1310,14093884498192089227295),(1312,1148536116574019785),(1313,139102315454665),(1314,1612358493171146819),(1315,13208440776058035019846),(1317,7674750854955835465861),(1318,2515281262251981717995589676318748),(1320,13134644792563942072388),(1321,85768416755737),(1322,14020097521898996146236),(1323,99135717629532080812924953),(1324,1711436584052031547),(1325,16643792921),(1326,127008962584740),(1327,9408979023553701462238),(1328,1148554810352271575),(1330,1013429776952729733),(1331,83567246024728),(1332,9445881516150925017278),(1333,120960709066900),(1334,1603406269162233892),(1335,12101424440460527869977),(1336,14020088513049668231213),(1337,869294795519819792),(1338,124809335308436),(1339,10920927381589449711621),(1340,12101424440460393652249),(1342,65894390187793823386845316),(1343,8892375605650314944687),(1344,29319919527915765965029384),(1345,1445725307562344510),(1346,968389382095954055),(1348,12101519016052702519301),(1349,1607807609510068232),(1350,139104865722574),(1351,309519165702432888233877053493),(1352,12618036868861837647879),(1353,13134536697922923634724),(1354,105563317608473),(1355,1117025213370474697),(1356,1026936177184374916),(1357,8560226109437798326437),(1359,38388006945224996063772752),(1360,10920981420936351916049),(1361,140202431144134),(1362,8560226109437932347527),(1364,115461875736723),(1365,633902378359595187678180262094),(1366,1144052860663341242),(1367,115154353777909426801123369),(1368,1720444885033402462),(1369,12147499033),(1370,77380661420849022000152751),(1371,1062975421308903557),(1373,140204713124072),(1374,1144046262788169902),(1375,13134644785966536564809),(1376,1067478469435760772),(1377,4549872033103966266778950729439387015143039042),(1378,14020088513049064284205),(1379,14020088513050138124341),(1380,122608969900183),(1382,38388006967749042118557776),(1383,1035950524204638342),(1384,77380661434355418943291554),(1385,9335178533710866424028),(1386,594280739471172763566899650624),(1387,9445872513900143747292),(1388,5192923331761425261500518847054021),(1389,16711360576),(1391,63778253305456582278062212),(1392,74357424376962982666748038),(1394,115457101755155197662339103),(1395,8892375604550803300525),(1397,1121526065091354820),(1398,9187519006128649724039),(1399,140204712665245),(1401,465523892125557326400555437718122614956036),(1402,38387896287284599861264464),(1403,16643792961),(1404,14765711556),(1405,125908847050953),(1406,1139547611097530583),(1407,1603340847884836900),(1408,1121528813467713737),(1409,1026935627428962436),(1410,4612194980714980483113),(1411,1121520017173348545),(1412,14765670533),(1413,9445818456959444811977),(1414,120959769223301),(1415,1013430876867518665),(1416,1040449725517054102),(1417,1603336997177827369),(1419,1387141674538803220),(1421,125908175888532),(1423,2924853),(1424,1108003719927685270),(1426,140204444623049),(1427,36875853429412795251048468),(1428,628947897160025246942979834006),(1429,139102650605716),(1430,140754200355017),(1431,14094540948),(1432,262474421489161483201370275844),(1433,122060220588179),(1434,140752589668509),(1435,1724939137335443526),(1436,140754200436967),(1437,140754200355045),(1438,123708817047700),(1439,140204444549345),(1440,135254830145734),(1441,1108007568553951367),(1442,1080994217999245484),(1443,136904097587335),(1444,1121531563320606945),(1445,1121528813937500375),(1446,9335137996365948010660),(1447,71637304344289428509073540),(1449,633902378359608698477062373582),(1450,139102650998985),(1452,139102650605721),(1453,8892375592454497796232),(1454,9445881516150320914622),(1455,138003609215111),(1457,123709152272532),(1458,1031445274437263513),(1459,14765162643),(1460,1067474069576982676),(1461,125907571474579),(1462,9408852908469007302810),(1463,1153061706366836926),(1465,140754468610253),(1466,140752589553869),(1467,120959769190533),(1468,1108007568822427783),(1469,7379269648765816537155),(1470,13577312605486631624745),(1471,12618144951404268347417),(1472,120960708747417),(1473,1044961021591625926),(1474,1085493418707771593),(1475,9150634525732254580777),(1476,609136020754357694537387278470),(1477,125908847091913),(1478,9076622340864584368191),(1479,1108007568822427798),(1481,70126147096801536703266948),(1482,10920927384338698674184),(1483,125907571515539),(1485,7932955736241568268438),(1489,1144037465621381325),(1490,6003845802397697481859374094794756),(1491,71335072983970160288530573),(1492,71335183677961894102401192),(1493,124809201172684),(1494,10201342017),(1497,1013429776953188487),(1498,77380587633858430155210914),(1499,123709152665801),(1500,1387177408666705956),(1501,14093884498193834369086),(1502,9187514498681872695496),(1503,279807395833728110513388732462),(1505,97925795618181276881854485),(1506,12101528030949210136644),(1507,8560320698774741164228),(1508,12617996332615759765525),(1509,125908511432852),(1510,1044961021792952484),(1511,13577366650333441073200),(1513,14093884496544365551703),(1514,14093884498193632993367),(1516,15385134050510213890067),(1517,131957302001805),(1519,140204444549313),(1520,139103322169540),(1521,14765711493),(1522,139103322169477),(1525,2150190453584401461496005454520324),(1527,10920801280799883427865),(1528,1035941177416278183),(1530,15237474523479968129046),(1531,21104030009139818081447655068085469228),(1533,106390158108042179981795401),(1536,42540468498611523239314187048550318286),(1537,4685981949314176983048),(1538,2535603291982257610035363467460649),(1539,12618144960200965808201),(1540,10920927390935567114248),(1541,1013431976714641553),(1542,15089828501747556081668),(1543,1711436585125765173),(1544,517249969098023311461261407400700556984364),(1546,14093884498193834369118),(1547,1657386792661942317),(1548,136347965448279),(1549,14905541226988472623148),(1550,125908712800453),(1551,89471357796387604540751878),(1553,10920792269752002215943),(1555,3657466509065925752195006043365936717879115780),(1556,10920963408737201324040),(1557,1139514621787897884),(1558,9335137994714801275044),(1559,14610330271413866733609),(1560,1711436585126035507),(1561,487302628465916385529092530473523625476100),(1563,12101455965657785245703),(1564,626467786025566774630070681732),(1565,119860593524918),(1566,1035947774888738918),(1567,14020088505352482988085),(1572,13577312601638340788271),(1573,12214607897),(1574,115464222261428487545389103),(1575,13577312605488510509093),(1577,12282405027),(1578,16711688244),(1579,1117016417277452433),(1580,1153054010859290769),(1581,1139543211977179281),(1582,1139547610426384585),(1583,13208440781556264263750),(1584,77380587539282836839481501),(1586,1085493418036633764),(1587,70126184003803232857030790),(1588,9076843046383383339107),(1589,108203546837467422882717769),(1591,1112516666678870180),(1592,136349105774617),(1594,136904633532440),(1596,1932095923027591238),(1598,1121524412534521928),(1599,1148557007965921437),(1600,6003873049170070558240544252821510),(1601,1153058410315161801),(1602,851279296895164548),(1603,8560320698774204096645),(1605,9445872513898667016349),(1607,136900540301336),(1609,1008892084880941081),(1610,1860056473280561246),(1611,136905305038960),(1612,136905304703000),(1620,7084410015749225414812),(1623,16711491608),(1626,11363433067675876753413),(1627,85772108308545),(1628,139104932995303),(1630,92363339137049),(1632,16643530777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2544196,get4 s2544196 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2544196 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x185461c84d91801 0x128c373801f0b96 0x1de438b865502fa 0x228416582d10aca) (w 0xd4c1a5834f001e 0x3e03f831d0012 0x223a03fc1b91299 0x11bc5a1417d801e)) (q (w 0x19562358b428947 0x10c21fac58907e9 0x2f1c4ce44318c32 0x1bd606383e88ddb) (w 0x3a38bc0b30005 0x2ecc00a88cb0016 0x24dc24b846d0772 0x214a007c61f0922))) (q (q (w 0x7264ad88f10392 0x16f239bc9d11049 0x16642ce836d15b2 0x1de61f383ed1202) (w 0xfb420a803102c9 0xb8c5c98afa8feb 0x1fd4016816509d2 0x21d411a885a8feb)) (q (w 0x20361718b928ff7 0x24e04d838f0125 0x2c6a1c7c525095d 0x78c346480d901a) (w 0x205624d88168d1b 0x1d04107858b0e19 0x2bfc38587070ca6 0xb41f4420f8a22)))) (q (q (q (w 0xc8a40bc3d50062 0x124424a842f0876 0xe4c1cb83fe903b 0x112421b800a904b) (w 0x16d418889f2905f 0x20c621d87188b6b 0x20fe05a82790429 0x44a43cc3d91551)) (q (w 0xb72147c10f051e 0x54440a488386ae 0x224e2358b8e902b 0xed61da86350919) (w 0x1bd22f9c49d0be5 0x3143dc46f585ca 0x22fe21b83e6912b 0x123a3e9c0c50fa5))) (q (q (w 0x3041f348c9887e 0x13bc57e48cb87b2 0x6840cf821491a7 0x686112860e833f) (w 0x183e1a48351089d 0xf32480c4e91705 0xc1400543cd8716 0xba459e494194fa)) (q (w 0x2edc17187a0928b 0x3f24a5c5990b2e 0x74404849578186 0x7462d58b408123) (w 0x26ea479c8f3148d 0x1adc34184550b8e 0x18a414644558d6a 0x43662a810c8d07))))) (q (q (q (q (w 0x19ca35bc00501a1 0x112c1f28b091582 0x5124b0c62d07aa 0x139459f49758c56) (w 0x1c1418f891e92ef 0x126c39c873f12c6 0x263e18a8782863f 0x12524cac9ff057d)) (q (w 0x13942de499b96de 0xc024cfc637133b 0x258c483845588aa 0x7760ee857293a3) (w 0x1004209c4130b49 0xc62053c0a3014e 0x2424edcaa316f2 0x23d447440918736))) (q (q (w 0x20f6086883c91eb 0x23d61c6838911e9 0x2c6c17185a10f41 0x27ce1c481d08f43) (w 0x2ef2503c0b11075 0xcda50cc35108d6 0x28be5aa82e31282 0x2e8a518c07915bd)) (q (w 0x16c452f4a3f8692 0x17f22aac55508ee 0xc54588454d8a9a 0x1c4184833a8bfb) (w 0x7e431d88ce8677 0x25264a4856a919f 0xb32524ca3f05dd 0x7445a3813f0146)))) (q (q (q (w 0x1ade00686b6949f 0x2961f280a5082d 0x29aa52fc5d11555 0x18945344a6385da) (w 0x2ed40e7899894d3 0x24f2306c5cb0c1a 0x29ae1ea8b09149e 0x24e253dc1cf0ac1)) (q (w 0x1c5a49cc2e50a6e 0x2e9c1bb4717816e 0x202621f880894fb 0x10a621683450851) (w 0x10b62db830f0d35 0x2ba1efc3df12f1 0x73c11440af844e 0x73e2db8179141e))) (q (q (w 0x3a400a8a35062d 0x133411483930bae 0x9842ea800d1016 0x8141ec85a50cf6) (w 0x65c00985b7093a 0x3040574197832a 0x16dc1ec8263032e 0x30411040af893a)) (q (w 0x6740ad84b10362 0x4c102849d02f2 0x149c53d40c1815e 0x67410f86050962) (w 0x2a40e782290b4a 0x2bc00982050146 0x304266880b0726 0x8820cbc5b7093a)))))) (q (q (q (q (q (w 0x6c60ad84b10362 0x89e4d385cd0029 0x16941138aad129d 0x73c07480ad062e) (w 0x65c0d8819d1382 0x30440584cd0726 0x16dc0068013015e 0x42056c205093a)) (q (w 0x16941eb8c1d071e 0xc5c027822904c2 0x2b9c0ce82050992 0x16dc004849d14fe) (w 0x57c44740af8aa2 0x271416540c182f6 0x8bc06041978966 0x2bc268817b032e))) (q (q (w 0x16dc004849d015a 0xb340af8196815f 0x127426684cb02f6 0x3062db8009015a) (w 0x57c113c17d0de1 0xf8c2594261832e 0xaa42d2815b0362 0x73c11485d70c0a)) (q (w 0x9840bd880b009e 0x240568205093a 0x3fa0adc0c10b6e 0x56c057842d190e) (w 0x2be056849d0182 0x2b40cb815f01fd 0x1a6a056cc53093a 0x2b4060c5b7062a)))) (q (q (q (w 0x26c2056c49d015e 0x13640d340af87b6 0x2b6056822d0456 0x3fe28683510ac1) (w 0x17c20adccc10f2d 0x1dac51b4197888e 0x73e60e84ae8363 0xdd41b7836914f9)) (q (w 0xc4c2ac420586e6 0x1ada130c17b0b6e 0xf5c1f483e5086e 0x73c5a785f284c7) (w 0xc4e26c849d183a 0xc5605e80c7069d 0x177a1b4c3c90925 0x68e13982b90346))) (q (q (w 0x70647081c11561 0x9ce217843b0fe1 0x25aa1b9c46d0861 0x174428243758c56) (w 0xf6e1ed8654871f 0x23d21f1c62b0e6d 0x10d4506442d88ee 0x50e2db81428863)) (q (w 0x9ea249c38b13e5 0xb1406d427b86aa 0xb161ac8a4c81b7 0x372017c02f0141) (w 0x256c2bb40a1819a 0x1960bf806481bb 0xec14781ab0225 0x4f45b4828e8077))))) (q (q (q (q (w 0x22e045828e8227 0x153209ec00b044d 0x172438f834708c2 0x170c20385e08357) (w 0x134631a8c588993 0x2452282c5c10435 0x11c45a1454d84f2 0x18bc50845518b62)) (q (w 0x15de05f8b668ab3 0x21322d2c4e51695 0x216442d884111e6 0x17561e08c3c8b93) (w 0x512302c431143d 0x16b42de860518b6 0x31440489370496 0x1752302c4450c56))) (q (q (w 0x5c40c745d5876e 0x181425681f300d6 0x10c435185eb0502 0x16bc1a98375003a) (w 0x175449a80cb0b9a 0x1fac62d85770ef2 0x231431584971012 0x21a20f9c445100e)) (q (w 0x173435187d10242 0x1d9c2228937187a 0x2dcc462862b03e6 0x18ac24b88c50c56) (w 0xc620f9c8c5088a 0x12345af83fd0772 0xa062ce85950692 0x2e6a2eac26712b9)))) (q (q (q (w 0x220c193460581d6 0x8ec42c43298652 0x19ee2778b4a8cab 0x125234dc42d0929) (w 0x1f6a378c49106ca 0x1aac189471f823a 0x255a189c4d9093a 0x1c7c3cc407980f2)) (q (w 0x85e42c82170caa 0xca2086c22f0219 0x10fc58646418c82 0xf5c2178afa8cab) (w 0x1cde25d893a8e3f 0x19320a6c14d1525 0xc3c55247db829e 0x150c0b484be9017))) (q (q (w 0xd142698c26897f 0x3a0d5c64d0356 0xbac1f6400f887e 0x7c60fb81f085d7) (w 0x2f320fbc0231075 0x2612269c3e50fea 0x150e2d08b93004a 0x1ca1c7c627071d)) (q (w 0x10644d940738186 0x122c1ad85dc8187 0x35c1fb435b8842 0x77628c81dc8c9b) (w 0x12a28cc35114bd 0xd544a0404b872a 0xd9c1c488a0872b 0x220e23989ca8feb))))))) (q (q (q (q (q (q (w 0x421afc35d06bd 0xad21edc3db0946 0x17f411342b587aa 0x228662f89ba8947) (w 0x1ccc5f280bd044d 0x2fc11348f587aa 0x32c48649158196 0x26140168648921b)) (q (w 0x213427782e31636 0x18dc14685970b32 0x16c5984649841a 0xf4c1e8818506b6) (w 0x190c37d874507ee 0x1a5c32988eb0e5a 0x2a2a1adc68f0d2a 0xfa416987e301f2))) (q (q (w 0x11641ad88010162 0x3e62e0849b02a2 0x4bc0c485e50fcd 0xfda1adc67f0ca6) (w 0x1a3e37187530e6e 0x2ee402d80b311ed 0x194c1ad88010bca 0x216407c81690d1e)) (q (w 0xac409387a50d46 0x21440a884591086 0x29cc287895081f3 0xd6e0978aff0eba) (w 0x3e447d86db0e06 0x6ea07cc15108b2 0x26bc07a8061033e 0x2f4c25d854b030a)))) (q (q (q (w 0x1c044758907134a 0xac433f865306b6 0x16442c5885102a2 0x1c2c1ad40618402) (w 0x1860a8806101eb 0x200207ac15101e9 0x18407a865301e6 0x19242cc859501f2)) (q (w 0x18dc5ef828d10b6 0xcfc122823509de 0x18dc146852b18aa 0x91411a8821067e) (w 0x1772030c2b113c6 0x14e403040f58d32 0xdfc19f863709de 0x26da030c24704b6))) (q (q (w 0xe5c1c8843d1202 0x125c2068b751876 0x18dc42583c31602 0xcfc030823509de) (w 0x1a4c41f406186fe 0x11d4082838481f3 0x18446841058ba2 0x176c39483ec830b)) (q (w 0x1bc113419f8832 0xcda03cc07901fa 0x8ac41e435b8612 0xe161018bd88457) (w 0x11e02880470671 0x14607580e9044d 0x2eda25dc43f0aed 0xc143eb452b87aa))))) (q (q (q (q (w 0x27e44498940860b 0x2c2a074c5b901d2 0x2340e945d188d6 0x10845fb408d82ee) (w 0x195c34e829c82ef 0x192608e87c083a7 0x1a3e1228841195e 0x2af42b0839b0155)) (q (w 0xdc418940ab8326 0x2ea42838349069a 0x1e94097875d0156 0x18dc31082bd024e) (w 0x1a3c59d80f10496 0x2ae26c849d0132 0x210415ec1230f81 0x2ac3bf82470627))) (q (q (w 0xec25840ab9096 0xc9421f80c50226 0x18d431c824b1082 0x2cec26c849d0156) (w 0x19244c0403b8d1e 0xec11f8841041a 0x212c31683128077 0xee01d8b3b0c56)) (q (w 0x2eb2055c1310f31 0xdc4575439b8476 0x127435589a105da 0x131c113837189b2) (w 0x2ea2263c49d0b52 0xe6c01d45618a0e 0x8241ee87768737 0x136424e80c10282)))) (q (q (q (w 0x26fc11d87808183 0xec11a839b0076 0xe6e31585028283 0x17cc0d7881702c1) (w 0x1421eec0ad15d6 0x18fa281c3dd05da 0x88c60e80af1126 0x140c1ee82351676)) (q (w 0x132c18886d9099a 0x2be24e84d90b52 0x64c15d86010bad 0x12742588ba90182) (w 0x30659d80ad09b2 0x175a111c53b10c9 0x2cfc2b081cd0326 0x3041b682230c56))) (q (q (w 0x140c0578b3b104a 0x12742d4823b07ba 0x50411a80ad09b2 0x2bb426340af8076) (w 0x64c0ca85d701fe 0x127431585610183 0x3fe59d80ad09b2 0x73644f80190c7d)) (q (w 0x2ea207fc36d01fd 0x73431580ff0182 0x136411d8b3b093a 0x2b1a060c0ad046a) (w 0x187c11140ff8b16 0x2cec11a823b0182 0x6bc1b881608183 0x7362f980ad15d6)))))) (q (q (q (q (q (w 0xaee00c862b113d 0x15840ca850d098d 0x127418b834906a2 0x73417184d9015a) (w 0x133426586d902f6 0x2cec15d81cd0182 0x136424e85a90476 0xec0a080af015a)) (q (w 0x8ec3198222815b 0x50401d8235015a 0x1a3a01dc03b0472 0xf5c53240ad8472) (w 0x15dc24b817d1612 0x27344258639087e 0x1e9464080350082 0x2a8441f8bb90eba))) (q (q (w 0x19fc32986c50332 0x544252870b0e12 0x3c4428883d0496 0x2be41080670a22) (w 0x2102060c1250f49 0x2134057823f0c92 0x271c50e856c815f 0x19fc4cb872712f6)) (q (w 0x1c343a2873f0e82 0xfb416980a104ce 0x144441080cd087e 0x212c060831d109a) (w 0x8fc42081e31566 0x286410803b0b52 0x5060f2887f1541 0x30ec17782630e39)))) (q (q (q (w 0x5043ae83c11452 0x15dc1ce880304ce 0x1e9421f8937092e 0x144407886390efa) (w 0x213441e8151063a 0x274c058819e8283 0x67e0a88703110a 0x66464080411399)) (q (w 0x54403386770d7e 0x88e348894c839b 0x200c135819f0399 0x20f412581411096) (w 0x2bc2c384990142 0x2b441088510972 0x213442a851101e2 0x15dc0be40a18076))) (q (q (w 0x29b404040af961a 0x30ec39f83070e0a 0x106422484370436 0xec4268511015e) (w 0x80c05988008103 0x30bc38586470ca6 0x16c16985730952 0x202c640833d073a)) (q (w 0x20401a830f00da 0x1d743d286770e46 0xeac13c826b033e 0x210c25c81511006) (w 0x2134288882110a2 0x27c202dc4e10076 0x2154056805b18aa 0x81a02dc0a1108e))))) (q (q (q (q (w 0x211c596805b0b82 0xf5c5d9405b8142 0x10fc05783e704a6 0x210412580c1019a) (w 0x2cb402d884b0c72 0x2b442a80a1108e 0x18b44f8405b81e2 0x216462e8b2d1096)) (q (w 0x8741b5408180b6 0x18ac1f182b517c2 0x2864248ab31096 0x258442581270f49) (w 0x2124050824b050a 0xec0568081003e 0x16e02d885901e2 0x7c62e83131095))) (q (q (w 0x21544208b0510b2 0xec42680ad1042 0x20615e884a803f 0x17f447a812b1095) (w 0x21645ac87a507aa 0x213442a8841160a 0x39447a80808143 0x216400f88490142)) (q (w 0x26041238841160a 0xec426805b0efe 0x7e056882110aa 0x7a02dc3c1092d) (w 0x8ec35d4081845e 0x30611d877a8143 0x20441e80a1160a 0x7a095c0ad003e)))) (q (q (q (w 0xec095878d0476 0x3fe07f82108257 0x202a0a0cb051979 0x50435c4207878a) (w 0x87611a88668283 0x1384103423f8282 0xd4640806710c2 0x2a843af8a2902fa)) (q (w 0x99c135819f0cee 0x54428884b91006 0x10fc2bb886b047e 0x2b400f812b0282) (w 0xef400f82350076 0x7c056803b0282 0x50600f810d0256 0x8d4103ccbd1045))) (q (q (w 0x8d40928866847f 0x94e41e82791006 0x1ec458282350f4d 0xec11f883d04a6) (w 0x50409580ad003e 0x31744ba40818102 0x20601d8081042e 0x8ec095c5ff0f29)) (q (w 0x9fa0a0c23510de 0x72211fc15112b6 0x21ba0e4c23f0832 0x2040a042538bfe) (w 0x1442514081803e 0x112c1058b090283 0x21bc09888ac84ff 0x7c11d82350f2a)))))))) (q (q (q (q (q (q (q (w 0x643cc42b58102 0x1e340508789160a 0x2b44f7877a8577 0xc3e00f82350476) (w 0x4c400f8235137d 0xad401d830f0576 0x7c117883d0476 0x9fe1ea827e8577)) (q (w 0x2845828799196e 0x2b401d877b0f1a 0x8bc41e823b056a 0x2772187c2bb003e) (w 0xaec00f823504fe 0x9ac0e64311861e 0x5444018511110a 0x4c4433886110e6))) (q (q (w 0x2fc4ee41cd84b2 0x106449e8b090282 0xf540b18141839a 0xc3c18889ef0972) (w 0x8d4117883d0576 0xec056801f056a 0xf54596814082c7 0x20f415a803b0972)) (q (w 0x18fc18782bb045e 0x8d4188808102c6 0x8d418789ef003e 0x156a0a0c01f015a) (w 0x58e1008269052a 0x1e2c092827f0f5d 0x6444f823510ca 0x2c14458823b045e)))) (q (q (q (w 0x8bc11a883d10ca 0xad40a088a51052 0xec056801f0102 0x212c11d853a803f) (w 0x50611a88648103 0x16a45a4884b0102 0x1dfa040c01f09ba 0x216a0e6c2431566)) (q (w 0x6aa117c01f0172 0xe1448386c502a6 0x19d433e870311e2 0x11fc0b381990cee) (w 0x12e417882f305f2 0x6ea0d5c0670b82 0x2fbc5dc812f029a 0x19fc3298703036e))) (q (q (w 0x6ac4d286e30db6 0x13742b280990932 0x5444288843003e 0x204117803b109a) (w 0xdc53884de8133 0x6dc5f781991772 0x19fc32988f10dba 0x5443a9874b0e9a)) (q (w 0x4c404c403780ce 0x12e401b8bd50a7a 0x20401d884d10a2 0x26ba01bc22f0b82) (w 0x16fc4e4816703b6 0x19dc36d874b0706 0x91c42082710392 0x170422c80370efe))))) (q (q (q (q (w 0x13742b284b9045e 0xec4268081003e 0x14e431b8312806f 0x7c26e80371092) (w 0x73441e40378102 0xde04080370133 0x20204cc0990101 0x30c337414d9896)) (q (w 0x194c06287070e8a 0x25c442987a50d2a 0x2e4420885b04e2 0x5440a6877f048e) (w 0xdc2c885890132 0xec4268081003e 0xdc1228820806f 0x20201bc0810626))) (q (q (w 0x15940308841057a 0x216201bc01f006e 0xde00f80371972 0x20201dcb39003d) (w 0x7c01d8637137e 0xee4178b08803f 0xec37280bf1531 0xdc00f80a08077)) (q (w 0x24140408131003f 0xdc11d801f0102 0xde11d8788803f 0xb3a040c23b0f35) (w 0x1a607e807300d2 0xbaa039c23d1079 0x5f204cc00b105e 0x2e6595820b0196)))) (q (q (q (w 0x2a7a061c2651821 0x834125414d88b2 0x6ae1eb88be82fb 0x1832064c0c91079) (w 0x2ecc51c41cd8c2a 0x2882117c3b9075e 0x4409e423d8016 0x92e22881d0827b)) (q (w 0x20f209ec0150279 0x4411e40cd819a 0x10d4223813c847b 0x9fe34c850484d3) (w 0x15ca15ac3b90279 0x1e9a15dc4a906ae 0xbe419442eb887e 0x2d446a854c861f))) (q (q (w 0x24dc236813c8623 0x2952189c05b0922 0xdae60a83179212 0xdb657d8a431031) (w 0x2bec1a083d9045d 0x31921b8c2e30e3e 0xe0e1dd82e11536 0x244c39c83a513a1)) (q (w 0x126c29f85110436 0x252422a43858b82 0x11741c28421090a 0x14442e0849b182a) (w 0x186c1a043858a7e 0x2bd43a5839d0e06 0xeae28885c1182a 0x77c28a81571429)))))) (q (q (q (q (q (w 0x319c002880c83bf 0x7c1f48a310486 0x90e5cb82e309d2 0x16a1dcc5ab13e9) (w 0x112c586405b8886 0x10d405283e6877b 0x1c22043dd8b9a 0x7c40e81d08883)) (q (w 0xc162d583048887 0x14620b7c34d02dd 0xd3600f85a708da 0x6a223c64f1829) (w 0x141200dc5110a2e 0x5ba1c2c3851212 0x307457c416f886a 0x266222ec26908ab))) (q (q (w 0x16c423b88e90726 0x17405b80fa88ff 0x145462784a480bb 0xb1e17182c6890b) (w 0x81a251c46f0769 0x11d44ed41c5838a 0x14a42ac420786a2 0x886110883c898f)) (q (w 0x20f2068c20d01a1 0x8b441e421f843e 0x57e0af883c845b 0x932127c20d049d) (w 0x8340b0424d841a 0x596106816482c3 0x20f2265c90f1079 0x8345c944cd96ca)))) (q (q (q (w 0x13763f5883c89b3 0x20f2270c20d0dd1 0x8340434503990e 0x14361068ca8810f) (w 0x287a029c20d00a5 0x2adc41e4515841a 0x6610680188a33 0x20f22a6c20d1115)) (q (w 0x83414745599196 0x156e1068c84851f 0x8122b0c8791079 0x8340454205841a) (w 0x161e1068a7c8117 0x1ada131c20d04c5 0x83408945a9841a 0x134e10684d28227))) (q (q (w 0x20322a1c20d0a85 0x83416345bf841a 0x126c29f8300841b 0xc060a58214858f) (w 0x175e21b84490279 0x25ba2f9c0b71969 0x189c4cd45fd8b82 0x20fa300c473054a)) (q (w 0xebc15a460d963e 0x9dc0ab820e856b 0xebe1ea8a40841f 0x1684063855b0969) (w 0x3fa063c3e507da 0xb3207fc95b11e2 0x8bc19b85a90046 0xb8c1b8841507b2))))) (q (q (q (q (w 0x3a21b8c71f15f6 0x223a074c0130a56 0x2a145f182270cf6 0x4f2074c0e907aa) (w 0x231213dc27b0aca 0x27dc235880714d6 0xc142da88c48ab7 0x156c13d45b587aa)) (q (w 0x9ee1ea8bb70b6a 0xffc00980a50029 0x2c242a680d1080a 0x4e29583d50b2a) (w 0xc344eb84f304a1 0x29ac42b40a58c76 0x94622880e90012 0x3b444983950805))) (q (q (w 0x105a1cac18307b6 0x10140cd835508d6 0xe542ca80ed0596 0x1014515801081db) (w 0x294585419b861a 0x18f424840a581d2 0x23641d588d686ab 0xc740c28333117a)) (q (w 0x2d142f88355091e 0x41e083819504ba 0x41c20b8b0f0279 0x66c1fd8045014a) (w 0x16c458483e501da 0xf541ca85950b56 0x14ac13d80e91716 0x4c5c7404584a2)))) (q (q (q (w 0x28c202801508d6 0x114295800d0ab2 0xb2c072819a801b 0x2ddc05e866307ca) (w 0x4e29583d501e2 0xe5407485ab10ad 0xf54009800d017e 0xf541f3852b01d2)) (q (w 0x4e0c2886e801b 0xc140c185b910ad 0x10bc1ea813d008b 0x112052c00d0876) (w 0x29433d827307aa 0x116432800d801a 0x30a2052c4710d35 0x139c25740bd8296))) (q (q (w 0x582072c2e10a4a 0x12bc1f4802d035e 0x3a62cb859918de 0x227a076c10d1091) (w 0x49409887ad0fda 0x26142d08849006e 0x2122083c4e905c6 0x218a0c1c8270472)) (q (w 0x1eb2083c9e1020e 0x4c4092889f087e 0x61401b8848830b 0x12ba01bc9e110c6) (w 0x16841a0833d0fea 0x134c2c183e5031a 0x3b41718107006e 0x139c42f8340806f))))))) (q (q (q (q (q (q (w 0x41e11d884881db 0x228a0c2c3171775 0x17a42834107820e 0x66e0628b1a832b) (w 0xca077c0ef01f9 0xce0ae84b50366 0x215a077c61301dd 0x2e5c518834109d2)) (q (w 0x1f620aec00905c6 0x94613881b39216 0x37a12ec41911ae 0x21c446c825d0f52) (w 0xcc07784151146 0xe4418a82cd0b42 0xd0427483930612 0x2e5c51882e30672))) (q (q (w 0x8cc004859d07aa 0x65411040df82ba 0xcc06f815f0a32 0xc2418a82cd082a) (w 0xce42d085a30692 0x24518834109ce 0x215a019c2e3172e 0xb8c1a084e9045a)) (q (w 0x37e5cb80091462 0xc6c02783e101f9 0xce41a084db07aa 0xcc0048a3105c6) (w 0x1dac3ea40ef972e 0x20ac46888d711b2 0xa4c15481c7118a 0x1edc18d804f0452)))) (q (q (q (w 0x13e158824d0562 0x5763d2827910b1 0x14cc297804f1231 0x81407785870c22) (w 0x8f418d804701be 0x13a427384db0066 0xb8c51683410672 0xf5c2d085a30b32)) (q (w 0x2e5c0048a3107aa 0x11e1b2844e8067 0x22bc3da81190fb1 0x11c10684e9009f) (w 0x2e5c1eb8033045e 0xd9c28340df8012 0x9244988159152e 0xf5c2d082e31466))) (q (q (w 0x4cc48c40ef8066 0x8f445783b30eda 0x37c062865b0486 0xf5c0048033045e) (w 0x37e07783d5172e 0x4da077c3890015 0x52c0a7858f097e 0x312208cc2150422)) (q (w 0x108c0e5413783b2 0xe2411e415984f2 0x13b4498833d06ce 0x28c41eb85a105c6) (w 0x57e0198b970012 0xcf426c89a701dd 0x31c0cb40ef8b42 0x167411e826906ce))))) (q (q (q (q (w 0x31c2f8419587ae 0x1db409487b4818f 0x31c22588af0253 0x2b943ec40c78b3a) (w 0x241c42b823310e2 0x2664099892a832f 0x15cc390819711b2 0x2344462876d03ca)) (q (w 0x31c287882b115e 0x6541c683b30716 0x3bc27484e709b6 0x166417180df0bb2) (w 0xcc117839d1462 0x57c5cb83d70012 0x1cc0998870818f 0x8f41d9876d115e))) (q (q (w 0x133406483650486 0xcc117815f018e 0x2e5c00483d707aa 0x2ecc504813c8067) (w 0x2bec171871f0876 0x1bd45cb822700de 0xecc50440738066 0x8ec1928840818f)) (q (w 0x1cc02782470193 0xb3206fc0330336 0x1be1a0833700de 0x66c18e80610191) (w 0x13c06f80330aca 0x139c03783c30336 0xb8c5cb80330dea 0x73a019c0df0012)))) (q (q (q (w 0x13e2278bab0a46 0x1be273818d1309 0xf1c2bc828d0251 0x3240c685308193) (w 0xde01b88a28193 0xf0c0648439115d 0x8c041806f0b2e 0xec402783d71636)) (q (w 0xcdc1b283c3078e 0x139c01982e3067a 0x2d542d7804e80df 0x3265c284e705c6) (w 0x18ec1e18acf0929 0x8c2a18b1a81bf 0x582077c2e300f6 0x3dc3cb41298316))) (q (q (w 0x12dc2bc853901ef 0xb8c011802d0682 0x345e584e70066 0x293c59988568047) (w 0x2f2c0048023059a 0xa8c1c181608047 0x4ce63284e7164a 0x3da0afc127115d)) (q (w 0x31941a080250266 0x8c206844f008e 0xb8c006830b0192 0x8e03784e70066) (w 0x15fc3a2850f187d 0x58441f818b0ca6 0xe4c06f81a510e2 0xc6c19880ef0c1e)))))) (q (q (q (q (q (w 0x106427382e318ce 0xcc3cb802300de 0x11e46b81490f6a 0x11c183827302bd) (w 0x1ed4019879700de 0x694094857e808f 0x2a5c016839318ce 0x15742918a8d010e)) (q (w 0x139c17180470b5e 0x228c019879700de 0x37c067402d8046 0x2974616831b0c1e) (w 0xb8c3cb87b5005a 0xb6011806f0066 0x2b431a80e90519 0x15ea023c4e705c6))) (q (q (w 0x11c30785230c52 0x319c18d83310726 0x1bc011802d003e 0x113a011c4e705c6) (w 0x168403880e50fde 0x98c58d855d0b7e 0xb8c01180050b52 0x342011c4e70066)) (q (w 0xfb42d083d90d56 0xcc171802307ca 0x2d6c008402389ce 0x136416780e500e2) (w 0x8642bb85a107ae 0x139c171800907ca 0xec419d402d8046 0xf6411e84d9059e)))) (q (q (q (w 0x11e27382e30012 0x1be00883b106b5 0x26141e3818d0105 0xb34168833d066e) (w 0x240238b1b017e 0x112421b806f0066 0xb8c2738023005a 0x11c07780ec808f)) (q (w 0xb8c011802d086e 0x140c1a7402389ce 0x6ac2d0823d00de 0x24066865b1636) (w 0xb8c011856109ce 0xf941e1804e805b 0xd2c1a782cf066e 0x15842738009059a))) (q (q (w 0xb601682e30046 0x11e03783bb0091 0x13e28185a10995 0x13c17180470059) (w 0x12da016c4e70046 0x139c58d8047843e 0xb41eb82e30046 0x22bc0a688d880df)) (q (w 0x15d4304803711ae 0x16bc38f806f0a1e 0x1241ce840f0832 0x13c1a985971686) (w 0x10342b0800909ce 0xf5c171802307ca 0x27944244037805a 0x11e2bc804680df))))) (q (q (q (q (w 0xd4c0248b1b006e 0x158400484e7009e 0xb41eb82e30046 0xdc02385bc806f) (w 0x13c1a980490b2e 0xf5c58d85610012 0xb8c2738023005a 0xdc10f8984806f)) (q (w 0x8c01683d71636 0xf5c11e402389ce 0x189455a402d87b2 0x11e154860a806f) (w 0x1202027c033034d 0x15b2041c06d018e 0x2a840f281490f0a 0x19fc39380830eda))) (q (q (w 0x14fc4dd87530e9e 0x13b42e088c51056 0x1242d088d909b6 0x114444783e511ca) (w 0x232432a843f0976 0xad400688d105c6 0x235c01188af0e3e 0x1e5c02782b113aa)) (q (w 0x4543ec404f8066 0x13c043c7b50107 0x2daa027c0330f2e 0x1b406340ad817e) (w 0x1e5c52d804e80db 0x5a413a404f8066 0x1d14261865302d6 0x17040e585e10e1e)))) (q (q (q (w 0x285a063c2790a7e 0x3262f185e10ace 0x23ac4b1897f07e1 0x33e22b854105fa) (w 0x73206fc47f08b9 0xad424b40e58b4e 0x71441540e982de 0x306410882b0182)) (q (w 0xc8a020c04102d9 0x16741fe848d0502 0x3be00f8a1881db 0x2cfa07bc1bd05e9) (w 0x13842f7412989d2 0x291a099c5cb0abe 0x28f43ba41398272 0x53664780c08293))) (q (q (w 0x303c34883a50741 0x57e2e08af50bba 0x53c08c88f705f5 0x8542c782010406) (w 0xe1c46241198422 0x1f2a0c5c8a311b2 0x41c3c4818d823a 0x17ea0cac9e110c6)) (q (w 0xf3419c4197928e 0x17aa0cdc3f9147e 0xbb441d41a590f6 0x32bc40180c0834f) (w 0x5441978b94838b 0x2d541ee8940838f 0x6d20e6c30d07aa 0xa8415f41b583ea))))))))) (q (q (q (q (q (q (q (q (w 0x3dc5dd41cf8c4a 0x258c4838c0f04ca 0x106c391872111e2 0x126c566856b0842) (w 0x14fc1d385c10a22 0x7964c0879681ef 0x38c00b87f30fa5 0x8b40f2401781c2)) (q (w 0x47408687d881c3 0x49453340e181c2 0x7965d6853a81c7 0x7d665b8c930f15) (w 0x235c46281811179 0x2802102c8d911a2 0x11dc09e420d8932 0x1c6c165421f88ea))) (q (q (w 0x1c72110c2cb0f7a 0x16e45c64229821a 0xd2c11487f0845b 0x8a6004834f06a6) (w 0xfa41f2844b01a1 0xb3c1108229045f 0x8f608886e70012 0xad2121c2450181)) (q (w 0x187c1a642458786 0x98e00f8bbc84bb 0x81a04cc0cb0131 0x10fc60542078b62) (w 0xde153803684e7 0x252a13ac01f16a5 0x8c3d0427b8046 0xa4e00684428503)))) (q (q (q (w 0x1482023c5b3008d 0x2a405342a189fe 0x2a60048a2e814f 0x3fa151c2c30ff1) (w 0x1c01740ff84e2 0xa9e2e08c4c805f 0xaea154c00d12e9 0x165407642b58a26)) (q (w 0x67e0cf81c881db 0x302124c2490181 0x13ac06042bb89e2 0xb3627a80c08597) (w 0x30211cc2390181 0x7ac06042318462 0x1d603a80c083d7 0x302035c06b0181))) (q (q (w 0x8dc060407180e2 0x5c60b880c0846f 0x30203dc07b0181 0x5fc0b040c1831e) (w 0x5960bf816482c3 0x13f20c7c17f03f5 0x5fc27d41fb82fe 0xbd60bf84f685a3)) (q (w 0x5f2127c17f049d 0x5fc126417d82fe 0x66e0cd847a82ff 0x582032c56500c9) (w 0x6be25784b3035e 0x936433803310c1 0x1cd409884bd0dc9 0x88441d80d10fda))))) (q (q (q (q (w 0xbee1ea81110e62 0x12f44474305911e 0x4443df8730860f 0x2c9a185c3070dca) (w 0x2a245f588f70b8a 0x126c35f86db101e 0x71c0ed82f70bda 0x1b543698067047e)) (q (w 0x16f414684e50576 0x1fb43978599079e 0x1a84160801f0c6a 0x9c418286fd044e) (w 0x1cc418386e5047a 0x10fc1f680b10222 0x71e44782210616 0x444398811f0f75))) (q (q (w 0x44611481c70e6a 0x2d438b866b0269 0x218c4698860838f 0x76e009806110e6) (w 0x8862e682871915 0x7c3c7824710d1 0x1d4438a88a08453 0x440058110847b)) (q (w 0x30641c3400b802a 0x5ac01086408023 0x19e4409897b0312 0x295c03382f70dba) (w 0x10c04b4015932e 0xa40b040438136 0x149425a8377035a 0x17c4dc409b877e)))) (q (q (q (w 0x633880db0002 0x1dfa02fc511033d 0x80c10940db807a 0x2a14425416b8166) (w 0x8242098940833f 0x100439a89fb093e 0xb9416f85371272 0xf5454285b90ffe)) (q (w 0xb064178b0c8427 0xb0455184370209 0x1c40884105875e 0x4b43b1407180f6) (w 0xb0611c884a80f7 0x7fc42586070c09 0x229424f82c1102a 0x3341f282d3183a))) (q (q (w 0x22ac59784490162 0x4fc3ad8bf10632 0x81c45385a713f6 0x212a182c3d5003e) (w 0x26422483e50a6e 0xf543ff84771156 0xc1e0658a4e8133 0x2a3c456861d0341)) (q (w 0x2a64220823510ca 0x7c45384a10936 0xc2e028884a8343 0x68445286a705da) (w 0x7441ea82630726 0xb4c3ff8a6b0832 0x1ffc04c83071076 0x266182801f040e)))))) (q (q (q (q (q (w 0x22bc04c810d1095 0x25a429e80468133 0x5f40f188a50162 0x219426e87790a1e) (w 0x9b448b82cd09d2 0x172c57786150896 0x22b43ff82171576 0x2c1427c4047964a)) (q (w 0x2c9445682c10343 0x175c036807a84c7 0x219437685a107ca 0x13a417186210092) (w 0x44413188a51906 0x169c06680cb017e 0x1b62ec88af164a 0xf9c08985a10961))) (q (q (w 0x2fe1ea80de80f7 0x92a066c2f1018d 0x24cc52340df85e2 0x27ec09f82f108a2) (w 0x16840d7424b8b56 0x2bf40be82ba84c7 0x3ac5948b46860b 0x18a439e83d50b56)) (q (w 0x82c065811081d7 0xf5457043079656 0x7de01381f6861b 0x2be452780a308f9) (w 0x28e2d583d51076 0x7a218ac63f1905 0x207c45741e986ae 0x2f3c0df89ae862f)))) (q (q (q (w 0x9ac58b41bf83b2 0x2ee43ed83468633 0x28ea18dc6170a2e 0x852191c2970a96) (w 0x98c1f2432591aa 0x2502131c4e905c6 0x24f4088879f014e 0x1ffc1ea819f16aa)) (q (w 0xdf20cfc01f093e 0x17ec48f8ab1037a 0x6f62e0849b140a 0x55e28f81570949) (w 0xcbe13b851f13da 0x158c0a3818f0b01 0xc60188160828f 0x16c423885511711))) (q (q (w 0xefc2968580831f 0x10ec174809a8663 0x26e2be8b870b36 0x286c3f088310015) (w 0xf442f98af28667 0x91219cc8dd0b22 0x4f219dc491085e 0x125209ec38f0c02)) (q (w 0x11b4005433b8676 0xcee36b833b08e6 0x1e621a4c5290015 0x176c2fb40db81b6) (w 0x3fa1a5c41b0842 0x1e2a1a6c3190542 0xefc0054317862e 0x1bc4052800a869f))))) (q (q (q (q (w 0x5ee0bd8226814b 0x16e313805b0279 0x296209ec68d01c1 0x7345a0435384d6) (w 0x242d88b55043e 0x1ac03a8226839b 0x1d61bc800a80d7 0x4621aac0cb14c5)) (q (w 0xc641d381dd0696 0xd6e13884c486af 0x277a1b2c9cf1449 0x1dfa0ffc1ff045a) (w 0xaec29c422d8492 0xdde4fe885686cf 0x245c07284750691 0x14321a4c0090aaa))) (q (q (w 0x185410f81330a6a 0x7c48b80e5124a 0x4ce1a480090b56 0x29e005849f014d) (w 0xc345908b551716 0xf542a685a901a2 0x48c11c87c08693 0x54439d87e286f3)) (q (w 0xe0e353821e86fb 0x1dd21c4c8950f35 0x4c449e81231022 0x87a1c6c4190846) (w 0x172c0728615089a 0x31405543938012 0xe4c0d240ab927a 0x6961ea85cb0c2a)))) (q (q (q (w 0x10640558b591759 0x12ba055c38d139e 0x2b5c2cd8b4d0062 0x1c0448381fe8063) (w 0xc1c0758304871b 0x3ae07583068727 0x3aa183c8d30725 0x2c241a440eb91a6)) (q (w 0x16ac00f83d5127a 0x139429180308693 0xccc45240318c52 0x2c42ea837c8727) (w 0x24f458482d305de 0xc446983d515f2 0x2431489a90326 0x26a40c980310726))) (q (q (w 0x229a018c0090c52 0xc41b3419383e6 0xc600f81930c52 0x5f422e83910f05) (w 0x7c29c82f50862 0xe4631581e483e7 0x16ac0068b8b033d 0x7ca0cfc3d51612)) (q (w 0x24f448a819f0722 0x2e0400482b114d6 0x7ce15488a4833f 0x16ac16581030581) (w 0x306c185824a8723 0x22a4456853f03be 0xe4415481f31166 0x64c1ea8b09034a))))))) (q (q (q (q (q (q (w 0x1b3c018819f003e 0x2ac20c85d90852 0x16944e140318216 0x18d419941938a76) (w 0x64c1be88a7033f 0x2be449e82d30162 0x3ba0c9c271003e 0xd3c0d2c6350ba2)) (q (w 0xaec5a582c083bf 0x64e5c0819303e7 0x1e3a125c37d1181 0x270c095836b130e) (w 0xe22095c45104e2 0x11c460e812b0d86 0x24f429d846f08d6 0x42c00f8a6b15f2))) (q (q (w 0x9d2095c009042e 0x1234122842d01da 0x3b630f825d08e2 0x2e0410b81930255) (w 0xc605584190062 0x4ae1db83c10015 0x1e543ba82990c05 0x8e4324877e8327)) (q (w 0x3b600f80ec84eb 0x2c845c582df014d 0x16a42a680d1061a 0xf5457c893d1612) (w 0xcc2053c5ab003e 0x173c0ce856303e2 0x131c56984e1028e 0x128c0058529077e)))) (q (q (q (w 0xe6c3158133003e 0xed40ef40d18012 0x187c23880ed091a 0x4ce20c80a681db) (w 0x45c3e641478062 0x30740a241178f5e 0x24dc1cd8af9001a 0xac4068819d8c56)) (q (w 0x77e14c845a81a3 0x18d40d287190015 0xdf445d41f18946 0x11ac16980b1183a) (w 0x29ac57c893d08de 0x77c301430b8012 0x22d20efc1f10616 0x2c14237846b183a))) (q (q (w 0x77c4618a6b15f2 0x34410b87b703e2 0x3460048117003e 0xb4c0588c1d0495) (w 0x2be449e846f08d6 0x1ee4463826f14d6 0x45c076801f01a2 0xc40a382490012)) (q (w 0xcca018c0ab0832 0x24541f340ab8c5e 0x2e04018815a81a3 0xc6018808f0832) (w 0x13944698961060d 0x17d420c80a715fa 0x17e42f28176822f 0x194c483831903fe))))) (q (q (q (q (w 0x19c19386c70d7a 0x21a417882390b82 0x218442e88730f02 0x14dc3c18a8510ca) (w 0x2be4169801f046a 0xbec026893d0162 0x106458480a70aee 0x51e00483d50b56)) (q (w 0x267c030831d1491 0x2be458481471082 0x17d42d5841907aa 0x45c01884510aca) (w 0x45e004841914d6 0x1a020a3c2b310c9 0x14e42558b45055e 0x51c11a862d0ce6))) (q (q (w 0xc420c8af90692 0x27320a3c1170bea 0x2520bbc23d0d8a 0x65a025c04b0d92) (w 0xd5c43040958a7e 0x2944433892f1716 0x194c38187110e4e 0x1d4c3a5874d0e9e)) (q (w 0x114416980b11376 0x29ac57c893d0a72 0x21bc434863f0b82 0x2194435885d10e6) (w 0x17d400f80310832 0x60442641978012 0xd5c3c341df90b2 0x2e2c32987110e4e)))) (q (q (q (w 0x1e343a9874d0e9e 0x1e643ca8181182a 0xab409d878f0f22 0x45c0a38197003e) (w 0x24f40588a6b08a2 0x1e0a0f8c0090832 0x19c425832705e2 0x1d345c58997112e)) (q (w 0x22b40c08c15114a 0x7c43c588a7042e 0x29ac2288147003e 0x24f448a8af905a6) (w 0x2420c80a7022e 0x45c0a381970486 0x51e13b8300822f 0x65e42d8c7f0f49))) (q (q (w 0x73a0f8c2391081 0x16042ab89ff036a 0x2c0c1b7885b03de 0x14e41468ac105de) (w 0x2be44cf863702ca 0x29c58482350b56 0x59600483d50832 0x29ac174838309c5)) (q (w 0xbd20dac00915f2 0x188410f853905be 0x8d40b281b510b6 0x7c20c8a6b15f2) (w 0x1fa454a82430012 0xc427c81170062 0x59652d88ae822f 0x45e08b81b58f2e)))))) (q (q (q (q (q (w 0x21c40e7c23110ad 0xb720ffc03103df 0x424087421f8042 0x1c514808504fa) (w 0xf442b40078196 0x10645848376807b 0x11bc22a408587aa 0xd541bb410988d6)) (q (w 0x424042410f87aa 0x249a042c1170832 0x200c45e424b88e2 0x7fc3da808504f2) (w 0x21c401e88d711a2 0x43a042c1170062 0x106408480850832 0x32c1bb426f822e))) (q (q (w 0x32e20c83d507ce 0x10641ea898f01a1 0x11440c088c510ae 0x21413788bd0196) (w 0x21c401e88d711b2 0x7fc46881170062 0xc443884190496 0x18ec1994085822e)) (q (w 0xc443880850197 0x7c41218085822e 0x212068c0850062 0xd8c57c41ff8266) (w 0x24dc24b84330016 0x1064042863903fe 0x2453541ff822e 0x7c17a81090497)))) (q (q (q (w 0x85c00685ab0206 0x4240c0886684df 0x3b443a8a6b08a2 0x9f6004801f10d2) (w 0x12cc28784991415 0xd041788025096e 0x25b2012c2e70a16 0xee424c872105e2)) (q (w 0xe7412286ed0ae2 0xab627482e7004a 0x7fc437827d04dd 0x45c042803101a2) (w 0xe344d540d18832 0x2c429b804d102a 0x2c24006803b05a6 0x16ac1ea8af9127a))) (q (q (w 0x126c20c80ed10ea 0x2400f886910ce 0x7fc09983671082 0x2c1df848d08a2) (w 0x16942518635034a 0x106408b808501a2 0x21c4334803b8062 0xc4328404d8062)) (q (w 0xc601d804d048e 0xee13582770d09 0x43a026c47716b9 0x20c3cb40858212) (w 0x544288827e81a3 0x1ed421f8085117a 0xf446b803101a2 0x1ed2042c8d1036a))))) (q (q (q (q (w 0x21405880b516c6 0x2160da83d50f2e 0x11c43138b35010d 0x6d43cb808511b2) (w 0x2a042c87103de 0xb3a043c4051126 0x244a040ed8012 0x45e0048ad0821f)) (q (w 0xa7a099c0090a11 0x2400e41a58012 0x7fe0048c60803b 0x14da137c0090515) (w 0x24527427d8012 0x1a6004806884ff 0x392145c00906e1 0x2400b40e58012))) (q (q (w 0x4160048104802f 0x28a14fc0091329 0x24446740098012 0x212021c043012e) (w 0x2160da88710196 0xf2429280890085 0x56c042404383f2 0x2264388669010b)) (q (w 0x222048c8af15ee 0x10fc5c04089811e 0x21604280890122 0xa644d986a50d19) (w 0x5a43d1408984e2 0x3da048c13703b2 0x25e3b287710ed2 0x16f2051c2430109)))) (q (q (q (w 0x28c4f440cb8596 0x28c0a680848147 0x273406f848a8147 0x198433289d90dfe) (w 0x5dc3e840df874e 0x4fc17884510fba 0x3de2d5801f13f6 0x3ec0588b2b0f39)) (q (w 0x49c06f80f701a6 0x2fa07bc067023e 0x3dc10380bf8c2a 0x27ac2de40f7803e) (w 0x7c2d580f705ea 0x215411a89e681ef 0x1bdc24540f781ee 0x4fc1788451139a))) (q (q (w 0x5de1d385ab13f6 0x2c40d380510f81 0x47c0bb80d301f6 0x5da069c06701be) (w 0x37e03380df094e 0x1d5c3b38621012d 0x744448804b0ebe 0x2a0435f84510e06)) (q (w 0x9c015800514f2 0xfa449e8a9905a6 0x2c405a812f0262 0x34c17a85bd01be) (w 0x7c2d583a707aa 0x21ba002c0f700ce 0x144944027867e 0x21401880a31316)))))))) (q (q (q (q (q (q (q (w 0xae11c8846800b 0x211c11a803f10c1 0xbd2002c085000a 0xfe1038abb017e) (w 0x2102025c13110c1 0x25e121823904ea 0x1444282831f1599 0x21d443480a38a7e)) (q (w 0x23cc3e740bf90ce 0x30542288b4105e2 0x26cc08e8739120e 0x219404c81f481a7) (w 0x21204cc085042e 0x7b441c4097812e 0x10f4084827e81bf 0xf5406f873317ca))) (q (q (w 0x219404487cc81bf 0x22b4459884b046a 0x2a07bc0df042e 0x42623781090876) (w 0x1e9442780b5018d 0x5de421885510b6 0x21a446380890fa1 0x29143298118836b)) (q (w 0x25cc38787450296 0x4662e081cb0bc2 0x4643dc812510e9 0x21ba08cc35b036a) (w 0x2c408c87b3024a 0x5dc11a8051034e 0x2d0421f82f104b2 0x3bc084824b027e)))) (q (q (q (w 0xc406f821701ee 0x21400f80050b56 0x20d448d40df812e 0x22b445988a50146) (w 0x230207bc01f114e 0x2fc582827101a6 0x18e410b8253036a 0xbd42de80f70206)) (q (w 0x142d5803101be 0x2fe042801f012e 0x2c40d380510efd 0xbc43b98217018e) (w 0x4fc5a0843f087a 0x4ec2d581090496 0x1e3c3c587950f22 0x28c10b40c7803e))) (q (q (w 0x3bc063878d0552 0x1e3c3ca878b0f36 0x25c0028031017e 0x1f22051c085003e) (w 0xdfc43080bf823a 0x28e04280a30f0e 0x26201fc01f007d 0x25c051803f03da)) (q (w 0x292002c085000a 0x7c10384710c3e 0x1604280a3000a 0xfe00282490109) (w 0x2b6c04bc23b0579 0x672051c81f0133 0x22422d40a5887a 0x2b6c0ba80a5042e))))) (q (q (q (q (w 0x214002803f0146 0x2140028c970062 0x187c2388292807f 0x214002803f0146) (w 0xfe12181f0800b 0x96442183851099 0x43c1c581d08113 0x2e2c2d782690152)) (q (w 0x28e1ea8a4305c6 0x21411c83791095 0x140068085007e 0x2a62eb80ae814b) (w 0x175c48a84930091 0x320c31c817c815f 0x7c47e40c78b56 0x21cc11a885881a7))) (q (q (w 0x28e27480a301bf 0x8ba077c21d1099 0x1c02004c3d50012 0x20543f1858b192a) (w 0x2c84220800905a6 0x18b422f816f0016 0x120c2d588410f82 0x1dc0cd400987aa)) (q (w 0x1441c581f705ca 0x9a40878b2103a2 0x2a1405c80a7086a 0x120c2d58a430012) (w 0xf5418e80130a7e 0x2605180ef01be 0x744163840d00e9 0x222438b82f10d6a)))) (q (q (q (w 0x19fc4b187fd148e 0xb4c3f1870b0e02 0x2c441d893d165e 0x28c07781510012) (w 0xc7400983ef07aa 0x2ba004c7fb01a6 0x2e2c1718bcb09d2 0x53c3878c3280eb)) (q (w 0x163c10082030296 0x1e942fe80f902b2 0x2c411a884300ea 0x16ac6418bcb0c7e) (w 0x1de2ec848304b2 0x8740a8851101e9 0xf7c08740a38b82 0x89c4fd80a78412))) (q (q (w 0x24f459782e504fa 0x2a1405180b11076 0x14fc03b849f0112 0x34c1f785ab003e) (w 0x1fec1ea831d0026 0x212a004c7e90012 0x15610b884100aa 0x2402a82350089)) (q (w 0x7c00688a680ab 0x26d4602884c80ef 0x26b2044c84b018e 0xb9c15681b1078a) (w 0x2cdc60a40af89d2 0x100c20082f108a2 0x6bc24c85a10a7e 0x2bc028808705c2)))))) (q (q (q (q (q (w 0x16ac274823510ca 0xc74009853f0bb2 0x28c1098a0680a3 0x14fc0448051001a) (w 0x170418e801300ee 0x14400688b280a3 0x214018800900aa 0x2eb4004c0a5000a)) (q (w 0x144006883480a3 0x1e2a004c0050012 0x140048055801a 0x18844df400980a2) (w 0x2a028c5ab1906 0x57408285d7127e 0xf5442c884d1006 0x73418e8013075e))) (q (q (w 0x2a14054407780a2 0x200c1d783d506b6 0x1dc11a886710e6 0xc7400981cd00a2) (w 0x14400684f880a3 0x1de09880518fd2 0x3445681a11149 0x4a403a81f4810f)) (q (w 0x21c10b407580a2 0x1d603a8077039a 0x1d402a8bad00a1 0x21400280a50012) (w 0x264006884a8013 0x8ec04280050012 0x212002c0850012 0x18dc19940098732)))) (q (q (q (w 0x21400482351096 0x1461598009800a 0x24028819f10c9 0x1d6a004c005010a) (w 0x13630e804d044a 0x20d2028c9bf10c9 0x179a03ac5a50262 0x7ca03ac0750b4a)) (q (w 0x2203bc14d0262 0x3ac3d740878262 0x4940558005010a 0x2141588005060a) (w 0x54c58988f68113 0xa446048bb902d6 0x1f443e781510936 0x19fc3298705023a))) (q (q (w 0x26cc3a2873f04b2 0x19c044821704e2 0xc6042801f0062 0x1d4018819f112d) (w 0x24042800500ee 0x67c4594031810e 0x21c04280050062 0x1d600489050063)) (q (w 0xc403a819f0f15 0x792018c085000a 0xaec0be804d031e 0xac400f83d514c2) (w 0x21400280310012 0xc7403081f08013 0xc604280050aca 0x27e42bb895f014d))))) (q (q (q (q (w 0x3e43d3890d0222 0x219c0be8151150a 0x7c01183d5093e 0x15940ed80610b56) (w 0x21d4018831d07de 0x214002856500c2 0x1840228009063a 0x142b28009063a)) (q (w 0x340f24031810a 0x2622006c0090062 0x1542b2831d00c2 0x2140028009001a) (w 0x21400484ef14c2 0x67c40f4009800a 0x21400280090132 0x2600888c4800b))) (q (q (w 0xf44628903115d 0x3600288a30032 0x226c00280091145 0x191c4ec8c368013) (w 0x80c330814f043e 0x19c18880fb064a 0xc63578279016a 0x53c41f8983183d)) (q (w 0x19c401880d9181a 0x107c21286cd068e 0x119c000404580ce 0x99460786850fb2) (w 0x23c4475872b030e 0x1afc35e86c50cfe 0xd741ac832b0d8e 0x1445188cd06c2)))) (q (q (q (w 0x192a026c8d90b82 0x2cc34486b1061e 0x174132829b0382 0x23c44ec875101f6) (w 0x1b6c36f86e10cca 0x1f6406b8b7f0dc6 0x13421384610812 0x19c60185c1008a)) (q (w 0x1445184a10972 0x234446c888d119a 0x3446b80091242 0x7bc46888d910e2) (w 0x21b2004c7971136 0x88a022cc6b12ca 0x170422c841b0842 0x2b0c0b38c6880ab))) (q (q (w 0x1c9c3a88291094a 0x1b7c370867f0e06 0x1f645bf86e30db6 0x118420486910d16) (w 0x16dc02a804d084e 0x9ac13b8045118a 0x1444401877d10ae 0x2445e81fb02a2)) (q (w 0x3446b85c11806 0x223444d81ef00ce 0x23644688797119a 0x2643880051146) (w 0xb141b0835d11cd 0x1b8446f400d8856 0xbf409c823d0b12 0x49c006404d88b2))))))) (q (q (q (w 0x80425f8190801b 0x1c4439380dd090a 0x1d3c17f87030b26 0x211409c874b0e9a) (w 0xd142e38409083a 0x126c02681cf001a 0x22bc29f88bd08b2 0x6401e88c5009e)) (q (w 0x1e5c466888d11ae 0x21c400288a311b2 0xd64473400d863a 0x119409c401986ba) (w 0x30a026c5c105fa 0x2abc00c8a1503b2 0x126c0268151080e 0x13c45e82050a22))) (q (q (w 0x233444688c50a7e 0x23442ec80051146 0x308a00cc8d90b82 0xa72026c30300ae) (w 0x13400288a30c9a 0x1a7435a845111c2 0x6fc3b6865704e6 0x1b6c391874b1542)) (q (w 0x54418e805f0cee 0x154457877d0f6a 0x1444401826b04ee 0x233400288a311b2) (w 0x4d911a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,65969876607802233397861450271296921631),(1,1769950938648330244),(2,1761333),(3,8228238754905890889861),(4,628948502213127245532771123253),(5,14631420108),(6,5152346118341140640640957967499317),(7,9408961005855583051933),(8,9150157079841933549641),(9,131948912115776),(10,8539149489011801589452036743962649),(11,8301859076023881072668),(12,5152346130131045420742859488141353),(13,812186593374793230411010482246),(14,9445872502354197463197),(15,2040039),(17,16175112393),(18,4706086067456739052640894651785264),(19,136905304703040),(21,136902620020776),(22,14161658060),(23,990911778010669189),(24,4426868079708903867962489173843587126360481814),(25,15369576601),(27,9408965512754818982063),(28,1657456611449118793),(29,14610384314609596538926),(30,139104865755329),(31,16710631464),(32,32039153918680209994088487),(33,72846230253989795804192913),(34,2576175538829538377213880067072041),(35,631424683932861605733523751008),(36,1044949476249731207),(37,900825485100515353),(38,23204104058640496107786566592965474159497511772185),(39,16644874441),(40,123158187737113),(41,9372085527150213128245),(44,16643530781),(45,77077876451004021784944785),(46,10330505473188882989061),(47,15385147569556372758569),(48,136902150586440),(49,12101573059248096747537),(50,7464738912279247193402483138699281),(52,63776629951444050058035345),(53,1080944184649654312),(54,631417127297740624127079481369),(55,117659958190103),(56,110510717607976),(57,1080989819751440537),(60,72542965475144645926355090),(61,41875550220003123746393228543733694517),(63,34897455101275552221723189660698893114725278105644),(64,1144051206831718424),(65,16643235865),(69,5111711973284187454605911764631605),(70,71938096854073946101915783),(71,16644276289),(72,4169428075403597389832),(73,932341889620869256),(74,38387896287284599861149758),(75,136899466108993),(77,2854837070119264903709741516022075009712693289),(79,16980517089),(80,136901479104536),(86,125907571548307),(93,1116979029519540358),(94,10920963413135516311560),(95,109955995148313),(96,8560081975006121230376),(100,7708202052238864384415947920293948),(101,1153058410315161640),(102,2219097031467672448221188078162849922008981524),(103,15237519568273341603919),(104,16644243485),(105,16710942784),(109,1013416029232005144),(111,138555176222784),(112,12281454644),(113,10201079837),(114,1148557009912316124),(115,990895282651824155),(116,77380587588826834210095305),(118,116008275722372),(127,15385147566805177770004),(129,1139547611433074913),(131,14362550358),(134,16711606324),(136,9798992004),(137,623994324093756124719643525173),(139,9445881522748464226476),(149,123709689569425),(153,77077544414117043620905126),(155,13577312601638340780073),(156,38387896287281850947977286),(158,96720817640513391863250985),(160,1121519464799273024),(161,71939609694265668510605484),(162,9445872508401713160392),(163,11363757328498583478292),(164,115458024155421371879923736),(171,13134644785966536368173),(173,16644243521),(175,34712080154089011998579407579641958084629661843497),(176,774709854475821097),(177,38387121307833780555612201),(178,16644833305),(181,1387137824704372755),(182,32038674249289998237229062),(184,96218475716648),(185,1540300897656692758),(189,8855477587511029678212),(190,864791194214244393),(191,1116998272918396969),(192,38388006967746293205286953),(193,136903559659560),(194,38388006967746293205024828),(197,76775940166535082154901577),(198,117653516066841),(201,4868154677036350580040313101164568),(202,16711860310),(203,9335043399330141552668),(204,10920927384338228887560),(209,114859759342613973703311405),(210,106115691372716),(213,14698127508),(217,74958086852102267853086780),(219,89464237222577361268318233),(220,115465993148859566883962927),(221,277330607695589446404865884176),(222,4259929638372809800673419578667973449609592876),(223,911213334036886345598858813481),(224,1720444885033271343),(225,4612167959117216260137),(226,75260244465991380770398232),(227,1947274749380514634722836941504518),(228,15385147562956551528489),(229,15385147558008749203476),(231,16644579368),(233,32038895686787773401235486),(238,13577366650331427348521),(239,623990695286736554524389654569),(243,262462633281657466569179332624),(244,2271892347914856037619194072154128),(245,97318524297256),(246,136904231624800),(247,16643522600),(254,15348082927576656674823),(255,9445872502353861918877),(261,16979828883),(262,1062975412785160229),(263,4612194981816908029997),(267,16913473660),(268,125908846616709),(269,14020088513050473963612),(272,1153060607526183069),(275,131951194325124),(276,136896043286552),(277,12953509940),(278,136901411799064),(280,12953509928),(283,12282175528),(284,16711606312),(286,15790984946377372188742),(287,15385575404921151725609),(288,539068416266718458408634578121970246172713),(289,16711688232),(290,123709689569481),(292,16711360552),(294,864775247806136384),(295,1116992773346992169),(296,74958086852102267853086773),(301,136902150914072),(302,1148554810285105371),(303,136902150946844),(304,9408879933364500881543),(305,75264081870698852899004457),(306,14020088513050473570349),(310,1153061709319733421),(311,9408979020801432281245),(313,1013431975439212689),(317,9298280545261885071561),(320,9298280535364602503316),(322,1139536065151434945),(324,3948067158065498464297),(325,574473397533615120672154124341),(326,1153058410315260105),(327,623988277804234892915739033653),(335,9445602264932790157469),(336,33853944789819433645621292),(337,32039854985043498058162180),(339,115464222261430136812830767),(341,990887036851560596),(346,911231467481404650877782196265),(349,136905372803112),(352,136904230830120),(357,136904835899432),(358,136904835670056),(360,9150666052579047833641),(364,12214345757),(365,1459208065542299652),(373,1013431425078657052),(378,8855486620552901754921),(392,37780887443024900887068680),(393,9445881515600766533777),(394,5152356036372033269425901894443200),(395,15033171992),(396,1387177408666705940),(397,28135300469020532069232304747031250388287192449030),(400,1148550411231920335),(401,14093884498193162969135),(404,99143871148959455724503044),(406,85766269272089),(407,4612235513113841410093),(412,31243031957005462884253126987209399862195376168985),(413,140754602959049),(419,15053020595190753755202),(421,500916415587222887709215670744273933254700),(422,567642165837541605569224058171043128639508),(425,1711436584052023349),(431,1711436586065436741),(434,12886179937),(436,9445818456959444811921),(438,77380587633869427217940681),(441,140204712927451),(442,1139547610292166844),(445,1657386791655301168),(447,136902621012040),(448,15237582624165011775561),(451,4685981958111276752969),(455,1148541614736023735),(470,1720444884026400827),(478,139101711081605),(489,1540282755445891091),(497,1139547611030364308),(506,1540298698364862486),(517,126035128804232467466305562),(520,140752589643931),(531,262472305979671133941301526556),(536,1153060608466002139),(547,314474553079777631738687881296),(550,9445872513899338244253),(557,16711360542),(561,1540281106178498585),(564,2555846082366163931527589801771038),(572,76171440408285519812329668),(596,13134568224770857803817),(605,15100780691),(608,9664208921),(612,1711436584253612092),(615,9335174010317412245661),(616,1121528813467697297),(623,32040297616812779986280454),(640,12886081561),(642,14020097521898996146268),(650,633901773121827541579377868853),(653,51178016225478991900676069276831260692),(681,77380144830941916288123055),(695,77075773310498890396647488),(740,628949710696188990089914540102),(747,131956228079773),(754,11363757328498919055401),(758,255046176679795866753950859272),(761,11363433067675876794373),(767,131948912058393),(774,13171538247721515458585),(779,309519165997544756919495245870),(792,8377269068686499480202566817071126),(801,3481897),(802,1751958533056086060),(803,1787965337157812228),(804,12214345753),(805,1823994134176776196),(806,12617996332615759814681),(809,3547445),(812,12987016787982040137801),(818,3547417),(819,3219739),(831,3547433),(833,1139547611433148617),(834,1783483730447679532),(835,14794766178158820032578),(836,1819512527466643500),(840,38387896287284599256899625),(852,3547457),(855,3252549),(857,269902968640626434001976442908),(860,125351036985369),(864,33249260523574189116170278),(865,139646432976921),(866,3514697),(869,124826092304153396034289690),(870,14610298737421724516418),(872,69219342092158518741409940),(878,3449175),(880,3514711),(885,10201341981),(886,76171182117838041390915780),(887,12618036865012607639574),(893,3514721),(897,3416421),(898,3449189),(899,3481957),(905,3481959),(911,125909182669001),(915,3481969),(931,3137845),(932,107605761626495690282967060),(951,1148557009375428796),(956,9445872513350320750740),(958,4612194980714175078429),(969,13577312604387119996969),(995,1715904446934171668),(1001,123708212748441),(1007,4612235513113841639501),(1010,51177427936563469212387987541813526534),(1012,136899398729752),(1014,123709152592029),(1016,136354073264332),(1019,1116993323170717828),(1022,10920936384940078211079),(1025,4612194980714644938793),(1026,108211479504872670568833097),(1028,1153045213155139729),(1033,12618036865012607426579),(1037,13208364209366475923529),(1046,136902620020800),(1048,140753663434957),(1049,1008859098927800343),(1051,16711688216),(1055,11363757328497979400217),(1058,14093884491596093415511),(1078,107599010140683813456879657),(1089,1153061708514468047),(1091,1153060608666992797),(1116,15237506057473787895815),(1124,123709957996701),(1133,136902083084312),(1134,12618036868861838114889),(1136,1720444885033271358),(1137,16710631448),(1141,3383639),(1142,60450460408816211336028227),(1143,31133308234815862963617800),(1144,3416445),(1147,2150190453584585897409895756611588),(1148,8117549263472565567628),(1149,1540282755446104086),(1151,1085491218744877213),(1153,4685981958111478079561),(1154,83569393803288),(1155,3383679),(1157,38388006873161902521286687),(1160,3121521),(1161,37783433377478385121067088),(1162,131951932645510),(1163,1148557009912430812),(1165,1157562001754161216),(1166,1153060609405583580),(1168,16644243553),(1169,1157562001888608320),(1172,131948912320537),(1174,31133566520765789206003734),(1179,140752589652175),(1185,38388006967746293205008422),(1186,125909182554260),(1190,262470492037476332793191841836),(1193,13134590742770001485897),(1194,1657456062096048176),(1196,38388006967746293205270608),(1197,3416373),(1201,3383655),(1203,38388006967750141026107440),(1211,1148554810352247009),(1214,103367843513964111937658905),(1216,16710533144),(1219,126450682830873),(1222,15237506057473788264470),(1224,3137879),(1225,1153060607593316540),(1227,3449161),(1230,1153058410315260133),(1233,11990861078954968186946),(1237,13134536697924198768681),(1241,1711437685778513980),(1246,136904499732580),(1254,99136086609449551411879961),(1257,15385071001762416369684),(1260,3481929),(1264,136903560536150),(1265,136903559659584),(1281,864738961506115607),(1289,4685981949314176983088),(1290,34156213174254881670037540),(1297,38388006967749041380261936),(1299,314470925933311839435676106760),(1300,990895282651799685),(1310,14093884498192089227295),(1317,7674750854955835465861),(1320,13134644792563942072388),(1321,85768416755737),(1323,99135717629532080812924953),(1332,9408924972110560370878),(1335,12101424440460527869977),(1338,124809335308436),(1339,10920927381589449711621),(1340,12101424440460393652249),(1345,1445725307562344510),(1352,12618036868861837647879),(1360,10920981420936351916049),(1368,1720444885033402462),(1375,13134644785966536564809),(1378,14020088513049064284205),(1379,14020088513050138124341),(1380,122608969900183),(1386,594280739471172763566899650624),(1389,16711360576),(1401,465523892125557326400555437718122614956036),(1403,16643792961),(1407,1603340847884836900),(1410,4612194980714980483113),(1411,1121520017173348545),(1414,120959769223301),(1434,140752589668509),(1439,140204444549345),(1442,1080994217999245484),(1444,1121531563320606945),(1462,9408852908469007302810),(1465,140754468610253),(1469,7379269648765816537155),(1470,13577312605486631624745),(1471,12618144951404268347417),(1482,10920927384338698674184),(1490,6003845802397697481859374094794756),(1500,1387177408666705956),(1503,279807395833728110513388732462),(1505,97925795618181276881854485),(1506,12101528030949210136644),(1508,12617996332615759765525),(1517,131957302001805),(1519,140204444549313),(1530,15237474523479968129046),(1533,106390158108042179981795401),(1537,4685981949314176983048),(1539,12618144960200965808201),(1542,15089828501747556081668),(1543,1711436585125765173),(1546,14093884498193834369118),(1547,1657386792661942317),(1548,136347965448279),(1549,14905541226988472623148),(1550,125908712800453),(1557,1139514621787897884),(1559,14610330271413866733609),(1560,1711436585126035507),(1573,12214607897),(1578,16711688244),(1579,1117016417277452433),(1580,1153054010859290769),(1587,70126184003803232857030790),(1592,136349105774617),(1594,136904633532440),(1596,1932095923027591238),(1598,1121524412534521928),(1601,1153058410315161801),(1612,136905304703000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2544196 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1c0c4e98bc30951 0x2ac4322874b0d5a 0xd0c2a284650d22 0x200c1358277009a) (w 0x12e402788bd0a22 0x342e081ef0032 0x1e5c4668009063a 0x1445188d911a2)) (q (w 0x8f42c48c788013 0x3617e84650272 0x12d43688029051d 0x2454113811305da) (w 0x260ad80088033 0x1e5c438803d02c9 0x54392402991ae 0xa2026c1e316fa))) (q (q (w 0x53c606402982b6 0xc609a883f0062 0x17418c80d70539 0x7044708af3016e) (w 0x199460c86870d3e 0x241c47587450ca6 0x1ce41c088cd111a 0x23642e080090bc2)) (q (w 0x226c00288a30f2e 0x1f9202ac02911a2 0x29bc0ee82f9038e 0x6e442b823100ca) (w 0x21c42e088cd111a 0x226c46883a30a2e 0x1445188d908ce 0x9540a1885680af)))) (q (q (q (w 0x1ed4344843f0da2 0xb5c05880b50c96 0xbc417c87e505a6 0x73c53781dd14f2) (w 0x15ac02b853d07a6 0x21c4466888d0372 0x23ac3a286530cfe 0x1cfc4cb8739120e)) (q (w 0x2fec45787410e4e 0x17042f087430df6 0x145c00288a311b2 0x127444d88d10746) (w 0x2dfc3ec4057917a 0x231402a805712a6 0x1c1439c88eb0f2e 0xa42e085e10e7e))) (q (q (w 0x226c468800911b2 0x228a02ac0051146 0x15e00288d91832 0xea41d380010061) (w 0x259c33f86530dba 0x76433687530e9a 0x1a1c1a385470382 0x19c601894d0d9a)) (q (w 0x2334446805703de 0x226c46888d91146 0x1e5c13b826b000a 0x1fa000c0550052) (w 0x1d0448383810e4e 0x4288821b0e72 0x2445188cd111a 0x226c46c85c111a2))))) (q (q (q (q (w 0x15413b826b000a 0x2740bd40018052 0x16dc3238a2909aa 0xbe416b876d0a7a) (w 0x194489885705e2 0x73c1208a6f14f2 0x9ac13388cd111a 0x1d1433f83a30686)) (q (w 0x1d04393873f132e 0x1bec5fd88af087e 0x170428b85dd0e86 0x228c44d88d111b2) (w 0x127413c87b5000a 0xa40048797118a 0x18c25481e68063 0x22f416a8a230372))) (q (q (w 0x265c38287270062 0x1ce439f8741120e 0x428b83a30bba 0x17044688009119a) (w 0x1e5c44d887111b2 0xa402a827704d6 0xc640181ce8003 0xea02ac04f117a)) (q (w 0x6fc05b82db0d5e 0x215c11887490952 0x194c382872700aa 0x1d1439f87410cfe) (w 0x13c45e85110436 0x23642e08797119a 0xa44688009063a 0x22f401888d08077)))) (q (q (q (w 0x191a018c029009e 0x30bc05b858d03fa 0xad43a484a502d6 0xc413581cf02a2) (w 0x2334446804f117a 0x23c400288a30f2e 0x1cfc38287450ca6 0x145c2ee87410e4e)) (q (w 0x234443880010076 0x2401488d90b82 0x4040aa883e8003 0x74c34e86670006) (w 0x70412b80d9053a 0x5cc23183d311c2 0x194c47589070d96 0x233444687450e72))) (q (q (w 0x228c1e884610b82 0x7040e94003800a 0x23ac483846311c2 0x39c205403188c2) (w 0x118c07d86db0162 0xf4421f87d901ae 0x1bcc5fd88af00ce 0x215c11880310cba)) (q (w 0x2b1413382790f6a 0x226c00183530bc2 0x23440048797119a 0x118443880290b82) (w 0x14451800111b2 0x22f4001821a8063 0x401885c1009e 0x236401480090f2e)))))) (q (q (q (q (q (w 0xe8c04a400191a2 0x17044a681d30c2e 0x1400888a28007 0x8415140119136) (w 0x25645288aff0fbe 0x13c45e85110936 0x119418e85c1119a 0x1cfc4838705182a)) (q (w 0x8600288a30e72 0xc6282804f1179 0xa400080110042 0x8646888d90012) (w 0x21143a588f10061 0x228c00080110042 0x23640148009000a 0x24014825111a2))) (q (q (w 0x600288a311b2 0x1f6408d805b0ed9 0x248445780830f6a 0x21c442b80010f2e) (w 0x19dc39181be8003 0x46313833a8013 0x1fc2000c15b0001 0x12744a2801904c2)) (q (w 0x16445fa4019887e 0x19c18880fb0cba 0x226c45180b50462 0x5ca010c797000a) (w 0x154c14f40299322 0x93c0f740318c76 0xe5c046829e8077 0xf6401681a501da)))) (q (q (q (w 0x1c02183eb0da2 0x10fc53a863b06d2 0x10e5dc88f6800f 0x126c0a8892d02ae) (w 0x2c40598007117a 0x1c0c3b6805d01f6 0xb4c08d86650ca6 0x25f447786e30db6)) (q (w 0x4466888d08ce 0x843da889b00ce 0x22bc01e88d70076 0x1f6406b81ef1242) (w 0x21c43cb80051146 0x155c04d8036800f 0xe3c190829f0fe2 0x1c46c82a50b66))) (q (q (w 0x1ed421f80010c76 0x235c01d88c50042 0x1f6406b81ef007a 0x21c43cb80051146) (w 0x31c2003c921115e 0x4003802183f2 0x1e3cb87d910e2 0xc42c285270349)) (q (w 0x137a018c63b09ae 0x6640db82f90bca 0x190c5dc83f711f6 0x1974330895b11d6) (w 0xde0a880670cbe 0xfcc579858d157d 0x19d438188eb08c6 0xbcc17c8ba50cee))))) (q (q (q (q (w 0x55a027c06701ae 0x2ee40dd85e50b1e 0x194c38181b7172a 0x193437186db0cfe) (w 0x17407d80b3009e 0xc445e8151006e 0x119c08d876d0792 0x1594466888d11b2)) (q (w 0x228c3ec80d70002 0x22bc01e88d7000a 0x7bc03388711242 0x12e401d87971136) (w 0xc606887b5000e 0x5e42b78ac90265 0x166c2cf85d30506 0x182c53482bf053e))) (q (q (w 0x18ec018854f054a 0xec00385b70002 0x22bc43880d10f6a 0x1f6400080211242) (w 0x1ed2003c8710f2e 0x22bc00080d111fe 0x600388711242 0x2003c26f0edd)) (q (w 0x1bbc108400182b6 0x197c32e895b11d6 0x1acc2ef402181f6 0xd32018c5c11366) (w 0x8541b081c102a2 0x72c07f8907028e 0x9c432f865d12b6 0x8cc000403781f6)))) (q (q (q (w 0x77201dc87110ae 0x4f2027c2651222 0xea02ac5c11506 0x8dc000403b95ee) (w 0x112c003405790ae 0x2dcc62b83ca800f 0x16e21e8497126e 0x62c02a805311ad)) (q (w 0xec02b829908ce 0x228c46c88571136 0x8cc43887d9000a 0x14e46888570002) (w 0x16e30c837300b5 0x124424b846d0255 0x8cc047887080c7 0x1ea032c8570002))) (q (q (w 0xb4404588f9035a 0x6ac00b801900d2 0x22f410c84bb07ce 0x31402d88d7160a) (w 0x194085843f0fa6 0x4029823310e2 0x215c02b803b115e 0x164438401991a2)) (q (w 0x2e5411f867680a7 0x21c409087d880b3 0x16e00088570466 0x5c25d806907cd) (w 0x1f4c0858351005e 0x6ac2404017818a 0x215c46480c5002e 0xf24002800100ca))))))) (q (q (q (q (q (q (w 0x1db400c803b115e 0x10640d9401780b6 0x235c13888a3002e 0x8cc4388005013e) (w 0x215c01d88af0032 0x1db200bc8d90002 0x5c311805b18b2 0x10fc01d88af0032)) (q (w 0x5e01d88af00ca 0x1df400cc0731179 0x235c01e817e805f 0x1a602b803b115e) (w 0x82c06287f700f1 0x16c3b64075877a 0x22bc01e805280b7 0x235a01ec7b50076))) (q (q (w 0x15c3da803d005e 0x5c000803b115e 0x1d4034402f91a2 0xf6000801711ae) (w 0x8cc438829900a9 0xf43ec846710ae 0x236402b88d1005e 0x14e00080051146)) (q (w 0x3f4058851b0175 0x7540eb8a4b0fee 0x194c47882b90346 0xa643a9874b0d52) (w 0x8cc4388271147a 0x170403287d910ae 0x1f4029809f11ae 0x223446c805b078a)))) (q (q (q (w 0x15c00288a3119a 0xec4578001002e 0x21c4582801880a7 0xf446880530022) (w 0xec4578057005e 0xcea000c0170002 0x5c02980010c46 0x21d2000c03b115e)) (q (w 0x294c3b9401195aa 0x91c1b240178dd6 0x50200bc001002e 0xc5c3d7884b024a) (w 0xdb200bc001002e 0x662de85950b32 0x22d2017c2390001 0x2782019c78f0066))) (q (q (w 0x218c01dc001000a 0x90c420403d800a 0x216a02ac00100a7 0x114428a838704ba) (w 0x211c4278491126e 0x7c02a817d050a 0xf421e891b01e2 0x400b8483042e)) (q (w 0x1bc010405790aa 0x14423884f00ce 0x400f803d016a 0x402b805304f2) (w 0x10c449b851480a7 0x16f411c82f500af 0x7c10b891b087a 0x16e2d680f10906))))) (q (q (q (q (w 0x21a40338a030041 0x7c017823510c2 0x2d401e805b04f2 0x8600b80530002) (w 0x1e2201ec24701b5 0x91c3bf4053820e 0x19642080210002 0x8403280a10001)) (q (w 0x19600f8c748043 0x38a034c2d90041 0x8403480010476 0x6427480e88043) (w 0x410b862b087a 0x320a034c021002e 0x1df445a406f84f6 0x7c434863900de))) (q (q (w 0x9ec2de406f8bb2 0x1d618e8c7d109a 0x1de0a8860d10d9 0x1bc420863900ea) (w 0x1df4126406f8bb2 0x1bc3bf824700f3 0x4c0008055063a 0x33419b4055863a)) (q (w 0x2cfc122841910ea 0x13a438f828b05c6 0x21ac00f886910ba 0x219a037c0b501e2) (w 0x7c434806f00ee 0x1bc03c878080df 0xbc000831d046a 0x8418e801300aa)))) (q (q (q (w 0x1dfa009c069002e 0x4940e2884d00e6 0x840008279002e 0xbe42a801300d2) (w 0xca02ac0010472 0xce582801f024a 0x494040823b0325 0xcea019c03304f2)) (q (w 0x401080330c3e 0x1a4009802f002e 0x4943ca401780aa 0x4c01780170476) (w 0x97c00040138002 0x861668018802f 0xc2017c0130f49 0x1e9a019ca13108a))) (q (q (w 0x8ec3b94055865a 0x4c00b802f00aa 0xfc00040138002 0xbe08f87d0802f) (w 0x400f88a70452 0x212c481819680ab 0x42c2258235108e 0x140ca8013042e)) (q (w 0x201202ac0550002 0x1af408b88eb12c6 0x1a617b8a6f1082 0x1a43c080c50ef1) (w 0x112c072826d08a2 0x21cc00883a71246 0x21944308ad510d2 0x654009801f00aa)))))) (q (q (q (q (q (w 0x4600b80050002 0x24c425812f0eb9 0x2d145ed800b0352 0x6413184cf066a) (w 0xef411a88871326 0xa1c225862d0442 0x4406f80010026 0x91c12d8001002e)) (q (w 0x236c02880118002 0x401380010022 0x7c11c884e8023 0x7fc0f580c08033) (w 0x4c400840558596 0x1be00082c100d3 0xd041f285a10dd9 0x8e4116407385c6))) (q (q (w 0x1be037800100ef 0xca203ccb0d04c5 0x1b3402e8b950d5e 0xe8c32e86750d7a) (w 0x284c513898d08c2 0x19c17b853f070e 0x45c390895480bb 0x245c13686310a1e)) (q (w 0x17445985cb0c2a 0x21f417b884b0b5a 0x17600f88a71152 0x5a45df80291089) (w 0x58c00686c1142a 0x22cc452853f02a2 0x17444b804700f2 0x65443e80f103c6)))) (q (q (q (w 0x112c002801f114e 0x1a44198001042e 0x400281950026 0x1dd2006c01100de) (w 0xc5c014c12308b6 0x3600680010022 0x326400680691159 0xa12006c001001a)) (q (w 0x16c4208c2b06ea 0x1e40744011842e 0x1114085803f0022 0x3410b862b0026) (w 0x1ac02a40118002 0x11343f683cb095a 0x166448e8937092e 0x7406581710b2a))) (q (q (w 0x18ac2228021028a 0x761f189150416 0x86315844500ad 0x40c01080e905e9) (w 0x44158817d0b5a 0x3c4315801f088a 0x4c0068217003a 0x4843ba40118002)) (q (w 0xbd4404803f8eaa 0x5f42d681030042 0x7401e80c50f02 0x85c315801f07c6) (w 0x4c000800d0022 0x6c1af89a2801b 0x14fc2e08bc50ad6 0xe1c232846105ee))))) (q (q (q (q (w 0x4639086bd0e72 0xcf463383090bad 0xb8c056807100e6 0x5a00dc2cd003e) (w 0x7600082c10262 0x1401d813110c5 0xbe00f802e8043 0x364323403b8002)) (q (w 0x177461883f50be6 0x121c1a986850c2e 0xce201ec7c508a6 0xf447686590842) (w 0x1be4409803903ba 0x23c447580cf0e56 0x1af436289d90ca6 0x273404886c70d7e))) (q (q (w 0xbdc1d38067023e 0x1f9417e8bc88073 0x106c24481370636 0x177c2f083d31522) (w 0x23c436e872704ca 0x1d2c3a6874f0ca6 0xf62e08c150ea6 0xe4025803906fd)) (q (w 0x8400680010076 0x2f7c42d4039803a 0x1f0c11a831d18fa 0x210c11a885c8077) (w 0x30c42f9864a808f 0x1d043fe868902d6 0x9ac33b80090ca6 0x17c107870b0e0e)))) (q (q (q (w 0x14440a8886d1006 0x1164243803b0013 0x34010811f005e 0x124088404b8002) (w 0x77c01282e3015a 0x9629f831d18fa 0x16b411a831510cd 0x111c1ce8569004a)) (q (w 0x9dc478815f0bb6 0x30540c0803d0e96 0x9601785d90bea 0x9ac39184890695) (w 0x200c02f820f0012 0xbc02580250076 0x740108039023e 0x260008013001a))) (q (q (w 0x24435823510a1 0x260988001008e 0x11a41d185170f25 0x1d34264837b0066) (w 0x47400a873f0e4a 0x219413881e3160a 0x22a443e810b03da 0x8644b801f114e)) (q (w 0x145c32988eb0671 0x1e4c36386bd0a82 0x1c9417b8a6f009a 0x9658281e3002a) (w 0x62452b820d1035 0x1b7c33f89d90e26 0x237428785670dc6 0x19c2e183d1158e)))))))) (q (q (q (q (q (q (w 0x1b8446e402f83c6 0x178406485890e2a 0xe7c1d1802f084e 0x54452873f004a) (w 0x219413881e3160a 0x225c17b802103da 0x229c454887d0216 0x1b418a4015803e)) (q (w 0x13a4224828108f2 0x2c1445282e300f2 0x227c00a85d910ca 0x3400e8009000a) (w 0x240f680010026 0x24a445640098002 0x43f480098012 0x200ac00115b6))) (q (q (w 0x2418b80150052 0xa5c14a80408013 0x40028182802b 0xeb460b816c803b) (w 0x22e439384c30646 0x443a08963120e 0x118429f82f70062 0x2142008c38708ca)) (q (w 0xe745bd80110472 0x42c1c38451091e 0x7400c86c30906 0x4c21f801704e2) (w 0x4600680010012 0x6630f83130a01 0x24121843f0022 0x401580010026)))) (q (q (q (w 0x303a008c00100ee 0xc32988f10636 0xd406a86c70d7e 0x289c537804f0122) (w 0x123c10c839d0222 0x2c1c42e886b10ce 0x300c228846108ce 0x10fc2e08045070e)) (q (w 0x34c17b80670976 0x1f0408d875c8007 0x18e411a885b0626 0x6443a401d887e) (w 0x20b421f8003003a 0x34009800513c6 0xe00080110012 0x6600180050319))) (q (q (w 0xc000801f130d 0xe745bd804c803b 0x14fc1c38451091e 0x10fc582811d0fba) (w 0x187c18987588043 0x10fc08e812d0042 0xc00c801d017e 0x440048013001a)) (q (w 0xaac0b040038002 0x307449b85bb0962 0xf9c2d081ab0432 0x9c40c94019887e) (w 0x187c189803e803b 0x238c21f801d0f36 0x26f40898018803b 0x7421f80c50fa6))))) (q (q (q (q (w 0x238c1588b0500ca 0x342ec80110006 0xe00980090002 0x6144a1820f0029) (w 0x2144426885b0b92 0x2cfc4208271109e 0xb3411c801b0486 0x1764009801f000a)) (q (w 0xc0008009001a 0x11440c0885a8023 0x2cd411a833b00ea 0x21d200ac5d90c72) (w 0x9cc00784510302 0x1c2c33f8aa10ebe 0x54433815110da 0x4403c800d01a6))) (q (q (w 0x4c004843f0006 0x2c1435c400f8002 0x340088079001e 0x2421f80010006) (w 0x238c000400f8026 0x1e3200cc00f002b 0x7140088079137a 0xc007801904e2)) (q (w 0x2421f8001001a 0x17fc64c40038026 0xe0018001004e 0x2600281950001) (w 0x411c8649002d 0x1d7421f84d0801b 0x1f0408a811b0f4a 0x312c00080031096)))) (q (q (q (w 0x3c11a8868801f 0x7c4c38001003e 0x8d400740118002 0x47c3e180138002) (w 0xcbc3298042802f 0x1b8c0a8849b0bda 0xbac26840198166 0x21943e18501022a)) (q (w 0x400180170026 0x10f426884c08027 0x47400080030f9a 0x29ba00bc0130262) (w 0x1cfc4cb8a5703d2 0xbdc23084650062 0x2f414a82a08037 0x2b1c1af82a711c2))) (q (q (w 0x1aa433f88f10ea2 0xfdc37186db0dc2 0x170413882f711de 0xc42c887c6803b) (w 0x7e1388c0711ba 0x1d4405e82a70fc9 0x1aa433f865301fe 0x9c437186db0dc2)) (q (w 0x8443a38ab08043 0x237400f85910a92 0x19c06c80f30042 0x7e09282710262) (w 0xfdc00e80b70031 0x4b400d801f006e 0x85c13885c1024a 0xc2b28001002e)))))) (q (q (q (q (q (w 0x4c09882f700ce 0x5e004800d0022 0x139438189ab1101 0x295c31a85bd0d7e) (w 0xc16182c910fa 0x3c2d6800d0012 0x18d44ce40198002 0x22a414488b70037)) (q (w 0x4c0988019002e 0x16b4006800305ee 0x440048001001e 0xa3431a8050802f) (w 0x18400785ad10c2 0x40018565002e 0x2fa00ec1310033 0x3c2d680030d06))) (q (q (w 0x7e00c80170002 0x8c2728b49112d 0x8e31a828c8043 0x860108899114a) (w 0x2ee40de851d15fd 0x194c4b189070e0a 0xc43a287390e7e 0x544138846108ca)) (q (w 0x962e0849b065e 0xadc60d8a770c95 0x1d2c3fe83d311c2 0x940e486770db6) (w 0x5440048271024a 0x126c0068019065e 0x3c2d680170042 0x85c2e080110006)))) (q (q (q (w 0x26000801d003e 0x4643b802310f9 0x8400881c30011 0x6400e801f042e) (w 0x16b40068003002e 0x4a004c001001e 0x6c45940118262 0x25dc3e740179182)) (q (w 0x16b400480170f9a 0x40088003001e 0x1d6200bc013023a 0x9c402c81e100c6) (w 0x1e74003843f042e 0x19c009800f0f9a 0x4001861d001a 0x5c09286c3023a))) (q (q (w 0x1e00880130012 0x3645980231139 0x10fc08d84d10ec1 0x225c3e481150f56) (w 0x1c006861d051a 0xc00785ad0012 0x54003c0110002 0x25c00389048013)) (q (w 0x1dfa004c0090002 0x92415d85bd0b5a 0x1c18b80030c6a 0x27c10b400d8002) (w 0x1c18b80010006 0x7243a58148801f 0x16b42de84e50f1a 0x14029879b0efe))))) (q (q (q (w 0x18d441b88db04e2 0x4600080070006 0x48420c84d10eb9 0x8ec42d87c11216) (w 0x20dc46d82710022 0x40018053001e 0x1c0048317001a 0x10445b64005800a)) (q (w 0x220c005802d085e 0xc31a80051062 0x40038009062e 0x215a001c9810003) (w 0x21c2002c00101c2 0x442b80050456 0x2102001c003000b 0x1924001400798aa))) (w 0x4340008005000e 0x1000a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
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
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h44 h52 h58 h59 h64 h79 h92 h106 h108 h122 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2544196 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4001,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u57 Z1242 57),(R Z2219 u108 108),Z3239⟩,⟨⟨Z187,Z4087,Z187,Z187⟩,Z1536,(R Z2434 u79 79),Z3517⟩,⟨(R Z639 u5 5),Z1787,(R u37 (R u21 Z2716 21) 37),Z3775⟩,⟨Z990,(R u37 Z1971 37),Z2909,Z3925⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4018 u27 27),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1339 u122 122),Z2343,Z3297⟩,⟨⟨Z429,Z4128,Z429,Z429⟩,Z1583,Z2541,Z3613⟩,⟨(R u16 Z785 16),Z1822,Z2776,Z3826⟩,⟨(R u21 Z1078 21),Z2019,(R u121 Z2942 121),Z3942⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4050 u27 27),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u92 Z1435 92),Z2369,Z3317⟩,⟨⟨(R u106 Z495 106),Z4147,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1659,(R (R Z2618 u52 52) u59 59),Z3654⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1870 u108 108),Z2812,Z3877⟩,⟨(R u21 Z1144 21),Z2052,(R u57 Z3106 57),(R (R Z3965 u27 27) u79 79)⟩⟩,⟨⟨⟨Z158,Z4067,Z158,Z158⟩,(R u85 Z1488 85),Z2394,Z3436⟩,⟨Z541,Z1750,Z2681,Z3722⟩,⟨Z930,(R u37 Z1913 37),Z2856,Z3906⟩,⟨Z1199,(R u106 Z2150 106),(R (R Z3181 u58 58) u64 64),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4006,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u121 Z1277 121),(R u37 Z2281 37),Z3258⟩,⟨⟨Z288,Z4095,Z288,Z288⟩,Z1545,(R u16 Z2450 16),Z3524⟩,⟨(R (R Z670 u69 69) u79 79),Z1798,(R u101 (R u85 Z2742 85) 101),Z3782⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1985 101),(R u57 Z2924 57),Z3930⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4025,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1393,(R Z2352 u42 42),Z3301⟩,⟨⟨(R u65 Z441 65),Z4135,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1592,(R (R Z2567 u52 52) u58 58),Z3619⟩,⟨(R u16 Z792 16),(R (R Z1843 u44 44) u52 52),Z2793,Z3830⟩,⟨(R u85 Z1106 85),Z2030,(R u121 Z3027 121),Z3948⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4055 u27 27),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u92 Z1440 92),(R u106 Z2373 106),Z3322⟩,⟨⟨(R u106 Z501 106),Z4154,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u37 (R u1 Z1678 1) 37),Z2639,Z3661⟩,⟨Z883,(R u101 Z1889 101),Z2823,Z3881⟩,⟨(R u85 Z1166 85),Z2057,(R u57 Z3118 57),(R Z3969 u79 79)⟩⟩,⟨⟨⟨Z172,Z4072,Z172,Z172⟩,Z1501,Z2406,Z3449⟩,⟨Z554,(R u106 Z1755 106),Z2687,Z3742⟩,⟨Z943,(R u101 Z1935 101),Z2875,Z3912⟩,⟨Z1206,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3204,(R Z3986 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4010,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2311 101),Z3262⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4099,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1550,(R (R Z2484 u80 80) u108 108),Z3564⟩,⟨(R Z720 u80 80),Z1808,Z2764,Z3787⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),(R u57 Z2928 57),Z3934⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4037,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 Z1425 92),Z2358,Z3305⟩,⟨⟨Z459,Z4139,Z459,Z459⟩,Z1606,(R Z2589 u122 122),Z3639⟩,⟨(R u16 Z796 16),Z1851,Z2797,Z3854⟩,⟨(R u85 Z1111 85),Z2043,(R u121 Z3037 121),Z3953⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4059 u27 27),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u92 Z1445 92),Z2382,Z3331⟩,⟨⟨Z506,(R Z4162 u60 60),Z506,Z506⟩,(R u101 (R u65 Z1704 65) 101),Z2644,Z3668⟩,⟨Z898,(R u101 Z1895 101),Z2838,Z3885⟩,⟨(R u85 Z1171 85),(R u57 Z2076 57),(R u121 Z3143 121),(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z177,(R Z4076 u60 60),Z177,Z177⟩,Z1513,Z2414,Z3501⟩,⟨Z565,Z1765,Z2691,Z3756⟩,⟨Z968,(R u101 Z1939 101),(R (R Z2884 u52 52) u64 64),Z3917⟩,⟨Z1218,(R (R Z2191 u44 44) u59 59),(R Z3209 u122 122),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4014,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u92 Z1316 92),Z2329,Z3293⟩,⟨⟨(R Z404 u80 80),Z4106,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1563,Z2488,Z3570⟩,⟨(R u16 Z781 16),Z1814,Z2768,Z3810⟩,⟨(R u85 Z1068 85),(R u101 Z1999 101),(R u121 Z2937 121),Z3938⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4045,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u92 Z1429 92),Z2365,Z3309⟩,⟨⟨(R Z481 u42 42),Z4143,(R Z481 u42 42),(R Z481 u42 42)⟩,(R (R Z1628 u28 28) u64 64),Z2594,Z3649⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1866 u108 108),Z2803,Z3873⟩,⟨(R u21 Z1131 21),Z2048,(R u121 Z3041 121),Z3960⟩⟩,⟨⟨⟨Z151,(R Z4063 u27 27),Z151,Z151⟩,(R u85 Z1475 85),Z2388,Z3412⟩,⟨⟨Z521,(R Z4166 u60 60),Z521,Z521⟩,Z1728,Z2675,Z3716⟩,⟨Z922,(R u37 Z1907 37),Z2849,(R Z3897 u79 79)⟩,⟨Z1189,(R u121 (R u106 Z2100 106) 121),Z3158,(R (R Z3978 u60 60) u79 79)⟩⟩,⟨⟨⟨Z182,Z4080,Z182,Z182⟩,Z1519,(R Z2430 u79 79),Z3510⟩,⟨(R u16 Z576 16),Z1774,Z2697,Z3761⟩,⟨Z980,Z1958,Z2899,Z3921⟩,⟨Z1228,Z2214,(R (R Z3232 u59 59) u64 64),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4002,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 Z1245 57),(R Z2220 u108 108),Z3245⟩,⟨⟨Z188,Z4088,Z188,Z188⟩,Z1540,Z2435,Z3519⟩,⟨(R Z642 u5 5),Z1788,(R u37 (R u21 Z2719 21) 37),Z3776⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1972 37),Z2910,Z3926⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4019,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u92 Z1369 92),Z2345,Z3298⟩,⟨⟨(R u65 Z434 65),(R Z4130 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1584,(R (R Z2562 u52 52) u58 58),Z3614⟩,⟨(R u16 Z787 16),Z1831,Z2790,Z3827⟩,⟨(R u21 Z1080 21),Z2023,(R u121 Z2944 121),Z3944⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4051 u27 27),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u92 Z1436 92),Z2370,Z3318⟩,⟨⟨Z496,Z4150,Z496,Z496⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2619 u52 52) u59 59),Z3656⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1873 37),Z2813,Z3878⟩,⟨(R u85 Z1156 85),Z2054,(R u57 Z3111 57),(R Z3966 u79 79)⟩⟩,⟨⟨⟨Z159,Z4069,Z159,Z159⟩,(R u85 Z1490 85),Z2395,Z3437⟩,⟨Z546,(R u106 Z1752 106),Z2682,Z3724⟩,⟨Z932,(R u101 Z1932 101),Z2858,Z3909⟩,⟨Z1200,(R u106 Z2152 106),(R (R Z3184 u58 58) u64 64),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4007,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1282,Z2299,Z3259⟩,⟨⟨(R Z296 u69 69),Z4096,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1546,(R (R Z2456 u44 44) u64 64),Z3525⟩,⟨Z671,Z1799,(R u101 (R u85 Z2745 85) 101),Z3783⟩,⟨Z1027,(R u101 Z1986 101),(R u57 Z2925 57),Z3931⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4031 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 Z1421 92),(R Z2354 u42 42),Z3302⟩,⟨⟨(R u65 Z446 65),Z4136,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1597,Z2579,Z3620⟩,⟨(R u16 Z793 16),(R (R Z1844 u44 44) u52 52),Z2794,Z3831⟩,⟨(R u85 Z1107 85),Z2031,(R u121 Z3028 121),Z3949⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4056 u27 27),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u92 Z1441 92),(R u106 Z2374 106),Z3325⟩,⟨⟨(R u106 Z503 106),Z4155,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u101 (R u65 Z1692 65) 101),Z2641,Z3663⟩,⟨Z894,(R u101 Z1890 101),Z2824,Z3882⟩,⟨(R u85 Z1167 85),Z2060,(R u121 Z3132 121),(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z173,Z4073,Z173,Z173⟩,Z1507,Z2409,Z3470⟩,⟨Z558,(R u106 Z1756 106),Z2688,Z3746⟩,⟨Z946,(R u101 Z1936 101),(R (R Z2880 u52 52) u64 64),Z3914⟩,⟨Z1214,(R (R u106 Z2168 106) u122 122),(R Z3205 u122 122),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4011 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2316 101),Z3263⟩,⟨⟨(R Z400 u80 80),Z4100,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1553,(R Z2485 u80 80),Z3566⟩,⟨(R Z723 u80 80),Z1810,Z2765,Z3789⟩,⟨(R u85 Z1060 85),(R u101 Z1996 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3935⟩⟩,⟨⟨⟨Z87,Z4038,Z87,Z87⟩,(R u92 Z1426 92),Z2359,Z3306⟩,⟨⟨Z462,Z4140,Z462,Z462⟩,Z1608,(R Z2591 u122 122),Z3641⟩,⟨(R u16 Z797 16),Z1856,Z2798,Z3861⟩,⟨(R u85 Z1112 85),Z2044,(R u121 Z3038 121),Z3957⟩⟩,⟨⟨⟨Z139,(R Z4060 u27 27),Z139,Z139⟩,(R u92 Z1446 92),Z2383,Z3339⟩,⟨⟨Z512,Z4163,Z512,Z512⟩,Z1712,Z2645,Z3670⟩,⟨Z899,(R u101 Z1898 101),Z2839,Z3886⟩,⟨Z1180,(R u57 Z2080 57),(R u121 Z3144 121),(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z178,Z4077,Z178,Z178⟩,Z1515,Z2416,Z3505⟩,⟨(R u16 Z566 16),Z1770,Z2692,Z3758⟩,⟨Z969,(R u101 Z1940 101),(R (R Z2885 u52 52) u64 64),Z3918⟩,⟨Z1220,(R (R Z2193 u44 44) u59 59),(R Z3210 u122 122),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4015,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 Z1325 92),Z2332,Z3294⟩,⟨⟨(R Z405 u80 80),(R Z4111 u60 60),(R Z405 u80 80),(R Z405 u80 80)⟩,Z1569,(R u57 Z2490 57),Z3602⟩,⟨(R u16 Z782 16),Z1817,Z2769,Z3821⟩,⟨(R u85 Z1069 85),(R u101 Z2000 101),(R u121 Z2939 121),Z3939⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4046,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u92 Z1430 92),(R u106 Z2366 106),Z3310⟩,⟨⟨Z486,Z4144,Z486,Z486⟩,(R u92 Z1643 92),Z2613,Z3651⟩,⟨(R u21 (R u1 Z842 1) 21),Z1867,Z2804,Z3874⟩,⟨(R u21 Z1133 21),Z2049,(R u92 Z3096 92),(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z155,(R Z4064 u27 27),Z155,Z155⟩,(R u85 Z1478 85),Z2389,Z3424⟩,⟨⟨Z525,Z4167,Z525,Z525⟩,(R Z1734 u42 42),Z2676,Z3718⟩,⟨Z927,(R u37 Z1908 37),Z2850,Z3898⟩,⟨Z1193,(R u121 Z2102 121),Z3178,(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z183,Z4084,Z183,Z183⟩,Z1524,(R Z2431 u79 79),Z3512⟩,⟨(R (R Z589 u28 28) u44 44),Z1775,Z2698,Z3762⟩,⟨Z982,(R u37 Z1960 37),Z2906,Z3922⟩,⟨Z1229,Z2215,(R (R Z3233 u59 59) u64 64),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4003,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u121 Z1265 121),(R Z2221 u108 108),Z3252⟩,⟨⟨Z284,Z4090,Z284,Z284⟩,Z1541,Z2437,Z3521⟩,⟨Z651,Z1796,(R u37 (R u21 Z2720 21) 37),Z3778⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1974 37),Z2911,Z3927⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4021,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u92 Z1373 92),Z2349,Z3299⟩,⟨⟨(R u65 Z437 65),Z4133,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1586,(R (R Z2563 u52 52) u58 58),Z3615⟩,⟨(R u16 Z789 16),(R (R Z1839 u44 44) u52 52),Z2791,Z3828⟩,⟨(R u85 Z1103 85),Z2025,(R (R u121 Z2945 121) u122 122),(R Z3945 u27 27)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4052 u27 27),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u92 Z1438 92),Z2371,Z3319⟩,⟨⟨(R u106 Z498 106),(R Z4151 u60 60),(R u106 Z498 106),(R u106 Z498 106)⟩,(R u37 (R u1 Z1672 1) 37),Z2630,Z3658⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1875 37),Z2814,Z3879⟩,⟨(R u85 Z1157 85),Z2055,(R u57 Z3112 57),(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z160,Z4070,Z160,Z160⟩,(R u85 Z1493 85),Z2399,Z3439⟩,⟨Z547,(R u106 Z1753 106),Z2684,Z3733⟩,⟨Z933,(R u101 Z1933 101),Z2859,Z3910⟩,⟨Z1201,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3193,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1288,(R u101 Z2304 101),Z3260⟩,⟨⟨Z332,(R Z4097 u60 60),Z332,Z332⟩,Z1547,(R Z2482 u108 108),Z3545⟩,⟨Z717,Z1800,(R u101 (R u85 Z2746 85) 101),Z3784⟩,⟨(R u92 Z1029 92),(R u101 Z1987 101),(R u57 Z2926 57),Z3932⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4034 u27 27),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u92 Z1423 92),(R Z2355 u42 42),Z3303⟩,⟨⟨(R u65 Z447 65),Z4137,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1600 u79 79),Z2586,Z3632⟩,⟨(R u16 Z794 16),Z1845,Z2795,Z3833⟩,⟨(R u85 Z1108 85),Z2035,(R u121 Z3029 121),Z3951⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4057 u27 27),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u92 Z1442 92),Z2375,Z3327⟩,⟨⟨(R u106 Z504 106),(R Z4156 u60 60),(R u106 Z504 106),(R u106 Z504 106)⟩,(R u101 (R u65 Z1698 65) 101),Z2642,Z3665⟩,⟨Z896,(R u101 Z1891 101),Z2829,Z3883⟩,⟨(R u85 Z1168 85),Z2061,(R u121 Z3137 121),(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z174,Z4074,Z174,Z174⟩,Z1511,Z2411,Z3472⟩,⟨(R Z559 u79 79),(R u106 Z1758 106),Z2689,Z3747⟩,⟨(R Z957 u27 27),(R u101 Z1937 101),(R (R Z2881 u52 52) u64 64),(R Z3915 u60 60)⟩,⟨Z1216,(R (R (R u106 Z2169 106) u108 108) u122 122),(R Z3206 u122 122),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4012 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2317 101),Z3291⟩,⟨⟨(R Z401 u80 80),Z4102,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1557,(R (R Z2486 u80 80) u108 108),Z3568⟩,⟨(R u16 Z778 16),Z1811,Z2766,Z3791⟩,⟨(R u85 Z1062 85),(R u101 Z1997 101),(R u121 Z2935 121),Z3936⟩⟩,⟨⟨⟨Z88,Z4040,Z88,Z88⟩,(R u92 Z1427 92),(R u106 Z2361 106),Z3307⟩,⟨⟨Z471,Z4141,Z471,Z471⟩,(R u16 Z1609 16),(R Z2592 u122 122),Z3644⟩,⟨(R u16 Z801 16),Z1860,Z2799,Z3866⟩,⟨Z1128,Z2045,(R u121 Z3039 121),(R Z3958 u60 60)⟩⟩,⟨⟨⟨Z141,(R Z4061 u27 27),Z141,Z141⟩,Z1447,Z2385,Z3341⟩,⟨⟨Z516,Z4164,Z516,Z516⟩,Z1724,Z2646,Z3680⟩,⟨Z900,(R u101 (R Z1904 u69 69) 101),Z2840,Z3895⟩,⟨Z1182,(R u121 (R u106 Z2093 106) 121),(R u121 Z3150 121),(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z179,Z4078,Z179,Z179⟩,Z1517,Z2420,Z3508⟩,⟨Z567,Z1771,Z2693,Z3759⟩,⟨Z971,(R u101 Z1941 101),Z2888,(R Z3919 u79 79)⟩,⟨Z1223,(R (R Z2194 u44 44) u59 59),Z3211,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4016,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u92 Z1326 92),Z2333,Z3295⟩,⟨⟨Z406,Z4113,Z406,Z406⟩,(R Z1574 u27 27),(R u121 Z2516 121),Z3608⟩,⟨(R u16 Z783 16),Z1818,Z2770,Z3823⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2011,(R u121 Z2940 121),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4047 u60 60),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u92 Z1432 92),(R u106 Z2367 106),Z3312⟩,⟨⟨(R u106 Z489 106),(R Z4145 u60 60),(R u106 Z489 106),(R u106 Z489 106)⟩,(R u92 Z1650 92),(R (R Z2615 u52 52) u59 59),Z3652⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1868 u108 108),Z2806,Z3875⟩,⟨(R u21 Z1140 21),Z2050,(R (R Z3099 u108 108) u122 122),(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z156,Z4065,Z156,Z156⟩,(R u85 Z1481 85),Z2390,Z3432⟩,⟨Z530,(R Z1737 u42 42),Z2678,Z3719⟩,⟨Z928,(R u37 Z1910 37),Z2851,(R Z3902 u27 27)⟩,⟨Z1195,(R u121 Z2106 121),(R (R Z3179 u58 58) u64 64),(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z185,Z4085,Z185,Z185⟩,Z1529,(R Z2432 u79 79),Z3514⟩,⟨(R (R Z613 u80 80) u108 108),Z1782,Z2699,Z3763⟩,⟨Z983,(R u37 Z1969 37),Z2907,Z3923⟩,⟨Z1230,(R Z2217 u108 108),(R (R Z3234 u59 59) u64 64),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4004,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 Z1271 121),(R u37 Z2278 37),Z3253⟩,⟨⟨Z287,Z4093,Z287,Z287⟩,Z1542,(R u16 Z2439 16),Z3522⟩,⟨(R (R Z665 u69 69) u79 79),Z1797,(R u101 (R u85 Z2736 85) 101),Z3780⟩,⟨(R (R Z1014 u28 28) u52 52),Z1983,(R u57 Z2923 57),Z3928⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4024,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u92 Z1375 92),(R Z2351 u42 42),Z3300⟩,⟨⟨(R u65 Z440 65),Z4134,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1588,(R (R Z2565 u52 52) u58 58),Z3616⟩,⟨(R u16 Z790 16),(R (R Z1842 u44 44) u52 52),Z2792,Z3829⟩,⟨(R u85 Z1104 85),Z2028,(R u121 Z3026 121),Z3946⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4053 u27 27),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u92 Z1439 92),(R u106 Z2372 106),Z3321⟩,⟨⟨(R u106 Z500 106),Z4153,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u37 (R u1 Z1677 1) 37),Z2636,Z3660⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R Z1888 u5 5) 37),Z2815,Z3880⟩,⟨(R u85 Z1158 85),Z2056,(R u57 Z3117 57),(R Z3968 u79 79)⟩⟩,⟨⟨⟨Z161,Z4071,Z161,Z161⟩,Z1500,Z2401,Z3443⟩,⟨Z548,Z1754,Z2685,Z3735⟩,⟨Z936,(R u101 Z1934 101),Z2862,Z3911⟩,⟨Z1203,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3198,(R Z3985 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4009,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2310 101),Z3261⟩,⟨⟨Z336,(R Z4098 u60 60),Z336,Z336⟩,Z1548,(R (R Z2483 u80 80) u108 108),Z3563⟩,⟨(R Z719 u80 80),Z1801,Z2753,Z3786⟩,⟨Z1038,(R u101 Z1988 101),(R u57 Z2927 57),Z3933⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4035,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u92 Z1424 92),(R u106 Z2356 106),Z3304⟩,⟨⟨Z455,(R Z4138 u60 60),Z455,Z455⟩,(R Z1605 u79 79),(R Z2588 u122 122),Z3635⟩,⟨(R u16 Z795 16),Z1848,Z2796,Z3835⟩,⟨(R u85 Z1109 85),Z2042,(R u121 Z3036 121),Z3952⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4058 u27 27),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u92 Z1444 92),Z2379,Z3328⟩,⟨⟨(R u106 Z505 106),(R Z4157 u60 60),(R u106 Z505 106),(R u106 Z505 106)⟩,(R u101 (R u65 Z1703 65) 101),Z2643,Z3666⟩,⟨Z897,(R u101 Z1894 101),Z2837,Z3884⟩,⟨(R u85 Z1170 85),Z2064,(R u121 Z3138 121),(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z176,Z4075,Z176,Z176⟩,Z1512,Z2413,Z3500⟩,⟨(R Z564 u79 79),Z1761,Z2690,Z3752⟩,⟨(R Z962 u27 27),(R u101 Z1938 101),(R Z2882 u52 52),Z3916⟩,⟨Z1217,Z2170,(R Z3207 u122 122),Z3990⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4013,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u92 Z1315 92),Z2325,Z3292⟩,⟨⟨(R Z403 u80 80),Z4105,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1562,(R (R Z2487 u80 80) u108 108),Z3569⟩,⟨(R u16 Z780 16),Z1813,Z2767,Z3792⟩,⟨(R u85 Z1066 85),(R u101 Z1998 101),(R u121 Z2936 121),(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4041,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u92 Z1428 92),(R u106 Z2362 106),Z3308⟩,⟨⟨Z473,Z4142,Z473,Z473⟩,(R u16 Z1614 16),(R Z2593 u122 122),Z3645⟩,⟨Z830,(R Z1865 u108 108),Z2802,Z3868⟩,⟨(R u21 Z1130 21),Z2046,(R u121 Z3040 121),Z3959⟩⟩,⟨⟨⟨Z149,(R (R Z4062 u27 27) u60 60),Z149,Z149⟩,(R u21 Z1461 21),Z2387,Z3403⟩,⟨⟨Z519,(R Z4165 u60 60),Z519,Z519⟩,Z1725,Z2674,Z3689⟩,⟨Z901,(R u37 Z1906 37),Z2841,Z3896⟩,⟨Z1187,(R u121 (R u106 Z2096 106) 121),Z3155,(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z180,Z4079,Z180,Z180⟩,Z1518,Z2425,Z3509⟩,⟨(R u16 Z570 16),Z1773,Z2696,Z3760⟩,⟨Z979,Z1957,Z2892,Z3920⟩,⟨Z1224,(R (R Z2195 u44 44) u59 59),Z3231,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4017,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u92 Z1328 92),Z2339,Z3296⟩,⟨⟨(R u1 Z408 1),Z4124,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1580,Z2537,Z3610⟩,⟨(R u16 Z784 16),Z1819,Z2771,Z3825⟩,⟨(R u21 Z1077 21),Z2017,(R u121 Z2941 121),Z3941⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4049,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u92 Z1433 92),(R u106 Z2368 106),Z3314⟩,⟨⟨(R u106 Z492 106),Z4146,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1656 u80 80),(R (R Z2616 u52 52) u59 59),Z3653⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1869 u108 108),Z2811,Z3876⟩,⟨(R u21 Z1142 21),Z2051,Z3105,(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z157,Z4066,Z157,Z157⟩,(R u85 Z1484 85),Z2392,Z3433⟩,⟨(R Z533 u27 27),(R u106 Z1749 106),Z2679,Z3721⟩,⟨Z929,(R u37 Z1911 37),Z2855,Z3903⟩,⟨Z1197,(R u121 Z2109 121),(R (R Z3180 u58 58) u64 64),Z3981⟩⟩,⟨⟨⟨Z186,Z4086,Z186,Z186⟩,Z1530,(R Z2433 u79 79),Z3515⟩,⟨Z618,Z1785,(R u37 (R u21 Z2710 21) 37),Z3764⟩,⟨Z989,(R u37 Z1970 37),Z2908,(R Z3924 u27 27)⟩,⟨Z1235,(R Z2218 u108 108),(R (R Z3236 u59 59) u64 64),Z4000⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
