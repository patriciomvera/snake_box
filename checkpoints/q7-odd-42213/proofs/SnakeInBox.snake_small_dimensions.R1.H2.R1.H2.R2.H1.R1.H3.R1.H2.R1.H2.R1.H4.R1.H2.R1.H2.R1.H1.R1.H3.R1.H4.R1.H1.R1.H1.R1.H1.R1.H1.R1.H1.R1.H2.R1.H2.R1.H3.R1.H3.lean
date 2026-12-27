import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2755665 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1835164) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412526040113556504708) (lf 6778560517) (lf 17248886993)) (node (node (lf 92918464454789) (lf 117659958689846) (lf 92918464454789) (lf 92918464454789)) (lf 7315365933) (lf 6376005711) (lf 3449251)) (node (node (lf 30238247673863) (lf 139653412798566) (lf 30238247673863) (lf 30238247673863)) (lf 11363464594523139899412) (lf 136903761928345) (lf 3375425)) (node (lf 14966841505) (lf 4094074925) (lf 130857454854342) (lf 3539315))) (node (node (node (lf 4630683653) (lf 13422362659) (lf 4630683653) (lf 4630683653)) (lf 127005875314855) (lf 98531217785703672605851654) (lf 1666398938913718322)) (node (node (lf 112710479093893) (lf 15772155968) (lf 112710479093893) (lf 112710479093893)) (lf 4228243495) (lf 1712209) (lf 3490073)) (node (lf 12282159251) (lf 101717107859607) (lf 15101321423) (lf 3162443)) (node (lf 35736342700049) (lf 69823216705591) (lf 15638257865) (lf 3506559))) (node (node (node (lf 4764917767) (lf 17046986878) (lf 4764917767) (lf 4764917767)) (lf 92919941079177) (lf 12101424440460528091144) (lf 892989)) (node (node (lf 7674638256168252850316) (lf 2031811) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416605737) (lf 123709085524113) (lf 3408169)) (node (lf 101715631349911) (lf 136901614297241) (lf 1153045214162190496) (lf 3490135)) (node (lf 106113677893777) (lf 12819292335) (lf 1925227) (lf 9664552976))) (node (node (node (lf 13745036271621) (lf 105565196386356) (lf 13745036271621) (lf 13745036271621)) (lf 876603) (lf 1695949) (lf 17249067233)) (node (node (lf 1677893637) (lf 16644751446) (lf 1677893637) (lf 1677893637)) (lf 11879686289) (lf 122610110881991) (lf 3375413)) (node (lf 12550643867) (lf 9150449853405299277976) (lf 13134568226422339960868) (lf 3457383)) (node (lf 29139809902597) (lf 9445602264933595545776) (lf 69826438291535) (lf 125354526933016)))) (node (node (node (node (lf 1597573) (lf 1925276) (lf 1597573) (lf 1597573)) (lf 30239321546759) (lf 125907571875973) (lf 1153052362330144976)) (node (node (lf 110512261111941) (lf 12214689846) (lf 110512261111941) (lf 110512261111941)) (lf 11879686285) (lf 7449862223) (lf 3227913)) (node (node (lf 47832446984199) (lf 17047576702) (lf 47832446984199) (lf 47832446984199)) (lf 846777897163456660) (lf 14899962010) (lf 3522881)) (node (lf 12819062927) (lf 106115557138605) (lf 1071984270166769830) (lf 3219847))) (node (node (node (lf 11074084997) (lf 1835043) (lf 11074084997) (lf 11074084997)) (lf 6715398561535624495238) (lf 118210990497927) (lf 17249018089)) (node (node (lf 11745239183) (lf 13423370312) (lf 11745239183) (lf 11745239183)) (lf 12819243183) (lf 14027448521) (lf 3277083)) (node (lf 14429642887) (lf 104465954168982) (lf 17114587355) (lf 3293515)) (node (lf 10805813393) (lf 106115691405495) (lf 128108608430249) (lf 9663963152))) (node (node (node (lf 11208302727) (lf 11274838056) (lf 11208302727) (lf 11208302727)) (lf 101716168335497) (lf 12101532530700077006856) (lf 1720444884832075838)) (node (node (lf 1543675923) (lf 15034024008) (lf 1543675923) (lf 1543675923)) (lf 11215841098488869093392) (lf 679955) (lf 3522857)) (node (lf 119307817394313) (lf 101716973658265) (lf 59930430972003) (lf 3514795)) (node (lf 123708011454617) (lf 9371810785588751548590) (lf 1007723) (lf 10470227992))) (node (node (node (lf 22541666230281) (lf 117659824472116) (lf 22541666230281) (lf 22541666230281)) (lf 1532077) (lf 1794255) (lf 17249018049)) (node (node (lf 86321931657363) (lf 1835115) (lf 86321931657363) (lf 86321931657363)) (lf 7084346957107568115856) (lf 999917878962077846) (lf 3506485)) (node (lf 981886983818403986) (lf 94905178124558541550665754) (lf 57731273482279) (lf 3228009)) (node (lf 55528894275589) (lf 9445602263833815416992) (lf 17114718439) (lf 16644243480)))) (node (node (node (node (lf 1335443) (lf 11275624488) (lf 1335443) (lf 1335443)) (lf 56628540203047) (lf 1026932878448541828) (lf 1153052362061512880)) (node (node (lf 110512261243017) (lf 12885450816) (lf 110512261243017) (lf 110512261243017)) (lf 15906218149) (lf 14027448463) (lf 3391763)) (node (lf 100615582834835) (lf 34638307581975) (lf 192422991355982) (lf 3227975)) (node (lf 14966841487) (lf 864795044787683500) (lf 57731273269289) (lf 3441021))) (node (node (node (lf 13221666949) (lf 15435874339) (lf 13221666949) (lf 13221666949)) (lf 26940786663461) (lf 127008023044231) (lf 16711884985)) (node (node (lf 13892968591) (lf 1835203) (lf 13892968591) (lf 13892968591)) (lf 16040452263) (lf 14027448465) (lf 3326241)) (node (lf 1253401) (lf 101717107974313) (lf 17114587343) (lf 3391829)) (node (lf 12953329817) (lf 12953575607) (lf 136904835899593) (lf 100065222246416))) (node (node (node (lf 11208417415) (lf 15033761832) (lf 11208417415) (lf 11208417415)) (lf 128104984289417) (lf 119311039013001) (lf 140754603065566)) (node (node (lf 10403094675) (lf 15772221512) (lf 10403094675) (lf 10403094675)) (lf 106114751783057) (lf 186922480205844) (lf 3260715)) (node (lf 7969714099905612644488) (lf 136902151184553) (lf 59930430971973) (lf 3375461)) (node (lf 319523) (lf 1441187619047702560) (lf 7315693613) (lf 98966247473176))) (node (node (node (lf 79791760605864921497911300) (lf 12080472116) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1925295) (lf 1053962173398220994) (lf 3187075)) (node (node (lf 99516339658901) (lf 126459138850916) (lf 99516339658901) (lf 99516339658901)) (lf 3959873587) (lf 123709622509769) (lf 3424567)) (node (lf 720662262378037388) (lf 104466222637210) (lf 61029808136231) (lf 3309933)) (node (lf 95119098552453) (lf 680003) (lf 17114718383) (lf 11275567144)))) (node (node (node (node (lf 1409359877) (lf 12215148598) (lf 1409359877) (lf 1409359877)) (lf 88859811120685952352403462) (lf 56630687899719) (lf 1007667)) (node (node (lf 95117487743109) (lf 15033958464) (lf 95117487743109) (lf 95117487743109)) (lf 1433647) (lf 16040845519) (lf 3375385)) (node (lf 14429659287) (lf 1396149973036613654) (lf 123710025162959) (lf 3424585)) (node (lf 999903581619568782) (lf 69823350956091) (lf 15638257893) (lf 3383707))) (node (node (node (lf 1543577607) (lf 1925283) (lf 1543577607) (lf 1543577607)) (lf 10920940888539839889416) (lf 1646665) (lf 1007675)) (node (node (lf 97317584773257) (lf 15436636262) (lf 97317584773257) (lf 97317584773257)) (lf 1450033) (lf 15101206733) (lf 3211559)) (node (lf 1261025489527685140) (lf 106115288719513) (lf 1013431976446263456) (lf 3359063)) (node (lf 15101075617) (lf 17114341567) (lf 16712016041) (lf 117657408552976))) (node (node (node (lf 1122313) (lf 15771959336) (lf 1122313) (lf 1122313)) (lf 8560118005452542083208) (lf 8560262138234951729288) (lf 140203706269886)) (node (node (lf 29138736029715) (lf 125358687682646) (lf 29138736029715) (lf 29138736029715)) (lf 97318390276241) (lf 1540282755446358038) (lf 3178801)) (node (lf 7969822190145161560200) (lf 9150449853405433594024) (lf 13134568226422340206660) (lf 3539301)) (node (lf 1368227) (lf 106115691389105) (lf 15906480301) (lf 13087473688))) (node (node (node (lf 92919001325703) (lf 105565330604086) (lf 92919001325703) (lf 92919001325703)) (lf 3288703013) (lf 15906480269) (lf 3260675)) (node (node (lf 810733704834072708) (lf 139653278580836) (lf 810733704834072708) (lf 810733704834072708)) (lf 29140480991253) (lf 136903762043033) (lf 3359035)) (node (lf 10805797015) (lf 4094124085) (lf 13208364209916567142438) (lf 3482023)) (node (lf 125905424130181) (lf 1613893) (lf 16040927409) (lf 1278019))))) (node (node (node (node (node (lf 1106053) (lf 15302099044) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 11953940559313576148996) (lf 17248886961)) (node (node (lf 110510650499205) (lf 15033876534) (lf 110510650499205) (lf 110510650499205)) (lf 90673421238059478307602444) (lf 7449747535) (lf 3514795)) (node (node (lf 47830433718279) (lf 2031723) (lf 47830433718279) (lf 47830433718279)) (lf 1387141674136010772) (lf 1008925627905540248) (lf 3408193)) (node (lf 10403111055) (lf 106115557187765) (lf 130857454854310) (lf 3252619))) (node (node (node (lf 4630814725) (lf 13423108168) (lf 4630814725) (lf 4630814725)) (lf 127004935774343) (lf 118211393167559) (lf 2040037)) (node (node (lf 112711552966797) (lf 16644571200) (lf 112711552966797) (lf 112711552966797)) (lf 7449468967) (lf 44535523123217) (lf 3522841)) (node (lf 14429642899) (lf 105015642742935) (lf 17114603743) (lf 3195211)) (node (lf 158331889188880) (lf 69823216672815) (lf 15638257833) (lf 3539327))) (node (node (node (lf 4765048839) (lf 98967321215016) (lf 4765048839) (lf 4765048839)) (lf 101716705222823) (lf 99135754491495030974873608) (lf 208915397443644)) (node (node (lf 7674638256168252850312) (lf 17046683715) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 26941055115281) (lf 14027399313) (lf 3424553)) (node (lf 119307280507017) (lf 106115288703145) (lf 6913040483) (lf 3539287)) (node (lf 123705863938193) (lf 140200551833775) (lf 893035) (lf 15771762704))) (node (node (node (lf 22541666164741) (lf 12080144436) (lf 22541666164741) (lf 22541666164741)) (lf 10994736881380318609442) (lf 1679555) (lf 17249067201)) (node (node (lf 3556974613) (lf 139652339056726) (lf 3556974613) (lf 3556974613)) (lf 12953460905) (lf 119311441649815) (lf 3391797)) (node (lf 14698127515) (lf 1531963) (lf 15638241477) (lf 3506535)) (node (lf 55528894308389) (lf 9445602264933595545760) (lf 69826438291503) (lf 126454038577176)))) (node (node (node (node (lf 1204359) (lf 2031772) (lf 1204359) (lf 1204359)) (lf 56628540153895) (lf 125907840311429) (lf 1153052362330144944)) (node (node (lf 92919001391241) (lf 15772074038) (lf 92919001391241) (lf 92919001391241)) (lf 15906250925) (lf 14027448519) (lf 3178765)) (node (node (lf 10256632912558071889926) (lf 17047683198) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 1499191) (lf 1826911) (lf 3547567)) (node (lf 14966546575) (lf 106115557138589) (lf 1908841) (lf 3375485))) (node (node (node (lf 13221568645) (lf 1835171) (lf 13221568645) (lf 13221568645)) (lf 8486285992611741450374) (lf 127007083520135) (lf 17249018073)) (node (node (lf 13892722831) (lf 14362001475) (lf 13892722831) (lf 13892722831)) (lf 16040468655) (lf 114912858284177) (lf 3326235)) (node (lf 14429905047) (lf 101167352037526) (lf 140202699579599) (lf 3342667)) (node (lf 12953329821) (lf 12953575611) (lf 16712016101) (lf 10939924496))) (node (node (node (lf 13355786375) (lf 13087604776) (lf 13355786375) (lf 13355786375)) (lf 101716705222821) (lf 119311039013063) (lf 1720444884831944766)) (node (node (lf 1812127763) (lf 125357748158536) (lf 1812127763) (lf 1812127763)) (lf 11215908654132681342992) (lf 5839151123) (lf 3162411)) (node (lf 119309428072601) (lf 136901614280873) (lf 57731139264549) (lf 3195235)) (node (lf 123708011454609) (lf 1581121) (lf 1941739) (lf 10200834072))) (node (node (node (lf 40133852274697) (lf 15033860148) (lf 40133852274697) (lf 40133852274697)) (lf 1925293) (lf 1925327) (lf 141303956119745)) (node (node (lf 99516071190675) (lf 1925344) (lf 99516071190675) (lf 99516071190675)) (lf 3691421747) (lf 122060287959190) (lf 3522869)) (node (lf 103914386186381) (lf 12819341499) (lf 61029942616135) (lf 3309929)) (node (lf 88253503491431971867082756) (lf 1597507) (lf 16040911055) (lf 139648178307096)))) (node (node (node (node (lf 1597587) (lf 12080021539) (lf 1597587) (lf 1597587)) (lf 56628540137479) (lf 1630279) (lf 1153051262549885104)) (node (node (lf 7379454317793297612932) (lf 13087801408) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12684992653) (lf 14966972615) (lf 3178773)) (node (lf 118207768879251) (lf 1396149973036711974) (lf 123710025195735) (lf 3342663)) (node (lf 855771900466610318) (lf 851282596235411612) (lf 57731139051561) (lf 3506557))) (node (node (node (lf 13221798021) (lf 15436374118) (lf 13221798021) (lf 13221798021)) (lf 22542605918217) (lf 7896134315035445444742) (lf 136904835801273)) (node (node (lf 927837190414786694) (lf 15301640259) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226767) (lf 123709085556937) (lf 3178789)) (node (lf 18143619768341) (lf 101717107974297) (lf 141302345490649) (lf 3473749)) (node (lf 15100813465) (lf 140200686117047) (lf 136904835899561) (lf 9664225296))) (node (node (node (lf 13355901063) (lf 125355600674856) (lf 13355901063) (lf 13355901063)) (lf 6789194545579406164104) (lf 8560262142083443769540) (lf 140754603065534)) (node (node (lf 10403111059) (lf 16644636744) (lf 10403111059) (lf 10403111059)) (lf 12953460911) (lf 1761367) (lf 3309867)) (node (lf 7969822190145161576596) (lf 136902151184537) (lf 59930430971941) (lf 3391845)) (node (lf 417827) (lf 11806208975238779502624) (lf 1639370194860933164) (lf 100065759117336))) (node (node (node (lf 84122371432583) (lf 15772057652) (lf 84122371432583) (lf 84122371432583)) (lf 1925307) (lf 14027432133) (lf 3195139)) (node (node (lf 99516071190661) (lf 15301697636) (lf 99516071190661) (lf 99516071190661)) (lf 3691405331) (lf 136904298930391) (lf 3473719)) (node (lf 846764701413228692) (lf 1548349) (lf 13208364209916567371846) (lf 3211631)) (node (lf 125905692598437) (lf 811075) (lf 16040714415) (lf 12080873524)))) (node (node (node (node (lf 2483101701) (lf 12885426211) (lf 2483101701) (lf 2483101701)) (lf 100617059377319) (lf 47833655336967) (lf 811091)) (node (node (lf 95118293082253) (lf 125357211287616) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 14966972559) (lf 3408153)) (node (lf 100615582834823) (lf 11437260579116744491030) (lf 140202833862871) (lf 3457353)) (node (lf 999903581619536014) (lf 35738356211759) (lf 136904835916005) (lf 3408255))) (node (node (node (lf 2617319431) (lf 2031651) (lf 2617319431) (lf 2617319431)) (lf 10920940892388331929608) (lf 40136939708425) (lf 8523833403)) (node (node (lf 6493974569610265067656) (lf 1925187) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622121) (lf 123709085556881) (lf 3309863)) (node (lf 1261021641035644936) (lf 136902151184567) (lf 1153045214564909216) (lf 3408215)) (node (lf 88521223381137) (lf 12819325111) (lf 15638012073) (lf 15033565200))) (node (node (node (lf 22541666164743) (lf 16644374568) (lf 22541666164743) (lf 22541666164743)) (lf 8560118009301034123400) (lf 8560262142083443769480) (lf 17249067257)) (node (node (lf 1677893651) (lf 126458199326806) (lf 1677893651) (lf 1677893651)) (lf 11879686313) (lf 1540278906820018198) (lf 3211569)) (node (lf 18924920850) (lf 9150449853405433594008) (lf 13134568226422340206628) (lf 3359079)) (node (lf 1351717) (lf 106115691323553) (lf 130307497500845) (lf 109961363914776))) (node (node (node (lf 110511187370119) (lf 12214362166) (lf 110511187370119) (lf 110511187370119)) (lf 4094042157) (lf 1062963875027648652) (lf 3293443)) (node (node (lf 1237015) (lf 15435915366) (lf 1237015) (lf 1237015)) (lf 1387141674136125476) (lf 136904298930377) (lf 3391803)) (node (lf 12819112091) (lf 35738221977645) (lf 13208364209366475784230) (lf 3359091)) (node (lf 99517413499013) (lf 6778593349) (lf 17248936145) (lf 1597596))))) (node (node (node (node (node (lf 1204357) (lf 15436316774) (lf 1204357) (lf 1204357)) (lf 30239724216359) (lf 125907840344261) (lf 15638077617)) (node (node (lf 92919001325701) (lf 125356540198966) (lf 92919001325701) (lf 92919001325701)) (lf 11879686309) (lf 6375989319) (lf 3547567)) (node (node (lf 47832447000599) (lf 2031851) (lf 47832447000599) (lf 47832447000599)) (lf 12685058213) (lf 1117015867454570648) (lf 3440961)) (node (lf 12819062935) (lf 106115557187741) (lf 1071984270166769830) (lf 3449251))) (node (node (node (lf 9463472261) (lf 14362001443) (lf 9463472261) (lf 9463472261)) (lf 127005875364007) (lf 127007486189767) (lf 2039989)) (node (node (lf 1171471) (lf 139650862661696) (lf 1171471) (lf 1171471)) (lf 7449600047) (lf 184723389923344) (lf 3195163)) (node (lf 118209782145171) (lf 855785096552431766) (lf 140202699612375) (lf 3244363)) (node (lf 158333969637392) (lf 11732696719620923932718) (lf 136904835915977) (lf 83572547584016))) (node (node (node (lf 9597689991) (lf 100066832859176) (lf 9597689991) (lf 9597689991)) (lf 97318121824393) (lf 12101532526851584983048) (lf 2089087)) (node (node (lf 7674638256168252833928) (lf 17047249022) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605713) (lf 15101206673) (lf 3457321)) (node (lf 119309428007063) (lf 106115288703129) (lf 106993846205060452603936802) (lf 3211615)) (node (lf 123708011454621) (lf 17114325175) (lf 909419) (lf 16644177936))) (node (node (node (lf 40133852209157) (lf 13087703092) (lf 40133852209157) (lf 40133852209157)) (lf 1433773) (lf 1925325) (lf 141304358772929)) (node (node (lf 3556941829) (lf 15302656100) (lf 3556941829) (lf 3556941829)) (lf 11879653521) (lf 122609976533143) (lf 3424565)) (node (lf 120407060603027) (lf 4228358203) (lf 1062977070777794724) (lf 3539303)) (node (lf 55528088969221) (lf 9445602264933595480224) (lf 13503516619794991923246) (lf 10201423896)))) (node (node (node (node (lf 1335431) (lf 17046929534) (lf 1335431) (lf 1335431)) (lf 56627600613383) (lf 918844288368394372) (lf 1071986469257216176)) (node (node (lf 110511187435657) (lf 16644489270) (lf 110511187435657) (lf 110511187435657)) (lf 12684992677) (lf 14966989007) (lf 3522833)) (node (lf 10256777027746147745798) (lf 34638307680295) (lf 69825364418639) (lf 3178821)) (node (lf 14966841499) (lf 106115557073053) (lf 57731273498697) (lf 3391869))) (node (node (node (lf 10000375941) (lf 15301640227) (lf 10000375941) (lf 10000375941)) (lf 8486322024707295297670) (lf 127008023109831) (lf 17249018041)) (node (node (lf 11745222791) (lf 14362894422) (lf 11745222791) (lf 11745222791)) (lf 12819226791) (lf 15101206735) (lf 3211553)) (node (lf 118209782145159) (lf 104465886920854) (lf 14967038159) (lf 3178833)) (node (lf 15100813469) (lf 140200686117051) (lf 15638241481) (lf 92368640737296))) (node (node (node (lf 11208351879) (lf 109962437656616) (lf 11208351879) (lf 11208351879)) (lf 101716168319113) (lf 119310502125705) (lf 1720444884026638398)) (node (node (lf 82814444134824463330082835) (lf 126457259802696) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751783081) (lf 679957) (lf 3195179)) (node (lf 119309428007049) (lf 136901614280857) (lf 59930162520101) (lf 3228003)) (node (lf 1335331) (lf 35738356260913) (lf 1958123) (lf 10939990040))) (node (node (node (lf 40134926016521) (lf 125356405981236) (lf 40134926016521) (lf 40134926016521)) (lf 1433763) (lf 1794243) (lf 17248821441)) (node (node (lf 99516339626131) (lf 2031840) (lf 99516339626131) (lf 99516339626131)) (lf 3959857203) (lf 118761685827734) (lf 3359031)) (node (lf 88521223348365) (lf 12685107355) (lf 61029942616103) (lf 3178861)) (node (lf 88255274378863047984037892) (lf 565315) (lf 16040911023) (lf 1277987)))) (node (node (node (node (lf 873787397950718084) (lf 12080930868) (lf 873787397950718084) (lf 873787397950718084)) (lf 88858040197222780681601030) (lf 47834058006599) (lf 1007715)) (node (node (lf 147335631970308) (lf 109964048269376) (lf 147335631970308) (lf 147335631970308)) (lf 15906349229) (lf 16040714439) (lf 3211543)) (node (lf 10268893319) (lf 1396149973036711958) (lf 140202833862875) (lf 3375433)) (node (lf 999887088542466190) (lf 1564735) (lf 1621353597059760168) (lf 3539325))) (node (node (node (lf 7231862348606289805445) (lf 1925155) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920688686960707141640) (lf 8486430125394151096454) (lf 1153058409375531192)) (node (node (lf 1187857) (lf 15302418532) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 14027432137) (lf 3227941)) (node (lf 18143619768329) (lf 136901614297269) (lf 123710025179297) (lf 3490133)) (node (lf 12953329809) (lf 12953575599) (lf 128108474212521) (lf 13087408144))) (node (node (node (lf 13356032135) (lf 126455112319016) (lf 13356032135) (lf 13356032135)) (lf 8560118009301034123428) (lf 7969930299079227113608) (lf 140754602934462)) (node (node (lf 84672462880915) (lf 139651399532616) (lf 84672462880915) (lf 84672462880915)) (lf 11879702673) (lf 52232641372183) (lf 3326251)) (node (lf 7969822186296669536392) (lf 136901614182553) (lf 57731139018789) (lf 3457381)) (node (lf 811043) (lf 1441187619047604256) (lf 15906676941) (lf 105563317338136))) (node (node (node (lf 92918464454791) (lf 16644472884) (lf 92918464454791) (lf 92918464454791)) (lf 1053944579064430754) (lf 15906513101) (lf 3227907)) (node (node (lf 99516339626117) (lf 15772450916) (lf 99516339626117) (lf 99516339626117)) (lf 92484965266054652776169490) (lf 123709622509721) (lf 3506487)) (node (lf 846764701413228684) (lf 35738222026805) (lf 13208364209916567371814) (lf 3285391)) (node (lf 99517145063557) (lf 1614019) (lf 9372022478413690945710) (lf 12215091254)))) (node (node (node (node (lf 4630585349) (lf 12886237248) (lf 4630585349) (lf 4630585349)) (lf 127005338443943) (lf 56630687948871) (lf 811059)) (node (node (lf 112710479126669) (lf 126456722931776) (lf 112710479126669) (lf 112710479126669)) (lf 4228259887) (lf 16040714383) (lf 3424537)) (node (lf 118207768879239) (lf 105015777091751) (lf 15101321431) (lf 3490121)) (node (lf 999903581216882830) (lf 69823350956087) (lf 128108608659625) (lf 3441023))) (node (node (node (lf 4764803079) (lf 2031779) (lf 4764803079) (lf 4764803079)) (lf 10920940892388331913224) (lf 57729259986953) (lf 1007725)) (node (node (lf 7674566190327676371080) (lf 1925315) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 26941189333009) (lf 14027432081) (lf 3326247)) (node (lf 1261025489527685128) (lf 101717107875993) (lf 1153045214564843680) (lf 3424599)) (node (lf 106113677893785) (lf 140200551866551) (lf 136904835670185) (lf 125353990062096))) (node (node (node (lf 40133852209159) (lf 139649252048936) (lf 40133852209159) (lf 40133852209159)) (lf 8560118009301034107016) (lf 8560262142083443753096) (lf 141304358969569)) (node (node (lf 3556941843) (lf 14362173526) (lf 3556941843) (lf 3556941843)) (lf 106114751766673) (lf 1540282755446259734) (lf 3309873)) (node (lf 18925174811) (lf 9150418326558640242840) (lf 13134550210374361710628) (lf 3408231)) (node (lf 29140078370853) (lf 141300197744817) (lf 1067481769849749676) (lf 117657945423896))) (node (node (node (lf 110512261111943) (lf 13087719478) (lf 110512261111943) (lf 110512261111943)) (lf 7315267629) (lf 1695823) (lf 3326211)) (node (node (lf 30238247673875) (lf 15772467302) (lf 30238247673875) (lf 30238247673875)) (lf 1387141674136125460) (lf 123709622395033) (lf 3277119)) (node (lf 12819112087) (lf 4362575925) (lf 128108608413863) (lf 3391859)) (node (lf 125905692565637) (lf 4899512325) (lf 17248936113) (lf 13423050824))))) (node (node (node (node (node (lf 1335429) (lf 1278059) (lf 1335429) (lf 1335429)) (lf 56628003282983) (lf 112713432342661) (lf 17248690353)) (node (node (lf 110511187370117) (lf 126456051843126) (lf 110511187370117) (lf 110511187370117)) (lf 12685025453) (lf 7449731143) (lf 3383707)) (node (node (lf 47832446984211) (lf 17046683755) (lf 47832446984211) (lf 47832446984211)) (lf 12148056213) (lf 1117012018962432152) (lf 3506497)) (node (lf 14966546583) (lf 103916399665309) (lf 127558852591782) (lf 3187075))) (node (node (node (lf 10000343173) (lf 14362632278) (lf 10000343173) (lf 10000343173)) (lf 127005875298439) (lf 127008023060679) (lf 1876149)) (node (node (lf 9731956871) (lf 13422362691) (lf 9731956871) (lf 9731956871)) (lf 11879702695) (lf 123709085573321) (lf 3244315)) (node (lf 12282159239) (lf 104465954168998) (lf 14967070935) (lf 3260747)) (node (lf 10805813401) (lf 11732696719070832541742) (lf 136904835915945) (lf 10470162448))) (node (node (node (lf 10134560903) (lf 105564391079976) (lf 10134560903) (lf 10134560903)) (lf 128104984289447) (lf 12101532530700077023240) (lf 1720444884832075870)) (node (node (lf 1204243) (lf 117661166649416) (lf 1204243) (lf 1204243)) (lf 35737416572945) (lf 712787) (lf 3506473)) (node (lf 119309428007061) (lf 136902151184565) (lf 1876069) (lf 3318163)) (node (lf 123705863905425) (lf 17114325167) (lf 876643) (lf 139647641436176))) (node (node (node (lf 40134925950981) (lf 109963242962996) (lf 40134925950981) (lf 40134925950981)) (lf 1417379) (lf 1695939) (lf 17249018081)) (node (node (lf 10182836929063844724740) (lf 15436873830) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 12953460881) (lf 122060287959238) (lf 3473717)) (node (lf 120409073885339) (lf 4094124083) (lf 1892455) (lf 3211625)) (node (lf 55528894341157) (lf 9445602264933327044768) (lf 13503584176538449985582) (lf 15771828248)))) (node (node (node (node (lf 1597575) (lf 11274616867) (lf 1597575) (lf 1597575)) (lf 30239724199943) (lf 1026930679425286276) (lf 1153052362329948336)) (node (node (lf 110512261177481) (lf 139650191573046) (lf 110512261177481) (lf 110512261177481)) (lf 11611185293) (lf 16040730831) (lf 3358995)) (node (lf 10268893331) (lf 30239992635415) (lf 192420910907470) (lf 3227973)) (node (lf 14966513807) (lf 103915996946589) (lf 57731273498665) (lf 3416479))) (node (node (node (lf 11074183301) (lf 15302156388) (lf 11074183301) (lf 11074183301)) (lf 1384489) (lf 127007486173319) (lf 16712016057)) (node (node (lf 13892706439) (lf 1835075) (lf 13892706439) (lf 13892706439)) (lf 11745419407) (lf 123709085573265) (lf 3244321)) (node (lf 7896026202252887867526) (lf 106115288719541) (lf 17114587351) (lf 3375445)) (node (lf 10805780625) (lf 106115691372719) (lf 15638241449) (lf 98965710602256))) (node (node (node (lf 13355835527) (lf 117659019165736) (lf 13355835527) (lf 13355835527)) (lf 101716705222793) (lf 119310502109321) (lf 14093884496544365527102)) (node (node (lf 10134659219) (lf 13422649416) (lf 10134659219) (lf 10134659219)) (lf 11879702697) (lf 565269) (lf 3244331)) (node (lf 6789122479188201341064) (lf 106115288604825) (lf 55531981545509) (lf 3309923)) (node (lf 303139) (lf 1441187619047702576) (lf 1941613) (lf 92369177608216))) (node (node (node (lf 40134926082057) (lf 126455917625396) (lf 40134926082057) (lf 40134926082057)) (lf 1532079) (lf 1925339) (lf 3162371)) (node (node (lf 86321931657349) (lf 17047486590) (lf 86321931657349) (lf 86321931657349)) (lf 3557187603) (lf 122060220711062) (lf 3408183)) (node (lf 6936696433977169445004) (lf 12819325083) (lf 57731273252903) (lf 3244397)) (node (lf 99517413531813) (lf 581699) (lf 17114718415) (lf 1335452)))) (node (node (node (node (lf 1089541) (lf 12214255651) (lf 1089541) (lf 1089541)) (lf 88859811084653856798556166) (lf 56630151028807) (lf 1007699)) (node (node (lf 86321394720901) (lf 117660629778496) (lf 86321394720901) (lf 86321394720901)) (lf 15906218125) (lf 13893165199) (lf 3277079)) (node (lf 12282175639) (lf 1396146124410372118) (lf 15101321435) (lf 3408201)) (node (lf 999903581619568790) (lf 35738356244535) (lf 1621353597059530792) (lf 3359103))) (node (node (node (lf 1105927) (lf 1335403) (lf 1105927) (lf 1105927)) (lf 10920940892388331929636) (lf 8486466157489704943750) (lf 1040507)) (node (node (lf 82209907429036952849072136) (lf 15435874371) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16040452239) (lf 114912724066449) (lf 3309861)) (node (lf 18143619751945) (lf 106115288719529) (lf 1153045214564909264) (lf 3539285)) (node (lf 15100813457) (lf 140200686117039) (lf 16712016073) (lf 109960827043856))) (node (node (node (lf 7305658333200028598407) (lf 11275165736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560081976655523119240) (lf 8560226109437932765320) (lf 1153061708313116862)) (node (node (lf 1220629) (lf 15034138710) (lf 1220629) (lf 1220629)) (lf 106114751766697) (lf 1540282755446358086) (lf 3457325)) (node (lf 7969822190145161576584) (lf 7084382990303170461848) (lf 59930162274341) (lf 3506533)) (node (lf 1351843) (lf 1441187618913386528) (lf 15906676909) (lf 10201096216))) (node (node (node (lf 110510650499207) (lf 139650057355316) (lf 110510650499207) (lf 110510650499207)) (lf 1417261) (lf 15906480325) (lf 3252619)) (node (node (lf 810731505810817156) (lf 16644866148) (lf 810731505810817156) (lf 810731505810817156)) (lf 1482805) (lf 136903762043081) (lf 3522871)) (node (lf 846764701413179532) (lf 4362575931) (lf 13208337187768711561254) (lf 3309935)) (node (lf 125906229469349) (lf 1630403) (lf 16040960177) (lf 12886179904)))) (node (node (node (node (lf 2483200005) (lf 1335363) (lf 2483200005) (lf 2483200005)) (lf 100616656707719) (lf 56630687883271) (lf 679987)) (node (node (lf 95118293049477) (lf 12885778496) (lf 95118293049477) (lf 95118293049477)) (lf 7449485359) (lf 8781650092566125265038) (lf 3473689)) (node (lf 118209782161559) (lf 105015777091735) (lf 140202833862863) (lf 3539273)) (node (lf 1318945) (lf 69823350956079) (lf 16712016103) (lf 3473791))) (node (node (node (lf 2617434119) (lf 17046683683) (lf 2617434119) (lf 2617434119)) (lf 97318121824421) (lf 12101532530700077023300) (lf 8255283261)) (node (node (lf 7674638247921714299016) (lf 2031683) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416622097) (lf 15101206729) (lf 3375401)) (node (lf 1261025489527668744) (lf 136901614297257) (lf 9445746397715736690848) (lf 3473751)) (node (lf 123705863938201) (lf 17114325179) (lf 9150634525732254580904) (lf 126453501706256))) (node (node (node (lf 40134925950983) (lf 100067638165556) (lf 40134925950983) (lf 40134925950983)) (lf 385069) (lf 181426532761666) (lf 141304358969537)) (node (node (lf 29138736029701) (lf 15772336214) (lf 29138736029701) (lf 29138736029701)) (lf 12953460909) (lf 12617996332616565440534) (lf 3309875)) (node (lf 10537361555) (lf 9150449853405433495704) (lf 13134568224772871192612) (lf 3424615)) (node (lf 55528357437477) (lf 106115557171377) (lf 1957999) (lf 15033630744))) (node (node (node (lf 84122371432581) (lf 109963377180726) (lf 84122371432581) (lf 84122371432581)) (lf 7315234853) (lf 5436465223) (lf 3350935)) (node (node (lf 47830433718291) (lf 16644882534) (lf 47830433718291) (lf 47830433718291)) (lf 1387137825643986964) (lf 136904298930329) (lf 3350935)) (node (lf 14966595735) (lf 4362575917) (lf 131407143297191) (lf 3506547)) (node (lf 6641602578041397330052) (lf 55530236715013) (lf 17248919729) (lf 14362574934))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc22486c41909ad 0x7ee07a81fb071e 0x243e07a81f50611 0x1362488c6370c95) (w 0xa3c0b74913898e 0xedc13a428f851a 0x185c32543ad875a 0x1d4e3c78752922b)) (q (w 0x1a64343873909b9 0x38c17e4917827a 0x1ce248dc2eb1233 0x247e38a891d8f32) (w 0x1e32490c7990dd9 0x81418949238f1e 0x1b3c0f682630746 0x19d433886770d66))) (q (q (w 0x4e2359c0010cde 0x247434c4925820a 0xc52494c4d9124f 0x1e7437a864b0c32) (w 0x1cf43a086810d06 0x148428b84708d03 0x24ae30f84d88d07 0x13aa496c2eb0629)) (q (w 0x1e643cb492f8232 0x43c08a80149263 0x146421184e89267 0x228c1aa8846926b) (w 0x24e60d98156926f 0xeae1d583b504e9 0x232249dc5430ae5 0x234a49ec50109fe)))) (q (q (q (w 0x24fe49e88ed09fa 0x1fa43ed84fb0fbd 0x1e643974941927e 0x6e445149438e72) (w 0x1e3c381494591da 0x25261a98936928f 0x216a4a5c7890e45 0xd3e49b8949069e)) (q (w 0x134249bc4bf0a6d 0x1dec31049439286 0xd3442d477b8d0e 0xf1c13a43498692) (w 0x1b963c286e49293 0x1cfa4a6c3b90ca9 0x1b824a7c7610ef2 0x16f431a49519242))) (q (q (w 0x25561e2832892a7 0x1b824abc78f0e61 0x8842c349598d0e 0x25764a386e292b7) (w 0x1fa24afc42709d9 0xd3c3e787d506a2 0x258e28e84ea92c3 0x21d24b2c6170c8d)) (q (w 0xd261a4884306aa 0x15a4b3c39d0c95 0x1e6438049698446 0x1a963c486a492d7) (w 0x1c02085c6950215 0x69c0c946959242 0x1c14372830292db 0x25c62db863492df))))) (q (q (q (q (w 0x25ce40583550fe1 0xfa24bac2d704e9 0x69c0ca497785c6 0x25ee376831292f3) (w 0xbfa4bec4bf0a81 0x1d1c394497f85d6 0x2606131845f0da6 0x219a4c1c21f0655)) (q (w 0x261e46989858c4a 0x1b524c4c1ef0611 0xc9236ac2630cfe 0x18742ae498b843e) (w 0x24be297892e931b 0x263e22c847308b5 0x1b8a4c8c28504e9 0x230400a49938f1e))) (q (q (w 0xd5444648c1907a 0x1d243744995867a 0x134417f89978e6a 0x1cca4cdc2eb1333) (w 0x13444cec7550ef2 0xef413a499f8aba 0x25ae4b587969343 0x1d2439a49a387aa)) (q (w 0x235c0e48896934b 0x26a6171825c934f 0x26ae0df81bd1131 0x1d6a4d6c51d09d1) (w 0x26c63a889af8f32 0x187c26849b38aee 0x1b4e3698262936b 0x26de0d985230a7d)))) (q (q (q (w 0x26e62d4822304b5 0x17d24ddc1630329 0x11dc30449bd892a 0x2706110832a937f) (w 0x9720b2c1650a11 0xb8c1f349c385b6 0x209c4568932938b 0xcac40c49338232)) (q (w 0xb8c12d49c783b2 0x1a541e849c98b76 0x1b9637287908d2b 0xf5a3c8c08d02a1) (w 0x11724e5c2b9033e 0xe7418949cd80b2 0x274638083d0939f 0x274e1ce86950625))) (q (q (w 0x1b023c6c9470f19 0x275637189478f1e 0x3bc0ac49d7846e 0x1b0c3c2870493b3) (w 0x276e25a845c8d87 0x179422f894b0ee5 0x1cf63c2873c93bb 0x278626b89df8f3a)) (q (w 0x1bc238cc7850e31 0xc4c378c79d0f0a 0x1b43d249e38c96 0x279e3c1867493cb) (w 0x1c924f4c0010d9e 0x279e22f800113ce 0x1c924f5c2eb05f5 0x1e3c38b49ed8f06)))))) (q (q (q (q (q (w 0xe741ea49ef8e62 0x27ce175831293e3 0xf224fac1e30ab9 0xf260cd819506de) (w 0x1d0233ec67f0cf9 0x27de37a867f8e92 0x27ca4fcc1e3046d 0x186c26849fb873a)) (q (w 0x27fe1d483e293fb 0x2252500c52f0ca1 0xf92501c89b07f6 0x131c26b4a0586e6) (w 0xbf44ae83d0940f 0x282e18e86529413 0xa2e308828b0c11 0x13843284a0d84ea))) (q (q (w 0xa2c2ee44e18c6a 0x90c114428b8c12 0x1e343214a0f854e 0x284e1be83d71423) (w 0x137450ac9f7062d 0x1fe226ec10505d6 0x1c7250bc7b30352 0x2866363871d8e92)) (q (w 0x1a8a50dc23b088e 0x149c27546a38d0a 0xf9c1c683aa943b 0xf8a50fc1ab07d2) (w 0xb5c13a83ab070a 0x21b2510c1ab143e 0x6ac1f14a238c46 0x19dc33a8000944b)))) (q (q (q (w 0x19de343897a8ceb 0x2362343c62311f1 0x251c398497b8c46 0x289e1d88328928f) (w 0x1772514c4a10c11 0x11d6305861108ea 0x65a515c5930889 0x1bc5154a2d82c2)) (q (w 0x219c1fd886c9457 0x22141fd887e945f 0x1b2634286c89463 0x9d237bc6850ded) (w 0x38c4bf4a33843a 0x1a1634286ea92ff 0x1bae20083fd1195 0x10fa4f4c9e904c5))) (q (q (w 0x4d42224a358e2e 0x1b3e3678262946f 0x117a51cc06f0889 0xe0c13a47258e4a) (w 0xe3c1c382749477 0x1b8c3c7869a870f 0x28fe3a98716947b 0x273a520c7530d81)) (q (w 0x38c17f4a4392a2 0x1c6e3bc871a948b 0x38c3f94a478d3e 0x27be4f784d09493) (w 0x1eb2525c70507a9 0x192a3d6c06f00d6 0x255c34d4a4d8c32 0x2528c4d1149f))))) (q (q (q (q (w 0x65a337c6710cde 0x2474370467182be 0x1b163bc86c494a7 0x249c26d4a558d3e) (w 0x131c082892514af 0x296e50a84da94b3 0x291252ec10505d6 0x74c5224a5f8d0a)) (q (w 0x40409e4a45839e 0x298e0b1847094c3 0x1c1434ec7850d39 0x283a533c13914cb) (w 0xcec4404a0f83b2 0x28f417f4a69912e 0x29b630f84da94d7 0xca2537c069122d))) (q (q (w 0x164c11c4a718c5a 0x1a544f94a7383c6 0x29d604d80c08d2b 0x302523ca470279) (w 0x1bc5394a7785c2 0x28ac50c8a7294f3 0x57c06a4a1980de 0x19661df865894f7)) (q (w 0x1afa53ec7990e29 0x1bb63768a7f8f32 0x2a06114826508e9 0x252e22f894b0e89) (w 0x2ca1b6c36d0721 0x2440ac4a83855e 0x2a1e07d84da950b 0x136a544c2c707ad)))) (q (q (q (w 0xc6e18d89f793ee 0x2a0251dc3891475 0xd041aa8a0f0c46 0x23bc48484ff0c6a) (w 0x124c2194a8183b2 0x18d427085010ca2 0xd541144a8b87ee 0x194c1568a8b0682)) (q (w 0x2a0602a81d91502 0xbf2545c4c714b9 0x148c3284a8d92a2 0x21aa548c57f151f) (w 0x1f7c44188d709ba 0x80c328850b1522 0x28042bf86250826 0x28062bf8a0b0afe))) (q (q (w 0xab40ec83bd1419 0x137444143bd91d6 0x250446b886b077a 0x10cc21c844b09f6) (w 0x194c328850b0926 0x280431a84e10c4a 0x1541fb84130406 0x21da1dec57f0afa)) (q (w 0x238c31284c714ba 0x258a225c413084e 0x131c18b88e301f6 0x1d24377873509a2) (w 0x246c37186e90f1e 0x21741a888a506fa 0x23e41fd80e31432 0x235420986350c46))))))) (q (q (q (q (q (q (w 0x238a225c2eb0896 0x104c22584f31516 0x112c31288768897 0x80c3f588ef111e) (w 0x15f42bf8a81077a 0x23541fd8a188897 0x18d431184fb11f2 0x11dc4e6823489bb)) (q (w 0x1844304828b0572 0x29e446a44e1897e 0x1b8c3c786c109c2 0xdf40f180e30606) (w 0x2424311863111f2 0x21dc26e833b114a 0x112c110885d0c4a 0x2a041de87eb11de))) (q (q (w 0x15fc2be84130406 0x65c24b8a62877b 0x112e1fb86830336 0x14e226ec51d0a71) (w 0x199c47744e18916 0xf5a371c3bd0afb 0x1e643a8473594ce 0xef432d86e2939b)) (q (w 0xd0408b8328877b 0x2806037823a8dc7 0x282e2b986150c9d 0x283626d861b0ae5) (w 0x1e7250cc0a90185 0x166c2c34a5d8f0a 0x1894193885e8b37 0x299e38b844894c7)))) (q (q (q (w 0x139a540c51909cd 0x4942764a8b8a26 0x1bc03487b69523 0xe141c682749527) (w 0x2a5e2918654952b 0xfa254cc2df04e9 0x280c2684a9b85be 0x2a7e0e283e8953b)) (q (w 0xcaa550c78f0eb9 0x1112551c05300aa 0x178c4c04a3f947e 0x186c2bb4aa58bc2) (w 0x2aa625f845c954f 0x18d2555c4fb12e1 0x247c2224aad8b3e 0x2ac6156822a955f))) (q (q (w 0x2ac2559c04902ad 0x13b419583291546 0x199c31a4ab1823e 0x1d243b18576956b) (w 0x2a523a0c7410c3a 0x2ade1f383e9075e 0xb4c13a8a9513fd 0xc6a4ffcab705be)) (q (w 0x2a6a18dc4db0e82 0x16dc46847418712 0x26764ce85589537 0x1d7a3cbc9590f2d) (w 0x21cc341495994ba 0xb7c1d5468390ca 0x1d8252ec3e307d2 0x2a8439847618ef2))))) (q (q (q (q (w 0x131c51784d08e63 0x147429f4aa18872 0x2ac408f89c69573 0x12b428c853e9563) (w 0x2af625c85409577 0x1d6a55fc5130a75 0x21c4ec4a7f94fe 0x1d563bc87549583)) (q (w 0x2b0e0ab802702a5 0x13fc562c6671559 0xfa416e83aa958f 0x3ec1944ac987c6) (w 0xebc54c4acb872a 0x2a661f183e90752 0x136a566c4130b0d 0x5841b84aa7954e))) (q (q (w 0x2b461d98326959f 0x2b4e01380290611 0x1ce256ac16102e5 0x136c2ae8739939a) (w 0x27362a1841907f6 0x161a4c8c2a91321 0x17a43284ad78096 0x16b425f861095b3)) (q (w 0x19f633e800095b7 0xf8a56ec06d0891 0xcaa56fc373072a 0x2a40cd4ae1844e) (w 0x2b9605380c295c7 0xc9a4d0c3c31341 0xab41954ae78562 0x150c2ba4ae98652)))) (q (q (q (w 0x2bae28d84ea8aeb 0x242a576c9ef0889 0x1c2c3844aef8cc2 0x2bc63d183d30e13) (w 0xf0419282af0335 0x2bd626280c495e7 0x2bde20c85430aed 0x127a57cc3b30651)) (q (w 0x168422d4afb8156 0xeac1f34afd897e 0x29f42224aff8372 0x1d6e57b83fb0eb6) (w 0x1d7a53ec43b09a1 0x142c29d475f8f0a 0x99413783928f0b 0x2c0631b86488727))) (q (q (w 0x1c3a57ec42b15f9 0x1c3e201845f13da 0x19524f6c11712a9 0x19662f486591292) (w 0x252613a83bf0ca9 0x17d2541c04d1505 0xfdc21b45f58b9a 0x10d61fb8434886f)) (q (w 0x1042219c3f70865 0xfd4206441187ea 0x103e1fa840e881b 0x8a249ac4f11269) (w 0x764116422983b2 0x8ae0ec822a845b 0x7fa2eec5cb0bb9 0x75c10041ff83ae)))))) (q (q (q (q (q (w 0x26f62e689bc8403 0x264257cc32f15f1 0x199c555499183ae 0x174e2e185d29557) (w 0x86210ac1d10429 0x74410b421983a2 0xbd60e982f4842f 0x1082201c3ed0805)) (q (w 0x73c0f5442187de 0x179e2e285e683d7 0x15122f2c5c50bc9 0x73c0f645458b8e) (w 0x26e603e89b883db 0x112a57bc58d15ed 0x6d4564444b835a 0x2a962e28aa4836b))) (q (q (w 0x1aca558c30b1561 0x19ec00046b3839e 0x19ce33980008cf7 0x332000c6790001) (w 0x1a4406646798d1e 0x1a3e3658262819b 0x98a348c6cd04c5 0x1b5c14142638da2)) (q (w 0xbd636f82f48507 0xda2365c6f906d1 0x1c8422f43698df6 0x1b46391845e8d9b) (w 0x117a36bc72708bd 0x1cac22f46df8e52 0x1be63a6854488bf 0x151237dc74b0a89)))) (q (q (q (w 0x1df431045458e9e 0x1c8e3c086208e43 0x19e2310c77f0c41 0x1e6436546798f32) (w 0x3363c780cc8d97 0x1c821b4c78f06d1 0x1de414147218f1e 0x1a863a486a08507)) (q (w 0x1a3a346c70b0d19 0x1e1c366468f8f0e 0x19ce3c486728d9b 0x1b42348c7890d21) (w 0x1e2437d46d18f12 0x1a263c186888df7 0x1c4235ac7830d69 0x1e0c3b4470b8f06))) (q (q (w 0x1be63c186f88e23 0x98a000c7750001 0x1dd436b42638eea 0x19ee3a3867a8daf) (w 0x1aaa36fc7470dbd 0x1bfc35e46ab8dfe 0x1ac637f86b08d7b 0x5237fc8bd0029)) (q (w 0xfd400a446788ce 0xfae1f5801487eb 0x521fbc3f70029 0x11b400a446388c6) (w 0x1c9e425801488db 0x52394c8b50029 0x224c00a472b9152 0x1d2646280148e8f))))) (q (q (q (q (w 0x523a5c8ad0029 0x22e400a474d90fa 0x1da63ec80148e9f 0x523bac8b10029) (w 0x1ed400a477990ca 0x563fd80148efb 0x11c2009c01308e1 0x3c23840098012)) (q (w 0x11c641c86fe801f 0x15121f5c81f07d5 0x75437d454583aa 0x1be60ea86f88df7) (w 0x1ca237fc8110e4d 0x208c3954727905e 0x1cae40e87468e53 0x1d2a3a3c8410e91))) (q (q (w 0x20643a64749904e 0x1d36419874e8e97 0x1dd23a7c7cd0ed1 0x20543bc47699056) (w 0x1de63d5877c8eeb 0x273200ac7ef0029 0x263417d477d8b1a 0x1ec57e477f83c6)) (q (w 0xbbc17689e88f03 0xc0c17e81e10f07 0x264c3a9877e8f0f 0x3c00988c08eff) (w 0x23023c4c9050012 0xc523c7c11b0222 0x18223ccc7a30dee 0x8023d5c5d50972)))) (q (q (q (w 0x16a44dc8259050a 0x16ec22d47b58446 0x9f44c047d9897e 0x21ba3f7c55b0b86) (w 0x23523fdc8670832 0x244a40ec8f907f6 0x8842c148398d02 0x132626489e69097)) (q (w 0x264c4ab89b505f9 0x81c10689e890cb 0xb74168827490fb 0xb7607e867485a3) (w 0x15d2065c0cb02b5 0xbc44f448938416 0x7440e782369153 0x57c09180d4915b))) (q (q (w 0xbcc18a48b181da 0x289a45cc0fd116b 0x22f6446832f0256 0x1caa462c20b0aed) (w 0x2636004800f0026 0x26d603783fb0891 0x1d1a4dcc209062d 0x27364848009001e)) (q (w 0x2b2604b80830189 0x20b2572c07715c9 0x2bf60e781d50ab6 0x190a16ec10105b9) (w 0x1bf2581c5c30b92 0xe961b283a504c6 0x2302582c52d09d1 0x2302583cac915ca)))))))) (q (q (q (q (q (q (q (w 0x1922584c1230252 0x1952585c29d053e 0x1a3c36c4b0d878a 0x842b042cb8596) (w 0x1cb6366872c8db3 0xc62587c3b30ca9 0x8e2588c29d0536 0x1dea589c1d1039e)) (q (w 0x1042bb4b158a9a 0xa7c14d8574962f 0x18c070813e9633 0x2c7624485729637) (w 0x184258bc03f162d 0x150c2ac4b1f8bd2 0x2c8e03782389643 0xcb236cc1e50db1))) (q (q (w 0x17143234b258256 0x1bc2234b278b92 0x2cae1cc83d09653 0xfd258ac63d1629) (w 0x1bc09f4b2d8066 0x298602d8a60965f 0x1c9a598c01f0471 0x2cce0048013001e)) (q (w 0x8f259ac6a10271 0x162252ac13f14aa 0x75c59645898bd2 0x2636450898c965b) (w 0x2cde2e185c70ab1 0x30259cc63b0c91 0xfda59dc0ab0962 0x198c4a64b3d8026)))) (q (q (q (w 0x1b7c3b885d2929b 0x2d062f48582967f 0x1b4a595c3771655 0x160a5a1c2bb0582) (w 0x1d225a2c5ed044a 0x237c0098009001e 0x1c04498864a968f 0x2c1e0d48b069693)) (q (w 0x8ea1d3c6fd074d 0x1602361c3d50d86 0x4ac27746fd8bd2 0x2d265a483d09697) (w 0x2d3634e870507a1 0x25325a7ca65027d 0x29fc11d4b518a16 0xb7c1d6865294ff))) (q (q (w 0xffc2224b538cc6 0x1574520823896ab 0x8e25abc5430416 0x80c2c34b598416) (w 0x224c243857696b7 0x2d7610585430b1e 0x1e224a6c52f1299 0x4f25afc4a9096a)) (q (w 0x2d3c1ea4b61969a 0x2d9637b876496c7 0xf425b3c3c70ca9 0x19dc35f4a119422) (w 0x2c4c520855c8cef 0x2732589c1cf03aa 0x230a4e6c9090026 0x29fc2bb4b698a5e))))) (q (q (q (q (w 0x29fe2c785430416 0x9d25b5c12b12a9 0x2cf25b6c2df05a6 0x302214c4230852) (w 0x248418a4b3d85aa 0x101c22e4b6f8e02 0x1e341eb4b71896e 0x263c20884588f1b)) (q (w 0x1604158822896e7 0x1a745254b758b0e 0x20e0418b708d3b 0x292e03b84c308b5) (w 0x2dc622d802b08a5 0xc625bbc41108a5 0x24c43244b799242 0x2df631b864696f7))) (q (q (w 0xb5413a83bf0ca5 0x17bc1454b7f85c2 0x2e0e2f886529703 0x2e1616a80a90181) (w 0x17c62f883c70ca5 0x1c125c3c0a70175 0x2dfc308475f8ebe 0x2c7620b8b1c96ff)) (q (w 0x15ca5c4c22d04ad 0x179a5c5c48308fe 0x9406045e78ee6 0xb141eb40258186) (w 0x2e3610d83268ee7 0x19142c083bd0b05 0x2e461be8642971f 0x14c24984e50865)))) (q (q (q (w 0x2e4e334863489cb 0x2ca5cac4a70a7d 0x2e5e0cb81950566 0x1e6a5ccc4690a2e) (w 0x124c21b4b9b8e42 0x21c0798158973b 0x19fc3d08648973f 0x2e8e2f48b529743)) (q (w 0x2b5a5d2c5cf0ac9 0x17543094ad78092 0xcac0248154974f 0xac42bf822a9753) (w 0x47c27642b180aa 0x2eb608a81569757 0x18d25d7c073035e 0x1c342014bb18b56))) (q (q (w 0x196c32a44038cde 0x2b9e15a8ae68e1b 0x2ece09081270dfd 0x287a5dac0510455) (w 0x18d2168c38505a2 0x253c2bb43858a06 0x6d616881b4976f 0x1634168c3fb133d)) (q (w 0x2dec3c54bb98a86 0x24744d78a0c9777 0x2ef6153822a941b 0x1e725dfc4bf0c25) (w 0x19225e0c4490e32 0x26742684bc392b2 0x5fc0c38170933b 0x22e410888a8978b)))))) (q (q (q (q (q (w 0x14fa454c319062a 0x2f262788bc7897e 0x2f2e0e881d30625 0x25da5e6c10509b5) (w 0xdbc4c849778686 0xbf21b7c3e907c6 0x2cd4374499185d6 0x1fe25e7c2fd166b)) (q (w 0x199c29d4bd182c6 0x2f5631b872097a7 0x218a5ebc66b0a75 0x13cc4574bd98c4a) (w 0x2f5e0e48bd697b7 0x13424ecc08513b1 0x199c29b4bdd81c6 0x2f8633388ae97bf))) (q (q (w 0x2f8e1f883ef1799 0xbf25ebc4ff17ad 0xadc0cd4be5932e 0x3cc1f542b78cae) (w 0x12fc278853697cf 0x2fae5e688aa97d3 0x27425f6c4c50a79 0x230c31b839d0ef6)) (q (w 0x14e429b819f0cc2 0xdf417583f307e2 0x2c6058819a93a3 0x136a270c51909c1) (w 0x2f525f7c3f107de 0x147c32b4bd585d6 0x241f54bf18bde 0x2fd62568bf38026)))) (q (q (q (w 0x66a5fbc661136d 0x2fe629f84918922 0x2fee1f983ef1189 0x2f9a5fac4b917e9) (w 0xdbc1844be781a2 0x28ec1668afe86df 0x22ec40f836f0712 0x2c629080b086df)) (q (w 0x195a1c4c5230cad 0x2dda298c5ef0a62 0xfb44fa4a3b96e2 0x1a143ac4b7787e6) (w 0x4e25ffc2ff17fb 0x124c2764c01924e 0x7240a94c0389d6 0x136a602c35309fe))) (q (q (w 0x6bc3c84c019802 0x1dec37082fc8f23 0x258e2798962980f 0x5e60aa817902b1) (w 0x218a604c1850ca9 0xf42605c72105d6 0x16944c74c0d96de 0x22ec5fa498f884e)) (q (w 0x197427f89b717eb 0x303e31b8966936f 0xd4c0688ac307d5 0x1e846078891180a) (w 0x61c45584d70cfe 0xfbc285851d0366 0x2742068c4ff07e2 0xd34431818797ea))))) (q (q (q (q (w 0x1c6c22249d189fe 0x2fbc55788a69823 0x1641f588ab173e 0x5e407d80d30232) (w 0xfb41f781b302a6 0x27440c3886317ce 0x22420bcc0d109fe 0x230c068817917ae)) (q (w 0x274455a4179936e 0x18d20c3c58b09fe 0x26de27f83530cd6 0x162c4db81871121) (w 0x34429188c2830f 0x303a068c179030e 0x230c0bcc6371736 0xfcc1f8850b0a46))) (q (q (w 0x34443d418785d6 0x34645788bf17a2 0x27463b1871d1455 0x229c42488b317f6) (w 0xfbc2db85b90b56 0xbac3904bd787da 0x22441a38c0a97cf 0x1d743b0879f181e)) (q (w 0x1e7e31b83f307e2 0xd4443181871121 0x1e7c5fd88490696 0xdbc448479f8a16) (w 0x303c43180d71092 0x1e8417584d117f6 0x19fc39089570ec2 0x22ac26b873b0e7e)))) (q (q (q (w 0x1e7c31a84f30a6a 0xfb41f883ef17ae 0x142c333863707e6 0xbac33f862086df) (w 0x18944558863140e 0xfc41f78ac509e6 0x2ddc424479f87e6 0x1dec448875106a2)) (q (w 0x218c45982eb030e 0x22dc3cf86250c46 0xfcc1f8850b06de 0x128429c436f8c6e) (w 0x137e08284de8f3f 0xfc41f784f317d5 0xfc41f784de97af 0x137c28e88aa89bf))) (q (q (w 0xfc417586210cfe 0x2fae285863707e6 0x71429e4bef97b2 0xfc4175862097f7) (w 0x2f7a605c63707e6 0x302c5ec4c1397ea 0x2fbc6094c158cfe 0x1f5c5e88c1517ae)) (q (w 0x22fc43d88af01a2 0x2bac28d8c0897a3 0x22ac4a18be297af 0xfb41f880e317ae) (w 0x197406887d710f6 0x22fc4578bd11186 0x2f8c071894297a3 0xfb41f884f31156))))))) (q (q (q (q (q (q (w 0x2ddc0f18bfe97af 0x2fbe2dc884897c7 0x21ec4318bd717a1 0x22fc45780d10fae) (w 0x14fa068c8bf0c4a 0x4a45754bd1836e 0x13aa5ffc4f301a2 0x13cc604c4e700a6)) (q (w 0x2ffc461858b06de 0xdbe457887b01a2 0x22ba5ffc4f91811 0xdbc3eb8bff0a3a) (w 0xdf448d436f81a2 0xdf432f889097ff 0x1a14605891b1186 0x38c2688737134a))) (q (q (w 0x3022609c3ed07e2 0x5e45b44c1597b6 0x142c1f983f105d6 0x13b20bccc1517b2) (w 0xd4c0d881570096 0x218a5b4c11d09f2 0x304e31a86251826 0x22cc071858f17c5)) (q (w 0x212443182eb0c46 0x2f6c6098351068e 0x5e44488b690fae 0x5e61b780d110f6) (w 0x2da602884f709d9 0x161c02884f309d9 0x2f6c2764be38862 0x22dc218858700a2)))) (q (q (q (w 0x346068836f02f2 0x14ea0bcc1bf0a75 0x5ec29d436f835a 0x22bc291865d0caa) (w 0x188c56b8b7282f7 0x2f6e00185a50856 0x281c3fc850b06dd 0x218c60588af0cfe)) (q (w 0x5ec4618be10c4a 0x344455887b07de 0x13fc5eb87d681a3 0x5ee3128863115e) (w 0x2f5e1f683f117b9 0x167c5c7c5e9171d 0x2f862f4865297bb 0x346068817b10f5))) (q (q (w 0x1cec4ab8bd717b1 0x302e035813c82f7 0x304e20884a908b9 0x53a60ac4b90a71) (w 0x12cc29c4c17822a 0x34606888be9833 0x1fe40e2838b02e5 0x13445eb80d710c6)) (q (w 0x4e25ebc3ed07e2 0x306e1f683f114a2 0x15025fac00f17e9 0xb3c1164c1d8366) (w 0x2fca60fc25d04b2 0x22ec5fa4bf3801e 0x22ec5f94bf5895a 0x2f965f284d097e7))))) (q (q (q (q (w 0x2fca610ca5305f9 0x16e431a4bf38a2e 0x30963338c1c9847 0x137c39d895717ad) (w 0x2fac461851b1156 0x224443d80d10a16 0x1f5c3338537030e 0x2f6443d88bf184a)) (q (w 0xe7418a4187917e 0x2f462918bd089bf 0x61c068850917e9 0x3442468bf281a3) (w 0x1c6438240d1830e 0x61c25c80d097af 0x1f5c0bd8bcc81a3 0x34427984ff1156))) (q (q (w 0x21ec1f883ef117e 0x5ee1be82fa81a3 0x61e0ed899305f5 0x109c5ba8b690b0d) (w 0x344457487b8b4a 0x2da604e80c481a3 0x293c09d4bd9897a 0x16fe11785be97d7)) (q (w 0x55a5f9c22104b1 0x22fa5fac11b00f6 0x46c5d44c258c46 0x309e0df81529753) (w 0x1c82614c5d70ac9 0xfc42684c2b85f2 0x2ddc5f74c2d87da 0x1fe25bbc58b1166)))) (q (q (q (w 0x30b406b8153037e 0x2fbe27f80d10682 0x2b0402c8445114d 0xfb41f781bf02b2) (w 0x4441f587f901de 0x1c744d28bef0236 0x13fc2c58b770eae 0x30940688341115e)) (q (w 0x13fc55a862510c6 0x2dde45780d10682 0x22fa5f7c09108b9 0x6cc0a94b7796ee) (w 0xac0188154984b 0x30be0258baa985b 0x103a618c50b0a71 0x67c0ab4c338c46))) (q (q (w 0x30de0df814e986b 0x104261cc3c50659 0x30ee2298b7108ee 0x2e02492c0e31249) (w 0x2e063308461095a 0x25a621880a712d1 0x25d261ec09d02e1 0xb3c12d4975859a)) (q (w 0x12c21b4c3f843a 0x3106229845d092a 0x2bdc20c82330889 0xe841d189809887) (w 0x15dc1518214988b 0x12ac57d42158ae6 0x374072867c95f7 0x3c009874e988f)))))) (q (q (q (q (q (w 0xc52624c7e70012 0x247449081051256 0x31361b582749897 0x313e017802704a5) (w 0x95a3c1c78305f9 0x314604081f105b2 0x5ea629c59d12b5 0x8d20bdc1cf03a6)) (q (w 0x203c0368bcb0dda 0xec451087a9102e 0xae41548395036a 0x7441b983e907c6) (w 0x1fb40e78835039a 0x7363338828836b 0x4e23bec4c70ef9 0x17fc2b247a9969a))) (q (q (w 0x1a41638b628bff 0x30c0b680be906b 0x73c0e88b22817f 0x2886312883a82db) (w 0x73c591c3fb0ab9 0xf041924b4d83aa 0x25964b284d896c7 0xc5a62ac069027d)) (q (w 0x285426c4c57820a 0x25a603a8968942b 0x31661ce86f10c91 0x7540e984c70e41) (w 0x74c0e88c5698b7 0x27161d989c498af 0x160c62ec4950865 0x46c03c814e98bf)))) (q (q (q (w 0x28840bd881298c3 0x206c4fd883e98c7 0x204c0e886690cb6 0xe5454b4c659442) (w 0x27ec4f9883f18cf 0x319441489b71036 0x3196510881303a2 0x20c457b89b11699)) (q (w 0x16ac2cf8821105a 0x31a62c581d10b6e 0x2bf2632c83b18ca 0x74c17d863f0c46) (w 0x264c5108813039e 0x316c41d86ef0ea6 0x208262dcc650dde 0x6f431a8501036a))) (q (q (w 0x73440d87ed06a6 0x73c0e982fb02f6 0x1bbc4c98a211026 0x20ec62d858b18ca) (w 0x1fb627f8634836b 0x20a262dcc690c69 0x20ec1a08c5b09fe 0x20ea0dac1b5102e)) (q (w 0x315a0dac1b5039a 0x204c0e7897f12a2 0x315e0da87cb1442 0x162c2c78b8f1061) (w 0x18dc41f863d15fa 0x1b84373877b0eaa 0x204c0ea81d3148a 0x157a57ec82d1442))))) (q (q (q (q (w 0x1dec3aa83010c7e 0x1cdc39787330d0a 0x7540e781d309a2 0x18d2180ca211026) (w 0x2084414866709f6 0x16e419f830107f6 0x188c4168afd101e 0x288440980e3098e)) (q (w 0x315c40b81b50f96 0x13f44be41b59076 0x18fe27e8a848603 0xe5415c837307c1) (w 0x1a145e588ad05f6 0x73c0e986f70d92 0x1d920e9ca211026 0x2440a848ad8d0a))) (q (q (w 0x12362468540950b 0xc7c1ca8319102d 0x2bac31a865501f6 0x20940e884f30a36) (w 0x13e44974afd836a 0x248457e8828971f 0x2884409817b0dc2 0x2d345fe8c6295fb)) (q (w 0x20b42c585b71042 0x196c57e4bcb8c46 0x164c5a64afd9796 0x2efc4e58540969b) (w 0x2d3441084bf1397 0x13cc31a833f101e 0x190c40b85cf1052 0x1d54381879513f6)))) (q (q (q (w 0x1b9c4c986851242 0x20940e8817b0dc2 0xdf4311882d036a 0x18dc5e58a211026) (w 0x5ee0e68afd107e 0x18d40e6c4f31051 0x6d441285b906a2 0x20a60bd881b0cd2)) (q (w 0xfec2c9806f1625 0x13dc41687cb1042 0x209431a862309f2 0x5ec40d8669036a) (w 0x209241fc829101e 0x11620e6c1b5039a 0x15dc1fc80590826 0x20c42c7855d0472))) (q (q (w 0x20b45a6882110f6 0x1b143aa81cd0c46 0x25fc37086e7135e 0xcec1a988170f96) (w 0x7540e781d1107e 0x5ec40d81b5104a 0x28844098829101e 0xd4c0b687ca839b)) (q (w 0x1b242c5817b1036 0x16dc4108b4d0eb2 0x16ac4168829101e 0x2914409416d839a) (w 0x13e455841cf9442 0x74c40b81cf0f96 0x2d343ac868502da 0x16dc2cf882d1042))))))))) (q (q (q (q (q (q (q (q (w 0x20940e6858b0b56 0x5ec40d8669036a 0x2ae20b6c829101e 0x131429f417b898a) (w 0xdcc1f441b5838e 0x5b60b6883a839b 0x15120e7cb770fad 0xfcc37c41d187e6)) (q (w 0x7561f986fa83a7 0x263a1f9c4fd0f01 0x4a44b4454589ee 0x1bee2d18c3e8df3) (w 0x117a3c0c1c31879 0xcf463047cb8b86 0x203e2358b808faf 0x26d23dac0030f69))) (q (q (w 0x306c0e748138b26 0x206e0d08834902f 0x224a410c58f16ad 0x1f43da48258b1e) (w 0x11640188b728f6b 0x216c04787c49053 0x216c03e88c0905b 0x20d62a189f49063)) (q (w 0x20ee54989e50fb5 0x27a241fcc2b09a1 0xa741b280c9162e 0xc5c11b82ff05f6) (w 0x1bdc364868513e6 0x224e0b6820b05d6 0x224c11b827b05f5 0x82c17586c90d0a)))) (q (q (q (w 0xa9433b823684f7 0x2094105858f1632 0x2c5c064867a8cef 0xbfc2ae83170042) (w 0x1afc4c987531242 0xc2c06882eb0d82 0x82c2c781e30a86 0x6417f40c982da)) (q (w 0x344175868504f6 0x1d643f7427b8616 0x32411c823704f6 0x2d7418580d10da6) (w 0x19dc2a1820b0b1e 0x20942e281e305d6 0x132439147ef82da 0x9f43f7816d0c72))) (q (q (w 0x34413d87590ab6 0x20942e28b5d0616 0x15dc11c803d046e 0x9ee2a1820b0b1e) (w 0x2fb2201c16d0805 0x265c18148258cc2 0x25a60d981589127 0x136a398c73115ed)) (q (w 0x10644c7c4cb01fe 0xbfc5fe855c936b 0x14f425f850693cb 0x249c48949e98a76) (w 0xc4a510c13913eb 0x15ca1b2c36506ce 0x15ce2a183678832 0x2cca522c1050275))))) (q (q (q (q (w 0x3fc26c4a9391ea 0x1e410f82589573 0x2c4e2d0845895fb 0x3e6005800301f1) (w 0x135c07f841d13cd 0x14424f3c16d1226 0x241c288c6d10e8a 0x106426d47459186)) (q (w 0x2cce48f8bcc9633 0x66c0ce81a702d1 0x41c179831682d3 0x19bc34980e6833b) (w 0x3ac0a940e782da 0x43c3b446938226 0xcf44e04b4d822a 0x1236246853a96af))) (q (q (w 0x414083810901cd 0x2e0625c853c96ef 0x1dca5e5c3b9152d 0x2dbc1e747738342) (w 0x31325b7c39d05d6 0x5c40b982b30526 0x432159c19712f2 0x43618a8313007e)) (q (w 0x25e628e812309d5 0x10825f6c4271515 0x14344c047138e26 0x1c241e74c1b82da) (w 0x24661768918987b 0x30fe25d84af0011 0x1e1a552c16d1549 0x5b443e478782da)))) (q (q (q (w 0x19be0b6866e90fb 0x19ca000c16d0001 0x5b4264467382da 0x19f60b6867c8993) (w 0x19ea33ac16d0ce9 0x5b4369467b82da 0x1b560b686d48da7 0x1a3a367c16d0d9d)) (q (w 0x5b4348468f82da 0x98e0b682628d23 0x2d0a4c0c16d1301 0x5b41654b4382da) (w 0xe960b683a48597 0x22a216ec16d05b9 0x5b462248a982da 0x1e0e0b68782988b))) (q (q (w 0x184a0b6c16d188d 0x4ac4b14c478942 0x3a407788c0989b 0x19ec35d821698af) (w 0x318633d86d298b7 0x1676110859d0b05 0x318e46c81e3109d 0x1832632c5f50c19)) (q (w 0x1ada148c291050a 0x55a634c1ed0cf6 0x27643c788c100f2 0xb462a182d08f1f) (w 0x1da2635c1051441 0x23ac0098009001e 0x31be33e845e98db 0x2a7a638c415087d)))))) (q (q (q (q (q (w 0x4942754a9f952a 0x31d60f182fe98e7 0x31de12d802904a9 0x31e60e484f50a81) (w 0x31ee14b829502ed 0x28ce2c281d91465 0x31a251fca3f0ab1 0x31a617d82fd003e)) (q (w 0x42a63ec1fd0ac9 0x98c1d3410b8ce6 0x88c2188586874f 0x320614f85e498ff) (w 0xc52641c33f0651 0x222a642c2eb020a 0x1bdc6428c878762 0x23d2644c3950e6e))) (q (q (w 0x13441fd8c8b8c46 0x234462480e31912 0x11ac23284fb09fe 0x13cc46f84c708de) (w 0x2ab4312887311d6 0x2162644c3dd07b2 0x47c5ab4c8d85c6 0x323e025843296af)) (q (w 0x160a648c56511e9 0x78c11e4c938b32 0x160c02a8580992b 0x1c2c2104c978b9a) (w 0xa8c2f24c998e4a 0x322664489049937 0x56264ec6251209 0x8ea64fc157019e)))) (q (q (q (w 0x216410589f30dda 0x162c15c805904a2 0x327c08a84708ddb 0xf6c1ca86ed02ae) (w 0x32744398c8911fa 0xf741ec89050c6a 0x44408d84709943 0x124128822a9947)) (q (w 0x222c65181570656 0x9c448286351942 0x32241ee83db07b2 0x3286077880884a3) (w 0x2412376c6ed02b2 0xec444586ed0c6a 0xf6c1ec839504a2 0x21cc64488fd07ba))) (q (q (w 0x275c17f4251993a 0xf6664382eb0416 0x31b21edc20b13e5 0x11ac232890509fe) (w 0x94612883dd88de 0x21cc0f180e307b1 0xae417188590c4a 0x11ac23782511892)) (q (w 0x241464488fd08ca 0x9442c78c8c84a3 0x24146458c8911fa 0xf66071813a84a3) (w 0x119647a86231209 0x944482865f0ca5 0x78c181446f8b9a 0xa041bc86d28ddb))))) (q (q (q (q (w 0xbec2ad80c90cee 0x1afc4c98753135e 0xbac0f182370d82 0xd1c44588730416) (w 0x150c2e082b90676 0x32642c84650b1e 0xbec1d082810fdd 0x24844c982eb07b6)) (q (w 0x1d4c2ad86bf135e 0x163c2a181e30d82 0xc9c5da83288503 0x159c12882710b83) (w 0x8de140823684a3 0x78c128888b0416 0x163c15c8c9d10e6 0x11bc484885908ca))) (q (q (w 0x944064890484a3 0xcec50740c985c6 0x16942c182518c6a 0x32447e85cd17b6) (w 0x11be0e5854088cb 0xbac11e89d505f5 0x167c47e467783c6 0x13cc12849d58192)) (q (w 0x325c21988eb0cd6 0x17344ea85830b02 0x32606488fd08d6 0x23ac33584fb08c9) (w 0x19f438940c98192 0x326064890484a3 0x119618b861f1799 0x1362389c0ef029d)))) (q (q (q (w 0x14455949d5820e 0x2ace262860893af 0x172c2e688eb0cce 0x14c02783c8976b) (w 0xfe41fd8c908793 0x2ed44824c878b96 0x9c4064826b05d2 0x6d628e81b49913)) (q (w 0x3226644859f1209 0x322e27984fb0865 0x325c2c08243158a 0x173448285a70b06) (w 0x32264758c8908d6 0x5ca646c1171271 0x19745474c91831a 0x2a3e48285cd11d6))) (q (q (w 0x243264bc8650eb9 0x328e48e8931122a 0x32960ba802d02e5 0x5f40c284711012) (w 0xcac1c88121024e 0x9ac19f8625064e 0x25741e7417d84e6 0x21cc1be891b04e7)) (q (w 0x32445082b90c4a 0x329e33388ea92bb 0x5f4445839d12b9 0x241454789091142) (w 0x5b43e5417d8192 0xbf432182130bc2 0x264c49189f30c92 0x1c0438189211262))))))) (q (q (q (q (q (q (w 0x18dc1ce82eb079e 0x45c195495d86fa 0x25744394ca986aa 0x228415c88bb0c4a) (w 0x222c64488fd0192 0x24140be87e71952 0x8da0beca8f1212 0x8de2c7820b03c6)) (q (w 0x21f245dc62510e5 0xba2484c2ed05de 0x324135817d176a 0xfec41a417d84e2) (w 0x5f60be8904951f 0x2a9e20f8109154d 0x2a3a5dac3c5152d 0x131c43984d70e72))) (q (q (w 0x1ce646f84190c4a 0x142c654c1b70a79 0x21642c584d30e72 0x23d4302860305d2) (w 0x3241358a9b0b56 0x322447e817d04e2 0x6d4174460591d6 0x9ac30188eb09e6)) (q (w 0x237c064817d04e2 0x1d4c54741b58c0a 0xae40f1823d0d82 0x23d42c58c8911fa) (w 0x6d43f3806f0b56 0x22ec0be8a9b10b2 0x42a0bec17d0b72 0x5f4482410b81ba)))) (q (q (q (w 0x124122822a82fb 0x69c31589d6836b 0x9c411682431012 0x24140be8c890616) (w 0x1ce627f88ea8c0b 0x56464f8ca108e1 0x9c464481b507ba 0x90c302888b043e)) (q (w 0x13aa1eec19f02fa 0x13e40ab8a710302 0x9c464481b5023e 0x1814445817d0486) (w 0x1d7c57b4181920a 0x20a41ca88d107a6 0x23f415c815514e2 0x90c13881b50406))) (q (q (w 0x60421b88df07ba 0x23d42358c89043e 0x5f4123837d0c46 0x21cc48286051116) (w 0x45c06488a1193a 0x241431586051116 0x60439c86348303 0x5f41218247120a)) (q (w 0x321c64b8af68303 0x91c1018c8911fa 0x188c47a817d047e 0x38c06488a106fa) (w 0x1f9c64e8873120a 0x13ec47541818302 0x18d4482818111a2 0x5f41238243120a))))) (q (q (q (q (w 0x237c27988ea8303 0x91c48286350302 0x2414653817d0486 0x2a3c52089f88303) (w 0x162c2d58a9b11ea 0x80c64488fd0572 0x60442c890502fa 0x182426288ea82fb)) (q (w 0x32417485cb0b9a 0x5f4135818104e2 0x241445d8905194e 0x172c2e6860a8193) (w 0x1aea0becca70192 0xc0a0c0c2150cf6 0x2eac46f41b583b6 0x104c20c888b0fce))) (q (q (w 0x1c7422188211026 0x78c3e1875700da 0x216425084c5106a 0x2a6c2dc860f07f6) (w 0x162c06485cb0b9a 0x38c432424382fa 0x5f42dc8858848f 0x1d4c54788ba84d7)) (q (w 0x10641fd843f0e2e 0x2a6c135858b11be 0x16ac47a859f11fa 0x173430784a102fa) (w 0x21ca064c0c90b96 0x23ac27986250486 0x23d42cf88fd0192 0x30b2064c17d0b56)))) (q (q (q (w 0x18a40644243822e 0x24ac3cc40c982fa 0xe740828c0f0d02 0x9ae1b983ce82fb) (w 0xbac1ed895105f5 0xf4e0f182fa84e3 0x13421eec04f0869 0xec41f3444387f6)) (q (w 0x11c607e813888d7 0x21922e5c2ed05f5 0x1db22e6c0e307f6 0x15c411c46058d1e) (w 0x77c160823c8c53 0x129639684a483bf 0x7960f284010ab9 0x2ce2315c50d08bd))) (q (q (w 0xa8c36a46818732 0x137627884dc8d1f 0x19d2396c06f0891 0x19f239cc6cf0412) (w 0x190a3afc0ff0206 0xca23ccc63906f2 0x14c21947c38662 0x202619b83e68fcf)) (q (w 0x41401e803b08c9 0x15860f5856088cb 0x20a610b86910d71 0x21661cf83990da5) (w 0x1f62404c3b11011 0x1b422348738122 0x1c4e04287129117 0x27ca450c1090ce9)))))) (q (q (q (q (q (w 0x2a9a118c3cf0462 0x434b48bb8426 0x13c0ca4001821a 0x1a5e0728674821b) (w 0x4ea064c0c91209 0x19f2468c05b0206 0x107c26d48df8212 0x23d63af867d11d7)) (q (w 0x66c02682af0455 0x148c0d68c39078a 0x135c2438b7c809b 0x68403844878a1a) (w 0x115c25f850480e3 0x148c412450588b2 0xf14330865691fb 0x190a32bc5e90a46))) (q (q (w 0xa6c10c49058ba2 0x8e2520c239047a 0x18e43214a9b8086 0x30e61ce8648954f) (w 0x121400e843b0e1d 0x134448984db0276 0x19ec17a443b898e 0x100c20a845e85eb)) (q (w 0xfbc08180ff0ebe 0xdec0f38302990f 0x1c601e80709913 0x27a2482c37f1209) (w 0x89c2c34c978cc2 0xebc0ec8274993b 0x324194832b0752 0x2cc600c8b309943)))) (q (q (q (w 0x329e00c801f0479 0x32ae2e485c70ef5 0xc0a15ec2bd0d9d 0x42a656c1dd06f6) (w 0x8f2085c1cf01ca 0x7743594caf84fa 0x15a359c1e305d6 0x166437e4057814e)) (q (w 0x32ce0df83009963 0x172a15ec2c30579 0x1af410c42c386f2 0x86620a841908be) (w 0x2a6a2e5c4a11115 0xe411c488b807a 0xe644584db007e 0x324a445c1d9064d))) (q (q (w 0x17c2224a9b8bd2 0x41c45a4c938836 0xeb606483ac916b 0xeaa13ac0c904e9) (w 0x32450f43ab8192 0x11d60648474943f 0x2a521c3c0c9070d 0x3242254a958192)) (q (w 0xa2e064828a8897 0x297255bc0c9156d 0x32432c4a5d8192 0x268606489a08cb3) (w 0x2bfa54cc0c91531 0x3244a44aff8192 0x2606480089293 0x4a007c0c9001d))))) (q (q (q (q (w 0x3245a940138192 0x2db60648b6c96a7 0x2e8a5bfc0c916fd 0x3244ff4ba38192) (w 0x10a6064842893ff 0x30fa4bac0c912e9 0x3241594c3f8192 0x2a7e0648a9e8567)) (q (w 0x2002064c0c91465 0x1dd2519c1bd0392 0x49c1924cb58012 0x32e61cd86d2996f) (w 0x31162428c450a21 0x1d2a65dc3a31835 0x273265ec0090026 0x1d32253c4b3094e))) (q (q (w 0x32fe0048013001e 0x25de1c581c512ed 0x136a2c4c5a30b11 0x120421f4cc18826) (w 0x1d0457f4cc3890a 0xeb2662c66d05c6 0xb8c1f383e9071a 0x2442dd8aa8875b)) (q (w 0x6ac0dc8800998f 0x4c0078cb49993 0x16bc0f98c28996b 0x185458e85109853) (w 0x2400986fe9997 0xf8c1d48974999b 0x17c44a4497587d2 0x333e2a1855a8be3)))) (q (q (q (w 0x1f4a668c3c704e9 0x852669c85f01c6 0x13f45424215962e 0x31a413c83ce950b) (w 0xdec3694c6985f6 0x6fc31f4cd586ea 0x1f7c071886a8c7f 0x21ce27e887299af)) (q (w 0x331a66cc41b09b5 0x150c2ae4cc789fa 0xade1e382b699b7 0x33621e3ca490f91) (w 0x6cc4004cd98212 0x16ec5df4cdd834e 0x1fd45e687c899bf 0xb942dd825a99c3))) (q (q (w 0x26841c3898899c7 0x6b41e343c38786 0xeb633283ac9313 0x1da24c5c11b1315) (w 0x9d24d0c0e901de 0x27b2672c2cf05b6 0x6fc3fb4ce7867a 0xeec13a4ce98392)) (q (w 0x12543284ceb8782 0xaca328c4370926 0x13f449c4ced82be 0x33be20086749273) (w 0x33c61bd81e705f5 0x168c2f482db0c15 0x33360078ccc8bd3 0x9d265ec00f1979)))))))) (q (q (q (q (q (q (q (w 0xa8410b43a98752 0x25de336897699e7 0x33b260bc079182d 0xb5c1d54ced821e) (w 0xea61d783a899eb 0x31ba1d7c5cf147d 0x33ac5c64cf787fa 0x2e3648781fb070e)) (q (w 0x33e609081270ed1 0x33ee06d80e10cf9 0x33f626883fb0875 0x33b267fc1210e9d) (w 0x24449c4d018022 0x35c66e814e9273 0x341613f82fa9a07 0x32063248c81079d))) (q (q (w 0x27fa683c4ad0a79 0x28b413a4d098cda 0x2c2c1e74d0b99d6 0x57c67581969a1b) (w 0xb8c50f4d0f9852 0x6b43fb4d118cda 0x34260d68d089a27 0x134406e80e518dd)) (q (w 0x3740728c609a2b 0x106455784d69a2f 0x321e64384d69a33 0x2a5231fc0f10c7d) (w 0x25d64ba8ab7059a 0x346e0428a7b1181 0x45c0a9814f09fe 0x202a3ebc1bf0fae)))) (q (q (q (w 0x45c6124d1d89fe 0x20f268ecd1d184b 0x347268fc8150c4a 0x189443547d78fae) (w 0x1f5e3eb8d2191da 0x348e09381211181 0x7bc692cceb0651 0x348c57983870612)) (q (w 0x5c2693cb8d0c4a 0xc9c6758185013e 0x61609381210eea 0x34a658c894f15ed) (w 0x34b65558d2b90ce 0x21b2697caab10cd 0x88443786231a5a 0x131c07d81850406))) (q (q (w 0x61643a81ad1a3e 0x21bc3118d2910d9 0x34c43af862a9a63 0x3844318875098e) (w 0x270419582031a5e 0x21d43eb87d1030a 0x347c28581ad1a4e 0x317c2c34d2f81ae)) (q (w 0x1c5c2224c5f8b4e 0x34ce312880a9a63 0x35c3eb8d2f078e 0x197458647d79a42) (w 0x6b4693887510ee 0x34c1b84b0d9a3e 0x243c0f788c104ea 0x86c10f83870612))))) (q (q (q (q (w 0x242c1e187c3064e 0xf0e4a78b1886e3 0x54a3e1c4fb12a5 0xdc2697c1bf09fe) (w 0x1c3443a43718c4a 0x347c1b88877078a 0x27b41e3470d8a16 0x1c3469989ed90ee)) (q (w 0x349a386c0d70fae 0xe1c64847d7835a 0x1f5c6918ae90652 0x23b468f81ad171a) (w 0x189440580d70faf 0x1cf43fd84d695d3 0xe54488879d1556 0x131c0c289c10652))) (q (q (w 0x2ba443a870d01ae 0x3472386cae910d6 0x1c3443583c701ae 0x101c22a470d95d2) (w 0xdc469944558966 0x148c586437181ae 0x21ba574c87701ae 0x2ba44354b0d97ba)) (q (w 0x27b468f870d06e2 0xdc668f870d06e2 0x1c360d5866b12e9 0x348c195497590d6) (w 0x3b407a88c1043e 0x339462747d78fae 0x18943eb880a93db 0x2ba64a28cc48faf)))) (q (q (q (w 0xa3414385b904a9 0x21d4191836b0722 0x131c696886a8723 0x298c101822110de) (w 0xc2c311886d0722 0xe4607d83cb10ea 0xe420c2c18510d5 0x34ac43643918fae)) (q (w 0x6125c6c5b30b7a 0x27b407b41858fae 0xc2c53181170776 0x61443a80cf102a) (w 0x2b3c67249ed8fae 0xbc5c6825d102a 0xc8c3ba886f004e 0x27b4101821f0442))) (q (q (w 0x3ec1c88185019e 0xcac3eb8875098e 0x21b43988aa0805f 0x219c555886a830b) (w 0x21d431181850647 0x884101837110de 0x1f5c3f987d7005e 0x218440a8974805f)) (q (w 0x1f5c43a802f0fe6 0xcfc1988874805f 0x23fa017c02f030b 0x94c101821d1a52) (w 0x243c0428387059e 0x43c08a88c103ea 0x14e2198c0fb107a 0xe4629d83718c02)))))) (q (q (q (q (q (w 0x1fa4283817d0a16 0x131c26981ad0662 0xb3c12a460191a6 0xc1641e8305070e) (w 0x9640678047025d 0x17ac3f340cf8612 0x1df447f85870b06 0x134c18280cf03b6)) (q (w 0x33ea398c8d301f6 0x18ac33f84d119b2 0x131c37786f512ae 0xc6410187308faf) (w 0x18043f4817d0fae 0x234c1fd880b0662 0xe7407d80d1098e 0x20c412d4601911a))) (q (q (w 0x584069873199ca 0x338a3f3c83d045e 0x1f9c0b94975811e 0xc1448780cf060e) (w 0x662067c63f035a 0x160411682af055a 0x136c32484130bbe 0x1bdc069867f0f46)) (q (w 0x14418c812f0dea 0x142c2dd80cf0406 0x18fc0d687e902fa 0x3ec31b84d3098e) (w 0x202c300888d073a 0x43c08a88c0819f 0x33c57488a281a7 0x6845b040cf907a)))) (q (q (q (w 0xb3c12d8059105a 0x20f41178373070e 0xbc06788ec860b 0x18062f68582819f) (w 0x3c460b8d1b029d 0x247466085848fcf 0x157447f87510bda 0xdc412a81db0efa)) (q (w 0xb3c1fd84c70a76 0x13421b8c83d070e 0x96406b805917d6 0x247466049ed8612) (w 0x157447f87510b0e 0x131c4f681db0efa 0x80c1b8839107f6 0x1f5c18a83190c3a))) (q (q (w 0x141c082817d0a16 0x234c1fd87e70fd2 0xdc60d6839d09a6 0xc1415782ad0335) (w 0x1cc2157c83d070e 0x20f4117816102be 0x9640768830860b 0xe46487822f0612)) (q (w 0xc1e0d6830702e5 0xabc1c8890f060a 0x1fa4082817d0a16 0x22341ce81ad0c7e) (w 0xbcc67784d0860b 0x150c20f872119f6 0xc221c8c957098e 0x2304076815f060e))))) (q (q (q (q (w 0x136c1c888ff0446 0x1bd4315867f0e4a 0xc1410183190dde 0x14342dd82af121e) (w 0x1fa4082817d0a16 0x131c0d683710c7e 0x22341ce863701a2 0x202c067802f11da)) (q (w 0x228c4bb88ec819f 0x234a067c80b019e 0x198429d42af8662 0x148c1578507060b) (w 0x242c26984c7035a 0x6b42918c96855f 0xabc198c63f060f 0xabe067890b09a6))) (q (q (w 0xc121b8c1bf0fcd 0x134c28381ad0a46 0x15021b8c90b06e2 0xcc44854391898a) (w 0x2b4460433189a6 0x18fe0cb819b02be 0x33c157833106e1 0xabe5db8bcc819f)) (q (w 0x23b2198c0ed14f5 0x1e22067c80b019e 0x19fc21d43718a42 0x1bbc37a89570d42) (w 0x53c04288c08e63 0x189c47b47e7982e 0x43c3a540cf819e 0x25de2dc8ab4921f)))) (q (q (q (w 0x7c5bb49ed89fe 0x2474268855d1632 0x1c5c38a89570ea6 0x131c2a18419087e) (w 0x2ad62308c1294c7 0x18940674ae9886e 0x2d861018258819f 0x15cc21f85df1451)) (q (w 0x10c1284a298832 0x1bdc48e8319179a 0x94608287590ea2 0x4e409d80711799) (w 0x1c608286a10cfe 0xc6e20f82130635 0x18ec1788b9b1671 0x1c437a88b89673))) (q (q (w 0x27b44354b778cfa 0x2e3606787d110ea 0xe740be87d70631 0xb8c4304b9b820a) (w 0x96412e82031736 0x96c15583c8976f 0x6b462f85870b06 0x5f43f982030a16)) (q (w 0x34426983cb1736 0xf2642f887710ce 0x6e457f828d07d1 0x317c00182009827) (w 0x304c11f8c17850a 0x21bc1e488610cd6 0x134c5db81db0efa 0x21b4433881501a2))))))) (q (q (q (q (q (q (w 0x217c43b8105145e 0x28fc2e88c1a8793 0x219c43787fb0422 0x2edc56b8c5e976f) (w 0x1f5c18a861d05e2 0xe745cd817d0406 0x4142dc80d109a6 0x21d4433802f10be)) (q (w 0x2abc58c47d780b2 0x2ede433886f0ff6 0x2b5c62f8245143d 0x21843358bb70fe6) (w 0x21dc1e480590fae 0x4142dc881509a6 0x28bc017885f171a 0x131c067887510da))) (q (q (w 0x34a40ed8b60848b 0x96a1e4c4c70efa 0x2c323ebc259182e 0x2e3408285b90792) (w 0x219c436802f10be 0x33c43a886b048a 0x1645ee8bb68793 0x2e3408282450792)) (q (w 0x21d4517802f10be 0x188c067886b098e 0x21d2122c0cf10ea 0x21ac06782451556) (w 0x1e7c53140cf819e 0x134c469850707f6 0x134400d8bea848b 0x33ec5bb8401133e)))) (q (q (q (w 0x150c392845f0d12 0xf2626381050636 0x202c0d682450872 0x41441c850d0a16) (w 0x228c06887e9073a 0x223411783490686 0x916067834b005e 0x58c21980530219)) (q (w 0x17ec25c87890b0a 0x43629c81ad095a 0x6b429d8b9b0406 0x234c28383fb1016) (w 0xe7441c850b09a6 0x15823cfc7e9020a 0x2de22b0c37f0c82 0x32042f28701041e))) (q (q (w 0x2f322f2c39d0c92 0x1bdc39e83190086 0x15842f287a30f3a 0x36c0708cfb04a2) (w 0xe7441c850d098e 0x1082128c637020a 0x247409d8bcd08ca 0x1cdc39786f70d46)) (q (w 0x1434263825109a2 0x946082839d1072 0x1e8418c8c9b0c91 0x100426780710dea) (w 0x1ad4385877704a2 0x1c9422f86df0d12 0x20e428684c70c6e 0x1fa4038c105073a))))) (q (q (q (q (w 0x23fc2d1879f0872 0xd0c451888d048a 0x33c11783490696 0x23b447b802f01a2) (w 0x22a2122c0cf0696 0x13442ac80e10ba2 0x1cec37b89570ea6 0xf2420e8bcd0e86)) (q (w 0x150c08284c70636 0xc6e183880a84a3 0x242c47685e589a6 0x1e223bbc34b0d13) (w 0x9143bb479f82c6 0x916067822f0692 0x1dde20a8b331985 0x22a609d801d09a1))) (q (q (w 0x91234ec69d0279 0x106c55742458c4e 0x2abc5e64a6399b2 0x33ec22f8415155f) (w 0x2d862638b3394c6 0x1c043a8856107a1 0x117c35b87771896 0x4dc02e8cfb0cf6)) (q (w 0x38406d84c716c2 0x5f443b4561899e 0x130429c850b0a46 0x2d860cf81a10f5e) (w 0x219c5bbc4fb126d 0x142c43a886b0ac2 0xd44430886b0cce 0x217c1a487d110ea)))) (q (q (q (w 0x8bc01780d1019e 0xec62d4b79848a 0xf5409e83191622 0x1d0c38086990dee) (w 0x2d845bc89131896 0x1584433825109f6 0x34406d80e1099e 0x8bc1a487d1020a)) (q (w 0xd44430802f10be 0x91443580cf10ea 0x1ddc0328c6e84a3 0x312c45c813b19b2) (w 0x1cbc37b86a3123a 0x131c1fd8aa10e6e 0x14422b0c86d020a 0x31ac24283c900e2))) (q (q (w 0x219c27d8b6114b2 0x1f4406882510ac2 0xbc42f822f0692 0x33c43a835110c2) (w 0x1c6122886d10d6 0xe7443b865d152d 0xbc42f8071072a 0x33c43a835110c2)) (q (w 0x111a017c24510d6 0x188c01740718e36 0x282a017c24510ea 0x1cfc33f87610f42) (w 0x107428685e109ae 0x91607588c0819f 0x1592128cad911fd 0x254a1e4c5d5080a)))))) (q (q (q (q (q (w 0xab430045618a02 0x18060e28a9507ce 0x1df439d8957107d 0x150c1fd84c71632) (w 0x134417c855c8eef 0x15764ab87530e42 0x117c0ed816d05a1 0x2e2c1018253107f)) (q (w 0x10fc57b8b1700b2 0x157438b875d088a 0xfec20c85430eee 0x168c30188d311fe) (w 0x22fc01784c70b76 0x80c41f82588c07 0x2bdc58b80591716 0x1c5c3ae8445087e))) (q (q (w 0x150c3bb84190aba 0x20fe1fd802f098e 0x432505c1171381 0x43639d89130a16) (w 0x282c3f48507048e 0x282e0d684d30442 0x255c33f8cd91a29 0x20e437786f50a1a)) (q (w 0x2a5e175839d062a 0x22fc2638a0b111a 0x242c469880b06fa 0x7a44cd4a0b8cc2) (w 0x1c9422f867502da 0x303c4ef8a069337 0x266c5b0c50d082a 0x22344cdc1070212)))) (q (q (q (w 0x23fc50580fb1382 0x131c46983fb107e 0x242c31b8603117e 0x1f2a505c02f0cc2) (w 0x244c177850d11ea 0x1cec39781e9162a 0x1574268899f133a 0x38c2a18637098e)) (q (w 0x14140448830962b 0x136c47a8413018e 0x1fa445f822f09a6 0xc0c2ab8b908a0b) (w 0x1cec342892316f3 0x18aa5c6c37d0e86 0x10045c689130a0a 0x1fa40718b1507f2))) (q (q (w 0x18dc01788bf098e 0x56401880d28a0b 0x2440d98cc71272 0x2e6e21c8505127e) (w 0x1d7c5dbc62b13cd 0x1fa4071899f03d2 0x1cec3ae8b171272 0xbc45f84c70aba)) (q (w 0x3ec2a1890b0c6e 0x1d7c5c68bb6962f 0x331c3f480e30206 0x2e6c58b83f90802) (w 0x18dc45f802f098e 0xc41fb4b179216 0x21cc6638159193e 0x10e449f80910366))))) (q (q (q (q (w 0x143401e8c989737 0x1cec09d891309b6 0x21925dbc4c70d36 0x2edc4c9892316f2) (w 0x2e6c3f48b7981c6 0x18dc1be883d117e 0x27044464b9b8872 0x3ec49c87e9020a)) (q (w 0x2c5c47f87b51736 0x242c47b802f05ee 0x23dc3018a0b162f 0x180e330890b0c6e) (w 0x432505c4c7152d 0x8843f485070b9a 0x168c505888d132a 0x134c3bb88ff035a))) (q (q (w 0xdf440583fb117e 0x234c330890b0c6e 0xfec263899a821b 0x282e1cf8d0c9337) (w 0xc0c64481e90f06 0x1c0c3cd87370d0a 0x40c2e684d1152f 0x266c4ca87e901c6)) (q (w 0x131c46983fb021a 0x242c31b837d117e 0x27dc18a410d8cc2 0x21cc175839d0826) (w 0x14145bc4873932a 0x22fc26388730fd2 0x10e431b802f06fa 0x35c5f245058b76)))) (q (q (q (w 0x6fc54282eb07f2 0x2a5a439c995198e 0x23fa4cac4d110ca 0x135c4f3841312b6) (w 0x1d7c22f850d13cf 0x40c4ca8401171a 0x21cc3f4835b01c6 0x131c405850501f6)) (q (w 0xdf445f83cb05ee 0x16ec330890b0c6e 0x23dc301802f021a 0x27640698156821b) (w 0x234c49f8091037e 0x40c02e813a86b7 0x17344ca869b0c07 0x2eda49fc4c707f6))) (q (q (w 0x3212542c865162a 0x25461ce891b12a2 0x21944ca873b11d5 0x10da475c0e3098e) (w 0x2a5e22c845d0916 0x43258ac5df0b09 0x33b43f3410d8cce 0x7cc67547e7907a)) (q (w 0x3bc460898b15fa 0x20f408b87e701d2 0x30925bcc1bf0a66 0x6fc5bc878f01d2) (w 0x2e923c7c5af1016 0x248c1238b9107f2 0x2fcc47f4b7986fa 0x1cec09d8b1900b2)))))))))) (q (q (q (q (w 0x348c0fc8b790d36 0x2e6e07184c701f6 0x1cec34281b516f1 0x6d6071837d0e86) (w 0x33dc25082471469 0x40c285850d0a72 0x28d658c89b509ae 0x270447f8419036a)) (q (w 0x134c46985071736 0x16bc31b837d117e 0x1fa4017880b035a 0x17fc12e4b79898e) (w 0x16bc04481f90812 0x2e6e0d087c48bff 0x2e9615c82e50e6a 0x30a40f9844f1385))) (q (q (w 0x16bc2998af31a16 0x270421b49c3835a 0x1014554845300fa 0x14e428b85210f12) (w 0x12fc2ff8d231386 0x1e3c40581ad16f2 0x20f408684d30b5e 0x106451a45ff95de)) (q (w 0x30c426b478f898e 0x314c2ce84130bf6 0x6d40d6878f11fe 0x131c48586370b5e) (w 0x202c1be88bf021a 0x141c469802f0fd2 0x19842ff833d09a6 0x2240fc8256836b)))) (q (q (q (w 0x3ec1908d23174a 0x16762da833d0fd2 0x87c18e86711181 0xb3c16d8d0a863b) (w 0x113c68788308ce3 0x16d4117831d04ae 0x342a18ec83d0ce2 0x102412b8c290436)) (q (w 0x19c42da831d0112 0x57c460431d907a 0x33ac31f8d0a8813 0x14cc18e81f903e6) (w 0x2aa218ec1ad107a 0x1e2420283c9049a 0xc7429c85170a42 0x16d425f81ad0b3a))) (q (w 0x12ce2598788863b 0x38c405831d0369 0x4342ff833d0fd2 0x74a0dac02f06fa) (w 0x1c8433f87251632 0x20e437786f50a1a 0x18dc17584c7062a 0x31d873a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51509329287318229683920247373133037572),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,85771705958532),(18,7674638256168252850309),(23,761166618121920564),(28,846840451219166216171825692679),(38,77077507516117049029140630),(43,7305658333200229924999),(56,15680200880999730036744),(65,8560262140434175893637),(88,8301967182757513920662),(95,62870636581021727692275848),(100,71939646596761015184359593),(101,18924920855),(102,126033542186047456325828627),(103,38387232159450403762200638),(104,1491011),(105,136349710737540),(115,19949194593122984313012228),(124,98966516703367),(133,1992487063936565420038),(134,636370097266199494948528250945),(178,122060488810643),(180,549711270910478341008260219022),(182,1842008535035191302),(188,9445746397715736273049),(189,9445746394417134305425),(190,4685896380920317272089),(192,487301631484059930168359232224634370834436),(194,101717107875892),(195,1878091758349754418),(206,1396163716931960851),(218,5213193354406794470391280441155649),(230,9445602261634255159357),(231,548888),(232,222108194734179),(233,218259904036963),(234,216060880781411),(239,89464348029149190027550728),(242,13134550210374361489413),(245,10773132750418941878276),(246,10773348923201055662084),(253,828761848849604741),(255,810742502202318980),(256,1026919682631049348),(266,7261830578286269596025549368918039),(267,10847144907794660253702),(268,2150150841619428663998955586379782),(276,819750800968704134),(277,1035923583082487942),(278,1035927981531652230),(280,6491138615640223706682639711019045),(283,38387195256937462955900969),(289,7969880750136470216837),(290,9150400296215131504772),(291,1878038432035807257),(296,1153061708984205414),(305,1806001728584532012),(309,1441255788969967664),(312,31132127521588059002183716),(313,1391648023146627120),(314,102266259734690),(317,59488956659663841706005026728650768388),(320,89767428043307229095829545),(321,128452353101016640017170444),(325,9445804950009255952588),(327,6383316631413488566420),(328,1071984268623061157),(343,2109625644049759195788039638269977),(344,131404995559591),(345,549694344842068487938004664468),(347,9445881505701805949078),(350,14610298719827592028177),(353,169328750534692),(357,32038895664264827462058000),(360,31435871794168189950394388),(366,14647012062339038109700),(378,163425616602537183589726994436),(384,1153045213155164313),(386,1148541614937538720),(387,9408956494008879915160),(397,1148554259522568344),(398,21103644616117831246587456729781805078),(401,1121497474365194292),(408,99516339634323),(420,101715093651496),(423,101715093749800),(429,74961702679695428836073544),(434,1396149423549374502),(435,108202919607636519910301769),(436,126035017979635242799349786),(438,864795044384964763),(439,1153045214564909213),(440,1117016417613070540),(450,633900564306683885593407455384),(451,851279847053607069),(452,1153061708313141438),(456,1153045214161797265),(457,103915929854108),(466,38085074315869460290191404),(467,38085074311363111413989420),(468,869299743725289634),(469,106115691282594),(470,631417429234169230792559165597),(471,586815014419263926450411569160),(478,1121523314164293758),(481,13245226163519336554518),(483,98966516727829),(484,1044961021390299300),(489,11363649245956354228265),(492,1261037034399776776),(493,11437445230550093045801),(494,1035941177416278159),(501,80273342496835),(505,1040455222470844551),(506,887298196832829572),(507,896305396087570564),(513,30225802132297002923376644),(516,1116979029653635204),(518,112163609419908),(519,125357748953220),(520,125358017388676),(528,12027736546106405347334),(532,65894390187793823386845316),(537,963883583378350214),(538,1035941177416278150),(539,1035945575865442438),(541,56831393532348857358355299704114429972),(545,1531279404146696212),(549,8301953676907440742550),(554,68010047270111171421732997),(559,224307486244930),(561,923326993851793540),(562,103374594950219900188172295),(563,932334193106534532),(565,9445602261634725052576),(566,986377388634980484),(567,9445746394416664813713),(568,10330424396850718212115),(570,9445804950009255690412),(579,14094852773211485651023),(582,1153045214162182304),(584,8191295734861366821014),(594,477426095957229584),(595,9371959419221405409406),(601,9150598490336890831049),(612,3911083585280879411204),(622,1013428127618637984),(623,11437553318590417354774),(624,8302007728900203405472),(626,122608969900183),(642,2765598692148632172502353553101138960212041750),(648,567511833540935746),(664,140754602811582),(674,9187518998432538239112),(686,1032478868838883080231222542389),(688,9445854472559773687961),(697,108202919607636520111628361),(698,13208364209916567396390),(702,141304291860606),(708,1148544911861424294),(717,1121523316177813670),(735,9150634525732254580777),(736,8486358059002946240680),(741,99139628415836901037383697),(742,15385039461172331847705),(745,200118431940652),(750,130307430383788),(754,1148554259522060375),(755,1765480330611507246),(756,9445881513402145546409),(760,1153061707238965410),(762,1144045712428351662),(768,42540001956141662468953685534084186269),(769,10330568534578782437383),(770,1643872141999194156),(784,1927607717301207090),(788,732894054785826105828500078600),(789,15053115179580162498626),(808,9445881510102470025350),(811,140203236532407),(812,9445881510652762488994),(823,1751936540138848260),(825,1769950938648330244),(826,1787965337157812228),(827,257522055762161382530610438152),(828,124824616366432827151122451),(829,1823994134176776196),(830,1842008532686258180),(831,3514711),(832,1720444884026400827),(833,1013432525396541492),(834,3547445),(835,139654687866980),(836,136349643423831),(838,3547409),(839,15089936610131060293671),(840,1769972931565568044),(841,65289927187903518518485139),(842,19647332235249081842450464),(843,14647012061239258005510),(846,19647332181193240051105800),(848,3514649),(849,3547417),(850,3219739),(853,3350811),(856,3350817),(857,3456788386828252150479121295447848218536230916),(858,3252517),(862,3350823),(865,257511175503540295367743766536),(866,3481897),(868,3547433),(869,124826092160020613624643610),(870,213862125781058),(871,1783483730447679532),(872,216061149036610),(873,1819512527466643500),(874,1842030525603495980),(875,220459195547714),(876,107598382910851807147368453),(879,222658218803266),(881,136901949841561),(882,3121461),(885,125357747904517),(886,11363649245956354154516),(888,3137847),(891,3547447),(892,1040449722765156487),(893,1040432680737775752),(894,140203303690438),(895,756685010740740136),(900,3547457),(901,3252551),(902,616562148762744675190820847773),(903,32040223919922773024587780),(904,3252585),(905,55616823422432118175875205),(908,3449161),(909,3481929),(910,3514697),(912,1878068121400131634),(913,1945622115810689074),(914,217710416478274),(915,1026900988382969956),(916,900800198816596040),(917,864771401797632064),(918,99135754491495030840434713),(920,770030744659466982855438155796),(922,19647258394216945212899348),(924,17613609726801645310645872814238875652),(926,3449175),(928,9445602261634590810272),(930,139646433222734),(931,1143994578694602878),(932,963850593599782998),(933,819735405523927094),(934,1035908187637710950),(935,684627416702812184),(937,3416421),(938,3481957),(941,257522661737848330074049527816),(943,15089828501747556081668),(944,3481959),(948,123155101302916),(953,11806208974138261053457),(954,810728206269186100),(955,36876037982436770015780886),(956,657604719426961424),(957,1860053722890649650),(958,3800484190580187103254),(959,126034354072493372836585513),(960,8301958157414907936913),(961,51177427936563469212387987540404125700),(962,1153045214161797215),(963,51177427936563469212387987541813526534),(964,136354073264332),(966,1715907196182986784),(968,7969898747490334834833),(971,3137845),(972,208914457518133),(975,1117005970977038491),(980,19647332235236435579551764),(981,9445804950009323200717),(982,756683907134595081),(986,69823878703367138647023751),(993,9445854485755054194857),(997,224307687571522),(1003,338959789750933655956196196517401809174664),(1004,8302007721203017785480),(1011,5030587282699880396413091705962644),(1014,9445854489604955504793),(1015,886396201694690895436865437737),(1021,8486403092793753395252),(1028,9445602261084499419296),(1031,1148545463630962895),(1033,12101519019901194674201),(1035,36835787194388),(1037,2398355975300804935697),(1038,1144039663100477509),(1040,31133566403654604560826376),(1042,1148541614937079953),(1044,262474118076930293647676858374),(1046,1117003217700716560),(1050,107598235332395619655786537),(1052,4685896380920115945494),(1053,900803498021822473),(1055,315812612174563259586177964174525713686594),(1061,1071984270166646953),(1068,14905541226988472623148),(1074,1878038432035807252),(1081,37388614603869990355610979119862874165),(1085,9187518998432269648040),(1086,2150190453584585897409895756611588),(1093,104465954168995),(1097,1535760461839237140),(1104,119989097627488584571437060),(1108,102769025213233672015216645),(1110,2941237),(1112,118209647976595),(1114,1396163717401862163),(1116,1396149973036507155),(1117,108211478896886720403791879),(1118,1117010918041362486),(1120,136349240836228),(1122,108202698242201285109932073),(1128,10330568516986596392967),(1135,123615875086332472095555588),(1141,11602029736067991714915813428663163505436803670038),(1146,8296352310013454361379438493581316),(1150,140202833346705),(1154,1711434935388610605),(1156,2150190453584401461496005454520324),(1158,12618036868861838114889),(1159,6715303976595386040374),(1160,210015244501054),(1161,188022797295638),(1162,1720444882952806462),(1163,28412966809682178847457288),(1164,1387141674538803225),(1165,1387141674270367769),(1166,3383639),(1167,2810185),(1168,3383607),(1169,3416445),(1170,10330568524685056933913),(1171,2810137),(1172,1265563178176757782),(1173,1540282755446104086),(1174,1396149973036736534),(1175,140202229817497),(1176,3383679),(1177,84122774044758),(1178,1013428127551529110),(1179,1153045214564909257),(1180,8301940157860812103830),(1181,13208364209916567396422),(1182,136903761535048),(1183,1416263395516071670401424538936979388843106324),(1184,14563213336),(1185,188571747647508),(1186,16644317248),(1187,2793769),(1188,9445881505701738938530),(1189,192971404853314),(1190,17114521793),(1191,2941271),(1192,38386604799000266578239513),(1193,9445854480807251869865),(1194,140200082071702),(1195,3416405),(1196,3137895),(1197,1044962120432017577),(1198,38387195099316973690331184),(1199,1040450275608436886),(1200,101709120864280),(1201,136904298913942),(1202,115465033918161135642271766),(1203,14093884496543291547703),(1204,8302007711854148878472),(1205,3137857),(1206,7010469897823791005838),(1207,1445688469291827220),(1208,1153058408301666488),(1209,101715295805480),(1210,905324691513983121),(1211,1121520016770400425),(1212,123709555400851),(1213,136903559774294),(1214,1153045214162133152),(1215,1387138925356941337),(1216,3911061060685136248876),(1217,828762948092739719),(1218,136902620020788),(1219,13422362676),(1220,1013408883010633749),(1221,7010591510957722378375),(1222,981897982156210240),(1223,1540278906014343187),(1224,1387141674270367764),(1225,3416373),(1226,1416263395516071658020512988808658353383440390),(1227,2793781),(1228,3025572302003441532948),(1229,21103644618593711325158217279580053527),(1230,32644834507279763241467924),(1231,31435797993681095894532116),(1232,1008892638462648454),(1233,1724914395571945504),(1234,3514709),(1235,963858841211682880),(1236,8560158546095726952584),(1237,88521223381056),(1238,1013428677844189334),(1239,3383655),(1240,2941285),(1241,13171443699621292458022),(1242,12618036865012607426579),(1243,1121523865665151129),(1244,11437229051169969717255),(1245,8191340745016902598798),(1246,1144045712428294318),(1247,9445804950007913750725),(1248,1040432681274646678),(1250,77380661164109754487087264),(1251,101166009729078),(1252,7416460413525734768776),(1253,53174312712632994286025676203571552316),(1254,1144034165945630846),(1255,11437553318590417354790),(1256,108504818881517118028062745),(1257,38385793119740276106379296),(1258,12617996332616565317651),(1259,7969822193993922060423),(1260,65288783422205409042309253),(1261,8560262140434176311432),(1262,4095654622004349780014),(1263,3137879),(1264,1724930340168548422),(1265,38387896201690914952200230),(1266,257522057164172478927826354196),(1267,31242363106165113694897482491408334234587267907588),(1268,77380403053828803430449304),(1269,1387141674270367780),(1270,1121520014622793881),(1271,180875166253076),(1272,11806488200064608370720),(1273,1396149973036736550),(1274,154487692648470),(1275,1400667318371532822),(1276,89464348029142593159110694),(1277,11437553318590417379366),(1278,186923621056532),(1279,77378373727311666691178653),(1280,89464347903039054343880729),(1281,1026930679088717888),(1282,9445602264932790042685),(1283,188022797295686),(1284,19647332235247982129446932),(1285,115464222261428487545389103),(1286,124825649627337670324174870),(1287,833265998501306502),(1288,4501491978483175751712),(1289,4501491978482571673632),(1290,28412966863738020437475350),(1291,10805075984),(1292,7674638264415596716168),(1293,257515709381291302889053274120),(1294,120411020517526),(1295,9445602261634255175837),(1296,3468379716618840883220),(1297,136901278072884),(1298,9445602264933595545757),(1299,106115221610646),(1300,487338852971492297585246746294128803913796),(1301,99135643779503741924089881),(1302,8191210155471317213334),(1303,1026930678283411508),(1304,1026930678417629238),(1305,12953329817),(1307,812120100536059364813488463895),(1308,99135754459968184181399577),(1309,70126110225837986101665990),(1310,2531609),(1311,267426484283635815526437519368),(1312,6004321182859828938078344638955526),(1313,11400659830442998251558),(1314,10330568524683177787400),(1315,1481701871268839432),(1316,98966515687445),(1317,8560262138234951311495),(1318,1720444882952634419),(1319,2793753),(1320,154486887186452),(1321,2810165),(1322,257506036793989633953746812936),(1323,1265559329550417942),(1324,3210048751038095368212),(1325,26297162157928486757777430),(1326,9445602263833815302304),(1327,1950087779065298969),(1328,10330424401798990340103),(1329,257517825333530543611818606599),(1330,2629913),(1331,15348159487672958091272),(1332,9187442420738211446838),(1333,1265540635704983572),(1334,1540278906014556182),(1335,232759024104956945363508576273),(1336,1157562006184059030),(1337,89464237222577360865640456),(1338,62870636653085369849487502),(1339,7674624745369370738828),(1340,89464237222577360865640473),(1341,86321730322579),(1342,12544155305428878786569),(1343,31133566412661804285370376),(1344,1013428677844263110),(1345,113260906021007),(1346,11601851327383811943573354553939789641968741695508),(1347,1540314091527749702),(1348,11806208974137992675345),(1349,1013430327178879174),(1350,1400652473018236948),(1351,107598235332395619991330857),(1352,972895730301067411),(1353,1026940575633997924),(1354,869298643609600157),(1355,574473699433001609407595872390),(1356,77378373745326616365777056),(1357,140203236565158),(1358,102767107283366575499378708),(1359,633893309312739995191453434013),(1360,102767107193236857987432468),(1361,109413756493959),(1362,4685972950910142726188),(1363,208914457526331),(1364,8560302678878136598664),(1365,136904298799288),(1366,1153058409308422328),(1367,2109586025132282222282367259844616),(1368,69521204589656107308613785),(1369,9445804952208547782801),(1370,70126110225837436143992964),(1371,633883637574137181230851162269),(1372,12617996332616565071891),(1373,9445746394417134690464),(1374,1153045214162165920),(1375,9445746396066469306528),(1376,65289410679057909577621637),(1377,7969822190145161576581),(1378,1121523315909525688),(1379,1121523315909263513),(1380,62871559003799854209179781),(1381,101167351193623),(1382,127558852329543),(1383,104466222637213),(1384,1148524020201087142),(1385,846777897163235461),(1386,846779545021554836),(1387,127558852092039),(1388,140754603008222),(1389,9445804948359787126960),(1390,99135754491495030840434705),(1391,9445602261633180622909),(1392,1040432681274491015),(1393,8191210148874247389329),(1394,7674750854956036792455),(1395,131403989049519),(1396,38552277396537348002912304428684984452),(1397,1148541614534877334),(1398,31435096904809707177410568),(1399,141303889010814),(1400,14130498728526183006240),(1402,8301827554674377588872),(1403,13208332683068834390054),(1404,1148524020133961878),(1405,8781650092015966797969),(1406,70124486763719268796407943),(1407,77379554359465331444252834),(1408,210015244632126),(1409,25502244924),(1410,972895730905170070),(1411,74961075566961964667256977),(1412,136353871487108),(1413,1720444884831576111),(1414,1148554806257565748),(1415,1153061707239137463),(1416,1396146124343336982),(1417,8523368650087532626056),(1418,1044962120431878255),(1419,2832532238873611534216757773323723510620282945),(1420,12618036865013211799574),(1421,1261030437799796741),(1422,108202698242201286787850313),(1423,9445881511203122577584),(1424,13134568226422474448964),(1425,13134550210374361751588),(1426,118210252169382),(1427,210015244607582),(1428,99135754491495030974652441),(1429,1441221704109482016),(1430,108312969494662),(1431,10330505466592283009044),(1432,10920940888539839766533),(1433,144297005303195792164361974720168275910664),(1434,1391629878721429524),(1435,1603340298196131908),(1436,38387453497858540018556983),(1437,932341890627543180),(1438,7674633752568625479820),(1439,4021867644609999945772),(1440,140203303690406),(1441,14905446628855839596585),(1442,127558852468911),(1443,981902380337037398),(1444,38387896201692564689485856),(1445,122060220711095),(1446,123155571204228),(1447,1445673074249859080),(1448,17114341471),(1449,1148548759816642722),(1450,99135754586070623149162501),(1451,1040449723704877209),(1452,89464348038150891455676424),(1453,127558852591655),(1454,13208332683068297371689),(1455,136354073288905),(1456,4685864851325416120375),(1457,828762948495523990),(1458,2941239),(1459,140754602934447),(1460,62871706577752443885592712),(1461,140202162454711),(1462,106115355779234),(1463,38385793119740276307787798),(1464,8560262142083443769477),(1465,70126110225834137407783044),(1466,8560329690579020873862),(1467,1153058408905818313),(1469,1860056473280561214),(1470,210015244632158),(1471,77380661366798127675490449),(1472,1153045214564819104),(1473,140754602672303),(1474,936844940499099788),(1475,6493974569610130817159),(1476,4706088535477877643381044008779910),(1477,13208337187768711651407),(1478,103669890492409936739737620),(1479,140204444410009),(1480,1711434935858372661),(1481,1121523865061171384),(1482,77379554490087314904653984),(1483,67102983767830900373586054),(1484,68010157747887788702957702),(1485,1116971876787429401),(1486,1035950524204638342),(1487,65289410679069454651039877),(1488,1544804499364626494),(1489,1148544911525945506),(1490,614071760688358827567580626964),(1491,9445777926760882086064),(1492,7969822202789545279623),(1493,972895730301067417),(1494,7969822190145161461895),(1495,972878684850626695),(1496,1153058409174204600),(1497,824251100920053800),(1498,140754602959031),(1500,3800484187831408033812),(1501,1715941285204705342),(1502,1035925232349929606),(1503,9445795942809799827632),(1504,14130674378808127684616),(1505,1616862093402554430),(1506,1004389038701052044),(1507,9445746397715736633504),(1508,9445746397715669524640),(1509,140754602959041),(1510,12617964804669589348377),(1511,18135842874288826065534996),(1512,9445881507353825247377),(1513,1121520017173315744),(1514,15385156568508015239221),(1515,2695489),(1516,7563957791726800871560),(1517,1121523315305422983),(1518,17114800359),(1519,1121520017173315792),(1520,140754603008190),(1521,9187523510829600923783),(1522,3025572305851933671444),(1523,15385134050509878386741),(1524,1153045214564901065),(1526,8523409192380991725769),(1527,70125667467947571225632921),(1528,1153061707440578750),(1529,70126220762173494038659208),(1530,65289410679070554162667655),(1531,1148541614534819993),(1532,633893310382795283698187239574),(1533,9445746397715199697053),(1534,2924853),(1535,1387144423049437209),(1536,26297162157915840696205332),(1537,118761685901462),(1538,9187491964736656031892),(1539,36875853429412795251048468),(1540,122060287959175),(1541,10330505461644010897425),(1542,19647332235249081641074710),(1543,1720444882952658999),(1544,15680200877151237996552),(1545,77379554359465331444195490),(1546,1013431976446238880),(1548,8302034751047589240992),(1549,314468810017979600957679714348),(1550,1153045214162190489),(1551,574473698252265855907775185030),(1552,1544767661094092820),(1553,1153058408301527209),(1554,8302007711856162185364),(1555,68010047175511386971357332),(1556,125907236135081),(1557,126035018141776923609833493),(1558,7969880750134456926341),(1559,7969961814377993674887),(1561,136902621044868),(1562,7969822186296669437985),(1563,68008866462291280396451976),(1564,14093884496544365289527),(1565,71637415128356456089854150),(1566,1950094376940568624),(1567,1013429776952729733),(1568,591805464962424588981524570308),(1569,59489605699247644798192750719882567717),(1570,32040039420953539599851564),(1571,1153051262549622865),(1572,981897982155882520),(1573,15237433991081979469849),(1574,136904298913975),(1576,8560068465856640852101),(1578,10330361346455935025169),(1579,1116979029519540358),(1580,11474446838077608960055),(1581,252559716987521837668862312452),(1582,1076477972109123718),(1583,75264155630653002701127814),(1584,262463237744553761983627837444),(1585,8412679160296561352741),(1586,628944875140655635248625090734),(1587,140754602958911),(1588,3568538476257635046128936893837132156448686086),(1590,123159933731020),(1591,3911061060682451566596),(1592,99135754523024077261185092),(1593,999917878961954963),(1594,11363649242107862130708),(1595,8560118009301034123397),(1596,9445746393866908999833),(1597,1067448230181314708),(1598,8707908163811694452869),(1599,1044962121572753543),(1601,1121500773102198934),(1602,11437373172956055117849),(1603,56826647002839561467642490930786918404),(1604,11363649248705133256724),(1605,9187491977934352736390),(1606,8302007711856162185352),(1607,963883583378350217),(1609,99135754523020228232028167),(1610,89464348029142593159110664),(1612,32040297706899067997011974),(1614,1044962120432017543),(1615,7969822190145161552008),(1616,869295895434592406),(1617,124826276812127629019258942),(1618,846764701413228677),(1619,10920940892388331790341),(1620,1153045214564843665),(1621,227056332455986),(1622,11363487112520941248532),(1623,89464532510089730620424200),(1624,140203236565190),(1625,1153045213155139737),(1626,981897982156111924),(1627,855785096552431751),(1628,122105418783589787358388268),(1629,2576128491667288891048061804404780),(1630,981897982156128310),(1631,1035947774888738918),(1633,12101532538946816909380),(1636,1581217),(1637,7261414636175578058926856558157890),(1638,981897982156013608),(1639,13134568226422474448932),(1640,1148522920823586978),(1641,819754098428919829),(1642,14905446628856040955950),(1643,123157383151637),(1644,12617964804669790674951),(1645,13134550211474074664996),(1646,1319065),(1647,9445795938959898312873),(1648,103369872894538735306817606),(1650,102266461036706),(1651,140200014848153),(1652,123705863905344),(1653,105015642783906),(1656,11363649248705133297709),(1657,10847144917140509089798),(1658,869299743322611874),(1659,32039412240663882198302726),(1660,123157584470148),(1661,1842008533156143110),(1662,465562775817001835550453265535561078325268),(1663,6752192961143177773080),(1664,8191075030989351846035),(1665,828746454143139861),(1666,11363685274753373192237),(1667,1153045214564835488),(1668,8301904129064732737693),(1669,549700692219197857197966205078),(1672,8301904129063793213597),(1673,123707944345664),(1674,841831266273895720851660513286),(1675,262463237744585288282276012038),(1676,257522661479593917990119702536),(1678,8301863596116518576276),(1679,1335348),(1680,1835060),(1681,136351724003460),(1682,828762948294164630),(1687,75263934134592488791523476),(1688,15348159483824466067464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755665,get4 s2755665 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755665 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x136c48984150a21 0x1a14634459d898e 0x33dc68a45b58e12 0x41c5b085b50e6e) (w 0x131c1ce831d0212 0x2bbc18ec2eb06fa 0x22fc2a3822f11a6 0x5b22dac02f111a)) (q (w 0x1b7c17e81d11176 0x18ac39087610cfe 0x1bcc37a850d1326 0xe7418a88390dde) (w 0xbac1be84c70c6e 0x151c07d8aef03a3 0x6d4017888d117e 0x21cc1ad45ff821a))) (q (q (w 0x74408287e906b7 0xdf445f8547098e 0x10e4017888d1016 0x17fc08681b50b6a) (w 0x1a844d2843a821b 0x6d637086e9123a 0x317a086c10d15dd 0x33ac641443b8442)) (q (w 0x436333810c8b6b 0x1d1a2ffc115121d 0x23b231fc115021e 0x61c12e4671821a) (w 0x2dbc18a82b90dde 0x1da4175839d010a 0x454087888311de 0xdf42dc865b022e)))) (q (q (q (w 0x43407d8355005e 0x260c4d041878ce2 0x23244a0809102aa 0x73c1aa8801107e) (w 0x270431b88e70262 0x16e41aa88e511de 0xbec2a6864282ab 0x1e3e4c989230e42)) (q (w 0x96c048899b1191 0x273c18a82b90406 0x1e3c38186ef079e 0x23bc1758637073a) (w 0xdf4263888311ca 0x554418c131039e 0xd54086802f0b72 0x19c432d81870ce2))) (q (q (w 0x68459a830282ab 0x130c12e87bb03b6 0x136c20984570c0e 0x2a1404483f9171a) (w 0x18dc67c893f1192 0xdf426388ef0b72 0xcfc017810d115e 0x19c432d80fb0ce2)) (q (w 0x21ce5e18574830f 0x33ac13b88bb954a 0xcac1948203072a 0x239c2a18c0705da) (w 0xdf447789c10c6e 0x243e19f882b115e 0x19c426381870cb6 0x14420c3c02f021a))))) (q (q (q (q (w 0x2f341ce8983890a 0x248448e8c851226 0x220c082891b0dc2 0x22bc47287df030e) (w 0x43417b84c719ae 0x4360aa802f06fa 0x106c531803b14b5 0x19c4311810c82ab)) (q (w 0x61e153822c821b 0x19c6476866d1145 0x270e33386691131 0x1342086c10d0ce2) (w 0xe922a7c97f0a9e 0xe9664283170542 0x23fa302c6050ba5 0x168c0ed88f705a2))) (q (q (w 0x339412d82530b5e 0x23044c5821f0776 0x20f40a78d0301d2 0xcf447681bf0e26) (w 0x23040748a7a85a3 0x1c4c46982d100f2 0x202c19e88ed037e 0x23b426381171272)) (q (w 0x1e3c37742d1867a 0xdf426381d1062a 0x7461ce82eb0c6e 0x234a338c99b0639) (w 0x74407d867106b6 0x131c168888d1016 0xbc1be88bf045e 0x18f42ac42d191da)))) (q (q (q (w 0x1d4c2a183fb0eee 0xd6e2638b190e76 0x228c1688ce71215 0xd6c12845598fd2) (w 0x97416d865884a3 0x23dc2d781f9183e 0x34c08a808504a2 0xbc07d883d0a46)) (q (w 0xb4448588ed021a 0x148c29d42519146 0x242c0868251028a 0x228c40581bf05a2) (w 0x25f4469425191da 0x43412887779282 0x23b42ac880b037e 0xefc51642518fd2))) (q (q (w 0x2f9406b87e68f1f 0x103461488f707f6 0x2e0421c84c70e26 0x1e22389c8ed037e) (w 0xacc29e8163095a 0x51c0df8b81107a 0x1e3c13a83050e26 0x23b40df8523056e)) (q (w 0x242c1be810d107a 0x223440582eb05a2 0x1fa401788a30ab2 0x202c0df877704a2) (w 0x9463f4810d11da 0x123428b84b90f11 0x141c168c5410a76 0x15660988439060b)))))) (q (q (q (q (q (w 0x28845d280251735 0x142c07d818f1a46 0x2e3420089e68e27 0x2c5c2828103132a) (w 0x16ec31b88bf0a8e 0x27a4285817d111a 0x134c2ac88d30262 0x242c263880b035a)) (q (w 0x1416017837d01c6 0x33ac125823f0649 0xf242ea8c29177e 0x1c4c28288f7080a) (w 0x14840be8789111a 0x12fc4f4850b0a2e 0x234c098883d0b76 0x242c40581ad0ab2))) (q (q (w 0x134c017837d01c6 0x92e1e0832c847f 0x23b4282c1310bc9 0x94408688ed047e) (w 0x287c405423f9146 0xf2c1178961107a 0x94611f810d05c6 0x145c2908abd0f11)) (q (w 0x141c0dc82d08ab3 0x23b409884d30872 0x1c842a788f68bcb 0x1cec2ea868512ae) (w 0x148448987890e86 0x38c263850b0a2e 0x22344f4810505d6 0xb8c09884d31012)))) (q (q (q (w 0x242c31b880b038a 0x16ec1718bbf0a0a 0x153e25a86128a0b 0x1794469850511d9) (w 0xbc128823f021a 0x8840938c5e847f 0x1f8c282c9c104a3 0x1f843f58637107e)) (q (w 0xcfc26981cf1282 0x1ecc49f87bc8bcb 0x256c2fa471381c6 0x184429084e515ce) (w 0x1dde26282e50a7a 0xe641cf82c51835 0x1ea63d487351442 0x38c38981a1102e))) (q (q (w 0x226c41f889c8fcf 0xdf43f348099122 0x49c3bb843b1012 0x179401784d301f6) (w 0xcfc3e1897709fe 0x8fc2dc810d0c46 0x2d3c1e847778c6e 0x205e0d0806b0fcf)) (q (w 0x14f449cc1910181 0x205c38984c50136 0x16d440482db06fa 0x13fc2f280e31382) (w 0x16e431187c312ee 0xca41ca8637005e 0x8fc086833f0eee 0xcfc3bb832b03b2))))) (q (q (q (q (w 0xbbc33a45b5847e 0x107420f8c070e4a 0x2e3446684db0a86 0x49c542843b0dd6) (w 0x38c26384d301f6 0xdf446588a70c6e 0xbb445d4713805e 0x233413b8543180e)) (q (w 0x80c0ec839519d6 0x1c4c19583291382 0x229c44a88cb06fa 0x38c26386370b6a) (w 0x1f0c4bb84ff0bca 0x16e40868623067e 0x24022dac02f047e 0x26742e78a290a0a))) (q (q (w 0x2f9438b875d0c3a 0x207446a837d048e 0x131c26988a511f2 0x38c311833f0b72) (w 0x200c1be893e8e27 0x18dc07187f70ff2 0x43411f87130c46 0x16d43bbc7fd005e)) (q (w 0x25dc27f85e50e26 0xbc19f86230f86 0x16d611f85b9021a 0x1f4c3ea867103a1) (w 0x1796068802f045e 0x25f2389c35513d9 0x17962f287db1282 0x24fc18e86231109)))) (q (q (q (w 0x18dc068822f06fa 0x32ec489431d81c6 0x24741bc8381190a 0x1cdc3978be50dee) (w 0x38c2638a9d1406 0x8fc311810505d6 0xc7443c802f0872 0x179401780d1047e)) (q (w 0x16d4086823f0e26 0x74608281d0863b 0x21fc3fcc4fb12f9 0x205e06881d11013) (w 0x205c45dc7f91129 0x43401785e5063a 0xc762da823f0e26 0x2f3448984850e89))) (q (q (w 0x41448d86e1123a 0x1fac452888f06fa 0xbc26385b5063a 0x5c218ec23f0e26) (w 0x17c406b81730526 0x31241fd816317ca 0x2e043e6880f0fc2 0x31c422f42938a46)) (q (w 0x128439f816d0e36 0x133c29e859d02aa 0x1bf20aac2eb098e 0x2c6426d87e30826) (w 0x55632281548b3b 0x17a4001802b1711 0x30a40f985d7081a 0xadc3c7894919ca))))))) (q (q (q (q (q (q (w 0x16740aa8c20856f 0x10e414982b701f6 0xbac3e680d10b72 0x1f4c3e48b8106fa) (w 0x1c4c263802f176a 0x556291810d047e 0x5543ed8941178d 0x8fc389810d0faa)) (q (w 0x19620aac31d0a46 0x173c51488870bd2 0x1c5c3ae861d133a 0x221451885cd17ca) (w 0x206421c80e3098e 0x2ed429185b90c46 0x2f941fd81b48527 0xbac08281b59236))) (q (q (w 0x2ed406884c70526 0xbc071810d047e 0xade27d8bc68527 0x24745e689831225) (w 0x41448d859d8dc2 0x131c1be829310fe 0xbc5da80d10c8a 0x43411f8523056e)) (q (w 0x38c26381b48527 0x22720dac10505d6 0x16d644d835b15b2 0x16d42a387310749) (w 0xbac08281b50702 0xadc149889510f2 0x2ed4068815501c6 0x8fc086802f0a46)))) (q (q (q (w 0x1f220aac31d0c8a 0x55411f8713035a 0xcfc3e187768527 0x6b4149823f021a) (w 0x744406431d82aa 0xa4c18e80d10fea 0x1fdc0aa81ad005e 0x2efa18ec155035a)) (q (w 0x28f448d43a59876 0xdf43fa85b5924a 0x67c5da81ad0fee 0xbc0aa831d0526) (w 0xcfc2824155821a 0x28a42e7899c8527 0x169c31a431d8a86 0x10ec56b87d68a0b))) (q (q (w 0x10ee2d3833f0442 0x16722f2c52306dd 0x10ea2cec105098e 0x20fc473443b8c46) (w 0x17a647781cf0c6e 0x10ec2f483c50dc5 0xbdc2698439070a 0x4342dc802f067e)) (q (w 0x253c2ba45e9847e 0x142c2ef82031226 0x1954329832701f6 0x25022bac3c512aa) (w 0xcfc2dc86350bd2 0x188c472810d047e 0xe122f4c155047e 0xcfc26984390b72))))) (q (q (q (q (w 0x194e098810d047e 0x2e3447a862b1255 0x3ec67c88eb002e 0x18dc60382ef121e) (w 0xdf407184c711de 0x15d42a1802f115e 0x15d6086823f067e 0x270467c81f119d5)) (q (w 0x11345f9882b067e 0x239c110895b064e 0x23242de89530aea 0x8fc19f810d0ca6) (w 0x226411f862311ca 0x332a0f8c1550bd2 0x1c5c38a855d135e 0x340c02c84451a32))) (q (q (w 0x150c07d867117ca 0xfec1ad841905d6 0x232444188e706aa 0x34411784c70fbe) (w 0x157611f802f06fa 0x1f7c2b0c3550ac1 0x157611f810d0aba 0x1f7c1aa8bdd1061)) (q (w 0x15742d38547005e 0x188c472455d847e 0x17a631187e08aeb 0x15762ae8575047d) (w 0x220c0e8859d1235 0x554017837d0aba 0x226a0e8c1f101a2 0x74444c41f18c46)))) (q (q (q (w 0x1c4c3f1415582aa 0x18041f441d191ce 0x1f343e482e3038a 0xeb60e283ac8abb) (w 0xd442d389b70ab9 0x167615a84748abb 0xf9c1f4838d152a 0x151c1718a331002)) (q (w 0x1f7c1a886019056 0x7460e885a70aba 0x55c06b805915d9 0x157627f81c9180a) (w 0x15743e68d110f91 0x10641fd8351098e 0x7460e8835b01f6 0x7443ef85b90c01))) (q (q (w 0xd4461141d186a2 0x250411f8155021a 0x554086802f03a2 0x2f7444741d1847e) (w 0x311a2aec88706b7 0x1c3440246018b9e 0x10ee1a8843b1066 0x2a7c1f382650b39)) (q (w 0x2d6c18b459d838a 0x338417581050826 0x1bdc09887f5100a 0x18ae397891d0e6e) (w 0x194e0eb81d904a9 0x134417b843b0c55 0x140c07184c707f6 0x134c1a885b90c6a)))))) (q (q (q (q (q (w 0x167418e81310872 0xb8c31a85030ca6 0x151c1a884d30b72 0x1cbc4d784390262) (w 0xfec26887330e36 0x80218ec0e3098e 0x43418e443b98ee 0xbc0e8823f02aa)) (q (w 0x2b9c25685f483a3 0x1ff218ec60b0c26 0xb8c32988c90b3a 0x96a2cec3510b72) (w 0x1136110895b089a 0xb8c3298a1f1001 0x182e1a887c30b72 0x1672315c19f07d1))) (q (q (w 0x8fc0aa810d0c16 0x1f820e8c1d10a8e 0x8fc31188e50e26 0x1c34401459d83a2) (w 0xf8a305c82f06a2 0xc541b983951992 0xbac0828731036a 0x2394459860b110a)) (q (w 0x43431180e306a2 0x16740e8823f02aa 0x1f0c46541b5805e 0x4340da862311ca) (w 0x74411f815506a2 0x107c20e8c6e821b 0x6b429182b682ab 0x7462098b14836b)))) (q (q (q (w 0x65a11fc0ab0185 0x107c52d459d8f3e 0xbac26f460b8426 0x19c61cb8cb88cb3) (w 0x281237ecceb0659 0xcfc4e0470d872a 0x1dde27f853e8e8b 0x6ac50f8cf507c5)) (q (w 0x1f5e001840c8f3f 0x9ea40bc50112e1 0x1b842008831935e 0x150c14082ff13ca) (w 0x1aca41fc2eb03c6 0x42430546b383c2 0x82420d8a5a8c17 0x124c245853c91d7))) (q (q (w 0x13e0278432921f 0x24fe2cf85ab11e1 0x1d643a886c91061 0xbac2a181e30ab6) (w 0x17e62fc8b528ab7 0x16c628085b10c69 0x267a418cc5d16e9 0xfb467b494f8c3a)) (q (w 0xd1c19d885e92e3 0x262e34283029307 0x265644184fb10fd 0x18424cdca3d0275) (w 0x2b3c5b6499d8bd6 0x2b413a49cf87ca 0x279e03d88c0815b 0x9ea4f6c0510b0d))))) (q (q (q (q (w 0x1d4c362876103ca 0x78c2a186ef0de6 0x159447b4a0585d6 0x27a628589e89453) (w 0x4c004800f0e51 0x2f9c4384a2d895a 0x298e51e8302946b 0xc0a542c52117f1)) (q (w 0x1cec34288650aaa 0x12a44ce45558e86 0x167c2d088d2933b 0x286616a8a18959f) (w 0x5dc0b180a30f11 0x21c4f34aed82e6 0x59e0b3850893cf 0x163c577ca0507b5))) (q (q (w 0x163c6674af3873a 0x2c5e4b58a4c962b 0x2a920e8c20303a1 0x2cd632586470732) (w 0x1f2a1dfc3bf19a1 0x2d3e081850d19f6 0x20fa5a9cceb0335 0x6b42a0483f8b1e)) (q (w 0x2de628b8ccc96b7 0x2e261a0811702ad 0x295603481a114a9 0xe6360873b0071) (w 0x21c03d8a7b0e8d 0x4f25c6c1a702a2 0xbb44c04ba580b6 0x13fc0df8540976f)))) (q (q (q (w 0x92e112824a9787 0xbea371cceb0dc5 0x9cc1814bc783ba 0x2c5e58b8a0897cb) (w 0x24c44c98a4d05f9 0x29361e787010e06 0x23aa5f5c0731181 0x13c45f648eb8212)) (q (w 0x17fe08b85fe97db 0x2bf21e4c5ad0791 0x163c41a4afd867a 0x19963328bca906b) (w 0xada47ec1b711f9 0xfc426442b78cce 0x39e0e780e68993 0x2a3a201c3ed0805))) (q (q (w 0x198c4e24a8f8b26 0x42e071810a938b 0x304a0dac6670369 0xfb438741d783ae) (w 0x2f2e1f78c988e1f 0x552226c5a90899 0x69c159415587de 0x156e2c7855a8567)) (q (w 0x310a59cc3a11671 0x78c13d4bf38b1a 0x86620d821884f7 0x27122b9c58d0ae5) (w 0x3a468049c5866e 0x28162c78a0497f3 0x291210cc3ef0431 0x67c3c24a4580de)))))))) (q (q (q (q (q (q (q (w 0x12a42f986108f0b 0x103620685648be7 0x304e0d0806b027d 0x54a3f6c3550fd9) (w 0x69c08b8bf51342 0x26bc362827a982f 0x30860aa8576983f 0x342a1b8c51706e1)) (q (w 0x912571cceb15c6 0x6cc6128ac317ea 0x91627e8333022e 0x65a5facb650aed) (w 0x2c5c1e84c2982c6 0xabc30e8a5a962f 0x68434e42af820a 0x1dfc360469d80d2))) (q (q (w 0x310e03f81509863 0x14f2623c1ad0a79 0xdc429e44af895e 0x15ac26b4c4f835a) (w 0x7645a0884098a7 0x1bec64780c89683 0x3e2064c26f0bda 0x164c43640f9837e)) (q (w 0x24a409c426f9086 0x1e0a37dc4cb01fe 0x24a6644830303d2 0x260262ec85907a1) (w 0x17b43084c5f8576 0x31ae0ec832a98d3 0x30fc05e4c719a4a 0x9d20c1c1630306)))) (q (q (q (w 0x1c434f42a98552 0x1a7e1fb895a80e3 0x60a146c28d04e9 0xbf20c1c097035a) (w 0x9e41eb495b85da 0x8f213cc37b0606 0xfc426b423d858e 0x106c48b437b87de)) (q (w 0x4dc22443ef80ba 0x245e0818ba487e3 0x302a1f7c10307dd 0xe645a14ba58342) (w 0x4a605c3d707a2 0x132c4ea416582ca 0xe8c10289f293ab 0xcf408889c0987f))) (q (q (w 0x2f605380bc9383 0xf4a4dcc1091371 0xbac1e9427384e6 0x320e37b83da9903) (w 0x323e3f583531149 0x2182648c9af0fdd 0x264264bc353069a 0xbf251ec139147a)) (q (w 0x1a644c9891d1256 0x135a495c1390d36 0xd0c1f04c9b8c36 0x1ac4694cb985c6) (w 0x2cc463a4cbb8f8a 0x2c543ac86c90d0a 0xbac2c781e30ab6 0x1c409f455b8416))))) (q (q (q (q (w 0x298e531813e80e3 0x2fd2223ca47088d 0x291e52d83170c36 0x291a5facbdd1065) (w 0xc0a157c2af0c3e 0x145456c4cc197fa 0x331e1058af6998b 0x28f2665c3b90a61)) (q (w 0x4141574ccf820a 0x3212157c20b0832 0x29ac5224a8d951a 0xabe2c882ae94d7) (w 0x8f2668c2bb07a9 0x16844ce423d80da 0x33461cf8cd0933b 0x237a670c2d504e9))) (q (q (w 0x2f2a1bdc37b13aa 0x10626b84d90082 0x23ea450c1071141 0x179a46fc5c50ae6) (w 0x15cc57b86d10546 0x12ac11f457391be 0x12ae20c8a38847f 0x114a2f3c1050cb1)) (q (w 0xcb2368c45d0096 0x12e462448df824e 0x12a425a800893ab 0x28e60328b548953) (w 0x60255cc4cb1571 0x15e20c0c419136a 0x15e64d78a0d0622 0xd9a1e1c3c30aed)))) (q (q (q (w 0x142c486495992b2 0x160c02a8432941b 0x89c46f4b558b02 0x24744d7818091bf) (w 0x1a441ba82fa8303 0x85c62d86b903d2 0x22d418a810919e2 0xbac37b868513e6)) (q (w 0xecc3318be0842f 0x31260e1853c97c3 0x16a621385a90b0d 0x146c31a831f0ca9) (w 0x187c4cf431f89e6 0x78c2c983fb13ca 0x339631188f299c7 0x160259bc3fb166d))) (q (q (w 0x19b45fd4ce78bd6 0x2374626890297f7 0xcec5134c4d9112 0x313662688e899db) (w 0x2e4a677c5a50b01 0x17d41484b938676 0xa461328461096a 0x2e4239cc2050e71)) (q (w 0x73c6374cf58b9e 0x340601f8c5a99ef 0x124629084910a71 0x326e5c584811935) (w 0x17ac2718aa30865 0x138e2c185870656 0x21ce1d1821110e5 0x25b424d80450165)))))) (q (q (q (q (q (w 0x8a2059c143032e 0x8a62c1858100aa 0x297457f838316d9 0x19fc67e43838e82) (w 0x1d0626386a1134a 0x25b60f083fd1331 0x110a551cc090869 0xfec5904cfd932e)) (q (w 0x343643e823a9643 0x1eb63d6883b1099 0x2e5627885191729 0x31e265ac4b91969) (w 0xddc60d4c798972 0xb840624d0f86fe 0x15454d4d158986 0xce46844a9b9962))) (q (q (w 0x2f1e1c08bc69a33 0x78c4bf86850e3d 0x1d3c37f874b1456 0xfec1a983511726) (w 0x1de40db817a9727 0x38c2e6869b1826 0x1e5e3cb864882f7 0xbac1ce81e305f6)) (q (w 0xd041aa874b0dfe 0x1cac1be817b0e9e 0x18dc3ba87291726 0x1c9c20984270bbe) (w 0x188c2c385830c4a 0x13cc333859f158a 0x2e4e02c8c3482f7 0xd040de866913fd)))) (q (q (q (w 0x2ea407c89d6986b 0xca419582ad0456 0x3e61a084ff0e26 0xf8a4ebc65d1769) (w 0x2a225d4c1c5152a 0x142c5be4a898342 0x1c7451c4d1b8bbe 0x25da10ac2150ec6)) (q (w 0x11cc632476389e6 0xbac5464a3988c2 0x2bf4042869e951b 0x270419e822104b2) (w 0x26a62dc89a895fb 0x219c421826f0e59 0x186c221426f945e 0x7642c3472d99c6))) (q (q (w 0x194a632c827084e 0x196c40b465385c6 0x2ff65fe8b229a4f 0x188c37f8af30e4d) (w 0x3431287750e26 0x271a694c011000e 0x1c008874b0682 0x5ec41549c7801a)) (q (w 0x3400380111066 0x20aa0bdc84103b2 0x4644e3817b1a52 0x3400380110e56) (w 0x9c20bdcb8f1082 0x2d946634271873a 0x1c4c41549c787b6 0x2e3e1ce89c71022))))) (q (q (q (q (w 0x1d2c1a085ff18d5 0x34a600680070022 0x34ae4118aab1055 0xb041ba87610fdd) (w 0xf6c11b82710de6 0x34ac1aa86ff03c6 0x340038011171e 0x1cac4208d29073a)) (q (w 0x18943ba817b104e 0x9c60088007001a 0x1d742b98b1d1219 0x43437f877f0e76) (w 0x1ca42c683fb098e 0x20dc40f837d1a4e 0x44003800d0eea 0xdd632285430ace))) (q (q (w 0x17444f588ad0fdd 0x78c577839706fa 0x343ba855b0b1e 0x1bfc3a58011000e) (w 0x9c41ba83550682 0x18940bd88270e56 0x9c60088007001a 0xdf431b879713d5)) (q (w 0x34ac1aa86ff03c6 0x177c2f584330872 0x34a42c38583073a 0x20cc5fa859f1082) (w 0x5ec39581d904e2 0x3441e86250eea 0x20ba0bdc011000e 0x1f3441e817b0c46)))) (q (q (q (w 0x9c64a5850e82f7 0x10fa1bac5a118c9 0x2287cb8b082e 0x617580dd01ca) (w 0x20aa2b9c0dd0d2d 0x34008874912c6 0x23043e680071266 0x1a5e0038011001a)) (q (w 0x5ea3cbc6231079 0x2302420c5b90ca6 0x19a42d848ad86a6 0x281420c882f1046) (w 0x5ec3e6831714b6 0x16c610584c705d6 0x5ec3e689b71055 0x35c4b68c6e9267))) (q (q (w 0x182c41b881f180a 0x3ec08384c705d6 0x5ec3e686ff0b62 0x4400680070e52) (w 0x24cc2db882b0d2e 0x1f3441e83531082 0x19a461145b182f6 0x10d4277469786a6)) (q (w 0x122e2458434903f 0x20de1a98669102d 0xce413385ff1941 0x34003874b02f6) (w 0xc92420c7cd0022 0x1d2c19c83b10bfe 0x3400380110b62 0x347c0bd87cd03b2))))))) (q (q (q (q (q (q (w 0x2d744d88a8e8673 0x16c438988108b63 0x188c31287270eea 0xce400680070022) (w 0xce641587cd1082 0x20ac19c8aab1045 0x3400380111182 0x340038011115a)) (q (w 0x1cb219cc17b0f9a 0x307c37345b181c6 0x1f0a2ffc2eb0dc2 0x2f32396c66b06a2) (w 0x68462a477594a6 0x22b648784329083 0x2b8a487c4c109b9 0x13cc27349338256))) (q (q (w 0x13d408c89ac9297 0xbac1be8c0c935b 0x36c070867a940b 0x29cc4a385b094a7) (w 0x1bc1ec494780de 0x2914527844287b3 0x330c5034a4f898e 0x144c6044a73882a)) (q (w 0x2c763308ad895df 0x11be33684c508dd 0xcbc57c805115a1 0x3ac079874880a3) (w 0x44408d874895f3 0x2d760788c368237 0x2f25c5c0d90ce5 0x684537407780ee)))) (q (q (q (w 0x131c3ba891a94df 0x16942128a3a971f 0x19402e8180884b 0x29ae1758a6a8303) (w 0x291e1058419148d 0x2d623bbc4ad0eed 0xfc09e4b5980de 0x27b45ba4bf580ba)) (q (w 0x2a062168a8093db 0x1ce2606c54313c9 0x12145e54c1f86f2 0xe9e15083a69847) (w 0x5da5fcc1a717f1 0x2ec21b6c17106da 0x78c6064bb18cce 0x30de28984ea981b))) (q (q (w 0x26ca62ac4ad17bd 0x163c2a188350416 0x26cc1ff85fe9367 0x2c7a1ffc2eb07a6) (w 0xc7c57549b38cc2 0x153e2ec854e863f 0x108e21484230011 0x14ec2a084b90d05)) (q (w 0x2bae0d984ff0853 0x2baa1c4c5df0711 0x203c21a4aeb8cce 0x18bc2738ad91812) (w 0xad615a82748c5f 0x15da137c4a104dd 0x15de2a1859113a2 0x14ea56cc4ad1969))))) (q (q (q (q (w 0x14741b74b1f8a3a 0x71458f4c658fe6 0xd442824c6f8fe6 0x13cc3358c6e8a0b) (w 0x31962798c6498df 0x19ac27d81b90851 0x260c68487f28853 0x10a443382af10be)) (q (w 0x2bac3e888151086 0xbc2c688668853 0x188c43688710e5a 0x31bc434886f0852) (w 0x184414a82b48853 0x1cba15ac36b0c26 0xee4512472d96f6 0x197c1db8b82944b))) (q (q (w 0x2a5432f8a24876f 0xede43a8815076e 0x1ce2512ca9507c9 0xabc5864b7b85e2) (w 0x197c0e287f910ce 0xd44421898310d2 0x21d41db83530fa2 0xede3f9894d10d6)) (q (w 0x11d2556c6691559 0xe3654a838d0bda 0x29745c1c2d31529 0x328650f81ab14bb) (w 0x21ac3f988151a11 0x287c5c183e2996b 0x217c0828839072a 0x21dc3358815196a)))) (q (q (q (w 0x71457587d1076e 0x2e0e43588750fe6 0x20542a3859f0719 0x21d443584290cd6) (w 0x32d643a83df1446 0x16042c18055141d 0x16941378540941f 0xf943118a0f0c66)) (q (w 0x1e845be85df196a 0x1cfc33f83950e36 0x260c08289131072 0x7145c183510676) (w 0x2bac3e8866b0fe6 0x21dc43a886b0852 0x260c684426f876e 0x21ac43a881510be))) (q (q (w 0x21d4637886a8853 0x2abc20d8cfa8c67 0x1fcc22f8429149e 0x21c4431859300de) (w 0x219c575850d0fa2 0xadc517886d098e 0x21a4137850b0372 0x21d41db88770c66)) (q (w 0x34443f9426f90d6 0x2054137884306a2 0x21d4311886b10ea 0xede25a8ba684df) (w 0x19d2214caf11221 0x10ca319c06500ba 0x2fba4c1ccb11536 0x13045e84a9b8b76)))))) (q (q (q (q (q (w 0x19e60ae8678955f 0x2f2578c0a108f5 0x6a44994b8380e6 0x2e9e092832a9267) (w 0x1bf25f7c1b70a71 0x314611085a318a2 0x1c92637c1c30a71 0x1b7c42c4cb18c66)) (q (w 0x24c45be86490a1a 0x2e2a65ac6370dc2 0x11fc64d4b8b81be 0xdac14382a89937) (w 0x1de25b80768553 0x5841968a830325 0x1eb63d6813a896f 0x3272201c40309a1))) (q (q (w 0x277c4b34c9d8856 0xfd45894967940e 0x187c66c49df87ee 0x31262628c489627) (w 0xc5a412c1c31049 0x190a679c31519e6 0x34461bf83cf04fa 0xa9648882a516f9)) (q (w 0x2e260d984ff1711 0xc62449c89309a1 0x27de263810513ee 0x46a665c6631995) (w 0xd444d4411b823e 0x339e2cc8ce69353 0xeda487c1b7121d 0x13dc4af43b78b5a)))) (q (q (q (w 0x12ae2c884aa9a53 0x9ea15ac2a90569 0x6a4571427b85d6 0xe0e336838295c7) (w 0x109251cc4771471 0x16445ac442588c2 0x30362c78c0c96b3 0x2952628c00718a1)) (q (w 0xb1c34e4a55858e 0x32613280c88d3b 0x1eb2523c591148d 0x3944b647ad8262) (w 0x606037818092db 0x18ba000c1cf0001 0x28d4444462f8cba 0x14e251ac5c90b8e))) (q (q (w 0x3312695c4fd19ba 0x145c6234cc58cc2 0x314e6298b7c9a5b 0x117a3b9c37f0ee5) (w 0x4143af82f51956 0x9845c8810301fe 0x1d7c22f85c30b92 0xbd62918b1c84c3)) (q (w 0x127a4dfc9bf0515 0x2eac3a5449f895a 0x12b45494b1d87ee 0x199c1c84bab8972) (w 0x4f40808cfa8723 0x33ec2384d33827e 0x34cc032805d0cfa 0x28c2ec847a80cb))))) (q (q (q (q (w 0x2c092881e88e3 0x44c08e87688017 0x1de04e8076823b 0x3e61a08ac701f1) (w 0x17fc00e801913c9 0x82c14089eb0472 0x207e0f1854305d6 0x13624ffc33b13fd)) (q (w 0x24745e68c85188a 0x308a622c1051242 0xc5c5e684d90416 0x1a64490891d1372) (w 0x34ce1758105098e 0x136410584851931 0x248448e8317179a 0x234417584c7114e))) (q (q (w 0x38c08288cf1a66 0x8cc398819c9933 0x1cbc4bf8c750806 0x4ec0318c990dc2) (w 0xbac0718d3311a2 0x41426388a7119e 0x2f3461184d88807 0x100c4c34c23820a)) (q (w 0x34d62b7810c9933 0xeb641183ad0ff9 0x15bc2b68ba11799 0x18c070813a8adf) (w 0xc3468887389743 0x1ce617982f10c32 0xd1c41181b90705 0x2254426840310ce)))) (q (q (q (w 0x3264426440391a6 0x23543308bb510fe 0x2cf62628b3c9933 0xc6228cc51918a9) (w 0x3441ce83150e72 0x69c61447398616 0xc5456f82fc9a6f 0x13cc18f4adf85d6)) (q (w 0x250c58c431f8cba 0x2a8c2734943898e 0x34e626384429547 0x325233bc5930ced) (w 0x45c6764c958b26 0x31d406f827a9a77 0x1d8436286ef1326 0x1bce18b80df8de6))) (q (q (w 0x131c58c892707b1 0x131c4f784aa924f 0x25c6286897093df 0x338c39b861d14bd) (w 0x16c607181e30b62 0x297e25f81b70a81 0x2aba4a7c94f1331 0x3ec67649998cba)) (q (w 0x266627d8998955f 0x8c2284c1630a11 0x138a118c6f70e12 0x25fa226c221089a) (w 0x1a8c342813b0466 0x38c4898a150e86 0x8ce17584c7020a 0x17fa69ec43316e9))))))))) (q (q (q (q (q (q (q (q (w 0x14a432a4d3f8802 0x16862d084368a53 0x178420b89d11275 0x142c60744178b26) (w 0x21a431288e08cab 0x12fc5fb493b8b62 0xa5c23c85dc93a3 0x219c27d886a852f)) (q (w 0x36c070887c88f3 0x21a243ec5d10aee 0x18d443784f3055e 0x275c42f835717ba) (w 0x199c1378131045e 0x104c2bb4bf790ea 0x146c2798a2f09ce 0x217c10582af10d2))) (q (q (w 0x350643a84390a8e 0x28bc4f7887d147d 0x10e42a3886310e2 0x21f62a1806f0b26) (w 0x167c43789d71a81 0x21f25fbc87517ee 0x35062b384390ff6 0x15dc2e882071301)) (q (w 0x150c0378593147e 0x104c28e894a840f 0x21a45178417040e 0x151c43188711a82) (w 0x2fdc43b88750872 0x105e3338c64840f 0x1b2450081df18bd 0x15de03785930f46)))) (q (q (q (w 0x26043a086c703bd 0x192426a8cfb073e 0x80c2bb8b7d08be 0x164c2c085870bbe) (w 0x106c209863700de 0x77e437886310e2 0x2a8426d80e104c1 0x1c544ab8923123a)) (q (w 0x218c0ef8a2b0e2e 0x131c21c8547145e 0x28ac48f84d683bf 0x131c0ef84150a1a) (w 0x167c517841710d2 0x2fdc43b820710de 0x151c43a826f10c2 0x18dc61c41df8872))) (q (q (w 0x1614103c8770bbe 0x1e6c26d84130b12 0x98613788610e76 0x157c3a186411879) (w 0x10540f5861d09b6 0x97c1cd8b1119e6 0x316c35b86bb08be 0x36c0708a5319f6)) (q (w 0x218c4388a2f1542 0x41413788610872 0x159c42f81eb90da 0x81a1cdc7430dee) (w 0xb9433386111366 0x6843d7886b098a 0x1a8c3d0839b17ea 0x9bc43087430cfe))))) (q (q (q (q (w 0x80c130875312ae 0x7aa103c85f020a 0x18dc61c87a30dee 0x16242c288770bbe) (w 0x81c26d8cd90826 0x255c2b3826f10c2 0x41410182610ea6 0x29b418a41eb90be)) (q (w 0x30e2103c921123a 0x27dc37b856b0f46 0x414263856f0632 0x33ec3a04261873a) (w 0x1b7c3b585970836 0x2f2a1cdc6f508be 0x80c021859b03d6 0x218c209839b0632))) (q (q (w 0x41426385b9045e 0x21bc0be850d073a 0xbc42f863704c2 0x7ae137886110e2) (w 0x117c61c82f10d1d 0x1bdc3d08d11062a 0x1d0c33f87010f16 0x7ac26d820713ee)) (q (w 0x18dc0be839d0a1a 0x218443884c710c6 0x2bac3e8810504de 0xbd443b41eb90be) (w 0x294c454426183d6 0x344436786d30cea 0x1c8417982f1061a 0x255c10982110ad2)))) (q (q (q (w 0xe242bd42139246 0xc6418b83950c3a 0x18646338314861b 0x984437830d0426) (w 0x1c2437b86a30ec2 0x2f343a1873b0e7e 0xbc263866710c6 0x414137886110e2)) (q (w 0x21dc42f8aeb0fa2 0x93c66f421383d6 0x188c25f87d91876 0x10643fd832309f6) (w 0x104c2dc86670ace 0x7ac43b8213161a 0xa4c2c6886e83d7 0x188c3e1832310da))) (q (q (w 0x21c401781eb067e 0x28420f5c66709a6 0x1a7440d8429169e 0xddc31b81a1058e) (w 0xb8467042138732 0x177c5dd8aa684c3 0x98430986110b9e 0xe6410987af098a)) (q (w 0x218c40a836306ee 0x210c3338aeb0fa2 0x9bc430863703d6 0x84c0ef8a228427) (w 0x1f442cf8bdd10ee 0x77e0f5884315d6 0x262434180a51375 0x210405b80fb1492)))))) (q (q (q (q (q (w 0xb1c351868d088e 0x2ca43d7871f0342 0x128426284b915b2 0x10e43fd87d100de) (w 0x311a052c86f0b22 0x2c6c68640b78d06 0x1c2435186c90ee6 0x21dc3a180ff0426)) (q (w 0x142c291890d14de 0x21c40d680b71702 0x10e43fd866710c6 0x294263886f0b22) (w 0x21840d087f3058e 0x210c3e8806f04de 0x21b205bcaeb03d6 0x2e1443e85f50f56))) (q (q (w 0x148443b809d0426 0x29433385230d06 0x21bc05b87af036e 0x9bc43084390ff6) (w 0x7ac42187d10fe6 0x1ebc0db853d15d6 0x9bc43080a5016e 0x7ac4218aeb0cce)) (q (w 0x283429e40b783be 0x27bc38a8989123a 0x131c0528a2f0956 0x1f44333826f10c2) (w 0x10e40f5884315d6 0x2dc2d581df10de 0x12fc5ad87f2814b 0x199c052886708f2)))) (q (q (q (w 0x2de28e8536814b 0x199c0528c6510d1 0x77e2d3884a814b 0xdfc160878d1209) (w 0x84e4b58cd083d7 0x29da052c0a510d5 0xac63e426f8136 0xc360778c428583)) (q (w 0xc8e17384c315c9 0x260a052c0a510e9 0x124116437f9996 0xe6e24b83dc8713) (w 0xda21eec51f1a0d 0x105e31d82f10742 0x2e12214cb131371 0x2a40d4819902d6))) (q (q (w 0x145c2908a9282d7 0x321408287308333 0x2c2c2448980888f 0x24c41e789110c92) (w 0x11e63ca878b0e12 0x192424bc489167d 0x321c48944ab9222 0x258c46c8b3f0a1a)) (q (w 0x219439e802311ee 0x2e44255879b0f3a 0x246417e861f08f2 0x11e647288b311e6) (w 0x244432484971721 0x1b8434289310f2a 0x125c23c8302892f 0x27aa23cc8b311e6))))) (q (q (q (q (w 0x2dea118c6850462 0x121c02042f385e6 0x12ae52e8a1e8083 0x208c1a987fd037a) (w 0x73440f41bd8cd2 0x2eb20e6c2370572 0x20dc0de407b80f6 0x135631280a4837b)) (q (w 0xbac63a8d3f1819 0xb2e03482ca8a3f 0xa322afc10515bd 0x11444e489a9055a) (w 0xf9c1f4836b056a 0xd44171865312a6 0x1bca146c5b70cd2 0xd9416542ad8416))) (q (q (w 0x8e42e1827d187e 0x8dc14080df103e 0xbac0f1858f0ab6 0xf7c1c642378416) (w 0xb2e1c985c0856b 0x27fc54c8be10766 0x25f21b2c6690676 0x1f7c3ed89410cd2)) (q (w 0x239c28f88e486d7 0x21445ee80e30c46 0xa34334897d11de 0x235c5a882328727) (w 0x13ec27b88ef10a2 0xeb21c9c28d0726 0x13cc4638c9906a2 0xd444bb43ad91aa)))) (q (q (q (w 0x232c28f884d08a3 0xeb45ee8623119a 0xe4c46488d501c6 0xe4e0de84d506d6) (w 0x27141d98bdd0595 0x21fc19d89ff1532 0xb2e334882311aa 0xcec1d9888b06c9)) (q (w 0x26544be4365851a 0x19a41b283ad9106 0x223c19d8aaa86cb 0xe4c165836511de) (w 0x2002165c4d505ee 0xcec555882b13fe 0x19a41d643658cd2 0x19a43fc439386ca))) (q (q (w 0x8dc43d88e6875b 0x21441e5862311ca 0xc5c06f8574846f 0x41442882eb0416) (w 0x104c3ba8c7481bf 0x23945ba80e3098e 0x37c473862317b6 0xbac2db823711ae)) (q (w 0x31c33940df90a2 0xc8c56486ad0ed2 0x1eec0d282e70986 0x2494468813b00d2) (w 0x38c69988011742 0x37c27b88d7020a 0xe4c1d688e910a2 0xf2c146836501a2))))))) (q (q (q (q (q (q (w 0xb2c0de84d506d6 0xd4425587fc81bf 0xf2c27988c70806 0x100a11bc8230cd2) (w 0x37c464823708a2 0xa361e581bd06d6 0x8dc1468b1f118d 0x23240de836b0cd2)) (q (w 0x27fc3fe423781be 0x37c411823710fe 0x32ac69940df8cd2 0x1a6417584c7124a) (w 0x332406f4237924a 0xa3617582ac81bf 0x13aa156c5170a11 0x126c0c942cb8a4a))) (q (q (w 0xcbc0524193832e 0xcbe2fa86108647 0x262a16fc2df0a9d 0x168422a436583c6) (w 0xc27e80871552 0xc921b5c40708c2 0x2fa2023c049008e 0x9fc18143938a26)) (q (w 0x2db454a8ad4875b 0x2ef2201c1ab05a6 0xf861f08cb91746 0x302a228c9e116f9) (w 0x190a22accd119aa 0x38c31b83030dca 0x126e44a88d506fa 0x2e42284c40b0011)))) (q (q (q (w 0x125464545138c32 0x14963728b90892b 0x13422b4ca9f0fe9 0x24a22b7ccd31462) (w 0xcec3ea45778c06 0x144c17e457b8682 0x269434287930a27 0x22522c4c37d0e6e)) (q (w 0x13ba2cdc89b0b62 0x200a2d0c42d0a5a 0x253a2e0c7fd0b62 0x1da2301cce30c36) (w 0x1eec52584c316e2 0xc0c4c987031512 0x109c27b8a9106fa 0x167c2d880e31192))) (q (q (w 0x2e4c11c461b83c6 0x1dfc38186c107a2 0xdf42c983fb0406 0x29c446483950656) (w 0x13e408f86351a52 0x167c30d87df0682 0x220c31188e503c6 0x38c4b78a888c37)) (q (w 0xd0460b88008c77 0x19ce1be863b0fbe 0x1eec1be863b1282 0x327a341c8c90986) (w 0x20ac12189df035e 0x1eec046845d011a 0x25041a08673193a 0x1a0c464859f0fbe))))) (q (q (q (q (w 0x220c31188e503c6 0x183415886fc8487 0x31467c82970136 0xac60d4882b1592) (w 0x2b8c1de850b0081 0xb8454385670dfa 0x188c22b84130562 0x131c47488831056)) (q (w 0xe9a020c8c90b3e 0x18dc5f282350506 0x15443cc8b911686 0x1aec3458a41012a) (w 0x4ec07f867b0cde 0x1e54468804100b2 0x247449886c50d42 0x1a1440083f90802))) (q (q (w 0x1eec37086e70dd2 0x38c31d83031126 0x159c263837d0486 0x1a0c11788e9115e) (w 0x23940f1861b11ae 0x117a020c8830c46 0x5b60b68095890e 0x1e6c5ee8c9311de)) (q (w 0x224c3bf87170e76 0x22bc26383fb06fa 0x1042c981e311d2 0x188c472861b11ae) (w 0x1f7c61a88008083 0x10444c80df0b62 0x188c47288831056 0x4ac628869e8083)))) (q (q (q (w 0x1a6c60987bb0df2 0x20ac3ef8cd70b9a 0x16a4464423585ee 0x167c5d38b57046a) (w 0x8d619f837d0442 0x1f7c66b81a10f51 0xdf417b88e9115e 0x77c2fd8a9a8487)) (q (w 0x27042b0893d165a 0x1ed43dd824315fa 0xbdc2cf88c912ea 0xcfc5ee88ef0442) (w 0x8d43a280fb11ae 0x20ac441862311ca 0x9420efc04110a2 0x8d43a281df0872))) (q (q (w 0x104428862311ca 0xb8c22641df9106 0xcfc0ef8899155a 0x220c2cf804110a2) (w 0x12b4145404189aa 0x16040efcc8b08c2 0x2b14333859f0c46 0x90e2e087c8846b)) (q (w 0x2f12141c59b0fa9 0x6b40048b810142 0x90c05240a1855a 0x25943ee42b19556) (w 0x1a8c48e89310276 0x2e4441d87950f16 0x63c2e785f7017e 0x12e45c0847b0a16)))))) (q (q (q (q (q (w 0x35c0168031004e 0x6b405082830012 0x17ac1588d09055a 0x2aac27982350bbe) (w 0x3ec3118ac7158a 0x29431b8003000e 0x1f72016c6670c4a 0xc646c88c70b62)) (q (w 0x2fe333849503bd 0xc0d688ad0b0d 0x167c333802d0642 0x13ec5ad418f8256) (w 0x63c0efc667097e 0x2943118242831f 0x68439a42b18c4a 0xdf43e487a7058e))) (q (q (w 0xd0405283c70fee 0xac427d8a5f0676 0x18940168341031e 0x37a016c0fb0cce) (w 0x8bc3e983570b62 0x139429d418f814a 0x18d40c7814112fa 0x22143128b75017e)) (q (w 0x167c3338623005a 0x1fc2016c22f0006 0x4ac001843303be 0xc842c185870bd6) (w 0xac6016859f067e 0x67c262850b0a79 0x247409c87ad1226 0x34e439b872f0d46)))) (q (q (q (w 0x1f3c426884f01c6 0x2aac279829310a6 0x2941588ac7158a 0x3ec33386230c4a) (w 0xdbc3fa4293805a 0x1c4c09784f30a3a 0x199c0168293108a 0xd6c002c003000a)) (q (w 0x2b1455584e2805b 0x2f7442e833f0442 0xb4002812f8b3e 0x23542d887ea8527) (w 0x20321adc8f90563 0x1fac2d888d503be 0x18940528bdd0682 0x2b1c55582b083bf))) (q (q (w 0xa4c5ee88f903be 0x140168625014a 0xd6c42e40058c46 0x2fe02980be805b) (w 0xd441a3818f1089 0x4342a98892831f 0xd5c0efc37d0b12 0x22240528cd30ade)) (q (w 0x21e451884c7110a 0xac65ad87f48527 0x18943188293097e 0x77a1adc6670c46) (w 0x15bc4f680a519a6 0x2aac05f86251462 0x222443c835b158a 0x167c2638623110a))))) (q (q (q (q (w 0x63c25587f483bf 0x206444081df0372 0x188c44280410cce 0x2f8c091874a83bf) (w 0x1042cf800503be 0x34f4272877683bf 0x14c1fb897d0226 0x13fc563814113da)) (q (w 0x167c40c81df0e26 0x50602080050cce 0x10cc0efc4bf17bd 0x5fc2a0435b80a6) (w 0x199c21984bf06b6 0x16c4394417f80a6 0x109c39386ff0e9e 0x14c2f5817f024a))) (q (q (w 0x188c31885870b06 0x167c31280a5000a 0x14e190833f0682 0x1c9a092c283108d) (w 0x4845d98729128e 0x80c1138aab19fe 0x2fc27982510b0e 0x14c5638ac51556)) (q (w 0x140a08625014a 0x16020859f0c46 0x19243d1836508f1 0x31c4092827706fa) (w 0x18dc194839519da 0x2b8411a85df01c6 0x3e45ee8745005a 0x18940528aab000a)))) (q (q (q (w 0x1e6a029c6230082 0x1f541be86490efe 0x164c1fd87c91a12 0xe5402987e11282) (w 0x1d1401686370652 0x3e45628bdd18d6 0x188c31280a51556 0x1457082350bbe)) (q (w 0x1cb469c40538082 0x1f3c429884d01c6 0x18dc2ef8053109e 0xca40168235072a) (w 0x2aac279874515c2 0x3e43118ac517ba 0x10431280a5000a 0x282c32b802c80a7))) (q (q (w 0x1a142bb82fd0c32 0x1cdc381869b0f36 0x214c4268d390b9a 0x38c42788571092) (w 0x2f7401640bf86fa 0x50631280a50c46 0xe54675827708f1 0x5fe31b837d01c6)) (q (w 0x12e45d581991851 0x18c42a04199835a 0x90c0d6817f0332 0xcec09280bf0282) (w 0x3e4029833f014a 0x188c3338625000a 0x177c559417f8082 0x173c2e88cb50f6e)))))))) (q (q (q (q (q (q (w 0x229c24d83030c76 0x5fc2d881e3119e 0x2fc01881410c8a 0x188c09280e306fa) (w 0x1894052800501f2 0xcec2cf80410cce 0x272a018c053067e 0x1c0c3ca8b910b9e)) (q (w 0x18dc25f89930d0a 0x38c05240bf86fa 0x78c5ad87f0824b 0xdf405f81250606) (w 0x1502092c4bf014a 0x12fc09281419a26 0x49633384fb0b3e 0x188c0928b5b1005))) (q (q (w 0x49633384fb097e 0x4fc3e3819f0721 0x117435080591082 0x224c18183f90dd2) (w 0x78c07184c706fa 0x4bc47c88e3114a 0x12fc27d8bdd024a 0x189405286230062)) (q (w 0xcfc19d859f0082 0x104002896300a6 0x324c0b688928063 0x73c4b187dd098e) (w 0x1cec38b81e30fca 0x15ec1be877f0f36 0x1f8405283fb0b26 0x1407c87cf0c46)))) (q (q (q (w 0x14c19f80410c4a 0xc0c4c48540825f 0x25043ed84bf017e 0xdf45ee87eb025e) (w 0x1f3c3f0857b03c6 0x1407c86230062 0x1043338625014a 0xc6029833f0b3e)) (q (w 0x2d042d881251045 0xc40bd8811105e 0x294029833b067e 0x1042cf86230c4a) (w 0x12fc27d82b08063 0x14e02086670062 0x63c4b182931101 0x10400288850262))) (q (q (w 0x496018862300a6 0x21e41be8a0b0aed 0x18dc052888901a2 0x12b40648568825f) (w 0x15a2064c2e31032 0x32440c86110bda 0x1a14498812f05c6 0x1cdc39787090d46)) (q (w 0x15743b188811a72 0x334c2d88845024a 0x188c4428567014a 0xc4029887f0262) (w 0x1894020859f0cce 0x1e6c01c816c8193 0x164c4a7877f0e76 0x49626381e307f6))))) (q (q (q (q (w 0x32f4097c4b91785 0x1fd44408a81186e 0xdf4029887f024a 0x2f740528879111e) (w 0x13fc31289b7108a 0x221406487d30e26 0x1401880d11112 0x167c31180410cce)) (q (w 0xc61be84d4800b 0xfec2c981e30c05 0x112415c86008083 0x6465386d90042) (w 0x13ec47740198b26 0xd440e2855e8043 0x246c1be88a50cd6 0x1d0440686f50dd2))) (q (q (w 0x13fc3f5810501c6 0x23bc483830b01a2 0x8446a8625014a 0x1412010c8e3000a) (w 0x10f409d40538cd6 0x4140718b8f0d36 0x1fb447c87eb0b9a 0x43400285a70c46)) (q (w 0x22941be890711aa 0x23bc33388ef00a6 0x308c232813a8193 0x1ba4490891d0d42) (w 0x414071891b0dc2 0x1fac092c37d098e 0x14c45286670fda 0x169c48380050ace)))) (q (q (q (w 0x29447780c90872 0x86312802111c6 0x29ac34c81dd1889 0x131c18580d107b2) (w 0x2292064c0e3020a 0x130429f866b024a 0x4ec0cf80690f8e 0x2354699823709f6)) (q (w 0x8cc477850b0192 0x159c3f5810501c6 0x189405288e3120e 0x1a6002802110ba) (w 0x23bc0d986670601 0x104343416d80d2 0x8442e816d11aa 0x2ab20b6c625014a))) (q (q (w 0x2820bfc8a5191e 0x18fc2128ac10c5a 0x188c1568b8d094e 0x5fa050c1bf09fe) (w 0x1417583d306fa 0x1c6c539872482ff 0x5fc37086e7123a 0x23e440e85730b26)) (q (w 0x28446a862311d6 0x35c40688ef09fe 0xbac034813102da 0x8442e8625014a) (w 0xc2c06888e3098e 0x2732010c907000a 0x199c5408abf025e 0x8427c88ef037e)))))) (q (q (q (q (q (w 0x8bc2a3802d101a 0x13cc029402d8d0e 0xe440e1880c80a7 0x173434d8c130f8e) (w 0x1fac45280e306fa 0x1c4c279805311f2 0xb442e88ef0c46 0xb626a88d50042)) (q (w 0x116c03e89790e8d 0x23bc5f684a716e2 0xb421384f70b4a 0x14185887b0042) (w 0x37a010c021005a 0xb3412a402d8872 0xf46114069843a 0x1f65ee8020807b))) (q (q (w 0x19ea050c37d1321 0x33c43388109003e 0xc5c0ce82fb05fa 0x34437b868513e6) (w 0x235a00fc2eb0616 0x2002084c7dd136e 0xb8c31183e9071a 0x194c4db81b10cd2)) (q (w 0xfa2097c5a706a2 0x188c3e481c5071a 0x4bc3ef866b05c6 0x4be2d383510ca6) (w 0x1f740b6c355158d 0x1e6c505821682ff 0x3445f387230e06 0xdf426382eb0616)))) (q (q (q (w 0x27aa0c7c39d0c6e 0x63c2a585490a4a 0x303a0c7c37d0c6e 0x1c945f3850d0f36) (w 0x16543b3871103aa 0x8431b818f831e 0x1f943ea810d05ea 0xc2c068856702da)) (q (w 0x1431280a5045e 0x5b6097817f098e 0x3442b3818f0219 0x14474822f0616) (w 0x2f740108637098e 0x5b446b889909aa 0xfc000412f825e 0x1a1432c89fb05fe))) (q (q (w 0x6175839d0dee 0x3ec32686f10cb1 0xe7427384ed0a16 0x600087a2807f) (w 0x374072829b1a01 0x21941e7865913f6 0x1e8c3cd87090dee 0x177c3ed8c3907f6)) (q (w 0x3442b385830b52 0x5b61ce822f0616 0x278c0cf850b17a5 0x1f840b6820313a6) (w 0xdf431b839d0c46 0x1f7c2d3812f09e6 0x1431280a505d6 0x474275416d80fa))))) (q (q (q (q (w 0x20040cf850b13b2 0xdf431b89d313c6 0xd5417585830406 0x1f41ce84f90b4e) (w 0x4326411d800a 0xfdc08984eb0a16 0x15fc12a8c7703b6 0x4742ef85fd007e)) (q (w 0x31fc03e839d0cce 0x5b41aa84f90c6a 0x169c0028625014a 0xf2c0bd812f09a6) (w 0x1f5402987de8003 0x226201fc001025e 0x41178961158e 0xfc27c8aad007e))) (q (q (w 0x8bc097800112c2 0xfe1a98aac8003 0x2afc55d89d50a81 0x1f7c33587c9038a) (w 0x13cc3ef403f807e 0x200201fc03f09f2 0x20ac33481b10956 0x4763ef811386a6)) (q (w 0x20c42f58abd001d 0xab44e783b50452 0x167c3e481c5056a 0x1418583530f9a) (w 0x10e42a380010cd6 0x47401f8ac501be 0x71431884aa807f 0x18940528041078e)))) (w 0x1f3400087cf0cd6 0x47401f894109fe 0x7f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136904701190168),(2,16711999542),(4,119860593524869),(5,69521425950597087592112275),(7,119860593524871),(9,119860593524883),(10,85771705958532),(12,59157299175716637161263081786882301957),(15,8782545832198088765692615363829798),(16,139654688727166),(18,7674638256168252850309),(22,16711753921),(23,761166618121920564),(24,16710639677),(28,125732122554547016065908743),(30,56826647007789205820087210797483368457),(31,1121523313761099800),(32,454903698095939604),(35,855785096552194183),(38,77077507516117049029140630),(39,963883583378350223),(40,1148524020133961863),(41,9187519003930767401129),(43,7305658333200229924999),(50,123622995561076170835623961),(52,70126220802706440843501732),(56,257515709381291294091886362632),(59,7564070381717485133959),(61,7969898764533436194951),(62,16711999614),(65,8560262140434175893637),(74,1010274537090788463253834580034),(80,1387144423049437204),(82,1474612),(86,837764099563708551),(88,8301967182757513920662),(89,4401753353801517744990785513848969),(91,1153045214162247888),(94,7674566190327542120583),(95,6267898462954479821070139384143925),(100,32039744282049511516610585),(101,18924920855),(102,126033542186047456325828627),(103,38387232159450403762200638),(104,1491011),(105,136349710737540),(111,16711688264),(115,1918569481602930360324),(124,9187491959240909856918),(132,9187523501481603547160),(133,243223518479818758),(134,92915846938711),(137,136904231624857),(141,824242854582845526),(142,136904231624728),(146,262474119146958555059021324313),(160,9445746394416664805440),(170,3911173662221564788740),(178,999912380665405587),(179,122060489056413),(180,549711270910478341008260219022),(181,67103057689934427164221585),(188,9445746397715736273049),(189,12886237208),(190,4685896380920317272089),(192,68623504908040331697814292930874253321),(193,68007870329103000978653317),(194,101717107875892),(195,1035927981732978822),(201,932349587209011350),(218,1148554809278275741),(222,136902150922312),(230,348481215084798843953640241507820399665193),(231,548888),(232,1044962114592628775),(233,218259904036963),(235,9445746381770670342309),(239,1121520017173315785),(242,13134550210374361489413),(245,4501460453284643151904),(246,10773348923201055662084),(248,136902083379264),(253,828761848849604741),(255,810742502202318980),(256,1026919682631049348),(259,15237402456538739040278),(265,14130777953351474946080),(266,3278351118764499923965625211195222884236845061),(268,32039744282058307676782631),(276,8781695141205104771240),(277,1035923583082487942),(278,1035927981531652230),(280,130868618329269356340879401),(286,89464347903048400192700433),(287,7637857366808617689224),(290,9150598480989296959641),(291,1878038432035807257),(293,127005875363990),(304,102266460979345),(305,1806001728584532012),(309,1441255788969967664),(311,7674624745370176069774),(312,477433793075593282),(313,250083535267882063511752671273),(314,102266259734690),(316,96725429056282854917668884),(317,886454532439467932373360123908),(320,89767428043307229095829545),(321,68916151280438042413146153),(325,9445804950009255952588),(326,31133566345106709893292054),(327,6383316631413488566420),(328,76775349870719781553152165),(331,15906668685),(338,210015244501039),(340,105016045478050),(342,15101288605),(343,3800421132487614603289),(345,67101360440841615252308116),(347,1121520017173192864),(350,14610298719827592028177),(352,8707908163810150654085),(353,169328750534692),(357,1148538315999994006),(360,1153057859149955232),(366,14647012062339038109700),(367,9445777913566272692397),(377,262463237633895815541051154436),(378,17114652897),(386,77380403053824404444414104),(387,9408956494008879915160),(390,65287897924442826694860933),(397,1148554259522568344),(398,5192925803409968284175089326809264),(399,9408961001457536655543),(401,106115288719412),(407,633902075463985422179507765422),(408,99516339634323),(412,10939588632),(420,101715093651496),(423,101715093749800),(435,108202919607636519910301769),(436,126035017979635242799349786),(437,8301998716202987495557),(438,58035080944075843199729804),(440,136354543165644),(442,127007083225174),(445,123625283051928447866822660),(447,9408879935014238224577),(449,8301904129064598519968),(450,633900564306683885593407455384),(451,851279847053607069),(452,1035927981531652233),(456,1121520016770203793),(457,1153045214363574473),(461,126457260597391),(466,5192871331630129770736963991158960),(468,869299743725289634),(469,106115691282594),(470,11363685274753373151252),(471,586815014419263926450411569160),(475,1153047412447191216),(479,140200551743650),(481,2109625644049759195789689912344598),(483,98966516727829),(484,125907840344228),(489,11363649245956354228265),(492,10330505473189956755478),(493,11437445230550093045801),(494,1153061707440578720),(496,42540468357468525186272947038147854470),(501,80273342496835),(503,3468379739159299039239),(504,812120100794327292644304298005),(505,1040455222470844551),(506,887298196832829572),(511,255046176163273525740431646761),(513,869292045734486164),(516,1116979029653635204),(518,71335183677949800816607364),(519,125357748953220),(520,125358017388676),(523,15385156547615750807578),(528,12027736546106405347334),(529,8043748802220925706402),(532,103374594950229797806350343),(538,1035941177416278150),(539,1035945575865442438),(541,4706083584322330994628697534021797),(545,1531279404146696212),(547,2150183032291505967082719695544340),(549,8301953676907440742550),(552,4685968442364122513478),(554,1000352270494106844472881258528),(559,224307486244930),(561,923326993851793540),(563,932334193106534532),(565,9445602261634725052576),(566,986377388634980484),(567,123709555220625),(568,936861435589664925),(570,9445804950009255690412),(579,14094852773211485651023),(581,1035942826683719814),(582,1153045214162182304),(584,8302007724501015724182),(587,51344007505301449162552051808363520044),(591,8781663611061588770958),(594,477426095957229584),(596,119860794826885),(597,9445602261633315635357),(599,9445746397715132317841),(601,9150598490336890831049),(603,510088727061914898414886371472),(612,477427195468365828),(618,2039860),(622,1013428127618637984),(623,11437553318590417354774),(624,8302007728900203405472),(642,9445854489054595784873),(644,1031444175261311109),(647,886464203882927368394676707396),(648,567511833540935746),(649,114859316544163674591764500),(652,1121520016770654415),(655,3800484172986658922516),(660,140754602909886),(664,140754602811582),(674,9187518998432538239112),(679,9445777913566272553133),(682,12654939368054990479380),(684,9445849982156903481504),(685,3984960646211910934569),(697,1787965339506745350),(698,16711942244),(700,1022571721747150195295640870967),(702,141304291860606),(708,1535786850923749396),(718,614085362469514625425823998102),(720,127008023109782),(724,1040449724912836774),(728,454903698095939609),(730,3210003715043231006745),(735,9150634525732254580777),(736,8412616103302493708313),(741,99139628415836901037383697),(742,15385039461172331847705),(745,200118431940652),(750,130307430383788),(754,1153061707440652445),(755,93696436884977388666396697),(756,136899399024664),(760,1153061707238965410),(761,9445777914665784180911),(762,1144045712428351662),(764,1148546011037573282),(767,93393320049403090404974596),(770,4021867644608657604652),(773,3800421137435417001991),(784,1927607717301207090),(788,732894054785826105828500078600),(789,9445602263833815416865),(791,5172631011987813830268360060371129),(793,14647043593583743614985),(808,9445881510102470025350),(809,1044941228771451043),(810,1720497661725384759),(812,11437553318590417379350),(818,17114603713),(826,1787965337157812228),(827,250085953045711798476992749576),(828,1022623704745534202779514601491),(829,1823994134176776196),(830,1842008532686258180),(831,3514711),(832,1720444884026400827),(834,3547445),(835,139654687866980),(836,136349643423831),(840,1769972931565568044),(841,65289927187903518518485139),(842,19647332235249081842450464),(843,1121515067424448665),(846,2398355975300804952081),(848,3514649),(849,3547417),(850,3219739),(853,3350811),(856,3350817),(857,421971238626495623837783361260723659489286),(858,3252517),(862,3350823),(865,257511175503540295367743766536),(866,3481897),(868,3547433),(869,124826092160020613624643610),(870,213862125781058),(871,1783483730447679532),(872,8560262142083443753095),(873,1819512527466643500),(874,1842030525603495980),(875,220459195547714),(879,222658218803266),(881,1121496924073246873),(885,125357747904517),(886,11363649245956354154516),(888,3137847),(891,3547447),(893,3468379716618840866835),(900,3547457),(901,3252551),(902,9445602257235134111805),(903,3911160146474947878916),(904,3252585),(905,136904298537113),(908,3449161),(909,3481929),(910,3514697),(912,1878068121400131634),(913,1945622115810689074),(914,217710416478274),(915,1026900988382969956),(916,900800198816596040),(917,864771401797632064),(924,63144820938417884160177541239007264772),(926,3449175),(928,1062184593451138331420399943700),(931,1143994578694602878),(932,963850593599782998),(933,819735405523927094),(934,1035908187637710950),(935,684627416702812184),(937,3416421),(938,3481957),(941,257522661737848330074049527816),(943,15089828501747556081668),(944,3481959),(945,1121520016703291561),(948,123155101302916),(953,1441187617906565137),(956,657604719426961424),(957,1860053722890649650),(958,3800484190580187103254),(959,126034354072493372836585513),(960,8301958157414907936913),(961,51177427936563469212387987540404125700),(962,1153045214161264673),(963,51177427936563469212387987541813526534),(964,136354073264332),(967,9408839379524223475862),(968,7969898747490334834833),(971,1876131),(975,77378373745326615426252957),(982,84632186827337429963423764),(986,69823878703367138647023751),(993,9445854485755054194857),(997,224307687571522),(1003,112163609419911),(1004,8302007721203017785480),(1011,19647332235236435579535368),(1014,9445854489604955381913),(1015,886396201694690895436865437737),(1020,1153058408905646240),(1028,77380439947294956992397366),(1031,1148545463630962895),(1033,12101519019901194674201),(1035,1153058407294894233),(1037,2398355975300804935697),(1038,1144039663100477509),(1039,314468205850280745918492221481),(1040,31133566403654604560826376),(1042,1148541614937055377),(1044,262474118076930293647676858374),(1046,1117003217700716560),(1050,13134545706772720951337),(1052,4685896380920115945494),(1055,38387195256937462955843604),(1056,10330469437794794242065),(1068,14905541226988472623148),(1074,1878038432035807252),(1081,314473646274736963223181254703),(1085,9187518998432269648040),(1097,3025572305851933556756),(1104,14647106643980540108804),(1112,118209647976595),(1114,1396163717401862163),(1116,1396149973036507155),(1117,77380439947300454550536256),(1118,1117010918041362486),(1120,136349240836228),(1122,108202698242201285109932073),(1128,10330568516986596392967),(1135,127006345191559),(1141,26297162171439285639913479),(1146,8296352310013454361379438493581316),(1150,17114603665),(1154,1711434935388610605),(1156,2150190453584401461496005454520324),(1158,12618036868861838114889),(1159,123709488177297),(1160,210015244501054),(1161,188022797295638),(1162,1720444882952806462),(1163,10330568516987066195975),(1165,1387141674270367769),(1166,3383639),(1168,3383607),(1169,3416445),(1171,31133049917337439318515734),(1172,51177428023221085793878941840464576518),(1173,232759023736076107084845989908),(1174,1396149973036736534),(1175,140202229817497),(1176,3383679),(1177,67103315912816914985099409),(1178,1013428127551529110),(1179,1153045214564909257),(1180,67405289149334536252956812),(1181,7895661374393951789081),(1183,136904834859108),(1184,14563213336),(1185,3800421132488486862868),(1186,16644317248),(1188,9445881505701738938530),(1190,17114521793),(1191,31435797921615804268576788),(1192,38386604799000266578239513),(1194,140200082071702),(1195,3416405),(1196,115758705980227952252215369),(1197,1387141674538803220),(1198,38387195099316973690331184),(1199,1040450275608436886),(1200,101709120864280),(1201,136904298913942),(1203,38387896201704659854303287),(1204,8302007711854148878472),(1205,3137857),(1206,3025594820001578426373),(1208,314468810017979604806708379654),(1209,101715295805480),(1211,1121520016770400425),(1213,136903559774294),(1215,1387138925356941337),(1216,3911061060685136248876),(1218,136902620020788),(1219,13422362676),(1220,1013408883010633749),(1222,981897982156210240),(1223,1540278906014343187),(1224,1387141674270367764),(1225,3416373),(1226,1121515616441270326),(1227,2793781),(1228,1148554809278275729),(1229,1391626030229389320),(1230,1153048512093036720),(1231,31435797993681095894532116),(1232,1008892638462648454),(1233,1724914395571945504),(1234,3514709),(1235,963858841211682880),(1237,88521223381056),(1238,123709488152729),(1239,3383655),(1240,2941285),(1241,9408884439714115485872),(1242,12618036865012607426579),(1243,1121523865665151129),(1244,11437373169107428777991),(1246,1144045712428294318),(1247,9445804950009255952581),(1249,17249017920),(1251,255046176679795871702692831273),(1255,77378373754336013234471069),(1256,1148541614534762649),(1259,140204444491959),(1261,8560262140434176311432),(1262,4095654622004349780014),(1264,1724930340168548422),(1265,38387896201690914952200230),(1266,257522057164172478927826354196),(1267,1117003218775326857),(1268,77380403053824401759993951),(1269,1387141674270367780),(1271,31133049917345685655724052),(1272,11806488200064608370720),(1273,1396149973036736550),(1274,154487692648470),(1275,3210048754887929675801),(1276,89464348029142593159110694),(1277,11437553318590417379366),(1278,186923621056532),(1279,77380439803180318807294109),(1281,1026930679088717888),(1282,2398355982999265476630),(1283,188022797295686),(1284,19647332235247982129446932),(1285,115464222261428487545389103),(1287,8781695141205306163377),(1289,4501491978482571673632),(1290,28412966863738020437475350),(1291,10805075984),(1292,936844940499099784),(1293,257515709381291302889053274120),(1294,120411020517526),(1295,9445602261634255175837),(1296,3468379716618840883220),(1298,633883637795466583818462560413),(1299,106115221610646),(1300,9150648037628500541540),(1302,8302016732800721944648),(1305,12953329817),(1306,1878101112252096594),(1307,812120100536059364813488463895),(1308,76775349870719781284741294),(1309,70126110225837986101665990),(1310,18135916674775919785852948),(1311,267426484283635815526437519368),(1313,11400659830442998251558),(1314,84628017435285879810891796),(1315,31133049917338539434254358),(1318,314465182133603519358027825172),(1319,30528587007531224242790420),(1320,154486887186452),(1321,1823994134646661126),(1322,31434469571377318393446417),(1323,1265559329550417942),(1324,3210048751038095368212),(1325,26297162157928486757777430),(1328,10330424401798990340103),(1329,18135842811238431282331656),(1330,2629913),(1331,15348159487672958091272),(1332,9187442420738211446838),(1338,62870636653085369849487502),(1340,89464237222577360865640473),(1341,86321730322579),(1342,12544155305428878786569),(1343,31133566412661804285370376),(1345,113260906021007),(1346,77379554463060768196919446),(1348,11806208974137992618001),(1349,1013430327178879174),(1350,26296424243129542303227924),(1351,13134545706773056495657),(1354,869298643609600157),(1355,574473699433001609407595872390),(1358,102767107283366575499378708),(1359,633893309312739995191453434013),(1361,8486502191785355886792),(1362,4685972950910142726188),(1364,8560302678878136598664),(1365,136904298799288),(1367,136902151168023),(1368,69521204589656107308613785),(1370,70126110225837436143992964),(1371,633883637574137181230851162269),(1372,1540282755445891091),(1373,9445746394417134690464),(1375,9445746396066469306528),(1377,7969822190145161576581),(1378,1121523315909525688),(1379,1121523315909263513),(1380,62871559003799854209179781),(1381,101167351193623),(1382,127558852329543),(1383,15638257736),(1384,1148524020201087142),(1385,846777897163235461),(1387,127558852092039),(1389,9445804948359787126960),(1390,99135754491495030840434705),(1392,1040432681274491015),(1393,67102135271651103778979985),(1395,131403989049519),(1396,38552277396537348002912304428684984452),(1398,74961001721437225607209108),(1399,1013430327178879111),(1400,8707800064226497896581),(1401,38387195256942960648298537),(1402,8301827554674377588872),(1403,13208332683068834390054),(1404,7896021699202881994838),(1405,8781650092015966797969),(1407,77379554359465331444252834),(1408,210015244632126),(1409,25502244924),(1410,972895730905170070),(1411,74961075566961964667256977),(1412,136353871487108),(1413,1720444884831576111),(1415,1153061707239137463),(1416,1396146124343336982),(1418,13134568225872583925796),(1419,314465182133603519358027694100),(1420,12618036865013211799574),(1421,1261030437799796741),(1422,534855082711522775972787028022),(1423,1153045214162247840),(1424,13134568226422474448969),(1425,13134550210374361751588),(1426,118210252169382),(1427,210015244607582),(1428,99135754491495030974652441),(1429,1441221704109482016),(1431,10330505466592283009044),(1432,10920940888539839766533),(1433,144297005303195792164361974720168275910664),(1434,945824577910272770927453806636),(1435,1603340298196131913),(1436,4685968444562810036279),(1437,932341890627543180),(1438,8301823051074750234764),(1439,4021867644609999945772),(1442,127558852468911),(1443,981902380337037398),(1444,38387896201692564689485856),(1445,122060220711095),(1446,123155571204228),(1449,67102135271651103980306574),(1450,8781695141207252517064),(1452,89464311009554755215458329),(1453,1153045214162190493),(1454,68008866570379870677942408),(1455,136354073288905),(1456,4685864851325416120375),(1457,828762948495523990),(1458,2941239),(1459,140754602934447),(1460,62871706577752443885592712),(1461,140202162454711),(1462,106115355779234),(1463,38385793119740276307787798),(1465,70126110225834137407783044),(1466,8560329690579020873862),(1467,1153058408905818313),(1468,8302039249149591093288),(1470,210015244632158),(1471,77380661366798127675490449),(1472,1153045214564819104),(1473,7674566194725924208775),(1474,936844940499099788),(1475,6493974569610130817159),(1476,1121520014555553928),(1477,14499438108649850052614),(1479,3210048753788418170905),(1480,1711434935858372661),(1482,9445746393866841956512),(1483,67102983767830900373586054),(1484,68010157747887788702957702),(1485,1116971876787429401),(1486,1035950524204638342),(1487,65289410679069454651039877),(1488,1261030437330010117),(1490,10330505479785952755729),(1491,968375087236694163),(1492,633893309312767021187264168093),(1495,972878684850626695),(1496,1121522216397897912),(1498,140754602959031),(1499,32039412209129887707283500),(1500,3800484187831408033812),(1503,9445795942809799827632),(1504,14130674378808127684616),(1505,9445854485755523735705),(1507,1387137825644060713),(1508,9445746397715669524640),(1510,12617964804669589348377),(1511,18135842874288826065534996),(1512,9445881507353825247377),(1514,15385156568508015239221),(1515,2695489),(1516,7563957791726800871560),(1517,1121523315305422983),(1518,17114800359),(1523,15385134050509878386741),(1524,1153045214564901065),(1525,9150274191577006022788),(1527,1013431976446263441),(1528,1153061707440578750),(1529,7261914757906635710466344683380773),(1532,122056328028307),(1533,1013431975909269661),(1534,11400556267445663899684),(1535,1387144423049437209),(1536,26297162157915840696205332),(1537,118761685901462),(1538,9187491964736656031892),(1539,36875853429412795251048468),(1540,122060287959175),(1542,31133566403653505653219348),(1543,1720444882952658999),(1544,15680200877151237996552),(1545,10330505479785952739345),(1546,1013431976446238880),(1547,67707815797183768763277465),(1548,8302034751047589240992),(1549,314468810017979600957679714348),(1550,1153045214162190489),(1551,17613609734229285804612571495567343620),(1552,7261365112831498293051532073123844),(1553,6936846558568018288584863525314566),(1554,8302007711856162185364),(1555,68010047175511386971357332),(1557,126035018141776923609833493),(1558,7969880750134456926341),(1559,7969961814377993674887),(1560,89766579484054497595400233),(1561,136902621044868),(1563,1013430327178879126),(1564,14093884496544365289527),(1567,11437553313092724973609),(1568,591805464962424588981524570308),(1572,1153045214564425873),(1573,15237433991081979469849),(1574,7181353014),(1575,9445849982155896750237),(1577,945889557857553510131626074194),(1578,1121520017173315791),(1579,1116979029519540358),(1580,11474446838077608960055),(1582,1000352270494106844473351045152),(1584,262463237744553761983627837444),(1585,8412679160296561352741),(1588,9445777927860393476271),(1590,123159933731020),(1591,8302034751047790207121),(1592,101167352086678),(1593,999917878961954963),(1594,11363649242107862130708),(1596,9445746393866707673241),(1597,1067448230181314708),(1600,11363649245956488470569),(1601,15975344272682642743337),(1602,11437373172956055117849),(1604,11363649248705133256724),(1606,8302007711856162185352),(1608,1022569606016082725675769102377),(1609,99135754523020228232028167),(1610,89464237222577361335427080),(1611,1121498022309003316),(1613,108211478896886720404004943),(1616,1153027619828285597),(1617,124826276812127629019258942),(1618,846764701413228677),(1620,1153045214564843665),(1621,227056332455986),(1622,11363487112520941248532),(1623,89464532510089730620424200),(1624,32039412240662230179397641),(1625,1153045213155139737),(1626,765085331731898899973743845420),(1627,855785096552431751),(1629,1117002668414541833),(1630,981897982156128310),(1631,1035947774888738918),(1632,1607818055877165076),(1633,12101532538946816909380),(1634,140203236532443),(1635,108202661339699891323461673),(1637,17114456257),(1638,981897982156013608),(1639,26296350433634148407255060),(1640,11806488200064071442464),(1643,123157383151637),(1645,13134550211474074664996),(1646,1319065),(1650,16710983780),(1651,127008962633926),(1652,123705863905344),(1653,105015642783906),(1655,1121527164602753222),(1657,767611684168060962188527058950),(1658,1711498158716493877),(1659,3911061037592707383300),(1660,123157584470148),(1661,1842008533156143110),(1662,1391667815698210836),(1665,828746454143139861),(1666,11363685274753373192237),(1668,8301904129064732737693),(1669,549700692219197857197966205078),(1671,314468810017979600958149599278),(1672,14020966714974589665325),(1673,123707944345664),(1674,7416370328337436999816),(1675,262463237744585288282276012038),(1676,8301904128513567596697),(1677,210022761750655),(1678,8301863596116518576276),(1679,1335348),(1680,1835060),(1681,136351724003460),(1682,828762948294164630),(1683,1148554807667523737),(1685,1013431975909335193),(1686,1153045214363517085),(1687,75263934134592488791523476),(1688,15348159483824466067464),(1690,6235476935105017602087),(1691,8191340761509577040022),(1692,1531279404482240532),(1693,136902151168153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755665 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3445f381d30e49 0xd4c563412f8616 0x47401f86230fc2 0xfc01887d4807f) (w 0x2b745eb83ce823b 0x128426287a5058e 0xdec00c8d3882db 0x255c3a9873d0e32)) (q (w 0x1e6c3ce845f0d92 0x303c41c84150f46 0x5b429e850b12ce 0x164c1fd87c9035a) (w 0x34427989410fba 0x1f7c33387e50616 0xd5a00cc637073a 0x1418586350c4a))) (q (q (w 0x1f20b6c6670b3e 0x167c08e816d0032 0x1f5400087cf000a 0x188c3f0803f0fbe) (w 0xc5417983188033 0x263208ec30b01a2 0x150424685170972 0x199c27f81b30a76)) (q (w 0x14010839d1132 0x5fe27f853a82db 0xfc00c8bdd02d9 0xaec13985d282db) (w 0x1b7c4ee877104be 0x190c60786490912 0x8c43ca87a3031f 0x159c31280a505d6)))) (q (q (q (w 0x23a40b6830b01a2 0x18dc002800110a2 0x2f74010803f1132 0xc601f88990062) (w 0x63a0ccc2091a2d 0x8c43ca87a31606 0xbac18580d10c6e 0x12244ee418f86fa)) (q (w 0x5b40c7807c833b 0x2de20eac567000a 0x2f0c246853b0972 0x2b1c3338973037e) (w 0x6401884ff03aa 0x11d20eac4d50002 0x826507822904ca 0x31d45e382c30331))) (q (q (w 0x1bdc3428c3f13e6 0x78c175830b01a2 0x142c674853a8333 0x177c0cc87a30c9e) (w 0x199c5ee80210412 0xc2c2a3859f158e 0x1444f84ff02da 0xc400081d5108e)) (q (w 0x7540f8803f0032 0x18dc03e4001807e 0x325c56240018002 0x6401884ff0002) (w 0xe0460f400183aa 0x6617d830b01a2 0x2e0a018c1191609 0xe740c7403f835e))))) (q (q (q (q (w 0x63e1fd884c82db 0x1a6437b8ba10e71 0x81c3a187010f16 0x131c1ce8105179a) (w 0x6be5d0811c8333 0x7562158ad708b1 0x31ba0f8c93b11b1 0x122413842098976)) (q (w 0x298458d8c60842f 0x1a8c5958cd11172 0xc2c06887090dee 0xe7403e4227873a) (w 0xafc3674229800a 0x23242d888508463 0x49444c423391ca 0x159c11ac8d711d2))) (q (q (w 0x8de26a8001000a 0x169467785fb1475 0x14145ed8b748487 0x1694002830b0cd2) (w 0xc20881d484a3 0x924121863483ab 0x188c0ea8b750b0e 0x7562d280050616)) (q (w 0x2411b852709cd 0x123c12881d516e6 0x188c21c8cef1476 0x10e411b41d58b4a) (w 0xa8401d8828846f 0x1a14496813b18ea 0xde43a186f70d46 0x2e3c26d8a5b0702)))) (q (q (q (w 0x239408280e3098e 0xee17588d711d2 0x159c0ea8413084e 0x188c000800509aa) (w 0x224091846283ab 0x16a44af854503b2 0x135417b87b5046e 0x48e01681d50c46)) (q (w 0x8dc2d482490a89 0x48e091802d03aa 0x75631b8c590cb1 0xc2c2b3887b0469) (w 0x10e426a8001000a 0x48e21c80df0246 0x48c33384bf0281 0x246c33380be8283))) (q (q (w 0xdf42d28001000a 0x48e03e812309aa 0x131c2e485c7180d 0x8d617580e3024a) (w 0xb601681230281 0x131c4dc88e91845 0x1b8448e892105d6 0x142b388d712fe)) (q (w 0xb427b84fb0002 0x48e26a81e30872 0x80c2d28acd09b5 0x5060028001020a) (w 0x26440f383791051 0xa8435c8b8b05fe 0x1bdc3428c8519e6 0x3442b381410e86)))))) (q (q (q (q (q (w 0x48c26a82eb0616 0x48e0028001020a 0x13ec00085670075 0x151c26a802d09ee) (w 0x28d439d403b800a 0xec02181410246 0x135417b80050616 0x13dc27d88d68247)) (q (w 0xf409d4141805a 0xbdc18580e3146a 0x1bd4350867f020a 0xec09183170dde) (w 0xbac2b38141020a 0x10e4000800509aa 0xec26381408077 0xb427d85748077))) (q (q (w 0x6418b402d8076 0x6617586f70d0a 0xee0d586690955 0x874166843b00d1) (w 0xdcc315403d84ca 0x13cc3358b1e80d3 0x17043f84123838a 0x401682330246)) (q (w 0x19a43cf412389aa 0x194c01e8801152a 0x48c2d3805306a2 0x14e31184d505ee) (w 0x303c505819d1871 0x5060cf853a8247 0x14ea0cec39d140a 0x13ac07d819d1a26)))) (q (q (q (w 0x135400286670a3a 0x1f603e805309e6 0x1734381879b0245 0x3442b380210c6e) (w 0x232400080050616 0xdf447288e9005a 0x1f45ee84d51132 0x1e54688405380a6)) (q (w 0x264c34284970e06 0xdf418580d11236 0x14a03ec39d0c6e 0xb8c54f40538c46) (w 0x213c2d38351007a 0x1ffc41382f703e2 0x231c00084d50cd6 0xf6311802d00a6))) (q (q (w 0x26cc2ef86490041 0xb9426282290c22 0x213c30b85a70cce 0x188c46c81f10886) (w 0x1a844d28c130f72 0x246c37086e91262 0x231c000800501c6 0xf444b837d005a)) (q (w 0x14c46b805309aa 0xe046828642807b 0x4ec53e84da80a7 0x1884351873b134a) (w 0x38c26387230e42 0x1408282eb0b8e 0x48e000803d09aa 0xe841d183811051))))) (q (q (q (q (w 0x1ba464283171236 0x4ec02e87410dea 0xc2c0688567148a 0x1354002810505d6) (w 0x18dc0918001007a 0x8400084d501c6 0x244c286812e80bb 0x247407184c70886)) (q (w 0x17434d869912ae 0x1408284d50ace 0x8431b81230002 0x49444a4021807a) (w 0x159c01088cf01be 0xb426a8001000a 0xc5a000cbdd007a 0x248465582351a6a))) (q (q (w 0xdf448d8b8f0dc2 0x16263810505d6 0x1504285819f1441 0x225427d84bf0a6e) (w 0x37c08280e3000a 0x8632e8625014a 0x18ba016c65d16ed 0xb446384f30c46)) (q (w 0x24da016c0210a46 0x21fc4ca803d8a46 0xb619f865d005a 0xb44a0803d0fb5) (w 0x21fa016c65d0fda 0x2504463802113ae 0xb43b189770f86 0x292010c5b90cba)))) (q (q (q (w 0x18dc509402d8696 0x1f641278ada807b 0x118424984991476 0x17745df405d897e) (w 0xa2c4de82ab04ca 0x3102091c4bf1476 0xaac5df84770a3a 0x199c3118123137a)) (q (w 0x13ec2dc80010042 0x93c5544123897e 0x4be25f8611137e 0x17d415581230749) (w 0x402e8623025e 0x2aac27d86670b72 0x231a02ec021097e 0x21fc05280050a3a))) (q (q (w 0x1f6c4bb833f0696 0x17406f88950e26 0x1e6c3758864800b 0xbbc26b8c5302aa) (w 0xdf42a18c070aaa 0x188c4c388cb01c6 0x231c263810d0c6e 0x1f6c44a800509e6)) (q (w 0x17446788cd11aa 0x4285871301be 0x2e0451640058042 0x1ff40d682ad0a7a) (w 0x77a010c0050cce 0x16010800509f6 0x2822010c39d1409 0x314a02ec2eb073a))))))) (q (q (q (q (q (q (w 0x5fa086c91d1262 0xea091c1bf0a46 0x4be4088847069e 0x4bc4b3850b02fd) (w 0x1064091885d0c6e 0x48e0df800110aa 0x1d4c390863d1641 0x136c3be873b05f2)) (q (w 0x150c0c780fb1286 0x18d442980f90b16 0x48c42283410c46 0x106421c84c709fe) (w 0x199c17b800110aa 0x3ec026412389aa 0x23f43d6404d8002 0x136c3a186a30872))) (q (q (w 0x215420c84c7009a 0x38c26a404d8002 0x292026c7cf009a 0xd1c052412f8716) (w 0x5fe55d8ccc82ab 0x428e8abb1545 0x10040f489e4833b 0x7041738b6883bf)) (q (w 0x79e10883188383 0x9606180250125 0x29d405d804b0915 0x216a025c39b0136) (w 0x216a05dc8550002 0x14bc2f841e989f6 0x8ce4da8cb08453 0xbf2078c0f10149)))) (q (q (q (w 0xf5c14e8279176e 0x196c298423587a2 0x90e1e28528846f 0x292127c3450149) (w 0x7bc0524251871e 0x97e1a680a483df 0x2920fdc1fb0149 0xc240524273866a)) (q (w 0x3de17b80f68517 0x29207ac0f50149 0x3ac05240ed81da 0x3ce07980a481d7) (w 0x292149c6270149 0x7d4052429b8686 0xa7619980a483eb 0xd820fbc1f70149))) (q (q (w 0xbdc1ae42a185ee 0xac617b83568557 0x7fa15ac2f706b1 0xbdc10041ff85ee) (w 0xaee1c380a48403 0x29215fcad30149 0x22c405242f3917a 0xc065cf80a485f3)) (q (w 0x335a184c6930149 0xbdc1e3432185ee 0xcc619880a48667 0x292122c2450149) (w 0x2d7405243358706 0xd1617b836c8687 0x28d2028c0510149 0xbdc4c4434785ee))))) (q (q (q (q (w 0x3e617b80f88697 0x29217bcaf90149 0x52c29e40a587c2 0x85c488414b8a6e) (w 0xcd210bc6370c92 0x101423d434d904e 0x7741814357813a 0x1b145ac80de86b3)) (q (w 0xe84359435b8dce 0xd441ad884e86bb 0xf2c534800111b6 0x184c239856486b7) (w 0x8ec2ea82b906c3 0x8dc2c8806f168e 0x197c29480df0b56 0x76c631835d11c6))) (q (q (w 0xe5407e810106b6 0x248436289f3062e 0x22ac46e86e10dce 0x29a4105815505d6) (w 0x236c1a8884f0796 0x17541b040fd8002 0xb0c64886be862f 0x82c46c8c6314f2)) (q (w 0x188c42782eb178e 0x236c1e58a6901fa 0xd4406f81550002 0x19ac4ff87fe81fb) (w 0xf2c41389a711c2 0x12cc2a0415591ae 0xb0e5ca84f1157e 0x20921adcb2f11a5)))) (q (q (q (w 0x248c28943618a2a 0x6b45c043659326 0xc4c30e88c486db 0x13140124313935e) (w 0xdbe0ee8cae804b 0x3f607e83530fb9 0xafa1bdc5d31721 0xe0e1b9837d04be)) (q (w 0x236428f8713109d 0x220400088db0c46 0x56406b82f702aa 0x13fc44b89a701fa) (w 0x13fc4b442f78006 0x17fc1be8c80870f 0xe1c1a0825f1102 0xbdc00b800111b6))) (q (q (w 0xbde4bd8713109e 0x3be17b80ef0ffd 0x3bc01384ff1849 0x318c1fd882085ef) (w 0x236c17b888109aa 0x21442780590002 0x188c46c8087118e 0xe0c4f542f781de)) (q (w 0x225c4408c630bfe 0xbdc07e834104be 0x214311884f11b2 0x446d801701de) (w 0x8e400e883481df 0x1b9c2ff86c50eaa 0x163c105837d1902 0x220408d80f885ef)))))) (q (q (q (q (q (w 0x236c4278c6305ee 0x1c4c46c80ef0002 0x3be47084d511c2 0x213a07cc0fd0699) (w 0x236c07c8713039a 0x3f44d388d90002 0x162c0aa88810cd6 0x4c407788970212)) (q (w 0x199447140f991c2 0x188c077889701f2 0x1a52077c8d711c2 0xe5c3f740f986fa) (w 0x1b8449089af13e6 0x82c2ad8c810ba2 0x46e07881588213 0xcd20aacceb0649))) (q (q (w 0x2e430841cd8372 0x19845f842f78a7e 0xd3620c8578866b 0x32a21c1c62310b5) (w 0x38c6094387898a 0x25c07a81768717 0x2a2c5778434871b 0x1224340438f89e6)) (q (w 0xe3a1cbcb3f0c0a 0x216a1c7c00108d2 0x214428e81ad056e 0x214c2c680ba856f) (w 0x5fa05dc84d0706 0x199c28e81ad06da 0x214427982b7071e 0x12fc5ad417f90b6)))) (q (q (q (w 0x216c33381e9056f 0x143c06d8cb083d3 0x1c6c3b08d39088a 0x150c39d873f12ae) (w 0x85447a43a38832 0x2174286845f0d7a 0x2c644c78845009a 0x1f3c1d18bcd09ae)) (q (w 0x63c05d81230832 0x131c4248857109a 0x216c00088550a86 0xe0c429817f109e) (w 0x1363f8885103d2 0x32fa05dc521095d 0x23ca091c7890002 0xe1a0bfc8cf166e))) (q (q (w 0x1d4460418f8a16 0x2c820f4c04d0102 0x182c0e942158b1a 0x2e44392854d19ee) (w 0x264c4918be713d6 0xbac263837d0c6e 0x1c920e9c0dd01ca 0x1bbc32c83839142)) (q (w 0x74e5b080e503a6 0x110c5c88d110ba5 0x269438187950eda 0x1ba44c986850d9a) (w 0x18dc5b081d31322 0x7c20e9c4c706fa 0x38c5e741f18c46 0x10e02184448747))))) (q (q (q (q (w 0x1321d2c4fd13a1 0x1354460425d84ba 0xb8e171804c874f 0xfa20fbc1f70099) (w 0x20ca169c66d05a6 0x2d9446243398672 0x93c41e81cc876b 0x132127c8ed09aa)) (q (w 0x1354127407980f2 0xef62dc804c849f 0x419c85f9136d 0x291c02643c78262) (w 0x1c4c02643e185d6 0xfde01d880087d3 0xd4c1dc83e7078e 0x197c09880010672))) (q (q (w 0x34ec3fa43c79466 0xce41a9803a882b 0x105401dc1310002 0x10961058a1a882b) (w 0x23bc3358ca11019 0x4c4000833906a6 0x1c4c1fb43c7878e 0x4c4000833906a6)) (q (w 0xbfc1ae83da884f 0x1afc4c983471242 0x35c02c823b0d82 0x3ec0838c0502ae) (w 0x4c40e7820b07c2 0x162c27f830b06a6 0xbac26388eb136e 0x1c92083c04d049e)))) (q (q (q (w 0xae41f38395019e 0x201c1f081071142 0x409881cf100a 0x19ac1e381b106a6) (w 0x25b408989b70b16 0x105421382eb009a 0x6f401d824f098e 0x3944d7827a8077)) (q (w 0x2a3c41f82810ea2 0x2aec63c8122819f 0x28cc06788e7071e 0xf1c21c824f0002) (w 0x13e434b804d0cd2 0x33e0de803b01de 0xe3c55d8c791979 0x10e406788830392))) (q (q (w 0x434b8ab1037a 0x3bc27c83530cd2 0x7240ce40cf8076 0x6f421c80cf11ca) (w 0x3bc27c86690c46 0xffc401403b8076 0xffc39340cf8fea 0x96402641078e96)) (q (w 0x65c05384088227 0x2ed446b41238336 0x6c64988216833b 0xcaa0dec4d50fd1) (w 0xa7408b82598092 0x9ec5c4880a84f7 0x11b426a878884f7 0x3cc075846308ce)))))))) (q (q (q (q (q (q (q (w 0x9ec68e813102f6 0x349213dc3cb053a 0x29ec12c88c103f6 0xa7408b8d2f0686) (w 0x3c41e5813102f6 0x5ba0bdcd2104f6 0x5be04b82bf0306 0x1f7a024c0490179)) (q (w 0x25c59e41838342 0x2aac01242598152 0x86c15382591a46 0xf0419380a9024e) (w 0x5be07a816e804b 0xaec0b784d51a45 0x5ec69080251a3e 0x5ec0de4025833e))) (q (q (w 0x68426a87c482df 0x96012817b82de 0x11c1b8809d0179 0x29c1378ceb15c6) (w 0x2302023c4c5107a 0xca467581fb0662 0x5ec26a883d008e 0x960cf8d21004a)) (q (w 0x9601284d51015 0x202a05ecab90ce9 0xe320bdc02504e6 0x48e0918ae304a2) (w 0xaec1c680491181 0x48c1b8809d170a 0x5d2024c4c5065a 0xaec04d826f0312)))) (q (q (q (w 0x48e26283c119d6 0x48c1c68d230091 0x2cf404e83708093 0x131415d816b0152) (w 0x57c07681728153 0x48c05480490313 0x94139819f0f8a 0x20f40b781a102f6)) (q (w 0x9cc476802504e6 0x44604025804a 0x14dc28d85f48093 0x20f433385b7137e) (w 0xdd4136841108c2 0x12fc27883f509a6 0x48e31188c08153 0x30cc46040a98152))) (q (q (w 0x1e5c1fa40a98152 0x5ee06f88c082df 0x150417480b908b5 0x37c0028613086e) (w 0x13ec2db846108ee 0x103c2088439097e 0x20f4000866702de 0xfd413682670152)) (q (w 0x16ec02640058ed2 0x2e60c187ba8153 0x1da0b7c1bb0619 0x19841ee40778352) (w 0x6ee0908a7a8307 0x2ea0dec4bd0381 0x170c30240bb836e 0x7062f18872836f))))) (q (q (q (q (w 0x2cfa12cc5c513b9 0x3940ef42678b86 0x9b61be836483bf 0x12da059c1490165) (w 0x163c40f41498776 0x9ee31b8a0a84e7 0xbda140c1ab139d 0x38c22342a7898a)) (q (w 0x2960ec80a4857f 0x18d40ecc3550099 0x85431e8c2a85d3 0x134017854305ef) (w 0x1cfc3b0871b17e6 0x250c21c854702fe 0x2c6439d875319b6 0xbe1fd858d098e))) (q (q (w 0x1320bfc2d70099 0xb6c02642d785b2 0x7be0f7804c85b3 0x132166c2cd0099) (w 0x16f402642db8b66 0xc362d7804c85ff 0x132196c5a30099 0xd44026433f867e)) (q (w 0xcde19b804c868f 0x13214dc29b0099 0xb3c02642e585ca 0x22e045804c859f) (w 0x132047c08f0099 0x21402640918122 0x206040804c810b 0x13203ac0750099)))) (q (q (q (w 0xcf402641f583ea 0x6160c2804c867b 0x13210dc21b0099 0x88c026421d843a) (w 0x886110804c8447 0x1320f9c1f30099 0x22402641f983f2 0x926124804c8113)) (q (w 0x132120c2410099 0x87c026424d849a 0xb6016804c843f 0x13212ac2550099) (w 0x96c026425384a6 0x13612b804c84b7 0x7fa115c22f0455 0x8bc1af41ff845e))) (q (q (w 0x24e117809284af 0xaaa150c22f0541 0x8bc15842ab845e 0x8be11782b48563) (w 0x150c57b89b11645 0xd462808b72856b 0xd4e46083e90ed1 0xd5646084ff0ed1)) (q (w 0x188c1be81090e4d 0x1d341a0825f0e96 0x230401d872b0002 0x199c3b4410986a6) (w 0x23041aa81090c6a 0x253c01c810a8213 0xfec263802f0efe 0xe61be827303c6)))))) (q (q (q (q (q (w 0x3ec06b8d2f0ed1 0x131c0178015129e 0x1064083834107f6 0x1ca42c580010e9a) (w 0xec395837d0b6e 0x1c9c1a983a703c6 0x5646081090b56 0xbac64081df0bfd)) (q (w 0xdf400a80ef163a 0x16ac3938543074e 0xd4c1aa81090b16 0xec19c874d0e56) (w 0x5609888c10002 0x199c18f80bf0e8d 0x16dc27b872b0ed2 0x41e460872901be))) (q (q (w 0xc0c1be817b0e55 0x16c428f874b020e 0x543a780e303c6 0x41c0918726820f) (w 0x41c024874c820f 0x85432085cc8093 0x5041d141078ea6 0xbac4b1851d01f6)) (q (w 0xcfc395874b06fa 0x199c2798635068e 0xef400a874f0ed2 0xf9a024c8c10092) (w 0x48e1718109866e 0x5060d0877318b9 0x188c3938aaf005d 0x43a680490e92)))) (q (q (q (w 0x1a45c7417b81be 0x10640bd874b14b2 0xb8c1a380df0cd2 0x1d3c07180490e92) (w 0x1a6000874d002a 0x1de439489990e8d 0x2a340d08419073a 0x1d340718ccf171e)) (q (w 0xdf402487490002 0x5ee00a874f0ed2 0x106439781811a61 0x34e42a183fb020e) (w 0x2aac39387290b1a 0x5ec3a5833f0c46 0x1d34034872b0ed2 0x1d2407183eb0002))) (q (q (w 0x1a600a874f0092 0x31042298b9d054d 0x199c25f84fb08ba 0x1cac52a87690ef2) (w 0x163c39480df0b6e 0x188c39385b103c6 0x230400080690e9a 0x1d3c002804901c6)) (q (w 0x561d38005802a 0xb94024c1c315e9 0x13204bc09700d3 0x520bdc2d903e6) (w 0xa6014824d174e 0x26416b80810189 0x240c06f889e8133 0x1f8c01d889c8387))))) (q (q (q (q (w 0xb6412e41df8002 0xb641678274849b 0x17c021823884e7 0x242021c7170d82) (w 0xa9e0a98151045e 0x67c29f8bc90915 0x13ac27380fb0042 0x1354607850b1812)) (q (w 0xc7e27986670002 0x4c00780090029 0x3e27985188013 0x52009c0270125) (w 0x3a400a402780f2 0x47c0ab8153185e 0xecc08440e99586 0xdf44d581728213))) (q (q (w 0x43c00a433786e6 0x9cc306410f822a 0x31b429584e88673 0xb2e165882b0846) (w 0x7fa1a9c3b507b5 0x16b44ed41ff8522 0x33045474291880a 0x7d4145435583c6)) (q (w 0x268c32440f381e6 0x33ac0c8826e86bb 0xcac101875a8323 0x1e404287690222) (w 0x163420c81d900b2 0x26821afc00111ce 0xd960a9815700f2 0x2d344d0808502b1)))) (q (q (q (w 0x200466e8365022a 0x61c089437583b2 0x2d340fc818784ba 0x239416d8117022a) (w 0x239c07d8143005e 0xdd446481d90002 0x9361de824c8287 0x764000822d00f2)) (q (w 0xb6412a43a384ca 0xe8e0ec83a3077a 0xe8c126835f0ae9 0x74a1afc8c903b2) (w 0x7c3b243a3873a 0x239426a8af706fa 0x447388e90c46 0x20ac10186e31106))) (q (q (w 0xd7c464803b1132 0x28467e88e4874f 0x22640898d0305b6 0x23ba16dc1d90076) (w 0xb3c4ae80b3077e 0x57c1de82550572 0xb6c03c808b0ed2 0x239c41588af1002)) (q (w 0x76401d88990002 0x50c1ba84c71192 0x22e26a83a706be 0xe9c04581551105) (w 0x50c0ec882b06be 0x2ce19588828117 0xbec2a1858d17f9 0x7cc1be82eb11ca))))))) (q (q (q (q (q (q (w 0x520aac1db03de 0x66c0af8161015a 0x74c47740ad832e 0x142c0568395077e) (w 0x3374370891d140e 0xdf417582fb1002 0x4c4474882b115e 0x239c20c803b1132)) (q (w 0x143c28841d38002 0x1dec38e8a070c6e 0x1d5c187891d135e 0xfec59182b50ea2) (w 0x23942a1858d005e 0x22bc0aa81d303ee 0x106401d889911d2 0x131c00088e71192))) (q (q (w 0x74e04581db0286 0x7de6818bb911c9 0x2cc12086e303e6 0x22c0ed81d31106) (w 0x76400088e71056 0x22e0a184c71192 0x7640ed81f903ed 0x131c00088e71192)) (q (w 0x2ce04580850286 0x20ac0ec824d0dc5 0x50e059808b010a 0x2cc0a183bd030d) (w 0x40458003010a 0x45c0c3408b83b2 0xc54b8c2d0066 0x2440ec800109a6)))) (q (q (q (w 0xce045850105fe 0x188c10f8ae906a1 0x140417f80910002 0x154303845a8167) (w 0x44c12e80b3030e 0xba404881d90002 0x1352059c50105fe 0x15412d82850402)) (q (w 0x45b98ab5086e 0x140417f809103b2 0x22c01986230166 0x305c441403389a6) (w 0x200469388ef15e6 0x239c31184d511ca 0xcc01d88990002 0x1d640f240558a02))) (q (q (w 0xdf4640801f0bfe 0x163c2a1820b11d2 0x188c472800111ce 0x1541a0825f1106) (w 0x7e019803b1132 0xf343b286c913f1 0x82c4e38cc707fe 0x33da02ac4190b22)) (q (w 0x22e4d7871d0a1e 0x1d443ab87530086 0x2a3c1fd80e501ba 0x4c447481e30082) (w 0xcc00f88c90b22 0x135400088e70a86 0x7e4089401f8aea 0x7e00f88ec8067))))) (q (q (q (q (w 0x1362021c37912b5 0x2e1a059c4db090a 0x87c195411380ea 0xe7c2f18b008287) (w 0x74e4cd8302830f 0x301c17789091841 0x1d5458a85d10c7a 0x100437086e7135e)) (q (w 0x163c0f1899f0606 0x23420fbc4c70a86 0x7e6081841f14ae 0x2e02100c7530429) (w 0x7145124215838a 0x72e0e5846a8483 0x2aec55f8c790011 0x21400241c98392))) (q (q (w 0x4b4195400580f2 0x235a096c185043e 0x1ad43b7401f803e 0x220f6c37b03da) (w 0x93633083350a52 0xda212fc0ab0011 0x1a440ad863905e2 0x56e16486db0d4a)) (q (w 0x44003800d0029 0x362eb840c800f 0x9b2008c4bf09b9 0x2fa2142c043036e) (w 0x46a16dc51b0cc2 0x2441a4811b837e 0xb345d442e989fa 0x1f7a17dc1c507ce)))) (q (q (q (w 0x12e4004401f803e 0x26c16b80c485ff 0x87412d40c58352 0x15a10ec32d059e) (w 0x10c411180750252 0x88e2b9878280af 0x2f1a12dc1b70c85 0x198c08442d785d6)) (q (w 0xc3e0258b4a8213 0x30a19ac37d0fed 0x30e0d48bd904be 0x12c4004425f85ca) (w 0x30e1728bd90186 0x34921a8c3f908e1 0x2d4a1afc00704ee 0x12c4055826f0a5a))) (q (q (w 0xda600381a90256 0x17e02f820d0471 0x9e21bac0230e1d 0x30a1d3c7090d0a) (w 0x1c1c11a43b58352 0x8d634d86a11326 0x21941818c8906e9 0x245422143759326)) (q (w 0x1f121dfc9571262 0x97e5af882d04be 0xce21e3c33f16d5 0x33ac25a85d9137a) (w 0xca400483c10776 0x4ac2768c03143a 0x13dc1de8001067e 0x330441a4339800e)))))) (q (q (q (q (q (w 0xd0407443bb83c6 0x253a074c11f09f2 0x163c0f18c0d0c3e 0x199c1c9838e879b) (w 0x2425c8b5a871f 0xe4e0078667071e 0x2f0c1edc38f05fd 0x23921eec00f0cce)) (q (w 0x3dc1a243e18b62 0x11ec51c840b05c2 0x175425e809d170a 0x3de1b481a90012) (w 0xe2c1f3ca651511 0x31cc0c88b2487d7 0x1dc5c2822b002a 0x6a4004809d0106))) (q (q (w 0x20e00384c306d2 0x20a0c8c3e71081 0x16dc000812b143a 0xf9e579807c8107) (w 0x220c46480830f75 0x163c28f835514aa 0x239c1be857503c6 0x20e3ef83210002)) (q (w 0x17545c285f50c11 0xd560d484bd013a 0x13dc46485b10ae9 0xca2041c7df0106) (w 0x2c25e809d1272 0x4ac00080f70012 0x24ca07bc3690352 0x1c0d48527061e)))) (q (q (q (w 0x103c2388c70861f 0x30c07b84bd0102 0x6a41b4830f0012 0xcfc1de800105ca) (w 0x7b2061c12b0672 0x1c1c13c80f787fa 0x248c083886503db 0x298c34d86a11326)) (q (w 0x1eec05c806b0716 0xf2c19c88c90186 0xc8400088e706fa 0x30e31b86450fbe) (w 0x2841ce81b10dc1 0x23a426980c31106 0x30e0418321115e 0x16409d80fb09dd))) (q (q (w 0x23240258155009a 0x1a843ef800111ce 0x12e19080a10dd2 0x8b4025808f1a29) (w 0x40d4809b0226 0x12e44182d9077a 0x3ec27b854f0595 0x2e41c58a3d1192)) (q (w 0x1ba4350804b0f76 0xb641e388830142 0xdf4297822916ce 0x196c1de87df0642) (w 0x20c06188ef000e 0x20e37882168097 0x22bc474839d13f6 0x30c49788ee8187))))) (q (q (q (q (w 0x69c07488830416 0x13e400088e709a6 0x69c08c83648187 0x12c06184f903b2) (w 0x12c27983928097 0x2f9c26680a08097 0x30e3d1879b0d0a 0x200c2db80bf0dd9)) (q (w 0x13cc31186670b82 0x31541ed40e986fa 0x13cc32e851b0a6e 0x1f24074880c8227) (w 0x3a640081130666 0x150c3fa80c3063d 0x199c31a8803067e 0x201427983bd0c46))) (q (q (w 0x44c40686370002 0x3a6025880101d2 0xe3c00484b9016d 0x307205bc00f0cce) (w 0x199c1c780090972 0x3a440084f9001e 0x274004400f8096 0xda421a8b4a8097)) (q (w 0x1474095890f008e 0xb0404940e9835a 0x175c05380490b32 0x9bc170809b01d2) (w 0x1f1444684c51266 0x16c41f588f700fa 0x14740d6801111a6 0xdf43f4890311da)))) (q (q (q (w 0x1c00783cb0542 0x26403a801481d3 0xda4499800b018a 0x30c10b400b800e) (w 0x18dc03e839d0a86 0x1474262800a8187 0x17340f6400b835a 0x1a844c98923048e)) (q (w 0x6841c58a630d36 0xdf407187c51976 0x30c446411391a6 0x240c26988ff0016) (w 0x6b40088113117e 0x1fa431b80e911da 0x1204252400b801e 0x1c5c3cd84410c9a))) (q (q (w 0x28a2061c37d048e 0x177c06183f907f6 0x5d41ca82950c1a 0x54209815f164a) (w 0x26c277802900b2 0x24cc11080c50132 0x147445f89030256 0xb9426280b511a6)) (q (w 0x44c0058057065a 0x18dc47681ad0022 0x1c074800f0fd2 0x17343cd82168017) (w 0x2c446807d073a 0x134c0d6801111a6 0x1fa445f890311da 0x22005c00f06fa))))))))) (q (q (q (q (q (q (q (q (w 0x6b40c1866106da 0x15e28d82ad0053 0x3c476800b1216 0x138461b82fe8017) (w 0x14744d681190a72 0x23b400581bf09ea 0x2e007880b001e 0x19a41de83470c69)) (q (w 0x188c1f087de801f 0x1a6a03ec89901be 0xfda04cc13f020e 0x2c44c807d068e) (w 0xe041ac407d800e 0x18cc16e813c816b 0x1f603e88ec8187 0x19b410a82ad0f11))) (q (q (w 0x16340838a6681d3 0x12b4074411387f6 0x228c03e880b17f6 0x2b9c2fa40e98016) (w 0x1f428e80e882ab 0x2adc0bf83a881d3 0x13cc05b41a7800e 0x72203ec07d01d2)) (q (w 0x228c47684f50cda 0x226205bc07d0016 0x2c03e80b70076 0xf7401d87f681d3) (w 0x2c03e80b701d2 0x1f61cd8b4a8017 0x13c449a8c370011 0x3a60038274816f)))) (q (q (q (w 0x287a0e4c0070755 0x1c15d41d9800e 0x91e0038a9483db 0x252213ac00715fd) (w 0x1c5b64295800e 0xb060038b7e8577 0x2a7a159c0070565 0x1c67542cb800e)) (q (w 0xc7e0038d08861f 0x2b8a190c0071a15 0x1c68c4339800e 0xaa600382a886b3) (w 0x3282130c00704c1 0x1c2014365800e 0xa06003828086d3 0x732114c0070451))) (q (q (w 0x1c05641cd800e 0xbee00382fa815b 0x9ca120c0070481 0x19b40e54007800e) (w 0x9ce0e282c28397 0xc203ec07d0335 0x21c0ff4031885a 0x21e2d682910792)) (q (w 0x6ac0bf81c907c5 0x4ac03e417f83b2 0x7140d382fa80fb 0x9541c4825c834f) (w 0x9562d888f083ff 0xa0a12ec5b11109 0xb8419c42838c46 0xd4c30a89e28523))))) (q (q (q (q (w 0xbee0b688868587 0x1dc1a9c37117dd 0x28c2ed847a80ef 0x247428889128147) (w 0x2ffc5c786e1083a 0x2cc387438986fa 0x1a6c39d813b003a 0x38c2c4826d09a2)) (q (w 0x313a1c7c439098e 0x1c321c9c461095a 0x321448d866d05c6 0x1ba447689450192) (w 0x22fc44687410dea 0x1fa407188a31206 0x244a1cdc00b11c2 0x1a641d4c91d13d2))) (q (q (w 0x2514336812307b2 0x23841cd83b111da 0x1fa400588d31146 0x5840c981488737) (w 0x6ac1d882e70576 0x19b410a859c8327 0x2a1440585590357 0x3ec47689450cda)) (q (w 0xe6c082888d0762 0x141c45188e10fd2 0xea437042e78016 0x4141f283731236) (w 0x2c47082e30cda 0x2f54377439b8fd2 0xafc642890b0a86 0x131c1cd83950772)))) (q (q (q (w 0x1fa44708903117e 0x202a15fc00b111a 0x19b415f82ab06ca 0x228c47f88ed128a) (w 0x90416f81c8857f 0x18444ce85ed0f12 0x34b41b282ab05c6 0x23b425f866d1016)) (q (w 0x10e445182bf159e 0x17cc3c442ab85ce 0x7dc47b85ad076e 0x22fc1f2824106e6) (w 0x19b400588e11206 0x64c6528d22857f 0x64e15d83df02c2 0x202c18f8d2d057e))) (q (q (w 0xec43368123097e 0x902091c7e901c6 0xc7c0c9866d18d2 0x48c47f8acf1016) (w 0xec44768945097e 0x228c17384390556 0x23842da888c8247 0x48c1be87e90016)) (q (w 0x1f2c13e86d48327 0xf04058424187ae 0x1fa4071813e8163 0x2cac13d824084fb) (w 0x248c49887070c86 0x9f434d86990d42 0x240c45f86370a1a 0x48c1be800b11c2)))))) (q (q (q (q (q (w 0xf141b6824c8483 0x348c190424d8cc2 0x25c26280c51432 0x242c12080591976) (w 0x142c3f48193049a 0x9f6476880b035a 0x248c06c805302b5 0x1bbc546829f1326)) (q (w 0x179c1ce8b6f03aa 0x18dc1be82eb020a 0x36607187e880a7 0x1f2c13f827b0da9) (w 0x9b449887070086 0x1a6c34c86a11326 0x56e1be813b03a6 0x2c0e9c5070a71))) (q (q (w 0x131440581ad0a16 0x9f40d087c511da 0x2f4213ec1230fd2 0x1314330829f8a0e) (w 0xaee157816c8557 0xac0b18af10f11 0x4c0498c7b02e2 0x29d404d80ab0092)) (q (w 0xce4023801385c2 0x223406c815b01f6 0x6843e284c50576 0x143440581ad0482) (w 0x2c4708903117e 0x234c037850b11da 0xf2c13e82a10fd2 0x2e6c0c9402b8246)))) (q (q (q (w 0x202c049c24d0556 0x1fa4005802b1216 0xae28588ed0246 0x1c1c13c8929036d) (w 0x1a6c350899304da 0x38c055c37d027e 0xfbc5a4839f0732 0x234c48188bf01b3)) (q (w 0x1fa4015863706fa 0x64e00588e10246 0x48469181e9012d 0x74e0d681d2836f) (w 0x1734181827f01ed 0x264c491826d10ca 0x9645be40f786fa 0x1e6c13d890d090e))) (q (q (w 0x3da0f4c7030e76 0x5c426381e901ae 0xdc404e80c10316 0x1f1426282e503a6) (w 0x22fc31b81930342 0x1fa400588d311c2 0x6b4015812306fa 0x24a060c8ed1016)) (q (w 0x30448580938a46 0x23b409187e90016 0xdf406c40c19016 0x78c14240d98c6e) (w 0x24c405a8303054a 0xdf434d86991326 0x13140d6801282e3 0x4e0d6804718e2))))) (q (q (q (q (w 0x3ec07181710275 0x3640d087c50026 0x22fc0be888d1016 0x2c46988e11206) (w 0xa8401588ed0fd2 0x4e09183cb0182 0x48c3f4800b0125 0x202c009890b11da)) (q (w 0x11e28b83388027 0x202c1da80c5036e 0x2c470817d111a 0x1bc02c802b0246) (w 0x4c65d84c511a6 0xa7a015c8ed0fd2 0x4c65d84c50016 0xac48586610fd2))) (q (q (w 0x7dc47b401391da 0x1a6c1ba88588057 0x24e071813f0fce 0x224a060c37d0469) (w 0x4e43af801b003a 0x38c1be80930182 0x6e22f86df098e 0x2c1c227847102c9)) (q (w 0x26c1708d151676 0x4144468339003b 0x6843e2853901f6 0x12fc28581ad0036) (w 0x10e4405850d11da 0x240c00588e10026 0x24e09187e9117e 0x22341878d23032d)))) (q (q (q (w 0x14c062809702c6 0x6c0d087c504be 0x24c0ad80590872 0x142c0d680e30a1a) (w 0x202c47088ed097e 0x1fa4091800b0026 0x19e2060c8bf1206 0xbf413086e106c6)) (q (w 0x19d406382ef160e 0x56c060805b00c6 0x6c0d087c50126 0x131c39286d70d52) (w 0x143447684bf01c6 0x1fa44708903117e 0x4c405837d0872 0x2232049c1230016))) (q (q (w 0x1fa44708ccf049a 0x2c405837d0a16 0x23b4049890b0246 0x14f2060c7e901c6) (w 0x23b433084bf033e 0x4c28580931216 0x264c1d640938182 0x5041628703007a)) (q (w 0x18433a867b0d9e 0x314023403d86fa 0x11e3e284bf04be 0x18c33a835f0d9d) (w 0x16401e80470542 0x1bec07d81030156 0xf2c48188bf1256 0x202c00588e10026))))))) (q (q (q (q (q (q (w 0xe7c02e888d11da 0xdf43f48b170732 0xf648581230126 0x1f1441681b7008d) (w 0xce400e8538808f 0x6843e281ad097e 0x23840be888d007a 0x202c47680930016)) (q (w 0x48c48587e90026 0x1762ea8356803b 0x78c449835118e1 0x741b8805d11ee) (w 0x1f1425f837d098e 0x5f444680470542 0x68400588e11216 0x23b404987e9007a))) (q (q (w 0x48c1e580131016 0x1a1405a8786803b 0x2934489839f0e86 0x3ec0908b070572) (w 0x11c0b888d1003a 0x240c45f817d111a 0x23b425f837d1016 0x24c00588e10026)) (q (w 0xf40d087c51216 0x14f200ec1230fd2 0x198425f81ad0a46 0x74476880b0026) (w 0x332009c7e901c6 0x1aa433d84cb02ba 0x91a00ec2630da6 0xf60ec817f059a)))) (q (q (q (w 0x10642c8820b0585 0x2784323404785d6 0xcf4110832a80bb 0x1fe03f8bea80c3) (w 0xd3c336803d1015 0xf647680131146 0x2b2049c08501a5 0x1592051caf10146)) (q (w 0x7cc2eb822d0fae 0x34e2055c30d02f6 0xaca056c0a1132e 0x148c01480c182c6) (w 0x2ac47b80ad01ae 0xbd466e878f01d2 0x1984291836d16ce 0x4c09883a31216))) (q (q (w 0x202c4768903117e 0x2384446803d11a6 0xc3401940ab8016 0x514017822d11ee) (w 0x2ac07d80d3022a 0x148c5b382f511fe 0x4c41d1890b0cc2 0x240c47688bf0026)) (q (w 0xf4469800b11c2 0x2fe40024033911a 0x242c291880b0066 0x22fc00981310746) (w 0x23b4446803d1206 0x1794469800b11c2 0xe8c485880b0cc2 0x238448188bf11a6))))) (q (q (q (q (w 0x2c47680130262 0x34aa019c88d007a 0x1b8449880ab8caa 0x23b400980d70142) (w 0x248c67a860c818f 0x75437782b90bbe 0xa9c07d84df16de 0x242c1be8637018e)) (q (w 0xf2c17581b3074a 0x2a425f888d007a 0x23b4009803309fa 0x7cc5dc88f68067) (w 0xc3c16c825303b6 0x53c62b821f064a 0xcf466e8d031016 0xcc03088ff098e))) (q (q (w 0x234c00588e10026 0xf60098033022e 0x202c0af8c5701a9 0xf4002811100f2) (w 0x32002c0130066 0x244646400d862e 0xcc19e800509fa 0x1092002c8ed0026)) (q (w 0x3043c440338832 0xdcc111403d86e2 0xe541d083e50d9e 0x1bdc342831505ae) (w 0x285426c82050e86 0x1e8a030c4c705d6 0x166432788ff1906 0x175430786130bbe)))) (q (q (q (w 0x24647684b9000a 0xf4c37080cb0d95 0x18dc1d0809111ee 0x142c03088a10d4e) (w 0xe8c451866d042a 0x4c40581bf0262 0x25b445f890311d6 0x1400588e1098e)) (q (w 0x1afa054c2eb11da 0x166411d88ff069a 0x184c18885df0b16 0x23842ea80910c1e) (w 0x23b425c80050016 0x24433b88f68123 0x1b431b80a9057a 0x85428580611142))) (q (q (w 0x4c41d188a30cda 0x23ac009880b037e 0x131c4b688bf1206 0x23b4002800b11c2) (w 0x6341f2406185d6 0x8540308373066e 0x6fc1c98369007a 0xe8c451866d1016)) (q (w 0x2c47080130262 0x18647688bf1206 0x18401e81bd0f89 0xd940a681470726) (w 0x228c476880b0cda 0x238400981310746 0xf645f89030016 0xf2030c1bf05a1)))))) (q (q (q (q (q (w 0x19b41b28061028a 0x22fc48583a31146 0x202c00981311206 0x238444688ed11a6) (w 0x332c0d5403d8016 0x1c92030c5230772 0x15cc00c87430166 0x23dc0f1804101ba)) (q (w 0x22fc52388ff06fe 0x234c475896d1206 0x2384263888d05d6 0x6601e80050016) (w 0x6fc00c80fb00c1 0xf400988ed1016 0x23fc2c880328033 0x3314250806d058e))) (q (q (w 0x23f4014853d0f8a 0x228c019c5230cc2 0x202c0df803d0032 0x4c00588e1111a) (w 0x6646988ed000a 0x4c62b814715c1 0x158c306403d91fe 0x5340bb8035050e)) (q (w 0x54192809f03fa 0x2bc24e8c570456 0x2fe4256846902d2 0x148419085d704d2) (w 0x23dc0df81170162 0x202c1ac88a30072 0x1644009801911da 0x242c469800511fe)))) (q (q (q (w 0x2e4201ac00b11c2 0xf3c381892304ce 0xc8413b8035072a 0x6fc23e85210162) (w 0x18dc45f8039058e 0x228c00588e106fa 0x45c476880b06b2 0x234c00288ff0b22)) (q (w 0xd600c80131216 0x219448e810b1631 0x230438b8715006e 0x28c1fc8509088a) (w 0x34dc3c484b90baa 0x164420c81bf0616 0xdf446984c7000a 0xd64451800b11c2))) (q (q (w 0x2fe400c811711da 0x2e4201bc80b0026 0x328c4918187072e 0x9dc38087031262) (w 0x18dc1ca830f079e 0x77459a406186fa 0x19fc36487a1047a 0x22fc285890d0e86)) (q (w 0x142c88637098e 0x228c00588e111a6 0x64476880b06b2 0xd424840918026) (w 0x23dc03681bf006e 0xb1c01c8061022e 0x4c40583591146 0x2c47088ed0032))))) (q (q (q (q (w 0x164404888bf1206 0x242c47f88d3000a 0x26c1708048806b 0x45c5fc833900fe) (w 0x191c24184a4806f 0x1c6c3d083f9087e 0x175439f867f08f6 0x142c1b8890d013a)) (q (w 0x131c01c88f7006e 0x242c31b8903117e 0x6440583591146 0x2c47084190026) (w 0x234c00288ff0b22 0x23b401a87c5098a 0xa241548176806b 0x175c01e860d0896))) (q (q (w 0x202c0df859919ce 0x6400981170ace 0x17ac47684ad08c2 0xfec618403d806a) (w 0x14e2024c593192a 0x2d1419084ad007a 0x202c0df80350b32 0x64009811711da)) (q (w 0xf3c4b58b00807b 0x13c541858680c3 0x177c03083950336 0x23dc2cc803d16aa) (w 0x1b401a837d0092 0x1f1408b82c711a6 0xd64451800b037e 0x242c47680051016)))) (q (q (q (w 0x96a01ec0190026 0xe7c1cc879b1246 0x177c13b806116fa 0x16645a28b5501d2) (w 0x14840a4804911ee 0xd431b837d0a16 0x45c16388d300da 0x228c00581bf0f8a)) (q (w 0x23b4002880b06b2 0xf400c80131216 0xd140c5826e806b 0x27401f8c570f02) (w 0x641ac803706e2 0x1314009880b037e 0x93201ac8ed006a 0xd400c80378a46))) (q (q (w 0x34aa00cc8ed1016 0x4c00c88ed097e 0xf64ae816c806b 0xfcc47f80870055) (w 0x240c45f80d718ae 0xdf4002800b11c2 0xdc45ad866d1146 0x202c25f84fd006a)) (q (w 0xae009801911da 0xac0a881bb13cd 0x228c163803d111a 0xdac5ad80d30cda) (w 0x22fc005803506e2 0x1f1448584fd000a 0x23b440581bf097e 0x11ba015c0130032)))))))) (q (q (q (q (q (q (w 0x315c0ac403589fa 0x1dc62b403d975e 0xf4117811702a2 0x130427e8005006a) (w 0xac0e38019011a 0xe94405801311da 0x1647680130032 0x227a009c06f00e1)) (q (w 0x226a00cc7e50076 0x1f72015c7e10076 0xec44a403581de 0x684029403b8fb6) (w 0x52010c1050042 0x255409389550242 0xcfc33581a6807b 0x1b846558388807f))) (q (q (w 0xbac5ff810501a2 0xc0a024c4c70616 0x32d413688650aae 0xbb459a8aa50f36) (w 0x18dc1be8543180e 0x290c050404f898e 0x7fa029c2eb0416 0x1860eb827504ca)) (q (w 0xef4000806d8616 0x140c17180fd0cd2 0x3c09880df0872 0x22040058005112e) (w 0xfc3ff40778016 0x3c21c850300ee 0x2c098889701be 0x346c308403f800a)))) (q (q (q (w 0x1ee426282e51892 0x1ffc34d879b0716 0xef4071863701ee 0x2c01f88d70cce) (w 0x23f43dc4077800a 0x2ffc37486a10716 0x2c471803f11ae 0x674440408780ee)) (q (w 0x199c03b88e3010e 0x1de002800b11ae 0x2fc47185230a6d 0x2aac19f888117fe) (w 0x1dc46384fb097e 0xef401f88d70cce 0x37a01fc00b000a 0x2c002889703e2))) (q (q (w 0xd540044077807e 0x21e62480bb0a2e 0x2c00281f1007d 0x1b4432888e2811b) (w 0xc0c1fc80bf08a6 0x188c46c81e30776 0x231c2db84fb097e 0xdf446b8667011a)) (q (w 0x236c071803f00ee 0xfe00280010016 0x18203bc33f0709 0x140c1de80618002) (w 0x10e40058131001e 0xb8c002834701be 0x16340358a3e811b 0x1e9c20c854307f6))))) (q (q (q (q (w 0xc742e788051006 0x2340d386230396 0xfc1de80010c8a 0x3c281834705c6) (w 0x37c21c800b0262 0xd1c030408d800a 0x2c3c29a810880c3 0x1ac1d7409185c6)) (q (w 0xc7420c85430b1a 0x240447c881d0f8e 0x18431181cb0122 0xd1c21c8503011a) (w 0x2c06f800f05c6 0x141de81310002 0x18644c800f807e 0xde41c082110039))) (q (q (w 0x2e3c52d873b07fa 0x38c20c8b191286 0x131c175860b020a 0x22744488d131176) (w 0x21e444f80050002 0x76030800f007e 0x1ccc20c81811821 0x22542a1858d0e5e)) (q (w 0x2aac44d8a03153a 0x74185833f0c46 0x3c448889d00c2 0x38c26380050002) (w 0x3e00289c3007e 0x115a00ec5ef0011 0x2240048437080e 0xf425482370006)))) (q (q (q (w 0xef40008243078a 0x84024403d867e 0x3c44188e711d2 0x860028001007e) (w 0x8ca030c37d12a1 0x1cec3cd813f090e 0x38c26380f70d36 0xe1c3d840898c6e)) (q (w 0x2240f481a10a16 0x1fd40d6880901ee 0x18dc03088871112 0x38c26380050002) (w 0x344007803f06fa 0x12409240898042 0x1b843748cab0e82 0x131c1758bff020a))) (q (q (w 0x76c006404981c6 0x44c5318003110a 0x58c250806b172e 0xa40c1853d0f62) (w 0x148c21c80e311fa 0xa5416c87f5035a 0x3ec1be852316ce 0x131c1de84191802)) (q (w 0x223c443802101c6 0x3c06880010092 0xe0028089007e 0x21fc00281b50fe9) (w 0x12444780210006 0x22401f800f01a2 0xb045c0801c8007 0x1ec429184c506c2)))))) (q (q (w 0xc0cf81a10fea 0x840448049111e 0x141de803f01a2 0xe9c3a14003801e) (w 0x143420e804f09ae 0x23a447284390036 0x2c03b88e7115e 0x131c1de81310002)) (q (w 0x14001862301c6 0x4e2006c03f001e 0x1c0c34d83d11596 0xc0c2ab88ca803b) (w 0x264c07b886504da 0x18dc0068aab003a 0x188c007837d01c6 0x360028003067e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,1153021563722072089),(2,2031669),(3,12483698728),(4,14631420108),(5,1761333),(6,9445304952031709233177),(7,35187929186329),(8,123709488177312),(9,257515709381291299040158490644),(10,9798992004),(12,136896378830872),(13,21103644583928670105179948519207993369),(14,1030021730024939759599079333908),(15,15034138648),(16,1008906375646216217),(18,100609676443681),(19,689131016531509288),(21,1121521658252230680),(22,136901613223976),(23,463926292795432982),(24,1040450275608486041),(25,42374172960347279566949190285266444329),(26,14362001432),(27,140202833535133),(28,2576123542325499992171374627430441),(29,1121506263210393624),(30,77380661416327827502325800),(31,5771796505),(32,454903698095939604),(33,169328750534676),(35,2576121063724821755387402550419497),(36,38084373348602957691002905),(37,981897979001708685),(38,8560081975006121230376),(40,1148524020133584948),(41,38387195094807876370505748),(42,255046176679795873351960272937),(43,140202833797277),(46,38387896273766103323918406),(47,89464348038160787060326407),(48,4685864843627626668057),(50,123622995561076170835623961),(52,8301741978034784763944),(54,5192871332234592576948291330564136),(56,257515709381291294091886362632),(58,79723788034088),(59,5192913422800354390781193807396904),(60,84121834545192),(61,7969898764533436194951),(62,69521425950593788386140320),(63,1116976830026489993),(64,79723788017704),(65,11474446829279905333310),(66,84121834528808),(67,633902075463985433725654769809),(69,4784072009169352623995237622933872662569598980),(71,110510650499112),(73,1116976830361968680),(74,1010274537090788463253834580034),(75,8301741978034516303912),(76,255046176163196949151590023176),(80,1387144423049437204),(82,5192928266292544578402458415448116),(85,945854199766134695223445954615),(86,30528587007536722740682772),(90,1387137825308483604),(91,1013428127350202518),(92,1008889889078911009),(93,140752589545617),(94,983027757818548724374880436228),(95,6267898462954479821070139384143925),(97,8052809881137044397161287738605572),(98,7674624743720103247912),(100,32039744282049511516610585),(101,18924920855),(103,4624840046958788058131018287587369),(104,1491011),(105,136349710737540),(111,16711688264),(115,1918569481602930360324),(116,12483674284),(117,84122639949876),(118,86321663205428),(120,86321931657268),(121,6936804518167793008680),(122,86321663090740),(123,1032478867695022793332814454804),(124,2398355982999265525792),(131,15385048483765621792793),(134,124826276821139776546201682),(135,10268893316),(141,68010047175511386971242548),(142,767554863178799545422083964932),(150,968374534258720808),(151,106115556941876),(160,1000352270494106844473350889489),(161,828762946817548328),(165,9445746397715199631513),(170,9372022476213056897207),(178,999912380665405587),(179,122060489056413),(181,67103057689934427164221585),(182,4685932397622037225513),(183,7969700589106730508421),(188,9445746397715736273049),(190,4685896380920317272089),(192,68623504908040331697814292930874253321),(194,101717106917416),(196,846764701413171252),(199,140752589037663),(200,2398346968101550194705),(204,314468809722755134034704408601),(215,6288240255592839508152576035201046),(216,15237582620316653862974),(218,1148554809278275741),(221,100615851245715),(224,38387896246749454301323311),(225,7181238336),(228,12953575596),(230,123708011642932),(231,548888),(232,1044962114592628775),(239,136896043286552),(242,13134550210374361489413),(243,11437445230550092996630),(244,8437796860302040246699798028623932),(245,4501460453284643151904),(246,103915527053364),(247,95118829191208),(250,90718635196456),(251,2150190464163756829283814291611668),(252,31133049957863237821300743),(253,828757449729155124),(256,1878060425154437193),(259,15237402456538739040278),(260,8302034751047588880529),(265,14130777953351474946080),(267,14093884487746661662782),(268,32039744282058307676782631),(269,100617059360808),(270,1040432680737505320),(271,100616522227752),(275,8782597827190084324398411068735513),(276,140754602877100),(280,119687567144357779625836561),(287,7637857366808617689224),(290,9150598480989296730164),(292,101716033871912),(293,127005875363990),(295,12953264180),(296,103915459944500),(298,69521646802546086824452121),(299,9150449853405433364521),(300,499955638966173742),(302,68915486661669156404142105),(304,12483698833),(309,1441255788969967664),(310,1878060422603907092),(312,477433793075593282),(313,77380403053824954267607197),(317,14094753694018206924847),(320,1153027620231151773),(321,75263011833414845580353577),(325,846777896022474804),(326,31133566345106709893292054),(327,6383316631413488566420),(328,8191178624776166097041),(329,1876020),(330,1153061707238981804),(331,15906668685),(333,106115287646248),(334,101717107744820),(338,210015244501039),(342,15101288605),(343,3800421132487614603289),(344,7084382990301290471465),(346,31435871794170938729480228),(347,1153045214162133149),(357,77379554359465331444269213),(359,11879702568),(361,8301904131263823208608),(365,140202833797321),(366,14647012062339038109700),(369,12953460776),(370,11879456808),(372,8301940143016330559528),(377,1117010918040322100),(378,17114652897),(379,69293230073153816955446648006699687957),(380,118208037281844),(381,69519949814697239953973289),(383,123709689569486),(384,65289410679057909309022260),(386,77380403053824404444414104),(387,9408956494008879915160),(388,65289927187891973176582196),(391,12819292332),(393,8377402720568368475406257415856166),(397,1148554259522568344),(400,67102135280663800793243798),(401,106115288719412),(406,15638257704),(407,633902075463985422179507765422),(408,86321730314292),(409,85772107948053),(410,105563585749045),(412,8191178622027387027601),(415,136901614297128),(417,68008866462291280396353588),(420,101715093651496),(421,1013398437045379093),(425,9150598489237312077969),(426,5192925802200968673070121735135377),(429,84633957858827069777190932),(430,38387896273750158727315488),(432,1148541614735728785),(434,140750441873565),(435,108202919607636519910301769),(437,8301998716202987495557),(438,1153045214564819101),(439,89464532510094128935411720),(440,136354543165644),(445,114861382642569566633762860),(449,32039744304573557101486084),(451,140752589668497),(454,6936696433976565342260),(455,4077031757422695357804096025468950),(456,1121520016770203793),(457,1153057859149881501),(465,2576128489248920742985838897831960),(466,140202833682585),(474,981871040161447976),(478,16712015912),(479,1032566819040810269694694506516),(481,2109625644049759195789689912344598),(486,3800484180133484503060),(499,314468810313028420897580851225),(500,136904298405928),(504,812120100794327292644304298005),(523,15385156547615750807578),(528,12027736546106405347334),(532,103374594950229797806350343),(545,1531279404146696212),(552,4685968442364122513478),(554,1000352270494106844472881258528),(559,224307486244930),(570,9445804950009255690412),(579,14094852773211485651023),(582,1153045214162182304),(591,8781663611061588770958),(594,477426095957229584),(612,477427195468365828),(618,2039860),(623,11437553318590417354774),(697,1787965339506745350),(702,141304291860606),(720,127008023109782),(735,9150634525732254580777),(741,99139628415836901037383697),(745,200118431940652),(756,136899399024664),(773,3800421137435417001991),(788,732894054785826105828500078600),(808,9445881510102470025350),(826,1787965337157812228),(829,1823994134176776196),(830,1842008532686258180),(831,3514711),(834,3547445),(835,139654687866980),(836,136349643423831),(846,2398355975300804952081),(849,3547417),(853,3350811),(856,3350817),(865,257511175503540295367743766536),(866,3481897),(868,3547433),(870,213862125781058),(871,1783483730447679532),(872,8560262142083443753095),(879,222658218803266),(888,3137847),(891,3547447),(900,3547457),(901,3252551),(903,3911160146474947878916),(904,3252585),(908,3449161),(909,3481929),(914,217710416478274),(926,3449175),(937,3416421),(943,15089828501747556081668),(953,1441187617906565137),(960,8301958157414907936913),(962,1153045214161264673),(963,51177427936563469212387987541813526534),(967,9408839379524223475862),(968,7969898747490334834833),(1020,1153058408905646240),(1031,1148545463630962895),(1033,12101519019901194674201),(1035,1153058407294894233),(1037,2398355975300804935697),(1038,1144039663100477509),(1068,14905541226988472623148),(1074,1878038432035807252),(1097,3025572305851933556756),(1114,1396163717401862163),(1116,1396149973036507155),(1135,127006345191559),(1154,1711434935388610605),(1158,12618036868861838114889),(1160,210015244501054),(1161,188022797295638),(1163,10330568516987066195975),(1166,3383639),(1168,3383607),(1169,3416445),(1171,31133049917337439318515734),(1176,3383679),(1183,136904834859108),(1184,14563213336),(1190,17114521793),(1195,3416405),(1196,115758705980227952252215369),(1200,101709120864280),(1208,314468810017979604806708379654),(1216,3911061060685136248876),(1218,136902620020788),(1225,3416373),(1238,123709488152729),(1239,3383655),(1259,140204444491959),(1265,38387896201690914952200230),(1267,1117003218775326857),(1271,31133049917345685655724052),(1272,11806488200064608370720),(1274,154487692648470),(1275,3210048754887929675801),(1278,186923621056532),(1291,10805075984),(1292,936844940499099784),(1296,3468379716618840883220),(1299,106115221610646),(1307,812120100536059364813488463895),(1311,267426484283635815526437519368),(1315,31133049917338539434254358),(1319,30528587007531224242790420),(1320,154486887186452),(1321,1823994134646661126),(1343,31133566412661804285370376),(1345,113260906021007),(1351,13134545706773056495657),(1362,4685972950910142726188),(1365,136904298799288),(1377,7969822190145161576581),(1380,62871559003799854209179781),(1384,1148524020201087142),(1398,74961001721437225607209108),(1403,13208332683068834390054),(1405,8781650092015966797969),(1408,210015244632126),(1411,74961075566961964667256977),(1412,136353871487108),(1413,1720444884831576111),(1416,1396146124343336982),(1420,12618036865013211799574),(1421,1261030437799796741),(1426,118210252169382),(1427,210015244607582),(1428,99135754491495030974652441),(1429,1441221704109482016),(1432,10920940888539839766533),(1433,144297005303195792164361974720168275910664),(1434,945824577910272770927453806636),(1436,4685968444562810036279),(1444,38387896201692564689485856),(1453,1153045214162190493),(1456,4685864851325416120375),(1457,828762948495523990),(1459,140754602934447),(1470,210015244632158),(1472,1153045214564819104),(1484,68010157747887788702957702),(1488,1261030437330010117),(1490,10330505479785952755729),(1496,1121522216397897912),(1504,14130674378808127684616),(1505,9445854485755523735705),(1510,12617964804669589348377),(1532,122056328028307),(1533,1013431975909269661),(1546,1013431976446238880),(1548,8302034751047589240992),(1549,314468810017979600957679714348),(1554,8302007711856162185364),(1555,68010047175511386971357332),(1563,1013430327178879126),(1564,14093884496544365289527),(1572,1153045214564425873),(1573,15237433991081979469849),(1574,7181353014),(1592,101167352086678),(1609,99135754523020228232028167),(1613,108211478896886720404004943),(1622,11363487112520941248532),(1625,1153045213155139737),(1627,855785096552431751),(1629,1117002668414541833),(1633,12101532538946816909380),(1646,1319065),(1650,16710983780),(1659,3911061037592707383300),(1660,123157584470148),(1661,1842008533156143110),(1671,314468810017979600958149599278),(1672,14020966714974589665325),(1681,136351724003460),(1685,1013431975909335193),(1686,1153045214363517085),(1692,1531279404482240532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755665 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xa603b803d11dd 0xc1de81310016 0x1cba01ec00d000a 0x34e42c680990302) (w 0x230c48088f90a86 0xc2c00089d701c6 0x1ae4eb88d4809f 0x3401e8aab009e)) (q (w 0xc19f8623007e 0x8fc197400d800a 0x130c04782e51432 0xef400080770172) (w 0x142c624403d833e 0x22dc40287bf03d2 0x2bdc1c387bc809f 0x3ec285832b0406))) (q (q (w 0x1d740278b19121a 0x131c00080f70e76 0xcfc311837d01c6 0xf401f86370342) (w 0x3c001800d0c8a 0x13e00580050262 0xb9405d81550c21 0x2aac02787b7098a)) (q (w 0x40058645007a 0xc1de833f0262 0x3c00681a1000a 0xa61de8028807b) (w 0xbc2c68717146d 0x23e440e8419020e 0x1ac00089d71202 0x3401e80291556)))) (q (q (q (w 0x2c001833f0c46 0xe002803f0262 0x1400186670041 0x38c07b801c801b) (w 0xdf4002800d067e 0x239a00ec637001e 0x107422840218002 0x131c00d850d0bc2)) (q (w 0x7401088af11d2 0x140018667001e 0x1294220401d807e 0x2c6424383fb026a) (w 0x1c5c39d879b11ca 0x131c07180f70c46 0x68431b803f0832 0x23a4457800111ce))) (q (q (w 0x140018667003a 0x33e46384021801e 0x130c0478ac9018a 0x2e417280211192) (w 0x4c400e819f1002 0xcfc0018667001e 0x196c2be8005001a 0x221a001c0050006)) (q (w 0x401f88fb0192 0x1c92006c003000a 0x19d448e89af1936 0x4fc03883fd0d32) (w 0x3fc08180e313de 0x164403780d1124e 0xc15788890832 0x128c392400f807e))))) (q (q (q (q (w 0x243439f871b1652 0x1abc00ec1a512e2 0x7e407f83fd0cea 0x131c071892713de) (w 0xabc20c8889001e 0x344001800d0b22 0x2aac44c400d807e 0x3406f88950562)) (q (w 0x360018131000a 0x14000800305f6 0xabc311825c801f 0xfc002800f0043) (w 0x417d400f8006 0xf9c4414029800a 0x18443f403d91d2 0x3c014803d1556))) (q (q (w 0x1400683cb0562 0x36001803f0262 0x14000862304a9 0x14010800f8006) (w 0x226a010c003007e 0x21e40828623051a 0x37c01f8001113a 0xa600180050042)) (q (w 0x3401f80d10091 0x21fa01ec8830052 0xa401e8aab0092 0x3401080df0562) (w 0xfc098800501a2 0x2564593400d8006 0x1e1a010c5c50b8e 0x9b43d0836f04f6)))) (q (q (q (w 0x19fc38486c90d0a 0xa61be87430e76 0x2a9422f85c706cd 0x26bc02180b51936) (w 0x1a6c34c8993123a 0x16440378013027e 0x164400e40138832 0x4c33a86af0832)) (q (w 0x131c0fc83fd0cfa 0x38c4f7892701fe 0x1044f78ce507da 0xc002800f01c6) (w 0x2d6c19a400f807e 0x13ec311889b03ee 0x226425f80e30cce 0x22540e1889d1122))) (q (q (w 0xc000800f01be 0x22007c03f000a 0x21a009c3551a5a 0x201449f87bf0cce) (w 0x1400088e704aa 0xdf40c880410c8a 0x7600180e3001e 0x131c4b880291219)) (q (w 0x199c0c740298b22 0x8647480210f82 0x3fc01083ed0051 0x164449389ef03f2) (w 0x38c1be8191003a 0xfc002806f098e 0xe4200ec00f0006 0x1efc010c4fb035a)))))) (q (q (q (q (q (w 0x447388cd100a 0xdf40c8801d000a 0xa600180e3001e 0x2ec26285ab0025) (w 0x1ff43db88cb0cce 0x172009c0011192 0xf628685e1083a 0x1a1413b879506f5)) (q (w 0x78467c83030672 0x174a00bc37d002e 0x1d7c449838f03ba 0x1db422f84c70e1e) (w 0x10e071837d0d9a 0x1b1426b862916f9 0x1b9c48e8931021a 0x5c181850b0dc2))) (q (q (w 0x1eec021806303c2 0x1db40fb81911002 0x131c31b803d0d9a 0x1fe200bc0e306fa) (w 0x4c0cf80170cce 0x3400281f70036 0xdf40c8801d0c8a 0xa401e800301c6)) (q (w 0xfc2638637001e 0x201c01087c08027 0xe4200bc8cf11d2 0x22bc3d98a1709f6) (w 0x64400b8013114e 0x38c00e8003000a 0x200a007c00f06fa 0x19a419d862306ca)))) (q (q (q (w 0x1421c80410506 0x38c00680030262 0x114c36886508027 0x188c44d83cd07f2) (w 0x196c44c84fb097e 0x2254452889d0b6e 0x2c071801301be 0x3c00280030002)) (q (w 0x431188f08027 0x188c0024017800a 0x230c0fb86868037 0xc0008901120e) (w 0xdf4071800f000a 0x2392007c013007e 0x23a445781f70036 0xc00089d711ce))) (q (q (w 0xfc1be80e3001a 0xe002800f0026 0xd400280550bd1 0x2402006c00b0006) (w 0x3e002800102da 0xe74023878501f1 0x142c0a540138416 0xbac1ce863713c6)) (q (w 0x1b451387d2803b 0x6c3f0802f01f6 0xd44b087d505c6 0xfa43f183bd0cce) (w 0x14000800b003e 0x11402640218006 0x6545cc828f1506 0xa54003816306c2))))) (q (q (q (q (w 0x2e045b3878f0012 0xd2c1998523101e 0xe8c05687eb01ae 0x1f941de8667039e) (w 0x1f8401780fb0042 0xfa43f180350036 0x14000800b003e 0xbdc43240078006)) (q (w 0xad457b875d0ea6 0x1f4c19f832b0406 0xbc2c680fb000e 0x6c3f083fb0a86) (w 0xfa43f1802106fa 0x7c01a84c70002 0x1e002800b0006 0x199c5e1848d05fd))) (q (q (w 0x834045402189fe 0x39415a87510eae 0x78c547854301ba 0x6c015804107f6) (w 0x1400c81df0b22 0x2c0018007006a 0x400687e28033 0x5e2006c003000a)) (q (w 0x23e406780298a46 0x5c20c80130036 0xd4185837d0cce 0x1c00c800d09fe) (w 0x2c001801f000a 0x2014014800e8027 0x3427f801300aa 0x1c00286670002)))) (q (q (q (w 0xc01a8019003e 0x32b41bd400d8016 0x1c5c342800f9246 0x3a009c6370e3e) (w 0x14f2007c6371326 0x115428581a30b96 0x4c007870303d2 0x6b42c8841906fa)) (q (w 0x7c33380070f92 0x1b7c3b8845f0d62 0x1f8c2638019007a 0x73c31b80050002) (w 0x2c00180350fca 0x17c0ee837a801f 0x1c7c38b86c91246 0x3c26785731926))) (q (q (w 0x73c39286df0ee2 0xf400385910fca 0x43f184c70032 0xc01a8637000a) (w 0xdc3e4400f8016 0x2c00687d3003e 0x3c006c7eb0006 0xe4006400f8006)) (q (w 0x43f18591001e 0x2c0018035000a 0x22003c019000e 0x150424684b90a2e) (w 0x13fc3338cdd0a76 0xc00f8005000e 0x145401040078016 0x6fc27f86670a76))))))) (q (q (q (q (q (q (w 0x2c001801e801b 0x1400185e8801f 0x2841a585408027 0x13ec19f80bf0fa6) (w 0x3c3338aab097e 0x16dc06f87d50fd6 0x1400380030fb6 0x3c0da87c8802f)) (q (w 0x1400387db002e 0x199c15b40178006 0x7dc199801f1282 0x1f541be8013002e) (w 0x43f187e50fb6 0x2c0018035039e 0x4e002800701be 0xc01d8cb30fed))) (q (q (w 0x4c333800701be 0xbea00bc00f000a 0x233448088170682 0xfa433380070002) (w 0x5c0028013001e 0x3740728cf68003 0xfa417580530c16 0xf400780050026)) (q (w 0xd431b8017098e 0x309200cc00b0006 0x2ec446581f701ae 0x235400c887f0682) (w 0x13fc00381cf119e 0x3c002801307d2 0xc01a801706fa 0x1fd2001c0010016)))) (q (q (q (w 0xd0400080191966 0x3c3338003102e 0x2032005c0050026 0x3c33380031966) (w 0x7200cc0050026 0x6400588890416 0xc40b84bf0682 0x3c1f486670002)) (q (w 0x600b80050026 0x400680070ff9 0xe940028013001e 0x6009800f0002) (w 0x22001c21b064d 0x306405b4005855a 0x1cc00a40078256 0x3600084d48017))) (q (q (w 0x732007c0010525 0x248418940138002 0x419181cc802f 0x187430f83c28033) (w 0x6e20c820b148e 0x19c11c80230889 0x1fa200ec7150d7e 0x94200fc0010692)) (q (w 0x40fd40218002 0xa600083228047 0x3aa015c0010515 0x40f640398002) (w 0xfe00082f28077 0xc02020c00105f1 0x407340438002 0x11e0008308808b))))) (q (q (q (q (w 0x912024c0010661 0x41a1404d8002 0x1460008050809f 0x292029c0011309) (w 0x407640558002 0x17e000829c80bb 0x4ba030c00101e1 0x407a40638002)) (q (w 0x1ae000838c80cf 0x93a016c0010059 0x41a4406d8002 0x1ce000829a80e3) (w 0x62203bc00103e9 0x401240878002 0x2260008184804b 0x3ca045c00103dd))) (q (q (w 0x4174408d8002 0x246000811a811f 0x2a000c0010259 0x2e030815102de) (w 0xe0a00bc20b002d 0xf41ce8017003a 0x1064263820b0c6e 0x54a00bc5910036)) (q (w 0x10c08780150072 0x10bc24f401b80f6 0x7629085eb015e 0x5201cc9231a21) (w 0xe4113403d80ce 0x85c3d1879b0e12 0xd4a01cc637073a 0x1f1428584c50412)))) (q (q (q (w 0x202c082869d02fa 0xe7409888e10a0e 0x4e03980128087 0x137a033c081012d) (w 0xddc20b86ab0196 0x1ee4c0845f05e2 0x1fa2029c05311a5 0x1844054081801a)) (q (w 0x6540b183b4812f 0x6a409480a700ea 0x54011830e80eb 0x22409580410652) (w 0x17401e40018002 0x10044fe81e4807b 0x1e6c32082008133 0x3c47b409b9692))) (q (q (w 0x22410d8b62813b 0x22410f8cb68143 0x29610982a48147 0x23da053c00d11d9) (w 0x42054c00f001a 0x2b0c0134011835a 0x6cc08c804702ae 0x11e05384f500e2)) (q (w 0x23fc0188c150011 0x1643e282c714fe 0x30dc02081510016 0x147400684f500c2) (w 0x26b420981190366 0x2a4053800d1016 0x184613400b808e 0x47c02f880b0063)))))) (q (q (q (q (q (w 0x3405384f5111a 0x2e01a80810016 0x204036800d1145 0x1d400a400b8016) (w 0xb4c165403580ce 0x1cc33681c500c6 0x44405404785c6 0x6c434c4067814e)) (q (w 0xc2c068813f00eb 0x128c5e040ad873a 0xc2c0688725042e 0x2b407082dd073a) (w 0xc2c06887c51976 0x2be46983fb1206 0xd6020851d0069 0x68405780751749))) (q (q (w 0x34405380350f8a 0x19c46989030616 0x2a4005880b073a 0xc2c068803880eb) (w 0x204c23f84c88073 0x1c6404c8443088a 0x1e6c3ce89570ea6 0x1bc18580d1042e)) (q (w 0xe74080813307f6 0x34440d740398072 0x1c2437b86a31246 0x85c04cc7a30f36) (w 0x240c06886370072 0x234c03a830b073a 0xe6054800b00ce 0x14741b683930009)))) (q (q (q (w 0x1e8c10b40058cda 0xc2c068808280cf 0x228c002880a80eb 0x1600680a70072) (w 0xe631b809b1669 0xd6c34d83bf0d31 0x13c4003408391a6 0x52003c1ad0a3a)) (q (w 0x2bb40bb801d013e 0x23fc125803b0642 0x22fc041803901ae 0x18dc0f580a7035a) (w 0x1c5201cc8d3004a 0xe41388cc30362 0xe646983fb117e 0x11f401d806b1505))) (q (q (w 0x237c4c08225002a 0xe64592819b00fa 0x147401c8395073e 0x6b4020812b117e) (w 0x9431b800103d6 0x228c62680a7000e 0x34405888d007e 0x16054800b000a)) (q (w 0x11c139859311a5 0x30c11840078cda 0x1a8c59589f10ee6 0x38403381a10e12) (w 0x1d40d080ad1172 0x22343e28cbb073a 0x234c2c98001006a 0x29c00388a30022))))) (q (q (q (q (w 0x240c00280a90016 0x6006880b117e 0x6000800d11c1 0x1c404880930061) (w 0x174437b807a800b 0x111451f871f0e2e 0xbc07d804f00b2 0x29c2a181c10832)) (q (w 0x2d84054863707f6 0x12401340078002 0x1c404680d3009e 0x465fc80148017) (w 0x11d404280790a66 0x1c419685ed043a 0x2232013c00f059e 0xbc00380fb0142))) (q (q (w 0xec010802711fe 0x23c02980050016 0x240c0e780a9014e 0x1fa403688a300e2) (w 0x250400d40078002 0x202a00dc7e911a6 0x840134007800e 0x202c002800b0076)) (q (w 0x6cc00d858d11fe 0x29c3f48071000e 0x74458040058152 0x248449882070632) (w 0xc642b88b00800f 0x2e4908931040e 0xf3c36e81410591 0x1e2c4828d0f0dbe)))) (q (q (q (w 0x2a40e0800b0e02 0x143431b839d020a 0x1a200dc00102fa 0xb94124860d052e) (w 0x104c3e28585098a 0xa8c4f889f70342 0x2c042ef82591616 0x1c040be850d1016)) (q (w 0x6c47f832d000e 0x4141ce8903117e 0x1cc4518089111a 0x29c00080050c6e) (w 0x33ec69c4027801e 0x1ec5e6820f0842 0x1e7437b873d0632 0x1c2c01387a30f36))) (q (q (w 0x1cbc482872508be 0x23fc19680070f16 0x131c0be850d0036 0xe7408288bf1206) (w 0x228c00080a90c6e 0x14044888d00e6 0x15b42b589f6804f 0x306c37b81e68063)) (q (w 0xc461c8b390f46 0x150c005878b120a 0x2a431b839d020a 0x2e000817d098e) (w 0x33ec252841b0881 0xc669c8ba5026e 0x1c442cb83fb00ca 0x1c54397872508be)))))))) (q (q (q (q (q (q (w 0x2c47f80070d32 0x9c2c5817d0a1a 0x22344518105073a 0x4054808900e6) (w 0x9e45f8903000a 0x2c42005c00b0035 0x2c1a00dcb0b0de2 0xb940d684bf010e)) (q (w 0xfc469c40358f8a 0xd425288d307f6 0x343c00d89f10342 0x143440580a706e6) (w 0x1cbc38a870102fa 0x2c47f832d000e 0x4141ce8903117e 0x2a400080050c6e))) (q (q (w 0x50400d82c8806b 0x40828637079e 0xc201cc6dd073a 0x6c2cb89f107f6) (w 0x1c4401c8d0f006a 0x241439286df08be 0x1e2c34c87150e5e 0x23fc19680070e02)) (q (w 0xe740be850d0016 0x22fc48180a9020a 0x1600280010c6e 0xac19480771a45) (w 0xea003c0a3007a 0xf2001c0070006 0x8c0158d230286 0xc187808b0042)))) (q (q (q (w 0x9c4058005111a 0xc00988a28007 0x9ac0434003814e 0x5443e289e7058e) (w 0xdc41b580d30f22 0x6cc03688a31a56 0x1625f880b00c2 0x1fa403680ab1145)) (q (w 0x29c46984bf111a 0x1e8c3848004800f 0x29c4698941000e 0x1b4451839d09a6) (w 0x4001888d0fd2 0x2bb400e8014800b 0x5dc0b080e9013e 0x1840d98bf902e6))) (q (q (w 0x142c12c82990076 0xe74053864b1872 0x23fc31b8b611016 0x1b44518005002e) (w 0xc3f48903111a 0x2cc2003c8bf0002 0x10a403d8045040a 0x1cf468888b51a72)) (q (w 0x1bdc36489571246 0x1e8c3cd879d0e12 0x142c98b61000e 0x2a431b88bf1206) (w 0x1fa403688a3073a 0x160008003111a 0x1c1438c82190889 0x1b0c1ea835d0546))))) (q (q (q (q (w 0x1f141638329072a 0x1e02c80250616 0x1c03f81bb1015 0x14c0a7859307f6) (w 0x1340d98117012e 0x228c31b800500be 0x2a405387e900da 0x1648180030002)) (q (w 0x1740af878102c9 0x59c0254007960e 0x98401d816102ea 0x177c57d800705aa) (w 0x104c61c87c50a16 0x12fc04c869d02fa 0x202c0d680430332 0x134c053839d0c6e))) (q (q (w 0x223408289030006 0xa02003c001000a 0x1bdc08e82770392 0x244c34c87431742) (w 0x19b408289031896 0x2fea005c063014e 0xc000800b0a16 0x1c451888d000a)) (q (w 0xa02005c0a7097e 0xc12009c0630cda 0x134c00983950016 0x228c0dc866d0262) (w 0x1400080a7000e 0x24c404a40079016 0x40c380867d123a 0x1a741ea80e101b6)))) (q (q (q (w 0x2e26382c71036 0x1b3c58d89170179 0x1e741bb86a30e7a 0x2944888b490f46) (w 0xa4458340158c6e 0x5e03580871a46 0x5c01d83c102d5 0x2c3e280150a16)) (q (w 0x6b401288bf1206 0x12fc00c88a31016 0x27d409e4017814e 0x10045288b1a8037) (w 0x40c07f8a530cf6 0x16c529401d898e 0x7460d801b1442 0x7ac1cf839910b2))) (q (q (w 0x6e05480010c6e 0x142c28384c50a71 0x2c00a80170f8a 0x202c0f581ad0036) (w 0x6445180250c6e 0x22fc0028131000e 0x2a405380031206 0x6006800109a6)) (q (w 0x23b2001c02d003d 0x15c470400585b6 0x202c00088ed1216 0x242c1d288ec800f) (w 0x42005c0010fd2 0x13c04280790a46 0x274476802f01f6 0x1fa4001890b000e)))))) (q (q (q (q (w 0x202c000800b11a6 0xc09886888007 0x23fa001c001000e 0x23b4485800305ea) (w 0x242a001c00d0002 0x1446940078002 0xe9418d4005800e 0x1c476800511a6)) (q (w 0x2e27a8178800b 0x203c58485a10b7d 0x8a41b680090046 0x10e40058257055a) (w 0x23b4330851b000a 0x202c0078003000e 0x2401b880a8013 0xca004c00711da))) (q (q (w 0x2447088a3037e 0x23b4003888d000a 0x2447683070006 0x1c4768037000e) (w 0x1b4002c00d1016 0x242c1dc80128013 0x1421c80df11da 0x10e406f880b0002)) (q (w 0x240404001800a 0x144a680068013 0x131c5998a4e8017 0x1bc1fd800b11c2) (w 0x27446989030b26 0x24000830b01a2 0x152000c00d0006 0x2b441d980510cc6)))) (w 0x14003888d0052 0x202c00280630002 0x1a 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h42 h44 h46 h58 h59 h62 h64 h79 h120 h122 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u110 := (R u46 Z2329 46)
  have u45 := (R u62 (R u46 (R u42 Z2335 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2341 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2346 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2348 42) 46) 62)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755665 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3952 u14 14) u48 48),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z934,(R u42 Z1732 42),(R u120 Z2902 120)⟩,⟨⟨Z179,Z4055,Z179,Z179⟩,(R u21 Z1085 21),(R u37 Z1960 37),Z3333⟩,⟨⟨Z520,Z4153,Z520,Z520⟩,(R Z1313 u58 58),Z2269,Z3614⟩,⟨(R u79 Z760 79),(R u62 Z1518 62),(R (R Z2641 u113 113) u123 123),Z3841⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3993,(R u1 Z44 1),(R u1 Z44 1)⟩,Z971,Z1788,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z291,Z4074,Z291,Z291⟩,(R u21 Z1140 21),Z2011,Z3437⟩,⟨(R u79 Z550 79),Z1375,(R u79 Z2417 79),Z3661⟩,⟨Z794,Z1566,(R u120 Z2679 120),Z3885⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4016,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1018,(R Z1840 u44 44),(R u62 (R u46 Z3178 46) 62)⟩,⟨⟨Z403,(R Z4098 u60 60),Z403,Z403⟩,Z1193,Z2055,Z3509⟩,⟨Z597,Z1430,(R Z2487 u110 110),Z3722⟩,⟨Z817,(R u79 Z1596 79),Z2700,Z3912⟩⟩,⟨⟨⟨Z152,Z4035,Z152,Z152⟩,(R u21 Z1057 21),(R u101 Z1889 101),(R u120 Z3298 120)⟩,⟨⟨(R u42 Z474 42),(R Z4130 u60 60),(R u42 Z474 42),(R u42 Z474 42)⟩,(R u120 Z1224 120),Z2201,Z3563⟩,⟨(R u79 Z647 79),Z1446,(R Z2567 u58 58),Z3789⟩,⟨Z897,Z1654,Z2823,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3956 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,Z944,Z1754,(R u120 Z2906 120)⟩,⟨⟨Z183,Z4059,Z183,Z183⟩,(R u85 Z1105 85),(R u37 Z1972 37),Z3353⟩,⟨⟨Z532,Z4161,Z532,Z532⟩,(R Z1335 u89 89),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3619⟩,⟨(R u79 Z764 79),Z1537,(R Z2645 u123 123),Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3999 u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,Z983,Z1800,(R u122 Z3089 122)⟩,⟨⟨(R u79 Z334 79),Z4080,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1157 85),(R u120 Z2043 120),Z3446⟩,⟨(R u79 Z556 79),(R (R Z1390 u89 89) u123 123),(R u79 Z2424 79),Z3668⟩,⟨(R u79 Z805 79),Z1580,Z2683,Z3898⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4020,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1023,(R Z1844 u44 44),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u1 Z408 1),(R Z4105 u48 48),(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1205 u56 56),(R u57 (R u42 Z2074 42) 57),Z3515⟩,⟨Z609,Z1434,Z2542,Z3763⟩,⟨Z822,Z1601,(R u37 (R u21 Z2720 21) 37),(R Z3918 u14 14)⟩⟩,⟨⟨⟨Z158,Z4040,Z158,Z158⟩,(R u85 Z1062 85),(R u101 Z1895 101),(R u120 Z3308 120)⟩,⟨⟨Z486,(R Z4135 u48 48),Z486,Z486⟩,Z1229,(R Z2218 u105 105),Z3569⟩,⟨(R Z669 u69 69),Z1470,Z2598,Z3795⟩,⟨Z903,Z1658,(R u120 Z2837 120),(R Z3937 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3982,(R u65 Z31 65),(R u65 Z31 65)⟩,Z954,(R Z1763 u106 106),(R u120 Z2910 120)⟩,⟨⟨Z187,Z4065,Z187,Z187⟩,(R u85 Z1109 85),(R u101 Z1988 101),Z3403⟩,⟨Z541,Z1358,(R (R (R Z2406 u15 15) u45 45) u48 48),Z3645⟩,⟨(R u79 Z770 79),(R Z1548 u126 126),Z2657,Z3876⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4003,(R u65 Z70 65),(R u65 Z70 65)⟩,Z990,Z1811,(R u122 Z3094 122)⟩,⟨⟨(R u79 Z346 79),(R Z4086 u48 48),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1168 85),(R u120 Z2047 120),Z3475⟩,⟨Z565,Z1422,(R u79 Z2428 79),Z3708⟩,⟨(R u79 Z809 79),(R u79 Z1585 79),Z2687,Z3902⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4025 u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1034,Z1862,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u65 Z437 65),Z4109,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1216,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3522⟩,⟨Z613,Z1438,Z2553,Z3775⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1629 u28 28) u64 64),(R u62 Z2771 62),Z3923⟩⟩,⟨⟨⟨Z164,Z4044,Z164,Z164⟩,(R u85 Z1068 85),(R u101 (R Z1904 u69 69) 101),Z3318⟩,⟨⟨Z497,Z4141,Z497,Z497⟩,(R u57 Z1248 57),Z2254,Z3575⟩,⟨(R Z719 u110 110),(R (R Z1496 u89 89) u125 125),Z2613,Z3816⟩,⟨Z921,(R u37 (R u1 Z1677 1) 37),(R u120 Z2841 120),(R Z3943 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3986,(R u1 Z37 1),(R u1 Z37 1)⟩,Z962,Z1773,(R u57 Z2925 57)⟩,⟨⟨Z285,(R Z4070 u48 48),Z285,Z285⟩,Z1129,(R u101 Z1998 101),Z3432⟩,⟨(R u79 Z545 79),(R (R Z1366 u28 28) u59 59),Z2413,Z3654⟩,⟨(R u79 Z774 79),Z1557,(R u120 Z2674 120),Z3881⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4008,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1013 u28 28),Z1818,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z396,Z4090,Z396,Z396⟩,Z1182,(R u120 Z2051 120),Z3500⟩,⟨(R (R Z588 u28 28) u44 44),Z1426,(R Z2483 u110 110),Z3716⟩,⟨(R u79 Z813 79),(R u79 Z1589 79),(R u120 Z2691 120),Z3908⟩⟩,⟨⟨⟨Z141,Z4029,Z141,Z141⟩,Z1039,Z1868,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z462,Z4125,Z462,Z462⟩,Z1220,(R (R Z2193 u44 44) u59 59),Z3545⟩,⟨Z617,Z1442,(R Z2562 u58 58),Z3783⟩,⟨(R u85 (R u65 Z868 65) 85),Z1637,(R u120 Z2795 120),Z3927⟩⟩,⟨⟨⟨Z175,Z4050,Z175,Z175⟩,(R u21 Z1077 21),(R u101 Z1941 101),Z3323⟩,⟨⟨(R Z510 u106 106),Z4147,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1296,Z2259,Z3589⟩,⟨(R u79 Z751 79),(R u62 Z1507 62),(R Z2619 u59 59),Z3830⟩,⟨Z925,Z1712,(R u120 Z2892 120),(R Z3947 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3953 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,Z936,(R Z1735 u38 38),(R u120 Z2903 120)⟩,⟨⟨Z180,(R Z4056 u48 48),Z180,Z180⟩,Z1102,(R u37 Z1961 37),Z3337⟩,⟨⟨Z521,(R Z4156 u60 60),Z521,Z521⟩,(R (R Z1314 u28 28) u58 58),(R Z2271 u106 106),Z3615⟩,⟨(R u79 Z761 79),Z1527,(R (R Z2642 u113 113) u123 123),Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3994,(R u1 Z45 1),(R u1 Z45 1)⟩,Z972,Z1796,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z293,(R Z4076 u60 60),Z293,Z293⟩,(R u21 Z1142 21),Z2018,Z3439⟩,⟨(R u79 Z551 79),Z1384,(R u79 Z2418 79),Z3663⟩,⟨(R (R (R Z799 u14 14) u15 15) u48 48),Z1571,(R u120 Z2680 120),Z3886⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4017,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1020,Z1841,(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨Z404,Z4101,Z404,Z404⟩,Z1194,(R u120 Z2056 120),Z3510⟩,⟨Z600,Z1431,(R u57 Z2490 57),Z3724⟩,⟨Z818,Z1597,(R u37 (R u21 Z2710 21) 37),Z3913⟩⟩,⟨⟨⟨Z155,Z4036,Z155,Z155⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1890 101),(R u120 Z3299 120)⟩,⟨⟨(R u42 Z475 42),Z4132,(R u42 Z475 42),(R u42 Z475 42)⟩,(R u120 Z1226 120),Z2205,Z3564⟩,⟨(R u79 Z648 79),Z1447,(R u122 Z2581 122),Z3791⟩,⟨Z898,Z1655,Z2824,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3958 u14 14) u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,Z945,Z1757,(R u120 Z2907 120)⟩,⟨⟨Z184,Z4060,Z184,Z184⟩,(R u85 Z1106 85),(R u101 Z1985 101),Z3372⟩,⟨⟨(R Z533 u15 15),(R Z4166 u60 60),(R Z533 u15 15),(R Z533 u15 15)⟩,Z1341,Z2382,Z3620⟩,⟨(R u79 Z765 79),Z1538,Z2647,Z3873⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4000 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,Z985,Z1801,(R u122 Z3090 122)⟩,⟨⟨(R u79 Z335 79),Z4083,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1159 85),Z2044,Z3449⟩,⟨(R u79 Z557 79),(R (R Z1391 u89 89) u123 123),Z2425,Z3670⟩,⟨(R u79 Z806 79),(R u79 Z1582 79),(R u120 Z2684 120),Z3899⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4021,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1026,Z1849,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4106,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1206 u56 56),(R u57 Z2080 57),Z3517⟩,⟨Z610,Z1435,Z2545,Z3767⟩,⟨Z823,Z1606,(R u101 (R u85 Z2736 85) 101),Z3920⟩⟩,⟨⟨⟨Z159,(R Z4041 u48 48),Z159,Z159⟩,(R u85 Z1064 85),(R u101 Z1896 101),Z3309⟩,⟨⟨Z488,(R Z4136 u48 48),Z488,Z488⟩,(R u57 Z1239 57),(R (R Z2219 u105 105) u123 123),Z3570⟩,⟨Z705,(R u85 Z1475 85),Z2600,Z3799⟩,⟨Z904,Z1659,(R u120 Z2838 120),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3983,(R u65 Z32 65),(R u65 Z32 65)⟩,Z956,Z1765,(R u120 Z2911 120)⟩,⟨⟨Z191,Z4066,Z191,Z191⟩,(R u85 Z1110 85),(R u101 Z1995 101),Z3412⟩,⟨Z542,(R (R Z1363 u28 28) u59 59),Z2409,Z3651⟩,⟨(R u79 Z771 79),(R Z1551 u126 126),Z2663,Z3878⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4004,(R u65 Z71 65),(R u65 Z71 65)⟩,Z992,Z1813,Z3098⟩,⟨⟨(R Z349 u69 69),Z4087,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1169 85),Z2048,Z3488⟩,⟨Z566,Z1423,Z2467,Z3712⟩,⟨(R u79 Z810 79),Z1586,Z2688,Z3904⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4026,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1036,Z1865,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u65 Z443 65),(R Z4111 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1217 120),Z2170,Z3524⟩,⟨Z614,Z1439,Z2554,Z3776⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1630 u64 64),(R (R Z2776 u38 38) u56 56),Z3924⟩⟩,⟨⟨⟨Z172,Z4045,Z172,Z172⟩,(R u85 Z1073 85),(R u101 Z1932 101),Z3319⟩,⟨⟨Z499,Z4142,Z499,Z499⟩,(R u57 Z1251 57),Z2255,Z3577⟩,⟨(R Z720 u110 110),Z1500,(R Z2615 u59 59),Z3820⟩,⟨Z922,(R u37 (R u1 Z1678 1) 37),(R u120 Z2842 120),(R Z3944 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3987,(R u1 Z38 1),(R u1 Z38 1)⟩,Z967,Z1774,(R u57 Z2926 57)⟩,⟨⟨Z287,Z4071,Z287,Z287⟩,(R u21 Z1130 21),(R u101 Z1999 101),Z3433⟩,⟨Z546,(R Z1367 u59 59),Z2414,Z3656⟩,⟨(R u79 Z775 79),Z1558,Z2675,Z3882⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4011 u60 60),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1014 u28 28),Z1822,(R u57 Z3118 57)⟩,⟨⟨Z400,Z4092,Z400,Z400⟩,Z1187,Z2052,Z3505⟩,⟨(R (R Z589 u28 28) u44 44),Z1427,(R Z2484 u110 110),Z3718⟩,⟨Z814,(R u79 Z1591 79),(R u120 Z2692 120),(R Z3909 u48 48)⟩⟩,⟨⟨⟨Z149,(R Z4031 u60 60),Z149,Z149⟩,Z1040,Z1869,(R u120 Z3295 120)⟩,⟨⟨(R u42 Z463 42),Z4126,(R u42 Z463 42),(R u42 Z463 42)⟩,(R u120 Z1221 120),(R (R Z2194 u44 44) u59 59),Z3546⟩,⟨(R (R (R (R Z640 u5 5) u14 14) u15 15) u45 45),Z1443,(R Z2563 u58 58),Z3784⟩,⟨Z883,Z1640,Z2798,Z3928⟩⟩,⟨⟨⟨Z176,Z4051,Z176,Z176⟩,(R u21 Z1078 21),(R Z1957 u110 110),Z3325⟩,⟨⟨Z512,Z4148,Z512,Z512⟩,(R (R Z1310 u28 28) u58 58),Z2266,Z3591⟩,⟨(R u79 Z753 79),Z1511,(R Z2620 u59 59),Z3833⟩,⟨Z926,(R u42 Z1726 42),(R u120 Z2893 120),(R Z3948 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3954 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,Z941,Z1750,(R u120 Z2904 120)⟩,⟨⟨Z181,Z4057,Z181,Z181⟩,(R u85 Z1103 85),(R u37 Z1969 37),Z3339⟩,⟨⟨Z522,(R Z4157 u60 60),Z522,Z522⟩,(R u122 Z1332 122),(R Z2272 u106 106),Z3616⟩,⟨(R u79 Z762 79),Z1529,(R Z2643 u113 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3997,(R u65 Z62 65),(R u65 Z62 65)⟩,Z980,Z1797,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z300,Z4078,Z300,Z300⟩,(R u21 Z1144 21),(R (R (R Z2035 u38 38) u48 48) u56 56),Z3443⟩,⟨Z554,(R Z1388 u89 89),Z2420,Z3665⟩,⟨(R (R (R Z801 u14 14) u15 15) u48 48),(R Z1577 u15 15),Z2681,Z3895⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4018,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1021,(R Z1842 u44 44),Z3211⟩,⟨⟨Z405,Z4102,Z405,Z405⟩,Z1196,(R u120 Z2057 120),Z3512⟩,⟨Z601,Z1432,Z2511,Z3752⟩,⟨Z819,(R u79 Z1598 79),(R u37 (R u21 Z2716 21) 37),(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z156,Z4037,Z156,Z156⟩,(R u85 Z1060 85),(R u101 Z1892 101),Z3300⟩,⟨⟨(R u42 Z479 42),(R Z4133 u48 48),(R u42 Z479 42),(R u42 Z479 42)⟩,(R u120 Z1227 120),Z2214,Z3566⟩,⟨Z651,(R u21 Z1449 21),(R Z2590 u113 113),Z3792⟩,⟨Z899,Z1656,(R Z2829 u56 56),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3960 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,Z946,(R Z1760 u106 106),(R u120 Z2908 120)⟩,⟨⟨Z185,(R Z4062 u60 60),Z185,Z185⟩,(R u85 Z1107 85),(R u101 Z1986 101),Z3399⟩,⟨(R Z534 u15 15),Z1352,Z2399,Z3632⟩,⟨(R u79 Z766 79),Z1540,Z2650,Z3874⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4001,(R u65 Z66 65),(R u65 Z66 65)⟩,Z988,Z1808,(R u122 Z3091 122)⟩,⟨⟨(R u79 Z343 79),Z4084,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1166 85),(R u120 Z2045 120),Z3470⟩,⟨Z558,(R (R Z1393 u89 89) u123 123),(R u79 Z2426 79),Z3689⟩,⟨(R u79 Z807 79),Z1583,(R u120 Z2685 120),Z3900⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4022,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1029,Z1853,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z429,Z4107,Z429,Z429⟩,Z1213,(R u46 (R u42 Z2124 42) 46),Z3519⟩,⟨Z611,Z1436,Z2548,Z3769⟩,⟨Z830,Z1608,(R u101 (R u85 Z2742 85) 101),Z3921⟩⟩,⟨⟨⟨Z160,Z4042,Z160,Z160⟩,(R u85 Z1065 85),(R u101 Z1898 101),(R u120 Z3310 120)⟩,⟨⟨Z491,(R (R Z4138 u48 48) u60 60),Z491,Z491⟩,(R u57 Z1242 57),(R (R Z2220 u105 105) u123 123),Z3572⟩,⟨Z708,(R u85 Z1481 85),Z2601,Z3810⟩,⟨Z906,(R u37 (R u1 Z1666 1) 37),(R u120 Z2839 120),(R Z3941 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3984,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z957,Z1770,(R u57 Z2923 57)⟩,⟨⟨(R (R (R Z269 u5 5) u14 14) u38 38),Z4067,(R (R (R Z269 u5 5) u14 14) u38 38),(R (R (R Z269 u5 5) u14 14) u38 38)⟩,(R u85 Z1111 85),(R u101 Z1996 101),Z3424⟩,⟨(R u79 Z543 79),(R (R Z1364 u28 28) u59 59),Z2411,Z3652⟩,⟨(R u79 Z772 79),Z1553,(R (R Z2669 u56 56) u60 60),Z3879⟩⟩,⟨⟨⟨Z87,Z4006,Z87,Z87⟩,(R Z1010 u28 28),Z1814,(R Z3103 u123 123)⟩,⟨⟨Z353,Z4088,Z353,Z353⟩,(R u85 Z1170 85),(R u120 Z2049 120),Z3491⟩,⟨Z570,Z1424,Z2468,Z3713⟩,⟨(R u79 Z811 79),(R u79 Z1587 79),Z2689,Z3905⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4027,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1037,Z1866,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4113,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u120 Z1218 120),Z2188,Z3525⟩,⟨Z615,Z1440,Z2557,Z3780⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1631 u28 28) u64 64),(R u120 Z2791 120),Z3925⟩⟩,⟨⟨⟨Z173,(R Z4047 u60 60),Z173,Z173⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1934 101),Z3321⟩,⟨⟨Z502,Z4143,Z502,Z502⟩,Z1256,Z2256,Z3578⟩,⟨(R Z721 u110 110),Z1501,(R Z2616 u59 59),Z3823⟩,⟨Z923,(R u101 (R u65 Z1692 65) 101),Z2858,(R Z3945 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3988,(R u1 Z39 1),(R u1 Z39 1)⟩,Z969,Z1782,(R u57 Z2927 57)⟩,⟨⟨Z288,Z4072,Z288,Z288⟩,(R u21 Z1131 21),(R u101 Z2000 101),Z3434⟩,⟨Z547,Z1372,(R u79 Z2415 79),Z3658⟩,⟨(R u79 Z776 79),Z1560,Z2677,Z3883⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4012 u60 60),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1015 u28 28),Z1828,(R u62 (R u46 Z3166 46) 62)⟩,⟨⟨Z401,Z4094,Z401,Z401⟩,Z1188,(R u120 Z2053 120),Z3506⟩,⟨(R (R Z590 u28 28) u44 44),Z1428,(R Z2485 u110 110),Z3719⟩,⟨Z815,Z1592,Z2693,Z3910⟩⟩,⟨⟨⟨Z150,Z4033,Z150,Z150⟩,Z1041,Z1870,Z3296⟩,⟨⟨(R u42 Z469 42),Z4127,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1222,(R (R Z2195 u44 44) u59 59),Z3550⟩,⟨(R (R (R (R Z642 u5 5) u14 14) u15 15) u45 45),Z1444,(R Z2565 u58 58),Z3786⟩,⟨Z894,Z1641,(R Z2804 u126 126),Z3930⟩⟩,⟨⟨⟨Z177,Z4052,Z177,Z177⟩,(R u21 Z1080 21),Z1958,Z3327⟩,⟨⟨Z515,Z4149,Z515,Z515⟩,(R (R Z1311 u28 28) u58 58),Z2267,Z3610⟩,⟨(R u79 Z756 79),(R u62 Z1513 62),Z2630,Z3835⟩,⟨Z928,(R u42 Z1727 42),(R u120 Z2894 120),(R Z3949 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3955 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,Z943,Z1751,(R u120 Z2905 120)⟩,⟨⟨Z182,Z4058,Z182,Z182⟩,(R u85 Z1104 85),(R u37 Z1970 37),Z3341⟩,⟨⟨Z528,Z4160,Z528,Z528⟩,(R u122 Z1334 122),(R Z2273 u106 106),Z3618⟩,⟨(R u79 Z763 79),Z1532,(R (R Z2644 u113 113) u123 123),Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3998,(R u65 Z63 65),(R u65 Z63 65)⟩,Z982,Z1799,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u79 Z331 79),Z4079,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1156 85),Z2042,Z3445⟩,⟨(R u79 Z555 79),(R (R Z1389 u89 89) u123 123),(R u79 Z2421 79),Z3666⟩,⟨(R u79 Z804 79),(R Z1579 u15 15),Z2682,(R Z3896 u14 14)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4019,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1022,(R Z1843 u44 44),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z406,Z4104,Z406,Z406⟩,Z1199,(R u57 (R u42 Z2067 42) 57),Z3514⟩,⟨Z607,Z1433,Z2541,Z3756⟩,⟨Z821,(R u79 Z1599 79),(R u37 (R u21 Z2719 21) 37),Z3917⟩⟩,⟨⟨⟨Z157,Z4038,Z157,Z157⟩,(R u85 Z1061 85),(R u101 Z1894 101),(R u120 Z3307 120)⟩,⟨⟨(R Z480 u14 14),(R Z4134 u48 48),(R Z480 u14 14),(R Z480 u14 14)⟩,(R u120 Z1228 120),(R (R Z2217 u105 105) u123 123),Z3568⟩,⟨Z654,(R u21 Z1452 21),Z2594,Z3794⟩,⟨Z901,Z1657,(R Z2830 u56 56),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3981,(R u65 Z27 65),(R u65 Z27 65)⟩,Z953,(R Z1762 u106 106),(R u120 Z2909 120)⟩,⟨⟨Z186,Z4064,Z186,Z186⟩,(R u85 Z1108 85),(R u101 Z1987 101),Z3401⟩,⟨(R u79 Z539 79),Z1355,(R (R (R Z2404 u15 15) u45 45) u48 48),Z3635⟩,⟨(R u79 Z768 79),Z1543,Z2651,Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4002,(R u65 Z69 65),(R u65 Z69 65)⟩,Z989,Z1810,(R u122 Z3093 122)⟩,⟨⟨(R u79 Z344 79),(R Z4085 u48 48),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1167 85),Z2046,Z3471⟩,⟨Z562,Z1421,(R u79 Z2427 79),Z3707⟩,⟨(R u79 Z808 79),Z1584,(R u120 Z2686 120),Z3901⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4024,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1032,Z1859,(R Z3237 u59 59)⟩,⟨⟨(R u65 Z434 65),Z4108,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 Z1215 120),(R u46 (R u42 Z2135 42) 46),Z3521⟩,⟨Z612,Z1437,Z2551,Z3773⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1628 u28 28) u64 64),Z2753,Z3922⟩⟩,⟨⟨⟨Z161,Z4043,Z161,Z161⟩,(R u85 Z1066 85),(R u101 Z1901 101),Z3317⟩,⟨⟨Z496,(R Z4140 u48 48),Z496,Z496⟩,(R u57 Z1245 57),(R (R Z2222 u105 105) u123 123),Z3574⟩,⟨Z718,(R u85 Z1487 85),Z2604,Z3813⟩,⟨Z920,(R u37 (R u1 Z1672 1) 37),(R u120 Z2840 120),(R Z3942 u14 14)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3985,Z35,Z35⟩,Z959,Z1771,(R u57 Z2924 57)⟩,⟨⟨Z284,Z4069,Z284,Z284⟩,(R u85 Z1112 85),(R u101 Z1997 101),Z3427⟩,⟨(R u79 Z544 79),(R (R Z1365 u28 28) u59 59),(R u79 Z2412 79),Z3653⟩,⟨(R u79 Z773 79),Z1554,(R (R Z2672 u56 56) u60 60),Z3880⟩⟩,⟨⟨⟨Z88,Z4007,Z88,Z88⟩,(R Z1011 u28 28),Z1817,(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z378,Z4089,Z378,Z378⟩,(R u85 Z1171 85),Z2050,Z3495⟩,⟨Z576,Z1425,(R Z2482 u110 110),Z3715⟩,⟨(R u79 Z812 79),Z1588,(R u120 Z2690 120),Z3906⟩⟩,⟨⟨⟨Z139,Z4028,Z139,Z139⟩,Z1038,Z1867,(R Z3261 u125 125)⟩,⟨⟨Z459,(R Z4124 u48 48),Z459,Z459⟩,Z1219,(R (R Z2191 u44 44) u59 59),Z3531⟩,⟨Z616,Z1441,Z2560,Z3782⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1632 u28 28) u64 64),(R u120 Z2792 120),Z3926⟩⟩,⟨⟨⟨Z174,Z4049,Z174,Z174⟩,Z1076,(R u101 Z1937 101),Z3322⟩,⟨⟨(R Z509 u106 106),(R Z4145 u60 60),(R Z509 u106 106),(R Z509 u106 106)⟩,Z1288,Z2257,Z3579⟩,⟨(R Z723 u110 110),(R u62 Z1504 62),(R Z2618 u59 59),Z3824⟩,⟨Z924,(R u101 (R u65 Z1698 65) 101),(R u120 Z2889 120),(R Z3946 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3991,(R u1 Z43 1),(R u1 Z43 1)⟩,Z970,Z1785,(R u57 Z2928 57)⟩,⟨⟨Z290,Z4073,Z290,Z290⟩,(R u21 Z1133 21),Z2009,Z3436⟩,⟨Z548,Z1373,Z2416,Z3660⟩,⟨Z777,Z1562,(R u120 Z2678 120),Z3884⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4015,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1016,(R Z1839 u44 44),(R u62 Z3167 62)⟩,⟨⟨Z402,(R Z4097 u60 60),Z402,Z402⟩,Z1190,(R u120 Z2054 120),Z3508⟩,⟨(R (R Z591 u28 28) u44 44),Z1429,Z2486,Z3721⟩,⟨Z816,(R u79 Z1595 79),Z2697,Z3911⟩⟩,⟨⟨⟨Z151,Z4034,Z151,Z151⟩,(R u21 Z1044 21),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),Z3297⟩,⟨⟨Z473,Z4128,Z473,Z473⟩,(R u120 Z1223 120),(R Z2196 u59 59),Z3560⟩,⟨(R u79 Z645 79),Z1445,(R Z2566 u58 58),Z3787⟩,⟨Z896,Z1643,Z2806,(R Z3931 u48 48)⟩⟩,⟨⟨⟨Z178,Z4053,Z178,Z178⟩,(R u21 Z1083 21),(R u37 Z1959 37),Z3328⟩,⟨⟨Z516,(R Z4151 u60 60),Z516,Z516⟩,(R (R Z1312 u28 28) u58 58),Z2268,Z3613⟩,⟨(R u79 Z757 79),(R u62 Z1515 62),Z2639,Z3840⟩,⟨Z930,Z1728,(R u120 Z2900 120),(R Z3951 u14 14)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
