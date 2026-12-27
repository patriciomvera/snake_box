import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2349830 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1441187618913386528) (lf 3490133) (lf 141838207991812)) (node (lf 10268893319) (lf 1540282755446358038) (lf 105564391079976) (lf 10268893319)) (node (lf 303109) (lf 130857454854310) (lf 303109) (lf 303109)) (node (lf 132504104607913) (lf 3293443) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 2617319431) (lf 127008023044231) (lf 3424613) (lf 2617319431)) (node (lf 1261025489527668744) (lf 761947) (lf 1884262) (lf 1261025489527668744)) (node (lf 819750800968704134) (lf 62129856897103) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 105015777091735) (lf 3293473) (lf 105015777091735) (lf 105015777091735))) (node (node (lf 92919001325703) (lf 7449747535) (lf 3391859) (lf 92919001325703)) (node (lf 999887088542466190) (lf 15101321435) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1417261) (lf 1657386792662171696) (lf 1417261) (lf 1417261)) (node (lf 11584834534455804051482) (lf 3522869) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 172051) (lf 132506252353741) (lf 3441023) (lf 172051)) (node (lf 15100813457) (lf 843875) (lf 15100813457) (lf 15100813457)) (node (lf 16040452263) (lf 25502253116) (lf 16040452263) (lf 16040452263)) (node (lf 4228309039) (lf 3211591) (lf 4228309039) (lf 4228309039)))) (node (node (node (lf 9798992004) (lf 9445602264933327044768) (lf 3424599) (lf 9798992004)) (node (lf 118209782161559) (lf 999917878962077846) (lf 105565330604086) (lf 118209782161559)) (node (lf 56628003282983) (lf 15638257833) (lf 56628003282983) (lf 56628003282983)) (node (lf 417811) (lf 3449251) (lf 417811) (lf 417811))) (node (node (lf 4765048839) (lf 1695949) (lf 3408231) (lf 4765048839)) (node (lf 7969822190145161576596) (lf 15101305051) (lf 131956831289446) (lf 7969822190145161576596)) (node (lf 22542605918217) (lf 62129856700463) (lf 22542605918217) (lf 22542605918217)) (node (lf 104465954168982) (lf 3375401) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 9731940485) (lf 14027448519) (lf 3187075) (lf 9731940485)) (node (lf 1318945) (lf 14967070935) (lf 1318945) (lf 1318945)) (node (lf 7315365933) (lf 9445818464107210014928) (lf 7315365933) (lf 7315365933)) (node (lf 4362575931) (lf 3506487) (lf 4362575931) (lf 4362575931))) (node (node (lf 10268876933) (lf 712787) (lf 92368640737296) (lf 10268876933)) (node (lf 15100813465) (lf 195720318304324) (lf 15100813465) (lf 15100813465)) (node (lf 62125695688745) (lf 25636487262) (lf 62125695688745) (lf 62125695688745)) (node (lf 106115691372719) (lf 3195211) (lf 106115691372719) (lf 106115691372719)))) (node (node (node (lf 2483200005) (lf 565253) (lf 3318163) (lf 2483200005)) (node (lf 12282159239) (lf 123709622509721) (lf 126456051843126) (lf 12282159239)) (node (lf 56628540203047) (lf 925805) (lf 56628540203047) (lf 56628540203047)) (node (lf 169328817618980) (lf 3277079) (lf 169328817618980) (lf 169328817618980))) (node (node (lf 11208417415) (lf 6241787981) (lf 3285391) (lf 11208417415)) (node (lf 1794203) (lf 6510338139) (lf 1794203) (lf 1794203)) (node (lf 1333091880732491784) (lf 132507192058063) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 12953526455) (lf 3244331) (lf 12953526455) (lf 12953526455))) (node (node (lf 44532435656713) (lf 16040845519) (lf 3416479) (lf 44532435656713)) (node (lf 1297071879269580816) (lf 1585320401457348688) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 7449485359) (lf 811059) (lf 7449485359) (lf 7449485359)) (node (lf 499757) (lf 3277119) (lf 499757) (lf 499757))) (node (node (lf 47830433718279) (lf 6241689621) (lf 92369177608216) (lf 47830433718279)) (node (lf 106113677861009) (lf 1892455) (lf 106113677861009) (lf 106113677861009)) (node (lf 62125695639569) (lf 17248952545) (lf 62125695639569) (lf 62125695639569)) (node (lf 12819292335) (lf 3342667) (lf 12819292335) (lf 12819292335)))) (node (node (node (lf 11074084997) (lf 56630687883271) (lf 3490145) (lf 11074084997)) (node (lf 1253401) (lf 6376104027) (lf 123158187999296) (lf 1253401)) (node (lf 127005338443943) (lf 892973) (lf 127005338443943) (lf 127005338443943)) (node (lf 1499191) (lf 3490073) (lf 1499191) (lf 1499191))) (node (node (lf 22541666164743) (lf 14832771277) (lf 3457393) (lf 22541666164743)) (node (lf 14966841505) (lf 6376087639) (lf 14966841505) (lf 14966841505)) (node (lf 483375) (lf 1974385) (lf 483375) (lf 483375)) (node (lf 12953526425) (lf 3391797) (lf 12953526425) (lf 12953526425))) (node (node (lf 7674638256168252850312) (lf 12396644407632502292496) (lf 3539325) (lf 7674638256168252850312)) (node (lf 1843361) (lf 9445746397716005191840) (lf 1843361) (lf 1843361)) (node (lf 11879702671) (lf 2105529) (lf 11879702671) (lf 11879702671)) (node (lf 4362592315) (lf 3440961) (lf 4362592315) (lf 4362592315))) (node (node (lf 10256632912558071889926) (lf 1531274456344330260) (lf 117657945423896) (lf 10256632912558071889926)) (node (lf 1351717) (lf 1612349146650951718) (lf 1351717) (lf 1351717)) (node (lf 132504104607919) (lf 3195139) (lf 132504104607919) (lf 132504104607919)) (node (lf 35738356260897) (lf 3375445) (lf 35738356260897) (lf 35738356260897))))) (node (node (node (node (lf 1106053) (lf 7121298999747529801888) (lf 3539285) (lf 1106053)) (node (lf 12282175639) (lf 1540278906820018198) (lf 1376296) (lf 12282175639)) (node (lf 11544076420) (lf 1071984270166769830) (lf 11544076420) (lf 11544076420)) (node (lf 132503030800529) (lf 3326211) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 4764803079) (lf 117661570228358) (lf 3457381) (lf 4764803079)) (node (lf 101715631349911) (lf 794717) (lf 1966192) (lf 101715631349911)) (node (lf 1035923583082487942) (lf 62129856897071) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 101717107859607) (lf 3326241) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 84122371432581) (lf 6375989319) (lf 3539315) (lf 84122371432581)) (node (lf 999903581619568782) (lf 123710025162959) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 3288703013) (lf 1657386792661942320) (lf 3288703013) (lf 3288703013)) (node (lf 12819325083) (lf 3359031) (lf 12819325083) (lf 12819325083))) (node (node (lf 204821) (lf 123709085556881) (lf 3473791) (lf 204821)) (node (lf 15101075617) (lf 7315677253) (lf 15101075617) (lf 15101075617)) (node (lf 16040583343) (lf 25502122044) (lf 16040583343) (lf 16040583343)) (node (lf 11732417495893935570990) (lf 3227975) (lf 11732417495893935570990) (lf 11732417495893935570990)))) (node (node (node (lf 1409359877) (lf 9445602263833815416992) (lf 3490135) (lf 1409359877)) (node (lf 12282159251) (lf 122060287959190) (lf 1490998) (lf 12282159251)) (node (lf 30239321546759) (lf 16175145129) (lf 30239321546759) (lf 30239321546759)) (node (lf 3691405331) (lf 3514795) (lf 3691405331) (lf 3691405331))) (node (node (lf 10134560903) (lf 1794255) (lf 3424615) (lf 10134560903)) (node (lf 7969822190145161576584) (lf 15101305037) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1333091880732508196) (lf 7449927759) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 101167352037526) (lf 3408169) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 13758505101) (lf 14966972615) (lf 3219847) (lf 13758505101)) (node (lf 35736342700049) (lf 1843297) (lf 35736342700049) (lf 35736342700049)) (node (lf 15906250925) (lf 9445818464107210014896) (lf 15906250925) (lf 15906250925)) (node (lf 499771) (lf 3522871) (lf 499771) (lf 499771))) (node (node (lf 1237015) (lf 745555) (lf 1179664) (lf 1237015)) (node (lf 12953329809) (lf 195720318304292) (lf 12953329809) (lf 12953329809)) (node (lf 62126769446959) (lf 25636487230) (lf 62126769446959) (lf 62126769446959)) (node (lf 12953575607) (lf 3244363) (lf 12953575607) (lf 12953575607)))) (node (node (node (lf 4630683653) (lf 1630279) (lf 3375457) (lf 4630683653)) (node (lf 14429905047) (lf 14564384921) (lf 131953610063926) (lf 14429905047)) (node (lf 56628540137479) (lf 7584194637) (lf 56628540137479) (lf 56628540137479)) (node (lf 169328817618964) (lf 3375385) (lf 169328817618964) (lf 169328817618964))) (node (node (lf 13355901063) (lf 7315529805) (lf 3342703) (lf 13355901063)) (node (lf 12550627475) (lf 53332690001999) (lf 12550627475) (lf 12550627475)) (node (lf 8560118009301034123428) (lf 131407143362735) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12416639145) (lf 3309867) (lf 12416639145) (lf 12416639145))) (node (node (lf 97316511015049) (lf 16040714383) (lf 3441021) (lf 97316511015049)) (node (lf 1297089473536073744) (lf 1585320401457348640) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 7449468967) (lf 679987) (lf 7449468967) (lf 7449468967)) (node (lf 12953559227) (lf 3350935) (lf 12953559227) (lf 12953559227))) (node (node (lf 47832447000599) (lf 186923151409220) (lf 100065759117336) (lf 47832447000599)) (node (lf 123705863905425) (lf 1612349146651181126) (lf 123705863905425) (lf 123705863905425)) (node (lf 62126769446929) (lf 17248952513) (lf 62126769446929) (lf 62126769446929)) (node (lf 864796144299327662) (lf 3178833) (lf 864796144299327662) (lf 864796144299327662)))) (node (node (node (lf 10000375941) (lf 1468220762757849094) (lf 3514795) (lf 10000375941)) (node (lf 18143619768341) (lf 6376087579) (lf 131954281152576) (lf 18143619768341)) (node (lf 127005875314855) (lf 15906472108) (lf 127005875314855) (lf 127005875314855)) (node (lf 1396149973036711974) (lf 3522841) (lf 1396149973036711974) (lf 1396149973036711974))) (node (node (lf 22541666164741) (lf 8707854109071898083468) (lf 3482023) (lf 22541666164741)) (node (lf 14966546583) (lf 6376054863) (lf 14966546583) (lf 14966546583)) (node (lf 163831125229612) (lf 62129856946257) (lf 163831125229612) (lf 163831125229612)) (node (lf 12416524441) (lf 3424565) (lf 12416524441) (lf 12416524441))) (node (node (lf 1543675923) (lf 12396716465226540220432) (lf 3359103) (lf 1543675923)) (node (lf 10805780625) (lf 9445746397716005126304) (lf 10805780625) (lf 10805780625)) (node (lf 16040468655) (lf 1777849) (lf 16040468655) (lf 16040468655)) (node (lf 4362592311) (lf 3522881) (lf 4362592311) (lf 4362592311))) (node (node (lf 10256777027746147745798) (lf 186923151294484) (lf 126454038577176) (lf 10256777027746147745798)) (node (lf 3020234789) (lf 128108608413863) (lf 3020234789) (lf 3020234789)) (node (lf 106114751766697) (lf 3227907) (lf 106114751766697) (lf 106114751766697)) (node (lf 1441187619047702576) (lf 3391829) (lf 1441187619047702576) (lf 1441187619047702576))))) (node (node (node (node (lf 1204357) (lf 9445602264933595545760) (lf 3359063) (lf 1204357)) (node (lf 14429659287) (lf 122609976533143) (lf 117659019165736) (lf 14429659287)) (node (lf 1368103) (lf 127558852591782) (lf 1368103) (lf 1368103)) (node (lf 450611) (lf 3350935) (lf 450611) (lf 450611))) (node (node (lf 2617434119) (lf 126457663250566) (lf 3539301) (lf 2617434119)) (node (lf 6789122479188201341064) (lf 6510321741) (lf 123159664394326) (lf 6789122479188201341064)) (node (lf 1384489) (lf 7584211023) (lf 1384489) (lf 1384489)) (node (lf 855785096552431766) (lf 3211559) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 92919001325701) (lf 7449731143) (lf 3252619) (lf 92919001325701)) (node (lf 999903581619536014) (lf 15101321431) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 4094042157) (lf 1657386792527724592) (lf 4094042157) (lf 4094042157)) (node (lf 104466222637210) (lf 3408183) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 172037) (lf 132505178579089) (lf 3506559) (lf 172037)) (node (lf 10805780625) (lf 7315677221) (lf 10805780625) (lf 10805780625)) (node (lf 1450033) (lf 208914457788476) (lf 1450033) (lf 1450033)) (node (lf 106115691405495) (lf 3293511) (lf 106115691405495) (lf 106115691405495)))) (node (node (node (lf 2483101701) (lf 1613893) (lf 3539287) (lf 2483101701)) (node (lf 14429642899) (lf 118761685827734) (lf 117659958689846) (lf 14429642899)) (node (lf 56628540153895) (lf 131957033582760) (lf 56628540153895) (lf 56628540153895)) (node (lf 4094058517) (lf 3547567) (lf 4094058517) (lf 4094058517))) (node (node (lf 11208302727) (lf 14631420108) (lf 3457383) (lf 11208302727)) (node (lf 7969822190145161560200) (lf 1826911) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1333088032240467976) (lf 7449927727) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 104465886920854) (lf 3522857) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 13758472325) (lf 16040714439) (lf 3375485) (lf 13758472325)) (node (lf 53330676293657) (lf 53332690051153) (lf 53330676293657) (lf 53330676293657)) (node (lf 3288719399) (lf 9445818464106941382832) (lf 3288719399) (lf 3288719399)) (node (lf 4362575917) (lf 3359035) (lf 4362575917) (lf 4362575917))) (node (node (lf 47830433718291) (lf 679955) (lf 117657408552976) (lf 47830433718291)) (node (lf 15100813457) (lf 195719646969892) (lf 15100813457) (lf 15100813457)) (node (lf 35737416572945) (lf 25636356158) (lf 35737416572945) (lf 35737416572945)) (node (lf 12953575599) (lf 3260747) (lf 12953575599) (lf 12953575599)))) (node (node (node (lf 4630814725) (lf 56630687948871) (lf 3408225) (lf 4630814725)) (node (lf 118209782145159) (lf 15101272217) (lf 1572928) (lf 118209782145159)) (node (lf 10847144907794660253702) (lf 7584194605) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 169328146415636) (lf 3408153) (lf 169328146415636) (lf 169328146415636))) (node (node (lf 13356032135) (lf 7315497029) (lf 3375473) (lf 13356032135)) (node (lf 990879889287708812) (lf 6510338135) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8560118009301034123400) (lf 131957436039342) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12416639129) (lf 3326251) (lf 12416639129) (lf 12416639129))) (node (node (lf 7674566190327676371080) (lf 62128917192781) (lf 3473789) (lf 7674566190327676371080)) (node (lf 1319065) (lf 1585320401323032608) (lf 1319065) (lf 1319065)) (node (lf 7449600047) (lf 203416228479026) (lf 7449600047) (lf 7449600047)) (node (lf 12953559213) (lf 3375425) (lf 12953559213) (lf 12953559213))) (node (node (lf 47832446984211) (lf 186923151409172) (lf 105563317338136) (lf 47832446984211)) (node (lf 123708011454617) (lf 1612349146651181094) (lf 123708011454617) (lf 123708011454617)) (node (lf 106114751783081) (lf 17248821441) (lf 106114751783081) (lf 106114751783081)) (node (lf 1581121) (lf 3244369) (lf 1581121) (lf 1581121)))) (node (node (node (lf 13221666949) (lf 1468229558850871302) (lf 3375461) (lf 13221666949)) (node (lf 1261025489527685140) (lf 122060556427418) (lf 1753174) (lf 1261025489527685140)) (node (lf 127004935774343) (lf 1957999) (lf 127004935774343) (lf 127004935774343)) (node (lf 1396149973036711958) (lf 3211553) (lf 1396149973036711958) (lf 1396149973036711958))) (node (node (lf 22541666230281) (lf 5436465223) (lf 3539313) (lf 22541666230281)) (node (lf 14966546575) (lf 12913153249393756520526) (lf 14966546575) (lf 14966546575)) (node (lf 1433773) (lf 62129856946225) (lf 1433773) (lf 1433773)) (node (lf 864792845495894168) (lf 3473717) (lf 864792845495894168) (lf 864792845495894168))) (node (node (lf 84672462880915) (lf 132506252353743) (lf 3383707) (lf 84672462880915)) (node (lf 12953329817) (lf 9445746397715736690848) (lf 12953329817) (lf 12953329817)) (node (lf 12819226791) (lf 140753059381432) (lf 12819226791) (lf 12819226791)) (node (lf 4362592303) (lf 3547567) (lf 4362592303) (lf 4362592303))) (node (node (lf 10268893331) (lf 1761367) (lf 131951596797976) (lf 10268893331)) (node (lf 335909) (lf 131407143297191) (lf 335909) (lf 335909)) (node (lf 106114751766673) (lf 3252619) (lf 106114751766673) (lf 106114751766673)) (node (lf 1441187619047702560) (lf 3424597) (lf 1441187619047702560) (lf 1441187619047702560))))) (node (node (node (node (lf 1204359) (lf 9445602264933595480224) (lf 3408215) (lf 1204359)) (node (lf 118207768879239) (lf 122060287959238) (lf 131952670539816) (lf 118207768879239)) (node (lf 30239724216359) (lf 16175145191) (lf 30239724216359) (lf 30239724216359)) (node (lf 483379) (lf 3416479) (lf 483379) (lf 483379))) (node (node (lf 4764917767) (lf 181425459019852) (lf 3359079) (lf 4764917767)) (node (lf 7969714099905612644488) (lf 761933) (lf 131955757547606) (lf 7969714099905612644488)) (node (lf 26940786663461) (lf 7584210991) (lf 26940786663461) (lf 26940786663461)) (node (lf 104465954168998) (lf 3309863) (lf 104465954168998) (lf 104465954168998))) (node (node (lf 92919001391241) (lf 7449862223) (lf 3449251) (lf 92919001391241)) (node (lf 999903581216882830) (lf 15101321423) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 7315234853) (lf 141303419363505) (lf 7315234853) (lf 7315234853)) (node (lf 1548349) (lf 3424567) (lf 1548349) (lf 1548349))) (node (node (lf 10268876947) (lf 132506252353681) (lf 3539327) (lf 10268876947)) (node (lf 12953329817) (lf 7315431461) (lf 12953329817) (lf 12953329817)) (node (lf 35737416622121) (lf 208914457788476) (lf 35737416622121) (lf 35737416622121)) (node (lf 12953575611) (lf 3342663) (lf 12953575611) (lf 12953575611)))) (node (node (node (lf 4630585349) (lf 630853) (lf 3211615) (lf 4630585349)) (node (lf 118209782145171) (lf 15101272279) (lf 123157516910646) (lf 118209782145171)) (node (lf 56627600613383) (lf 1941613) (lf 56627600613383) (lf 56627600613383)) (node (lf 3422855189) (lf 3383707) (lf 3422855189) (lf 3422855189))) (node (node (lf 13355786375) (lf 1679437) (lf 3211631) (lf 13355786375)) (node (lf 1532059) (lf 53332690034775) (lf 1532059) (lf 1532059)) (node (lf 1333091880732508168) (lf 13503521126143398363182) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 106115288719513) (lf 3195179) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 9731956871) (lf 13893165199) (lf 3391869) (lf 9731956871)) (node (lf 53330676293649) (lf 53332690051105) (lf 53330676293649) (lf 53330676293649)) (node (lf 4228259887) (lf 811091) (lf 4228259887) (lf 4228259887)) (node (lf 532541) (lf 3211583) (lf 532541) (lf 532541))) (node (node (lf 30238247673863) (lf 5839151123) (lf 131951059927056) (lf 30238247673863)) (node (lf 15101075617) (lf 195720318058532) (lf 15101075617) (lf 15101075617)) (node (lf 62126769446953) (lf 210014103650366) (lf 62126769446953) (lf 62126769446953)) (node (lf 12819325111) (lf 3293515) (lf 12819325111) (lf 12819325111)))) (node (node (node (lf 10000343173) (lf 47834057990151) (lf 3473761) (lf 10000343173)) (node (lf 7896026202252887867526) (lf 123159866687640) (lf 117660629778496) (lf 7896026202252887867526)) (node (lf 100617059377319) (lf 893005) (lf 100617059377319) (lf 100617059377319)) (node (lf 169328817504276) (lf 3473689) (lf 169328817504276) (lf 169328817504276))) (node (node (lf 1122313) (lf 7315628109) (lf 3408241) (lf 1122313)) (node (lf 14966595735) (lf 6510338127) (lf 14966595735) (lf 14966595735)) (node (lf 385069) (lf 131407076245678) (lf 385069) (lf 385069)) (node (lf 12953526441) (lf 3375413) (lf 12953526441) (lf 12953526441))) (node (node (lf 7674638256168252850316) (lf 62128917192721) (lf 3506557) (lf 7674638256168252850316)) (node (lf 1581217) (lf 9445746397716005191888) (lf 1581217) (lf 1581217)) (node (lf 11879702695) (lf 2105561) (lf 11879702695) (lf 11879702695)) (node (lf 1564735) (lf 3408193) (lf 1564735) (lf 1564735))) (node (node (lf 47832446984199) (lf 186922480205844) (lf 1245208) (lf 47832446984199)) (node (lf 123708011454609) (lf 1612345298024710182) (lf 123708011454609) (lf 123708011454609)) (node (lf 106114751783057) (lf 141303419248833) (lf 106114751783057) (lf 106114751783057)) (node (lf 35738356260913) (lf 3342673) (lf 35738356260913) (lf 35738356260913)))) (node (node (node (lf 7231862348606289805445) (lf 127008023109831) (lf 3391845) (lf 7231862348606289805445)) (node (lf 1261021641035644936) (lf 1810525) (lf 1835104) (lf 1261021641035644936)) (node (lf 127005875298439) (lf 7584211047) (lf 127005875298439) (lf 127005875298439)) (node (lf 1396146124410372118) (lf 3277089) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 84122371432583) (lf 6376005711) (lf 3359091) (lf 84122371432583)) (node (lf 855771900466610318) (lf 123710025195735) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 12483674284) (lf 1657386792662171728) (lf 12483674284) (lf 12483674284)) (node (lf 4228358203) (lf 3506485) (lf 4228358203) (lf 4228358203))) (node (node (lf 1220629) (lf 123709085573265) (lf 3408255) (lf 1220629)) (node (lf 15100813465) (lf 9445746396616225063072) (lf 15100813465) (lf 15100813465)) (node (lf 11745419407) (lf 25502253148) (lf 11745419407) (lf 11745419407)) (node (lf 4228341815) (lf 3162439) (lf 4228341815) (lf 4228341815))) (node (node (lf 118207768879251) (lf 1540282755446358086) (lf 100066832859176) (lf 118207768879251)) (node (lf 368677) (lf 130857454854342) (lf 368677) (lf 368677)) (node (lf 132504104607917) (lf 3260675) (lf 132504104607917) (lf 132504104607917)) (node (lf 1441187619047604256) (lf 3473749) (lf 1441187619047604256) (lf 1441187619047604256))))))
set_option maxRecDepth 65536 in
private def p2349830 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ae10a82b304fd 0x107a256c2690501 0x18c0c9441f88a2 0x117420244af830a) (w 0x12ce22e83c28963 0x105425ac451089d 0xdaa25cc35f096f 0x11841b644bb863e)) (q (w 0x12fe20484bd8712 0x130616382c10459 0x116a261c26904e9 0x131e22684c588ba) (w 0x132603e80810011 0x12d421b44cb8092 0x133e19f835f099b 0x2aa240c1bb0901))) (q (q (w 0x7b409f44d181be 0x37405541e783ce 0x134e17082f283db 0x135623b8295093d) (w 0x135e202845d07f1 0x120226cc45107ad 0x112c1f444818372 0x136e22e841287d3)) (q (w 0x10fc1aa44dd88b6 0x111c1dd443f871e 0x138625983b689bf 0x1054271c45107f5) (w 0x136e26d840489cb 0x106c20c44e784fe 0x136626c83b88833 0x120423881b708e9)))) (q (q (q (w 0x2e00581948903 0xa2a274c44707f9 0xe2c23244eb858a 0x13b60ed836c8717) (w 0x65a277c4b307a9 0x4fa1ecc3d909be 0xf0c0cd44f182f6 0x13d60c2819489e7)) (q (w 0x109c27bc45d0869 0xd2e0c0834a89f3 0x89c1d9841107dd 0xe141da44fb8276) (w 0x11441dc43b58276 0x13fe149849c89fb 0x1406211843b07fd 0x692281c2ed04ee))) (q (q (w 0x106c2004117822e 0x141616282888803 0x1074283c45d084d 0x14260338008883b) (w 0x4ea285c35304ed 0x13dc22d43b38766 0xdaa27bc34308b7 0x13bc0fe450d88b6)) (q (w 0x137e26f845289df 0xd8a287c44708a5 0x1a4284451189be 0x73c28881908a27) (w 0x125c28ac0fd030a 0x6d40dc8485091a 0x31228bc2a30376 0x12cc2264519810a))))) (q (q (q (q (w 0x146e0ed83630336 0xf0c28ec1db0335 0x66a28fc3b7071e 0x2b2277c1db09de) (w 0xe3422c452180d2 0x149615a827e8a47 0x10ba293c38f080a 0x10be197822707d2)) (q (w 0x12f60cd84bd078d 0x1022294c1db056a 0x9fc230852b888e 0x14a41a984ed0a5b) (w 0x148c1b04529856a 0x111c1e345238796 0x11141bd43c788c2 0x14be113800107d6))) (q (q (w 0xd8a25cc4b905a1 0xd8a227c387089e 0x149c1fc44b7896e 0x13ce1c784f28a4f) (w 0x66a298c3510335 0x13741b64533830a 0x3040e181f28a6b 0xe141c140c1818a)) (q (w 0x119420c82d08387 0xe0e258844c83e7 0xf241c2c41b0815 0x106607e812a8793) (w 0xb4c1b181f906d9 0xe24209844d08c2 0x9fc2028409071e 0x14ca0fcc2a304d2)))) (q (q (q (w 0x76c25e453783b6 0x14ee07e82ee8a73 0xb4a29ec1e50409 0x9a413f44e789ce) (w 0xe3c1e185328a7f 0x12dc1694541889a 0xd340a583488a87 0x13ba0a5c3490636)) (q (w 0x3360c280cd039e 0x122a18dc3c9033d 0xe341cd43c98a52 0x8240ea81e68737) (w 0x8122a2c0d70416 0x5ec09f81e703a6 0x13a4229454781ae 0x336066848a8a93))) (q (q (w 0xdec1be83b10275 0x78403783b18002 0x542458541033e 0x64c0ca81d10396) (w 0x9ec13a835304da 0xe241e183bb07fa 0x18c2268453071e 0x12541a584a280df)) (q (w 0xc3c17e82fb0622 0xdf41bd80008697 0xd7c066834a86f7 0xa8c082811b00de) (w 0xe241fe8274819b 0x64c22983530697 0x9d21bec51106c6 0x9d21c7c2690a4e)))))) (q (q (q (q (q (w 0xee41fd819506a6 0xfee082812c8773 0x55e0ae8157040d 0x6c410581650831) (w 0x11ac07581570242 0xeac1fd803d092a 0xd408283b9070e 0xa8c1be81cf038e)) (q (w 0x3f423b80cd00c6 0x33623b80cd0906 0xdf2075c3110945 0x81e0318157839e) (w 0x81a1c3c3b50865 0x46c24143b58546 0xe341d643b98916 0xf2a1fdc12f075b))) (q (q (w 0xed423b43cb871a 0x80c0eb836a8833 0x652219c165067a 0x9d41a9851181fa) (w 0x114c1c483bb07fa 0xdcc075838986be 0xa8c1dc8063092a 0x18c27a43b98332)) (q (w 0xe361c683c08777 0x128c188806f06bd 0x12541518373020a 0xdcc24a406f8772) (w 0x11dc20c806e8773 0x152413a406f819a 0xfac11340cd86be 0xff621d843887d7)))) (q (q (q (w 0xb5616a8345082e 0xda220bc25708d5 0x14921c5c40b0716 0xc6c141440b84d2) (w 0x7e615a81f88637 0x139a1e7c3cf03c5 0x7641c34439856a 0xda41b68155065e)) (q (w 0x13d607e812c89cf 0x125424581850a71 0x129c29484928a4b 0x11c26580548a4f) (w 0x4141e440c18182 0x30423643c98426 0x162060c1f5019e 0x5940b9846d008e))) (q (q (w 0x11b202cc0c103fe 0x3240ff817301ca 0xf0c22e83d500b2 0xf2424681db0a6e) (w 0x88c12782490496 0x4141098527006a 0x144c06a80a880b3 0x17c06480a88183)) (q (w 0xc6c035838f0872 0xa8c0c28213020a 0x7d61ab835904d2 0x121422e83a909e9) (w 0xdc0cf80450786 0x304056806b0992 0x4140fa851301aa 0xd5c1ac806f006a))))) (q (q (q (q (w 0x2140604037830a 0x7d61ab8359006a 0x3061ac83570181 0x122c03781f5006d) (w 0x30604180c0806f 0xda0fac31106bd 0xde03780350182 0xcba060c24b0445)) (q (w 0x9040aa81ff870e 0xdb40a4833b0396 0xd7c1b182d106d2 0x111c226841308c2) (w 0x102c202840908ba 0x302127c2b50546 0x7441b040c1850a 0xfa42074285862a))) (q (q (w 0x5b4100432f844e 0x80622b81f482db 0x16601a80590241 0x84c02c824f092d) (w 0x74c0ea813e80b3 0x39c2a3820a83ab 0x9240a5805903aa 0xd7414982230452)) (q (w 0xd417881210376 0xdc03782fd05f6 0xbc412784fe806b 0x116c1a040598426) (w 0x20c0d4435786d2 0x6d402c835c86b3 0xe1e01b806f05f6 0x35429282ad0a31)))) (q (q (q (w 0xd740dc824f0a2e 0x84c178810500b2 0xe1c01a815d02be 0xd617d806f006e) (w 0xbaa01bc1b506b1 0x1be0ca805986a2 0xf7422383c10842 0xa5a0afc45908a6)) (q (w 0x14341a042fb843e 0xe1e18f836886b3 0x11821c7c4f706d1 0x7a409f43c1888e) (w 0x143c21043c383ca 0xfa616182868793 0x22202c2bf050d 0x135c13a4409811e))) (q (q (w 0x93419a440f895a 0xcac19684fa890b 0xd3e1a782f68993 0x77c0f082b909f5) (w 0xda411f8233062a 0x11841a1834106d6 0x10ac22e8447086a 0xc7c08682f9084e)) (q (w 0xb601680aa8467 0x75211fc31f05e5 0x7a6104820b03d2 0x5e409f81d50a79) (w 0xd92213c1e902fe 0x83c18b82790a92 0xd96223842084f3 0x10aa210c50105d1))))))) (q (q (q (q (q (q (w 0x5fc0f343c18782 0x10b20bfc2050416 0xb1416e442d8876 0x97416182dc8997) (w 0x13d615582de89af 0x13de15f82a905b1 0x108a280c31106c1 0x5c05444238876)) (q (w 0xc1c1ae40178156 0x6a2286c3710877 0xa0a287c1d700d6 0x79409f434f869e) (w 0x71605781c48a2f 0xd12062c2ad0189 0x228cc35f099a 0x75c10241c38386))) (q (q (w 0x47c0d54525838e 0x14a60b081a68a4f 0xf6a29cc2e105e9 0x5c423543db87ba) (w 0x111c21543dd8946 0x103e134840e8857 0x213cc2a704f1 0xde400043818702)) (q (w 0x61bf800086f3 0x70209dc3af0275 0xfb411341c1879a 0xebe1f7822686ff) (w 0xd52113c3f1044d 0x110c1aa43cd8882 0x70622e81c086ab 0xe621e6c4510799)))) (q (q (q (w 0x11241ef43998836 0xde6225837887bf 0xf8a09dc44b0275 0x10c400043e3888a) (w 0xdfe218837e8003 0xf921d0c4110741 0x10441c043e58822 0xebe20883ae8703)) (q (w 0x1ba1d1c3d30745 0x61c1d8406f81fa 0x1640c843d38312 0x1164229838d06ca) (w 0x16607e831106c2 0x12b21f6c11b0609 0x5f428b43ef897e 0xfc6105820502ee))) (q (q (w 0x14ba208c4b506bd 0x64a20dc26d04d6 0x10c627e84e30a16 0x43e084810f0761) (w 0x5f60be8177027d 0x172220c10d0a71 0x41c8405d811a 0x62e0c5819c8887)) (q (w 0x8fa222c1eb0351 0x42c0cf423f85c2 0xc441518410888f 0x25604a84088823) (w 0x10260a7815106d5 0xbda224c14f0335 0x53429c444b804e 0x83c20d415182a2))))) (q (q (q (q (w 0x112a228c27504f6 0xb9421f444b804a 0xfd61fa825a88bb 0xba209fc1ef027d) (w 0x91417b41ef8792 0xba608682e10882 0xfaa1e4c2130511 0xea2158c2b70562)) (q (w 0x88414644bf89e6 0xf54259819c89e7 0xbfc0b081208a17 0x139413a4121860a) (w 0x13741b444e585a6 0xa410d44dd85a6 0x90411e82f28a2f 0x14f60e783608483))) (q (q (w 0x1e2060c0330181 0xd5a000c0010722 0xc441ac4079863e 0xa4404284ea86af) (w 0x104c258828086b3 0xc440f783668723 0xe4416941ef839e 0x104e044828c8723)) (q (w 0xb560b9825705a9 0xa34145824b0449 0x151e04080aa8a83 0x2b22a5c03f01b6) (w 0xc022a6c0a90056 0x14a22a7c2ff006a 0x14d4169452982c6 0xa5e14b835c8a6b)))) (q (q (q (w 0xc7c1c3845b067d 0xf061e0836a88b7 0xbaa210c42104ed 0x2ec05a455185c2) (w 0x1cc14140b5816e 0x2ee0c28192816f 0x1622a9c1db0339 0xdd416c4555839e)) (q (w 0x14822acc0f50aaf 0xa542ac4521808a 0x156e12f82dc8ab3 0x2a22aec38d0849) (w 0x3d60dc829501ea 0x157e21f83b70325 0x292275c28f09d5 0xd722b0c0db008e))) (q (q (w 0x158e14a81b906ea 0x159614380330515 0xc14018828f0519 0x36416c45678442) (w 0x15ae15a84ec8ad3 0x154a2b6c0e905bd 0x15be0398553830a 0x2a214ec2a90539)) (q (w 0x46c0d5457181d2 0x104e01784128ae7 0x12f22bac0690011 0x76c277851b059e) (w 0x56e0ad8334859f 0x89a278c17509e1 0x13ea2bbc2370532 0x13722bcc1df03c2)))))) (q (q (q (q (q (w 0x1940e1457b8546 0xa8c227457d80c2 0x440e185768aff 0x6441b1819306c2) (w 0xf4e1e981928b03 0xd9a2c1c1d106c5 0x13f40e88191028e 0x8f410e4147896a)) (q (w 0x161e1e3836a8b0b 0xad41b4458983b6 0x130e15184c28b17 0x1636180824d0445) (w 0xec2003c0070a81 0x53c0df805b0896 0x67c09581950322 0xf2c1d6838d0a66))) (q (q (w 0x6420a7c10d030a 0xe340a7812b028a 0x5160868185075a 0x5440aa84bf0255) (w 0xe020a7c441021a 0x67c009844b00b6 0x107c259819505da 0x6141d583a909fa)) (q (w 0x54608680fd05c2 0x6141c6800b0289 0xe0413683548017 0x2c21282ed001e) (w 0xecc0a8812d0046 0x53c170810d05ee 0xd52007c0fd030a 0xbb417582350836)))) (q (q (q (w 0x8c174800b084a 0xb8408682f7025a 0x6542ae82ec8017 0x51629882f4825b) (w 0x220a7c2150a5d 0x95c251407d80fa 0x6140e782ce82a3 0xb4426d84ac837f)) (q (w 0xaac16d42358546 0x107c037426d84c2 0x61428581fa859f 0x9403d42e983b6) (w 0xa2203dc19d0336 0xda2015c02b005e 0xf9c10e402f8572 0xae415d84fa8337))) (q (q (w 0x11641ed81fa8513 0xe041d3811486ab 0xb8c0c683cc8703 0x9d4139836306be) (w 0x162c22f84e3096a 0xd4417a418d84d2 0xb8e1e58507033e 0xcb40f085870a65)) (q (w 0x6409941118222 0x8841824019826a 0xabc1f5411d823a 0x6cc0d441358566) (w 0x614039819c8443 0xfac1f1821c8567 0xd460868532865b 0xd5a1d3c4c50975))))) (q (q (q (q (w 0xf2417c4357863e 0x77c0a4800e85f3 0x13f40c283510322 0xbac1d485070966) (w 0xb8407e83ab083e 0x66e0e1819a8293 0xbae0cf8353016d 0xb21a8c0750501)) (q (w 0x99c1a4402d8062 0xd4e14782228693 0x43a1d4c4d903f5 0xd3a087c1870312) (w 0x21a7c21900ee 0xc8c27d400180c2 0x154420e800e8647 0x1640e881cb01fa))) (q (q (w 0x4340df400f8622 0x106e0e785008793 0x76c25d845f096a 0x11060828536883b) (w 0x14041a081f70975 0x10b425a843508c6 0xc7c18884290a0e 0x10b6296838683ef)) (q (w 0xa2a11fc1f7047d 0xfc055444b810a 0x12fe07e819088c7 0x140226cc1c706f9) (w 0x61c0c8435586aa 0xadc195836889b7 0x1b403881c28a17 0x13ec0e5836080db)))) (q (q (q (w 0x8c01082ea8a5b 0x7641d9402180e6 0x44c1a741d983ba 0x14cc093819085d7) (w 0xf6c1e5838d03f6 0x1ee221807a824f 0x27a1a7c06506f5 0xa0a01cc03900e2)) (q (w 0x110e03681c30432 0xaa4297c2ab0459 0x4c601e81308a63 0x65a2a0c1db06d5) (w 0xcfa2c3c1cd01fe 0x2122c23d048a 0x7c409f400180ca 0xfaa0f8c1a9027f))) (q (q (w 0x136a1f5c2a70542 0x1d40c544db8396 0x62e121832c80eb 0x35c24d458f821a) (w 0x164627882028937 0x82c10281e509e1 0x164e031847283cb 0xd9a00fc049003d)) (q (w 0x11c2354049839e 0x1656045800886cf 0xbba2cbc0470159 0x2bc2c842ef8622) (w 0x73407f8190815f 0x10404080a4839b 0x16660bd81e68b23 0x11da2cdc32706d5)))))))) (q (q (q (q (q (q (q (w 0xddc213459d80c6 0x2be0ea80ae86ef 0xd022cfc40903f5 0x1941d84327864e) (w 0x9140cd45a180c2 0x6408181328b47 0x169e02080088b4b 0x7940f4817503a9)) (q (w 0x20c2b841e581ce 0xc242c683048ae3 0x3a414a80a88b1b 0x58e0b184848b53) (w 0x8b2266c4cd0a01 0x9b412e82a98552 0x98c11645ab85b2 0x16b61b8835c84c7))) (q (q (w 0x153403e45af8616 0x16c626384ec8a9b 0x12ac11382eb0385 0xe9e1d3844c8387) (w 0x16462c8807d0151 0x66a204c409064d 0x100410045b38052 0x8404f420184e6)) (q (w 0x100422b835e8043 0x115e18b820f04e6 0xbb22dac2950b5d 0x107c1e68277031e) (w 0x110c2bb418f89c6 0x117425681890576 0x108420383f90202 0x9a40c782770a06)))) (q (q (q (w 0x14f20c7c06305c2 0xb9e25a819705ce 0x73c2068407071a 0xaec011832c85db) (w 0x101c04f84ad0506 0x167a011c269072a 0x1942d141dd83ba 0xa0c170802900c2)) (q (w 0x10fc1fe819f0326 0x11541e5838d0962 0x9a42808459089a 0xd02206c1850622) (w 0x1b40b582270652 0xff408080ff07a6 0x116422a815f071a 0x15342d4407180e2))) (q (q (w 0x1042a34329852a 0x148419480670012 0xc9a194c29501aa 0x85c13f416b82d6) (w 0x5ac1e9828909f6 0x40410bc193030e 0x9e40af85870542 0x63c011432786fa)) (q (w 0xa8413482790862 0x63e1b884a28047 0x147420e80770701 0xa84108821687a7) (w 0x33413c82770b0e 0x12c427483fd0b3a 0x11342298455071a 0x73c134850108b2))))) (q (q (q (q (w 0xca40c782778622 0x12bc27082b2831f 0xace23e849303b6 0x164c0c283d30819) (w 0xf2c092806100ca 0x11541fe816b08b2 0xc9c18881cf0a02 0x11541c684b107fa)) (q (w 0x9a42808459089a 0xacc0b5c311039e 0x73c0c781b30376 0x169c268418f86e2) (w 0x14842c8808300ce 0x14f2159c29501d2 0x46c2c64327867a 0x10c41ca809e87a7))) (q (q (w 0x882006c015001a 0x73c2bf4015827e 0xfdc067825a8443 0xabc2be82d305a2) (w 0x9a40e182eb0956 0x16ca0e1c06500c2 0xa0c256819f0486 0x1614168425b84d2)) (q (w 0x12b2157c1350a7e 0xa8c15a83630706 0xbae0c2825a85a7 0x1841bd82190916) (w 0xa0c2568275026a 0x114c1e584b109d2 0x1241088459089a 0x115c25183110402)))) (q (q (q (w 0x127a09ac2690546 0xd2a100c1cf05a6 0xd8c01384530002 0xa8c0e7826903f2) (w 0x664100849f0003 0x64417283608403 0xb9627e84b5079a 0xb4c1b185b10001)) (q (w 0xa8c04c81cf056a 0xb521a5c18f093e 0x158423542d5819e 0x13a413a805f05aa) (w 0x128c188804908a6 0xe0e15181bb04d2 0x14e20c7c18f093d 0xb4a1e0c4c90782))) (q (q (w 0xed40cc81cf0002 0x88422f856a8003 0x63c1da800108e6 0x75410140018696) (w 0x5600a811702f6 0x45e15382a109f5 0x127c00083750929 0x6660008494831f)) (q (w 0x560db81eb0029 0x11f404181eb81ba 0x20c23b42d386e6 0x162c19d835e8697) (w 0x101c1c284b508ca 0x2921afc4ad046a 0xcec066436786ce 0xb4415182690b16)))))) (q (q (q (q (q (w 0xfe427184c5082a 0x7ac0cc433b84ea 0x11ec18f818c83d7 0xb4c1a581eb0ae6) (w 0x63c1518199036e 0xa8c15a835e831b 0xe841d941eb80d6 0x101c12b814701a2)) (q (w 0xe4411a81e103be 0x128a0a3c3ef095a 0x63c0cc837303d6 0x7ae18884b883c3) (w 0xa8c02f836702a2 0xa8c134833a846b 0x6dc06e823485a7 0x6641b982b505a6))) (q (q (w 0x9a40a34235831e 0x51e0c282b50546 0x10e42bd831f0b09 0xa8c134825701a2) (w 0xf9c1ce81eb056a 0x51c03b857d06f2 0xad4169806100ca 0x128c0f0823508e6)) (q (w 0x63c00082a3031a 0x124a068c19906e6 0x126c0358073002a 0x18c15182b5081e) (w 0x51e15a82d2802b 0xdcc0688063002a 0x60c780010332 0x9a40ce82e50789)))) (q (q (q (w 0x560ed8185039e 0xde41bd83e1055d 0x10a40e182eb00ee 0x115c1e28407082a) (w 0x19403082690442 0x3460e782a306fa 0xe341fe80ff042d 0x116422a815f05da)) (q (w 0x9a418885010046 0xa841538063039e 0x1c40af800d040e 0x18c0e783110a02) (w 0x3610382a1054e 0x157c1f5818906f5 0xa0c17082150432 0xf4c10882ed0942))) (q (q (w 0x9f403580910046 0x81c0e7806304d2 0x157c0c383c08047 0x4fc250814105c2) (w 0x6a42b9810503ae 0x81c15080230356 0x9a424a81cf04f2 0x6cc2d784d500c6)) (q (w 0x6ec2da40238596 0x56039801480e3 0x11dc24a80ff8916 0x11f2011c02300e2) (w 0x4fe0d9832904ee 0x6cc09f82b308e9 0x57e184835c827f 0xca209fc023027d))))) (q (q (q (q (w 0x5ac23e418d8376 0x8c09f8495031a 0x8c00684a2827f 0x1252006c495027e) (w 0x127a011c00d0402 0x8c24a813f876a 0x1ac09a4023801a 0x11dc06883390706)) (q (w 0x123a068c49f0916 0x3406883b5002a 0x103a006c4950046 0x71200ac073056a) (w 0x5ec27881e703a6 0x3400081b70a8a 0x3600c81028003 0xc6a011c219029d))) (q (q (w 0x15ca068c1130432 0xa5416e41038366 0x15142cc82048227 0x141c005413581c6) (w 0x65409683b70422 0x61407e82e10292 0x34603b80d08017 0x4b6125824905b5)) (q (w 0xffc1c6842300dd 0xe340cb406f8806 0xc601883048293 0x15b20a7c4c5070d) (w 0xc84191416b852a 0x3ee07d8190831b 0x6140ed83a90325 0x6660778376831f)))) (q (q (q (w 0x2ba0d7c1af03c9 0x8c17b40af81ae 0xc9418f819a8047 0x10e02180a68337) (w 0x1302053c25f05b5 0xb3a0e1c2d904c2 0xe2c13f41c589fa 0x61e0c3819283a7)) (q (w 0xd420f0c2490459 0x13c02a41e584de 0x15603b8446809f 0x12fa0f3c2610459) (w 0x54423741eb8752 0x80601f80a482a3 0xcb2036c03b00d9 0x85e13f8281004e))) (q (q (w 0x4c2048c0910359 0x47c048413182e2 0x4ec0e481908123 0x4541c083a50202) (w 0x1d40ce8077039a 0x6141e5838d0a66 0x75c156836e80eb 0x155a03bc1a50516)) (q (w 0x6c4222410181de 0x5c61bd83ea822b 0x131422c832706d5 0x64c0c783b7071a) (w 0x1594112418f830a 0x696161855a833b 0xd5207dc1d101f5 0xa5428641c983b6))))))) (q (q (q (q (q (q (w 0x39c1b984268443 0x3a40164235836a 0x6a40d5815d0246 0xb60da829500e2) (w 0x812091c1cf03f5 0x5b20aec0ef03aa 0x441c042498196 0xaf2008c02500b6)) (q (w 0x19403d424b865e 0xd3a03dc18500c2 0x145c179425780c2 0x8e416c425f85ea) (w 0xc7c26683408473 0x4b4111426f8622 0xa440428504825b 0xbfc0b0833484ef))) (q (q (w 0xafc2b24161860a 0x5b6067816c84f3 0x48a0bbc17703a9 0x944143412382de) (w 0xc4090429185fe 0xabe10f83e88063 0xace12e837105ad 0x150a15ec07f0519)) (q (w 0x14941ab42cf856a 0xe9c1b0426f84de 0x82c10481c703ae 0x9be188826f02ca) (w 0x22016c2210059 0xe1a169c08700fe 0x22158c3e30562 0x10ac0a2408d811a)))) (q (q (q (w 0x9740f341458796 0x9b415482d883cf 0xafc0f342a989ae 0x14ba0f3c2d905be) (w 0x135c15481e7057e 0x57e0db815e83cf 0x92a137c0ef04dd 0x9a427242a98486)) (q (w 0x12dc16842bf8546 0xb8c22642d18546 0x51423042d788b2 0x10ea0a2c36b08ce) (w 0x24c14542d986e6 0xb76049811485b7 0x97a171c13d0b49 0x141c26282b18562))) (q (q (w 0x5fc0bc81d485cb 0x7a40bb83f082f3 0x5fe149844a82ef 0x6aa01fc03f009d) (w 0x13e419f404f811e 0x6ae0fb84d2811f 0x96410d83df07e5 0x1e4014823d02e6)) (q (w 0x7dc17a81ab08b6 0xa618882e1063e 0xaec0ec8237075d 0xda41b5836106c6) (w 0xe342628459005e 0x2140f6402f876e 0x3de07b81a480f3 0xda2040c0810401))))) (q (q (q (q (w 0x5fa0d5c36d02aa 0x87c148417f8592 0x26c295828083db 0xc7c1c384dd08c2) (w 0x1124095409b856a 0xb60da802c8257 0x163a100c1b1084d 0x2dc14082a70542)) (q (w 0x12c413a8055033e 0xe541c984e30966 0x18c0c2807304d2 0x10041f584508437) (w 0xeec10e83bf07c6 0xa0408681290486 0x12cc258819f016e 0xec01c818504d2))) (q (q (w 0x18c039821b013e 0xe41db85108073 0xa0201cc18500c6 0xee03980b70316) (w 0x120a04fc1db0929 0x8e426540b78072 0x98c16f4129858a 0xa1a0c5c4f7034a)) (q (w 0x3cc2cb419d833a 0xc0418e854081e7 0x4a40f084ca834b 0x78604181148253) (w 0x482058c0b10539 0x36c040421b8446 0x27403680a08103 0x28606c84f480db)))) (q (q (q (w 0x9ca10ec24d0295 0x22111c2a304d2 0x1a402140918122 0xf2c1d6812a8087) (w 0x13cc0044069820e 0x4ae0bc8544820f 0x128c1b981b901ce 0x8e6151827482f3)) (q (w 0x5603182a30029 0x82a12cc0630015 0xdcc0db818109b2 0x15e20c0c2a300c6) (w 0x9ac1078583056e 0x8e413d836b06d2 0x13142008459063a 0xefc1c683070a9e))) (q (q (w 0x2c1dd84a1076e 0x2e07e82a300c6 0x2c100c2010915 0x128c1b981810906) (w 0x16ba005c17908ee 0x6dc0954181836e 0xdcc147849d016e 0x82c0c080b68417)) (q (w 0x5e40058477093e 0x79c24e40b78946 0x11dc1b9820b016e 0x2c24f81790946) (w 0x35c25183730402 0x2de15a82be8017 0x72c0aa80270761 0x184032853503a2)))))) (q (q (q (q (q (w 0x10e4167857b0722 0xa8c13482b5016e 0x2c616080b0816f 0xf3a0a4c0fd0291) (w 0x13142c5413b8276 0xa320aac4c307f2 0x137c1b041d18346 0x12540e78063032e)) (q (w 0x806126835283cf 0x69c1f681630601 0x46e08d81b30612 0x122a0b1c001092d) (w 0x6c423a411b8236 0x155424141a7836a 0x8e608d84828417 0x78424a424d8aaa))) (q (q (w 0x98e02f857083c3 0x11dc245824d03c1 0xdd4077817683c3 0x4c424a846b0362) (w 0x122c07e81c50756 0xc44105848300c6 0x120a08dc1e10236 0x46c251405980b2)) (q (w 0x25604a81068237 0x13a083c5550929 0xa2a027c2bd006a 0xda0f0c0890526) (w 0x25400b81e10172 0xde1498089009e 0x128a027c2dd0915 0x13e0278239020e)))) (q (q (q (w 0x162c25680270335 0x194013c2b50816 0x334203845f00c2 0x9a418882a30822) (w 0x13c251849d012b 0x13c08d849e809f 0x18c1ec8248809f 0x8a412e814a8173)) (q (w 0xc1c17f810786a6 0x46e027850d06e2 0x9b4155804d0169 0x13605880d9045a) (w 0x14f422684c506d1 0xaac11d82ad061e 0x6c00e826104da 0x3640268495045a))) (q (q (w 0xc7419881990162 0x13c1b880030236 0xdc410081068037 0xa7c2278406803b) (w 0xc14109812d0506 0x1ac06c849d04d2 0x12540e781a30006 0xc1c1b8801b0362)) (q (w 0x6f200dc093009e 0x13609283390016 0x28c06085ab0225 0x48400e835d009a) (w 0x13c18383710036 0x15a2058c1250006 0x12240e7837d053e 0x164c14782c50302))))) (q (q (q (q (w 0x6c23f8071012e 0x1402783710162 0xcc00e40038006 0x6dc026847e800b) (w 0x7600081bc8037 0x143400280010061 0x760278307003a 0x74071801b0255)) (q (w 0x127c0278371091a 0x6c2b3808c8037 0x127c02783070006 0x30412e81128037) (w 0xcc004807f0436 0x1c411080a30062 0x13c1b883070036 0x24200dc49f0006))) (q (q (w 0x7604581a10006 0x14182811f0b29 0xc00d801d0a1a 0xe24f804f060e) (w 0x73c1b5814908cd 0x6a40eb8115092a 0x149c08d831d00c6 0x143426a849f0006)) (q (w 0x40c241849f009e 0xc741a440058006 0xc3c18c802f08d6 0x3f40f381970172) (w 0x18c0e78483093a 0xc1c24f8371092a 0x140d981b1009e 0x11dc24f800309d6)))) (q (q (q (w 0x13c24f8003005a 0x55424b40038916 0x117a002c3b500c6 0x6e2c581cf089e) (w 0xc1c00182cb052d 0x6c27f401d809e 0x7411a82a3092a 0x153c18e848b06ba)) (q (w 0x7602783070006 0x6d423c801b034d 0x740d882a3000a 0xc2a7831d0916) (w 0x2a002c04f060e 0x106424a401b8672 0xc1ae82930036 0x76002804f060e))) (q (q (w 0x122c001803503a1 0xd8c263836e805b 0x6b415681d70546 0x125404981cf0516) (w 0x740d8835b005a 0xc2a7831d0916 0x16002804f060e 0x76198821f0605)) (q (w 0x1602783b90009 0x122c0da80370005 0x140018419093a 0x8f422f84e6805b) (w 0x7e41688141089e 0x6d404181f10546 0x122c19c82f108ee 0x73c027802d056a))))))))) (q (q (q (q (q (q (q (w 0xc1da8003000a 0xdd40af4003800a 0xe64010803a800b 0xa9c15084b30962) (w 0x12bc10383b7077e 0x73c134807300c6 0x4640ba81328043 0x14442ae82ee805b)) (q (w 0x4c013402f81fa 0x131427481e504e6 0x4e22684530962 0x9e0fd814d00e9) (w 0x113408284c50349 0x14b2018c3630a36 0xa8c0094033850a 0x7d415a814704d2))) (q (q (w 0x1274009c2a30006 0x158c25240358016 0xc2401a800108f2 0x129c0dd8220806b) (w 0x129201bc00108f2 0xde01b803b8002 0xc0c283090061 0x3cc236404d839e)) (q (w 0x7240c7817300be 0x11e40dd829503b6 0xec00081cf0006 0x76c0c74037806e) (w 0xd401b81628077 0x125c0e78030806f 0xa8c00181850612 0xf2c2208494809f)))) (q (q (q (w 0x162c1098467060a 0x153c18e804f049e 0xd4184800305e2 0x9403d4035806e) (w 0xe342a98537032a 0x960c281db0796 0x11341e584b104b5 0xf1c2a9403788b2)) (q (w 0xa34156806b06de 0x119a027c1db050e 0xbf41714025804a 0x10ba038c48502b6) (w 0x7742a0833d048e 0xf54233853d03f6 0xf1425983cb096a 0xc040828537097a))) (q (q (w 0x13415382a100e2 0x6141788161039e 0x13600181db0612 0x148403ac2d30515) (w 0x13bc25e80c9055a 0x6141808105039e 0x76c14983090376 0x941b7407b8006)) (q (w 0x2403f828b055a 0xbf4099801901f2 0x1ec18e8347009e 0x4740f681db009a) (w 0x11dc0dd829306ba 0xd413e83090006 0xa4c16c84948033 0x64240803508ee))))) (q (q (q (q (w 0x1c40b04025824a 0x12042a78025009b 0xa4c0f681250032 0x9601a830908ee) (w 0x9400c83590931 0x2a2012c03508ee 0x39c289852105a6 0x11dc149811d004a)) (q (w 0xc2401a80190902 0xd6424f4019824a 0x136c2d0402588ee 0xe34034805501f6) (w 0x14ec01784250796 0xbe07e81850622 0x3d4035803703e9 0xbc402f806104e2))) (q (q (w 0x61424e802f0422 0x91410b40358006 0xa842ac82ad04fe 0x9a41788275053e) (w 0x1bc0e28407086e 0x1274017820f006a 0x11dc24180030622 0x2c00c849f004a)) (q (w 0x9404f8002804b 0xd60c28126805f 0x91c217816703d5 0x13b41b58299046e) (w 0x1164233836306c2 0xde0e78185006a 0x7fc217829b0381 0xbc401b404f848e)))) (q (q (q (w 0x5aa02ac02f0006 0xc414f80e90386 0x154243830706e2 0xa540018185039e) (w 0xc600c8477093e 0x14dc192810b0b01 0x12cc27e84ed0a82 0xf5c22c846700b6)) (q (w 0x48c01a82e907aa 0x73c0c7818502de 0x6442cd8010806b 0xe3426285530a6e) (w 0x106c22c844d0796 0x6140e7818f006a 0xbc018800305e2 0xd8a008c025092a))) (q (q (w 0x64c1c684590546 0x2a40e3805f030a 0xc06e80850406 0x9600881b90526) (w 0xe340c285110905 0x17c156836d08ce 0x21400b80a900ea 0xa4c00c81d701ba)) (q (w 0x2fa017c0030372 0x5f402980090166 0xa8c28c84170a96 0x37400b81650622) (w 0x9404280790016 0x440dc8293005e 0x2c0098010804b 0x11dc24a8025093a)))))) (q (q (q (q (q (w 0x9606d803e8027 0xa017c1db006d 0x128a018c01303b6 0x82c24380358aaa) (w 0xce401fc0130032 0x119c1ed802680a7 0x73c2b581bf006e 0x4c008800305e2)) (q (w 0x9e0188053093a 0x2405e806700b9 0x12c145802500ae 0x214116804304ca) (w 0x11a400e829302fe 0x6fc01b810508e2 0xc1c19c802705e2 0x5940fe80cf0192))) (q (q (w 0xc40e7801103f6 0xc00c8013007e 0x8bc0a9804e804b 0x8b41b6836b039a) (w 0x740bf84c509fa 0x41423883d507ae 0x73c0df8037004a 0xc00c82f1030a)) (q (w 0xce401380130022 0x4601f8031060e 0x92a009c0ed0315 0x16242a94019848e) (w 0x960058494803b 0x1252013c1ed0099 0xe22018c011076a 0xc4424180630546)))) (q (q (q (w 0x153a01bc00b0022 0xc240db82d9004e 0x35c0614027806e 0x119c1b581d7015e) (w 0x2bc063403f8796 0x67c299806b03ae 0xccc1828105007e 0x13417d825104a6)) (q (w 0xc7416581850132 0x36006802c807f 0x9c008803f0005 0x32013c1b70612) (w 0x3609e811902ea 0x6c18480270a9d 0x4a00dc031006e 0x4c423580f70a62))) (q (q (w 0x3ac07e81c50756 0xdd400283390906 0x4424f800b051e 0x15a2002c01100c6) (w 0xdc416282af0a62 0x63c2514013851e 0x12540ed81cf00c6 0x1400880030026)) (q (w 0x4e0e7803a800b 0x127400d8005093d 0x127c0018015000b 0x75409a40158022) (w 0xc240db800d06ea 0x7419e8522801b 0x1cc0e782e90ade 0x6e00880050006))))) (q (q (q (q (w 0xc00880390009 0x6c0068494803b 0x3600a801d0906 0xbc400580210929) (w 0x3400280110006 0xe1c26385008007 0xd14118818c800b 0xb1424e400b8682)) (q (w 0x424e400d8002 0x50c0ec4011851e 0x12ec2a8834107ca 0x13141b283fd04be) (w 0x113422984550482 0x7dc17081f5099e 0xfaa00ac311063e 0xa4121825f07c6))) (q (q (w 0x8fc18f8015054e 0xdc424a84a303ee 0x128417082cb06ea 0xaa4002401b8006) (w 0x8fc0e782a1054e 0x128416584a3002a 0x6dc13740058006 0x12842518005092a)) (q (w 0x16000801b0006 0x674114825d0439 0x6c002830b050e 0x340018001093a) (w 0xb840f740058022 0x113412a82e4801b 0xc7c18881f5099e 0x23c158401185c2)))) (q (q (q (w 0x142c00882a5059a 0x4618882e1070e 0xa8c134809b028d 0x4618f8010802b) (w 0x6e001830d06b9 0x7d200ec1f3070d 0xaca008c011098e 0x102401940218586)) (q (w 0xdac00c836c804f 0x76c18f81448033 0xb615180108053 0x312018c10d0289) (w 0x113416b814f00d6 0x89201bc31f021a 0x8ac147840504f2 0xb1c053403b8006))) (q (q (w 0x10e00184a0807f 0x1424182590941 0x105c0a8404b8006 0xc00884a0809b) (w 0x13e07884628023 0x6a020c0410905 0x6e42458235035e 0x72029c49f052a)) (q (w 0xce415a8177009a 0x6e40bc84a10916 0x39c02982a30006 0x127c04a8178803b) (w 0x7600e837500a7 0xd8c1198215022d 0x7540ac8037050a 0x81410481c702ca))))))) (q (q (q (q (q (q (w 0x44401881d703be 0x120c06e81b9063e 0x14c1ba801d0002 0x600184a102f2) (w 0x1424f82a30021 0xe3a008c1790002 0xac02683dd055a 0x1c00b8009009e)) (q (w 0xc7c06e808500f2 0x6e4001849f0942 0x120c0bc83390526 0x46000849d0022) (w 0x441ba80050035 0x424e82930372 0x1a000c1790672 0x1e149800300fe))) (q (q (w 0x62002c00500b1 0x38401f4011898a 0x6e0dd84828033 0x120a00ec30b0905) (w 0x5d4241402b82f6 0xde0d984828063 0x120a01fc1b70905 0x11c241404d8306)) (q (w 0x1160228482808f 0x6c00e82950b59 0x1261518048809f 0x82029c1cf0175) (w 0x104c2844021851e 0x5c04480ab0152 0xab408282f880ab 0x141c262838700ee)))) (q (q (q (w 0x1840b84057863e 0x61a02cc0d100ca 0x43c011405b8396 0xc64150855f0312) (w 0x108c200855104ea 0xedc1de83bf0a0e 0x140c0cb820f0422 0x8e13482e101fa)) (q (w 0x22014c10d0051 0x572020c041008a 0xc607782090062 0x10406a80850155) (w 0x6d402a4045800e 0x98405040558526 0x841b8803b045a 0x11201dc28f0043))) (q (q (w 0xa8c24f40458036 0x4600883b680bb 0x82022c2930089 0x17401a828f053e) (w 0xd616282da8043 0x442574061851e 0x73c23e849303b6 0x4420e848a8023)) (q (w 0x46030803b04fa 0x12a424880630025 0xc030801108f6 0x21c2ba40118076) (w 0x1c02080ab015a 0x8400880e90036 0xa84153805d051e 0x92008c2a3053e))))) (q (q (q (q (w 0x14a419b40138672 0x7a401583c28043 0xa3c1628100804b 0x4424a805d053e) (w 0xae00084948023 0xc7c1a180570869 0x9f401684a08077 0x11da016c4a30006)) (q (w 0xb424f4041840e 0x940184057851e 0x9601f837501de 0x11dc02580350915) (w 0xb60168057093e 0x4a413b4031808a 0x37c02a403581be 0x5c004403f8112))) (q (q (w 0x105c004c0db0a96 0x5c01f849e802f 0x122c04481b50076 0x128400382930052) (w 0x424a816f0006 0x601680310946 0x4402040178026 0xf240174017802e)) (q (w 0xac02283390916 0x5b4004846a8053 0x73c1b1845907b6 0x6d404280070526) (w 0x1e01580450052 0x5fc14983710069 0x400b8007093e 0xff401340018022)))) (q (q (q (w 0xe4c1cb84b5098a 0x78c25d4007872a 0x11341c684c500b6 0xdfc1e8803308b2) (w 0x85415d842c8013 0x10f401e83fa8023 0x424036800b01a6 0x1c09c813702d2)) (q (w 0xdfc1cf82270012 0xdb40d5813a800f 0x34a004c2b9098a 0x2e036812f00a2) (w 0x11da00bc0010939 0x5424f40278056 0x5600180170942 0x7c03e4029804e))) (q (q (w 0x17c07c80a50102 0x11c07284c30aa2 0x83423584e906ca 0x6c00682d508a6) (w 0xc4423b82a30092 0x127424f80290086 0xa42aa8001002a 0x3c1888006801b)) (q (w 0x2a003c2a1054e 0xd0c08482270746 0xff421982890012 0xe6c1d684c5029e) (w 0xc5418981c70396 0xdf420183f907fe 0x440038275019a 0x3c134831f01ae)))))) (q (q (q (q (w 0x3425140078362 0x94025848a8013 0x2e0048027092a 0x2c00b80390915) (w 0x340038494801b 0xb2c03180170086 0x1e013800b0012 0x2400381cf0009)) (q (w 0x147c02940058946 0xa5a003c185021a 0x4c0024009806e 0x2c07f80168017) (w 0x7f4287809c801b 0x10c2007c3d7072a 0x18c00784fd05ce 0x3401b800b039e))) (q (q (w 0x2600e8008801f 0x13400c80210699 0xa7c004846b04ce 0x2640018001040e) (w 0x34002801d006e 0xe005800f0196 0xc1b8813f0015 0x8540e94003800a)) (q (w 0x8a004c2bb0656 0x10c0018063039e 0xe23b80170016 0xc5c11185490091) (w 0x95c1fa400d841e 0x8641688157019e 0x7e415a8009016e 0x73c15182690672)))) (q (q (w 0x1424f800b001a 0x360218001093a 0x61400380590a29 0x340028003009e) (w 0x127400582690012 0x98c01140078002 0xa54003848b036a 0x340028003009e)) (w 0x424e800b039e 0x86 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2349830 : (runProg 5 (evenMask 217) (s2349830,get4 s2349830 0) p2349830).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  intro h14 h15 h28 h36 h44 h52 h58 h59 h63 h64 h78 h100 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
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
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u79 := (R (R (R Z3969 u15 15) u36 36) u100 100)
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u124 := (R (R (R Z4111 u36 36) u60 60) u100 100)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u26 := (R (R (R Z4038 u36 36) u90 90) u100 100)
  have u42 := (R (R (R Z4103 u36 36) u100 100) u106 106)
  have u50 := (R (R (R Z4106 u36 36) u100 100) u114 114)
  have u62 := (R (R (R Z4112 u36 36) u100 100) u126 126)
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have good : Claims4 f s2349830 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1632 u28 28) u64 64),Z3713,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u79 Z543 79),(R (R Z2193 u44 44) u59 59),Z4019,(R u79 Z543 79)⟩,⟨(R u50 (R u26 Z903 26) 50),(R (R Z2642 u113 113) u123 123),(R u50 (R u26 Z903 26) 50),(R u50 (R u26 Z903 26) 50)⟩,⟨Z1226,Z3325,Z1226,Z1226⟩⟩,⟨⟨(R u1 Z91 1),Z1811,Z3778,(R u1 Z91 1)⟩,⟨(R (R Z591 u28 28) u44 44),(R u62 (R u42 Z2335 42) 62),(R (R Z4107 u36 36) u100 100),(R (R Z591 u28 28) u44 44)⟩,⟨(R Z983 u81 81),Z2812,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1373,Z3473,Z1373,Z1373⟩⟩,⟨⟨Z175,(R u37 Z1961 37),Z3835,Z175⟩,⟨(R u79 Z772 79),(R u79 Z2412 79),(R u79 Z772 79),(R u79 Z772 79)⟩,⟨Z1076,(R (R Z2881 u52 52) u64 64),Z1076,Z1076⟩,⟨(R Z1470 u61 61),Z3570,(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨(R u42 (R u26 Z469 26) 42),Z2051,Z3883,(R u42 (R u26 Z469 26) 42)⟩,⟨(R u79 Z812 79),(R u57 (R u50 Z2490 50) 57),(R u79 Z812 79),(R u79 Z812 79)⟩,⟨(R u85 Z1168 85),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u63 Z1571 63),Z3644,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1657,Z3719,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z548,(R Z2218 u105 105),Z4050,Z548⟩,⟨Z943,(R u124 Z2682 124),Z943,Z943⟩,⟨(R u57 (R u26 Z1245 26) 57),Z3333,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨(R u1 Z104 1),(R u101 Z1889 101),Z3786,(R u1 Z104 1)⟩,⟨Z614,(R u78 Z2359 78),Z4150,Z614⟩,⟨Z992,Z2816,Z992,Z992⟩,⟨(R (R Z1390 u89 89) u123 123),Z3508,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩⟩,⟨⟨(R u78 Z284 78),(R u101 Z1985 101),Z3866,(R u78 Z284 78)⟩,⟨Z777,(R u79 Z2421 79),Z777,Z777⟩,⟨(R u21 Z1085 21),Z2906,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u26 Z1501 26),Z3578,(R u26 Z1501 26),(R u26 Z1501 26)⟩⟩,⟨⟨(R u78 Z496 78),(R u57 (R u42 Z2067 42) 57),Z3900,(R u78 Z496 78)⟩,⟨(R u78 Z816 78),(R (R (R u50 Z2562 50) u52 52) u58 58),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1189,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z1189,Z1189⟩,⟨Z1584,Z3663,Z1584,Z1584⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u50 (R u42 Z1732 42) 50),Z3756,(R u1 Z43 1)⟩,⟨(R u79 Z555 79),Z2256,Z4058,(R u79 Z555 79)⟩,⟨Z954,(R u62 (R u50 Z2764 50) 62),Z954,Z954⟩,⟨(R (R (R u26 Z1310 26) u28 28) u58 58),Z3427,(R (R (R u26 Z1310 26) u28 28) u58 58),(R (R (R u26 Z1310 26) u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z128 65),(R u37 Z1907 37),Z3823,(R u65 Z128 65)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u63 Z2385 63),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R Z1015 u28 28) u52 52),Z2838,(R (R Z1015 u28 28) u52 52),(R (R Z1015 u28 28) u52 52)⟩,⟨(R u124 Z1427 124),Z3521,(R u124 Z1427 124),(R u124 Z1427 124)⟩⟩,⟨⟨Z371,(R u101 Z1998 101),Z3875,Z371⟩,⟨(R (R Z798 u14 14) u15 15),(R (R Z2456 u44 44) u64 64),(R (R Z798 u14 14) u15 15),(R (R Z798 u14 14) u15 15)⟩,⟨(R u21 Z1133 21),(R u57 Z2927 57),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u62 (R u26 Z1518 26) 62),Z3610,(R u62 (R u26 Z1518 26) 62),(R u62 (R u26 Z1518 26) 62)⟩⟩,⟨⟨Z521,(R u42 Z2135 42),Z3922,Z521⟩,⟨Z820,Z2594,Z820,Z820⟩,⟨Z1201,(R u124 Z3307 124),Z1201,Z1201⟩,⟨(R u79 Z1596 79),Z3670,(R u79 Z1596 79),(R u79 Z1596 79)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1785,Z3762,(R u65 Z64 65)⟩,⟨Z565,(R u37 Z2278 37),Z4070,Z565⟩,⟨Z969,(R u62 (R u50 Z2771 50) 62),Z969,Z969⟩,⟨Z1341,Z3437,Z1341,Z1341⟩⟩,⟨⟨Z149,(R u101 Z1933 101),Z3829,Z149⟩,⟨(R u79 Z760 79),(R u63 Z2394 63),(R u79 Z760 79),(R u79 Z760 79)⟩,⟨(R u21 Z1050 21),Z2859,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u124 Z1439 124),Z3564,(R u124 Z1439 124),(R u124 Z1439 124)⟩⟩,⟨⟨Z404,(R Z2033 u36 36),Z3879,Z404⟩,⟨(R u79 (R u78 Z807 78) 79),Z2484,(R u79 (R u78 Z807 78) 79),(R u79 (R u78 Z807 78) 79)⟩,⟨(R u85 Z1158 85),(R u124 (R u122 Z3091 122) 124),(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨(R u63 Z1557 63),Z3616,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨(R Z533 u15 15),(R (R u42 Z2142 42) u58 58),Z3930,(R Z533 u15 15)⟩,⟨Z883,(R (R Z2619 u52 52) u59 59),Z883,Z883⟩,⟨Z1217,Z3319,Z1217,Z1217⟩,⟨Z1609,Z3707,Z1609,Z1609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1653,Z3715,(R u65 Z19 65)⟩,⟨(R u79 Z544 79),(R (R Z2194 u44 44) u59 59),(R (R Z4022 u36 36) u100 100),(R u79 Z544 79)⟩,⟨(R (R (R Z934 u81 81) u90 90) u114 114),(R Z2643 u113 113),(R (R (R Z934 u81 81) u90 90) u114 114),(R (R (R Z934 u81 81) u90 90) u114 114)⟩,⟨Z1227,Z3327,Z1227,Z1227⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1813 u97 97) u100 100),Z3780,(R u1 Z92 1)⟩,⟨Z597,(R u62 (R u42 Z2341 42) 62),(R (R Z4110 u36 36) u100 100),Z597⟩,⟨(R Z985 u81 81),Z2813,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1375,Z3475,Z1375,Z1375⟩⟩,⟨⟨Z178,(R u37 Z1969 37),Z3841,Z178⟩,⟨(R u79 Z774 79),Z2413,(R u79 Z774 79),(R u79 Z774 79)⟩,⟨(R u21 Z1077 21),(R (R Z2884 u52 52) u64 64),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R u85 Z1487 85),Z3572,(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨(R u42 (R u26 Z475 26) 42),Z2052,Z3884,(R u42 (R u26 Z475 26) 42)⟩,⟨(R u79 Z813 79),(R u50 Z2547 50),(R u79 Z813 79),(R u79 Z813 79)⟩,⟨(R u85 Z1170 85),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R Z1574 u15 15),Z3645,(R Z1574 u15 15),(R Z1574 u15 15)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1658,Z3722,(R u1 Z37 1)⟩,⟨(R u79 Z550 79),(R (R Z2219 u105 105) u123 123),(R (R Z4053 u36 36) u100 100),(R u79 Z550 79)⟩,⟨Z944,(R u124 Z2691 124),Z944,Z944⟩,⟨(R u57 Z1251 57),Z3337,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z116 65),(R u101 Z1895 101),Z3787,(R u65 Z116 65)⟩,⟨Z616,(R u78 Z2370 78),Z616,Z616⟩,⟨(R (R Z1011 u28 28) u52 52),(R u63 Z2823 63),(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,⟨(R (R Z1391 u89 89) u123 123),Z3509,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩⟩,⟨⟨(R u78 Z288 78),(R u101 Z1995 101),Z3868,(R u78 Z288 78)⟩,⟨Z794,Z2435,Z794,Z794⟩,⟨(R u85 Z1106 85),Z2907,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u62 (R u26 Z1507 26) 62),Z3579,(R u62 (R u26 Z1507 26) 62),(R u62 (R u26 Z1507 26) 62)⟩⟩,⟨⟨Z512,(R u57 (R u42 Z2070 42) 57),(R (R Z3906 u36 36) u100 100),Z512⟩,⟨(R u78 Z817 78),(R (R (R u50 Z2563 50) u52 52) u58 58),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1191,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z1191,Z1191⟩,⟨(R u79 Z1585 79),Z3665,(R u79 Z1585 79),(R u79 Z1585 79)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1765,Z3758,(R u1 Z44 1)⟩,⟨(R u79 Z557 79),(R u124 Z2259 124),Z4061,(R u79 Z557 79)⟩,⟨Z956,(R u62 Z2767 62),Z956,Z956⟩,⟨(R (R (R u26 Z1311 26) u28 28) u58 58),Z3432,(R (R (R u26 Z1311 26) u28 28) u58 58),(R (R (R u26 Z1311 26) u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z129 65),(R u37 Z1908 37),Z3825,(R u65 Z129 65)⟩,⟨(R u79 Z656 79),Z2387,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1037,Z2851,Z1037,Z1037⟩,⟨(R u124 Z1429 124),Z3524,(R u124 Z1429 124),(R u124 Z1429 124)⟩⟩,⟨⟨Z385,(R u101 Z2000 101),Z3876,Z385⟩,⟨(R (R Z801 u14 14) u15 15),(R (R Z2458 u44 44) u64 64),(R (R Z801 u14 14) u15 15),(R (R Z801 u14 14) u15 15)⟩,⟨(R u21 Z1142 21),(R u57 Z2928 57),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u78 Z1529 78),Z3613,(R u78 Z1529 78),(R u78 Z1529 78)⟩⟩,⟨⟨Z522,(R (R (R u42 Z2138 42) u44 44) u58 58),Z3924,Z522⟩,⟨Z821,(R (R Z2615 u52 52) u59 59),Z821,Z821⟩,⟨Z1202,(R u124 Z3308 124),Z1202,Z1202⟩,⟨(R Z1601 u127 127),Z3689,(R Z1601 u127 127),(R Z1601 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z1787 u33 33) u36 36),Z3763,(R u65 Z66 65)⟩,⟨Z566,(R u37 Z2291 37),Z4075,Z566⟩,⟨Z971,(R (R (R Z2804 u114 114) u117 117) u126 126),Z971,Z971⟩,⟨(R (R Z1363 u28 28) u59 59),Z3439,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨Z155,Z1957,Z3830,Z155⟩,⟨(R u79 Z763 79),(R u63 Z2399 63),(R u79 Z763 79),(R u79 Z763 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2862,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u124 Z1440 124),Z3566,(R u124 Z1440 124),(R u124 Z1440 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z2034 u36 36),Z3880,(R u1 Z408 1)⟩,⟨(R u79 Z808 79),Z2485,(R u79 Z808 79),(R u79 Z808 79)⟩,⟨(R u85 Z1159 85),(R u124 (R u122 Z3094 122) 124),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u63 Z1560 63),Z3619,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨(R Z534 u15 15),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3933,(R Z534 u15 15)⟩,⟨(R u26 Z894 26),Z2630,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1219,Z3321,Z1219,Z1219⟩,⟨(R (R Z1628 u28 28) u64 64),Z3708,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1655,Z3716,(R u65 Z21 65)⟩,⟨(R u79 Z545 79),Z2214,Z4024,(R u79 Z545 79)⟩,⟨Z936,(R (R Z2644 u113 113) u123 123),Z936,Z936⟩,⟨(R u57 (R u26 Z1239 26) 57),Z3328,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1814 u97 97) u100 100),Z3783,(R u1 Z102 1)⟩,⟨Z612,(R u62 Z2343 62),Z4124,Z612⟩,⟨Z989,(R u63 Z2814 63),Z989,Z989⟩,⟨(R Z1388 u89 89),Z3500,(R Z1388 u89 89),(R Z1388 u89 89)⟩⟩,⟨⟨Z181,(R u37 Z1970 37),Z3854,Z181⟩,⟨(R u79 Z775 79),(R u79 Z2415 79),(R u79 Z775 79),(R u79 Z775 79)⟩,⟨(R u21 Z1078 21),(R (R Z2885 u52 52) u64 64),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R (R Z1496 u89 89) u125 125),Z3574,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨(R u42 (R u26 Z479 26) 42),Z2053,Z3885,(R u42 (R u26 Z479 26) 42)⟩,⟨(R u78 Z814 78),(R u50 Z2548 50),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1182,(R u62 (R (R Z3183 u58 58) u61 61) 62),Z1182,Z1182⟩,⟨Z1580,Z3649,Z1580,Z1580⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1712,Z3724,(R u1 Z38 1)⟩,⟨(R u79 Z551 79),(R (R Z2220 u105 105) u123 123),Z4055,(R u79 Z551 79)⟩,⟨Z945,(R (R Z2696 u100 100) u114 114),Z945,Z945⟩,⟨(R u26 Z1294 26),Z3339,(R u26 Z1294 26),(R u26 Z1294 26)⟩⟩,⟨⟨(R u65 Z117 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3789,(R u65 Z117 65)⟩,⟨Z617,Z2382,Z617,Z617⟩,⟨(R (R Z1013 u28 28) u52 52),(R u63 Z2824 63),(R (R Z1013 u28 28) u52 52),(R (R Z1013 u28 28) u52 52)⟩,⟨(R (R Z1393 u89 89) u123 123),Z3515,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨(R u78 Z291 78),(R u101 Z1996 101),Z3873,(R u78 Z291 78)⟩,⟨Z796,Z2437,Z796,Z796⟩,⟨(R u21 Z1130 21),Z2910,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u26 Z1511 26),Z3589,(R u26 Z1511 26),(R u26 Z1511 26)⟩⟩,⟨⟨Z516,(R u57 (R u42 Z2074 42) 57),Z3908,Z516⟩,⟨(R u78 Z818 78),(R (R (R u50 Z2565 50) u52 52) u58 58),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1199,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z1199,Z1199⟩,⟨(R u79 Z1587 79),Z3666,(R u79 Z1587 79),(R u79 Z1587 79)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1782,Z3759,(R u1 Z45 1)⟩,⟨Z558,(R u124 Z2268 124),(R (R Z4067 u36 36) u100 100),Z558⟩,⟨(R Z959 u17 17),(R u62 Z2768 62),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z3433,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z130 65),(R u37 Z1911 37),Z3826,(R u65 Z130 65)⟩,⟨(R u78 Z719 78),(R u63 Z2388 63),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1040,(R (R Z2856 u117 117) u127 127),Z1040,Z1040⟩,⟨(R u124 Z1430 124),Z3525,(R u124 Z1430 124),(R u124 Z1430 124)⟩⟩,⟨⟨Z401,Z2025,Z3877,Z401⟩,⟨(R u79 (R u78 Z804 78) 79),(R (R Z2461 u44 44) u64 64),(R u79 (R u78 Z804 78) 79),(R u79 (R u78 Z804 78) 79)⟩,⟨(R u21 Z1144 21),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u78 Z1540 78),Z3614,(R u78 Z1540 78),(R u78 Z1540 78)⟩⟩,⟨⟨Z528,(R (R (R u42 Z2140 42) u44 44) u58 58),Z3925,Z528⟩,⟨Z822,(R (R Z2616 u52 52) u59 59),Z822,Z822⟩,⟨Z1213,(R u124 Z3309 124),Z1213,Z1213⟩,⟨Z1606,Z3691,Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z1788 u33 33) u36 36),Z3775,(R u65 Z70 65)⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z2325 u105 105) u125 125),(R (R Z4104 u36 36) u100 100),(R (R Z588 u28 28) u44 44)⟩,⟨Z972,Z2806,Z972,Z972⟩,⟨(R (R Z1364 u28 28) u59 59),Z3470,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨Z158,(R u37 Z1959 37),Z3832,Z158⟩,⟨(R u79 Z765 79),(R Z2404 u15 15),(R u79 Z765 79),(R u79 Z765 79)⟩,⟨(R u85 Z1060 85),Z2863,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R Z1441 u90 90),Z3568,(R Z1441 u90 90),(R Z1441 u90 90)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z2045,Z3881,(R (R Z455 u89 89) u105 105)⟩,⟨(R u79 Z809 79),Z2486,(R u79 Z809 79),(R u79 Z809 79)⟩,⟨(R u85 Z1166 85),(R u124 (R Z3103 u123 123) 124),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u63 Z1562 63),Z3620,(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨(R u79 Z539 79),Z2170,Z3936,(R u79 Z539 79)⟩,⟨(R u50 (R u26 Z898 26) 50),Z2639,(R u50 (R u26 Z898 26) 50),(R u50 (R u26 Z898 26) 50)⟩,⟨Z1222,Z3322,Z1222,Z1222⟩,⟨(R (R Z1629 u28 28) u64 64),Z3710,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1656,Z3718,(R u65 Z25 65)⟩,⟨Z547,(R (R Z2217 u105 105) u123 123),Z4030,Z547⟩,⟨Z941,(R u124 Z2678 124),Z941,Z941⟩,⟨(R u57 (R u26 Z1242 26) 57),Z3331,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R u1 Z103 1),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3784,(R u1 Z103 1)⟩,⟨Z613,(R u62 (R u42 Z2346 42) 62),Z4129,Z613⟩,⟨Z990,(R u63 Z2815 63),Z990,Z990⟩,⟨(R (R Z1389 u89 89) u123 123),Z3505,(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩⟩,⟨⟨Z184,(R u37 Z1972 37),Z3861,Z184⟩,⟨(R u79 Z776 79),(R u79 Z2417 79),(R u79 Z776 79),(R u79 Z776 79)⟩,⟨(R u21 Z1083 21),Z2894,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1500,Z3575,Z1500,Z1500⟩⟩,⟨⟨(R u78 Z486 78),Z2057,Z3886,(R u78 Z486 78)⟩,⟨(R u78 Z815 78),(R u50 Z2560 50),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1187,(R (R u62 (R Z3184 u58 58) 62) u64 64),Z1187,Z1187⟩,⟨(R u79 Z1582 79),Z3651,(R u79 Z1582 79),(R u79 Z1582 79)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u50 (R u42 Z1729 42) 50),Z3752,(R u1 Z39 1)⟩,⟨Z554,(R u124 Z2255 124),Z4056,Z554⟩,⟨Z946,Z2753,Z946,Z946⟩,⟨(R u26 Z1296 26),Z3341,(R u26 Z1296 26),(R u26 Z1296 26)⟩⟩,⟨⟨(R u65 Z118 65),Z1905,Z3820,(R u65 Z118 65)⟩,⟨(R u79 (R u78 Z647 78) 79),Z2383,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R (R Z1014 u28 28) u52 52),(R Z2829 u53 53),(R (R Z1014 u28 28) u52 52),(R (R Z1014 u28 28) u52 52)⟩,⟨Z1426,Z3519,Z1426,Z1426⟩⟩,⟨⟨(R u79 Z331 79),(R u101 Z1997 101),Z3874,(R u79 Z331 79)⟩,⟨Z797,Z2439,Z797,Z797⟩,⟨(R u21 Z1131 21),(R u57 Z2926 57),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u62 (R u26 Z1513 26) 62),Z3608,(R u62 (R u26 Z1513 26) 62),(R u62 (R u26 Z1513 26) 62)⟩⟩,⟨⟨Z520,(R u57 Z2080 57),Z3914,Z520⟩,⟨(R u78 Z819 78),(R (R (R u50 Z2567 50) u52 52) u58 58),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1200,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z1200,Z1200⟩,⟨(R u79 Z1591 79),Z3668,(R u79 Z1591 79),(R u79 Z1591 79)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1783,Z3761,(R u65 Z63 65)⟩,⟨Z562,(R (R Z2271 u100 100) u106 106),Z4069,Z562⟩,⟨Z967,(R u62 (R u50 Z2770 50) 62),Z967,Z967⟩,⟨(R (R (R u26 Z1314 26) u28 28) u58 58),Z3436,(R (R (R u26 Z1314 26) u28 28) u58 58),(R (R (R u26 Z1314 26) u28 28) u58 58)⟩⟩,⟨⟨Z141,(R u37 Z1913 37),Z3827,Z141⟩,⟨(R u79 Z757 79),(R u63 Z2390 63),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u21 Z1044 21),(R (R Z2858 u117 117) u127 127),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u124 Z1438 124),Z3563,(R u124 Z1438 124),(R u124 Z1438 124)⟩⟩,⟨⟨Z403,Z2031,Z3878,Z403⟩,⟨(R u79 (R u78 Z806 78) 79),Z2482,(R u79 (R u78 Z806 78) 79),(R u79 (R u78 Z806 78) 79)⟩,⟨(R u85 Z1156 85),(R u124 (R u122 Z3090 122) 124),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1553,Z3615,Z1553,Z1553⟩⟩,⟨⟨Z532,(R (R (R u42 Z2141 42) u44 44) u58 58),(R (R Z3928 u36 36) u100 100),Z532⟩,⟨Z823,(R (R Z2618 u52 52) u59 59),Z823,Z823⟩,⟨Z1216,Z3310,Z1216,Z1216⟩,⟨Z1608,Z3696,Z1608,Z1608⟩⟩⟩,⟨⟨⟨Z87,Z1808,Z3776,Z87⟩,⟨(R (R Z589 u28 28) u44 44),Z2329,(R (R Z4105 u36 36) u100 100),(R (R Z589 u28 28) u44 44)⟩,⟨Z982,(R u63 Z2811 63),Z982,Z982⟩,⟨(R (R Z1365 u28 28) u59 59),Z3472,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨Z172,(R u37 Z1960 37),Z3833,Z172⟩,⟨(R u79 Z771 79),Z2409,(R u79 Z771 79),(R u79 Z771 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2880 u52 52) u64 64),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u21 Z1449 21),Z3569,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨Z459,Z2046,Z3882,Z459⟩,⟨(R u79 Z810 79),Z2487,(R u79 Z810 79),(R u79 Z810 79)⟩,⟨(R u85 Z1167 85),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u63 Z1566 63),Z3642,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨Z542,(R (R Z2191 u44 44) u59 59),Z4018,Z542⟩,⟨(R u50 (R u26 Z901 26) 50),(R (R Z2641 u113 113) u123 123),(R u50 (R u26 Z901 26) 50),(R u50 (R u26 Z901 26) 50)⟩,⟨Z1223,Z3323,Z1223,Z1223⟩,⟨(R (R Z1631 u28 28) u64 64),Z3712,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2349830 ok2349830)
