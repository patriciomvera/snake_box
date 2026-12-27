import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (lf 57349) (lf 4228259887) (lf 123709622509781) (lf 3359007)) (node (lf 84122371432581) (lf 12752216218) (lf 105785658223678075989245982) (lf 3342673)) (node (lf 30238650327047) (lf 44535120453641) (lf 893035) (lf 3506557)) (node (lf 1315106069256880132) (lf 1712209) (lf 17249018041) (lf 16644882534))) (node (node (lf 9463472261) (lf 1450033) (lf 136903761928345) (lf 3244331)) (node (lf 112710479093893) (lf 21475344432) (lf 193520556802128) (lf 3277151)) (node (lf 963870385950048390) (lf 8560262142083443753096) (lf 69826572574823) (lf 123155503644696)) (node (lf 56628540203047) (lf 101553901283135817486237712) (lf 1720444884831944766) (lf 56628540203047))) (node (node (lf 79187223900077411688054791) (lf 132503030800529) (lf 6241869909) (lf 3277119)) (node (lf 1812127763) (lf 97926681079912863791333380) (lf 1603340847750594628) (lf 3539301)) (node (lf 7969822190145161560200) (lf 6241755205) (lf 140203773452495) (lf 16644374568)) (node (lf 22542605918217) (lf 8855446076609906966728) (lf 3162371) (lf 22542605918217))) (node (node (lf 13745036271621) (lf 104465954168998) (lf 53332690034719) (lf 3408201)) (node (lf 99516071190661) (lf 98530627489893313900199942) (lf 130857387475110) (lf 3457393)) (node (lf 88521223381137) (lf 7449747535) (lf 9445818464107209818288) (lf 16644489270)) (node (lf 8560118009301034123400) (lf 1531274456545656852) (lf 3178761) (lf 8560118009301034123400)))) (node (node (node (lf 1204357) (lf 7449468967) (lf 136904298930391) (lf 3309861)) (node (lf 110511187370117) (lf 8523341879) (lf 140202833862871) (lf 3473749)) (node (lf 84023517546408279781031942) (lf 1477220814650114056) (lf 1941739) (lf 3408255)) (node (lf 125906229469349) (lf 62128917192783) (lf 141303956054201) (lf 17047683198))) (node (node (lf 10000375941) (lf 3288719377) (lf 1794139) (lf 3457327)) (node (lf 113261375774854) (lf 811075) (lf 123709890961617) (lf 3440993)) (node (lf 153933305790484) (lf 1695949) (lf 69826572574767) (lf 2031772)) (node (lf 88859811120685952352403462) (lf 132506252353743) (lf 140754603065566) (lf 88859811120685952352403462))) (node (node (lf 13355786375) (lf 101167217803412) (lf 6241820749) (lf 3440961)) (node (lf 84672462880915) (lf 8412670172896167502018) (lf 1892455) (lf 3457383)) (node (lf 102814874558611) (lf 14027432133) (lf 9372022478413690945710) (lf 13423247432)) (node (lf 1333088032240467976) (lf 5839167571) (lf 3252619) (lf 1333088032240467976))) (node (node (lf 22541666230281) (lf 101717107974297) (lf 69825498701903) (lf 3539273)) (node (lf 1237015) (lf 127007486189767) (lf 132506789404841) (lf 3391859)) (node (lf 88521156264080) (lf 7449862223) (lf 1007699) (lf 117661166649416)) (node (lf 1433773) (lf 1540282755446358086) (lf 3178773) (lf 1433773)))) (node (node (node (lf 1597587) (lf 11879702695) (lf 136903762043033) (lf 3326247)) (node (lf 110512261177481) (lf 69823216672815) (lf 1144037465621479630) (lf 3408215)) (node (lf 118207768879239) (lf 128107132035271) (lf 62129722662989) (lf 3539327)) (node (lf 1368103) (lf 44535388905489) (lf 1007707) (lf 1368103))) (node (node (lf 7231862348606289805445) (lf 62125695639569) (lf 104576584825608357357961242) (lf 3227955)) (node (lf 7674638256168252850316) (lf 46734412161093) (lf 9445746397716005191840) (lf 3539297)) (node (lf 101715631349911) (lf 1794255) (lf 110620845065368920025317422) (lf 1474723)) (node (lf 127005875314855) (lf 114912724066449) (lf 140203706269886) (lf 127005875314855))) (node (node (lf 11208417415) (lf 1396149973036711974) (lf 123709890863261) (lf 3547567)) (node (lf 1243006692703223812) (lf 1630279) (lf 13208364209366475784230) (lf 3244397)) (node (lf 720662262378037388) (lf 14832738501) (lf 1657386792661942320) (lf 15302295652)) (node (lf 128104447402149) (lf 5839151123) (lf 3350935) (lf 128104447402149))) (node (node (lf 79790579942186610048679940) (lf 101716973658265) (lf 52232909938719) (lf 3260747)) (node (lf 17044108140551) (lf 127008023109831) (lf 136904835899593) (lf 3449251)) (node (lf 319523) (lf 14966989007) (lf 679987) (lf 117661971955796)) (node (lf 1925307) (lf 122610110881991) (lf 3375385) (lf 1925307)))) (node (node (node (lf 2483101701) (lf 11745419407) (lf 136903762026649) (lf 3457321)) (node (lf 95117487743109) (lf 140200551833775) (lf 1585320401457348688) (lf 3539287)) (node (lf 819738705199775878) (lf 7969930299079227113608) (lf 132507057823917) (lf 12080840728)) (node (lf 30239321546759) (lf 53331750363153) (lf 208915397443676) (lf 30239321546759))) (node (node (lf 4764803079) (lf 132503030849705) (lf 122060556427418) (lf 3424567)) (node (lf 1543675923) (lf 55530236715013) (lf 6913040483) (lf 3391845)) (node (lf 7969714099905612644488) (lf 1679437) (lf 132507192058063) (lf 1925283)) (node (lf 8486285992611741450374) (lf 132506252353737) (lf 141303956250849) (lf 8486285992611741450374))) (node (node (lf 13745036271623) (lf 11437260579116744491030) (lf 1008927826794610844) (lf 3162439)) (node (lf 99516339626131) (lf 47833655336967) (lf 130857454854342) (lf 3342703)) (node (lf 990879889489035404) (lf 15906480269) (lf 141303419117745) (lf 16107602032)) (node (lf 6789194545579406164104) (lf 1531274456545771588) (lf 3514795) (lf 6789194545579406164104))) (node (node (lf 110510650499207) (lf 833265998702641304) (lf 69825364418591) (lf 3359055)) (node (lf 47830433718279) (lf 8486430125394151096454) (lf 136904835670185) (lf 3391869)) (node (lf 1368227) (lf 13893165199) (lf 2039989) (lf 16644833376)) (node (lf 15906218149) (lf 999917878962077846) (lf 3490073) (lf 15906218149))))) (node (node (node (node (lf 155655) (lf 3288719375) (lf 136903762043093) (lf 3522847)) (node (lf 92918464454789) (lf 1564735) (lf 123710025195735) (lf 3375445)) (node (lf 47830836371463) (lf 1477224663142154308) (lf 909419) (lf 3539325)) (node (lf 99517413531813) (lf 53331750412361) (lf 16712016057) (lf 2031723))) (node (node (lf 10000343173) (lf 3288719401) (lf 8265118743802991411352) (lf 3260715)) (node (lf 112711552966797) (lf 565315) (lf 123710025212121) (lf 3318163)) (node (lf 1253401) (lf 647245) (lf 62129856897103) (lf 16644243480)) (node (lf 56628540137479) (lf 101553901350691461298487312) (lf 1720444884026638398) (lf 56628540137479))) (node (node (lf 9597689991) (lf 3691405331) (lf 53332555767885) (lf 3350935)) (node (lf 3422740499) (lf 112713432342661) (lf 1603340847750594596) (lf 3359079)) (node (lf 1269787) (lf 7315497029) (lf 140203773452463) (lf 12215287862)) (node (lf 26940786647049) (lf 8265082710607389065360) (lf 3187075) (lf 26940786647049))) (node (node (lf 22541666164741) (lf 104465954168982) (lf 53332690001999) (lf 3424585)) (node (lf 117110136316053) (lf 98531217785703672605851654) (lf 136904835916005) (lf 3482023)) (node (lf 123705863938201) (lf 6375989319) (lf 9445818464106941382832) (lf 876611)) (node (lf 8560118009301034107016) (lf 990910679573102740) (lf 3211529) (lf 8560118009301034107016)))) (node (node (node (lf 1597573) (lf 4228243471) (lf 123709622509721) (lf 3326245)) (node (lf 110512261111941) (lf 4228243487) (lf 140202833862863) (lf 3490133)) (node (lf 100615582834835) (lf 1477224663142154248) (lf 1958123) (lf 3441023)) (node (lf 99517413499013) (lf 62127843434513) (lf 136904835801273) (lf 99517413499013))) (node (node (lf 11074183301) (lf 7583703087) (lf 6376104027) (lf 3178801)) (node (lf 1187857) (lf 1614019) (lf 141302345474257) (lf 3473761)) (node (lf 1261021641035644936) (lf 1679555) (lf 69826438291535) (lf 1474590)) (node (lf 100617059377319) (lf 123709085573265) (lf 140754603065534) (lf 100617059377319))) (node (node (lf 10134610055) (lf 1499191) (lf 123709890977949) (lf 3473729)) (node (lf 1220629) (lf 8412634141899923931268) (lf 1612349146651181126) (lf 3506535)) (node (lf 120407060603027) (lf 14832771277) (lf 1974385) (lf 14228553812)) (node (lf 1333091880732508168) (lf 6107603027) (lf 3260675) (lf 1333091880732508168))) (node (node (lf 40133852274697) (lf 136901614297269) (lf 53332689936415) (lf 3162443)) (node (lf 17044108140563) (lf 127008023060679) (lf 136904835915977) (lf 3424627)) (node (lf 123156108116112) (lf 7449731087) (lf 1007667) (lf 123158724870216)) (node (lf 1532077) (lf 1540282755446358038) (lf 3227925) (lf 1532077)))) (node (node (node (lf 873787397950718084) (lf 12819243183) (lf 123709622493337) (lf 3375401)) (node (lf 110512261243017) (lf 69823216672799) (lf 1843297) (lf 3424599)) (node (lf 118209782161559) (lf 114912455614601) (lf 7584194637) (lf 10470162448)) (node (lf 30239724216359) (lf 62128917192781) (lf 8523833435) (lf 30239724216359))) (node (node (lf 1105927) (lf 7583703057) (lf 14967087323) (lf 3309875)) (node (lf 7674638256168252850312) (lf 55530505183301) (lf 9445746397716005126304) (lf 3228003)) (node (lf 101715631349909) (lf 1925327) (lf 110621361578709332567638062) (lf 12215148598)) (node (lf 127004935774343) (lf 132506252353741) (lf 141304358969585) (lf 127004935774343))) (node (node (lf 13355901063) (lf 1396149973036711958) (lf 1008927827197329612) (lf 3227973)) (node (lf 1243039678052057092) (lf 47834058006599) (lf 131407277777095) (lf 3211631)) (node (lf 8117288054694580748428) (lf 15906480325) (lf 1657386792527724592) (lf 15436513382)) (node (lf 101716705222823) (lf 6107586579) (lf 3416479) (lf 101716705222823))) (node (node (lf 79791760533807327459983364) (lf 136901614280873) (lf 69825364451359) (lf 3293515)) (node (lf 30238650343447) (lf 127008023044231) (lf 136905372803273) (lf 3187075)) (node (lf 417827) (lf 16040730831) (lf 1666398938913718322) (lf 16644735060)) (node (lf 1053944579064430754) (lf 122610110881943) (lf 3408153) (lf 1053944579064430754)))) (node (node (node (lf 2483200005) (lf 16040452263) (lf 136904298930377) (lf 3506473)) (node (lf 95118293082253) (lf 105015844192430) (lf 193520556818524) (lf 3391835)) (node (lf 963853893275631750) (lf 8560226109437932765320) (lf 132507057627309) (lf 100065759117336)) (node (lf 56628540153895) (lf 62127843385361) (lf 2089087) (lf 56628540153895))) (node (node (lf 2617434119) (lf 97318390276241) (lf 1810525) (lf 3473719)) (node (lf 1812111379) (lf 55531042086981) (lf 106993846205060452603936802) (lf 3424613)) (node (lf 7969822190145161576596) (lf 5436448837) (lf 132507192058031) (lf 2031651)) (node (lf 8486322024707295297670) (lf 123709085524113) (lf 141304291852528) (lf 8486322024707295297670))) (node (node (lf 22541666164743) (lf 105015777091751) (lf 1826911) (lf 3227975)) (node (lf 86321931657349) (lf 56629748359175) (lf 130857454854310) (lf 3375473)) (node (lf 10551960982613777399830) (lf 8707854109071898083468) (lf 9445818464107210014928) (lf 2031796)) (node (lf 8560118009301034123428) (lf 1531274456545771540) (lf 3547567) (lf 8560118009301034123428))) (node (node (lf 92919001325703) (lf 1116994424628641944) (lf 69825364353055) (lf 3457359)) (node (lf 47832447000599) (lf 8486466157489704943750) (lf 9150666052579048063144) (lf 3416479)) (node (lf 1351717) (lf 16040845519) (lf 1876149) (lf 15301697636)) (node (lf 15906218125) (lf 122060287959190) (lf 3522841) (lf 15906218125))))) (node (node (node (node (lf 9518817198302440767492) (lf 7449485359) (lf 119311441764505) (lf 3178789)) (node (lf 110510650499205) (lf 4228309039) (lf 140202833862875) (lf 3391829)) (node (lf 47832447049751) (lf 12101424440460528091144) (lf 876643) (lf 3359103)) (node (lf 95119098552453) (lf 62127843434569) (lf 16711884985) (lf 2031851))) (node (node (lf 11074084997) (lf 26941189333009) (lf 9150593986187843240088) (lf 3309867)) (node (lf 25840603766799) (lf 581699) (lf 141302345490653) (lf 3375457)) (node (lf 1261021641035644936) (lf 745551) (lf 62129856897071) (lf 1474716)) (node (lf 88858040197222780681601030) (lf 123709085573321) (lf 141304358756543) (lf 88858040197222780681601030))) (node (node (lf 10134560903) (lf 1378131176212152338) (lf 6510321749) (lf 3375425)) (node (lf 10134659219) (lf 117111478853765) (lf 1603336999258325028) (lf 3408231)) (node (lf 155033153003538) (lf 7315628109) (lf 8855513644349823500462) (lf 1474627)) (node (lf 10920688686960707141640) (lf 8855378520966094717072) (lf 3195139) (lf 10920688686960707141640))) (node (node (lf 40133852209157) (lf 101167352037526) (lf 69825498701911) (lf 3457353)) (node (lf 99516339626117) (lf 98531217821735768159698950) (lf 136905372803303) (lf 3539313)) (node (lf 123705863938193) (lf 7449731143) (lf 9445818463007429755056) (lf 2031683)) (node (lf 876591) (lf 1761367) (lf 3326217) (lf 876591)))) (node (node (node (lf 1204359) (lf 7449600047) (lf 136903762043081) (lf 3227943)) (node (lf 92919001391241) (lf 8523341871) (lf 140202699612375) (lf 3539285)) (node (lf 118207768879251) (lf 1477224663142137864) (lf 1941613) (lf 3473791)) (node (lf 8412526040113757855906) (lf 53331750395977) (lf 1153058409375531192) (lf 8412526040113757855906))) (node (node (lf 13221666949) (lf 3288670225) (lf 6376087635) (lf 3211569)) (node (lf 44533509398537) (lf 1630403) (lf 9445746397716005191888) (lf 3490145)) (node (lf 153933305790472) (lf 1794253) (lf 69826438291503) (lf 2031646)) (node (lf 127005338443943) (lf 123709085556937) (lf 140754602934462) (lf 127005338443943))) (node (node (lf 11208351879) (lf 34638307680279) (lf 121510733455517) (lf 3506497)) (node (lf 46730922074131) (lf 8412670170696942895236) (lf 1612349146651181094) (lf 3539303)) (node (lf 120409073885339) (lf 15906513101) (lf 1657386792662171728) (lf 14362771542)) (node (lf 1333091880732491784) (lf 5704933395) (lf 3293443) (lf 1333091880732491784))) (node (node (lf 40134926016521) (lf 136901614297257) (lf 69825498701855) (lf 3195211)) (node (lf 30238247673875) (lf 118210990497927) (lf 136904835915945) (lf 3506547)) (node (lf 123156108083344) (lf 100949364644900102929432590) (lf 811091) (lf 13422649416)) (node (lf 1532079) (lf 1540278906820018198) (lf 3277077) (lf 1532079)))) (node (node (node (lf 1089541) (lf 16040468655) (lf 136903762026697) (lf 3408169)) (node (lf 147335631970308) (lf 11732696719070564040734) (lf 53332690051153) (lf 3473751)) (node (lf 118209782145171) (lf 128107668906121) (lf 7315693645) (lf 12080775184)) (node (lf 25841275035655) (lf 53331750395921) (lf 1007709) (lf 25841275035655))) (node (node (lf 1543577607) (lf 11216124826914795094032) (lf 14832853147) (lf 3359031)) (node (lf 7674638256168252833928) (lf 55531042054213) (lf 9445746397715736690848) (lf 3342691)) (node (lf 101715631349897) (lf 1794243) (lf 110621361574202983892762670) (lf 548899)) (node (lf 127005875298439) (lf 123709085556881) (lf 141304358969569) (lf 127005875298439))) (node (node (lf 13356032135) (lf 1396146124410372118) (lf 1008927827197329564) (lf 3293509)) (node (lf 86321931657363) (lf 56630151028807) (lf 128108608413863) (lf 3285391)) (node (lf 990879889489084564) (lf 13758931085) (lf 132507192074449) (lf 1474667)) (node (lf 101716168335497) (lf 1744981) (lf 3449251) (lf 101716168335497))) (node (node (lf 79791760605864921497911300) (lf 136901614280857) (lf 69825364418639) (lf 3342667)) (node (lf 47830836387863) (lf 8486466157489772093634) (lf 136905372803241) (lf 3219847)) (node (lf 811043) (lf 14966972615) (lf 2040037) (lf 139652204838996)) (node (lf 11879686309) (lf 122609976533143) (lf 3424537) (lf 11879686309)))) (node (node (node (lf 4630683653) (lf 16040583343) (lf 123709622395033) (lf 3522857)) (node (lf 112710479126669) (lf 139650796044462) (lf 1585320401457348688) (lf 3440987)) (node (lf 963870386017198226) (lf 8560262138234951729288) (lf 1067481769849749676) (lf 109961363914776)) (node (lf 56627600613383) (lf 62128917192721) (lf 1720444884832075870) (lf 56627600613383))) (node (node (lf 4764917767) (lf 132503030833321) (lf 53332555817045) (lf 3506487)) (node (lf 3422724115) (lf 55531042021381) (lf 1876069) (lf 3457381)) (node (lf 7969822186296669536392) (lf 6241787981) (lf 140203907735759) (lf 2031779)) (node (lf 1384489) (lf 132505178546321) (lf 141304291786976) (lf 1384489))) (node (node (lf 40133852209159) (lf 105015777091735) (lf 53332690034775) (lf 3342663)) (node (lf 99516339658901) (lf 56630687948871) (lf 1071984270166769830) (lf 3408241)) (node (lf 10551960982613777399822) (lf 5436465223) (lf 9445818464107210014896) (lf 17047126142)) (node (lf 8560081976655523119240) (lf 1531270608053633044) (lf 3358983) (lf 8560081976655523119240))) (node (node (lf 110511187370119) (lf 1116994424494424216) (lf 105784551419033653416149022) (lf 3178833)) (node (lf 30238650327059) (lf 1646665) (lf 8855486620552901755048) (lf 3441021)) (node (lf 55528088969221) (lf 14966972559) (lf 1745077) (lf 16644866148)) (node (lf 1433647) (lf 118761685827734) (lf 3244315) (lf 1433647))))) (node (node (node (node (lf 1106053) (lf 4228243495) (lf 123709622509769) (lf 3227941)) (node (lf 92919001325701) (lf 4228309023) (lf 123710025162959) (lf 3424597)) (node (lf 47832446984199) (lf 12101424440460528091144) (lf 1007723) (lf 3383707)) (node (lf 99517145063557) (lf 44535523123217) (lf 141303956185273) (lf 16644964464))) (node (node (lf 13221568645) (lf 62125695688745) (lf 9150562459341049888920) (lf 3326251)) (node (lf 43432789811215) (lf 680003) (lf 141302345490593) (lf 3408225)) (node (lf 1261021641035644936) (lf 12175328519692063703106) (lf 69826572574799) (lf 14228357204)) (node (lf 88859811084653856798556166) (lf 132505178595529) (lf 140203773386943) (lf 88859811084653856798556166))) (node (node (lf 11208302727) (lf 12416622757) (lf 6510321741) (lf 3408193)) (node (lf 10403111059) (lf 125907571875973) (lf 1603340847750348836) (lf 3424615)) (node (lf 155037179535378) (lf 100344827939109294114897932) (lf 9372026984762365821102) (lf 1597620)) (node (lf 1333091880732508196) (lf 8855446076609906966672) (lf 3227907) (lf 1333091880732508196))) (node (node (lf 40134925950981) (lf 101717107974313) (lf 53332690001951) (lf 3490121)) (node (lf 7822230220957683957892) (lf 118211393167559) (lf 132506789404873) (lf 3359091)) (node (lf 123705863905425) (lf 5302181903) (lf 1007715) (lf 2031811)) (node (lf 163834346455074) (lf 52232641372183) (lf 3293453) (lf 163834346455074)))) (node (node (node (lf 1597575) (lf 91277957943850287122137102) (lf 119311441666201) (lf 3309863)) (node (lf 110511187435657) (lf 8523341855) (lf 140202699579599) (lf 3359063)) (node (lf 100615582834823) (lf 119311039013063) (lf 7584194661) (lf 3506559)) (node (lf 8412526040113556504708) (lf 62127843418185) (lf 1040507) (lf 8412526040113556504708))) (node (node (lf 13221798021) (lf 7583703081) (lf 8255168603) (lf 3244337)) (node (lf 7674638247921714299016) (lf 1613893) (lf 8302034753247350751392) (lf 3514795)) (node (lf 153933305774088) (lf 1695939) (lf 69826438094895) (lf 1474595)) (node (lf 100616656707719) (lf 132505178579145) (lf 1153061708313116862) (lf 100616656707719))) (node (node (lf 13355835527) (lf 11437260579116744491030) (lf 123709890928797) (lf 3522881)) (node (lf 46730922074117) (lf 8412670172895966150788) (lf 1612345298024710182) (lf 3178861)) (node (lf 119859250946194) (lf 14027432077) (lf 1657386792662171696) (lf 15033860192)) (node (lf 97318121824421) (lf 6107619411) (lf 3326211) (lf 97318121824421))) (node (node (lf 40134926082057) (lf 136901614297241) (lf 69825364451415) (lf 3244363)) (node (lf 47830433718291) (lf 127007083520135) (lf 128108608430249) (lf 3252619)) (node (lf 303139) (lf 14027448519) (lf 811059) (lf 16644636744)) (node (lf 1925295) (lf 1540282755446259734) (lf 3277079) (lf 1925295)))) (node (node (node (lf 1409359877) (lf 12819226791) (lf 119311307448473) (lf 3424553)) (node (lf 86321394720901) (lf 140200551866551) (lf 1585320401457348688) (lf 3490135)) (node (lf 118209782145159) (lf 8560262142083443769540) (lf 13429734148749317144652) (lf 16644177936)) (node (lf 56628003282983) (lf 62128917192777) (lf 893021) (lf 56628003282983))) (node (node (lf 2617319431) (lf 97318524493969) (lf 14967070875) (lf 3408183)) (node (lf 1204243) (lf 46734143692805) (lf 9445746396616225063072) (lf 3375461)) (node (lf 6789122479188201341064) (lf 1053962173398220994) (lf 140203907735783) (lf 1597603)) (node (lf 6715398561535624495238) (lf 132505178579089) (lf 141304358904033) (lf 6715398561535624495238))) (node (node (lf 1122313) (lf 1396149973036613654) (lf 995415378645057692) (lf 3342661)) (node (lf 99516071190675) (lf 56630687899719) (lf 131407143297191) (lf 3309935)) (node (lf 990878240020267148) (lf 15906611405) (lf 132507191877809) (lf 1925300)) (node (lf 101716705222793) (lf 51132995510293) (lf 3482023) (lf 101716705222793))) (node (node (lf 84122371432583) (lf 136901614182553) (lf 52232641437727) (lf 3457357)) (node (lf 30238247673863) (lf 7896134315035445444742) (lf 132506789159081) (lf 3375485)) (node (lf 1351843) (lf 16040714439) (lf 2040021) (lf 16644751446)) (node (lf 15906250925) (lf 122060287959238) (lf 3473689) (lf 15906250925)))) (node (node (node (lf 4630814725) (lf 16040452239) (lf 136904298930329) (lf 3162411)) (node (lf 112711552868493) (lf 516145) (lf 193520556818512) (lf 3211615)) (node (lf 963870386017198214) (lf 8560262142083443769480) (lf 1957999) (lf 116558433779736)) (node (lf 30239724199943) (lf 101553310987325458780586000) (lf 1720444884832075838) (lf 30239724199943))) (node (node (lf 4765048839) (lf 132503030833297) (lf 6510321755) (lf 3522871)) (node (lf 5570207763) (lf 97926090784102505085681668) (lf 59930162274341) (lf 3506533)) (node (lf 7969822190145161576584) (lf 7315529805) (lf 140203907735727) (lf 12080971816)) (node (lf 26940786663461) (lf 132506252353681) (lf 141303889133792) (lf 26940786663461))) (node (node (lf 40134925950983) (lf 105015642742935) (lf 69825498701915) (lf 3375433)) (node (lf 117108525703317) (lf 56630687883271) (lf 127558852591782) (lf 3441009)) (node (lf 10551960982613777367054) (lf 6376005711) (lf 8892402629997261095088) (lf 116560447045686)) (node (lf 8560118005452542083208) (lf 12544200348022960848916) (lf 3383707) (lf 8560118005452542083208))) (node (node (lf 110512261111943) (lf 12819325083) (lf 105785658228184424664121374) (lf 3293521)) (node (lf 47832446984211) (lf 40136939708425) (lf 9150634525732254580904) (lf 3473789)) (node (lf 1315073083908046852) (lf 16040714383) (lf 17249018073) (lf 15435915366)) (node (lf 3288719399) (lf 122060220711062) (lf 3293467) (lf 3288719399))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfa23c5c2d707d1 0x1aa23c6c2dd08c6 0x9223c7c5f50de2 0x9220c5c0e50316) (w 0x16823c8c0e5030e 0x1e5614987938b1e 0xf623cbc3c907d5 0x1a243ccc5990ad2)) (q (w 0x1af42ea85d70dfa 0x143c15a84c70d76 0x1e6e2b485a08baf 0x1b743cec6fb0d71) (w 0x177c34783ee8f3f 0xfba3d0c12d0be2 0x123c1fb47a388ce 0x1e9e383868e8f4b))) (q (q (w 0x1c1c31a47a98cbe 0x1e523d6c5f10f57 0x1bec37c47af88da 0x126c2cc86a70f63) (w 0xd541a881568f67 0x1ede07d81288f6b 0x17c23dcc5210b3d 0x4b41f587bb8f4e)) (q (w 0x15ac12947bd80d6 0x18f43e0c5a10f7f 0x1a5c2ea85d90e16 0x8b43a047c38d26) (w 0x1f1603b807b0e2e 0xcda3e3c57107d5 0xf6a3e4c48b090a 0x1c1c38247cb8792)))) (q (q (q (w 0xfb23e7c6f70f9b 0xfaa3e8c3c9020a 0xf2408284790f86 0x121c17383f88fa7) (w 0x1f5e3d886dc8fab 0x1e8a3ecc54d0b32 0x12e426547a381ea 0x1d2420a874a8fb7)) (q (w 0x107c3b544158eb6 0x10743b7476b8842 0x1c823b5c76b0ef2 0x1dac391871d0836) (w 0x1a3c38386828e3b 0x1f7637a866c8e43 0x1c143efc7070d49 0x177c37385728fc3))) (q (q (w 0x9c413a87408dcf 0x1b2437186948fc7 0x1f9e29b85aa8fcb 0x13123f4c4f90b19) (w 0x1bec34247eb8ada 0x1a3a3f7c6a70fdb 0x126624c87df8fbe 0xbac3f8c1b109bd)) (q (w 0x1fd635786ac8fe7 0x1fe624f87f78c9a 0x1fee38787f50939 0xff23fec6a70939) (w 0x1bc434347ff85d6 0xfa42b4859c9003 0x1cfc13b875a9007 0x193415047e38fc6))))) (q (q (q (q (w 0x201e14485a0900b 0xc7a404c7070c89 0x1eac322480b8772 0x203e279858c901b) (w 0x38e39280e30e4d 0x1d6a393c0dd0e55 0x12da408c7490842 0x1c1c36d48138772)) (q (w 0x205e3cf8552902b 0xc9c31286a30ce5 0x6bc132481983ce 0x1dbc2bc87489037) (w 0xd9c1b58802903b 0xdae176801286cf 0x189a401c1830491 0xfa2313c1e70ba2))) (q (q (w 0x1a9c250481f8f36 0x208e14182a09043 0x38c06e80df0e95 0x20963fb82a081c7) (w 0x209e18e8349063d 0x4a414c1f503e5 0x1dda3b3c73d0ece 0x1da2415c40f0842)) (q (w 0x1da6415876f0822 0x20b635e86e30d11 0x1282417c4c507ba 0xa5c0f948318fde) (w 0x202640487049067 0x20c41f048358542 0x1a2e357868a906f 0x1b0a1b5c2ad06d5)))) (q (q (q (w 0x20e635b86c38e0e 0x79a41dc5930b41 0x205438246258c4a 0x205621a84b08e0b) (w 0x152241ec7050b3d 0xd4c2ad483f86ee 0x210e0d882649083 0x1ee20a5c14b0871)) (q (w 0x99439948459012 0x1bc437e473382f2 0x21260478138908f 0x1d2a425c5790e99) (w 0x1c6a38fc71f04ea 0x1d0a135c71904d6 0x9ae135826f04ea 0x50213ac45b100d))) (q (q (w 0x1bc4324471b81b6 0x1a5c40f484d8c2e 0x18f42ea85d90e16 0xa2423282510c72) (w 0x1a4e3788692903f 0x201c1f4884f8e16 0x119440f856b0ae2 0x214614782a0903f)) (q (w 0x1aa4429c6f10cc5 0x127c42bc30b10ab 0x216e378863890b3 0x188442ec6ef0b8d) (w 0x1bc430b485f800a 0x1442e866e8c2f 0x1bbc337485d864e 0x218e23283e890c3)))))) (q (q (q (q (q (w 0x219634286fb0cc1 0x942433c2890541 0x86405448698ade 0x21ae3f085a08433) (w 0x21b6147846d093e 0x9422e7c5d10b9d 0x13022e8c3d90ae2 0x1ae41ec886f8ada)) (q (w 0x1c6235cc5d30d0a 0x11b43fd48718af2 0x1abc34b47af8f5e 0x126a439c63d0ff7) (w 0x21de22288758d4a 0x21dc2ef868f07d1 0x177c43a48778792 0x21e61f488758d1e))) (q (q (w 0x95a43dc397093d 0xfa434b85d90c7a 0xb443a683c901f6 0xf6243ec28308b6) (w 0x18d4342824f0ae2 0x1a9435385df0ba6 0x1cac15a80f30936 0x1d4443e82eb0e92)) (q (w 0x6442bc85750e86 0x16ac141845b088a 0x1282127c87109ae 0xbac3a4887d872e) (w 0x1be42e986a70e9a 0x135c12785a890ff 0x220612d85aa849f 0x7de2b181f70ab5)))) (q (q (q (w 0x1d343d1c8750f45 0x16a422d83f10e56 0x93c440858d0af2 0x135c26a82d1088a) (w 0xfc42d4424f90e2 0x15dc3a543f18b1a 0x221611782a09107 0x1472443c5791105)) (q (w 0x221a444c55b03ee 0x9cc3a6424f849e 0x952445c179036e 0x1abc333488d90e6) (w 0x22460658156911f 0x4b22fdc5db0bf5 0x191c433489381d2 0x225611086f90ba6))) (q (q (w 0x207403582b50609 0x9041c0830f0e2a 0x143428787590ab6 0x111416888950b32) (w 0x15743ac43058b1e 0x1d62187c50d0a1e 0x128443f83810ac6 0x1be42e986a7103e)) (q (w 0x1634182830f0b32 0x135c26a819105a2 0x15e40d88743088a 0xad41ec43058b1e) (w 0xbac2b8881d10ff 0x207c144888b04a2 0xb4431c8663060a 0x6b422280550322))))) (q (q (q (q (w 0xc160d885790e86 0x1664187822110cd 0x18e62c786490dfa 0x18e42ea86870609) (w 0x13542bc87430eba 0xc160d8844509ae 0x1d4231cc3810941 0xc16182888b8aea)) (q (w 0x1244ac8010df9 0xc122e3c5c90b8e 0xd3428e43058af2 0x4ba2e4c55d0ac6) (w 0x11b4395489780de 0xc3c11081ca9133 0x176437c861b0b32 0xc2433086670ba6))) (q (q (w 0x1d44037858f056a 0x15e42ba873f0eba 0x135c26a819105a2 0x93c4438305088a) (w 0x21d4431430590e2 0xbac3a683c908ca 0xb442bc881d0eba 0x119443b430f888a)) (q (w 0x186e034812c8bb3 0xc3a2e8c6870ba1 0x93e1278887060a 0x177c2ea86350ba1) (w 0xfea182c6f70dfa 0x126c074830f88b6 0x174c2f986a7025a 0x1bc18445d18df2)))) (q (q (q (w 0x1d2415a87508ccf 0x157c35486388df3 0x1664331850d0baa 0xb4403785d10612) (w 0x14342af45d1888a 0x18e625085990702 0x174c2ea86a70dfa 0x175622286850d0e)) (q (w 0x111435286f70c71 0x1a1e1a185988c73 0xa82431c5790df1 0x18e632286390442) (w 0x218e175857510c5 0x187243ac3990e29 0x19a40e5861d8bb6 0x1bc2e883090442))) (q (q (w 0x174616887490e7e 0x17422edc5db0c7d 0x135c26a81910afe 0x218c249859b0b7a) (w 0xa822bfc58f05d6 0x17542e982210c8e 0x9442b883d90d0a 0xa2431c85df0c6a)) (q (w 0x6442bf81b10e86 0x166c2de84d709aa 0x163c22288630926 0x15fe12788710af2) (w 0x12822e8c85f03cd 0x18840f345d590aa 0x166444a83da8bbf 0xf6c2b485988c43))))))) (q (q (q (q (q (q (w 0x188231ac6830dee 0x130231cc56b0ae2 0x19bc193463f8ace 0x19be37186e08cd3) (w 0x12842a986e18d56 0x128442a830290bf 0x221e1cb82b510c7 0x16cc3ac839710c5)) (q (w 0x15e43a4875d0df2 0x93c22285750afe 0xc0a127c2eb05a2 0x7ac14d457f856a) (w 0x227607483fa9137 0x199244fc79d0cc1 0x22862fb86658dc6 0x562451c86507b9))) (q (q (w 0x192415048a5812e 0x22a60798256914f 0x95c3d6c7ad0259 0x22b63f685f29157) (w 0x12457c44307b1 0xf6a2e0c5c30b82 0x170e2f985d30d0a 0xfb22e9c6e30c31)) (q (w 0x3ec3db88b18f76 0x22341f648b38792 0x1e8e3d1872a911b 0x1e8c45ac4670e55) (w 0x1d342bc844505a2 0x22b409447a38af2 0x116c24d48b787b6 0x22ee07b812c9173)))) (q (q (q (w 0x93e12787a310e1 0x19242fac6f10be9 0x21c615081290f47 0x221245ec28704ad) (w 0x15c41f64885851e 0x23063d1812c917f 0x1d2a461c58104c5 0x93e2bb8579049e)) (q (w 0x23161f787df093d 0x2312450c8a10259 0x1fdc25048c7916a 0x1f4e14987d28fef) (w 0x207e1688191103d 0x1662464c28f0b41 0x1f7434f48cb8a1e 0x233624087dd864e))) (q (q (w 0xfb2467c0930281 0x96612c887390e6 0x1d642ba88870ea1 0x11142bc87490b66) (w 0x23463cd83d8910f 0x1abc37d870f0d0a 0xa3c24d86ad0d4e 0x15d437c872b08da)) (q (w 0x221c2bc875d088a 0xbac2bc888305a2 0x21de45a88768d5b 0x21da443c7011195) (w 0x1d342bb874b05a2 0x1d32356c5790d5a 0x1d2c3ae82d10bb2 0x108417b83750b52))))) (q (q (q (q (w 0x15e42bb858d0822 0x5e40db827710ef 0x135c26a8055055a 0x153a469c6ad049e) (w 0x89c46ac59d0e0a 0x9bc43b42278a52 0x135c26a8055055a 0x201a43bc6ad049e)) (q (w 0x207c3af48d78b1e 0x1c7c2c6475f8aee 0x48c3af87710822 0x1c7e2bb87750aee) (w 0xa2428783050b31 0x1d0c3ac87510df2 0x212c175858f088a 0x15e42ba85c90bb2))) (q (q (w 0x16ac38f82d10322 0x7a40f78211042e 0x93c356887711a6 0x1d720f7c4d509ae) (w 0x16ac0f7824f8af2 0x1ab443b88d3042e 0xdd417b41ef89ae 0x16341f884210b52)) (q (w 0x9dc0db4305855a 0x16ac10b830504de 0xc1602a8179049e 0x5e40db82170b55) (w 0x22cc3a646ad80aa 0x1c7e38c874b0e86 0x1d7e150880d04ad 0x4c06480cb0e3d)))) (q (q (q (w 0x1f241d683210586 0x47c14d81f104fe 0x16ac16881790836 0x16a41ba82f70aee) (w 0x1ab42bc81ad03aa 0x15415684d709aa 0x7560f785790e9e 0x7542d484890e9d)) (q (w 0x22040f784d70af2 0x106c3a741d589ae 0x15e42d4837505ee 0xab40ea858d07e2) (w 0x7bc26b84d500aa 0x135426b8305049e 0x7c630e81c683ab 0x186437185f70259))) (q (q (w 0x1c1c35b43058396 0x16d42bc874e87e3 0x7560f781d5049e 0x1572127c4791191) (w 0x22a21a6c563069a 0xa2426ac0f30f5a 0x157603781ca89af 0x132a30cc83d0a9d)) (q (w 0x1672356c3ed0ada 0xeec18c471f8a42 0x1dd645681268ee3 0xc323d6c6f10e15) (w 0x9943a147c990ca 0x211c35d480d8af2 0x20f624383f6903f 0xff2423c48307ed)))))) (q (q (q (q (q (w 0x4543b3484b822a 0x1e5c39083da90cb 0x49e2e1812690ef 0x9922e1c6fb0d89) (w 0x922440c05300aa 0x227c18448c982f6 0x14ac296881891a7 0x236e2b684ce91b3)) (q (w 0x1b7a46ec7a90611 0x1b1c2a788df8de2 0x238e10b81b891c3 0x4fa470c8e10999) (w 0x220447148e5808e 0x44c1fe826504c6 0x239e23c879491c7 0x133a474c79f0a9d))) (q (q (w 0x1a5c2b786af0d96 0x1aea12cc3ed04b2 0x20b426046978de2 0x1eb63d686c68d77) (w 0x1a12364c6e30d91 0x1be41ee45c38b86 0x1cca342c2fd0792 0x12c2416c8e30226)) (q (w 0x1c6a471c4830896 0xb4427048eb8112 0x23be0c8851f11db 0x4ea35ec6e30d79) (w 0x1632011c13f0046 0x198a478c5b909ca 0xc342a9866391be 0xfb246fc06d0736)))) (q (q (q (w 0x213c3cb48f391b6 0x23de06588c891eb 0x13141f8c3f10d1d 0x12e416b82b507da) (w 0x84e10988288d1f 0x154a414c04909bd 0x123ebc5990fae 0x163c3eb45cf8b9e)) (q (w 0x6d60da826491f3 0x133247dc2d704b1 0xa6441948fd8d8a 0x23fe40485a29067) (w 0xfea480c4b90999 0x1c09049038912 0x147c2d849058012 0x193e328864e920f))) (q (q (w 0x154a484c28304c1 0x20cc131490b8736 0x243e1df80b4921b 0xb5c488c4b9099d) (w 0x93c42783ea9227 0x24562c7884f88f2 0x245e1dc84e7063d 0x47608f800d0239)) (q (w 0x1b1a08fc7ad0b45 0xb443b846c78de2 0x21de1e488768ee3 0x16a2301c6510c05) (w 0x163c2cf465189a6 0x203e20d880e9233 0x93a48bc2ef122d 0xa0c2d6491b8b1e))))) (q (q (q (q (w 0x247e2b58253123b 0xb0419388610ca5 0x218632782a08ca7 0x248648d828f1069) (w 0x862491c4790f25 0x142c2a4404d809a 0xbee15682fa8433 0xbd22a2c50b0a89)) (q (w 0xab417c42f5855a 0xbde15682f685f3 0xb3a164c2ab0591 0xaac16542cf8556) (w 0xb3615582cc8597 0x6da2a4c4070fa9 0x5e40dd41b782f2 0x5e60bc81b88377))) (q (q (w 0x14720dcc50b0a8d 0x5dc0c745098a12 0x6360bb818c831f 0x84a285c50b107d) (w 0x16e4407417782ee 0x145e28085168427 0x6a20d2c1710349 0x5c40d341a982e2)) (q (w 0x5ce0b9824482e3 0xb820d3c2a30581 0xa941724245854a 0xb8615282e28583) (w 0x14ca0bfc16f02fd 0xa8c15f42e38a06 0xb962818534857f 0x12ea28ec5030a61)))) (q (q (q (w 0x5bc0c044bb8a0a 0x60608288bc82df 0x237a1b3c47506cd 0x140c46c42318462) (w 0x14ce2bc87248a63 0x1229ac24b1059 0x171400245478b9a 0x162e580048b8b)) (q (w 0x79a020c5dd0081 0x188c0f345cb8c3e 0x83e314820e83cf 0x5ca2e6c63102e5) (w 0x19ac19341738c66 0x187e33683268bbb 0xc9a311c671064d 0x19d419346298ce6))) (q (q (w 0xd1e33b8346864f 0xdb2318c67906d9 0x1a6c218436d8cf6 0x10c634e84308c67) (w 0x12ea335c6b30975 0x1ba42b944bb8d6a 0x19c637585728cdb 0x18022b9c6ed0ae5)) (q (w 0x1c1c02046018e0e 0x18c638386308083 0x19b2319c6fb0c65 0x1b8c107466d8df6) (w 0xd1e3718346841f 0x19c21b6c6e306d9 0x1abc2fc46718de2 0x196637986588bf3)))))))) (q (q (q (q (q (q (q (w 0x17722e5c6f30b95 0x1bd42e245dd8de6 0x187e37a861e8b8b 0x181a2f5c6ef0bd5) (w 0x1bbc30646078dde 0x196e377865a8c1b 0x19aa2e6c6ef0b99 0x1b54002466b8dde)) (q (w 0x79e36a81e6800b 0x179a311c6d50c45 0x1a8c2ff45e78d46 0x195635186548bff) (w 0x151a339c6a30cfd 0x1a8c31445478d46 0x182e321860a8c53 0x1792308c6430c21))) (q (q (w 0xcbc00945e58c86 0xaae1558012865f 0x4a156c2ad0025 0xcd4009432b8656) (w 0x4e3a38012866b 0xcda008c011066d 0x2c19b46438e6e 0x3e00783368017)) (q (w 0x12ea19bc7390c85 0x5d433544bb82ea 0x4e398801282eb 0x1d9a321c07d122d) (w 0x1e14005800f0022 0x19d63ce84c28cd7 0x19de087810b0ecd 0x1c4433cc5db04a5)))) (q (q (q (w 0x77c0fa818e8cf7 0x8cc287890a8cff 0x1d2416b87528d37 0xf4416c85c68d3b) (w 0x18a21f7c3eb07de 0x1d4a351c47708e2 0x12b2357c7590a42 0x1e5a359c48b0752)) (q (w 0x42c00946b58f86 0x6c426d46d5821e 0x1ba635e84c28dc7 0xff2375c0f30e59) (w 0x159c2cc46ed81d2 0x1bbe3ce87b10986 0x1bc61e683cb10b9 0x4bc379c8ad07c1))) (q (q (w 0x17562ea830c8deb 0x15b4124817b0989 0x1e741f083d90196 0x6742e846fb8fda) (w 0x3b42e34707832e 0x14840cd84cc8e6f 0x117c41d47398972 0xe241c983268e8f)) (q (w 0x203e0cd89008fab 0x153a416c4610935 0x17ba41dc5010a06 0x126a084c109000a) (w 0x117c3a385ef8fc2 0x90c1294747887a 0xf6246cc0ed107f 0x7c1f048df887a))))) (q (q (q (q (w 0x10f621e882c803f 0x20b606680eb0251 0x1fb43e6879b07b5 0x242e24d86a70d4a) (w 0x94a48bc48d0cd5 0x1fb43d583db0ae2 0x3cc09485f30be2 0x249e143872c924b)) (q (w 0x1cb2494c28f0e59 0x142f6492b88da 0x17b60cd84ce800b 0xb9c3d2492d8972) (w 0x24c6331830c925f 0x132a499c9290541 0x2d249ac4b90a42 0x15ac1284937812e))) (q (q (w 0x1bc15a830c9273 0x25c04280b49277 0x24fe1c984a0927b 0x250602d80f10259) (w 0x4b239bc0f70e6d 0x180c0ad494380de 0x1f343e049458e22 0x1ac435285db0f83)) (q (w 0x252622284a0928f 0x252e28784450ddd 0x21924a6c5070b31 0x15f43b94865822e) (w 0x8142cf494f888a 0xa8c1ec49518402 0x172c3154953854e 0x255e00e84c692ab)))) (q (q (q (w 0xe844acc5dd0cf9 0x257617583f692b7 0x95a4afc5370b51 0x2532100c20103fe) (w 0x1734336494d8a02 0x145415d86b88b9b 0xcec31f859892c3 0x1406949638a2a)) (q (w 0x259601e84ce800b 0x81610281ff1201 0x259e03180cf025d 0xf6c1f082bb0de1) (w 0x1042f8495392a6 0x259601d89648083 0xafa317c5c70c5d 0x14dc2b142bf8676))) (q (q (w 0x25ae25c84c092d3 0x255a4b6c14702b9 0x140c2ce495782fa 0xd14260496f8a0e) (w 0x25c617584d8868b 0x124b9c53709ce 0x165c26349758172 0x80e101896c92ef)) (q (w 0x22ea4b6c3990619 0x6c0e448bb80b6 0x5f403181cc92f3 0x25f61eb812892f7) (w 0xb3a4bfc5f90251 0xcfc35c498186aa 0xa2c15049838676 0x140428284c0930b)))))) (q (q (q (q (q (w 0x262629e85a8930f 0x1e624c5c0110559 0x217219fc33b067e 0x259c21e8941105a) (w 0x263636c851c90bb 0x259c4a0882d0ba1 0x20624c7c2230bf6 0x126c21e833f06be)) (q (w 0x1a3435887030942 0x263e2228223131e 0x2504416828b0ba1 0x17ec15089671323) (w 0x111424d86b10c9e 0x26563c7812c9327 0x18924cbc2830b55 0x215418649998446))) (q (q (w 0x1f342d04855893e 0x263c396499b8c8a 0x1e0c39d857d0ee6 0x1184396498f8eca) (w 0x267e1458818933b 0x2584396846108d6 0x1e0c39d857d0ee6 0x193c35382a10eca)) (q (w 0x268e25089a18d62 0x17d4324899f0541 0xa5242ec8cd10ba 0x267442e42958c82) (w 0xd7c3b287830e76 0x15f43b989a11346 0x259c4c8872c8c83 0x258432385f30542)))) (q (q (q (w 0x1cec2be87730c82 0x1df44c787650f06 0x1dcc4c9872c8c83 0x1d943c1873b0afa) (w 0x72a320c641131e 0x1e4a426c2a1109a 0x193c3e68933053e 0x24ac24d86b10d4a)) (q (w 0x201a320c94f0c82 0x45c1fe45ef8bde 0x20cc2d6485d85da 0x215e42b84a0919b) (w 0x4ba495c3cb07b1 0x1f342d149338f46 0x23fe47f82a0929f 0x1f024c7c5fb12cd))) (q (q (w 0x17ec09647c18f56 0x17dc332830c9323 0x267615c83089327 0x189240fc81f0981) (w 0x1b14267499f8522 0x268e175831e9343 0x15e432049a589ce 0x24ce49982a08c83)) (q (w 0x250441689670b8d 0x269e0ca81ca9283 0x1b324d4c5b312bd 0x117c31449ab8bb6) (w 0xf2c46f445f88d2 0x237e2d985ac88d3 0x1352376c2d10dd9 0x224c13244d5850e))))) (q (q (q (q (w 0x213432481910bea 0x3cc46048938542 0x26be1b783c0935b 0x12824d8c4450935) (w 0x143c35c4395872a 0x1e7426049b3888a 0xb9c176898a936b 0x26de3d582529317)) (q (w 0x26e62a986e10939 0xec44ddc2c30641 0x26fe2c88598937b 0xc724e0c079063d) (w 0x1f024e1c827059e 0x86c0db47c18512 0x229a4e2c4df09b2 0x2144de48a78bea))) (q (q (w 0xc7c0138316937b 0x271e1678316804f 0x1d7a4e4c44510bd 0x273614389cb8336) (w 0xf6a4e7c19b1099 0x15123f7c49b0fde 0x16b42d489d1843a 0x163c42282a093a7)) (q (w 0x133c4d58256908b 0x24040df854e93ab 0xfe24ebc66f0986 0x16724ecc2ed022e) (w 0xc624edc49b0fc2 0x163c2ce49dd859e 0x278629e888893bf 0x1e4a4f1c09d02b1)))) (q (q (q (w 0x11142eb47e18fc2 0x25b6035896c93cb 0xe0c1818363093d 0x27a6114898493cf) (w 0xa824f5c3010259 0x145426049ed840a 0xa1c12949ef8566 0xb441fb49f181e6)) (q (w 0x27d626a872c93e7 0x9524aac9550469 0xd7426549f78346 0x8840f049f986c2) (w 0xb8a4fdc0570322 0x11ac24f42e38da6 0x27f624683f68da7 0xf8245ec0f31179))) (q (q (w 0x136a4ffc2bd019e 0x28062cd84d903aa 0x280e269837705f1 0x14c1ba83f505ed) (w 0x11641968454940b 0x11661cc849e88ab 0x1f62503c3a50969 0x2352504c5210b1e)) (q (w 0xbea46ac5210b1e 0x163c30c4a0b86ea 0x19bc2a646198a1e 0x24c434d4a0d8d2a) (w 0x11c41449318736 0x994023813c9053 0x126c3ef83ea808f 0x283e04081408fbf))))))) (q (q (q (q (q (q (w 0x44c1fe4a1181b6 0x28562d9858c9427 0x1f7a50bc39d0aa5 0xe7442f4a1988ce) (w 0xdd417c4a1b8466 0x128250ec3fd07f6 0x1e5a370c5510dc2 0x1140a04a1f820a)) (q (w 0x236c3c54a218276 0x13640f784da91b7 0x288e3d383ea83df 0x7ba435c86b0935) (w 0x3e42e744e389c6 0x19a419383ef01de 0xb4c1b3863087df 0xd9e3e687a70a4e))) (q (q (w 0x18c60bf86070cd1 0xc5a512c7e5099d 0x1532513c40d05d6 0x1c16290871f0e0a) (w 0x28a625c82b5105d 0x1ab63d386c30d59 0x167a515c3b90ac9 0x1aec1ee4a2d8f5a)) (q (w 0x28c63d383ec945f 0xf82519c86f07b9 0x12e42614a35856a 0x11741e787de946f) (w 0x6842e84a39887e 0x12d251dc25711b2 0x28fe2038a3d8772 0x4a2520c0fb07d9)))) (q (q (q (w 0x840ac46f38de6 0x29163f683d89487 0x1d12523c0870e35 0x28c43224a498af2) (w 0x292e14382a09463 0x2862526c51f09c5 0x101c2564a4f820a 0xefc2594a518772)) (q (w 0x2926524876494a7 0x62613881890491 0xc2252ac0a102b1 0x24c09e4a5780ae) (w 0x271e01389c694b3 0x1b0252dc6790d31 0xeac25a41f183e2 0x251e4a3849a94bb))) (q (q (w 0xa8252fc9b50d21 0x13ac4134a61845a 0x1c3c46b4a6385d6 0x223c3334a658ff6) (w 0x21843604a678d96 0xfdc02983fa90c3 0x29ae1178a4a94d3 0x29b6028840d07f9)) (q (w 0x2162537c05107f9 0x58c2584a7180de 0x29d63d48a4094e7 0x20a44e14a778612) (w 0x13ac17785770aea 0x1ac0964a79800e 0x29f62ed89f094f7 0x12ba21bc4371029))))) (q (q (q (q (w 0xdcc2d74815875a 0x214c32445af86e2 0x29b426f4307860e 0x29b627582eb138a) (w 0xedc53fc09d0169 0x1d8c39a8954876f 0x1d8e0de84fe8e6b 0xfda4aac4670935)) (q (w 0xee41904a8185f2 0x2a1603e813e9507 0x43c0234a87821e 0x2a260b1813a808f) (w 0xc82545c5b712bd 0x1245094a8d8126 0x2a3e0b181369427 0xb3a548c40b1205))) (q (q (w 0x2a4e18b802706a6 0x16dc19483a913c1 0x2a563e3825493c3 0xc841bb804905f5) (w 0x7041844a97862e 0x206254cc91305ae 0x8240d24a9b8522 0x1fa254ec4cb099e)) (q (w 0x163c4ed4a9f84da 0xeb40074aa1888a 0x1f1c1294aa3874a 0x2a963d387ab01f6) (w 0x20c0c2823b03b9 0x44c20583f883bb 0xf2422287de954f 0x1a3e1e4868e9553)))) (q (q (q (w 0x24ce034822d1265 0x131240dc1171035 0x59c0594aab856a 0x6f413d4aad877e) (w 0x47e08f84cc84f7 0x167233ac6750c29 0x1cea557c58f08ca 0xe64250473b8af2)) (q (w 0x136c1bb82f69563 0x1cbe39d872e9567 0x28020c2c18503c5 0x1074409473b8a6e) (w 0x2ad620e8a829027 0x24fa467c41d119d 0xdc425b493f8886 0x1cee272873a956f))) (q (q (w 0x12d23ffc10d0ffd 0x1c7a55cc167077e 0xeec49e47ad8f5a 0xaa40ba4abb82ca) (w 0xaa615484ba82eb 0x190a25dc40f0ffd 0x16dc3594643883a 0x1ffe2068a628d67)) (q (w 0x27824b0c44912c1 0x11d41b343338666 0x260e19e898286cf 0xcfa4b1c33d12c5) (w 0xe141b3433f8892 0xc7401689c286cf 0x1d040488716805b 0x1d0403f876693c3)))))) (q (q (q (q (q (w 0x2af606283fc94c7 0x2afe2a0848b0b51 0x8342ef853102e9 0x1c3c4a687930b3a) (w 0x1fec3d8866d0c66 0x3fc05d87970d22 0x1cbc1e48a490486 0x167410685de8177)) (q (w 0x1ec4387894d0f26 0x41c1f686910ff6 0x17a42f585c105b2 0x1e4a0bac72f1492) (w 0x1ec4387894d133e 0x19b639786910ff6 0x5d60ba80fb01a1 0x149c31481450861))) (q (q (w 0xa442e586cf0a2e 0x25342cc87930b3a 0x19b43d8870f0bfe 0x1e5c34887fb0d26) (w 0xf2452480bb02ea 0xac415b82b50fa6 0xaa437340bb8e5e 0xb5c07f824d0b9e)) (q (w 0xfa41f5879305b2 0x1cbc52487a70f9a 0x1a0c05d83da82eb 0xf2415a82b702ea) (w 0xaa4287851c8177 0xa442b986270db2 0x166416982d7049a 0xfac3c9859d12de)))) (q (q (q (w 0x1e9c3e6870107d2 0x2ec1ec86830d16 0xf6205dc72f0792 0x5d61e482b50f92) (w 0x244a126c5b714a5 0x2a6426242a98b86 0x1a2436186650d7a 0x12e41e4887f0d06)) (q (w 0x1eac3d38a948863 0xf4407783ec8ae7 0x109a336c2d70b87 0x1b6625884b30772) (w 0x4a43ddc7bb0f2d 0x8d439a862e8f93 0x21a4266462f8e5e 0x12e416b84ca8e6b))) (q (q (w 0x253607d812a90d3 0xfaa0d2c0370349 0x1c073496f81de 0x1a7c23f40e7801a) (w 0xb5c1f6447f8c3e 0x144628884c08d3f 0x267e07f824304a9 0x1fb4224868707b1)) (q (w 0x742e846878f62 0x1cbc3f683db07b2 0xb9610482e48ba3 0x1cbc2e085e901a1) (w 0x17a60708a0e81a3 0x283e08680d70275 0x342529cab70961 0x2a5607d80ff020e))))) (q (q (q (q (w 0x12ca55bc48907fd 0xfe2560c3b308a2 0x211a561c0450092 0x11bc2ce4ac585d6) (w 0x11c41f545938b26 0x19741704ac781ea 0x11bc23a88189593 0x3d40964acb8e5e)) (q (w 0x127c19e849a959b 0x14c63978530959f 0x1702383c72f0e0d 0x1cbc2e245c18e5e) (w 0x1bc639786f08b8b 0x171a2e7c72f0b9d 0x1cbc2a345c78e5e 0x189639786248a8f))) (q (q (w 0x177a313c72f0c4d 0x1cbc2e545df8e5e 0x79e39781e68b97 0x4224a9c72f12a5) (w 0x1cbc40c41098e5e 0x266639789989033 0x124a0c72f1281 0x1cbc4ba40058e5e)) (q (w 0x1cde397873692eb 0xfba51dc72f1475 0x1cbc54d43ef8e5e 0x2a6e1c188188e5f) (w 0x2b462a3860f02e1 0x47a569c5470c49 0x178208fc4b90a42 0x1d603a85c18b82)))) (q (q (q (w 0x80a2f0c5470c11 0x151c2e386250bfa 0x2b561cb85508407 0x1f22485c4651215) (w 0x173c1934ad781f6 0x2b6e08a83fa95b3 0x76a56ec5151031 0x1302012c1e1004a)) (q (w 0x3d43e448d391a6 0x2126207884895bf 0x19a2570c0b901a1 0x16c2571c46308ba) (w 0xac456c4ae59066 0x23b60c888ec95cf 0x2ba6334865b05c1 0x2ee2c784650175))) (q (q (w 0x2bae09f80c50281 0x1862454c19b1151 0x11cc2984aed8a42 0xe7a577c59f0f26) (w 0x7c42614af192b2 0x10c615a843083e3 0x2b22579c19104c1 0x15c45204ac98b9e)) (q (w 0x3fc1f54af584aa 0x14602888e495ef 0x4e406d80d50559 0xaf40bf48e582c2) (w 0x6c0bf4af98986 0x1d5e2bc875695f7 0x2a0257ec08f063d 0x173c32e4a8194d2))))))))) (q (q (q (q (q (q (q (q (w 0x2bf257fc365048a 0x8844114afd881e 0x236e16b88da9603 0x23ca2e0c5c100e5) (w 0x177a479c2df020e 0x11042cc4b038c0e 0x2c1e15f8b058b22 0x21fa584c0f50f41)) (q (w 0x1545374b0b8792 0x1e9c36188da94df 0x2c36292881891b7 0x20623abc7570f09) (w 0x26cc3534785840e 0x183a587c2b510fa 0x2c4654e860f8a8e 0x1bfc361869713ad))) (q (q (w 0x275e25c86f70dfa 0x2c4e1cb8465092d 0x1e5a58ac3c907b1 0xa7c3dc4b1794be) (w 0x1b2436d870d0a9e 0x163c290850f0d86 0x130444f8302853f 0x227e22d89b88f73)) (q (w 0x235c3e187c70cf5 0x1f0e14480fb0cf7 0x1f1e2cc889510fd 0x273a58cc29f1269) (w 0x13c17c4b1b8512 0x2c7615a83dc809f 0x1312076c0ed0251 0x744ba4b1f82fe)))) (q (q (q (w 0xad4220892a9643 0x25664ac83a29647 0x2c960be82bd0989 0x19402e85c50c59) (w 0x1bc18645c5846a 0x2c9e1dd84ae8c5b 0x6662ef81990b8d 0x1662594c22f0aa5)) (q (w 0x1f52215c5910856 0x2cae24d849f087e 0x2cb607780f90b9d 0x1c7a597c26704c5) (w 0x210c17c4b318b1e 0x110e22184a09667 0x2bd259ac0390b8d 0x2bd607d8039006e))) (q (q (w 0x131a59bc03f0b9d 0xa343124b3982fe 0xe5622383949677 0x1332479c1a311e5) (w 0x1faa59ec207041a 0xfc0e547eb856a 0x154259fc2e10072 0x1d22a8c36906be)) (q (w 0xb7c1f640758072 0xf625a0cb2d0b9e 0x10921a2c2bb068a 0x109618e831b0772) (w 0x2d0e07c805b0259 0x19741938b2305c1 0x2d1e07a872a968b 0x1b620b9c54702e5))))) (q (q (q (q (w 0x6fc48046d98b6e 0x139c1dc83169693 0x2d3627383169697 0x25e25a7c26904c9) (w 0x6c0e64979802e 0x141437341cd802e 0xd942a645058a0e 0x8942ef436586ba)) (q (w 0x141e0b18812844b 0x1b9e22484410cd1 0x8940ff85c10391 0x72652485c70bbe) (w 0x71a112c28b0bbd 0x72652487070392 0x16621d1c6730745 0x107451e45c18ad6))) (q (q (w 0xc9c1a1855296a3 0x17c18443438faa 0x3fc41f4b5385b2 0x7ce3ab81f2907f) (w 0x22222e4c7570b91 0x1d5c0bb48898eae 0x20ce3ab883282ef 0x2a486c7571219)) (q (w 0x1d5c007400b8eae 0x463ab8010801f 0x23324c5c7571315 0x1d5c55148cd8eae) (w 0x1d5e3ab8ae49547 0x2b82572c00b0025 0x18925aaca490206 0x5fc4a54b57850a)))) (q (q (q (w 0xd8c1af830296b3 0x2b960078ae496b7 0x25c0184b5d8022 0x20fc59b83ec96bf) (w 0xc9c14381050302 0x58c4674b3788fe 0x2d8e16c83ec96c3 0x2d9623b8471166d)) (q (w 0x1caa5b3c4b90989 0x41c5b14b6996ca 0x2db60b2871496d7 0x131a5b7c4f71455) (w 0x181c37344c78a1e 0x200e401883296e3 0x7ca5b9c8b50e9d 0x2d8a5bac239047a))) (q (q (w 0x12e454e41038206 0x2d8e3fa89b0953b 0xbec1ba83770b51 0x18ce2c8863296ef) (w 0x158a5bccb470e31 0x153a5bdc3b909ee 0x59c3894b7d8a4a 0x81c0b8471382c6)) (q (w 0x7ca5bfc99f107e 0xadc5734b818356 0x33406785ce95cf 0x2e16294859e9707) (w 0x1e743f684b90689 0x2e1e294854e868b 0xfa25c4c5c70dcd 0x2d825c5c2d711ba)))))) (q (q (q (q (q (w 0x2e3608e8b6181ba 0x2e3e39685790e55 0x2e4639885790e79 0x2e4e400887f0e91) (w 0x2e5634f87e51225 0x1d64357829f1201 0x13b455984de972f 0x2e6623c8b8e9567)) (q (w 0x1d9c0f980c70501 0x6bc12487910306 0x200c59782610356 0x2cbe2bc88038f12) (w 0x58c20f8a470da9 0x1f6c3f2869e9737 0x1f9617e87530d3a 0x13b4559888109bd))) (q (q (w 0x2e761f282fd0fca 0x2e725cfc41b0fd1 0x16a43a8825f0a3e 0x2e7607485750b5a) (w 0x143c25c8a5f0d3d 0x1d241e48b9c94bf 0x2e763ad85b5173e 0x2e860b1841f0275)) (q (w 0x9943a981911729 0x2e8438c80f51086 0x15d43a88b9d1747 0x1cac2da8b9f0e92) (w 0x2e44597875b0eba 0x2cbc5b94ba58792 0x2dce22d8b91174a 0x1c945d3c5790e51)))) (q (q (q (w 0x2dce0658b9916e6 0x6c3ce8b670f01 0x2d543848843057a 0x245412780e901ea) (w 0x163c2bd877d0792 0x1a9c05c85d0849f 0x2a844d887df0a5a 0x176416f84450792)) (q (w 0x93e127872c8ba3 0x2a8607489150e59 0x3a41e48915171d 0x93e2bc824e9733) (w 0x84c349869d07d1 0x47c3c987590e16 0x1d440c887530506 0x15d4406884304c6))) (q (q (w 0x2dcc1e48b990496 0x1caa08fc24f0eb6 0x17443a9480d922a 0x13b43f845d18e8a) (w 0x176416885d10fe3 0x1d6c5b9811f0e9e 0x2cbc5d3411f849e 0x183c0d2424f8196)) (q (w 0x2e545c5820900ba 0x1fc43a287530fca 0x281438c80cd019e 0x6f41e480e91736) (w 0x2e8c3a4875b0496 0x1d243ad80cb0792 0x1d445cf872b0df2 0x32c5d285750b6a))))) (q (q (q (q (w 0x1f7a0d2c75d0eb6 0x174622283c901d2 0x236c3a4881114b1 0x26c43a981910d4a) (w 0x32c2e8884304ca 0x1e5a2e8c1a50e9e 0x26c435287a7168e 0x6943a785d10e32)) (q (w 0x2e445b9811f049e 0x2e4408f824f0e4a 0x15c15a8b8a823f 0x2e3c09b876f08f2) (w 0x1df41e48163119e 0x69642187810af6 0x1de422289291215 0x6961e48aa1034a))) (q (q (w 0x1c8c39680f51229 0x69608f83c9034a 0x6bc13283c91541 0x69406c80e50ece) (w 0x1ac49841a58e52 0x2be41ee424f856a 0x153a2e8c7ed0f3a 0x181c2e886dd161a)) (q (w 0x12e428784490dce 0x153c15d8b0c8ba3 0x1a2435e866f0982 0x11dc23885d107b6) (w 0x176625c850f0792 0xb74053852306d9 0x110434a85d10716 0x1e042ec88770f2e)))) (q (q (q (w 0x1c5c127876f09de 0x8845ba823b0f0e 0x15ec0ef81d90efa 0xa5c419872d0306) (w 0x99413080e9008a 0x3943918767035e 0xf2440180dd01b2 0x1cf43b2811f037a)) (q (w 0x69639481a50f12 0x6921b6c4451215 0x16d45cf41a58af2 0x3a41e4880c8ba3) (w 0x2e7c37c45d9834a 0x1fb43a783dd0b6a 0x1e5c43b8691088a 0x1d3a307c5750792))) (q (q (w 0x183c22d8467173a 0x1d74074875b0e56 0x17660d2811f0bb2 0x2e5c3a9460f84ca) (w 0x1d4415486848fcb 0x84c1b6874e8553 0xa0c3f282a90e92 0x1d6c2ba82630ea2)) (q (w 0x6442ec811f0ea6 0xdb60d2860f0362 0x1d3c23384450fdd 0x1cac15487490ba2) (w 0xaa63ae83c90aea 0x1fb435389550e55 0x1d4c1b682a88bb3 0x47c30781910362))))))) (q (q (q (q (q (q (w 0x1df208fc1a50eb6 0x29343a941a58af6 0x1d6a154c71f0b3a 0x47c133c26d04ce) (w 0x1d843e9872c823f 0x1194532879686db 0x8cc4f081e08b3b 0xdb2307c1bd0442)) (q (w 0x14ec26d436d823e 0x1fc6225866a8fcb 0x12d42588ac10752 0x77c06c8a629007) (w 0x210e3c881bd0492 0x295a401c5b71005 0x64434a81d90cca 0x1a3c5ca869f02f6))) (q (q (w 0x1724274878105ae 0xf242db853f0472 0x137243bc2b5097a 0x17244af81cf140a) (w 0x12f42db853709d2 0x3a40bd868f0f02 0x9fc48341cf8ede 0x7f411581f30a9e)) (q (w 0x13740b8818089bb 0xd8c5a2845b0c22 0x5541f6879716d6 0x176c3d3868b0dba) (w 0x1afc3ce843b0892 0x131c2eb86c10d6e 0x1a3c0e787870a1e 0x58c124817b0306)))) (q (q (q (w 0xf2408e872d01ba 0x1cf43b08a49037a 0xad4074878907ca 0x8e42e4411d8ede) (w 0x5c627b85b70a7e 0x1b6456083330fe1 0x4720e7c4f70b6e 0xdb408f83e5171a)) (q (w 0x13760a481f2823b 0x9240c180c910ee 0x1c5c08289310f0e 0x1ec046872d0ece) (w 0x58c09b8057010e 0x14fe15a873d01ba 0x1e9c1ee80cf16c9 0x17c43f689610f56))) (q (q (w 0x1ac3de8acd0be6 0x172607d82b50792 0x122c24284510cd5 0xefc40184b70db3) (w 0x1eda3dec1650b6e 0x200e1e483dd115a 0x176c3d38b651549 0x175c36086b70892)) (q (w 0x33c124817b098e 0x1ef43c388030196 0x1cb414385c90e2e 0xad429f8723084e) (w 0xf241f283d50ede 0x290229fc7890926 0xd8c1af8369141a 0x83c325447f88fe))))) (q (q (q (q (w 0x147c4f481a1014a 0x28ac2ad88190442 0xee4143850d0a2a 0x1541578424814b) (w 0x3640dd880314c6 0xf5412488430196 0x1c8c3b081bd07ca 0x171a107c4f70f22)) (q (w 0x2b342ef81a300c2 0x17ec4f48181107e 0x130c360864f0bb6 0x12e4052820f02f6) (w 0x1d841438a490f02 0x257c27b8b610e46 0x11c40e781650e2e 0xf941ea845b08ee))) (q (q (w 0x2962db8b61097a 0xa8456689fb0301 0x1a6432285f10bb6 0xa1c07d8797154a) (w 0x2940f48170839f 0x12f43b084f7039e 0x2ba2052cb610e46 0x17c401987ab1476)) (q (w 0x22cc3b38449057a 0x36449288030f6e 0x11c423b80fb0196 0x68c00b8ad282e3) (w 0x20fc566812903fe 0x176c2fd82a10302 0x3ec51b86c10c9e 0x183c430420f850e)))) (q (q (q (w 0x6042b781910986 0x131a212c28713e2 0x1e7437785f912fa 0x13bc21286370c7a) (w 0x143c07d820f0f02 0x32c0b88ade841f 0x1e1c107817b0492 0x1cb41438791014a)) (q (w 0x14fc17e8b610e46 0x47c3b08a49023a 0x1282052c36d0f12 0x47607d8a4113d6) (w 0x1cb20b8ca251481 0x293c396420f9432 0x1de422287610792 0x1ca408f80a5084b))) (q (q (w 0x14fe1df84b6814b 0x175e43f83971061 0x1cb2307c0571155 0xf241074791820a) (w 0x20c63c8820f888a 0x2b9a052c0a50349 0x16e42c641a581fe 0x18fc465484389ea)) (q (w 0x2ee22280ba8c7f 0x692430c0dd0491 0x1e3434f830308ba 0xf245b582d70f16) (w 0x21de32786e4834b 0x223c184801701a1 0x131407f81070d7e 0x12e416b8a290d1e)))))) (q (q (q (q (q (w 0x29207fc2b50792 0x6440ef40a58af2 0x175e22285d6820f 0x19e2467cb83064d) (w 0x2b2233cc68d0ade 0x1e9c12b8a41007e 0x3ec36086b70bb6 0x1bbc31b825291b7)) (q (w 0x131c26183d70ade 0xf2406680cf11b6 0x3ec4bf46ef81f6 0xb7c0d18258920f) (w 0x242e146879284b3 0x173c483863d11b1 0xf5c23f8b16922b 0x3ec1e484490882))) (q (q (w 0x2bd409649298a1e 0xb7c0d18a2492fb 0x111445b497f9682 0x14940d084cc93d7) (w 0x2816289881893f7 0xe6c0a081670e29 0x28bc3dc80570196 0x1d4c34e84b911a6)) (q (w 0x1be43a887490792 0x1caa506c75b083e 0x16d4512c75d0fa6 0x143c50684ed0b1a) (w 0x1d3c20f88430eb2 0x692506c7510eb6 0x13b43ac8753072e 0x1d620d2c75b09ea)))) (q (q (q (w 0x7bc39d851f15aa 0x78c11082110376 0x1cec3ac4a2983be 0x3fc4f28753145f) (w 0x244c3a940ff8eb6 0x77c51481910366 0x23443a817493cb 0x5ec4f2487580ae)) (q (w 0x2ec3ae875b01fe 0x19940d2866f0d86 0x21fc34187a70d12 0x47c52487430792) (w 0x29438c844510ea 0x47c3a18719141a 0x2ee05287510e92 0x13b43ac8a5f0ea5))) (q (q (w 0x28943a140ff89ea 0x2acc003818e834b 0x237434f487583ea 0x27963a487530d3a) (w 0x696052811f0349 0x1a3c5ca817b020d 0x2c8c23f41078792 0x1fb44b08573117a)) (q (w 0x1b9436e86db0bb6 0x15ce28780fb0792 0x8841c0804d0165 0x6442b9854f0a9a) (w 0x21d40f0468f8a1e 0x594347487583be 0x292412787250e2a 0x2943a7811f0e86))))) (q (q (q (q (w 0x2afc3ac851f10ea 0x41c3a9873b1402 0x2ec07d80ff07ca 0x1d4437c811f0e86) (w 0x16d42cd83c90e92 0x2943ad874f034a 0x112c2288010820f 0x116c0e7872a8d1f)) (q (w 0xe04009868f0966 0x1c542a681650106 0x292412785730e4a 0x47c3a180fb01fe) (w 0x1d3c2da859b0792 0x64428780a50eb6 0x2afc3ac851f1566 0x279439d8a011052))) (q (q (w 0x6942da810700ae 0x2ec07d80ff07ca 0x1d4437c811f0e86 0x1d3c1e4875b0e92) (w 0x1a9c08e4083814a 0x1a0c3f685fb0f4e 0x20c222887f0d1a 0x1d0c1e487510176)) (q (w 0x15d40528749023e 0x2892041c0a50eb6 0x1c9c39240bb8ba2 0x16743e980e9027a) (w 0x41e35d83d881ff 0x1c02a867f03c1 0xc8418e836f05f6 0x1d4c25c8107055e)))) (q (q (q (w 0x1d6c27c83c907ca 0x159c443411d8ea2 0x143c1ec81070d16 0x1b740bd894a834b) (w 0xe040ea854d03be 0x6941578321063a 0x143c08e81ef0a3e 0x1d6422283c90ea2)) (q (w 0x13e42c6875d0b66 0x1d3c07f85750eb6 0x1d6c40880930176 0xbf4052811f0e86) (w 0x21dc15040ff8106 0x20c05d875a823b 0x20e08f80a50e86 0x16b447982831475))) (q (q (w 0x176c3d386c30ea6 0x1a34341873b0b66 0x29240d283d90eb2 0x116c3ad859d0eba) (w 0x27ac06784450fbe 0x1d3c08f874301f6 0x3fc38c83c90106 0x12e44bf40bb814a)) (q (w 0x17cc348897c839f 0x1cec3ac8b590c6e 0x181c2e381cf0ea6 0x2ec15d8ae3064e) (w 0x27ac23180cd019e 0x6f41e48a390fbe 0x1d74222875b1492 0x3ec041874f0b3a)))))))) (q (q (q (q (q (q (q (w 0x47c3a180ff0e32 0x2943ad888b014a 0x23ac57580128107 0x1dd205dc163014b) (w 0xaf441783dd0032 0x11241938b83122a 0xf2407d82590972 0x7562cb8b3881ff)) (q (w 0xf2406680cf11b6 0x3ec14486b508ea 0x290457a82e08ae7 0x176c2fd87a70256) (w 0x15cc1ee868d0d06 0xa2435a84750792 0x82428e42e181f6 0x18f438782570b3e))) (q (q (w 0x1b5c17083d7120e 0x1b9c31486070cb6 0x11bc23a858f0892 0xb8607d82890d6a) (w 0x166410485151595 0x1f3438082570b3e 0x1a34341868b0bb6 0xdb2237c58f0512)) (q (w 0x1cb21b6c08304e6 0x109c3de87170b92 0x1de41f283d50ede 0x147639187290f12) (w 0x14dc5bd81d309b5 0x28ea0e9c4f70b6e 0x176c3f683dd019e 0xb7452086990d22)))) (q (q (q (w 0x3ec1e4825901fe 0xf5c45945738882 0xa1c07f857305ba 0x14740e987810e5a) (w 0x1de43be87230882 0x27b22cec2730f12 0x1eac31286c90c8a 0x33c51d85470c76)) (q (w 0xa1c4928259019a 0x14740e987810e5a 0x3ec2ce87890ef2 0xf24139877d0e46) (w 0x67c02e88aa83a7 0x112437388190b8e 0x2a9432f42598882 0xe1416984770afe))) (q (q (w 0x334067872d04b2 0x249c15a880301f6 0x296a12cc7230ede 0x11fc49487970ade) (w 0x112428780fb0792 0x5fc377451d8882 0x143c35184770c12 0xdc101459d819e)) (q (w 0x180c1508acd04ae 0x1a6432285f10bb6 0x14742ce8797154a 0x33406783d70ae6) (w 0x80e220844901f6 0x189c2fc822b1009 0x11fc23b83270252 0x3ec1e4820315ae))))) (q (q (q (q (w 0x80e22084490a1e 0x33c1eb8b0303a9 0x1e5c348879d15ae 0x80c143828508fe) (w 0x1124220825905fa 0x1c8c28780fb0792 0xfc51d8ac88407 0x176c3d382571482)) (q (w 0xc9421587030dee 0x232a12cc0fb08fe 0x1a6437b85db0f7e 0x11fe07d8797154a) (w 0xc9c2ce81cf1705 0x33412c847108ee 0x18d20e7c50f0792 0x11fc0e78639136e))) (q (q (w 0xad415d850f01f6 0x249c1e481a5057a 0x29243f187230406 0x9cc08f8761037a) (w 0xd842a742038106 0x80c3c342598aa6 0x1f8c524836d03a6 0x1df408f8761037a)) (q (w 0x2daa0e9c08304e6 0x80e1e4887f0e42 0xdb61ec86790989 0x1c8c3b080fb041d) (w 0x20c13981bd0fc6 0x16620e9c1d3023e 0x41c34585670e02 0x83e28a82bb07b2)))) (q (q (q (w 0x14761698a7516b5 0x8cc2cec8a70259 0x15ec0e945c980d6 0x2dac16c88dc83a7) (w 0xc9c1698a768ba3 0x17461e485d11706 0x147455286b703a9 0x2e0c2a383270c12)) (q (w 0x11241e485d100ba 0xf5c06780cd0882 0x1d643e981ce83ab 0x10ec25683b90e56) (w 0x1d2420d80cf0892 0x116c3ad874f03aa 0x16d4406875c83ab 0x1d3c07d83c903aa))) (q (q (w 0x1d0c3f187190eb6 0x6f408f8a490106 0xdc56841d583a6 0xa8409682570402) (w 0x1a6432285f10bb6 0x15cc0ea8797154a 0x292406680cf07ae 0x6f43f1871901f6)) (q (w 0x74c041811f0e86 0x14740328b8883ab 0x2a9446c812b16d6 0x1a0c2ed85fb0f4e) (w 0xf2415a86850d1a 0xb8228ec75101f6 0x2cdc40c82a10456 0x1eac3d3864d01fe)))))) (q (q (q (q (q (w 0x17c42fc8363057a 0x4a44598ad71006 0x112422081d50a3a 0x1c6407d8a490792) (w 0x47c3a181bd0fc6 0x3fe0e987510106 0x1af4304817f06d9 0x21fc10186890a8e)) (q (w 0x2da20eac3c9056a 0x1a0c23785db0f4e 0xf2410783d90d1a 0x2a0c0cf860e8407) (w 0xc9c3ac88191706 0x11e42388477039e 0x83c10182af0e56 0x1d2420d84f90792))) (q (q (w 0x3ec06680cf03aa 0x20c3a187e30e32 0x1d3c0de811f1492 0x2dda0e7c1d30eb6) (w 0xc5c19080490e76 0x16d41ec83b9055e 0x11fc3ae86830eb2 0x106c0e787c3154a)) (q (w 0x33c0ea874909f2 0xf9452483c9019a 0x6f43f1871901f6 0x20c3ad811f0e86) (w 0x3fc45b81d30e9e 0x1f8c38c80fb0792 0x20c08f8743037a 0x4b207fc1d30ea2)))) (q (q (q (w 0xa1c39541cf9326 0x47c3a180ff03ab 0x74c3ad857503a6 0x1caa101c44501ff) (w 0x3fc1e482031432 0x20c3f1871901f6 0x74c08f8743037a 0x3fe20f88428107)) (q (w 0x1fc208fc6c30fb5 0x122c33541d388a2 0x116c4af4203890a 0x41e15a8106841f) (w 0x2b92170c4210fd1 0x11441b6c44b0d1e 0x11fe11585de88df 0x19aa28ec22b170d))) (q (q (w 0x6c45594573875a 0x181e330857e8ba3 0xab2307ca2d1201 0x8440dd46359102) (w 0x18e60f181df0423 0x196e22484411031 0x1e2a0d2c2b50349 0x159224cc3970932)) (q (w 0x9dc07f4679875e 0x19fe20d8a3c81ff 0x6c42e8882910e9 0x17462ba84ed04da) (w 0x2b8a170c27705c1 0xb7456c460d8c1a 0x24f438b42df85be 0x1ad611982a08d07))))) (q (q (q (q (w 0x8de11d823703e5 0x12d235dc233142d 0xa8c57346ef883e 0x1c9e28f81ee8e43) (w 0x1d3c3ac82130e91 0x1ef603e87668eeb 0x1efe1c082410ac9 0x1dba3f4ca930ac9)) (q (w 0x23fa3f8c4e509ce 0x2243de452f8a5e 0x200e4748a368f7b 0x1caa402c3c90fdd) (w 0x1a44c8480d949e 0x23ac36a813e9053 0x58c25b482f82c2 0x1e7c5944875883e))) (q (q (w 0x22062918b0c8f3f 0x2b12452c0db1149 0x12341ff48a7880e 0x19fe2dc867e91b7) (w 0x2b1a153c2a70de1 0x292406846f1879e 0x23765248ae081a3 0x2d52474c2a51591)) (q (w 0xa8c32948f381ea 0x241e1528ae88ca7 0xb7a280c5011409 0x140c44042a5854a) (w 0x22060018b7e85bf 0xd0a05dc41d0175 0x3d450c42a38546 0xa8e41d82a28687)))) (q (q (q (w 0x163241dc06f1299 0x1d5404149158842 0x25604a83469253 0xd1e1d683a50015) (w 0x22324a6c9ab099d 0x5c607d81710ade 0x7122cec0690b39 0xf2450c497f9332)) (q (w 0xe743fb86b49323 0x264e04081388fef 0x213a47dc19b11f5 0x26de396884f81ea) (w 0x25f24f2caa50c89 0x19243d587a70bea 0x8ac313497d8c8a 0x39e0b180e6940b))) (q (q (w 0xa82506c2231031 0x7e40c74a199332 0xa520edc1db004a 0xb643d041e783ce) (w 0x420fcc0f900ba 0xf4457b414b8296 0x2636313898c852b 0x289638b806b0edd)) (q (w 0xc2a44dc1e91135 0x15b44a6430b9142 0x5c42b8888d04aa 0x95c4d5880e82e3) (w 0x2236242895e84ab 0x22863b7806f1599 0x5c24a6c19b1225 0x5c60cd82d701f6))))))) (q (q (q (q (q (q (w 0x2b32514c3a50959 0x2c2251dcaa50be2 0xe0c1934a3d88f2 0x88c1504a4d871a) (w 0x19ea52bc285149f 0x293a33dc293020a 0x8840594a59851a 0x208e41185aa94b7)) (q (w 0x1f6a031c0631659 0xf8a52fc52305ba 0xdc2e34a6581be 0x140c434877e94eb) (w 0x187c10482e28eff 0xb8e3bf88691226 0x29923bfc2d70ccd 0x59c2574417882e))) (q (q (w 0x11e408287c090d3 0xe9c1d7800a94cb 0x2676032899c874f 0x2c424b7c3d112dd) (w 0x2c9a549c2d70cda 0x15417b4aa182ca 0x28da02ac4d909b6 0x1b0c54942f78f3e)) (q (w 0x194352879f8f4e 0xb5c42c849f00ba 0x8d42e5862a90b3 0x18ae51e872a846b) (w 0x26ca33dc4790cf5 0x5942594a3d856a 0x163412e85ac8967 0x1d52559c4090912)))) (q (q (q (w 0x1512562c7830af2 0xa641bb8a030426 0x16b42d483f714d2 0x102424485b50b1a) (w 0x100620083f6958f 0xfda548c1131521 0x2b462038ac985ce 0x13624c3c2b5130d)) (q (w 0x11ac24e4ad589d6 0x6660c9819895af 0x153a50ac4f51429 0x6843074adf8a1e) (w 0x11e450f42918522 0x3ac07885ce8c1f 0x28cc3a84a1f864e 0x121c5144a338df2))) (q (q (w 0x2b863ce896a9453 0x2b42572c2b512d5 0x121c5034ad1890e 0x4440094a07880e) (w 0x121c52e4ae7821a 0x2ba6037899494bb 0xaae08b81150555 0x2bd609680170251)) (q (w 0x1eac2fa88d90b9e 0x127a57bc6450c92 0x17c4352812d015a 0x4b2056c0fb154a) (w 0x236412b8af514ea 0xe5435885db0bf6 0x189c0568463064e 0x28e415082290bbe))))) (q (q (q (q (w 0xdc56c40ad81f6 0x118c57a812d072a 0x17d43fa88d904ae 0x192432687ab154a) (w 0x3ec51c80ad0c8a 0xef411f80b4815b 0x4bc01a8952872b 0x1e2a01ac9ff0252)) (q (w 0xfc61e48ae507e2 0x1e743638b490985 0x148446a87090e16 0x130e28784b91662) (w 0x1e2e38a808f0e91 0x254e114822b12b5 0x277a2e8c5790ba1 0x107c47847278e4e))) (q (q (w 0x11c073805092b7 0x98c132821702f2 0x11e137841f01fe 0x27bc34f842d05c5) (w 0xd7c3ce87a70d86 0x4b418585f30be2 0xb5c25c84c90f42 0x39e062811a80a3)) (q (w 0x2d7208dc4091085 0xcda10bc48f091a 0x13cc48a442d8896 0x24562bc80129087) (w 0x10b2421c5b31085 0x1f7423e442d88a2 0x27e416a830288fb 0x205622888148fbb)))) (q (q (q (w 0xbe24f9c45b13e5 0x28f43fe49f986de 0x1e6253ac397088a 0x26fa3ccc2b10a26) (w 0x159c37449bf887e 0xf8e22783e28dd3 0xfda552c0370255 0x15e43354ad98812)) (q (w 0x2e441958335065e 0x144c2cc432b8026 0x236402e8ad2865f 0x17d442d812d15ea) (w 0x144e2248798866b 0x1e6606680cf0a8d 0x137c26c821b0371 0x86e2448ad88373))) (q (q (w 0x1a22569c4eb1389 0x1ba61ed86210dd2 0xc5c18e8091078d 0x20ec4568b1c95f3) (w 0x28f4303483b8792 0x104c1f14607872e 0x104e2418a6887c7 0x4ba456c56907d9)) (q (w 0x41a581c12d1642 0xa82083c5690ace 0x16622b4c99916ae 0x3745474b09820e) (w 0x260c16d82a6951f 0x2c3615a830d0612 0x2c46524883f0009 0x27b625c8b3d13d9)))))) (q (q (q (q (q (w 0x2a8c008800b1229 0x294c25b8485075a 0x245620d85b50962 0x2a8e27582e9138d) (w 0xa56440860d0529 0x1fb43ce87eb07b1 0x29044ce8a928c1b 0x1afc3d386c3111e)) (q (w 0x1fae16b84b90d6e 0x1e7e032805d0f3d 0xe34440c4470941 0x66c25c81f0911f) (w 0x71e11781c683e3 0x231623183831189 0xdee26c837b07ed 0xee02e803b0259))) (q (q (w 0xfea41ec2f11079 0x1246194832d0922 0x290606280c702a1 0xc6a0a7c435029d) (w 0x241a21ac2ef00f2 0x154459f490786c6 0xe822a8c3eb07da 0xe86250849b06be)) (q (w 0x2a4e1d485b90959 0x18e258bc2eb1695 0xf8a31cc1df14de 0x16dc4b440df81be) (w 0x2b1c32883f687c7 0x160c24484090b6a 0x194455989028ca3 0x293a328c5b50812)))) (q (q (q (w 0x25a64a085df044a 0x1cac358864f0bf6 0x1d543a2845b1362 0x16b412e83fa949f) (w 0x9b4135873f149e 0x19443a7824b0b1a 0x11a212ec5770e96 0x17cc11188190fda)) (q (w 0x250c449838d0706 0x1d62449c06f039e 0x9438a8b75049e 0x97c449873f03ba) (w 0x1d4437c8283052e 0x15d42c285ad119a 0x1d243aa87450e62 0x45c08a801301d2))) (q (q (w 0x1d2c328874f07e6 0x104438c840d0aee 0x26644c2402584ba 0xe341c186291032) (w 0x193435884a1087a 0x77622285f90bf6 0x2c8c2c885170b31 0xe341cb83830cd2)) (q (w 0x1ec43f686d1088a 0x193c11282a084bf 0x266412f84a10d62 0x10f4526425f888a) (w 0x173c12f86a70942 0x259c4a180f10a8e 0x11140ee8941105a 0x97e07a899083bb))))) (q (q (q (q (w 0xfce52c845f0c49 0x2a22fc0910e29 0x2a8a2c2c98b05ce 0x2b540dc832906e6) (w 0xdc41a58b5c8da3 0x246c39543718866 0x1d4421887529127 0xed41d58b5c9317)) (q (w 0x29360368b1a9323 0x2d7252ac45114a9 0x5042c08a53086e 0x5640aa80210142) (w 0x8606d8163083e 0x2a8c3a68b0b0e91 0x1bf41c0883d1002 0x112c2cc88f916ba))) (q (q (w 0x1c94010843b08a2 0x143c2bb874b083e 0x15d43a8822f0b1e 0xac0b38140886f) (w 0x88411981e30e2a 0x58c523402b810e 0x10dc39f87e30e4a 0x11bc010483d883e)) (q (w 0x1d742da8abf0e4a 0x1b41834021907a 0x1bbc38a838114c2 0xfd43a486f91572) (w 0x271409082d114da 0x9bc1358131050e 0x16e44ad873f0e56 0x48c010875901fe)))) (q (q (q (w 0x1c0048575083e 0x1d32010c5770e96 0x1f3453288d7061e 0x20447287248243) (w 0x4843228a610e2a 0x9ac3ae8287138a 0x1cec39f872b04de 0x48c39880ff12b6)) (q (w 0x4860108007083e 0x1c92183c4370fc5 0xc1c011830f82c6 0x4843ac8021083e) (w 0x75408e8ade8043 0x147c3f1826b045e 0x1d742da8a010b1a 0x48c09087590042))) (q (q (w 0x862ba8751083e 0xfc43a48089104d 0x122c5058b5d0e9a 0x16a422d84850912) (w 0x143c11788e10a3e 0x4763a984b9000e 0x253402b880b0e91 0x18ec2e986c90396)) (q (w 0x66c3a68b770302 0x4c451f41218ea6 0x122410d890305f2 0x2a20eac5b5083e) (w 0x2ab42b1821b843e 0x8b438a83bf0102 0x1cac0ea81210442 0x66c08e87590666)))))))))) (q (q (q (q (w 0x16343a587e304d6 0x107c09185b50aee 0x1d4c00385750ea2 0xdf410d411d8042) (w 0x2ae40408aad0ac6 0x8841168715077e 0x28b44074121800e 0x12dc099803083ab)) (q (w 0x6341a9835706b2 0xc644481f70ab6 0xee438a8a4d0e91 0x4d425b4133877e) (w 0x22242ad803106ae 0x9dc20f81210266 0x9ac14481d50a3e 0x1d742c787e30246))) (q (q (w 0x1d440108753023a 0x75435785b90aea 0x48c3f1826b0512 0x843a985750ea2) (w 0xc608e875d0b1e 0x8bc3a189090c31 0xa7c48081910336 0x107c2c685b90eb2)) (q (w 0x200a090c5750ea2 0x21c01581df02f6 0x24040c881210e7e 0x1d64357850f053e) (w 0x1d74018858d0b72 0x15d43a8841f023a 0x1522010c0210ea6 0x1d4a015ca070262)))) (q (q (q (w 0x21dc5304031939e 0x13943ac811d8d36 0x1d24116806d0062 0x29541b64031850e) (w 0x160c010412181b6 0x50401480b48267 0x1c540b38081077e 0x107c07f873f045a)) (q (w 0x1a5c57240298442 0x291c39241358dfa 0x8cc39f871502ce 0x107c0148759045e) (w 0x63606d87248053 0x16d43928abf0241 0x13f41cd88f90eba 0x50404080870e2a))) (q (q (w 0x1d240998029083e 0x1d44287818d0a96 0xc3c2ba80210876 0x6361fb874c8053) (w 0x1d2c2d484311406 0x15d43a8841f0aee 0x16e43a48021000e 0x256c3a980ff0e7e)) (q (w 0xea40908724843f 0x1c92183c5b90dde 0x193c53087151422 0xc1c22d85a10e22) (w 0x1cfc20f858f051e 0x183c72b01fe 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3099350253504691224580),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,98965845491844),(15,12544200348019940556805),(16,9187523507528045633669),(17,7969822190145161576581),(18,633902378322638635388928163991),(19,8560262142083443769477),(20,616562149795834399262252245105),(21,77379554458557169307951257),(22,574473094970082794893888102536),(24,5050896931820505186262764421898257),(26,6896712543703828633564471602913300),(29,1261048030455603207),(32,84929621543246900267909127),(35,5050916747929738106393452189261974),(38,13825794191),(39,1035941177416278159),(40,20937612818534210665118317191262027784),(42,8781695141207252517064),(49,123615875086324775648419849),(58,178284826525543290864759021572),(65,92915846799445),(74,8620687650057408584839783952547844),(82,4381498181901782785244855511613574),(86,262472607989657013525521047569),(93,557133772990069312200608120966),(104,108097937136992260),(111,1013427027301343385),(113,10268876884),(115,963853893275656326),(118,1261038133911388179),(127,1121528813467279513),(129,12617964804669790478343),(131,4538385486423817625673),(132,212945636025492529259076435972),(141,9187564039927041032361),(142,4169419064357058584593),(143,1860047126156582982),(144,557139818430824126239237939333),(147,27808430166937916458303496),(153,9187491960340421484677),(154,14056905429558061867081),(165,8191345273908451582099),(167,121508518387858),(183,160535408844804),(184,3800421132487614603289),(185,2435213440148293337092),(186,30528771538038851413549064),(187,105015844151461),(188,1035923583082487942),(191,160531382312964),(192,1396163716931960863),(194,70124486732196270763475077),(196,1031423831812808852),(197,828761848849604741),(198,999917877821079638),(199,1026919682631049348),(204,32038969437725924901666820),(210,4169419074803962888265),(211,11953940561512800755716),(212,10847144912193109417990),(218,1040432681274491015),(219,819750800968704134),(220,9372026980913873797318),(221,1035927981531652230),(227,1333127614860410916),(228,49183586034497284644842356419489480708),(230,1333091880732368901),(231,2951807851951399550984),(233,1117016417478754461),(234,314473646274732458521425010729),(237,586853704731351957705168593062),(238,262472607915901564626158215193),(243,4649056922773548810270),(247,1121527164670107745),(248,32644797613767974040444964),(249,102266259734690),(251,9445818464106941382829),(252,423386198627786759),(256,1396146124343336982),(257,1148554259522642124),(258,1612345298225864751),(263,1153061708514517087),(264,1035927981732978822),(265,1121528813467541688),(267,1148540514956050612),(268,1144045712428351662),(269,131405465116806),(271,347129391369343892839679738872847735496796),(274,217710416355359),(275,38387896287284599256899625),(280,4169450589554852831249),(282,4132548081012563050512),(283,837766848812695697),(290,12027664488512367419398),(294,77077913344508114605703313),(295,4169419070954866417681),(298,272377942209160293484603949078),(300,1657386792527716400),(302,633902378322638635940831486132),(303,3579082729299831414809),(307,12416639145),(309,136901613240344),(314,1720497661725851703),(317,1116994424628510761),(328,38387896273771052065546287),(330,465557787682868470582723969438175038078995),(335,1616862092798517349),(337,1010270297401675909507230244912),(338,262474421489161483201370275844),(339,32039670540121858879045636),(340,7748497031952146794153035915075678),(341,7932987261437885997188),(342,896305396087570564),(351,11953868506667541897220),(352,12027736550504854511622),(356,1026937276964864197),(357,1026932878649892996),(358,1026937276696404100),(359,1026937276964839556),(367,4169464116847886041154),(368,1153058407294771353),(369,3992146471252161624255490651304732565120294978),(370,13503584176538181550119),(378,1035945575865450695),(379,34156139364759487774007332),(380,1035941177416278150),(381,1035945575865442438),(386,1771072099553237975048),(387,41377109986659804215870553034534723711),(389,2951807853050911178760),(391,123707139039385),(403,15053020595190753755202),(405,9798992004),(407,1711434936194138189),(409,9408924972660719100111),(410,8539156908491013206538200058896406),(411,119860593524899),(415,1711554781082427469),(417,3579082729299630088217),(418,15385048483766427336781),(419,1013429776953188485),(422,9445818464106941358256),(434,1657386792527716423),(435,15237582624165011775561),(437,7933005284632488460420),(440,122610379268276),(445,8560329700476840435910),(458,72845197002109745213046920),(464,871611341558262914637089013776),(465,122407871739043814562168848),(467,1085487370991116421),(475,72845344589573134576918664),(497,77077913376038260135559344),(503,465523892125557326400555437718122614956036),(505,792320012448562785433919438889),(512,1013431976379195590),(521,1013430327178879111),(522,119309091897416),(523,8117526769666905841817),(530,1117015865104719957),(533,208914457813083),(534,1013431426018992285),(536,31133566511758590756855849),(538,70126220870269782511984775),(542,1585320401255964703),(545,1585320400853270605),(554,123160135106716),(556,1585320401457192977),(559,905322492490489872),(564,1531277205727518788),(574,2150173131189928875084353894891550),(575,217710886469681),(584,9371954914522669097110),(588,279805582297442758076450619465),(601,77379554490089513994657937),(605,1040449724912705683),(609,4685981958111746572329),(611,1603343596529418276),(618,247718872306884616),(619,4685720713594532995080),(622,6420241645857810899091),(625,1121527164602982497),(640,4169455102501000331310),(642,227056332455986),(643,77380144799410671112659097),(644,130307430383788),(645,1144045712428294318),(648,13134590742771008118852),(649,14021056782020677050441),(651,1639371844329701452),(654,1657394489444892719),(663,4685896376522069377071),(664,4685972950911753486402),(665,2039964),(666,69521204589656107308613785),(671,77380144799410672119316625),(674,1080995317645164718),(675,1823994134176776196),(676,1013428127551529110),(680,4103802676979627203143872470904810020521975830),(686,10920801280799883444249),(692,1819630178432114729),(697,9150598490336890831049),(703,12101519022650443767878),(706,8043748802220925706402),(713,1720444884026613847),(718,2287612460463764455441),(727,1153061706366836926),(736,208914457788467),(737,1540278906014343187),(738,18610672720312785016835334998820257801),(739,1787965337157812228),(740,4169292957517695074321),(741,26106216494),(742,126045163959112652959432722),(743,1842008532686258180),(744,9187518997882446733481),(746,3579082725450735714312),(747,4169419077552741957705),(748,1535826435490152535),(749,3547447),(750,14352044320389790793794),(751,26575978542),(752,1319590975911280644),(754,3350793),(755,3318029),(756,65288783476248604302254213),(757,3252501),(758,13208332681418425950249),(759,4686022487209388245047),(762,3449113),(764,3514649),(765,3547417),(767,3318043),(768,3383583),(769,3547423),(771,4169419077552741883974),(773,3350821),(774,126034243351505880654315556),(775,12618144951404469870623),(776,3350823),(779,3449129),(780,4685981961960037007408),(781,1261030437330010129),(782,3547433),(783,14499618272979467206722),(784,4501491993328126410772),(785,14794766178158820032578),(786,27112849454),(787,27448393774),(788,14942340130748496445506),(789,6641399871521568268296),(790,12101424440460393652249),(791,277313379838496069447845986308),(792,262470492037476332791983808516),(793,15385007946422381330458),(794,7342632904284024488068),(796,4706088545755186001186284773867656),(799,114861087454136391097352260),(800,8412530502476195242009),(801,8892371098750474723463),(807,3547457),(808,1148554809278390455),(809,262473514794756239832910438404),(810,3318085),(812,3187015),(813,3911128625126249611310),(817,3023177),(818,3481929),(819,12101392913613734617113),(820,14610298737421724516418),(821,136354073264332),(822,12618036865012607426579),(823,3481969),(824,1896082519909613618),(825,3318097),(826,1337628469735735332),(827,1116993323170717828),(828,77380144848956864352297136),(829,69824827285535),(831,9187564039927510933664),(833,614081131044552416204174696464),(834,102767107193236858792910868),(835,1878068120527716429),(837,3514709),(839,1013431426018943123),(841,3449175),(843,3449189),(845,1657386792057905169),(846,1035937877538299975),(847,12618036865013211799574),(849,122407650373614628820762655),(854,15237506057473788264470),(855,1080990366486749295),(857,9408924968811891458255),(858,175929444253713),(860,15385071001765033975876),(861,1657386792527863825),(862,3481957),(865,3383655),(867,3449191),(868,3481959),(872,42208039780443733308574319003521589446),(873,1585320400517718047),(874,824257698124193924),(876,9408956494009484419229),(880,4169459609949858037808),(881,1071984270166646953),(883,14610298739071461736514),(884,32644723786275777511981076),(885,136343133036567),(886,118761684787223),(887,77380439947316950446899353),(888,1540281106178498585),(889,3394583752915957235732),(890,3394583752915957219336),(892,1026930678283542597),(893,126037305911851280644087876),(898,38387896287284599861264464),(899,32040334546326975309561860),(905,123705863905296),(909,65288783381671362859958405),(910,119303454654488),(911,14093884496544566927454),(912,262470492295739760873408970758),(915,115461603296707909207728222),(919,314468809833471633322033012791),(921,101166009729078),(922,108210298332287599078989862),(923,14647012062339038109700),(924,108203546837467422882455593),(925,140204444623079),(931,572010485097603134),(939,9408911456361258516642),(943,279253416688271382),(945,9150634525732254580777),(947,136349240836228),(948,119307279974472),(949,119307280056392),(952,68010047252094020576411719),(954,9187307310002356355144),(959,99135717629532080812924953),(962,32039854985043497655459879),(965,810732054760718352),(966,12618036870511105556559),(967,2892057),(968,136345280765975),(969,210015244501054),(970,1720444882952577055),(971,1540282755446382614),(972,14942245541958624911366),(973,1720444882952806462),(974,3416421),(975,68623484613248002590745760145132953609),(976,3468379737509561810952),(977,2629913),(978,1148536666665377990),(979,3383639),(980,2810185),(981,3383607),(982,13245334269153927553118),(983,4685909894468985085983),(984,3416445),(985,549498534677430364),(986,923346236043640980),(987,1261055728110739476),(988,32644723813294625893433412),(989,1265563178176782358),(990,1117003218775326857),(991,77380144848956861935919185),(992,1860056471401062422),(993,572008835561480217),(994,1116976829422428209),(995,36876222449880256695910473),(996,3468379745755899019284),(997,1531274456680013844),(998,3383679),(999,3137917),(1000,12617964806318856790047),(1001,572004987136565279),(1002,123314603042287727034376258),(1003,4501514520122826031152),(1004,4501514521223411499088),(1005,1612349146651205702),(1006,108210962383546307593183300),(1007,3579091739247999860758),(1008,194072325898302),(1009,12416393256),(1010,1085495069048692902),(1011,1153061708514517182),(1012,42540184500304882955576795958911484080),(1013,59318888650181232048204317493798576134),(1014,3416405),(1015,3579091739247865643028),(1016,132506789404744),(1017,8560329699926144901289),(1018,3514721),(1019,508960090381336593),(1020,176478126587984),(1021,3514711),(1022,1873550777609060432),(1023,9187518998432538239112),(1024,3449173),(1025,34156213174254881670037540),(1026,3579091739247999885332),(1027,1720444884831944759),(1028,3137857),(1030,6641264766282667540535),(1031,13208364209366676987945),(1032,119309092462664),(1033,77380144799410671112683673),(1034,68010268680581851062206621),(1035,1607847196626649136),(1036,3911115110478942584878),(1037,968375087236718727),(1038,1638472),(1039,1715930838434857028),(1040,228704928890960),(1041,1441292635361624112),(1042,23689936944),(1043,8560262140434176327816),(1044,1950081180317696017),(1045,119310501748822),(1046,1261054626988498963),(1047,4381498181901893555781290316406920),(1048,1116946039740997687),(1049,1148522920622260386),(1050,25703202864),(1051,3579082728199984545812),(1052,2941285),(1053,250090185208498719256916205588),(1055,1396163717401862163),(1056,77380144857964063808397509),(1057,9408961006403728113817),(1058,572019281995743280),(1059,1013430327178879174),(1060,64987179116064012466552977),(1061,972895730301067411),(1062,279249567927812104),(1063,4686022481711024300057),(1064,175930383663135),(1065,3449161),(1066,3579091732649990455304),(1067,3579082725450735730696),(1068,140212620182001502745039476981979731525657),(1069,3449143),(1070,972895730502393991),(1071,4169450602750603296816),(1072,828761848245624985),(1073,3579082725450735730756),(1074,1117010917370028164),(1075,175930383720496),(1076,68010268698602297355346065),(1077,4686022487209388245054),(1078,572024229395562527),(1079,1603340847750471748),(1080,279249566853939220),(1081,1400667318371532822),(1082,77380439947315850935247001),(1084,3579091739247999860806),(1085,1585329197751713865),(1086,1585329197751697481),(1087,12544240884268099321929),(1088,193520556703821),(1089,16711581780),(1090,1441221707330560031),(1091,1927607718307995740),(1092,77380144857964065150599372),(1093,16711581796),(1094,9445881516150925041883),(1095,193520556679241),(1096,990878240020201493),(1097,210018801541207),(1098,3121493),(1099,1261048030589820948),(1100,98964570120287),(1101,12819284141),(1102,122060287959063),(1103,67401783894118327093166128),(1104,84633957858852359148658713),(1105,1481731012152557588),(1106,8117288054694513614981),(1107,1040455223679312073),(1108,93695551328666361425813529),(1109,2287643984011888607240),(1110,1540298698364862486),(1111,12544222866021097775172),(1112,1265559329550417942),(1113,3210116313280386637844),(1114,98962556837975),(1115,3394583760612538630164),(1116,193529012559964),(1117,1261038134985170951),(1118,1396146123605008409),(1119,1540278906014556182),(1120,176473294159880),(1121,1157562006184059030),(1122,3579060206902843064342),(1123,6641264763533418610710),(1124,101167217672229),(1125,1711434936194211932),(1126,9445881505702342918306),(1127,2150158272886700134584116373004294),(1128,945888953394594157173219557438),(1129,32644723813290777401393160),(1130,4685981960860659859504),(1131,210015244501047),(1132,1396149973036507155),(1133,1148538315932745878),(1134,108099036849946628),(1135,1148554810352189630),(1136,34156213174254881468710950),(1137,77379554476576516559077533),(1138,4381493223491685054086858595696774),(1139,1720444882482815007),(1140,30830486416546749686530052),(1141,65289410679057909577621637),(1142,130857386434599),(1143,127001042673703),(1144,9187564043226247266488),(1145,391830211555139588),(1146,1724930340168572950),(1147,101167216762901),(1148,4685981960859921547312),(1149,255041945254959779763485745174),(1150,1873557925038669862),(1151,572017632124321840),(1153,1148541614534877334),(1154,117659959222405),(1155,262474119442187531080121769990),(1157,210015244501039),(1158,9408668240540165488790),(1159,72846082459336082153635976),(1160,1612345298226036774),(1161,13208332683068834390054),(1162,9408960997608910299296),(1163,9408956492909435797708),(1164,210015244632126),(1165,210015244443679),(1166,140754602934335),(1167,93701196901639459355156502),(1168,69824827228191),(1169,1720444882482872351),(1170,27808430076882417189330964),(1171,16643514423),(1172,98967388610645),(1173,1531274456948449348),(1174,13208332683067693391913),(1175,1148536666665377993),(1176,4169419064357461041160),(1177,279245718563225617),(1178,13208440776058035019846),(1179,62870636594536924620849285),(1180,1396183508611162150),(1181,99135643833552435346219033),(1182,62871559003799854209179781),(1183,1585329197751640141),(1184,119996218156275477900419097),(1185,1261048030589820950),(1186,14130629332913430413334),(1187,38386973864503722618839062),(1188,193520556744784),(1189,15385093519763506372644),(1191,1860056472475123774),(1192,1720444884831576111),(1193,2150158271677774314972788484874287),(1194,1585320401323089951),(1195,13134568224769045602309),(1196,2271892347914856037619194541916176),(1197,9187564043226247004313),(1198,1040453574210543817),(1199,1153061708514517214),(1200,229254953082957),(1201,1711563578249191501),(1202,1612345298024325127),(1203,1261054627659587589),(1204,792366253861108985859055804441),(1205,1603340847884836932),(1206,12101501001654058819601),(1207,1540282755445891091),(1208,1071984270166909129),(1209,1148550411634532553),(1210,3099350254604404178948),(1211,1603336998922780708),(1212,1333088032240345093),(1213,10920927381589449711621),(1214,11843201538727361036295),(1215,122112428730973285739954184),(1216,1026937276494618756),(1217,1878056575655616589),(1218,175925082054687),(1219,1603340297994674249),(1220,1153061708514443471),(1221,569521333484235205852172722217),(1222,4132570630350539702318),(1223,1950105370647273477),(1224,1013429776953016465),(1225,65287897906426778783719557),(1226,194065480204296),(1227,140754603065407),(1228,222108462751785),(1229,1445725307562344510),(1230,12101519016052702519301),(1231,1396163716931960851),(1232,1873554076412198950),(1233,70126220906306276918108296),(1234,72846304000439192561197192),(1235,10920688690259443122183),(1236,1148554810352263390),(1237,2941239),(1238,1445685719036272648),(1239,8855446076609772716231),(1240,193520556818517),(1241,15385093519763506372676),(1242,1878060425020194884),(1243,9150157084788662091801),(1244,34156139337734042524713008),(1245,70125667467949770584162437),(1246,8560262140434175893637),(1247,208914457829467),(1248,70125667467947571359654023),(1249,574473094970082794893887996036),(1251,574473094970082798742581878982),(1252,4169450602750133534768),(1253,3800308532600855928854),(1254,3800277003554703794198),(1256,1080995317645164735),(1257,9445881515601102094542),(1258,31133455732201210788495382),(1259,115154353777909426801123369),(1260,8191327264457543311495),(1261,4686022494356415168604),(1262,4624924243810295344893577338617988),(1263,210015244632158),(1264,1117003217700716560),(1265,8117490718327281189009),(1266,11843233081519421972505),(1267,12987985061900918005828),(1268,175925014814737),(1269,3579051201349634146324),(1270,1612464595372122159),(1271,1603336999258398793),(1272,1396146124410314777),(1273,118761684983879),(1274,1116922946707988488),(1275,11437445226701466550279),(1276,1035942826683719814),(1277,13208377720165357772847),(1278,1148538315999994054),(1279,12544240884268098854917),(1280,1148554810150944999),(1282,224857712050225),(1283,9445746393866841956512),(1284,4685981960860659843152),(1286,32039854985043497655345193),(1287,65289927187903518518485139),(1289,7969961814377993674887),(1290,9408961006404734746793),(1291,13577312604388260708369),(1292,1819630178432172073),(1293,508966138031079441),(1294,8486475169636828758150),(1295,2150158270771006118226982751887364),(1296,7969822190145161560199),(1297,1860038328989663254),(1298,1117002668414541833),(1299,75264192600710592740270276),(1300,77379554481080116186833097),(1301,77380144848956865694474416),(1303,1148554809680756848),(1304,1445703314645237782),(1305,881516075078474115708351062036),(1306,12544240884268099248148),(1307,1603340847884836900),(1308,53332421566486),(1309,28412966773666026614890504),(1310,15385093519763506372681),(1311,77380144799411771564171424),(1312,720662262176702604),(1313,8117288054694178005125),(1314,1878051627853299780),(1316,67),(1317,175925551824927),(1319,8228058558139405246489),(1320,77380144799411771899830473),(1321,9445746396616225054880),(1322,8301958159064376705157),(1323,175925551816745),(1324,175930383654953),(1325,7674566190327676338225),(1326,77379554463065167384281233),(1327,13208377720165559361615),(1328,175926021529617),(1329,9150490364358582894632),(1331,13245091046183726817305),(1332,122060287959175),(1333,1441214006856851487),(1336,29319919473868721944338457),(1337,77379554490089514531528857),(1338,4169419077553345962057),(1339,215426352508498191853126098952),(1340,1121523315305422983),(1341,1261048029516054545),(1342,1950088878576885785),(1343,62871706577752443885592712),(1344,8486502191785355886792),(1345,72846340934460285912645768),(1346,65289410679057909309161607),(1347,65289410679070554162667655),(1348,68010047175511386971357332),(1349,1148550411634614494),(1350,70125667467947571225632921),(1351,68008866570379870677942408),(1352,1148541614467506329),(1353,75264524615086170844102863),(1354,3210030736638981873668),(1355,591805464962424588981524570308),(1356,7261914757906635710466344683380773),(1357,262472608100405039659978604590),(1358,886453927976558133305177079814),(1359,9445854480807251861673),(1360,68010268698602296885616785),(1361,5050891988524157447601058555199689),(1362,10330352335408188260359),(1363,8302034750497363517593),(1364,436900846740611094),(1365,13134536697925339783204),(1367,1720444884026662999),(1368,1585320401322975249),(1370,72846340934452039239540872),(1371,1148541614467629206),(1372,77380144799411771630887057),(1373,8301940153461960220805),(1374,972895730300788883),(1375,1153061707843379407),(1376,77380144799411770892746909),(1377,999917878961578119),(1378,107),(1379,77078208514932941027475639),(1380,999917878962151625),(1381,38387305910397901178683438),(1382,1261055726500126728),(1383,193520556818509),(1384,123709488226505),(1385,75264155572105108906115206),(1387,12986944727638283509791),(1388,1121520017173307590),(1389,999917878961954963),(1390,32947139749155317058388014),(1391,1657386792662114352),(1392,1878060425154437188),(1393,119687567288493311217205314),(1394,13134568225872584286281),(1395,968372886200049796),(1396,1589810803387867158),(1397,7969822190145161552008),(1398,4685981958111746310192),(1399,945824577910272761031849132063),(1400,2150173129678439523142843855552528),(1401,104465954168871),(1402,153933305790469),(1403,1012731970867714610003559235590),(1404,39881545947237950569739523907477078185),(1405,160531382312981),(1406,70125630574459423940616337),(1407,274848683283127074027672223748),(1408,21476401329),(1409,84627906736813085284171782),(1410,208914457780309),(1411,940932356833184385908892803076),(1412,14020011940310527156297),(1414,567645488522143002771381020164270936096772),(1415,4169419077553211744329),(1416,767549121592844646420087619588),(1417,106390158108042179981795401),(1418,1531274456680013892),(1419,72846304040972139433107652),(1420,572019281996062790),(1421,4685936895723636596744),(1422,12544240880419607224340),(1423,107605171299158485924904964),(1425,1531279404750774345),(1426,13134536697925339521029),(1428,1657386792527724585),(1429,123323420617485105863835714),(1430,15089828501747556081668),(1433,510091749819190309001668771974),(1434,14647034586384019038212),(1437,222109872504895),(1438,1612345298024652847),(1440,8296352310013454361379438493581316),(1441,1261055727171215367),(1443,98961885175831),(1446,72846304000435343800713412),(1447,824258248752439446),(1448,77380144799411770624311449),(1449,12101455965657785245703),(1451,222108462866487),(1454,119860593524916),(1455,59243416400319521383055493),(1457,235851754487893),(1459,1603338098971279396),(1462,1013408883010674704),(1463,77380144848953015792959657),(1464,10810269459887294103618),(1468,98966247759895),(1470,13577312604388663361583),(1472,6863013048721104756898),(1473,15089819494548301324294),(1474,14093884496544566591535),(1477,31133308234820811101863944),(1480,163),(1481,127246822022772668897075282),(1488,75263934134592488791523476)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12243a584310e99 0xc1c3ae821f0aee 0x256c39f8753061e 0x1d44014875901fe) (w 0x4cc3a4843b0aea 0x1e543e788ca8053 0x2ec39241338b1e 0x2ee0148089000e)) (q (w 0x48409c802b1209 0x161c392816301b6 0xa404480bb04de 0x23aa014c021083e) (w 0x116c25887250b0e 0xc3c48a875d0986 0x13ac3ac873f0ea6 0x8420f84f309f2))) (q (q (w 0xae01485750ea2 0xf1205dc0db1485 0x294c45281590142 0x2ec0a08587096e) (w 0xac0148021083e 0x28606d81630a96 0x1a5c260856d0f8d 0x2ee2c788cb0dfa)) (q (w 0x1c6a050c0a10e49 0x1f4c392871304d6 0xf245c5805700da 0x1cfc3a4841f0246) (w 0x13943a9872b01fe 0x1be401080a10eb2 0xac22d85770e96 0x21d439241218aea)))) (q (q (q (w 0x9be5ae821f8766 0x4843a684870906 0x2843ac85b90052 0x2484553874c8243) (w 0x1c54018822d0e86 0x4845498ab905f2 0x1c2ba8751083e 0x84272802b0052)) (q (w 0x16e439580ff0e7e 0x16a2015c0a10eb2 0x9ba018c4ad0aaa 0x1d743598031090a) (w 0x2843ac85b90056 0x8620f80210052 0x87a014c577008d 0x1b4498402b8b6a))) (q (q (w 0xc3c48a87490df2 0x15d43a885770e96 0xae3ae802b0eb2 0xc60b38991096d) (w 0x11e2bb80830e95 0xac39f40a18eaa 0x107c01887150142 0xae3a6875d0b6a)) (q (w 0x13cc3a984310e91 0x41c3e3403189ca 0x1cfa083c50f0792 0x114439241218106) (w 0x122c5ae802b043f 0xae3ae84850912 0x1d4c37e84eb1725 0xc43ac84c31196))))) (q (q (q (q (w 0xf24041873f0b1e 0x1d442bb87550e96 0x10ec015845b0aea 0x1a4c3cb874a8063) (w 0x1cac385844f020a 0xac22d88d70e4a 0x1294018858d04d6 0x2d72018c123083e)) (q (w 0x1d342198487043e 0x5d43a540318062 0x120c06f806d0e9a 0xefc5ae82cb0e2a) (w 0x294c3a483810766 0x16e4409873f096e 0x15d43a8841f01fe 0x37e0b180310042))) (q (q (w 0x232c37b87cd04e9 0x163c39280df0eb2 0x5d62ba87510056 0x4c50987cb0e99) (w 0x4fc06580d501c6 0x1d0c13586d51742 0x232c37e880102ea 0x1c940b180df0eb2)) (q (w 0x1d44010841f0246 0x37e015858f0aea 0x1d2437c82310e7d 0x1dc543807b0e2a) (w 0x4fc06a80e30026 0x15d420f81631742 0x1d0c36a812304d6 0x143c39280d58042)))) (q (q (q (w 0x196a0bac5750ea2 0xa2430c821f8a4e 0x143c2c7822f044e 0x37c0ba85770e96) (w 0x15d43a8845b0056 0x29fa137c7450eaa 0xe041c287150f16 0x153c2a682210466)) (q (w 0x19bc28e865b0a4e 0x1cac5ae87950e1a 0x20c3a684870906 0x143c22d87550e8a) (w 0x1d2c137873f02c6 0x1d440ba87250aee 0x37e06f802b0aea 0x24820b3c1670a7d))) (q (q (w 0x20245304175845a 0xac22d829311ae 0x1c5439580ff0e7e 0x37c3ac85b902ce) (w 0xa2015c41f0062 0x1d0c13586d512b6 0x48c06f87590056 0x4c41fd40298042)) (q (w 0x107c18784b08057 0x13ac37c40318052 0x13042d6837313a2 0x1d742b3879d0b52) (w 0x154c47c87d70dba 0x1d643a8850f0466 0x15d43a587150702 0xc3c377841f0b1a)))))) (q (q (q (q (q (w 0x37e01880290876 0x16a408384d30319 0x1d2c2ba875113a6 0x1d241d5841f0b1a) (w 0xc3c37780df0776 0xa43ac80310876 0x13b4117873e81bf 0x1d7447c8a090ea6)) (q (w 0xc3c377838101be 0x10ec014841f0b1a 0x15d43a8850f0062 0xdcc2d440df8eb2) (w 0x112c47c8b5d0eba 0x1bbc39283810696 0x37c3f1830f045e 0x1d443ac80290a1e))) (q (q (w 0x15dc018843b0aea 0x29a4086801281bf 0x8420f810787f6 0x10c444141318052) (w 0xc421d81310e9a 0x124c3ba895b0ea6 0x1cfc2a585750ea2 0x952018c0df01fe)) (q (w 0x16a43a9851f0336 0xa42ba875112be 0x41414380ff0e7e 0xc413580df0e56) (w 0x24843ae41318246 0x1c54116872b0262 0x1cfc20f80291572 0x136a098c0df01fe)))) (q (q (q (w 0x2c6c0c8875309ca 0x1cfc116806d109a 0x156c1ab888882cf 0x1d2427983b9095a) (w 0x1f342cf851f02ce 0x8b42c782a10c8a 0xac33f41678e7e 0xccc17c402b883e)) (q (w 0x160c1fb895f14d2 0x59c3ae802b031b 0x9ac14381310e9a 0x2ae439587150062) (w 0x107c09180df01fe 0x9aa015c0290aea 0xc609187e30e72 0x1c2c349860f1105))) (q (q (w 0x1b543a1872b11ce 0x16d43ae81070e9a 0x107c01080290056 0x2e843e980e281bf) (w 0x1d34287872501aa 0x1d642da875d020e 0x84014802b0b72 0x37c20f85750ea2)) (q (w 0x8601585810e56 0x1f6436e85671369 0x752014c50f0a9a 0x1b342ed819b1272) (w 0xec581402b901e 0x18b4097855d07ae 0xe5c3a2871900de 0x18742fd873f045e))))) (q (q (q (q (w 0x35636f88530dca 0x37e2ed86c70e69 0x38e25c8a67099d 0x3fe1d483b316b9) (w 0x12c425b84831321 0x29742288b5c820f 0x41e0b281070896 0x93c098c7150e4a)) (q (w 0x1c643a885770e96 0x6320b3c5750042 0xc220c6c4890aea 0x17d437c812d0dda) (w 0x15dc324874b10a6 0x1ac17e85750542 0x8438c81070e2a 0x20620eac72b051e))) (q (q (w 0xe441c387ed1646 0x1be409681cf0be6 0x3cc2ba874b0ea2 0x1cfc13687430aee) (w 0x1d543a2822d0452 0x8438c806b05fa 0x41c38a872b03aa 0x59c3ac818d0eba)) (q (w 0x2ca20c6c72505fa 0xbac4e941d58cc6 0x16d424483f705ce 0x12f43684255880e) (w 0xbac275841b0a96 0x9be44587490aee 0xaa213ac4450e95 0x125c3a886a50f9a)))) (q (q (q (w 0xe5c2c7844514ea 0x232c15487508527 0x1a9c35287b10f9a 0xc32165c58f1626) (w 0xfbc3a882b900ca 0x1f341b388530552 0x1d1435286a90f4e 0x111c1cb858f0eaa)) (q (w 0x23f2154c2cb087e 0x14340ed86b90322 0x12e42b185650a3e 0xb2e222880483b7) (w 0xc1e0be867512f5 0xc3e2ba873b1315 0x95a1a9c4451105 0x1b142ed89610e5e))) (q (q (w 0x3a425c84cf0d9a 0xfec3a8874b05a2 0x1d142ba857707ee 0x1c2a1b3c19b0eaa) (w 0x37e2cf871101be 0x1d2a1b6c7ed1645 0x15b440f42938526 0x1be4287887f1196)) (q (w 0xfea1b9c2fd0ea2 0xdfc10d437d842e 0x19402e85c68437 0x7401e88dc86ff) (w 0xf6c1ec83e90f2e 0x1a9c35287ed0f4e 0xe461e48465092e 0xeae1c087af0e55))))))) (q (q (q (q (q (q (w 0x1f5a1e2c3c91019 0x8cc2ba87510a1e 0x3fc4c887590e2a 0x1d6c2c7843b0702) (w 0xfc6225872487af 0xfc43a743d787ae 0xa0c5a385c8883f 0x16bc3ac87150e92)) (q (w 0x2d7407f8991074a 0x1c64255834b083e 0x1d3c1eb875d0042 0xdbc3d240ff8eb6) (w 0x107c1f88b5c883f 0xf5c3ae80ff0e9a 0x3fe1a5874f0952 0x1d44250811f0d49))) (q (q (w 0xe0417587530aea 0x16a428f80ff0876 0x27f4168875b06e2 0xf044d489f8823f) (w 0xdc453489fd023e 0xcc407f84930696 0x23945bc411f8eb6 0x15dc22a88c701d2)) (q (w 0xf041e3831314f2 0xd2c1c087310e76 0xb4407f84930eb6 0xa84114862687af) (w 0x8a63278961064e 0x21e435886a708c6 0x1d2c1f8c3c90942 0x15d42bb87150ea2)))) (q (q (q (w 0xf5c4e982f5077a 0xe043aa874505a2 0x10a419880ff0876 0xdc43ad85ad0506) (w 0x48217ac11f0e9a 0x1c541de87490862 0x1d143a989d307e2 0x3fc21d83810eaa)) (q (w 0x16b414184290662 0x9dc38c412186e2 0x96c3a18ad301f6 0xf5e2758a7909be) (w 0x48439d83c1118e 0x3fc249834b0702 0xbd41b885ad0662 0x48608f874d0eb6))) (q (q (w 0x95c1578a450c6d 0x96c0db874315f2 0x13ac1eb84df0322 0x10ec39d83c114f2) (w 0x1d6c07f84930696 0x1a9a0dbc3c90506 0x1c5425086b10452 0x1a744e982dd077a)) (q (w 0x1d1409081b70ea6 0x3fc21d83810eaa 0x87414184290662 0x1d341b885ad0b52) (w 0x1d6c44182f5023e 0xf0427589d2823f 0x1632090c5a90aaa 0x4842ba8751023e))))) (q (q (q (q (w 0x1d6c07f84930662 0x18ba08fc3710696 0x250c3a180cd0402 0x236c07480250252) (w 0x1cfa012c2d105b6 0x1d3418781b79252 0x204421084110782 0x124c3ad834b0876)) (q (w 0xd0c395421d81fe 0x9415042298792 0x26a405587530606 0xf041e186f9147a) (w 0x8a43a6840d0e92 0x17ec3f6885313fe 0x1a9c354864f0bb6 0x87438c89490d62))) (q (q (w 0x15d42bb87510e96 0x16b41418121023e 0xd2c1b8843b0702 0xcc43ad80ff0926) (w 0xa3c3f0849c804b 0x486395811f88da 0x3fc1c0886d0e55 0x96012875d0b1e)) (q (w 0x114a10ec40307ed 0xd2c012825b8aee 0x963ad80ff0926 0x10ec2bb82290e95) (w 0xbd62ba875a8453 0x8a63ad822901fd 0x124c12dc33104b5 0xd0e3ad834b01fe)))) (q (q (q (w 0x11521e1c08f105d 0xf1c21083c30aee 0x3fc249834b0782 0xe443a543c78eb6) (w 0xf1c2d9875d0aee 0x8a438c826b0686 0x3fc21d83810e86 0x1d2a114c0250eb6)) (q (w 0x2d7421d844d078a 0x1c9407f834b0452 0xd2c07f849304b6 0x87422942298eb6) (w 0xf044d78331043b 0xdbc10e425b8696 0x48210ec34b0662 0x96c2d9875d0876))) (q (q (w 0xdc4114874d004a 0x3fc249875b0702 0x96e3fa89488243 0xb7a1a1c5810eb5) (w 0x132c4b5836f8576 0x191432386c30f3a 0x78439f43918972 0xa0c1508221045e)) (q (w 0x132c0c8851f0b62 0xdbc2a643c1899e 0x1b0c3ce86db12d6 0x12e41c883c10d8a) (w 0xd0c2ba87510a1e 0x47c3ae85b30eb2 0x1cac441875b0e8a 0xc4418982eb0ea6)))))) (q (q (q (q (q (w 0x48420683f705a2 0x1d3410e8b5d0852 0x3fc24980250452 0x10ec1b8834b0eb6) (w 0x15dc3ad40258702 0x1c6208fc74b01ff 0x13dc5464121959a 0x8a64b289f6843b)) (q (w 0xf641ed801d0ca5 0xc4e2c283f88623 0x5bc15b801b07b9 0xade15888ae82df) (w 0xc0c18680390581 0x12d401284b08583 0x33c15383d88687 0xdbe08a82648697))) (q (q (w 0xc461e4845d0621 0xff212fc44504bd 0x2b8436e40498092 0xf16230881886e3) (w 0x251a1e3c29f0fb5 0x121c5ae43d788da 0x279c31843f18906 0x1ac42628667133a)) (q (w 0x17dc2fd879d0cca 0x20621fcc4b90be6 0x12ba20fc2a10516 0xe0c369443182ca) (w 0xdc61b8854e8867 0x36c52a44378a42 0x143c519444d82c6 0x113e3ce87ed0ea2)))) (q (q (q (w 0xad4287886f1639 0x54a229c79d0fda 0x54e55e83fd018e 0xe7c12286590cf9) (w 0x235401f835d0466 0xa7c26683c70e0a 0x143c2c784b90a42 0x91626482e2807f)) (q (w 0x3ae07580f10b8d 0x6d2171c8350b3d 0x39419541b5822e 0x2304428435d81b2) (w 0x11561df84b2878f 0x177a237c1650499 0x2a9412b448b83fa 0x17ac39b85c701a6))) (q (q (w 0x127c21f8a9a81a7 0x206224bcacf0936 0x5fc30644a9911e 0x2ccc42544ab856a) (w 0xf82259c81b022a 0x21cc12b434b8696 0x28a2262c3c901f6 0x101c58b44d3880e)) (q (w 0xdee178837a89fb 0x2a8a281c5031319 0xb4c46245218652 0x155615a860c8a7f) (w 0x254a2cec22d0b39 0x1bc3cf41e583ca 0x7960f288188b5f 0x172623c88f51245))))) (q (q (q (q (w 0x22321f1c3b907c5 0x141419345d38b6e 0x3bc07d8b2d02e6 0x210444440ef81f2) (w 0x1416005832a82e7 0x4bc09680f71705 0x110e1c6844281ef 0x1742e78b8301d9)) (q (w 0xd6a076c0f700ca 0x2a52051c0a30a36 0x1a9c3f683d9003a 0xf244d887ef0fbe) (w 0x15143ab401d888a 0x232a07bc1eb03da 0x112c53941ed8b1e 0x37e14480de86b7))) (q (q (w 0xfaa28dc48914d1 0xd041974545920e 0xc9c21f839e865f 0x2ba443e4341867a) (w 0x18361e48b1c8bd7 0x28ea307c23310cd 0x24ea316c28700de 0xd444e341d583aa)) (q (w 0x228c3bf462f862e 0x20542c246318792 0x61604581848ca7 0x1a321cac09b0729) (w 0x189232ccb2d131e 0x267c12b8547167a 0x12e40cd87ab0d86 0x19d6116884c8cc7)))) (q (q (q (w 0x18d233fc2eb15f9 0x25c2359c0e101ae 0xf3439045578aae 0xf361f083db0796) (w 0xf86088840f1509 0x1b4e205810d1205 0x1f6a180c301106d 0x1b5629582d514ce)) (q (w 0x2562153cb25054d 0xa9a376c4410892 0x2d0a153c56d13de 0x2e0c596805b0082) (w 0x19644f54041819e 0x81c105804107b6 0x18a440c89990542 0x117423183c9064e))) (q (q (w 0xaec17a87508083 0x1d341e485d907b2 0x2b7c517420b8e96 0x5bc0e242f5834e) (w 0x1d4c17a806f10fe 0x18cc334875b0f1a 0x1aac0a287a70cde 0x83410386a70d4a)) (q (w 0xa8424d875d0516 0x26642fe8ae314b2 0x171c32b86090c4a 0x18745a18b830f32) (w 0x1d143aa864f0bf6 0x33c06683d90416 0x1d343a583c907b6 0x83456f8310828b)))))))) (q (q (q (q (q (q (q (w 0x1d6415085eb1032 0x1d4c2fc89a90c9a 0x2d0459689991686 0x1d7419386290b8e) (w 0x118c22e8ae30eb6 0x1b944d8845b08ca 0x1d540a286990d62 0x33c066820b0e8a)) (q (w 0x1d2c3a683c907b6 0xc9c5c18128828b 0x104231845d07ce 0x17ec3538b431362) (w 0x51434687ed0c9e 0x1d143aa874b0416 0x18c09740418e9a 0x9743a140638252))) (q (q (w 0x2964142875d0b66 0x516111875b0542 0xd45c1805b134d 0x1fd44d8894906be) (w 0x19343f686170bea 0x88c0a286470c92 0x13cc3a287550c4e 0x1043ad840d0eb2)) (q (w 0xd63a4844507aa 0x117419387d51101 0x69a0a2cb2b08c6 0x1f5421784691196) (w 0x26c44a4893f10fa 0x1d5408f844512ce 0x1ec43f686570e8a 0x1fd432485f50c8e)))) (q (q (q (w 0xd64284416f8c9a 0x119448541a783f6 0x103c1f080a483f7 0x211a052c7490f16) (w 0x277a103cb5d05f2 0xa3434387cd1596 0x2b7c30c86dd0db6 0x2572105c3c90b1e)) (q (w 0x2702106c489080e 0x8438c42f585de 0x28f4429874f1276 0x143c2a986dd0dbe) (w 0x7f426e80128623 0x189c01980970136 0xc9c2e3815502b2 0x255c066843b0dce))) (q (q (w 0x114c35c8b230196 0x1d5439887ed0f3a 0x2b7a04bc50f0e8a 0x1b742ae866711de) (w 0xd6611786150cc2 0xd643928165012d 0x1d3c38a80210e32 0xe5c1c783850736)) (q (w 0x12f43a486f90622 0x87c1054097845e 0x9bc22d874d044e 0x1d5448a84af0eba) (w 0xbf4117850f0e8a 0x82e04b841b0876 0x2e0c07581950609 0x1a419386690cb6))))) (q (q (q (q (w 0x59439587150716 0x5f43a783dd0416 0x26cc35c85670ada 0x1d143aa84c1098e) (w 0x1fb438c8381045e 0x1ec44b1850f160a 0xb9456f41958f3a 0x17dc1e383050cde)) (q (w 0x1cac034894101d6 0x8bc3a28493073e 0x1d6c08f809705fa 0x13ac51342278ea6) (w 0xf54222804085cb 0x16d422d891c8083 0x3d43ae87a10b3a 0x59439587151242))) (q (q (w 0x15c168874d0e32 0xc143c2859c8623 0x8bc1c58327165a 0x163c10581ec860b) (w 0x4c34789150eba 0xc441828715010a 0xc5c19082ef00ae 0x1043a7841b0a42)) (q (w 0xabc15e82e50e9a 0x12f43a28755032a 0x25c27583d5045e 0x143c58287190702) (w 0x6563ce87b112c6 0x177436b867d044d 0x1124373874f0c52 0x1d143aa84450882)))) (q (q (q (w 0x2b7c1b0861512f6 0x1c6439281950dba 0x8bc3a9875b023e 0x154407c87988417) (w 0xf24400865d07b6 0x1d3437e86270c4a 0x1d7413781ed0a3a 0x8bc28787450eaa)) (q (w 0x1d6c08f809705fa 0x25c2758a010ea6 0x147c3a9875b023e 0x1d3a07cc22f15be) (w 0x147c10580f903de 0x185434886dd15be 0x8bc38c8725032a 0x1d6c08f809709d6))) (q (q (w 0x22b444340f98ea6 0x26cc1ec86910d16 0xb4415780e90792 0xc7c19088e50e9a) (w 0x1c543c582f50cfe 0x1d3c222839d0e4a 0xe0407c80210842 0x25c27582fd0e62)) (q (w 0x25e3a9875b023e 0x8bc01089c90e9d 0x250411240f98a1e 0x1d54150872b032b) (w 0x3e438c822f0e8a 0x154c372864f0bf6 0x8bc3ad811f012e 0x149431340978a1e)))))) (q (q (q (q (q (w 0x3e62c882a315be 0x10ec22284170e95 0x1d0c13583c28417 0x1b2439285ed044b) (w 0x1c5409180970972 0x1e2c157831905a2 0x20443a483810d76 0x1d3c2878b29072e)) (q (w 0x232a113c75b0042 0x89c37f820b01f2 0x8bc04b8755055e 0xe5c3a483890e4a) (w 0x843a7850f1652 0xe403942278eb6 0x7c42f681cb02fa 0x179411284b90336))) (q (q (w 0x1b0c37f89bf064e 0x1b0435b86bd0c3a 0x1d24408822712d6 0xe241c983970e2a) (w 0x1d143aa8b290d76 0x1c941178123012e 0x143c3ad80210e9e 0x3a4114866280e7)) (q (w 0x29409f87430e9a 0x1c543c581610786 0x176c25c87450eaa 0x5f436d86c30dca) (w 0x82c2e08811146e 0x25ac15787250e92 0x1d3c28780970f3a 0x1b743d8875b0042)))) (q (q (q (w 0x1d241058a1b00e6 0x1d6c010874f0e4a 0x1b743ce896b055e 0x296287809700e6) (w 0x1d6c05282b51105 0x1cc36e879d12d6 0x942052c50f012e 0xc742e08587132e)) (q (w 0xbfc3a488110416 0x72c28f82d100ae 0x1d740cd880f0bda 0xabc052803104d6) (w 0x1e743d886c312d6 0x1b7436d85db0c3a 0x1d3c39280730dca 0x48c117875b0042))) (q (q (w 0xc604b84b90a1e 0x1a8c32a8797057d 0x79c31285df01d6 0x2c1a039c33b0542) (w 0x20643d880a58caa 0xcec03986910c4a 0x1894052881880e7 0x191c3d880a58676)) (q (w 0x65c266407380e6 0x4843a6420b8a4a 0x1c543b884ce8243 0x48402b80690382) (w 0x193c2fd82a103ce 0x1cc2a982f70dca 0x1c6428787450eaa 0x297c11787490062))))) (q (q (q (q (w 0x25c25c874d0416 0xd8c197862880e7 0x130c4eb8b3b0856 0x163c49a86af15da) (w 0x143c2a587450eaa 0x48611780970992 0x2b7c29185250149 0x1b0c3d886db1652)) (q (w 0x296117850f0d8a 0x97402080730e9d 0x92c2bb85830e96 0x4843ae81bd04f2) (w 0x1c641178307014a 0x25c28784b90062 0xafa0e0c7550e8a 0x1fd459482a3087a))) (q (q (w 0x8bc37f87010cde 0x7062c081c08417 0x89628789bf0fa9 0x89e3a785b51045) (w 0x1d143aa8627044a 0x1bfc594822f0eba 0x147c292864f0dba 0x10dc360879d0d7a)) (q (w 0x143c0e0896b06e2 0x1d3a0e0c22f012e 0x103420d84150082 0xe4c16f42258e92) (w 0x89c114c50f137e 0x193c36e86ff1652 0x1e7435e851f0eba 0x25ac1b884370d82)))) (q (q (q (w 0x8bc11281c1055e 0x1c6404b850f0e8a 0xc40de827d0062 0x2ca406a885e8383) (w 0x3561cb81bd045e 0x89e01881c10a1e 0x1d2c16b86f911a5 0x12f432885770e9a)) (q (w 0x48212ec2fd0972 0x25c2878437053e 0x9743ae4121845e 0x143c13e82790242) (w 0x704018871900de 0x89c3a78097037a 0xf2407a8a228383 0xa843a6872b0c8a))) (q (q (w 0x16a4141845b0912 0x16d42bb874b0b56 0x1c64117851f0eb6 0x89e090875d0062) (w 0x13241128ac700e5 0xabc090875d0382 0xdc4052880f0e86 0x1d1428784b9060e)) (q (w 0x1c6411380970eaa 0x1ce3ad822f0062 0x1d0c0e08af311c1 0xc1c1b880a5101e) (w 0x1d543a2850f0972 0x193c1508283012e 0x1c641178adf0dca 0x111c16f40a58062))))))) (q (q (q (q (q (q (w 0x70628789bf1196 0x79c31088bb0f31 0x82c15f83410796 0x2ca435d80f90546) (w 0x17ec34b866f12d6 0x143c38186fd0dfe 0x19cc32a8627045e 0x227c2d840f98c4a)) (q (w 0x3e411481c10b2a 0x189c0b782a10506 0x29428f85230a4a 0x1d143aa80730e9e) (w 0xc438c822f060e 0x1d7428780970972 0x205c4f740738242 0x4aa052c50f071e))) (q (q (w 0x12e433880c3017a 0x1bf4582811e817b 0x157438383d3017a 0x1bc3aa85fb0c3a) (w 0x2943a282df0b22 0x8bc25c830700e6 0x143c04b80310e32 0x1b04572811e814b)) (q (w 0x1d34328875a817b 0x2b7c36d87a70cda 0x66c3a180a50e0e 0x1d3c05e861d0aba) (w 0xc1c3ae807301aa 0xc438c822f0242 0x1d5428780970972 0x33c38340738e8a)))) (q (q (q (w 0x1a7431880e3019a 0x19443a6873b0ea6 0x12f437c87450eaa 0x1d642bb874b05fa) (w 0x5c43a640a580e6 0x1cec2c687530812 0x6f4052874304f2 0x1d643ad85b90246)) (q (w 0xb4407140a580e6 0x122420486f907ee 0x5c42bb874d0e96 0xbf425e87430336) (w 0x2d1c02840bd8eb6 0x1d4c05e86510e9a 0x1d142cd80a509ca 0x1cc3ac875b00de))) (q (q (w 0xbf434e862a814b 0x1324052875d00de 0x1fb432d834a817b 0x1454330819d032e) (w 0x1bc469866701c6 0xe8c0e740d58972 0x1cac1e3822d1332 0xff41f880e90672)) (q (w 0x1b5406a82d115b2 0x3fc204874b0df2 0x1d143aa80bd0e9a 0x124c03782fd097a) (w 0x2943ae80730eb6 0x10240c688f0817b 0x2c8c50640d58b72 0x1c2430e87ed0aba))))) (q (q (q (q (w 0xa3440c40e38e22 0x644071859f0b26 0x163c26c84df0a3e 0x1d4c3a2875505a2) (w 0x145422487c681c7 0xfb406780ee81f3 0x1fb43d38b230d0a 0x38c33386610cbe)) (q (w 0xbf425e86f90e8a 0x38e2c783c901f2 0x11d433387a907d1 0x1d341e480e305a6) (w 0x15dc3a586f901aa 0x1d7405e875309ca 0x1d6425e875b014a 0x222a052c2fd00e6))) (q (q (w 0x38e3ac80bd80e6 0x19ec39540ef8e76 0x5c43a980ef0eba 0x11943e140ef8e86) (w 0x48605e877481f3 0x1d6427880730ea1 0x10602088828257 0x6f413c80ef0242)) (q (w 0x1312077c12307ca 0x1d607d88ab00ea 0x2652090c25f0e55 0x189c2e38145006e) (w 0x23a451840378bbe 0x8ac0d0819f0542 0x3340678075006e 0xf2400e88b708c6)))) (q (q (q (w 0x7607d80ad088a 0x67c3fa8af70289 0x8ac150875f0c9a 0x74069403781f6) (w 0x17ec19a883f15ea 0x51435886a90bb6 0x3ec07785df0c4e 0x1d543a28743006e)) (q (w 0xde07d897c803b 0x1eac3d388bf04a5 0x2b605e873e80eb 0x213c39540bd9252) (w 0x5163ae858f01a7 0x2f62bb80bd0e95 0x34a0b7c1d716dd 0x1d743a5858f0792))) (q (q (w 0x8438c873b0aee 0x2b32069c0bd0eb2 0xf2439580f51162 0x1c6403785770e96) (w 0x1a74050873f0042 0x3a069c0d305fa 0x1c9417d83510896 0x12b42d4862f152e)) (q (w 0x12dc30d8b6c833b 0x2d7434c84510bf6 0x116c242853307d6 0xccc39580f5033a) (w 0x15d41dc83e50e76 0x16e439f8719044a 0x28407f874b0792 0x2f43ac84f30042)))))) (q (q (q (q (q (w 0xf240a280d30e92 0x8438c80ff0e96 0x15d41bb88888143 0x16e420484f507ee) (w 0x1c6444e859c817b 0x2843a684090042 0x26243ae40d3851e 0x2d7405e873f01a6)) (q (w 0x41c22587150e56 0x10242dc83f1095a 0x81a05ec0a10e9a 0x2d74209874901aa) (w 0x34e050874d0812 0x2a0a05ec0bd0e49 0x3561a8835702de 0x14342ff8b05028d))) (q (q (w 0x8841008a2b0c4a 0x1ec415088d902b6 0x1c2432785db0c06 0xa3c46b80f30e22) (w 0x116c244875d0e56 0x1c643aa80d5095a 0x2f42dc84090042 0x1d0c2bb874b09ea)) (q (w 0x2843a6811b04da 0x3540c6874881ab 0x2843a684090236 0x2943a440d58b72) (w 0x15d43a880210e32 0x4c2052c0d50e7e 0x2843a6840914c2 0x116c395828f1336)))) (q (q (q (w 0x26f40b4411b8b1e 0x12b456d84510026 0x21743ae811b0686 0x84c27982790ca2) (w 0x2f406a873f014a 0x2843a684090042 0xea406940a58b72 0x29605283b90766)) (q (w 0x2843a6840902cd 0x1c5205ec0a50eb2 0x21143928233020e 0xa1c3ae826f0ea6) (w 0x1d2454f874304aa 0x2843a68409017a 0x2b439580a50eb2 0x1892056c0a50eb2))) (q (q (w 0x196c2cc40bd8f32 0xdcc44a81ec81a7 0x196a06ac7510b1e 0x1f345c2879308f6) (w 0x211c168857f0cbe 0x1d143aa83811322 0x354395828f0b1e 0x15d43a8824f0e2a)) (q (w 0x1d2c01087190e92 0x1024052875901fe 0x16d43ae80a10e9a 0x32c0ac4107815a) (w 0x1b8a098c44f0237 0x1d0c28f86af09da 0x4c438487950b46 0x12bc22d83f1013a))))) (q (q (q (q (w 0x594395828f020e 0x1c5406a843b0e4a 0x1d44039824f0e7e 0x8438c87490aea) (w 0x1d2c05287590812 0x2b42da875d01fe 0xfa010c0a10e9a 0x2b645ae845b0672)) (q (w 0x1d4458c82d1108e 0x10242498ad10aea 0xbf413787530eba 0x2843a680a50eb2) (w 0x8601080ad0b6a 0x1ecc358856b14f9 0x268201fc4451362 0xb4425c81a31296))) (q (q (w 0x1ffc18f817f0ea6 0x19a404886050b8e 0x1c5406780cd0bba 0x1fdc492846b08c2) (w 0x15dc3a58445007e 0x13e40de87450eaa 0xce42ba87510a1e 0x28614380210e9e)) (q (w 0x7d40f481bb03c1 0x18e417682c3031e 0x9dc3ff831f0642 0x26ea052c4f90126) (w 0x28439540ad8116 0x15d412580a50e32 0x27ec23588188143 0x1ec436189b9137e)))) (q (q (q (w 0x1d2c36e86db088a 0x1d4c25c8577142e 0x143c3a2875505d6 0x29611980210e9e) (w 0x5b419581530e49 0x294413809300fe 0x1d4427c80210e56 0x941c083390aea)) (q (w 0x2841d88715069e 0x26fc16f84ca814b 0x1b7436d87b10d86 0x1d4c16884b9142e) (w 0x29404587ff063a 0xec41a487150466 0x1d3c3a283390142 0x1d4428784f90042))) (q (q (w 0x1b141e040a18aea 0x18e40bd894b0c8e 0x1d7425c811f0b02 0x843a787531632) (w 0x2c643ae821713a6 0xb4417382eb0ea6 0x1d442a584f90496 0x29604580a10aea)) (q (w 0x1d3c4b5825b0d7d 0x2a06ac50f0042 0x7bc368854113fa 0xe043a580d50ea6) (w 0xc7418f82af058a 0x843a7808b014a 0x15d43a8854b09f2 0x85c0dc40a58142))))))))) (q (q (q (q (q (q (q (q (w 0x13e4175837b07ee 0x9d409940d58a96 0x116c10b875d01fe 0x117a083c0210e9e) (w 0xb3c1c883210d6a 0x10e401285770e96 0xcac21483fb018e 0xfdc16882ed0b0a)) (q (w 0xa1c06a8753020e 0x143c05080a50e56 0x1d1439885750ea2 0x75c19040a189f2) (w 0x10e428480250aca 0x16b406382cf1136 0x85c1be85770aea 0x9627c85b3142a))) (q (q (w 0xa2407483d70e55 0x1d3c07f874b088a 0x116c43540a58042 0x111405283fb01ab) (w 0x163c07f82890e96 0x1cc42c280250eba 0x1d6412580210e9e 0x9617680130142)) (q (w 0x843ae80a50921 0x50c0644107804a 0x2494301815b0196 0x1cac358828701e6) (w 0x111422d83f51172 0x2902098c0210e9e 0x75c0b68565034e 0x1c943da83210122)))) (q (q (q (w 0x4c41fd80c5018e 0x285417085750e32 0xebc08385b3023e 0x841768013004a) (w 0x96050875909f2 0x85c0eb83af0fd1 0x15dc2ba83f71386 0x31627c85b3142a)) (q (w 0x1d2c083cb630e1d 0x163c07f8899100e 0x94062875d0263 0x2843ac80210e9e) (w 0x11141d58026804b 0x843a780ff0e96 0xa242c780d4818b 0x1d3c07f874b088a))) (q (q (w 0xe0410e40d58042 0x18e4395802f0f5e 0x1d2c222824b04ee 0xbac010874f01fe) (w 0x2843ac808b018a 0xfec08c802509f2 0x35400380090496 0xe9c05640c5804a)) (q (w 0x4641be40ad8016 0xb8449780ad065a 0x1c062875d0b66 0x2843ac80250012) (w 0x21aa012c24b09f2 0x4c43a740a188da 0x46450e40ad8042 0x31639d8a1504ee))))) (q (q (q (q (w 0x12843538a3d1115 0x843a780d5872e 0x92c06287591106 0x1c00480250e92) (w 0x1d3a004c0ad0eba 0x282056c02106a6 0x163c39580a1851e 0x16342d9875d018b)) (q (w 0x9b405680210e9e 0x1d3c587875909ea 0x1d0c2ba87510042 0x4663a480ad0012) (w 0xbc2de855903c5 0x209c1fb831d042e 0x22c27c8021004e 0x84062874e805f))) (q (q (w 0x6145c04131815a 0x85c07b823703c2 0x143c50d8715137a 0x4c43ae8a150eb2) (w 0x2a7c3f9802f05ce 0x1d3c39884f90116 0x15d43a8826d0042 0x2605680090e86)) (q (w 0x2600481191105 0x14c42ef83cb0b99 0x166426885150a5a 0x1c2438587b10d8e) (w 0x16943ae858f0b42 0x230c0c8845b0506 0x4541b78adb05a2 0x4c25c80b71096)))) (q (q (q (w 0x1d2c3f9885d0ea6 0x15d454f85770ea2 0x13e4012874304da 0x2405687450eaa) (w 0x2b6c1ba84b2804b 0x9b440d80131096 0x2c22017c0250012 0x27cc303408b826a)) (q (w 0x262454040b794ea 0x2943ae873b0b66 0x1d64017874307f6 0x1d2c2ba8751016e) (w 0x1d3c01287490aee 0x182425540f78042 0x26c43cc80cf0d4e 0x1c640198287124a))) (q (q (w 0x1cec13b82f90e56 0x6f40568745142a 0x2dc3ac802f0e86 0x15dc3a585750ea2) (w 0x843a780250e92 0x45607b837508b6 0x4543ae858f0bdd 0x1d0c010874f015a)) (q (w 0x45607b845b005e 0x193c36189ed0669 0x1ac435286a90ea6 0x1d744d882870e76) (w 0x2b9c05287190e56 0x116c08a83fd01d2 0x1d4405b875901ee 0x1d0c2bb85750e96)))))) (q (q (q (q (q (w 0x240128749005e 0x843a787450eaa 0x151c592874a8013 0x170408080ff0a2e) (w 0x94412b856f0186 0x1cec36787530336 0x266411187590b96 0x1e743d882a1045e)) (q (w 0x1ac4353864f0bb6 0x2b43a287550936 0x843a780090e7e 0x85c19c872b050e) (w 0x293c3a7402588b6 0xbe38c88830042 0x943a1826b0a69 0x1d4403987590e76))) (q (q (w 0x2439f81230aea 0x96004873f005e 0x1d72017c5150a61 0x2752012c0250262) (w 0xbac3a984b90336 0x1cac14383f705a2 0xfec07481130e86 0x2439f85750ea2)) (q (w 0x14ac1b340a5804a 0x1d74144802b0e8e 0x15d42c687510b66 0x9439f824b04f2) (w 0x843a78009023e 0x1fd41d040b7814a 0x30e36286cb12c2 0x30a07bc9110ea1)))) (q (q (q (w 0x3da061c6cd1052 0x33c06680c30e0e 0x1a043a287550de6 0x1d3c2a58751006a) (w 0xb1c1fd80e90042 0x2dc3a18adb0026 0x9439f80ad023e 0x29438c800905fa)) (q (w 0x1d4c17682d1055e 0x2439f80e305d6 0x1cfa009c02507ee 0x20a205bc00901c6) (w 0x1c541fd86b101d2 0xc841c083bd1292 0x47c00980250e7e 0x843a78009016e))) (q (q (w 0x237a009c0a50e32 0xfcc2ce875d0506 0x193435889b10742 0x17cc2fc85fb12c2) (w 0x2b43a28755025a 0x152c08f80350d02 0x227417e80210e9e 0x15d43a8801300ae)) (q (w 0x24012873f016e 0x4aa009c0a50e32 0x2439f801309e6 0x1d0c4e6872a8027) (w 0x1caa01ac0e90226 0x3fc3a580a583ba 0x70c3ee8b0c816f 0x155433286c910fe))))) (q (q (q (q (w 0x95c31b863b0fda 0x54395819b050e 0x44c57380350e86 0x12e4056875501d2) (w 0xfea00ac0ff0e96 0x163c0504035804a 0x1d4c4d4875d0143 0x1be403980150eb2)) (q (w 0xd439585750ea2 0x2b438c80ff0e96 0x1d2401280090e7e 0x2dc010874f0026) (w 0x2439f80130e92 0x843a787450eaa 0x4bc4ba89428013 0x4e03787451686))) (q (q (w 0x843a780090081 0x24023874c802b 0x563aa80150e7e 0x18a2012c5d10e7d) (w 0x1aac5ab85e7012a 0xa14280839710fa 0x1201acaf514f6 0xd42238445052a)) (q (w 0x4a40968af500ba 0x1d5434985f510b6 0x3ec51c853f0e8a 0x18a201ac0210e9e) (w 0x1aa45ab887d088e 0x296440481fa8083 0x25622280c4808f 0x2de010874f0e96)))) (q (q (q (w 0x1d2c00480830e99 0x111440640c38eaa 0x1d341e480210e9e 0x3162bb874b0012) (w 0x1d7423281071125 0x1d64062826b1086 0x30c39f888b00e6 0x843a785770e96)) (q (w 0x5438c80090e9a 0x8404a874e80e7 0x2854187873e812b 0x1d3c22280090e9a) (w 0x24a43a640c38042 0x22d424c40c58012 0xc444540e38ea6 0x30c3ac80c50e7e))) (q (q (w 0x1c6413580950eba 0x20340398749002a 0x243a684450792 0x2644180210e9e) (w 0x1b8200ac4451629 0x1d2c22284e30a3e 0x1d641cb80090832 0x38c3a480210e9e)) (q (w 0x1d64018822f0ea2 0x1d3c2228749061e 0x10643a583c90042 0xc600484110e9a) (w 0x1ce0048419016d 0x6da04ac5d10e85 0x1d2c039875d0062 0x2420884190e9a))))))) (q (q (q (q (q (q (w 0x1742e180048063 0x4a457a812d05fe 0x10434985f5006a 0x3bc00e853f1472) (w 0x1d143aa824b01f6 0x1d42002c0210e9e 0x25439f8575012e 0x1d2439d8759000a)) (q (w 0xf543a684c90e32 0x1600480210846 0x1d3c23282a910f5 0x6a44bf401d8042) (w 0x3e403180470036 0xdfc01280010c22 0xc9c314866907de 0x1fd44b7849f0706))) (q (q (w 0x111c2fd861d0d26 0x1c44385870f087e 0x7bc28f8aaf13b6 0x1d0c00e875909ca) (w 0x1d742c780f908ca 0x1d143aa874d000a 0x843a787190e92 0x1f3439340018992)) (q (w 0x26c43ac86a509ca 0x1d2c010874f0526 0x763538442800b 0x2420188990009) (w 0x1d243ae80210e9e 0x3543ac40058002 0x2b43a580050e76 0x1d2400480010806)))) (q (q (q (w 0x1d2a000c0210e9e 0x2420180ad161e 0x2002c0210e9e 0x258400e40018062) (w 0x25243df8714803b 0x1994353850d12da 0xf2c34487ed0f8e 0x843a785911646)) (q (w 0x9600485890b16 0xd61c182d510c5 0x1bd405c82db0211 0x92c4b389430cce) (w 0x17ec332806f03ba 0x1a34344873f04f2 0x1d143aa8b23004a 0x96010874f0e32))) (q (q (w 0xb6c5c183010de9 0x199435589b08083 0x1cfc0ee86670902 0xfe4076874304da) (w 0xc9c31186a10082 0x1be400e8035004a 0x2b4002874b0eb2 0x1d143aa83e50806)) (q (w 0x1d3c01887190012 0x1d4c3a487510042 0x21f412240258002 0x199436186ab0083) (w 0xf443f540478cbe 0x267402e837f163e 0x19a4023877f0612 0xd425c87450eaa))))) (q (q (q (q (w 0x1ee2023c0210e9e 0x21e2031c38d0a2a 0x11a039c45d079e 0xd403183270c16) (w 0x1cc25c87450eaa 0x1a92023c0210e9e 0x126c07d88570b5e 0x12e4231853f0706)) (q (w 0x1b24352804080c7 0x142020c6950f4e 0x19b41bf8857072e 0xc9c3348b2d0082) (w 0x11c15982b900c6 0x1d3c3a2875500e6 0x125418540418042 0x2cb42e7837f03f2))) (q (q (w 0x2a745ab8b10808f 0x17ec36480130252 0x19b434c86950bb6 0x18a459680470006) (w 0x111c19386110cd2 0x10421f87450eaa 0x912001c0210e9e 0x234c32f850f0d86)) (q (w 0xc032899d0572 0x111c21f84b90e8a 0xe010874f0082 0xe0c07d8a7110b1) (w 0xf5400184630a7e 0x943a684230d3a 0xc438c80090e8a 0x1d4425c80210e9e)))) (q (q (q (w 0x4e00087530e92 0xf545a3853f0005 0x241f2869d0846 0x843a780310e32) (w 0xe00087530e92 0x1a9c02e87ed0695 0x76a012c9490baa 0x1cfa020c4f50482)) (q (w 0xe6438a8041014a 0x16cc01a80250702 0x1d2c3ac86f9003a 0x1d3420180ad000a) (w 0x4c43ae80130006 0x1c6400487450eaa 0x1d44010874f0062 0x15d400087530e92))) (q (q (w 0x108409087188003 0xbf420a80210e9e 0x24000840d0e9a 0xe2448a8a8003) (w 0x4bc09680f11705 0x20b4193866906fe 0x1621e84430866 0x274a004c0db1325)) (q (w 0x101c32940138662 0x6000875a8043 0x1612012c379009d 0x961bc8025066e) (w 0x245a018c5790001 0x90c0cc4035891e 0x11e24683fa8083 0x115a027c4891199)))))) (q (q (q (q (q (w 0xb9c24384d30802 0x2028c3290662 0xed425b405d84e6 0x196320800080c7) (w 0x542039c5550ff9 0x112c0054095829e 0x17c153400b88a2 0xad433286bd061a)) (q (w 0xe1416c88ce80bf 0x2b7a04bc1d514ee 0xcfc40c40a5845e 0x110c3148568815b) (w 0xa1c41240b79492 0x1ec431f40b9893a 0x1e52061c50f0f3a 0x10412b40c58f9a))) (q (q (w 0x2020ca4904a6 0x17c37f40d58afa 0x175c0148b0906d2 0x111428782b514ea) (w 0x11140504029872e 0x286464894a80bf 0xab2071c4450df5 0x9a005c00b0d1e)) (q (w 0x3c2824027868e 0x594031400f8022 0x238c52e800e8023 0x10c2031c1650022) (w 0x143c05d40ed876a 0xe141b283028177 0x692077c6dd0cc2 0x3cc09640f78796)))) (q (q (q (w 0x114c47b84c681f3 0x2ea07fc2b50f3a 0x149c28040bb856a 0x4261d6800e820f) (w 0x153c2a9833d05bd 0x7a42848a2a822b 0x271c444850b042a 0x66c0e341198772)) (q (w 0x462288010823f 0x4860d081a30179 0xf8a013c8a7004d 0x48445e412b89ce) (w 0x37606e8000825f 0x2098c1830001 0x92400041338316 0x3960728000828b))) (q (q (w 0x206cc0d90001 0x38400040d781ae 0x53e2bd800081c3 0x20a8c2470001) (w 0x61c000415384e2 0x59e134800082b7 0x20b6c6fb0001 0x283c000416f8312)) (q (w 0x6162f480008307 0x20c3cb4f0001 0x2a3c000418990c2 0x6361ae80008317) (w 0x20c7c6b30001 0x38c00040a18142 0x607f800081c7 0x2d7a07fc0310ee5))))) (q (q (q (q (w 0xc439140db81b6 0x67611789ca8333 0x30a084c3a50211 0x2c1432d88190576) (w 0x268a0cfc50f0f62 0x229c00941a9880e 0x122425a8a3f0212 0x238c2b984b68027)) (q (w 0x426503840703a6 0x11ba0dbc8970edd 0x16c20dcc4850896 0x59c13141bb8a82) (w 0x71e2db87e68383 0x17b20ebc58f15dd 0x76e36182510ade 0x5620eec0c70f69))) (q (q (w 0x25dc2aa4095812a 0x4e20f0c2b50f3a 0x7be03e840f0222 0x126c1c684610c51) (w 0x66c06f41f58942 0x143c222808a81bf 0x7e635e8b668117 0x1dda0fdc1f51331)) (q (w 0x3740a042078062 0x84e4aa872c8417 0x21a210ac0310e81 0x11ec19342178816) (w 0x896313821d88e6 0x67a113c5850f49 0x19aa114c7090456 0x261c3bd42378906)))) (q (q (q (w 0x19ec39642438eda 0x91e3d68934848b 0x28d415a81f90d11 0x9262038aa083f3) (w 0x94e24b84330789 0x34212ac06d0ce9 0xc3418180170072 0x34622280fe8073)) (q (w 0x22da12dc40b14b9 0x29c0ae425d8ae2 0x180c388415d88f6 0x9a64a285a084bf) (w 0x1d9a0f1c1e30429 0x9ae20783e10306 0x9b608681110ecd 0x12608880490279))) (q (q (w 0x1dbc39683990171 0x1f43e2871708b6 0x59c3b080771586 0x298438b40b98092) (w 0x1ac4394864f02c2 0x1cb4137c2871362 0x2e409c83fb08b6 0x59c3b087e30222)) (q (w 0x1de422282070092 0x81c06a87730a36 0xe5c3fc8a4a8093 0x1c5a05cc787045e) (w 0x298411087c5076e 0x1ac4394864f1496 0xa1c05c826f1362 0xa41a687868173)))))))) (q (q (q (q (q (w 0x5142d285a702ee 0xa5c0da877d09fe 0x1d840a7816704c6 0x4443c181bd0172) (w 0xa6396803508b6 0x11144d885550d4d 0x5bc0a2877d02f6 0x116c01482150fc6)) (q (w 0x1df40bd85548053 0xd60a9816f028a 0x155405cc14f0ef9 0x54e4d886a7088a) (w 0x3f42a38979003d 0x292c4cc81bf04ae 0x5140b38761050e 0xd410a815302f6))) (q (q (w 0x193c2ed861d0fda 0x11144d886b10d4e 0x7e01987831492 0x2e440b3863507fd) (w 0x360888007001a 0x2ac400b85ed00e1 0x7e425c85e30612 0x187c33086a70d8a)) (q (w 0x7415a85550f02 0xffc3be82d105e6 0xcc3c18a49029e 0x48c0a2817b088a) (w 0x191405b40178222 0xd631e87ab0fea 0x171c033801b0389 0x1892033c25701fa)))) (q (q (q (w 0x192430b80670326 0x7d405b86691332 0xf3401a82870886 0x111401987830fda) (w 0xac405f8038806b 0x2664314833f056e 0x1aa432788531496 0x1ec41e680350d62)) (q (w 0x11140198a490fda 0x7ec52540338f06 0x1f8c01986470d4e 0x7c2358461002e) (w 0x1d843c181231492 0xa43968445001a 0x102c3bc84050ee6 0x81c024840f0ed2))) (q (q (w 0x5e03d8214801b 0x85200fc5190ac1 0x12ec195402983be 0x16ac580834c8067) (w 0x44c0b3890c806b 0x26c52080948073 0x13dc10a404983d6 0x260b0800880cf)) (q (w 0x3b2005c42d0015 0x123c4ae407188a2 0x20604080da80f7 0x63a009c4070025) (w 0x16dc027409582ce 0x2de2968290809f 0x1bb205fc529020d 0x1ccc48640db888a))))) (q (q (q (w 0x20c10a40ed8496 0x1a5436486651532 0x2d9c17e84bd0486 0xf2434f86910f3a) (w 0x8ec10a4083856a 0x54e11e8214820f 0x852098c1310429 0x13bc10a416f89d2)) (q (w 0x63e120821482ef 0x8520dfc2390429 0x24410a408d811a 0x24e04982148123) (w 0x852043c0870429 0x56c10a407f80fe 0x716133821482b7 0x8520d5c1ab0429))) (q (q (w 0x6cc10a41ad835a 0x6c60d882148367 0x8520e8c1d10429 0x17410a41af835e) (w 0x7660ec821480bb 0x13ea0bcc1bd02f1 0x20e455541bd837a 0x8d20efc4b91226)) (w 0x1eb92a2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15385413281934387880009),(1,1148550411634614487),(2,7140101458947501073167453675315225),(4,7969700589106730508421),(5,8302030241950000717958),(6,9408956454422031949910),(7,14631420108),(8,9445746394416463192209),(9,9445881507353758081184),(10,1531277205459083332),(11,84121834545192),(14,454916894383251529),(15,77380144857962414540718253),(16,4564091872093458728512109260570781),(17,7969822190145161576581),(18,8486484176836352336015),(19,574474001996506921287833665669),(20,8560118003803140194344),(21,38387453520386983515840553),(22,574473094970082794893888102536),(23,38387490440897830828326978),(24,249),(25,8523364146484884848772),(26,96723511450686485371355341),(27,1445703312832929799),(28,9408807852128613974169),(29,1261048030455603207),(31,32644576221330385278328857),(32,93695662009130803683049476),(35,1148538315999994006),(36,6383294111765681569937),(38,13825794191),(39,77077913344504263832076450),(40,9445746393866841956508),(42,8781695141207252517064),(46,16711622696),(47,69825498619935),(49,77379554481080116186423441),(50,1026874047126118425),(51,132506789158952),(56,8302034751047588880529),(57,250093207855174734044836995108),(58,15237402456538739040278),(61,9408879927867479810249),(63,110510113611816),(64,7231862353554964619397),(65,3800484190580992712726),(67,84121834528808),(69,4169428086951825285193),(70,84122371432488),(72,110510650499112),(73,110511187370024),(74,896316942033559701),(75,46490927810077139504781273237047970373492949376462348987295506440),(80,126037305763239090614706261),(81,72845898136035275568423069),(82,1657386792662114345),(86,7708157480654203836258331524612142),(91,4686022490508392587311),(92,2031716),(93,4685981957011630891081),(94,32039670463543069605273606),(95,4685981962510329921602),(97,1878063173799215172),(98,1860056471401062431),(104,14227873885),(105,940871306079361403329406582830),(106,213),(107,10268876947),(108,10537312403),(109,277330608765622217464292589584),(110,10537345173),(111,4686022494356817502249),(112,10268876933),(113,15385413275337049677892),(114,10537312389),(115,963853893275656326),(117,14647012049144898576388),(118,1148519072331563158),(119,15348200035463169908804),(123,4169419074804365566025),(124,1261038134314082312),(127,1736788),(129,12617964804669790478343),(131,97318390079528),(132,77380403053824954267336861),(138,911158025053404637416154218544),(140,348491351604542345845388639070602047094985),(141,990879889488969749),(142,4169419064357058584593),(143,10920981455022487576612),(144,262474421304599455325080461333),(147,27808430166937916458303496),(149,9408924972110761762992),(151,6287809451553322430878972442255381),(152,11611185192),(153,101166680875141),(154,14056905429558061867081),(162,12349374612),(165,8191345273908451582099),(167,229),(168,1515685),(169,132503030833192),(173,11074052136),(174,86442881931259165720920081),(179,12416639129),(182,15385413275336714133572),(183,132506789404712),(184,3800421132487614603289),(185,77380144857964065150599365),(186,572004984183578641),(187,128108608430120),(188,1035923583015108649),(191,160531382312964),(192,1396163716931960863),(193,7969961814928219381907),(194,7969822190145161535621),(195,100616455266454),(196,101166076895385),(197,8301863581822666064008),(198,10537312390),(199,132503030603816),(202,693278461670276506360037498905),(204,1245208),(206,4169428065508529610774),(207,1032476148829575916463323627566),(210,4169419074803962888265),(211,15906668685),(212,70126220946838673564442760),(213,100617059360808),(214,127005338427432),(215,100616522227752),(216,127005875298344),(217,127004801294376),(218,1040449723772100743),(219,10331293683938851233812),(220,9408924968811823866001),(221,1148544913472348350),(222,9150666052579048063017),(223,132503030849576),(224,104465886814358),(226,12416639016),(227,1148550411634614462),(228,49183586034497284644842356419489480708),(230,1333091880732368901),(231,2951807851951399550984),(232,128104313167912),(233,1117016417478754461),(234,279807093602250689957939453977),(235,115457101710104355901259807),(236,6789194543930004275240),(237,1022632168001088806074351689766),(238,7564052365669305581715),(239,31133566489239492302782500),(240,1878056575655551012),(241,8560118009300698333224),(242,262470492148165809933201719345),(243,4649056922773548810270),(245,945824577910313309920028852240),(246,1711437684973281372),(247,7933005263191407755399),(248,32644797613767974040444964),(249,102266259734690),(251,9445818464106941382829),(256,1396146124343336982),(257,1148554259522642124),(258,1612345298225864751),(259,1753174),(261,7969822190145430036616),(262,1148544913673740489),(263,1153061708514517087),(264,1035927981732978822),(265,1585403414786572375),(267,68010268698601747599532177),(268,1144045712428351662),(269,16040190086),(270,123315119551120690450546719),(271,314470926228545320155580219438),(274,38387305910391853193478175),(275,631415314462674765064131125410),(276,948296226158170057770183180337),(280,4169450589554852831249),(282,4132548081012563050512),(283,9150598493086072553676),(290,136347965382711),(291,38387896287281850947977286),(292,68010268698601747129802897),(294,77077913344508114605703313),(295,4169419070954866417681),(297,871541827770138165210050314271),(298,328796860410282001),(300,1657386792527716400),(301,77379554458557166556225681),(302,3394583743570108399636),(303,3137823),(308,38387896201690913341390870),(309,74961333821383394848874628),(310,1117010915356762244),(317,1116994424628510761),(338,262474421489161483201370275844),(341,7932987261437885997188),(352,812187196989031197201966637124),(356,1026937276964864197),(357,436900846740611092),(358,1026937276696404100),(359,1026937276964839556),(367,4169464116847886041154),(369,572024230267830320),(393,549711271869839665271319838870),(403,15053020595190753755202),(405,9798992004),(409,9408924972660719100111),(410,8539156908491013206538200058896406),(418,15385048483766427336781),(421,6896281736338326593711902633959430),(429,77379554490088964775714969),(437,7933005284632488460420),(438,1878056576058302537),(439,968375087236694163),(440,34156213174254881670201392),(447,14647043593583743614985),(458,72845197002109746018394248),(475,72845344589573134576918664),(483,4685689184548448026632),(527,792313664997628419433094840351),(530,1117015865104719957),(537,1585320400450560031),(538,70126220870269782511984775),(542,1585320401255964703),(545,1585320400853246025),(550,1013422626637553797),(553,15385093519762700967956),(554,77380144799411771899355281),(556,1585320401457192977),(564,1531277205727518788),(567,77077913344508114605678737),(574,2150173131189928875084353894891550),(575,217710886469681),(581,26576543850),(596,871541827770201218354082496558),(605,1040449724912705683),(610,26297272838396777641328665),(618,247718872306884616),(619,4685720713594532995080),(638,8892371098751414640836),(641,504464188006580270),(643,77380144799410671112659097),(648,13134590742771008118852),(649,14021056782020677050441),(654,1657394489444892719),(663,4685896376522069377071),(674,465523892287816603229916375061740881362950),(675,1823994134176776196),(676,1013428127551529110),(682,15385039471619370197028),(683,72846340961481334457966769),(718,279245718563242001),(736,208914457788467),(738,18610672720312785016835334998820257801),(739,1787965337157812228),(740,4685864854623212527638),(741,26106216494),(745,1148550411634614491),(749,3547447),(751,26575978542),(752,1319590975911280644),(762,3449113),(764,3514649),(765,3547417),(767,3318043),(768,3383583),(774,12544240881519320178708),(775,1441221707330674705),(779,3449129),(781,1261030437330010129),(786,27112849454),(787,27448393774),(788,14942340130748496445506),(790,28412966823205623187103769),(791,574473095154568256077478568134),(801,8892371098750474723463),(807,3547457),(813,3911128625126249611310),(818,3481929),(820,14610298737421724516418),(821,136354073264332),(823,3481969),(827,1116993323170717828),(828,77380144848956864352297136),(829,69824827285535),(833,614081131044552416204174696464),(839,1013431426018943123),(841,3449175),(845,1657386792057905169),(849,122407650373614628820762655),(854,15237506057473788264470),(861,1657386792527863825),(865,3383655),(873,1148541614467260563),(876,9408956494009484419229),(883,14610298739071461736514),(884,32644723786275777511981076),(885,136343133036567),(888,1540281106178498585),(890,3394583752915957219336),(905,123705863905296),(910,119303454654488),(911,14093884496544566927454),(943,279253416688271382),(945,9150634525732254580777),(948,119307279974472),(949,119307280056392),(967,2892057),(968,136345280765975),(969,210015244501054),(971,1540282755446382614),(972,14942245541958624911366),(973,1720444882952806462),(974,3416421),(977,2629913),(979,3383639),(981,3383607),(984,3416445),(987,1261055728110739476),(988,32644723813294625893433412),(989,1265563178176782358),(990,1117003218775326857),(992,1860056471401062422),(996,3468379745755899019284),(998,3383679),(1000,12617964806318856790047),(1003,4501514520122826031152),(1006,108210962383546307593183300),(1009,12416393256),(1010,1085495069048692902),(1014,3416405),(1016,132506789404744),(1018,3514721),(1021,3514711),(1025,34156213174254881670037540),(1034,68010268680581851062206621),(1036,3911115110478942584878),(1038,1638472),(1040,228704928890960),(1043,8560262140434176327816),(1045,119310501748822),(1046,1261054626988498963),(1048,1116946039740997687),(1049,1148522920622260386),(1050,25703202864),(1053,250090185208498719256916205588),(1060,64987179116064012466552977),(1062,279249567927812104),(1064,175930383663135),(1065,3449161),(1066,3579091732649990455304),(1074,1117010917370028164),(1080,279249566853939220),(1090,1441221707330560031),(1092,77380144857964065150599372),(1095,193520556679241),(1096,990878240020201493),(1102,122060287959063),(1104,84633957858852359148658713),(1108,93695551328666361425813529),(1113,3210116313280386637844),(1115,3394583760612538630164),(1118,1396146123605008409),(1125,1711434936194211932),(1126,9445881505702342918306),(1128,945888953394594157173219557438),(1130,4685981960860659859504),(1131,210015244501047),(1132,1396149973036507155),(1134,108099036849946628),(1136,34156213174254881468710950),(1141,65289410679057909577621637),(1142,130857386434599),(1145,391830211555139588),(1149,255041945254959779763485745174),(1151,572017632124321840),(1159,72846082459336082153635976),(1164,210015244632126),(1165,210015244443679),(1167,93701196901639459355156502),(1170,27808430076882417189330964),(1171,16643514423),(1173,1531274456948449348),(1174,13208332683067693391913),(1177,279245718563225617),(1179,62870636594536924620849285),(1181,99135643833552435346219033),(1182,62871559003799854209179781),(1183,1585329197751640141),(1184,119996218156275477900419097),(1188,193520556744784),(1189,15385093519763506372644),(1191,1860056472475123774),(1194,1585320401323089951),(1196,2271892347914856037619194541916176),(1198,1040453574210543817),(1199,1153061708514517214),(1200,229254953082957),(1201,1711563578249191501),(1204,792366253861108985859055804441),(1209,1148550411634532553),(1216,1026937276494618756),(1217,1878056575655616589),(1218,175925082054687),(1228,222108462751785),(1229,1445725307562344510),(1231,1396163716931960851),(1234,72846304000439192561197192),(1237,2941239),(1238,1445685719036272648),(1243,9150157084788662091801),(1251,574473094970082798742581878982),(1253,3800308532600855928854),(1260,8191327264457543311495),(1262,4624924243810295344893577338617988),(1264,1117003217700716560),(1265,8117490718327281189009),(1266,11843233081519421972505),(1267,12987985061900918005828),(1268,175925014814737),(1272,1396146124410314777),(1274,1116922946707988488),(1278,1148538315999994054),(1282,224857712050225),(1292,1819630178432172073),(1295,2150158270771006118226982751887364),(1296,7969822190145161560199),(1298,1117002668414541833),(1310,15385093519763506372681),(1316,67),(1317,175925551824927),(1320,77380144799411771899830473),(1323,175925551816745),(1324,175930383654953),(1325,7674566190327676338225),(1328,175926021529617),(1329,9150490364358582894632),(1333,1441214006856851487),(1341,1261048029516054545),(1348,68010047175511386971357332),(1352,1148541614467506329),(1360,68010268698602296885616785),(1364,436900846740611094),(1368,1585320401322975249),(1370,72846340934452039239540872),(1371,1148541614467629206),(1373,8301940153461960220805),(1375,1153061707843379407),(1376,77380144799411770892746909),(1378,107),(1380,999917878962151625),(1387,12986944727638283509791),(1389,999917878961954963),(1390,32947139749155317058388014),(1394,13134568225872584286281),(1397,7969822190145161552008),(1400,2150173129678439523142843855552528),(1402,153933305790469),(1405,160531382312981),(1407,274848683283127074027672223748),(1410,208914457780309),(1421,4685936895723636596744),(1422,12544240880419607224340),(1426,13134536697925339521029),(1428,1657386792527724585),(1434,14647034586384019038212),(1446,72846304000435343800713412),(1448,77380144799411770624311449),(1449,12101455965657785245703),(1464,10810269459887294103618),(1470,13577312604388663361583),(1473,15089819494548301324294),(1480,163)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x7d60c78165121d 0x7ca0d4c3b90351 0xc4a0a9c153037e 0xf9439e876f0ed2) (w 0x2b5a0fcc3310652 0x121c11b41fb8712 0x79c3518624842b 0x2d402180b083cf)) (q (w 0x4fc087832a8087 0x5c19540b195d6 0x43c085832a802f 0x98c14c81788217) (w 0x1f419584bb06de 0x44c09e80890126 0x3260a480c880fb 0x384087c15b0289))) (q (q (w 0x50604381408293 0xa60f182110051 0x5e61f6836307d5 0x6b60b781ad0fc9) (w 0x862108c0670cf1 0x19c108855b037e 0x8463ce8ae4837f 0x14f42b1801f0ec5)) (q (w 0xea4007401f8752 0x6bc08b82648433 0x28141934117838a 0x12242db85ac846f) (w 0x8ee4f486248473 0x1442058c8eb0161 0x112c010423d8576 0x2445508165063e)))) (q (q (q (w 0x862038b910776 0x24622085970229 0x2c1412c80ad0aa5 0x112c113800e815b) (w 0x29442038b9108a2 0x82a08ac4890b6e 0x24c3f1820b82c6 0x209c0074227883a)) (q (w 0x24c20789fd00f6 0x136a120c2eb02ee 0x90e0b785370362 0x2ada133c16113c5) (w 0x223c129426f85e2 0x110c219862884a7 0x44c0e04271887a 0x2b0400f800e8383))) (q (q (w 0x16dc08a81650372 0x1ac2e2401f847e 0x9ce11b8a4a8373 0x51a13ac2eb1699) (w 0x1fd400240c18182 0x51e324864d0bea 0x2c72060c0c102bd 0x57e3f687cd0f36)) (q (w 0x9de38b86dd0d75 0x6da13cc1611091 0x191213ec2a10f46 0x14a410f40c5818a) (w 0xa16043826c843f 0x20ca0f9cb9103e5 0x2e44155428d9722 0xa4e5c888cc8523))))) (q (q (q (q (w 0x13a04acb910129 0x2e441b5404f9722 0xe65c88038852b 0x9a0a9cb9102a5) (w 0x8fc057402785d6 0x7e624781f8815f 0x8fe08080fd0b8d 0x11e0fc80470cd5)) (q (w 0x91a14fc54303e5 0x91e2c782dd08ea 0xa8e53d878f08b1 0x19ac0a6829f0b61) (w 0x266c15041bb8376 0xa3c23c858f045e 0x141c36c8b50853f 0x7dc14642a782c6))) (q (q (w 0xaa60d5826083ef 0x15342a7838114b5 0x153c1c282368557 0xecc10c42ad8a9a) (w 0xabe50f847c8433 0x137a005c00b0295 0xa72029c1b300a6 0xdbc06482630356)) (q (w 0x190c01380328297 0x1de03b832a8067 0x6ae03a88ed04ad 0xa20d9c7ab03b5) (w 0x11a014c32b010e 0xc7a023c40f05fa 0x2bfc2664087852a 0x47c2b78019099e)))) (q (q (q (w 0x1eac361861704a2 0x1914324810101fa 0xa1c52589cb109a 0x1d7a080c19b045e) (w 0xc9c0f28b830346 0x3cc143843d124a 0x47e24d894906be 0x17c43d582011031)) (q (w 0x140a3843d0542 0x25241af80f3050e 0xcaa002c88f0936 0x3740b08a21030a) (w 0x1e4042832a830b 0x29c060815c80f3 0x189432d821d0bfe 0x110422489e90c4e))) (q (q (w 0x298422d80c4810b 0x1a3c3968717095e 0x35c205816304f2 0x29e144810d0a92) (w 0x37409c800900ed 0x1de2db82a68013 0x102060c19b0365 0x14ac40c40c5847e)) (q (w 0x6ce22484410a5a 0x11240eb825f0109 0x3645318086810b 0x48426b408781ca) (w 0x249452580cd0372 0x48449240d98512 0x1f02072c7830e5a 0x64c2f8865b08f6)))))) (q (q (q (q (q (w 0x6e607984d701f2 0x22da005c00b0655 0x76e0d081210cb6 0x149c23980bf01a5) (w 0xb8c0c987c10f62 0x29ac3af86450c8e 0x8bc144858f01e6 0xe0421d87d681a7)) (q (w 0x11cc25a84b1017e 0x163c48c88d708b6 0x74c03140bf8512 0x18e0b1840b04b6) (w 0x298432287cd017d 0x102c0b180630e2e 0x2b1414480d30e46 0x1ca42a5859b0b76))) (q (q (w 0x492031c72d045e 0x1894090854700c2 0x68c3d585f511b2 0x1d7c32286490342) (w 0x22ca030c2330542 0xf2409081db05ba 0xa1409d40bf81f6 0x102c06e81630416)) (q (w 0x165c15640d38fc6 0xc8c19285230dbe 0x4840ed833504ba 0x22f44f881a10ae2) (w 0x11fa09dc0f3050e 0x20b407c8a4b06fe 0x18f43d585f90c8a 0x1e0c3c0872d0276)))) (q (q (q (w 0x64c23888188277 0x144c0c0879702f2 0x1fb43d887ab0f4e 0x4141e486150c26) (w 0x6864d68a6a82f3 0x6820cec89d0339 0x19bc05641a180de 0x1dca0d1c7ed0f62)) (q (w 0xa5401641e581aa 0x24c09e80d701c2 0x4f60a7840f00ce 0xa40f185571349) (w 0x444086826d02b6 0x1f8c049813d00ce 0x17c3964029881e 0x17e01881e50ef2))) (q (q (w 0x235c38485970421 0xb541af87b8821b 0xad425c85970cb6 0x4362c780b7021a) (w 0xff2088c5f312d1 0x9d427380270522 0x4f620383b905d6 0xce20584e70065)) (q (w 0x78e0a780310ef9 0x5e09f8023002d 0x17c011c0d30e51 0x1a0a09fc03101a7) (w 0x3a44e58221045a 0x1e043de832b0272 0xee401981ef014e 0x37401882890816))))) (q (q (q (q (w 0x85a019c05f02c6 0xc41df8267042a 0x18040ae40a781ba 0x191458d81930a06) (w 0x2984036825505c6 0x50c0538717045a 0x374018828902aa 0x1662036c05f02c6)) (q (w 0x88441a40a7826a 0x143428a855f03ae 0xac3b1851f014e 0x53c2c782890992) (w 0x1e0417883f68057 0x74c10a83a90056 0x102c036843b08a2 0xcc3b781e30b1e))) (q (q (w 0xc406a87730e52 0x2924018872d00be 0xc43c3402b827e 0x2a22015c02b0067) (w 0x59c394806d81ba 0x17c20587610226 0x6640158031014f 0x50c0ab402b840e)) (q (w 0x29440d3845b04d2 0x4641948451037e 0x101c06a858f0b36 0x53c033805f0772) (w 0x271c0ee83fc8233 0xbac0d484fd14c6 0xee404380d5004e 0x4d60a78067080e)))) (q (q (q (w 0x4e62cc851503ad 0x129c134814302a9 0x4fe02f845b094a 0x249409487a30109) (w 0x21607982891492 0x1e0c524812113e9 0x48402c80bc8243 0x4fc0108717010a)) (q (w 0x292439680f30232 0xee404382890f06 0x1e0405b8067080e 0x3543b98729026a) (w 0x4e2010c58f00be 0x176c0d987b10e22 0x163c45480df0c6e 0x49202cc2891492))) (q (q (w 0x9a42f881431122 0x25741aa845b0f82 0x13f4167862f00ae 0x1fc401382eb0352) (w 0x1cb407980590f02 0x101c17e87830b1e 0x1dcc39482890772 0x53c010805f01aa)) (q (w 0x36419a86488043 0x163c0f1810d016e 0xac07982891492 0x206432d892a804f) (w 0x260c1c381ff0fda 0x73c26b83c70be6 0x292438b8a2514f6 0xad439680f30f06))))))) (q (q (q (q (q (q (w 0x7aa02cc76f0ee6 0x4a4033c5f10f9a 0x552042c58f10e2 0x14e40f9800f029a) (w 0x69c04d855f0a76 0xefc0b781f5076e 0x21e0a78165031e 0x163c07c8067078d)) (q (w 0x14e42af406781e6 0x7d404381a703a6 0x214065806700ae 0x16405583bf031e) (w 0x1dcc013878102de 0x1dbc3c1805f01aa 0x3cc14481e30042 0x1ca40a7802b0e5a))) (q (q (w 0x3e40b685f2804f 0x1dcc15a81b900af 0x9ec03787831492 0x354091872d0496) (w 0x1dbc013802b03c6 0x860f1802b0042 0x9e3f689610695 0xcaa010c0310041)) (q (w 0x6340e288650296 0x1660c6810f022e 0x19e2cd81c5022e 0x12b421d802f0b31) (w 0x1ec43c9845b08e6 0xb8c32286470f9a 0x59438b822d14c2 0x17c20387650212)))) (q (q (q (w 0x74a017c28f0b1e 0x21602f84071592 0x11cc32d8add0b31 0x14ac3e687b10f26) (w 0xb8c3228647032e 0x1a41168a61109a 0x1d9404282490e2e 0x163c02f80d50ee6)) (q (w 0x10c0c64085851e 0x884075809d027e 0x214459285df0e2e 0x193c3ce8a5914c2) (w 0x129c2d087110e12 0xbc042845b042a 0x1dcc3b2858f051e 0x1e0425c805f01aa))) (q (q (w 0xbe02f83b9027a 0xc9c021c3871275 0x19240788b8310a6 0x1c5c530859d1266) (w 0x10ec220844908aa 0x10c01340858eca 0x191c32480f110a6 0x21e15a8a610b3a)) (q (w 0x82442980431031 0x95453088ff0c92 0x10e14781e3045a 0x6dc2f9815f0be1) (w 0x11ec15740ab8ede 0x16744998043019e 0xa3c015805f0926 0x2ac11182248087))))) (q (q (q (q (w 0x2ae147876504fa 0x253a05bc0eb0bbd 0x73c2f880db06c2 0x2f60f182b5025a) (w 0x2dc37382230a5d 0xa3c03780bd01d6 0x36c15781ce816f 0x2ac06780b708f6)) (q (w 0x124c22084490086 0xac037876500be 0x10e0f1876f056a 0x2664426820911fd) (w 0x3c407585470bbe 0x1f3446840ab851e 0x4b42f985f10fda 0x334067828f0156))) (q (q (w 0x191c52c40ab8dea 0x3c407580270bbe 0x17cc4b08958804f 0x11cc013812d039e) (w 0x21c06780ab08f6 0x124c14780430dea 0xac037876500be 0xbc0f1876f056a)) (q (w 0x78c06a877300ce 0x843b08ac50056 0x81c01887290e5a 0x6c0f040218066) (w 0x18343cb810311ba 0x89c3f68693103a 0x246c39487090e16 0x78c02f872d08f2)))) (q (q (q (w 0x1dcc01083c90e46 0x914010401b81aa 0xf244db40278ec2 0xae2c780d50ee6) (w 0x2c200dc0210036 0x59c3b7871d011e 0x5140bd81e10e46 0x1ca4389870901ba)) (q (w 0x124c0ba891b0e2e 0x1dcc0b381e300be 0x1cb4010872301aa 0x8200dc01b004e) (w 0x4b200dc01b0056 0x16c3cc40218f76 0x6a013c0210f92 0x18c3b9401b8062))) (q (q (w 0x292402f80d301aa 0x1d8439182070036 0x1c8c12580a68057 0xae018802b040e) (w 0x5c13680e10281 0xcd438540178306 0x1ca40b28108805f 0x6c2a585bb00be)) (q (w 0xbc48c40338b36 0x3cc428821f0456 0x2ec39682890036 0x183c38b80330ede) (w 0x1dcc00d877d0f06 0x7b2017c14f01aa 0x1f343d88919043e 0xbc00d86450c8e)))))) (q (q (q (q (q (w 0x1d8414480d50ee6 0xac524877d0f06 0x164394402b829e 0xbe2cd81c5022e) (w 0x19bc3b9851d0159 0x192c06a87ed0f62 0x8bc3b288850c8e 0x6c3be850f005e)) (q (w 0xac562872d029e 0xae01887770062 0xbe2e5860502fd 0xce02e87e30e45) (w 0x1d84396867b0055 0x20544ee40438062 0x53c4c04059829e 0x1c7c11488d480b7))) (q (q (w 0x163c3b2878308f2 0x1df401582470a1e 0x1dcc396814f0036 0x1724015405d81aa) (w 0x99407480d50ee6 0x7140d882610506 0x1cb4021805d0f02 0xac14f801a8087)) (q (w 0x6e018872d0086 0x9da015c2211495 0x143c06e81610142 0xa43c380b90e52) (w 0x20ac00b80d50ee6 0x5e3bb87230066 0x4dc1c0893704d9 0x1ca406e81610942)))) (q (q (q (w 0x2ac438b818f011a 0xad43c380e30d4e 0x3543b9808b088a 0xcc05c80170ede) (w 0x1de200bc7770e46 0x1ddc00b80238046 0x1fd408f40178e46 0x111431b863d12c2)) (q (w 0x11141438925025e 0xbf43c18a490e5a 0x5c3b080d50ee6 0x112c01240298172) (w 0x1c412480b300b2 0x278455d81650776 0x292c03082210e2e 0x1dcc3c18a49050e))) (q (q (w 0x101c24484c901aa 0x1e1c00b87610dd6 0x1e240148779022a 0x1702012c01b0eee) (w 0x1ec412489f10876 0x191432387170f56 0x1cb4143802500c2 0x122437587870a1e)) (q (w 0x29240148779022a 0x1dcc3bb87890f06 0x2e400b876101aa 0x802012c7290036) (w 0xa611a82051356 0x73c07283870cb5 0x1e0c03589e909aa 0x292c014828701e6))))) (q (q (q (q (w 0x1dcc15a87831492 0x943b780b901aa 0xa63b0801701e6 0x22f43ee857103b5) (w 0x1eac361885313e2 0x3cc01486450c92 0x1d843c184b91492 0x3543b982b5002e)) (q (w 0x1cb4012876f0172 0x5c26487610276 0x3543b980250ede 0x10943b940179492) (w 0x1ca2012c01701aa 0x1c8c0128029844e 0x1dcc3c88082804b 0x1d8400b80b901aa))) (q (q (w 0xa92012c0250ede 0x1fec57a882d0de2 0x18dc31e89610bf2 0x3ec05f8181098a) (w 0x1e0c5248043850e 0x1d8400b80d50ee6 0x5e39680250172 0x960e282990551)) (q (w 0x4c40ad886501d9 0x16600d8789038a 0x1ca402ec18d0289 0x1ddc08b805900bf) (w 0x1ca202cc017038a 0x19dc07681310312 0x52400d8789038a 0x18600b81c50e46)))) (q (q (q (w 0x99409881af00b9 0x5fa031c1c501da 0x200c16e82bd16e2 0xb7c36d86ad06e2) (w 0x1124220850f0122 0xbc3378b7c80cf 0x49c37486890032 0x1e1c287806707b6)) (q (w 0x764065822102a6 0xa5c1468131028a 0x7140d7807f04c2 0x1841e487650f06) (w 0x1df402c80830ede 0x5c3c480d50ee6 0x7ca00cc14f0036 0x31c098828d0502))) (q (q (w 0x18c00c832b00ba 0x1e2439680f5004a 0x1640308017038a 0x17a00cc7290036) (w 0x71400c800702b6 0x3240f94007802e 0x9b41958131035a 0x1e240068149028a)) (q (w 0x1c8c06e80330eee 0x1ca400387810036 0x34451e8820801b 0x3fc3c383970efa) (w 0x1e0400682410ede 0x1c8c3c48777000e 0x8c06a814f0036 0x12a2006c7770e46)))))))) (q (q (q (q (q (q (q (w 0x17ec32686b113d2 0x29ec230846b0bf2 0x8d200bc0f30546 0x1ac452585db0402) (w 0x3cc0028147002e 0x29244b9876f0e5a 0x3fc2a587610f06 0x1de406a80d1001a)) (q (w 0x1ddc00387810006 0x1a9a001c01b0f12 0x232a002c93f12c2 0x191c3d587b1123e) (w 0x118423582730c8a 0x143c079803f08b6 0x16fc002872d088a 0x1d843be87831492))) (q (q (w 0x1e1c24980ff0f12 0x6c00680d50006 0x19841604005829e 0xad41918961071e) (w 0x196c07b8236802f 0x3341bf40198456 0xe1407781cf08a6 0x177c32e80170032)) (q (w 0x143c525822b0c4e 0x178200bc0f3056a 0x33c0668afb0076 0x114c0f085f5117a) (w 0x191432386490f56 0x8343b7872d002e 0x35407f80050ef2 0x1e243be87831492)))) (q (q (q (w 0x1ddc00387810ec2 0x53c0018787001a 0x20c407f40038036 0x16001876101aa) (w 0x5cc02a80931569 0x16dc2e982190666 0x1e243c0816f0a6e 0xf9400380050ef2)) (q (w 0x6c0a787230006 0x140148778801b 0x12c10d40178e46 0x138200cc51f0556) (w 0x6426c814503a2 0x62c39687d105a2 0x3740b18717011a 0x1a4436e87290d36))) (q (q (w 0x1de43b087810002 0x143c3918033000a 0x1dbc00680030f0e 0x35407f877d002e) (w 0x2792006c14f000e 0x22242d4803508b6 0x16dc2e98219124e 0x1e243c0816f0a6e)) (q (w 0x1d8400680050ef2 0x6c0a78003000e 0x25843788544802f 0x191c01b87a700ea) (w 0x6607d83c90c8a 0xc6c21a82e90015 0x2d404e805b0406 0x27841dd81651576))))) (q (q (q (q (w 0x292c11082330e2e 0x1e0c3b781770032 0x143bc87810f12 0x1c06a80ff0e52) (w 0x5c3c380030efa 0x1d843968287001a 0x17ca005c01b029e 0x122a011c7b708a6)) (q (w 0x9fc0e7829b06fe 0x80c25781bb0702 0x5640aa809b013a 0x59401180cb019a) (w 0x93c213843b0e2e 0x2c17e82b5034a 0x1e043c487831492 0xf241f280050ef2))) (q (q (w 0x3439480fb0246 0x1c06a80ff0ec2 0x5c3c380030efa 0x42a001c01b029e) (w 0x17a002c1c50292 0x1e241468131022e 0x7143c081b104c2 0x93c38b400b8036)) (q (w 0x7640bb81070ede 0x514073804500a6 0x1c8c12187870efa 0x1400580d501fe) (w 0x9843c4828d0262 0x7143c081b104ca 0x53c00d80070006 0x35407f40038062)))) (q (q (q (w 0x1e52b8002800b 0x1e04396820f0c59 0x6aa005c00302e2 0x1943bc400d8f56) (w 0x2bc200bc003029e 0x143c12c855312c6 0x9600d87888047 0x5841de893d04d9)) (q (w 0x2984110871704f2 0xc06e82871496 0x72425f83de8053 0x3f42b885c111ba) (w 0x95c1288b25007a 0x1fb43ce87b10c2e 0x191c32487ab0182 0xa1c39480290c8a))) (q (q (w 0x11140cd84b90f06 0x143be876f0e46 0x1e04396814f0006 0x943b7876112e6) (w 0xbe06286688053 0x252c0fd8b0502fa 0x1eac14384450a1e 0x1fd432387b10c8a)) (q (w 0xc1178a4b0c9a 0x27f40078339000a 0x4043c082eb00f6 0x1d843b2877d0f06) (w 0x1ddc3b787230ed2 0x1cb40a780030f0e 0x5c01287770052 0x1d843bc88310ef2)))))) (q (q (q (q (q (w 0xdb4353400f800a 0x1400382531032 0x1cc0e18854800f 0x292c003846b0706) (w 0x14001801d056a 0x5f44f3802e800f 0x155442987f508d2 0x192432687ab0fda)) (q (w 0x7400386450c8e 0x1d943c1828701a2 0x14001877d056a 0x1d84396814f01aa) (w 0x6f2003c00f0ef2 0xb404f83b1015e 0x9ac3de81b502d6 0x25406b804d0656))) (q (q (w 0x11c0fc80dd01c2 0x44c01c807d04ca 0x5c391876902ce 0x943b780070eee) (w 0x3e06a814f0006 0x23cc00284671551 0x1a9c3f68015057a 0x1cb423389550596)) (q (w 0x53c00284450efa 0xa007c779001e 0x191c35382711432 0x1d943c1844502da) (w 0x59c3bc877d056a 0x1c8c0e082830e5a 0x53c0028777002e 0x84a003c00f000e)))) (q (q (q (w 0x5422287ed0d4e 0x3c3be82b5000e 0x1e0a780050ef2 0x672007c1150e51) (w 0x1e1c2038489050e 0x1e043968003001e 0x1c3b0876f041a 0x1e4057400f804a)) (q (w 0x4c0b480a90132 0x13c2db805103d2 0xcac54883b9022a 0x9424489d915b6) (w 0x292009c007080e 0x19bc11e8b0505be 0x191c325879d0f62 0x1400184b90a1e))) (q (q (w 0x17cc0d185f6802b 0x541508985032a 0x8bc3b287830f02 0x1e1c3be850f0e5a) (w 0xc0028a910e46 0x3c009820d029e 0x3e012876f000e 0x4aa009c0770e51)) (q (w 0x10c3c080190056 0x1dbc3b2877d0f06 0x249c396814f000a 0x1ddc3b780130e46) (w 0x19bc12c40138ec2 0x191c3258193033e 0x143c11782a10ebe 0xa1c0828003000a))))) (q (q (q (q (w 0x1ddc3b2877d0f06 0x560a787870ec2 0x267c0e58b351259 0x177c31b86150d8a) (w 0x148c0f8817d033e 0x12e40cd88e10a4a 0x8bc00280030a1e 0x5439640178006)) (q (w 0x80c25a40138026 0x2062008c1650022 0xa2c23b8471068a 0x186c2ce80210be6) (w 0x1407a83c900d2 0xc5419940158006 0x11bc14981d3072a 0xee42db801102ca))) (q (q (w 0x27408d4019829e 0x116c10184a30f92 0x1c5c0b280110032 0x1d943be8783002a) (w 0x1cb407a85b70772 0x1403b87230eee 0x139c0fb4015829e 0x16dc1dc81c70a6e)) (q (w 0x1e0400a87288033 0x1c3b780130032 0x42a00ac025001e 0x59c105806d0112) (w 0x79a00cc4930ed6 0x842f9828b12c2 0x3d4034861b0b3a 0x6e001801b000a)))) (q (q (q (w 0x1ec433786f10045 0x191c32587a70f3a 0x11dc0cf401d8c8a 0x65431285f3004e) (w 0x6c00e82a1130a 0x1407a822f0496 0x64391872d0006 0x124c3b2877d0f06)) (q (w 0x1e1c00987770ede 0x3c00a8729029e 0x12d2007c007004a 0x102c0b1835b0432) (w 0xa1c04280568027 0x1bc3be82b50f06 0x1cb40a78003000a 0x3c009872304f6))) (q (q (w 0x1d8400385b70912 0x4e3948003004a 0x1df43c18085010d 0x560a78003000a) (w 0x7c024826f03a5 0x1c5c0658165049a 0xa0c04280150dea 0x1bc394872d0472)) (q (w 0x4c548804f0e46 0x3c15a87830b6e 0x9400384890efa 0x4e0a780050006) (w 0xb2413681510101 0x102c0c280710012 0x53c0b284890da6 0x684391400981aa))))))) (q (q (q (q (q (w 0xa1c08e87170012 0xc3c382fd0efa 0x3c3b0872d029e 0x260128013000e) (w 0x30c2fa89410dcd 0xc00286470c92 0x26140cf8110802b 0x14001822f002a)) (q (w 0x1c8c0ea83850e5a 0x143c0048a91002b 0xad400387650f06 0x4c3c3877d001e) (w 0x53c0028003004a 0x3432240098e52 0x56455f81d2801b 0xa841108561034e))) (q (q (w 0x3740b185b7001a 0x1e042e982190a6e 0xf24143810511f6 0xc0a787610eee) (w 0x94004800f000a 0x1c8a006c72d000e 0x1c2db800d0016 0x1d8400780090eee)) (q (w 0x734020400b804a 0x1b9436e85db08a6 0xc287822f1652 0x9fc0dd400d800a) (w 0x5540fe809b03e6 0x1e0c313815904ce 0x99c101401381ba 0x341c283270026)))) (q (q (q (w 0x10ec143810502f2 0xf240d284410892 0x1df43b280170f02 0x1406e81650f06) (w 0x1c5c396814f0006 0x1df415a850f0462 0x53c00180050eee 0x1bc04b883a801b)) (q (w 0x1124220800d0e46 0x2c3c3850f034a 0x1c3b287830ec2 0xf24012877d056a) (w 0x1400780090eee 0x77a005c14f0006 0x5ec0c387810322 0x4cc0c4867712be))) (q (q (w 0x140b3877d0526 0x28c076400d829e 0x113422882cd0cee 0x59c00682030766) (w 0x53c06a85b705fa 0x1c5c3cc823a801b 0x1934008860d16a6 0x17e41c087ed0cca)) (q (w 0x22840e785f30bee 0x1c8c213806f01ea 0x1e0c2db872d001a 0x1df415a82fd0eca) (w 0xc06a80050eee 0x3bc20f400d829e 0x59c000872d0c8e 0x8bc15a87650f06))))) (q (q (w 0x14001877d0a1e 0x11242208015029e 0x343c3850f034a 0x1c3b287830016) (w 0xf24012877d056a 0xc00780090eee 0xc4394814f000a 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h28 h30 h32 h44 h52 h58 h59 h62 h64 h79 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have u96 := (R u32 Z1606 32)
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
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1131 21),Z2250,Z3460⟩,⟨Z178,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2408,Z3696⟩,⟨Z529,Z1825,(R u37 (R u21 Z2710 21) 37),Z3878⟩,⟨(R (R Z908 u22 22) u26 26),Z2011,(R u122 Z3091 122),(R Z4151 u60 60)⟩⟩,⟨⟨(R u65 Z62 65),Z1182,Z2269,Z3521⟩,⟨Z291,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3754⟩,⟨(R Z564 u79 79),Z1870,Z2811,Z3931⟩,⟨Z954,Z2034,(R (R Z3234 u59 59) u64 64),Z954⟩⟩,⟨⟨Z113,Z1227,(R u62 Z2335 62),Z3610⟩,⟨(R u1 Z417 1),Z1735,(R (R Z2562 u52 52) u58 58),Z3783⟩,⟨Z617,(R u37 Z1910 37),Z2849,(R Z4031 u60 60)⟩,⟨Z992,Z2058,Z3317,Z992⟩⟩,⟨⟨Z152,(R (R Z1389 u89 89) u123 123),Z2386,Z3653⟩,⟨Z499,Z1787,(R (R Z2646 u113 113) u123 123),Z3829⟩,⟨Z814,(R u37 Z1961 37),Z2909,(R Z4062 u60 60)⟩,⟨Z1040,(R (R Z2143 u44 44) u58 58),Z3351,Z1040⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1142 21),Z2255,Z3495⟩,⟨Z182,(R u32 Z1560 32),Z2414,Z3712⟩,⟨Z538,(R (R Z1842 u44 44) u52 52),(R u101 (R u85 Z2736 85) 101),Z3882⟩,⟨Z924,Z2019,Z3097,(R Z4166 u60 60)⟩⟩,⟨⟨(R u65 Z66 65),(R u32 Z1190 32),Z2276,Z3540⟩,⟨(R (R Z352 u69 69) u79 79),(R u37 (R u1 Z1678 1) 37),Z2472,Z3760⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u101 Z1889 101),Z2815,(R (R Z3958 u14 14) u60 60)⟩,⟨Z962,Z2045,(R (R Z3258 u123 123) u125 125),Z962⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1335 u89 89) u94 94),(R u62 Z2346 62),Z3616⟩,⟨(R (R Z455 u89 89) u105 105),Z1759,Z2594,Z3789⟩,⟨Z650,(R u101 Z1932 101),Z2858,(R Z4038 u26 26)⟩,⟨(R (R Z1013 u28 28) u52 52),(R u57 Z2067 57),Z3322,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨Z158,Z1423,Z2390,Z3660⟩,⟨Z512,Z1797,Z2680,Z3835⟩,⟨(R (R Z824 u79 79) u96 96),(R u37 Z1972 37),(R u57 Z2924 57),Z4104⟩,⟨(R u85 Z1060 85),(R (R Z2191 u44 44) u59 59),Z3412,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1156 85),Z2259,Z3506⟩,⟨Z186,Z1571,(R Z2432 u79 79),Z3718⟩,⟨Z547,Z1850,Z2765,Z3886⟩,⟨Z936,Z2024,(R u62 (R u57 Z3111 57) 62),Z936⟩⟩,⟨⟨Z87,Z1201,Z2299,Z3557⟩,⟨Z403,Z1723,Z2484,Z3764⟩,⟨Z597,(R u101 Z1895 101),Z2829,(R Z3984 u26 26)⟩,⟨Z971,Z2050,(R (R Z3263 u123 123) u125 125),Z971⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1363 u28 28) u59 59),Z2370,Z3620⟩,⟨(R (R Z480 u14 14) u26 26),Z1765,(R Z2620 u59 59),Z3813⟩,⟨(R Z718 u94 94),(R u101 Z1936 101),(R (R Z2884 u52 52) u64 64),(R Z4042 u26 26)⟩,⟨Z1019,(R u57 Z2080 57),Z3328,Z1019⟩⟩,⟨⟨Z162,Z1434,Z2395,Z3666⟩,⟨Z517,Z1808,Z2687,Z3861⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1986 101),(R u57 Z2928 57),Z4114⟩,⟨(R u85 Z1073 85),Z2201,Z3432,(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1167 85),Z2265,Z3512⟩,⟨Z285,Z1597,(R (R Z2457 u16 16) u44 44),Z3724⟩,⟨(R Z559 u79 79),Z1866,Z2792,(R Z3923 u26 26)⟩,⟨Z944,Z2029,(R (R u62 (R Z3179 u58 58) 62) u64 64),Z944⟩⟩,⟨⟨(R u1 Z92 1),Z1215,(R (R Z2325 u105 105) u125 125),Z3575⟩,⟨(R u1 Z408 1),Z1728,(R u57 Z2490 57),Z3776⟩,⟨Z613,Z1905,Z2838,Z4008⟩,⟨Z985,Z2054,Z3307,Z985⟩⟩,⟨⟨Z146,(R Z1367 u59 59),(R Z2381 u126 126),Z3642⟩,⟨Z491,Z1774,(R (R Z2641 u113 113) u123 123),Z3825⟩,⟨(R Z723 u94 94),(R u101 Z1941 101),Z2905,(R Z4046 u26 26)⟩,⟨Z1036,(R (R Z2138 u44 44) u58 58),Z3337,Z1036⟩⟩,⟨⟨Z174,(R Z1441 u96 96),Z2401,Z3680⟩,⟨Z521,Z1814,Z2693,Z3874⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1997 101),(R u122 (R u121 Z2976 121) 122),(R Z4138 u60 60)⟩,⟨(R u85 Z1109 85),(R Z2218 u105 105),Z3437,(R u85 Z1109 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1132 21),Z2252,Z3467⟩,⟨Z179,Z1553,Z2409,Z3707⟩,⟨Z530,(R (R Z1839 u44 44) u52 52),(R u37 (R u21 Z2716 21) 37),Z3879⟩,⟨Z920,Z2016,(R u122 Z3093 122),(R Z4156 u60 60)⟩⟩,⟨⟨(R u65 Z63 65),(R u32 Z1187 32),Z2271,Z3522⟩,⟨Z293,(R u37 (R u1 Z1666 1) 37),Z2462,Z3756⟩,⟨Z565,(R u37 Z1873 37),Z2812,(R Z3937 u60 60)⟩,⟨Z956,Z2035,(R (R Z3236 u59 59) u64 64),Z956⟩⟩,⟨⟨(R u65 Z115 65),(R u57 Z1251 57),Z2340,Z3613⟩,⟨(R u1 Z420 1),Z1751,(R (R Z2563 u52 52) u58 58),Z3784⟩,⟨Z618,(R u37 Z1911 37),Z2850,(R Z4034 u26 26)⟩,⟨Z1001,Z2059,Z3318,Z1001⟩⟩,⟨⟨Z155,(R (R Z1390 u89 89) u123 123),Z2387,Z3654⟩,⟨Z501,Z1788,Z2675,Z3830⟩,⟨Z816,(R u37 Z1969 37),Z2910,Z4091⟩,⟨Z1041,(R Z2165 u105 105),Z3352,Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1143 21),Z2256,Z3496⟩,⟨Z183,(R u32 Z1561 32),Z2416,Z3713⟩,⟨Z541,(R (R Z1843 u44 44) u52 52),(R u101 (R u85 Z2742 85) 101),Z3883⟩,⟨Z926,Z2021,Z3098,Z926⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1191 32),(R u37 Z2278 37),Z3545⟩,⟨Z353,(R u101 (R u65 Z1692 65) 101),Z2475,Z3761⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1890 101),Z2823,(R (R Z3964 u26 26) u79 79)⟩,⟨Z967,Z2046,(R (R Z3259 u123 123) u125 125),Z967⟩⟩,⟨⟨(R u65 Z125 65),Z1341,Z2359,Z3617⟩,⟨Z459,Z1761,(R (R Z2615 u52 52) u59 59),Z3791⟩,⟨Z651,(R u101 Z1933 101),Z2859,(R Z4039 u26 26)⟩,⟨(R (R Z1014 u28 28) u52 52),(R u57 Z2070 57),Z3323,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨Z159,Z1424,Z2391,Z3661⟩,⟨Z513,Z1799,Z2681,Z3837⟩,⟨(R (R Z827 u79 79) u96 96),(R u37 Z1974 37),(R u57 Z2925 57),Z4105⟩,⟨(R u85 Z1062 85),(R (R Z2193 u44 44) u59 59),Z3415,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1157 85),Z2262,Z3508⟩,⟨Z187,Z1572,Z2435,Z3719⟩,⟨Z548,Z1851,(R u62 Z2767 62),(R Z3896 u14 14)⟩,⟨Z941,Z2025,(R u57 Z3117 57),Z941⟩⟩,⟨⟨Z88,(R u32 Z1202 32),(R u101 Z2304 101),Z3560⟩,⟨Z404,Z1724,Z2485,Z3769⟩,⟨Z603,(R u101 Z1896 101),Z2830,Z3986⟩,⟨Z972,Z2051,Z3295,Z972⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1364 u28 28) u59 59),(R Z2376 u126 126),Z3635⟩,⟨(R (R Z484 u14 14) u26 26),Z1770,Z2626,Z3820⟩,⟨Z719,(R u101 Z1937 101),(R (R Z2885 u52 52) u64 64),(R Z4043 u26 26)⟩,⟨Z1020,(R u57 Z2083 57),Z3331,Z1020⟩⟩,⟨⟨Z163,Z1435,Z2398,Z3668⟩,⟨Z518,Z1811,Z2690,Z3866⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1987 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4121 u60 60)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2203,Z3433,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1168 85),Z2266,Z3514⟩,⟨Z287,(R (R Z1600 u79 79) u96 96),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3735⟩,⟨(R Z560 u79 79),Z1867,Z2795,Z3924⟩,⟨Z945,Z2030,Z3211,Z945⟩⟩,⟨⟨(R u1 Z102 1),Z1220,Z2329,Z3577⟩,⟨(R u1 Z411 1),Z1729,Z2511,Z3778⟩,⟨Z614,(R u37 Z1906 37),Z2839,(R Z4011 u60 60)⟩,⟨Z988,Z2055,(R (R Z3312 u96 96) u126 126),Z988⟩⟩,⟨⟨Z149,Z1372,Z2382,Z3645⟩,⟨Z496,Z1775,(R (R Z2642 u113 113) u123 123),Z3826⟩,⟨(R Z747 u16 16),Z1957,Z2906,(R (R Z4047 u26 26) u60 60)⟩,⟨Z1037,(R (R Z2140 u44 44) u58 58),Z3339,Z1037⟩⟩,⟨⟨Z175,(R Z1445 u96 96),Z2402,Z3684⟩,⟨Z522,Z1817,Z2695,Z3875⟩,⟨Z883,(R u101 Z1998 101),(R u122 (R u121 Z2981 121) 122),Z4142⟩,⟨(R u85 Z1112 85),(R (R Z2219 u105 105) u123 123),Z3439,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1133 21),Z2253,Z3488⟩,⟨Z180,(R u32 Z1558 32),Z2411,Z3708⟩,⟨Z531,(R Z1840 u44 44),(R u37 (R u21 Z2719 21) 37),Z3880⟩,⟨Z921,Z2017,(R u122 Z3094 122),(R Z4157 u60 60)⟩⟩,⟨⟨(R u65 Z64 65),Z1188,Z2272,Z3524⟩,⟨Z308,(R u37 (R u1 Z1672 1) 37),Z2464,Z3758⟩,⟨(R (R Z586 u16 16) u28 28),(R u37 Z1879 37),Z2813,(R (R Z3944 u14 14) u26 26)⟩,⟨Z957,Z2042,Z3247,Z957⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1256 u26 26) u29 29),(R u62 Z2341 62),Z3614⟩,⟨(R u65 Z434 65),Z1753,(R (R Z2565 u52 52) u58 58),Z3786⟩,⟨(R (R (R Z639 u5 5) u14 14) u29 29),(R u37 Z1913 37),Z2855,(R Z4036 u26 26)⟩,⟨(R Z1010 u28 28),Z2060,Z3319,(R Z1010 u28 28)⟩⟩,⟨⟨Z156,(R (R Z1391 u89 89) u123 123),Z2388,Z3656⟩,⟨Z502,Z1791,Z2678,Z3832⟩,⟨Z818,(R u37 Z1970 37),Z2911,(R Z4097 u60 60)⟩,⟨(R u21 Z1052 21),Z2170,Z3359,(R u21 Z1052 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1144 21),Z2257,Z3501⟩,⟨Z184,(R u32 Z1562 32),Z2420,Z3715⟩,⟨Z542,(R (R Z1844 u44 44) u52 52),Z2753,Z3884⟩,⟨Z931,Z2022,(R Z3103 u123 123),Z931⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1199 32),(R u37 Z2287 37),Z3546⟩,⟨Z372,(R u101 (R u65 Z1698 65) 101),Z2482,Z3762⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u101 Z1891 101),Z2824,(R (R Z3978 u60 60) u79 79)⟩,⟨Z969,Z2048,(R (R Z3260 u123 123) u125 125),Z969⟩⟩,⟨⟨(R u65 Z126 65),Z1353,Z2362,Z3618⟩,⟨Z463,Z1762,(R (R Z2616 u52 52) u59 59),Z3792⟩,⟨Z654,(R u101 Z1934 101),(R (R Z2880 u52 52) u64 64),(R Z4040 u26 26)⟩,⟨(R (R Z1015 u28 28) u52 52),(R u57 Z2074 57),Z3325,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨Z160,Z1429,Z2392,Z3663⟩,⟨Z515,Z1800,Z2682,Z3840⟩,⟨(R (R Z828 u79 79) u96 96),Z1983,(R u57 Z2926 57),Z4108⟩,⟨(R u85 Z1066 85),(R (R Z2194 u44 44) u59 59),Z3417,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1159 85),Z2263,Z3509⟩,⟨(R (R (R Z268 u5 5) u14 14) u22 22),(R Z1579 u29 29),Z2437,Z3721⟩,⟨Z554,Z1864,(R u62 Z2770 62),(R Z3901 u26 26)⟩,⟨Z942,Z2026,(R u62 (R u30 Z3168 30) 62),Z942⟩⟩,⟨⟨(R u1 Z90 1),(R Z1205 u22 22),(R u101 Z2311 101),Z3572⟩,⟨Z405,Z1726,Z2486,Z3774⟩,⟨Z608,(R u101 Z1898 101),Z2832,Z3989⟩,⟨Z982,Z2052,Z3296,Z982⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1365 u28 28) u59 59),(R Z2378 u126 126),Z3639⟩,⟨Z486,Z1771,Z2630,Z3823⟩,⟨(R Z720 u94 94),(R u101 Z1938 101),Z2891,(R Z4044 u26 26)⟩,⟨Z1023,Z2117,Z3333,Z1023⟩⟩,⟨⟨Z164,Z1436,Z2399,Z3670⟩,⟨Z519,Z1812,Z2691,Z3868⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1995 101),(R u122 (R u121 Z2974 121) 122),Z4123⟩,⟨(R u85 Z1103 85),Z2214,Z3434,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1170 85),Z2267,Z3515⟩,⟨Z288,(R (R Z1603 u79 79) u96 96),(R (R Z2459 u16 16) u64 64),Z3737⟩,⟨(R Z561 u79 79),Z1868,(R Z2804 u126 126),Z3928⟩,⟨Z946,Z2031,(R (R Z3232 u59 59) u64 64),Z946⟩⟩,⟨⟨(R u1 Z103 1),Z1221,Z2330,Z3578⟩,⟨(R u1 Z414 1),Z1732,Z2541,Z3780⟩,⟨Z615,(R u37 Z1907 37),Z2840,(R Z4012 u60 60)⟩,⟨Z989,Z2056,(R (R Z3314 u96 96) u126 126),Z989⟩⟩,⟨⟨Z150,Z1373,Z2383,Z3651⟩,⟨Z497,Z1782,(R Z2643 u113 113),Z3827⟩,⟨(R Z748 u16 16),(R u37 Z1959 37),Z2907,(R Z4049 u26 26)⟩,⟨Z1038,(R (R Z2141 u44 44) u58 58),Z3340,Z1038⟩⟩,⟨⟨Z176,(R Z1446 u96 96),Z2404,Z3689⟩,⟨Z524,Z1818,Z2696,Z3876⟩,⟨Z899,(R u101 Z1999 101),(R u122 (R u121 Z2982 121) 122),(R Z4145 u60 60)⟩,⟨Z1129,(R (R Z2220 u105 105) u123 123),Z3445,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1140 21),Z2254,Z3491⟩,⟨Z181,(R u32 Z1559 32),Z2413,Z3710⟩,⟨Z532,(R Z1841 u52 52),(R u37 (R u21 Z2720 21) 37),Z3881⟩,⟨Z923,Z2018,Z3096,(R Z4162 u60 60)⟩⟩,⟨⟨(R u65 Z65 65),Z1189,Z2273,Z3525⟩,⟨Z309,(R u37 (R u1 Z1677 1) 37),Z2471,Z3759⟩,⟨(R (R Z587 u16 16) u44 44),(R u37 (R Z1888 u5 5) 37),Z2814,(R Z3950 u14 14)⟩,⟨Z959,Z2043,Z3257,Z959⟩⟩,⟨⟨(R u65 Z117 65),(R u122 Z1329 122),(R u62 Z2343 62),Z3615⟩,⟨(R u65 Z443 65),Z1754,(R (R Z2567 u52 52) u58 58),Z3787⟩,⟨(R (R (R Z643 u5 5) u14 14) u29 29),Z1931,Z2856,(R Z4037 u26 26)⟩,⟨(R (R Z1011 u28 28) u52 52),Z2061,Z3321,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨Z157,Z1422,Z2389,Z3658⟩,⟨Z510,Z1796,Z2679,Z3833⟩,⟨Z821,(R u37 Z1971 37),(R u57 Z2923 57),(R Z4098 u60 60)⟩,⟨(R (R (R u21 (R Z1059 u5 5) 21) u22 22) u29 29),Z2188,Z3378,(R (R (R u21 (R Z1059 u5 5) 21) u22 22) u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1154,Z2258,Z3505⟩,⟨Z185,(R u32 Z1563 32),Z2425,Z3716⟩,⟨Z546,Z1849,(R u62 Z2764 62),Z3885⟩,⟨Z934,Z2023,(R u62 (R u57 Z3106 57) 62),Z934⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1200 32),(R u37 Z2290 37),Z3547⟩,⟨Z402,Z1712,Z2483,Z3763⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u101 Z1894 101),Z2826,(R Z3983 u26 26)⟩,⟨Z970,Z2049,(R Z3261 u125 125),Z970⟩⟩,⟨⟨(R u65 Z127 65),(R Z1362 u28 28),Z2368,Z3619⟩,⟨Z474,Z1763,(R (R Z2618 u52 52) u59 59),Z3810⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1935 101),(R (R Z2881 u52 52) u64 64),(R Z4041 u26 26)⟩,⟨Z1016,(R u57 Z2076 57),Z3327,Z1016⟩⟩,⟨⟨Z161,Z1430,Z2394,Z3665⟩,⟨Z516,Z1801,Z2683,Z3854⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1985 101),(R u57 Z2927 57),(R Z4111 u60 60)⟩,⟨(R u85 Z1068 85),(R (R Z2195 u44 44) u59 59),Z3427,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1166 85),Z2264,Z3510⟩,⟨Z284,Z1592,(R (R Z2456 u44 44) u64 64),Z3722⟩,⟨Z558,Z1865,(R Z2776 u22 22),(R Z3915 u60 60)⟩,⟨Z943,Z2028,(R u62 (R u30 Z3178 30) 62),Z943⟩⟩,⟨⟨(R u1 Z91 1),Z1214,(R u101 Z2317 101),Z3574⟩,⟨Z406,Z1727,Z2487,Z3775⟩,⟨Z612,(R u101 (R Z1904 u69 69) 101),Z2837,Z3992⟩,⟨Z983,Z2053,Z3298,Z983⟩⟩,⟨⟨Z141,(R (R Z1366 u28 28) u59 59),(R Z2380 u126 126),Z3641⟩,⟨Z488,Z1773,Z2639,Z3824⟩,⟨(R Z722 u94 94),(R u101 Z1939 101),Z2895,(R Z4045 u26 26)⟩,⟨Z1032,Z2135,Z3335,Z1032⟩⟩,⟨⟨Z172,Z1440,Z2400,Z3675⟩,⟨Z520,Z1813,Z2692,Z3873⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1996 101),(R u122 (R u121 Z2975 121) 122),(R Z4130 u60 60)⟩,⟨(R u85 Z1106 85),(R (R Z2217 u105 105) u123 123),Z3436,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1171 85),Z2268,Z3517⟩,⟨Z289,(R u32 (R u30 Z1608 30) 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3752⟩,⟨(R Z563 u79 79),Z1869,Z2806,Z3929⟩,⟨Z953,Z2033,(R (R Z3233 u59 59) u64 64),Z953⟩⟩,⟨⟨(R u1 Z104 1),Z1224,(R u62 Z2332 62),Z3579⟩,⟨(R u1 Z415 1),Z1734,Z2560,Z3782⟩,⟨Z616,(R u37 Z1908 37),Z2841,(R Z4017 u26 26)⟩,⟨Z990,Z2057,(R (R Z3316 u96 96) u126 126),Z990⟩⟩,⟨⟨Z151,Z1384,Z2385,Z3652⟩,⟨Z498,Z1785,(R (R Z2644 u113 113) u123 123),Z3828⟩,⟨(R Z749 u16 16),(R u37 Z1960 37),Z2908,Z4054⟩,⟨Z1039,(R Z2142 u58 58),Z3341,Z1039⟩⟩,⟨⟨Z177,(R u85 Z1487 85),Z2406,Z3694⟩,⟨Z528,Z1822,Z2697,Z3877⟩,⟨(R (R Z904 u22 22) u26 26),(R u101 Z2000 101),(R u122 Z3090 122),Z4148⟩,⟨(R u21 Z1130 21),(R (R Z2222 u105 105) u123 123),Z3447,(R u21 Z1130 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
