import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2301302 : Store4 := (node (node (node (node (node (lf 57349) (lf 1450033) (lf 140752589668512) (lf 123155772080156)) (node (lf 1216014783430647814) (lf 12953575611) (lf 140203907735759) (lf 1216014783430647814)) (node (lf 10330428900450345598996) (lf 12101532530700077023240) (lf 141304224686305) (lf 10330428900450345598996)) (node (lf 106113677893777) (lf 123709085524113) (lf 3293511) (lf 106113677893777))) (node (node (lf 13221568645) (lf 106114751733905) (lf 128108608413863) (lf 2031784)) (node (lf 7674638256168252833928) (lf 1581121) (lf 141303419363565) (lf 7674638256168252833928)) (node (lf 12550627475) (lf 1053962173398220994) (lf 3514795) (lf 12550627475)) (node (lf 10847144907794593103878) (lf 52232641372183) (lf 3318163) (lf 10847144907794593103878))) (node (node (lf 7305658333200028598407) (lf 855784546461073558) (lf 136904835915977) (lf 13423370312)) (node (lf 86321931657349) (lf 1614019) (lf 17181909224) (lf 86321931657349)) (node (lf 10805797015) (lf 14966989007) (lf 3391773) (lf 10805797015)) (node (lf 1044931881915941000) (lf 1126021967331868826) (lf 3285391) (lf 1044931881915941000))) (node (node (lf 110510650499205) (lf 106115557187741) (lf 1941613) (lf 15772418144)) (node (lf 12282175639) (lf 47833655336967) (lf 141304358887615) (lf 12282175639)) (node (lf 53330676293661) (lf 53331750363153) (lf 3506485) (lf 53330676293661)) (node (lf 15906218149) (lf 140202833862863) (lf 85771570872336) (lf 15906218149)))) (node (node (node (lf 1597573) (lf 62126769446929) (lf 129757943185604) (lf 2031651)) (node (lf 13892722831) (lf 140200686117047) (lf 140203773452463) (lf 13892722831)) (node (lf 88520954929301) (lf 936859236700815496) (lf 141303956119745) (lf 88520954929301)) (node (lf 319523) (lf 8855446076609906933904) (lf 3490121) (lf 319523))) (node (node (lf 13221798021) (lf 12282388627) (lf 1071984270166769830) (lf 109963377180726)) (node (lf 10403111059) (lf 11806208975238779502624) (lf 9445818463007429755056) (lf 10403111059)) (node (lf 51129237020685) (lf 7315497029) (lf 3293455) (lf 51129237020685)) (node (lf 127005875314855) (lf 1540282755446259734) (lf 3473761) (lf 127005875314855))) (node (node (lf 40133852209159) (lf 4362543129) (lf 16175145161) (lf 16107724912)) (node (lf 702645114753925252) (lf 1613893) (lf 17114816731) (lf 702645114753925252)) (node (lf 855771900466610318) (lf 16040714439) (lf 3309861) (lf 855771900466610318)) (node (lf 1532079) (lf 1826911) (lf 3457393) (lf 1532079))) (node (node (lf 92919001391241) (lf 139101174472877) (lf 16175177933) (lf 16644882534)) (node (lf 118209782161559) (lf 118211393167559) (lf 1153061708313116862) (lf 118209782161559)) (node (lf 53330676293649) (lf 132505178595529) (lf 3473719) (lf 53330676293649)) (node (lf 8707709976289488437388) (lf 17114587355) (lf 123154966773776) (lf 8707709976289488437388)))) (node (node (node (lf 106662426886276) (lf 132503030849705) (lf 1892455) (lf 1597608)) (node (lf 1187857) (lf 12819325111) (lf 9372026984762365821102) (lf 1187857)) (node (lf 87971199107208) (lf 1044949476249731208) (lf 3162371) (lf 87971199107208)) (node (lf 95119098552453) (lf 1728659) (lf 3260747) (lf 95119098552453))) (node (node (lf 4765048839) (lf 34638307581975) (lf 197919610052710) (lf 109964048269376)) (node (lf 1946329107) (lf 869299194305052832) (lf 1859795) (lf 1946329107)) (node (lf 88521223397525) (lf 15906513101) (lf 3375385) (lf 88521223397525)) (node (lf 127005875298439) (lf 122060220809366) (lf 3359079) (lf 127005875298439))) (node (node (lf 9740205138888510980100) (lf 12819325083) (lf 15638012073) (lf 17047249022)) (node (lf 30238247673863) (lf 1646789) (lf 140754468946108) (lf 30238247673863)) (node (lf 999903581619536014) (lf 8781650092566125265038) (lf 3326247) (lf 999903581619536014)) (node (lf 4094042157) (lf 69825498701911) (lf 3449251) (lf 4094042157))) (node (node (lf 95117487743109) (lf 1564735) (lf 16980484269) (lf 17046683755)) (node (lf 14429642887) (lf 127007083520135) (lf 141304359002337) (lf 14429642887)) (node (lf 15100813469) (lf 132505178595473) (lf 3375425) (lf 15100813469)) (node (lf 12819243183) (lf 1843297) (lf 105563317338136) (lf 12819243183)))) (node (node (node (lf 2483101701) (lf 106114751766697) (lf 1612345848116068390) (lf 15436415078)) (node (lf 6493974569610265067656) (lf 140200551833775) (lf 62129856716849) (lf 6493974569610265067656)) (node (lf 1270064576834265106) (lf 1794253) (lf 3293443) (lf 1270064576834265106)) (node (lf 1368103) (lf 14094467220) (lf 3424599) (lf 1368103))) (node (node (lf 11208351879) (lf 104465887019174) (lf 15638257865) (lf 16644571200)) (node (lf 10182728842672787832836) (lf 1153027620231053472) (lf 17181909224) (lf 10182728842672787832836)) (node (lf 846764701413228692) (lf 15906480269) (lf 3490073) (lf 846764701413228692)) (node (lf 1044931881915957412) (lf 1794139) (lf 3228009) (lf 1044931881915957412))) (node (node (lf 92919001325703) (lf 35738222026781) (lf 909419) (lf 16644636744)) (node (lf 47832446984199) (lf 13758931077) (lf 210015244632158) (lf 47832446984199)) (node (lf 35736342732825) (lf 53331750395977) (lf 3326251) (lf 35736342732825)) (node (lf 11879686285) (lf 140202833862875) (lf 3383707) (lf 11879686285))) (node (node (lf 112710479093893) (lf 69823350956087) (lf 69826572574823) (lf 17047715966)) (node (lf 18143619768341) (lf 8486466157489704943750) (lf 141304358904001) (lf 18143619768341)) (node (lf 12953329809) (lf 132506252353741) (lf 3506497) (lf 12953329809)) (node (lf 12819226767) (lf 1585320401323032608) (lf 11275567132) (lf 12819226767))))) (node (node (node (node (lf 155653) (lf 35737416622097) (lf 1153045214564843680) (lf 131951865233436)) (node (lf 9731956871) (lf 140200686117051) (lf 140203907735727) (lf 9731956871)) (node (lf 10330428896601853558792) (lf 12101532530700077006856) (lf 141304224686273) (lf 10330428896601853558792)) (node (lf 123705863938193) (lf 132506252353681) (lf 3375433) (lf 123705863938193))) (node (node (lf 11074117765) (lf 132504104607913) (lf 1071984270166999238) (lf 2064552)) (node (lf 1204243) (lf 35738356260913) (lf 141303419363561) (lf 1204243)) (node (lf 14698111123) (lf 1679437) (lf 3547567) (lf 14698111123)) (node (lf 100617059377319) (lf 188022797295686) (lf 3375457) (lf 100617059377319))) (node (node (lf 1122313) (lf 4362543159) (lf 136904835915945) (lf 14362894422)) (node (lf 10537345173) (lf 1630403) (lf 17114833147) (lf 10537345173)) (node (lf 12819112091) (lf 16040730831) (lf 3490077) (lf 12819112091)) (node (lf 385069) (lf 53332555816989) (lf 3309935) (lf 385069))) (node (node (lf 92919001325701) (lf 139101174472891) (lf 62129722466349) (lf 131956428636256)) (node (lf 14429659287) (lf 56630687948871) (lf 1153061709118554334) (lf 14429659287)) (node (lf 35736342700049) (lf 62127843385361) (lf 3522869) (lf 35736342700049)) (node (lf 12684992653) (lf 15101321423) (lf 11275468816) (lf 12684992653)))) (node (node (node (lf 1204359) (lf 11215908654132681342992) (lf 129757943185572) (lf 12215189558)) (node (lf 11745222791) (lf 12953575599) (lf 131407143362735) (lf 11745222791)) (node (lf 720660063086346376) (lf 8560226109437932765320) (lf 9482770506747171700928) (lf 720660063086346376)) (node (lf 1351717) (lf 8855446076609772716176) (lf 3539273) (lf 1351717))) (node (node (lf 7231862348606289805445) (lf 12550824083) (lf 1071983720075411622) (lf 131953610063926)) (node (lf 7748434236364146507923) (lf 11806208975238511067168) (lf 2056419) (lf 7748434236364146507923)) (node (lf 85835946946058649289785356) (lf 7315628109) (lf 3457297) (lf 85835946946058649289785356)) (node (lf 127004935774343) (lf 1540282755446259734) (lf 3490145) (lf 127004935774343))) (node (node (lf 13745036271621) (lf 1531963) (lf 16175145129) (lf 2031683)) (node (lf 1237015) (lf 1459208065340948484) (lf 17114816699) (lf 1237015)) (node (lf 999887088542466190) (lf 13893165199) (lf 3211559) (lf 999887088542466190)) (node (lf 128655344124076) (lf 53332690034775) (lf 3482023) (lf 128655344124076))) (node (node (lf 110512261177481) (lf 139101174472861) (lf 139104396091597) (lf 16107044971)) (node (lf 12282159251) (lf 127007486189767) (lf 1148555359906676926) (lf 12282159251)) (node (lf 10805813401) (lf 114912858284177) (lf 3506487) (lf 10805813401)) (node (lf 1433647) (lf 14967038159) (lf 131951059927056) (lf 1433647)))) (node (node (node (lf 1089541) (lf 106114751783057) (lf 61029808136231) (lf 13423149128)) (node (lf 44533509398537) (lf 140200551866551) (lf 9372022478413690945710) (lf 44533509398537)) (node (lf 87971199090824) (lf 12175328519692063703106) (lf 3187075) (lf 87971199090824)) (node (lf 11611218085) (lf 14698602707) (lf 3293515) (lf 11611218085))) (node (node (lf 10134560903) (lf 1396149973103861798) (lf 197919140266056) (lf 123158187999296)) (node (lf 1946361877) (lf 1153027620231151792) (lf 1859763) (lf 1946361877)) (node (lf 103914386186389) (lf 14027432077) (lf 3408153) (lf 103914386186389)) (node (lf 1035923583082487942) (lf 118211594469526) (lf 3424615) (lf 1035923583082487942))) (node (node (lf 84122371432583) (lf 9224227824150620029082) (lf 136905372803273) (lf 123158724870216)) (node (lf 47830433718279) (lf 13490495621) (lf 139105000063164) (lf 47830433718279)) (node (lf 999903581216882830) (lf 1712209) (lf 3195179) (lf 999903581216882830)) (node (lf 7315267629) (lf 69825364451415) (lf 3219847) (lf 7315267629))) (node (node (lf 95118293082253) (lf 35738356244535) (lf 139104127393965) (lf 16644964464)) (node (lf 14429905047) (lf 127007486173319) (lf 141304359002305) (lf 14429905047)) (node (lf 10805780625) (lf 123709085556937) (lf 3408193) (lf 10805780625)) (node (lf 16040468655) (lf 53332690051153) (lf 123155503644696) (lf 16040468655)))) (node (node (node (lf 2483134469) (lf 97318390276241) (lf 13208364209916567142438) (lf 1376363)) (node (lf 7674566190327676371080) (lf 17114325175) (lf 13577312605488510992464) (lf 7674566190327676371080)) (node (lf 10537361555) (lf 1695939) (lf 3326211) (lf 10537361555)) (node (lf 56628540203047) (lf 14094467220) (lf 3490135) (lf 56628540203047))) (node (node (lf 13355835527) (lf 104465887019158) (lf 15638257833) (lf 16913006656)) (node (lf 86321931657363) (lf 1153027620096835744) (lf 17181909224) (lf 86321931657363)) (node (lf 846764701413228684) (lf 1062963875027648652) (lf 3522841) (lf 846764701413228684)) (node (lf 8560081976655523119240) (lf 6376104027) (lf 3342697) (lf 8560081976655523119240))) (node (node (lf 110511187370119) (lf 4362575917) (lf 1941739) (lf 15772336214)) (node (lf 10268893331) (lf 1613957) (lf 210015244632126) (lf 10268893331)) (node (lf 53328528777241) (lf 62127843418185) (lf 3244337) (lf 53328528777241)) (node (lf 15906250925) (lf 15101321435) (lf 3441023) (lf 15906250925))) (node (node (lf 112711552835717) (lf 69823350956079) (lf 110621361574202983892762670) (lf 112711552835717)) (node (lf 13745439023113) (lf 1646665) (lf 141304224751857) (lf 13745439023113)) (node (lf 15100813457) (lf 123709085556881) (lf 3522881) (lf 15100813457)) (node (lf 16040583343) (lf 141302345490641) (lf 100066027552796) (lf 16040583343))))) (node (node (node (node (lf 9518817198302440767492) (lf 62126769446959) (lf 140752589553824) (lf 16644276252)) (node (lf 113809185431687) (lf 106115691372719) (lf 132507191861423) (lf 113809185431687)) (node (lf 10330428900450345598984) (lf 114912455614661) (lf 141304224555201) (lf 10330428900450345598984)) (node (lf 8265006124671490523280) (lf 8855446076609906966728) (lf 3424585) (lf 8265006124671490523280))) (node (node (lf 11074183301) (lf 132503030800529) (lf 1071984270166999206) (lf 17047027838)) (node (lf 1234000593027235859) (lf 11806208975238779568176) (lf 9445818464107210014896) (lf 1234000593027235859)) (node (lf 981886983818403986) (lf 6241787981) (lf 3383707) (lf 981886983818403986)) (node (lf 127005338443943) (lf 188022797295638) (lf 3408225) (lf 127005338443943))) (node (node (lf 13745036271623) (lf 3825655833) (lf 128108608430249) (lf 15033983072)) (node (lf 10268876933) (lf 1728707) (lf 16980599003) (lf 10268876933)) (node (lf 14966595735) (lf 14027448463) (lf 3522845) (lf 14966595735)) (node (lf 10994736881380318609442) (lf 53332555702301) (lf 3375473) (lf 10994736881380318609442))) (node (node (lf 110511187370117) (lf 139100906021021) (lf 1639370194860736556) (lf 16644833376)) (node (lf 100615582834823) (lf 56630687883271) (lf 1153061709118554302) (lf 100615582834823)) (node (lf 53328528744465) (lf 62128917192721) (lf 3359031) (lf 53328528744465)) (node (lf 15906349229) (lf 17114603743) (lf 105562780467216) (lf 15906349229)))) (node (node (node (lf 1597575) (lf 106114751783081) (lf 127558517031076) (lf 12886278208)) (node (lf 13892706439) (lf 140200686117039) (lf 140203773255855) (lf 13892706439)) (node (lf 87971199107220) (lf 1044945627757707400) (lf 9482770504547611443392) (lf 87971199107220)) (node (lf 3020201989) (lf 1761491) (lf 3195211) (lf 3020201989))) (node (node (lf 1105927) (lf 1387141674337337364) (lf 1908841) (lf 16644489270)) (node (lf 1220629) (lf 11806208974138999439392) (lf 2056403) (lf 1220629)) (node (lf 85837127663781805736280084) (lf 6241755149) (lf 3391763) (lf 85837127663781805736280084)) (node (lf 100617059360903) (lf 122609976533143) (lf 3514795) (lf 100617059360903))) (node (node (lf 40133852209157) (lf 4228341787) (lf 16712016073) (lf 2031811)) (node (lf 30238247673875) (lf 13758963909) (lf 141304224653501) (lf 30238247673875)) (node (lf 999903581619568790) (lf 16040845519) (lf 3227943) (lf 999903581619568790)) (node (lf 1417261) (lf 69825498701915) (lf 3539313) (lf 1417261))) (node (node (lf 110512261243017) (lf 139100905906333) (lf 139104396091565) (lf 2031723)) (node (lf 14429642899) (lf 113812943986823) (lf 141304359002361) (lf 14429642899)) (node (lf 10805813393) (lf 132506252353743) (lf 3522871) (lf 10805813393)) (node (lf 7449468967) (lf 17114587343) (lf 16644177936) (lf 7449468967)))) (node (node (node (lf 872488965) (lf 132504104607919) (lf 1612349146718330950) (lf 14362673238)) (node (lf 82209907429036952849072140) (lf 17114325179) (lf 1974385) (lf 82209907429036952849072140)) (node (lf 1269787) (lf 1695949) (lf 3227907) (lf 1269787)) (node (lf 11342749829) (lf 1720516) (lf 3342667) (lf 11342749829))) (node (node (lf 11208302727) (lf 1396149973103861782) (lf 16175145191) (lf 15772155968)) (node (lf 1677893637) (lf 1153027620231151776) (lf 1728691) (lf 1677893637)) (node (lf 6936696433977169445004) (lf 15906480325) (lf 3424537) (lf 6936696433977169445004)) (node (lf 92919941079177) (lf 122060220711062) (lf 3506535) (lf 92919941079177))) (node (node (lf 92918464454791) (lf 1548349) (lf 136904835670185) (lf 13422649416)) (node (lf 47832447000599) (lf 13490495621) (lf 140754468831420) (lf 47832447000599)) (node (lf 1318945) (lf 53331750412361) (lf 3244331) (lf 1318945)) (node (lf 7315234853) (lf 69825364418639) (lf 3416479) (lf 7315234853))) (node (node (lf 112710479126669) (lf 69823350956091) (lf 9298240007368015970476) (lf 2064632)) (node (lf 7896026202252887867526) (lf 7896134315035445444742) (lf 141304358969585) (lf 7896026202252887867526)) (node (lf 12953329817) (lf 132505178579145) (lf 3440961) (lf 12953329817)) (node (lf 12819226791) (lf 1585320401457348640) (lf 16644243480) (lf 12819226791)))) (node (node (node (lf 4630814725) (lf 132503030833321) (lf 1612349146650951718) (lf 1925288)) (node (lf 7674638256168252850316) (lf 17114325167) (lf 13577312605488510795824) (lf 7674638256168252850316)) (node (lf 12550643867) (lf 1794255) (lf 3350935) (lf 12550643867)) (node (lf 56628540137479) (lf 1605780) (lf 3539287) (lf 56628540137479))) (node (node (lf 13355901063) (lf 100617260679318) (lf 136905372803303) (lf 139650862661696)) (node (lf 10268876947) (lf 565315) (lf 2097401) (lf 10268876947)) (node (lf 846763051944411276) (lf 5436465223) (lf 3293467) (lf 846763051944411276)) (node (lf 1044928033423917192) (lf 6241869851) (lf 3309933) (lf 1044928033423917192))) (node (node (lf 110512261111943) (lf 4362575901) (lf 1958123) (lf 16644751446)) (node (lf 100615582834835) (lf 1630279) (lf 210015244501054) (lf 100615582834835)) (node (lf 35736342732817) (lf 62128917192781) (lf 3375413) (lf 35736342732817)) (node (lf 12684992677) (lf 123710025162959) (lf 3506559) (lf 12684992677))) (node (node (lf 918828891648401540) (lf 69823216672815) (lf 140203907735783) (lf 918828891648401540)) (node (lf 18143619751945) (lf 12101532530700077023300) (lf 141304224751841) (lf 18143619751945)) (node (lf 15101075617) (lf 132505178579089) (lf 3547567) (lf 15101075617)) (node (lf 16040452239) (lf 140752589668560) (lf 105563585773596) (lf 16040452239))))) (node (node (node (node (lf 1106053) (lf 62126769446957) (lf 1892579) (lf 1376291)) (node (lf 11745239183) (lf 12953575607) (lf 140203773452495) (lf 11745239183)) (node (lf 10330428900450345582600) (lf 1044949476249747652) (lf 141303956250817) (lf 10330428900450345582600)) (node (lf 303139) (lf 8855378520966094717072) (lf 3457353) (lf 303139))) (node (node (lf 13221666949) (lf 12550856883) (lf 1044962122311188646) (lf 105565330604086)) (node (lf 10134659219) (lf 11806208975238779568160) (lf 9445818464107209818288) (lf 10134659219)) (node (lf 1286173) (lf 6241755205) (lf 3178761) (lf 1286173)) (node (lf 100616656707719) (lf 188022327394326) (lf 3440993) (lf 100616656707719))) (node (node (lf 40133315338247) (lf 35737953558553) (lf 16712081641) (lf 15436636262)) (node (lf 10537312389) (lf 1859779) (lf 16980598971) (lf 10537312389)) (node (lf 14966841505) (lf 14966972615) (lf 3227941) (lf 14966841505)) (node (lf 1433773) (lf 1567303803656044572) (lf 3441009) (lf 1433773))) (node (node (lf 110512261111941) (lf 106115557073053) (lf 16980517101) (lf 139653010145376)) (node (lf 118207768879239) (lf 98531217785703672605851654) (lf 1153061709118423230) (lf 118207768879239)) (node (lf 53330676293657) (lf 123709085573321) (lf 3424567) (lf 53330676293657)) (node (lf 15906218125) (lf 14967070935) (lf 109960827043856) (lf 15906218125)))) (node (node (node (lf 1597587) (lf 97318524493969) (lf 129757540286628) (lf 1376323)) (node (lf 13892968591) (lf 17114341567) (lf 8855513644349823500462) (lf 13892968591)) (node (lf 84122707067016) (lf 1044949476249747592) (lf 9482761497348356702400) (lf 84122707067016)) (node (lf 1315075282931302404) (lf 1794259) (lf 3244363) (lf 1315075282931302404))) (node (node (lf 2617319431) (lf 1499191) (lf 62129454243913) (lf 13087801408)) (node (lf 1677893651) (lf 106115691421857) (lf 2056371) (lf 1677893651)) (node (lf 85837127663781805736230924) (lf 14027432133) (lf 3178773) (lf 85837127663781805736230924)) (node (lf 127005875364007) (lf 122060220809414) (lf 3539297) (lf 127005875364007))) (node (node (lf 40133852274697) (lf 12819341499) (lf 16712016041) (lf 2064579)) (node (lf 47830433718291) (lf 13758963909) (lf 140754468946156) (lf 47830433718291)) (node (lf 999903581619568782) (lf 16040714383) (lf 3309863) (lf 999903581619568782)) (node (lf 3288703013) (lf 53332690001999) (lf 3252619) (lf 3288703013))) (node (node (lf 86321394720901) (lf 864795044787617948) (lf 16980484301) (lf 2031851)) (node (lf 12282159239) (lf 118210990497927) (lf 141304359002353) (lf 12282159239)) (node (lf 12953329821) (lf 123709085573265) (lf 3350935) (lf 12953329821)) (node (lf 4228243471) (lf 9371954918371161194702) (lf 11275534360) (lf 4228243471)))) (node (node (node (lf 1409359877) (lf 132503030849681) (lf 1612349146718330918) (lf 15033761888)) (node (lf 82209907429036952849055752) (lf 12819292335) (lf 62129856913457) (lf 82209907429036952849055752)) (node (lf 1270064576834273307) (lf 1679555) (lf 3252619) (lf 1270064576834273307)) (node (lf 94569275629700) (lf 1720468) (lf 3359063) (lf 94569275629700))) (node (node (lf 13355786375) (lf 1396146674501730326) (lf 16712016103) (lf 131954281152576)) (node (lf 1946329093) (lf 9445602264933595480224) (lf 137454121795762) (lf 1946329093)) (node (lf 720662262378037388) (lf 13758931085) (lf 3473689) (lf 720662262378037388)) (node (lf 792726454291169416) (lf 999917328870719638) (lf 3539303) (lf 792726454291169416))) (node (node (lf 110510650499207) (lf 4362575931) (lf 893035) (lf 131954818023496)) (node (lf 47832446984211) (lf 1679557) (lf 2089087) (lf 47832446984211)) (node (lf 18143888220177) (lf 62128917192783) (lf 3309867) (lf 18143888220177)) (node (lf 11879686309) (lf 123710025195735) (lf 3359103) (lf 11879686309))) (node (node (lf 112711552868493) (lf 35738356211759) (lf 1957999) (lf 17047683198)) (node (lf 1253401) (lf 8486466154191170060422) (lf 141304358969537) (lf 1253401)) (node (lf 15100813465) (lf 114912724066449) (lf 3473729) (lf 15100813465)) (node (lf 16040452263) (lf 1585320401457250336) (lf 139648178307096) (lf 16040452263)))) (node (node (node (lf 10000343173) (lf 106114751766673) (lf 131407277777063) (lf 16107503728)) (node (lf 7674638256168252850312) (lf 9371810785588751548590) (lf 13577312605488242360368) (lf 7674638256168252850312)) (node (lf 14698127515) (lf 1794243) (lf 3449251) (lf 14698127515)) (node (lf 10846928735012479320070) (lf 1761367) (lf 3277149) (lf 10846928735012479320070))) (node (node (lf 13356032135) (lf 104465886920854) (lf 132506789404841) (lf 13422362691)) (node (lf 10537312403) (lf 581699) (lf 2040040) (lf 10537312403)) (node (lf 846764701413179532) (lf 14027448519) (lf 3326235) (lf 846764701413179532)) (node (lf 1044931881915957384) (lf 14967070875) (lf 3211631) (lf 1044931881915957384))) (node (node (lf 92918464454789) (lf 35738221912093) (lf 2056427) (lf 15033262176)) (node (lf 10268893319) (lf 56630687899719) (lf 1720444884026638398) (lf 10268893319)) (node (lf 53328528777233) (lf 62128917192777) (lf 3391797) (lf 53328528777233)) (node (lf 11611185293) (lf 15101321431) (lf 3539327) (lf 11611185293))) (node (node (lf 918828892453707908) (lf 106115691405495) (lf 132507192058031) (lf 918828892453707908)) (node (lf 31338296188937) (lf 12101424440460528091144) (lf 141304224751809) (lf 31338296188937)) (node (lf 88521223381137) (lf 132506252353737) (lf 3227973) (lf 88521223381137)) (node (lf 8781505959783715618958) (lf 123709957996704) (lf 109961632350236) (lf 8781505959783715618958))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe8a33dc2df0745 0x134a33ec2e3079e 0x17442d3467f84aa 0xa340e546818a6a) (w 0x165c1d442838506 0xa3608285310a4a 0x1592341c5d90b2d 0x8d429886858bb2)) (q (w 0x12cc21246878202 0x1a2e06a81008d13 0x133a346c47909b5 0x1a46262868f88ce) (w 0xe94349c6830a61 0x1a5e02781050d2b 0x166428f85db09b9 0x1a6602c86208a3f))) (q (q (w 0x1a6e1f183db0641 0xec234ec4c3099d 0x17642eb469f81c6 0xf7417483b48d43) (w 0x1a8e0bb811085d3 0x1a96140828b0395 0x1502353c1750221 0x1aa62d285418baa)) (q (w 0x1aae26184f309a1 0x18ee27b84ed0c75 0x18ec33c84ff0c79 0x19e626184d08c77) (w 0x175c356c5d90b45 0x1ac627684b88d5f 0xfda359c5a307ed 0x15e435ac5210b56)))) (q (q (q (w 0x19dc27986388d6f 0x8fa31dc63b0cea 0xa6c11d46b98536 0x1af622884088d77) (w 0xe8a356c6ad0b2d 0xe8a35fc5250b2e 0x6a421346c18d5a 0x16ae2d685aa8d87)) (q (w 0x1adc15446c58af2 0x1b2629085dc8d8f 0x1372365c2cd0729 0x17642b846cd84f2) (w 0x1b4634285708d9f 0x72a229c4530981 0x5ac0a546d38432 0x1b5e1bf84048dab))) (q (q (w 0x12fa36cc2430459 0x119c26a445588aa 0x150e29085428db7 0xc4c2ab85a10b25) (w 0xa3c15c46dd838a 0x14742ac46df82ea 0x69c11f4559838a 0x72a371c2870dc3)) (q (w 0x75c0e546e5898e 0x157e2ea855e83af 0xe72326c64d0021 0x68c11f46e7817e) (w 0xa4e14981ca8dd3 0x16c22ebc6cf0bad 0x12d411e45b18bb2 0x15842a1812a8bb3))))) (q (q (q (q (w 0x155c0e246cf845a 0x11b410e84a88aaf 0x14942cb83a48dd7 0xfdc376c5a30b2f) (w 0xa9a378c3d10ddf 0xefc1f746d18da2 0x5440a483470de7 0x1bde168840c8deb)) (q (w 0x1662210c421097d 0x1be62ed85998ba2 0x17442c246fb8746 0xc0437fc5a70dfb) (w 0x138a381c3f70e03 0x17442b344e38986 0x159e26e82330bb6 0xf02382c3d10745))) (q (q (w 0x11bc2044707823e 0x1c2e12182328e13 0x996132826d0395 0x12da28dc51d0a35) (w 0x16b42cd451d844e 0x1c3e13884dc8e1b 0x1c2a388c2270395 0xd7c1fb470b84f2)) (q (w 0x1b1636282a68e27 0xfe2360c6c107e9 0x15ac11b471586be 0x72a290c59b0a42) (w 0x16b42c444cb8996 0x14ee291853a8b13 0xaec15c82670d49 0xd941fb426782de)))) (q (q (q (w 0x145c28a80048e2f 0x145e08e814c8a2b 0x1c660d787110475 0x72a2b6c5230ad9) (w 0x148c2b1471b834a 0x158e1af861e8a47 0xc4a2aac5550389 0x172c2e4458f8b1e)) (q (w 0x1c1a2d4c5a90b93 0x189a264c4c907d2 0x12ea313c249048a 0x172c2c3471d89f6) (w 0x4fa38fc5370b0f 0x15d4155472180de 0x1c96238840a8e47 0x1c9e0b3815b0bf9))) (q (q (w 0x144628985110009 0x1362289c521074d 0x132a2cdc59b0d92 0x5e4158445f88be) (w 0x1b2608f83208997 0x15d429ac5d10a69 0x94a395c1010e53 0x130c272472d844e)) (q (w 0x40405683968e5f 0x1cce16d840c8e63 0x8da39ac29b09d5 0x4e2292c5250aca) (w 0x1ab41fb45658236 0x1c7c08246ad8752 0x1cde16d839c8e3f 0x1ce630a83d10c49)))))) (q (q (q (q (q (w 0x12de1c88229096d 0x2ae05f811b0155 0x1ab239dc3910452 0xccc1c2473d86be) (w 0x4e239fc09f0132 0xd2c3644741823e 0xb0c34d8151029a 0x1b26230840a8d37)) (q (w 0xc02395c72b0559 0x21c04f474386c6 0x1d1e23c84d88e8b 0x1d2621b8407084d) (w 0x139a284c5090979 0x113425f474b87ca 0x1d3e1a484908e9b 0x12fa3a8c4070849))) (q (q (w 0x17442e347538882 0x1d561b984048b8f 0x1d5e23b82dd0855 0x16123acc437097d) (w 0x87c35245858b8e 0x72a2e3c2b50576 0x474129475b84fe 0x1be637c83a48ebb)) (q (w 0x4e23afc2890471 0x7c40eb4761823a 0x1d8e01b842683af 0xed228dc51b0009) (w 0x21c0a843b587ae 0x1d9e041809e8ecb 0x8e2149c2990525 0x175c26f429983ee)))) (q (q (q (w 0xc022ebc4790552 0xd8c23c849f0b0a 0x15ee2be857a86c7 0x1da60be86a50571) (w 0x72a2d9c5d10b65 0x108a2e8c26904c6 0x11dc215476b880e 0x1db6143823e8857)) (q (w 0x117c0e5829509cd 0x124e22e849288bf 0x123a17cc2c305f1 0xb0c17a448f88ba) (w 0xbde16182f685eb 0x11d2248c45d0921 0x11743a7445b88b6 0x119622b846488bb))) (q (q (w 0x6820cfc189033d 0xaf416541898312 0xaf615f82e68343 0x63a165c45908f5) (w 0x3bc3714187830e 0xb9e0b8869a831f 0xd8a23ac1790b8d 0x14640024363885e)) (q (w 0x29629680a4800b 0xc4a0e2c5530389 0x1644189447b8b1a 0x14b62c983128a33) (w 0x292189c5950625 0x172c29540a58baa 0x14e62d685388a57 0x7122a2c57d0a89))))) (q (q (q (q (w 0x174c23d41c58ba6 0x151e2e7854688f7 0x15fa2a6c5cf0a99 0x173c2dc45538b9e) (w 0x14662e085188afb 0x14f2294c5a10a51 0x16842c0453d8b42 0x162d080048aff)) (q (w 0x14fa296c5a10a59 0x15bc2a8453f8ade 0xc6e18d80108aa3 0x42162c2c50021) (w 0xb0c00842c18582 0xb1e16380108587 0x4218bc3170021 0x1844008431f863e))) (q (q (w 0x160632080108adf 0x422c6c62f0021 0x194400845918c9e 0x165632480108b27) (w 0x422d0c6430021 0x191400845ad8c8e 0x3e00783208023 0xc82004c0090641)) (q (w 0x1c6411f400d801a 0xe4416982c48643 0x19322dcc397073a 0x19bc004800d001e) (w 0x39406e864c8b83 0x172e2b682348b8f 0x87413745cf8bbe 0x135426784a9098e)))) (q (q (q (w 0x13422e9c44b08ce 0xa4c11d45d583ca 0x2f4062856e8c23 0x39406e856e8c5f) (w 0x1906230867e81bb 0xad4109821f0eb5 0x59c38a46438576 0x13440ed86e48c8b)) (q (w 0x130c27341db89aa 0x87c10981ca8c8f 0x33606685148c93 0x193e1ab835d0625) (w 0x194629685bd08c9 0x5421e6c3cd07e9 0xf0c1e6469b8106 0x34007858c879b))) (q (q (w 0x184050458d8012 0x13cc32346e380de 0x1c6602b87668dcb 0x1d3e04180730131) (w 0x1932066c0d10199 0x1932068c6e30e32 0x191a076c0ed01e2 0xd542c740f18536)) (q (w 0x1c6614482b28dc7 0xb0222cc45909b1 0x18d42c6475b8052 0x11fc0d784248b1b) (w 0x2400685a08c6b 0xc0a2d0c65b001e 0x34232dc3f70dfe 0x1c041fc40d182da))))))) (q (q (q (q (q (q (w 0x14d42ba82a68dff 0x1ca639481068e03 0x8d23b3c4c709a5 0x13142e0476f8d0a) (w 0xda41ba85c08ee3 0x1dce006875a86eb 0xfda3bac4ed0c8d 0x15c2340c1070d02)) (q (w 0x14d4391476f8ede 0x1abe35784d88a6b 0x272391c46b0d39 0x20c04c4777810e) (w 0x1dee1a184908ef3 0x66e13b819b0465 0x3343bec19d046d 0x3362ab8555000a))) (q (q (w 0x108621184210849 0xf41a383ad05e9 0x5941b083f6875b 0x1e0627e84bc8eff) (w 0xbe23c1c3810809 0xf241d14785868e 0xecc01b862e8f0f 0x3a41c6810d0222)) (q (w 0x1e263c0862081d3 0x188a3c5c4bd0c41 0xb7c1b1478d8f12 0x1d8e01a876286c7) (w 0x12f23c7c4f70979 0x1e4e311879189fe 0x1e56121860d0c42 0x37408880350479)))) (q (q (q (w 0x188a3cbc62f018a 0x10ac26f479989fe 0x168c16f86a10c32 0x10ae1e883f70e06) (w 0xd8421586b90c49 0x8fc2f1827102be 0xd402980370c26 0x444259804300b6)) (q (w 0x3a406e87970c2a 0x1e3430b87950c16 0x30c2fc862f018a 0x12fc31040e9885a) (w 0x1e6430640e981d2 0xe72215c60b0486 0x44c06e87038042 0x1e4c3064795821a))) (q (q (w 0x18843ca860b0486 0x10b425f40e981d2 0x8f401a810e8f27 0x12f42b7842b01ba) (w 0xd61cb84b50722 0x1a7a06ec78f0c19 0x43a215c3c9071a 0xfd234fc02101c2)) (q (w 0x1a7c1ce46ed8dda 0xd430682430c16 0x8fa01ac4bd0f32 0xecc1d8803f028e) (w 0x1e563ac86188d3f 0x18623cbc2fd05be 0x9c411f81b10cf6 0x5cc2f182090d8e))))) (q (q (q (q (w 0xfd42d1868306be 0x111c30f46c782aa 0x184a363c25d0d8e 0x1854363c6c7089a) (w 0x90c30584bf0d3e 0x1e3430b87990c1a 0x17e431780e90212 0x182a3cdc0350186)) (q (w 0x90c25f86150d8e 0x1e643cd860d071a 0x4243c68617097a 0x30c2fc862f01d2) (w 0xc7409246c7806a 0x6c42758153091e 0x12bc1138039035a 0x182c35d829b0d72))) (q (q (w 0x12f430684f50486 0xf2421587390f1e 0x3a4084878d0c2e 0xd406180bd0c5e) (w 0x16c4171841a8073 0x9ec13a85c50dba 0x8241b285d7093e 0x16cc20b441b88f2)) (q (w 0x11e421684df0bb6 0x178c0e6841a882f 0x8ec11381730396 0x6640d6841704e2) (w 0x186c30786070c3a 0x178a20bc42d02aa 0x9c42eb820902e6 0x105e0aa8417047e)))) (q (q (q (w 0x1e5a20dc38d0d3d 0xfdc16485a70dfa 0x184c2ec835f072a 0x105c30c84410362) (w 0x187c12e841b0c2a 0x13fc27d86250c1a 0x12fc25e842d09da 0x105e2fc81550c2e)) (q (w 0x182c12187910c19 0xf141e18623082e 0x4243c686170d8e 0x30c2fc862f01d2) (w 0xd63108039006a 0x19ea01cc4f30e5d 0x16c16240e98d06 0x5cc06f811080b7))) (q (q (w 0xcc089410980a6 0x9ac2fc4033821a 0x105e38782b4821b 0x1c1220dc43d0975) (w 0x111c25d442b85ba 0xa660fd829889eb 0x17ba2d3c2d10739 0x99a2d9c0350492)) (q (w 0x372130c2610c92 0x9ac35540dd8b66 0x37606e862084cf 0x175e21b84070841) (w 0x12ea30dc4790c32 0x11dc30d462f886e 0xfdc2d186a109b2 0x186e283861f06be)))))) (q (q (q (q (q (w 0x12ec23c84370c31 0xfdc2d186a109b2 0x1894310861b06be 0x1a7e2d9860d01ba) (w 0x186c34f84f50c3d 0x183406e86250c42 0x1d3430944f58b66 0x13d631084f50c37)) (q (w 0x185434fc38d0729 0xc0418182df0592 0x1e4c25f844d0c26 0x1e543a385db0dfa) (w 0xd42f784f501fe 0x16cc30685070c3e 0x37606e86250c42 0x187c06e835f0c35))) (q (q (w 0x16cc30686210a0e 0x374130847481bb 0x5942f1815b0bf2 0x187401a85ef09ea) (w 0x6ca06ec5b30c1a 0x92430640ff883e 0x98601a85ef0367 0xedc39c84f709cd)) (q (w 0x8fc25784b5007e 0xc0e07783c90476 0x12bc14c80ff0ebd 0x13dc25d84e709d2) (w 0x8ec25a83b081ff 0xc0c07f873901e6 0x17bc122860b050e 0x98406e83c9006a)))) (q (q (q (w 0xb441ca40dd8c42 0x986027836281ff 0xe9a14cc683074d 0x1424310430385be) (w 0x17bc0d980dd0c2e 0x3541d34035806a 0xe54013839681bb 0x91c0b387308367)) (q (w 0xede059810086c7 0x107e12381670201 0x11d61e882790a3d 0x13a227ac5cb0b39) (w 0x7f40a844838906 0x31c169839c89ef 0x1426280868e8a0f 0x16ce28083830805))) (q (q (w 0x172e24382eb0845 0x135230dc1e1032d 0xb441cc46c784d6 0x1d7e1f284e88e63) (w 0x120624083ed09d1 0x4023c6c547030d 0xd1c1d946938d26 0x1a4c1d343b38762)) (q (w 0xeae34983aa8f1f 0x12e2349c2450469 0x1dbc15347918882 0x1e56227860e8f27) (w 0xebe1d7803d0761 0x12ea3cac795097d 0xf443664797889e 0x1e6e22784be8f33))))) (q (q (q (q (w 0x1b2a3cec3d10e8d 0x59438b479f871a 0xda61b483108f43 0xe5a3d1c26b0db5) (w 0xe4439847a58722 0x1ea6203840c8f4f 0xcc41ca84ad099d 0x9e411a47ab865e)) (q (w 0x1ebe22184be8f5b 0x2823d8c27909b5 0x192a1bec37d00ea 0x58415347958f2a) (w 0x1ed6168869e8f67 0x10223dbc3930761 0x186e258840d0c36 0x133a3d3c0bd0f4d))) (q (q (w 0x1ee6261846709de 0x1a723ddc4b50475 0x6a411e47bd89e2 0x84013810e8f7f) (w 0x10f621e871c804f 0x9020efc1df032d 0x484129471d8536 0x18603083088243)) (q (w 0x1b4a0f9c1f30921 0x8442524253841a 0x1b4e26a826508fe 0xeee19583bb0625) (w 0x10240ee8029032d 0x1b6c26784ab0816 0x67a36dc4fb08ce 0x67e20a841903da)))) (q (q (q (w 0x1d9a3e0c4070d85 0x4923b3c1cb04ca 0x13c43a5425184a2 0xa4c397474b895a) (w 0x8d606a82348f87 0x794127c24f0395 0x6da3e2c4d1099e 0x52a3e3c025003e)) (q (w 0x86c0dd414b84a2 0x1f02128c05f0322 0xd3c24747c18876 0xcf415e47c983fa) (w 0xcf61e883a4857b 0x402303c44f0c0d 0xf241d247018e02 0x1d460d787508f97))) (q (q (w 0x12fa3e6c47d0e5d 0xf4426c46078c0e 0x1f460ab81068f9f 0x1f4e212834905e9) (w 0x13f426047d58d86 0x1f6623a833c8faf 0x10123edc20f0e89 0xc941e347dd8682)) (q (w 0x1f86113875c8fbf 0x18223f1c2890071 0xde425446078c0e 0x13bc3e6460988d6) (w 0xeee22b83ba8f9b 0x1b4a22bc4570ca1 0xc541c44651887e 0x111c36d43898716)))))))) (q (q (q (q (q (q (q (w 0x188402e864c8717 0x1b4e0078772888f 0xe9a36dc4f109c5 0x4023b9c2df019e) (w 0xb7c20a46958d2a 0x1f9e1bf83fc8fcb 0x168a3f4c0cf0749 0x5ac09242998532)) (q (w 0xb2a092c15102a6 0x122427541ed83da 0xd941b086568fd7 0x1f763ee84008fdb) (w 0x115a3f7c3790805 0x74e24d849f03a6 0xa9613c876f0549 0x4e40fc81e3049d))) (q (q (w 0x4de0a686d5026e 0x1362030c2d300c1 0x13c407841e387a6 0x93e258839a83f3) (w 0x115e1fb832507e9 0x146a24fc6070a21 0x181c28a44d98c0e 0x1630380048a23)) (q (w 0x156228ac6070aad 0x181c2aa451b8c0e 0x71630381c48aab 0x3322abc6070db9) (w 0x69c0df40cd8c0e 0x142a781888ab3 0x146628c859e8c0f 0x10ec212459f8fbe)))) (q (q (q (w 0x149a36ac4070352 0x4236ec051093e 0x19840078009001a 0x1dbe26c83128cc3) (w 0x4fa3efc4af099d 0x9ba0f3c1e703ca 0x163a3f8c1c70392 0x1c423f9c3cf0796)) (q (w 0x1c4611f86110346 0x1fd616980c50739 0xb4c1ce801f0611 0x8d612282348fef) (w 0x10923fcc03705e9 0x10ec20547fb886a 0x1ffe16f82fc8ffb 0xeea400c2dd0851))) (q (q (w 0x35c1d243bb89b2 0x201616e83a29007 0x11d61e884750751 0xaaa25fc4bf0cdd) (w 0x113c30e480782ce 0x1b4411a444f897e 0x187637c87ce897f 0x35413c85cf09bd)) (q (w 0x1a0c18145cf87a2 0x67c002854e8da3 0x153e2d887e4833f 0xf4423a84130acd) (w 0x35413c82470b9e 0x11d60c5822c8827 0x1f3c2ed85990cf5 0x1ca415645cf87a2))))) (q (q (q (q (w 0xb7c37d87468df3 0x113e227866e8df7 0x2aa1efc3df07fd 0x2ae1c8822901d6) (w 0x1362337c27509b5 0x1d1a3e7c0cf01a6 0xbc11b48098d42 0x7142a5480b81aa)) (q (w 0x9d428a41c58312 0x11e43f2427b84f6 0x1b1e28286c68a97 0x14423f2c0c70e6d) (w 0x314087480d81b2 0x7e61f281f8901f 0x1f3c26c82e5074d 0xd2c04182f89023))) (q (q (w 0xe8a409c30b013e 0xa3c37242bd857a 0x205e08e8148902b 0x72a387c70f0475) (w 0x113c11d827f050a 0x206e14382b49033 0x1daa40ec0830081 0x1f0a21ac43508fa)) (q (w 0x113c149476b889e 0x2060f780808527 0x8e207802303bd 0x1fea0efc2890dc9) (w 0x10220f7c40708fa 0x122436d46e58956 0x65e23881968db7 0x72a141c44f0505)))) (q (q (q (w 0x113c35241cb889e 0xc8622783208d4b 0xb9a132c44f04c9 0x113c0eb42e7889e) (w 0x1da6227876883af 0x117a2e8c44f0ba1 0x113c308445f889e 0x2622780088c23)) (q (w 0x76a321c44f0c85 0x113c32441db889e 0x36227800c8c93 0x1f12007c44f001d) (w 0x113c12947c3889e 0x1946227865084a7 0x4da3b3c44f0ecd 0x113c3694137889e))) (q (q (w 0x1c6e227871a8da7 0x1452227c44f0e21 0x5bc301471184ee 0xa6c22747c58c6e) (w 0x1aec25784e6889f 0x15ba3fdc0e10536 0x126a40fc009001e 0x8340ed48218652)) (q (w 0x120e14e84829047 0x542412c29d0395 0x52e06f808d0296 0x1ea2413c06f0055) (w 0x96c28a47a98876 0xa743f5482984ae 0x5ac0b985e08fd7 0x20ae04380988bc3)))))) (q (q (q (q (q (w 0x72a072c0e50dc1 0x72a370c211043a 0x4e4039882d823a 0x49209cc265027e) (w 0x4963e4848f063a 0xa4614b82910395 0x1c5a247c1e709a5 0x77426a482f82d2)) (q (w 0x4de08d81369063 0xb2c0f682770465 0x11f410e84a483db 0x3440f4233887e) (w 0x9943b081ca8597 0x1efc25986c288fb 0x4de06d81368ec3 0x1da210cc2190d49))) (q (q (w 0x1da6134826304a6 0x1b5240fc2970dd1 0x100a419c7c108ba 0x72a41ac50106da) (w 0x123a28bc2910a2e 0xa5c148848f84ca 0x20de25584b30482 0x109422e829709ed)) (q (w 0x9ac40d44f78d86 0x1d8621f87609037 0x1a3c22584670dc9 0x20e619282fc8dcb) (w 0x20ee07780eb0c99 0x1f4e22187d3084d 0x12ea41ec7f9037d 0x210627e883f8886)))) (q (q (q (w 0x1932421c1930e49 0x36e06d884581be 0x1702423c47f0849 0x1702424c36f06f6) (w 0xf8c41a484b87c6 0x213602c864c906b 0x17b2427c3e90b81 0x27c2f6485182ca)) (q (w 0x1d3e02a874e90a7 0x2156233844b0815 0x1a8a42bc4710395 0x173242cc05901be) (w 0x11e42e745cd8af6 0x4401680048b9f 0x1d3e10d874e8023 0xf3c1ab82e30d59))) (q (q (w 0x47e08f85c090b7 0x13c10485350209 0x217610282aa8a6b 0xc0242fc48d09d5) (w 0x58c29a48618b0e 0x1b4636885308a6b 0x1702431c4870b81 0x213a1f0c3d907c2)) (q (w 0x13d4181484f87da 0xd24370883c89eb 0x1efc3b082270d12 0x1f2427546e18352) (w 0xdcc2e0476182a2 0x15262a481868f7f 0x20f60b2836507f1 0x1be2432c36d0b81))))) (q (q (q (q (w 0x1be60b1804f0412 0x20cc433c2970481 0xf642e048698352 0x1ca639482a687b3) (w 0xb8e17282e30edd 0x1dbe0b482090555 0x72a2c2c5850935 0x1dba435c21b041e)) (q (w 0x21b61b281690d6e 0x18b2437c00504f5 0x1b3423b86690daa 0x1eb2438c1e30e8e) (w 0x1d5432c47ad8486 0x9cc38847558cca 0x122414e872e8e23 0x142425588548e5f))) (q (q (w 0x89c42381ca90e7 0x21d614882410966 0x13141b683790da5 0x142443985d30dca) (w 0x174e00c822c8a13 0xf241e880f10ced 0x1ae03581c08da7 0xfda372c26509a1)) (q (w 0xad22d4c49b0b52 0x5f43b482bb0432 0x148629083a48433 0x144a0f8c1f103b5) (w 0x1094211819905ba 0x1da601d82f48a27 0x130c272834d0c8d 0x180c3e2881a89cb)))) (q (q (q (w 0xae413186488f8b 0x5e614381790c86 0x1032045c08b0395 0x6fa0cbc409032e) (w 0x122401c440d84a6 0x206e24484248073 0xb5616a81950f51 0xe23d4c5cf0cc9)) (q (w 0xe62e882690506 0x3c004800d0b01 0x160641182b68507 0x206a119c46d0465) (w 0x1c2240dc1cb0e36 0x11b40e54709859e 0x131c31a84d51047 0x1d12439c4d10956))) (q (q (w 0x3bc17a4217842e 0x6bc41a842910ea 0x72a3a2c26502e2 0x1ac42fb47e18fc2) (w 0x3c642780f08bef 0x209241ac4c509a5 0x1a843664295852a 0x9b423f8744904b)) (q (w 0xa440a8447f84ca 0x1dae244876a8e8b 0xd9c1fec3e307f9 0xc86148832090ef) (w 0x215a088c0e10221 0xa443f04857898e 0x9923f0c4d308e2 0x135243cc4d10e5e))))))) (q (q (q (q (q (q (w 0x215e13284d110ae 0xbd20d7c1af10cd 0x124421284230362 0x11c4418872490cf) (w 0x21ee10288289063 0xcea3a8c4890ea1 0x11bc167837700ea 0xf661ec840090fb)) (q (w 0x21fe0b486b70559 0x1822060c0c10e41 0x5c41ef46098a02 0xa9612182a487bf) (w 0xb8a0a5c00b0295 0x91425f42bf857e 0x12fe257870e85c7 0x7b2370c43f0dc1))) (q (q (w 0x5b43a741ed8486 0x52e18e814a8e1f 0x86205dc0bb026d 0x9943f041378a0a) (w 0xc7627e87908433 0x191e32386db0f85 0xfda36dc205100d 0x131c41146af8d5e)) (q (w 0x99426ac4d109aa 0x131c42181ca8e43 0xc2a3a7c2190956 0x12342e047e185da) (w 0x13de0d484f69047 0x212a440c4af0481 0x23c08f484b87b6 0x11bc4258151029a)))) (q (q (q (w 0x68c14b888109a6 0x97430281710e9e 0x120c390411f84aa 0xa443b285168907) (w 0x1d3e0ac81008a2f 0x13c43aa87dd07b1 0xa7442f43d98cca 0x121c210475587da)) (q (w 0x100a3b2c407086e 0x1e44309485f86de 0x5c442584029103 0x81c102851a8807) (w 0x10061ed8400840b 0xb0a28dc4b30475 0x8cc149488385e2 0x137a119c4ef0f9a))) (q (q (w 0x12cc23b824104e2 0xb7406584270852 0x1a0c3508705074a 0x119c328470587a2) (w 0x1342442c5010ca3 0x89c40d48878956 0x222e27d86209113 0x1ad2260c4c10cb1)) (q (w 0x15fc15e46b58c9e 0xaf406983a4857b 0x194c27e84c0857b 0x18843eb86168983) (w 0x130c27688788aff 0x65c01285a6911b 0x14720cbc2d10dee 0x941ce451d871e))))) (q (q (q (q (w 0xdbe1b783fe911f 0xe7c31287390d5d 0x147416546af82ce 0x133c418846f0396) (w 0x130c3a8876509da 0x11dc30f835f0d5e 0x65c21086130716 0x188430584370afe)) (q (w 0x1e920cbc5ef080e 0x15c40e438b817e 0xa2614484e48843 0x13961e481df0e71) (w 0x13c28ec1790bc5 0xe7c27280350d02 0x13940b2851c89cb 0x110430b861306be))) (q (q (w 0x10f425d87810c3e 0x65c305860d09fe 0xe601c86aa832f 0x1cca0cbc1970bdd) (w 0x76a272c2db111e 0x18820edc2b70426 0xf4425f4197832e 0x130c2ea869c8427)) (q (w 0x6c41788420856f 0xa9c43d82aa8363 0x31c09f442184f6 0x2240a844bf80de) (w 0x1bda2bfc3e30a3b 0x27a2eac4070872 0x1abe04481510682 0x103e23782d7081d)))) (q (q (q (w 0x1d460d980c9072d 0x12de262838f096e 0x7c615a81f10575 0x218a15dc83f0da5) (w 0x143442784eb0992 0x19da236c47308da 0x166c33b46d3867a 0xb7423b86790746)) (q (w 0xaec41f87c10daa 0x904444850c8b37 0x6a4065829110ea 0x1f0442182dd0f1e) (w 0x18e40b384070876 0x19e60cb859b0f5e 0x1fe407881f30375 0x21542ea840f0692))) (q (q (w 0x101c21d87c10daa 0x62c0d4839f107e 0x101c3fe45d5845a 0x8b40c585d5099a) (w 0x17560cb867904aa 0x72c137816d0fb5 0x90411387df03ca 0xa9c04982710bda)) (q (w 0xd4c2cd8255055a 0x4041fb80430196 0x20fc31c8167020e 0x1c12049c1a90576) (w 0x6a433b850d087e 0x206c128864c8577 0x17b432c84450362 0x89c114836506be)))))) (q (q (q (q (q (w 0x8cc38e86730966 0x6c60d483f70576 0x11b423984b70b81 0x134c13687508467) (w 0x8a40e584870466 0x13ac25984b5044e 0x130c14d871d0fd6 0x6c41e483d10cee)) (q (w 0x18e40b381010196 0x16ac2b980930f5e 0x15742b0855f0a72 0x24e0cb81a90baa) (w 0x65c04987af0cc9 0x9243d786388127 0x18b2049c1970126 0x24e0cb80930f5e))) (q (q (w 0x12b426286cb0b81 0x1b2c173826e8363 0x12cc25a82270d86 0x133c0f282910482) (w 0x6a443b81b109a2 0xdb43b842339082 0x87437584cf0c12 0x6a4439887503ca)) (q (w 0x6bc22e41e59082 0x221c25784250d86 0x13da128c1a909a2 0x62c203840f1096) (w 0x7e40658249045a 0x81c437426f9082 0x41c15682a7009a 0x15842af85390ae6)))) (q (q (q (w 0x7e420384f68577 0xaec137440f82f6 0x34c067864b0cda 0x17b40bd81f90cee) (w 0x210412486730df2 0x1d4107877684df 0xaee0ac860504ca 0x103c425837b04de)) (q (w 0x95437c85ed02f6 0x19640f2867304a2 0x32c31c82490466 0x117621d884103f2) (w 0x51636b81450fcd 0x7940a2847f0a11 0x20ea0a2c39f10e6 0x796420823305aa))) (q (q (w 0xaec119c2490d29 0x103c1e4884b06f6 0x95437c85ed02f6 0x19cc0fc824904a2) (w 0x6a43ea42519082 0xdee07784070577 0x5140f2865904a2 0x11744208639073e)) (q (w 0x6cc44141458876 0x12cc25a82290d86 0xbac3df41e590d2 0x6cc1868311071e) (w 0x79441d82d300ce 0x20dc15d40679082 0x7960d48007018e 0x219a08fc841023d))))) (q (q (q (q (w 0x15fc1fd84b30fb6 0x15414885170482 0x1cec0f2864d0e1e 0x5ec28084f10352) (w 0x18140ac826e83cb 0x47c37c85ed03ca 0x19cc124839f0196 0x13c428080670cb2)) (q (w 0xdec08f42519082 0x90425984f6823f 0x1c0411982710792 0xe7c0f2860502b2) (w 0x17b40bd84f10352 0x92428086730df2 0x6ca0f2c8410cb2 0x3bc41d82bb0962))) (q (q (w 0x19c128811f03ca 0x210428084f1073e 0x47e3f8883280cf 0x19e42080670c71) (w 0x19a0f2c8610a6d 0x18b2033c1450876 0x65c04980671082 0x24e27f883e80cf)) (q (w 0xe64010875b036d 0x12d411382530f8e 0x1db411c80eb1076 0x3ae0d4818f050e) (w 0x24c31641458126 0x19e0cb8067028a 0x1cca0a2c20704f5 0x1b0a119c407032a)))) (q (q (q (w 0xe6a128c2c70586 0xb9c0a483350266 0x1a243ef86c303fa 0xa440d784b3096a) (w 0x6a40b8826d04ca 0x96412f85148267 0xa9c0a282ac835f 0x966341833c828b)) (q (w 0x130c27883e50c8d 0x5140e1882884bf 0x70e00281458842 0x8cc07f839104a1) (w 0x9463e082f1088a 0x65c03387af0be9 0x65e05f856480cf 0x6ac23e80bf0c99))) (q (q (w 0x210c1198429034a 0xe9c23b82dd080e 0x18143eb815509b6 0x1c342ef843b0fae) (w 0x1d3c13c856b0ada 0x35412281010f5a 0x210431c426f80ce 0xa42137c26f0523)) (q (w 0x9bc29886850f5a 0x144a137c06701aa 0x110c26d8477080e 0x9e42b686650bbe) (w 0x35412287ad083e 0xb9e06a8596858f 0x1f4c01e803b0de9 0x664203874904e2))))))))) (q (q (q (q (q (q (q (q (w 0xf441d285210a3e 0xe7c16386390c66 0x914080815509ae 0x18ca01dc2fb01aa) (w 0x1a1434187ad067a 0x354137803b0a62 0x97c33b403b80ce 0x199a137c84104bf)) (q (w 0x107c3008665111a 0x6e2175c0d50e9e 0x6e610082a308ea 0x6e415686410939) (w 0xf2427584770876 0x1f34339835f07ee 0x199433b81670986 0x14dc2e485330abe))) (q (q (w 0x14ec2d785390af2 0x8dc0cc823504e2 0x9bc17585310d0a 0x19c06a82450076) (w 0xa8e3e587748373 0xc9c17f43358cce 0xd640c483f905c2 0xf3c2aa85570a9a)) (q (w 0x73c156437b8796 0xe920e7c25b045a 0x15340c4880b06f6 0xdee06a87950aaa) (w 0x1dd433583c90e25 0x73c1bd86710f9a 0x91411b841102ce 0x9dc139827101aa)))) (q (q (q (w 0x9c406a8335046a 0x16bc0dc837b846a 0x1a1434185870af2 0x14dc29c853b0abe) (w 0x91417585330a62 0x6e6033803b04de 0xe6626188790e4d 0x1f341e487130c6d)) (q (w 0x16bc11a827109ce 0x404298853b0d0a 0x18cc31e84c30732 0xec13781b90c76) (w 0xee033824501aa 0xffc18882cd1095 0x19642f6843b0702 0x110c18e84c08373))) (q (q (w 0x107c01d82c70372 0x58c0aa81030086 0x19c06a82450202 0x6e413782ea8373) (w 0x3720dcc067048a 0x15542a681890062 0x19940b381cf0063 0x14cc2af84110cda)) (q (w 0x9cc29c85790d06 0x91411b823504ee 0x14c434287ad04de 0xb1e03380d50372) (w 0x91411b86710061 0x9dc13980d50f5a 0x59c0e782a3046a 0x9c413782c7066a))))) (q (q (q (q (w 0x1a0c2bc82350f5a 0x14c429c855f0d0a 0x35420881b90a66 0x1d22018c067048a) (w 0x14840cc82d51106 0x9be1e882e68373 0x404393838b0371 0x18ec1e8826f0a62)) (q (w 0x18c422186330972 0xec01886390522 0xc6033824501aa 0xee2b685df09b9) (w 0xd040ff882d029d 0x15f42ad41b98686 0x7ac0e8820b0866 0x124424e849b045a))) (q (q (w 0x15742e2818b08ee 0x118413781bb0852 0x20d417d844505e2 0x19cc0dc800d070a) (w 0x160403a83530a06 0x20c3528099013e 0x88432681ab0e1e 0x17b413584bf032e)) (q (w 0x5540ad81650c0a 0x104408181010086 0x135c150824501aa 0x14c20dcc1370cca) (w 0x19940dc81d184de 0xe433b41b9826e 0x19c01880930372 0x14cc2af837a8063)))) (q (q (q (w 0x15e429b85870d06 0x1eb429d85af0a72 0x35420f85310d0a 0x189422086b08373) (w 0x1a143d681b90c26 0x35430b841f0a62 0xc403386210f02 0x18820dcc0310c1a)) (q (w 0x1eac165420b8062 0x5f420084050fba 0xc410581b909fe 0xa4601c862482fb) (w 0x76c138803b0469 0x56c2f185f904d6 0x40c080804f02aa 0x7441e8803501aa))) (q (q (w 0xc430b829109fe 0x5f410581b900ce 0x82c27f80311102 0xee2fa80318372) (w 0x40e3eb84430bdd 0x176c2cc842b0e91 0x177c2b6870b0332 0x40c2f985f10f32)) (q (w 0x19e03380310076 0xec03380930bdd 0x10dc2fb40678062 0xc6018803b00ce) (w 0x17ea01dc00d05e9 0x20ec0994067823e 0x40e316843b0466 0x1f0415d803d09ed)))))) (q (q (q (q (q (w 0xea01ec43b080e 0xb5c21384250692 0x131c262839b0e36 0xee21d8407095a) (w 0x18a42ff81710079 0x12c41cb411f8b4e 0x5f621f87210c6a 0x19c128803b09a1)) (q (w 0x10ec20388310bf6 0xec08184d080cf 0x10ec203883105f6 0x2b426b80b300ce) (w 0xea081c39f0062 0x4ca01dc4ad01fe 0x10ec31487c1075a 0x2cc0338103023e))) (q (q (w 0x20c401d84d109ae 0x169c1cf843b080e 0x1812033c031015a 0xc40598067110a) (w 0x2cc2fc40678cca 0x47e0bd85b28207 0xb5c006800f0581 0x19c310413385b6)) (q (w 0x6e6124863880cf 0x7460d4843b0e09 0xaf438685dd10e1 0x5141af83570a5a) (w 0x15c42d1845707ee 0x18e433981d102ce 0x1044316866d0c96 0x17ea0e8c3d10372)))) (q (q (q (w 0x5f430241db8ca2 0x2cc05681d103b6 0x19e31080670062 0x70a0bec2c9049d) (w 0x2bc05a80d301f2 0xbc425886c28387 0x74622285b9072e 0xbcc1ed81330739)) (q (w 0x10ec3e0803d0576 0x135c1cf8171080e 0x2b4059860503a2 0x124170828c807b) (w 0xc401e862c83a3 0x188403384d70a1a 0xf42808664807b 0x1284269403d80ce))) (q (q (w 0x12c4423842504ca 0x6a43028397095a 0x2cc056862d087e 0x188426b83f10a1a) (w 0xf60188067007a 0x1b1c26884710075 0x18b407586208077 0xe3c383403d807a)) (q (w 0x200406e4067898a 0x27403a85c10916 0x210c23e820f010e 0x21240b884070876) (w 0x15ac38683c900ce 0x14d42f686050f5a 0x9e4339865901aa 0x5c409c81a50cca))))) (q (q (q (q (w 0x196429a85ed0cca 0x181406a82790ce6 0x15ac38685a7074a 0x1c3419e80d50f5a) (w 0x35431c87ad0ad6 0x2b4310822f0c4e 0x35419e409d8166 0x76e432840281d7)) (q (w 0x3ac33288850c41 0x18e43d6856b0e1a 0x354059809d0c0a 0xea04ec03d0062) (w 0x1b4a01dc26b0a0a 0xf4406a84d70a3e 0x41425f88508417 0x181c016802f0c9a))) (q (q (w 0x9f40b781970a42 0x35413785310416 0x19941e882450f2a 0x9ac208839f0076) (w 0x27405686050c42 0x2bc05a80b3007a 0xee3d7802f8062 0x185c01ec4fd0c5d)) (q (w 0x82e01d802f013b 0x184c0e1835f0d6d 0xd4307860d0c3e 0x1a8422c80f907a2) (w 0x8ce3a9825907a2 0xbc416983910585 0x11041878311072e 0x158c1a9861304a3)))) (q (q (q (w 0x59c08283f70086 0x168c2988035015a 0x9f611983d10c1a 0x70e32a863f0385) (w 0x12c41c887630589 0x9441cb839d0042 0xd7c0e140218882 0x4e40e383208387)) (q (w 0x94630185eb02da 0x9441af81c30c61 0xfdc1a980210fda 0x168c13e80cb01f2) (w 0x2cc05682330ae2 0xc430583d1006a 0x10f4105803b005e 0x96404e41c3805e))) (q (q (w 0x12d413488188417 0x196c164839b09a2 0x13fc25d8213085a 0x84e1af860b07a2) (w 0x17fc135816f082d 0x1f14315423389fe 0x3ec07c82330426 0xa84350820b0196)) (q (w 0x2741e884ff0f22 0x7c207cc0ad0166 0xfdc0aa84ff021a 0x3ee2d183d106be) (w 0x17ac13581810c85 0x1dfc07d862b0c06 0x3ee2d183d109fe 0x6040aa87170bcd))))))) (q (q (q (q (q (q (w 0x195c2ff826b03e2 0xf4407c85a301f6 0x13fc3c880b3013a 0xc401781c3087a) (w 0xb743a4403b8076 0x125c26d409d8602 0x27424c84da81f3 0x65c008409d81f2)) (q (w 0x197c12a8829097e 0x3f404e401182da 0x69400882a505c6 0x17a40b6813903d6) (w 0x2bc05a80ad0a6a 0x2cc3008795048a 0x15b42ef85690b0e 0x24c31982790f5a))) (q (q (w 0xd0c330401181aa 0xe7425882cd0a26 0x443298021072e 0x1c341d283c900ce) (w 0x24c31987ad0ad6 0x91406a80ad0886 0xec30b80b30c02 0xf43318031005e)) (q (w 0x5f417f4011805e 0x181c01682e10fa6 0x3ac2ce856d046e 0x179409c81eb034a) (w 0x55407e872702ce 0x2b41cf835f07ee 0x160c049879501aa 0x9bc2d1877f05f6)))) (q (q (q (w 0x18da04ec3d10822 0x2bc05a809d0fb2 0x276049824501aa 0x108c2c6848b0ef5) (w 0xc14258838f059a 0x18c40108397073a 0x2b42218093013a 0x8606a87d909ae)) (q (w 0x8406a87d90c19 0x4cc24588568127 0x12b4262839b0bae 0x2b42fc826b09a2) (w 0x24c27f80210166 0xec018802f0022 0x1992008c02f087a 0x21e2010c01104be))) (q (q (w 0x1dac372402f8986 0x19da01dc4c3056e 0x2763dc80938022 0x20ea075c0b30c09) (w 0x12d414d823b0fca 0x24c07580ad072e 0xa740ff40f98062 0x12240d2820f010e)) (q (w 0x4ca07dc16d0272 0x9c41e484eb090e 0x188207ec5350d2e 0x59c07e85ed01f6) (w 0x19cc316863901aa 0xe5c1ce838f01f2 0x99c0dc84c3015a 0x24c018802101d6))))) (q (q (q (q (w 0x4fc0a0813c8043 0x122403c824104ca 0xbc416185c109c2 0xe3c36185cb084a) (w 0xe5c25a84b10722 0x188401d81a9088a 0x3ac0108659015a 0x72a03cc0930062)) (q (w 0x994269875d08e6 0x172c27084890b82 0x12d4258838f0a26 0xbc2618445072e) (w 0x19640dc80ad0c42 0x1e431680d504ce 0xc404980eb0042 0x1ebc3124021813a))) (q (q (w 0x40a008c0110042 0xee276883f0076 0x149203cc02f0c01 0xfdc13b85a30c0e) (w 0x9541e482e303a2 0x130c15b84d108be 0x17f4393824501aa 0x17ec2ff835f0072)) (q (w 0x2d405984110c06 0xbc3978795015e 0xf427680790f22 0x1f0c3e6402f8166) (w 0x13b4261872f005e 0x8401880110076 0x127c29780b88023 0x4e200bc0170f2a)))) (q (q (q (w 0xf34371402182da 0x17d2017c45707ee 0x1ebc2f740318022 0xe8a018c0110062) (w 0x1a8a01cc4df0eae 0x31439b403b80b2 0x1e6041809a807b 0x1882031c0631099)) (q (w 0x2f4062864d0076 0x9c34c864c8077 0xe5c1ce810f0722 0x2112013c0310076) (w 0x193201dc0bd018a 0xe5c1c8839d05b6 0xc406f80310076 0xe52013c665004e))) (q (q (w 0x3c049c2c50582 0xde404ec00d0012 0x140420287dd0d22 0x1ebc30b40b982ee) (w 0x61a013c0270f02 0xf042e040df8036 0x56c059869481d7 0x8e207cc0d5048a)) (q (w 0x1bcc0a840fb896a 0x3f604386af0292 0x40e2f6804f0cb1 0x3416280c90735) (w 0x11bc099800f0012 0x130c14e87c2821b 0x4f60f281068273 0x13520a0c71f0601)))))) (q (q (q (q (q (w 0xa3c240417d8ba2 0x70e17b8350830f 0xb120e8c36d07f9 0x8542e841e5801a) (w 0x7fe1e283f883e3 0x56c345420b86b2 0xa9c10387108427 0xd740ff4215855a)) (q (w 0x8ce28c83c683ff 0x8e616880c30739 0xfdc1fa83c30c9d 0x6bc13b885c8483) (w 0xc420d7c52d042a 0x946168806d08a2 0x85212fc0d71019 0x6ba134c52d1052))) (q (q (w 0x3541db41af83fe 0x9f6277848284df 0xa3622882d10615 0xa320f2c00903c9) (w 0x20242d14291900a 0xa9622886f68547 0xaee198832f0811 0x4e627881390e95)) (q (w 0xc1a15ec38f0991 0x1df201bc311006e 0x1c442aa800504be 0xb941d442c384e6) (w 0x1dcc0cf42c781a6 0x11e42a7419f85be 0xb3613f872c8597 0x18e2169c2210995)))) (q (q (q (w 0x189216ac4fb0a06 0x186439c861f0df6 0x67a16bc39f0c2e 0xb5a0cfc6830b62) (w 0x3a429842d789da 0xb9e445878a85c7 0x1e2c17382d70c41 0xb5e20d87890c26)) (q (w 0xdba173c065101d 0x3a435942eb87c6 0xbce0b483f685e3 0xa7a17ac5cd0939) (w 0x1bec334429f83f6 0xabc37485d085ef 0xc06160869e855f 0x482182c42f0ffd))) (q (q (w 0x7ba090c4c704c6 0xe5201fc435007e 0x3a42d141ef8266 0xc2e16f873c860f) (w 0x92405986d10e9d 0xc761938838861f 0x13aa190c46f09a5 0xcbe274850f0986)) (q (w 0xcd610481630559 0x1b72141c4550505 0xc7c1414343819e 0x15bc32683170636) (w 0x164c27687968507 0x16b43c086610b9e 0xc6c18085a10f5e 0x1644141831f062e))))) (q (q (q (q (w 0xeba141c64d0ade 0xf5c1d7430187ba 0xc7e02b8078862f 0x67e0268049033d) (w 0x262014c029111d 0x1eda1a2c0a1068a 0x89c0e5434987ce 0x5ac05d43519032)) (q (w 0xd661eb87b68177 0x4d21b7c4fb08a5 0x1242884135823a 0x6541524049809a) (w 0x168c0cf86fe86f7 0x16e032805a833f 0x1e2032c50302f9 0xb44373407980a6))) (q (q (w 0xe06062870282fb 0x138a1ccc4ef0e45 0x130c27387c303f6 0xc7a1d6c4ef03f7) (w 0xa0440b431f86ee 0xcea1bbc16d0c92 0x60c3c140238046 0xebe14185948307)) (q (w 0x8a1dbc1330811 0x8e19c83370666 0x1f420ebc22703ad 0xc641f743378166) (w 0x4740a74319862a 0xa262798288829f 0x1ba20c3c4f9030d 0x5fc0604285850a)))) (q (q (q (w 0x48614081208183 0x1e8a0bfc393062d 0x10bc2a542818a06 0xce60b68516862f) (w 0x9ba165c42f0595 0x130c190426f848a 0xe4e192859e8643 0x6ba134c24304d1)) (q (w 0x241d741af82c2 0xc7e03a831e8783 0x1aa1e3c26509a5 0x91c27a406b8442) (w 0x177c3d8424784f2 0xf5e1c780fe879b 0x1012161c19b0585 0xf2c36043db82e2))) (q (q (w 0x12b43c384ea87bb 0xd561aa83f687df 0xf961f2817107fd 0xccc1c283410295) (w 0x20c029809f0132 0x5fc180800c8133 0x87c352814e8297 0x2fc1d7414f8c92)) (q (w 0xbd4156417f818e 0xa0a17ac209043f 0x1b6a141c5070716 0xe92180c8290e22) (w 0x82443f43338796 0x36417083a887f7 0x1e60b9807885c3 0x27c04d81d900fd)))))))) (q (q (q (q (q (q (q (w 0x3c00683c080ff 0x76612286868137 0x1eb21b9c3730135 0x3cc30583cd0ada) (w 0x11e427f860d0196 0x1d6430c84fb0c3e 0x12f431184ed0c4a 0xea62e7862481e7)) (q (w 0xad21e0c3ed0a39 0x19414582b903e2 0xa2e1e7835483e3 0xd560a9813102a1) (w 0xf360ac80b3039d 0x15221f6c4510c41 0x13c19b43fd8a5a 0x15c030864c809f))) (q (q (w 0x18623b821e80af 0x214a19bc36706e5 0x17b21b3c35306ca 0x5bc1b2836706ee) (w 0xba41da800c82df 0xd6400742ef85de 0x3e3cf80a705d2 0xe3400781b30191)) (q (w 0xb0407382ee801f 0xe343fa80bd072a 0xdfc1ef40a78f3e 0x141c05f814b075e) (w 0x1e7c1c680a7001e 0x1fba007c38d072e 0x112420440a782e2 0x7c205fc2cf08d2)))) (q (q (q (w 0x113431040e78a06 0x94416883110297 0x116a0b8c7a700b6 0x1af40c983750662) (w 0x12c416882a508aa 0x18820f8c171071e 0x7c60f882518e9a 0x792004c33f0011)) (q (w 0x1af41868331067e 0xe3c25882d108a2 0xa960b887a700b6 0xc3430d87090011) (w 0xb440f8814b0962 0x1e9c1c7817100b6 0x322004c0ff054a 0xe74258839109ca))) (q (q (w 0x112400482d1072a 0x1741b4800c80b7 0xe3c30d82c5017e 0xe543f2838b0962) (w 0x3602d844905a2 0x16e1c8838f03c9 0x17618d805d0fc1 0x2fe32684470ab1)) (q (w 0xf9404d887d0a15 0xf5c19b818305d6 0x58c33286050bda 0x3431c816702b2) (w 0x52e0aa80090bea 0xe2c32683ed006d 0xf5c19b82d10a0e 0x32201bc00d0cca))))) (q (q (q (q (w 0x10e417c41718012 0x5c400384e50fee 0xe7417584b10722 0x3c0aa82d1072a) (w 0x3433283d7066e 0xdc30281570bda 0xc22007c0090bea 0x3440a7834700ae)) (q (w 0x16a01bc36b0112 0xdc1ca8283063e 0x3433982d102fa 0x5942f6814b02aa) (w 0x17d4007815b0c0a 0xa34310400f8012 0x15e3da865c806f 0xb441ce801f088d))) (q (q (w 0x7c1c88394803f 0x64c1a8401f85a2 0x16bc0d7414b850a 0xfb4188414f8af2) (w 0xb4433283d7066e 0x2fa0abc01f001a 0xd9431685ed0442 0xeac35681b9048a)) (q (w 0x1bba0b2c0b50026 0x59416e828d06a6 0x19cc0ab801f001e 0x5f400485f5001a) (w 0x143442b416588a2 0x69c40f818f0d72 0x59406580d50c5a 0xfc400485f5001a)))) (q (q (q (w 0x19d40be864d02ae 0xa420b2c6210026 0x1a0c2d783f706a6 0x7c00785310a76) (w 0xa1c265417182ae 0x95412e86390442 0x18e415787188307 0x1ecc33b863b1026)) (q (w 0x92c126874710d6 0xef429f83530232 0x4ac097824107ee 0x1a842a185ab0ae6) (w 0x8b42ae85610abe 0x5402585ed0306 0x41c065862d0032 0xb440b8810104de))) (q (q (w 0xc00f866d0c96 0x1884228839f016a 0x4433481650c0a 0x3c0ab85f50cea) (w 0xe004800d0ce6 0x98c2e881a30819 0x68c0c981ca8097 0x596129840d0382)) (q (w 0xfd4096c6a90259 0x1e8416985ec82e3 0x9fc35586770546 0x914316804b02ca) (w 0x44334862108a2 0x19d4006867302ae 0x17d400181b9003e 0x205433b40038012)))))) (q (q (q (q (q (w 0x14e429d814e8307 0x6c116414f8426 0x4ae2a0855f0256 0x41c00c80150d9d) (w 0x54c08a812b0a66 0x20ec39a829b0f92 0x6e412e814f0c5a 0x4c336864b0c72)) (q (w 0x340c18673016a 0x242fa8011001e 0x130c1e583cf0792 0x55c00183d10cee) (w 0x2542f640158cea 0x174196820106d6 0x26c1fc8451037e 0xc8c1ae86210102))) (q (q (w 0x1c4413481990a52 0x3540ec8277046e 0x19b432582d10c5a 0xf3c0008013003e) (w 0xf24033817d0796 0x14dc29585310d0a 0x157c0e7853b0b5e 0x15e40dc800f0a66)) (q (w 0x181413386390a72 0xc1e88677002a 0x3433981570cea 0x600485f5016a) (w 0x20638e84b50e61 0x8643e481ad06aa 0x3441d87350536 0x19d40be864d0986)))) (q (q (q (w 0x406a841e812b 0x99c31c80950c5a 0xf4433b80150c0a 0x55c00880030792) (w 0x17d405a80130cea 0x2fa000c0570012 0x17b40358221032a 0xf442cb85a30f42)) (q (w 0x131c16686770152 0x18b4025816503be 0x6e401a824508a2 0x343398157003e) (w 0x17d433a87b50cba 0x19d2001c0cb0012 0x14f408b40158306 0x9cc1618711014a))) (q (q (w 0x1a1442d81d9029e 0x73c29886830666 0x14cc2af85390af2 0x3ec398404b8202) (w 0xa6c39a80c703ee 0x19d4261883b0432 0x18b433b860500af 0xc00a86390096)) (q (w 0x19d400886690196 0x55c00087b50cba 0x242fa866d001e 0x29600686730c96) (w 0x9742c7878d0459 0x18e40e780a503fe 0x4336864b002a 0x19a4006867310b6))))) (q (q (q (q (w 0x14e42bc85330abe 0x1a0c199853b0b5e 0x3c00181010a62 0x19d400880cb02ae) (w 0x1ed432e80090bea 0x4042988683067a 0x1ed432e8157001e 0xc06580090bea)) (q (w 0x17740f18232802b 0x1bb42d1870d08ae 0xf4423c8597074a 0xdec02e40a590b6) (w 0x26c31082d108a2 0xfdc2f6835310fa 0x19cc0ab800f0f42 0x242fa8675001a))) (q (q (w 0x96c180405d8b46 0x3d40168005042a 0x42b880570c5a 0x18e41c880af0006) (w 0x1cc4052867704ce 0x4433480cb015a 0x3c0ab87b50cba 0x34339864b0cda)) (q (w 0x17d400a80b30c0a 0xbd2016c6750012 0x66c23085ed1052 0x1d5431683c70042) (w 0x14191809b00ae 0x204417282bf0c9e 0x1a143418333074e 0x2bc0018001005a)))) (q (q (q (w 0x99c31c838f095a 0x2b439880a50cee 0x197400886690196 0x19b400781570f6a) (w 0x181400686730c96 0x242fa80150166 0x15c316402d8cea 0x9c43028685046a)) (q (w 0x19dc016847709d6 0x4433480b3014a 0x1ed432e80090bea 0x19b400781570cea) (w 0x12b400686730c96 0x32c00a80ad0e62 0x19fc238829480af 0x9c402b8571054e))) (q (q (w 0x18e4016847709d6 0x12b4052867704ce 0x2b405987310c0a 0x192c0658003002a) (w 0x19cc0ab800f0cda 0x19d40088669001a 0x1ed432e80090bea 0x3441b5809a8007)) (q (w 0x19fc10085ed08de 0x3c15388070ede 0x18e4006867302ae 0x5f400485f50372) (w 0xeec24e40158cea 0xd941048045107a 0x11dc0b6805d0bda 0x2bc12784eb0ec2))))))) (q (q (q (q (q (q (w 0x216c0808105015a 0x4007864b05a2 0x19a4006867302ae 0xc3da865d0022) (w 0x18e42e285a30a62 0x5f400485f50372 0x19c261801504e2 0x17b2016c5710cea)) (q (w 0x7ac0b68829066a 0x1431682190ec2 0xb406980cf01aa 0x192c261801504e2) (w 0x3433980010cda 0xc3da865d0022 0x17d40dc86390ae2 0x5633a80670012))) (q (q (w 0x18b40e383390bd9 0xf4420988570f42 0xfc400a86770a1a 0x19a4006867302ae) (w 0x17d43da865d0022 0x18e42d180030012 0x34c1a140158cea 0x9740808107066a)) (q (w 0x6e400a86050166 0x3c32582fb0c72 0x197400485f50002 0x15c400686730f6a) (w 0x52c03540158a62 0x17b4080803508a2 0xf4412087a10f9e 0x9bc31681df0cee)))) (q (q (q (w 0x3c336864b0166 0x242fa80010cea 0x19cc0ab87b50cba 0x168c2988003001a) (w 0x2140b7402d802a 0xee404d84bf075e 0xd5c1c9887d0302 0xfd43d083f70bda)) (q (w 0x99c135867707a2 0x54016860502fa 0x3c336864b0b46 0x343398157003e) (w 0x197400485f50cea 0x19da00ac0030f6a 0x35431681df0f3a 0xb412c8182805b))) (q (q (w 0x19a4006867302ae 0x242fa86750022 0x5435087b50cba 0x8b40ff83fc805b) (w 0x14ec103855f0b5e 0x9743a7872b0a66 0x7dc04040458166 0x1cd404a8219018e)) (q (w 0x96433b84c30006 0x1a0c19980450c0a 0x44334885b002a 0xb431c81b90cea) (w 0x55c00087b50cba 0x242fa866d001e 0x11600686730c96 0x96c231806109d5))))) (q (q (q (q (w 0x334189864f040e 0x2bc138819d09b2 0x1a4c11b819b04e6 0x18b2025c85b0096) (w 0x19dc261804b008a 0x19b4325833304b2 0x19cc0ab8001001e 0x19d40088669001a)) (q (w 0x1a0c34287b50cba 0xb40dc8639002a 0x7fa022c0090bea 0x1a02025c3c5025a) (w 0xf0c327805180a2 0x24402587f302e2 0x4c4302818504ba 0xfc4336864b015a))) (q (q (w 0x4542fa81b90c72 0xa6c3dd87308097 0x1d840a9804b00af 0x130c39a829b0f92) (w 0x3c006867305f6 0xc33a801102ae 0x18b428887cf005a 0x33c24f852701aa)) (q (w 0x114069864b0002 0x242fa87b50cba 0x78c35a85788007 0xf44025c479028a) (w 0x1f3c00280030cee 0x6e402280d3019e 0x54350802d0c72 0x4007866d0c96)))) (q (q (q (w 0x19a4006867302ae 0x19d43da865d0022 0xc4a001c0090bea 0x136442783230cfa) (w 0x19a416380010fd2 0x19b432586750022 0x1ed432e80090bea 0x5600183c902ae)) (q (w 0x8a016c3fb00a1 0xd4c19d828d0a36 0x15c33f80ad005a 0x18b4427829b08de) (w 0xe8c06580d505ba 0x19dc26180150666 0xbec31c81b90096 0x7c007866d05a2))) (q (q (w 0x1364350800d0ce6 0x1fa424f8527000a 0x1a0c163864b0002 0xf2433a80110cd2) (w 0x55c3da865d0006 0x1a7200ac0090bea 0x13cc14483e9021a 0x1d1c33b402384ce)) (q (w 0xb635083c90ce6 0x14ec13780230c59 0x99c30282410b5e 0x1fa426c8015005a) (w 0x19b43258683058e 0x19cc0ab8001001e 0x19d40088669001a 0x1ed432e80090bea)))))) (q (q (q (w 0x59200ac0030792 0x18b4080803508a2 0x2cc120826f0f9e 0x99c355860504c6) (w 0x19d400f866d0c96 0x542d185310002 0x1ed432e800d0ce6 0xc1e480090bea)) (q (w 0x26a011c00f02ae 0x49c43e82330772 0x1f3c120402d801a 0xb430280b30e9e) (w 0x6e4310828d068e 0x19b432580230c72 0x14c433a8001003e 0x1e842f6845707ea))) (q (q (w 0x168c1fb835706a6 0x197400485f5002a 0xc1e4800f0f6a 0x60ab800d0ce6) (w 0xb402d80c90e61 0x1e141a3800b000e 0x418c80370012 0xfdc2f6835306ae)) (q (w 0x168c1fa84570f42 0x4400183c9002a 0xfc433a87b50cba 0x19b4007801f02ae) (w 0x24339864b0bea 0x1801a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2031817),(2,1823994134176776196),(6,1974473),(11,1033125766064871907334),(16,1139506373773656209),(19,139103723847767),(20,1351813),(23,65803925514002631188525785215066701853),(24,139103724306519),(25,87971199090823),(26,1376313),(28,7748727289405614060789395989651518),(29,136349710737557),(30,1253509),(31,140203907670151),(36,14647043593583743614985),(39,10330505474838418890769),(49,1116985626589282441),(50,139104395731118),(51,139103120875677),(60,936832844864520327),(63,515044717463179285298995593348),(69,102266125279367),(73,9798992004),(76,4868332962466785707417612168863879),(78,14631420108),(83,9445818456959444689053),(85,12282208403),(92,139104395993241),(93,122056328028307),(96,846763051877277829),(109,136349710737540),(110,1540278906014588953),(111,160531650748429),(114,855784545856987271),(115,139104395731104),(116,1860043277261791305),(117,75567014310889463180001434),(118,136353871487108),(120,9445881522749135487159),(121,136903627440279),(124,3579091736497072873497),(126,42207532655818064223487422742362464392),(127,1720521),(129,1117002668414541833),(132,10268844167),(136,100616052613256),(143,1139543211977195665),(144,1139516821147631763),(146,39881687938962269401209586782362058898),(149,1032460128717480836091699429381),(153,14631420101),(154,6936818032816577216652),(155,139103321989289),(156,140204712927443),(158,2109568691251538389290972765913096),(160,2109568691251538389290972765929480),(162,1000352270494138392211066650656),(188,1153060605781270673),(191,131951932645510),(195,140203907473601),(196,1324114368627269638),(203,103364831715475),(207,32245539652575823152344804815021736145037803388953),(208,178125984538628),(215,3925366735148544090211014647609288722303344669),(216,1139548711078707401),(217,1720453),(225,4827783005190447967763901656973446),(226,32040297616812779986280454),(229,12483674284),(231,96725429056284504185110548),(232,140753663434959),(233,7464206541841990579492301730054210),(235,860288146155643045),(237,77380403125888047004614813),(239,1148557008100139191),(243,1067448230181314708),(246,906265805156997957200971833399),(247,14631452878),(249,1144046262788145329),(252,140204712927415),(253,140754603188446),(258,15089945617330784911409),(261,12986944719391476154397),(265,693275741660924309344107044884),(266,8194885795656482901274490455908384),(267,8892267488468502978696),(271,2292184664665230442980263334379552),(281,32039965719552235623956508),(284,13490167961),(288,8276094662233603991441753449431069),(291,314467903028403933861705359382),(296,1646760),(303,14647106643980540108804),(304,314470925933311835585707712529),(306,139100905914525),(307,140204712665245),(311,10330568524683647623193),(317,14905541226988472623148),(318,1148557009375445149),(320,139104395731101),(325,12986944724889437282336),(329,140200551833772),(330,17114325164),(332,194069641347094),(335,9372022455321329352886),(347,140754603188397),(349,127558517137613),(350,17114554525),(354,116008275722372),(357,15237582624166085582921),(362,141304224686144),(363,77380587629366376003862615),(368,12617996332615961337863),(369,1265568126448885833),(371,110511187476613),(376,31133418946813199999639584),(377,12986944728737795022865),(379,74961886890400196617494601),(385,1540287703248609302),(386,99136086636478846428848196),(387,1589827299619561545),(389,279805582297442755326731616278),(391,31133049917344035582976022),(393,15053020595190753755202),(395,13208440776058034905161),(396,1144037465621446861),(398,12101532537847171063878),(400,140204712763580),(407,631424382291869182459486142654),(412,8191178622027387027601),(418,7637744768020833730696),(420,14698602646),(433,84632555442419901915144214),(439,139104932995273),(446,72845344589573134576918664),(448,10268778629),(452,1080987069898621072),(460,140204713058509),(468,76772988160501108255154249),(469,232759024105024499357919133716),(470,140204713058526),(471,131951194325124),(473,118211594543254),(475,1062977070576648398),(480,9408771827179080302737),(486,96725429056284504185085977),(492,9408979024647776108616),(493,140752589553821),(494,3579082731498989207584),(496,1148554259522642124),(503,103372566488501108851007558),(509,279803768797969806450428936209),(512,140752589643936),(513,9445849982155896750237),(521,38387195238940657437827097),(551,1148518521837527190),(562,200118431744044),(573,14499618272979467206722),(574,9334836222200934277268),(583,76473782246383603732947092),(585,1144045712428351662),(626,15571107973),(648,1787965337157812228),(654,8191286718314249896081),(657,3547445),(661,3481873),(662,14942340130748496445506),(668,3514649),(669,3547417),(670,3318043),(672,3416349),(674,3547421),(675,3252517),(680,3350823),(681,3252549),(682,1783483730447679532),(683,262470492037476332793191841836),(687,3416373),(691,4685896367175817945126),(694,3547447),(701,3547457),(706,12138466567739165966416),(708,3514697),(715,227055460081686),(724,279807698323500492044639010848),(725,3514721),(728,3383655),(736,136354073264332),(739,1116993323170717828),(740,3481969),(743,4685981958111478079561),(744,139101174472878),(745,11363464596170393853957),(748,116010759012502),(752,88520953921552),(772,9335137996365679403184),(776,1148518522240204950),(782,4685968444013859758102),(797,17248010304),(802,106389641527147772022104089),(806,136349240836228),(823,1720444884026400827),(829,1540287703718486089),(831,139105000063037),(833,3383639),(834,3383607),(838,1720444884228038718),(839,140754468946161),(840,140754468872411),(845,8191210140627239051399),(846,140754603188460),(848,3383679),(850,12953575596),(851,106113140965512),(854,29319919505397767626555414),(859,1445708813008764960),(860,140200014823574),(861,140200014921878),(863,227055460081734),(866,13023694084103609974816),(868,127558516768877),(869,14094541001),(870,1720444882952658999),(876,11363487116369902993428),(879,1153061705292841113),(880,72846303991423745291264150),(888,4685909891720205828118),(890,628941247698974383220416757902),(893,4685981958111276752969),(894,3449161),(895,257520848017045989606123896840),(901,1396185707835744294),(902,3514711),(904,14905446628856175190060),(906,12987016787981905764384),(912,1153060609002422429),(914,1139538264241578148),(916,160950945671164970507236966408),(922,1148555359906676919),(927,4868332964281059952614886513688712),(928,986391683225854100),(929,99136086640974748803276808),(930,8191178622027588354190),(940,2040039),(943,1153061708313141438),(944,631424986754742959875395158166),(947,1139540459775164573),(948,963883583378350223),(953,12618036865012607426579),(956,6493974569610130817159),(960,16980582625),(969,19647332235249631732432918),(973,2039977),(980,74961665529471312706854985),(981,140754468610253),(985,96717644530288698296041501),(990,140204713017569),(999,15089828501747556081668),(1004,4685909891719199383574),(1006,140752589545632),(1009,1148557009173881015),(1010,1286277),(1017,119687567288493311217205314),(1021,1153061707239055513),(1025,1540282755446136851),(1038,7305658333200229924999),(1040,111225344864159681416372293),(1041,9408956501705730130095),(1042,1860056471401144375),(1043,59243416400319521383055493),(1045,6494042131851214160008),(1047,12987016787982039916561),(1053,136351724003460),(1060,1117016417277452433),(1061,136354543165644),(1063,140204377366732),(1067,140754468323485),(1068,123706400776327),(1069,34155954870289456265691158),(1071,9445746397715132317841),(1078,34155733495837677100400657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2301302,get4 s2301302 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2301302 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x7ba001c36105e5 0x261c683e707d6 0xe3400480f30761 0xdbc16b40098c42) (w 0xea2005c61f09f6 0x1e0425e861709da 0x185431087590c32 0x2c12886130012)) (q (w 0x188c31080090c2a 0x2e13c87b28013 0x22007c08d0081 0xf8c42f4011841a) (w 0x7e09b8008802b 0xf6c06a830f0c09 0x2e42e085f506f2 0x1a44013866903a2))) (q (q (w 0x129a011c3f10a02 0x354123402d88d6 0x11bc1f081fa806f 0x15c2020c4f10f7a) (w 0x4242f64045904a 0x2f4326804b82ba 0x14606280c30c0a 0x8c33482cb0ce5)) (q (w 0x1b341e88665004e 0x9e415385710d42 0x30c302825d0cee 0xbfa011c0510486) (w 0x6c00c812f07e6 0x82c3f9825f003a 0x1bf42d5867b0db2 0x15e434185410abe)))) (q (q (q (w 0xa9c2b885730aea 0xb7c121825d0f26 0x155c0c6825e8033 0xe9c33d83cb0fe6) (w 0x16ac36c820b0516 0x15cc2bc86830abe 0x9dc16f825d0ae2 0x13a200dc01904e6)) (q (w 0x10bc23b867309de 0xe9c1188419083a 0x16c4341827105be 0x192c33680190792) (w 0xf7202bc6830cf6 0x82c14585570786 0x15c2ae85a3039e 0x6413b82730036))) (q (q (w 0x90c336864b05be 0x6bc1e583f68033 0xd7c2b885a30516 0x15e0b980988037) (w 0x19cc10082090bda 0x87c0ea846480b7 0x14b42de85c303da 0x82c14583f90786)) (q (w 0x15e42af85ab0db2 0x1a1402d82ad0ae6 0xfc339835f0036 0x192c17d80190cd2) (w 0x193412e80ad0cda 0x181412180c5017a 0x199426b80510186 0x2200cc0230082))))) (q (q (q (q (w 0x6e153827101ca 0x1fc03b83190e89 0x14c0b9808300f2 0xc1fb85ed06a6) (w 0x171c1cf867707a2 0x39431040238cca 0x15e42d580230536 0x18b405e864d0186)) (q (w 0x134a01fc0c50032 0x130c22781dd03c2 0x16c37086688083 0x8c1e885a301d2) (w 0x8040db80410cee 0x3940d382710552 0xfc00d803500c6 0x2f432682fb0cca))) (q (q (w 0x171c061860504ba 0xe7c06280190c5a 0x193442c80088033 0x12c00c80c5017a) (w 0x30c05e86050c9a 0xcc1624019818a 0x641cb8391007a 0x66071865d02e6)) (q (w 0x6e00c82390cb1 0x22011c1930011 0x6a400440338896 0xd940af83f8806b) (w 0xfe0348008807b 0x10632e82f70ced 0x1472025c43f0011 0x704004405182e6)))) (q (q (q (w 0x16602c800880a7 0x2202dc1ab0011 0x36c34d405d834a 0x1e6c00440618c9a) (w 0x1a616a869080c7 0x19a2035c1bd0011 0x69c0044077885e 0x18140ac85f480f3)) (q (w 0x2060dd800880ff 0x52042c22b0241 0x1d64197401582f6 0x24605b812a811b) (w 0x2204ac36507f5 0x87400440998436 0x2960c880088137 0x22054c2230011))) (q (q (w 0x89400440ad8876 0x2d61088008815f 0x2205fc20f0011 0x17c004406d80da) (w 0x15602a800880bf 0x22063c1a30011 0x6fc00440c9836a 0x26402f80a08013)) (q (w 0x40c3a140cd80e2 0xce2068c6590bda 0xc0c31683c90196 0x37616f80dd0cf6) (w 0x8f413884b30071 0xd42cb80cb047e 0x139201cc6a10d06 0x22071c0ad080e)))))) (q (q (q (q (q (w 0x2611f823d03ae 0x89c11f80c70395 0x24a072c6110526 0x1aec35c822900f2) (w 0x474045809281e7 0x22e0a681510236 0x1aa07ac0550ef1 0x1dcc02440098012)) (q (w 0x1cc04c81e880d7 0x8c20540fb8046 0xe04049402388e2 0x406114805980b2) (w 0x272082c2050625 0x11c407d40898112 0x7a4198838481f7 0x28603980a1068a))) (q (q (w 0xeba084c46f0f79 0x24a02ac05500be 0x22404f405f818a 0x39a044c16d06fa) (w 0xdc404e40e782ea 0x226057837d0112 0x22a086c0c70ba1 0x22e0378073052a)) (q (w 0x8a044c16d0111 0x119c26987670956 0xaec04e411584ca 0x12a425284ab090a) (w 0x236243808c813b 0x3b41a483b30265 0x3b61c681b3072a 0x1dc08bc0010cb1)))) (q (q (q (w 0x90c022800a823b 0x9b407d404584ba 0x24c01280a081f7 0x4ec07a811b00aa) (w 0x9b40e3816d0042 0x272012c0730132 0x20aa039c68f08ce 0x1314039409d817e)) (q (w 0x194054868f0066 0x740d0406585aa 0x18e400f8674803b 0x196150806480e7) (w 0x3d611f810d0565 0x27413281350395 0x26405280a0821b 0x1bc04e810d04ca))) (q (q (w 0x27603180ec80df 0x19d2005c25d0015 0x1ea433440a18062 0x27432e8031003e) (w 0xc942c2831c81db 0x3b408b411b8656 0x19dc33986750c72 0x51406e807e81db)) (q (w 0x16d40e6857b0e1a 0x1a3418b827b0b6e 0x92404e865d0cda 0xa441340dd8bea) (w 0x3bc41d817f05b6 0xce2014c0ab00aa 0x17b2014c02901f6 0x19bc082826101ba))))) (q (q (q (q (w 0xf5429680ed08f2 0x19cc2fa86590df6 0x197433a80310cd2 0x192c3368677013a) (w 0x344014807e80ab 0x176c2bd86fd028a 0xb7c12480550bbe 0x47401b862d0792)) (q (w 0x1bec1ea852d01da 0x19a433985f50cb2 0x27432e86750062 0xa6325866d0cee) (w 0x16242e288210609 0x10541ad85b50b62 0x47416f84790052 0x19d401886690cb2))) (q (q (w 0x27432e86730cee 0x1bec08b40298002 0xc4334802907a6 0x197433b86730cea) (w 0x1a0c0354029813a 0x84c0a087f30a62 0xb7c12280d501f2 0x16a201bc0b302b6)) (q (w 0x77c3f183c908ee 0x1a7423080370c5a 0x1974336864b078a 0x274133860502b6) (w 0x196400f866506be 0x1560bc862c806f 0x16bc081853b04de 0xd7c01b87150dfe)))) (q (q (q (w 0x181433282df02b6 0x99c00f8669023a 0x197433a863b0062 0x18e401484d70ce6) (w 0xde2fa809d0cb2 0x1ae04e80a10cb9 0x401b40d18cd2 0x1a0c1f78362806f)) (q (w 0x162c2c184770a76 0x354119831d0236 0x37414c864481bb 0x18140818025052a) (w 0xb7c18781410796 0x192c32c835f0616 0xfc412480290cda 0x18b406a866910b6))) (q (q (w 0x19742fa803702ce 0x19cc04e8675023a 0x90206ec00100d6 0x1243e787f3060e) (w 0xf14067813d009a 0x59c12480b3061e 0x46a026c2df06be 0xf3c39a823308ee)) (q (w 0x13417883c90796 0x4740b3866d0c96 0x197416f835f0822 0x13633a84c3013a) (w 0x192c026819f0c89 0x104408e822f02ce 0x197433982df06be 0x3440008659013a))))))) (q (q (q (q (q (q (w 0xdc01485f501ba 0x42415e8822809b 0x354187860510ae 0xa543af809d0cba) (w 0x196206ec4f1056e 0x19d409c80dd01fe 0xdc31685f501a2 0xde02686650052)) (q (w 0xdc02681f90cc9 0x17b2014c6750052 0xeac1b0824500aa 0x27432e86590d5a) (w 0x170201bc01f0cca 0xf4433b81870732 0x1a4059815b006e 0x7c14086650c0a))) (q (q (w 0x17d404e865d05aa 0xb7c33a86390052 0x196404e865d0cd2 0xc541b68402803f) (w 0x7e035801e806f 0x19d405482d501e9 0x18b414380cb0052 0x18e42fa801f01aa)) (q (w 0xa4006809d0cba 0x360068028803f 0xba026c0730cc9 0xb8c0838049060e) (w 0x2cc0b3824907a2 0x3c2017c30f019e 0xbc33b84ef0732 0x18b4014866d0c96)))) (q (q (q (w 0x196400f830f01aa 0x19d404e865d0bea 0xa5c063823e805f 0xcc3f281151076) (w 0x12632e84130c5a 0x1561cc884f04f9 0x27433a80490cee 0x19940178605003e)) (q (w 0x28433485f50052 0x242017c09d0cba 0x9d429e80050232 0xf3433b827b07a6) (w 0x18b42af857903f2 0x34c06785330a72 0xc3c027872901aa 0x19b4325825d0166))) (q (q (w 0xc433486590492 0x17b40b181030cba 0xbc04e83c9023e 0x12600f85f50052) (w 0x181403380a703b5 0xa401785010092 0x14c2024c6750792 0xb442540698d7e)) (q (w 0x2bc08f82170926 0x10c0bd8383002a 0x1a402781070bda 0xc3c06a862d03f2) (w 0x924302807f0166 0xbc28085f5003e 0xc433482df0052 0x196404e865d0cea))))) (q (q (q (q (w 0x19c2e040158092 0xcc304401f9096 0x1c8401b80b5003e 0xa40178501002a) (w 0x3a006c00d0cea 0x1bc433b400f85da 0x442e882b4802b 0x13cc36f8175051e)) (q (w 0x72c04283ae803f 0x10a4392805d00b6 0xa605680e3080e 0x10a406d80c90215) (w 0x5d405680e30052 0x19cc1af80148053 0x7c32c809d0cba 0x5631c8675001a))) (q (q (w 0xb61e8801f0ced 0x10a405e805b0125 0xa607180ad0052 0xb401484770c39) (w 0x173c334800d0cea 0xb6339809d0cba 0xbe37a834b0ed1 0x36c01186a5005a)) (q (w 0xfc405680e3080e 0x19dc2e7866902aa 0x19740068675003e 0x5432c8673013a) (w 0xec08940158c72 0x52016c1750d4e 0x19431c40158002 0x42a00ac675002a)))) (q (q (q (w 0x7c33a40318186 0xae400885d0803f 0xefc1db4011856a 0x7f424581510292) (w 0xde20385d1099a 0x7cc1a7834d02a1 0xa400880370562 0x2b401186a5005e)) (q (w 0x173c3348175080e 0x197400f86730cee 0x341f880cb0cea 0x42a008c659013a) (w 0x39c008401f80b2 0x3400a86390cea 0x34036802c8023 0x1f2008c6390022))) (q (q (w 0x8200ac46f08e2 0x304030402381fa 0x1adc00540298176 0xeba005c24302c2) (w 0xcfc1a0881d0176 0x2fc02e809f0e7e 0x21c0b9803f00de 0x2c30280c30042)) (q (w 0x21b433480cb0bda 0x19642e7835f0fb2 0x9e412183d1001a 0x27432e86750cee) (w 0x41f880110ce6 0xb61e880448017 0xbe0b486c50005 0x160c36c801705fd)))))) (q (q (q (q (q (w 0x5e16f80e90aba 0xde13c82430acd 0x10c417e86bf0b05 0xdc0c485510b76) (w 0x5c334842905ba 0xb2401980810316 0x7d41a9838f0736 0x7ac10b8089053e)) (q (w 0x8401f80230392 0x3dc01785ed015e 0x125413c822f07a2 0x36406b80cb0016) (w 0x5ac33a80c30fb2 0xfc432c802d0c0a 0x90c150809d0cba 0x5e00686770022))) (q (q (w 0xaac38582030389 0x168c2bd856d01d2 0x17b40b480030b5e 0x65c3a080590112) (w 0x5c12a825b04ae 0x364005827907a2 0x18140b580c30fb2 0x19743368659005a)) (q (w 0x19dc0088243013a 0x168a005c001001a 0xf440b083f70072 0x384018401786be) (w 0x20bc2f685e1007e 0x19a41e880390b46 0x181432c865d0b9e 0x19cc2e78669002e)))) (q (q (q (w 0x18b433b8011001a 0x27432e86590016 0x8f40808008802f 0x17a004c04b006a) (w 0x42c0418021817a 0xd4c0b9803f013e 0xc1fb82010bda 0x3a42b885a30552)) (q (w 0x8e32c867707a2 0x5cc01f80210215 0x3a42d180030bda 0x8c138823f00f2) (w 0x97407080090cd2 0x19dc1e8801102c2 0x5c04e865d0cb2 0xe006800b0c5a))) (q (q (w 0x3840b580ab003d 0x2c31680098186 0xe0018605001a 0x51c0a186cb01d5) (w 0x3c11f85d90362 0x2f4326867500f2 0x1b41738111021e 0x18b400680e10006)) (q (w 0x1b2424e40038016 0x19a40f680ad080e 0x154c2df801d060a 0x82c0c587f308f6) (w 0x1bf42e485ab045a 0x15dc2bc86850abe 0xab42b885730aea 0x135c336864b0412))))) (q (q (q (q (w 0x90c12e81610006 0xf3c1e580110c5a 0x19641b0809d0cba 0x25c02385108017) (w 0xf410581290fe6 0x15dc2bc852b0b56 0x2c15680b1016e 0x192c1d686730412)) (q (w 0x27432e80030cda 0x18b4121825d02c2 0x19641b083c90022 0x26414a400b8cea) (w 0x5cc041805702a2 0x5e0718668801f 0xe1200ec1730ec1 0x2941a2802b05b2))) (q (q (w 0x7e04c80cd00e2 0x104400f82950039 0x130c01f8173002e 0x17b400c800f0042) (w 0xc09383c90016 0x3432c801107e2 0x48c099839a802f 0xe440b98051029a)) (q (w 0x2dc2e982fe803b 0x1fcc1cd85110592 0x157c37e85ab0416 0xe842b985750af2) (w 0x9c43c982a701b2 0x19340518391003a 0xd7c0078021002e 0xc336864b0ce6)))) (q (q (q (w 0x9740b0812707e2 0x17b400680190792 0x4431682430016 0xeb404e865d0cb2) (w 0x2e33a83c90006 0x37c08c83c3025d 0x2dc0488547045a 0x9cc10380050aaa)) (q (w 0x200c170853d04ee 0x1a0c10a87b3055a 0x168c2bd85230a8a 0xd7c1fb85af0b4a) (w 0x3e121825d02c2 0x19d41cc884f0759 0x192c005800f0ce6 0x4431680030cda))) (q (q (w 0x2e04e865d0cb2 0x49404d84a300a5 0x12bc07287fb0e6a 0xa6c11d8229044e) (w 0x38435c80c7006a 0x31416c802a801f 0x294007884f00f6 0x38407980e50702)) (q (w 0x2e001800d0016 0x17b42e0801b0781 0xab429682090646 0x5ac336864b042a) (w 0xc140468668801f 0x8cc19183270b82 0x15e437e85ab07f2 0xfc4336864b0aea)))))))) (q (q (q (q (w 0xf2c1e4867306be 0x12340e14017879e 0x11f400380e3011e 0x79c00a85c10712) (w 0x19fc09f83210052 0xa8400b800f04aa 0xf3c1e5816b07e2 0x196412183c900ce)) (q (w 0x130c32e86730022 0x181404e80c30006 0x123a003c00d0016 0x30c0038295053a) (w 0x18140b580030986 0x18b433a800d0016 0x30c045810c800f 0xfc0b5801b004a))) (q (q (w 0x2c3028675001f 0x4400683f10006 0xf2400381690bda 0x4c00a40078022) (w 0x19fc388813f000a 0x254436825504b6 0x5ac336864b0bda 0x200c33980110486)) (q (w 0x130c32e865905c2 0x181404e80c30006 0x432002c00d0016 0x94009c84f00ea) (w 0x30c002803f001e 0x18b40b5800307e2 0x3400586050022 0x168c3418675000e)))) (q (q (q (w 0x1964339835f07ee 0x30c0094005800e 0xfc0b5800f004a 0x140b485ed0cea) (w 0xfc40088003001a 0x1812002c00b0c0a 0x14006800b0012 0xc02a8674800b)) (q (w 0x4002800b0c0a 0xe1a002c04d0007 0x10143ee87ab1092 0x19940bb84010cea) (w 0x74a003c00d0006 0xd4c182849b0652 0xf542c185c507fe 0x11e416583c907a6))) (q (q (w 0x9c334804100ee 0x192c32c80070a16 0xa8432e81770ce6 0xc332800d013a) (w 0x600280010cee 0x400384f10ce9 0x19d2002c0030cca 0x400282fb07b2)) (q (w 0xc332800d02ee 0x405c86748003 0x18c00680030cca 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h26 h44 h58 h64 h79 h81 h92 h106 h108 h110 h114 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u60 := (R u58 (R u57 (R u26 Z2950 26) 57) 58)
  have u62 := (R u58 (R u57 (R u26 Z2953 26) 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2301302 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1182,(R (R Z2484 u108 108) u110 110),Z3952⟩,⟨(R (R Z326 u5 5) u15 15),(R u79 Z1582 79),Z2840,(R (R Z326 u5 5) u15 15)⟩,⟨(R Z588 u44 44),(R Z1843 u44 44),Z3304,(R Z588 u44 44)⟩,⟨Z817,Z2055,Z3649,Z817⟩⟩,⟨⟨(R u65 Z65 65),Z1225,Z2630,(R (R Z4031 u20 20) u60 60)⟩,⟨Z405,Z1606,Z2887,Z405⟩,⟨(R u79 Z656 79),(R u101 (R Z1904 u69 69) 101),Z3337,(R u79 Z656 79)⟩,⟨(R Z959 u20 20),Z2188,Z3756,(R Z959 u20 20)⟩⟩,⟨⟨Z139,(R Z1393 u123 123),Z2681,Z4080⟩,⟨Z496,(R u101 (R u65 Z1692 65) 101),(R (R (R Z3104 u92 92) u108 108) u122 122),Z496⟩,⟨(R u79 Z751 79),(R u101 Z1986 101),Z3452,(R u79 Z751 79)⟩,⟨(R Z1041 u92 92),(R Z2325 u110 110),Z3823,(R Z1041 u92 92)⟩⟩,⟨⟨Z180,Z1529,Z2753,Z4136⟩,⟨(R u79 Z544 79),Z1774,Z3246,(R u79 Z544 79)⟩,⟨Z793,Z2029,Z3569,Z793⟩,⟨(R u85 Z1109 85),Z2416,Z3896,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1202,(R (R u114 Z2588 114) u122 122),(R Z4011 u60 60)⟩,⟨(R u79 Z335 79),Z1586,Z2850,(R u79 Z335 79)⟩,⟨Z592,(R Z1866 u108 108),Z3309,Z592⟩,⟨(R u21 (R u1 Z842 1) 21),Z2062,Z3658,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1277 121),(R Z2645 u123 123),Z4053⟩,⟨(R u65 Z443 65),(R Z1630 u64 64),Z2911,(R u65 Z443 65)⟩,⟨Z689,(R u37 Z1911 37),Z3388,Z689⟩,⟨Z971,(R (R Z2195 u44 44) u59 59),Z3761,Z971⟩⟩,⟨⟨Z150,(R u26 Z1406 26),(R u114 Z2685 114),Z4096⟩,⟨(R Z506 u90 90),Z1712,(R u121 Z3143 121),(R Z506 u90 90)⟩,⟨(R u79 Z771 79),(R u101 Z1996 101),Z3495,(R u79 Z771 79)⟩,⟨(R u85 Z1066 85),Z2382,Z3829,(R u85 Z1066 85)⟩⟩,⟨⟨Z184,Z1541,(R u114 Z2791 114),(R Z4151 u60 60)⟩,⟨Z548,Z1796,(R Z3262 u123 123),Z548⟩,⟨Z797,Z2043,Z3577,Z797⟩,⟨Z1128,(R u79 Z2424 79),Z3909,Z1128⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1215,Z2594,(R Z4021 u20 20)⟩,⟨Z353,(R u79 Z1591 79),Z2856,Z353⟩,⟨(R (R Z616 u92 92) u108 108),(R Z1870 u108 108),Z3317,(R (R Z616 u92 92) u108 108)⟩,⟨Z921,(R u121 (R u106 Z2100 106) 121),Z3666,Z921⟩⟩,⟨⟨(R u1 Z104 1),Z1358,(R (R (R Z2669 u20 20) u50 50) u60 60),Z4067⟩,⟨(R u26 Z465 26),(R Z1653 u92 92),(R u121 Z2942 121),(R u26 Z465 26)⟩,⟨Z698,(R u101 Z1934 101),Z3432,Z698⟩,⟨Z982,(R (R Z2219 u108 108) u123 123),Z3784,Z982⟩⟩,⟨⟨(R Z164 u20 20),(R u85 Z1487 85),(R u114 Z2689 114),Z4102⟩,⟨Z520,(R u114 (R u106 Z1752 106) 114),(R (R Z3207 u110 110) u122 122),Z520⟩,⟨(R u79 Z775 79),Z2009,Z3506,(R u79 Z775 79)⟩,⟨(R u21 Z1078 21),Z2388,Z3861,(R u21 Z1078 21)⟩⟩,⟨⟨Z285,Z1553,(R u114 Z2797 114),Z4160⟩,⟨(R u79 Z556 79),Z1801,Z3293,(R u79 Z556 79)⟩,⟨(R u79 Z807 79),Z2047,Z3614,(R u79 Z807 79)⟩,⟨(R u85 Z1157 85),Z2435,Z3925,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1219,(R (R Z2618 u49 49) u59 59),(R Z4027 u20 20)⟩,⟨Z400,Z1597,Z2869,Z400⟩,⟨(R (R Z644 u5 5) u15 15),(R u101 Z1891 101),Z3325,(R (R Z644 u5 5) u15 15)⟩,⟨Z936,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3719,Z936⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1389 u92 92) u123 123),(R u114 Z2676 114),(R Z4076 u60 60)⟩,⟨(R Z481 u42 42),(R Z1657 u92 92),(R (R (R Z3099 u108 108) u122 122) u123 123),(R Z481 u42 42)⟩,⟨(R Z720 u110 110),(R u101 Z1941 101),Z3437,(R Z720 u110 110)⟩,⟨(R Z1037 u92 92),Z2276,Z3795,(R Z1037 u92 92)⟩⟩,⟨⟨Z175,Z1503,(R u37 (R u21 Z2716 21) 37),(R Z4111 u60 60)⟩,⟨Z532,(R u106 Z1756 106),(R (R (R Z3232 u59 59) u61 61) u64 64),Z532⟩,⟨Z789,Z2022,Z3525,Z789⟩,⟨(R u85 Z1105 85),Z2411,Z3881,(R u85 Z1105 85)⟩⟩,⟨⟨Z291,Z1560,Z2811,(R Z4167 u62 62)⟩,⟨Z566,Z1817,Z3299,Z566⟩,⟨(R u79 Z811 79),Z2051,Z3618,(R u79 Z811 79)⟩,⟨(R u85 Z1169 85),(R (R Z2461 u44 44) u64 64),(R Z3943 u20 20),(R u85 Z1169 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1190,(R Z2485 u110 110),Z3957⟩,⟨(R u79 Z331 79),Z1583,Z2841,(R u79 Z331 79)⟩,⟨(R Z589 u44 44),(R Z1844 u44 44),Z3305,(R Z589 u44 44)⟩,⟨Z818,Z2057,Z3652,Z818⟩⟩,⟨⟨(R u65 Z67 65),Z1226,(R Z2641 u123 123),(R (R Z4032 u20 20) u62 62)⟩,⟨Z406,Z1608,Z2890,Z406⟩,⟨(R u79 Z657 79),Z1905,Z3339,(R u79 Z657 79)⟩,⟨Z967,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3758,Z967⟩⟩,⟨⟨Z141,(R u26 Z1395 26),Z2682,Z4084⟩,⟨(R u106 Z498 106),(R u101 (R u65 Z1698 65) 101),(R u121 Z3132 121),(R u106 Z498 106)⟩,⟨(R u79 Z753 79),(R u101 Z1987 101),Z3456,(R u79 Z753 79)⟩,⟨(R u21 Z1044 21),Z2333,Z3824,(R u21 Z1044 21)⟩⟩,⟨⟨Z181,Z1530,Z2769,Z4137⟩,⟨(R u79 Z545 79),Z1782,(R Z3258 u123 123),(R u79 Z545 79)⟩,⟨Z794,Z2030,Z3570,Z794⟩,⟨(R u85 Z1110 85),(R u79 Z2417 79),(R Z3900 u20 20),(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1203 u20 20),(R (R u114 Z2589 114) u122 122),(R Z4018 u20 20)⟩,⟨(R u79 Z343 79),(R u79 Z1587 79),Z2851,(R u79 Z343 79)⟩,⟨(R Z612 u92 92),Z1867,Z3312,(R Z612 u92 92)⟩,⟨Z883,Z2063,Z3660,Z883⟩⟩,⟨⟨Z87,(R u121 Z1280 121),(R Z2646 u123 123),Z4061⟩,⟨Z455,(R Z1631 u64 64),(R u121 Z2939 121),Z455⟩,⟨Z692,(R u37 Z1913 37),Z3395,Z692⟩,⟨Z972,(R (R Z2196 u41 41) u59 59),Z3762,Z972⟩⟩,⟨⟨Z152,Z1447,(R u114 Z2686 114),(R Z4097 u60 60)⟩,⟨Z512,(R (R Z1737 u42 42) u50 50),(R u121 Z3144 121),Z512⟩,⟨(R u79 Z772 79),(R u101 Z1997 101),Z3500,(R u79 Z772 79)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2383,Z3830,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z186,Z1542,Z2793,Z4154⟩,⟨(R u79 Z550 79),Z1797,(R Z3263 u123 123),(R u79 Z550 79)⟩,⟨(R u79 Z804 79),Z2044,Z3578,(R u79 Z804 79)⟩,⟨Z1129,(R u79 Z2426 79),Z3914,Z1129⟩⟩⟩,⟨⟨⟨Z35,Z1216,Z2613,(R Z4022 u20 20)⟩,⟨Z372,Z1592,Z2858,Z372⟩,⟨(R (R Z617 u92 92) u108 108),(R u37 (R Z1888 u5 5) 37),Z3318,(R (R Z617 u92 92) u108 108)⟩,⟨(R u114 Z922 114),(R u121 Z2102 121),Z3668,(R u114 Z922 114)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1363 u25 25) u59 59),(R (R (R Z2671 u20 20) u50 50) u60 60),Z4070⟩,⟨(R u26 Z471 26),(R Z1654 u92 92),(R u121 Z2943 121),(R u26 Z471 26)⟩,⟨Z703,(R u101 Z1935 101),Z3433,Z703⟩,⟨(R Z985 u81 81),(R (R Z2220 u108 108) u123 123),Z3787,(R Z985 u81 81)⟩⟩,⟨⟨Z172,Z1496,Z2690,Z4105⟩,⟨Z521,(R u106 Z1753 106),(R (R Z3209 u110 110) u122 122),Z521⟩,⟨(R u79 Z776 79),Z2011,Z3519,(R u79 Z776 79)⟩,⟨(R u21 Z1080 21),Z2394,Z3868,(R u21 Z1080 21)⟩⟩,⟨⟨Z287,Z1554,Z2799,(R Z4162 u60 60)⟩,⟨(R u79 Z557 79),Z1810,Z3294,(R u79 Z557 79)⟩,⟨(R u79 Z808 79),Z2048,Z3615,(R u79 Z808 79)⟩,⟨(R u85 Z1159 85),Z2437,Z3931,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1220,(R Z2619 u59 59),(R Z4028 u20 20)⟩,⟨Z401,(R u79 Z1598 79),(R Z2880 u64 64),Z401⟩,⟨(R u79 Z645 79),(R u101 Z1894 101),Z3327,(R u79 Z645 79)⟩,⟨Z954,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3722,Z954⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1390 u92 92) u123 123),(R u114 Z2677 114),(R Z4077 u62 62)⟩,⟨Z486,(R Z1658 u92 92),(R (R (R Z3100 u92 92) u122 122) u123 123),Z486⟩,⟨(R Z721 u110 110),(R Z1957 u110 110),Z3439,(R Z721 u110 110)⟩,⟨Z1038,(R u37 Z2278 37),Z3800,Z1038⟩⟩,⟨⟨Z176,(R u26 Z1511 26),(R u101 (R u85 Z2736 85) 101),Z4128⟩,⟨(R u79 Z539 79),(R u114 (R u106 Z1758 106) 114),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u79 Z539 79)⟩,⟨Z790,Z2023,Z3547,Z790⟩,⟨(R u85 Z1106 85),(R u79 Z2412 79),Z3883,(R u85 Z1106 85)⟩⟩,⟨⟨Z292,Z1562,Z2832,Z292⟩,⟨Z567,Z1818,Z3301,Z567⟩,⟨(R u79 Z812 79),Z2052,Z3619,(R u79 Z812 79)⟩,⟨(R u85 Z1170 85),Z2469,Z3945,(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1191,(R (R Z2487 u108 108) u110 110),(R Z3958 u60 60)⟩,⟨Z333,Z1584,Z2842,Z333⟩,⟨(R Z590 u44 44),Z1845,Z3306,(R Z590 u44 44)⟩,⟨Z829,Z2058,Z3654,Z829⟩⟩,⟨⟨(R u65 Z69 65),Z1227,(R Z2642 u123 123),(R Z4033 u20 20)⟩,⟨(R (R Z429 u25 25) u41 41),(R Z1628 u64 64),Z2907,(R (R Z429 u25 25) u41 41)⟩,⟨(R Z669 u69 69),(R u37 Z1907 37),Z3341,(R Z669 u69 69)⟩,⟨Z969,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3759,Z969⟩⟩,⟨⟨Z146,(R u26 Z1397 26),Z2683,Z4086⟩,⟨(R u106 Z500 106),(R u101 (R u65 Z1703 65) 101),(R u121 Z3137 121),(R u106 Z500 106)⟩,⟨(R u79 Z757 79),(R u101 Z1988 101),Z3458,(R u79 Z757 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2344,Z3826,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z182,Z1536,(R (R Z2778 u50 50) u62 62),(R Z4138 u60 60)⟩,⟨Z546,Z1785,(R Z3259 u123 123),Z546⟩,⟨Z795,Z2031,Z3572,Z795⟩,⟨(R u85 Z1111 85),(R u79 Z2418 79),Z3903,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1213,(R (R u114 Z2591 114) u122 122),(R Z4019 u20 20)⟩,⟨(R u79 Z344 79),Z1588,Z2852,(R u79 Z344 79)⟩,⟨(R (R Z614 u92 92) u108 108),(R Z1868 u108 108),Z3315,(R (R Z614 u92 92) u108 108)⟩,⟨(R u26 Z900 26),(R u121 (R u106 Z2093 106) 121),Z3663,(R u26 Z900 26)⟩⟩,⟨⟨Z88,(R u26 (R Z1309 u25 25) 26),Z2647,(R Z4062 u60 60)⟩,⟨Z459,(R Z1632 u64 64),(R u121 Z2940 121),Z459⟩,⟨Z694,(R u37 Z1914 37),Z3403,Z694⟩,⟨Z979,Z2214,Z3763,Z979⟩⟩,⟨⟨Z156,(R u21 Z1461 21),(R u114 Z2687 114),(R Z4098 u60 60)⟩,⟨Z515,(R u106 Z1749 106),Z3199,Z515⟩,⟨(R u79 Z773 79),(R u101 Z1998 101),Z3501,(R u79 Z773 79)⟩,⟨Z1076,Z2385,Z3832,Z1076⟩⟩,⟨⟨Z187,Z1546,Z2794,(R Z4156 u60 60)⟩,⟨(R u79 Z551 79),Z1798,Z3291,(R u79 Z551 79)⟩,⟨(R u79 Z805 79),Z2045,Z3579,(R u79 Z805 79)⟩,⟨(R u21 Z1142 21),(R u79 Z2428 79),(R Z3915 u60 60),(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1217,(R (R Z2615 u49 49) u59 59),(R Z4024 u20 20)⟩,⟨Z377,(R u79 Z1595 79),Z2859,Z377⟩,⟨Z618,(R u101 Z1889 101),Z3321,Z618⟩,⟨(R u114 Z925 114),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3670,(R u114 Z925 114)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1364 u25 25) u59 59),(R u114 Z2674 114),Z4074⟩,⟨(R u26 Z473 26),(R Z1655 u92 92),(R u121 Z2944 121),(R u26 Z473 26)⟩,⟨Z718,(R u101 Z1937 101),Z3434,Z718⟩,⟨Z1018,(R (R Z2221 u108 108) u123 123),Z3791,Z1018⟩⟩,⟨⟨Z173,Z1500,Z2693,Z4108⟩,⟨Z522,(R u114 Z1754 114),(R (R Z3210 u110 110) u122 122),Z522⟩,⟨Z777,Z2016,Z3521,Z777⟩,⟨(R u21 Z1083 21),Z2399,Z3875,(R u21 Z1083 21)⟩⟩,⟨⟨Z288,Z1557,Z2803,(R (R Z4165 u60 60) u62 62)⟩,⟨Z562,Z1813,Z3295,Z562⟩,⟨(R u79 Z809 79),Z2049,Z3616,(R u79 Z809 79)⟩,⟨(R u85 Z1166 85),(R (R Z2458 u44 44) u64 64),(R Z3937 u60 60),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1221,(R (R Z2620 u49 49) u59 59),(R Z4029 u20 20)⟩,⟨Z403,(R u79 Z1599 79),(R Z2883 u64 64),Z403⟩,⟨(R u79 Z647 79),(R u101 Z1895 101),Z3328,(R u79 Z647 79)⟩,⟨Z956,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3724,Z956⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1391 u92 92) u123 123),Z2678,Z4078⟩,⟨(R u106 Z489 106),(R u37 (R u1 Z1666 1) 37),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),(R u106 Z489 106)⟩,⟨(R Z722 u110 110),(R u37 Z1959 37),Z3447,(R Z722 u110 110)⟩,⟨(R Z1039 u92 92),(R u37 Z2285 37),Z3816,(R Z1039 u92 92)⟩⟩,⟨⟨Z177,(R u26 Z1512 26),(R u101 (R u85 Z2742 85) 101),(R Z4130 u60 60)⟩,⟨Z541,Z1765,(R (R (R Z3234 u59 59) u61 61) u64 64),Z541⟩,⟨Z791,Z2025,Z3563,Z791⟩,⟨(R u85 Z1107 85),Z2413,Z3885,(R u85 Z1107 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1571,Z2837,(R Z296 u69 69)⟩,⟨Z576,(R Z1839 u44 44),Z3302,Z576⟩,⟨(R u79 Z813 79),Z2053,Z3620,(R u79 Z813 79)⟩,⟨(R u85 Z1171 85),(R (R Z2482 u108 108) u110 110),Z3946,(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1197,(R u121 (R u114 Z2516 114) 121),(R Z3981 u20 20)⟩,⟨(R u79 Z334 79),(R u79 Z1585 79),Z2849,(R u79 Z334 79)⟩,⟨(R Z591 u44 44),(R Z1865 u108 108),Z3308,(R Z591 u44 44)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2060,Z3656,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1274 121),(R Z2644 u123 123),Z4050⟩,⟨(R u65 Z434 65),(R Z1629 u64 64),Z2909,(R u65 Z434 65)⟩,⟨Z671,(R u37 Z1910 37),Z3351,Z671⟩,⟨Z970,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3760,Z970⟩⟩,⟨⟨Z148,Z1400,(R u114 Z2684 114),Z4090⟩,⟨(R u106 Z503 106),(R u101 (R u65 Z1704 65) 101),(R u121 Z3138 121),(R u106 Z503 106)⟩,⟨(R u79 Z760 79),(R u101 Z1995 101),Z3491,(R u79 Z760 79)⟩,⟨(R u85 Z1060 85),(R (R Z2354 u42 42) u62 62),Z3828,(R u85 Z1060 85)⟩⟩,⟨⟨Z183,Z1540,(R u114 Z2790 114),Z4140⟩,⟨Z547,Z1788,(R Z3260 u123 123),Z547⟩,⟨Z796,Z2042,Z3575,Z796⟩,⟨(R u85 Z1112 85),(R u79 Z2421 79),Z3906,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1214,(R (R u114 Z2592 114) u122 122),(R Z4020 u20 20)⟩,⟨(R u79 Z346 79),(R u79 Z1589 79),Z2855,(R u79 Z346 79)⟩,⟨(R (R Z615 u92 92) u108 108),(R Z1869 u108 108),Z3316,(R (R Z615 u92 92) u108 108)⟩,⟨(R (R Z906 u20 20) u50 50),(R u121 (R u106 Z2096 106) 121),Z3665,(R (R Z906 u20 20) u50 50)⟩⟩,⟨⟨(R u1 Z91 1),Z1341,Z2653,Z4066⟩,⟨(R u26 Z462 26),Z1635,(R u121 Z2941 121),(R u26 Z462 26)⟩,⟨Z697,(R u101 Z1932 101),Z3412,Z697⟩,⟨Z980,(R (R Z2217 u108 108) u123 123),Z3764,Z980⟩⟩,⟨⟨Z159,(R u85 Z1475 85),(R u114 Z2688 114),(R Z4100 u62 62)⟩,⟨Z516,(R u114 Z1750 114),(R (R Z3205 u110 110) u122 122),Z516⟩,⟨(R u79 Z774 79),(R u101 Z2000 101),Z3505,(R u79 Z774 79)⟩,⟨(R u21 Z1077 21),Z2387,Z3854,(R u21 Z1077 21)⟩⟩,⟨⟨Z284,(R Z1547 u90 90),(R u114 Z2796 114),(R Z4157 u60 60)⟩,⟨(R u79 Z555 79),Z1800,Z3292,(R u79 Z555 79)⟩,⟨(R u79 Z806 79),Z2046,Z3613,(R u79 Z806 79)⟩,⟨(R u21 Z1143 21),Z2429,(R Z3922 u20 20),(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1218,(R (R Z2616 u49 49) u59 59),(R Z4025 u20 20)⟩,⟨Z379,(R u79 Z1596 79),Z2866,Z379⟩,⟨(R (R Z642 u5 5) u15 15),(R u101 Z1890 101),Z3322,(R (R Z642 u5 5) u15 15)⟩,⟨(R (R Z930 u81 81) u90 90),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3716,(R (R Z930 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1365 u25 25) u59 59),(R u114 Z2675 114),Z4075⟩,⟨(R u26 Z476 26),Z1656,(R (R (R u121 Z2945 121) u122 122) u123 123),(R u26 Z476 26)⟩,⟨(R Z719 u110 110),(R u101 Z1938 101),Z3436,(R Z719 u110 110)⟩,⟨(R Z1036 u92 92),(R Z2222 u123 123),Z3792,(R Z1036 u92 92)⟩⟩,⟨⟨Z174,(R u26 Z1501 26),(R u37 (R u21 Z2710 21) 37),Z4110⟩,⟨Z528,(R u114 (R u106 Z1755 106) 114),Z3211,Z528⟩,⟨Z788,Z2019,Z3524,Z788⟩,⟨(R u85 Z1103 85),Z2409,Z3880,(R u85 Z1103 85)⟩⟩,⟨⟨Z289,Z1558,Z2806,(R Z4166 u60 60)⟩,⟨Z565,Z1815,Z3297,Z565⟩,⟨(R u79 Z810 79),Z2050,Z3617,(R u79 Z810 79)⟩,⟨(R u85 Z1168 85),(R (R Z2460 u44 44) u64 64),Z3939,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1222,Z2627,(R Z4030 u20 20)⟩,⟨Z404,Z1601,(R Z2884 u64 64),Z404⟩,⟨(R u79 Z648 79),(R u101 Z1898 101),Z3333,(R u79 Z648 79)⟩,⟨(R Z957 u20 20),Z2170,Z3746,(R Z957 u20 20)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1392 u92 92) u123 123),Z2680,Z4079⟩,⟨(R u106 Z492 106),(R u37 (R u1 Z1672 1) 37),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),(R u106 Z492 106)⟩,⟨(R Z723 u110 110),(R u101 Z1985 101),Z3449,(R Z723 u110 110)⟩,⟨(R Z1040 u92 92),(R u101 Z2317 101),Z3820,(R Z1040 u92 92)⟩⟩,⟨⟨Z179,Z1514,(R u101 (R u85 Z2746 85) 101),Z4135⟩,⟨(R u79 Z543 79),Z1773,(R (R Z3236 u59 59) u64 64),(R u79 Z543 79)⟩,⟨Z792,Z2028,Z3564,Z792⟩,⟨(R u85 Z1108 85),(R u79 Z2415 79),Z3886,(R u85 Z1108 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1580,Z2839,(R Z298 u69 69)⟩,⟨Z582,(R Z1840 u44 44),Z3303,Z582⟩,⟨Z814,Z2054,Z3635,Z814⟩,⟨Z1180,(R (R Z2483 u108 108) u110 110),Z3949,Z1180⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
