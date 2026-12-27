import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2713990 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16912449571) (lf 155653) (lf 155653)) (lf 10920940892388331929636) (lf 14832738445) (lf 25233924200)) (node (node (lf 112710479126669) (lf 117661971955796) (lf 112710479126669) (lf 112710479126669)) (lf 7583703087) (lf 1761493) (lf 3490073)) (node (lf 17044108140563) (lf 136901614280873) (lf 123710025097375) (lf 3539287)) (node (lf 10551960982613777367054) (lf 1614019) (lf 139104396091597) (lf 85772107743256))) (node (node (node (lf 2483101701) (lf 11275321384) (lf 2483101701) (lf 2483101701)) (lf 385059) (lf 16040845519) (lf 1153060609606910172)) (node (node (lf 88520417992845) (lf 136353804124246) (lf 88520417992845) (lf 88520417992845)) (lf 797232803100295312) (lf 1117015867253227672) (lf 3457321)) (node (lf 100615582834823) (lf 16845856923) (lf 125909316706469) (lf 3228009)) (node (lf 303139) (lf 1630279) (lf 110621361578709332567638062) (lf 136349643374616))) (node (node (node (lf 4764917767) (lf 13087719478) (lf 4764917767) (lf 4764917767)) (lf 11879686309) (lf 14027432081) (lf 141304157569248)) (node (node (lf 14161207443) (lf 138553766936676) (lf 14161207443) (lf 14161207443)) (lf 103916265447589) (lf 53332555767837) (lf 3522871)) (node (lf 153933305774088) (lf 103915996946589) (lf 127008828350631) (lf 3449251)) (node (lf 810742502202318980) (lf 1630405) (lf 13577312605488510795824) (lf 131951865233436))) (node (node (node (lf 22541666230281) (lf 15033172035) (lf 22541666230281) (lf 22541666230281)) (lf 7449468967) (lf 14832803989) (lf 3547567)) (node (node (lf 83418980840616371454885892) (lf 136355548954736) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 105015777091751) (lf 139103053652125) (lf 3342663)) (node (lf 51131384569877) (lf 69823216672815) (lf 66528037642281) (lf 83572547584016)) (node (lf 100616656707719) (lf 1794255) (lf 2056371) (lf 138549069316126)))) (node (node (node (node (lf 286739) (lf 11274838056) (lf 286739) (lf 286739)) (lf 97318121824421) (lf 5436465223) (lf 16980598971)) (node (node (lf 918828892453707908) (lf 14227955796) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288670225) (lf 2040023) (lf 3326235)) (node (lf 30238650343447) (lf 1116994424628740248) (lf 1008928926708973726) (lf 3375457)) (node (lf 8191075032088930599054) (lf 1613893) (lf 139104127393965) (lf 98966247473176))) (node (node (node (lf 11074084997) (lf 116560312827956) (lf 11074084997) (lf 11074084997)) (lf 1433773) (lf 62128917192783) (lf 1153060608667254972)) (node (node (lf 7674566190327676371080) (lf 126458870415456) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550840499) (lf 16846135515) (lf 3244331)) (node (lf 118209782145171) (lf 4094124061) (lf 125909249589412) (lf 3244399)) (node (lf 29139809902597) (lf 12027736546106338197510) (lf 132507191861423) (lf 92369446043676))) (node (node (node (lf 11208302727) (lf 125356540198966) (lf 11208302727) (lf 11208302727)) (lf 12684992677) (lf 132506252353681) (lf 3195139)) (node (node (lf 15944596496403) (lf 131956831289446) (lf 15944596496403) (lf 15944596496403)) (lf 846777897163571364) (lf 68725718556701) (lf 3375425)) (node (lf 10404369013426366930962) (lf 851282596235411612) (lf 127008761233574) (lf 3187075)) (node (lf 1026919682631049348) (lf 1613961) (lf 132507192107185) (lf 10603487262))) (node (node (node (lf 92919001325703) (lf 15435874371) (lf 92919001325703) (lf 92919001325703)) (lf 12819243183) (lf 1761367) (lf 3326223)) (node (node (lf 117110136283283) (lf 16644030584) (lf 117110136283283) (lf 117110136283283)) (lf 855785096552530086) (lf 53332690034775) (lf 3260747)) (node (lf 10478164998020038557708) (lf 105015642808479) (lf 909419) (lf 100065222246416)) (node (lf 127005875364007) (lf 1053962173398220994) (lf 137454121795762) (lf 12214255651)))) (node (node (node (node (lf 1597573) (lf 123156577386536) (lf 1597573) (lf 1597573)) (lf 101716168319113) (lf 7449731143) (lf 1711436585126035516)) (node (node (lf 113809185431687) (lf 138552693194836) (lf 113809185431687) (lf 113809185431687)) (lf 91882494582086001678942224) (lf 15101239449) (lf 3522847)) (node (lf 47832447000599) (lf 4094124059) (lf 193520556818524) (lf 3490145)) (node (lf 88521357631641) (lf 13758931077) (lf 69826572574823) (lf 116558433779736))) (node (node (node (lf 11074183301) (lf 126455917625396) (lf 11074183301) (lf 11074183301)) (lf 1925295) (lf 12396644407632502292496) (lf 210015244501054)) (node (node (lf 7674638256168252833928) (lf 136354475212896) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482805) (lf 14698569883) (lf 3178801)) (node (lf 118209782145159) (lf 8389107765) (lf 61029942616135) (lf 3375473)) (node (lf 95119098552453) (lf 15503909063) (lf 1076488969238724782) (lf 13087506460))) (node (node (node (lf 13355901063) (lf 131953610063926) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 14430134419) (lf 3260675)) (node (node (lf 15944596496389) (lf 16107044971) (lf 15944596496389) (lf 15944596496389)) (lf 846777897163456660) (lf 121510733455517) (lf 3506497)) (node (lf 120407194837147) (lf 8523341883) (lf 66527500755045) (lf 3506557)) (node (lf 56627600613383) (lf 745549) (lf 1153054011731837136) (lf 10603749406))) (node (node (node (lf 11342520453) (lf 16107044931) (lf 11342520453) (lf 11342520453)) (lf 11745419407) (lf 188022327394326) (lf 3277077)) (node (lf 117110136316053) (lf 855784546461073558) (lf 53332690001951) (lf 3244369)) (node (lf 103914654638229) (lf 175926021685296) (lf 2056427) (lf 123154966773776)) (node (lf 1035927981531660455) (lf 7315529805) (lf 991285) (lf 14362001443)))) (node (node (node (node (lf 106662426886276) (lf 15771959336) (lf 106662426886276) (lf 106662426886276)) (lf 828755251310133384) (lf 16040730831) (lf 141304224653533)) (node (node (lf 113811198828687) (lf 126458199326806) (lf 113811198828687) (lf 113811198828687)) (lf 97318390276241) (lf 2040033) (lf 3326247)) (node (lf 84022336846697872777953286) (lf 16845873339) (lf 15504023779) (lf 3424615)) (node (lf 123705863954585) (lf 125908377247941) (lf 69826572574767) (lf 126454038577176))) (node (node (node (lf 1105927) (lf 136351522422836) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 14027448465) (lf 141304224751841)) (node (node (lf 10134659219) (lf 15301697636) (lf 10134659219) (lf 10134659219)) (lf 101716973740197) (lf 68725987057755) (lf 3522869)) (node (lf 13745439023113) (lf 95509714816837451367415836) (lf 1612349146718330950) (lf 3539313)) (node (lf 125905424130181) (lf 118211393151111) (lf 62129856913457) (lf 125354795368476))) (node (node (node (lf 13745036271623) (lf 14227767363) (lf 13745036271623) (lf 13745036271623)) (lf 4228259887) (lf 1531274456545656852) (lf 3416479)) (node (node (lf 46730922074117) (lf 16912449643) (lf 46730922074117) (lf 46730922074117)) (lf 170428463505430) (lf 139103322218653) (lf 3227973)) (node (lf 1286173) (lf 8523341871) (lf 66527500754985) (lf 3441023)) (node (lf 88859811120685952352403462) (lf 1679555) (lf 1153054011731607728) (lf 125354929586206))) (node (node (node (lf 15944059559941) (lf 16912449603) (lf 15944059559941) (lf 15944059559941)) (lf 16040452239) (lf 14967038151) (lf 3375385)) (node (lf 117110136283269) (lf 101717107875993) (lf 52232909938719) (lf 3359063)) (node (lf 8117414157133615939724) (lf 21475328048) (lf 110016824868412175078228012) (lf 15771762704)) (node (lf 26940786663433) (lf 14832738501) (lf 827477) (lf 876579))))) (node (node (node (node (node (lf 286725) (lf 1032227) (lf 286725) (lf 286725)) (lf 10920940888539839889416) (lf 15906480269) (lf 17249018041)) (node (node (lf 112710479093893) (lf 123159530176596) (lf 112710479093893) (lf 112710479093893)) (lf 3288703017) (lf 16711868629) (lf 3522841)) (node (lf 30238247673875) (lf 136901614280857) (lf 122610245099679) (lf 3178845)) (node (lf 88521357615255) (lf 1630403) (lf 139104396091565) (lf 86871619387416))) (node (node (node (lf 4630585349) (lf 100067638165556) (lf 4630585349) (lf 4630585349)) (lf 876591) (lf 16040714383) (lf 1153060609606910140)) (node (node (lf 97317584773263) (lf 138552827412566) (lf 97317584773263) (lf 97317584773263)) (lf 1080961229026328744) (lf 1794139) (lf 3506473)) (node (lf 118209782161559) (lf 9224227824150620029082) (lf 130307497435301) (lf 3309933)) (node (lf 319523) (lf 56630687948871) (lf 110621361574202983892762670) (lf 138548666662936))) (node (node (node (lf 4765048839) (lf 116560447045686) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 132505178579089) (lf 141303889133792)) (node (node (lf 14161240211) (lf 15301853284) (lf 14161240211) (lf 14161240211)) (lf 103916265447573) (lf 68725987057741) (lf 3277117)) (node (lf 10268893333) (lf 139100905971885) (lf 131407143297191) (lf 3473785)) (node (lf 1026919682631073957) (lf 1712327) (lf 13577312605488242360368) (lf 136349911810076))) (node (node (node (lf 9740061023700435124228) (lf 15033983072) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7449600047) (lf 14295802005) (lf 3383707)) (node (node (lf 99516071190675) (lf 138554572243056) (lf 99516071190675) (lf 99516071190675)) (lf 105015777091735) (lf 8265136760400524181660) (lf 3162443)) (node (lf 51131384569869) (lf 69823216672799) (lf 13282196226605860044900) (lf 85771570872336)) (node (lf 127005875314855) (lf 1925327) (lf 1859795) (lf 10604232734)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087604776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716168335525) (lf 7449747535) (lf 16846119099)) (node (node (lf 9961593105863934074886) (lf 15772319828) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7583703081) (lf 1761433) (lf 3440925)) (node (lf 47830836387863) (lf 1116994424628641944) (lf 1008928926440472734) (lf 3408225)) (node (lf 8191210140627843104918) (lf 11953940561512599404548) (lf 8855504637150434525356) (lf 100065759117336))) (node (node (node (lf 10000375941) (lf 117659824472116) (lf 10000375941) (lf 10000375941)) (lf 1532077) (lf 62128917192781) (lf 69826438225983)) (node (node (lf 7674638247921714299016) (lf 15033262176) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12148170899) (lf 14832853147) (lf 3260715)) (node (lf 100615985488007) (lf 8389107771) (lf 1062975421309026468) (lf 3285391)) (node (lf 55528894308389) (lf 14430101703) (lf 131407143362735) (lf 98966515908636))) (node (node (node (lf 13355786375) (lf 126456051843126) (lf 13355786375) (lf 13355786375)) (lf 11611185293) (lf 14698586323) (lf 3219847)) (node (node (lf 29138736029715) (lf 136354877866086) (lf 29138736029715) (lf 29138736029715)) (lf 846777897163571348) (lf 105181121517887267174711324) (lf 3408193)) (node (lf 10404369013426501148690) (lf 1135011022429847708) (lf 130857387475110) (lf 3219847)) (node (lf 1368103) (lf 1712265) (lf 141303419363505) (lf 92369580261406))) (node (node (node (lf 11342520455) (lf 15436636262) (lf 11342520455) (lf 11342520455)) (lf 11879702671) (lf 52232641372183) (lf 3457297)) (node (node (lf 99516339658901) (lf 16912466044) (lf 99516339658901) (lf 99516339658901)) (lf 855785096552530070) (lf 69825498701915) (lf 3293515)) (node (lf 103914386186381) (lf 105015844192430) (lf 1941739) (lf 13087408144)) (node (lf 127005338427527) (lf 1679437) (lf 1024121) (lf 548899)))) (node (node (node (node (lf 1204359) (lf 125355600674856) (lf 1204359) (lf 1204359)) (lf 6789194545579406164104) (lf 5302181903) (lf 141304224768237)) (node (node (lf 96217938927759) (lf 14228111444) (lf 96217938927759) (lf 96217938927759)) (lf 97318524493969) (lf 2040021) (lf 3309861)) (node (lf 47832446984211) (lf 4228341787) (lf 193520556818512) (lf 3514795)) (node (lf 88521357631633) (lf 15369674949) (lf 62129856897103) (lf 117657945423896))) (node (node (node (lf 13221666949) (lf 12080472116) (lf 13221666949) (lf 13221666949)) (lf 1925307) (lf 12396716465226540220432) (lf 1720444884026638398)) (node (node (lf 1204243) (lf 138553498501216) (lf 1204243) (lf 1204243)) (lf 33538661720085) (lf 9224371956933029675162) (lf 3375413)) (node (lf 7895918115861830975622) (lf 4094009373) (lf 61029942616103) (lf 3441009)) (node (lf 125905692598437) (lf 14430036103) (lf 1974385) (lf 116558702215196))) (node (node (node (lf 13356032135) (lf 136351656640566) (lf 13356032135) (lf 13356032135)) (lf 8707709976289488437388) (lf 14698569875) (lf 3293443)) (node (node (lf 29139004497941) (lf 16108052592) (lf 29139004497941) (lf 29139004497941)) (lf 1499191) (lf 139103053766813) (lf 3522881)) (node (lf 120407060603027) (lf 4228309039) (lf 57731273498665) (lf 3359103)) (node (lf 30239724199943) (lf 745551) (lf 1153054011731837104) (lf 116558836432926))) (node (node (node (lf 10268844169) (lf 16107724912) (lf 10268844169) (lf 10268844169)) (lf 16040452263) (lf 1540282755446259734) (lf 3326229)) (node (lf 99516339626117) (lf 101717107974313) (lf 69825498701903) (lf 3375445)) (node (lf 121506572181645) (lf 21475344444) (lf 1941613) (lf 125353990062096)) (node (lf 1035923583082487942) (lf 5436448781) (lf 1024101) (lf 15033172003)))) (node (node (node (node (lf 1089541) (lf 131952670539816) (lf 1089541) (lf 1089541)) (lf 828759099802173576) (lf 14966972615) (lf 141304224653501)) (node (node (lf 44533509398543) (lf 14362173526) (lf 44533509398543) (lf 44533509398543)) (lf 132503030833321) (lf 1843353) (lf 3375401)) (node (lf 84023517546408279781031942) (lf 12819325083) (lf 1053968771944571074) (lf 3457383)) (node (lf 1008894837821505688) (lf 125907840311429) (lf 69826438291535) (lf 10201423896))) (node (node (node (lf 1543577607) (lf 138550545711156) (lf 1543577607) (lf 1543577607)) (lf 4094009381) (lf 132505178595473) (lf 141304224686305)) (node (node (lf 10403094675) (lf 15772450916) (lf 10403094675) (lf 10403094675)) (lf 103915996995749) (lf 53332555816989) (lf 3359031)) (node (lf 153933305790484) (lf 103916399665309) (lf 1612349146718330918) (lf 3252619)) (node (lf 99517413499013) (lf 127007486173319) (lf 62129856716849) (lf 126454307012636))) (node (node (node (lf 22541666164743) (lf 14228676692) (lf 22541666164743) (lf 22541666164743)) (lf 7449485359) (lf 14832804051) (lf 3449251)) (node (node (lf 46732801155093) (lf 16913358972) (lf 46732801155093) (lf 46732801155093)) (lf 170427993604118) (lf 139103053717709) (lf 3162439)) (node (lf 51131384569883) (lf 8523341855) (lf 66528037642341) (lf 3473791)) (node (lf 100617059377319) (lf 1794253) (lf 1153054011597390000) (lf 126454441230366))) (node (node (node (lf 42333143965709) (lf 16913031292) (lf 42333143965709) (lf 42333143965709)) (lf 1450033) (lf 14430036119) (lf 3408153)) (node (lf 7822122132367603810436) (lf 136901614297257) (lf 69825364418639) (lf 3424599)) (node (lf 8117414155484147122316) (lf 1597507) (lf 139104396091621) (lf 131951059927056)) (node (lf 57727649128487) (lf 15906480325) (lf 827445) (lf 1925155))))) (node (node (node (node (node (lf 155655) (lf 98967321215016) (lf 155655) (lf 155655)) (lf 10920940892388331929608) (lf 8707854109071898083468) (lf 17181909176)) (node (node (lf 918828891648401540) (lf 125358553464916) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288702993) (lf 1843415) (lf 3244315)) (node (lf 47830433718291) (lf 136901614182553) (lf 122609976598687) (lf 3277149)) (node (lf 105014166282395) (lf 1728707) (lf 139104127590605) (lf 10200834072))) (node (node (node (lf 2483200005) (lf 12080144436) (lf 2483200005) (lf 2483200005)) (lf 483363) (lf 8781650092566125265038) (lf 1153060609606779068)) (node (node (lf 97317584773261) (lf 14362329174) (lf 97317584773261) (lf 97317584773261)) (lf 1080961229026328720) (lf 6241869851) (lf 3522857)) (node (lf 100615985488019) (lf 1548349) (lf 129757741859012) (lf 3342701)) (node (lf 1351717) (lf 56630687883271) (lf 132507192058063) (lf 10201579544))) (node (node (node (lf 9597689991) (lf 117659958689846) (lf 9597689991) (lf 9597689991)) (lf 11879686285) (lf 16175079633) (lf 3162371)) (node (node (lf 7748434236364146507923) (lf 15435915366) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101716973625493) (lf 53332555702301) (lf 3277119)) (node (lf 10268893321) (lf 139100905971869) (lf 130857387704518) (lf 3506553)) (node (lf 1026915284316102788) (lf 1630345) (lf 13577312604388730732592) (lf 138548935098396))) (node (node (node (lf 92918464454791) (lf 15301640259) (lf 92918464454791) (lf 92918464454791)) (lf 7449468943) (lf 121510330671253) (lf 3178761)) (node (node (lf 99516339626131) (lf 16107159664) (lf 99516339626131) (lf 99516339626131)) (lf 101717107859607) (lf 9298167940976811278492) (lf 3195211)) (node (lf 10478020865789331144716) (lf 96114251522628260181950494) (lf 13282196222757368004648) (lf 9663963152)) (node (lf 127004935774343) (lf 1794243) (lf 1859763) (lf 11274616867)))) (node (node (node (node (lf 1106053) (lf 116559507521576) (lf 1106053) (lf 1106053)) (lf 101716705222823) (lf 5436465167) (lf 1135045110511911098)) (node (node (lf 87420906365063) (lf 131955623329876) (lf 87420906365063) (lf 87420906365063)) (lf 62125695639569) (lf 1843413) (lf 3490077)) (node (lf 30238247673863) (lf 1116994424494424216) (lf 1843297) (lf 3440993)) (node (lf 8191210140627843072142) (lf 14295867589) (lf 9298240007368015970476) (lf 10201096216))) (node (node (node (lf 11074117765) (lf 123157382692916) (lf 11074117765) (lf 11074117765)) (lf 1925293) (lf 53331750395921) (lf 210015244632158)) (node (node (lf 7674638256168252850316) (lf 15772418144) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550856883) (lf 14967070931) (lf 3309867)) (node (lf 118208171532423) (lf 4094074925) (lf 129757741613220) (lf 3309935)) (node (lf 88255274414894044026257412) (lf 15503843527) (lf 1080995317913796814) (lf 100066027552796))) (node (node (node (lf 11208351879) (lf 12214689846) (lf 11208351879) (lf 11208351879)) (lf 15906218149) (lf 14295916691) (lf 3227907)) (node (node (lf 46730922074131) (lf 138553901154406) (lf 46730922074131) (lf 46730922074131)) (lf 828761849185206420) (lf 139103322218715) (lf 3440961)) (node (lf 87421711769747) (lf 1564735) (lf 1071983720075411622) (lf 3391869)) (node (lf 56628003282983) (lf 114362498449544) (lf 141303419347121) (lf 98966650126366))) (node (node (node (lf 9731907717) (lf 1925187) (lf 9731907717) (lf 9731907717)) (lf 16040468655) (lf 188022797295686) (lf 3522833)) (node (lf 117108525703317) (lf 828762948696850582) (lf 53332690001999) (lf 3342667)) (node (lf 121508719730843) (lf 105015844126878) (lf 1958123) (lf 116557896908816)) (node (lf 127005875298439) (lf 5436448837) (lf 991333) (lf 1597475)))) (node (node (node (node (lf 1597575) (lf 126455112319016) (lf 1597575) (lf 1597575)) (lf 828759099802173604) (lf 7449862223) (lf 141304224768189)) (node (node (lf 113810124972175) (lf 123159664394326) (lf 113810124972175) (lf 113810124972175)) (lf 132503030849705) (lf 1745049) (lf 3211559)) (node (lf 47832447049751) (lf 12819341499) (lf 193520556802128) (lf 3539297)) (node (lf 123705863954589) (lf 14295801989) (lf 62129856897071) (lf 123155503644696))) (node (node (node (lf 13221798021) (lf 15772057652) (lf 13221798021) (lf 13221798021)) (lf 128655344124076) (lf 15101206735) (lf 1720444884026638398)) (node (node (lf 1543675923) (lf 15033417824) (lf 1543675923) (lf 1543675923)) (lf 1387141674136010772) (lf 1810525) (lf 3391797)) (node (lf 7896026202252887867526) (lf 8389107757) (lf 57731273252903) (lf 3457393)) (node (lf 99517145063557) (lf 15503777927) (lf 62129856946257) (lf 117658213859356))) (node (node (node (lf 7305658333200028598407) (lf 138550679928886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433647) (lf 8043744303020015894674) (lf 3326211)) (node (node (lf 46731190542357) (lf 16643981419) (lf 46731190542357) (lf 46731190542357)) (lf 1396149973036613654) (lf 139103322218709) (lf 3547567)) (node (lf 981886983818403986) (lf 4228309023) (lf 66528037642343) (lf 3383707)) (node (lf 88858040197222780681601030) (lf 12175328519692063703106) (lf 1085498367919390896) (lf 117658348077086))) (node (node (node (lf 11342585993) (lf 16643981379) (lf 11342585993) (lf 11342585993)) (lf 12819226767) (lf 14430134471) (lf 3211543)) (node (lf 117108525670533) (lf 101717107974297) (lf 69825498701855) (lf 3391829)) (node (lf 8117288054694580748428) (lf 175926021685296) (lf 68727060930637) (lf 126453501706256)) (node (lf 1035927981531652230) (lf 15906513101) (lf 1024085) (lf 15301640227)))) (node (node (node (node (lf 872488965) (lf 136350717116456) (lf 872488965) (lf 872488965)) (lf 828759099802157192) (lf 16040714439) (lf 141304224522429)) (node (node (lf 10035389090457605750792) (lf 15772336214) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 132503030833297) (lf 16711950489) (lf 3408169)) (node (lf 100615582834835) (lf 16845889723) (lf 1876069) (lf 3539303)) (node (lf 1008894837821472912) (lf 125908377182341) (lf 69826438291503) (lf 15771828248))) (node (node (node (lf 2617319431) (lf 12080627764) (lf 2617319431) (lf 2617319431)) (lf 7315234853) (lf 15101206733) (lf 141303956250849)) (node (node (lf 14161191059) (lf 131956697071716) (lf 14161191059) (lf 14161191059)) (lf 103915996995733) (lf 53332555767885) (lf 3424567)) (node (lf 1261021641035644936) (lf 139100906021045) (lf 1612345848116068390) (lf 3375481)) (node (lf 125906229502117) (lf 127008023044231) (lf 62129454063665) (lf 10469859356))) (node (node (node (lf 13745036271621) (lf 14362001475) (lf 13745036271621) (lf 13745036271621)) (lf 4228243495) (lf 14295916693) (lf 3482023)) (node (node (lf 46731190509573) (lf 1032299) (lf 46731190509573) (lf 46731190509573)) (lf 1396149973036613654) (lf 121510330736797) (lf 3227975)) (node (lf 33537050976269) (lf 69823216705591) (lf 62129454227497) (lf 3506559)) (node (lf 96218610196615) (lf 1925325) (lf 2056419) (lf 131951999451166))) (node (node (node (lf 86321394720901) (lf 1032259) (lf 86321394720901) (lf 86321394720901)) (lf 3288719401) (lf 999917328870719638) (lf 3424537)) (node (lf 7822230220957885309074) (lf 136901614297241) (lf 69825364418591) (lf 3473751)) (node (lf 8117414157133615890572) (lf 565315) (lf 132507057823949) (lf 136349106503696)) (node (lf 57727112241161) (lf 13758931085) (lf 696373) (lf 16107044899))))) (node (node (node (node (node (lf 286727) (lf 100066832859176) (lf 286727) (lf 286727)) (lf 10920940892388331913224) (lf 1695823) (lf 16980599003)) (node (node (lf 918828892453732493) (lf 126458065109076) (lf 918828892453732493) (lf 918828892453732493)) (lf 7583703085) (lf 16711950551) (lf 3277083)) (node (lf 17044108140551) (lf 833265998702641304) (lf 1008928926708973774) (lf 3318163)) (node (lf 7010483411371519295630) (lf 1859779) (lf 139104127590573) (lf 92369177608216))) (node (node (node (lf 10000343173) (lf 13087703092) (lf 10000343173) (lf 10000343173)) (lf 10994736881380318609442) (lf 1712209) (lf 1139548160517701820)) (node (node (lf 6493974569610265067656) (lf 125359358771296) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12282405043) (lf 14832853203) (lf 3162411)) (node (lf 118208171532435) (lf 4094124085) (lf 129757741858980) (lf 3211631)) (node (lf 29140078370853) (lf 12027664488512300269574) (lf 132507192058031) (lf 10469269532))) (node (node (node (lf 10134560903) (lf 123157516910646) (lf 10134560903) (lf 10134560903)) (lf 15906250925) (lf 16174948497) (lf 3187075)) (node (node (lf 1220629) (lf 15772467302) (lf 1220629) (lf 1220629)) (lf 103915996881045) (lf 68725987057693) (lf 3350935)) (node (lf 10268876937) (lf 139100905906333) (lf 130857387704486) (lf 3539321)) (node (lf 1026919682362613892) (lf 1712325) (lf 141303419363565) (lf 10470015004))) (node (node (node (lf 9731907719) (lf 15302418532) (lf 9731907719) (lf 9731907719)) (lf 11879702695) (lf 990909030104334484) (lf 3211529)) (node (node (lf 117108525670547) (lf 138555109113976) (lf 117108525670547) (lf 117108525670547)) (lf 105015642742935) (lf 1826911) (lf 3244363)) (node (lf 10478164980977407000588) (lf 105015911309471) (lf 893035) (lf 98965710602256)) (node (lf 100617059360903) (lf 1925339) (lf 1728691) (lf 12080021539)))) (node (node (node (node (lf 1204357) (lf 117659019165736) (lf 1204357) (lf 1204357)) (lf 101716705222821) (lf 6375989319) (lf 2072701)) (node (node (lf 96216999387271) (lf 136353669906516) (lf 96216999387271) (lf 96216999387271)) (lf 7583703057) (lf 16711950549) (lf 3522845)) (node (lf 47830433718279) (lf 4228358203) (lf 53332690051153) (lf 3473761)) (node (lf 8191210140077751713934) (lf 15369609413) (lf 1957999) (lf 13087473688))) (node (node (node (lf 13221601413) (lf 125356405981236) (lf 13221601413) (lf 13221601413)) (lf 1532079) (lf 62128917192721) (lf 210015244632126)) (node (node (lf 7674638256168252850312) (lf 131956428636256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12282388627) (lf 14967070875) (lf 3326251)) (node (lf 118209782210711) (lf 4094074909) (lf 1892455) (lf 3342703)) (node (lf 99517413531813) (lf 13893165191) (lf 1080995317913600174) (lf 10469531676))) (node (node (node (lf 11208417415) (lf 15772074038) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 14698602707) (lf 3252619)) (node (node (lf 46731190509587) (lf 15436071014) (lf 46731190509587) (lf 46731190509587)) (lf 846776247694688404) (lf 139103053766869) (lf 3473729)) (node (lf 102815008792731) (lf 4228341815) (lf 62129454243941) (lf 3416479)) (node (lf 56628540153895) (lf 647245) (lf 132507057660081) (lf 100066161770526))) (node (node (node (lf 92919001325701) (lf 1925315) (lf 92919001325701) (lf 92919001325701)) (lf 12819226791) (lf 188022797295638) (lf 3178773)) (node (lf 99516071190661) (lf 855785096552431766) (lf 69825498701911) (lf 3178833)) (node (lf 88521223348365) (lf 4228358193) (lf 1925347) (lf 117657408552976)) (node (lf 819750800968704134) (lf 6241787981) (lf 991317) (lf 14227767331)))) (node (node (node (node (lf 1597587) (lf 11275165736) (lf 1597587) (lf 1597587)) (lf 792726454291169416) (lf 14027448519) (lf 139105067180253)) (node (node (lf 96217938911367) (lf 125358687682646) (lf 96217938911367) (lf 96217938911367)) (lf 132503030849681) (lf 16711852185) (lf 3309863)) (node (lf 47832446984199) (lf 12685107355) (lf 9445746397716005126304) (lf 3359079)) (node (lf 88521357598865) (lf 15369543813) (lf 69826572574799) (lf 125354526933016))) (node (node (node (lf 7231862348606289805445) (lf 131953475846196) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1417261) (lf 16174948559) (lf 141304224751857)) (node (node (lf 1812127763) (lf 126459138850916) (lf 1812127763) (lf 1812127763)) (lf 103916265447603) (lf 53332555817045) (lf 3506485)) (node (lf 1253401) (lf 8389107741) (lf 61029808136231) (lf 3482023)) (node (lf 125906229469349) (lf 127008023109831) (lf 62129856913489) (lf 123155772080156))) (node (node (node (lf 1122313) (lf 12214845494) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 1744981) (lf 3350935)) (node (node (lf 29138736029701) (lf 16644923512) (lf 29138736029701) (lf 29138736029701)) (lf 170428463505446) (lf 139103322218701) (lf 3178821)) (node (lf 981886983952621714) (lf 8523341879) (lf 62129454243881) (lf 3408255)) (node (lf 88859811084653856798556166) (lf 1695949) (lf 9445818464107209818288) (lf 123155906297886))) (node (node (node (lf 11342651529) (lf 16644595832) (lf 11342651529) (lf 11342651529)) (lf 16040583343) (lf 14430134423) (lf 3277079)) (node (lf 117110136348821) (lf 136901614297269) (lf 69825364451415) (lf 3424597)) (node (lf 8117414157133615939732) (lf 21475344432) (lf 68727060930605) (lf 9664552976)) (node (lf 1384489) (lf 14027432077) (lf 1024053) (lf 15435874339)))) (node (node (node (node (lf 1409359877) (lf 138549740404776) (lf 1409359877) (lf 1409359877)) (lf 385069) (lf 13893165199) (lf 139104127525053)) (node (node (lf 10035389090457605734408) (lf 131955757547606) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 132503030800529) (lf 2039961) (lf 3424553)) (node (lf 100615985504407) (lf 12550824091) (lf 130307497681061) (lf 3178857)) (node (lf 1008894837687255184) (lf 8412670172895966150788) (lf 110620845065368920025317422) (lf 131951596797976))) (node (node (node (lf 4764803079) (lf 12214362166) (lf 4764803079) (lf 4764803079)) (lf 7315365933) (lf 16174948557) (lf 141304157634784)) (node (node (lf 10403111059) (lf 136354743648356) (lf 10403111059) (lf 10403111059)) (lf 99517816152213) (lf 68725987057749) (lf 3506487)) (node (lf 153933305790472) (lf 139100906021021) (lf 13208364209916567142438) (lf 3424633)) (node (lf 125906229436549) (lf 8486466157489704943750) (lf 13577312605488510992432) (lf 15771861020))) (node (node (node (lf 22541666164741) (lf 14362894422) (lf 22541666164741) (lf 22541666164741)) (lf 3154436111) (lf 14832804037) (lf 3514795)) (node (node (lf 83417800140907063963435012) (lf 1925246) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 101717107957927) (lf 139103053717661) (lf 3293511)) (node (lf 51129237020685) (lf 69823216705567) (lf 66527500738601) (lf 3539327)) (node (lf 127005338443943) (lf 1695939) (lf 2056403) (lf 136350046027806))) (node (node (node (lf 95118293082253) (lf 1597566) (lf 95118293082253) (lf 95118293082253)) (lf 3288719377) (lf 15101255893) (lf 3473689)) (node (lf 1237015) (lf 101716973658265) (lf 123710025195679) (lf 3490135)) (node (lf 10551960982613777399830) (lf 581699) (lf 132507057823917) (lf 138548129792016)) (node (lf 10920688686960707141640) (lf 15906611405) (lf 2039929) (lf 16643981347))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23b6425855510a1 0xcbc31384df0f85 0x1d0438648ef864a 0xa9c17548f18cfa) (w 0x3cc0da82d091e7 0x634028842491eb 0x9a413681570a02 0x1be423948f7845e)) (q (w 0x4fc47cc6790cc6 0xff61fe808491f7 0x1be247ec4f108e5 0x1c6c29e48ff8eaa) (w 0x1aea32ec6fd0cba 0xb6433c89018eaa 0x1d3c3a649038276 0x241e2f28546920b))) (q (q (w 0x18ba484c1110275 0x244055490b8b22 0x55a486c3e90112 0x55e0ba817d062e) (w 0x11bc0bac8ff0cf1 0x196c3ac8630921f 0x1d543a949118df6 0xb3c10882ca9227)) (q (w 0x2456488846e8423 0x55248bc11509fa 0x23f20aac2af055a 0x15ec41748fd8216) (w 0x221248cc8371076 0x246e44688910af6 0x20e448ec4931051 0x127c24a888e923f)))) (q (q (q (w 0x248e24987909243 0x248649089258f42 0x249e1c981b70a59 0x24a624f849b1161) (w 0x1e84495c4990f29 0x1d3c36549299252 0x24be3aa8708925b 0x24ce28989318ea6)) (q (w 0x24d617f83031039 0x1bf249bc5550b85 0x1bd237ec71b0e6e 0x15ec292471b8e9e) (w 0x1be249dc3931273 0x24f6236892f925e 0x152249fc1e30a91 0x1c4c38849418762))) (q (q (w 0x144c4a2c6d11287 0x252632f875c928f 0x24d440283051071 0x6dc45d82349297) (w 0xd5c318494d835e 0x25463aa86c8929f 0x4624a9c551114d 0x240436441198cea)) (q (w 0x25561bb82d70ceb 0x255e3d580f10f65 0x189a4acc49f1071 0x1d54398495b8806) (w 0x257e2bd862892bb 0x1a324b0c67506ed 0x1c24289468d8cbe 0x1ab438386ea92c7))))) (q (q (q (q (w 0xb2a4b2c22707aa 0x25a607489678556 0x11624b5c3b30031 0x59c345865b0dee) (w 0x195c35741678982 0xd14312468b844e 0x1bde1a683768d5f 0x255c07580ed1051)) (q (w 0x255e3a786b481db 0x18a243bc8770031 0x22824b6c4e10b02 0x1e5a4b7c48b093e) (w 0x624b8c79f0ab6 0x78c2a54973855e 0x25de1a282ca92eb 0x1d4a4bcc1db05dd))) (q (q (w 0x25f61bb897b92a2 0xe4c16785e708cd 0xc04302497f836e 0x25ae1c1896a9303) (w 0x1b3439fc7410e7d 0x26163aa87169307 0xfa24c3c57b0ba1 0x1ab4113498989a6)) (q (w 0x25764ae87528d5b 0x1aba4c5c1e50435 0x10742d8498d89b2 0x114c0a984b2931f) (w 0x160c14d85da82a7 0x264e4bd890a9323 0xb724bbc2a712ed 0x19d41b9499586ae)))) (q (q (q (w 0xd5c1458954932f 0x266631b88a5113e 0xb524cdc27b06f1 0xbdc3c542d58cea) (w 0xc0c41146758f12 0x255233ac67505fa 0xd5c16b495586ae 0xd5c4cb82d6933b)) (q (w 0x1d36496874c932f 0x1a7635a874f0d39 0x267e34f87410d99 0x61c20d84af0a0d) (w 0xe4c29444af831a 0x268e30585e89343 0x1e0a4d2c5fb0f2d 0x69410049a7831e))) (q (q (w 0x197c37f846c9353 0xd5c27782d70d7e 0x26b63a086fa9357 0xcbc1bc49af8eb2) (w 0x26ce1ad83769363 0x26d633186f908d9 0xb5c3ac87410d79 0x19324dcc631136f)) (q (w 0x2c35489bb8e76 0x14a4126858c937b 0x93410e49bf8a4a 0x8d24e0c58d048e) (w 0x1d0434f49c38686 0x119a4e3c733138b 0xcf44e149c9896a 0x1b9a4e5c2cb1387)))))) (q (q (q (q (q (w 0x26ee1ea800b1376 0x6340c7819302a9 0x250c28949cd85d6 0x198c35d82da939f) (w 0x274e39d86e693a3 0x11b24eac2a70599 0x17d43d149d789de 0x1e5a4edc79113b3)) (q (w 0x1b241bb49dd8bf2 0x54426984b293bf 0x27862c285248967 0x149a4f1c35706ed) (w 0xc9416549e58b0a 0xcfc1a3823493cf 0x26262708988867f 0x642c480330809))) (q (q (w 0x53c05d83e9046a 0xcfc0be817902a2 0x181c0a949e99312 0x20403e83e90032) (w 0x54e0c9898913d2 0x144c4f5c9310c61 0xdaa4f6c35b09ea 0x6260c681890636)) (q (w 0x31232ac6570ca9 0x92411a46578556 0x23cc16682cb06ce 0x39400c49ef854e) (w 0x27ce15685e893e3 0x196c3ac859f0c5d 0x26e416b84f30d7a 0x27d638986fe8d7b)))) (q (q (q (w 0x14424edc49313b5 0x1e4c3d289f789de 0x259e072896693f3 0x26aa4fdc8f50032) (w 0x3944bb49fd8742 0x28061a6863093ff 0x4943c14a0385d6 0x18c41a6835b05d6)) (q (w 0x17f433a4a05855e 0x1bec32d8759140a 0x28163c587a508da 0xcc01885291349) (w 0x15740d58200934b 0x5ec25885e88357 0x1614016861307d2 0xe5c503c5290a4a))) (q (q (w 0xb7c4d281ab0f2e 0x1e740e583830cea 0xab411a4a098f16 0x14942c38a071417) (w 0xe0c4d281ab0f2e 0x25da4d2c79d067e 0x26943c44a0781e6 0x6450483c1140e)) (q (w 0x1e1c19f828b140a 0x27f43c581e303d2 0x27e425a84c10f02 0x1be4331869b0e12) (w 0x276c3d284ef08da 0x14c0e583830f3e 0x1e4c1d6879d0a82 0xe8424987910762))))) (q (q (q (q (w 0x269431b89d8934b 0x26e24d2c4930f22 0x181c2f449db86ae 0x12b628384ad13f3) (w 0x18241f485890469 0xcfc31486250c0e 0x17f43c845079312 0x26ac33a45898926)) (q (w 0x72c1d085890c0a 0x17d43c84589934a 0x13d425589a69313 0x17a415b89b90c4a) (w 0xa2c35e42b78c0e 0x1b9432583770e4e 0x13cc33183d50d92 0xb5c4dc86bb09d6))) (q (q (w 0x192e1ab878d0f36 0xadc32583eb07d1 0x9c413789890f46 0x1e1c0f7835704aa) (w 0x1e2433a82f70602 0x14c0e5852f0706 0xedc249879d0a82 0x1e4c23c847b08ea)) (q (w 0x17f44d286050b12 0xade24987910f4a 0x11d6288894506e5 0x174223cc93d0a21) (w 0x14422c4c5d9048e 0x1af647e864b925e 0x2202393c5f71051 0x1afc16d493d8926)))) (q (q (q (w 0xdda4c4c6ff0cbe 0x176444649a58516 0x7ba4d3c4930786 0x210a4fec267041a) (w 0xe844d58a058926 0x266c2ec4a098396 0x283624988929337 0x4fa341c6610d05)) (q (w 0x10bc2894a0f81fe 0x284e21385149423 0x1936327864d0015 0x2692327c14f0315) (w 0x26944074a1586ae 0x4fa50bc9ab06ae 0x113c4d14a1980c2 0x2876345872e9437))) (q (q (w 0x287e0f48a0b05d5 0x17a2510c2a70591 0x8d450f82ad063a 0x19843524a2383d2) (w 0x1b0633086c08d4b 0x89a330c6610d71 0x6f451046b9937a 0x289617b89d4937b)) (q (w 0xf52354c6a9044d 0xcec11a46e78dce 0x1cdc39a4a278682 0x1714514c70f0e6b) (w 0x17e44604a2b8a2a 0x23ac31b88e4945b 0x28c630489f2945f 0x99c106823503de))))))) (q (q (q (q (q (q (w 0x230a106c5d90b12 0x17f441e4a338bf2 0x1ad43a7867a946b 0x6ae14581aa8d6b) (w 0x22f23a7c0d50f81 0xc41654a378bf2 0x17e42fe882e9473 0x28f603f82529477)) (q (w 0x265a51fc5fd1045 0xbdc5104a41864a 0x291636683769487 0x149a523c2f711e5) (w 0x1c6c33d4a498b0e 0x191c322800a9497 0x27ee18089fa8c8b 0x11c2526c5fd1075))) (q (q (w 0x2154527c1111312 0x27c2528c1cb0742 0x289c52182cb0062 0x28b24f8c2a705ee) (w 0x2f405c8a23037a 0x290c16580310032 0x236c17b82a70a82 0x17a2511c38300a6)) (q (w 0xc5418c8a470182 0x6fc0de8019046a 0x288c2fc88c10a52 0xe0c0f482a70782) (w 0x294446d854100a6 0x288e1d888a3056e 0x19fc350c7370d41 0x294e0a081ff14a3)))) (q (q (q (w 0x2956484817508e1 0x25243164a578222 0x288c52649498dfe 0x296626085109447) (w 0x291a52dc0ff08e5 0x297e07f8a5d869a 0x288a35ec4f10d79 0x7a44f84a238bea)) (q (w 0x2986086813e93e3 0x5e4220815107d1 0x27a619f819313d2 0x1b34531c7410cf9) (w 0x12b2533c13b14cb 0x27a40a9807d12e6 0xeb43e687ab0ece 0x12d42608427085e))) (q (q (w 0xddc288851306b6 0x201436487090516 0x1be40f181e90cc6 0x26ac27789d71046) (w 0x20ac41e8835106e 0x72c28683a10706 0x620a9c54100a6 0x4ea4b9c9ff140e)) (q (w 0x291c16580ff018e 0xddc1bc834d064a 0x1be433186790d92 0x1f1c3e0828b13ae) (w 0xa9c17b89730f52 0x14c1d0838303c6 0x1eb44d587c694d3 0x12bc02b8a0e94d7))))) (q (q (q (q (w 0x10bc3b48193015e 0x19e43848513084e 0x21443e786f90cc6 0xe8427789ab13ae) (w 0x293c42b4a0f8a1a 0xb72507c3a1141e 0xd6c4d24a6d86aa 0x29b442b8851100e)) (q (w 0x198c32f86c90d7e 0x23f408586f90dfe 0x9bc13386ff941e 0xd144fd81ef04e2) (w 0xe841c18a6914d6 0x17f40a980530396 0xadc1d88a230c6e 0x13bc32589d6934b))) (q (q (w 0x4ec52f83768c97 0x28ca507c6790d92 0x8d41a18a43037a 0x11c407f8a4706ce) (w 0xa2c50786630df2 0x1f8c0f181e91042 0x192c51788df10ae 0x130406a86bd14ae)) (q (w 0x54c30783a1134a 0xec451186370bfa 0x26a429446bd856e 0x17e431788970b6e) (w 0x197c34f87110a2a 0xddc36686d10cb6 0x203c1a6828b0782 0x15040e581e3148e)))) (q (q (q (w 0x227c45285fd02a6 0x288c31b83b10d7a 0x2674422465f8982 0x1af445281cb0cbe) (w 0x197e3a986bb0762 0x14a40df81250031 0x17e416d8897108a 0x14441c484f50faa)) (q (w 0x196c37a870d08b2 0x4ec33d867d0cb2 0xe0c35d865f01fe 0x54c2a080530396) (w 0xec435e88a50bfa 0x3542608a230c6e 0x17e41c54389856e 0xf5437186470dae))) (q (q (w 0x8c27984eb0856 0x50422c85110a2a 0x198c33c86f30e12 0xadc26080d50712) (w 0x227c452889b10ba 0x288c31b83b10d7a 0x27ec4cc880e8713 0x1ed44f88345108a)) (q (w 0x54c35e889d0712 0x72c1c186370bfa 0xe261d88a2300a6 0x191e0e5899d1149) (w 0x191a32cc5fd1055 0x191e15b83b10222 0x191c42289d710ad 0x1be435d83b10742)))))) (q (q (q (q (q (w 0x197e49686f48c8f 0x1f8a0a9c5fd02a5 0x196233ec8a511fa 0x2940c5867d13ae) (w 0x114c00c80fd006e 0x8341f481c30962 0x15ac2c0857b0a0e 0x17642c485d10542)) (q (w 0xb8416f84ad02a6 0x191c0f181e905ee 0x14c1d0838301fe 0xf0c30285410a86) (w 0xe241d683c1078a 0x143422b83b11446 0x1962052c6f9056e 0x211207ec60505ee))) (q (q (w 0xe844eb80fd132a 0x11c445240fd8396 0x1aec37c80a501fa 0x2961d883890742) (w 0x181442b82f71469 0x9bc0ef86fe81fb 0x1304535850704e2 0x211442785d90c96)) (q (w 0x72c1d0838313fa 0x192a0a9c54300a6 0x15c444e8621096a 0x17f43d541c38ad6) (w 0x14442778658841b 0x70c283820d0982 0x3f40a981e905ee 0xf0c30283a10706)))) (q (q (q (w 0xec45118389075a 0x2943318709056e 0x285c180882a81fb 0x54e4d5889f0bfa) (w 0x17640a98a4f1149 0xf0c02982d313fa 0x198c36480fd0a86 0xec41c48605014a)) (q (w 0x2961d081cb056e 0x24f207ec10b0f9d 0x70e05281538762 0x70c2498a091125) (w 0x28720e1c0a503d2 0x18c4131859f06a2 0x2944d3420d8c5a 0x26c43d942718a86))) (q (q (w 0x222c40685070516 0x1b2448f83ad0926 0x7bc17b83830bfe 0x13bc4da860500a6) (w 0x9c450680a50742 0xde2138c1c3014a 0x254437c43898d92 0xcbc4eb83790787)) (q (w 0x222c44985070f66 0x17fc1d68493123e 0xbdc05283a10706 0x181402981c303de) (w 0x224a0e1c27104f6 0x78c24988431356 0x2940e583a10386 0x180c0e1c0a502a6))))) (q (q (q (q (w 0x12b637c89d684e3 0x26ac0a945078cc6 0x224c0e583a10a87 0x5842884589814a) (w 0x1b243848a0f06f2 0x54c27784ad0cc6 0x25cc40687b30516 0xe0c2c4884303c6)) (q (w 0x223444980530742 0xadc05281c30c6e 0xb44f4427184e2 0x1ecc3b685870382) (w 0x12d429285290fa6 0x22141ad832f085e 0xddc1bc85130a22 0x1a6c36487090356))) (q (q (w 0x203414588291116 0xf040a984ef0a0e 0xe0c0f181e9075a 0x150402981cb0742) (w 0x9c431b888d1126 0x210a0a9c0a50386 0xe8444981530a86 0x54e24980a50396)) (q (w 0x272a0d5c5bb0a25 0x253a0e1c1ef054e 0x9c637d865b0eb2 0x144215bc4ef08e6) (w 0xe7429444ad8e12 0x1506532813e8a0f 0x192c449454386f2 0x17cc4424589898e)))) (q (q (q (w 0x19661d888808c8f 0x124c44883a10b12 0x19622c4c153014a 0x72c1d088931356) (w 0x16243d989f11086 0x2941c180531116 0x54c44887270926 0x35c0a040a5814a)) (q (w 0x16260c9876882a7 0x1966239892f0a25 0x208232dc29d0159 0x17a2331c80f09de) (w 0x31233ec44d055e 0x29234fc0e7029a 0x251428a40a58926 0x1bce2ff89588d7b))) (q (q (w 0x1f12052c49f0149 0x1d5434d46f58982 0x245a35dc6bb0d37 0x17f444046ff86c6) (w 0x1d4e1ad86308e4f 0xc7e190831f0bd1 0x1d643a086fb13ad 0x1d562fa88428df7)) (q (w 0x1c4438986d106f1 0xa241bc47118a2a 0x24f60608454925b 0x2546316895d0b7d) (w 0xdda4acc4ef129d 0xbdc30242d585aa 0x265624c88b492e7 0x220a4ccc5f51105)))))))) (q (q (q (q (q (q (q (w 0x299c1bc49a58926 0x26a619b8378934f 0xbaa3a9c4fd0ea5 0x17a24d8c2fd023e) (w 0xf9c2b7886f127a 0x3543d6486f8ae2 0x178412082c8927b 0x2ba123c2470c46)) (q (w 0x164431649cb8126 0x27c63a0875893d3 0x9a41b6822b0545 0x8a4115836c93f7) (w 0x282628c854893fb 0x283e007800d0265 0x285e1538a391485 0xb2237cc69b0df1))) (q (q (w 0x287611582a9038a 0x288e028805305d9 0x259251cc41d0b5d 0x151a527c59b0b3a) (w 0x1d043994a5f8a32 0x1cce29d87190b7e 0x1c643a087590c69 0x27c64f887188c6b)) (q (w 0x153234dc69b0e2d 0x152238bc58f0742 0xba2533c1cb0742 0x23fc39e4a6983d2) (w 0xc8a536c46f14d7 0x26bc2374a6f829e 0x9c01482d0935f 0x29ce2c7854494e3)))) (q (q (q (w 0x17ac53ac5ef1121 0x29e62bd862294ef 0x29ee4468591110d 0xb22025c04b0a91) (w 0x17941664a7d8bca 0x2a06201808894ff 0x22f232ac6550015 0x632541c5610abe)) (q (w 0x2340574a858126 0x2a2618a836c950f 0xba2545c1bf0599 0x9bc1764a8d84e6) (w 0x18ca547c2a711e6 0x16441ba897b92f6 0x2a4e54782349523 0x2a3c5444a958c12))) (q (q (w 0xd6c5484a8991e6 0x16442df4a9789fa 0xa2c144877a9533 0x1b4e36a86d28ef7) (w 0xba254dc75f06ea 0xb40be4a9d869a 0x13f44d78752953f 0x2a3c4f78a889543)) (q (w 0x1df2551c2a70596 0x2542124aa58512 0x4c00680fa954f 0x2aae02782e89553) (w 0x149238cc7410e31 0x29ca3a0c57d071e 0x155c4654aad8742 0x2ac628c8544955f))))) (q (q (q (q (w 0xdda348c6d50d21 0x274c36c4ab39306 0x25f236cc38b07aa 0x14aa4bec75306b6) (w 0x18c24e9c6210bba 0x92c0e24ab589fa 0xbc1fe402d805a 0xff62b8860c805f)) (q (w 0x16b22d8c56d0b61 0xe0c1df45ad8ada 0x146e1c3851a877f 0xe7a22ac38508a9) (w 0x15b42d7439f8702 0x162e2b5858a8b5f 0x263a2c6c56b0b19 0x15b451c460d8ada))) (q (q (w 0x15e62b38578931f 0x7620eac1a303a9 0x68c0eb41d98346 0xe2e1be838a83af) (w 0xea21d3c37f074d 0x15a42d043a986fe 0x168e2b485a28b43 0x6b22cfc5690b3d)) (q (w 0x1ac4c541ad8342 0x285e17b8a169317 0x2702123c343048d 0x15a452749c18ad6) (w 0x9ae13588f69473 0x243247bca8f13dd 0x194c005490d802a 0x1926324800a8ca7)))) (q (q (q (w 0x89a005c6510015 0x1aac11346518d4e 0x1a9e37183d4844f 0xf52355c6e507a9) (w 0x1bac1ea46e38dd2 0xf5637683d48dcb 0x1a02335c7370cd5 0x1b5434746818e26)) (q (w 0x19b636a866c8d1f 0x194236ac7490db5 0x1d2435346518e92 0x19263a586488d4f) (w 0x1b72355c74b0d55 0x1cec39046db8e76 0x2e395800a8dbb 0x1b8a113c72b044d))) (q (q (w 0x1c1c36f46e38e56 0x194e38386528dbf 0x19a2372c7070dc9 0x1b1c34446698d8e) (w 0x1a6636386988d13 0x62339c6c70ce5 0xe1400c43df87be 0xe061c08018870b)) (q (w 0x62363c7ed0031 0xe0c00c437b86f6 0xe1e1c380188707 0x621ecc3d90031) (w 0x202c00c43e587ca 0x1bae43380188dd3 0x62376c85b0031 0x21fc00c470790f6)))))) (q (q (q (q (q (w 0x1c8643980188e27 0x62395c85f0031 0x21ac00c47379082 0x1d263c780188e77) (w 0x623a5c8630031 0x1dac00c478f904e 0x663d880188ed7 0xfa200bc01707d1)) (q (w 0x541f440118022 0xfa650f82ee802b 0x2432135c01304d5 0x5c43b47b1801a) (w 0x1fb646b8011002a 0x202e3af86c105b1 0x176c304829b0691 0x209e2bd86290c42))) (q (q (w 0x21060db82ab0599 0x221242dc98306e5 0x20c242fc5ef0bda 0xb32431c8370b22) (w 0x21ae1538867836a 0x21ce461855b11c9 0x21ee424855b10a1 0x21fe2a8855b1191)) (q (w 0x17ac486c5ed1181 0x27be2f8882e9307 0x78c2a34a1f8bda 0x271e4e385c4949f) (w 0xa34030842f040e 0x15342c7862e956f 0xc941bc4ab98bba 0x2af601882c89577)))) (q (q (q (w 0x5f250eca1d0552 0x292c22c4abf805a 0x130406a81411497 0x7340e886b89583) (w 0xaa450e82ca8d73 0x2b0e081864c943b 0x2b162c881cf0a75 0xf52563c4eb0c61)) (q (w 0x1bb2564c4290856 0x17843134acb81ca 0x2b3e0688140959b 0x223a568c28b06f1) (w 0x15a42df4ad390be 0x6841004ad58ace 0x113c2594ad78346 0x312259c6070a06))) (q (q (w 0x5341558451024e 0x2c33b40c581ca 0x1c8c2bc411b8236 0x24c428846778dca) (w 0x12dc2758ac70e47 0x2b6e08182d895b3 0x12dc56ec4eb0a21 0x2b860ec820095bf)) (q (w 0x40606681010275 0x1b0a571c6090c49 0x22fa19cc339044e 0x2c33846c38bf2) (w 0x19c625d8adc8017 0x225a56ec5ed10c9 0x140c3f64ae58bda 0x3243294ae78a0a))))) (q (q (q (q (w 0x2bae2c8853895d3 0x1d1c576c6d306f1 0x12044474aef8c02 0x1c4a579c5f915e3) (w 0x2bd646f8011002a 0x2bde03e806d0161 0x1452543c067150d 0xd7c3184af98856)) (q (w 0x16c083813e86bf 0x2b0e0868ac2820f 0x18c24e4c0c71391 0x2a1c43b4afb9226) (w 0x4b443b4a8795ee 0x17cc45f4127824e 0x96412d863295ef 0xb3c153830a84b3))) (q (q (w 0x1a9c3774afd85a2 0x234443886a78866 0x15b413989c295ff 0x2e00580e09603) (w 0x2c0e02f80d90281 0x105620784150a71 0x10ca582c6830e8d 0x132a1e8c3d307a2)) (q (w 0x193438280cd0192 0x18921e9c6e70dc6 0x18b2219c2cf0bc2 0xd443184b078ad2) (w 0x2c1658286009613 0x1512585c4470ba9 0xc941b94b0d8762 0x144c205862c961f)))) (q (q (q (w 0x2d40054b1189e6 0x2c5601a83809627 0x298258bc0e90dd5 0x120442f4a6180b6) (w 0x5c00a86ea9633 0x3e43834b1b8022 0x5045288206963b 0x2afe55f8afc963f)) (q (w 0xbc2590c32515dd 0x13cc3184b23825e 0x2c9e0e582f0964b 0x29ba594c0170705) (w 0xa0c3564b2b8c12 0x7a42a34b2d84fa 0x2c645724b2f8b4e 0x4400a872a95cb))) (q (q (w 0x1b2258cc89d002e 0x64c5434b3195f6 0xd963628364950f 0xdca362c931129d) (w 0x2cc41b94b338da6 0x259259bc329166b 0x1b341b94b399612 0x244c4a74b3b94c6)) (q (w 0x29965328140967b 0xdda59fc9130c65 0x134c3f6497b92f6 0x18243134b4189c2) (w 0x228457988be9687 0x2cc41bb4ae595ca 0x2cc648082d895e7 0x8d25a2c58f0c59))))))) (q (q (q (q (q (q (w 0x18242a4854504e6 0x18a431285830bba 0x17262e48622968f 0x2d2621b843f0fd9) (w 0x188a5a5c96d0fd9 0x1c8c3184b4d8c12 0x288450b81c48e47 0x169c2a54b4f85ee)) (q (w 0x2996532837696a3 0x8d44e185830c45 0x404581864c96a7 0x27f45a74101820e) (w 0x2c52083ca471512 0xd5c16c4a89802a 0x2d5e360871c96ab 0x2d6627984eb0dc9))) (q (q (w 0x13ae27984eb0dcd 0x2bd646f801715e9 0x144259fcb3f0e11 0xd144b64945928a) (w 0x294409f496d8c6e 0x25da5adc20514a3 0x7cc1764b5d818e 0x2d8625f851096bf)) (q (w 0x2d8e0a088f10a25 0x6607b80f90031 0x2ca61d583b31651 0x210c5b2c5f91091) (w 0x5c00a872096cf 0x2cc43644b6991a6 0x2dae07483829663 0x1baa5b6c5f91121)))) (q (q (q (w 0x3a400c4b6f8be6 0x151413981ee8033 0x298c5224b718a92 0x146e2b7851a948b) (w 0x277e1ab8b3d13bd 0xb2a5b9c48915c9 0x1b044ce4abd957a 0x73c562871d16eb)) (q (w 0x2dde2fa8884958b 0xdda5bcc5f311c5 0x1abc3d649939326 0xff25bdc4b50982) (w 0x24c43164b7d8952 0x24c05649318a22 0xda453440ad852e 0x3dc51382ca94d3))) (q (q (w 0x124c2fc888096ff 0x13d41ad897a9703 0x14ec38c86cc9707 0x2b945c08896970b) (w 0x11941674ae596e6 0x2dce08487d488cb 0x21225c0c4190b5d 0x144a5c3c81305e6)) (q (w 0x10c1d34415882a 0x102c20485389713 0xa141bc4415882a 0x2e364a187449717) (w 0xac20081730111 0xae05480af048a 0x18820b9c4550bd1 0x12402542458af6))))) (q (q (q (q (w 0x2e3e497846e8097 0x156c40d4b918a22 0x16443194b939026 0x2e5e1ad84f5172b) (w 0x2e662e18a290a29 0xe2a5cdca7f0a51 0x119a1c5c6450dae 0x17c440246d78896)) (q (w 0x15fc0de8526973b 0x15140528546973f 0x2e8628c8526814b 0xf525d1c8ff08dd) (w 0x146429246738ce6 0x2a3613b8a8c974b 0x2e9e092812b0dd1 0x2ea607c80e90dd1))) (q (q (w 0x291a5d5c1ed1411 0x1812555c2a71556 0x13c0f94bad8c6e 0x2ec628c80a4975f) (w 0x2a4a37ec6fd0a71 0x18943148609049a 0x99c0f94a939442 0x2ed64f8862e9767)) (q (w 0x2a2a1a0c3411379 0x13a45c849bd81e6 0x4442384bb78972 0x2eee28c85e89773) (w 0x3542608a4b0275 0xb2c1558b149497 0x34c09d4bbd85a2 0x2ef65de8466977f)))) (q (q (q (w 0x2f0606a84c108b1 0x275c138c4ef04e1 0x2f162c78bb09787 0x29625e3c37f1771) (w 0x13c45c84a5989de 0x216208ac1151793 0x2ee43c64bcb8bde 0x2f36240849510ba)) (q (w 0x2f3e1bf873d11fe 0x119c2f6839310c9 0x2f4e2f8882497a3 0x18025e6c37f1799) (w 0x2162535cbb914d6 0x21845eac5ef091a 0x2f661d6854497af 0xb425edc0990319))) (q (q (w 0x13bc4884bdd836e 0xdea5efc37f13ae 0x119a1bdc0170022 0x14045ed4be18a46) (w 0x2f8e26f862697b7 0x2f9639e88ff1771 0x21725f3c5191341 0x16ec3194be98912)) (q (w 0x1c243ae83770a26 0x1c0447f89f50da6 0x26325f5c9d709de 0x5d409d4bed8c72) (w 0xd54391417588e2 0x1b2c38d8bc086ab 0x4441bf8a5497df 0x2cc6598837294ab)))))) (q (q (q (q (q (w 0x18ba5f8c28906ed 0xd5c4854bf386ae 0x2fde1fd858a97eb 0x149a096c12d08f9) (w 0x163c2a54bf98af6 0x2f0e1bf8bc297f7 0x149a5fec6c116a9 0xe4c2924bff8582)) (q (w 0x26ae0e789aa9803 0x2162601c1b71011 0x21d2602c5ef0902 0x177c3124c078bde) (w 0x302e24a88589813 0x2172606c73d0c01 0x541bd4c0f8902 0x2d362bd8b4c86f7))) (q (q (w 0x14a21bdc86d06f5 0x4445aa4c118a32 0x3056127858c9827 0x2f565ea849910e9) (w 0x218260bc28b0b85 0x21f441f8bd51786 0x30661a6818a9787 0x18ca5e1cbc317d1)) (q (w 0xd144af4be99266 0x301e5e18c069837 0x21d25e6cbcd107d 0x2f3260ecbc30bd6) (w 0x2f36603885911fe 0x21a460fc3931749 0x15ec49388090ab2 0x17ac2f6887910ca)))) (q (q (q (w 0x21d45e6873d0c02 0x2f4c60388591786 0x21a25e6cbc310ea 0x109c2aa83cd075a) (w 0x4fc28a860100ae 0x23fc34187090e7a 0x21745e381110e02 0x133c26d837b180a)) (q (w 0xe4c60e8879096a 0x2f3443885ef10b2 0x21d45ea8861107e 0x300c294437b9786) (w 0x178c5e786010ac2 0xe4c2f8882517a2 0x2f3443885ef10b2 0xdec5e18875107e))) (q (q (w 0x31c52a8c0e86f7 0x20fc2f7885906f6 0x21d456e8bc310ea 0x16a42e9437b9786) (w 0xdec24a878c907f 0x2956278851086f7 0x2f0c43a837b1795 0x2b760f2821886f7)) (q (w 0xdca5e1c5ef1815 0x78c10c4bc7865e 0x2bb61458aec979b 0x2f3e145859112f5) (w 0x2f0e5e1849f10e9 0xb325e8c1e305d9 0x2baa5e9c1b701c6 0x15ec4934bd586fe))))) (q (q (q (q (w 0x156443888091807 0x18ec4c34c058aaa 0x21844388987888a 0x163c43e84ef17aa) (w 0x23fc4c2846d0a72 0x216460286010e7a 0x17b42f7887910ca 0x209442e837f0bd6)) (q (w 0x2f7c5eb4bd58be2 0xa9c42e82f1069a 0x3fc1bd85f1104a 0x21e428c893a97af) (w 0x15842f5886510e2 0x23fc39e86010abe 0x2f2c246886113ae 0xdfc5eb81e31012))) (q (q (w 0x2f54434885d06f6 0x24ec4384bd790fa 0x29a44e14bdf8ac2 0x202417981b71442) (w 0x219442c851917be 0x17ac2f685ef10f2 0x11c447f873d0c02 0x2174436837f17ae)) (q (w 0x21a42f88825054e 0xb2a436c37b17aa 0x1d4c43e4bd585e6 0x42c23889f50eba) (w 0xdfc42e886d0fa2 0x1f462408bc30f1a 0x21b617981b713a9 0x14a23e8c7d11795)))) (q (q (q (w 0x1c410c446388c6 0x4400b86ec9797 0x16ba5ebc88b002a 0xaa41644bdf84da) (w 0xa542e94c05836e 0x301e314833f0b4e 0x302e0ef82950435 0x924607c0350381)) (q (w 0x17742938c1d8a4a 0x18dc2bd895f0c42 0x308e28c893e9843 0x2d0a553c439154d) (w 0x1d22612c235067e 0x1e740088015002e 0x11340748656984f 0x10d421e80149853))) (q (q (w 0x10f608882d8886b 0x445b44c2b9202 0x26845414b6991a6 0xc40138212985b) (w 0x30c620483a8985f 0x1fba619c4ef08dd 0x30de2498c358bf2 0x256261cc5f51001)) (q (w 0x30ee40186c10ebe 0x1d4a61ec5f50fdd 0x2b9261fc6c91226 0x4c409486c71516) (w 0x310617b82a70fe2 0x296409d8b5d0f4d 0x23fc38487010d06 0x2b5a5aec4ef08de))))))))) (q (q (q (q (q (q (q (q (w 0x30dc3fa4c438516 0x290c1a18c38986f 0x1f241b38235037a 0x3fc0858a47151e) (w 0x30e2622c2f70ff6 0x38261cc2f716ba 0x1d7409d8b110ce6 0x23fc4fa86830e12)) (q (w 0x11bc26184c70e02 0x1fac00480031722 0x20045db84ef0ff2 0xba2001cc390562) (w 0x31145ae40e183c6 0xbdc61b84930fde 0x1fbc5bf87a68ce7 0x250c1b98b61066e))) (q (q (w 0x18c43af875d0da6 0x3fc5238a8f069a 0x1fec33988010006 0xe27782f7054e) (w 0x285c16580b90d8d 0x2aac17481db1386 0xbdc15387fb148e 0x56c04d83748ce7)) (q (w 0x19ca045c08b0292 0x22a04dc4ef1402 0x1b8c1ea86870cd2 0x14441f7840d094a) (w 0x88400480070a26 0x5fc3fc87eb044a 0x1b4c34889430302 0x1e27a875f0eba)))) (q (q (q (w 0x86a004cc2f10d5 0x1c04d408b808e 0xbdc30286390fe6 0x1b1c09487f1000f) (w 0x3fc17b80090116 0x1b1c0778a8a8013 0x22e1538121023a 0x2b5c2ab8a5f0fed)) (q (w 0xa2c1bb86cd138a 0x26e17b8bad0ffa 0x30d2001c00315c9 0x127c3c24129891e) (w 0x1fd409487f30006 0x243f2809b0253 0x9bc13487c91006 0xa9c5478a8d06d2))) (q (q (w 0x2872004c34d05ee 0x3fc1a6836d000e 0x4c43f8812b0f92 0xa9c16580b90d8e) (w 0x244e18a1705ee 0x12643f940078ff6 0x1b1c07187850006 0x270c50b82cb1006)) (q (w 0xbdc15387fb0012 0xc24787f28137 0xb2c50b878501f6 0x30d20a4c2f7054e) (w 0x4c3fa814901e2 0x270c16588030136 0xbdc15387fb0012 0x18e426c8a928137))))) (q (q (q (q (w 0x3ac3c280030fe6 0xb2c40180070136 0xa9c3fd80091386 0x16443fb400385ee) (w 0x1fcc5118bab1706 0x285c4ff8bed0d8e 0x200c1b387c9063a 0x1f940de82350516)) (q (w 0x244e182c9036e 0x2eb43fe82a70ff6 0x3ea003c2f70006 0x1fdc2498bbb017a) (w 0x1b344e28ad70aae 0x2e5a04dc28b06ee 0x14443fb87091226 0x1fbc27a84c103da))) (q (q (w 0x3c43f986c705da 0x26c24e80e30116 0x200c3e480070f4e 0x8d43f28367063a) (w 0x2eb40de81b70ffa 0x285c16582c90006 0x1fec1a680091386 0x269a001c2f7054e)) (q (w 0x1b1c50b83250516 0x3fc55580c70172 0x2eb43fe86730fca 0xc523808b0f0a) (w 0x2a5c3e4400785ee 0xa2c3fb81251882 0x2a2c19281e90d8e 0x1fec00382cb0386)))) (q (q (q (w 0x1f9415382e91556 0x291c5d687fd0ce6 0xe40182f70006 0xe00181291005) (w 0x14ea003cb3b0275 0x124c61e40098d36 0x1fba001c0031002 0xa24532409b8926)) (q (w 0x5bc055412980c2 0x3e44334149815e 0x5be2f687f482b7 0x1ffa110c5ef0fdd) (w 0x5ba112c0030bde 0x3c4110426f90da 0x882206c0030ffe 0x127600187ff01d2))) (q (q (w 0x1b1c0ad82250fdd 0xa9c17681e1093a 0x9c10c422585e6 0x2a84401449d836a) (w 0x4c409587f10f92 0xbcc173849d0d8e 0x882334c0b901fe 0xba402786c702b6)) (q (w 0xa9c11280b90cd2 0x13e17980030ffe 0x852112c5eb1001 0x42c550466984d2) (w 0x1ffc027826e8ce7 0x22c0b7404f8006 0x9be0f48a5e8117 0x1ca2343cb050275)))))) (q (q (q (q (q (w 0x15ec112469b8db6 0x1fba363c5ed0fea 0x17ac2f788011276 0x11444fc80168f4f) (w 0x149c2928b15071e 0x14643d347c98af6 0x1fdc2af87a78fea 0x15843fe87eb8ab2)) (q (w 0xc3ff804f0fca 0x10344f383728ff3 0x1b4c15388f3069a 0xc3ff86010e8e) (w 0xbd404582f50ff2 0x18b2045c0030ffe 0x244c3f9840d89de 0x1754401858f0e7a))) (q (q (w 0x80c0308765088e 0x1ff413d81a10346 0x1d1c3528ad70516 0x1ffc3fc87850c02) (w 0xc02787e50116 0x200431d82249003 0xa2c3fe84470bb6 0x1843b28ad704f6)) (q (w 0x1a94101808b0f0a 0x6840d186010e8e 0x1ffc02787e50ff2 0x1b1c3fe42258006) (w 0x2b5c11288018516 0x1ffc30087470d4a 0x13c3f287f90006 0x1a944008ad6844b)))) (q (q (q (w 0xc3ff86010e8e 0x200602787e50ff2 0x12140f687c90c7d 0xec428c85a51412) (w 0x1f2429d87f68f93 0x111c2ed85d50b1e 0x1fec0d1828b0ffa 0x1f9400182a704f6)) (q (w 0x20040b787f9009e 0x1843b282250fe2 0x2b5c101808b0f0a 0x1d1c39e86a5130a) (w 0x1ffc0d081a30c02 0x1fe402787e50006 0x13e03081408007 0x310a045c6bb1339))) (q (q (w 0x179c166416f8ac2 0x6dc4d082208343 0x8863fb87f50a32 0x1fba112c5550ab6) (w 0x1ffa3b2c5ef091a 0x11ba3b2c7650932 0x200a3e4c1111312 0x1d943f9846f09de)) (q (w 0x27d400187e90222 0x68c08882db0d7e 0x1fa430283030f0a 0x12243f847858006) (w 0x6f452447858f0a 0x1fee0fb830a8ff3 0x1ff23f5c7eb0c01 0x1fae30087eb0ac2))))) (q (q (q (q (w 0x144a400c99d1005 0x249c3f74867884e 0x17bc36387e50fea 0x1b1e30087eb0aa2) (w 0x1fdc3d3c5ed0f4d 0x1e143d387fe8fd7 0x1fbe0d1899c8f4f 0x1fbc480873d0d8d)) (q (w 0x1fa440187a70fee 0x1e9e3c287ff0006 0x15542ad82210fc9 0x1e9c3fe86010ac2) (w 0x1ff2110c7850ffe 0x1d1c35287a702de 0x5be3c287ff0442 0x1802110c1a31001))) (q (q (w 0x884480873d044a 0xc3f4816f0fca 0x1e143ff87a70ffa 0x88628c8b0c82df) (w 0x1faa112c5ff0c85 0x1d943ff86430d8e 0x30ec3f8416f82de 0x26743b287f30912)) (q (w 0x5bc00187e90346 0x68c4ce89010e7a 0xe40180030fd2 0x27a20b7c6350a75) (w 0x13bc4ed41a389de 0x18d60ef8b508ab7 0x162a363c39308cd 0x2be2201c40304a2)))) (q (q (q (w 0x17f43f34765897a 0x119a04dc09b0006 0x9c461947858bbe 0x272a3d3c11104e3) (w 0xd6c1b947e58526 0x1fae1f784ca8fd3 0x1ffa3f7c2ad14dd 0xc3f3809b0be2)) (q (w 0xbbc07f846e8007 0x10642d8409b89de 0x174a3f3c5d30bb6 0x1fc61bc858f04f6) (w 0x1e323f9c9f113d1 0xbdc555478d9786 0x1fde179886a8feb 0x2f4a3fec5510a79))) (q (q (w 0x153c57547ff85fe 0x9ae1f0826a9003 0x41a33bc5670ced 0xf84285410785ee) (w 0xaac3ff45098a12 0x15642af88b68a17 0x207403a877c8fff 0x207403588769007)) (q (w 0x12dc25e83d490d7 0xc0688ae8924f 0x262626c8c1a9277 0x18a421985df17c1) (w 0xd1426f89cb8c4a 0x5c54449db81ee 0xf1c2ec85a913cf 0xfec0e2858b041e))))))) (q (q (q (q (q (q (w 0x119c1658235006a 0x17843048607049a 0x10cc31485710bbe 0x137c07b83450d5e) (w 0x100e201817c841f 0x16c10149ff8c52 0xc1c54a5f83a2 0x299617d86048717)) (q (w 0x2a262c1829d0bb5 0x2a4e30384d30d5d 0x11c254bc3fb0c51 0x111428b4aa1820a) (w 0x243e487813a8a2f 0x2c6a555c30f05ad 0xd0c3144ad79176 0x4142374ae98b06))) (q (q (w 0x4141d189ba95d7 0x26ee001846f08da 0x119a57cc0f916d5 0x2c6e57c8b0d8782) (w 0x37a59dc11305b5 0x37e00186450cde 0x117c01b8401010d 0x13d427888a4810f)) (q (w 0x1f5427787e28803 0x131c3bf44018802 0x5c3b5466f8ec6 0x1d8e3bc80150022) (w 0x444089811701bd 0x1de626c86268ed7 0x2f52499c93313d1 0x13dc3164b5d854e)))) (q (q (q (w 0x42c27c846e96d7 0x1b8637083a889f3 0x14425bfc5e308cd 0x8321f7c51307de) (w 0xc51c420d8006 0x1ae600186b89473 0x1922322c0030c89 0xc32a46498006)) (q (w 0x1936001864c8cab 0x1ab2329c0030ca5 0xc34546ad8006 0x1aa600186a88d17) (w 0x89a328c0030ca1 0xc08d42278006 0x2ce60018b388237 0x2cb24b2c00312c9))) (q (q (w 0xc19c4b2d8006 0x40600181008673 0x2a1e9c00307a5 0xc589400b8006) (w 0xe0018ac29627 0x2232561c4270bb5 0x29925e1c8910c6e 0x1a5c0eb4bd38c6e)) (q (w 0x15444254bd58ca6 0x1b8c3824be19092 0x2262382c7eb0dc7 0x25925f6c89717ce) (w 0x293a142c6a7050a 0x108c0554a4f8a32 0x306e2c1824b0baa 0x1752599cb330ebd))))) (q (q (q (q (w 0x5ba61ac24d0482 0x199261bc5910a9e 0x243a332c0630c8a 0x543a54c398222) (w 0x30ee45680170022 0x2cb261ec65507a9 0x31061b98379069e 0xb2453882ab0e91)) (q (w 0xfe61fc8a9694e3 0x188c314860709c5 0x86c0148214952f 0x944127817c9887) (w 0x311e17a8a8e988b 0x243a08cc6490231 0xbcc5104c498216 0x37e05a80de9897))) (q (q (w 0x313627684e90dcd 0x282a12dc25b0b3d 0xbec17782eb03b6 0x3bc17a8a8a9417) (w 0x56e179815a989f 0xc8a628c0f908cd 0x1d62629c5dd0bca 0x73c3178201138a)) (q (w 0x188a62ac5910aae 0x300262bc56b0ae2 0x151262cc56f0ad6 0x15b462dc54700a6) (w 0x1b6c1d44c5d8ade 0x73c16b4c5f8dce 0x8040d2852698c3 0x222a631c56f0ad6)))) (q (q (q (w 0x1a0c09e4c658bde 0xba45d782ea98cf 0x31a608889d0975f 0x296a370c6550dc1) (w 0x296e2a682f10742 0x222c62c85ed15ad 0xf9c1f183dd0bde 0x149c607852487bb)) (q (w 0x15bc2b5822d07c7 0x44e089846e981f 0x1742635c4e30c4d 0x294456863d0892) (w 0x11262b7856b0ada 0xf042f685251175 0x112446b856f0ad6 0x8c411682a10546))) (q (q (w 0x277e27789de8893 0x31b62b7856d0a89 0x31b2607cc0f1175 0x2acc30044498892) (w 0x31be2f688ba98db 0x8c445d894d0a4d 0x25362b7856b0466 0x20d25bacb750e8d)) (q (w 0x31c62f885ed129a 0x29446b84498892 0x31ce2b788ad0ada 0x112463ac49911ad) (w 0x17d4445444998e6 0xa9c43782ec98e7 0x31d66388c7498ef 0x277c63cc4891139)))))) (q (q (q (q (q (w 0x20d263dc8ad04f6 0x122463b8c7d8bfa 0x31ec42782fb1116 0x31c446b88df18ea) (w 0x31c663888d70926 0x22ea63ac5f511b5 0x17ec41a48bb8bf6 0x22742418c7298f7)) (q (w 0x174431b8c7498ff 0x15b424984471116 0x8b415182a10ad6 0x2672150cc710462) (w 0x26763a386c1039e 0x31ba638c59d0d51 0x319415088d718b2 0x1bda150c2a111ae))) (q (q (w 0x17e444546f784f6 0x3196489890a98b3 0x149a637c6b90401 0xa842b7856b0412) (w 0x3206104852c98eb 0x3162641c59512c9 0xa9c51285e908ba 0x15bc118857103ea)) (q (w 0xf7446b82090892 0x237a104c2a1129a 0x213c0e5827b12aa 0x826150820903c2) (w 0x22ea159c2b306f1 0x826104883518ea 0x17f441a897303e1 0x8c410483dd11ae)))) (q (q (q (w 0x236a45dc4490542 0x11a445d863718fe 0x20d415385e908aa 0xf9c2b884570bfa) (w 0x4c11682a30ade 0x8c410481f103e6 0xf7446b84490542 0x7c4249888a83e3)) (q (w 0x31ea0f8c3dd11ae 0x25cc17d8c0f12e6 0x151c62e81ee8413 0x231c05288ac83df) (w 0x20641a48c6109b2 0x15b411683050606 0x31e2116c56f0466 0x231c2c8863309de))) (q (q (w 0x174c469856f014a 0x8ce2b5856d03e2 0x35448484871139 0x135426c888b0f7e) (w 0x8b43ce8233115a 0x1b34480891314c6 0x315c19283730d92 0xd5c2b8856b0c42)) (q (w 0x236c46f8209109e 0x8c42b681ee845b 0xd5c46f41ef8ade 0xa862fb88348467) (w 0x2b921a4c22d0602 0x271416e8c630222 0xddc36486cd1202 0xa84181879d0516))))) (q (q (q (q (w 0x7bc46381cf0aae 0x8b411983491032 0x174c4698209109e 0x7be2b5856d03e2) (w 0x13bc08889af0819 0x7be0f7860483e3 0x2532104c0f10595 0x4c1a681f3186e)) (q (w 0x21bc0e58455148e 0x15c41538c770bd2 0x234c46f83e70462 0x22b405288c70c6e) (w 0x15bc2b681ef0c72 0x213c249888b18fa 0x164423484ef03e2 0x15bc2b680a5118e))) (q (q (w 0x1e7446f863711a6 0x7bc31c88ad093e 0x7be0f7860318f2 0x7bc46d849318e5) (w 0xadc29b89b883df 0x4441ab81f109de 0x8c61458c54845b 0x194a119c94506f1)) (q (w 0x202c4a742a194c2 0xc0e54d890a856f 0x4ea1a4c0310381 0x166c31643e78206) (w 0x49434f440d89e6 0x1ff2157c44d055e 0x235a0e8c1d1074a 0x4ea0f7c1ef07ba)))) (q (q (q (w 0xd4431743dd8006 0x15ae204846c8893 0x15b60a0805f0ca5 0x17122b7c68b1591) (w 0x12e456445718516 0x195225cc5110a26 0x11b234fc105021e 0x2b24289479d8742)) (q (w 0x1ff653686008f7f 0xf6088803d05b5 0x20661ac83510d59 0x27a241acb3d0e79) (w 0x21be39e884f9226 0x249a445c40b12c9 0x98c29d489d8852 0x216c30048ad84ba))) (q (q (w 0x16c087813c90b7 0xfc0218204827b 0x2c9c100403f8752 0x3cc07286ea840b) (w 0x231e19988189177 0x1a7c32a83a508e1 0x235e31d898c91a7 0x236e23684110c59)) (q (w 0x2d4246fcc3108d9 0x184103494583d2 0x255631d8988929b 0xb724c4c2830d51) (w 0xcbc15a42dd8a6e 0xdc65968370931b 0x25da536c57b0bb5 0x2b5254dc0eb05ea)))))))) (q (q (q (q (q (q (q (w 0x7bc54a4b278516 0x2cf60f68548952b 0x2d4600f8025040d 0x303e0d3832d0569) (w 0x18c2618c08d00a9 0x15ec2964c55861e 0x3166090870698af 0x70262ec5dd0a49)) (q (w 0x24645d24c618b0e 0x8d2631c82f1062 0x7bc3d8423583de 0xfa60f783e88f63) (w 0xcfa47bc1ef11ed 0x7bc513433f83de 0x26fe0f789be944f 0x270a0e1c1ef0385))) (q (q (w 0x7bc55149c383de 0x460f780109547 0x5a00ac1ef0029 0x7bc5a3401783de) (w 0x2d4e0f78b52968f 0x301a594c1ef1651 0x7bc21a4c0783de 0x30960f78c24886b)) (q (w 0x282a4f3c1ef13cd 0x8ec57041ef83de 0x80411e81ac9417 0x2b8609582ee847b) (w 0x211c15382f50595 0x31d61a986ac98e7 0x1cda622cc450b15 0x1c1a63bc011002e)))) (q (q (q (w 0x5439d4c79802e 0x2e6a63dc011002e 0x15fc2964b9b836e 0x5c3744c7d8366) (w 0x1f401b46e98022 0x4400a8c78806f 0xc9c19686ac98f3 0x321609286ea98ff)) (q (w 0x36c4164c878256 0x77410c4c898f2a 0x1e7c06d88369917 0x20bc06d8796991b) (w 0x1fc040858a991f 0xf32648c17d0c4e 0x86a649c439075a 0x6dc608429f853e))) (q (q (w 0xa5414d8234992b 0x2efe0858bbe992f 0x5dc03f814f0469 0x312a64cc33f02fa) (w 0xd9c11a4c9b836e 0x6dc648436786d2 0xd1416582d10bc2 0x32760d78c4a9923)) (q (w 0x327e0ee809700a9 0xf3249ec93d0f15 0x3cc3a44ca187ea 0x2152651c78101ca) (w 0x11c1094c5998b2 0x1ba600a86e8994b 0x1f1a63bc01518ed 0x329e06380d512ee))))) (q (q (q (q (w 0x24fa654c2a717a1 0xf52655cbd10bca 0x2b7c1f7869f0812 0xdfc27780d90a26) (w 0x2142f0895a995b 0x5f41658c91035e 0x2b824adc8f505a2 0x325c10d4ae183c2)) (q (w 0x32be30482349923 0x32c6092812b0e95 0x32ce06680d90ca9 0x32d646089770f71) (w 0x22dc46689c31935 0x312c0d78366996f 0x270c13482129973 0x32e64e18cb89977))) (q (q (w 0x32f6611898f149d 0x2f441e282ad1921 0x8d2648c1e31956 0x16fa327c3670c9e) (w 0x15ec62e4cbf8b32 0x21da661c2451983 0x151a662c12b024a 0x3543d04cc7931e)) (q (w 0x28a42e14cc98f86 0x332e27887de9453 0x33363e380d50f49 0x333e3e28a591165) (w 0x33463db80d50f29 0x263a669c10f0ca5 0x2f4448382ef04ee 0x11b25e8c1e31956)))) (q (q (q (w 0x27d44a1846f195a 0x11bc1a689109957 0xd9c5138c9c9223 0xb1c65d4c9d86d2) (w 0x9a46528132995b 0x289c0ed82e9193a 0x48407d4ca5854e 0x87265dc0b9001a)) (q (w 0x284266ac52d0792 0x1902497c46f125e 0x1d744f44cd78b9a 0x32444c74cd993ea) (w 0xbbc483893f04ee 0xbba648c2ed0bca 0x864134886b0172 0x21b40fb849d042a))) (q (q (w 0x326c4e181db036e 0x32d266dc8e7117e 0x329464d4cb590da 0x326c45d4ca5836e) (w 0x2a3c17681e1144e 0x13bc2608b9099bb 0x17e43dc88a719bf 0x13bc48887f499c3)) (q (w 0x3fc65288a71176 0x56465a80e508d2 0xa9c0ac8cb519ba 0x32044e18cd69223) (w 0x1c401981db043a 0x326c05c80fb093a 0x3fc670886d036e 0x16440b74cb588ae)))))) (q (q (q (q (q (w 0x229c5e984ef117a 0x13bc57d416f9182 0x270c66788b30e12 0x32dc0e5816f1936) (w 0x291c54782ed069a 0x25cc4888cb51952 0x336c1538499093e 0x5be2f785f50bf2)) (q (w 0xf5c22083bf0799 0x270c12182a50b1a 0x76c0f1821d1902 0x3ec24e80710066) (w 0x50c65285b31976 0x326c4b980b9145e 0x50e461886d036e 0xd2c121824f19a9))) (q (q (w 0x326c18a89c3144e 0x291c54788c3036e 0x336c0b781438286 0x17d42f7846908ae) (w 0x2f14418416f8bf2 0x292224ec9e90c5a 0xd9c2f289118366 0x72c3e682ed05de)) (q (w 0x218c3c4853b0216 0x3fc611849f1062 0x1c64236846f0742 0x13bc24e8759135a) (w 0x299431c882d107a 0x20ec4178bd3106e 0x17d42fc816f1072 0xbcc41c416f8bde)))) (q (q (q (w 0x5be2f7816f05f6 0x151a14fc075053d 0x19745dc4afb8b4e 0xa540ee821a8cbb) (w 0x181c2808b4a978b 0x140628087ec9697 0x235c31d8b4b0a2d 0x145e0ca88e7068a)) (q (w 0x8d25a5c63b0489 0x292411a4c818b0e 0x99c4e18c0514fa 0x1dc652c219043a) (w 0x32de45f8cb5836e 0x332465dc357000d 0x333e3d08325068a 0xe0411a886b1915))) (q (q (w 0x14a452482ab0066 0x30141688a7d0592 0x23a2602c1b703ee 0x17d44738c05199e) (w 0x1e8408885f9117e 0x239c65b85ef10a6 0x5bc2f785f90bea 0x28b62fa8a2c980b)) (q (w 0x3012645c1b71949 0x319c3804ca5893e 0x32de2fa885498cf 0x2b72667c4991809) (w 0x32944ee4add80d6 0x2c04136821499ab 0x29fc16880a51386 0xf5c1cf83cc94ff))))) (q (q (q (q (w 0x152c1368bdf1702 0x1ac0f2898b076a 0x302c1e286349703 0xaa40d7823499af) (w 0x22ca66ec2cb05a2 0xe8c32c4ce18bea 0x1c1a32cc4ed0852 0x229a671c0f301ca)) (q (w 0x27a44254ce58bf2 0x1cdc5d68b8110a2 0x24f41a288f512ce 0x32ac3ae87a708ae) (w 0x1d2a673cce509de 0xd1447a89671702 0x33ae5d68b8099d3 0x33942778c3916c9))) (q (q (w 0x33545168a3319ce 0x3014652816f199e 0x9c42fa88ea945b 0x27646708cb70222) (w 0x3014652816f0932 0x13bc2608474999f 0xc9465183570f2a 0x1e943a48a711082)) (q (w 0x32ea538c1b70f16 0x210416480c7064a 0x22d43a581110556 0xe0265dc1b7108e) (w 0x1eb266acb9b1082 0x1f1a670c73701ca 0x444138871301ca 0x1e41c54ce199c2)))) (q (q (q (w 0x1c6c0b4845900f6 0x1c54385810f0d1e 0x1da42778a591722 0x1e6260837b10ae) (w 0x1c3f184e71831 0x44408a8b9104e2 0x2e4164832500f2 0x67c05982ab0176)) (q (w 0x33840ac84c101f6 0x32ec66a80c708ae 0x1c403a849914e2 0x6dc6678c8b00d6) (w 0x30140b78a2d0a3a 0x17d441d4007994a 0x181203dc00700f3 0x1c41c807b0c72))) (q (q (w 0x1d7424e407b8bde 0x20e437987888177 0xe2e00385ef022b 0x20f424ec7a71045) (w 0x1c03d882d0716 0x136428b400782de 0x1784622877880f7 0x6d4041838b859e)) (q (w 0x5dc01c814d10ee 0x6540638cb302fa 0xc04361451789b2 0x4fa347c5ef000e) (w 0xd5c47446f3948a 0x5f4149802e948b 0x21ac0ca81dd042e 0x8d41cb87df10ee))))))) (q (q (q (q (q (q (w 0x23a45248529122e 0xb3c2f282a90556 0x31c664834509b2 0xdda48bc1b703ee) (w 0x245c4814c058502 0x22c447387a10222 0x29162f78a450bde 0x17d4522850d0941)) (q (w 0x115c18088530d1e 0x1c4a5816f08d2 0x240a347c1f70bde 0x12644164a458222) (w 0x17bc34788391833 0x3114138883c988b 0x1a3c41187890222 0x17bc0b780071296))) (q (q (w 0x1bf4236400783ee 0x1a3e1d184fb0b36 0x2fe40378069070d 0x1bf60db850b1916) (w 0x252e2be838f0a59 0x1a622c51917f1 0xa0465f4ca58bfa 0x6e41cb852c997f)) (q (w 0x339e0a68876999f 0x14ea0f7c36703dd 0x288c1c14bb5976a 0x7d613381f499db) (w 0x1c1a677c1cb05b5 0x1452678c1250256 0xda41784cf3885e 0x15c1d083cc99eb)))) (q (q (q (w 0x33e62788c4899ef 0x78c49f83c50435 0x33f624c884699f7 0x33fe1d283a31879) (w 0xdda5fdc3a117f5 0x2540574d01851e 0xa6414982349a07 0x10bc4a38d009a0b)) (q (w 0x342632988189a0f 0x163c4658a4f10a5 0x342e5b589e9129e 0x27fa686c27f12f5) (w 0xd3c63a49ff867e 0x343e1ad8b9498eb 0x3122548c28f1521 0x2bec11a4c4989fa))) (q (q (w 0xd9c17885e5055a 0xe3c62e86209a23 0x13bc4744d138b0a 0xa3c5148a109a2b) (w 0xcfc5a34d17885e 0x127c3c54b478c6a 0x346e24f87989a33 0x347608783a502e9)) (q (w 0x189268fc10b0275 0x2d140524d21867e 0x348e5328846814b 0x349611a85ab184d) (w 0x16ac21084230311 0x9e42578a089a4f 0x16bc13982771a53 0x23c40274d2b9a4e))))) (q (q (q (q (w 0x11ba697ca111a5b 0xc9415a4c6798ce 0x34ce21c83cc9a63 0x2b7c02d842907a5) (w 0x4fc5c885130eca 0x1c24380868301b2 0x34d6277846f11fe 0x8d269bc5a50a95)) (q (w 0x10843274d3994de 0x34a60f48d289a77 0xd9c6948d3b0b5d 0x34ee24f87869a53) (w 0x12ba69ec2490381 0x31842944d3f84f2 0x6fc2944c618a4a 0x16dc3164d41872e))) (q (q (w 0x2a0e5418b929a87 0x2e4e410856111c9 0x351641b85611009 0x23226a3c1b71889) (w 0x2c7a6a4c8150ac2 0x331c2a44d4b80c2 0x353605c83e8998f 0x34e26a7c10b0fbd)) (q (w 0x152269cc2f103d2 0xb7c48382351a7e 0x10e45434d3f855a 0x5440a680810fda) (w 0x29b26a8c17702fa 0x1ad415a4a6d888a 0x22f42aa88b68d6b 0x34de1d68d369aa7)))) (q (q (q (w 0x17524f0c38f13c1 0xd9c69c4d55852a 0x355e2c182349a73 0x17743048b2f0c52) (w 0x17f441c4d598c4a 0x2f662d28bd89ab7 0x8d26aec2670ba5 0x126445447ef8fde)) (q (w 0x144c69687629abf 0x1d8e2138437088e 0x176a696c2731ab9 0xf8c29383c70482) (w 0x35762c785d087c7 0x1fc21f1c3e30a49 0x144438a89310da6 0x15ec41e87f189de))) (q (q (w 0x29e4192882d096a 0x17f424c83e30bba 0x28ec2bd86371842 0x134c3134a3b9ab6) (w 0x72c5fd4d618c0e 0x1824597823497f7 0xd9c0c64d638bba 0x2962ee80a49acb)) (q (w 0x2546314857312a1 0xfa2399c1cb0e65 0x179469f4d6786ce 0x309269fcd6706ce) (w 0x34e4178861303d2 0x18246404d3f9a7e 0x161c1b387ee9903 0x1b9440c47ef8c4e)))))) (q (q (q (q (q (w 0x16445d887989ad3 0x2c0c6844d6b8b1e 0x1a0c369828b06ee 0x43c02d8c669a13) (w 0x1be637c81fe98cf 0x1efa695cd2b1761 0x1ccc17847bf8d16 0x16445d8884a8e67)) (q (w 0x1a7c44e4d6d8b1e 0x4ec58185110a26 0x1b343688a631286 0x35be02d813e913b) (w 0x1eac2c381931a51 0x24c425a84c10c52 0x14342348bb10b1e 0x12d44a84d2989de))) (q (q (w 0x218c41889310aae 0xc942fc882f1a52 0x1f343b380ff06f2 0x3124697890f113a) (w 0xa2c4128833093a 0x254608a84ef106e 0x7fc103855703b1 0xd6434b88190476)) (q (w 0x4e41bb83790ca6 0x34d436886a3021e 0x32ac4ef80cd01b2 0x34a6277828b0c1e) (w 0x20cc4a88d71822a 0x14e24a8c837104a 0x4142358d090e3a 0x254460c4d738aae)))) (q (q (q (w 0x17f44028a3b146a 0x64c11b8d3e92a3 0x12d426087ab0672 0xc9441688330c1e) (w 0x163c5d8882e9a7f 0x11a469f89310bf2 0x20f431c882d09de 0x17c47f89ba9a7f)) (q (w 0x8ec2df8b1f0e62 0x12dc4ddc339047e 0x24c42ab84c1097a 0xd6469f88631062) (w 0xddc1bc834d06a2 0x22743e6876701fe 0x31246978c67121e 0x2094419860f093a))) (q (q (w 0x20b427788370516 0x35c408a883d0c72 0x20b441b88251066 0x20144a8883d0c72) (w 0x303a412ca3b0bfa 0x17ec46149518cc2 0x189464086289477 0x41435c4c81867e)) (q (w 0x34fe0f48cf48d73 0x2576583895d15a9 0x320256ac28118fd 0x164c6414d7189b2) (w 0x110404084048b27 0x320e2c2838f09c2 0xde26bac8251ab5 0x2ab44bd4947928e))))) (q (q (q (q (w 0x1cca556c4ef17d6 0x1fbc3bc83690ae6 0x1cce26c85dd0bca 0xc8c06184b108a9) (w 0x56a061c2ad13e6 0xa9c627415b854e 0x12c61798ca88647 0x324a593c561164d)) (q (w 0x18ec5364beb80ea 0x313e2aa8a9894db 0x37a08cc78d0231 0x183c63140df8f1a) (w 0x1b861bf86e098c7 0x1bf2649c2ff1969 0xdf436c46fd85fe 0x1b661bf8c5e86fb))) (q (q (w 0x33fa62fc2f319b5 0x15a42c94ca986fe 0x21e23080868ad3 0x280a2c9c29d1835) (w 0xb0c6564a038bc2 0x256e1a2895a9837 0x354253fc30114fd 0x2c1c1064cad8326)) (q (w 0x32d61a28966841b 0xfec1e48bc50b15 0x9340e282a9046a 0x119c2918bbd001a) (w 0xb2c2f086270bce 0xd1407b82d109be 0x83e4ed820e8a47 0x2f222c9c43b0b25)))) (q (q (q (w 0xcfc3f749db8216 0x2ef65d688e48fdf 0x1fd4176812b06d9 0x2d3c389822903da) (w 0x32d450382a7143a 0x2eaa50ec2f7068a 0x32d450e87131446 0x287615382f7140e)) (q (w 0x3ec11a80bd1461 0x26545d8849f151a 0x28845198519037a 0xbdc22b82cb157a) (w 0x9ba4caca1d054e 0x265451989c3151a 0x265641282f7054e 0xe844808cef1411))) (q (q (w 0x4444848a570cf2 0x28cc42b849f0f4a 0xd9c3fa4995932a 0x281c1a08cb50e26) (w 0x2e41754a1d85ee 0xb2c0de80fb06ce 0xa9c17b8a21142e 0x269c07f8a8e9447)) (q (w 0x288c518c3251386 0x33e43f18a1d1447 0x239424f828b0f4a 0x2eb424c88b51466) (w 0x209417b84571042 0x4ec4e886788fc7 0x1e9250ec1cf0222 0x215c50e8abd893e)))))))))) (q (q (q (q (w 0x22da50ec8cf1042 0x17e44094bc98bf2 0x33fe24c881099b7 0x1f8e4ca87e31439) (w 0x275c28984090dc1 0x1a0c4d689431606 0x13bc3af87590eba 0x23cc1a68631132b)) (q (w 0x319c48780ff020a 0x2876277852f05ee 0xf7a6a8c49f13b9 0x285c30489f3017a) (w 0x28240e18b01046a 0x2a344c785af1756 0x354428c8bb10ff2 0xbdc5d682a7143a))) (q (q (w 0x1a8436783768387 0xbb41a681cb0402 0x285c0d28cb111e6 0x157453489c31442) (w 0x22bc3eb88a70516 0x2eb415389730c72 0x32c46b34a1d85ee 0x1fe431c87d71a82)) (q (w 0x312450e851912e6 0x70c49481c305ee 0x1dda0e1c8250fc6 0x144c65484270156) (w 0x250c58189d707de 0x1d744ca8683135a 0x17a4501875f0eb2 0x9041268d6108aa)))) (q (q (q (w 0x11a428d8b4f005a 0x2b64026804909de 0x270c5108a47069a 0x115c09b801301f6) (w 0xbb40f9800d1546 0x13617b8a8f054e 0xd9c3ed8bcf0fb9 0x28840268bad037a)) (q (w 0x291c1a689c30252 0x243c07f8105151e 0x13bc17b8cf918ce 0x213c3848a58809b) (w 0x2eb42fc88bd0f72 0xbdc5e489dd1536 0x27ec0a4445589de 0x1fd4033809106ce))) (q (w 0x320c6b08ca3184e 0x109c1a289770682 0x16fc60b87810ae6 0x1c24398876114b2) (w 0xa2c6b5884f1a2e 0x2eb4277879f0aae 0x115468d849f05ee 0x4d809a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012062339038109700),(3,6235476935654773530676),(4,1337629569448730662),(5,207993875794555023565875363844),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,959366236432547868),(21,66800826099900788803485832),(22,125355601207437),(23,108313439240333),(27,59243416400319521383055493),(30,11437373169105750794247),(31,807226369962101599172454383657),(37,127008760733831),(38,2821383227070594090072751275912420761052454932),(39,1261030437329993745),(60,138550545391668),(61,5132063720829440647728535880827000),(67,547233879010451197975512285317),(69,163286000001062),(77,846808417636857872041712033879),(82,115461677160245397711233118),(86,72845455265533977341075596),(93,8681487873720123633649660598140980),(97,619038331847659695132846284983),(98,968373436358566035),(111,15717068780757343856017412),(112,8523251547150365376681),(118,689132662241525788),(126,6715326459403781218327),(128,119996218156275477900419097),(131,75264044810566526567694486),(137,1540282755446136851),(138,98964099989528),(140,16321605477540953080250372),(141,212945636025492529259076435972),(147,9150553421901131186296),(148,279245718563225617),(150,8191322758108935348359),(158,10330568516986596392967),(161,41376562329402881998628804389705318500),(164,62870636581021727692275848),(169,1261037034399662085),(170,981885336094474395),(171,544759509646406076895413289100),(173,959367338091946117),(179,29319587378408007435190284),(183,6752269496495165317172),(185,75566202636138020875944082),(186,391851652166107156),(196,67102098387169056237207694),(208,950360688592978068),(209,14093884491596093464663),(213,12987016795678822875185),(214,10773348927599370608644),(225,42041886258672886451258005991228514324),(232,108203325431501441642864647),(234,10846928735012546469894),(235,10847144907794660253702),(236,10847144912193109417990),(247,9187302802008508194966),(248,4685968444013389733913),(250,1035927981732978822),(258,6004063715210746853849495322828836),(260,7859159753297432559769),(262,115457101750651048077934636),(263,1153060607123431581),(264,6936791021115222950025),(272,130857387729111),(274,141303352131705),(275,1806001728584532012),(278,4685936918815998140441),(280,38387564200829984826531876),(281,436900847075950640),(282,12483674284),(286,49187358577548517910310562427864137732),(290,9445872513900143747292),(291,9445872477612233072813),(300,1720444882952527919),(301,13503521126143398363185),(309,557135889458790364289495687303),(311,1071983720276615343),(312,572010484828921878),(322,18611342099260499994968268333337944110),(335,1085468676608802961),(336,1002816059063748984961352482820),(343,959367336615452819),(345,1441181021038223381),(347,572008833883758614),(362,279253416688271382),(366,93695846661227923003334678),(385,4685981958109129048112),(399,124258908332187),(401,1031424932129742981),(412,307041168527758110209454997532),(415,139100905914525),(416,8449437548707872874653),(420,810742502202318997),(426,4685909895569302020127),(431,1720444882952609823),(434,120897230824728158263427102),(435,105015642783903),(440,122113314174700370147098665),(445,1491011),(446,32040223973969267557703684),(448,108311694327940),(449,109411205955716),(450,116008275722372),(451,124804368744580),(452,27649343536),(453,2821370976573929895115396643875722039081017492),(463,1026937276964839556),(467,1468220762757849094),(468,1468229558850871302),(479,1035945575865442438),(481,2810177),(488,1513271053555212304),(489,168797668150216573936684183442075429158916),(490,15053020595190753755202),(492,112709740839044),(494,119996218070701036592594948),(495,113809252466820),(497,77380144848955216493969576),(498,120406322233476),(499,1261038133911388179),(500,8523251547150365327510),(503,193520556818509),(508,1153060606586691772),(510,138555311210682),(512,117658348167263),(513,594282856124500891624589729940),(518,1720444883556900943),(522,13209454081026391023695),(537,77380587498732848476881044),(538,123709689569415),(542,1396163717401862169),(548,210015244632123),(561,1031448573777313941),(562,66801010733996155004666020),(570,436900847075967036),(572,436900847076171846),(590,55012766192342647716610073),(598,226505905651804),(599,554661822473859659052858130574),(600,1040432131384615062),(601,1139531116677685405),(604,1010265462141191375150966882370),(629,119688342092277903713206338),(636,1540281106178498585),(640,74961702855362755492569208),(643,1031448573777313925),(644,123160269340830),(645,1031423831812808851),(651,20540227949270132707675292128780419525620984548538931795402773),(653,15436906723),(657,1139527816062607517),(672,176473294159880),(673,270242367599198216),(685,572010484828921894),(692,279808000370424893023302664236),(693,1540282755446349903),(694,1002816059063685925770140729350),(695,2292174757820739162940200808988716),(696,13577312604388730732585),(700,13429788191944442740780),(708,6715340009791994380304),(709,1080994217999302828),(710,1135039063399170220),(713,76473450353609064999690376),(719,13503521126143398363182),(720,13503584177088541343790),(721,13503584176538181550126),(726,131957436235982),(727,131957436039342),(728,131407076245678),(740,77380587633869978248642737),(774,131407076188334),(794,1085494517078286505),(802,1751936540138848260),(803,125358553669716),(804,1769950938648330244),(805,572010485164728390),(806,1787965337157812228),(807,549700692219197856098387468438),(808,1751958533056086060),(809,1823994134176776196),(810,1842008532686258180),(811,7748447747163028619411),(812,4169428084752130891798),(813,72845455256526777146785932),(814,31435871731111196889497625),(815,2793793),(816,3547445),(817,963862685744357416),(818,19948751844240868136501252),(820,7047484994707095077028),(821,3481873),(822,3547409),(823,9297861653862831333392),(824,1585336894333083677),(825,69824827088921),(826,1121498015665127448),(827,307042076661112988414421516332),(830,1126024165952250003),(832,3514649),(833,3547417),(835,544992731194376212),(836,3350811),(837,1842030525603495980),(838,3514653),(839,572014334193623119),(840,3547423),(844,3350823),(845,3006791),(846,2531625),(847,15089828501747556081668),(848,3481897),(850,3547433),(851,277330608654923736974124138512),(852,1783483730447679532),(853,14499618272979467206722),(854,1819512527466643500),(855,9445872513898734067869),(858,1265544484197007380),(860,144296839149656700434263349706304727998468),(861,2548009),(862,176478126571600),(864,3547447),(865,136354743648341),(866,194072325898295),(867,1031445275242807444),(873,3547457),(874,3187015),(875,990912328840544404),(876,32040297760945562395926534),(877,3252551),(878,3252585),(879,3318087),(880,3763487110841554223108),(881,12876304794493026664514),(882,14942340130748496445506),(883,14610298737421724516418),(884,981897982156013608),(885,1026900988382969956),(886,954843394345042004),(889,279249566853939208),(890,9297861642867715055701),(891,21476401329),(892,12654682629889404993544),(893,1724948482781536326),(894,9335137994713458876569),(895,69824827285535),(898,20605184100368234344513846969725632540),(899,1134987379439861884),(904,436899746759016496),(905,80273342496894),(907,1040455769877504071),(908,3449191),(909,3416405),(912,1080944183911415920),(913,572010485298987070),(915,117661971955765),(917,963850593599782998),(921,189337996366921004364473855526705384757186553220751408),(922,3481969),(923,819735405523927094),(925,1035908187637710950),(927,3449209),(928,132506520928461),(932,684627416702812184),(933,1008886589873487968),(934,3121473),(935,8855139778500810186773),(937,210015244443679),(938,116560447381558),(945,4888600519511081781318435106660372),(946,1585329197751640141),(949,215421516141055859897210675204),(956,9335178530961348853917),(957,131951059410985),(962,1130524467044843668),(966,548888),(967,810728206269186100),(974,188029843783767),(979,572010484828921881),(984,4422080338314117699579800034803847),(991,58488323989294119294544935839466897452),(996,423386197419933721),(1000,991299),(1009,626472921709346958061077176340),(1010,62870599741582824055120008),(1011,9445818463007295275182),(1012,175930383761439),(1013,105181121517887267174752284),(1014,1117012568181407864),(1015,626473226191728011716364329117),(1016,633898146602181695432200740924),(1017,1616862092798517342),(1018,1121500773102297223),(1019,824258248953725061),(1020,1139536614974202029),(1021,1116994424628510761),(1022,544992735825420310),(1023,1035953266741813289),(1024,13208440776058035019846),(1025,1116968032187777040),(1029,210560637919254),(1036,1819524075560099884),(1042,76473745379914302614069333),(1043,5192923329040936262423041348542620),(1050,207266465431607),(1055,9445818463005751771311),(1056,8449437547607555735699),(1063,1860056472676524126),(1069,66527433310268),(1071,15302557817),(1073,8855473082259450224692),(1075,193528073035870),(1077,9150242661430939549736),(1078,1031424932129874068),(1079,1697926886091186270),(1081,1080989263351193705),(1083,1116972980930379896),(1085,8855464076159304409142),(1087,1080990362527146085),(1093,2251609936497483573855380341899308),(1102,436941336622101055791343068183721939247124),(1110,1612345848116011055),(1117,8412530535465772695652),(1123,14905541226988338389021),(1129,1012738319093439244299231444996),(1131,9335178533710127866013),(1133,14094852773211955454031),(1135,103375185313605697942462470),(1142,8855473083358559150134),(1143,626473226892776360600414953525),(1144,2892057),(1145,855785096552554646),(1146,6936804533563372576901),(1147,6789226077373397647508),(1148,1265563178176659478),(1149,3468379737509561810952),(1150,12618009843414641926169),(1151,3383639),(1152,3383607),(1153,279253415144636436),(1154,3416445),(1155,130857387319462),(1156,1261055728110739476),(1157,1720444884228038718),(1158,138553766936697),(1159,423386195406536724),(1160,1139536614974136489),(1161,3383679),(1162,572008835561537558),(1163,23112760244435556499861008075608154687074545885205),(1164,8744567407048492089396),(1165,8744711522236567945300),(1166,136901277941812),(1167,98964100251700),(1168,8053751832),(1169,136899398893592),(1170,83570937462808),(1171,123314344747336099095494722),(1172,8053850136),(1173,136899398991896),(1174,175925887311889),(1175,4169401061505098760209),(1176,572017632325910620),(1177,4685981958111478136912),(1178,833265447134494760),(1179,111225640025578959729721392),(1180,1139543212245663940),(1181,14942159953224739758086),(1182,6715317487940734992405),(1183,1040455772025577641),(1184,127008761372838),(1185,3514721),(1186,1085494517078352047),(1187,436900846270644272),(1188,188574767890526),(1189,132506520756388),(1190,89464347790445215033270289),(1191,210015244501047),(1192,1950087778729795604),(1193,8412724170455587283040),(1194,9335137994716411764893),(1195,3416373),(1196,1720444883154165815),(1197,5132043907440438895658787904135316),(1198,4685981960310971154480),(1199,9445872508951536042172),(1200,20871364656),(1201,226505905651792),(1202,262470492037476332793191841836),(1203,846777897163399315),(1204,959370087072440467),(1205,118210855846020),(1206,9335174030109158318237),(1207,10268639318),(1208,8855464059666629992472),(1209,140754199961781),(1210,1071983718196240553),(1211,9334881264245931221140),(1212,7010591510958125162646),(1213,572017632124321840),(1214,69824827228191),(1215,69219120699700039325655188),(1216,140754199945385),(1217,16913301625),(1218,3383655),(1219,1139543212849668321),(1220,14610298719827592069161),(1221,1040432680804884615),(1222,1387137824704405524),(1223,131957435981998),(1224,9445872508950126370985),(1225,572019281995743280),(1226,63639366416791598852873132484197498886),(1227,69823015346214),(1228,123159530414176),(1229,11807069261185844641852),(1230,1697926885419704361),(1231,2629929),(1232,125909249728676),(1233,1017933926403367090),(1234,136904230830164),(1235,270242367599198228),(1236,175930249445405),(1237,38387195238940657773371433),(1238,3449175),(1239,210562785665046),(1240,9187334333253817720985),(1241,175930383663135),(1242,227055460081734),(1243,210560637919270),(1244,572008833883758630),(1245,229757063759905940940787137987852501869784122683961696257540814613729329910284294),(1246,8449437547608159789189),(1247,9298240002969432588484),(1248,76171182140342292813521032),(1249,139100905971886),(1250,3449129),(1251,10957874945921974403120),(1252,959382182504931349),(1253,633901773121805020831254225044),(1254,4503234731298564917676309767921806),(1255,235851754487888),(1256,227052842434582),(1257,77380587570812985120686244),(1258,828762948898160788),(1259,1540300898059345990),(1260,138548666343448),(1261,436899747228540953),(1262,125354526810136),(1263,572010484828921904),(1264,139103590695117),(1265,175930383720496),(1266,1139536614974398628),(1267,981897982156251301),(1268,1720444884228038750),(1269,194072325898302),(1270,69825498578975),(1271,125356406153316),(1272,3137895),(1273,1126024165750956215),(1274,3514711),(1275,1585336894333091927),(1276,1139534965237235890),(1278,12819210398),(1279,5192923328738667914012543595815060),(1280,210019539738718),(1281,115461676867485035196833886),(1282,136901412159542),(1283,9334881264245931221125),(1284,127008962560166),(1285,402943173672859393384863905456401867415558),(1286,16711139412),(1287,963857191877664901),(1288,1585329197751713809),(1289,193528073035868),(1290,1441221707330674729),(1291,1121499673590669445),(1292,1261030437330010129),(1293,1017933926738911410),(1295,15302295673),(1296,846777897297813668),(1297,23112771394805995830561328253380173273339122622484),(1298,1121496924677243028),(1299,103915996954781),(1300,13023910283276955811888),(1301,34156139369260889183748144),(1302,4624845006277166691098761099911220),(1303,1157562001888608368),(1304,626454788412605287693409263636),(1305,15301853269),(1306,12080627797),(1307,131956697071701),(1308,314470321470415540720478142508),(1309,15301853237),(1310,71333560125763489279221905),(1311,100067638419510),(1312,103912372101158),(1313,1121499673590669476),(1314,391847256132886548),(1315,1121500773102297238),(1316,1139536614974136484),(1317,3579051193653321211926),(1318,138550545711189),(1319,1071983720276615337),(1320,163279154626568),(1321,14508622639546173006970888),(1322,1585320401323089951),(1323,391851654179397652),(1324,12987079838376353505309),(1325,56829324605287432133439569433671221335),(1326,1121496924677128255),(1327,89464348038143194538647559),(1328,1261038134985170951),(1329,3449113),(1330,140754199961769),(1331,127008760193063),(1333,4464580488032411901977),(1334,1139543212245655728),(1335,75564874335441879278280861),(1336,20920240118238849108831515052317572070114102779928),(1337,127008761233519),(1338,138552693194873),(1339,16913170553),(1340,9445872513900143747260),(1341,8855473099851636269140),(1342,1022420481855627428),(1343,626472924033884436271188836449),(1344,1067447680156934276),(1345,1080989266169765993),(1346,67102393539577835217404049),(1347,614081130122138649675026276472),(1348,9445872508950126370961),(1349,8449437547608159715461),(1350,1076461478293684399),(1351,828762948898250902),(1352,38387564200847577482493969),(1353,1153060607526084765),(1354,76473819184913246393303190),(1355,633901773380077451713015414940),(1356,111225861386506744800010288),(1357,1139511323186667673),(1358,828762948696850495),(1359,66497856797758229383905413),(1360,1540278906014343187),(1361,828762948898046100),(1362,1116971880478548009),(1363,8781650092015765151889),(1364,954848893111279751),(1365,1396149423549374502),(1366,571996607144635868364038193200),(1367,9150620954452514644009),(1368,130857387729094),(1369,25300549680),(1370,1720444882482872351),(1371,279807093712985176152765308945),(1372,115461677079162465094197310),(1373,21476384816),(1374,16711139352),(1375,41210692803472468118441934760533229716),(1376,3579051193653321211912),(1377,1153054011597127761),(1378,4685981958661636284457),(1379,1720444883154198590),(1380,123314603042287727034376258),(1381,64079746868077093224218708),(1382,1139540462862303411),(1383,1261023840260128773),(1384,175929444237353),(1385,136354744402004),(1386,14905478176593420918833),(1387,1026940575633997924),(1388,572010485097603134),(1389,1396149973036507155),(1390,1040432680335081607),(1391,1585336894333083733),(1392,7010591510957722427527),(1393,1153060607593251003),(1394,1867862),(1395,9150589481488032718968),(1396,9445872508950931742893),(1397,1540282755445891091),(1398,238051851206697),(1399,66527433293872),(1400,136353871233108),(1401,69825297104944),(1402,119860593524862),(1403,136354743689336),(1404,959376134184804486),(1405,1085494518957334694),(1406,74960337607122626161082516),(1407,72539681652918763341316112),(1408,1139542110049312935),(1409,1261054627659587589),(1410,18858582120),(1411,210015244607582),(1412,210015244501051),(1413,1085498367919128721),(1414,990909030104359060),(1415,21476384830),(1416,1720568580225638479),(1417,207993875794555024665588318212),(1418,108312969494662),(1419,68916630846242718391238756),(1420,981902380337037398),(1421,8117526774614909689990),(1422,76170185763930494244798588),(1423,31433842382078812268691464),(1424,103911969849392),(1425,7932955736241568268447),(1426,1720444883154100286),(1427,1657391190910001193),(1428,981902929958592644),(1429,76471568700152851159310493),(1430,1819512527466668073),(1431,1085494518957400239),(1432,34088887443478),(1433,25703202876),(1434,69825297104956),(1435,572008833883791389),(1436,63473212927221098099327446318045315116),(1437,1396163716931960851),(1438,1040455772025577607),(1439,1589840494832894014),(1440,9335169515514481582200),(1441,1139540462862303419),(1442,210022760964190),(1443,633901773564576422045146226845),(1444,1117025213370474616),(1445,9335178533710396661980),(1446,9445872508951535780027),(1447,75264044833085625088704680),(1448,10920940892388331790341),(1449,77380587633869974691815598),(1450,170432825581590),(1451,2941239),(1452,122408425186410819356295234),(1453,31433842382079911780335624),(1454,846777347407683732),(1455,569508035411287266775788601478),(1456,1585335794821480533),(1457,3579091732646768836616),(1458,125356540076086),(1459,125358554136630),(1460,1080983771162443888),(1461,1720444884026613847),(1462,138552693194853),(1463,1026900988382969981),(1464,8523413684433464918150),(1465,7895918079571503816727),(1466,207266465112102),(1467,125358553669732),(1468,138554572144741),(1469,5192923331759285186911614091829302),(1470,138555311235258),(1471,1022438075987951764),(1472,594281042735735438685389250692),(1473,572017632325533727),(1474,1445715960505622566),(1475,8412548563055132721192),(1476,1468220762757849127),(1477,175925887344657),(1478,3088737),(1479,194070111248406),(1480,436900847076171798),(1481,1080956278002360425),(1482,14093884491596093440062),(1483,14093884491596093464607),(1484,34156213156237184021954608),(1485,8449491592453157101716),(1486,98967321780264),(1487,1085493419445756077),(1488,129757876101284),(1489,227055460081686),(1490,129757876101316),(1491,6752265023136403062824),(1492,7859128219301800099880),(1494,139104932995256),(1495,69520245219352135872135336),(1496,1121527164602982497),(1497,1035925232349929606),(1498,4685968447862754230310),(1499,563003285842878486),(1500,1540278906014588953),(1501,1126026915805282482),(1502,1139547607271456880),(1503,10330568523584068886553),(1504,12544222866020157857817),(1505,9482747966750479745108),(1506,8892159402078049992839),(1507,175926021627933),(1508,126459138850901),(1509,828755251310133381),(1510,8523224525001905701000),(1512,8855477588061859422358),(1513,1139547611097129129),(1514,252559716987521837668862312452),(1515,981901280825409620),(1516,132506655146191),(1517,68009715161149554038136982),(1518,8449455563656138137748),(1519,131957436039345),(1520,8486529194685113376822),(1521,9335178530960543547549),(1522,1697904892972556313),(1523,127008962683044),(1524,4685968444013859700798),(1525,1040445326530781329),(1526,7896165820435117408342),(1527,11843246591219194896409),(1528,175926021529617),(1529,210015244632119),(1530,1720444884228038711),(1531,1080994217999245484),(1532,1139543212245663908),(1533,127001042673703),(1534,238052790689814),(1535,8707894651363075236021),(1536,129757741859029),(1537,9335137994715606458537),(1538,175929444253743),(1539,633901773564598946092073427101),(1540,1153060607593439420),(1541,8892371076208741654664),(1542,27649843304),(1543,1387137825308483604),(1544,127008962543780),(1545,1396185709312139289),(1546,1135039063399170237),(1547,13577312605488242360361),(1548,136901278040116),(1549,626455393059973521956687487112),(1550,71335072983966311997833381),(1551,129757876101333),(1552,76473745654667421699965096),(1553,1040457421293019305),(1554,9335115471767049961629),(1555,981897982155882520),(1556,959366236768223379),(1557,1860034479021023257),(1558,72543888064555955904127017),(1559,6789194545579406041221),(1560,59847953106111429574983815),(1561,1540300898059345942),(1562,1085498366040055973),(1563,38387564200851427920691238),(1564,423386197419827220),(1565,1008926177124515936),(1566,262470492037476332790507159556),(1567,176480139796511),(1568,14906410421716219519017),(1569,828759099802173573),(1570,1139543212379906212),(1571,824258249356419222),(1572,572004983512440852),(1573,846777347407683748),(1574,119687567288493311217205314),(1575,111225861422538290866479152),(1576,8117526774614708363397),(1577,1022421581635739802),(1578,1720444882952626235),(1579,1139543212245418148),(1580,76167972019532010070442038),(1581,130857387704455),(1582,138004548853956),(1583,74960153139682436136763492),(1584,76473007717332334281031812),(1585,76471790025011701868167220),(1586,1860056472676524094),(1587,3468379721566643191815),(1588,1860034478551121945),(1589,5132068671078403787905528015323292),(1590,66527433310256),(1591,3300654586388159899674493626128887334977028100),(1592,119688342114800850189107244),(1593,67706782689426603701436470),(1594,1819512527802261548),(1595,981897982156128310),(1596,1135026966690889852),(1597,1035947774888738918),(1598,1085493417432424617),(1599,1819512527668027438),(1600,9445872502353861918877),(1601,1139536613564719249),(1602,68915523942520203527618660),(1603,8412539543764673265764),(1604,8264952076524132671509),(1605,9335083926778918805640),(1606,8855247886883912065045),(1607,8412526029114077519893),(1608,8523224525001905717398),(1609,1139536611954204825),(1610,1040457421158785193),(1611,132503634845865),(1612,626464157218668824716580651153),(1613,1031427681043259561),(1614,7047480494406002532509),(1615,59848285192545700758487175),(1616,1067465824917815432),(1618,761166618121920597),(1619,626453277218428243826180300821),(1620,262474421489161483201370275844),(1621,8701468188776658409987367395074069),(1622,5030582332148907324420053254938744),(1623,139105066664108),(1624,8264965591174996852832),(1625,15089819494548301324294),(1626,1139511872942481555),(1627,138550679609398),(1628,76471605571119701638324383),(1629,311735870215875642133228624045353311330329),(1630,8855477612800871088297),(1631,13577375657532561621039),(1632,1139548710609133764),(1633,9445872508951536042180),(1634,9150409306713055330424),(1635,1080990919329956006),(1636,9150287705672744869909),(1637,9150296695278270144599),(1638,702645113209921557),(1639,129757741392005),(1640,8264843990133075779605),(1641,122406949266701350246432772),(1642,69217792390001096586739844),(1643,1085494516138762409),(1644,1544804498760589406),(1645,125355600551976),(1646,6936804533563708219540),(1647,4685909891720541347862),(1648,3691846727196256427403087100215321),(1649,9297974251003831173244),(1650,125359358738517),(1651,74959267587872811111186552),(1652,344405636849664459310240364938262102646880),(1653,5132066193687315489542288148848772),(1654,7342632904285098229892),(1655,170435509936150),(1656,9297983259302731743356),(1657,1585329197751697425),(1658,6752310067929776644246),(1659,114362363207689),(1660,436896994691325972),(1661,8523413676736950698153),(1662,136901412257846),(1663,136900472733736),(1664,175929444253713),(1665,62871780364728738858016904),(1666,102266461036689),(1667,508960090515554321),(1668,589390163293673258451123261742747396227078),(1669,63475667403339058340018298839362134103),(1670,4685968442362444505105),(1671,14093884491596093440031),(1672,72846303851796762539057302),(1673,1153060608197492941),(1674,1116958684795887703),(1675,4169459613798484394001),(1676,136901411913752),(1678,463918592052854791),(1679,1261055726500126740),(1680,9445872513898734010525),(1681,9445854485203150176310),(1682,591805162288193768964094099480),(1683,72241841050081336164081814),(1684,344386859110597568385045951148187300601877),(1685,338961118978931919774978719937453649739873),(1686,1153054011597119655),(1687,34155733495824480477544465),(1688,1387212592636002324),(1689,932353987671367816),(1690,1416266118938182971031984620133814410435280917),(1691,132506654990502),(1692,5071174386037333283627667467509910),(1693,136900472274968),(1694,851279296895164548),(1695,8523220018653901873302),(1696,125909249466501),(1697,14093884491596227657809),(1698,8855247895680609230900),(1699,9335137995816191828137),(1700,8855473075661977755750),(1701,31433842382078812268691473),(1702,69822476674255792762953875),(1703,9150296695277598482455),(1704,136904499175448),(1705,8855473108647326589028),(1706,8892402629995650212009),(1707,1139543212782207150),(1708,77380587593332082769100983),(1709,136351522422869),(1710,1153054011597389935),(1711,136904633532512),(1712,1139540462795194525),(1713,9335183037310157906092),(1714,67102135271650004401569934),(1715,8523224525002106986646),(1716,314468809833471633322033012780),(1717,616563356175674532110252384280),(1718,616563357282479176532825481270),(1719,1261030437330010119),(1720,9445872502354197463197),(1721,95043005547803563613632456850045338466312877571760134),(1722,9334863241596990316629)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2713990,get4 s2713990 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2713990 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6940e580090401 0xd146588a2105da 0x2d7a004c2a7140e 0x3ec65882290026) (w 0xbdc50b82cb169e 0x16440048a31054e 0x22bc3eb85570516 0x4dc17b8bad0932)) (q (w 0x31240268d5f08ae 0x32c41b38a468013 0x288c17b8a070682 0x4dc45787d70516) (w 0x2424c82f7175a 0x24a402684571892 0x1f8c41281c3009a 0x34ac69785888013))) (q (q (w 0x2dec3d6863710a2 0x2ec42c789310982 0x265405285f91092 0x243c3e780ff020a) (w 0x1e2c2778cf918ce 0x14bc24c849f108e 0x3574498404d88d2 0x25b454984b50ec6)) (q (w 0xd1431b857b12be 0xd441ac89ba8123 0x25ec1bc84bd096e 0xa2c2c8889d1262) (w 0x56404888510aae 0x17e44248c670c1e 0xac442684ef06f6 0x174422387688123)))) (q (q (q (w 0x214402786370af6 0x1c542c78d6d0d06 0x1eb42608a591262 0x212c2fc88490122) (w 0x13668c84ef009a 0x2462bd8bff14f1 0x279a026c04d19f9 0x2e945d08607071e)) (q (w 0x2eb42bd809117b2 0x33920e1c5190c6e 0x8d222ac11104e2 0x176c2e8858984da) (w 0x1dde1ab8a448ed3 0xa2c55647cf809a 0x1e5c28c81c30f3e 0x126424f87950bf2))) (q (q (w 0x1fe43b4489d86ae 0x309c3b4c5dd086e 0x25b45498623169a 0x15ec31b849f068a) (w 0x73c2ad8928932b 0x1f3c44e849f0f32 0x20943f18009009a 0x28840de8cda8013)) (q (w 0x2a3c52389c306ce 0x2044277890f01fe 0x33fa026c2f70932 0x134403811104e2) (w 0x2469d8c490f96 0x24c2004c7e3104a 0x1eb45b284c11ada 0x156e1458992809b))))) (q (q (q (q (w 0x1e223e7c2fb147d 0x18246ab47e38bfa 0x227619f86250c52 0x177430489110469) (w 0x299467e47ef8fde 0x2a724ddc50d0c72 0x16dc11a8633055a 0x86c28982990526)) (q (w 0x27d403a87090eba 0x24bc237876711fe 0x13bc0f18bd101fe 0x24be41b8833000e) (w 0x4943c781b91795 0xda40ed81ef15c2 0x26ba0dcc7ef0452 0x26be2778b970216))) (q (q (w 0x13043e681b90f55 0x24c441784b5135e 0x24bc41888630a9e 0x13bc0038bd3106e) (w 0x17f441688331046 0x4520dcc7cf1376 0x240dc81158bfa 0x17f460c41b9946a)) (q (w 0x6e408a811104e2 0x2e040994115946a 0x2f445038cb5193a 0x215c2fc81428373) (w 0xc0423484570c1e 0xd1464d81b88287 0x3fc5c884c10f82 0xa9c0f18bd105d2)))) (q (q (q (w 0x11a422b8bad10a2 0x14c432541b98602 0xc045d647cf9262 0xd1464d8a3690c7) (w 0x1f0426087ce925f 0x23444648007125e 0x13bc15881b910a2 0x16dc00341b990c6)) (q (w 0x1d742898b070c66 0x11bc47f89f50e12 0x2f4417480ff069a 0x13bc15882a703c6) (w 0x1ac6458b808b6f 0xd1465a88f50e6e 0x115c2db804d0e6f 0x13643184ef0602))) (q (q (w 0x23261a28c9b1791 0x1f6445d812b03dd 0x6bc46489af0bf2 0xd144bb8c4b1936) (w 0x13043dc48bb8602 0x2f242c8854f1262 0xf2429648c989de 0x326c64581b70c36)) (q (w 0x24bc464816e925f 0xc041588a651176 0x1c46708cd482df 0x21242608c8b00d6) (w 0x1c2c8854f1262 0x1340b7884d1096 0x4dc18082b10372 0x24bc672404d89de)))))) (q (q (q (q (q (w 0x50c02688471a46 0x2772026c3011376 0xc043c58a65125e 0x5be2a780068287) (w 0x454026849f0285 0x14d416d404d8012 0x6e61808bbc8287 0x50c0fb85f90ac9)) (q (w 0x6e43b28c4d0dba 0x19e434189010e2a 0x44409d8a571872 0x1c02682d306f6) (w 0x126445a82b111ba 0x50e55e8009022a 0x322c03580711975 0xb4c180849908aa))) (q (q (w 0x29c20dcc11104e2 0x322c03b806b00e2 0x24a428683011aa2 0x13416981430372) (w 0xbc2004c009022a 0x13fc280404d8bc2 0x50e0048d5a822b 0x189a0dcc5dd0c4d)) (q (w 0x11a4250445598ba 0x23ca27fc00908ae 0x3fc4898631069a 0x130452c8b910e12) (w 0x50c17a8a9b0f86 0x13fc00488e909de 0x13fe00488531162 0x1fe203dc60f00f5)))) (q (q (q (w 0x2d3453c82350bba 0x15ec2e8826d1386 0x11142fc88bf14da 0x13fc31d81430012) (w 0x165c2c886e0888b 0x8d430480c28a03 0x34fc3fc89c306ce 0x16fa2b2c2a70a32)) (q (w 0x22ee1bc86dd847e 0x1d6c3698d090e6a 0x16442ab862d0ebe 0x3fc08285651196) (w 0x235422b8469121e 0x238414588bf10ea 0x23a462487df088a 0x17e462f881d18ce))) (q (q (w 0x1e840a188530c1e 0x2a14327475b8012 0x1ccc3fc864f86ce 0x159446585910aae) (w 0x1cce6418115068a 0x261436987311175 0x11ac6b985390e3a 0x155c2c88d1d0516)) (q (w 0xfc411f8d688e3b 0x1b4460b85bf06ee 0x269c33f86810e6a 0x16442ab871d0276) (w 0x1c7627b84fb0516 0x14642b28d411989 0x1f7c3ad871d1196 0x11a462f881d1892))))) (q (q (q (q (w 0x21d446a84570c1e 0x238442988e90286 0x17e445f87a1088a 0x126c27f44458012) (w 0x1ddc4744445888a 0x2422287a109ff 0x1d6e34d859e8e3b 0x34dc3be8c830fd9)) (q (w 0x73c36988cb17e2 0x253c4dc875f0396 0x20741ab83451ac2 0x111438e81431926) (w 0x13bc2fc88bf0af6 0x29623bbc00911d2 0x13bc3bb87c30d8a 0x24a4222800911d2))) (q (q (w 0x1fb2362c71d026e 0x152c5498c831a4e 0x11b452c83a10f86 0x73c4d689431196) (w 0x26e43ac875d0396 0x3fc3be8197129e 0x190c27782711a0e 0x1bfc3ef83571162)) (q (w 0x324c40e86c511c2 0x1c740a185f9117e 0x2422288e905a6 0x14f2004c71d0936) (w 0x50e0e782d716ae 0x1ea20cbc96105b1 0x1f043d787bd1a6a 0x25dc3078ca701aa)))) (q (q (q (w 0x337c3c04445818e 0x31c4bb84450f4a 0x2eb44bb80ff19a2 0x2406382f71546) (w 0x1dac1384445904a 0xdec57a8c770d8b 0x2d9238ec0d501b2 0x35406c837b0ed6)) (q (w 0x1dde1388a328ed7 0x1dae158876b16ca 0xdec3d686c50f8d 0x8d2362c0d501b2) (w 0x17742e887f90b52 0x15ec5a687688f5f 0x2a4c3b5871d14f2 0xac4362834512da))) (q (q (w 0xfac54b47698c6e 0x195456c832507aa 0x26ac06e89970746 0x26543cc8781039e) (w 0x45c4ee81c30af6 0x1e941388357016a 0x1da43cd86750f0e 0x18dc1bd82b108ae)) (q (w 0x29e45a687ae8387 0x30ec21b8ce50af6 0x33441a2896d1526 0x70e5d686370386) (w 0x21344038d2910a1 0x5ca33ac37b10ae 0x8d400986090552 0x1c741d685ab16e2))))))) (q (q (q (q (q (q (w 0x14645d887f913c2 0x230c549845708d2 0xac436286030bf2 0x70c33a811104e2) (w 0x28ac352823c82e7 0x10ac25e86930e2a 0xe9465486530eca 0x155c3e484e90cba)) (q (w 0x17e40b988cf039e 0xac406680d906f6 0x2394410828b11ba 0x70c33a811104e2) (w 0x19d4088877682e7 0xed40f58a08847b 0xb6c35d82008e3b 0x1c7446781cf0aae))) (q (q (w 0x6f40df82350e26 0xb4415481a5047a 0xa2c0b989670596 0x444138882111ca) (w 0x31c36283450cea 0x25ea0b9c1c30562 0x13bc3cf828b1ad6 0x27743c587a506ae)) (q (w 0x5ce0e181730f0e 0x4441458357032d 0x33f440888b5115e 0x11140e181730f2a) (w 0x1bca0b9c009104a 0x2e3c289419780c2 0x5ce24f81728387 0x9f41418c550671)))) (q (q (q (w 0x7fa11ec37706e6 0xbc432981cb165a 0x111607f8139021e 0x5f450c81930ef9) (w 0x2e4438084b50d06 0x31c016844508de 0x69440e887511aa 0x144c2cd86a68ceb)) (q (w 0x1a0c384862d1432 0x1c0447f84b7097a 0x1114277846f1722 0x115c23485651196) (w 0xd3435180cd01b2 0xa9c1ad87df06a2 0x1d7411e835710a6 0x13bc06a8cab0da2))) (q (q (w 0x34a406d88390c1e 0x331446a88750012 0x1f7c1538675037e 0xd5c1ad835110a6) (w 0x2bf40d2823d069a 0x1b44351875d068a 0x3540668cab1072 0x1e8466480d901b6)) (q (w 0x235400480c70c1e 0xdc2222c4ef103a 0x464329835b06be 0x2e4436989130082) (w 0xc9438a87090c96 0x3740678a590982 0x2a6c15387c30596 0x2406382d305ea))))) (q (q (q (q (w 0x4dc277887511aa 0x4660b986c2819f 0x72c4eb827b0df1 0x349c69b83a90baa) (w 0x1c7c3f686d5080e 0x14bc28c856313c2 0x2d242bd85b30a3a 0x14c44db863286e3)) (q (w 0xdc446581cf1356 0xd5c48a811701fe 0x1bfc3ef819109de 0xdc62bd8d6110a6) (w 0x1fb469b81cb1371 0xd5c277851913c2 0x80a298c57b1ac2 0x14c446581cf0116))) (q (q (w 0x37c012801f06e2 0x4dc0048159068a 0xd5c48a81170562 0x96067885309de) (w 0x1b4c1948b2d06ed 0x1304329871508ea 0x22e27780dd14b2 0x2d404580250f85)) (q (w 0x2408b88d510ea 0x13bc4298357122a 0x1546734025819e 0x9a413384af030e) (w 0x2a4057807f0546 0x320c3f680950872 0x2a4c3be819100e6 0x9447086431a0e)))) (q (q (q (w 0x22c3e180df0036 0x2d408b87df0232 0xd5c48a86ff01fe 0x35d415880cf10a6) (w 0x23a42778445026e 0x235443a881d1162 0x96004846902e6 0x15609f80570799)) (q (w 0x1ce21786bd1a01 0x25ea045c4990049 0x22c36140b58b32 0x264662818c819f) (w 0x1f7c0ca8367022a 0xb2c3f6830b0ce6 0x178447481bf0b0a 0x1abc54984330c52))) (q (q (w 0x35c441c8229068a 0x1e8466480db09b2 0x22c0128009018e 0x143449440df819e) (w 0x37c08ac137004a 0x2142c2877881bf 0xd9c0f38733009a 0x4660ca8345198a)) (q (w 0x320c656826b0fd9 0xd5c08881970efa 0x8d421a811910a6 0x5440a6814f10ee) (w 0x11a40ca817702fa 0x4661a284d90516 0xd6c1bb83c308dd 0x1f7a0b9c10b09fa)))))) (q (q (q (q (q (w 0x6f40df81730232 0x1e84664834515fa 0x33c00480c708ae 0x238440e828b11d2) (w 0x22c01280df0c76 0x323a012c1151aea 0x1272045c0090bf2 0x945328a3501b6)) (q (w 0x32ac05d40cf8012 0x18dc41e8c8d09de 0x2406d8833019e 0x86c1568d048177) (w 0x2ec3f140cf85d2 0x12640048c890116 0x329c42b408b893e 0x25dc3a740bb8f4a))) (q (q (w 0x37e06388510f3e 0x2e542db80750ee9 0x1c243ae821b1422 0x23fc4fa834d04d2) (w 0x76c277846f05d2 0x2a8c4e18cd101fe 0xc045ae82a712ee 0x940458009018e)) (q (w 0x6dc0b78848822b 0xd1439b82d11096 0x37c08a893d109a 0x31c22b80bb10c6) (w 0x22c18082b10012 0x218c04540bb804a 0x153c46740df804a 0x1c4c0db8b811186)))) (q (q (q (w 0x32d400388f505a2 0x333446e88e5068a 0xac400480c708ae 0x1e012808b0602) (w 0x4563cf87a7115d 0x244c08b85010c65 0x13043848b910c96 0x32d43c080dd14b2)) (q (w 0x1e9c27783570166 0x6dc675874881bb 0x1e6453f81b501ba 0x31c18084570f4e) (w 0x376012808b0012 0x22a41a28bdd19d1 0x31c22b80dd19a2 0x1c08a83010012))) (q (q (w 0x2ec06f80250116 0x229c3d3879681bb 0xe5c03583808233 0x5be5cd88411916) (w 0x28b4455822d0f35 0x3740b781190a9e 0xac406f8007022a 0x22c00480c70602)) (q (w 0x1e24f80bb004a 0x22c00386391301 0x22e6ad8007804a 0x115c23489350941) (w 0x22c003802503ee 0x325c0ed821a8177 0x3765ae833d1386 0x31c05d816f0d85))))) (q (q (q (q (w 0x22c00380250012 0x37e4e18cdc8177 0xe2c1d6820b0a91 0x232c1f585dd0fda) (w 0x100c2a783d50ef2 0x21d448b88bf0a2e 0x245427b84fb194a 0x23841ab87a10222)) (q (w 0x6540bb815100f6 0x1bfc3ef80c709b2 0x23a4179885311aa 0x24d466480bb068a) (w 0x2401281f70116 0x6544ad407b800e 0x178437f88d70fbe 0x25dc165885311d2))) (q (q (w 0x24063834509b2 0x22c05d8007004a 0x354494402580f6 0x2ec28680250f86) (w 0x2052003c0070012 0x263ff88130aa2 0x9640885591151 0x1ee2aa85591035)) (q (w 0x22e4088561115d 0x2ee4108559119d 0x275c5ba8bfb0c65 0x1cf448988ff09de) (w 0x1e2f78006822b 0x2e8208cc5e505d5 0x233a0a8c519183a 0x22a20b7c8c30aa2)))) (q (q (q (w 0xd34319417792a6 0x152c2f2858f05e2 0x11bc1d080ff0a92 0x13bc47f891313ae) (w 0x636095871282fb 0x6463cb85510f31 0x65603b8c0b01bd 0x9ae4e18ae30469)) (q (w 0x1892151c87f1aa5 0x9dc65e43718bba 0x20dc2aa88308717 0x19a417443c38be2) (w 0x186c30f826b03b6 0xbcc15381b70a5a 0x1fb2201cc9b0686 0x34e43e94435871a))) (q (q (w 0x356431184df0b06 0x2f8c2c18d66888b 0x18dc186888f0fbe 0x251419f4445888a) (w 0x3fc08583a1088a 0x13bc003846f13ae 0x127624987b2888b 0x20e4250c5fb117d)) (q (w 0x22142fd882889b3 0x13ee2fd88a689ef 0x136227bc00709ed 0x273a26cc4f70926) (w 0x2d435644f79592 0x41448740b59032 0xc9c19680b48a2f 0x158e47c813a8a63)))))))) (q (q (q (q (q (q (q (w 0x14c22b2c6df11bd 0x43c237453195aa 0x26d22dbc5650b33 0xddc4bd86c90a02) (w 0x1264441450189de 0x1e3a334c88f0c37 0xf8a33ac12b024a 0xf8e28c86370af6)) (q (w 0x18b440c89510ebd 0x13bc28b897b0ca6 0x1abe02f805b0516 0x1c546078b6b0f7d) (w 0x19e434189571226 0x5041a883590cf6 0x19ee27786af12f6 0x2224446828b1126))) (q (q (w 0x1c1f1849310b2 0x19ea1f1cbb10b1e 0x124c334467b8516 0xf8e26c800707c6) (w 0x18244f9844b0fd9 0x9bc2a28235075a 0x14944d0824d13c2 0x23a2357c5190726)) (q (w 0x2384357858f0cf6 0x14641c985250af6 0x1c447887511aa 0x1234458467b90a6) (w 0x1c447867b0d5f 0x1ba21f1c4d907c6 0x203226cc4cf09b6 0xf8c33dc81d0926)))) (q (q (q (w 0x2494003891f000e 0x28a428943e3800e 0x144c478813a8d77 0x280a35ec4f10216) (w 0x2a246b346c589de 0x4ec3b380ff0dab 0x1d8c38a8683009e 0x12d441e84ef13ee)) (q (w 0x1c41484db099e 0x2952379c5f1106e 0x1f3237ccd1f11e2 0x17c425a86f90de6) (w 0x3fc22386d48de7 0x1b56027813b0ece 0x144c13d89191585 0x1b4438a83790bda))) (q (q (w 0x13bc36a86810d06 0x3564192860f107a 0x1b5637985f1106e 0x502379c6731079) (w 0x1b543e646f9960a 0x287a36ac5f10de6 0x178431186f38b0e 0xd3407f83e905d6)) (q (w 0x1b4c34183770276 0x18045778747064a 0x1b5636a85610516 0x1b5437fc5f11045) (w 0xf8c2ff830d173a 0x318c1c988288dab 0x1c4e2f685f1143e 0x20a238fc6551591))))) (q (q (q (q (w 0x1cde00387338be2 0x62a3a4c5f10f55 0x3fc27382eb02aa 0x1a0c4a1813b0a22) (w 0x1c4a0aac7470e8a 0x71a0c5c6010ac2 0x94c00889e718c2 0x273405080a3012a)) (q (w 0x14340aa8119033e 0x1d1c341813b01fe 0x1d144a1851109ce 0xd345e3883c8143) (w 0x28c05083e88147 0x137c26784ef0e92 0x186439b851109b6 0x1b4c18684b50c3a))) (q (q (w 0x4ec07f87451286 0x14bc0c587470d06 0x2cb2050c5ff000e 0xdcc1bb8653064e) (w 0x1b1441e88dd10fa 0x160c31340a3869a 0x287a0aacd67067e 0x1bcc31382491742)) (q (w 0x189a0cfc2eb0bc2 0x28c3218583161e 0x2846b3819f069a 0x244c36986d50a1a) (w 0x50402f813d0e7a 0x1a0c09d80ff020a 0x1c297818b0e8e 0x2861f185ff061a)))) (q (q (q (w 0x33e405085f10f99 0x1bfc1f18b9d07c6 0x17c43c440a187c6 0x4f62da862c8147) (w 0x2861f180a10145 0xdda0cfc63b1169 0x71e40c837315aa 0x20b2124c5f107c5)) (q (w 0x92441483e3891a 0x2e72050c0a1000e 0x135c5eb418b8316 0x5f433c4249899a) (w 0x224c5e880ff0276 0x223c4418bd305f6 0x3242266c1e3000e 0x345226bc1e305f6))) (q (q (w 0x9340e445b594ca 0x2b2230ec2151886 0x30cc47446d5894a 0x89e11383648de7) (w 0x163c236894911d1 0x22fc6118a4f0742 0x2e421b2c5b514ca 0x136c3f645b589de)) (q (w 0x34443214737899e 0x78c07f810b0fbe 0x308c48883a102ea 0xd9424988bf0a32) (w 0x5d605084cd0bf6 0x14421b2c2690469 0x124c45847499a2a 0x247c05084cd02ea)))))) (q (q (q (q (q (w 0x13bc0e14175800e 0x214c0038a048387 0x18e4532417582ea 0x24fc69f898e899b) (w 0x18941b885e10a8e 0x1234447474f83c6 0x1fa23b1c007099a 0x123c4214767987e)) (q (w 0x1c0ba876310a6 0x27dc3e341758142 0x1d8e25a84df0f6e 0x20ba3b4c17d0e11) (w 0x26446b182450bda 0x27dc28984b5084e 0x20b441e84ef0ed2 0x158a3b5c1e30be2))) (q (q (w 0x1d3c49f80ff0742 0x1da44fb84b506e2 0x1f340f1883d09de 0x5f41c4474f99f2) (w 0x13bc28986010b7a 0xa1c40c43898ed2 0xde41b985b70eef 0x1d1c39e86d311fe)) (q (w 0x13bc3b485130712 0xc9441e83898a5e 0x20cc41688370e9e 0x1d3e3b581e30be2) (w 0x14bc2d980070e25 0x1d3c2ff86430e27 0x24fa050c0a102ea 0x2f323a7c3870706)))) (q (q (q (w 0x1d3c17183670362 0x293a171c12b024a 0x1234414438b8716 0x5d400385f10ed7) (w 0xccc35640a18142 0x1ddc1bc47798652 0x23fc619477786e6 0x1ddc10f8c7e8f1f)) (q (w 0x87e32981c7838e 0x1e6e2778565038d 0x2860ba80a10dfd 0x28a032c0651861) (w 0x1c05089210142 0x11c428c8a668143 0x240447f8a1f05b6 0x28408889090cf2))) (q (q (w 0xb6e0888ba282eb 0x1c4d246ff89de 0x24045aa8a0c8f5f 0x13fc088813b0cf2) (w 0x28600381750142 0x1e820bac9590f49 0x28427fc7890be2 0x1efe26f8d208f7b)) (q (w 0x2843de80071245 0x77c44e87ac8143 0x2c3449f47bd83c6 0x2dfa3e4c5dd0bbe) (w 0x2d1c44e8b2f0782 0x17c445847e389be 0x17845a28a5a8fff 0x23fc4898a010bba))))) (q (q (q (q (w 0x21062f887c2904b 0x81a426c48d0ffd 0x5c1c042b38566 0xe661ce8399002a) (w 0x87a1cec1e91139 0x218e06580d700b6 0x213443fc5f1111d 0x78c0be484d800e)) (q (w 0x64c3f289fe9177 0x19cc3ae87df1a16 0x1b942db880313ea 0x71c3be84270852) (w 0x1c2450883ef0a26 0x238426f88bb0d92 0x214c46a88750f86 0x7dc277852f0be2))) (q (q (w 0x15ec14a861c8fcb 0x137c603889d0f7a 0x1f0a184c7ad0612 0x1f9418485f10fc6) (w 0x213405080d3018e 0x26c1b487be8613 0x26e47f84ef104a 0x119c09283950701)) (q (w 0x7a43df85df1406 0x137c277809b03da 0xd1c6b3409b9226 0x20945d1862501fe) (w 0x119c1ca8cc48c3b 0x7a43df85df1406 0x137c27789130c3a 0x71c669813e8f7b)))) (q (q (q (w 0x35c364867910c6 0x1d4c3ef47bf8196 0x1efc48987bd0fcb 0x235443a88e1103a) (w 0x31c42085f110a6 0x18746a747bd81a6 0x9a42ec461d9746 0x144c213890705d2)) (q (w 0x22742d3861d0e12 0x214c3e184df073a 0xc2418687bd0be2 0x213427780a101a6) (w 0x87a184c00710fe 0x87e06580d7021e 0x190a2ecc37f08d9 0x1c43f8309091a))) (q (q (w 0x187431d87fe8c3b 0x171c313461d8612 0x2bec2a387bd867e 0x152a3ffc5df0bc6) (w 0x1f241e086350f7a 0x1f0c26f87ff08ce 0x214a31ac1e30be2 0x31c31a87bd8be2)) (q (w 0x21fc286864301a6 0x23fc3794635800e 0x1c0c1e887ea8de7 0x144c02d86450dde) (w 0x1c2409f8a190a22 0x1c30786f30cf2 0x143432185b309de 0x10d423343d190ea))))))) (q (q (q (q (q (q (w 0x35842ee85df17b2 0x8a42c1834702aa 0x3fc6a784df1ace 0x17c43e1881d07a2) (w 0x32c06b80d3018e 0x18d43de850d0c86 0x187431a830d10fe 0x55605080070612)) (q (w 0xc2604f866d0e29 0x5541e8c0070ed5 0x18760b089f6886b 0x18d60f187690712) (w 0x1d1457789430c39 0x20140c58d450516 0x14bc00388370c6a 0x209c50f461d9066))) (q (q (w 0x144c4fb8427096a 0x18d627788bb0e12 0x359c36285830c41 0x11bc4fb80ff096a) (w 0x1d1447f89131286 0x18d4186818b0e7a 0x28429787ab0c3a 0x19cc3e68823000e)) (q (w 0x10d441684ef1072 0x177c363461d82aa 0xe241928a1f0c4a 0x20cc05080c703c6) (w 0x1c41484df1046 0x18860aa8839106e 0xc340c5809b0e79 0x284063852f0c42)))) (q (q (q (w 0x1f3441180071052 0x10d441688390ce6 0xba204dc61d02aa 0x169c1b4830d120e) (w 0x26c44e839d0fc6 0x284063861d09be 0x1f3441180071052 0x35ba04dc1550ce6)) (q (w 0xf44321418b821e 0x20e4389809b02aa 0x1abc447409b82aa 0x1afc4fa8c33000e) (w 0x55608885f116aa 0xf8c1cec1111865 0x44416c86bf13ea 0x5541ab80071052))) (q (q (w 0x556249809b8136 0x33a1e8c4ef0959 0x15c3b6821b0dee 0x19e4384813f1422) (w 0x5f407f84ef0d92 0x78c26b8bc31106 0x210c53282fb099a 0x26c003860f02aa)) (q (w 0xdfe1bf89d6819f 0x7fa1f1c0070c35 0x1b3440c89c5034e 0x4e410f86530a02) (w 0x5f40e5878f021e 0x35c14583e30f7e 0x222442c88430196 0x69e003888d101a))))) (q (q (q (q (w 0x111210fc0070cd1 0x244c0be80a505be 0x26c5d685ff11fe 0xc944cd40a589de) (w 0x12d444e8d590b4e 0x1c242898511084e 0x87c27780a50d92 0x210c3d981a70c6e)) (q (w 0x26c2ff800702aa 0x28606780a101a6 0x13bc0f881ab13bd 0x1c30d809a814b) (w 0x284088827102aa 0xccc19480b48143 0x29205ac7770516 0x2cb2052c6ff0e12))) (q (q (w 0xde41b980cf86a2 0x26c003891c82ab 0x17c4474409b8142 0xf433240a18136) (w 0x119a0d3c37b100e 0x44407e41ab871a 0x1b4c35282b281fb 0x224c24980a083e3)) (q (w 0x20f2050c09b000e 0x326204dc0a10136 0x26c27f421f8326 0xe362ff89208567) (w 0xace04d80070566 0xf8e319871708d9 0x2a221ac3a100c9 0x1a7415a408d811a)))) (q (q (q (w 0x34c48740a9840e 0x5462bd8150888b 0x14aa256c1111431 0x1ad40a0446588ca) (w 0x330c3038398899b 0x17c441e44ff848a 0x18762f688a68a03 0xa242eb843b0ee1)) (q (w 0x17b4461462184f6 0x19162f8882c8c6b 0x19a626784db1875 0x244464b883f0469) (w 0x1a762bd85dd0c12 0x153232ec1cf0cb9 0x7ae2d581eb0776 0x2ffa1ddc5ed1179))) (q (q (w 0x2eb44af8c210bba 0x9aa35ac57b048a 0x1de462046ef95d2 0x1c0e26285148def) (w 0xd4c389c27d06ed 0x34434f46f78dee 0x22b43bc4717809e 0x1a9c1448bf115de)) (q (w 0x26143a386d30dca 0x1d6c1d4476b8e7a 0x275c29b82610822 0xd5c08b863305ae) (w 0x2e2a08bc4ef1866 0x98635389650666 0x244c08b44119622 0x26e208bc90111fe)))))) (q (q (q (q (q (w 0x45c39e860103f6 0x45e277835715e6 0x144c1f786710821 0x1d1c3a286d31286) (w 0x104627789131612 0x180400481e902f9 0x152a0bec2550822 0x7a42f1812b1636)) (q (w 0x245978d3f0b4e 0x1f640be873d0c02 0x1bbc24a87970ce6 0x83c3dc88651172) (w 0x204c08b8849054e 0x5f62f8882f0b66 0x167c020869b0751 0x18c43258b9104c6))) (q (q (w 0x1cfc30085591262 0x1c2438684071226 0x133c26d851115ae 0x230c277817d096a) (w 0x5f62d985ed1026 0xea649d85170ad9 0x1c4a1cac39518a1 0x5f430e440786b2)) (q (w 0x14441a689ea82fb 0x274c16384668adb 0x15ec41e864b8726 0x1a6e4af82450bbe) (w 0x9ec4a188670bad 0x1c4e3008aef0e8a 0x177c2bd864b1009 0x1d6e2f8895f048a)))) (q (q (q (w 0x244c316858f0e25 0x20c42ac86010e7a 0x257c192857b02a2 0x1d6c2f8869b09de) (w 0x9144af85df0c96 0xe1c29241518af6 0xe6400a8011002e 0x16a44e143998af6)) (q (w 0x250c50985d68d37 0x1804577874504f6 0x105c2a580ba8baf 0x174c2e889c304ce) (w 0x20f41cc869b0bae 0x136c26784b50af6 0xe660a885f1064a 0x250c28a84270ba1))) (q (q (w 0x34da20bc6010e8a 0x16a420b80bb1a5a 0x20f423281bd046a 0x2d342ee85e115ea) (w 0x12d42bd839914f2 0x17c40a884db099e 0x12d419287f08733 0x29e42ee8c00882f)) (q (w 0x15ec0a88399082e 0xa5c11a415182fa 0x17c4325882c8733 0x5f42bd82450bbe) (w 0x10dc2e8441782a2 0x19144e185a90ba7 0x5f42bd84170cd2 0x16942e9441782a2))))) (q (q (q (q (w 0x32c417845d3804a 0xddc1a68357108e 0x1d4c10087d70396 0x1b4c35289130c42) (w 0x8d43a3873d0b52 0x6940df81bd0c02 0x174c2f8882d08ca 0x257c2ee85e10cd2)) (q (w 0x22d420b8a79169a 0x5f42bd81511022 0x5f62f8883682a3 0x1ddc2dd8b6b0dc9) (w 0x2c441dd841786f2 0x1d1c369851307de 0x23fc1bf87451286 0x1cf448984ef160e))) (q (q (w 0x204a2ddca830c02 0x98c2df45d38bda 0x1b922ebc67712ca 0x2d61f780b50ce2) (w 0x159419c86971415 0x275c23780410f36 0xeec4f480b50083 0x2c44318894f06de)) (q (w 0x183c2dd84070a26 0x250c3a386a50da6 0x23fc1bf85d30e8a 0x18d42778b09160e) (w 0x2a0c300873d1226 0x33e43d2436f82a2 0x177c23380c7092a 0x144425a83930c4a)))) (q (q (q (w 0x7c0d343bb89e2 0x4fc48481131422 0x1b0434188ff1286 0x13bc3a3873d0e8a) (w 0x70a089c11105a6 0x11bc4fa875d1a86 0x206c08881130c02 0x7b4390411389de)) (q (w 0x15960a888e4834f 0xfbc3388b110dc9 0x1cf43a289131286 0x216c30082831032) (w 0x2a322ddc4ef15de 0x14641378c2d0582 0x1f042dd807b1a92 0x20dc10789c3054e))) (q (q (w 0xc9408b88510be2 0x159440d88d110e2 0x2bba2b2c36f02a2 0x2e74310c28b0ac2) (w 0x19c4143856e8c97 0x250c1bc8b090a26 0x1cf43a286d31226 0x7a41c4456f8e8e)) (q (w 0x15bc300807b1a92 0x1ea412a8113100e 0x1e1c325820f1386 0x205c41084ef092a) (w 0xc940a886211012 0x311c0be41138aca 0x21443a987dd023e 0x180439e8913129e))))))))) (q (q (q (q (q (q (q (q (w 0xc34362417d89de 0x30cc3e080ff041e 0x8d4428817d0822 0x18942c38609129e) (w 0x101c28884b50c52 0x206c46888710bfe 0xdbc08988e509de 0x23fc3a386d302a2)) (q (w 0x1d144a1873d1226 0x16ac5b4417d8c02 0x1894135860704de 0x19f40d387688713) (w 0xe2425a861713ee 0x214424a82b31a82 0x2f9c12689e1022e 0x35241c985190a4a))) (q (q (w 0x206c472817d00f6 0x5f6089836f02a2 0x13b4274842b0bad 0x69e25a85110a2a) (w 0x16fc4848263044d 0x18a44e58573018e 0x17c4199883d034e 0x2c9c341851d0c1e)) (q (w 0x12543d2887d061e 0x1b4c1bb86210776 0x1d0c39a828b0e8e 0x69e30087451286) (w 0x69c3e3820f0a01 0x5f4089836f1042 0x1de20d3c1511726 0x83c4f487a90b6e)))) (q (q (q (w 0x20143c38417197e 0x17c424a8429027a 0x205c40483ef0a26 0x244c47f87470da6) (w 0x250c3a187350e7a 0x98e27786010e8a 0x181c5d481eb0dd1 0x146431289cb04d6)) (q (w 0xeb45398930861f 0x201418784b509b2 0x9344f084ef0be2 0xe4c28c852517ce) (w 0x1ee131807b1a92 0x4f405a8c4f0081 0x2bcc28983570852 0xa2c3078621080e))) (q (q (w 0x250c3a386a50da6 0xdfc3a187350e8a 0x244c5838b0911fe 0x13bc2b086010e7a) (w 0x44c0be81a700f6 0x1874020c15106de 0x1edc107864480f7 0x20441458b208227)) (q (w 0x54402088af0116 0x5f602088b4827b 0x22a43a18735189d 0x30ec3a581eb0c02) (w 0x181c07480f904d6 0x272c2b985870b0a 0x69e314862506e2 0x98e1ab828b18d9))))) (q (q (q (q (w 0xea2187c0f118e5 0x16fc3bc862b0b32 0x1cd41bb840706f2 0x1d0c369868311fe) (w 0x1e5430087470e7a 0x21842b98263061e 0x2aca1b7c28b1156 0x8121b8c60106ae)) (q (w 0x1d1c1b38cb10d4a 0x1e5433986010fae 0x6fc1b88847061e 0x178423281a5037a) (w 0x69c1b786230bba 0x4f404585f1105a 0x544457828b02fa 0x44c03d80411022))) (q (q (w 0xa1c63a40418082 0xdda03dc37906e6 0xdda089caef118e 0x198c208835904b2) (w 0x202423485b31042 0x244c3a386d3102e 0x10ac381413d8e7a 0x5f637184ca82a3)) (q (w 0xf5461987170d4d 0x19c41f785131622 0x17c34f41a789de 0xc3e02f8ace840b) (w 0x2c421b7c05f02a5 0x250c39e83719226 0x2c1c46e43898e8a 0xeee144894c8753)))) (q (q (q (w 0x137c07b8345157d 0x101c3388b38882f 0xccc36989131286 0x1d1c39e87450712) (w 0xe2627786010b76 0x23fc4898a63034d 0xd6413086c90d9a 0x1a9c1448af306a2)) (q (w 0x69e27786710a26 0x11bc2cf869f0e5d 0x244c203830f0c5a 0x1c24369868311fe) (w 0x156427781a70e2a 0x102437d41a78712 0x98627785131622 0x1c2447f891311b5))) (q (q (w 0x69c130c4ef04c2 0x6941dd8772834f 0xd1420b8afd0326 0x1a942f8882f01ee) (w 0x1f642ff86010e8e 0x1e5c0d387b90ce6 0x21942d988c3092a 0xeee2f685d31172)) (q (w 0x8d40f681bb0dd5 0x53c0a682f11a7e 0xb40bd81850306 0x105c4248afd054e) (w 0xacc08b80f7068a 0x1ee426f83bb0012 0x1e5c33987d9034e 0x22e42e985ff092a)))))) (q (q (q (q (q (w 0x17b446185b310ca 0xccc1418378805b 0x18042ac820d029f 0x1c3436989130e7e) (w 0x13bc1f787150e12 0x358c69c417b879e 0x1f6411b80ff054e 0x1d4c106846f1092)) (q (w 0x242ac8345022e 0x1cfc2f88601105e 0x1c2438688ff1226 0xf3c0bd87b907de) (w 0x16cc46184ef005a 0x102004c5ed0ba6 0x24286802d844a 0x16c46986e08013))) (q (q (w 0x11c409d813f0192 0xc3c39e88ff0d3e 0xf5408bc7470d06 0x6160e685a08307) (w 0x6ee27484bb0a21 0xf5457f869f1431 0x1e7c187856b11a2 0x6ec3a386831036)) (q (w 0x23fc2ec83ef0a26 0x18043a289430e7a 0x233c20a876a839b 0xea429283890a32) (w 0xe4c0e6857b027a 0x2428983ef0bb2 0x1cf4489898511fe 0x1d144a181bb092a)))) (q (q (q (w 0x13b40c141cd8c02 0xe8423580548307 0x14e40c2853c80ab 0x109c08b872f00aa) (w 0x233c0c184c50a2a 0x1e9446e85250a32 0x1a0c2bd813d10fa 0x6ec39e89850e8e)) (q (w 0x13b427787451286 0x7341c986430c02 0x2428680410bfe 0x16cc3214055892a) (w 0x143402085ff00aa 0x50415a878880ab 0x189c0638325058e 0x6942ee8b7f00ae))) (q (q (w 0xe4c62b8525079a 0x1a0c2bd846d0742 0x1cf447f87470cc2 0x144c2138511096a) (w 0x190c30087451286 0x2428680410bfe 0xad441e4117892a 0x2f8c06380f7064a)) (q (w 0x14940d285dd16fe 0x1f1c26f839318ae 0x18043a386610af6 0x14342ff864309de) (w 0x14340208055022e 0x12d43e740558012 0xd9c08c82c50d8e 0x20541168807174e))))) (q (q (q (q (w 0x6fc0de85e30a32 0x20141c98c570a4a 0x208433985f10f96 0x15ec24a80550f0e) (w 0x5ec0d341178012 0x21a43cc87bb118a 0xe4c29285190176 0x125402a81170ab2)) (q (w 0x45e004857b0b66 0x3d407b83470381 0x14942ee8b7f17c6 0x45c26f839318ae) (w 0x1b1a08bc0090af6 0xe1209ec5e9057e 0x45c321417b802a 0x45e28680410bfe))) (q (q (w 0x190c2bd8c1f0175 0x2402a811709de 0x2628680410bfe 0x144c28884bb1591) (w 0x2ee2c88b6a80ab 0x37208bc8350c01 0xd4c602418381e2 0x1ee372807b0ef2)) (q (w 0x21220c2cb8d0c01 0x54403d41a78bda 0x35c0658654839b 0x102425d83d2841b) (w 0x144c28883ef08e6 0x31342168702844b 0x19243338063044a 0x18e00f80c90c9a)))) (q (q (q (w 0x732112c4391a05 0x244c0ba42bf8376 0x5d624a86010e7a 0x20f41a2897f0c69) (w 0x18c3b187c70be2 0x4fc06388dd007a 0x5d4088813b073a 0x1b0434188ff1286)) (q (w 0x18043a3873d0e8a 0x143430782d306f6 0xf3201ec00903ee 0x17b43cb40638726) (w 0xe26262847882eb 0x1e5a1ddc39318ad 0x17c43c485ed1806 0xf3e24a879f0012))) (q (q (w 0x1d8403a8c8b02e9 0xf4e17985911a2e 0x78c174838b02e9 0xf3c2d983d30f32) (w 0x1e2417982a70f4a 0x12543c580090be2 0x1254051438b807a 0xe2c27787a48147)) (q (w 0xbcc291438b892a 0x5ee008817a879f 0x194a1e9c79d00c5 0x964089415382a6) (w 0x1b4c0dd84110dca 0x23fc2ec89130e8e 0x1d144a183ef0e7a 0x1fba089c2610c02))))))) (q (q (q (q (q (q (w 0x183c41789191aaa 0x2dac2c785ed106e 0x109c08987ab0e0a 0x208c28884b50a26) (w 0x183c003891304c2 0x250c1f786730f9a 0x1cf447f85d90e8a 0x17c441e886f0c02)) (q (w 0x244c01e80090752 0x10261c586010e7a 0x1024208c5f11061 0x1402204c4950566) (w 0x69a204c40909de 0x1eb407b834512fe 0x12d401e88570226 0xea43a289430a22))) (q (q (w 0x1024300873d1226 0x25e44e141a78012 0xbcc192885b069a 0x78464d86ea88cb) (w 0x190c2e685ed0436 0x504312862700ae 0x31c07481af152a 0x56c2328b5d1442)) (q (w 0x1a0c28685ff05e6 0x69a235c6010e8e 0x3fc235885713d2 0x250c28887fd096a) (w 0x180439e87451226 0x10241c5803d0012 0x636092818c834f 0x6bc1ef836715c1)))) (q (q (q (w 0x2d745108af501d2 0x11ac23284cf09b6 0x215c179815b031a 0x11a40d384ef0802) (w 0x10241c5803d0012 0xe2e0db8be6834f 0x2442585ed1092 0xf60d38409007a)) (q (w 0x12c43dd8113119d 0x244c1d487fd01fe 0x1892089c6010e7a 0x12c423288cf0d8a) (w 0x16cc32187fd01fe 0x250c28884b50226 0x180439e87451226 0xbcc0d3850d0bfe))) (q (q (w 0x24204803d079e 0x233c0c684b08227 0x56c08984ef0802 0x10240048469007a) (w 0x2dfc292403d834e 0x208c116883c8227 0x26c20880a30be2 0x1e5a04dc0a3026e)) (q (w 0x15440048c03092a 0x9c446140a3807a 0x2460181110aa2 0x28e04d80a3007a) (w 0x14bc0518c0317c1 0x28e04d803d0012 0x22da078c0f10329 0xbfc078418d8bda))))) (q (q (q (q (w 0x1e6437e818c81e3 0x240788174831b 0x26c004818d1a8e 0x9c446740f18146) (w 0x351c461418d8222 0x240c687a70bda 0x17b46a38848831b 0x28c078818d1096)) (q (w 0x21ca051c09b0012 0xf424a89710f4e 0x1e642aa879e81e3 0x274429a8472831b) (w 0x2724288419591fe 0x69e33c87090276 0x23920cac111032a 0xe4c2aa819509de))) (q (q (w 0x2684649818d0bc6 0x65601e8009036e 0x69e08882db034d 0x6540d384ef119d) (w 0x26842f18c93031a 0x3c40db803d0726 0x3c40db8be70012 0xe2c43d40f18012)) (q (w 0x26c05180f111da 0x287a04dc03d0012 0x2417c80770306 0x2b8464240a38136) (w 0x1bbc1b3897901e3 0x37a0c1c2f315d2 0xbcc0ed81e1162e 0x321c176418d82b6)))) (q (q (q (w 0x56c17987d9031a 0x5bc33985ed054e 0x240518191143e 0xbc2051c09b007a) (w 0x5be2f281190416 0x19cc3e683670cea 0x64628085f10f12 0x2dfc31380c71a61)) (q (w 0x64429241958bba 0x12546678c7d18ae 0x28c2bd809b0726 0x76c10a41918012) (w 0x326c19e89c3192e 0x28c0c882f3036e 0xaca051c09b0012 0x69e0518191892a))) (q (q (w 0x306c6b185cb0b91 0x27f42a5821b01ba 0x1d3c0958051008e 0xbcc15382e90962) (w 0x335c06f40dd83c6 0x56c17980dd01d2 0x2404d80a3034e 0xe4c20183c28147)) (q (w 0x26c01e80090546 0x9a44e140dd8146 0x69e1798c4b042a 0x19cc57985bd0fb9) (w 0xd9c43984010386 0x3fc1a681a7035e 0xbcc15384b105d2 0x11a424a82b312e2)))))) (q (q (q (q (q (w 0x3740f180a3007a 0xaca01ec0090136 0x26e5f38495036e 0x2600480dd007a) (w 0x187201ec35710b5 0x2432240a38012 0xde449d80ce81bb 0x1a0c369814110b6)) (q (w 0x44a067c6010e8e 0x1874089c57b0726 0x218406787b701ee 0x1e540cf88111156) (w 0x4ea067c0090082 0x69e49d8653020a 0x216c1bc8351165a 0x18043a386830da6))) (q (q (w 0x64c08984168387 0x1dc40e187b701ee 0x17fc067805f00c2 0x1f5c40888ab10c2) (w 0x1040cf87950ce6 0xe4c22a40cf8012 0x33c19280a30af6 0x229c0d283ba819f)) (q (w 0x1a9400481d114be 0x180439e89850e8e 0x20443ca80cf0227 0x69c3bc40cf8012) (w 0x1d8c18784070386 0x1a0c4a18113019e 0x18043a387450da6 0x67c06e84950f2a)))) (q (q (q (w 0x22a40208811004a 0x123400488611156 0x33e49d8778804b 0x37600484950f29) (w 0x9624680250059 0x28a016c48d1151 0x18ba089c1750922 0x4441ab8be505ba)) (q (w 0x1cf448987470d82 0x32e065851682eb 0x1d2c4bc80e901bd 0xbcc0ad8ae11962) (w 0x10dc21f8010833f 0x70e1b48cb8834f 0x56c0c1419f833e 0x17b43ec884913de))) (q (q (w 0x18ec31a867302ea 0x9430080a309aa 0x12340bb41838226 0x11ca0bbc0090306) (w 0xbba0c1c10f074a 0x56c0c681c301e2 0x21242f8882f170e 0x19cc0ba85ed0fb2)) (q (w 0x5dc15186010c6a 0x3c601281f70226 0x211a06ec48d01b9 0x19cc0ba87d7033e) (w 0x18042f8882d116a 0x6dc32241138012 0x1554457839318ae 0x3c424680090226))))) (q (q (q (q (w 0x2401680dd004a 0xb6146894c804b 0x9206ec3571855 0xa2c55d40f18322) (w 0x28e24680a28227 0x12c61d83b51a65 0x4f4226844b070a 0x1d1c352802d0ee2)) (q (w 0x1e5430c86130c02 0x104408808b115e 0x278404d81a50012 0x14641c985250af6) (w 0x945f380f1037e 0x2624684950146 0x43c02d83a511f5 0x106244889a804b))) (q (q (w 0x2ac2025c0f91515 0x1204444408b8b4a 0x226c02088d50bde 0x28e1ad86328137) (w 0xf5c21f85b11869 0x123444840f18452 0x17e444b413d9166 0x5de06e86c882eb)) (q (w 0xbc20c6c27706d5 0x1c415405380a6 0x1c37641919052 0x1c5eb419f8012) (w 0x178c2a641c39632 0x82e2f7873283a3 0x9c627985970c65 0x3640a0802308b1)))) (q (q (q (w 0x1c2c38d87150d06 0x4fc00f813a8547 0x298c56d8655003f 0xb7636486cd1202) (w 0x2c6223829d0161 0x18a217cc5f711cd 0xc5c1a5436b8c86 0xa04353416d82da)) (q (w 0x95c16b427f84fe 0x2114003884284af 0x1a2c3928578862f 0xcdc07682ca8697) (w 0x4ca076c2b1064a 0xbec5e6438b8172 0x1c0048882874b 0x20ac00481908753))) (q (q (w 0xf0e2fc86ea8777 0x2e0a1aec35d0c5d 0x120439543cf8b22 0x14ec5c485388807) (w 0x104624986ec8813 0xde220bc28b163d 0x4bc3274455851e 0x11962f7887688b3)) (q (w 0x1bb2235c5eb10ed 0x1192239c7070bea 0x120437644658912 0x364329446588ca) (w 0x9cc2d740cd819a 0x102206cc5490a8a 0x1992248c6e70db6 0x6423344b1820a)))))))) (q (q (q (q (q (w 0x17a2265c4b5098e 0x26fc5b744d9854e 0xf641c083870b66 0x124c3f644db8c1e) (w 0x1c1c0cf81c30a03 0xf942328b1909b6 0x239a0cfc3d907be 0x148e00384db8bea)) (q (w 0x7841094535911e 0x11041e6453985e6 0x15962f587a28a9b 0x15ae08e81210e55) (w 0x15be034806f0e55 0x2b42046c0670119 0xcdc2bcc6110e9a 0x178430a82ca8b33))) (q (q (w 0x1b4438a82be8b3f 0x196409d86810d06 0x168606f8640857f 0x81a2dbca0d11d1) (w 0x130c28a45bb94a2 0x22e1db808a8b7b 0x8a4120824d0fcd 0x17262f588ea876f)) (q (w 0x17422e9c4811125 0x134400845d18c7e 0x19c1e645d789ba 0x1b622ecc447076a) (w 0x313421845e1881e 0x168c2df85c30aea 0x1b7c36d872d0de2 0x73c0fc840f007e)))) (q (q (q (w 0x2bac59d825d08e2 0x16c088800b087a 0x242e4403f80be 0x16dc44985d3114a) (w 0x101c5ac86ac83f3 0xeec2f5883a84bb 0xf5c1f084e48777 0x2ca41d58010881f)) (q (w 0x20ac00380788757 0x124c244819080f3 0x105424841919076 0x110c05644158eca) (w 0x10c61eb858a815b 0x2e9221ec4c90b31 0x9ec2ea44438afa 0x1246097847c88e3))) (q (q (w 0x2e920c2c1850a29 0x13d405144c98afe 0x15d610588388147 0xec428c82730a91) (w 0x10522c5c5ad0b5e 0x20c202441595be 0x64c22c40838722 0x113407384668723)) (q (w 0x13d439140e78726 0x18045fe8746880b 0x168e1ab8bf088b3 0x20022d6c2770b5d) (w 0x22022dbcd0f13e2 0x11c37645c38ce6 0xd922e9c0b9004e 0x84c121c3150486))))) (q (q (q (q (w 0x17e62f5889086cb 0x1ed2309c4410119 0x2cf230bc79301a6 0x2f6463c461d876a) (w 0x119c1ff858d0952 0x3a433e8525037a 0x1c1c1c98be7089a 0x18ae28c861d1a82)) (q (w 0x290c31ac5ef11cd 0x14640de8527049e 0x268a322c62b1122 0x2cbc63c823508a6) (w 0x151a324c58d17b2 0x30c16582e10b5a 0xc541f4464b854e 0x2f4060864b0582))) (q (q (w 0x198e15385e908a2 0xa9c16582e50cad 0xb941628d4c85cb 0xc7419085af0a8e) (w 0x8d433185df0632 0x17a406082f08643 0x7a413783fd04ee 0x15f42948321045e)) (q (w 0x19241eb83db071e 0x3504383862b054e 0xc8632285190c3a 0x7a4137827705e1) (w 0x5c3a0864a84df 0x1524178841d062a 0x11342ef82a70a32 0x114c06080bd08a2)))) (q (q (q (w 0xc5417082ca84ef 0x2f6400b42e1854e 0x14a429383fb0b1a 0x23cc19e82c1062b) (w 0x177c11585190186 0x114c0608451089a 0xb8413b85468187 0x2f628c80bd0186)) (q (w 0x10744c78741002d 0x17a430585490a8e 0x8bc28c82a7017a 0x23cc16283148187) (w 0xc7406182e50172 0xc7c30483190c16 0x146411580bd0bd2 0x10f447040bd854e))) (q (q (w 0x17ac44787c3103a 0x290c07280e90c8a 0x15cc127857f059e 0x8d40de87f90a4e) (w 0xa9c28c81e303d2 0x15fc2d640c3817a 0xbb411a82c50a4e 0xa9c05c826f05e2)) (q (w 0x151c2a4841d017a 0xb3a115c5190186 0x8be0de8527049e 0x93e4f08607002d) (w 0x17ac13bc5f5111d 0x5c3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012062339038109700),(3,16979255381),(4,139102516093015),(5,207993875794555023565875363844),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,959366236432547868),(15,153933305790469),(18,3800452665380647936007),(21,66800826099900788803485832),(22,89464680084040120937947153),(23,108313439240333),(27,59243416400319521383055493),(30,572023680109346871),(31,83235006773143131969366799118009822978750612182324058714821172195873169473545),(32,16710983766),(37,8449568153646822473861),(38,1130507972356915350),(39,1261030437329993745),(41,7342659925882862485639),(42,1010265461698437987236542169117),(49,1031441426616467592),(50,59848063818106017361830023),(57,508960090381336593),(60,117659824463924),(61,6490650879657268016648745268994077),(65,8707854109071897763973),(67,547233879010451197975512285317),(69,1085494519158989007),(70,7674566198024459092103),(72,633901773896662856317873365173),(77,876630),(80,76473081297118850762317849),(81,1720444884026662943),(82,4685981954812271845401),(84,257509664014224383754369138696),(86,72845344585069535083765900),(88,8892109854234201129096),(90,479170744320658579344101550848992109469725),(93,14093884491596093415511),(94,8523427189185100292243),(97,8523427186985942704275),(98,968373436358566035),(101,423386197285609491),(102,14942245541958624911366),(103,262463237855234218180017823750),(108,1080990919330218182),(110,1860056470931300377),(111,9334881263145949929620),(112,8523251547150365376681),(115,1031445275242373267),(118,55617266225352479594938429),(120,1085493967792218277),(126,819741999438700567),(128,119996218156275477900419097),(131,75264044810566526567694486),(137,175934544945193),(138,113949781466451338357882935),(139,572023680109625399),(140,1022421581367271574),(141,212945636025492529259076435972),(147,9150553421901131186296),(148,279245718563225617),(150,8191322758108935348359),(158,138546787385428),(161,3837386676580274069545),(164,62870636581021727692275848),(167,175924880678941),(168,1585329197751574557),(169,1002816059063739968965534875654),(170,14906410433264178659369),(171,544759509646406076895413289100),(173,959367338091946117),(179,29319587378408007435190284),(182,1135028614817218715),(183,8375677594009993519254),(185,572004984653340697),(186,125358687567957),(187,1445725305213214745),(189,981900731069595794),(190,2515281262251981731506388558430236),(193,12618036868861837647879),(194,544992736026787920),(196,67102098387169056237207694),(197,1261055727171215367),(198,131404458836150),(200,136901278269492),(202,6247608626919592062976466960687140),(203,2287612460463764455441),(207,80273342496881),(208,950360688592978068),(209,14093884491596093464663),(211,132505782591621),(213,990909030104408212),(214,10773348927599370608644),(220,1139540463332327612),(221,1585320401255981085),(225,9335034403677772824780),(227,14906410433264648798261),(230,58492522465415955934092620724577951773),(232,1071983719068778662),(234,10846928735012546469894),(235,10847144907794660253702),(236,10847144912193109417990),(245,1040455772629491847),(247,9187302802008508194966),(248,130870057134768111030018056),(250,1035927981732978822),(252,1032276),(258,123615875086324775648419849),(260,7859159753297432559769),(261,14228553849),(262,15089733919008555704326),(263,1153060607123431581),(264,6936791021115222950025),(271,76472675441731484377055377),(272,130857387729111),(274,7637744768021773295752),(275,311992928758686608703401328670),(277,8523427186985942556819),(278,4685936918815998140441),(279,8449626698792509481108),(280,38387564200829984826531876),(281,436900847075950640),(282,12483674284),(286,63477127484277152055720209657339650076),(289,12819341489),(290,9445872513900143747292),(291,9445872477612233072813),(292,9335065932723455115348),(295,9335183030712752783507),(299,1396149973036703791),(300,1720444882952527919),(301,13503521126143398363185),(302,53171695959888906963146080612499423273),(304,69825498636367),(305,4686017992406524682281),(309,9445872497403442348204),(311,8523427186985741443222),(312,14093884491595690663998),(315,136353669947512),(319,262470492148165809932798926895),(322,18611342099260499994968268333337944110),(335,1085468676608802961),(336,1002816059063748984961352482820),(337,1589821251701121029),(343,959367336615452819),(345,1139537711398584407),(347,572008833883758614),(351,153825244208536711461076509992443571257364),(362,279253416688271382),(365,1860038328989442073),(366,1012731970867714610003559235590),(368,16644735101),(369,69822513563232643100893320),(380,138555109081141),(385,4685981958109129048112),(388,13023761630398553096200),(391,1261030437598470149),(395,1139528367697477686),(400,76171071432869996620324988),(401,1031424932129742981),(412,307041168527758110209454997532),(415,139100905914525),(416,8449437548707872874653),(420,810742502202318997),(421,307042076882518952194490089516),(426,4685909895569302020127),(430,1720444884026351671),(431,1720444882952609823),(434,57733181584613656612864136),(435,105015642783903),(437,76473708756679523212951740),(439,1261037035473543173),(440,1860180168674123855),(445,1491011),(446,32040223973969267557703684),(447,1540300898059345987),(448,108311694327940),(449,109411205955716),(450,116008275722372),(451,124804368744580),(452,3579091736498549604381),(453,7895918115861831000198),(454,16710795288),(456,67103315912816914783772817),(458,990909030104211589),(460,1085469776657350801),(462,12618144956902162227225),(463,1026937276964839556),(466,9187518980837935972488),(467,1468220762757849094),(468,1139533859148005463),(469,119861197504711),(475,1153054011194450085),(477,117659824758836),(479,1035945575865442438),(481,1026900988382969941),(487,4685981958111477760031),(488,1855552871975321687),(489,103371607145217632378798167),(490,15053020595190753755202),(492,112709740839044),(494,119996218070701036592594948),(495,113809252466820),(497,7748727289405614060789395989651518),(498,120406322233476),(499,1261038133911388179),(500,8523251547150365327510),(503,193520556818509),(508,1153060606586691772),(512,117658348167263),(513,959346993972412502),(514,572010485164523551),(515,175930383654953),(516,108210888628098510292172878),(518,1720444883556900943),(519,1135030266232430748),(520,1121476580557750356),(522,3992312529213392841441051137747303336786960450),(523,34155991511547983381561352),(536,1080994217999327404),(537,77380587498732848476881044),(538,51083240913905368058355783),(545,1085494519158907076),(546,3468379728163981434902),(548,210015244632123),(554,175929444237329),(556,572023680109305878),(561,1031448573777313941),(562,118207298977924),(565,1116972980930379901),(568,1085498367919390769),(569,1135023664128901252),(570,436900847075967036),(572,436900847076171846),(584,8191322758108935544991),(590,136899667329052),(592,136354743648309),(598,10330568524684251570193),(599,554661822473859659052858130574),(600,1764733055693061634021262897496068),(601,1139531116677685405),(604,1010265462141191375150966882370),(612,1085494519158833325),(613,527425932573040667241065750621),(614,2213847999418284015624),(619,1121523313090568342),(620,1126024165750923445),(621,138555109081173),(629,119688342092277903713206338),(635,1062275868309898563590751469634),(636,1540281106178498585),(637,125359358738485),(639,77380587593330983257678030),(640,981901830581223544),(643,1031448573777313925),(644,123160269340830),(645,1031423831812808851),(651,423386195406520339),(653,15436906723),(657,136347495620693),(664,122106193763037307189305397),(666,136353669906519),(668,55315034761450421757214855),(672,176473294159880),(673,270242367599198216),(678,923346788416626824),(685,572019281995743273),(689,3468379737509561810964),(690,138548666638360),(692,279808000370424893023302664236),(693,7896030706402270937174),(694,860257354326458460),(695,7895967656007152246870),(696,13577312604388730732585),(698,136353670398004),(700,4612194984565083177001),(708,131404123218092),(709,1080995317578129614),(710,1135039063399170220),(713,76473450353609064999690376),(716,4612194984565083021341),(719,9482766002593493065876),(720,636373724006832445919428157588),(721,1441221703438245905),(727,131957436039342),(728,131407076245678),(730,572010485164728342),(731,38387564200851427920756767),(733,31433842382078812268707848),(734,1585335794821365837),(737,7896161296493316399129),(740,16912466041),(744,76171477306280565863612624),(745,954846144130785364),(747,995412629462950021),(748,1085494516943822983),(752,32040297783470157602545670),(764,138552693170260),(774,131407076188334),(777,7563885733582201782407),(779,7895909108658213396501),(781,136903425523796),(782,127008761110663),(784,66528037273641),(794,138555109113941),(803,125358553669716),(806,1787965337157812228),(807,549700692145356836058130727057),(808,1751958533056086060),(809,1823994134176776196),(810,1842008532686258180),(812,4169428084752130891798),(813,72845455256526777146785932),(814,31435871731111196889522201),(815,2793793),(816,3547445),(818,19948751844240868136501252),(821,3481873),(822,3547409),(823,9297861653862831333392),(824,1585336894333083677),(825,69824827088921),(829,92367030485032),(832,3514649),(833,3547417),(835,544992731194376212),(836,3350811),(837,1842030525603495980),(838,3514653),(839,572014334193623119),(840,3547423),(844,3350823),(846,77380587638373577205080233),(847,15089828501747556081668),(848,3481897),(850,3547433),(851,277330608654923736974124138512),(852,1783483730447679532),(853,14499618272979467206722),(854,1819512527466643500),(855,136353737015392),(858,77380587629366377950445736),(860,144296839149656700434263349706304727998468),(861,34156213156237184156172336),(862,3579060207449779937300),(864,3547447),(865,136354743648341),(867,1031445275242807444),(873,3547457),(874,1010193228122421061514877747227),(875,990912328840544404),(876,32040297760945562395926534),(878,111225344864159680141066285),(879,3318087),(882,14942340130748496445506),(883,14610298737421724516418),(886,954843394345042004),(887,9445872508950931742894),(889,15238127563568885456918),(890,9297861642867715055701),(891,14906410421715883859997),(892,544992731194359816),(895,15237582615368918556697),(899,1134987379439861884),(904,436899746759016496),(908,3449191),(909,3416405),(910,127008962371719),(911,2292174757820739162940198124306436),(912,1080944183911415920),(913,572010485298987070),(915,117661971955765),(917,963850593599782998),(922,3481969),(923,9335169515514951745656),(925,1035908187637710950),(928,132506520928461),(932,12987624786576320200791),(935,8523220013704153186436),(937,210015244443679),(938,116560447381558),(946,1585329197751640141),(947,69824827326495),(955,14906410433264648798268),(956,1819512527667970077),(957,131951059410985),(962,1130524467044843668),(966,548888),(967,1860056471602651158),(979,572010484828921881),(983,1139547609955565655),(984,4422080338314117699579800034803847),(1000,991299),(1010,14094429451891627720791),(1012,175930383761439),(1014,1117012568181407864),(1017,1616862092798517342),(1018,1121500773102297223),(1019,824258248953725061),(1020,1139536614974202029),(1021,1116994424628510761),(1024,13208440776058035019846),(1025,1116968032187777040),(1029,210560637919254),(1036,1819524075560099884),(1063,1860056472676524126),(1071,15302557817),(1075,193528073035870),(1077,9150242661430939549736),(1078,1031424932129874068),(1079,1697926886091186270),(1083,1116972980930379896),(1093,2251609936497483573855380341899308),(1129,1012738319093439244299231444996),(1143,626473226892776360600414953525),(1144,2892057),(1145,855785096552554646),(1146,6936804533563372576901),(1147,6789226077373397647508),(1149,3468379737509561810952),(1150,12618009843414641926169),(1151,3383639),(1152,3383607),(1153,279253415144636436),(1154,3416445),(1156,1261055728110739476),(1157,1720444884228038718),(1158,138553766936697),(1159,423386195406536724),(1161,3383679),(1165,8744711522236567945300),(1167,98964100251700),(1168,8053751832),(1171,123314344747336099095494722),(1173,136899398991896),(1174,175925887311889),(1176,572017632325910620),(1177,4685981958111478136912),(1179,111225640025578959729721392),(1180,1139543212245663940),(1181,14942159953224739758086),(1183,1040455772025577641),(1184,127008761372838),(1185,3514721),(1187,436900846270644272),(1189,132506520756388),(1191,210015244501047),(1194,9335137994716411764893),(1195,3416373),(1198,4685981960310971154480),(1199,9445872508951536042172),(1201,226505905651792),(1204,959370087072440467),(1205,118210855846020),(1207,10268639318),(1209,140754199961781),(1210,1071983718196240553),(1211,9334881264245931221140),(1213,572017632124321840),(1214,69824827228191),(1216,140754199945385),(1217,16913301625),(1218,3383655),(1219,1139543212849668321),(1220,14610298719827592069161),(1221,1040432680804884615),(1222,1387137824704405524),(1223,131957435981998),(1225,572019281995743280),(1228,123159530414176),(1230,1697926885419704361),(1231,2629929),(1232,125909249728676),(1235,270242367599198228),(1236,175930249445405),(1238,3449175),(1240,9187334333253817720985),(1241,175930383663135),(1242,227055460081734),(1244,572008833883758630),(1246,8449437547608159789189),(1247,9298240002969432588484),(1248,76171182140342292813521032),(1249,139100905971886),(1250,3449129),(1251,10957874945921974403120),(1258,828762948898160788),(1260,138548666343448),(1261,436899747228540953),(1262,125354526810136),(1263,572010484828921904),(1264,139103590695117),(1265,175930383720496),(1266,1139536614974398628),(1268,1720444884228038750),(1270,69825498578975),(1274,3514711),(1275,1585336894333091927),(1276,1139534965237235890),(1278,12819210398),(1284,127008962560166),(1286,16711139412),(1287,963857191877664901),(1288,1585329197751713809),(1290,1441221707330674729),(1291,1121499673590669445),(1292,1261030437330010129),(1293,1017933926738911410),(1296,846777897297813668),(1298,1121496924677243028),(1299,103915996954781),(1301,34156139369260889183748144),(1303,1157562001888608368),(1308,314470321470415540720478142508),(1309,15301853237),(1310,71333560125763489279221905),(1312,103912372101158),(1313,1121499673590669476),(1315,1121500773102297238),(1316,1139536614974136484),(1317,3579051193653321211926),(1318,138550545711189),(1321,14508622639546173006970888),(1322,1585320401323089951),(1326,1121496924677128255),(1327,89464348038143194538647559),(1328,1261038134985170951),(1329,3449113),(1330,140754199961769),(1333,4464580488032411901977),(1334,1139543212245655728),(1335,75564874335441879278280861),(1338,138552693194873),(1339,16913170553),(1340,9445872513900143747260),(1341,8855473099851636269140),(1342,1022420481855627428),(1344,1067447680156934276),(1347,614081130122138649675026276472),(1349,8449437547608159715461),(1350,1076461478293684399),(1351,828762948898250902),(1352,38387564200847577482493969),(1354,76473819184913246393303190),(1356,111225861386506744800010288),(1357,1139511323186667673),(1359,66497856797758229383905413),(1360,1540278906014343187),(1361,828762948898046100),(1362,1116971880478548009),(1363,8781650092015765151889),(1364,954848893111279751),(1365,1396149423549374502),(1367,9150620954452514644009),(1370,1720444882482872351),(1371,279807093712985176152765308945),(1372,115461677079162465094197310),(1376,3579051193653321211912),(1378,4685981958661636284457),(1379,1720444883154198590),(1380,123314603042287727034376258),(1381,64079746868077093224218708),(1382,1139540462862303411),(1384,175929444237353),(1385,136354744402004),(1388,572010485097603134),(1389,1396149973036507155),(1390,1040432680335081607),(1392,7010591510957722427527),(1394,1867862),(1395,9150589481488032718968),(1397,1540282755445891091),(1398,238051851206697),(1400,136353871233108),(1401,69825297104944),(1403,136354743689336),(1404,959376134184804486),(1406,74960337607122626161082516),(1408,1139542110049312935),(1409,1261054627659587589),(1413,1085498367919128721),(1417,207993875794555024665588318212),(1418,108312969494662),(1420,981902380337037398),(1421,8117526774614909689990),(1422,76170185763930494244798588),(1423,31433842382078812268691464),(1425,7932955736241568268447),(1426,1720444883154100286),(1429,76471568700152851159310493),(1430,1819512527466668073),(1431,1085494518957400239),(1432,34088887443478),(1433,25703202876),(1434,69825297104956),(1435,572008833883791389),(1436,63473212927221098099327446318045315116),(1437,1396163716931960851),(1438,1040455772025577607),(1439,1589840494832894014),(1440,9335169515514481582200),(1441,1139540462862303419),(1444,1117025213370474616),(1445,9335178533710396661980),(1446,9445872508951535780027),(1447,75264044833085625088704680),(1448,10920940892388331790341),(1449,77380587633869974691815598),(1452,122408425186410819356295234),(1453,31433842382079911780335624),(1454,846777347407683732),(1456,1585335794821480533),(1457,3579091732646768836616),(1459,125358554136630),(1461,1720444884026613847),(1462,138552693194853),(1464,8523413684433464918150),(1465,7895918079571503816727),(1467,125358553669732),(1468,138554572144741),(1470,138555311235258),(1471,1022438075987951764),(1473,572017632325533727),(1474,1445715960505622566),(1478,3088737),(1480,436900847076171798),(1483,14093884491596093464607),(1484,34156213156237184021954608),(1485,8449491592453157101716),(1487,1085493419445756077),(1489,227055460081686),(1490,129757876101316),(1494,139104932995256),(1495,69520245219352135872135336),(1496,1121527164602982497),(1497,1035925232349929606),(1498,4685968447862754230310),(1499,563003285842878486),(1500,1540278906014588953),(1501,1126026915805282482),(1503,10330568523584068886553),(1504,12544222866020157857817),(1505,9482747966750479745108),(1506,8892159402078049992839),(1509,828755251310133381),(1513,1139547611097129129),(1514,252559716987521837668862312452),(1515,981901280825409620),(1516,132506655146191),(1517,68009715161149554038136982),(1519,131957436039345),(1521,9335178530960543547549),(1523,127008962683044),(1524,4685968444013859700798),(1525,1040445326530781329),(1526,7896165820435117408342),(1527,11843246591219194896409),(1528,175926021529617),(1529,210015244632119),(1530,1720444884228038711),(1531,1080994217999245484),(1532,1139543212245663908),(1540,1153060607593439420),(1542,27649843304),(1543,1387137825308483604),(1544,127008962543780),(1545,1396185709312139289),(1546,1135039063399170237),(1547,13577312605488242360361),(1554,9335115471767049961629),(1555,981897982155882520),(1556,959366236768223379),(1559,6789194545579406041221),(1562,1085498366040055973),(1563,38387564200851427920691238),(1566,262470492037476332790507159556),(1569,828759099802173573),(1570,1139543212379906212),(1571,824258249356419222),(1574,119687567288493311217205314),(1577,1022421581635739802),(1578,1720444882952626235),(1579,1139543212245418148),(1580,76167972019532010070442038),(1581,130857387704455),(1586,1860056472676524094),(1588,1860034478551121945),(1589,5132068671078403787905528015323292),(1591,3300654586388159899674493626128887334977028100),(1592,119688342114800850189107244),(1594,1819512527802261548),(1596,1135026966690889852),(1597,1035947774888738918),(1599,1819512527668027438),(1600,9445872502353861918877),(1601,1139536613564719249),(1605,9335083926778918805640),(1610,1040457421158785193),(1611,132503634845865),(1613,1031427681043259561),(1615,59848285192545700758487175),(1616,1067465824917815432),(1620,262474421489161483201370275844),(1621,8701468188776658409987367395074069),(1623,139105066664108),(1625,15089819494548301324294),(1626,1139511872942481555),(1627,138550679609398),(1632,1139548710609133764),(1634,9150409306713055330424),(1635,1080990919329956006),(1636,9150287705672744869909),(1637,9150296695278270144599),(1644,1544804498760589406),(1649,9297974251003831173244),(1654,7342632904285098229892),(1655,170435509936150),(1656,9297983259302731743356),(1657,1585329197751697425),(1658,6752310067929776644246),(1659,114362363207689),(1661,8523413676736950698153),(1670,4685968442362444505105),(1672,72846303851796762539057302),(1673,1153060608197492941),(1674,1116958684795887703),(1675,4169459613798484394001),(1682,591805162288193768964094099480),(1694,851279296895164548),(1696,125909249466501),(1701,31433842382078812268691473),(1712,1139540462795194525),(1713,9335183037310157906092),(1714,67102135271650004401569934),(1716,314468809833471633322033012780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2713990 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c6c1708a7511cd 0x3042f4824f16fa 0x8d4546826f05ee 0x151c20e822b045e) (w 0x4c05e80c30a92 0x187205ec2a70a32 0x1c39540c38a32 0x8ae05e80c30dda)) (q (w 0x1f82127c5eb1145 0x350411542e18ce6 0x18741c0422b8a32 0x6f411785290066) (w 0x8be05e82a70a32 0x8ac05e80c308e5 0xe02061c5191a82 0x6fc115c5290a0e))) (q (q (w 0x151c2a281ed0706 0xb9606180bd0a32 0x6fc18ac19f0e41 0x9bc4c7422b8456) (w 0x8ac0f6854900a2 0x30c05e82a70a32 0x25cc23541ed85ca 0x14942bd85c70642)) (q (w 0x7b430e8d410726 0x2f428c80c305ca 0x7b61de8b3c8187 0x4419e85a50b19) (w 0x2c541cd82cf0a4e 0x9be28c83810066 0x9bc29481bf08c9 0x7a411782351436)))) (q (q (q (w 0x2f415385490a8a 0xec428c80c303da 0x113c4fc40bd8186 0x7a62a08ad08187) (w 0x7b60de8343059d 0x8be3ef867311d1 0xc52137c5ef1019 0x1e4a172c0e501e6)) (q (w 0x203a18cc791000e 0x228a18ec80d000e 0x1c450431f8bee 0xa9c1864321911e) (w 0x26a21cdc2f105de 0xe4c26443b18512 0x9ec536885e87b7 0x224c004817713c6))) (q (q (w 0x19320bbc009000e 0x67a1fdc30f0316 0xb440df82cb0556 0x10f62f7852287fb) (w 0x15aa124c4d50491 0x159c1a5444f8246 0x11460c9864e8697 0x65a229c2891a95)) (q (w 0xd8412b41978512 0xa14111827e84af 0x23342a888c08447 0x207c2b088e284ff) (w 0xd862aa88cc850b 0x36e3d180db1075 0x238a232c5ff0879 0x17ac42a436186c2))))) (q (q (q (q (w 0x110e1c7844288d7 0x11ce460855f103d 0x2032264c0110629 0x221226ac8870ab2) (w 0x32ca283c897000e 0x14644a04523821a 0x151604086128a83 0x157e1ab8b3317e5)) (q (w 0x4445dc85e108dd 0x15ae2f988488acf 0x15f60038009110d 0x169640f80091019) (w 0x4d417182fb01c1 0x278a007c00f141e 0x19e409f4135851e 0x16b62ab8ac485c7))) (q (q (w 0x23dc1b383411551 0x2a3c17687e103e6 0x1e8c07f810b11e6 0x2a8a2e3c0bd054e) (w 0x36e06380db05ee 0x1dfa2f0c5571531 0x26c43f0461380c2 0xdc230ec34d06b6)) (q (w 0x18ae33c86830e2a 0x7bc320807f0161 0x17bc3bf88e70326 0x1a7c02f805d103e) (w 0x13043e28261124e 0x215402b887911b2 0x42c3f080ff1212 0x2c628688eb0276)))) (q (q (q (w 0x10f43918a5d0321 0x215427780b10bfa 0x23ac09d80ff1212 0x7be24c86348163) (w 0x2d8a130c49f0f45 0x184e21384470c26 0x10f4130c7a704c1 0x18d647581ef1166)) (q (w 0x22ca2a6c38f0a99 0x3ac37a81ef0e46 0x21544b9819081d7 0x502322c43d0c6a) (w 0x3fc34180db0162 0x10f42888b910e2a 0x22cc3d1863510aa 0x64c04640b183de))) (q (q (w 0x1c1c521877f0496 0xd9c51381290c26 0x41c07980e5069a 0x2a8c5238a8f01b6) (w 0x207c22b80ff0b8e 0x2c426087c50f46 0x21540c882f7093e 0x16cc51784ef0c6a)) (q (w 0x7bc459843d0c8a 0xd440668b2c811b 0xc9411e818b06f2 0xb2c368875d0d06) (w 0x11bc0638cab0e02 0x2c4260808d121e 0x28bc277849f0f46 0x64417b82a70c8a)))))) (q (q (q (q (q (w 0x7bc459887911b2 0x10f431a8855103e 0x2932046c5fd0b66 0x18d442a864112e6) (w 0x234058c1ef087a 0x1e9c03b87a2811b 0x7bc459808d11d6 0x5140a38aa281b7)) (q (w 0x2a8c67882e0820f 0x41c03887a311d6 0x36c42a81910602 0x41e046843d0bfa) (w 0x1f1447984c10ad9 0x1c1c08380e50172 0x36c42a807100d6 0x64418088eb09de))) (q (q (w 0x22cc21e85fd011a 0x13bc39140db83de 0x130467187c481cb 0xbb41a681e101ca) (w 0x23ac0f788b311e6 0x644153808d0602 0x5e2072c43d0bfa 0x289c18d802f033a)) (q (w 0x27f41b683cd053e 0x109c3fa81e1178a 0x144c3838cf119da 0x23fc3e2870901e6) (w 0x2e4423784b50982 0x13bc07280ff0172 0x36c18080b111d6 0x4dc4598191054e)))) (q (q (q (w 0x23421e85fd03de 0xdd42058222805f 0x27b41ad80a306be 0x12dc25e86d30eba) (w 0x2e4438089f50fc2 0x3fc192846f19e2 0xbc5518b5d0fee 0x23ac27785b310f2)) (q (w 0x7bc45983010162 0x10f42fe88d90322 0x47462c402f811a 0x3ac1698aa30fee) (w 0xa9c01787a30c3a 0x64418088eb09de 0x22cc21e85fd011a 0x98442a402f83de))) (q (q (w 0x22cc21e88eb005e 0x1bfc171402f83de 0x228c459811111d6 0x2f4240848d10aa) (w 0x2f9c02b806d0382 0x2334142847307b6 0x2eea046c81f0ab2 0x1b5c38384a90556)) (q (w 0xe4c28c8d4115f2 0x13bc47540b18896 0xfa416f8bba81b7 0x21543f083671a22) (w 0x158c07f81110216 0x12a43e280d301b6 0x70401886c709a2 0x31e422580b11076))))) (q (q (q (q (w 0x12041d083ad1146 0x1764046813d079a 0x2f9c1c983db0886 0x1564466847308ae) (w 0x29d440f8285088e 0x1254448408d8f46 0x2c624588a3005e 0x1bfc33c408d811a)) (q (w 0x112c5dd40e5895a 0x8d463c82ad0c16 0xf6c28c8b2f17b2 0x39447540eb8886) (w 0x12543d1808d0efe 0xbc44880eb10aa 0x11cc40f8559119a 0x1234459408d850a))) (q (q (w 0xbc448808d01cb 0x41e2408a74811b 0x82a046c08d1146 0x3032075c0bd01d6) (w 0x1e8c24688b30dfe 0x228c0178891092a 0x23ac0758855020e 0x2c6c1a440eb811a)) (q (w 0x328429241078d8e 0x313402a413d871e 0x2c3268655028b 0x6463698bf0828f) (w 0x194c49d81030d0d 0x1a0c18786d30dee 0x7320f7c6010e8e 0x1be402e829104e2)))) (q (q (q (w 0x1944329893b0d62 0x278c56382570ef2 0x1b4c36089131286 0xca4199810d0206) (w 0x11643a3873d0e8a 0x82e1ab8601007a 0x2f54394828b04b5 0x434169837b0006)) (q (w 0xef40e8847c8447 0x163c111801b0e0e 0x112459281cb09ce 0xce40628aab129e) (w 0x8e41ab8adb0f8a 0x1f8407f88cd11b2 0x82a0e8c83b0212 0x17c40e881ef83de))) (q (q (w 0x23644518459021a 0x95c01e82d306f6 0x1d1c36989e30d82 0x1cf447f8913073a) (w 0x4340f741d18c02 0x7be169837b08b2 0xeb400b80150705 0x12d431286071572)) (q (w 0x16cc5648643030a 0x1aac39783eb04b6 0x75c00d86950d32 0x112459281cb17aa) (w 0x14340e883391556 0x244c56383250bfe 0x4342f882390e7a 0x95c169837b08b2))))))) (q (q (q (q (q (q (w 0x1b0456d86d313c6 0xf4300874706ae 0x82e2f5852f03de 0xa3c1dc80650ee9) (w 0x1cbc1f5825b18f6 0x1a5434c873b0d56 0x72c5ea81d70036 0x12cc5558449164a)) (q (w 0x3142f581d10672 0x1f6c41887bb102a 0x2b1c47f839d1132 0x3fc11c873d1226) (w 0x116408685f10212 0x278c12b82d306f6 0xd5c3608adb0da6 0x7bc01e86010e8e))) (q (q (w 0x17ac07541d18416 0x75e2fa802e81d7 0x81609d82050281 0x13a41ea8ac90b79) (w 0x247a105c4b909da 0x2ed203cc48900f2 0xcac5984223839e 0x250c16e820a847b)) (q (w 0xddc16a86d103a6 0x8d20e9c1110502 0x2a345d7424b83ce 0x96e14e839884af) (w 0xdc2130c35b0809 0xa1636486d11286 0xa4619b84c70e21 0x11e214ec35706e5)))) (q (q (q (w 0x17fc03c429f89d2 0x6c60d88bca80f3 0x15d216ec07f0cb5 0xeec41c42df80f2) (w 0x120416f407980f2 0x7c654407980f2 0x13c447e810b15d6 0x9461288a8085bf)) (q (w 0x222170cc690e79 0x8e4445408987ee 0x2b1c1af83ef0a26 0x250c3f480a304b2) (w 0x1cf43a286d31226 0x28e1ad8af30e8e 0x1e2111c3570445 0x3a458e42598bf6))) (q (q (w 0x1436c8aa085c7 0xc6e28c8b9e800b 0xcae53e846305a1 0xd2600485ef1109) (w 0x22121afc5f71181 0x1f4443a43758bfa 0x1f603e80aa8707 0x22421ccc6df074d)) (q (w 0x1be21d3c8a3005e 0x1c44643b980c2 0x13d415b43bb8012 0x124215bc10906c6) (w 0x11943c943bd8a0a 0x17bc44943db8f22 0x12402382ee87d3 0x10165a9807887ef))))) (q (q (q (q (w 0x1eca058c0b10f45 0x220a205c4bf098e 0xeac23e44598bde 0x11961f7817c88c7) (w 0x2252239c57d1131 0xd2444b44798752 0x12de3aa88548923 0xc5a25cc5fd00f1)) (q (w 0x15d6249856d8912 0x16f62498843196e 0x5562038c7f02a9 0xe9a2e3c49f0f21) (w 0x176624984890bee 0x1c9a305c0bd00f2 0x1e430582b30912 0x124c24f85bd017a))) (q (q (w 0x182e24c88b28b7b 0x2f7a309c0071129 0x24fc2a38cfb083a 0xe1a2a3c1e305f6) (w 0x9044fe8add024a 0x179407081e30362 0x283c1cf8bea8363 0xf5c0d88367054a)) (q (w 0x179454680e10b5e 0xa962d081c88363 0xe1c09280b913fa 0x6c462182151316) (w 0x127c24981e3151a 0x122426b8a650932 0xbec2a385e501c2 0x90413482a48363)))) (q (q (q (w 0x1d3c1d2821b0172 0x25d41da83c5001e 0x151c2f280e10362 0x127c24c848909ae) (w 0x3e0f182fb14ca 0x3a05cc5f51101 0x16f42b5400f8b7a 0x3c2ba800f10aa)) (q (w 0xa344e3802c801f 0x1b9c00283fa805b 0x12ec26288ff14c6 0x8cc36486cd050a) (w 0xfea002c4ef06f2 0x16f45b340e195d6 0x1c0eb41b18926 0x9064ee85c683af))) (q (q (w 0xa963d980070f69 0x22321cfc5fb112d 0x2de400383a58926 0x135e2de88bd15ca) (w 0x1e8a2a3c2b3073d 0xace3c985f70566 0xe9a12cc2f704b1 0x1e4050856b8926)) (q (w 0x82a2d0c2f705fa 0x17dc2d0461d840a 0x16f41cf82f700f2 0xacc0d882f700f2) (w 0x6c417b807905fa 0xdd412c81b08567 0x6c417b80790b7a 0x2b9212cc2b30906)))))) (q (q (q (q (q (w 0xd7a159c4690b7a 0x124c44b8885000e 0xd7e15985bd0bf6 0xc7440685f5103d) (w 0x14152431d8926 0xb2c4bb8325000b 0x1c42c8889054e 0xc941a2800486eb)) (q (w 0x1600388591112 0x16c329881915e5 0x8dc0d28b1f00be 0x145c0028b4f1486) (w 0xa2c2778375018e 0x222442c88930aba 0x25cc3208007110a 0x2b9424f82410a5e))) (q (q (w 0xd7c03c831d0926 0x3c2de82590566 0x1626b84990362 0x22ca007c5f3114d) (w 0x225400782418f5e 0x1424c85bd0912 0x3e2fa8646800b 0x2f5a12cc57510a9)) (q (w 0xe9a159c4d309c2 0x16f424984890a8e 0x181417e897300f2 0x25cc03c85f70362) (w 0x3cc56541b18362 0x3c1d342fd8f66 0x18dc2de84890926 0x2292002c0050362)))) (q (q (q (w 0x6c6506848903ae 0xc7615580e9059d 0x82c345835303a5 0x8f20e9c2d306f6) (w 0xa3c4a3420b869e 0xd3e2fa838c847b 0x5d4645850b0add 0xe9c18284b9000e)) (q (w 0xc161c68457069e 0x115c182831913b1 0x2fca182c489071a 0x184c44143539226) (w 0x1c2fa860a86bf 0x24aa1bac8951106 0x13d41aa4483893e 0x11dc0c9818886ab))) (q (q (w 0x138c2d584230842 0x129c22d8c270632 0x12ac23d818e8313 0x309c06c83190a06) (w 0x30442d5827908be 0xaa415c818d046a 0x1cc3b081891776 0x1fe41ab850d096a)) (q (w 0x1e7c1458b830f06 0xb4c18385190122 0x1e1c1a787a30c0a 0x163c00283050362) (w 0x28220c4c4831762 0xb045808c110782 0xd3c3d181890c4a 0x181418384831762))))) (q (q (q (q (w 0x626182800505a6 0x62430386091a49 0xc1c3fc84831762 0xc1400282d30c0a) (w 0x62628c834f0f46 0x27945d282c107f1 0x181418381890b0a 0x1e8c182800505a6)) (q (w 0x27820c4c519069e 0x6361a787a30a32 0x1e8c0c7c4890631 0x41a13cc393069e) (w 0x122438e83190896 0x14641f085af01b2 0x120c5d883050c6e 0x161c0c486191822))) (q (q (w 0xd3c3d18279174a 0x2dc402483cc81b3 0x16ac20e8419198e 0x63413c80d9184e) (w 0x14645d881890c6e 0x120c16987970f46 0x366002834f060a 0x362083c5a30ed9)) (q (w 0x137c3da40d9893e 0x3641a78b6c8313 0x127c0c740d98926 0x36624980d9031b) (w 0x1b2426188ff0acd 0xcd42bb8ad10af2 0x4445db820b03a6 0x7f459d418f80b6)))) (q (q (q (w 0x26a409d800b007e 0x1a0c35288ff0e6a 0x1c2438786d30d82 0x16c030818f0e2a) (w 0x444169837b00be 0x1c540e9400b8516 0x4fc0f48683066a 0x2dca005c20b0016)) (q (w 0x1bfc1e8403f8222 0x74e277890e831f 0x7a600b80150991 0x2fa20fec5f5074d) (w 0x1d9461e420b8b2e 0xddc141825c84f3 0x244c368835d0c66 0xb4c1bd86790d02))) (q (q (w 0x12641ba425d86ae 0x2202182c4930912 0x124c24483078f4e 0xc1406c80050362) (w 0xd76244889e866b 0xc6c04885a7195d 0x18dc57285191762 0x1e4003835d175a)) (q (w 0xe9a048c335060a 0x2442fa835d8912 0x2a048c33508ae 0x14bc2fa880d1112) (w 0x36408883050122 0xc143d38493000a 0x2602005c00501b2 0x143403c800b0c82)))))))) (q (q (q (q (q (q (q (w 0xc14048860f0b66 0x2c0c65983dc8017 0xcd6169837b14c2 0x22021e8c489101d) (w 0x17d41eec4930912 0x2cfc288400b8016 0x278c1a986c887f3 0xf445d8828b0b1e)) (q (w 0x115c1ae800715ca 0x1418280910016 0x1d4645817486a7 0xd5c039876f06a6) (w 0x1404886030362 0x115c1ae800700f2 0x5d618284890016 0x5d44c083530361))) (q (q (w 0x63c0d8417580f2 0x364002817507ba 0xcd44934175860a 0x9744bd84f309d6) (w 0x2ec42c783570516 0xf7457283d1097a 0xb4c1bd80a50082 0x2440ba80d9000a)) (q (w 0xf2464a4041860a 0x10c4313425d9916 0x15242a585dd17be 0x2b744c583b5035e) (w 0x32d447a831503ca 0x16cc24482a5068a 0xf7426084b50122 0x124c12e8175060a)))) (q (q (q (w 0x29402080790602 0x24418280d9000a 0x106249835c800b 0x2c02080050361) (w 0x2e2fe83dc800b 0x36409b82b10142 0x13840f44041800a 0x1042ec409189a6)) (q (w 0x23c46794005800a 0x260425c4041809e 0x3661808078814b 0x1a2c5f486d507f1) (w 0x1a443f4817f0622 0x1d7c14082870da6 0xd6c27a8b971706 0x132c03c41758b22))) (q (q (w 0x6c629183d482ff 0x28a0f2c5f100f1 0x17ac2d2425d89ea 0x17d433d4281901e) (w 0x120414042878bd6 0x3dc03c428188ae 0xc06523807881ef 0x207a155c2ab00f1)) (q (w 0x285c03c4287850e 0x23640048888860b 0x2fcc29b82e0866b 0x1804535873d1226) (w 0x7921a9c007110e 0x29b464b8b4d067a 0x11a411684790c76 0x13542a8888d0922))))) (q (q (q (q (w 0x11a444383530aaa 0x16e416a41e5800e 0x5dc2a5888d0396 0x2fcc23c83a10b1e) (w 0x27d43af839d1772 0xd5c16c86bf0d82 0x794003811108d2 0x180406e873c82ef)) (q (w 0x6bc03c40dd82ee 0x6be164807882ef 0x1e20f2c2cd00f1 0xb2c03c42c991e6) (w 0xb3617b80788597 0x1e2167c2cf00f1 0x3cc03c42d185a2 0x38e071807881e7))) (q (q (w 0x1e2074c0e900f1 0xb0c03c40ef81de 0x3e607c80788587 0x1e2162c2c500f1) (w 0x6d403c42d585fe 0x8461088078836b 0x1e216cc2f300f1 0xa9c03c42f385ea)) (q (w 0xae615c8078854f 0x1e215dc2bb00f1 0xaa403c42bd857a 0xbd619d80788553) (w 0x1e217bc33d00f1 0x6f403c41b7836e 0x6fe0df8078837b 0x70217fc2b10619)))) (q (q (q (w 0xac40e441c18562 0xb0616080788393 0x1e2163c2c700f1 0xd0c03c430d868a) (w 0xcf64c080788677 0x1e21a1ca2100f1 0x23dc03c43459486 0xd76512807886a7)) (q (w 0x1e21eac97300f1 0x270c03c4247848e 0x10865478078883b 0x1e2211ca8b00f1) (w 0x31403c443194fa 0x11de57e8078818b 0x1e2219c43300f1 0x6403c447b9602))) (q (q (w 0x120e3fa80788033 0x1e21a0c34100f1 0x30a403c44a7937a 0x12e643680788957) (w 0x1e225ec9d500f1 0x2d7403c44c99636 0x134e4aa80788997 0x1e2107c20f00f1)) (q (w 0x56c03c44d595f2 0x135e623807882b7 0x1e2191c32300f1 0x2a6c03c44eb952a) (w 0x142e64a80788a07 0x1e2291cb9b00f1 0x322c03c45379936 0x152e65a80788a8f)))))) (q (q (q (q (q (w 0x2822a8cd4100f1 0x9ac03c40a18562 0x37e06f807884d7 0x1e22aec6ef00f1) (w 0x82403c40ed81da 0x136626c80788413 0x1e2158c2b11a79 0x14e403c45678b3e)) (q (w 0x15be4b480788a73 0x1e22bacaa300f1 0x7b403c422b8456 0xb96172807883db) (w 0x1e21fec3fd00f1 0x2f403c404b8096 0x6860d08078817b 0x1e2195c32b00f1))) (q (q (w 0xe5403c431d863a 0xb8e1718078872b 0x1e217ec2fd00f1 0x1444340798636) (w 0x1644204431b911e 0x4ac092872a8813 0x134426e81e88aef 0x165e6608a7889a3)) (q (w 0x1f522cfc5fb0a0d 0x22622d0c7d3000e 0x11422d1c31b000e 0xbd416745a5998a) (w 0x3fc4d342f58552 0xb2617982c88b57 0x14dc57082430429 0x16be16c81b703c2)))) (q (q (q (w 0x13c094862b1ad1 0x131425d833302c2 0x23fc53180e08b73 0x2062070c6c90d9a) (w 0x1b9c0708373029e 0x131425d84ef0dca 0x193449d85168b7b 0xd4440c86a90316)) (q (w 0xdcc0a78407061e 0x13bc2de82850c56 0x17661f78b388b7b 0x18ac48987150ce2) (w 0x101c0a786790d06 0x182e06485168c07 0x3841fd860311d1 0x386305887511aa))) (q (q (w 0x180e4898cc50fc9 0x17e2309c80b17e9 0xfbc37340dd81ba 0xbe003802e8c33) (w 0x228a2c5c58b0441 0x626198832f0312 0x2202315c1b70a59 0x25bc24a86338bde)) (q (w 0x19162f5808c8c6b 0x17ac4594185830a 0x3f401f88448c8f 0x3f632286f8807f) (w 0x5c63c838502fd 0x10dc21f81a7002a 0x1ea403080fc834f 0xee440f40fd8f02))))) (q (q (q (q (w 0x3f426380b1011a 0x1b5c06380f70cde 0x61425a85f1034e 0x111c21384950726) (w 0x1b1c06386f881fb 0x15642f18061099e 0x1e4c4078b190ede 0x15ec00484730a4a)) (q (w 0x120424a839301fa 0x3f621b843f088e 0x3f45d2857b01d5 0x17c431540eb8726) (w 0x6161c9857b01fb 0x144c0c280db1145 0x12042f580eb084e 0x85c0888cee81b7))) (q (q (w 0x173c42a88a30f46 0x6dc31582d918ae 0x36c38a86c10be2 0x3ac1e584950726) (w 0x1b1a0d3c5eb0902 0x16bc171417182e2 0x1af43f0890910aa 0x1a0c2f88523018e)) (q (w 0x228c3d180db0e2a 0x17ac07584270726 0x6140d384950902 0x112c0bd40db81d6) (w 0x11e432340eb889a 0x36c0d3c481030b 0x12340d340db891a 0x12402382f0834f)))) (q (q (q (w 0x1440294217879a 0x15fc0de852c80a3 0x23416d8c0c80a7 0x1594277857b0bd6) (w 0xb6e24a857b034e 0xee6240857b049d 0x15ec24082db049d 0x142c11688cc849f)) (q (w 0xee42f587a30be2 0x12541c9857b049e 0xe4c07e824f834e 0x80c67b853c81fb) (w 0x1d1c39e86a5130a 0x22642ac81cf0c02 0xb8430042db901e 0x2332170c559039e))) (q (q (w 0x2052170c2e10bd6 0x159400482e1045a 0x69407e82db0012 0xe4c1278ba50a5a) (w 0x69c06d8481092a 0x93e24088a501fb 0x93c00480fd0b91 0x2114004846a81fb)) (q (w 0x27da07ec0fd0902 0x228c0468601171a 0x2362e484b50bd6 0x14ec100858f08e1) (w 0x15dc1b3839b0396 0x97435289850faa 0x156430087470e7a 0x6fc0fc889b101e))))))) (q (q (q (q (q (q (w 0x315c0048473034a 0x12e41c1808d0af6 0x125422b80fd017a 0x69c06d84930902) (w 0xe4c2f8805308c2 0x1460288216811b 0x16f210bc4010c61 0x1dfc3e2824f8b72)) (q (w 0x1e8c45188d9103e 0x55c2c785eb07f2 0x114042819d084a 0x7e4200850900ce) (w 0xe0c1a68367079a 0x15ec1c28051075e 0x1d042a8844d01d6 0x1b1c36b84b90a4a))) (q (q (w 0x124c24a845716fe 0x2340d380db091a 0x17c4153839300a6 0x142022c48101fa) (w 0x14c06d808586ce 0x17c407e82a70726 0x1f8433988ea81b7 0x1e8c45182e301b6)) (q (w 0x1142f88481092a 0x149416381b881b7 0x2341c9857b18ae 0x7e2022c0450be2) (w 0x2361a68367042e 0x11602285eb01b5 0x36e0288367045d 0xe4c02984571242)))) (q (q (q (w 0x124c24080451142 0x23a207ec9a10bca 0x123445881578f4e 0x120424988a110a6) (w 0x67622b80451242 0x248407e815710a5 0x228424688b108ae 0x3f62408493008a)) (q (w 0x21da10bc1571141 0x56e25c815b01d2 0x250c6628a550fbd 0x18440b687510956) (w 0xc74074832516fe 0x178c0bf860f10ee 0x1d444a1874882db 0x3e416783250c22))) (q (q (w 0x248410b885302da 0x14c24088a108ae 0x5fc29685730bca 0x124c02288b101fa) (w 0x26842f18393091a 0xe542eb808681fb 0x31c17a87c2810f 0x79c02782350762)) (q (w 0xd3409f80ff05e2 0x1b4c34189130c62 0x13bc28987150e12 0x14e440e892100c2) (w 0x21c0ce88e902da 0x10dc1e585cf0efa 0x15cc07e8427088e 0x268429685e50bc6))))) (q (q (q (q (w 0x228424688b108ae 0x14c2408493008a 0x14cc0ff40878726 0x244c3168289040e) (w 0x144c38a87090d4a 0x2f446581a509de 0x22c421384811142 0x111c3be8061091a)) (q (w 0x124c04381b7103a 0x23a422b80451242 0x136207ec493008a 0x276c3ef413f8952) (w 0x2340288877055e 0x228422b87091226 0x13943a4808d854e 0x248425a845b027e))) (q (q (w 0x228424688b108ae 0x4fe30784810926 0x22c424087491141 0x5b62468493008a) (w 0x184419b808d0f85 0x24840b6870b120a 0x3f4292857308ae 0x14c04381bf0902)) (q (w 0x124c02288b10726 0x36c43b408d891a 0x1f0c07b86c7089a 0x115c490808d098e) (w 0x4fc153848d1162 0x120445080fd0e82 0x14c04381bf0926 0x1752046c393008a)))) (q (q (q (w 0x36e12b82e91766 0x4fe249848d0ba1 0x8d41cd80bf18a5 0x176a05fc26d1766) (w 0xb0409f80bf0c7e 0x1254028887701b6 0x14c2468493008a 0x2f40df860f0726)) (q (w 0x3f4046851f054e 0x25f205fc087036e 0x18fc3ef85db04f6 0x147c05f836711d2) (w 0x228424680fd011a 0x183c1c980530902 0x14e0228493010e 0x14c42981571241))) (q (q (w 0x123445884811142 0x14e22b8493008a 0x21e36382c70c4d 0x1aa41a88c5506e5) (w 0x244c0a780e1080e 0x144438a87090da6 0x137c3e188e909de 0x178c40e8087096a)) (q (w 0x315c292862b0bba 0xe4c02988e70af6 0x22c446a84571242 0x124c02288a1091a) (w 0x34c4c640538902 0x13bc28887150cc2 0x137c0d287c311d2 0x115c490839318ae)))))) (q (q (q (q (q (w 0x114450848d1162 0x12d402984810926 0x14c249804505f2 0x2362fb8052810f) (w 0x180c1b9834d02dd 0xc436588530562 0x255c116862711de 0x23a42ee8b7f0d66)) (q (w 0x28429281951196 0xe4c04688e70af6 0x22c422b8921092a 0x124c02288a1091a) (w 0x69404380530902 0x315c04688e680a7 0xe4c0298493008a 0x4440e78b5a808b))) (q (q (w 0xbfc2ab82ed10a6 0x1ac024886b0ef6 0x23840098067008e 0xbe2029c7a100ae) (w 0x14c43b408789be 0x21c0738b7f01ea 0x12541c984811142 0x146446585e5008a)) (q (w 0x137426f89be80a7 0x7040fb886b01ce 0x26842928029049a 0x14e022839300a6) (w 0xe4c3158c150421 0x305423b4087808a 0x5343ef408d8a3e 0x16ec07f810b0956)))) (q (q (q (w 0x155c046852d034a 0x232c043881d0516 0x137426f89bf0a32 0x23841c980e70556) (w 0x15c24a87a1008a 0x14c07b84811142 0x214c04287de817f 0x16ec43b81110216)) (q (w 0x14b40d281bd0052 0x2074046828b0aae 0x179428c80871196 0xe4c26e84df137e) (w 0x12543d0804511c2 0x3dc24088a100ae 0x21605f83cb00a6 0x1df44658557156d))) (q (q (w 0x6942b9886b0a92 0x14942a880670092 0x2145bf822b1342 0x12341e288b1017e) (w 0x12543d088e10726 0x14e022805301ee 0xcbc56884551005 0x34c0a086810da2)) (q (w 0x1e8402987c300ae 0x21602288e1092a 0x214c19281110a85 0x56c147886b063a) (w 0x200c0358071036e 0x1e8402288e1103a 0x33ca043c057092a 0x250c027809f02be))))) (q (q (q (q (w 0x1b3c3688a630cd6 0x13e217828b0d9a 0x5840ae830919e5 0x19ac04f408d885e) (w 0x504020867f02c6 0x10bc0278455011a 0x5440a3404f8516 0x1a8c0878943011b)) (q (w 0x105c10385bb01a2 0x69405e88cb0aae 0x115c2b7831d0616 0x7dc3d088d510ea) (w 0x23204fc0b30516 0x250c18781410316 0x2b4436686d114c6 0x21dc059809f064a))) (q (q (w 0x13c3be806d00ce 0x235443a8457010e 0x1e8402987c300ae 0x21402288e1092a) (w 0x14e0d188e8809f 0x13c042c4811141 0x3240a3404f8d5e 0xc94576881c810f)) (q (w 0x2ee416581b70e02 0x2362f3845d0342 0x13a436887150399 0x158c3e186810d06) (w 0x1b1c06380f70276 0x21d40888659011a 0x228402288e111aa 0x1e8424688b10902)))) (q (q (q (w 0xa9c676408d892a 0xed4465808d10a6 0x361d08013001a 0x13245bf844d0455) (w 0x1141c9800d09aa 0x10740f58aae801b 0x26fc0f485730ae2 0xf3409e8525084e)) (q (w 0x1b3c39a804f0726 0xc9402288e115a2 0xb2c0db8877103a 0x112c22e81a10096) (w 0x342f385e3089a 0x12e0a881448027 0x3fc088842110a5 0x31c192841d134e))) (q (q (w 0x80419486b8811b 0x1a940a78ad10276 0x17c39c86d30d06 0x6942b984170b8a) (w 0x239c046832b06d6 0x21d414585570522 0x31c45888e111aa 0x2702046c0f70f86)) (q (w 0xe4c315854707ea 0x277c47440bf808a 0x232c05e80c990a6 0x2fc40e828b011a) (w 0x4c36383cd084e 0x1e8402288e10726 0x1234458804f092a 0x3600684811142))))))))) (q (q (q (q (q (q (q (q (w 0xb2c1928d150465 0x3425a80c9054e 0x22c402288e10516 0x2140068461091a) (w 0x151c1ff89c08027 0x34009881d0c56 0x3602780450726 0x3054009c461059d)) (q (w 0x187c009408d87fe 0x26842f2808d0027 0x1141c981b70c56 0x3dc2cc87c2811b) (w 0x4c4738c15059e 0x207425a804511c2 0x4e1ff8573011a 0x1704132869703b1))) (q (q (w 0x155c49d84ad03fe 0x1a943368735013a 0xa3401680410d06 0x1df438a870f00c2) (w 0xf3421384390a2a 0xb643a8039075e 0x10e43be8061013d 0x12543d0808d103a)) (q (w 0x114470848d1162 0x16c02f871e8083 0x2ac13d809f1456 0x232c2ab8ab70efa) (w 0xe841d6841f053e 0x8ac0598041079a 0x22843e18251005a 0x1634240873709be)))) (q (q (q (w 0x6fc0de82c10a3e 0x23841c98013034a 0x12543d08875008a 0x12d4006804f11aa) (w 0x23440e848d1162 0x2682009c3ff0ae6 0x188a016c5e50572 0x244c02940418c86)) (q (w 0x12d421385150e12 0x14e47088b11196 0xd343648c6511d1 0xefc3e180511352) (w 0x16e46588e109a2 0xabc47483cf0fbd 0x16c20783af062a 0xe8432e88530516))) (q (q (w 0x1044738053079a 0x232c24085571142 0x177428c81bf0582 0xb400985250a5a) (w 0x1e8402288e10726 0x22c4006804f092a 0x4e046881d091a 0x21d44298111057d)) (q (w 0x89a016c7a111aa 0x17842ca856909f2 0xca41b585730b7e 0x53c568815111ce) (w 0x1b4438a89a906ee 0x1a0434188ff0e6a 0x235443a86790cfe 0x238414585570a1a))))) (q (q (q (q (w 0x6b41948c6e8083 0x1b44351814f15a2 0x12a029c28b0aae 0x194c34980531286) (w 0x4ec102810507f6 0xb6440e8041061e 0xe4465802d05a6 0xb0c3e1887717ce)) (q (w 0x3dc07c80e9058a 0x235443a851d018e 0x228424a87a1001a 0x11447080130902) (w 0x1a7c1fd8144805b 0x12e0a8830f020a 0x54402580870275 0x142025c30f0316))) (q (q (w 0x15c443b8051884e 0xdac1678573037e 0x2b44473834d064a 0x1b4c39a89a906ee) (w 0x14341c987150e1e 0xb4363844d0bce 0x114470828b0026 0x104368811280a7)) (q (w 0xb4c029804b0d02 0x1e8443a84570616 0x228400688d5092a 0x232c2ab80130902) (w 0x10640e804511c2 0x3fc6628ccb08dd 0x6fc10081cb0736 0xd3419282cf034a)))) (q (q (q (w 0xc2c145837715a2 0x23fc40e88cb0aae 0x1b4433f86a10cf2 0x16943ef404b8d02) (w 0x142029c4e709e2 0x1c241bb8513069a 0x11bc38088ff0da6 0xe4c50c877d00a6)) (q (w 0x1f0c025828b0616 0x3424088a10082 0x238440e84950f42 0x6fc43b81bd008a) (w 0x1b1c22685e7059e 0x92a028c013005a 0x1f7c1b382f114de 0x21dc02880ff0216))) (q (q (w 0x177c16781bf037a 0x179c3e1830b089a 0x228401686c70082 0x343d080130902) (w 0x2bac0a34051892a 0xfac30e850f16a2 0x1cd44a185710af2 0x15cc60a88ff138a)) (q (w 0x1b2436686cf0da2 0xc34568852b11ce 0xa2c02883250582 0x1043e1804b0316) (w 0x21d422b88cb0aae 0x12543d0800d11aa 0x11447084811142 0x1b1c2f3839316fe)))))) (q (q (q (q (q (w 0x3640e8013005a 0xf3409e841901d5 0xe4c11583b518b6 0x2682020c44d008a) (w 0x2dfc020800d036e 0x13c1c9802d0d8e 0xbe4006c6af0026 0xb627c82de8027)) (q (w 0x10627683a31369 0x13407581710c49 0x25c1b483af095e 0x190c6898c81193e) (w 0x1abc286804f008a 0x1f7c0f0801309be 0x3fc088810b10a6 0x12e23484950f42))) (q (q (w 0xe8438a886700c5 0x12c00f85630d06 0x1e8400680d7009e 0x39c43b86af092a) (w 0x7e00d801309be 0x12e02f81a9082d 0x35c00f881d0aae 0x284465804511c2)) (q (w 0x12543d08013001a 0x144c21383d2803f 0x19e434188ff0e2a 0xdca028c6af009e) (w 0x1294344814b0626 0x1b2c0b2816900aa 0x1adc4ab868d1286 0x8400e832f056a)))) (q (q (q (w 0x21d40288bbf0282 0x1f0c06b800111aa 0x3435787a1003e 0x345424a804511c2) (w 0x19e2000c0850d5e 0x2284357813b0de6 0x3fc24a87a10902 0x1d745b5817c803b)) (q (w 0x2e4438489f507de 0x13bc2c88ba308de 0x34c474801f8cb2 0x21d422b80ff003a) (w 0x2384357860f11aa 0x3405088cb008a 0x228424a87a10026 0x11443be401d8902))) (q (q (w 0x320450888530452 0x23a432184ef045a 0x11447086af0a1a 0x120445080a11196) (w 0x7424a87a1001a 0x7600984df0e12 0x1f7c085817511d1 0x1abc46a8875003a)) (q (w 0x284465804511c2 0x3424088a10026 0x12c200ec4950f42 0x5045688455021e) (w 0x1f0c069832f0276 0x40068875003a 0x120445084950f42 0x19e4364804511c2))))) (q (q (q (q (w 0x228437986ae803b 0x1b42028c01d0902 0x16440e38b6b09ee 0x194c47484ef00a7) (w 0x14408781050d3e 0x235443a801d1226 0x11447086af0002 0x120445080a11196)) (q (w 0x12543d08013001a 0x235402988e8803b 0x1954489804511c2 0x21d40008aeb0ca6) (w 0x28446588ff0306 0x742738013001a 0x1e8435784811142 0x128c0f44051892a))) (q (q (w 0x115c0ac8c8302fa 0x152029c60f008a 0x1f0c069813b0d3e 0x21d4031841b00a6) (w 0x34000804f11aa 0xfbc28886790026 0x10a42138a110efa 0x1e8402887090a26)) (q (w 0x139c24088a1092a 0x1abc02288e1003a 0x4e599890a8003 0x7614084931039) (w 0x18dc35a404f84de 0x14e2158b5880a3 0x177c303874108c5 0x2fbc14e405b8bba)))) (q (q (q (w 0xa1c00383d080c7 0x74406804f103a 0x13e004885e803b 0xa7a042c6070c4d) (w 0x1fcc40040878976 0x276234896e811b 0x27e08483631205 0x2861b7865302a9)) (q (w 0x1e42055c36505d1 0x2418c40bf8bde 0x33d2064c4690aca 0x72068c13103ce) (w 0x1c45240db8a6e 0x17bc42140e79126 0x3d62fc888e81d7 0x1e3b680070edd))) (q (q (w 0x16842bb836705d5 0xf5431c835f1706 0xa9c1a18305037a 0x2eb444f80e70b22) (w 0x17fc00285a3059a 0x108406a85aa81fb 0xc94186841d054a 0x2eb444f828b01fa)) (q (w 0x8c206ac881059a 0x26421240fd86ae 0xf041e384e70b52 0x98439181c30b42) (w 0x12d43038235071e 0x14453c8b4d0b2e 0x6f407e889f0c6e 0x17fc00285a3034a))))))) (q (q (q (q (q (q (w 0x188a028c1f706ae 0x15ec31b85270bba 0x3f65728a410133 0x1444c85ad113d) (w 0x35c02f84cc8213 0x73c07e88a481af 0x18dc00583d5108a 0x14207ec0051132)) (q (w 0x2b9402288a51482 0x21140e78499112a 0x226431b800b07aa 0xcf2028c0fd000a) (w 0x3f6028801d0c6e 0x72401880350f09 0x6244af8625076e 0x3f431b8005064a))) (q (q (w 0x44e1cf80fc8063 0x44c122869d09fd 0x14400e86370227 0x1b2c14e88a48263) (w 0x137c30b82b512ae 0x69407e80310262 0x14400e8bd3108a 0x315a018c5ff12de)) (q (w 0xcf4018839f08be 0x44c028801d0c6e 0xc6028801d0c6e 0x7431b80a51101) (w 0x138a018c03100a2 0x352028c3d707c2 0x2b9424983dd0bfa 0x17fc4b78793003a)))) (q (q (q (w 0x211408488a4814b 0x296018801d014a 0xc142bb40d5867a 0xd6c42287d50602) (w 0xe2a07ec34d06ae 0x120c1808315024a 0x1a5c36f84088213 0x60412f841303aa)) (q (w 0x1a4438c82ed01fe 0x1d7c3ac81cb0086 0x10045cb85b7186e 0x153c08483670faa) (w 0xc14265889702ee 0x211429b82a7068a 0x1444c889f03ee 0x3f42ff896f01b2))) (q (q (w 0x184c44f4043914a 0x229407e80051132 0x29431c88950086 0x1dba089c0d50062) (w 0x1c6409a8801086a 0x105444041318da6 0x30bc03283150ade 0x9ec3b781cb0742)) (q (w 0x278c09a853b1002 0x1d7436987191286 0x217444d875f0eb2 0x18bc44f854f0b22) (w 0xf2429440658b22 0x3640db85470862 0x3f406c8064826b 0x19644f80051132))))) (q (q (q (q (w 0x1d7c3ac81dd0261 0x6d4155890b033e 0x19406f82d10596 0x3fc01f8135112e) (w 0x3f402182d30226 0x25bc3c980051132 0x2294018889f0bfe 0x18e444a80a501b2)) (q (w 0xd5c009403f81aa 0x2bc04480a68027 0x2a44099876f008e 0x3041a6824304ea) (w 0x17a417484010336 0x21140ed84210aee 0x6dc15d851b0026 0x36445280051132))) (q (q (w 0xc9444a85ff12de 0xd742af88448087 0x19600288990b22 0xe2a021c1b50085) (w 0x10840558367008e 0xaf406c81db0212 0x140098898808f 0x227c452803f064a)) (q (w 0x9c05540138062 0x4c42281db008e 0xc340218065057a 0xc9430a833b083a) (w 0x36406a8639007e 0xc444f85ff12de 0x2e00588a5014a 0x2c009c6331141)))) (q (q (q (w 0x2c450850d034e 0xc610e801c804f 0x79201fc1b70039 0x135a021c0e30556) (w 0x171c44740478246 0x1a6034801c80cb 0xd2a044c2190039 0x1444c40a587e2)) (q (w 0x1df42f7876c814f 0x3062f580b08157 0x28e27a80a30c01 0x3564228009062d) (w 0x1bb206fc4df0565 0x2428040fd8786 0x1c1c1ec83df07ca 0xbc19a41098806))) (q (q (w 0x4c600b817a8227 0x63200cc01905f9 0x11cc2d141338926 0x4f60c98544826b) (w 0xba09fc6370b2d 0xcc4076414596c2 0x51e2ac822281db 0x720aac42f0479)) (q (w 0xa6c00e41578532 0x5760bb801c82b7 0x720afc2fb0039 0xa4c00e4161852a) (w 0x1d603a801c82c7 0x7203bc0770039 0x1ac00e406f80de 0x5960da801c80d7)))))) (q (q (q (q (q (w 0x720b4c2d90039 0x77400e416d83b6 0x5c60ef801c82df 0x720bac1e30039) (w 0x1c400e41778366 0x5ee0f0801c80e3 0x720bec2d50039 0x85400e40d981b2)) (q (w 0x606109801c82ff 0x7ca00ec21b0039 0x7dc0e2418383ee 0x6360fb81c08313) (w 0x3f200fc02f003d 0xe041c389390212 0x17d407ec707062a 0xa9c17982088213))) (q (q (w 0x21dc0848410832b 0x3f607e85eb0213 0x2b9c0cec3c108f9 0xe5c093852d071e) (w 0x243c841278a5a 0x17941f1419f8f46 0x3fc17782ed069a 0x244c47f81751746)) (q (w 0x3bc0b282d082eb 0x6860eb888281df 0x68e01881f50111 0xc20d0c4970341) (w 0x474084415b82b6 0xfc25e41218242 0x22c42348184834f 0x31d416b41858342)))) (q (q (q (w 0x90c0bf41a18506 0x6a405441ad85d2 0x206418140a980be 0x1b2c05041b38516) (w 0x303c35b89570d02 0x155c05486530366 0x11413f40a18516 0x6ce01a818c8153)) (q (w 0x3f20dac03f0a59 0x4600b80150022 0x5dc03f815704a5 0x161c0bb8526802b) (w 0x1fe0ae8342802f 0x38e08e80e30ae9 0x1fe0b4833b00fd 0x5208ec1851129))) (q (q (w 0xe5c01b40158b0e 0x55e0ae815a806f 0x6020adc1610061 0x1e520aec2e70486) (w 0xaa40d7411d823a 0x5840b8801c82ef 0xc544b5812c8303 0x3cc54f82ce825b)) (q (w 0x6de17283fc830b 0x28f20e0c2a91435 0x70e18681bd0b0e 0xde0df806d006d) (w 0xf9a036c1230591 0xb4c1bd8653019a 0x48e0dc8bf8819b 0x14140b580ad0021))))) (q (q (q (q (w 0xda40498391030e 0x64c097833f068e 0x14146b240938966 0x4bc21d809505ba) (w 0x13cc10540ad8326 0x223c00084a082d7 0x17f457840018bfa 0x17f423483dc830f)) (q (w 0xab41754187830e 0x4220dcc367046a 0x4f40418179029a 0x64c3f685810102) (w 0x42040c4470966 0x20e2bd84431ac2 0x17745fc81b30a49 0x42631b857b048a))) (q (q (w 0x27a200ac3470029 0x5b40dc413d8eae 0x5e08c82ef002e 0x2b4040cb410101) (w 0x17ec1a540938126 0x22fc2bd8d60815b 0x13bc1d1808c8233 0x1042148962829b)) (q (w 0x5e61b48bda8083 0x34320d9c05d0ca5 0x194c35488190b3a 0x16602c805d0c9a) (w 0x50402a802111a5 0x255c33c8709056a 0xcbc09e8cd9109e 0x13bc222810501a6)))) (q (q (q (w 0x61c005831e8043 0x6a406b40558002 0x34e017892080bb 0x221c44488590041) (w 0x14249888d1126 0xbc1c68001005e 0xbc1d240218002 0x17dc010805481af)) (q (w 0x4f60eb849c8043 0x284298804b0ca5 0x155c0e98517021e 0x4f4000404b89de) (w 0x8601081870f6a 0x40c382411129 0x2010c0210bee 0x8601080a18932))) (q (q (w 0x54a005c00b1145 0xc9c298868300b2 0x28440aa8715065a 0x4f621c801080b3) (w 0x2b20a9c4930001 0xd4456885e1065a 0x1b24398842b06b2 0x13bc3c786bb12f6)) (q (w 0x2b62ab828b0b22 0x7c4564875f0175 0x43c0258139041a 0x155c27785910d76) (w 0x33641bf404b8516 0xa2c277895d0096 0x8b4073404b8aae 0x4e623285108177)))))))) (q (q (q (q (q (q (w 0x840ac801f01cd 0x1409a88591112 0x4005802f1122 0x541b3401f830e) (w 0x164283876d002e 0x57c07384ef0bf6 0x43c08583170fa6 0x7c07f8111020a)) (q (w 0x224400281350042 0x54c44188591112 0x61c000800b005e 0x5c05680e6802f) (w 0x224400281351106 0x4005802f02a6 0x12c073401f830e 0x1409a8017003e))) (q (q (w 0xbc0a988831122 0x5e0c380010016 0x224400b849f0631 0x4005802f02a6) (w 0x35c0054017830e 0x12640008017030e 0x1ac07e40178002 0x17dc00b401f80e2)) (q (w 0x2c22b80b8802f 0x12e0af86048043 0xe74441804509f5 0x5c60986bf13ea) (w 0x11451d405980aa 0x1640a9889280e3 0x16412c800080b3 0x402580a10bee)))) (q (q (q (w 0x1660eb80548097 0x61c2b5404b8096 0x400b804b0c6e 0xc5c25b404b8bee) (w 0x8cc25a81088143 0x224440c8b2d046e 0x54c00088890bee 0x12c27780170bfa)) (q (w 0x194c59a835100aa 0x94065885900ba 0x400285fd110e 0x15402584ef02a6) (w 0xe5c1db818c80bb 0x174192813f0132 0x142fb88911786 0x5c2d985fd02a6))) (q (q (w 0x22442cf80010096 0x54c0c385fd0bee 0x54c30d80008097 0x602a81d70096) (w 0x5c00080711125 0x17c402c892100b2 0xe00186848003 0x233200bc2390db9)) (q (w 0xea4459404b88e6 0x16606a885480ab 0x1a0c09d803b0df1 0x2c8a01dc6010e8e) (w 0x110409e405d86ce 0x20e045808280e3 0x178c00883ab0779 0x226a04ccbf91296))))) (q (q (q (q (w 0x4140d940ad8226 0x2e609d81410076 0x67a054c0a906c1 0x14cc5f940cb805e) (w 0x35e083884281ab 0xbac30481e706d9 0x416566862705da 0x41e000830d17c5)) (q (w 0x702084c4811145 0x742085c2350002 0x238a087c3571216 0x2a4022860110de) (w 0x1e9c02c80bd0096 0x11a424a87a309de 0x39447580010212 0x2424087928153))) (q (q (w 0xb5a072c4950152 0x1b24480891301aa 0x43c3e040d5853a 0x17fc2868643041e) (w 0x180439e89130136 0x1dda084c0010012 0x7bc084410f8ef2 0x227c2aa80ad114a)) (q (w 0x2fb424688950012 0x39401f851d008a 0x405480090902 0xa9c01f81ac815b) (w 0x5b400080db02d2 0x2b402c80db083a 0x2b600080a90902 0x178421580170695)))) (q (q (q (w 0x112460b84070c42 0x244c3a386d30516 0x18043a187350e7a 0x285444f40e58b22) (w 0x18043a386d30012 0x2b4022889f0ac2 0x42605480090902 0x147405e80e50095)) (q (w 0x2b4022889f0ac2 0x405480090902 0x1140848058808b 0x2445240458902) (w 0x11624080a9008a 0x120402280271129 0x9e00680a90012 0x235407080870dcd))) (q (q (w 0x9a022c4ef10ea 0x2d32013c4930002 0x1812025c00105ee 0x1e4a043c00101b2) (w 0xbd411a40a98c6a 0x342f58026815b 0x90c1fb400d8002 0x5ec0b4817f0112)) (q (w 0x124c00640278002 0x2fe05f87a0801b 0x396000800d02fa 0x42607e806f0345) (w 0x5bc20e81770469 0x1a40188089048e 0x5c420e40318002 0x42403780ef0112)))))) (q (q (q (q (w 0x4021803101fa 0x2fc24580a88063 0x2d0c11a406f801a 0x2fe25a82608113) (w 0x1072077c00d04ed 0x424218806902b6 0xfc0218c4517f2 0x340728a770002)) (q (w 0x267408a857c8087 0x2bca034c3570c02 0x13bc03489b903f6 0x11a42f583a706ae) (w 0x1a600680eb001a 0x10c03480e714ed 0x10e037800d08d2 0x11a40068031074d))) (q (q (w 0x17ac000817d007e 0xeec2b081168063 0x11a400685eb074e 0xc407583e909de) (w 0x1bc28680430c86 0x14d403780c9001a 0xf2018c06f001a 0x224c1ab832501aa)) (q (w 0x240c07f819c807b 0x31c25a872309ce 0x178c01e82cf0c4e 0x6d444385dd0bca) (w 0x224448d8c4517f2 0x220444985eb06ae 0xfc2d9800d0a3a 0x3407585ef0002)))) (q (q (q (w 0x1e9c449403d8062 0x522021c0eb0bde 0x111c12d806780ce 0x4a4612876d012e) (w 0x6bc0638019037a 0x189c56686090ace 0x340ac830d0c52 0x21400840698002)) (q (w 0x1504110844308f6 0x7bc2ac88870116 0xd5c44480690f66 0x14742f5891b1122) (w 0x224c15b87d30b66 0x35a034c001001a 0x1d1c1d086d3154e 0x51c30081430b1e))) (q (q (w 0x1f4c04588870ab2 0x12d439184e7056e 0xf43fd888100d2 0x3444983570086) (w 0x42037c031026e 0x88422185a70216 0x1564443851900f2 0x1bc06f87b303de)) (q (w 0x22242f5889100d2 0xf43fd88811126 0xc409b800d0086 0x3407585ef0002) (w 0x7b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(1,10441154413533260341252),(2,2040039),(3,1139528367697166352),(4,139102516093015),(5,136903559970902),(6,1876181),(7,15302557821),(8,14631420108),(9,136353804877910),(10,9335083920729994043432),(11,13577312605488242204717),(12,671110017394835484),(14,828759099600601128),(15,9799016488),(16,136903559659605),(18,3800452665380647936007),(19,851280945893924904),(21,66800826099900788803485832),(22,6937277362911205783907758458003481),(23,8322211925),(24,1117018613883871256),(27,8449315932274064138292),(29,544992731194359815),(30,9150670553976430076001),(31,125905154768936),(32,4169428084752600719439),(33,7822239208911995068441),(34,337581211914133380397986384162137179398169),(35,968374536943902772),(37,1153060609002873019),(38,1130507972356915350),(39,139103522725975),(40,1008927826794635420),(41,1002769819385372382696137433154),(42,1008874494372872279),(44,963870384137904182),(45,76473819441643716672675990),(46,7932924208294994952351),(49,314466089565865014876189204505),(50,116556286296088),(51,62870636581021727692275847),(53,9195020328),(54,968378385771470900),(56,14631444625),(57,508960090381336593),(58,9731907624),(59,10268778536),(61,6490650879657268016648745268994077),(62,62870636581019528467644549),(63,1139511322648936488),(64,42041866001031756394110938539195768952),(65,76473450461726245737955485),(67,17181909032),(68,9335115471767989502124),(70,4685981958111746572358),(72,1139542661952815261),(73,5132063720829071721854260944707704),(76,626470506108624889194256564383),(77,876630),(78,14429659256),(79,571987391326396436),(80,117661972742198),(81,38387859362269055624429599),(82,37480722248666069948809260),(83,136903559790678),(84,14362001432),(85,136353670103056),(86,6420241646957322469428),(88,16912449560),(90,479170744320658579344101550848992109469725),(92,8215069172474769692611897544835089),(93,626462345231635213106425552921),(94,127008962437172),(95,121504558489631),(96,16912424984),(97,1139534965237276850),(98,968361341596360756),(100,83571004596248),(101,684615321202122776),(102,122414069795498687861932036),(103,262463237855234218180017823750),(104,7932924208295196221575),(105,68177774698520),(108,136901613223976),(109,1031427681042202664),(110,64077754457553457790771225),(112,8052730667180552387098780100698137),(113,828762947018973236),(115,139102583947390),(116,117107988783156),(117,116560447348790),(118,6789203543979815764029),(119,136354810798200),(120,1085493967792218277),(121,86321663090740),(122,138555109834836),(123,117108525670452),(124,117107988668468),(126,9798992004),(128,119996218156275477900419097),(130,5132034003920272200087673716785287),(131,1139548160517644445),(135,122113314269304002955296797),(140,626472622171535561318816743524),(141,212945636025492529259076435972),(142,123159664394264),(144,824242854582845560),(145,76473450484244244210352292),(147,614089594558483054609860649080),(148,279245718563225617),(150,72543740499635856800366724),(152,119860929085644),(153,16980582424),(154,1139537163924963430),(156,58488547095799759462919609156178034716),(162,1585320401457307733),(166,38387564200851428122222671),(167,175924880678941),(168,1585329197751574557),(171,8892159400976323084328),(174,472950223541218124266982146088),(176,132503030849576),(177,97318524297256),(178,90718635196456),(179,29319587378408007435190284),(180,101717106917416),(181,4685981954811802279998),(182,100617059360808),(184,127005338427432),(185,572004984653340697),(186,1022608294705032899583736995880),(188,68009715129624356646543510),(189,100616522227752),(190,101715093651496),(192,8892371076208741384232),(193,1035923583015108649),(194,66497856856305024539598900),(196,1026915284114505769),(197,1261055727171215367),(199,4685909894469454848025),(200,238048428498961),(202,959370087005102132),(203,279245718563242001),(208,122112945239815046927032358),(211,8449437548705657290792),(213,990909030104408212),(214,57128534202866953104949288),(215,846777896962129972),(216,17614096571487847502513097820594167829),(219,594280436796959989838715428916),(220,6789226073525979439254),(221,1585320401255981085),(222,125905692565556),(223,125905155432500),(225,76473007492139706985095220),(233,4685909891716514758676),(235,712789),(242,828760198978109492),(246,9335083923479846879284),(247,314473343895708103674589061145),(252,1032276),(254,138552828133461),(260,7859159753297231028276),(263,1153060607123234868),(271,76472675441731484377055377),(274,7637744768021773295752),(278,4685936918815998140441),(281,436900847075950640),(282,12483674284),(291,9445872477611964604468),(292,1139534415615606868),(295,21103644608692004916113417892131971089),(301,132503634845841),(302,13909417047010304344095),(304,69825498677279),(305,4686017992406524682281),(309,9445872497402972569652),(312,14093884491595690663998),(315,136353669947512),(316,479136350120297424051801881389138249302020),(322,176480139878479),(336,1002816059063748984961352482820),(337,1589821251701121029),(339,12282388532),(340,12550823988),(347,572010482681241625),(352,103916265316404),(358,136901614297140),(359,846774597487591476),(360,846777896022474804),(377,101717107744820),(384,1121500773102043188),(387,64685353340880398324260889),(390,139100905775156),(396,1139528367697231896),(397,116556286443604),(400,1139547059529613432),(401,1031424930250530868),(412,307041168527758110209454997532),(413,139100905906228),(416,8449437548707335872564),(417,846777897297674292),(420,1139536058171293783),(423,16711131160),(425,6789226065278165745716),(426,572010485164466207),(435,105015642783903),(437,76473708756679523212951740),(440,1860180168674123855),(442,1121519466880598112),(445,1491011),(446,32040223973969267557703684),(452,3579091736498549604381),(458,990909030103818292),(460,1824005133320118278),(467,138552828133500),(469,119861197504711),(477,1139542655241158743),(490,140754199961652),(493,963886878691368984),(500,14228111481),(503,193520556818509),(508,4685968444013859799102),(509,983009019209995691254937231378),(514,77380587633869974691758132),(515,175930383654953),(517,954848891298914397),(518,1720444883556900943),(526,139100905914420),(528,828762948495392820),(529,8449437545956878884916),(537,77380587498732847335899188),(542,16643711061),(548,210015244632123),(551,824242854582845526),(553,3837107434709196111889),(556,123159530381408),(570,436900847075967036),(584,1139536064412590180),(595,8449437545957482864692),(601,1139531116677685405),(617,9335137994716411568180),(619,824254949345116212),(621,138555109081173),(629,76473819184913245789143092),(641,1139511321576022068),(643,1139536064413335652),(672,127008962699430),(677,1139511871331786804),(678,1031437027898433672),(685,572019281995743273),(686,9445872508950931685428),(691,9482766002593492795444),(694,1139547609150963766),(695,959370087072161844),(708,131404123218092),(709,1080990919531618510),(713,76473450353609064999690376),(728,131407076245678),(730,572010485164728342),(734,21103644608692004916113428338297774105),(737,7896161296493316399129),(739,136903425425432),(745,954846144130785364),(748,520009945263137000742454331033440418644012),(752,111225861386506744732450857),(764,138552693170260),(773,423386195674996755),(774,131407076188334),(780,980554900497293909560847351874),(781,136903425523796),(815,2793793),(818,19948751844240868136501252),(824,1585336894333083677),(825,69824827088921),(832,3514649),(833,3547417),(835,544992731194376212),(839,572014334193623119),(850,3547433),(851,277330608654923736974124138512),(852,1783483730447679532),(854,1819512527466643500),(864,3547447),(865,136354743648341),(873,3547457),(875,990912328840544404),(882,14942340130748496445506),(883,14610298737421724516418),(891,14906410421715883859997),(892,544992731194359816),(909,3416405),(913,572010485298987070),(922,3481969),(937,210015244443679),(938,116560447381558),(946,1585329197751640141),(947,69824827326495),(956,1819512527667970077),(962,1130524467044843668),(966,548888),(979,572010484828921881),(983,1139547609955565655),(984,4422080338314117699579800034803847),(1021,1116994424628510761),(1025,1116968032187777040),(1063,1860056472676524126),(1071,15302557817),(1149,3468379737509561810952),(1152,3383607),(1158,138553766936697),(1161,3383679),(1165,8744711522236567945300),(1168,8053751832),(1174,175925887311889),(1176,572017632325910620),(1177,4685981958111478136912),(1179,111225640025578959729721392),(1185,3514721),(1213,572017632124321840),(1214,69824827228191),(1217,16913301625),(1218,3383655),(1219,1139543212849668321),(1220,14610298719827592069161),(1225,572019281995743280),(1228,123159530414176),(1231,2629929),(1238,3449175),(1241,175930383663135),(1265,175930383720496),(1275,1585336894333091927),(1288,1585329197751713809),(1308,314470321470415540720478142508),(1316,1139536614974136484),(1317,3579051193653321211926),(1321,14508622639546173006970888),(1327,89464348038143194538647559),(1328,1261038134985170951),(1329,3449113),(1334,1139543212245655728),(1339,16913170553),(1341,8855473099851636269140),(1347,614081130122138649675026276472),(1362,1116971880478548009),(1363,8781650092015765151889),(1364,954848893111279751),(1370,1720444882482872351),(1371,279807093712985176152765308945),(1376,3579051193653321211912),(1379,1720444883154198590),(1382,1139540462862303411),(1384,175929444237353),(1385,136354744402004),(1388,572010485097603134),(1389,1396149973036507155),(1394,1867862),(1395,9150589481488032718968),(1403,136354743689336),(1409,1261054627659587589),(1413,1085498367919128721),(1417,207993875794555024665588318212),(1425,7932955736241568268447),(1429,76471568700152851159310493),(1430,1819512527466668073),(1435,572008833883791389),(1444,1117025213370474616),(1445,9335178533710396661980),(1446,9445872508951535780027),(1467,125358553669732),(1471,1022438075987951764),(1473,572017632325533727),(1474,1445715960505622566),(1480,436900847076171798),(1484,34156213156237184021954608),(1494,139104932995256),(1504,12544222866020157857817),(1505,9482747966750479745108),(1516,132506655146191),(1531,1080994217999245484),(1532,1139543212245663908),(1540,1153060607593439420),(1554,9335115471767049961629),(1562,1085498366040055973),(1579,1139543212245418148),(1589,5132068671078403787905528015323292),(1592,119688342114800850189107244),(1601,1139536613564719249),(1634,9150409306713055330424),(1636,9150287705672744869909),(1675,4169459613798484394001),(1712,1139540462795194525),(1713,9335183037310157906092)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2713990 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x3cc00885050259 0xdac60484330b0a 0x406284b3061a 0x29240b8826a80d3) (w 0x155444385190a82 0x190c03487b303de 0x224444688890a1a 0x224c15b87d30bd6)) (q (w 0x1be000803f001a 0x894015826d0159 0xeac0388aa7012a 0x24427080150326) (w 0x403a803f0966 0x162c2aa8886802b 0x543d9805103de 0x1cc391876d09ce))) (q (q (w 0x2224286806f096a 0x17ac4488357111a 0x3444982b70fa6 0xac2b082628057) (w 0x344408893111a 0x10c01e80eb0bde 0x48a015c00d0062 0x12fc473857b061a)) (q (w 0xfc006888f096a 0x49c3ef403d8002 0x2fe447485e306aa 0xbc47388a10af6) (w 0x223c01f803d01de 0xf600088e1001a 0xa5c0478b4900cd 0x3f40948c250efa)))) (q (q (q (w 0x6bc25380c7037a 0x189c56683570ace 0x152c4748d610c52 0x12fc473857b061a) (w 0x4006888f096a 0x3401582768087 0x65c0d8812880a3 0x172c5a64067885a)) (q (w 0xeac04a842504b6 0x1df46418081150e 0x145427384f300ce 0xd5c56c88d50a22) (w 0x2d24006888f11d2 0x4186857b1ac2 0x298406681a080cf 0x1b4c360868313c6))) (q (q (w 0x73c03387150546 0x235444780831196 0x23a41aa87df061a 0x22842a58001001a) (w 0x10c028802f11ce 0x2384006888f0ff6 0x4dc1bd8853007a 0xf6000802b0062)) (q (w 0x15ec5fc85e3024d 0xfc2fa88e70087 0x63c450800d111e 0xa033c00111c2) (w 0xc4405b814b00be 0x59c5608a4b00c6 0x13cc35383f307da 0x13041aa85110a2a))))) (q (q (q (q (w 0xe1ab812915b2 0x1a0c37b8adb0541 0x1c5415186d30d82 0xd5c46a80670006) (w 0x223c26083550fbe 0x1f0c66488e9001a 0xc409b837b007a 0xac429800d111e)) (q (w 0x1f7c063809e8007 0x239c18680690866 0x143432184b5097e 0x3444787a71142) (w 0x2b9c00a403d8002 0x401f80691906 0x1cc3ef877d09b6 0x190c01f803d06aa))) (q (q (w 0x1e9c450850d0b66 0x4006888f06ae 0x2f0432f807a802b 0x199415180230eca) (w 0x4ec0a08103021a 0x1d9403d40238982 0x1a0434186d10e2a 0x10a40b540238046)) (q (w 0x332426080730046 0xd5c56c80150f86 0x2354006888f026e 0x214c018837b11d2) (w 0x9e200ac0030056 0x250c56d82711606 0xe4480891314c6 0x6dc36486cd0da2)))) (q (q (q (w 0xd5c3fd89e315b2 0x34447837b0516 0x4dc00185b311aa 0x401588530062) (w 0xac00a88e7061a 0xac47480510002 0x2c0c0a8837c8047 0x298c4a182711782)) (q (w 0x1b3436889130e36 0x278c56c86c90d96 0x1474474828b06ae 0x5401187c311aa) (w 0x223c01888530006 0x2c2001c02b001a 0xa00ac0030266 0x2a00ac015069e))) (q (q (w 0xc6c44884890176 0x2a011c5ff001a 0x8c015c02f0912 0x8c2b688548047) (w 0x8e00a8003001a 0x3424483071125 0x5400687550bea 0xda001c0230006)) (q (w 0x39c0fe40158002 0xc600688928047 0x17d4005c02f0015 0xe600081e4806f) (w 0xb4201ec001059d 0x407b40518002 0x19e00080e880c7 0xa9a034c00101f1)))))) (q (q (q (q (q (w 0x4154406f8002 0x1ce00081bc80e3 0xb0203cc001037d 0x4186407b8002) (w 0x20e000833a8103 0xc02042c0010685 0x41a9408b8002 0x24600083d4811f)) (q (w 0x107204ac001048d 0x421040978002 0x2b60008422813f 0x101205bc0010189) (w 0x419c40bb8002 0x3360008b12818b 0x129a06ac0010681 0x426940d78002))) (q (q (w 0x396000820e81bf 0x13aa073c0010645 0x428140e98002 0x3be00084d681d7) (w 0x157207bc00104d5 0x410440f98002 0x426000856e8207 0x2f2085c00103d9)) (q (w 0x41ca40bd8002 0x660008018821b 0xb32088c00105e5 0x407941138002) (w 0x36600080d881e7 0x5f201fc001007d 0x40b241158002 0x48e0008168822f)))) (q (q (q (w 0x36a023c001008d 0x40d340db8002 0x4a60008194824f 0x1fa071c00101c5) (w 0x40ab407f8002 0x4ce00081c2825b 0x1b209dc0010309 0xc22c40018002)) (q (w 0x1224458406d801a 0x266209ec00300da 0x4f4005800d0006 0x34441806d1162) (w 0x2542c4406d8006 0x18ec025898714da 0x4f6242806c812b 0x223a043c63d010d))) (q (q (w 0x126c1ed413f8932 0x3444080dd001a 0x37609e806d0bde 0xc8209fc00d027d) (w 0x17d40a0c3a70016 0x37409f800d027a 0x29c450406d80da 0x3762f788a0814f)) (q (w 0xfa2009c00d0025 0x1b4474800d00da 0x50e21e889280db 0xdd20a3c48900d9) (w 0x51c0368003001a 0x282001c06d0932 0xe001800d027a 0x1b604b816d0359))))) (q (q (q (q (w 0xfc037800d1122 0x28600180db0246 0xfc037806d11cd 0x122400180db0246) (w 0x502036c0a10bde 0x34050806d0bde 0x17ac244888e80db 0x3fc04540a1801a)) (q (w 0x13bc391834d1722 0x21c44188930816 0x28444085eb111e 0x2234013801902b2) (w 0x48c093803f001a 0x17d4036800301b6 0x174c0ae401980da 0x340b6809f05d2))) (q (q (w 0x49c06d803f00de 0x17e2013c0030246 0x344478027012e 0x25a01fc00301b6) (w 0x9e00180db004e 0x242043c5eb111d 0x642d980870c82 0x3401388910006)) (q (w 0xfc2ff813e8033 0x17d403640198032 0x2fc08240198032 0x21403981b90fa6) (w 0x38c02380fd012e 0x11a40738111089e 0x3444188930006 0x358405980fa804f)))) (q (q (q (w 0x315c04c811b0066 0x1be4343803b00be 0x1bc169803d018e 0x642ac885908d2) (w 0x1e4400180bd110e 0x2cb2019c00d0fa6 0x112429f840d0732 0x1db422385d50b1e)) (q (w 0x72c100827b0512 0x6940398a5f00ba 0x1564234809b00de 0x2f400688870032) (w 0x2c2c3b6403b8006 0x24b402e826704e6 0xcc1928083012e 0x261448987d30076))) (q (q (w 0x1cf412e86d30d4a 0x9c3c886010e8e 0x11a404d806f1106 0x642ac889310b2) (w 0xc05e800d110e 0x223428e891b090a 0x2eb2013c00d1122 0x2234013888f0226)) (q (w 0x9e00688910006 0x24dc2f080170149 0x1cd456884070892 0x1cf43a186d31226) (w 0x155c145851d0e8e 0x1804019c5910032 0x9c2ab888f1126 0xc05e800d110e))))))) (q (q (q (q (q (q (w 0x3d2013c4890032 0x9c01dc60f001a 0xfe2f780278912 0x1cc1b382610fbd) (w 0x1f0c04b84c1010a 0x4440758001008e 0x64588003004e 0x4425a85a91849)) (q (w 0x163c641813307f2 0x9ec14485d50efa 0x13d41ad857b0032 0x147404081191692) (w 0x250c0808618808f 0x1b34368859b14c6 0x2b6427a89b31706 0x1304130405f86b6))) (q (q (w 0x6402f80470f86 0x21d401384690136 0x11e00180bd1196 0x15341f0810b0f61) (w 0x18342d88aa90092 0x24c2ea82730306 0x9ec144877d088e 0xc05e806f001a)) (q (w 0x8d2024c57b0032 0x2dc07e80d11656 0x16c635405f80de 0x15342908ae70186) (w 0x17c2bd800d079a 0x4bc03782eb00f6 0x10c039807906ce 0x175202dc4470006)))) (q (q (q (w 0xecc0c1829704e6 0x1843be844700b6 0x15ec00c80bd00ae 0x1bc021807300ba) (w 0x17c6648a530006 0x72c02482eb00f6 0x1cc03c805d06ce 0x1f7c0978043034a)) (q (w 0xc00c806f008e 0x9c00087a11162 0x601f88e111ce 0x4021c03f11d1) (w 0x156c4654001890a 0x11e00c8003017a 0x2adc07980150ef9 0x8dc11f823b00be))) (q (q (w 0x239c234809b018a 0xc05e88cb0aae 0x24c200ac1590032 0x13043bc8b9900a6) (w 0x11a404d80150f86 0x1f7c2ab8875004e 0x22c404e87a11706 0x232c2c880190516)) (q (w 0xd641a68003017a 0x401f804706a2 0x642ab8b84802b 0xc9400a40498b22) (w 0x2c8c0e5804915a2 0x1f7c0378047069a 0x6414588b11706 0xc05e88cb0b22))))) (q (q (q (q (w 0x10c2428001007e 0x2aa2000c0270bea 0x27c1b3818301aa 0x62448000802b) (w 0x222444985590145 0xe9c01781350642 0x1e3400c80bd001a 0x408e80030152)) (q (w 0x5142f58064804f 0x343a9875d1286 0x408e80a909e2 0x2a400680270286) (w 0x75c2e340278002 0x2a40068027007f 0x44404a40278002 0xe9c0178319111a))) (q (q (w 0xc00080a9001a 0x3b43b34027804e 0x343c888930222 0xc00080a900de) (w 0x4054802703ae 0x44be80a8804f 0x9e00c80270516 0x4054800d0285)) (q (w 0x34054803f004e 0x406e40278002 0x3400080270b86 0x224a01fc0270ce6) (w 0x4006803f0046 0x1a0c4d6802c8047 0x1c8c3af87590986 0x2f0c31e8ab51106)))) (q (q (q (w 0x220444684fd0c0a 0x2f40068889110e 0x8c08980270002 0x401b835b0006) (w 0x5cc053402d8046 0xd6c016828b1326 0x17fc00c80270002 0xdc00688930046)) (q (w 0x4a011c0010046 0x5404740138002 0x1bc006808b05da 0xc0898019017a) (w 0x22040108012802b 0x1762010c001001a 0x244c27783710376 0x2ec0bc8248804f))) (q (q (w 0x18ec02580031696 0x1cc0418084805b 0x220c0cc802d01d2 0x250c203814f004e) (w 0x1d1c39e87450da6 0x8407587b30c02 0x642ac888d1112 0x47c08880bd110e)) (q (w 0xc00680230fa6 0x1943c8889314ee 0x8421e878d001a 0x81c0308006804f) (w 0x17540d2827b04b6 0x1774304858f17f2 0x6400686270c5a 0x2042de87b2800f)))))) (q (q (q (q (q (w 0x12d42138007064a 0x222427789f70a26 0x244c3a386a510b2 0x18043a289430e7a) (w 0x3444385590002 0x1e00c8003017a 0x2ac35680cf0171 0x96c0a7844906f2)) (q (w 0x1ecc025858f04f6 0x37c31d898714da 0xe9c48d80071106 0x147442c888d1112) (w 0x1b4c203873d1226 0x1d1c341818b1126 0x2f444385590c02 0x840068001111e))) (q (q (w 0xec00c80270006 0x2e42000c021087a 0x3f427780d70816 0x3fc09581251106) (w 0x181400a8bc30c7a 0x223424f80310fa6 0x84011806f001a 0x75c00180010226)) (q (w 0x17ac01940018042 0x224c2ab86010002 0x2f40068887111e 0x10f400080190006) (w 0x74c30d40018026 0x31c07f85c70042 0x4ac09280fd015a 0x8c3e9849f002a)))) (q (q (q (w 0x4089806f001a 0x75c00688930006 0x17b444740018042 0x42f58af68007) (w 0x360008ae4800f 0x4e033806901f9 0x5603481170071 0x3f4034811700a1)) (q (w 0x400740198212 0x22fc1a480c0801f 0x3243d040218002 0x12543d04023822a) (w 0xbc00180278012 0x17cc00680210162 0x34116800d0042 0x8d40388102805b))) (q (q (w 0x1dc0c0812d012e 0x8c01680091196 0x45694023801a 0x2401187a0805b) (w 0x3401780b1005a 0x8c1dd88e08047 0x842f9800d0162 0x8600687a7001a)) (q (w 0x8e09080ef012d 0x402780011219 0x1ac2e6801c805b 0x25c07c80190c4e) (w 0x5ec04b80188063 0xc200cc12302da 0x119a018c2350c12 0x7c009844d0792))))) (q (q (q (q (w 0xc40b0801d00d6 0xbb407f85b5096a 0x1fc03781230032 0x238447388530642) (w 0x340108469005a 0x4c57b85eb0027 0x2eb444640138002 0x124c009401f874e)) (q (w 0x11a4005801f0043 0x4e00980d9001a 0x3a00fc7a70019 0x2c2009c0130042) (w 0x9e0068021804e 0xbc09c83fb0dcd 0x260c473402d87de 0x2a944bd40318002))) (q (q (w 0x30d41e4858f0b26 0x41c0088b490f0a 0x2042c180f11ac2 0x6443be403389be) (w 0x107c236807d0e02 0x17341e680110742 0x1b5c0838b490b02 0x62401a80290f0a)) (q (w 0x39400484ef0066 0x80a019c00109be 0x18449681cb133e 0x314083877d009a) (w 0x8a411b8583043e 0x56446a8189198a 0x20401e81a509be 0x23ea01bc00100de)))) (q (q (q (w 0x18422983a1019a 0x64c5a4877d079a 0xd409d80290dae 0xd443ef80370036) (w 0xcc1a6835b06b2 0x154c2978875005e 0x13bc0128009117e 0xf40d284df02b2)) (q (w 0x6e000806f0102 0x11d411983511311 0xc9404b85bd04aa 0x164c3be402589de) (w 0x1c8c00883c9049e 0x3c431386070f0a 0x13bc07080250b06 0xce004887511aa))) (q (q (w 0xf341d083890089 0xa436b8b490d1e 0x13bc0198189006a 0x2445f85530a5e) (w 0x16f411940298002 0xce27782830666 0x11d41fc832918e1 0x38401484b5006f)) (q (w 0x21d446a803309de 0xd4435440298012 0xcc014803986b2 0x1f0c0708025007a) (w 0x235443a84ef0036 0x25ea00dc06f0012 0xca451c86a904fa 0x13bc26285bd0976)))))))) (q (q (q (q (q (w 0xe401984ef006e 0x18c3e180e10066 0x235443a84ef0036 0x2f64098401b8012) (w 0x41c5bf86d70b02 0x6246b18035021a 0x1bc040803d09be 0x6ac00840258002)) (q (w 0x41c2ee85df17b2 0x137c01285831ac2 0x2b1c01640118102 0xa144898a631286) (w 0x101c36486cd0da2 0x13bc3058b370d52 0x38401980390066 0x9646a887509de))) (q (q (w 0x18c00d80111195 0x3400480250f86 0x34018800910a6 0x4400488e08023) (w 0x3401387a70062 0xc28340118026 0x11a40178011074e 0xe0038001001a)) (q (w 0x8b442140118926 0xc6c5e185c70122 0x3c2ff84690016 0xe00680030022) (w 0x214a008c0cb0f41 0x24069401380b2 0x2b4c00f800d0162 0x6e000800d005e)))) (q (q (q (w 0x2c409480090045 0x48c03780150022 0x34234801b0026 0x22fc24888c08023) (w 0x95408740158002 0x144437284b501ee 0x10ac36487090ce2 0x13bc499884f029a)) (q (w 0x200c057402380fe 0x109c07b826904ea 0x144c0cd877d096a 0x1c241b38a110a22) (w 0x8c465817505d2 0x1fc43a88d50f86 0xc400480e50032 0x13bc0918011026e))) (q (q (w 0x1bc00185b30c86 0x11a400d8013002a 0x943e14011801a 0x84018800901ca) (w 0xc2d986430022 0x340178ad3001a 0x124c003c0070002 0x2c00f89208013)) (q (w 0x3423480070bfe 0x4e04b80888023 0x4c0b681630039 0x14441e684b517ee) (w 0xe843b6870900ea 0x23468b884f084e 0x44421807f1266 0x29ec1d384ef01b2))))) (q (q (q (q (w 0x22142a785b3000a 0x1c2ff800b0636 0x2400684690006 0x5c06240118002) (w 0xd641a88ad1016a 0x25ec36487090e62 0x441458041109e 0x216418d8a7b0a9e)) (q (w 0x11a400588851112 0xc2d9800d09de 0x2400385ff000a 0x2400740038002) (w 0x1ebc45840038006 0xc459800d00aa 0x400188a70be6 0x1624388be8007))) (q (q (w 0x4001847f112d 0x225c002800110be 0x141a002c0010006 0x142348015091e) (w 0x1600080031182 0x123c00140078bd6 0x1400388bf16ee 0x223a002c5ed0002)) (q (w 0x123400140078d86 0x2400280068013 0x126400140058002 0x44614003800a) (w 0xc47485ed0006 0xe00181f88003 0xa000c0010056 0x10bea)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h36 h44 h58 h64 h81 h100 h108 h116 h123 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2713990 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4013,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1011 u28 28),(R u101 Z1940 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z288,Z4114,Z288,Z288⟩,(R u32 Z1191 32),(R u108 (R u100 Z2251 100) 108),Z3437⟩,⟨Z513,Z1435,Z2417,Z3724⟩,⟨(R Z749 u16 16),(R u101 (R u65 Z1692 65) 101),Z2793,Z3918⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4033 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1049 21),(R u101 Z1998 101),(R Z3205 u122 122)⟩,⟨⟨Z381,Z4130,Z381,Z381⟩,(R Z1229 u96 96),(R u108 Z2272 108),Z3512⟩,⟨Z546,(R u85 Z1493 85),Z2577,Z3795⟩,⟨(R u21 (R u1 Z836 1) 21),Z1765,Z2830,Z3937⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4052,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1103 85),(R u100 Z2050 100),(R (R Z3314 u96 96) u127 127)⟩,⟨⟨(R u65 Z447 65),Z4146,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1325,Z2342,Z3579⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1543,Z2636,Z3861⟩,⟨(R Z930 u81 81),(R u108 (R u100 Z1846 100) 108),(R Z2883 u64 64),Z3957⟩⟩,⟨⟨⟨Z158,Z4085,Z158,Z158⟩,(R u21 Z1142 21),(R u108 Z2156 108),Z3339⟩,⟨⟨Z484,Z4162,Z484,Z484⟩,Z1372,Z2375,Z3651⟩,⟨Z690,Z1571,Z2665,Z3895⟩,⟨Z970,(R u101 Z1895 101),(R u121 Z2941 121),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4020,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1016,(R u37 Z1959 37),(R u121 Z3138 121)⟩,⟨⟨(R Z298 u69 69),Z4118,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1199 32),(R u108 (R u100 Z2257 100) 108),Z3449⟩,⟨Z518,(R Z1443 u96 96),(R Z2431 u127 127),Z3758⟩,⟨Z772,Z1712,Z2799,Z3923⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4039,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1060 85),Z2019,(R Z3210 u122 122)⟩,⟨⟨Z401,Z4134,Z401,Z401⟩,(R u121 Z1268 121),(R u101 Z2310 101),Z3521⟩,⟨Z554,(R u32 Z1503 32),(R (R Z2591 u116 116) u122 122),Z3821⟩,⟨Z897,(R Z1788 u36 36),Z2842,Z3943⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4057,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1107 85),Z2057,Z3319⟩,⟨⟨Z460,Z4150,Z460,Z460⟩,(R Z1336 u122 122),Z2348,Z3614⟩,⟨(R Z643 u5 5),(R Z1547 u96 96),(R (R Z2644 u116 116) u123 123),Z3866⟩,⟨(R Z934 u81 81),(R u108 (R u100 Z1859 100) 108),Z2889,Z3961⟩⟩,⟨⟨⟨Z175,Z4089,Z175,Z175⟩,(R u85 Z1157 85),Z2170,Z3390⟩,⟨⟨Z495,(R Z4166 u127 127),Z495,Z495⟩,(R Z1389 u123 123),Z2383,Z3666⟩,⟨(R Z697 u16 16),Z1596,(R u37 (R u21 Z2716 21) 37),Z3902⟩,⟨Z980,(R u101 (R Z1904 u69 69) 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4025,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1029,(R u37 Z1970 37),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z333,Z4122,Z333,Z333⟩,Z1205,(R u108 Z2262 108),Z3467⟩,⟨Z522,(R u21 Z1455 21),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3762⟩,⟨Z804,(R u100 Z1751 100),Z2811,Z3929⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4043,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1068 85),(R Z2033 u36 36),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z405,Z4138,Z405,Z405⟩,Z1288,(R u101 Z2320 101),Z3545⟩,⟨Z558,(R u32 Z1513 32),Z2600,Z3826⟩,⟨Z921,(R u100 Z1799 100),(R Z2858 u127 127),Z3948⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4061,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1112 85),(R u121 Z2106 121),Z3323⟩,⟨⟨Z470,Z4154,Z470,Z470⟩,(R Z1340 u122 122),Z2362,Z3618⟩,⟨Z648,(R u32 Z1557 32),Z2649,Z3878⟩,⟨Z946,(R u37 Z1875 37),(R Z2906 u116 116),Z3967⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4095,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1167 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3417⟩,⟨Z501,(R Z1393 u123 123),Z2389,Z3691⟩,⟨Z709,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u101 (R u85 Z2746 85) 101),Z3909⟩,⟨(R Z984 u81 81),(R u37 Z1908 37),(R u58 (R u57 Z2950 57) 58),Z3997⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4029,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1039 u116 116),(R u101 Z1987 101),Z3198⟩,⟨⟨Z346,Z4126,Z346,Z346⟩,Z1220,(R u108 (R u100 Z2266 100) 108),Z3506⟩,⟨Z533,(R u85 Z1482 85),(R u121 Z2516 121),Z3787⟩,⟨Z810,Z1755,Z2815,Z3933⟩⟩,⟨⟨⟨Z88,Z4047,Z88,Z88⟩,(R u21 Z1078 21),(R u100 Z2044 100),Z3302⟩,⟨⟨(R u65 Z434 65),Z4142,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1316,Z2332,Z3570⟩,⟨Z567,Z1525,(R (R Z2615 u49 49) u59 59),Z3832⟩,⟨Z925,Z1809,Z2866,Z3953⟩⟩,⟨⟨⟨Z146,Z4081,Z146,Z146⟩,(R u21 Z1131 21),(R (R Z2139 u41 41) u44 44),Z3331⟩,⟨⟨Z474,Z4158,Z474,Z474⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2371,Z3635⟩,⟨Z671,(R u32 Z1562 32),Z2656,Z3883⟩,⟨Z962,(R u101 Z1890 101),(R Z2910 u116 116),Z3973⟩⟩,⟨⟨⟨Z258,Z4099,Z258,Z258⟩,(R u85 Z1171 85),(R u108 Z2201 108),Z3432⟩,⟨Z505,Z1428,Z2395,Z3716⟩,⟨Z721,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2778,Z3913⟩,⟨Z995,(R u101 Z1936 101),(R u58 (R u57 Z2954 57) 58),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4015 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1013 u28 28),(R u101 Z1941 101),(R u108 Z3097 108)⟩,⟨⟨Z291,Z4115,Z291,Z291⟩,(R u32 Z1193 32),(R u108 Z2252 108),Z3439⟩,⟨Z515,Z1436,Z2421,Z3742⟩,⟨Z751,(R u101 (R u65 Z1698 65) 101),Z2794,Z3919⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4034,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1052 21),(R u101 Z2000 101),(R Z3206 u122 122)⟩,⟨⟨Z387,Z4131,Z387,Z387⟩,(R Z1230 u96 96),Z2276,Z3514⟩,⟨Z548,Z1496,Z2586,Z3816⟩,⟨(R u21 (R u1 Z842 1) 21),Z1782,Z2832,Z3938⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4054,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1104 85),Z2053,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u65 Z450 65),(R Z4147 u127 127),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1326,Z2343,Z3602⟩,⟨(R u108 Z595 108),Z1544,Z2639,Z3862⟩,⟨(R Z931 u81 81),(R u108 (R u100 Z1849 100) 108),(R Z2884 u64 64),Z3958⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4086,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1144 21),(R u108 Z2158 108),Z3341⟩,⟨⟨Z488,Z4163,Z488,Z488⟩,Z1373,Z2377,Z3661⟩,⟨Z691,Z1572,(R Z2668 u36 36),Z3896⟩,⟨Z971,(R u101 Z1896 101),(R u121 Z2942 121),(R Z3980 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4021,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1017,(R u37 Z1961 37),(R u121 Z3150 121)⟩,⟨⟨(R Z323 u5 5),Z4119,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u32 Z1200 32),(R u108 (R u100 Z2258 100) 108),Z3454⟩,⟨Z519,(R Z1445 u96 96),(R Z2433 u127 127),Z3759⟩,⟨Z773,(R Z1735 u36 36),Z2802,Z3924⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4040,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1062 85),Z2025,Z3231⟩,⟨⟨Z402,Z4135,Z402,Z402⟩,(R u121 Z1271 121),(R u101 Z2311 101),Z3522⟩,⟨Z555,(R u32 Z1504 32),(R Z2592 u122 122),Z3823⟩,⟨Z898,(R u100 Z1796 100),Z2851,Z3944⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4058,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1108 85),(R u121 Z2096 121),Z3320⟩,⟨⟨Z462,Z4151,Z462,Z462⟩,(R Z1337 u122 122),Z2354,Z3615⟩,⟨(R Z644 u5 5),(R Z1550 u96 96),(R (R Z2645 u116 116) u123 123),Z3868⟩,⟨Z936,(R u108 (R u100 Z1862 100) 108),Z2894,Z3963⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4090,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1158 85),Z2188,Z3395⟩,⟨⟨Z497,(R Z4167 u127 127),Z497,Z497⟩,(R Z1390 u123 123),Z2385,Z3668⟩,⟨Z705,(R (R Z1601 u96 96) u127 127),(R u101 (R u85 Z2736 85) 101),Z3905⟩,⟨Z981,Z1905,(R u58 (R u57 Z2947 57) 58),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4026,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1036,(R u37 Z1971 37),Z3186⟩,⟨⟨Z334,(R Z4123 u127 127),Z334,Z334⟩,Z1214,(R u108 (R u100 Z2263 100) 108),Z3495⟩,⟨Z528,(R u21 Z1461 21),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3763⟩,⟨Z805,(R u100 Z1752 100),Z2812,Z3930⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4044,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1073 85),(R Z2034 u36 36),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z406,Z4139,Z406,Z406⟩,Z1305,Z2325,Z3563⟩,⟨Z560,(R u32 Z1514 32),Z2601,Z3828⟩,⟨Z922,(R u100 Z1800 100),Z2859,Z3950⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4062,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1128,(R u121 Z2109 121),Z3325⟩,⟨⟨Z471,Z4155,Z471,Z471⟩,Z1341,Z2365,Z3619⟩,⟨Z651,(R u32 Z1558 32),Z2651,Z3880⟩,⟨Z953,(R u37 Z1879 37),(R Z2907 u116 116),Z3970⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4096,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1168 85),(R (R Z2195 u44 44) u59 59),Z3420⟩,⟨Z502,Z1422,Z2390,Z3707⟩,⟨Z715,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2753,Z3910⟩,⟨(R Z985 u81 81),(R u37 Z1909 37),(R u58 (R u57 Z2951 57) 58),Z3999⟩⟩⟩,⟨⟨⟨⟨Z35,Z4030,Z35,Z35⟩,(R Z1040 u116 116),(R u101 Z1995 101),Z3199⟩,⟨⟨Z363,Z4127,Z363,Z363⟩,Z1221,(R u108 (R u100 Z2267 100) 108),Z3508⟩,⟨Z538,(R u85 Z1487 85),(R Z2537 u81 81),Z3789⟩,⟨(R Z826 u96 96),Z1757,Z2823,Z3934⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4048,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1081 21),Z2047,Z3304⟩,⟨⟨(R u65 Z437 65),Z4143,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1319,Z2333,Z3572⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1532,(R (R Z2616 u49 49) u59 59),Z3854⟩,⟨Z926,Z1810,Z2869,Z3954⟩⟩,⟨⟨⟨Z149,Z4082,Z149,Z149⟩,(R u21 Z1133 21),(R u108 Z2144 108),Z3333⟩,⟨⟨Z475,Z4159,Z475,Z475⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2372,Z3642⟩,⟨Z681,(R u32 Z1563 32),Z2658,Z3884⟩,⟨Z967,(R u101 Z1891 101),(R Z2911 u116 116),Z3974⟩⟩,⟨⟨⟨Z262,Z4100,Z262,Z262⟩,Z1182,(R u108 Z2205 108),Z3433⟩,⟨Z507,Z1429,Z2399,Z3719⟩,⟨Z722,Z1659,Z2790,Z3914⟩,⟨Z996,(R u101 Z1937 101),(R u58 (R u57 Z2955 57) 58),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4017,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1014 u28 28),Z1957,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R Z296 u69 69),Z4116,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u32 Z1196 32),(R u108 (R u100 Z2254 100) 108),Z3445⟩,⟨Z516,Z1440,Z2426,Z3746⟩,⟨Z753,(R u101 (R u65 Z1703 65) 101),Z2796,Z3920⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4036,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1053 21),Z2009,(R Z3207 u122 122)⟩,⟨⟨Z393,(R Z4132 u127 127),Z393,Z393⟩,(R Z1232 u96 96),(R u37 Z2285 37),Z3515⟩,⟨Z550,Z1500,(R (R Z2588 u116 116) u122 122),Z3817⟩,⟨Z883,Z1785,Z2838,(R Z3939 u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4055,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1105 85),(R u100 Z2054 100),Z3317⟩,⟨⟨Z455,Z4148,Z455,Z455⟩,Z1328,Z2344,Z3610⟩,⟨(R u108 Z600 108),Z1545,(R (R Z2641 u116 116) u123 123),Z3863⟩,⟨(R Z932 u81 81),(R u108 (R u100 Z1853 100) 108),(R Z2885 u64 64),Z3959⟩⟩,⟨⟨⟨Z173,Z4087,Z173,Z173⟩,(R u21 Z1145 21),Z2161,Z3351⟩,⟨⟨Z491,(R Z4164 u127 127),Z491,Z491⟩,Z1375,Z2379,Z3663⟩,⟨(R Z692 u16 16),Z1579,(R Z2671 u36 36),Z3898⟩,⟨Z972,(R u101 Z1898 101),(R u121 Z2943 121),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4023,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1020,(R u37 Z1962 37),(R Z3155 u127 127)⟩,⟨⟨Z331,Z4120,Z331,Z331⟩,Z1201,(R u108 (R u100 Z2260 100) 108),Z3456⟩,⟨Z520,(R Z1446 u96 96),Z2435,Z3760⟩,⟨Z775,(R u100 Z1749 100),Z2803,Z3926⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4041,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1064 85),Z2026,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z403,Z4136,Z403,Z403⟩,(R u121 Z1274 121),(R u101 Z2313 101),Z3524⟩,⟨Z556,(R u32 Z1511 32),(R (R Z2593 u116 116) u122 122),Z3824⟩,⟨Z908,(R u100 Z1797 100),(R Z2853 u127 127),Z3945⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4059,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1109 85),(R u121 Z2100 121),Z3321⟩,⟨⟨Z463,Z4152,Z463,Z463⟩,(R Z1338 u122 122),Z2358,Z3616⟩,⟨Z645,Z1553,(R Z2646 u123 123),Z3874⟩,⟨Z943,(R (R u100 Z1867 100) u116 116),Z2900,Z3964⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4092,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1159 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3399⟩,⟨Z498,(R Z1391 u123 123),Z2387,Z3670⟩,⟨Z707,(R (R Z1603 u96 96) u127 127),(R u101 (R u85 Z2742 85) 101),Z3907⟩,⟨Z982,(R u37 Z1906 37),(R u58 (R u57 Z2948 57) 58),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4027,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1037 u116 116),(R u37 Z1972 37),Z3188⟩,⟨⟨Z335,Z4124,Z335,Z335⟩,Z1215,(R u108 (R u100 Z2264 100) 108),Z3500⟩,⟨Z531,(R u85 Z1475 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3764⟩,⟨Z807,(R u100 Z1753 100),Z2813,Z3931⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4045,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u100 Z2042 100),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u1 Z408 1),(R Z4140 u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1309 u25 25) u28 28),Z2329,Z3564⟩,⟨Z562,(R u32 Z1515 32),Z2604,Z3829⟩,⟨Z923,(R u100 Z1801 100),Z2862,Z3951⟩⟩,⟨⟨⟨Z139,Z4063,Z139,Z139⟩,Z1129,Z2112,Z3327⟩,⟨⟨Z472,Z4156,Z472,Z472⟩,(R (R Z1362 u25 25) u28 28),Z2367,Z3620⟩,⟨(R Z669 u69 69),(R u32 Z1559 32),Z2652,Z3881⟩,⟨Z957,(R u37 (R Z1888 u5 5) 37),(R Z2908 u116 116),Z3971⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4097,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1169 85),(R u108 Z2198 108),Z3424⟩,⟨Z503,Z1423,Z2392,Z3708⟩,⟨Z719,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2767,Z3911⟩,⟨(R Z988 u81 81),(R u101 Z1934 101),(R u58 (R u57 Z2952 57) 58),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4031,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1041 u116 116),(R u101 Z1996 101),Z3200⟩,⟨⟨(R Z378 u16 16),Z4128,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1224,(R u108 Z2268 108),Z3509⟩,⟨Z541,(R u85 Z1488 85),Z2541,Z3792⟩,⟨(R Z828 u96 96),Z1758,Z2824,Z3935⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4049 u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1083 21),(R u100 Z2048 100),Z3307⟩,⟨⟨(R u65 Z441 65),Z4144,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1320,Z2340,Z3575⟩,⟨(R (R Z589 u28 28) u44 44),Z1533,(R (R Z2618 u49 49) u59 59),Z3858⟩,⟨Z927,Z1811,Z2878,Z3955⟩⟩,⟨⟨⟨Z152,Z4083,Z152,Z152⟩,(R u21 Z1140 21),(R u108 Z2147 108),Z3335⟩,⟨⟨Z477,(R Z4160 u127 127),Z477,Z477⟩,(R (R Z1366 u28 28) u59 59),Z2373,Z3645⟩,⟨Z688,Z1566,Z2660,Z3885⟩,⟨Z968,(R u101 Z1892 101),(R u121 Z2939 121),Z3977⟩⟩,⟨⟨⟨Z284,(R Z4101 u127 127),Z284,Z284⟩,(R u32 Z1187 32),(R Z2222 u123 123),Z3434⟩,⟨Z508,Z1430,Z2401,Z3721⟩,⟨Z723,(R u37 (R u1 Z1666 1) 37),Z2791,Z3915⟩,⟨Z999,(R u101 Z1938 101),(R u58 (R u57 Z2956 57) 58),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4018,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1015 u28 28),Z1958,(R u121 Z3137 121)⟩,⟨⟨(R Z297 u69 69),Z4117,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u32 Z1197 32),(R u108 Z2255 108),Z3446⟩,⟨Z517,(R Z1441 u96 96),(R Z2429 u127 127),Z3756⟩,⟨Z771,(R u101 (R u65 Z1704 65) 101),Z2797,Z3922⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4037,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2011,(R Z3209 u122 122)⟩,⟨⟨Z400,Z4133,Z400,Z400⟩,(R u121 Z1265 121),(R u101 Z2307 101),Z3517⟩,⟨Z551,(R u32 Z1501 32),(R (R Z2589 u116 116) u122 122),Z3820⟩,⟨Z894,(R Z1787 u36 36),Z2839,Z3941⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4056,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1106 85),(R u100 Z2056 100),Z3318⟩,⟨⟨Z459,Z4149,Z459,Z459⟩,Z1331,Z2345,Z3613⟩,⟨(R u108 Z606 108),Z1546,(R (R Z2642 u116 116) u123 123),Z3864⟩,⟨(R Z933 u81 81),(R u108 (R u100 Z1855 100) 108),Z2887,(R Z3960 u127 127)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4088,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1156 85),(R Z2168 u122 122),Z3352⟩,⟨⟨Z492,Z4165,Z492,Z492⟩,Z1384,Z2382,Z3665⟩,⟨(R Z693 u16 16),Z1591,(R u37 (R u21 Z2710 21) 37),Z3901⟩,⟨Z979,(R u101 Z1901 101),(R u121 Z2944 121),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4024,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1026,(R u37 Z1969 37),Z3158⟩,⟨⟨Z332,Z4121,Z332,Z332⟩,(R u32 Z1202 32),(R u108 Z2261 108),Z3458⟩,⟨Z521,(R u21 Z1449 21),Z2437,Z3761⟩,⟨Z776,(R u100 Z1750 100),Z2806,Z3927⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4042,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1066 85),Z2031,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z404,Z4137,Z404,Z404⟩,(R u121 Z1277 121),(R u101 Z2317 101),Z3525⟩,⟨Z557,(R u32 Z1512 32),Z2594,Z3825⟩,⟨Z920,(R u100 Z1798 100),(R Z2856 u127 127),Z3947⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4060,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1111 85),(R u121 Z2102 121),Z3322⟩,⟨⟨Z466,(R Z4153 u127 127),Z466,Z466⟩,(R Z1339 u122 122),Z2361,Z3617⟩,⟨Z647,(R u32 Z1554 32),Z2648,Z3875⟩,⟨Z945,(R u37 Z1873 37),Z2901,Z3965⟩⟩,⟨⟨⟨Z181,Z4094,Z181,Z181⟩,(R u85 Z1166 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3412⟩,⟨Z499,(R Z1392 u123 123),Z2388,Z3689⟩,⟨Z708,(R u32 Z1608 32),(R u101 (R u85 Z2745 85) 101),Z3908⟩,⟨(R Z983 u81 81),(R u37 Z1907 37),(R u58 (R u57 Z2949 57) 58),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4028,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1038 u116 116),(R u101 Z1985 101),Z3192⟩,⟨⟨Z343,Z4125,Z343,Z343⟩,Z1218,(R u108 Z2265 108),Z3505⟩,⟨Z532,(R u85 Z1481 85),Z2485,Z3784⟩,⟨Z808,(R u100 Z1754 100),Z2814,Z3932⟩⟩,⟨⟨⟨Z87,Z4046,Z87,Z87⟩,Z1076,(R u100 Z2043 100),Z3301⟩,⟨⟨(R u1 Z417 1),Z4141,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1315,Z2330,Z3569⟩,⟨Z565,(R u32 Z1516 32),Z2613,Z3830⟩,⟨Z924,Z1808,Z2865,Z3952⟩⟩,⟨⟨⟨Z141,(R Z4064 u127 127),Z141,Z141⟩,(R u21 Z1130 21),Z2117,Z3328⟩,⟨⟨Z473,Z4157,Z473,Z473⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2369,Z3632⟩,⟨(R Z670 u69 69),(R u32 Z1560 32),Z2654,Z3882⟩,⟨Z959,(R u101 Z1889 101),Z2909,Z3972⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4098,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1170 85),(R u108 Z2200 108),Z3427⟩,⟨Z504,Z1424,Z2394,Z3710⟩,⟨Z720,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2768,Z3912⟩,⟨Z989,(R u101 Z1935 101),(R u58 (R u57 Z2953 57) 58),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4032,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1044 21),(R u101 Z1997 101),Z3204⟩,⟨⟨(R Z379 u16 16),Z4129,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1227,(R u108 (R u100 Z2269 100) 108),Z3510⟩,⟨Z544,(R u85 Z1490 85),Z2574,Z3793⟩,⟨(R Z829 u96 96),Z1763,Z2829,Z3936⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4051,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1085 21),(R u100 Z2049 100),(R (R Z3313 u96 96) u127 127)⟩,⟨⟨(R u65 Z443 65),Z4145,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1322,Z2341,Z3578⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1536,(R Z2619 u59 59),Z3860⟩,⟨Z929,Z1817,(R Z2881 u64 64),Z3956⟩⟩,⟨⟨⟨Z155,Z4084,Z155,Z155⟩,(R u21 Z1141 21),(R u108 Z2154 108),Z3337⟩,⟨⟨Z480,(R Z4161 u127 127),Z480,Z480⟩,Z1369,Z2374,Z3649⟩,⟨Z689,Z1569,Z2662,Z3886⟩,⟨Z969,(R u101 Z1894 101),(R u121 Z2940 121),Z3978⟩⟩,⟨⟨⟨Z287,(R Z4102 u127 127),Z287,Z287⟩,(R u32 Z1190 32),(R u108 Z2250 108),Z3436⟩,⟨Z512,Z1434,Z2412,Z3722⟩,⟨(R Z747 u16 16),(R u37 (R u1 Z1672 1) 37),Z2792,Z3916⟩,⟨(R Z1010 u28 28),(R u101 Z1939 101),Z3052,Z4011⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
