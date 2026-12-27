import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2506320 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100067638165556) (lf 57349) (lf 57349)) (lf 3020201997) (lf 16040730831) (lf 1153052362329948336)) (node (node (lf 24740957921293) (lf 117661166649416) (lf 24740957921293) (lf 24740957921293)) (lf 34088551858214) (lf 9076798002144061571222) (lf 69827176546398)) (node (lf 14429642887) (lf 12819325111) (lf 140202833862875) (lf 3309867)) (node (lf 319523) (lf 127008023060679) (lf 66527500755045) (lf 98966515908636))) (node (node (node (lf 1335443) (lf 12214362166) (lf 1335443) (lf 1335443)) (lf 3154436111) (lf 123709085573321) (lf 2023635)) (node (node (lf 1187857) (lf 16913170516) (lf 1187857) (lf 1187857)) (lf 2039977) (lf 14564368585) (lf 17249067201)) (node (lf 1270064576834273307) (lf 1597507) (lf 6510329936) (lf 3244363)) (node (lf 125906229469349) (lf 128106595147973) (lf 128108474212521) (lf 1376419))) (node (node (node (lf 1105927) (lf 116561118134336) (lf 1105927) (lf 1105927)) (lf 1369121227842879504) (lf 5839167571) (lf 16443416757)) (node (node (lf 12013723795) (lf 139653010145376) (lf 12013723795) (lf 12013723795)) (lf 35738221912093) (lf 16980386011) (lf 3326211)) (node (lf 12684861595) (lf 46734412128261) (lf 486445941139456036) (lf 3211631)) (node (lf 8486285992611741450374) (lf 12175328519692063703106) (lf 1639370194860933164) (lf 14362632278))) (node (node (node (lf 1188959098322862084) (lf 15033172035) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 3691405331) (lf 46734747664404) (lf 8255135803)) (node (node (lf 99516339626131) (lf 17046683755) (lf 99516339626131) (lf 99516339626131)) (lf 139100905971869) (lf 1008926177527169180) (lf 3244315)) (node (lf 53330676293649) (lf 8412670170696942895236) (lf 495453140528414790) (lf 100065222246416)) (node (lf 483363) (lf 14027432133) (lf 13503584176538449985582) (lf 12080971828)))) (node (node (node (node (lf 155655) (lf 109963242962996) (lf 155655) (lf 155655)) (lf 12685025453) (lf 13893165199) (lf 1007699)) (node (node (lf 112710479126669) (lf 13422649416) (lf 112710479126669) (lf 112710479126669)) (lf 12819292327) (lf 123709622509781) (lf 9445881521099734106334)) (node (lf 118209782145171) (lf 140200551833775) (lf 140202833862863) (lf 3244337)) (node (lf 1368227) (lf 118211393151111) (lf 1621361843598311496) (lf 13087506460))) (node (node (node (lf 1409359877) (lf 117659958689846) (lf 1409359877) (lf 1409359877)) (lf 4058562945784431820814) (lf 123709085573265) (lf 2056371)) (node (node (lf 7674638247921714299016) (lf 126458199326806) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8254906427) (lf 16711885001) (lf 141304224555201)) (node (lf 14698127515) (lf 811075) (lf 15101321425) (lf 3178833)) (node (lf 125906229436549) (lf 8560262142083443769540) (lf 9150634525732254580904) (lf 12215148598))) (node (node (node (lf 4764917767) (lf 126456722931776) (lf 4764917767) (lf 4764917767)) (lf 11879702673) (lf 5839151123) (lf 16712130743)) (node (node (lf 46731190509587) (lf 136354743648356) (lf 46731190509587) (lf 46731190509587)) (lf 106115557187741) (lf 16980336797) (lf 3326217)) (node (lf 14966546575) (lf 125907840344261) (lf 9003074085041039229124) (lf 3342703)) (node (lf 11879653543) (lf 1925325) (lf 15906676909) (lf 15302156388))) (node (node (node (lf 11342520455) (lf 15435874371) (lf 11342520455) (lf 11342520455)) (lf 12550824083) (lf 9002984002601856041108) (lf 16980598971)) (node (node (lf 14295408773) (lf 17047715966) (lf 14295408773) (lf 14295408773)) (lf 35738356244535) (lf 1135030265628426396) (lf 3178789)) (node (lf 10805813393) (lf 56630151028807) (lf 495452590436827174) (lf 116557896908816)) (node (lf 1925293) (lf 15906480325) (lf 17114718415) (lf 1597608)))) (node (node (node (node (lf 9518817198302440767492) (lf 125356405981236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611185293) (lf 8781650092566125265038) (lf 679987)) (node (node (lf 1216014783430647814) (lf 139651399532616) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1581239) (lf 123709622509769) (lf 9445881518900173848766)) (node (lf 1319063) (lf 1581121) (lf 14967070935) (lf 3178821)) (node (lf 29140078338053) (lf 8486466157489704943750) (lf 128108608659625) (lf 123155772080156))) (node (node (node (lf 4630814725) (lf 12214689846) (lf 4630814725) (lf 4630814725)) (lf 16040468655) (lf 114912724066449) (lf 16980582645)) (node (node (lf 1204243) (lf 16913186902) (lf 1204243) (lf 1204243)) (lf 12819325083) (lf 549490837693284378) (lf 3162371)) (node (lf 1286173) (lf 1859779) (lf 9445746397715736690848) (lf 3342687)) (node (lf 56628540203047) (lf 8560262142083443769480) (lf 876643) (lf 1597475))) (node (node (node (lf 11208351879) (lf 16913006656) (lf 11208351879) (lf 11208351879)) (lf 11879686289) (lf 14698602707) (lf 16577781975)) (node (node (lf 46732801187861) (lf 15772467302) (lf 46732801187861) (lf 46732801187861)) (lf 139100906021021) (lf 16980385997) (lf 3227925)) (node (lf 999887088542466190) (lf 125907571875973) (lf 9003074083391570215076) (lf 3219847)) (node (lf 11879653541) (lf 1794243) (lf 139104127590605) (lf 1335403))) (node (node (node (lf 11342520453) (lf 1925315) (lf 11342520453) (lf 11342520453)) (lf 32988906012708) (lf 51682885648454) (lf 17249050869)) (node (lf 47832446984211) (lf 69823350956079) (lf 53332690001999) (lf 3211559)) (node (lf 1843361) (lf 56630687948871) (lf 131407143297191) (lf 126453501706256)) (node (lf 1532067) (lf 5436465223) (lf 140203773452463) (lf 15033761888)))) (node (node (node (node (lf 1597573) (lf 136351522422836) (lf 1597573) (lf 1597573)) (lf 3288719399) (lf 53331750395977) (lf 2007267)) (node (node (lf 11745222791) (lf 126458065109076) (lf 11745222791) (lf 11745222791)) (lf 1482921) (lf 16711885015) (lf 141304359002337)) (node (lf 1777825) (lf 35738289143840) (lf 17114587351) (lf 3293511)) (node (lf 10773348923200854310916) (lf 468418346611163204) (lf 128108608430249) (lf 136349911810076))) (node (node (node (lf 13221568645) (lf 139650191573046) (lf 13221568645) (lf 13221568645)) (lf 16040583343) (lf 15101206729) (lf 16980549845)) (node (node (lf 5570224147) (lf 15033262176) (lf 5570224147) (lf 5570224147)) (lf 35738222026781) (lf 1794203) (lf 3252619)) (node (lf 2213753419977885646860) (lf 55531042054213) (lf 15504023779) (lf 3342697)) (node (lf 127005338443943) (lf 745549) (lf 1925347) (lf 13423108168))) (node (node (node (lf 13356032135) (lf 14227767363) (lf 13356032135) (lf 13356032135)) (lf 3691421747) (lf 46734814781461) (lf 9445854497302812360920)) (node (node (lf 10182981059645083369476) (lf 16643981419) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 139101174472877) (lf 14295867549) (lf 3227927)) (node (lf 1318945) (lf 125908377182341) (lf 57731273252903) (lf 85771570872336)) (node (lf 15637815465) (lf 5436448837) (lf 69826438291535) (lf 2064419))) (node (node (node (lf 13490069641) (lf 2064579) (lf 13490069641) (lf 13490069641)) (lf 9002857884217955877012) (lf 122610110881991) (lf 2089087)) (node (lf 1237139) (lf 140200686117051) (lf 69825364418639) (lf 3162411)) (node (lf 15100813469) (lf 98531217821735768159698950) (lf 9076843046387410583718) (lf 139647641436176)) (node (lf 4094042157) (lf 7449731143) (lf 17248690353) (lf 1925288))))) (node (node (node (node (node (lf 155653) (lf 105565196386356) (lf 155653) (lf 155653)) (lf 7315234853) (lf 14027448463) (lf 1153052362061512880)) (node (node (lf 9887797121270329483268) (lf 123158724870216) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 34088551858198) (lf 9076770979996205891734) (lf 69827176546366)) (node (lf 14429905047) (lf 140200551866551) (lf 123710025162959) (lf 3326251)) (node (lf 417827) (lf 118210990497927) (lf 57731273498697) (lf 100066027552796))) (node (node (node (lf 1597587) (lf 13087719478) (lf 1597587) (lf 1597587)) (lf 7449468967) (lf 14027448521) (lf 2023603)) (node (node (lf 2951695233922430500872) (lf 139652204838996) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 1116998272919437480) (lf 16711885013) (lf 17249050873)) (node (lf 1270064576834265106) (lf 565315) (lf 6510329888) (lf 3260747)) (node (lf 125905424130181) (lf 110514274869385) (lf 16712016073) (lf 12080021539))) (node (node (node (lf 2617319431) (lf 117660629778496) (lf 2617319431) (lf 2617319431)) (lf 97318524493969) (lf 6107603027) (lf 17114800375)) (node (node (lf 7748434236364146507923) (lf 126459138850916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33538661785629) (lf 15101288605) (lf 3350935)) (node (lf 6936696433977169445004) (lf 55531042021381) (lf 468429893160960036) (lf 3260783)) (node (lf 8486322024707295297670) (lf 1695949) (lf 1639370194860736556) (lf 15033172003))) (node (node (node (lf 1188989884648439812) (lf 15033983072) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 12148170899) (lf 5704810516) (lf 13946306040904549089338)) (node (node (lf 10537312389) (lf 17047576702) (lf 10537312389) (lf 10537312389)) (lf 139100905906333) (lf 1135030266031145116) (lf 3277083)) (node (lf 1297071879269613584) (lf 8412670172895966150788) (lf 495453140528414758) (lf 105562780467216)) (node (lf 10994736881380318609442) (lf 1712333) (lf 17114718439) (lf 12215189558)))) (node (node (node (node (lf 548871) (lf 116560312827956) (lf 548871) (lf 548871)) (lf 11879686285) (lf 16040845519) (lf 1007667)) (node (node (lf 95118293049477) (lf 15772221512) (lf 95118293049477) (lf 95118293049477)) (lf 16577388711) (lf 119311441764553) (lf 9445881521099734106302)) (node (lf 14429642887) (lf 17114325175) (lf 15101321423) (lf 3244349)) (node (lf 1466531) (lf 127008023044231) (lf 1621361843598295112) (lf 109961632350236))) (node (node (node (lf 4630585349) (lf 123157516910646) (lf 4630585349) (lf 4630585349)) (lf 11879702695) (lf 14027448465) (lf 1859795)) (node (node (lf 7674638256168252850316) (lf 14362173526) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4501284810151336230938) (lf 9150593986187843240136) (lf 17249018081)) (node (lf 12550627475) (lf 1614019) (lf 15101272273) (lf 3342673)) (node (lf 6641602578041397330052) (lf 7969930299079227113608) (lf 1925227) (lf 12885426211))) (node (node (node (lf 4765048839) (lf 12885778496) (lf 4765048839) (lf 4765048839)) (lf 97318390276241) (lf 14430150867) (lf 17114783975)) (node (node (lf 46732801122323) (lf 16913301604) (lf 46732801122323) (lf 46732801122323)) (lf 139101174472891) (lf 15101239501) (lf 3293453)) (node (lf 12819030159) (lf 112713432342661) (lf 9003074085041039229092) (lf 3252619)) (node (lf 128104984289447) (lf 1695939) (lf 16980484301) (lf 15435874339))) (node (node (node (lf 13490004103) (lf 15436636262) (lf 13490004103) (lf 13490004103)) (lf 6863008549520194945170) (lf 1761367) (lf 17114816731)) (node (lf 14295670933) (lf 69823350956091) (lf 1826911) (lf 3195173)) (node (lf 12953329821) (lf 56630687899719) (lf 135805726957799) (lf 117657408552976)) (node (lf 1433763) (lf 13758931085) (lf 17114718383) (lf 13423149128)))) (node (node (node (node (lf 1106053) (lf 126455917625396) (lf 1106053) (lf 1106053)) (lf 12684992653) (lf 1712209) (lf 67076786634802)) (node (node (lf 9731956871) (lf 117661971955796) (lf 9731956871) (lf 9731956871)) (lf 1499305) (lf 136904298930391) (lf 9408965512754617893054)) (node (lf 1237129) (lf 35738356162593) (lf 17114587355) (lf 3227973)) (node (lf 55528894341157) (lf 1646665) (lf 16712016103) (lf 125354795368476))) (node (node (node (lf 9463472261) (lf 15772074038) (lf 9463472261) (lf 9463472261)) (lf 12819226791) (lf 15101206733) (lf 16712114405)) (node (node (lf 1543675923) (lf 139652339056726) (lf 1543675923) (lf 1543675923)) (lf 9224227824150620029082) (lf 1827035) (lf 3187075)) (node (lf 18143888236565) (lf 1613893) (lf 1859683) (lf 3309923)) (node (lf 56628540137479) (lf 8560262142083443753096) (lf 1007723) (lf 1335363))) (node (node (node (lf 13355835527) (lf 139650862661696) (lf 13355835527) (lf 13355835527)) (lf 12953460905) (lf 14430134419) (lf 16577781943)) (node (node (lf 46732801122309) (lf 136354877866086) (lf 46732801122309) (lf 46732801122309)) (lf 106115557138605) (lf 15101173917) (lf 3277077)) (node (lf 999903581619568790) (lf 125908377247941) (lf 9003074085041038983332) (lf 3277179)) (node (lf 11342749833) (lf 1925339) (lf 139104127590573) (lf 1925283))) (node (node (node (lf 13490004101) (lf 16643981379) (lf 13490004101) (lf 13490004101)) (lf 32988906012692) (lf 51682885648406) (lf 17249050861)) (node (lf 47832446984199) (lf 69823216705591) (lf 69825498701911) (lf 3227943)) (node (lf 15101075617) (lf 56630687883271) (lf 9076870068535266394310) (lf 15771762704)) (node (lf 1925307) (lf 6376005711) (lf 9372022478413690945710) (lf 15302197348)))) (node (node (node (node (lf 1204359) (lf 16912908340) (lf 1204359) (lf 1204359)) (lf 4228259887) (lf 53331750395921) (lf 2007251)) (node (node (lf 13892706439) (lf 14227955796) (lf 13892706439) (lf 13892706439)) (lf 2039989) (lf 123709622493385) (lf 141304359002305)) (node (lf 972865490509791368) (lf 35738289045536) (lf 17114587343) (lf 3342663)) (node (lf 99517413531813) (lf 468414498119122952) (lf 16712016101) (lf 16912711708))) (node (node (node (lf 13221666949) (lf 12885450816) (lf 13221666949) (lf 13221666949)) (lf 16040452239) (lf 14027399313) (lf 16980549813)) (node (node (lf 3025491222364862709779) (lf 15772418144) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 33539064504349) (lf 16846151899) (lf 3260675)) (node (lf 144131132739452940) (lf 46734143692805) (lf 1876069) (lf 3178861)) (node (lf 127005875314855) (lf 647235) (lf 2056427) (lf 14227767331))) (node (node (node (lf 7305658333200028598407) (lf 14228676692) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3959857203) (lf 5704925252) (lf 2056315)) (node (node (lf 10537312403) (lf 16644923512) (lf 10537312403) (lf 10537312403)) (lf 139101174472861) (lf 16980287645) (lf 3277079)) (node (lf 35736342732817) (lf 8412670172896167502018) (lf 61029808365607) (lf 9663963152)) (node (lf 15637749897) (lf 7315529805) (lf 69826438291503) (lf 2064547))) (node (node (node (lf 110512261177481) (lf 17046683715) (lf 110512261177481) (lf 110512261177481)) (lf 1499191) (lf 135804250415303) (lf 69827243663455)) (node (lf 14429642899) (lf 12953575599) (lf 12913288357932669026382) (lf 3195179)) (node (lf 15101075617) (lf 118211393167559) (lf 9076870068535266164902) (lf 10469269532)) (node (lf 3288702989) (lf 7449862223) (lf 1153052362330144976) (lf 16644374648))))) (node (node (node (node (node (lf 286725) (lf 12080144436) (lf 286725) (lf 286725)) (lf 7315365933) (lf 14966972615) (lf 1153051262549885104)) (node (node (lf 86321394720901) (lf 125357748158536) (lf 86321394720901) (lf 86321394720901)) (lf 30239925518358) (lf 9076798002144061472918) (lf 69827176415294)) (node (lf 12282159251) (lf 17114325179) (lf 140202833862871) (lf 3178801)) (node (lf 811043) (lf 127007083520135) (lf 66527500755017) (lf 105563585773596))) (node (node (node (lf 873787397950718084) (lf 109963377180726) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228243471) (lf 114912858284177) (lf 2056419)) (node (node (lf 6493974569610265067656) (lf 123159664394326) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228358203) (lf 136904298930377) (lf 17249050849)) (node (lf 10537361555) (lf 581699) (lf 53332622835744) (lf 3293515)) (node (lf 99517413499013) (lf 119311039013063) (lf 16712016041) (lf 12080930868))) (node (node (node (lf 4764803079) (lf 123158187999296) (lf 4764803079) (lf 4764803079)) (lf 11879702697) (lf 5704933395) (lf 16712130791)) (node (node (lf 1220629) (lf 15301697636) (lf 1220629) (lf 1220629)) (lf 11658630518499585654812) (lf 16980336853) (lf 3178761)) (node (lf 12819112091) (lf 97926681079912863791333380) (lf 486445941139210276) (lf 3285391)) (node (lf 97318121824421) (lf 1679555) (lf 16980484325) (lf 15033720928))) (node (node (node (lf 9731907719) (lf 15301640259) (lf 9731907719) (lf 9731907719)) (lf 12550856883) (lf 14564368581) (lf 17114833147)) (node (node (lf 12147990677) (lf 16913465464) (lf 12147990677) (lf 12147990677)) (lf 7084401006900703232156) (lf 1135030266031079580) (lf 3293467)) (node (lf 1297089471455658000) (lf 1630279) (lf 468430992672604198) (lf 9664225296)) (node (lf 1433773) (lf 15906513101) (lf 16040911055) (lf 12886278208)))) (node (node (node (node (lf 286739) (lf 117659824472116) (lf 286739) (lf 286739)) (lf 15906250925) (lf 14966972559) (lf 811091)) (node (node (lf 112710479093893) (lf 136352864600136) (lf 112710479093893) (lf 112710479093893)) (lf 9076653868811560468630) (lf 136903762043093) (lf 9445881521099733975230)) (node (lf 14429905047) (lf 17114325167) (lf 17114603743) (lf 3277117)) (node (lf 1859747) (lf 7896134315035445444742) (lf 15638257893) (lf 116558702215196))) (node (node (node (lf 2483200005) (lf 125356540198966) (lf 2483200005) (lf 2483200005)) (lf 12819243183) (lf 123709085556937) (lf 1859763)) (node (node (lf 7674638256168252850312) (lf 15772336214) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819341499) (lf 1794139) (lf 17248821441)) (node (lf 14698373275) (lf 1630403) (lf 17248821457) (lf 3211615)) (node (lf 8412526040113556504708) (lf 8560226109437932765320) (lf 893035) (lf 12886237248))) (node (node (node (lf 10134560903) (lf 15772155968) (lf 10134560903) (lf 10134560903)) (lf 11879686313) (lf 14698586323) (lf 17114783959)) (node (node (lf 29139004465157) (lf 139653278580836) (lf 29139004465157) (lf 29139004465157)) (lf 103916399665309) (lf 16980386005) (lf 3244303)) (node (lf 14966841495) (lf 125908377215173) (lf 8707908163813707907236) (lf 3162491)) (node (lf 11342766217) (lf 1794255) (lf 16980484269) (lf 15436374118))) (node (node (node (lf 9731907717) (lf 876611) (lf 9731907717) (lf 9731907717)) (lf 1482805) (lf 52232641470487) (lf 17114816699)) (node (lf 7822230220957683957892) (lf 35738356211759) (lf 53332690034775) (lf 3227941)) (node (lf 1319057) (lf 47833655336967) (lf 131407277777095) (lf 123154966773776)) (node (lf 1532079) (lf 1941709) (lf 16040714415) (lf 14228455508)))) (node (node (node (node (lf 1204357) (lf 12080472116) (lf 1204357) (lf 1204357)) (lf 8707709976289488437388) (lf 53331750412361) (lf 2023669)) (node (node (lf 11745239183) (lf 123159530176596) (lf 11745239183) (lf 11745239183)) (lf 2039991) (lf 15101272279) (lf 141304359002361)) (node (lf 1777815) (lf 35738221944865) (lf 140202699579599) (lf 3342661)) (node (lf 55528894275589) (lf 44535120453701) (lf 15638257865) (lf 126454307012636))) (node (node (node (lf 10000343173) (lf 136351656640566) (lf 10000343173) (lf 10000343173)) (lf 16040452263) (lf 123709085556881) (lf 16712114389)) (node (node (lf 3422724115) (lf 125359358771296) (lf 3422724115) (lf 3422724115)) (lf 1548349) (lf 1794259) (lf 3195139)) (node (lf 33537319477275) (lf 46734412161093) (lf 6913040483) (lf 3342691)) (node (lf 10846928735012479320070) (lf 647245) (lf 1941739) (lf 1597603))) (node (node (node (lf 11208417415) (lf 13422362691) (lf 11208417415) (lf 11208417415)) (lf 11879653521) (lf 14698569875) (lf 16577650871)) (node (node (lf 10182836931262867980292) (lf 16913317990) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 139101174472885) (lf 16980385949) (lf 3162391)) (node (lf 999903581619536014) (lf 117111747289221) (lf 1892455) (lf 3309947)) (node (lf 15637749925) (lf 1053962173398220994) (lf 130307497500845) (lf 16643981347))) (node (node (node (lf 110512261111941) (lf 16644595832) (lf 110512261111941) (lf 110512261111941)) (lf 29140413874196) (lf 47834259308566) (lf 16980484285)) (node (lf 1252030384766599174) (lf 69823216672815) (lf 69825498701903) (lf 3309863)) (node (lf 10805813393) (lf 98530627489893313900199942) (lf 9076870068535266394278) (lf 136349106503696)) (node (lf 1053944579064430754) (lf 7449747535) (lf 16040960177) (lf 15436415078)))) (node (node (node (node (lf 1335431) (lf 139650057355316) (lf 1335431) (lf 1335431)) (lf 7449485359) (lf 53331750363153) (lf 2056439)) (node (node (lf 13892968591) (lf 15772319828) (lf 13892968591) (lf 13892968591)) (lf 1581225) (lf 15101272277) (lf 17249067257)) (node (lf 1269787) (lf 35738154827808) (lf 1843297) (lf 3162443)) (node (lf 95119098552453) (lf 468418346611163144) (lf 15638241481) (lf 139648446742556))) (node (node (node (lf 13221798021) (lf 13087801408) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 15101206673) (lf 16443547861)) (node (node (lf 10134659219) (lf 136354475212896) (lf 10134659219) (lf 10134659219)) (lf 35738221977645) (lf 14967070875) (lf 3293443)) (node (lf 270233571774644236) (lf 55530236715013) (lf 57731139018789) (lf 3309933)) (node (lf 127004935774343) (lf 745551) (lf 1941613) (lf 14228414548))) (node (node (node (lf 1122313) (lf 14362001475) (lf 1122313) (lf 1122313)) (lf 3557187603) (lf 5704925204) (lf 8523833435)) (node (node (lf 12147925139) (lf 2064491) (lf 12147925139) (lf 12147925139)) (lf 103915996946589) (lf 16980222109) (lf 3293463)) (node (lf 53328528777233) (lf 7822338331541218279556) (lf 56631493189671) (lf 11275468816)) (node (lf 8560081976655523119240) (lf 7315497029) (lf 69826438094895) (lf 17046683683))) (node (node (node (lf 13490266249) (lf 17047249022) (lf 13490266249) (lf 13490266249)) (lf 34638307680279) (lf 9076798002144061571270) (lf 69827243532351)) (node (lf 1237127) (lf 140200686117039) (lf 12913288357382577635406) (lf 3244331)) (node (lf 1335331) (lf 127007486189767) (lf 9076870067985174806694) (lf 10940022812)) (node (lf 7315267629) (lf 14027448519) (lf 1153052362330144944) (lf 2064552))))) (node (node (node (node (node (lf 548869) (lf 13087703092) (lf 548869) (lf 548869)) (lf 11879686309) (lf 16040714439) (lf 1007715)) (node (node (lf 95118293082253) (lf 126457259802696) (lf 95118293082253) (lf 95118293082253)) (lf 34088551759894) (lf 9076798001593970114710) (lf 69826371108926)) (node (lf 14429642899) (lf 12819292335) (lf 15101321431) (lf 3211569)) (node (lf 1351843) (lf 127008023109831) (lf 66527500738633) (lf 10469531676))) (node (node (node (lf 1089541) (lf 116560447045686) (lf 1089541) (lf 1089541)) (lf 7449600047) (lf 15101206735) (lf 2056403)) (node (node (lf 7674566190327676371080) (lf 125358687682646) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8254890043) (lf 15101272265) (lf 17249050817)) (node (lf 12550643867) (lf 680003) (lf 6510215200) (lf 3342667)) (node (lf 125905692565637) (lf 128107668906183) (lf 15638012073) (lf 12214255651))) (node (node (node (lf 2617434119) (lf 125357211287616) (lf 2617434119) (lf 2617434119)) (lf 12953460911) (lf 6107619411) (lf 16712130775)) (node (node (lf 29139004465171) (lf 15772450916) (lf 29139004465171) (lf 29139004465171)) (lf 106115557187765) (lf 14698586269) (lf 3211529)) (node (lf 12819062927) (lf 117111747322053) (lf 125909316706469) (lf 3309935)) (node (lf 11342766245) (lf 1794253) (lf 15906676941) (lf 15301640227))) (node (node (node (lf 110510650499207) (lf 15302418532) (lf 110510650499207) (lf 110510650499207)) (lf 12282388627) (lf 14295802005) (lf 16980599003)) (node (node (lf 14295474325) (lf 139654620758136) (lf 14295474325) (lf 14295474325)) (lf 1564735) (lf 1135026967093543068) (lf 3244321)) (node (lf 1319069) (lf 47834058006599) (lf 495453140528185382) (lf 109960827043856)) (node (lf 1417379) (lf 1679557) (lf 16040911023) (lf 1376323)))) (node (node (node (node (lf 548883) (lf 123157382692916) (lf 548883) (lf 548883)) (lf 12684992677) (lf 16040714383) (lf 811059)) (node (node (lf 918828892453707908) (lf 16913072200) (lf 918828892453707908) (lf 918828892453707908)) (lf 1499317) (lf 14564384981) (lf 9445881521099197104318)) (node (lf 118209782145159) (lf 9371810785588751548590) (lf 140202699612375) (lf 3350935)) (node (lf 1351717) (lf 8486430125394151096454) (lf 128108608659657) (lf 117658213859356))) (node (node (node (lf 4630683653) (lf 126456051843126) (lf 4630683653) (lf 4630683653)) (lf 11879702671) (lf 14027432137) (lf 9224480056518695862450)) (node (node (lf 7674638256168252833928) (lf 136353804124246) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685107355) (lf 8255168603) (lf 9482770506747171569856)) (node (lf 981886983818403986) (lf 1728707) (lf 15101206689) (lf 3318163)) (node (lf 1368103) (lf 8560262138234951729288) (lf 909419) (lf 548899))) (node (node (node (lf 13355786375) (lf 136352327729216) (lf 13355786375) (lf 13355786375)) (lf 12953460909) (lf 14295916691) (lf 17114783927)) (node (node (lf 46731190509573) (lf 15435915366) (lf 46731190509573) (lf 46731190509573)) (lf 139100906021045) (lf 15101239453) (lf 3178773)) (node (lf 855771900466610318) (lf 117111478853765) (lf 9003056068993060733092) (lf 3187075)) (node (lf 15637749927) (lf 1925327) (lf 15906480301) (lf 1925155))) (node (node (node (lf 110510650499205) (lf 1925187) (lf 110510650499205) (lf 110510650499205)) (lf 33538661720085) (lf 52232641372183) (lf 16846119099)) (node (lf 1237015) (lf 69823350956087) (lf 69825498701915) (lf 3309861)) (node (lf 1581217) (lf 56629748359175) (lf 131407143526599) (lf 125353990062096)) (node (lf 1925295) (lf 1695823) (lf 140203773452495) (lf 14362673238)))) (node (node (node (node (lf 1335429) (lf 15772057652) (lf 1335429) (lf 1335429)) (lf 1433647) (lf 44535523123217) (lf 2056437)) (node (node (lf 13892722831) (lf 125358553464916) (lf 13892722831) (lf 13892722831)) (lf 1581237) (lf 14564384969) (lf 17249067261)) (node (lf 1777813) (lf 35738289143856) (lf 14967038159) (lf 3211591)) (node (lf 10773132750418740527108) (lf 57729796874311) (lf 15638257833) (lf 15771861020))) (node (node (node (lf 11074084997) (lf 16912924726) (lf 11074084997) (lf 11074084997)) (lf 12819226767) (lf 14027432081) (lf 16980549861)) (node (node (lf 5570207763) (lf 126458870415456) (lf 5570207763) (lf 5570207763)) (lf 35738222026805) (lf 2056411) (lf 3227907)) (node (lf 33537319477269) (lf 55530505183301) (lf 106993846205060452603936802) (lf 3211625)) (node (lf 10847144907794593103878) (lf 630851) (lf 1958123) (lf 13422362659))) (node (node (node (lf 13355901063) (lf 13423370312) (lf 13355901063) (lf 13355901063)) (lf 12953460881) (lf 1744981) (lf 2039929)) (node (node (lf 10182981046450943836164) (lf 139653412798566) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 106115557073053) (lf 16980287693) (lf 3211543)) (node (lf 999903581216882830) (lf 125907840311429) (lf 61029942616135) (lf 3342715)) (node (lf 11879653513) (lf 1679437) (lf 1957999) (lf 16644333688))) (node (node (node (lf 11342585993) (lf 2064451) (lf 11342585993) (lf 11342585993)) (lf 32988905898004) (lf 51682885550102) (lf 9445872513900345131196)) (node (lf 1252047976952643590) (lf 12953575611) (lf 69825364451415) (lf 3326247)) (node (lf 12953329821) (lf 98531217785703672605851654) (lf 8781695141208057757862) (lf 16912613392)) (node (lf 3288703013) (lf 6375989319) (lf 16040927409) (lf 1376363)))) (node (node (node (node (lf 1597575) (lf 105565330604086) (lf 1597575) (lf 1597575)) (lf 4228243495) (lf 12396576851988690042896) (lf 2023651)) (node (node (lf 927837190414786694) (lf 136353669906516) (lf 927837190414786694) (lf 927837190414786694)) (lf 2040001) (lf 136903762026697) (lf 17249067233)) (node (lf 1270064574820999186) (lf 9445602264933595480224) (lf 53332689952801) (lf 3195211)) (node (lf 125905692598437) (lf 468418346611146760) (lf 15638241449) (lf 1376291))) (node (node (node (lf 7231862348606289805445) (lf 109964048269376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35737416605713) (lf 1728595) (lf 16443547829)) (node (node (lf 12013707411) (lf 16913268832) (lf 12013707411) (lf 12013707411)) (lf 35738221977629) (lf 15101288661) (lf 3318163)) (node (lf 10537361549) (lf 55531042086981) (lf 486445941139456068) (lf 3342701)) (node (lf 6715398561535624495238) (lf 745539) (lf 1639370194860933196) (lf 14362001443))) (node (node (node (lf 40133315338247) (lf 14362894422) (lf 40133315338247) (lf 40133315338247)) (lf 3959873587) (lf 46734747664404) (lf 8523833403)) (node (node (lf 14295408787) (lf 2064619) (lf 14295408787) (lf 14295408787)) (lf 139100905971885) (lf 1135030266031145164) (lf 3326231)) (node (lf 53330676293661) (lf 8412634141899923931268) (lf 61029808136231) (lf 98965710602256)) (node (lf 368675) (lf 5167947789) (lf 13503516619794991923246) (lf 17046986878))) (node (node (node (lf 7379454313395251101828) (lf 116561655005256) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 34638307581975) (lf 8191327264458147414166) (lf 69826438225983)) (node (lf 1761431) (lf 17114341567) (lf 123710025195735) (lf 3260715)) (node (lf 303139) (lf 113812943986823) (lf 1908841) (lf 11275567132)) (node (lf 4094009381) (lf 14966989007) (lf 1071986469257216176) (lf 17047027838))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c2331c5b30cc5 0x13c423848eb86d6 0x110423948ed86e2 0xbe417e81f491df) (w 0xbf6304868485f3 0x11f2478c5990759 0x11da479c64d0a2a 0x18642a948f586d6)) (q (w 0x18b42ba454d8a9a 0x189c34445538c46 0x182c14148f78c42 0x23ee308847291f3) (w 0x117247ec2590505 0x193424048ff8882 0x50a481c0ff1203 0x92482c12501c2))) (q (q (w 0x1212483c0f901fa 0xdec23fc47f0c42 0xd3c23449098a06 0x8cc14481c29217) (w 0x213c15087e4921b 0x206c2e28810921f 0x244e14b87e49223 0xbec0fa49158532)) (q (w 0x14d42b042f785ee 0x24662208470922f 0x1c7a48dc29f121d 0xa743fd491d8ea2) (w 0x53a487c90f1236 0x18d432c491f85fe 0x248e14d87fa9243 0xc340fa49258532)))) (q (q (q (w 0x220c2508894924f 0x129c24e887e9253 0x1a5432c49299252 0x220c24b88a49257) (w 0x12542538880925b 0xe0c02d492d925a 0x24c63068542925f 0x2102499c5c50a91)) (q (w 0x207a49ac83f0942 0x1f8a49bc7e50526 0x24de49b8291053a 0xe0432881bb0af1) (w 0x24ee1c084829273 0x247a49ec5070901 0xa8440c491f82de 0x2506492893f8fc2))) (q (q (w 0x12124a1c6650ced 0x121632685190706 0x66c0d088c703e9 0xe0c23f419b830e) (w 0x251e1778684928b 0x3d24a4c5811169 0xa743bf494b8dae 0x884140494d8f0a)) (q (w 0x59c0a84221844a 0x253e12c8274844b 0x227a35fc6bf0db9 0x1f8236ec6310c72) (w 0x254e4018951853a 0x1cbc3924955922a 0x255e0f183c10e02 0x924acc5eb03e9))))) (q (q (q (q (w 0x1b0c381495b8706 0xbf4238470383c6 0x257e307854292bb 0x240a4b0c2e70635) (w 0x59c08d49038a32 0x1b663a586d892c7 0x25963f082931001 0x259414c828f0fc5)) (q (w 0x1dfc149878292cb 0xebc1f083b092cf 0x1b7e36186de87c3 0x21d63eb88750049) (w 0x20c63fb82931061 0x25a614982a11069 0x256a4b5c30303e9 0x110422f495b865a))) (q (q (w 0x25be27f894492db 0x11fa4b8c1790235 0x197434249738a0e 0x25de308845e92eb) (w 0x14c2380c70103c5 0x17ca4bcc1710a1a 0xf9c1ea497b880e 0x25f629884050966)) (q (w 0x241a4bfc2fd08e5 0x241e07f87c110be 0x26061c3837d1101 0x9644c1c2bf04e5) (w 0x261e12c8272930b 0xc6a4c4c0790235 0xbbc140498b85de 0x263e1a6854e931b)))) (q (q (q (w 0xeca337c66f0c5d 0x264e1a38991885e 0x11c24cac61104e5 0x24743a0499789e6) (w 0x266e2ef89998782 0x251a34ec69d0cb1 0x267e4c6899d8c16 0x14924d0c2bf0639)) (q (w 0x199434449a382c2 0x269e3a586b6934b 0x7d24d4c0110dfa 0x1c82167c2cf05be) (w 0x269e1e08011134e 0x1c824d5c25904e1 0xce422d49ad8e96 0x26c62208996935f))) (q (q (w 0x15224d9c1610a4d 0x96414049b58ba2 0xb4417181f4936f 0x544158830e9373) (w 0x1b0c36049bb82aa 0x1b0e06284628d83 0x26f622d860d0a7d 0x15224dfc2650c5d)) (q (w 0x26da4e0c45b0666 0x199c31749c385de 0x271e068845c938b 0x1a224e4c60b0501) (w 0xce441f49cb8a32 0x173c1ea49cd908e 0xcb430185fd07fa 0x180c10685fa939f)))))) (q (q (q (q (q (w 0x2746185868a841b 0x9c24e9c66d03e9 0x144424049d5856a 0x2766209852693af) (w 0x1ade35c86b70021 0x152235cc61108b9 0xce423149db8c66 0x9d24efc83f13bb)) (q (w 0x49c0a946b98d72 0x278e19c839a93c3 0x279640483391021 0x7d24f3c9d90bfd) (w 0x26a40f149e98372 0x27ae20e85269353 0xa0237ec6fd03c5 0x1c841e049ed8c1e))) (q (q (w 0xb1e16381f48e43 0xb3616e82cd03e9 0x7d40df8669137d 0x180c106822b0392) (w 0x17142a542dd8312 0x27be1f185fa937f 0x1a124f8c5d30a95 0x1ac400849f38c16)) (q (w 0x10ec05646b18d66 0x13ac18586928d67 0x274e2dd89d293eb 0x27de33585130d25) (w 0x11d24fcc6650d15 0x96414249fb8882 0x27fe279847693fb 0x11d2500c3590a9d)))) (q (q (q (w 0x13cc2914a038c22 0x268e20e89a2940b 0x281e3f784f30ffd 0x1a4a504c1250185) (w 0x34447f4a0b860a 0x283e03680a6941b 0xa12508c0770159 0x3441394a1381de)) (q (w 0x285e2258480942b 0x13f41e0891d0e59 0x24760428a0e89fb 0x11d2505c66d1415) (w 0x57c2914a0f81de 0xb1e16982c69433 0x2482169c2551421 0x63c13b49218946))) (q (q (w 0x286e22584689423 0xf9630183e50bf9 0x287623a860d0ac1 0x7d250fc0950159) (w 0x140c23e4a218be2 0x114427f847c9447 0xb5446f82c6944b 0xb2416b81f4858f)) (q (w 0x289e286868c8593 0x28a62ec85db12ad 0xeca515c60d0ac9 0x14e42ba4a2d8872) (w 0x28c625c812e945f 0x14c2519c39508b5 0x140c2984a358a0e 0x28ac23a4a37884e))))) (q (q (q (q (w 0x28ee1b285649473 0x11d251ec5c50ced 0x3ac2344a3f86d6 0x290e32585789483) (w 0x1a22522c333073d 0x19442be4a478bc6 0x19042258a409493 0x1b0636080109497)) (q (w 0x15e2526c64b0ae9 0x293e29c858d0ca2 0x25aa528c09502a9 0x14d42b143098612) (w 0x294e282890092d7 0xdac52ac5350ac9 0x29664e9868a94af 0x296e21c85950761))) (q (q (w 0x297616c82cb03e9 0x11a252fc5390ae5 0x17ac4e94a618072 0x1c4a531c6910d1a) (w 0x1c4e1a283c1135a 0x178c505892714c5 0x18942a849ad8c96 0x7d4182868c94cb)) (q (w 0x18743484a6793a6 0xce4465468f8d1e 0x62c1354691911e 0x17ce2db85f284d7) (w 0xe3a1c8c32d0721 0xcb41c6438f865a 0xd6e195835a871b 0xd721b1c32b06c5)))) (q (q (q (w 0xcac1af435d8656 0xd86195836086bf 0x6fa484c4911211 0x6240e141bf8312) (w 0x7060c481c08387 0x6b20d5c1870355 0x62448641ad830e 0x25ee2db897a921b)) (q (w 0x16fa525c48f1495 0x16b42e145bf8b5a 0x17062d685c08b87 0x6da0dac1810369) (w 0xc8c1a241b78302 0xdd61928374868b 0xdda1bcc32506f1 0x5fc0cb4377864a))) (q (q (w 0x17862d785e0832f 0x14da2efc5af0bbd 0x5fc0cc45378b62 0x121608584848333) (w 0x27c24c7c63d131d 0x5d448e49f18c6e 0x280631e8a00923b 0x295a320c6411481)) (q (w 0x195c48d4a418b06 0x25f6195897c9237 0x28a24e7c1e9139d 0x1af40084a298b5e) (w 0x1ad635a80108d7b 0x78a008c6bb0021 0x1bec0f146bb8df2 0x78e37f81e28df3))))))) (q (q (q (q (q (q (w 0xf0237dc71d0781 0x1c8c1e046ff8e3e 0x1c7e39283c08e3b 0x14da1e0c7270781) (w 0x1ccc29b47238e6a 0x1c963a986628a6f 0x198a393c7570cc5 0x1d3433147338eaa)) (q (w 0x1b563a786d48cc7 0x1bea35dc74f0d75 0x1d3c33146fb8e9e 0x1bae3a886ea8cc7) (w 0x1be235ac7510d69 0x1d4437f46f98ea2 0x1b463a586d08dff 0x1bca376c74b0dd9))) (q (q (w 0x1d143a146f38e96 0x463a280108e6b 0x1c720f1c74503c5 0x1cbc365471d8e8a) (w 0x1b9639786e48d97 0x1af238cc72f0e31 0x1cbc38f46bd8e5e 0x1bde38786f68e3f)) (q (w 0x92364c70f0d91 0xf2c012470f90e2 0xcbe19780248797 0x92195c32b0049) (w 0xc84012472f8f62 0xcb619680248643 0x92198c3310049 0xf4401243c5878a)))) (q (q (q (w 0x1d0e3f4802487a3 0x923a2c8670049 0x216c012474b90ae 0x1d3e41e80248e9b) (w 0x923a8c8790049 0x217c012475390fa 0x1d5e41180248eab 0x923d8c86b0049)) (q (w 0x201c01247e990c6 0x963c48024900f 0xf52011c02307a9 0x641ea47898f6a) (w 0x7e00f83d48033 0x1c3a1eac7d30f11 0x5f4397470f8fa6 0xc863d983208e5f))) (q (q (w 0x1c8a198c18d0661 0x61429b4723830a 0x1d0e3d087428a6f 0x1d2a3a2c7c90e89) (w 0x1ef43a6474b8f72 0x1d3e3d6874e8e9b 0x1d4a3a8c7db0ea1 0x1f043aa47538fbe)) (q (w 0x1d5e3d487568eab 0x1fa23c4c7cd0f61 0x1e9440347b18f8a 0x963be80248f6b) (w 0x1e6a3f4c95f04e1 0xd341d94807857e 0x20f621c88238b3a 0x6400f802310e9))))) (q (q (q (q (w 0xd441d9485791b6 0x15e242dc59d0872 0x17ea42fc1bb0ca6 0xec2431c5c70866) (w 0x255a433c4390b4e 0x150c2d681fd07ba 0xdac409486b8a82 0x178c2fe48719012)) (q (w 0xdb435b48798b2e 0x21f623984770892 0x295e44885871199 0x29a641685871049) (w 0x29ae44b858710fd 0x29b640485871021 0x29be4658587111d 0x1a0a538c1bb0ae9))) (q (q (w 0x189432d857d0bae 0x8b411b80a494e7 0x111422189a6846f 0x29d64bb8272934f) (w 0x25d253bc6650d19 0x41c061497589de 0x4941318a7988a6 0x98414140e181c2)) (q (w 0x29f6277852294f7 0x29fe326851914ed 0xbfc540c64d14ed 0x215a541c69b0a32) (w 0x1d3a542c5170a22 0x2a1e00c801f0046 0x238c00c801f0ea5 0x21403780ae9513)))) (q (q (q (w 0x2a3634d8a769517 0x1f1a547c2ff063d 0x2a460bf81850a82 0x184a4a2c10b1289) (w 0x145c23f4a9384be 0x41c0858874952b 0x2a6621d8a8a952f 0x2a6e10d821d0d05)) (q (w 0x2a76193832308b5 0x120a54fc69b1285 0x170a550c655021a 0x2a8e2d686fb0e76) (w 0x86c10c89c91535 0x2a3e3508a8e9393 0x1ca620f86fb0e51 0x2a6e328838108f9))) (q (q (w 0x2692552c1fd0b85 0xc2c53b4aa78d2e 0x2a02555c6971553 0x8641434aad8d2e) (w 0x1242b24aaf8436 0x87410c896a9563 0x2ace29a854092d7 0x1174231833f134d)) (q (w 0xfec2b04ab5953a 0x11c5584ab787ee 0x193428c868c9563 0x207c55cc6650616) (w 0x23a255dc85110a6 0x178c3014abd8a32 0x2b0629a853e957f 0x2b0e43b86a71075)))))) (q (q (q (q (q (w 0x1cfa562c10d0519 0x2a962d68aa50e06 0x2b1e2d985af0d01 0x2b26175865f0d09) (w 0x2b2e34b86a710a5 0x2b2c42886a111d1 0x165421d85fe9597 0x2b3e1c08572959b)) (q (w 0x2ac2568c5e30b2a 0x10ec1d64ad38a6a 0x14941fa868095ab 0xf41954ad789ea) (w 0x8c00f874495b3 0xf6422d4adb8032 0x2b7e2f1869295bb 0x2b86225848b1275))) (q (q (w 0xb1e16a87db058d 0x2a1a16ac18715b1 0xf6c4de4a87909a 0x16c429f43db87b2) (w 0x197c34145ad8b5a 0x48e091813c95b3 0x4f623483e709c9 0x250a571c5e91349)) (q (w 0x18ec16f8ae58b9a 0x2b9e1f3803e85bf 0x1dda574c32b08d1 0xcb2575c75909b6) (w 0x93c18f4aed8046 0x1a8417f816b14c6 0x2bbe3a485de82d7 0x15d210ac5cd0429)))) (q (q (q (w 0xb7a578c5950bc6 0x7c3aa4af38d2e 0x2bd645680230032 0x1a4a57bc4190a4d) (w 0x43c2414af98c4a 0x121a57dc6550706 0xae418c4afd8896 0x2c06221845a95ff)) (q (w 0x2c0e26e84c910ad 0x2a1654b8a8508fd 0x298a4cec99d0505 0x296254bc6a105f2) (w 0x1a84127824705f2 0x2c1629a854294b3 0x10423a3c7470bbd 0x112c54d4b078846))) (q (q (w 0xd9423f4b098916 0x2c361c083b09617 0x10bc42b4b0f8b2a 0xf9c1af4b118846) (w 0x19a433b4b1388d2 0x269411c8a66962b 0x19da16fc2df1502 0x7d41678b178b9a)) (q (w 0x11a4199839a9633 0xb5600f82d49637 0x2c7634486250ae5 0x121a58fc30d14c5) (w 0x13bc38f4a3b9476 0x13bc3904b2189ea 0x10542924b2389ea 0x2c9e2eb8686964b))))) (q (q (q (q (w 0x2a2647180231511 0x2a1a594c51910f5 0x149a595c5110a2e 0x91c0fa4b2d8836) (w 0x18ac2bc424f849e 0xe0c5764b2f890e 0xd2c1d94aed86f6 0xf841b183ae9663)) (q (w 0x2676177899c9667 0xcb40c589c507a9 0x60c4c649c58662 0x10ec1d84b358302) (w 0xe41d4406780ce 0xd8c1d44b378762 0xd2c21883aa9673 0x43c23f406f80de))) (q (q (w 0x114c197410f8706 0x7d4182868a9677 0x2cf6128824913a6 0x2cfe2f5830d0d15) (w 0x1a7259ecb3d0c05 0xfdc292469d8c86 0xc6a5a0c4150732 0x2a7442c496b92d6)) (q (w 0x2d1628c86929687 0xe625a3c18f03b9 0x2adc292436986d2 0x2d260258374956f) (w 0xa025a5c1c303b9 0xa125a6c2ed0362 0xfc42b04b4f8366 0x2ade55b8b5187ea)))) (q (q (q (w 0x2bc04980850e9d 0x1d042f04b53815a 0xc8c1cc885496ab 0x178c2ff4b57864a) (w 0x143c23e4b598b2e 0x2b463268ad096b7 0x15b62b68407071d 0xf1e27483c709c5)) (q (w 0x23a271c0f3036d 0xce05580ad0066 0x23e28584210a61 0x11a2274c4090721) (w 0x1ac3a14b5d8c6a 0x2d8632789f896bf 0x29625b1c4eb08e1 0xe3a52cc64b0bc6))) (q (q (w 0x3fc49e4b65809e 0x3ec3a1493d892a 0x2da6081848096cf 0x16411a85710381) (w 0x15c634d89f88383 0xcba032c0650e85 0x13ac4a24b6b80d6 0x1fac2c287f496db)) (q (w 0x2dc635387e496df 0x1c4635887110689 0x2ba5b9c6a10d1d 0x28ac4754b75810e) (w 0x2dde2e287f29457 0x120a5bcc5390a95 0x95c3ae4b7b8896 0x2dfe1018aa296fb)))))))) (q (q (q (q (q (q (q (w 0x150a5c0c6ed0e41 0x13b42914b838672 0x2e1e21c8530970b 0xd042314b898922) (w 0x6040c182808683 0x2e3607f84809717 0x28625c7c99710f5 0x17ac3474b9189e6)) (q (w 0x2e5611d81549727 0x78c3924b978d1e 0xbbc17481f71733 0xc64138831d05da) (w 0x21b43d782bf02be 0x14fa5cdc259077e 0x16f42e288650b0e 0x216a5cec3290646))) (q (q (w 0x192c56f485b80e6 0x17842b4886915bf 0x21ec19483bb064a 0xc9c1928a0e8777) (w 0x2041608138941f 0x1c9436781e301b2 0x9f43098b9b0cc6 0x1ebc193832508ea)) (q (w 0xca4007800710da 0xbb408e8081877e 0x20209cc2e905de 0x20617482ef05da) (w 0x192c2f7837d0ae5 0x136c09c87868cc7 0x8a09cc85910ee 0x625cfc86f09ae)))) (q (q (q (w 0x25c5cf832109ae 0x4e43b2816d02aa 0x21dc50782e710de 0x136c3c3815f10b2) (w 0x1e1a09cc85910ee 0x4e2507c15f09b6 0x4e6193832516c6 0x184c39287350775)) (q (w 0x11d4275827d04fe 0x4e443b86651232 0xbb417782e910f6 0xca4193832505ce) (w 0xa643f34139877e 0x136c3c382bf100a 0x192c523427d8632 0xc9c19289968777))) (q (q (w 0x9f613e8b42877f 0x20ec5a18a0f0272 0x4e643b88210972 0x2a4a13ec27d10ed) (w 0xa9e1948327054e 0x1cd6225848f1205 0x1b408d848f1685 0x1d94092832101c6)) (q (w 0x5640af81610f0e 0x2ab443b4a4781fe 0xb9c177887b1652 0x20ec4308a4704fa) (w 0x964309427d90ba 0x2a4e1948327148f 0x2084430813904f9 0x9f63288ace8273))))) (q (q (q (q (w 0x2b3e193832508e9 0x2ca601180190641 0x21da5b1c69f12f1 0x4e609c8b9f899a) (w 0x9645d0c0d11305 0x4e609c8b429747 0x120a51ec6371479 0xa743f34ba58ca2)) (q (w 0x194449d41398272 0x2e9e1a684689277 0x1a3a5d4c50d0d1d 0x2ce25d5c5e90a36) (w 0x196c3094b39966e 0xc625d6c329064e 0x199459f4baf857e 0x2ece17783169763))) (q (q (w 0x120a5dac4290a61 0x12025dbc481080a 0x26225dcc647091a 0x168c34e498982da) (w 0x2ef617783189777 0x2ba5dfc3e708d1 0x1c1c1204bc184aa 0x2f16567885c9787)) (q (w 0x2f1e32285930cb1 0x2f2623e80570901 0x2f2e085838908fd 0x18c432384990cb1) (w 0x13741ae4bcd8d46 0x124c3558658979f 0x15424144938c8e 0x1aae15087e680ab)))) (q (q (q (w 0x2b410582b1124d 0x5b404980a702aa 0x104c20e805d0eca 0x1ecc1928b570736) (w 0x82e42a832310de 0x192c2f181bd145d 0x161c3f3886910ca 0x13ac105857f0b0a)) (q (w 0xc94567847101de 0xc945c78855064e 0x1a5c43b420b864e 0x206040831a924f) (w 0xefe1df892710f5 0x148a517c63d174d 0x7a5c7c48b16da 0x10740414ba78a2e))) (q (q (w 0x2e3c42a85270276 0x1b4c36582bf01b2 0xa9c0fc81e30e02 0x1ebc18d83191392) (w 0xedc007800710da 0x1e1c42c82ef023a 0x217454e885909b6 0x1e1c26d8b42801f)) (q (w 0xc44357800f02be 0x2e9a041c87b0a3a 0xe0c26b847f097a 0x20e0418ac281b3) (w 0x20a06cc10101b1 0x1aac09c83bf124e 0xabc51840839042 0x36442a8b9d0cee)))))) (q (q (q (q (q (w 0x196c43b863909b6 0x123c14b88051526 0x3665a1801b10de 0x11ac43b8a0f001d) (w 0x3c39a887a801f 0x4e45a180d91076 0x20c41086ab10e6 0x36603487e6801f)) (q (w 0x12e426b809b003d 0x21dc41d82ff02aa 0x1e1c12c8273057e 0x31407580e7100a) (w 0x3ae07e886f0236 0xc640d082bf1009 0x6bc13f886503ba 0x15842b4857f0b02))) (q (q (w 0x8f43f385e310d2 0x1e1c3b285d70102 0x59c0b6883b0d1e 0x3ac0ac816f028a) (w 0x2b3c42c811d0652 0x13ac4cb887b01b2 0x206193832508e2 0x216404084a10415)) (q (w 0x4e4007885d153a 0x20c41086ab10e6 0x2062098520801f 0x2182041c385075d) (w 0x3e5a1800f099a 0x2f1206cc0c51309 0x3b2075c0ef0202 0xeaa076c11b052e)))) (q (q (q (w 0x21da08ec42d0692 0x94c302400f801e 0x4ee2cf87e68273 0x37413184530185) (w 0x25bc00f40dd81f6 0x1f41d941459212 0x2ca2105c5a703f3 0x171458a4263803e)) (q (w 0xabe5cf8b42854f 0x14c2131c86f04c5 0x8b430043bf8a16 0xe0c08e8144897b) (w 0x46a08ec06b0202 0x113c517414581de 0x15a629c854e889f 0xe6a365c05d0235))) (q (q (w 0x1a3a369c323064a 0xeaa3d7c3ff0802 0xe042bd486d80e6 0x5ec29849278ca2) (w 0x283e177828292df 0xc82518c4511791 0x114c49d4acf81be 0x10dc04480ae962b)) (q (w 0x19941708a3c9653 0x2e3e21186029687 0x100630284010bf9 0x2ec2385c6d10e15) (w 0x1a5c16f4b9f8d2e 0x2e9e062898685bf 0x108c2ce834d0751 0x63c2a64bb186f6))))) (q (q (q (q (w 0x3144a7813b178b 0x20845258469100a 0x17f25e4c44b091e 0x29741238bd18bda) (w 0x2e6c41d8ac3147a 0x1ecc12c8a93175a 0x1714157886110de 0x286441d4a939042)) (q (w 0x3ac23f829709d6 0x2a4c40280dd0796 0xabc430800f0f66 0x20140af89a081d7) (w 0x17ec06e823d1586 0x101c1fe83210bfe 0xd6409d80eb0712 0x218400785c51792))) (q (q (w 0x136c3c38639055e 0x135c2628263091e 0x21ec0af898a801f 0x17ec11e86971586) (w 0xff442a8b9d0bfe 0x2184410837b080e 0x3763558873055e 0x170c39f86c900c1)) (q (w 0x150c5ab8203083a 0xe4c2c3853f0da6 0xca4191800b000e 0x21cc1578861076e) (w 0x1f43f340078d56 0x1c42a84230762 0x169c3f3400b81ba 0x374003885481bb)))) (q (q (q (w 0x123c00788650016 0x1e1c26b84c504c6 0xc7441d400789b6 0x1d9415a823d04ae) (w 0x107428f86770c02 0x1a5c33285e90826 0x16f443d885516ae 0x14fc4cb847101ba)) (q (w 0xc942bf813b10ca 0x21841948323064e 0x17a42fd400b855e 0x21ec209800f8d2e) (w 0x2e7406ec9970732 0xc8c19383250b0e 0x1aac43982af10c2 0xc9c19280dc81d7))) (q (q (w 0x171415788610646 0x201206ec0eb10ca 0x14e42a581a11526 0x3742c287e710d2) (w 0x21cc07588650b8a 0x28ba06ec00b0d56 0x18ac1bf8037159e 0x15242a683a90766)) (q (w 0xec201bc4a1069a 0x1f9c434807d06fa 0x3ae35588730b02 0x108c31c85c5006d) (w 0x16f4007887a806f 0x2194075853f132e 0x21542508423006e 0xc9c192800b01ba))))))) (q (q (q (q (q (q (w 0xabc43083290646 0x57c18c400b8c72 0x1c005885c801f 0x1e1c26b84c504c6) (w 0x2162003c87709b6 0xc8c193800708b6 0x2e22889d6800f 0x1f9a01bc4510901)) (q (w 0x18ac2a440dd8526 0x4ee06f844e81d7 0x153206ec0dd000d 0x18dc49942638b92) (w 0xdfe32a828c855f 0x2aaa1dbc655142d 0x175c4fc444f8c9e 0x141434446ab8c9e))) (q (q (w 0x1b4e2848ae28d93 0x1d323b2c8fb0509 0x227400f80190046 0x12041c58b3a8f0f) (w 0x26a2410c65108fe 0x2d3414282e90166 0x13c1c8485d8502 0x21961d483b3080e)) (q (w 0xee01d846706c5 0xe32434c64b0ae5 0x21ee2ba85770ca2 0x15ea47dc65115c1) (w 0x255a499c5e30c96 0x6aa4d4c2f305ea 0x88c0da49d7807a 0x1b0250bc5610aca)))) (q (q (q (w 0x4ba549c0cb01a6 0x1a6451342b18562 0x1084216801e944f 0x2aae1848b60885b) (w 0x2b0e326845116b5 0x542567c0fd12c5 0x125423f42b18562 0x12bc3934ae18206)) (q (w 0x9cc4778a9315c7 0x27ec220855d0c26 0x2cec15e8b989677 0x11042ae8613095e) (w 0x11d259dc8ef13f6 0x2d5e07982850096 0x25fa5adc3f106ed 0x23ba4bfc2ef09e6))) (q (q (w 0xdac2b24b6189e6 0x2e6e17383189733 0x2e660c281811731 0x2e0a5cec4a30c81) (w 0x2a425d6c18502fe 0x13ac2394bc98b7a 0x16f42a04bd38d26 0x2f5e1c08a4e97ab)) (q (w 0x1f2a5ecc44108b5 0x6041b2838114aa 0x2f6e2e5894294ab 0x6400f80230e5d) (w 0x2f761738a7e8e5f 0x2f7e2f1864b13f1 0x1d6a5f0c2990f3d 0x104c21d852502c2))))) (q (q (q (q (w 0x16f42e28a908eb7 0x1edc2d3875b0bf6 0x15945cc85d708de 0x1d6e0c281810ac6) (w 0x121a1f4c3e906b9 0x1cba548c6930c4e 0x1cbe3e785110a2e 0x17825ccc0ff1275)) (q (w 0xa743cf49999332 0x15d4203838c97c7 0x17a45c7485f90be 0x2f962c38bac971f) (w 0x135422e80d10ef5 0x11043ec8be10f46 0x1f1c2c0875a97cf 0x1a5c5ef8a3d0f96))) (q (q (w 0xa144e182e70fba 0xa743d387ab1716 0x9c415a879f0526 0x196c3ec817f0302) (w 0x1f0c0c281830c26 0x2f843d187d517ce 0x60c13a475b8882 0x2f9e5f087a302fe)) (q (w 0x1d6c5f4c2a10f3d 0xafc26d877a8eb7 0x1e7c138829d0f56 0x1f643ad87bb02fe) (w 0x1d6e0c18be10f46 0x46a5f5c5eb14b9 0x1c2c06b4bed80fa 0x77c0068005058a)))) (q (q (q (w 0x1974309400583c2 0x77e2098524801b 0x284a0f0c365075d 0x1c2e3d381830302) (w 0x16043db893b0f95 0x1cbc2404a138b0e 0x1c2e3ad87bf0e16 0x1eda5f7c2930f3d)) (q (w 0x1d6c3df8bad14aa 0x1c2c08184831426 0x18543ad87bf09ba 0x1dec31b87c70c36) (w 0x2fa43ea827501a2 0x18e43dd817f0306 0x1f52385cbe10f46 0x24e2509cbe917ca))) (q (q (w 0x3ec58a49398a72 0x40c14287a694ab 0x1efc0c1818101de 0x2fbc3d34b158eb6) (w 0x1efa5f8cb8b17df 0x19da53fc75b14fe 0x1e8c0bf818313aa 0xb724eac5cb17c2)) (q (w 0xa4c02c81c107c6 0x189c3148483051a 0x1cbc32a89d50c4a 0x29fc3ee82ef0f4e) (w 0x1c2c3ad87bf0f9e 0x2f8c3d58bf105ce 0x1f741778bee8383 0x2f8c3d582e7155a)))))) (q (q (q (q (q (w 0x1d6c3df81c117e2 0xf41ae41c1962a 0x152c2a484dd051b 0x28f4312863705bb) (w 0x3443bd8271056a 0x2f943e385c517ce 0x123c24b87bb0f6e 0x1efc0bf81830382)) (q (w 0x1e8c5f487d50eb6 0x125c49d41c197c2 0x1f741738a809277 0x1efc0c08b35136e) (w 0x27565f087a30eb6 0x189c51e8bc90ced 0x9c43858481056a 0x1efc0bf8183162a))) (q (q (w 0x15fc5f087a30eb6 0x2c2c2b2470b8382 0x1c2c32887cb162a 0x1d6c3df81850302) (w 0x28f2385c1c10afe 0x3443e3877b05b6 0x27545f387ab17ca 0x1e8c30e86550f4e)) (q (w 0x1f543ad87bf17c2 0x93c18f47d597d2 0x1dec31b82a702ee 0xb9c06882b50f8e) (w 0x2e2c13a82711426 0x5f40c189d50f56 0x2f843d1817f0f9e 0x125c3db848f0f76)))) (q (q (q (w 0x5f63ad87bf0e16 0x16343138a3b0f95 0x284c15a87c7147a 0x5f43d3810304e2) (w 0x6140bf81830302 0x7042bf8be10f46 0x1eec24b87b70faa 0x1c2c3ad87bf091e)) (q (w 0x167c5d687c682fb 0x137439741858afe 0x2f843d182bf0ef6 0x1c2e0be875b0f7e) (w 0x6160e081850f3d 0x61400281370a45 0x9d40be84eb0e16 0x1e8c0bf87d904e2))) (q (q (w 0x1e7a002c18317c2 0x70400287b70b4e 0x141c3e140058fb2 0x1efc3ec817d000a) (w 0xa4c3d340058eb6 0x1eac0c18181131a 0x1a5c002417d853a 0x1e7c3ec817d0fba)) (q (w 0x5f61948536800b 0xea0bfc3290e45 0x112c5dc403b87ce 0x60e34b8bde8303) (w 0x295209dc4a10275 0x126c41e4185892e 0xca62c08ad28383 0x216a153c637054d))))) (q (q (q (q (w 0x1a5c5a14537894e 0x1c8e2458bb08e17 0x2aca397c5911271 0x125c08e475b8b02) (w 0x1dee30e8a72823b 0x2d4a3cfc63b1631 0x187c2bd47a382d2 0x193416f45778aee)) (q (w 0x1dbc2c0877085bf 0xb5601182d48af7 0x18542f785090d11 0x65413a47718c2e) (w 0x1eae22089ae8f4f 0x2692388c0050e21 0x13543c247b78d32 0xa361f3828c8f77))) (q (q (w 0x193c55447bf8a96 0x86c4f685628f87 0xdac2b047c7843a 0x2b6a3e7c5350f97) (w 0x10c0da47d5918e 0x1f762ca83ae8fb3 0x1cb637f872d09f5 0x20f63268451090d)) (q (w 0x5540ab8167025d 0x3c4130828490b7 0x1ac436780d49273 0x57429349d5800a) (w 0x15f42db8a2093db 0x80c2e14a138c96 0x288630685430a7e 0x275234ac6951349)))) (q (q (q (w 0x3da51dc0f101e6 0x29561418281008e 0x136026804f08fd 0x289632883811449) (w 0x29ce32e84f70d01 0xdda53fc8f90d05 0x161c1cc4aa98e36 0x10d42148018955b)) (q (w 0x2ace34c87c2886b 0x21aa514c0051451 0x14358486b800a 0x4600280108d63) (w 0x269a35ac0050d69 0x1436049a7800a 0x1ade00286b68d83 0x1c0235ec0050d79))) (q (q (w 0x143814701800a 0x1bf600286fc8e07 0x1be235dc0050d75 0x140f146f9800a) (w 0x21f6002887c83c7 0x255a55ac0051569 0x145524957800a 0x2b6e0028b3a954b)) (q (w 0x26a242ec00510b9 0x1454949a9800a 0x128c24788ae800b 0x1af437a81b69527) (w 0x20b42c0882e9617 0x2c661498836962b 0x1c024c7c59d131d 0x8fc4ab4b358d7a))))))))) (q (q (q (q (q (q (q (q (w 0x10743bb47298e52 0xf742e14b3b911e 0x66435e86ee87bb 0x1bf437981b49687) (w 0x1a56321869496a7 0x1a1a5c5c4f90d0d 0x7c3d84bad89e6 0x2ec645d80230032)) (q (w 0x2ee62e5842f0bf5 0x12025e4c6c10781 0x42622986550212 0x2f7e33b866709c1) (w 0x27a25f0cbeb0ae1 0x40c1db49e98312 0x20841c7847e876f 0x9cc0168b4297c7))) (q (q (w 0xd9c2384b4384e2 0x140bf4be589f2 0x252a5f3c36b06da 0x64c138494b8d6a) (w 0x6f41c5857897d3 0x2cc4ea4beb8ca2 0x13c4276872097df 0x2fce19a8bc897e3)) (q (w 0x1fe25fac1bb0af9 0x6fc2be4bf784a6 0x2fe62a688c6837f 0x15d2538c65314e1) (w 0x1642b94bfb8b1a 0x2ff62dc85b70aea 0x16d42dd863b0ced 0xd3431e854897ff)))) (q (q (q (w 0x237a600c5b90b6a 0x37c3874c038c6e 0x301e2d08c00980b 0x2aa2604c36b0731) (w 0x136c3cb4aa98d82 0xb1c5ff4c0b91be 0x1522163c8df03de 0x184a4ebc54b13ae)) (q (w 0x3c42394c0d8892 0x15c63258570981f 0x6c02b805310b5 0x15c02989ba9823) (w 0xccc19c8bf89827 0x16ec4fa4bf98b6a 0x5a409749f58b6e 0x15c0298c1302ae))) (q (q (w 0x7cc18783d30036 0x36c196412f83de 0x55e0ba811b01c6 0x20ca609c5970ff1) (w 0x19442ba81bb1316 0x1fe411e84f3115a 0x2fdc42685b90b6e 0x192c4b086929317)) (q (w 0x8f42dd898b11c6 0x262e5fb884d0b6e 0x26dc60ac299102d 0xb9c18581af1066) (w 0x16ec32586930aea 0x1dca60bc5b90b6e 0x262c60cc16104aa 0x165c3fc8bf7109a))))) (q (q (q (q (w 0x152a4c5c8bb0ff2 0x7cc0f788c70336 0x29c20cdc5b90b6a 0x2272538c5b90b6e) (w 0x3bc0ab84a11232 0x4bc456887b13fe 0x15d42bb865106ca 0x57c3cb83cf0fa6)) (q (w 0xc6c0b0877300ee 0x29c441982ef1316 0x16e42db8c1311c6 0x2fdc42688bb047a) (w 0x27cc140412f8ff2 0xbbc09781af13ff 0x29c4419898b11c6 0x2fdc4268c130ff2))) (q (q (w 0x192c0e48574825f 0x16e42db8c13025e 0x7243fc412f8ff2 0x306e14c87f89317) (w 0x237c60ec4d50f2d 0x308618b82bf183f 0x308e5fb884d047a 0xbbc471864b0d25)) (q (w 0x30962db85bb05ce 0x4bc60d8c23102d 0x4be5fb884d184a 0x308e419859714e1) (w 0x2572097c7f9025e 0x309632588e305de 0x304c53885751066 0x16dc02c838b115a)))) (q (q (q (w 0x1fe45fb884d0b72 0x309e1b2812f09d6 0x238a614c519025d 0x2134614899f933e) (w 0x6bc09784eb17ee 0x19442db85b90aea 0x309c1c68c231826 0x2fd2611c7f9079e)) (q (w 0x2fd62dc85b70ca6 0x304e2db8c130aed 0x6bc0e58869133d 0x16dc5fa88331826) (w 0x1fe45fb884d0b72 0x30120e5c12f09d6 0x30942ba499f81d2 0x29c445688331316))) (q (q (w 0xd9461185950702 0x1fe409784eb0396 0x2fdc42685b90b6e 0x213460c88ba825f) (w 0x56c60f41cb97ee 0xc6c0e582550ee6 0x2fdc426823d05de 0x262e14988328397)) (q (w 0xafc60541cb8396 0x184c257872497eb 0x6cc35b844908e6 0x1bf429a886f050a) (w 0x2172602c5ab03c6 0x65460280f304fe 0x9c413982e90326 0x8f443785ab062e)))))) (q (q (q (q (q (w 0x4bc4688259169a 0x1ada42ecbf7109a 0x23fc22d802f0196 0x1bf444e844116ae) (w 0x217415e82b717ea 0x9645a6886f0b56 0x2fdc426812f11a2 0x2fd45ec889c980b)) (q (w 0x15240c7833304e2 0x96460288c70a96 0x22b44198299102e 0x72c471864d0c9e) (w 0x21342dc85b50c2a 0x11044e041cb97ee 0x237c44e8637180b 0x302e2dc85b517ea))) (q (q (w 0x16d40e88c030a95 0x17e41d94c038b72 0x2fe4445849700fa 0x19dc5fa889d0666) (w 0x16ec15a85b511be 0x118a2fccbf7109a 0x7442fc854304de 0x234446385350b02)) (q (w 0x21345fa889d025e 0x104c4d941d197ee 0x9542fd85f98ee6 0x2fdc42685b50b6e) (w 0x74426a88bb0ce2 0x213415f879711be 0x238a0e8cc0317ee 0x20cc338c2ef168a)))) (q (q (q (w 0xb9c2db85bb0526 0x72c11e81d1062e 0x262a0e8cbf7109a 0x2d165fb884d05de) (w 0x2d14471869f0d15 0x30842db85bb05ce 0x2fe65fb884d047a 0x1adc609c0d30f4d)) (q (w 0x3c412c8b4d0dfa 0xa4c5e988330652 0x21bc2d585b70b76 0x4bc4688bf7109a) (w 0x306418d412f8882 0x22ec5fb884d047a 0x4bc44e4bd397f2 0x213415e82b717ea))) (q (q (w 0xb9c5a288e317ee 0x300c46388ad17a6 0x262a097c1d10396 0x2f4c5a2812f10ba) (w 0x300c46381d1115a 0x66a097cc150396 0x19c20cdc8c70c7e 0x72e2db85bb05ce)) (q (w 0x7460ff82050a81 0x72c177864d11c5 0x231c600888a8397 0x1b222a0c5810b0a) (w 0x19c62db85bb0c9a 0x4be09782a111b5 0x1b2615b82bd0e05 0xec242ec2fd11d5))))) (q (q (q (q (w 0x1fe25a2c49700f2 0xdac515412f825e 0xdcc0798a389457 0x2f4e34b88de9473) (w 0x4be09781d90ff1 0x1bf20ecc0db0e1d 0x3fc23f4bf78dda 0x120c5b2811a97f3)) (q (w 0x3006065894a96cb 0x152338c69f0ce1 0x10744d9405580b2 0x30560c782709807) (w 0x1a1a0cdc19b0ff1 0xa843fc4c1985de 0x23ac30687ca983f 0x308e029838e9843))) (q (q (w 0x1a02612c33908bd 0x1af2613c4f50bb2 0x1aec39d4c298652 0x30b635a87069857) (w 0x2742617c33312d9 0x238c32785b70b76 0xcde19b839893a3 0x13cc471864f13e9)) (q (w 0x29409f815093eb 0x16d431b8550814b 0x1be43784c318b72 0xbac3804c33836e) (w 0x56c18c4c3585e2 0x2ffc21e82b50ee6 0x16d42db86a50c02 0x10f626a8797025e)))) (q (q (q (w 0xb1e46f86a9058d 0xa3c41982ef0879 0xb1e163884d11be 0x1fe2194c32913f5) (w 0x2e8460e443d8526 0x20cc12c84cd113a 0x205c42688df087a 0x205a61bc8bb058e)) (q (w 0x24f261cc2c7130e 0xad433b86150c36 0x34447f88ad1872 0xa4441984d50f2e) (w 0x16ec35484cd113a 0x237c16388170b6a 0x6d2163c8bb186e 0x1f443341b58dee))) (q (q (w 0x23fc0688c1c90cf 0x22ec46f84cd113a 0x22b260ecc1b102e 0xb1c4718c1d0ce2) (w 0x161c0cd42c79176 0x66e2bf8c1f11b6 0x1dca338c1f704e1 0x104c21d852502c2)) (q (w 0x10743b948bb858e 0x22ec2ff4c1d8a4a 0x4bc2da85b70b4e 0xaf40c882709177) (w 0x6dc37886f90d6a 0x1a1c4cb82230abe 0xbbc07880f305fa 0x16ac12c899d1386))))))) (q (q (q (q (q (q (w 0xb1c2798ac910de 0x238c3fc898b0323 0x1fe24c5cc1b102e 0x30e64268c37853a) (w 0x2ff41c6498b9316 0x2f4c4e84c3b8ae6 0x149a4e8c98b0cf2 0x104c170879702be)) (q (w 0x16dc34b860117fe 0x205c4c5812f0b6a 0x16dc5664bff858e 0x237a566c12f0b6a) (w 0x205c14b884d17fe 0x2ffe07986b6852f 0xa8a61ec2e90df9 0x185433b4c3f84da))) (q (q (w 0xad446f86970d12 0x165c3258c3a9883 0x30ee2dc83cf0b6e 0x1c1c0fb81610481) (w 0x9fc35a83170632 0x28ac0d988f501e2 0x222c61d88d1169a 0x9cc138802d1176)) (q (w 0x9644c5846b10de 0x1fe414b89d11066 0x34c22e4707858e 0x16ac5a687010d7a) (w 0x310e220825910de 0x234450981cf10d1 0x2d5c1b280f11886 0x2274220891911de)))) (q (q (q (w 0x1c1c5fa82bd056e 0x7cc3e985b703d2 0x20cc12c898b0b72 0x73e3fc829713a2) (w 0x73c383c29d1099 0x6cc51c41cf8ff2 0xb9c5e9868e8fa7 0x902509c4eb0b6e)) (q (w 0x58407980f1185a 0x26dc141821903ee 0xb450983170632 0x262c437827304e2) (w 0xa5c4e8883304b2 0x3104163884d039e 0x262c2da85b70b76 0x158a14bc1cf09d6))) (q (q (w 0x2dca4e8c21f044e 0x73c275829705fe 0x1b6a0e7c5b71316 0xb414bca550022) (w 0x26dc13880470166 0x205c12c898711fa 0x22b40e5886f0532 0x20cc3fc898b839e)) (q (w 0x148a51cc84d087a 0x30dc51c4b7382ba 0x2f4e29182c69473 0x1c3c0428081015d) (w 0x30b660d8816810b 0x772620c43f08b9 0x253c0d7818f0b4e 0x2bec41981cb136e))))) (q (q (q (q (w 0x1a4426812f092e 0x30c44ee88c695f7 0xa4c419894f031e 0x1c3c57d888b06ba) (w 0x31407180db1882 0x237c0e788ad0792 0x2fd444e82bf0f2e 0x1f44b143c9909a)) (q (w 0x99c5044963892e 0x5640ba8c1c84cf 0xcec2314a09858e 0x3dc36b86b501a6) (w 0x1a2257dc0b110de 0x11ec23c89bb0d2e 0x5843b9809300b6 0xb1c0f785b70b76))) (q (q (w 0x46c042805b909a 0x58457d877300ee 0x23f40d7804717a6 0xa4c41981cb136e) (w 0xf244b1888b1412 0x237c0e788ad025e 0x2fd444e82bf0f2e 0x213461682c71472)) (q (w 0x72c47e40858ff2 0x21407781031066 0x73c456884d185a 0xce44984085986e) (w 0x7622ddc9af08f7 0x18444e341d981c6 0x14c0a849319742 0x28e624b8bec9413)))) (q (q (q (w 0x68c5e9c6370a95 0x2fd62dc85b50b3e 0x2774306826f0a85 0x231c19c8c1d935e) (w 0x237c387888b17ea 0x11c51c888b15f6 0x72c47e8167136e 0x20cc4c583c9115a)) (q (w 0x205c3fc884d087a 0x66257dc1cf1836 0x32c22f894f0672 0x1ba452a80030172) (w 0x86437c86bb0dae 0x1a4567805b0636 0x59c51c888b15f6 0x23f44db88df035e))) (q (q (w 0x96415e82b70792 0x10f4419898b0396 0x22b42d58c1b102e 0x16e42687f9039e) (w 0x1e5c60d8931102d 0x26da02dc84d00b6 0x213617383c9835e 0x16e3fc829d00b5)) (q (w 0xe8414c81ad03b9 0x11a403e8c07069e 0x7a44cf838f0386 0x112c09783cf03de) (w 0xa7418743a1891e 0x185432883a11822 0xedc23f84811202 0x16c44e844b091e)))))) (q (q (q (q (q (w 0xf4c0f981ef0ff2 0x21427581cf115a 0x16e0e788ad01fe 0x9cc29e8c0b118d) (w 0x117c40b8259129e 0x16c2bf80c501ca 0x302c13840858882 0x24340ee818f035a)) (q (w 0x1c3c0928153182e 0x16c2bf812f03d2 0x205c0c888e304b2 0x10f441981670ff2) (w 0x59c0978a98839f 0x86415b8b3483d3 0xc6c18c80f1047e 0x216c17388fd0502))) (q (q (w 0x7a43b9809f02c2 0x7bc0e78015004e 0x16ac1e983cf03e6 0x110412c8b5710de) (w 0x10f441982c7102e 0x22ec27587f900fa 0x21a446840158ff2 0x54445838d0b0a)) (q (w 0x15fc2dc83cf0b6e 0x205c0c888e300b6 0x10f441988ad0532 0x563fc8c1f11b6) (w 0x59c09780930d65 0x2ff20e7c7f900d2 0x7a602d857f0c96 0x231c6058a130631)))) (q (q (q (w 0x5840f488d10b02 0x12ac45d81cf0ee6 0x238c00a8069159e 0x21414c88170322) (w 0x115c02d857f0a3a 0x10f441988ad0ff2 0x561638c1f11b6 0x16d42db815f13cd)) (q (w 0xb1c02d857f025e 0x253c0348b46810b 0x15fc09780c503b2 0x34c35b41cf80b6) (w 0x6bc0e7896283b3 0xa6440b81cb136e 0x20cc0428797002a 0x21ea0e7c7f9087a))) (q (q (w 0x222c2c288d117d6 0x205c4db81af039e 0x1e5c00a81cb0532 0x1fe421e8833010a) (w 0x15fc2dc83cf0b6e 0x5660f88db00b6 0x30e2042c18f129d 0x2b6c4684015802a)) (q (w 0x2d5c14282e905da 0x238c12c88fd10d2 0x11cc4fa84f31066 0x16ac2db89fb06ca) (w 0x16c2bf886f0b72 0xb1c220801501de 0x72e3fc8707185a 0x540e580ff1159))))) (q (q (q (q (w 0x17fc56685f8802b 0x234409785b50b6e 0x15fc00a889d0a82 0x307c46d82c700b6) (w 0x30ec0c888e2825f 0x4bc445819b102e 0x23443fc8a711066 0x15fc00a889d0a82)) (q (w 0x307c46d88ad00b6 0x152a097c7f90e0e 0x161c463863d038e 0x2fac13e887b1116) (w 0x150446887f9025e 0x16c2bf8015113a 0x16d42dc8c1f11b6 0x2fba00ac5b7079e))) (q (q (w 0x110447784710092 0x1434559405b81ba 0xc6c09b8316825f 0x66e1b984748323) (w 0xca20e5c33f08b5 0x24c1c841cf86e6 0x7a61d680ad0812 0x7be2f1864b1349)) (q (w 0xf020f9cb5b08e1 0x1354460427d8396 0xca61ec8526858f 0x184a1d0c2ef0d05) (w 0x78c38643cf8e66 0x8c3da41e3858a 0x5ac16b8a62858b 0x6400f82c482d7)))) (q (q (q (w 0xddc38c8746858b 0x17c418689f885af 0x10e41d443d38c96 0x14344d2443d8b2a) (w 0x18122a0c64b0bc6 0x15da2d5c5c50b3a 0xd9c5e445b5964e 0x14e452143678676)) (q (w 0x16e626a87828b6f 0x17e62d985b10c25 0xf02359c5951265 0x34c6004707866a) (w 0x19741e0470d81ba 0x1d1e06e894a8e1f 0xcd41b38be70019 0x1dce06584410672))) (q (q (w 0xa9632f82a50d09 0x16342f1853910d1 0x1fe638f817c8f2f 0x205e45a84d50f25) (w 0x20ce44184d50f15 0x21be2e2859d0a99 0x1d1a3ddc7bb1089 0x1c1c22d47478166)) (q (w 0xbc0af805a8e0f 0x16e220845b0a46 0xd9e19a836d06cd 0x298c4d282ad12b1) (w 0x15240c3820f0c3e 0x171431b859d10de 0x21be00a8665147a 0x5c443dc4a7170d)))))))) (q (q (q (q (q (q (q (w 0x1a9443d88329117 0x1a9c422489d82e2 0x1f0c40f48ad8d4a 0x2ee07880ba9177) (w 0x1c9a463c0f108e9 0x159c0bf86130552 0x22da468c259136e 0x2fea46dc79509aa)) (q (w 0x237e32585390bc6 0x1b6c1fb80f508e9 0x110400280110782 0x4606580d301ba) (w 0x3d634b86a51181 0xb1236dc6a5101d 0x1a6426084d10da6 0xb1600a880f103a))) (q (q (w 0x1522445c88b0f15 0x1a9441548e38c3e 0x25662c685489297 0x2aa24b1c0f114f5) (w 0x6aa1b3c02f06ce 0x195c15141ab8ba6 0x256629c89588ba7 0x204440989110c6e)) (q (w 0xbe600a82f89317 0x25f20fac01503e9 0x5417b497d802a 0x267e00a89b885ef) (w 0xb22166c0150599 0x544d642c9802a 0xc2600a8308935b 0xb3a4dcc01514b9)))) (q (q (q (w 0x5453342cf802a 0x6600a801893cf 0x8a00fc015003d 0x5416f4023802a) (w 0x1e7e00a879e85bf 0x93a4fac015152d 0x5459e424f802a 0x290e00a8a589427)) (q (w 0x47252cc01515d9 0x54555411d802a 0x10b600a842c94bb 0xb5221ac0150869) (w 0x544f442d5802a 0x5600a8be093d3 0x1b040af83290781 0xca601780dd13aa))) (q (q (w 0x1f243ef88df0f99 0x643da49d58312 0x29c6176870094cf 0x29ee00c80230ead) (w 0x2a9a54bc0230ea1 0x7c3c44a998bde 0x21ea554c0190046 0x2d5a555c1710d4a)) (q (w 0xa743fe4ab384b2 0x2acc0024acd90a2 0x2bb614e87fe959f 0x169c5164afb90a6) (w 0x7c5334b2780fa 0x17dc2a44b3d8046 0x17ac1648a8f0bea 0x5ac34786150c3e))))) (q (q (q (q (w 0x1e8427586a105fe 0x3443bf81770666 0x67c131416b8fc2 0xee427d41778b3e) (w 0x144aa4263876a 0x245c19f83730782 0x192c2eb845b0fea 0x110417f8a8d0d1e)) (q (w 0x13c434d80dd09d6 0x1174566829d09da 0x8c3a142c98882 0xed621683738032) (w 0x134429884c10842 0x5ec4d787eb094e 0xb2414e84410fe2 0xb262758acd0d36))) (q (q (w 0x117422d891502d5 0xb2414e84410fe6 0x2cfc4f3416b95da 0xee61868b928593) (w 0xc340fa442d859e 0x20fc565886e89f7 0xf0419f8335108e 0x117422d80050666)) (q (w 0x13b44aa89371566 0x2b34275844109e2 0x17de0b588531076 0x5523ddc0d10f75) (w 0xac607e809b0562 0x17dc4aa87bb08b9 0x5ae2208acd02d6 0x2aba2fbc441159d)))) (q (q (q (w 0x258c18d86b701e6 0x28fc38947bb85da 0x20dc2fb881a951b 0x1ff2547c8ff153a) (w 0x2a3c1e04aaf8532 0x1ff414984ed09e2 0x27a2547ca9d155e 0x192c2f188df1416)) (q (w 0x1f421d825503d2 0x223c3bb859f02ee 0x149c0ac81611196 0x2a3c19f83d9066a) (w 0xccc275846b0ffa 0x2a3e0b5844108b6 0xd9c17682e915b5 0x110423a88fd050a))) (q (q (w 0x7a254ec2590196 0x23a2567c6030bc6 0xa4c3fe4a8f951e 0x2bb62d383ac95b7) (w 0x2a5a2b4c5910ad1 0x2fb254bc019003e 0x7dc18b4b47894e 0x5f25c3c2711686)) (q (w 0x1ccc37e86130362 0x9fc5c382b7057a 0x2d1c348853b11a2 0xfdc1fd847501de) (w 0x22fc3fe84410e5a 0x96413186bd0d6e 0x15740db47338e62 0x11bc141828505da)))))) (q (q (q (q (q (w 0x9fc2f085668abb 0x1c02468c259170e 0x23445c9c2b7057a 0x1a4429d817d169a) (w 0x157423a80ef168e 0x1ccc1de84af0c26 0x1d2435e81790dea 0x17dc55982590f36)) (q (w 0x206c45f80d10196 0x1c54787fd106e 0x117422d802f018a 0xef6220816b155e) (w 0x1ff2399c4a710cd 0x2b6c1de48679632 0x167c2e2854c877b 0x157417483ce91a3))) (q (q (w 0x2405a896308ea 0x2d606e80d51476 0x74418e81f710d5 0x2d5c307825f12ae) (w 0x57c06487bb0652 0xbc13687e3016a 0x13b4278871f11fe 0xcfc5f886f30da2)) (q (w 0x374220816b08b6 0x1c2c3bf40d58532 0x7463f987ff077a 0x1c4c1b6c36d08e9) (w 0x149c19483d901e6 0x1f8c0e8815f0192 0x13b427880dd04da 0x23fc220845b005e)))) (q (q (q (w 0x35614c80d502d6 0x5c44bc808f0769 0x130426881d1894e 0x1ffc3f887eb0d32) (w 0xce414c80d5077a 0xf3e2538b26876b 0xed622083b508b5 0x28f2307c30d172d)) (q (w 0x1fcc3328699085a 0x13ac3d087ff0fe2 0xef406a83b50532 0x1a5c43740d5851e) (w 0x4540f08474876b 0x2a6453d41e181de 0x20bc32584dd0992 0xcfc0088041039e))) (q (q (w 0x24c43c184ed09d6 0x10b60c381f48023 0x15240c3861f0591 0x1714468859f02ee) (w 0x4441686370d2e 0x117427587e31002 0x1994220845b0666 0x1bcc2fb80b48023)) (q (w 0x2fc438f83c10da2 0x2d627684f10882 0x95434b85a7159d 0x58403e876f0876) (w 0x1fcc293888502ce 0x2d419f83d9066a 0xccc003846b0262 0x110422e845b005e))))) (q (q (q (q (w 0x5ac1de80d50022 0x204c1b288f08da3 0x3cc0e7841308ea 0x2794194852700fa) (w 0x17dc0af80c90fc2 0x1c19f83c1016a 0x117422d802f0666 0x13b4278844101aa)) (q (w 0x24c43c941cf82d6 0x4436881cf1022 0x73e0b583bd01aa 0x2b522e9c3110ba5) (w 0x1f42d0847506ca 0x1b464048a3b0ebe 0x5dc30782d10859 0x199434b8a3d11a2))) (q (q (w 0x1b445598a9d01de 0x149c0ac81610ba6 0x4c405a83d9066a 0xbc199800709d6) (w 0x13c4220845d08b6 0xef406a801109da 0x2a32216c1cf02d6 0xca41ec898b01e6)) (q (w 0x1e040af80c90a4e 0xca601783330882 0x2d419a83b50f15 0x14ec21683291262) (w 0x13c42768011039e 0xccc00383bd09d6 0x35422e845b005e 0x16e2008c44102d6)))) (q (q (q (w 0x200441581cf81a2 0xef422080d508ba 0x135440743298022 0x10b626a87f0876b) (w 0x3bc5a381ef116d 0xfec23a891703df 0xfee34b84eb07ee 0x157429a81ef08e9)) (q (w 0xfec39684af0c26 0x10b441984eb0d2e 0x4c406283bd135e 0x1bd42fb873104c6) (w 0x116c0178ab30d7a 0x110422e80cb000e 0x5ac194825902ce 0x4c41da88170022))) (q (q (w 0x7be00883bd01aa 0x130407c80fd14cd 0x5c40478b4709a2 0x203c4f28699094e) (w 0x1a6444542638fc2 0x3443c98791135e 0xef427581ef04c6 0x35422e845b018a)) (q (w 0x15220f7c0110882 0xb14488861f0b3e 0xdb2131c6370a76 0x98c3f0436d81e6) (w 0x35422d8333077a 0x98e0f780110882 0xed60b381710f21 0x1fc41fdc4d50efd))))))) (q (q (q (q (q (q (w 0x5dc47182c8885b 0x199434b85c50b3e 0x3052164c7c50c6e 0x1a5c51e88d1056a) (w 0x98c12c80d1085a 0x1994008832903de 0x117422d8333077a 0x15bc2a440118882)) (q (w 0x17141d681e90bfe 0x16843bc843b04aa 0x224431b816100fa 0xf6419a88cd0a4e) (w 0xef423580b5067e 0x116c0178333000e 0x1e7441c81670ffe 0x35422e881d01a2))) (q (q (w 0xb1c008844102d6 0x4440e80d10f3a 0x3541de844108ba 0x59c0b687588023) (w 0x13742648bb0816b 0xef4227801081ab 0xa4c3ff416b89d6 0x1dfa008c01102d6)) (q (w 0xa643f8416b82ce 0x18fc0d0856883df 0x91412681f484c7 0xca62d381dd058f) (w 0x21121dec2931055 0x1ba40cc44af853a 0x15be1dd87948abb 0x7d22e9c29d107d)))) (q (q (q (w 0x20e2180c3070602 0xa7442943078526 0x1c4e14c87fe8da3 0xeba396c2991039) (w 0x16c22e47318b4e 0x1f4576405b8882 0xccc1b28395107e 0x132454347bb8826)) (q (w 0x103400f809e90d7 0x93c093891f02a6 0xb6c26e831f048e 0x58c05087fd1596) (w 0x12b44aa89c7129a 0x14841f883d90e42 0xbfc23887a10a46 0x1adc37387e502de))) (q (q (w 0x110422e845b005e 0x3bc07880f301ba 0x286008893711de 0x1eec2904163853a) (w 0x110422d84710e43 0x8c611882ce8f77 0x10bc5dc86770c0a 0x2a1a437c63b0b96)) (q (w 0x1eea445c5130a36 0x2860b180a10022 0xfc41ca872b083d 0x16c0b0800507b2) (w 0x148c47f852108b6 0x1104238804901ba 0x7c012405b91de 0x60a0b1c0190046))))) (q (q (q (q (w 0x7a220fc6b3109a 0x2820f4ca8b06c6 0x2582050c01100b6 0x146c5d84363847a) (w 0x26bc5bb46b38a26 0x13444a181d10fd6 0x5c430782cf0982 0x1ff431d86990a1a)) (q (w 0x23bc07782990f42 0x44050844103de 0x7be19983ce83a3 0x21c432582c51035) (w 0x11c40b880c5168e 0x203c47780ef08ba 0x28422081d10fc2 0x12bc3f841d18022))) (q (q (w 0x2841de87f0858b 0x184c33087008e57 0xdc429a8b4d0782 0x1eee15e8be88cc3) (w 0x1eec330841f116d 0x9641b28441067e 0x218406986bd000a 0x108c2898bb08cc3)) (q (w 0x16841eb83ad0592 0xccc33088b50e22 0x22fc1b287f110c2 0x1c02164c39301a6) (w 0x116a330cb43056e 0x1fc4220807d0592 0x73449988b68593 0x220c08d836b03b6)))) (q (q (q (w 0x115c06282c90956 0xd943f8865708d6 0x117412c8ba1076a 0x11c4024872b01e2) (w 0x110416288ef01de 0x7360e880a10022 0x1ff20b2c0a302c9 0x67c2b442c987f6)) (q (w 0x2a5c19986910ee2 0x279c26184d308b6 0x1f6c5a3869f0c1e 0xdac46a864b0a1a) (w 0x3bc5a38441111e 0xed406282c909aa 0x23bc0e6844108e2 0x2840e880d10022))) (q (q (w 0x14341b5856e8ad3 0x1e6c3c586650d32 0xed41648b470ad2 0x11c407780c501a2) (w 0x73400888ef0882 0xdca050c0a103a2 0x74626881cd803e 0x2092164c01f14f5)) (q (w 0x28422e43738526 0x15a657d80a18882 0x15a22b7c0a10e25 0x23a2008c01100b6) (w 0x1e7400888c109aa 0x2842b7881d01a2 0x87c0db401191fe 0x28649c896300b7)))))) (q (q (q (q (q (w 0x1c1a2b4c18f17a9 0x32606780c90d82 0x2044488859f0bf9 0x183e11181b68adf) (w 0x1a460db86f715dd 0xa1c2af82230096 0x13e4220847514fe 0xe6a23ac01105de)) (q (w 0x1c4e19d845f0052 0x116c395c33b17e5 0x11043fe8aab0fd6 0x13e427b84eb0fce) (w 0x1dc600884f30fe2 0x1dc2426c6a50ff9 0xbbc4b1847501e6 0x1dc6008895512ca))) (q (q (w 0xfe42af82230d21 0x124177868713fe 0x44477844108e2 0x25543b8896511c7) (w 0x23c60fb831c8ee3 0x1c4c22f80c91475 0xbbc4b184410e56 0x32607989550022)) (q (w 0x177a389c2990ee1 0x5fc00645df844e 0x2bc10881ac8ee3 0x117248fc1dd1516) (w 0x5c45a38961818a 0x3bc23780c91012 0x13dc27c8475101e 0x1f844b288e309e6)))) (q (q (q (w 0x11044aa8713100a 0x27840fa40c98022 0x73c064446f8602 0x13cc415883711fe) (w 0xfea0e7c2930022 0x1fc43fe845d01a2 0x4422084f3039e 0xf3c41f41cf8192)) (q (w 0x11d6386845c87f7 0x110423880490192 0xc6a0e7c1cf11de 0xbbc4e4822102ca) (w 0x2e1c15e866082cb 0x1c4e5a385d28e1b 0x183e4db860f0d0d 0xce439586c10ee1))) (q (q (w 0x594386433b8676 0x9ec003825905de 0x12bc14e83fa82cb 0xcfc1ef83d902ca) (w 0x13e439583c100c6 0xccc00884f309ee 0x1af42fb80d108b6 0x1ac436286b70dce)) (q (w 0x9ec0038ab301a6 0x73c220845d0196 0x1c4c25741658192 0x321efc0c5076a) (w 0x2d6c1a283c10a6a 0x3629083f107b2 0x23bc3b980ef07be 0x1c6c0b2891911c6))))) (q (q (q (q (w 0x34406985f70e2a 0x2acc12c845b08ba 0x4413d80070882 0x1ff20b2c1cf0192) (w 0x32c068872b113a 0x13e43f8845b08ba 0x2acc27584f309ee 0x4413d80070882)) (q (w 0xd160b281cf0192 0x1ff426a800d0fe1 0x1dcc3bf87150e36 0x117406880d30bee) (w 0x5941a2891908b6 0x1c2208ab304b2 0x73c064801104f6 0x46127831e801b))) (q (q (w 0x343fb82991029 0x184c12c88308193 0x3242d884410b66 0x21c4238400d801a) (w 0x5960cf89f08193 0xe6a0e7c5e70ae9 0x17b4300434580ba 0xfee289885687bf)) (q (w 0x16c62e2859f0a95 0x1b02373c22d02a9 0x1c3647683c10fa6 0x1c4e03880690ea1) (w 0x15d21f4c3e90a95 0x309238ac6830bae 0xd0c22f47718882 0x130c26980228ee7)))) (q (q (w 0x15e02b8a0890e3 0x279a44ec1a306b9 0x344a048e3963e 0xdc427c847092f3) (w 0x13e61dd88d286e3 0x1ede2f7864b0f6d 0x27862e383490a99 0xfea4f8c5390b61)) (q (w 0xc1416343fb8a36 0xb1c2f5856e9413 0x28ee3d282d1133e 0x299e26084d11679) (w 0x20d4507c259141d 0x2a2e2eb857694f7 0x16840d183510a99 0x2a3e0188a74951b)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(3,1491011),(5,1108005919353659542),(6,66527433515093),(7,436884902144081949),(8,77378373754336014845100192),(10,77078356160925530878091426),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(25,515044718053547161499015979150),(27,9076798003793396162710),(29,15302434965),(38,999917878961578119),(42,9076770979996205637767),(43,999908529421893767),(45,1324114369768120326),(50,756685011478978692),(51,8560262138234951311495),(55,7969916788280344584325),(64,14026547294),(65,70126220906298579530875015),(66,90713400713236),(71,9445746394416597770400),(80,10847144930335655092230),(82,549698576082437136940555944072),(90,10804756496),(93,26297162090371741957390355),(100,69520614136170277178589236),(106,1139533864852758624),(108,671072082297528349),(110,67),(112,118209647976595),(117,9003074085041039106244),(118,4381525419301992269962623283429508),(122,141304223744096),(132,999917878961954963),(135,8191327264457543311495),(142,1031448024156020871),(145,698225385201766319417202982924),(151,140204712927415),(156,9445795942808658911401),(157,125908377215123),(158,5111771402567281864138860839272596),(162,972865490375475223),(171,534850247008262334054359171206),(177,981897982155915292),(178,9335097462319832473769),(181,11275608092),(187,125907236135081),(190,222108194734179),(191,224307217989731),(192,1121518367436087446),(193,140204712976574),(194,127008023060627),(200,292768063861006357),(203,1315079681447600132),(204,1315106069726666756),(205,463918595878076423),(213,76473302878739515617616004),(214,1026919682631049348),(218,1842001937495810054),(219,1324114368627269638),(223,4990062091780815668180820811907206),(224,1031448024021803144),(225,1035927981531652230),(229,55531042127949),(230,119860593524904),(231,9076843046387410395302),(232,1139534415414280360),(236,119989023840511190087385094),(239,114905475432480),(240,70125114011554672592740434),(241,32038895677780574146494492),(244,21194338637369003116783712553315309419619660472456),(247,123708548390981),(249,807167736690847856388574085126),(250,102266259734690),(252,8560262142083443753129),(261,972891882211803305),(262,1153052362061512877),(266,9334899274795613192332),(272,30239925592079),(274,999885439275024526),(280,9335128965523971645602),(283,7047444454062500708488),(295,106115355779234),(305,1040457421158785193),(307,7748456756011550802067),(309,837769598330101906),(318,1010191112317737765581355597890),(326,116561655931045),(331,212945636320753039272520499204),(338,69825297096763),(339,1153060608197230779),(343,1139538264443338948),(344,67103426701361150826791047),(354,15033172032),(355,102266461036706),(356,981897982156128310),(358,851279847053607069),(359,1139514621721690274),(361,936841641964216462),(362,981897982156251301),(363,33551454981417354465230854),(366,5132053815798227560794701598097565),(367,9408979010357816631458),(379,106115691282594),(380,1148524020670759074),(382,69825297276990),(384,105015642783906),(387,139649319157814),(388,1148522920622260386),(400,80273342496835),(404,60755385385630143480086664),(405,887298196832829572),(406,896305396087570564),(407,950348591616016516),(408,124804368744580),(411,3837377674879584247878),(413,1416241616779650201515757542476567335770669062),(416,46734411726853),(418,617050328453922884),(429,1026937276964864197),(430,954875284611965060),(431,1026932878649892996),(432,1026937276696404100),(433,105015239254048),(435,1182078345683406502083690742530483288358928390),(436,3837386682078973206596),(438,391858252457369607),(440,572013783364026447),(441,109962504765494),(442,12027664488512367419398),(443,12027736546106405347334),(444,12027736550504854511622),(447,7932955736241568268438),(454,963883583378350214),(455,1035941177416278150),(456,1035945575865442438),(464,572024230267854903),(474,10805313564),(475,999917878962200759),(476,140754602934447),(477,1153061709118496990),(478,123156644495414),(479,9445746394416664928416),(480,15053020595190753755202),(482,923326993851793540),(483,138553499222172),(484,91813382119477),(485,932334193106534532),(487,123708548612265),(488,986377388634980484),(489,1153061709319823535),(490,119860593524899),(493,468429892288651341),(494,200118431686700),(495,9445795929614452129967),(496,8560262140434176327816),(498,1153052362061488304),(500,4949482416688578056022604863799428),(509,1148554259388268664),(512,1153051262549876912),(527,77078356093375935049818165),(534,139099495989276),(538,1013429776952729733),(542,8523409190730717511876),(551,140204712902839),(567,549700692219197857197966205078),(570,3136315817390439063558),(573,3837377677628765970468),(575,999917878962077846),(578,1148536666665328775),(585,1121530463204942039),(599,123156644495424),(606,9445804952206936891567),(625,88859811269309688327757847),(628,1035945575395221638),(636,77380661420850120236138598),(637,1148522920823586978),(638,311992929939422362203222278210),(667,125909182521477),(672,1153061709319823585),(678,1062977070777794724),(681,1071984270166614182),(686,1747451633954234372),(692,1067443828376248418),(694,1076488417469587590),(695,77380033916260054219915316),(696,9408979019154983493822),(699,1071984270166769830),(701,8486529173794392449040),(725,9445872502353056833712),(726,58830852235332),(728,9335151505515360886948),(730,70126220825214540153864254),(731,9408884439714383839398),(732,1139534412997115932),(733,468429892288585764),(735,200118431940684),(736,200118431940652),(737,200118431744044),(745,109962504765504),(751,1648378493358686271),(752,1648386740299874350),(761,1144045712428351662),(763,123615875171906914477318165),(764,7181320242),(775,727947130258135529607255203846),(800,972894631594852533),(816,549913919243585095189482202459108347625478),(817,9408884439714182586569),(823,74357940935341590908985522),(824,270245118056210477),(839,1153061708313116862),(840,4095636594409553059846),(842,1148557009912447198),(846,1148554810553598168),(853,9445881522745243000943),(856,1751936540138848260),(857,1148541065248735328),(858,1769950938648330244),(859,1787965337157812228),(860,46732801245204),(861,1751958533056086060),(862,1823994134176776196),(863,3318039),(864,1842008532686258180),(865,9999917124),(868,15089914069593136472110),(869,972865490509791241),(872,139649319157824),(873,9445881522749001441487),(874,3186967),(876,3252503),(877,1157564204535513140),(878,139104663568468),(879,3350807),(882,3318043),(883,8191151602079091572878),(885,3219749),(886,3252517),(889,3252519),(891,3350823),(892,1769972931565568044),(893,14352044320389790793794),(894,1783483730447679532),(895,14499618272979467206722),(896,1819512527466643500),(897,1842030525603495980),(899,1010191111911886876312072691778),(901,1148557008569802909),(902,1182081070102540199220044141508099173890801668),(903,123315119627687931564097602),(904,247610980104290664207699984388),(905,138549807693961),(906,609136625549358410580089585726),(908,3318087),(910,14794766178158820032578),(911,14942340130748496445506),(912,58034674777899959881080896),(913,1031442526463713481),(914,1801509128435875898),(915,1837537925454839866),(916,144294679032498808326202026140991415001134),(917,2150158272886700121074969509773318),(918,139649319157812),(919,8523427204579471057065),(920,7969898772232433639560),(921,123708548628649),(922,17114521813),(929,92368775725188),(930,1026900988382969956),(931,243207025671061508),(933,900800198816596040),(934,954843394345042004),(935,864771401797632064),(936,138548264091780),(937,1143994578694602878),(938,963850593599782998),(939,819735405523927094),(941,544994935452770340),(946,423386197419933718),(952,454911396825079828),(953,454910297111691269),(957,9261305965378909757502),(963,981901280825409620),(964,1035908187637710950),(971,140203236565190),(975,77380587633839737786450082),(977,515041091276020755919761637440),(979,454892702778163205),(981,55531176370249),(983,1153061706366836926),(984,1008886589873487968),(986,810728206269186100),(987,9408979015306290381007),(989,454899300049502253),(991,604186074354943536047022735557),(993,1153061709319749815),(995,3837386668333064380454),(997,4058752127208774099017),(999,4058752127208975425609),(1001,468430991934283783),(1002,1026940575633997924),(1004,1324087980348203017),(1006,8523368650087532626056),(1012,3837377668281373466660),(1020,262474119626695511910847709250),(1027,1134992872366907445),(1035,1139536056761974812),(1040,69823657410009289765077124),(1041,8449581680390435315848),(1048,876598),(1049,1139520663330553884),(1054,9408839397120100843670),(1062,17248821416),(1067,1117012568181407864),(1069,67103426624814250410000526),(1070,4685936917166730846270),(1071,40878466961410820634091620507504132230),(1073,9445804950009323200717),(1074,591805464962424588981524570308),(1075,2064438),(1076,9408911461862038323398),(1077,9334980354983343661120),(1078,7969930299079227113605),(1079,633901773896622310725409743010),(1080,123708883837075),(1082,1116972980930379896),(1084,9445881513402145570985),(1085,1153045214564786336),(1086,119989355976491107170304004),(1093,1148540514217754688),(1102,69218825511269061470003365),(1110,141304223498304),(1117,77380661434346623453364278),(1123,391858252256043027),(1128,1139536612960837796),(1133,1139537156407820316),(1135,140203236565158),(1137,9445881518899099697314),(1141,463922444504809545),(1142,463924093772251215),(1143,51682885672982),(1144,292766964148117536),(1145,9408812373322977894598),(1146,463922444504735766),(1147,1153061708313116883),(1148,67624126308374),(1149,1040449725718405270),(1150,34088551882774),(1151,5839167508),(1152,9408839395470833500310),(1153,140202229817554),(1154,6936791011218812985484),(1155,10134519894),(1156,1013428127551529110),(1157,73752444949314405024301189),(1158,126456656355462),(1159,983104),(1160,130304208306228),(1161,12148080704),(1162,1482816),(1163,495453140528439366),(1164,51682885673030),(1165,2039872),(1166,936835043887792261),(1167,2587196815112189280746581713070509742911266952),(1168,1153058410315186389),(1169,12148080760),(1170,1482872),(1171,8781695141207319584934),(1172,119303454752840),(1173,77078356174465470442569944),(1174,119303454769224),(1175,64987179143083960426365063),(1176,46733606690845),(1177,1148545463832068262),(1178,977386677893398592),(1179,524342),(1180,47832447107091),(1181,1040449725517078678),(1182,135255031472338),(1183,12080578612),(1184,983092),(1185,9445881522748867313852),(1186,999917878962102407),(1187,572024229194113079),(1188,8412724170455587283040),(1189,1157564204669730870),(1190,10469507100),(1191,30240126828564),(1192,12953485364),(1193,12080119860),(1194,524340),(1195,262470492037476332793191841836),(1196,1099008066954502340),(1197,7933005284632488460420),(1198,572008835561603134),(1199,468429891147554852),(1200,9999917138),(1201,47832917008403),(1202,442420),(1203,10469425180),(1204,11342381110),(1205,31435871794158843363450912),(1206,47834460618772),(1207,9445746397715736690881),(1208,8302007697010540576904),(1209,1013428677844189334),(1210,69825498669118),(1211,46733808001044),(1212,57180443811892),(1213,1144045712428294318),(1214,77379554463061318557016224),(1215,4685909891719199383574),(1216,1040445326731427912),(1217,292763116192899092),(1218,292764215905853460),(1219,32989040254996),(1220,972888030498160785),(1221,9334935305786890158132),(1222,571992890495352870),(1223,1031448573777617060),(1224,8560262140434176311432),(1225,8560262144832491298952),(1226,45633759518740),(1227,572010484829143110),(1228,311994441502525245713119985710),(1229,274854729019115366590001463342),(1230,572008834085085206),(1231,1139514621251829917),(1232,292763116058705949),(1233,436900845800923153),(1234,9445881522749001547998),(1235,262468981064678267941168398340),(1236,2576128490155799620174094440783916),(1237,32989040255012),(1238,9445881510652762488994),(1239,55531042127945),(1240,572010484829167686),(1241,53331683188753),(1242,76473561146694288360972484),(1243,34088551882790),(1244,1139516821281816738),(1245,628940642424331266672850813070),(1246,486445941139349572),(1247,9335151507164830122148),(1248,73753182904656193364074578),(1249,571992890495377446),(1250,42041825443638678169279933591151755396),(1251,46734747541533),(1252,69822679752751),(1253,9445881521099734106327),(1254,8412616123095850721344),(1255,77380034150470326601253037),(1256,468430992672546863),(1257,1148555905367113890),(1258,89618654216292),(1259,604186074354943536044875022504),(1260,14026547232),(1261,9187541525778134745284),(1262,55531042054164),(1263,7379562376143317762068),(1264,1044961021390299300),(1265,3837377677628094857224),(1266,8412616116498780954676),(1267,77380661402821424854696098),(1268,1040433780048076967),(1269,53331213156369),(1270,53331682893841),(1271,1153052362330144973),(1272,9335151506615073841316),(1273,69825297104947),(1274,9408947485158948569250),(1275,1148553160883396798),(1276,9445881522749001547966),(1277,47834460635158),(1278,30240126844950),(1279,572008833883758630),(1280,8560320698775009263749),(1281,47833453846550),(1282,69825498636320),(1283,1144031964371361887),(1284,1148522920219582626),(1285,1148553160883421371),(1286,47834460495901),(1287,571992890495377430),(1288,90713736257556),(1289,633902378211985201891961487505),(1290,382838957232504861),(1291,88859885128367218314625030),(1292,53332622712861),(1293,9002984003701568995476),(1294,4058752127208035762198),(1295,7674638264415596716168),(1296,13429698115552707969092),(1297,74357239914028594649227462),(1298,8523409192380991725769),(1299,9408979025753060155582),(1300,314470321470415540720478142508),(1301,3837386689776091471910),(1302,8560302678878136598664),(1303,8449581680390569533588),(1304,9076798003793396162695),(1305,382851053739647047),(1306,9445746394417134698656),(1307,9445746394417134690464),(1308,7933005268139679858836),(1309,5192928284426394943096704589398068),(1310,1153060609606852796),(1311,463918595878494230),(1312,463926292795432998),(1313,1148544911525945506),(1314,887266306565939208),(1315,549493036112338997),(1316,8781690634858913120422),(1317,118211795779765),(1318,9408911461862038323366),(1319,1040457422433992870),(1320,8191210148874247389329),(1321,9408852906269715611798),(1322,10256777048639016419346),(1323,9371972920119112179817),(1324,65894390187793823386845316),(1325,8523409190730717511816),(1326,77380661434355418943291554),(1327,9076870068535266418886),(1328,73752444949314401467441285),(1329,77380661402821425928437922),(1330,9261364533069014925476),(1331,1139534414608760884),(1332,8412616117600708796470),(1333,8412670170691841892436),(1334,8412616116501197168692),(1335,1135032463845695593),(1336,122105418783589787358388268),(1337,69826371084375),(1338,382843355748802580),(1339,9445881522749001416894),(1340,968371786755506323),(1341,74960116002972966844801046),(1342,69825498669088),(1343,572017629976780822),(1344,9445881522747390746814),(1345,140204712845505),(1346,74961370777932934717407352),(1347,981897982156210240),(1348,1144034165945630846),(1349,1044962120431878255),(1350,1062975419631083653),(1351,3136216737647807332357),(1352,631423777755100336306609701014),(1353,119311306784854),(1354,972895730905170070),(1355,138553096519884),(1357,8523395679932775022793),(1359,9408979022453853921468),(1360,972895731106496695),(1361,4021795574921199894572),(1362,4021732513529488326700),(1363,1148557009711120606),(1364,1035947774888738918),(1366,4464566973385440542788),(1368,468430992672219143),(1369,391858251249393671),(1370,32040260844939413081341956),(1371,3837386691975785865248),(1372,1153061709319692471),(1373,9445701345220747591734),(1374,138553432137854),(1375,9445881511203122577584),(1376,486445941273698372),(1377,1148538315999994054),(1378,9076766462650871070886),(1379,8523702366),(1380,69825297129531),(1381,17248010304),(1382,2064448),(1384,1148544913740849353),(1385,468430992873545735),(1387,572024229395554336),(1388,69826370846779),(1390,46734747770957),(1391,1148555359436914878),(1392,1013431976379072695),(1393,1837537925454880826),(1394,9445881522748866920621),(1395,7563903741933061734533),(1396,4949442797771027124376360593703044),(1397,117107652263952),(1400,9408947490108965724326),(1401,140204712566957),(1402,981902380337037398),(1403,53331481927712),(1404,9408947493957323702462),(1405,17046683712),(1406,9076798001594171441302),(1407,292768064599228445),(1408,6107603012),(1409,1139547058992291960),(1410,468430992873914404),(1411,8781650092015966797966),(1412,1040453574143418569),(1413,30830043577577798159613956),(1414,70126220906306276918108296),(1415,8523368657784785150088),(1416,1117012568382709880),(1417,604183655912936430039030988932),(1418,8486529194685113376822),(1419,9445872513900344737965),(1420,16912818230),(1421,4949442797771027061301771655233544),(1422,633902378211985201893505482950),(1424,122408425186410819356295234),(1425,119688342092277903713206338),(1426,436900846203641888),(1428,7563957791726800871560),(1429,1004420928095387712),(1430,53331481591825),(1431,609136625549340423124380074134),(1432,70125667467949770584162437),(1433,574473094970082794893887996036),(1434,262463237744553761983627837444),(1435,8560262142083443769477),(1436,574473094970082798742581878982),(1437,1135017066924613713),(1438,981897982156111924),(1439,1153061709118619823),(1440,3837359659931050475552),(1441,247607957346947703477347958790),(1442,8560257638483816398993),(1443,8301940149613870891156),(1444,12027664488512367419431),(1445,4706088535477877643381044008779910),(1446,463906499438460975),(1447,463901001544548359),(1448,468430992672694351),(1449,32038674285319895036256262),(1450,1765480330611507246),(1452,9408902454111483855017),(1454,9187451443338951557268),(1455,905315893877219460),(1456,572010484829167638),(1457,140202833805520),(1458,40878426359450087458638502489129926804),(1459,968366288995926148),(1460,9076798002144061571255),(1461,7785431311700773118084),(1462,972895730502000735),(1463,1035937876733272169),(1464,141304224088128),(1465,53332622417937),(1466,62870636653085369849487496),(1468,9003074085041173471396),(1469,9076770979996407218326),(1470,106114751725584),(1471,4021795574921199894565),(1472,10810269458237556883522),(1473,3837377684775725768740),(1474,53332421566496),(1475,2028404388097684947838993942331398),(1476,9445746397715669524640),(1477,572017631654699070),(1478,1108007568621101266),(1479,9445881511201511907504),(1480,572010484829003805),(1481,14905446628856040955950),(1482,8818543570815791923350),(1484,1040450275608510665),(1485,105007723020320),(1486,1121513419298078901),(1487,140204713099439),(1488,382841706011574301),(1489,382841706145816605),(1490,8523368657784919343254),(1491,81917643251765),(1492,1153061708313141438),(1493,140754602811582),(1494,572017632325853246),(1495,292768064196575261),(1496,1008926177124515936),(1497,571992890830938160),(1498,77379554490087314904318097),(1499,9076770979996205965462),(1500,9445872507302469804233),(1501,1148554810553467081),(1502,571992890830938144),(1503,9002984002601856114836),(1504,7674606730970861240456),(1505,1765437995051483152),(1506,1062977070777794597),(1507,1153058410180960472),(1509,999917878962151559),(1510,139104932921559),(1511,9335007374382420172932),(1512,9445795942808591663279),(1513,9335115478367811158180),(1515,1040457422434017446),(1516,5839167556),(1517,9445881522748867059900),(1518,1153061709319692351),(1519,5192923329947888899567644306800796),(1521,4503229787095005882048728666259588),(1522,572004986935435337),(1525,8560329705974398263431),(1528,119687567288493311217205314),(1531,1319612968828518444),(1532,122060287959238),(1535,119989097627488584571437060),(1537,53331213426705),(1538,73753182904656193364090965),(1540,3837386685927331012676),(1542,549493036447842323),(1543,423386199232012307),(1544,8191336262859966857351),(1545,454910295165779973),(1548,572017632124346423),(1550,31435797935129352936595509),(1552,4058752127208505663561),(1553,1035941177416278159),(1554,454910297112125460),(1555,572024229798355023),(1556,1002768005627685544232784904196),(1557,1643872141999194156),(1559,108307734503444),(1561,32040297616812779986280454),(1562,14905541226988472623148),(1566,119687567144360528807575596),(1567,1116998272919339061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506320,get4 s2506320 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506320 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a6630a861f0a9d 0xf3a54ec1af0509 0x2aae21c873312fa 0x23920f9c1f30a41) (w 0x10bc3024aaf801a 0x2abe1508aae959f 0x2cd256ac6f317e1 0xd945454adb8366)) (q (w 0x2abc35288bc9517 0x1a5c4734aed801a 0x2c7e47588d295df 0xadc0cd800504e5) (w 0x184c1e0871d0e4a 0x25e412c84410396 0x25c05647258a6a 0x1dc4d18774964f))) (q (q (w 0x9d415e8198966b 0xd9448c4b5784e6 0x143b986c096b7 0x92c12181f48ee7) (w 0x2abc2798aee8487 0x183a5bbc00d15da 0x25e422083c106e2 0xdc65ec833f12ea)) (q (w 0x26c4343855f0c1d 0x239c47780f31386 0x3cc35a86f10d2e 0x32c43980d311de) (w 0x183c1778aee8c1f 0x25a44878aaf12f2 0x23fc5bb8aed001a 0x26c65fb81988c1f)))) (q (q (q (w 0x1e62375c6eb0d8d 0x25e4576c0d109aa 0x2bbe00688bd155e 0x96426a8ba10f31) (w 0x2abc4bc8293106a 0x215a5bbc00d117a 0x243a5cbc4c109a2 0x13e25bbc00d16ee)) (q (w 0x13b427888730e4a 0x239c3e188350cca 0x13ac3078aaf09e6 0x21cc13e44f9801a) (w 0x13e407980f10ee6 0x239c3e18835121e 0x2ddc27984f109da 0x2abc4bc844109d6))) (q (q (w 0x13e6006860f10e6 0x7bc4b6472591de 0x3445e8771111a 0xbbc1b841ef95de) (w 0x34c35e86f5000a 0x25a407989790196 0x23fc00688e710e6 0x178c5dc83fa86e3)) (q (w 0x29c23b8c6650776 0xf941fd477385d2 0x23ac46983bb0bc6 0x12ac08d81db03ae) (w 0x115c0068441111a 0x2d6c1d641d788d6 0xcfc38684ad1622 0x1dc4469845b0666))))) (q (q (q (q (w 0x25a40eb807d0b4e 0x183c00688730882 0xdc433280ef0a3a 0x34c06580c5155e) (w 0x3443cc816712f2 0x243c47f800d12f2 0x3427c81ef0e4a 0x267c1638bd083af)) (q (w 0xb1c20041db85a2 0x167c2e281db054e 0x1374264885703df 0x183c3eb8aaf05a3) (w 0x271c3cc81d71192 0x75e006844112f2 0x13ac27987c311cd 0x78e0ff81e286e3))) (q (q (w 0xb22200c2a103ad 0x1e7227cc5130a36 0x1374435460f81a2 0x1c960c385b08e1b) (w 0x1f920cdc0f30335 0x102c53b429f853e 0x732435c6650d16 0xc8c39549798982)) (q (w 0x29c62e682f88e57 0x2abe0c185cd0611 0x250a254c4a90fd5 0x1fea577c18314e2) (w 0x2c4648d800d03ae 0x15225adc3e706b9 0x18dc2e2858d0f7e 0x6ac2a74b778a72)))) (q (q (q (w 0x17f20d5c6370a92 0x290c2f1818314e2 0x7cc002871a8a9f 0x1240f9c44108ba) (w 0x1104279899711de 0x11044e3842c9487 0xb542118604885b 0x1524333824f0692)) (q (w 0x290c21642d58a96 0x18dc4df442d81ba 0x10b614e842c8ccf 0x28f4153862505a9) (w 0x1fd216ac5c50c6e 0x153c3ff49bf853a 0x732538c57f0f42 0x15c25e4c4c909ba))) (q (q (w 0x17c42ba45718be2 0x26fc14e8a708be3 0xd9a216cb11085a 0x10b44aa436787f2) (w 0x18fc0d089f0885b 0x2dbc5bb87f2937f 0x68c5ad854893e3 0x18dc29c85b10b8a)) (q (w 0x161c14e89f094e3 0x2c4421684570726 0x1fda216c6a7121e 0x1fca216c42d053a) (w 0x27c63f587a105aa 0x17145ef83e30c09 0xa744f84b118c6e 0x1604353800d0afe)))))) (q (q (q (q (q (w 0x27c6216890f001a 0x25325adc0d1130d 0xad449b8259142a 0xb6e4aa89f105b6) (w 0x171451e86251381 0x161400649f18c6e 0xb6e21682db121e 0x26e416c82f90ae1)) (q (w 0xb562ce82d4885b 0x1d2a2b8c4390b55 0x16ae0118019003e 0x344a7853d12d9) (w 0x25b429e8276942b 0x17f42f389b897ab 0xa9e153824e8bcf 0x21142798ab303e5))) (q (q (w 0x1104068878509aa 0x285416d88031076 0x27c4423858103e7 0x200c006857f0882) (w 0x24dc16d891b109e 0x211c538884897c3 0x29c61c985870b0a 0x1f942bf845717c2)) (q (w 0xb6c48d884f001a 0x16040f9880297c3 0xb6c48d884f001a 0x76c38641f3926e) (w 0x11044e3878503b7 0x1f94401857f0f5a 0x2f8448d884f001a 0xb6c0f988470b8a)))) (q (q (q (w 0x1f942bf8a7083e7 0x178c5dc888a94e3 0x214c332857f0776 0x34538883f03e6) (w 0xb6c22b891b109e 0x76e3d681da97c3 0x28f40ed89c70f09 0x21242c088470b8a)) (q (w 0x200c2bf844117c2 0x7cc42986650fca 0x246c427800d14e2 0x17c20edc2db08ae) (w 0x7ce32581f513d2 0x76a2f8c3491369 0x14e460241db922a 0x26d6006857f122b))) (q (q (w 0x11044cb872108b5 0x2b2c45684f305b6 0x76e16d87e503b6 0x17f216dc30503e9) (w 0x287a390c5cd0412 0x1a5c3b848ad8492 0x20b45d188168ee3 0xb8c2f58a5c93d3)) (q (w 0x23c53342e3933e 0x2bb447f4a1f82e2 0x275c107854a94e3 0x18dc30e861f147a) (w 0x2f862cd86a30b8a 0x19944a18b3f133d 0x152a59fc5c50c6e 0x2a2a103c9d7040e))))) (q (q (q (q (w 0x5843ae4be7835e 0x23fc06289890a46 0x76c5b080ef0fd6 0x12a434e87ff140e) (w 0x1fac2d1863108d6 0x23c26889788953 0x1a8c252869d82e2 0x129425487f0894b)) (q (w 0x13ea252c7fb0fd6 0x1efc4ed44a9860a 0x1a8c3188a3d0c4a 0x1e0a27dc59b0b8a) (w 0x1efe3d48839167e 0x2742fd83ff02a1 0x13244cf81cd0bda 0x271c3bf814109ba))) (q (q (w 0x13ec32c8119022a 0x1fcc2e2859b17c2 0x1a8c3f087a10f56 0xe4c22084570c62) (w 0x2f3c5884115894a 0x152c103820f007a 0x163429c89d70a92 0x23aa08cc5c50c6e)) (q (w 0x234c45e844106e2 0xe4c3d588c90232 0xa8c252811508ae 0x46608a81db0622) (w 0x115c2c6853905b9 0x2c7c2e286370726 0x239c2798b910f32 0x110445e81190d2e)))) (q (q (q (w 0x12943d588c903b6 0x45440c8a71022a 0x4662c68b78822b 0x2e4a103c9c70f25) (w 0x1acc3e1420f8d7a 0xdc628981cc85bb 0x2aa2252c60b15ad 0x96c4ab44fb8a26)) (q (w 0xb9615682e48c17 0x20f23d5c4911449 0x123c1db483d8a1e 0x25e62ce89e0876f) (w 0x16c2369c6990da5 0x63439245b18c6e 0x15c635285708e4b 0xb7a4c4c327134d))) (q (q (w 0x7f455242df8a32 0x1c461918710934f 0x2ea4ebc651165d 0x129c55540bb84c2) (w 0x153e350854e93b7 0xb72171c69705c5 0x6c15842dd825e 0xac60d887c68037)) (q (w 0x28ea050c0090141 0x129c50f47c78d2e 0x44e08981e093c3 0x1c920f0c3230675) (w 0x160c3e743238c6e 0x2ee22480ba8677 0x1f1a00dc3cd0035 0x1a944f0472585c2))))))) (q (q (q (q (q (q (w 0x45614d81148f8f 0xc3414dc3050f3d 0x23a186c6650f92 0xa8408a408f82e2) (w 0x287e11c8b948f9f 0x17a45c78a090d1d 0x1f5c34b82d09413 0xc04528846e85a3)) (q (w 0x2896254868e88df 0x19941e9829b0305 0x4b415943d38d2e 0xace0948152825b) (w 0x2ef2118c2310bf5 0x4543fd4a3b82be 0x294611988de822b 0x138411684b30d1d))) (q (q (w 0x17142ce886f0bfa 0x28f416785eb0e16 0x1e0a437c6970cca 0x3444044a7181a2) (w 0x183c40e4aa58f16 0x2aae06887948c1f 0x3443c94ad79026 0x1b9c4dd4b119022)) (q (w 0x2c7e0b083188dcf 0x5a403d84dd03d1 0x1a8c5e34b2f8876 0x18c4321892a967f) (w 0x1ad40798b609257 0x16243b8873711ce 0x75c2bf887311a6 0x34c065888d11b2)))) (q (q (q (w 0x1f3c47f811512d2 0x2c0c1fd8a088b13 0x1cde34b87d709ba 0x8f458f8b2f0ee9) (w 0xbbc23584571766 0x3443cc873711ce 0x76c46c81d70afe 0x1f3c47f811512d2)) (q (w 0x1cdc29d858a8e6f 0x1af439c8b4d1726 0x16242aa819b000a 0x23640eb88730882) (w 0x96406980cb111a 0x23fc08a896903b6 0x1f3c40c88bd0f9e 0x2cd408d419b924a))) (q (q (w 0x16262798b6101de 0x234c1dd84dd07f5 0x1a5c16888c90b06 0x59c2c488e70cca) (w 0x4540eb81db018a 0xe4c25588bd11b2 0x1e6422b846b0336 0x4563e788ff01a2)) (q (w 0x1f3c08a89251031 0x20643e788ff15da 0x1fd208ac9250f9e 0x1fca0cdc7f30b02) (w 0xb463f581d78b0e 0x1c842ba86190ced 0x178c18482890b9a 0x194c33286970306))))) (q (q (q (q (w 0x1354588845c8513 0x3742208a430fe2 0x1f840eb819b0aaa 0x2f521fdc115001a) (w 0x13544b380d1057e 0x1ffc1fd8a430fe2 0x9ec14787e10512 0x3743d081db0afe)) (q (w 0x340eb819b0aaa 0x1e841e94289822a 0xa24151800d0336 0x4540ed83110cae) (w 0x27fc5f3868687f7 0x1a722c4c4f3132e 0x16243f886a5094e 0xfec3ff896505de))) (q (q (w 0x1fac14482a304da 0x195c220819b03ae 0x76c188800d0afe 0x18dc48a41d7822a) (w 0x342bf81d70b8a 0x26d408a4289822a 0x259a1fdc5c50c6e 0x28f41718965138e)) (q (w 0x1e8422086650d2e 0x11d22c5c27b03ae 0x1a764cb88ef0092 0x30ba39bc44109e6) (w 0x17ec4b3886501a2 0x1a9421c84a709aa 0x1ffc4b287370fe2 0x15fc235827b0b16)))) (q (q (q (w 0xa245b781d70b8a 0x17ea2c5c115001a 0x28f421c82cf0bd6 0x1714332869710de) (w 0x116c1b388fe8e73 0xbbc07889750d0e 0x265c0248ac7105e 0x11040ed84f308e6)) (q (w 0x155c60c896486cf 0x1104279899706ce 0x76c13680dd001a 0x8c44f84367822a) (w 0x1fc435284390ae2 0xa8c39c87ff06ce 0x17141448b6f0b16 0x195c220845703ae))) (q (q (w 0x1e840ed83110afe 0x27020ebc115001a 0x1622118c6370ce6 0x374521428985de) (w 0x155e14981d686cf 0x1de412a843b123d 0x2c2c10c831b02c2 0x1f43b989b7035e)) (q (w 0x34c3dd86bd02ce 0x2acc12c860f0196 0x295c40e8839142a 0x15fc22088cd11c2) (w 0x7ca2c5c007001a 0x144c3b8c2c7139e 0x178c1dd830510d2 0x1f3e33286970306)))))) (q (q (q (q (q (w 0x15d22c5c58b1181 0x178c32587cf0312 0x342bf81db0b16 0x155c2aa81d7022a) (w 0x7d42e688788f9f 0x60c5cf8305058e 0x4540ed858b0d2e 0x187c2ab855503ae)) (q (w 0x183a2c5c7cf031a 0x162c220845d09aa 0x15062c586a50a82 0x162e466858111ad) (w 0x11c4024827b08e9 0x1a5c3e184eb08e6 0x160440944758882 0x954597460f9022))) (q (q (w 0xc6c0b087cf8af6 0x1dcc4db8b0b0432 0x32c06987bb0d7a 0x2854559825915ae) (w 0x233c4178887116e 0x115c23585870b02 0x3740eb857f0882 0x4540ed800d0c1e)) (q (w 0xf6405187ce90cb 0x18c38881f70402 0x1b1422d809104e2 0x1ac436686611726) (w 0x32c06986b70d7a 0x96444288ff169a 0x81c2c288ed1566 0x230c46288b5105a)))) (q (q (q (w 0x115c235847510ca 0x162c0eb857f0882 0x342a0860f01ba 0x22da031c11503b6) (w 0x135456b40919292 0x342c0882f142a 0x283440b40a3822a 0x14742c5812f0146)) (q (w 0x342a0860f00c6 0x5c44ed4063822a 0x29cc5c5827c825f 0x34c0028b0b0446) (w 0x270c50a8ab312c6 0xd9c45c882b05de 0x161c00385550882 0xa244074201801a))) (q (q (w 0xa2441642079002 0x11041038201116a 0x75c149800d0afe 0x80608a81db00c6) (w 0x81e352812f03ad 0x29a450a80d11065 0x161c100851d040e 0x81e08a8557001a)) (q (w 0x3410387c714d9 0x27a2103c201022a 0x76c10388110aae 0x22da100c2010a3a) (w 0x3742c385811486 0x18c00682010c1e 0x15644e14207822a 0x230c45a8737132e))))) (q (q (q (q (w 0x183c103800d0882 0x76c031800d0402 0xa4c0514063822a 0x34100860f03ae) (w 0x2212051c063022a 0x28c4618585025e 0x454006820103ae 0xfec031c0630d4a)) (q (w 0x237c0e288788147 0x171431b81190d2e 0x32c069820e825f 0x253c5598b4d04e2) (w 0x238446b883904b2 0x1efa0e2c0070882 0x1a5c4a182b51356 0x15240c7861f038a))) (q (q (w 0x28345ec833311a2 0x18dc0eb800d0afe 0x76c05180630b8a 0x18120e2c557022a) (w 0x80618e823d13b2 0x1c9415a878102be 0x207440786971286 0x342bf81db038a)) (q (w 0x171431b853b022a 0x2c2a103c1d700c6 0x270c34385590446 0x1cdc4ce804905de) (w 0x3422084f3132e 0x9f608a81db01ba 0x2acc0d8820f170d 0x20ac17789c304b2)))) (q (q (q (w 0x155c13e88b71172 0x37447f80cb01a6 0x28c031853b0882 0x265a107c1db040e) (w 0x200417789ff0ab2 0x204c40784f30aae 0x342208207041e 0x81e051811503b6)) (q (w 0xbbc12c8ab3170d 0x27c415a82930b72 0x37447f80d10196 0x15fc0ed8441038a) (w 0x14ec0eb8115001a 0x71610386a500c6 0x17ec53384070e65 0x204c2c288090872))) (q (q (w 0x28c10386a5038a 0x342bf80630b8a 0x75c14c81d7022a 0x1f242c087cc80c7) (w 0x161c2c088868147 0x22142c288c2822b 0x178c5264115822a 0x7160c4818d0fbe)) (q (w 0x7c01180190661 0x76e24f865883af 0x81e15f84db0f15 0x83e26284d70399) (w 0x743be84db0e99 0x55213ec021002e 0x13443c34289812e 0xd4c2a843678982)))))))) (q (q (q (q (q (q (q (w 0x215a1fdc6390ba2 0x7d223ac4c509ae 0x194c42f422d845a 0x135c0b145418376) (w 0x68c5004557898a 0x13543c645d18a72 0x1c0232cc4cd0ca7 0x12c2330c2b90582)) (q (w 0x12c627b84470cba 0x1b1615d82c30e01 0x6543d3833d12bd 0x96e12d8272867b) (w 0x1b3615e88f104ed 0x1622216c42d15dd 0x11da2c4c4f305fa 0x11de07982850096))) (q (q (w 0x138e50784e31385 0x1874312865b0e29 0x7c011832a8cb7 0xd4e1ac835307aa) (w 0xc96192832708e1 0x2cf2193c51b0d29 0x144c28d835989ae 0x1c4633286970776)) (q (w 0x11ca1acc4c506b1 0x1bcc2714715888e 0x27240db44e38dfa 0x1b3c37880d70322) (w 0xbbc06e86b10d6a 0x1b3c06b41919386 0x303a379c0dd0d62 0x112423947258892)))) (q (q (q (w 0x265a239c6f30e8e 0xbf434381af1516 0x1cde17784f3131a 0x923a3c0c70d79) (w 0x1b123dfc757130a 0xafc3c847c78d7a 0x1f3e06280e7130e 0x1e4240bc2930fe1)) (q (w 0x217e15f883389b6 0x261c138802d0321 0x3cc42f819184b2 0x18c1778a0f12c6) (w 0xb1440b882b0aaa 0x203a40bc4cd1182 0x196240bc817099a 0xa4c3f64659857e))) (q (q (w 0x642432c063102e 0x283c4b180f30cb2 0x1554432882705de 0x205c45188951016) (w 0x18dc08c486580c6 0x210414e87ec90df 0x18c40b886510e7 0x16740758a2e90cb)) (q (w 0x3ae31c85c5069a 0x17f243cc0cd0f4d 0x17142cf85570bd2 0x221e5d5820e910b) (w 0x13143ea48c985fe 0x234e2628aa891a3 0x1e8246cc29d1191 0x131454348ed853a))))) (q (q (q (q (w 0x245626b8bab11e3 0x104c2118c09107d 0x11a410486010666 0xad42bf8987018a) (w 0x17a44a188f70e42 0x13140fa8a870b9a 0x222c1dc8915060a 0x18e446c87ad1092)) (q (w 0xa44164491f89ae 0xbfc5d584d7098a 0xc2c48a42ff923e 0xbfe48f82ff103e) (w 0x15f42ca84050719 0x740c4818d038a 0x10b426b888a8afb 0x178c33283bb0afa))) (q (q (w 0x18e423586790c96 0x6c0df42ff85fe 0x187431283ff07fa 0xbec2e686770c02) (w 0xa440b7831f05ee 0x1834238401b8bca 0xbee1828baa837f 0x5218fc79f150e)) (q (w 0x18ba00ac2d905f2 0x62c0c683d5089a 0x207c15f878285b3 0xc9e2f4832685f3) (w 0x9ae182830b04d5 0x9ac44385a51241 0x190c1ea832f0c5e 0x18e400c801f0662)))) (q (q (q (w 0x131419380230cca 0x168c0ed426b89ae 0x26e412783de83b7 0x135c16e424f8596) (w 0xb7628083ba8597 0x23aa193c51b0771 0xcec44143df888e 0x17f43a085a70bc2)) (q (w 0x6cc0d885cd0d6a 0x26dc16381f5116e 0x146c17383050776 0x33406383271756) (w 0x19943e28861130e 0xafc46085e907de 0x10b621183b0860b 0x203c16583051055))) (q (q (w 0x2ec414c88c1108a 0x22d426d84c50f22 0x135c5d842cb89ae 0x2f440fa4305898a) (w 0x18943348165058e 0x26e22d1c59f0b8a 0xc122d2c25317a2 0x18020f7c7c503de)) (q (w 0xf5419746438be6 0xefe21383be8cd3 0x1f923dbc5090f6d 0xb943d7486191b2) (w 0x19d42fd84db041e 0xb6a33ac26d0e42 0x83c16dcbab064e 0x175c33a89430b9a)))))) (q (q (q (q (q (w 0x18e43f587a10676 0x195c2d488d90fe6 0x1aac19d46758aaa 0x136c3ca430b8616) (w 0xeec28d83708d57 0x19d426b86650fea 0x136c0af879286e3 0x1bfc27683de8ceb)) (q (w 0x2adc57b85e10e82 0x136c0d8877f02be 0x1fac3fb8a410676 0xf7e29a827b000e) (w 0x1d0634783b90535 0xf7e33c858107bd 0x2aa227dc51b09f5 0xee4262879f05f6))) (q (q (w 0x19943e6881309f6 0xf4c38842fb89ae 0x192c1dd85e30afa 0x11ac1ef83d385f6) (w 0x23421efc6650cf2 0xf7c408830d1756 0xc2c400430d89ae 0x13e43a0430b9012)) (q (w 0xf7e579866514ba 0x209413283030259 0xcec3cf82cf0b56 0xf7c2eb85eb0bd2) (w 0x146c16c412d8cca 0x4b43d4864f0f86 0x135c33286390616 0x21841b887f1061a)))) (q (q (q (w 0x199433c846b07a6 0xa3c408412d86e2 0x2184186812d105a 0xbf2096c3710fe2) (w 0x28ac47a88eb04fe 0x1fac3ff8a0705b3 0x16043f8830388d6 0x106420a83c08617)) (q (w 0x148c09984b10a42 0x261c138802d0d82 0x96423b872501ba 0x6c0ae8b7c8267) (w 0x4cc15a820f0a46 0x1fdc3d086390efe 0x1ffc3f28a0709b6 0xc363fa846b0fd6))) (q (q (w 0xc2c1868865116d 0xa443f2430b84da 0x1fcc096830b0fc6 0xc3626d879c8617) (w 0x136c3bf4371857e 0xf7e2798a1907a7 0xc2c09684b18ffe 0x136c3c9430b8fe2)) (q (w 0x15f648987e089f3 0x9260f282490065 0x1d8a185c30b0af9 0x28643bf457d883a) (w 0xc2a3a0ca070e23 0x2bfa096c12d0962 0x4b43f8430b85d6 0x1f9446487fe825b))))) (q (q (q (q (w 0x95c03c8b268963 0x148c211815d0eba 0x136c3bf816f041e 0x1e7e3f284b109e6) (w 0x19941dd88d91091 0x222c1dc831e8f5f 0x1eb426b8665098a 0x1e7c096431f91b2)) (q (w 0xb9c007412d8fe2 0x1dfc5d582bf0773 0x1e7e3ff84db041e 0x146c3ce87c30f05) (w 0x218626d85570f3a 0xa6a3cfc79f0259 0xa6e3328bab064e 0x1e843ff87e1041e))) (q (q (w 0xa6e14d8556864f 0xb5a193c79f064d 0x265c2af822307f2 0xbf434389f30502) (w 0x13cc4bf82ef01e6 0x4b41ef832685af 0xc0c3fa412d8fe2 0x181403c801b0afe)) (q (w 0x10ac3f180ad049e 0x1d741488257012e 0x83c291815902ba 0x1dfc258867909e6) (w 0x18e43d087e509b6 0xca00dc12d0b8a 0x2eaa019c0ab0426 0x83c3bf815f1736)))) (q (q (q (w 0x2ae15a84db0ffe 0x18e405589430ffd 0x13cc38840ab8b8a 0x2ae26d80ab0427) (w 0x1e743c0827d0535 0x6a127c4db02be 0x6e3f8812d0156 0x155a055c7250de5)) (q (w 0x1284517412d8a36 0x14745b8801a84af 0x6c34b87fe8537 0xa6c09882130a3a) (w 0x19603680648037 0x1e1200dc01b07a5 0x254124406d89b6 0x9262ef86808427))) (q (q (w 0x111c3e585af1331 0x28ac47581b10c1a 0xc0e14e801a8537 0xcf2193c6a711b1) (w 0x24d417f433d819a 0x1eba1efc06310a6 0xb4a1fcc4d71116 0x155c3ac84b1812e)) (q (w 0x107414d83f902be 0x14842098419082a 0x56406e801b09b6 0xc3214dc3030a46) (w 0x1c4642985df82be 0xc0c38886970535 0xc7c401429b8a46 0x12c2127c711049e))))))) (q (q (q (q (q (q (w 0x155c575878b0846 0x5840ac801b09b6 0xc0c1ef831f82be 0x2b2a14dc29b0a46) (w 0x93a388c6970bbe 0x18c29187110536 0x1f1c099424f8606 0x11dc5638725067a)) (q (w 0x162417a806d04b2 0x6c42388490b2e 0x88c271429b85b2 0x270c17782bd0d0e) (w 0x6465638ac90322 0x96416c84770536 0x1c9418180dd00c6 0x2f94348429b849e))) (q (q (w 0xbf4079822311d6 0xbbc4ce89ff0d0e 0xa6e127829b12aa 0xecc04b834711e1) (w 0x5743b1843b05a6 0x1f42d384db0f0a 0xa6c16b883f126a 0x18c127852302b2)) (q (w 0x2182127c3030036 0x136c3c1429b8d2e 0x57c271c293067b 0x93c2918691926e) (w 0x1a9c09c424f8036 0x29cc16189a88273 0x2b2c2eb81330d0e 0x106420a86050bfe)))) (q (q (q (w 0x200c12a85210826 0xa64181884b0ec6 0x37400d859f0b8a 0x148c0ae815f049e) (w 0x4cc181806c8267 0x1c9416c81908f3f 0x180a0c8c25908ee 0x10ac2f482550d2e)) (q (w 0x136c2ab8aeb0f3a 0xbf406447af8b3e 0x1ebc17781910b12 0x167c14c879f02c2) (w 0xe4c127801b00c6 0x24da064c5230266 0x4ce064852302be 0x4cc06484e30035))) (q (q (w 0x24d41a681f88193 0x167c2e28139107e 0x1f42d083b28267 0x4ca0c8c34d0942) (w 0x93c00d80630102 0x206291815f0192 0x136c57582551109 0x58416b830d0e22)) (q (w 0x148c00d830300da 0x20612780c90102 0x10c4262842502c5 0x58e3c587590322) (w 0x1494209819106e5 0x204064824f0036 0x20600d80810d22 0x17142cf89d90271))))) (q (q (q (q (w 0x4e60788bfe8193 0xcec0d88af71331 0x214c34b83f91482 0x37414e884b108e) (w 0x20427684f109e6 0x1dcc18c41f98036 0x93e57b82bf0e3e 0xdce2d7833b119d)) (q (w 0x2bac2ab80b50961 0xdcc3ea43f989b6 0x199434b83bb1756 0xba40fb895711c2) (w 0xc6413882e705da 0x10741fc89a1057e 0x135c29384130832 0x13ac06e801b098a))) (q (q (w 0x20427684f109e6 0x2d520fcc25903f2 0xcec52086ff0446 0xa64408437386e6) (w 0x149c20c82fb06e6 0x37433286970776 0x13cc275801b0e5a 0x7e404084ed09e2)) (q (w 0xb94232817683f3 0x136c48a894305fe 0x6c31c8acb10a6 0xbee2e2826d09e6) (w 0x80651e82b50401 0xbfe2e286650d2e 0x268415f8671049d 0xbfc470830d04b2)))) (q (q (q (w 0x6c2cf80c905f6 0x13b427884f301ba 0x1be2064c1f90102 0xbfc40e424f85d2) (w 0x167c14c895507f3 0x13cc00d81f90192 0x2bdc1b940c98102 0xeec3e1882d105e)) (q (w 0x13ac06e86650d2e 0x20427684f109e6 0x13cc00d83070192 0xbfa0fcc0c90102) (w 0xbfc45d44258b3e 0x6c14e859f0d2e 0x7e4064808109d6 0x7e4279830683f3))) (q (q (w 0x326040801b0192 0x7e61b5833706e5 0xcde424815f0d55 0xcdc0fc8675108d) (w 0x37434b83bb064e 0x13b427884f309d6 0x199404080c90a3e 0x10c614e884883f3)) (q (w 0x1bcc258c449118d 0xbea271c36b0fa6 0x12c435a42fb864e 0x202193c0610d8e) (w 0x2d5a17dc1f905f6 0xac27180610dd6 0xdac3e98399073a 0xeec19b406184b2)))))) (q (q (q (q (q (w 0x18419bc6650d2e 0xbec188815f02c2 0x32428f84eb00c6 0x1860fc853b0102) (w 0xe641ce802b064d 0xae06e836b0fa6 0xa744aa8161066e 0x147c275801b00c2)) (q (w 0x6a030c0810192 0x20427980610da2 0x13cc03080c90bbe 0x13cc14d40618102) (w 0x32404082fb02be 0x13cc00d830700c2 0x1844b280610102 0x1a5c18183de80c3))) (q (q (w 0x1b1405d86bc8193 0x32209ac987026a 0x2554030808109e6 0x18842508ae88193) (w 0xf54011801f0032 0xb9c5d58a770b56 0x18e44c38319018a 0x28220fcc69709ae)) (q (w 0x155c13e829b8b4e 0x13140fc82bf040e 0x6c031869709b6 0x324030808109d6) (w 0x1be420d8bc283f3 0x18418f42078e52 0x58a064c0c903f2 0xa64404416389b6)))) (q (q (q (w 0xa645048b3c83f3 0x1e9213ec5a70d2e 0x7e4262827d0532 0x204275801b09ae) (w 0x81a064c0c900c2 0x149c17682e903ee 0x268415f831904e2 0x1e74396815f04b2)) (q (w 0x238414e885309b6 0x13cc06e801b0192 0x18404084ed09e2 0x32422788248193) (w 0x18604084eb00c2 0x1ea450484c50591 0x1a5c26b85a70f86 0x20427580c900c2))) (q (q (w 0x13cc06483070036 0xa6a030c01b0102 0x1c6437a40818d2e 0x7e6262801e8193) (w 0x3a4211842f0e9e 0x20fc07581330276 0x18c1818935108e 0x1842c285810036)) (q (w 0xf7c2c388468267 0x18400d8697025e 0x2814429427d8cf2 0xc0c401884904fa) (w 0x20446841338266 0x16042aa81150146 0x1714100408189ae 0xbfc04040a38cca))))) (q (q (q (q (w 0x15fc00d852309d6 0x234a040c13300c2 0xbfc08a84fb1412 0x1842bf801b0f9a) (w 0x80634b84d70266 0xc6c11e81df0c05 0x60c1dd82e709d6 0x15fc34b82010bc6)) (q (w 0x204332813300c2 0x162c16b8b148103 0x3aa0efc5850aaa 0xc3425082bf174e) (w 0x148c27988391122 0x1842c2813303be 0x200416b881c81d7 0x1842c2813301d6))) (q (q (w 0xe4c16b40eb8102 0x77e41788d7022a 0x1bf40ee81391539 0x8f417682e9031e) (w 0xafc18e831904e2 0x1eec03e879d10f2 0x23844668a5709b6 0x15fc00d82590e6e)) (q (w 0x281441c420180c2 0x1840ef82010537 0x4cc0758081000e 0x14941cb895c83bf) (w 0x235c27982d705de 0xdc41384201905e 0x1842bf82590e6e 0x4640c7829b05f7)))) (q (q (q (w 0x18e40ef85c50402 0x3ac040813300c2 0x806177858883bf 0x77c400881d1026) (w 0x20409980610afe 0x187c435408181d6 0x20414c801a81d7 0x21242c088468103)) (q (w 0x18400d829d0267 0x6c2c285d283bf 0x10c400d429b80c2 0x13142118a86860f) (w 0xa6c0c8829d09ae 0x77e00d81df060e 0xa6e4238587107d 0x1d92181c0610606))) (q (q (w 0x4d458580c5028a 0x1c9417a806d10f2 0x214c279858908ee 0x200c423827d04b2) (w 0x128403e829d1096 0x1842bf801b0606 0x15540408159000e 0x4dc036413583be)) (q (w 0x200c12c894f04e2 0x171408c818f053a 0x20414c8639026a 0x207a036c1df0036) (w 0x1b600d806d053a 0xb4c1d8805309d1 0x15ec250807d0876 0x6a09ac57f022a))))))))) (q (q (q (q (q (q (q (q (w 0x57c355858502c6 0x2040ac8161026a 0x1b4235801b00c2 0xcdc26d812c826b) (w 0x29b412c873714ae 0x57c18880610afe 0x10ec509412d8aaa 0x1e743ac864b0bc6)) (q (w 0xb5c38881c509b6 0x1842bf812d0726 0x2072096c16102be 0x4640c782fb0402) (w 0x18e4096812f0b8a 0xcf4030857f0036 0x4d4040806d02be 0x1b62c3879280c3))) (q (q (w 0x18600d829900c1 0xff41c884d7003d 0x1f40c884c5075e 0x6a040c34d0942) (w 0x20fa00dc0610526 0x2242030c8490b0a 0x2022096c8d70b0a 0x1fc2097c8130b0a)) (q (w 0x4de26681358036 0x12ba0a2c1730fc9 0x77e09b81638036 0x11b4309427d899a) (w 0x14d419d885d0cf6 0x1e440ac8bae85a7 0x24a403e84db0236 0x96407782d31106)))) (q (q (q (w 0x18c1778a0f0f9e 0x6c1de82d38036 0xbee14c880e85af 0xc44165801b05ae) (w 0xbea16bc01b116a 0xef400d80f505a6 0xb4e00d82d7116a 0x1bf435e8139169d)) (q (w 0x4da16bc2e90ee6 0xb4e266827d05a6 0xc0e211842f0031 0x230418285a5153d) (w 0x167c31c84cd108a 0xc1e19180f50b8a 0x3d44608bab0609 0x17a439082e4861b))) (q (q (w 0x7bc182830d1286 0xc1c18884cd1182 0x18e42cf85c501ea 0xb4c09b801b04da) (w 0x287413f856681eb 0x6c17783bc83df 0x258c42f8b8685cb 0xb9429d82590fa6)) (q (w 0x4dc00d83bd0036 0x9f407a80dd05a6 0x20444140f5899a 0x2062bf8585099a) (w 0xb4c04080f505f5 0x1334235801b026e 0x6c26688b68103 0x19e443240818102))))) (q (q (q (q (w 0x4d418882ca81eb 0x230434b801b03be 0x6c04080f50036 0x3d414c813481eb) (w 0x192c51340f5899a 0x2cc37941378cca 0x1acc33989e683bf 0x14e431c83fb0a96)) (q (w 0x9f60f6864b0f8a 0x9f40c7885f04e1 0x6c07a808104b2 0x203c40b81f3077a) (w 0x16440b2801b0f8a 0x26fc04080f50a72 0x20407a813502c6 0x128c495401b899a))) (q (q (w 0x3d600d87fa8103 0x1d043f841359236 0x1fec04084db08d6 0x16a2040c1350036) (w 0x9aa09ac081053e 0x58e04085a90d46 0x281c3ff82ef10b9 0x4d423587f10fea)) (q (w 0xa543f187eb02c6 0x248c26680810b52 0x164c49040818036 0x20407a86450d46) (w 0x57c0b087588103 0x1ffc17787e281eb 0x197c1798684826b 0x1be415b827082c7)))) (q (q (q (w 0x6dc58586f1032a 0x258c14180f30f76 0xc0a0b2c259136e 0xce42d641b79586) (w 0x9ae2f28a5e83e7 0xcaa13ec61b08f9 0x265422e429f966e 0x232c0e0888e8597)) (q (w 0x6fa0e0c8bf1142 0xe3a0dfcb5107e6 0x2b02169c4830a2e 0x210a172c3390b06) (w 0x18ba17dc8410036 0x2032183c18b031a 0x1d32186c80b00c6 0x2b0218fc01b00c6))) (q (q (w 0xb0c0cc43278672 0x2bd40318786866f 0xff400f838e8677 0x1fc07f80ec867b) (w 0x5ec00f80230032 0x130426a84d1092a 0x12540bd86a9146e 0xf5407f8be280ff)) (q (w 0x10a42948435003e 0x3b626084d1092a 0x1aa424a817b1469 0x115c076807e86e3) (w 0x2ed403f40ed86e2 0x1aa426683670a06 0xa74076849502f6 0x3b630a827c80ff)))))) (q (q (q (q (q (w 0x1fc13ec50710f5 0x2e2203fc6a902f6 0x21a20b9c50702e6 0xdfa0bdc5ef070e) (w 0x726180810d0392 0xc063af80791011 0xdc63cb805911bd 0x1d4a055c0ab08e5)) (q (w 0xdfe2eb85e30d06 0x165c5ac86af0c09 0x20a40318826872f 0xf7e0068842877b) (w 0xafc00743fb85f6 0x18c00d88948853 0x6240c685788863 0x10d63e086510702))) (q (q (w 0x125c1d48055053d 0x1561c08651030a 0xa7e406801b0619 0x2922186c4c307a9) (w 0x1d0a227c18d0312 0x5c010846d8542 0x21ba239c7d7003a 0x843a144778b8a)) (q (w 0xc1a257c01d002e 0x1ef2183c44b0c72 0xdfc3048307135e 0xa4c3ab82ef0cb6) (w 0x1f7c23b8745095e 0x19442ba874b030e 0x5c3ed831f0eaa 0x6240c6801d0042)))) (q (q (q (w 0x1d5432885750bc6 0x6340c487db063e 0xdfe010801d002e 0xd7a186c4d30619) (w 0xdfc3a7435f86a6 0x8400e80170f9a 0x12be18f87da86ff 0x7400b84b18f82)) (q (w 0x135c4e244e38042 0x1d3422587db0c72 0x13a600e8021002e 0x146434986650fb5) (w 0x2b143ab82ef0ea6 0x1d3c0c4818b05ce 0x5c27187cd0ca2 0x1f6a27dc021003a))) (q (q (w 0x19443a98519154e 0x5c010801d0f9a 0x28844d7452589c6 0x10541ed871f0e7a) (w 0x16343a283390732 0x7400b802112ea 0x14a62bf87d10f66 0x141c01b84d107a9)) (q (w 0x1f6c29487c5092a 0x14941c383650ca2 0xe1c274846b120e 0x138c3e68651089e) (w 0x7400b874b06fe 0x1d5a227c4fb0042 0x138e17382ef158a 0x3bc274c2ef14fd))))) (q (q (q (q (w 0x141c570847f0eae 0x7400b8021092a 0x1c5c1eb86fe89f7 0x124207837907aa) (w 0x1d5c18788f910b6 0x1f443d981f103d6 0x12600e80170042 0x1240f5c2930e85)) (q (w 0x241c294848708a2 0x25d418384f50f7a 0x6243bd86830d0e 0x1f7c27d87c508d6) (w 0x1d2c3e6856b0fb6 0x113c2eb837f0ada 0x7400b80210e9e 0x62c01084e28093))) (q (q (w 0x62e0c4801d002e 0x62c34384eb0091 0x15ac3a785d70fbe 0x5c227837f0f9a) (w 0x113c2f18021003a 0x5c01084b10f9a 0x165421a4049803a 0x843ed831f0317)) (q (w 0x1243e6801d002e 0x8400e84ae8093 0xeda183c473002e 0x112c32a810305a6) (w 0x2d441b442d3891e 0x1efc0628b12861f 0x112c3ed84db0c72 0xe4c169853b091e)))) (q (q (q (w 0x8400b87550e9a 0x5c3a7801d0aaa 0xc7e024801d0042 0xf541bd89071529) (w 0x1d5426b848f098a 0x1f6c00b8021003a 0x5c3a6831f0f72 0x1f7a18fc01d0042)) (q (w 0x133439a87c51476 0x1f6c26d8025057e 0x5c3a682d30eae 0x1f244c7801d0042) (w 0x15540c68187063e 0x1d3c3aa874d0092 0xc7e00e80170042 0xda63d282990e85))) (q (q (w 0x7400b8021063e 0x7400b8368863f 0x14541ea43698042 0x1a5c51e437f8a1e) (w 0x840f544358cca 0xa5a227c01d002e 0x12be12c80cb01a6 0x2e843be84dd0fb5)) (q (w 0x113c3ab8259063e 0x1d3c239830706d2 0x12c600e80170042 0x138e4db81b3095d) (w 0x1934204840f1521 0x20f424b838e89f7 0x193400e83d5006e 0x13ec42d452586fe))))))) (q (q (q (q (q (q (w 0x1d4c1bf8525079a 0x5c01082e705de 0x5520f8c1f1003a 0x138c4c3437f89f6) (w 0x241c0f8831f0f66 0xda422787570962 0x1242aa83070eaa 0x5c010874f08e6)) (q (w 0x28e415144e3803a 0x14962228a5489f7 0xf520ecc0cb03b1 0x1f6c15f877d0992) (w 0x1d3c258836909c6 0xf5600e80170042 0x12bc0018ab516ad 0x1afc4db81b314aa))) (q (q (w 0x1ecc37e86ed1726 0x2d341ea83ef0fa2 0x113c024875704b2 0xda427182b7057a) (w 0x1d3c2398307063e 0xc7e00e80170042 0x12c418f890703e1 0xc1c3aa844f0eae)) (q (w 0x1d3c23980490aaa 0x23b400e80170042 0x6cc1b78566802f 0x86222845c803b) (w 0x61c4c740498196 0xff41c741f1831a 0x158c5a48560860f 0x125407f8972863f)))) (q (q (q (w 0xf5628c848686d3 0xcbc1968907090d 0x12345ae444f88d6 0x19b43b8886888e7) (w 0x178c2cb86250cd6 0x11a2258c69f0776 0x3444bb44e381d2 0x27444b545299742)) (q (w 0x2b5439245578a6a 0x11ec22d456b8142 0x15b6278871e88f7 0x2842135c38704d5) (w 0x112c2394579857e 0x12cc202835288e7 0x194422588210906 0x19441c38a228af7))) (q (q (w 0x7560ea85fe8b27 0x23a22d0c2e711f9 0x22744ac45a58036 0xda2d4c63708ee) (w 0xe0421e44ff89fe 0x138e1a784e2887b 0xafc3ce84db11d1 0x177e34f8abe8ba7)) (q (w 0x120a2f2c5cf159d 0xdec00c462181f6 0xf8c59e464594b2 0x2cf232dc4b307fe) (w 0x175c5d44671897e 0x19d6071811a8ce7 0x404348c0fb0f69 0x1aa632b89408d27))))) (q (q (q (q (w 0x26ea0edc6a303b5 0x137459e46ab812e 0x1ace264847f0a2e 0x206a362ca3714cd) (w 0x206423586c7853e 0x1bae18889548da3 0xd841f58039015d 0x10dc59e435b86b6)) (q (w 0x91c4dc82a686c3 0x1eac1a38b3c848f 0xa9e2258593087a 0x1c8c1a3c4cb0ce1) (w 0xa9e24482a70c1e 0xa9c0978593068d 0x18ba153c44b0912 0x2f405f84810976))) (q (q (w 0x15ec060862e817b 0x112c05e8469096e 0x2f629c86510c7a 0x256205fc65104d5) (w 0x2cf4060c3530b8e 0x17443da80bd017e 0x4bc29c87e117d6 0x2f631e857f0f4a)) (q (w 0x2cf426389ed0f01 0x104c21d842f0ebe 0x2f43f081910e46 0x64603e8b0e817b) (w 0x10bc1ff85111679 0x183c3f08b090322 0x206a05ec0bd14da 0x16142c384651316)))) (q (q (q (w 0x2f605e848b1012 0x2f605e82a7101d 0x6465618a31071d 0x9ae0868655090d) (w 0x1d7c17b81611005 0x186c33b842b0b9a 0x55424381410c4e 0x196c3d280ff02a2)) (q (w 0xa9e20183fd02b2 0x13821a3c42b0ebd 0xf3440783e3054e 0x112c247847c854f) (w 0xa9e1fe865b054e 0x1b121f5c49717f1 0x10de296852b0a5e 0xa7c32d83fd17f1))) (q (q (w 0xd1e0b08346887b 0x13840a08b1705ed 0x3fc247815102aa 0xf341f187a5087a) (w 0x56432d851d0806 0x1a9c14f861d0c2a 0x1a9c153443d9006 0x149c1a38803087a)) (q (w 0xa9e14f851d0826 0xa7c1538437101d 0x1a9c2e68bde854f 0x262a1a3c4870c2a) (w 0xe642aa83330672 0xd942098809060e 0xbdc4dc83470876 0x5440a98093012a)))))) (q (q (q (q (q (w 0x57c3af880301fe 0x1e94293815902ba 0x12e414f865b0826 0x2cf42648781096a) (w 0x203c1ac880b07c6 0x183a0a8c2a714ce 0x11f434983810346 0x2da217bc4970902)) (q (w 0x27b43af43078caa 0x13243c084130876 0x299c40783e3167a 0x16a43f04347854e) (w 0x10de0978a6d0b8a 0xd641f18151068e 0xe320a8c81b054e 0xeea153c79706e2))) (q (q (w 0x54449f43478d42 0x10f62758bf8871b 0x2a8c2e185dd1855 0x11f629f85430406) (w 0xfaa244cab1169d 0x1a4c49d43eb8a22 0x171408c898b007a 0x1554228853b0c6e)) (q (w 0xf63548819053e 0xec459983eb0605 0x2f42bf849700fa 0x183c14f83810fc2) (w 0x18121f5c6a91032 0x1a9c12384b5871a 0xfac2e2857f0f4a 0x17142bf84b4896f)))) (q (q (q (w 0x26cc3af44bb87d6 0x12dc40184130876 0x14ae1f58571101e 0x25941d086090461) (w 0x1f410583290a8e 0x7b42eb87a5092e 0xf42f982350fc2 0x171429585ff079a)) (q (w 0x12ec34b881d0afe 0xfac14f80bd1016 0x12dc40186a91032 0x71c0e9892e807b) (w 0x18ac22985b10f6a 0x1714546810d04d6 0xfac3548819053e 0x3bc24b847e838f))) (q (q (w 0x1e9432285d709d2 0x17fc01e8b3d0816 0x20042bf85c50a56 0xa7c25d8697103a) (w 0x200c354881907d6 0x103c3f081c7096e 0xf43228b3d0816 0x171429585ff0f4a)) (q (w 0x1aa440c829f07d6 0x13ac17b403d8afe 0x2b1440082ef0d0e 0x17cc11a82390fc2) (w 0x187c316862b0a72 0xf41e185f112f2 0x207429585ff0bae 0x18dc2bf84bb0d2e))))) (q (q (q (q (w 0x206414f83eb0b8a 0xf625b88030d52 0x71e28885171679 0xfac2e28a8d0fc1) (w 0x7b60b0831a83a7 0xfe2105c4c1101d 0x58440081ed05de 0x2424026869083db)) (q (w 0x191459e83b10816 0x134424884390f4a 0x1b6c10584390bf6 0x17140e9857f101e) (w 0x1aa440c829f07d6 0x72613281c883a7 0xb1c3af81d303da 0x8f43f0824d04aa))) (q (q (w 0xfac25b8803007a 0x206414f87a50afe 0x9340e4403d8d52 0x299a0e4c7a5058e) (w 0x1aa440c829f1212 0x74c0f6880e83a7 0x1a4c3af88030392 0xa7c546825504a6)) (q (w 0x16742e286a91032 0x1a9c12341c9847a 0xa7c391835883a7 0x1f820f6c6a91032) (w 0x14cc11841c98392 0x6d438d420b8c1a 0x15842b1831f0096 0x18141f9867f0416)))) (q (q (q (w 0x11ac0a885270a46 0x16742e2803d0726 0x202c0e48571101e 0xa7c397881303da) (w 0x1f8440086a91032 0xc6c40e82ef05e2 0x15c4407859d05fe 0x132432241518392)) (q (w 0x10ec5a281b589ba 0x5840af875f0f02 0x1aa440c829f0f4a 0x7242b8880f0b3a) (w 0x183456e87288417 0x175c4bd8561042e 0xd941c085ff1026 0x149c27a843d0826))) (q (q (w 0x2054402830b0a46 0x207401e8a7d0726 0x1aa440c829f092e 0x3fc0b38a1e842f) (w 0x104c27585ff12f6 0x206414f85270a46 0x1e0414f83810d52 0x82c0a882ff042e)) (q (w 0x20640e48571101e 0x16740f6880b0d52 0x10f429141518b8a 0x82c14f849702a2) (w 0x20640e48571101e 0x1a9c25a41518d52 0x16740e481511006 0x1cc5b541518b8a)))))))) (q (q (q (q (q (q (w 0x3fc0e3847e8393 0x82e04b8b3c83db 0x6d210bc4dd0c89 0x1aa440c829f0f4a) (w 0x8c63268aa6836b 0x20544028b2d1641 0x299c407423582b6 0xc6411a86608473)) (q (w 0xdec11c815d102a 0xe0440985db0cfe 0x254c3548819053e 0x8c440e42358f02) (w 0x206414f85d7046a 0xf448b84eb0d52 0x204c1b281511022 0x1aa440c829f0702))) (q (q (w 0xdec5b98238846b 0x8d43548819053e 0x6d63af81b50f02 0x1ec2ff856903b9) (w 0x6bc3f085a704aa 0xf448b85650bae 0xe04409853506ca 0x20443548819053e)) (q (w 0xf60da843b02a2 0x1ee40786db13c1 0x6d626e84c91679 0x1a4211ac4970879) (w 0x8e6288847f128a 0xf414f849703d9 0xa7a123c6a91032 0x996354881901fe)))) (q (q (q (w 0x1bc291815d0ebd 0x11fc35981c70f02 0x1ec01e829f04ca 0xeaa037c6a91032) (w 0xc0407f811b0076 0x1e04291815902ba 0x8e459e842f09ba 0xf41c9829f00de)) (q (w 0x1aa440c815100f6 0x1aa440c829f092e 0x1aa440c829f046a 0xf0c123403b807a) (w 0x1454118403b8076 0xcd422d403d8bd2 0x1ee2c680be80df 0x2fe27a84150a41))) (q (q (w 0xec40488051546 0x1af4377819682a3 0xe7c1cc802d008a 0x72c1ed844508c6) (w 0x2e0c29f820302a2 0x20242c38b01100a 0x54635488190076 0x26ba0aec2490d09)) (q (w 0x20444f281510c1a 0x2dfa0a8c03b1012 0x26f423d81cb9602 0x148c29383f30832) (w 0x1e044aa815f046b 0xd6440589e5036a 0x161c4028a67101e 0x2064408803b1012))))) (q (q (q (q (w 0x1141bc41b58d52 0x27d211cc399073e 0xe2c5d242478c9a 0x9960748a608493) (w 0xd943da80df1635 0x99428b81ed009a 0x18e41ac84d71012 0x2f402e844b0076)) (q (w 0x206a05ec81b091e 0xe8c1af41ed8076 0x37c2398bbf0966 0x120c5db804f0f6a) (w 0x18d4323818104ca 0x123c22580bd1032 0x135c40d404f81fe 0x27ac3af40bd838e))) (q (q (w 0x13340ac816d101e 0xee01d88090236 0x37c3da8bcb06b1 0x13c40d803b01d2) (w 0xee07f848f017a 0x1202027c0e712e1 0x42c12440bd8ca2 0x4ae0958a788217)) (q (w 0x6fa0c0c2a10ff9 0x82411641bf87e2 0x185457841c7855a 0x15541b942098c32) (w 0x228400688b08493 0xab622a866e84cb 0x154217bc4eb089d 0x6a631f81a906ae)))) (q (q (q (w 0xbfe3f680630fdd 0xc0631e83530a91 0xc2e44f8063115d 0xf2a1a9c3391379) (w 0x1f721acc0df01d2 0x16a1afc32d0656 0x11da064c3770192 0xa362e28959051a)) (q (w 0x61c2e2859d17a5 0x16144ea4187831a 0x16c142418d8b0e 0x18c459f405b8506) (w 0xd9e266836686e7 0x4aa182c4cd0609 0x129c047412b84d2 0xdde34b8ae4811f))) (q (q (w 0x76a1bcc4530c41 0x127402741db8c62 0xb5635382d4809f 0x278a191c3230b45) (w 0x146c1bf43a38b0e 0x32602580c886ff 0x1ce21f5c16908dd 0x62402a43f18b3a)) (q (w 0x626192887c80ab 0x12ba192cbb716c9 0x161446a43f381ba 0x160446543f9911e) (w 0x1614417444f91aa 0x5c45a34455904a 0x25b44fd80c501de 0x1ccc1e783650666)))))) (q (q (q (q (q (w 0x1ff21e7c0630ffa 0xcb43cb446f80c6 0x2a24011801f0032 0x1a7c33582dc88e7) (w 0x193c1848a6285bb 0x274c115857488f7 0x1f52115c64b0c4a 0x10cc2d584730b0e)) (q (w 0x178c16e820d084e 0x79c34f86790afe 0x2434145868c83cf 0x19ac28081dd0386) (w 0xd7400980190072 0x67c30284270866 0x45412685c902ee 0x15fc0f281e716de))) (q (q (w 0x6343dc41778d3e 0x634286847a831b 0xf3c0bb869f0cf2 0x274a0f2c457001a) (w 0xeec34782d114a2 0x19e40c685e30962 0x16142d541e78d3e 0x634512428b9552)) (q (w 0x5dc286869f0cf2 0x11ce00683cf08ae 0x11ee3c585850f29 0x5dc33c818d0951) (w 0x120e00683cf08ae 0x130c4a780d108f5 0x2dbc0c781a1025e 0xa2c0f28455022a)))) (q (q (q (w 0x5dc0f384730bd2 0x341e7850d08ae 0x17d40098b4a8517 0x2a642a5835d0072) (w 0x298c30a861f0516 0x19e40c6857f0906 0x4545b781e50d3e 0x115c0bb850d03ce)) (q (w 0x11cc2f583cf001a 0x4bc068894e8073 0x11ec2a6818f0342 0xe42e384d307ce) (w 0x79c5b7811508aa 0x115c0bb81e50a1a 0xe61e7800d0afe 0x4be2fc87f90c25))) (q (q (w 0x18fc13181a107d1 0x18c58c41778a72 0x2840f0896c831b 0x1c12c86f70bee) (w 0x2862208be504f6 0x5fc523865d0e0d 0x1042208be50142 0x237413d80070a76)) (q (w 0x155403183cf111e 0xe403188e9031a 0x18c22b81771036 0x4c1e7800d0afe) (w 0x18c53780630ffa 0x320bbc3cf001a 0x5fe1e7806314de 0x1d241e084f702b9))))) (q (q (q (w 0xdb4050806f0e1e 0x14e42358541106e 0x11045f288dd02ee 0x206c447855511d2) (w 0xe40bf87fd0532 0x21dc006857f079e 0x18c1e783f900c6 0x2a843ab4039801a)) (q (w 0x225a050c32d065e 0xe4421415d80c6 0x28f20bbc84f1082 0x18dc35385c514ca) (w 0x6362cd849282ff 0x22620f0c3e31469 0x20ba0f2c0630036 0x6c3f641e78caa))) (q (w 0x59c15942638ffa 0x22c21aec5130517 0x2284608800d08fe 0x46c07180e70ea2) (w 0x1b6c153024a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089819494550180372486),(3,1491011),(5,1108005919353659542),(6,66527433515093),(7,436884902144081949),(8,77378373754336014845100192),(10,9408979023550479835298),(11,163),(12,119860593524869),(13,139102516093015),(14,4058752127207096115207),(15,119860593524871),(16,5704417299),(17,119860593524883),(18,702641815212294172),(21,31435871731116695655735312),(25,515044718533180521813973803150),(27,9076798003793396162710),(28,123703179010133),(29,118211795648564),(30,140204712845519),(36,5704687635),(38,999917878961578119),(39,1013427024684040328),(42,70126220901799928511668391),(43,999908529421893767),(45,10847144912743133528070),(48,8486403099393105141824),(49,16979255381),(50,92368775815305),(51,8560262138234951311495),(54,8412417925680925843484),(55,46734747738185),(61,127008962699471),(63,139103322169537),(64,9335079439123485098071),(65,70126220906298579530875015),(66,90713400713236),(71,140752589545673),(72,8486529217774857560160),(80,65289927088805083517845558),(81,633902378470212595669413666848),(82,549698576082437136940555944072),(85,28412966872730374338822148),(90,10804756496),(93,391843405895991315),(94,8523395679932775022742),(95,69825498570825),(96,73752998423698609201070285),(100,3763487111394867273767),(106,1139533864852758624),(108,671072082297528349),(110,67),(112,118209647976595),(117,9445881522747726225598),(118,1103503968993730758),(122,702640713217089569),(132,999917878961954963),(133,1040450275608510599),(135,8191327264457543311495),(137,8560194581488607092818),(138,1035953272043544681),(140,1099008066954502308),(142,1031448024156020871),(145,698225385201766319417202982924),(149,118210050556051),(150,9371981927318366920809),(151,2474706541639984282934696663859250),(153,8486529200182671515712),(154,1144014372185055295),(155,1148557008704381118),(156,14647106643980540108804),(157,125908377215123),(158,5111771402567281864138860839272596),(162,123706333732928),(168,76472970616640665281011764),(171,534850247008262334054359171206),(174,1139536064278200407),(177,69825297080375),(178,17614340000019892293845105676510470190),(181,11275608092),(185,1153045214095024321),(187,9150598488138068787264),(189,9408884439714182652111),(190,222108194734179),(191,9335083933376794034340),(192,2064633),(193,140204712976574),(194,127008023060627),(195,139103590490275),(196,14647138180724011745284),(197,127007083225174),(198,1121530463003615447),(200,5172623584951930333818784113606856),(203,1315079681447600132),(204,1315106069726666756),(205,1035953269896061033),(212,8707894651364148945029),(213,626467786025566774630070681732),(214,1026919682631049348),(218,1139536063876202548),(219,77076990962261284754079877),(223,468430991934496847),(224,9297771557680960929864),(225,1035927981531652230),(226,127558852305022),(227,105016045478050),(228,950370033166598281),(229,32946364882313732575215653),(230,119860593524904),(231,9076843046387410395302),(232,1139534415414280360),(233,1139536612759576738),(234,8781713142958827839653),(235,124809201172684),(236,14647097636781151133702),(237,1139547611432919241),(239,3099179117818564100100),(240,9445746394417134674080),(241,32038895677780574146437148),(242,1139537157682937943),(243,1112515566226948150),(244,21194338637369003116783712553315309419619660472456),(245,100615112933508),(246,13490356276),(247,33249297426088228964261943),(248,125908377215139),(249,481942341511979081),(250,102266259734690),(252,1139527817539190919),(256,70126220505421030774808631),(259,1182071540035946371523825441805585645364953132),(260,1148552610657673382),(261,8043699249427126542388),(262,1153052362061512877),(263,139102516789416),(265,7674764365205163180177),(266,9334899274795613192332),(267,76472601839425866823909533),(272,30239925592079),(274,999885439275024526),(277,631425288912419899384035377314),(278,860289795288826018),(280,1148557009174118615),(282,257522057127355562970397032480),(283,7047444454062500708488),(284,807168341448901064183173947460),(289,837766848812695697),(291,9408839394919600980130),(292,2555838656236901012812690897838146),(295,118780872779649556926545964),(299,1031441426750709908),(301,32989308690452),(305,92367097618516),(306,1135024768069607528),(307,7748456756011550802067),(309,999917328870719671),(318,1153045214095024288),(324,8191286718314249896081),(325,999919526551462038),(326,9335151506615074193608),(331,212945636320753039272520499204),(333,8412616123098266935360),(335,1139528365549494324),(338,69825297096763),(339,9408879935014238273736),(342,74357940935341589365407891),(343,1139538264443338948),(344,468430989786751023),(345,8191340761509778399382),(354,15033172032),(355,102266461036706),(356,981897982156128310),(357,46733271146516),(358,851279847053607069),(359,1139514621721690274),(360,1026930677478531177),(361,8486470664937690030214),(362,9335083936125573103778),(363,1182079706313987707294388824990926874981056516),(364,38387232159454252388393015),(365,1153061706232332450),(366,140203236532443),(367,1148557007630278818),(369,9408978992213727133853),(370,486445391383535689),(379,74356870735914802328141919),(380,7084369465202650300469),(381,9335016377178527531072),(382,69825297276990),(383,139102583947432),(384,71335183677961896652873934),(385,119860794826885),(386,139102516789344),(387,999917878962176183),(388,1148522920622260386),(389,1139547059529613432),(390,123708883886237),(391,3837386691974577856580),(399,807170154911494033511581073480),(400,80273342496835),(401,9445872514449094074537),(402,4990042280206309504225031604060308),(403,3984965150914137202761),(404,60755385385630143480086664),(405,887298196832829572),(406,896305396087570564),(407,950348591616016516),(408,124804368744580),(411,88255274455431388474875908),(413,9335034403677772824780),(414,8486484173537817460935),(416,46734411726853),(418,617050328453922884),(419,1148555359436914881),(425,486445941139349577),(428,959380530956247174),(429,564564738657319343602615451793),(430,1148538314254688406),(431,571993587560425658023180025988),(432,8043721781721263382580),(433,105015239254048),(435,139103322095700),(436,15101255878),(438,2810196101982528665275838159167243878187081832),(440,140203236565127),(441,139104932913368),(442,12027664488512367419398),(443,1148557009576493229),(444,1108004270018969747),(447,9408807865323961450646),(454,14027227188),(455,1035941177416278150),(456,1035945575865442438),(459,5111781309714853257396911036825769),(464,572024230267854903),(465,4464566976134219612168),(474,10805313564),(475,122060220833975),(476,860240859504279581),(477,1153061709118496990),(478,1139528367697477686),(479,1153045214162182304),(480,15053020595190753755202),(482,923326993851793540),(483,138553499222172),(484,91813382119477),(485,932334193106534532),(487,123708547719253),(488,986377388634980484),(489,139102516477980),(490,9408947481311798935702),(493,468429892288651341),(494,200118431686700),(495,7896071221203576725568),(496,8560262140434176327816),(498,1153052362061488304),(501,67102135271651103778979985),(504,77078356084374783311388834),(505,25995041347460474903633926),(508,1135033563357323369),(509,9335016377178527694912),(512,761166618121920597),(527,77078356093375935049818165),(530,77078356084351136831119392),(532,436884902144024605),(534,8560262141533687955592),(536,1139533859148005463),(538,140204712960188),(539,626461740474014395408354975796),(542,118761685827679),(551,1135033565236371561),(554,8486403093895547002934),(566,136898996650116),(567,11275001941),(570,1139547059462455416),(571,139103724937380),(573,8486403079601895841820),(574,172881887584471195191372177407473497948218),(575,999917878962077846),(578,1148536666665328775),(580,3837386691972967055367),(594,572010484292018208),(596,140200551743650),(606,9445804952206936891567),(625,9002984002601856082053),(636,1139536064345309212),(637,5030569956678113783770644405731476),(638,311992929939422362203222278210),(639,9076811514592278274198),(658,84023517686049007905202226),(660,382843356084346909),(667,125909182521477),(679,9408979015856448610466),(681,1071984270166614182),(683,3837386693622905561120),(686,1747451633954234372),(693,262474119515960996575675080723),(694,1002763471934474052089535889474),(695,77380033916260054219915316),(699,1071984270166769830),(700,743129676201041940),(702,7084198295982559535168),(708,70126220505421030774784055),(709,9371981942711529709673),(720,105007051874326),(722,1144031411797172311),(725,981897982156275784),(726,58830852235332),(730,70126220825214540153864254),(731,9408884439714383839398),(732,1139534412997115932),(733,468429892288585764),(735,200118431940684),(736,200118431940652),(737,200118431744044),(745,9371905325438677262389),(751,9408884439714115485872),(752,1648386740299874350),(754,9445777913566272553133),(755,5192923327529889717900547305373858),(773,2150158270771006118239079124811820),(800,972894631594852533),(801,633902075611559374769184178350),(802,8043748802220925706402),(809,1139534415010627612),(812,9335065857397042421813),(816,14905446628856040898589),(817,9408884439714182586569),(819,1139538264443338916),(820,65894242622850078675615876),(825,1153061707440439407),(826,7969714102104635801733),(839,1153061708313116862),(842,1148557009912447198),(846,314466089897991990341588664373),(852,2039860),(853,5152281747273962531056821728362641),(856,1751936540138848260),(858,1769950938648330244),(859,1787965337157812228),(860,46732801245204),(861,1751958533056086060),(862,1823994134176776196),(863,3318039),(864,1842008532686258180),(865,9999917124),(866,633901772974213054942042914868),(867,117659824758836),(868,15089914069593136472110),(869,972865490509791241),(870,292763115857379348),(872,136351522152500),(873,1148557009711014095),(874,3186967),(876,3252503),(878,139104663568468),(879,3350807),(882,3318043),(883,628940642424331268322118254734),(885,1581108),(886,3252517),(889,3099179116718851145732),(892,1769972931565568044),(893,14352044320389790793794),(894,1783483730447679532),(895,14499618272979467206722),(896,1819512527466643500),(897,1842030525603495980),(901,1148557008569802909),(902,1139523968308584512),(905,138549807693961),(906,51683154124822),(908,3318087),(910,14794766178158820032578),(911,14942340130748496445506),(914,51682885427219),(915,1837537925454839866),(917,262470492295739760873408970758),(920,7969898772232433639560),(922,17114521813),(929,92368775725188),(930,1026900988382969956),(931,122406174444905658178387972),(933,900800198816596040),(934,954843394345042004),(935,864771401797632064),(936,138548264091780),(937,1143994578694602878),(938,963850593599782998),(939,819735405523927094),(941,544994935452770340),(953,14905446628856175190060),(963,981901280825409620),(964,1035908187637710950),(971,140203236565190),(977,515041091276020755919761637440),(979,454892702778163205),(984,1008886589873487968),(987,1148557008704381135),(989,454899300049502253),(991,450657327793896215046481420308),(993,1153061709319749815),(1001,468430991934283783),(1004,1324087980348203017),(1012,3837377668281373466660),(1027,1134992872366907445),(1041,8449581680390435315848),(1048,876598),(1049,1139533865322020892),(1054,1148538315932745878),(1062,17248821416),(1067,1117012568181407864),(1070,4685936917166730846270),(1073,9445804950009323200717),(1074,9372085527155850346583),(1075,2064438),(1078,7969930299079227113605),(1080,123708883837075),(1081,14227767360),(1082,1116972980930379896),(1084,454892702778236933),(1110,936844940499099784),(1133,1139537156407820316),(1135,140203236565158),(1137,9445881518899099697314),(1141,463922444504809545),(1143,51682885672982),(1145,9408812373322977894598),(1147,1153061708313116883),(1149,1040449725718405270),(1150,34088551882774),(1151,5839167508),(1152,9408839395470833500310),(1153,140202229817554),(1154,6936791011218812985484),(1156,1013428127551529110),(1157,73752444949314405024301189),(1159,983104),(1160,130304208306228),(1163,495453140528439366),(1164,51682885673030),(1166,936835043887792261),(1171,8781695141207319584934),(1172,119303454752840),(1174,119303454769224),(1176,46733606690845),(1177,1148545463832068262),(1179,524342),(1180,47832447107091),(1181,1040449725517078678),(1182,135255031472338),(1185,9445881522748867313852),(1186,999917878962102407),(1187,572024229194113079),(1189,1157564204669730870),(1190,10469507100),(1191,30240126828564),(1192,12953485364),(1193,12080119860),(1194,524340),(1195,262470492037476332793191841836),(1197,7933005284632488460420),(1200,9999917138),(1201,47832917008403),(1202,442420),(1203,10469425180),(1206,47834460618772),(1207,9445746397715736690881),(1210,69825498669118),(1211,46733808001044),(1212,125907840344228),(1214,77379554463061318557016224),(1216,1040445326731427912),(1217,292763116192899092),(1218,292764215905853460),(1219,32989040254996),(1220,32039670540121858879045636),(1221,9334935305786890158132),(1222,571992890495352870),(1224,8560262140434176311432),(1225,8560262144832491298952),(1227,572010484829143110),(1228,311994441502525245713119985710),(1229,274854729019115366590001463342),(1231,1139514621251829917),(1232,292763116058705949),(1233,436900845800923153),(1234,9445881522749001547998),(1235,490934144717955118),(1236,2576128490155799620174094440783916),(1237,32989040255012),(1238,9445881510652762488994),(1239,55531042127945),(1240,32040223829836485148057604),(1241,53331683188753),(1243,34088551882790),(1245,628940642424331266672850813070),(1246,486445941139349572),(1249,571992890495377446),(1251,46734747541533),(1252,69822679752751),(1253,9445881521099734106327),(1254,8412616123095850721344),(1255,77380034150470326601253037),(1257,1148555905367113890),(1259,70126220933327874010955926),(1262,55531042054164),(1263,7379562376143317762068),(1271,1153052362330144973),(1275,1148553160883396798),(1276,9445881522749001547966),(1277,47834460635158),(1278,30240126844950),(1279,572008833883758630),(1280,8560320698775009263749),(1281,47833453846550),(1283,1144031964371361887),(1285,1148553160883421371),(1287,571992890495377430),(1291,88859885128367218314625030),(1292,53332622712861),(1293,9002984003701568995476),(1296,13429698115552707969092),(1300,314470321470415540720478142508),(1302,8560302678878136598664),(1305,382851053739647047),(1306,9445746394417134698656),(1307,9445746394417134690464),(1309,4685909879624235933725),(1310,1153060609606852796),(1311,463918595878494230),(1314,887266306565939208),(1315,549493036112338997),(1317,118211795779765),(1319,1040457422433992870),(1321,9408852906269715611798),(1322,10256777048639016419346),(1323,9371972920119112179817),(1325,8523409190730717511816),(1330,9261364533069014925476),(1333,8412670170691841892436),(1335,1135032463845695593),(1336,6715317451105015078933),(1338,382843355748802580),(1339,9445881522749001416894),(1340,968371786755506323),(1341,74960116002972966844801046),(1342,69825498669088),(1344,9445881522747390746814),(1345,140204712845505),(1346,74961370777932934717407352),(1347,981897982156210240),(1351,3136216737647807332357),(1353,119311306784854),(1354,972895730905170070),(1355,138553096519884),(1357,8523395679932775022793),(1361,4021795574921199894572),(1362,7379508363184359145493),(1364,1035947774888738918),(1365,8486204891529061244949),(1366,4464566973385440542788),(1367,9408979018605227597986),(1368,468430992672219143),(1369,391858251249393671),(1371,3837386691975785865248),(1372,1153061709319692471),(1373,9445701345220747591734),(1374,138553432137854),(1376,486445941273698372),(1380,69825297129531),(1381,17248010304),(1382,2064448),(1384,1148544913740849353),(1385,468430992873545735),(1388,69826370846779),(1389,17614360195764928077432756408097587204),(1391,1148555359436914878),(1393,1837537925454880826),(1395,7563903741933061734533),(1402,981902380337037398),(1403,53331481927712),(1404,9408947493957323702462),(1405,17046683712),(1406,9076798001594171441302),(1408,6107603012),(1410,468430992873914404),(1411,8781650092015966797966),(1413,30830043577577798159613956),(1414,70126220906306276918108296),(1418,8486529194685113376822),(1420,16912818230),(1422,633902378211985201893505482950),(1424,122408425186410819356295234),(1425,119688342092277903713206338),(1426,436900846203641888),(1428,7563957791726800871560),(1429,1004420928095387712),(1432,70125667467949770584162437),(1433,574473094970082794893887996036),(1435,8560262142083443769477),(1436,574473094970082798742581878982),(1437,1135017066924613713),(1440,3837359659931050475552),(1441,247607957346947703477347958790),(1443,8301940149613870891156),(1446,463906499438460975),(1449,32038674285319895036256262),(1451,88255274473445787856699396),(1453,382838957366747165),(1455,905315893877219460),(1457,140202833805520),(1459,968366288995926148),(1462,972895730502000735),(1463,1035937876733272169),(1464,141304224088128),(1466,62870636653085369849487496),(1467,1139537714687410376),(1469,9076770979996407218326),(1471,4021795574921199894565),(1472,10810269458237556883522),(1473,3837377684775725768740),(1474,53332421566496),(1475,2028404388097684947838993942331398),(1476,9445746397715669524640),(1478,1108007568621101266),(1481,14905446628856040955950),(1483,1139547060267761784),(1484,1040450275608510665),(1486,1121513419298078901),(1487,140204713099439),(1488,382841706011574301),(1489,382841706145816605),(1492,1153061708313141438),(1493,140754602811582),(1494,572017632325853246),(1496,1008926177124515936),(1497,571992890830938160),(1499,9076770979996205965462),(1500,9445872507302469804233),(1501,1148554810553467081),(1502,571992890830938144),(1503,9002984002601856114836),(1504,7674606730970861240456),(1506,1062977070777794597),(1508,139102046716061),(1509,999917878962151559),(1510,139104932921559),(1515,1040457422434017446),(1517,9445881522748867059900),(1518,1153061709319692351),(1528,119687567288493311217205314),(1532,122060287959238),(1537,53331213426705),(1542,549493036447842323),(1544,8191336262859966857351),(1545,454910295165779973),(1550,31435797935129352936595509),(1552,4058752127208505663561),(1553,1035941177416278159),(1554,454910297112125460),(1555,572024229798355023),(1556,1002768005627685544232784904196),(1561,32040297616812779986280454),(1562,14905541226988472623148),(1566,119687567144360528807575596),(1567,1116998272919339061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506320 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22fc1f4cb3b1365 0x21441b4849708e7 0x11ca241c777053a 0x1004450804f0942) (w 0x30443bb84831162 0xdb40aa88dd0126 0xa74428828b024e 0x119401f404f82a6)) (q (w 0x1004450808b033a 0x136454b446591ba 0x228423281f5013a 0x5543ed88dd0802) (w 0x1d44145812706da 0x10060a98125009e 0x2541f4c3e90eed 0x90c057446590a2))) (q (q (w 0x2341f18465013e 0x125424b8a97117e 0x1d4420088b106fe 0x4940aa87db009e) (w 0xa2c0a9812706da 0x90c1ad404f853a 0xd541f18357013e 0x67401f80130786)) (q (w 0xfa204fc1f50116 0x214404f8a97012e 0x125413242438fb6 0x55412188bf093a) (w 0x239408d81270516 0x494389829d0542 0x17242ff424382a6 0x90c2bf8a6f058e)))) (q (q (q (w 0x27c54b840f0806 0xa84472828b02aa 0x1f6c0fa81250e26 0x137a04fc153024e) (w 0x27c2508b470696 0x7d4045819d007e 0x46c093828b0fb6 0x27e0a981250e26)) (q (w 0xf9c1f681d5007d 0x27454b808d07c6 0x55404f823b045e 0x54c09287130516) (w 0x1abc1cb8642807f 0x228401c88b0811b 0x23204fc49d092a 0x1f6c0fa85cf058e))) (q (q (w 0x26c00f804f07c6 0x27c09380990516 0xa7408d82a111ca 0x49401f87510e26) (w 0x12aa027c15502a6 0x14e452785cf0602 0x15fc47283f914de 0x67c1cb844e811b)) (q (w 0xb1c19485cf085e 0x13c04688e50fb6 0x14400f81f5013e 0x1d44608809b0132) (w 0xa8414e88e5007e 0xa2c0aa87db0236 0x54c0928713024e 0xb1c04281dc807f))))) (q (q (q (q (w 0xdb2027c7db0afe 0x314389804f022e 0x49c0aa828b00a2 0x38c3a88293106e) (w 0x39440d8153024a 0x604472403f807e 0x1cc33a403f807e 0x1464be8a2c809f)) (q (w 0x2b9a039c2a915c5 0x4a40fa8a97034a 0x24140a18751024e 0xfa042c7db059a) (w 0x2f02046c1470292 0x195c18882a307c6 0x3204cc16d04f6 0x2c2c5a183f30b02))) (q (q (w 0x26dc10c81f7008e 0x32c173831711fa 0x131c25988a1007e 0x26ac0168099152e) (w 0x2340a182b5130e 0x21440d82a304b2 0x25c04a816d10ee 0x9ec18886570126)) (q (w 0x21403b87fc810b 0x60401c88e4810b 0xa3c34e881a811b 0x22fc47484f30882) (w 0x2462049c27b011a 0x8044ff88d50ab2 0x15fc049883705de 0x239447484f3001a)))) (q (q (q (w 0x24e566808d117e 0x29a04ac44112c1 0x22403b808507c6 0x146c0b08a970eee) (w 0x7dc1ae803f063a 0x21445c3819905ce 0x1ba40b3881b04b2 0x24ca01fc8770d62)) (q (w 0x1eec22787730792 0x9642bf88dd0a76 0x206c137803e810b 0x23540d785b6807f) (w 0x2e4c3b98b4d136e 0x232c01f89ab057a 0x23fc06986bd010a 0x23bc392836501de))) (q (q (w 0x15fc43b88dd08e2 0x2acc04a8093001a 0x23945d0879b0882 0xa74428808d117e) (w 0x2c6414c881b04b2 0x291c5a6817c810b 0x1c9c37e845b067e 0xaf435b86bd0782)) (q (w 0x32c0698005056e 0x21dc46e894f1356 0x44c447409984b2 0x116c037803f0666) (w 0x237436083c108ba 0x254006857f10ee 0x26412c8ba10f36 0x2acc04284f109da)))))) (q (q (q (q (q (w 0xa7442882991036 0x239404986791632 0xfe220808d117e 0x256069803112d9) (w 0x1564064806f0ad5 0x3c449c896313f6 0x116a04fc00d0882 0x25404f803f0a7a)) (q (w 0x21427884ed0132 0xa64428881b1566 0x21dc46e829d1632 0x3404688bf0882) (w 0x1ff4049867911ca 0x2165a682d6807f 0x23633585130d19 0x1bf201fc181007d))) (q (q (w 0x111439540938312 0x256231845d0886 0x125407d845314a5 0x26a436f8a548133) (w 0x184422184450782 0x32621c8b62813f 0xa0a072c6ad02e5 0x18cc0c640f19406)) (q (w 0x45e07f8bb68227 0x11fc1c1807902ad 0x4a62788b2480f3 0x1e208cc63d0231) (w 0xa4c3f04079892e 0x51e0a8881a8287 0x52610c821d0acd 0x1aea008c6a70021)))) (q (q (q (w 0x1844292415185da 0x170439d86d502af 0x1a9c129856e82e7 0x7f41028bb31006) (w 0x182434185d702e6 0x14ec40d846b0fc2 0x202c0a18801028e 0x16fa0b9c80f0076)) (q (w 0x5cc03786fb0e76 0x201440a81470a76 0x7b440480bf1016 0x51e407803b12ea) (w 0x5ce0598ab10e55 0xa0c0d982610e55 0x16142998173050e 0x167c31b898b0a92))) (q (q (w 0x116c40889110666 0x200440a89af08ba 0x206440587e10286 0x26220b9c81b0d52) (w 0xe641cd84190052 0x157c527881282fb 0x266a0c4c1af06ca 0x205421b858507ae)) (q (w 0x20243548819100a 0x5f40c48810831b 0x1cac04a818d06a6 0xa0c3418223008e) (w 0x184430484450502 0x2fc405881502e6 0xec4ba81ed1012 0x206c0a18801101e))))) (q (q (q (q (w 0xbbc4a9403b828e 0xee01d81431002 0x1b1a0a1c42b06c1 0xee35488190076) (w 0x82a0a3c6a90da1 0x1dc05780ad0112 0x2260a1816704aa 0x1f8401e84250369)) (q (w 0x51c406803b103a 0x2544401881b101e 0x12a41c68b748287 0x95404480ff06ba) (w 0x57c3af878100ee 0x5644a8880302c2 0x20740a3880d0286 0x1e9440787e10076))) (q (q (w 0x1b12044c1710077 0x206414f86a5092a 0x22440d803b0d52 0x2262048c228077) (w 0x1a0416183f51351 0x110c1ec898705fa 0x3444e384630c12 0x133444941438a42)) (q (w 0x5ce14e87ee828f 0x2bd20bec3f70ac1 0x2bd20c4c4c109a2 0xaaa0c6c5010a12) (w 0x69632f825f05e6 0xaa433e870300e5 0x46c03b82a2836b 0x57600d815c83ab)))) (q (q (q (w 0xea0f6c0ef11f9 0xfc45041fd851e 0x18c01f42019162 0x70e11981c2807f) (w 0x176c0d882b10451 0x8a2105c2f50442 0x8842ed81b11392 0x87c56d421d85ea)) (q (w 0x87e12c88fd050a 0x886326850f006d 0x53e0a9840d029d 0x2cda114c25d1819) (w 0x228a117c5950702 0x2f12119c8b30072 0x1914243423b8666 0xd601a83ca8487))) (q (q (w 0x22920f2c1e51151 0x574453425d8862 0x996156802284bf 0x1e3a143c5130565) (w 0x62147c78d00c6 0x14214fc4d30986 0x13743c340518872 0x13b438a42a38992)) (q (w 0xaae10c81648553 0x1dcc079802d0d79 0x24e413882730f76 0x9ec00389b7050a) (w 0x11c1f940f384b2 0x283c4e18275050b 0xa02156c25905de 0xa1612c8283050a))))))) (q (q (q (q (q (q (w 0x270c07781af13ad 0x3fc54a42b1941e 0x86610c83168567 0xb1e3f583390fd9) (w 0x602166c4db0f1d 0xbfc100418186e6 0x60424c84a305af 0x21c419641818542)) (q (w 0x64334429f853e 0x210403188428653 0xca600f832886ab 0x2ec2132c26904c9) (w 0xcd44d442698a22 0x14c40bc84e686b7 0x12021b0c3cd0786 0x5421b6c453020e))) (q (q (w 0xb7c01d415185d2 0x195c188890e85bf 0x132c1df81cc86e7 0x5161888145097e) (w 0x269202bc0570721 0x193428a88f3080e 0x6c3f7844b041e 0x1ff41b987fb0d36)) (q (w 0x2a0c3fe438d8ffe 0x1fb41c8c46f0fde 0x98a1c6c7ff071a 0xdcc3fd87ef0722) (w 0xe341c887ed091e 0xf40e6438d8ffe 0x1f8a1c8c4dd0992 0x146c14443978522)))) (q (q (q (w 0x1fb424d81448513 0x39435687ef079e 0xefe13187ee828b 0x1fbc23783730ff6) (w 0x11fc59b8b668787 0xf0c24b837b1796 0xf0c28b857f0846 0xdec24b82b28787)) (q (w 0x1fec00687ef0793 0xaca1e1c3c306e6 0x12841df83cf86f6 0xdcc3fd83c30fda) (w 0xf0e2ca8926877f 0x2f243bf814312a9 0x1fdc3f382910fc6 0xefc3fe838d0622))) (q (q (w 0xd021ecc1450fe2 0x1b5c37f86b5019e 0x2552067c44502ae 0x1dfc0d980cf148e) (w 0x1ff41488bc90fc6 0xc443fb87e70ab6 0x13bc2ec846b077e 0x19ec33f81450fe2)) (q (w 0x2552067c38d07b2 0xd061cb8311136e 0xe341ec867f019e 0xe5e5e487fc819f) (w 0x19fc290841300a9 0xf0c31581af0682 0x16541c086510ae6 0x1fc42eb80cf0fea))))) (q (q (q (q (w 0x2552067c38d028a 0xc4449d843f138e 0xcfc3f9434181fe 0xad43f1817f1352) (w 0x1a0c199818f03fe 0x1ae41398291184e 0x1844304844308c6 0x1bac4e380d10ffa)) (q (w 0x1fdc3f383410fea 0x5143f880cf071a 0xb5c1df83970efe 0x41c23f40cf88ae) (w 0x2dbc03d82d0828b 0xc6c0a4866082ff 0xa4633f8149801e 0x1fea1a0c00d04c5))) (q (q (w 0x1ff21dfc7f50302 0x28dc0e843d9899a 0x17ac25e868a83a3 0xfd628c88e287d3) (w 0x6421fbc03f0fdd 0x7320c8c3cd0a1e 0x9ca1e6c4b30a2e 0xc7410d86cd0c16)) (q (w 0x185c53244018632 0x30631e80c08807 0x101e46e801b1135 0x265a1a0c29d0681) (w 0x10365d682fd0abe 0xea080c10111f5 0x18ec01d427984f2 0xa6614c803a881f)))) (q (q (q (w 0x6b20d0c1a10075 0xb8401d41ad84da 0x1096320803a85c3 0xea218ca4b0075) (w 0x38401d42cf859e 0x10de385803a81c3 0x2a920d5c26d0355 0xfc401d444184da)) (q (w 0x1196136886487e3 0xea237c26d09f5 0x6a401d4471973a 0x6a613681d48077) (w 0x7561a189770f4d 0x9b644f81811131 0x9da0c8c4950321 0x75a13bc0d3151e))) (q (q (w 0x8620ebc57507ca 0x22a210cc0f30ee6 0x2c32136c26d00c6 0x4941e243438922) (w 0x120e3268afc88e7 0x2422249c51917f1 0x132c25f8023020e 0xeac0268034820f)) (q (w 0x242c1e5403588ce 0xdec076844b006a 0x12442818bcb002e 0x132c54b8439020e) (w 0x191201ac4cd097e 0x228a026c4c109a2 0x3b617382ef026e 0x3b607683411081)))))) (q (q (q (q (q (w 0x8b2083cb05112d 0xe9c1d283e5041a 0x19ac33684810486 0x1934347868911ee) (w 0x19ac2878688826f 0x59c237422d8c9a 0x38c06d83c48487 0xafc16688b08683)) (q (w 0x1e3c26a88b0859b 0x5442ae437b857e 0x34c14289ab074b 0x27e40e385fc874f) (w 0x88c11389b6838f 0xeae21a88a6844f 0x95a233c51315e9 0x133c45f425781ce))) (q (q (w 0x1284411449b900e 0x72609d81f10392 0x7241f184230651 0x20a0e4c13b089a) (w 0x1ac19640838b1e 0x15a194c3b30752 0xe0c0e0852702b2 0xebc25984b9098a)) (q (w 0x14ec035801f0106 0xf8c20984570726 0x138c2ce83290846 0x7240f8813b0c7a) (w 0x6aa02bc34d0942 0xcc41d784e500fa 0x10e402b832d07a2 0x138c2ce832907c6)))) (q (q (q (w 0x12840e4842504ae 0xd3431e81f10276 0x1ae266825c80af 0x146c041c61f15f1) (w 0x6ae184868a8277 0x98a0e4c3eb0eb9 0x3040e641f1807e 0x3065b782d102fe)) (q (w 0x1a0a12bc0450d81 0xccc50d4263844e 0xd9430a805d0736 0x3043f743098236) (w 0x136c3fe40c183e2 0x1ffc01e820e8653 0x4d40a487f4869b 0x1c7c1db865106ca))) (q (q (w 0x2d041e68bb70566 0x10c419983e7041e 0x2bdc24787fd0896 0x1dfc0af8a7d0cf2) (w 0x1fac3fb80ff0652 0x1fbc3f383d90fe2 0x1294200414983e2 0xafc0af8a7d1306)) (q (w 0x3145df83cc8753 0xc6409a83a9060e 0x1fdc33c8149057e 0x1ff431c844b0fce) (w 0x2bdc0f887ef091e 0x1fac194877f02be 0x1fbc1a683d90fe2 0x3020a4c7fd03e2))))) (q (q (q (q (w 0xd12060c7fd098a 0x5bc159811b06ca 0xd6450d833301fe 0x1f9410785171796) (w 0x1fac24780c10292 0x18e40f887ef0f42 0x122c1e740c18ffa 0x1fbc06087fd041e)) (q (w 0x145c10740c183e2 0x191c246844b171a 0x5263fe80c10ff6 0x1ff434a85e9041d) (w 0x1f920b7c0c10ff6 0x3043fd83731432 0x1fc40a4816f140e 0x5be3fe83d307b2))) (q (q (w 0x83c1ff840b0bf5 0x1a8c0b7859b0b8a 0x1fc20b7c0c10ff6 0x1dfc3548429099a) (w 0x2eec324813509b6 0x5bc040849f03b6 0x1fbc1b987e50c6a 0x1ff406087fb0292)) (q (w 0x12e0258b528103 0x26aa060c2b704b5 0x20416b414983ee 0xcd420c839882df) (w 0x7c606882ca83b7 0x1be43038717063d 0x1e2107cad90d06 0x57c3ae877f01fe)))) (q (q (q (w 0xfda03cc7a102c2 0x44e04087ed0226 0x1254260817103a1 0x1fb401c87ef04b7) (w 0x1fec3fe86a50102 0xcd45c041138226 0xace01881990886 0x11e4db804711f9)) (q (w 0xb3a16bc4370ff9 0x1a5c51e85c507d2 0x1dfc0af85270826 0x44c3f887a105ae) (w 0x1fbc32687fd0cca 0x1f9404087ed007e 0x1fb216bc679071a 0xe343f280811262))) (q (q (w 0xe443bf43298cf2 0x1fbc3fe82d70652 0xb5e04087ed007e 0xe740d3805f0391) (w 0x1041b787e3065e 0xccc0ec82850aa2 0x10fc229845b08ba 0x18dc3f387a1090e)) (q (w 0x5fc03d87f50b8a 0x13740e6803f0fde 0x148427587fd0992 0x2043f687eb0ff6) (w 0x7620e4c1130fe2 0x63c3ae86b900be 0x17409f8551014e 0xe641ce82250666)))))))) (q (q (q (q (q (q (q (w 0x7241b283fd0812 0x5fc2e286370fce 0x13740e6852702b2 0xfc3f787fd0992) (w 0x1fac3fd852109d6 0x44c3f880810fda 0x1f640ab8a4680bf 0x121c1b2839d0aca)) (q (w 0x1fd402f862b0a66 0xfc3f7817f00f6 0x1ff426484dd039a 0x1b6459086f509d6) (w 0x1fec29087f71646 0x1f9c04087ed0fd6 0x44c3f882d70ffe 0x29e0ec809480bf))) (q (q (w 0x1f8c32a810d00bd 0x1fdc59180a7008e 0x13740e683ef0fce 0xfc3f787fd0992) (w 0x2043f687eb0a42 0xb5c3ff81130fe2 0x9ac4db87e280bf 0x76c21f83650abe)) (q (w 0x19fc33d805f00de 0x1fec0bf852109d6 0x176c3f581130fe2 0x1ec3fa82d70ffe) (w 0x1ff426484dd039a 0x2043f6803f0fde 0x1d0c092822480bf 0x104086c91d01fe)))) (q (q (q (w 0x13ac59180a7012e 0x2043f687e70fee 0x1d7420c841307de 0xe240864157883a) (w 0x1d7428b80970822 0x175c02f8413083a 0x13740e6803f0fde 0x44c3f887fd0992)) (q (w 0x17e04087ed0fd6 0x181c3048a330ac1 0x2043f681570d02 0xdbc0ec8b22821b) (w 0x18242b0806f08ba 0x4461f41578c0e 0x53c1358141024e 0x2c8c03780ff087e))) (q (q (w 0x1fdc1b2836f014e 0x7341f787e70f42 0x149c0ac84c909ba 0x2043f6852109d6) (w 0x2c8c02180a68023 0x440ed839d0ace 0x14840ab868305ce 0x1fec0bf805f021a)) (q (w 0x44c3f887e70fee 0x1ec3fa83ef0fd6 0x1ff426484dd039a 0x2043f6803f0fde) (w 0x2f32008c2d70ffe 0xfc3f780110b36 0x463fe80810fda 0x271c23180bf0565))))) (q (q (q (q (w 0x34435c82cb03fe 0x1f9c3fb80110efe 0x1fac08987f10a76 0xb5c3ff80810fda) (w 0x10e0af89548023 0x2bda02fcc35001d 0x1fc43bf80110086 0x2552021c7eb0226)) (q (w 0x2724330410d8022 0xbbc51d8b210636 0x10c086815f1432 0x1f9c3fb877f12ca) (w 0x1ffc08987f10022 0x19411b404385ae 0x55411289bb027e 0x3841e680ff012e))) (q (q (w 0xc44601816b0eba 0xfc3f789550262 0x1fb408987f10022 0x7343f582d70102) (w 0x1ff402184c909ba 0xe5a008c01103fa 0x1fbc021c497079e 0x4404087ed007e)) (q (w 0xae44e4820680cb 0x4d451d831b0582 0x19e43f387f70fc6 0x57c29184f514fa) (w 0x24c4070c52703fa 0x1fb4032877f02be 0x19600883930102 0xec2a880d10af1)))) (q (q (q (w 0x13843a183ed07ce 0x88408781090c56 0x1fb424b8103060e 0x18dc17f877f0022) (w 0x148c2758081078e 0x57c28e80650ffe 0x2e8c1f8403b8efe 0x1dfc1e3803b0fc6)) (q (w 0x1ffc28e80110f42 0xee04087ed00ca 0x1ff4110821708fd 0x443d0849701fe) (w 0x5bc01d80650ffe 0x146403c403b89d6 0x440b7803b0a46 0x9e201dc0650ffe))) (q (q (w 0x33c3f240658d86 0x4404087ed0076 0x20401f87ec8077 0x1d0c1a8886c80f3) (w 0x734210890901f6 0x1e8426884c1009a 0xec3f8811d0922 0x1ff400880790fde)) (q (w 0xde45af8b328023 0xee24b80110102 0x752084c5e1063d 0xe443fe40d381a6) (w 0xe7c02286b0821b 0x65c1ed81db0dd2 0x43e01684451546 0x2fc2dd89af040a)))))) (q (q (q (q (q (w 0x30742318b01137a 0x1f8c0d2821e8227 0x9ac08f823901ee 0x1ad4370871b0dae) (w 0x11427581d9000a 0x76c1cf852106ca 0x26bc551843f07b6 0x1fa40c989bd017e)) (q (w 0x1fdc0698a750196 0x1fcc580846b0fce 0x47e04087ed0022 0x2fc231810f135d) (w 0x80c087cb01137a 0x44c08f83530b76 0xb1c09887e705a2 0x1fb43f580110fe6))) (q (q (w 0x10c08687ff0102 0x2041638542823f 0x443f985830a6a 0x6043fa80430fd6) (w 0x19209ac11f0ff6 0xc9c2de86770c52 0x2043f682c705c2 0x160c3fe86310d46)) (q (w 0x10c3f580110fe6 0x47c3fd81810fea 0x58c35d4065831e 0x1cec39e8b21169a) (w 0x10f209fc2590b86 0x10640ed852106ca 0x126414a87e3027e 0x2043f687e70fee)))) (q (q (q (w 0x1fcc2c183730fca 0x1ffc0c087f50022 0x4d40328193064e 0x1fcc2c180810fda) (w 0x1fd402187eb0022 0x43408f87fb0302 0x125426081d08087 0x1963fe86a502f2)) (q (w 0x1fcc1688583077d 0x1fc2086c7eb0022 0x1fb41fb804300ca 0x26143f140438102) (w 0x10c3bf82950d52 0x1aa2032c3730fca 0x2043f6806501a2 0xea032c0430efe))) (q (q (w 0x66c3288381045e 0x1e43f780110afe 0x1ff201dc0650ff6 0x19603c87ef04b6) (w 0x1fac163810d0469 0x1fb400887f30fce 0x10c3bf815f0102 0x240c07087fe823f)) (q (w 0x1fbc22d843f092e 0x57c04087ed00f2 0x47c1c980430efe 0x1ffc5908290826b) (w 0x1fd448b85d7026e 0x3fc23f83650702 0x13ac20984970076 0x1e843fb8a190a4e))))) (q (q (q (q (w 0x1fbc00887f30fce 0x10c3bf815f00f2 0xcfc03287f1023e 0x1fb400887f3026a) (w 0x24c403287f10102 0x2043f680430efe 0x80c068810e8077 0x4341a985bb13ba)) (q (w 0x33c1c687eb058e 0x1943f8803b0fca 0x1fcc04087ed0fce 0x46021877f0022) (w 0xee0088b710ff9 0x382032c84d0021 0x24c408f839302be 0x2043f680650fe2))) (q (q (w 0xee021877f0076 0xec3ff86970ff9 0xee14e80118022 0x10e15084cd0615) (w 0x19644481f31189 0x1e3a03cc4171311 0x161c1fd8ba309aa 0xbb412740818076)) (q (w 0x2cc02d88fd0de2 0x51a004c2590012 0x10c12f82990102 0x9fc2248a3e80b7) (w 0x20613d8007010a 0x1bcc384815b0481 0xc6418b89630272 0x1f4c1b5808101e2)))) (q (q (q (w 0x20613d8007169a 0x11c0b286bd0431 0x2040f2800901da 0x261c4d580f3032a) (w 0x9643dd827b000e 0x6c01d858707f6 0x18c32c8063080e 0x97c2c383fb00b6)) (q (w 0x10e01d82990086 0x4202dc7b706cd 0x135414740438086 0x16c23282988103) (w 0xd9a02dc0630a3a 0xad43528a3d0646 0x10c0088317019f 0x38601d806305f6))) (q (q (w 0x8cc2eb86991751 0x3b617382ef03de 0x16c0f2836b01c2 0xec03182fb0036) (w 0xa340f2405b8022 0x6c31b83930b0a 0x3c600d8b7681c3 0x9ec0038259170d)) (q (w 0x3c40f287d30532 0x258c18a853b0726 0x44070805b0626 0xec03182fb0086) (w 0xbec00d80ec80b7 0xc62076c03b00c6 0x7941b580ed019e 0x44070805b01e2))))))) (q (q (q (q (q (q (w 0x10c1c9803b05f6 0x19341fa405b80c6 0x38617a8262819f 0xe7c1cc802904ad) (w 0x3b60928a788053 0x3c645180631165 0x20ac41380391051 0x1da4031876a821b)) (q (w 0x4d60c188b2823f 0x180449885ed059d 0x1e3c213831d047a 0x210c3e084d50312) (w 0xad435285c502e6 0xb3a09bc4cd1126 0x56c3b5821303e2 0x13440c4878f084e))) (q (q (w 0x4dc266889309aa 0xad40b988430f82 0xc8c008413782e2 0x4dc3528a3d0312) (w 0x4fe14987ee826f 0x20a20a0c2930021 0x2204021813f827e 0x129c0644147826e)) (q (w 0x51c352808e8193 0x94c008408f8312 0x53e0d08010828f 0x1e2a0abc18b06bd) (w 0x13f4291406d80da 0x15c441416395ee 0x239c096800c82d7 0x1a6034801082df)))) (q (q (q (w 0x20920bfc2a10021 0x7e20c0c82d00ae 0x6140ab418989ae 0x1cc20abc49708d6) (w 0xd1a0c2c32b065a 0x62e28a817b0c4a 0x26da0cbc25d117d 0x161c441419b8556)) (q (w 0xd8c1f241a1916a 0x145c13441a58d16 0x199432689ca8393 0x135c2628644839b) (w 0x12cc1f68af483a3 0x77e01681de83ab 0xef20f9c8fd008e 0xb220fec8290036))) (q (q (w 0x252102c4dd0992 0xa8a04ac285008e 0x167c157420789b6 0x1f424b81848427) (w 0x85e1968368830b 0x9210cc0170655 0x136c0508a1b01b2 0x18e400b8219091e)) (q (w 0x36601d874f0ea2 0x6c112c17f10ad 0xf441e580d90eaa 0x3663a88017078a) (w 0x11c43aa801b10e9 0x1d4410c80d90862 0x4206cc017065e 0xf4406c833b030a))))) (q (q (q (q (w 0x1d4400b83cb078a 0x8be2d38010830b 0xf141e881850b55 0x1d1211ac0170796) (w 0xcc42c380110426 0x84c00842378432 0x84e3a882190662 0x1143ab82ef07e5)) (q (w 0xf6c0ed8293073e 0x1fa453a80bf0396 0xce4089803f06a6 0xc8400882130e8a) (w 0x8d411b80d90e9a 0xa743a740458ea2 0x117a022c011008a 0x1514510831904de))) (q (q (w 0x1c7c551873d0ee6 0xce45808af71682 0xf52089c2590f76 0x1143a9864d01fe) (w 0x36419d832f065a 0xf2c1e283d10ea2 0x13540124045802e 0x1d3c24a80a11746)) (q (w 0x1d3402287b10076 0x1d441e880d90676 0x89400b83cb078a 0x5c1e583c507a2) (w 0x11601f8406804b 0x632039c67d00e5 0x145c5e540a18a0a 0x8660f2826c831b)))) (q (q (q (w 0xb520e4c5070391 0x4141334187830e 0x6d62d981b4820b 0x138a112c30d053d) (w 0x19340c842358942 0x6ae32781aa8323 0x420e3c697038d 0x93400842398496)) (q (w 0x6760ce8010847b 0x42125c59f0021 0x165c008424d8b22 0x94e2cc8010849f) (w 0x4212ac2550021 0x1dc0084245848a 0x1f603e801080ef 0x42038c0710021))) (q (q (w 0x6f400841b98372 0x6ee0dd8010837b 0x420cfc19f0021 0x1d400841a38346) (w 0x95e14c801080eb 0x11f2008c1dd0021 0xce408741dd8b5a 0xf4410b833a821f)) (q (w 0x36400b83c50796 0x1bc0ee42178ea2 0xbf456486870c0e 0x1be1778339128e) (w 0x2c14101810f1761 0x1bc17b86510f12 0x2c040f5875706a6 0x8dc10b82df0ea6)))))) (q (q (q (q (q (w 0x6143a7874b0672 0xcec01283210dd6 0x5c1e283cb07a2 0x3643a687450ea2) (w 0x96109846d10ea 0x1be24b807d075d 0x211c41f80571081 0x89c0d8856281b3)) (q (w 0x7141968572821f 0x93c3a983310bc6 0x11ac02d825c830b 0x71621c83428363) (w 0x77611e824503e9 0x3dc37480030331 0xadc15e86bf0d76 0x6cc13982751726))) (q (q (w 0x96414082850506 0x7ae03e811a81ef 0x80e03e822f0761 0x8c00f80190049) (w 0x8e2838892803f 0xf82109c02d0331 0x3e40124217845e 0x114c08240fd81fa)) (q (w 0xe140de8576820b 0x61407c80c2846f 0x18ac09e82350972 0x19e410485750aa6) (w 0x30e2f182370c96 0x93429c81a31401 0x11fc044815481f3 0xd242ce89908113)))) (q (q (q (w 0x2ec4322842c827b 0xab40a741858f8a 0x8440d6414f831e 0x14c02c80110152) (w 0x4c21d806704aa 0x22f423581968027 0x66c5c3405382fe 0x11c18b8963169a)) (q (w 0x253a02cc2ed04b2 0x5aa017c031005e 0xc645b80910b0a 0xeb2033c5cb13dd) (w 0x52054c3b308f2 0xf8c1f440158c9a 0x19942e58bdb059e 0x3543c8416b881e))) (q (q (w 0x35645f825d007a 0x3520cbc03d0609 0x9740cb88951262 0x8b206ac845117e) (w 0x5ac1678a870bd6 0x65e00a803d0c9a 0x13140cdc1f11081 0xf43868785056a)) (q (w 0x68e21a8197002a 0x68c54384d70335 0xf43868785056a 0x65e21a8197002a) (w 0x66e1c780fb1079 0x66c24b80fb1201 0x66e2aa84530a1e 0x68e302823d019d))))) (q (q (q (q (w 0x3440d1822f13bd 0x172c0b583e31082 0x19340cd8a8709ae 0x1e1400b8197108e) (w 0x2a1a0b5c03d0e1a 0x178c127822d00ce 0x9401e816b1092 0x64c1878aa280cf)) (q (w 0x14d42dd89bd1602 0x2a0c033416b8672 0x3bc2d08a8080cf 0x1d4054419b8a32) (w 0x67400840a9845e 0x4cc0a38075048e 0x20fa008c57f022a 0x211c424884102d6))) (q (q (w 0x186c1eb8bdb002a 0x120c41e84870032 0xf43268017071e 0x641818b30802b) (w 0x5424b822f006e 0x2a040e1801100e2 0x1c01e864d002e 0xc0c1a580a88023)) (q (w 0x5601e850f0032 0xb94582830f16fd 0x178c0e640198a6a 0x1adc08786fc80eb) (w 0x64c16580210576 0x14d412c894f1826 0x1c343c28abb01a2 0x4cc425883b0082)))) (q (q (q (w 0x65c42380751092 0x8da010c017007a 0xfe2054c22f0bc6 0x2dda087c44f00ae) (w 0x5ae2e285e7030e 0x61e20e8a451435 0x5ae0e9858d02d5 0x68e12781b9039d)) (q (w 0x6b626884c1003d 0xd820dcc38706d1 0x47401241c3884e 0x44401b41cf8a6e) (w 0x256c516834b09ce 0x1414117820300fa 0x26421c84910c9a 0x134c54b403782f2))) (q (q (w 0x34424a81c30f36 0x218a04cc2011142 0x83411541118b1a 0x100a0e9c5e30bbe) (w 0x69e2ea81a706ae 0x7c621985cf0c01 0x7a108c49d12dd 0x8442658427097e)) (q (w 0x12fc285801e8423 0x8de269801e8457 0x84610884cb0455 0x4660cf85c90231) (w 0x1a603480710049 0x2292038c3df1081 0x34414419f80a6 0x277407b422b904e))))))))) (q (q (q (q (q (q (q (q (w 0xa1412c8b4d048b 0xb7a12dc2e7048f 0x2c0400c425f802e 0x816102878284c7) (w 0x72a133c03d0282 0xb9419c8b83156e 0xb8c21a88a70a6a 0x22a4440828f15ee)) (q (w 0x37400b826703fa 0x95c4338931001a 0xf455c82048397 0x7f2133c69702be) (w 0x99e13382698282 0x11520e5c1cb10ce 0x7a0e5c1cb0282 0x1dc0ba826b9652))) (q (q (w 0x1e4c3b784c904aa 0xf406e80650226 0x1a5c12580a284db 0x28c601826c8147) (w 0x137400f424b9746 0x92c3c5826d8992 0x229a125cba3007a 0x37412588810226)) (q (w 0x92e0518065001a 0x229c57b833904c5 0x92c12f88a91102 0x92e00680dd0146) (w 0x98e12a807704d5 0xb9c07f828706fe 0x300c05a80f71676 0x1e6c0898b4d0a4e)))) (q (q (q (w 0x2374447820111aa 0x3406e82591746 0x92e0e5824b04ae 0x230c5a68bdd01ed) (w 0x2f74142426b84b2 0x10d415a898704f3 0x9e44ee42818d2e 0x34140869704d6)) (q (w 0x196006828100ca 0xb9c2648bab003d 0x9ae455869701ee 0x277412381d91879) (w 0x9ac3dd85350912 0x2d3412a80771652 0x22a4455828f0ed6 0x56400680dd00ca))) (q (q (w 0x964125815f02c2 0x132413140658396 0x1e2c3b3803d03b3 0x19412b42479102) (w 0x5840ac800d048e 0x7a032c24b02be 0x2ca412d837f050e 0x1ddc12a807701fe)) (q (w 0x80400688d50f36 0x5640e588dd111e 0x194125815f02c2 0x3ac00f406584ae) (w 0x1374264866705ce 0x261c23d818f050a 0x18c2bf8ba31356 0x45421a82b50d2e))))) (q (q (q (q (w 0x72c03283f904ae 0x1960a0882680c7 0xe5415b89a71581 0xb9c48b83190636) (w 0x13ac1188a770bae 0x225c57b85270a46 0x2d3434b864d0146 0x1e32075c58504b2)) (q (w 0x5840af876903b2 0xf403280eb02b2 0x18c44c887f04be 0x922075c0631142) (w 0x4a40ae8af7170a 0x81a094c6790146 0x1dc20980ad012e 0x1da4015878d04aa))) (q (q (w 0x4a40ac816102be 0x224c2c2885904d2 0x21fc44c80eb1142 0x66c40f406380c6) (w 0xd9441e810304be 0x641eb81db150e 0x65c4e688471602 0x1eb441d8697007a)) (q (w 0x2104424858500e2 0x18c4288063107e 0x18e614821e8033 0x1c61748773074a) (w 0x6600c80d504ad 0x1b4c0c884d1003d 0x6b206ac64d106e 0x1a7c0c880990da6)))) (q (q (q (w 0x3544c3864d0a0a 0x80204cc0190282 0xe404c80d5811e 0xf40d640998032) (w 0x6440e1823681d7 0x201c282869f092a 0xdec00c809901d6 0x26600c80390132)) (q (w 0x95a086c1410219 0x25c00f40998132 0x10e09b80428253 0x26400c80eb1141) (w 0x224c02d88a0826f 0xb9c33981ee80b7 0x4dc02d806482bb 0x16e00c809910fe))) (q (q (w 0x195c0bb80eb10a1 0x6601d805b0032 0x20dc02dc03d04d9 0x50440f89310f06) (w 0x8841a0864480cb 0x121407f849303d6 0x2660b38497002e 0x884322823d0bc9)) (q (w 0x125c07f8493019e 0x2e8c3cd8697045e 0x42067c0170032 0x65c033819b002a) (w 0x33c4288acb0042 0x5c00c86790132 0x7a008c06504f6 0x125c1e480ff0442)))))) (q (q (q (q (q (w 0x10e401b8530802b 0x141434f80eb0922 0x261c06282428043 0xde41380ff0cae) (w 0xafc450805b0f19 0x7dc038405b9082 0x57c4d0800f018e 0x26ac01b802d0f1a)) (q (w 0x504413805b130e 0x225442088591136 0x8400888990032 0xe9a008c0170032) (w 0x32c06e877300c6 0x9aa010c28505d2 0x8410087bb09ba 0x8ac12c8987169a))) (q (q (w 0x1e3c45582770282 0x42201bc00d1262 0x2e4c36487190e92 0x16e29a8557156e) (w 0x47c21d825503d1 0x229c02d815902c2 0xad4100843509ba 0xe4c33c807d006e)) (q (w 0x22ac4548019045e 0x3445289310f1e 0x8041718434801b 0x5c453878f1052) (w 0x7dc4558020806f 0xfc01b89871356 0x864988277063a 0x2ca41008b4d04d5)))) (q (q (q (w 0xdc3b5825904aa 0x5640b0803f0f1e 0x802010c9310042 0xde15a803f0756) (w 0x160401b807d0041 0x8410c88d48043 0x4400c800d033e 0x3401c80d4801b)) (q (w 0xd54100400d8022 0x36008800d0043 0x5b41ae8289003d 0x10ec456899e806f) (w 0x5840af87690f1a 0x1a5c51e80a302b2 0x6403e8017112e 0x8a202dc8a10cca))) (q (q (w 0x7cc05586f3036a 0x18e4c389ab005a 0x4e405d82a90241 0x1b9412c87a70d7a) (w 0x41c1ee875a80cb 0x1bf439f806504de 0x18c15b8b930d92 0x14d429d88591136)) (q (w 0x9643dd87d3169a 0x21e43a3877280c7 0x19615f800f1306 0x9643e987bb00c6) (w 0x226c02d8141104e 0x224c44a889910b2 0x4600680111082 0x4600880c90031))))) (q (q (q (q (w 0x1f0c3c684eb1431 0x23202dc69705c6 0x1e34270800f05ce 0x199c30f8b9f133e) (w 0x209c4d5818f12f2 0x1a5c21a82b500b6 0x21044508895002e 0x15fc2c080c9112e)) (q (w 0x6400688990022 0x55a006c03b04ae 0x94c03e806f06a2 0x465eb81bd0702) (w 0x7c0a981a708e5 0x2b7c1ae816713a6 0x3bc1738abd0f36 0x20dc4fe89b71746))) (q (q (w 0x1ec1b880170cf2 0x6bc32585390346 0x345bb88df0376 0x8b40d2801e8033) (w 0x99c332803d0d2e 0x178c325882b106e 0x73202dc00d049e 0xa144ee40638d2e)) (q (w 0x954594803705ce 0x5843bb80ff00ee 0x23743cd811302b2 0x232c44788bf14de) (w 0x50402d8ba300c6 0x374235800d0bc6 0x71c4a140198032 0x178c3258697155e)))) (q (q (q (w 0x21445658074806f 0x6600680190cf2 0x125c02a81b702ad 0xf0c054824f00fa) (w 0x2b4431583810bc6 0x75200cc00d0032 0x95430185fd0856 0x269427589a30ed6)) (q (w 0x80445288810d2e 0x93c2f1864b007e 0xda02ac019001a 0xde12781bb0412) (w 0x20a420f837d08cd 0x1a5c4d28bb9006e 0x192c00b803f0402 0x154006824f0bc6))) (q (q (w 0x6600c80210032 0x74c0bd8433003d 0x1a7c28283bb0c4a 0x8f40f8402185ba) (w 0x189434481ab0142 0x178c32581bb0aea 0x22c201bc69f049e 0x8401c88810086)) (q (w 0x12a43454043802e 0x10c21c81d3041a 0x20a434f85e30c96 0x640108039006e) (w 0x6600b800d049e 0x1a84116818b003d 0xf942a782010bc6 0x51c35085e3049e))))))) (q (q (q (q (q (q (w 0x95c00c800d002e 0x21c11c80ae8033 0x192c58e402182d2 0x7cc0a886ce806f) (w 0x75a01cc02d01ae 0x144c4db823d035e 0x269417384a90a36 0x178c32586970306)) (q (w 0x3400b88a1049e 0x6600c8141104e 0x26b401b81dd139d 0x178c325850d1416) (w 0xde34f82dd049e 0x118a00cc01904ad 0x184a021c2750476 0x7a02ac261088a))) (q (q (w 0x178c34f82dd0222 0x18e262801e80b7 0x274a033c7350031 0x178c56f80830346) (w 0x3a40124075802e 0x21e0ba8b288107 0x23615f8833117d 0x266117807d1325)) (q (w 0x214c45189310f39 0x36c07187528143 0x25c256801e8147 0x95404380ad02c6) (w 0x10543bc807702ea 0x11ac2938413083a 0x2ae06e806711c2 0xe84057c03b1095)))) (q (q (q (w 0x2ee2d985af1062 0x277436681990d71 0x22b435582048193 0x2d441b876101fe) (w 0x33e17780948197 0x1d82065c1410195 0x32c03b8069020a 0xc4406480c5019e)) (q (w 0x13ac098806708d6 0x4376841d0826 0x13d457b8b23014e 0x4aa064c0dd0a4e) (w 0x1e8c45681f501b6 0x1d8c03b82550042 0xec00b8131016a 0x107420980c90043))) (q (q (w 0x2ae05580bb0a4e 0x3264a781e3130d 0x2d5a055c0ab0a45 0x2b2065c6b70166) (w 0x954043c0870252 0x300c209876900ee 0x59c45084c90a4e 0x21a055c0ab10e6)) (q (w 0xbbc52a408782d2 0x1b640a0882504b2 0x222442a846b1646 0x21a056c0671122) (w 0x1d9c06ac07704aa 0x223c26480ad0836 0x2b629380490826 0x2b406bc03b107d))))) (q (q (q (q (w 0x2ae055887f0a46 0x2b6033803b0141 0x33c071c93112cd 0xb2a074c4f508d6) (w 0x3444ee86b9066e 0x29c00080e9129a 0x37438f8b230dde 0x2b427784f515ee)) (q (w 0x2ac05680bb0156 0x7ec09140018a46 0x10041758c35018e 0x210415f89a10632) (w 0x13d438e86e30076 0x2bdc42c889b1642 0x1e3403388a314fa 0x605580010a46))) (q (q (w 0x271c308898301ad 0x443f878b0882 0x10ac00f40018156 0x21e12a8b29010e) (w 0x1dc47480a78992 0x19c0ac81610ef2 0x292055c06715f6 0x81403b80970dce)) (q (w 0x145c09888370ec2 0x3fc0988837040a 0x11ac06780a58282 0x584188815900ce) (w 0x16bc1d088308177 0x2fc05d40cf8b66 0x2ee00080ab019e 0x3a617a82270d0d)))) (q (q (q (w 0xcd419c8459025d 0x9640028029003a 0x22c0ce8214800b 0x274012899f03ea) (w 0xf041eb801f0136 0x4c442880c9000a 0x49401d801703ba 0xa2c0a98155024e)) (q (w 0x19fc17a82f301fe 0x13bc04a82e70cfa 0x56423584eb0a3e 0x1605f804901ba) (w 0x1484209841d0041 0x2bc49b80ab000a 0x29a002c0bb0002 0x1d9c447801d80ee))) (q (q (w 0x1ad2010c15902c2 0xa1436b8463005e 0x96406e804714aa 0x8406b40298092) (w 0x2282002c001000a 0x5640b08769003a 0x16002800110e6 0x1449b815f12cd)) (q (w 0xbbc01440218002 0x11ac18880a10093 0x22e010800500ce 0x118c22182c306b5) (w 0x3444e38b5b012a 0x20fc3c2884b017e 0x2b401d827b000e 0x11ac00280210116)))))) (q (q (q (q (q (w 0x1e340af8872800f 0x60008005000e 0xc440338c030149 0x504412400582ce) (w 0x24da002c937000a 0x23a2002c00501c6 0x19c0968a5716ee 0x1423580490002)) (q (w 0x1ec3868850800f 0x4003829b00c2 0x8605680078076 0x11ec3cd814f08ed) (w 0xfe2024cba300da 0x11ec06880430b8a 0x2b32036c57f022a 0xec14d408b96ee))) (q (q (w 0x12412c806d0116 0x14003846b0042 0x2ddc45040058002 0x21fc53585851132) (w 0x21a000c001000a 0x743ba400582d2 0x1dd2003c15902c2 0x76209841d01aa)) (q (w 0x29ea010c1411069 0x7a024c0ef0206 0xf423a406d898e 0x21e5d1889e807b) (w 0x7d2005c00b003d 0x5c322408b802e 0x26e00b84a8812b 0xd02026c0170099)))) (q (q (q (w 0x5c4ad409d802e 0x29600b82da8143 0x74a053c01703a1 0x5c0b540ab802e) (w 0x5e00b8036815b 0x38416182bb1361 0x9640688b5b04ea 0x2be01d884e806f)) (q (w 0x96406380cd052d 0xf451d88e68177 0x21c4728799057e 0x239205fc799121e) (w 0x2fc066c8bd099a 0x2fe4878799010e 0x2a4c5db818911c9 0x1954081844b08d6))) (q (q (w 0x2fe05f883505a6 0x2fc4878931113d 0x2ef447340bf8f32 0x35401e808681ab) (w 0x1e6445e815f057e 0x11d201ec8e5121e 0x123c1db8b7b080a 0x1e644878931113e)) (q (w 0x20d408180bf0ca2 0x24f201ec8e5007a 0x2e5a043c6510896 0x239405f803d0372) (w 0x57c15f8bbc807b 0x844738799017f 0x10bc598887481ab 0x1464242801506da))))) (q (q (q (q (w 0x1f4117864d092e 0x22f448780d5007a 0x35601e80e5002b 0x540248909172d) (w 0x35442788e5007a 0x3ac472403d91ce 0x149a00ac015007a 0x223400384c9003a)) (q (w 0x22f44728015121e 0x2841f08a84800f 0x3fc237804f01b6 0x50424b801502ce) (w 0x243c188822f00fa 0x13544724007800e 0xcf2003c015000e 0x5c41b48a3503c2))) (q (q (w 0x764c2879a802b 0x24a003c17f000d 0xc2a01ec193032a 0x1263cc88e509b6) (w 0x239c0578007017e 0x20e06f80828127 0x227a010c0930041 0xcc1bb4093807e)) (q (w 0x294215809704a2 0x300c3ba847502da 0x227c36e869709ae 0xfc098802111ca) (w 0x2bc00388af111a 0x25e03b80048067 0xce00380330091 0x17a4211820d0149)))) (q (q (q (w 0x8bc472869708ea 0x22bc04980210066 0x22bc04980cd000e 0x15c4654007800e) (w 0x31c042800e8043 0x1e0bf80068067 0x12627684f10491 0x2352049c0471865)) (q (w 0x6c3c740a583ca 0x19440f340af8f36 0x15840258562819b 0x11ac2d282328097) (w 0x35e3048c2481ab 0x1c44a80011125 0x235c03388a881c7 0x20a4033883881cb))) (q (q (w 0x23a403388b081d7 0x214c03388428207 0x229403388c0820b 0x22ac03388e0820f) (w 0x4460fe88368213 0x29f45908b250e3d 0x7fc4a7411395ee 0x57c089411f930e)) (q (w 0x171426283008227 0x2b4127807b0a72 0x44c02f40ad8d4e 0x5245d9405f857e) (w 0x135c0314113857a 0x26ac109898680c7 0x48e46d88d48243 0x24e17780931385)))))))) (q (q (q (q (q (q (w 0x4964668067114d 0x9f2093c6a51711 0x13ac2da41299296 0xbbc4e182b1035e) (w 0x198c2f7813a8257 0x4de0c78476825f 0x4e6440803f10fd 0x3c209dc0451155)) (q (w 0x181c0be41478032 0x33c1d0820f0d0e 0x17641ba414985de 0x1c0438c804b142e) (w 0x2252025c6f90de2 0xd445140318062 0x53e03388911182 0x1c0a7806b028d))) (q (q (w 0x2204033889080d7 0x1e74033878e828f 0x1b6097806c82a7 0x145c0c681450049) (w 0x1314031834f012a 0x18e4225848b08d2 0x5160898148812b 0x5564408587114d)) (q (w 0x23e0cf808f1161 0x61422881c91535 0x23c1c081c507c2 0xe4c496807d0afe) (w 0x58e0dc81ac82b3 0x1c0ac815514de 0x55600381590342 0x212444c8ba30245)))) (q (q (q (w 0x454417803b006a 0x1c0aa88b71152 0x4404741158282 0x2ae05583ba82ab) (w 0x42c01284cb04c9 0x3e408c844b0116 0x68c03d84950c7a 0x1e6a012c6510a72)) (q (w 0x4ac1c58ba1044a 0x40c41b88a104b2 0x9401d8b7710a2 0x2dda012c00700f6) (w 0x21140c789ab011a 0x20ac45f80ad08ee 0x15fc0aa808f004a 0x261203dc1150282))) (q (q (w 0x212411287951556 0x4741e488990762 0x15c03e84390076 0x130400a408b892a) (w 0x2354056c6a5002b 0x22a441784950116 0x15fc08a807b116e 0x1ab4108407b8282)) (q (w 0x93c03e81c48117 0xce429485b881f3 0x20944168837104e 0x260a08ac14101f2) (w 0x11c12c80dd0176 0x27436540bb85de 0x22843cd83a302f2 0x2ec268888f1196))))) (q (q (q (q (w 0xe1c1c584ff003e 0x283c09580ef06ca 0x194424a8087022a 0x21e00380f9049e) (w 0x1c04381630205 0x6e40d68acc810f 0x48a043c08f010e 0x3940a0882f0176)) (q (w 0x1fc46a40f9800e 0x21c03fc0f91092 0x1e43b64087811e 0xa14264800508be) (w 0x1741ed80471172 0xce41cd8aad01a6 0xe0426d888301c6 0x4ac45f879106ca))) (q (q (w 0x41c12782ef0176 0x22dc0a0882b00f6 0x21c45a82c5000e 0x14240554005811e) (w 0x440124079884e 0x23a012c24d0282 0x14047802500fe 0x1e4426d8b76804b)) (q (w 0x41c00880bb117e 0x67c45b81411056 0xb140038025000a 0x6c4334005804a) (w 0x11ac0868007000a 0x162012c007000a 0x232c02281650936 0x1c00d80dd05de)))) (q (q (q (w 0x22c4284045800a 0x6c0128053008a 0x802012c007000a 0x19e4002846b08ca) (w 0x5c06a4025804a 0x1c0028053004a 0x314073801c802f 0x962358110803b)) (q (w 0x126c5c34045800e 0x964177804712c6 0x14ec06e8141008a 0x1c00b80050036) (w 0x1c00d8acc808b 0x116022800500f7 0x35434f807900b5 0x14c00b8007049a))) (q (q (w 0x802022c045000a 0x129c52d80510d4a 0x5c0b8824d00fa 0x14029804508d6) (w 0x1445bb820080a3 0x14022846b002e 0x142358007014a 0x1bc1a78156802f)) (q (w 0x94c03e83810202 0x6a2028c13f008b 0x268c029c76102da 0x209407f848109d6) (w 0x112c08580830282 0x195c09f8651091e 0x5c02880070622 0x50400380250aaa)))))) (q (q (q (q (w 0x1460a08110804b 0x464202809b00e9 0x23a43258797054e 0x16e003801b08d6) (w 0xf40af8af70ad9 0x1dcc17480390552 0x3cc0b2800904fe 0x37402c827104e6)) (q (w 0xf600b82590f76 0x131c04b8c030eed 0x223c465803d100e 0x5c00d88dd00b6) (w 0x9400384570aaa 0x96409b8270807b 0x16e26d815280b3 0x9402c806f857e))) (q (q (w 0x166003803d0206 0x123c22586511719 0x60c4d188b309d6 0xb9c0a887050482) (w 0x57c4d0800f0436 0x9c413980090072 0x5c12c87bb0206 0x155422b80250212)) (q (w 0x494081806f000e 0x1c01e814700b2 0x9c40ef82728013 0x16626d80ae807b) (w 0x112c05e406f800e 0x1bc4584075891e 0x88c34384eb00ea 0x33c01e82b70126)))) (q (q (q (w 0x2fc089898d008e 0x155400b88fd01de 0x94177825908ae 0x162203ac00900df) (w 0x241778075049e 0x260128555002e 0x5c15f83b90269 0x16c00480450aaa)) (q (w 0x27dc00f405b800e 0x6bc4db82e7025e 0x94c012851d0186 0x178c25080990c96) (w 0x4c400480a90106 0x16c4598555002e 0x2c1a02dc009008a 0x2bd40a5814d1302))) (q (w 0x1b40b384c703d6 0x54c2f184a10726 0x2a404c808300b6 0x11425080071166) (w 0x22c00904a6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7933054824775393484853),(2,56081536172085),(3,983093),(4,1040448625333248053),(5,9076770979995937505430),(6,140203169316985),(7,436884902144081949),(8,127008962699465),(9,574473094970033224507500585013),(10,77380587543789188064927944),(11,6845890613),(12,17114497145),(13,139102516093015),(14,9298118361788222726197),(15,14631420108),(16,138552760934500),(17,1013432525932642388),(18,1040448616273461301),(20,387356301359243317),(21,31435871731116695655735312),(23,37936842579973),(24,8486511146750425432148),(25,79328026359717652224159498831279023580912537892462596),(26,123709488275657),(27,2576168109073571728066999792934916),(28,17613974827505671848963242545522057234),(29,193),(30,25389656059914327735590918),(31,712789),(33,71335183677884370008817684),(34,8523355098049447206965),(35,34088551882759),(36,2555838656237159303263467652849730),(37,1416241617112322323451351312598513865827123206),(38,1139534415212912839),(39,7969898751339095310469),(40,14362288182),(41,5030572429837740181384016993624080),(42,549493036313665555),(43,15369674953),(44,1139528367764086812),(47,2576128492271235292022411700305949),(48,8486403099393105141824),(49,16980287694),(50,144296507045481852357837894738478954160134),(51,17114521721),(52,1196169),(53,9334620007632277667893),(54,631419546256436729628805546141),(55,8523355098599203020853),(56,1349339381349826423687300018352202586955857924),(57,224308627234879),(59,1187977),(61,117103827353653),(62,1646729),(64,1139534415145893916),(65,14295408774),(66,144296839149656702550584573363150118862852),(68,569519521424225362099119063190),(70,8265100664523429748789),(71,14362083414),(72,8486529217774857560160),(73,2576128493782097382601224238776364),(74,9335020892328597987476),(75,14631018641),(78,112710479159430),(79,21103644581454906052675932435790618668),(80,968384434159108228),(81,1144000627015204990),(82,126458199482470),(83,1139528917520556231),(86,9335088452920883732680),(87,963887428715618332),(90,10804756496),(93,4685860340027999297565),(95,4685909879623900373021),(96,35738087759892),(97,347129889647315481635791804781877099987092),(100,262462633281684492015368372244),(101,65968862002038674012030362176821706756),(102,135804115271734),(103,8523702337),(107,553998285208625172),(108,864746109674258496),(110,67),(112,572024226576769071),(113,8265096218099816497205),(114,1035897191648772182),(116,572008833413980207),(117,819724409534857270),(118,968371786956832915),(120,1144053407936053374),(121,262473816915472123455556984870),(122,702640713217089569),(123,17614360279953314336466140217632792622),(126,1237124),(129,138546921807958),(130,864760405808562240),(131,1008875593884500054),(135,1135033564229738601),(136,117659958976566),(137,571992890495377453),(139,1108004270019068111),(143,30240126902292),(144,10773348931998155448364),(146,1026889992394014806),(147,9335065933273412214944),(148,626465669888761017276539076662),(150,9371981927318366920809),(153,8486529200182671515712),(156,117661972889672),(157,14362288235),(158,1031443075682607240),(160,183),(161,2576128492272010140842450311618589),(162,21103725755664602350473020748891332654),(163,900789202827526216),(164,21103725755664602350473020748891275308),(167,7932667471775052496968),(169,702630819223224348),(174,5192928275960777912479512619638839),(183,76775940166527386445865045),(185,14362878038),(192,959366782899519542),(194,4706073691079214519542133214478432),(195,40545835404292920537690358665491652616),(198,118761685901447),(207,15034138720),(212,5030572429837740226421119087943733),(216,9334597489634342150199),(218,553994985197125676),(223,468430991934496847),(224,9297771557680960929864),(231,1031448024156020882),(239,3099219652964123844614),(245,972888031169265812),(246,83017289097269),(249,25389729855899471700000789),(252,1139527817539190919),(256,16913187028),(257,118761216090310),(261,4685941425712012869679),(267,972890232944377992),(270,572013781216280623),(271,17614360195764928077464281604348329988),(276,549493036447866899),(279,1908937),(282,1098995421161267333),(290,144296839129421337086351205123148996788244),(295,1908967),(297,15638257865),(299,52),(302,1139533865389334624),(322,3173222820734921252885),(338,69825297096763),(342,38386567995586860485615652),(356,981897982156128310),(357,46733271146516),(358,7896165777551680577589),(364,38387232159454252388393015),(380,7084369465202650300469),(385,119860794826885),(388,41044295902712265871849412552695808073),(402,4990042280206309504225031604060308),(426,1139528367697559616),(436,15101255878),(466,262473513872351470606270898180),(474,10805313564),(478,1139528367697477686),(480,15053020595190753755202),(484,14430101705),(496,8560262140434176327816),(505,25995041347460474903633926),(508,1135033563357323369),(518,38387195238944507204976679),(551,1135033565236371561),(554,8486403093895547002934),(567,5030569956678113783759648618348597),(571,139103724937380),(573,8486403079601895841820),(575,999917878962077846),(580,3837386691972967055367),(589,9298118332651164639285),(636,1139536064345309212),(702,7084198295982559535168),(708,70126220505421030774784055),(709,9371981942711529709673),(745,9371905325438677262389),(809,1139534415010627612),(812,9335065857397042421813),(862,1823994134176776196),(863,3318039),(868,15089914069593136472110),(870,292763115857379348),(886,3252517),(894,1783483730447679532),(896,1819512527466643500),(897,1842030525603495980),(914,51682885427219),(963,981901280825409620),(989,454899300049502253),(991,450657327793896215046481420308),(1001,468430991934283783),(1027,1134992872366907445),(1070,4685936917166730846270),(1084,454892702778236933),(1141,463922444504809545),(1150,34088551882774),(1172,119303454752840),(1174,119303454769224),(1176,46733606690845),(1182,135255031472338),(1186,999917878962102407),(1189,1157564204669730870),(1195,262470492037476332793191841836),(1210,69825498669118),(1217,292763116192899092),(1219,32989040254996),(1228,311994441502525245713119985710),(1233,436900845800923153),(1237,32989040255012),(1243,34088551882790),(1249,571992890495377446),(1251,46734747541533),(1279,572008833883758630),(1287,571992890495377430),(1293,9002984003701568995476),(1300,314470321470415540720478142508),(1322,10256777048639016419346),(1336,6715317451105015078933),(1364,1035947774888738918),(1385,468430992873545735),(1418,8486529194685113376822),(1429,1004420928095387712),(1433,574473094970082794893887996036),(1436,574473094970082798742581878982),(1446,463906499438460975),(1453,382838957366747165),(1462,972895730502000735),(1481,14905446628856040955950),(1484,1040450275608510665),(1488,382841706011574301),(1489,382841706145816605),(1509,999917878962151559),(1528,119687567288493311217205314),(1537,53331213426705),(1545,454910295165779973),(1552,4058752127208505663561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2506320 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x3cc06281af0185 0x147409882bf1306 0x8412984a104b2 0x5c46e88e90012) (w 0x11400d80250aaa 0x7b40f5405b800e 0x39c036816705ce 0x23a402d879b09b2)) (q (w 0x9400380450036 0x11600482530942 0x114177858900de 0x5c012800904a6) (w 0x131c04b40098aaa 0x116004807a804b 0x112c328811700c5 0x244288843091e))) (q (q (w 0x229a004c03b008a 0x24c23b80e101ae 0xfcc15680c1031e 0x44c2c4804701c6) (w 0x4ec1aa80f105de 0x6412782010272 0x242aa80170a3a 0xa44494045800e)) (q (w 0x3c4177858900b7 0x114129820106aa 0x2400c8555002e 0x11445cc4019800e) (w 0x2ccc1f08b390606 0xe04008849700fa 0x2400c800104a6 0xec0038555002e)))) (q (q (q (w 0x6600482008023 0x4400c81410779 0xf2400540198012 0xe041f0849701fe) (w 0x424b807d04a6 0x240088019019a 0x260038555002e 0x26ac18e81f70241)) (q (w 0x2fc41e086ed0d92 0x37428f84190092 0x13b42788259169a 0x2c601802a8017) (w 0x6fc20c89988017 0x30844d184470056 0x223c5a6800b11d6 0x23741fc80a510a2))) (q (q (w 0x6c12c800901ba 0x133c403400b800e 0x56c0d487768023 0xa0c18c80ef03be) (w 0x9cc428827b0cae 0x6600389ab04b2 0x4400c869f02b9 0x743e9836b02e2)) (q (w 0xfe442888e9111e 0x1c00d84570012 0x2c0cf849d002e 0x943b5400b8076) (w 0x184c0da89a3002f 0xe41d280b70a6a 0x22ac22b80af03e6 0x9cc4d5802d169a))))) (q (q (q (q (w 0x2407282cd04b2 0x960058007028e 0x9400780c700e1 0xb3413989ab005a) (w 0x394455825901ba 0x9600580070012 0x57c0b08017015d 0xaf44d581f7063a)) (q (w 0x23c003800b004a 0x2c0b9800b1086 0x5e00488d48017 0x1c0c39280730451) (w 0x23f401382e9010a 0x2d3406e80ef01fa 0x21e4019402584b2 0x59c3cd88071306))) (q (q (w 0x14d406e802503d6 0x9642882590f76 0x21e4063808511f9 0x7ac3cd898701de) (w 0x67c0b884cf0022 0x8400e87bb004a 0x37400b813b10a2 0x6c00584a104b2)) (q (w 0x192008c03b000e 0x16412c87bb01ba 0x115c42188b100d6 0x14d424488ab0726) (w 0x2c02b81250b02 0x2400880e504b2 0x1440088173000e 0x126c00c400b800e)))) (q (q (q (w 0x6cc0cf849d02e2 0xbbc42e89b709e6 0x444428888f003a 0x2c22b8009014a) (w 0xb62008c0070036 0xec008401789e6 0x67c0b881ea8023 0x74507802501de)) (q (w 0x8409d84a110a2 0xec003801b0222 0x2c0048011014a 0x22c2008c141000e) (w 0x2ec057801109b6 0x1c008800b1086 0x2e00380510076 0x5a008c16f1145))) (q (q (w 0x4e408881b10b0a 0x440038201014a 0x24005800d0cae 0xfc4514011800e) (w 0x1c004800b001a 0x13cc20689fe802f 0x260c040401985de 0x283c07781eb018a)) (q (w 0x5c41c9892904b2 0xd54003801904ba 0x804052803f0222 0x4400580070012) (w 0x460a0803b002e 0x4445982ef00b5 0x1c004800b001a 0xd52006c00700a2)))))) (q (q (q (q (q (w 0x2c00682010076 0xe9456986bc8017 0xba40fb8701043e 0x57c00780c7063a) (w 0x37408184db02a6 0x235c12c8b4d11c2 0x174c4d58987005a 0x3ac0048067020a)) (q (w 0x36003800b08d6 0x3fc0b883091279 0x34083814f06d2 0x174c4c380c508ae) (w 0x3ac225848f020a 0x1c005806708d6 0x37c0c38762801b 0x123c02e806900ee))) (q (q (w 0x15f41cc40118016 0x286c08d833302da 0x18a00bc0ff091e 0xd9400b80831796) (w 0x3fc31c848f08fe 0x5c28b8062802f 0x2c42886390022 0x2cac053847e8023)) (q (w 0x3fc008883f09ae 0x46428800b091e 0xc94034862301d9 0x1e6c0b3811b08de) (w 0x112c2478657003a 0x283c077846b0176 0x3400380090016 0x46c60180b4802f)))) (q (q (q (w 0x20c0c681f88033 0x3d200cc48f0032 0x8bc29187bf0026 0x5143c5867b046a) (w 0x14ec29a86130032 0x2cc05c80690196 0x1bb452a80b10006 0x8745c986fd0d7e)) (q (w 0x18e426d84d70f2a 0x3bc01e82b7002e 0x2ec0898a0f008e 0x123c22b825905de) (w 0x4406780dd0896 0x2c235800d0012 0x8fc06280528007 0x4e00386570d9a))) (q (q (w 0x14d404180410095 0x20940c084d7012a 0xbc4175801300be 0xbe40af800f063a) (w 0x20dc26d80ff0f06 0x440678003105e 0x123c004846b01ba 0x2142001c00d0016)) (q (w 0x126a007c845099a 0x11c01e808d099a 0x96417780bb141e 0x46005846b08ae) (w 0x4441b84cd1055 0xe0068003001e 0xbbc23580291141 0xf5c514400d8016))))) (q (q (q (q (w 0x132415b83c90f0e 0xa406e878d007a 0x41c9821d028a 0x44c23580bb04b2) (w 0xbbc4ba8047141e 0x3a2007c0070016 0x2aa4049809d16da 0xf2426480c108de)) (q (w 0x22643ca828502ce 0x283c077800d001e 0x195c17780bb0226 0x33c0018001092e) (w 0x1c005846b0012 0x36c0508216801b 0x1324237804f0592 0x1e0c07f81670792))) (q (q (w 0x3441388371262 0x403e84970cae 0x3600380030016 0x7c0518383042d) (w 0x59c1e484c908de 0x40c5d1815301fe 0x195c00688a301d6 0x1f424b806708d6)) (q (w 0x1c001800b0002 0x251427582a4801b 0x31404e89870192 0x59c264846f003e) (w 0x212c24b86570f0a 0x212442982590416 0x21440048067103e 0x400683c901fe)))) (q (q (q (w 0x3e00380030016 0x27c017833f006d 0x47c27a84630c12 0x3c0688143138e) (w 0x214c425846b01ba 0x210440f800b00ce 0x360038003001a 0x13c10180db0141)) (q (w 0x1e6c0bc843908de 0x3e00580070cae 0x22fa008c6590079 0x4e0058497001e) (w 0x225200bc6531129 0x1182008c2590022 0x15432e8957067e 0x2e4c60986bd088a))) (q (q (w 0x5c4c380c101ee 0x3142ec855b0026 0x195c1c9846f0292 0x44c067800301ba) (w 0x1412c820b1386 0x283c07782ef008e 0x1c05d800d076a 0x912009c00b08d6)) (q (w 0x11ac450888f050a 0xa400840178016 0x82c0238013002e 0x96417780bb141e) (w 0x33c00680050006 0x4a2008c00b08d6 0x4e005882b02e2 0x1254009894b0029))))))) (q (q (q (q (q (w 0x2400888371056 0xda2008c00b001a 0xb9c0144013809a 0x5c428380130112) (w 0x2114428849501fe 0x240088841103e 0x2c235800d0006 0x2e8c26a81528023)) (q (w 0x3ac0828103020e 0x1c03380111146 0x2c235800d0006 0x43c02b84f88007) (w 0x223a006c009000e 0x1c000847b09b6 0x1e1a008c00b0012 0x225c26483c9027a))) (q (q (w 0x5624b88a10f1a 0x5410e80cf01ed 0x1614008807d001a 0xbbc12c80070b02) (w 0x36005846b017e 0x2aa406d80a107c1 0x1f41e4804f08de 0x132426d8001092e)) (q (w 0x23543ca80ff02ce 0x2432b80bf001a 0xc2bf80070016 0x3c07d81ce8003) (w 0x24b400488bf089e 0x1c00180050b0a 0x612006c00b08d6 0x2443c8813d0992)))) (q (q (q (w 0x1f400680130afe 0x142c2892d0012 0x2c23580070006 0x223c26a8882801b) (w 0x1614004800d08f6 0xc005846b000a 0x2d6c0e0400d800e 0x1c00285850b02)) (q (w 0x1f415f800b08d6 0x245d18030801f 0x5c40934011800e 0x2d6c01a846b0046) (w 0xafc005800f0022 0x223c0568882801f 0x1614496800d001e 0x240038001000a))) (q (q (w 0x6001800b08d6 0x132453882f90595 0x4f41648057104e 0xf2403e8497162a) (w 0x24003800308aa 0x600088370016 0x13243c280d10085 0x3642e282590afe)) (q (w 0x7c42485850b02 0x4cc24b807d027a 0x1c00480610792 0x440f88510016) (w 0x13240a940018006 0x2c23581031742 0xf2400f8259000e 0x125c03e88a3027a))))) (q (w 0x4142c5812d00ae 0x24001800101d6 0x1c005806708d6 0x12b81410076) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h15 h20 h28 h44 h58 h59 h62 h64 h76 h79 h92 h110 h120 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2506320 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4034,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1082 21),(R u101 Z1987 101),(R u120 Z2909 120)⟩,⟨⟨Z261,Z4104,Z261,Z261⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2219,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z547 76),(R u79 Z1591 79),Z2411,Z3524⟩,⟨(R u21 (R u1 Z842 1) 21),Z1799,Z2649,Z3944⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4051,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1141 21),Z2042,(R u121 Z2937 121)⟩,⟨⟨Z353,(R Z4122 u62 62),Z353,Z353⟩,(R u92 (R u76 Z1440 76) 92),(R u76 Z2264 76),(R u120 Z3299 120)⟩,⟨(R (R Z642 u5 5) u15 15),Z1659,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3665⟩,⟨Z924,Z1847,Z2689,(R Z3982 u20 20)⟩⟩,⟨⟨⟨Z88,Z4068,Z88,Z88⟩,(R (R Z1205 u20 20) u56 56),(R u57 Z2067 57),(R u121 Z2982 121)⟩,⟨⟨(R u65 Z446 65),Z4140,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1514,(R u110 Z2358 110),Z3327⟩,⟨(R u110 Z707 110),Z1730,(R (R Z2563 u58 58) u178 178),Z3820⟩,⟨Z985,(R u37 (R Z1888 u5 5) 37),(R (R Z2775 u56 56) u62 62),Z3998⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4085,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u57 Z1251 57),(R (R (R Z2142 u46 46) u58 58) u170 170),(R u57 Z3124 57)⟩,⟨⟨Z491,Z4160,Z491,Z491⟩,Z1545,(R u110 Z2377 110),Z3445⟩,⟨Z797,Z1762,(R (R Z2615 u59 59) u179 179),Z3902⟩,⟨(R u21 Z1053 21),(R u101 Z1932 101),(R Z2830 u56 56),(R Z4017 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4038,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1104 85),(R u101 Z1997 101),(R u57 Z2924 57)⟩,⟨⟨Z288,Z4108,Z288,Z288⟩,(R u92 Z1372 92),Z2250,Z3258⟩,⟨Z554,Z1597,Z2416,Z3547⟩,⟨(R u85 (R u65 Z868 65) 85),Z1809,(R (R Z2672 u20 20) u56 56),Z3948⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4055,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1154 u151 151),Z2046,(R u121 Z2941 121)⟩,⟨⟨Z402,Z4126,Z402,Z402⟩,(R u21 Z1462 21),(R u76 Z2269 76),Z3306⟩,⟨(R u79 Z648 79),(R u37 (R u1 Z1678 1) 37),(R u110 Z2463 110),Z3689⟩,⟨Z929,Z1865,Z2697,Z3986⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4072,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u120 Z1218 120),(R u57 Z2080 57),(R u121 Z3029 121)⟩,⟨⟨Z466,Z4145,Z466,Z466⟩,Z1529,(R u110 Z2365 110),Z3359⟩,⟨(R u79 Z765 79),Z1750,Z2588,Z3825⟩,⟨(R u92 Z1020 92),(R u101 Z1892 101),(R u120 Z2792 120),Z4002⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4089,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u121 Z1280 121),Z2167,(R u121 Z3138 121)⟩,⟨⟨(R u76 Z500 76),(R Z4167 u62 62),(R u76 Z500 76),(R u76 Z500 76)⟩,Z1554,(R u110 Z2381 110),Z3488⟩,⟨(R u79 Z805 79),Z1771,(R (R Z2620 u59 59) u179 179),Z3907⟩,⟨(R u85 Z1064 85),(R u101 Z1937 101),(R u120 Z2840 120),(R Z4021 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4042,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1108 85),Z2009,(R u57 Z2928 57)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4113,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u92 (R u76 Z1426 76) 92),Z2254,Z3262⟩,⟨(R u92 (R u76 Z597 76) 92),Z1606,(R u79 Z2421 79),Z3632⟩,⟨Z900,Z1817,Z2677,Z3952⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4059,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1159 85),Z2050,(R u121 Z2973 121)⟩,⟨⟨Z406,(R Z4131 u62 62),Z406,Z406⟩,(R u85 Z1487 85),(R (R Z2299 u46 46) u173 173),Z3317⟩,⟨Z671,(R u101 (R u65 Z1704 65) 101),Z2486,Z3757⟩,⟨Z954,Z1869,(R u37 (R u21 Z2719 21) 37),Z3990⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4077 u62 62),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u120 Z1224 120),(R u121 Z2102 121),(R u121 Z3039 121)⟩,⟨⟨Z478,Z4149,Z478,Z478⟩,Z1536,(R u110 Z2369 110),Z3415⟩,⟨(R u79 Z772 79),Z1754,Z2592,Z3868⟩,⟨(R u92 Z1026 92),(R u101 Z1898 101),Z2796,Z4007⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4094,(R u76 Z181 76),(R u76 Z181 76)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u110 Z3196 110)⟩,⟨Z528,Z1562,Z2387,Z3500⟩,⟨(R u79 (R u76 Z810 76) 79),Z1782,Z2639,Z3911⟩,⟨(R u85 Z1069 85),(R u37 Z1959 37),Z2850,(R Z4025 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4047,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1130 21),Z2022,(R u121 Z2932 121)⟩,⟨⟨(R u79 Z343 79),Z4117,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u92 (R u76 Z1434 76) 92),(R u76 Z2259 76),Z3293⟩,⟨(R u92 (R u76 Z610 76) 92),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u79 Z2427 79),Z3649⟩,⟨(R Z906 u20 20),(R (R Z1839 u44 44) u164 164),Z2683,Z3958⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4064,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1170 85),(R u120 Z2054 120),(R u121 Z2978 121)⟩,⟨⟨(R u1 Z421 1),Z4135,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1503,(R u110 (R u101 Z2311 101) 110),Z3322⟩,⟨(R Z692 u142 142),Z1726,(R u121 Z2516 121),Z3800⟩,⟨Z969,(R u37 Z1875 37),(R u101 (R u85 Z2745 85) 101),Z3994⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4081,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1239 57),Z2126,Z3099⟩,⟨⟨(R Z483 u12 12),Z4156,(R Z483 u12 12),(R Z483 u12 12)⟩,Z1541,(R u110 Z2373 110),Z3425⟩,⟨Z777,Z1758,Z2604,Z3896⟩,⟨(R u92 Z1033 92),(R u37 Z1906 37),Z2823,(R Z4013 u62 62)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4100 u62 62),(R u76 Z185 76),(R u76 Z185 76)⟩,Z1339,Z2201,Z3211⟩,⟨(R u79 (R u76 Z539 76) 79),Z1583,Z2399,Z3517⟩,⟨(R u76 Z816 76),Z1791,Z2644,Z3917⟩,⟨(R u21 Z1078 21),(R u37 Z1970 37),(R u120 Z2905 120),(R Z4029 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4035,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1083 21),(R u101 Z1988 101),(R u120 Z2910 120)⟩,⟨⟨(R Z270 u5 5),Z4105,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2220,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z548 76),Z1592,Z2413,Z3525⟩,⟨(R u21 (R u1 Z847 1) 21),Z1800,Z2650,Z3945⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4052,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1142 21),(R u120 Z2043 120),(R u121 Z2938 121)⟩,⟨⟨(R Z376 u136 136),Z4123,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u92 Z1442 92),(R u76 Z2265 76),(R u120 Z3301 120)⟩,⟨(R (R Z644 u5 5) u15 15),(R u37 (R u1 Z1666 1) 37),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3666⟩,⟨Z925,Z1848,(R u120 Z2690 120),Z3983⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4069,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1214,(R u57 Z2070 57),(R u121 Z3026 121)⟩,⟨⟨Z455,Z4141,Z455,Z455⟩,Z1517,(R u110 Z2359 110),Z3328⟩,⟨Z718,Z1732,(R (R Z2565 u58 58) u178 178),Z3822⟩,⟨Z988,(R u101 Z1889 101),(R (R Z2777 u56 56) u62 62),Z3999⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4086,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,(R u121 Z1271 121),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R Z3129 u62 62)⟩,⟨⟨(R u76 Z496 76),Z4161,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1546,(R u110 Z2378 110),Z3446⟩,⟨(R (R Z798 u12 12) u15 15),Z1763,(R (R Z2616 u59 59) u179 179),Z3903⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u110 (R u101 Z1933 101) 110),(R u120 Z2837 120),(R Z4018 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4039,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1105 85),(R u101 Z1998 101),(R u57 Z2925 57)⟩,⟨⟨Z290,Z4109,Z290,Z290⟩,(R u92 Z1376 92),Z2251,Z3259⟩,⟨(R u79 Z556 79),(R u79 Z1598 79),(R u79 Z2417 79),Z3601⟩,⟨(R u85 (R u65 Z873 65) 85),Z1811,(R (R Z2673 u20 20) u56 56),Z3949⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4056,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1156 85),(R u120 Z2047 120),(R u121 Z2942 121)⟩,⟨⟨Z403,Z4127,Z403,Z403⟩,(R Z1470 u157 157),Z2270,(R u120 Z3307 120)⟩,⟨(R u79 Z656 79),(R u101 (R u65 Z1692 65) 101),(R u110 Z2472 110),Z3696⟩,⟨Z930,Z1866,Z2700,Z3987⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4073,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1220,(R u121 Z2093 121),(R u121 Z3036 121)⟩,⟨⟨Z469,(R Z4146 u62 62),Z469,Z469⟩,Z1530,(R u110 Z2366 110),Z3378⟩,⟨(R u79 Z767 79),Z1751,Z2589,Z3854⟩,⟨Z1022,(R u101 Z1894 101),(R u120 Z2793 120),Z4003⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4090,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1282,Z2170,(R u121 Z3143 121)⟩,⟨(R u76 Z501 76),Z1557,Z2382,Z3489⟩,⟨(R u79 Z806 79),Z1773,Z2625,Z3908⟩,⟨(R u85 Z1065 85),(R u101 Z1938 101),(R u120 Z2841 120),(R Z4022 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4043,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1110 85),Z2011,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u79 Z331 79),Z4114,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u92 (R u76 Z1428 76) 92),Z2255,Z3263⟩,⟨(R u92 (R u76 Z599 76) 92),Z1614,(R u79 Z2424 79),Z3635⟩,⟨Z901,Z1818,(R u120 Z2678 120),Z3953⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4060,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1166 85),(R u120 Z2051 120),(R u121 Z2974 121)⟩,⟨⟨(R u1 Z408 1),Z4132,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1496,(R u110 (R u101 Z2304 101) 110),Z3318⟩,⟨Z672,Z1712,Z2488,Z3773⟩,⟨Z956,Z1870,(R u37 (R u21 Z2720 21) 37),Z3991⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4078,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u120 Z1226 120),(R u121 Z2106 121),(R u121 Z3040 121)⟩,⟨⟨Z479,Z4151,Z479,Z479⟩,Z1537,(R u110 Z2370 110),Z3417⟩,⟨(R u79 Z773 79),Z1755,Z2593,Z3870⟩,⟨(R u92 Z1029 92),(R u101 Z1901 101),Z2797,Z4008⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4097,(R u76 Z182 76),(R u76 Z182 76)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u110 Z3198 110)⟩,⟨Z532,Z1566,Z2388,Z3501⟩,⟨(R u79 Z813 79),Z1785,Z2641,Z3913⟩,⟨(R u85 Z1073 85),(R u37 Z1960 37),Z2858,(R Z4026 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4048 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1131 21),Z2026,(R u121 Z2933 121)⟩,⟨⟨(R u79 Z344 79),Z4118,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u92 (R u76 Z1436 76) 92),Z2260,Z3294⟩,⟨(R u76 Z613 76),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u79 Z2428 79),Z3651⟩,⟨Z920,(R (R Z1842 u44 44) u164 164),(R u120 Z2684 120),(R Z3959 u62 62)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4065,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1171 85),(R u120 Z2056 120),(R u121 Z2979 121)⟩,⟨⟨(R Z429 u137 137),Z4136,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1506,(R u101 Z2316 101),Z3323⟩,⟨(R (R Z693 u46 46) u142 142),Z1727,Z2541,Z3810⟩,⟨Z971,(R u37 Z1878 37),(R u101 (R u85 Z2746 85) 101),Z3995⟩⟩,⟨⟨⟨Z139,Z4082,Z139,Z139⟩,(R u57 Z1242 57),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3105⟩,⟨⟨(R u76 Z486 76),Z4157,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1542,(R u110 Z2374 110),Z3427⟩,⟨Z791,Z1759,Z2607,Z3898⟩,⟨(R u92 Z1035 92),(R u37 Z1908 37),Z2824,(R Z4014 u62 62)⟩⟩,⟨⟨⟨Z186,Z4101,Z186,Z186⟩,Z1341,Z2204,Z3225⟩,⟨(R u76 Z542 76),(R u79 Z1587 79),(R Z2406 u15 15),Z3519⟩,⟨(R u76 Z822 76),Z1796,Z2645,Z3941⟩,⟨(R u21 Z1079 21),(R u37 Z1972 37),(R u120 Z2906 120),(R Z4031 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4036,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1085 21),(R u101 Z1995 101),(R u120 Z2911 120)⟩,⟨⟨Z284,Z4106,Z284,Z284⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2221,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z550 79),(R u79 Z1595 79),Z2414,Z3545⟩,⟨(R u21 (R u1 Z849 1) 21),Z1801,Z2655,Z3946⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4053,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1143 21),Z2044,(R u121 Z2939 121)⟩,⟨⟨Z400,Z4124,Z400,Z400⟩,(R u21 Z1449 21),Z2266,(R u120 Z3304 120)⟩,⟨(R u79 Z645 79),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3668⟩,⟨Z926,Z1849,(R u120 Z2691 120),Z3984⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4070,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u120 Z1215 120),(R u57 Z2074 57),(R u121 Z3027 121)⟩,⟨⟨Z459,Z4142,Z459,Z459⟩,(R Z1524 u62 62),(R u110 Z2361 110),Z3351⟩,⟨(R u79 Z753 79),Z1735,(R (R Z2567 u58 58) u178 178),Z3823⟩,⟨Z1016,(R u101 Z1890 101),(R u120 Z2790 120),Z4000⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4087,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u121 Z1274 121),(R u110 Z2154 110),(R u121 Z3132 121)⟩,⟨⟨(R u76 Z497 76),(R Z4165 u62 62),(R u76 Z497 76),(R u76 Z497 76)⟩,Z1547,(R u110 Z2379 110),Z3447⟩,⟨(R (R Z799 u12 12) u15 15),Z1765,(R (R Z2618 u59 59) u179 179),Z3904⟩,⟨(R u85 Z1060 85),(R u101 Z1934 101),(R u120 Z2838 120),(R Z4019 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4040,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1106 85),(R u101 Z1999 101),(R u57 Z2926 57)⟩,⟨⟨Z291,Z4111,Z291,Z291⟩,Z1393,Z2252,Z3260⟩,⟨(R u79 Z557 79),(R u79 Z1599 79),(R u79 Z2418 79),Z3602⟩,⟨(R u85 (R u65 Z875 65) 85),Z1813,(R u120 Z2674 120),Z3950⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4057,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1157 85),Z2048,(R u121 Z2943 121)⟩,⟨⟨Z404,Z4128,Z404,Z404⟩,(R u85 Z1475 85),Z2276,(R u120 Z3310 120)⟩,⟨(R u79 Z660 79),(R u101 (R u65 Z1698 65) 101),(R u110 Z2475 110),Z3752⟩,⟨Z934,Z1867,(R u37 (R u21 Z2710 21) 37),Z3988⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4074,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u120 Z1221 120),(R u121 Z2096 121),(R u121 Z3037 121)⟩,⟨⟨Z476,Z4147,Z476,Z476⟩,Z1532,(R u110 Z2367 110),Z3385⟩,⟨(R u79 Z769 79),Z1752,Z2590,Z3865⟩,⟨(R u92 Z1023 92),(R u101 Z1895 101),(R u120 Z2794 120),Z4004⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4091,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1288,Z2183,(R u121 Z3144 121)⟩,⟨Z510,Z1558,Z2383,Z3491⟩,⟨(R u79 (R u76 Z808 76) 79),Z1774,Z2626,Z3909⟩,⟨(R u85 Z1066 85),(R u110 (R u101 Z1939 101) 110),(R u120 Z2842 120),(R Z4023 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4044,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1128,Z2016,(R u121 Z2930 121)⟩,⟨⟨(R u79 Z334 79),Z4115,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u92 (R u76 Z1430 76) 92),(R u76 Z2256 76),Z3291⟩,⟨(R u92 (R u76 Z601 76) 92),Z1620,Z2425,Z3641⟩,⟨Z903,Z1819,(R u120 Z2679 120),Z3954⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4062,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1168 85),Z2052,(R u121 Z2975 121)⟩,⟨⟨(R u1 Z414 1),Z4133,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1500,(R u110 (R u101 Z2307 101) 110),Z3319⟩,⟨Z674,Z1723,(R u57 Z2490 57),Z3774⟩,⟨(R Z957 u20 20),(R u37 Z1873 37),(R u101 (R u85 Z2736 85) 101),Z3992⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4079,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u120 Z1227 120),(R u121 Z2109 121),(R u121 Z3041 121)⟩,⟨⟨(R Z480 u12 12),(R Z4152 u62 62),(R Z480 u12 12),(R Z480 u12 12)⟩,Z1539,(R u110 Z2371 110),Z3422⟩,⟨(R u79 Z775 79),Z1756,Z2594,Z3871⟩,⟨(R u92 Z1030 92),(R u101 (R Z1904 u69 69) 101),Z2798,Z4011⟩⟩,⟨⟨⟨Z183,Z4098,Z183,Z183⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u110 Z3204 110)⟩,⟨(R (R Z533 u12 12) u15 15),Z1571,Z2390,Z3505⟩,⟨(R u76 Z814 76),Z1787,Z2642,Z3915⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1961 37),(R u120 Z2889 120),(R Z4027 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4049,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1133 21),Z2029,(R u121 Z2935 121)⟩,⟨⟨(R u79 Z346 79),Z4119,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u92 (R u76 Z1437 76) 92),(R u76 Z2262 76),(R u120 Z3295 120)⟩,⟨Z618,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2435,Z3661⟩,⟨Z921,(R (R Z1843 u44 44) u164 164),(R u120 Z2685 120),Z3960⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4066,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,(R u120 Z2057 120),(R u121 Z2980 121)⟩,⟨⟨(R u65 Z434 65),Z4138,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1511,(R u101 Z2317 101),Z3325⟩,⟨(R (R Z695 u46 46) u142 142),Z1728,Z2557,Z3816⟩,⟨Z972,(R u37 Z1879 37),Z2753,Z3996⟩⟩,⟨⟨⟨Z141,Z4083,Z141,Z141⟩,(R u57 Z1245 57),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨⟨(R u76 Z488 76),(R Z4158 u62 62),(R u76 Z488 76),(R u76 Z488 76)⟩,Z1543,(R u110 Z2375 110),Z3428⟩,⟨Z792,Z1760,Z2610,(R Z3900 u20 20)⟩,⟨Z1038,(R u37 Z1911 37),Z2826,Z4015⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4102,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1353,Z2217,Z3227⟩,⟨(R u79 (R u76 Z543 76) 79),Z1588,(R Z2408 u15 15),Z3521⟩,⟨Z830,Z1797,Z2646,Z3942⟩,⟨(R u21 Z1080 21),(R u101 Z1985 101),(R u120 Z2907 120),(R (R Z4032 u20 20) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4037,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1103 85),(R u101 Z1996 101),(R u57 Z2923 57)⟩,⟨⟨Z287,Z4107,Z287,Z287⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2222,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z551 79),(R u79 Z1596 79),(R u79 Z2415 79),Z3546⟩,⟨(R u85 (R u65 Z862 65) 85),Z1808,Z2661,Z3947⟩⟩,⟨⟨⟨Z35,Z4054,Z35,Z35⟩,(R u21 Z1144 21),(R u120 Z2045 120),(R u121 Z2940 121)⟩,⟨⟨Z401,Z4125,Z401,Z401⟩,(R u21 Z1456 21),(R u76 Z2267 76),(R u120 Z3305 120)⟩,⟨(R u79 Z647 79),(R u37 (R u1 Z1677 1) 37),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3670⟩,⟨Z928,Z1852,(R u120 Z2692 120),Z3985⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4071,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u120 Z1217 120),(R u57 Z2076 57),(R u121 Z3028 121)⟩,⟨⟨Z465,Z4143,Z465,Z465⟩,Z1527,(R u110 Z2362 110),Z3352⟩,⟨(R u79 Z764 79),Z1749,Z2577,Z3824⟩,⟨(R u92 Z1017 92),(R u101 Z1891 101),(R u120 Z2791 120),Z4001⟩⟩,⟨⟨⟨Z174,Z4088,Z174,Z174⟩,(R u121 Z1277 121),(R u110 Z2161 110),(R u121 Z3137 121)⟩,⟨⟨(R u76 Z498 76),Z4166,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1553,(R u110 Z2380 110),Z3471⟩,⟨(R u79 (R u76 Z804 76) 79),Z1770,(R (R Z2619 u59 59) u179 179),Z3906⟩,⟨(R u85 Z1061 85),(R u110 (R u101 Z1936 101) 110),(R u120 Z2839 120),(R Z4020 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4041,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1107 85),(R u101 Z2000 101),(R u57 Z2927 57)⟩,⟨⟨(R Z298 u69 69),(R Z4112 u62 62),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u92 (R u76 Z1423 76) 92),(R u76 Z2253 76),Z3261⟩,⟨Z558,Z1601,Z2420,Z3613⟩,⟨Z883,Z1814,Z2676,Z3951⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4058,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1158 85),(R u120 Z2049 120),(R u121 Z2945 121)⟩,⟨⟨Z405,Z4130,Z405,Z405⟩,(R u85 Z1481 85),(R u37 Z2290 37),Z3313⟩,⟨(R Z669 u69 69),(R u101 (R u65 Z1703 65) 101),(R u110 Z2476 110),Z3756⟩,⟨Z936,Z1868,(R u37 (R u21 Z2716 21) 37),Z3989⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4076,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u120 Z1223 120),(R u121 Z2100 121),(R u121 Z3038 121)⟩,⟨⟨Z477,Z4148,Z477,Z477⟩,Z1533,(R u110 Z2368 110),Z3412⟩,⟨(R u79 Z771 79),Z1753,Z2591,Z3866⟩,⟨(R u92 Z1024 92),(R u101 Z1896 101),(R u120 Z2795 120),Z4006⟩⟩,⟨⟨⟨Z180,Z4092,Z180,Z180⟩,Z1305,Z2188,(R u121 Z3150 121)⟩,⟨Z512,Z1560,Z2385,Z3495⟩,⟨(R u79 (R u76 Z809 76) 79),Z1775,Z2632,Z3910⟩,⟨(R u85 Z1068 85),Z1958,Z2849,(R Z4024 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4045,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1129,Z2018,(R u121 Z2931 121)⟩,⟨⟨(R u79 Z335 79),Z4116,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u92 (R u76 Z1432 76) 92),(R u76 Z2258 76),(R u120 Z3292 120)⟩,⟨(R u92 (R u76 Z607 76) 92),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u79 Z2426 79),Z3644⟩,⟨(R Z904 u20 20),Z1824,(R u120 Z2680 120),Z3956⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4063 u62 62),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1169 85),(R u120 Z2053 120),(R u121 Z2977 121)⟩,⟨⟨(R u1 Z415 1),Z4134,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1501,(R u110 (R u101 Z2310 101) 110),Z3321⟩,⟨Z683,Z1724,Z2511,Z3794⟩,⟨(R Z959 u20 20),(R u37 Z1874 37),(R u101 (R u85 Z2742 85) 101),Z3993⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4080,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 Z1228 120),Z2117,Z3052⟩,⟨⟨(R Z481 u12 12),Z4153,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1540,(R u110 Z2372 110),Z3424⟩,⟨(R u79 Z776 79),Z1757,Z2600,Z3872⟩,⟨(R u92 Z1032 92),Z1905,Z2806,Z4012⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4099 u62 62),(R u76 Z184 76),(R u76 Z184 76)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3206⟩,⟨(R (R Z534 u12 12) u15 15),(R u79 Z1582 79),Z2394,Z3506⟩,⟨(R u76 Z815 76),Z1788,Z2643,(R Z3916 u62 62)⟩,⟨(R u21 Z1077 21),(R u37 Z1969 37),(R u120 Z2892 120),(R Z4028 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4050,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1140 21),(R Z2034 u56 56),(R u121 Z2936 121)⟩,⟨⟨(R Z349 u69 69),Z4121,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u92 (R u76 Z1439 76) 92),Z2263,(R u120 Z3298 120)⟩,⟨(R (R Z640 u5 5) u15 15),Z1656,Z2444,Z3663⟩,⟨Z922,(R (R Z1844 u44 44) u164 164),(R u120 Z2686 120),(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z87,Z4067,Z87,Z87⟩,Z1196,Z2064,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z440 65),(R Z4139 u62 62),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1512,(R u110 Z2356 110),Z3326⟩,⟨(R u110 Z706 110),Z1729,(R (R Z2562 u58 58) u178 178),Z3817⟩,⟨Z983,(R u37 Z1882 37),(R (R Z2774 u56 56) u62 62),Z3997⟩⟩,⟨⟨⟨Z148,Z4084,Z148,Z148⟩,(R u57 Z1248 57),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨⟨(R u76 Z489 76),(R Z4159 u62 62),(R u76 Z489 76),(R u76 Z489 76)⟩,Z1544,(R u110 Z2376 110),Z3430⟩,⟨Z793,Z1761,Z2613,Z3901⟩,⟨(R u21 Z1045 21),(R u37 Z1912 37),(R Z2829 u56 56),Z4016⟩⟩,⟨⟨⟨Z190,Z4103,Z190,Z190⟩,Z1358,Z2218,Z3231⟩,⟨(R u79 (R u76 Z545 76) 79),(R u79 Z1589 79),Z2409,Z3522⟩,⟨(R u21 (R u1 Z836 1) 21),Z1798,Z2647,(R Z3943 u20 20)⟩,⟨(R u21 Z1081 21),(R u101 Z1986 101),(R u120 Z2908 120),(R Z4033 u20 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
