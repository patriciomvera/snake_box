import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16643981342) (lf 57349) (lf 57349)) (lf 6715398561535624495238) (lf 16040730831) (lf 132507192058031)) (node (node (lf 84122371432583) (lf 12214689846) (lf 84122371432583) (lf 84122371432583)) (lf 16040452263) (lf 51682885550102) (lf 141304358756543)) (node (node (lf 117110136283283) (lf 16644923512) (lf 117110136283283) (lf 117110136283283)) (lf 8523341871) (lf 53332690001951) (lf 3162419)) (node (lf 102814874558611) (lf 44535120453701) (lf 60480052314150) (lf 100065222246416))) (node (node (node (lf 1089541) (lf 15033172003) (lf 1089541) (lf 1089541)) (lf 128104447402149) (lf 62127843418129) (lf 132507192074449)) (node (node (lf 7379454317793297612932) (lf 116561655005256) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 132503030849681) (lf 119311441666201) (lf 3187075)) (node (lf 17044108140551) (lf 55530505183301) (lf 140202833862875) (lf 3260743)) (node (lf 423372451913842702) (lf 8560262138234951729288) (lf 132506789404841) (lf 92369177608216))) (node (node (node (lf 1006706695) (lf 13087604776) (lf 1006706695) (lf 1006706695)) (lf 385059) (lf 123709085556881) (lf 1007667)) (node (node (lf 26939175854089) (lf 131955623329876) (lf 26939175854089) (lf 26939175854089)) (lf 34088551858198) (lf 6376104027) (lf 3293455)) (node (lf 100615582834835) (lf 125907571875973) (lf 141302345490641) (lf 3178845)) (node (lf 55528088969221) (lf 1925327) (lf 9150666052579047833768) (lf 1277987))) (node (node (node (lf 13356032135) (lf 14362771542) (lf 13356032135) (lf 13356032135)) (lf 11611185293) (lf 1744981) (lf 1153058409375531192)) (node (node (lf 1812127763) (lf 136354475212896) (lf 1812127763) (lf 1812127763)) (lf 136901614297241) (lf 6510321741) (lf 3309861)) (node (lf 1677901832) (lf 56630687883271) (lf 59930162520101) (lf 3162479)) (node (lf 56628003282983) (lf 13758931085) (lf 132507057823917) (lf 17046929534)))) (node (node (node (node (lf 286727) (lf 1474595) (lf 286727) (lf 286727)) (lf 26940786663461) (lf 14966972559) (lf 140203773452463)) (node (node (lf 110512261111943) (lf 139650191573046) (lf 110512261111943) (lf 110512261111943)) (lf 1450033) (lf 999917878962077846) (lf 140754602934462)) (node (node (lf 99516071190661) (lf 139654083887216) (lf 99516071190661) (lf 99516071190661)) (lf 69823216607263) (lf 69825364451415) (lf 3326259)) (node (lf 119859250946194) (lf 43985364631620) (lf 131407143297191) (lf 117657408552976))) (node (node (node (lf 2483200005) (lf 15435874339) (lf 2483200005) (lf 2483200005)) (lf 101716168335497) (lf 62128917192721) (lf 141303419314385)) (node (node (lf 95118293082253) (lf 126457259802696) (lf 95118293082253) (lf 95118293082253)) (lf 132503030800529) (lf 136903762026697) (lf 3260675)) (node (lf 47830433718279) (lf 55530236715013) (lf 140202699612375) (lf 3195211)) (node (lf 123705863905425) (lf 745549) (lf 136905372803301) (lf 109961363914776))) (node (node (node (lf 2617434119) (lf 123156577386536) (lf 2617434119) (lf 2617434119)) (lf 1417379) (lf 132505178546321) (lf 67076786634802)) (node (node (lf 360314359609671688) (lf 125358687682646) (lf 360314359609671688) (lf 360314359609671688)) (lf 105015777091735) (lf 6376087579) (lf 3293461)) (node (lf 118209782161559) (lf 7822338331541218279556) (lf 141302345441489) (lf 3277151)) (node (lf 95119098552453) (lf 1679437) (lf 909419) (lf 12215091254))) (node (node (node (lf 40133852209159) (lf 1474667) (lf 40133852209159) (lf 40133852209159)) (lf 3288719399) (lf 50583239802900) (lf 8255283293)) (node (node (lf 10403111059) (lf 15772450916) (lf 10403111059) (lf 10403111059)) (lf 136901614182553) (lf 123709890977949) (lf 3260711)) (node (lf 119307280507029) (lf 118211393167559) (lf 59380406698020) (lf 3309935)) (node (lf 30239724199943) (lf 8707854109071898083468) (lf 1957999) (lf 1474590)))) (node (node (node (node (lf 1335429) (lf 1597475) (lf 1335429) (lf 1335429)) (lf 216195324652584968) (lf 62127843434569) (lf 62129856946257)) (node (node (lf 92919001325701) (lf 15033983072) (lf 92919001325701) (lf 92919001325701)) (lf 62125695688721) (lf 123709622509781) (lf 141304358969569)) (node (lf 117108525670533) (lf 105015844192430) (lf 52232641437727) (lf 3178821)) (node (lf 990878240020267148) (lf 114912455614661) (lf 127558852591782) (lf 15771762704))) (node (node (node (lf 10000343173) (lf 1925283) (lf 10000343173) (lf 10000343173)) (lf 128105521225897) (lf 123709085573321) (lf 9445818464107210014928)) (node (node (lf 112711552966797) (lf 136352864600136) (lf 112711552966797) (lf 112711552966797)) (lf 3691405331) (lf 123709622395033) (lf 3350935)) (node (lf 47832446984211) (lf 11953868503918762827780) (lf 53332690051153) (lf 3342667)) (node (lf 1335331) (lf 876635) (lf 128108474212521) (lf 125354526933016))) (node (node (node (lf 10134560903) (lf 15771959336) (lf 10134560903) (lf 10134560903)) (lf 1532079) (lf 8855378520966094717072) (lf 1876181)) (node (node (lf 7674638256168252850316) (lf 131955757547606) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 104465954168982) (lf 14967070875) (lf 3277079)) (node (lf 963853893275631750) (lf 1630279) (lf 9445746397716005191840) (lf 3162467)) (node (lf 125905424130181) (lf 6241755205) (lf 1958123) (lf 14362574934))) (node (node (node (lf 40134925950981) (lf 17047126142) (lf 40134925950981) (lf 40134925950981)) (lf 7449468967) (lf 14564368533) (lf 8188166236)) (node (node (lf 46730922074117) (lf 15435915366) (lf 46730922074117) (lf 46730922074117)) (lf 1116994424494424216) (lf 1008927827197329612) (lf 3195179)) (node (lf 6789122479188201341064) (lf 127007083520135) (lf 1892455) (lf 3219847)) (node (lf 88859811084653856798556166) (lf 7449747535) (lf 69826572574799) (lf 14227767326)))) (node (node (node (node (lf 1597575) (lf 14227767331) (lf 1597575) (lf 1597575)) (lf 26391030824968) (lf 53331750395977) (lf 62129789829200)) (node (node (lf 110511187435657) (lf 1925315) (lf 110511187435657) (lf 110511187435657)) (lf 7583703057) (lf 123709622509769) (lf 141304291852512)) (node (lf 1237015) (lf 1614019) (lf 105784551419033653416149022) (lf 3342661)) (node (lf 279240221072211982) (lf 128107668906121) (lf 128108608659657) (lf 10470227992))) (node (node (node (lf 13221666949) (lf 17046683683) (lf 13221666949) (lf 13221666949)) (lf 8560081976655523119240) (lf 123709085556937) (lf 9445818464106941382832)) (node (node (lf 9961593105863934074886) (lf 125358553464916) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 34638307680279) (lf 9150593986187843240088) (lf 3293449)) (node (lf 47832446984199) (lf 125907840344261) (lf 6510313552) (lf 3260753)) (node (lf 811043) (lf 1794253) (lf 136904835670185) (lf 131951596797976))) (node (node (node (lf 11208351879) (lf 12215287862) (lf 11208351879) (lf 11208351879)) (lf 1053944579064430754) (lf 5704933395) (lf 17249018041)) (node (node (lf 1543675923) (lf 126458870415456) (lf 1543675923) (lf 1543675923)) (lf 101717107974297) (lf 6510321755) (lf 3178789)) (node (lf 1253401) (lf 56630687899719) (lf 6913040483) (lf 3178861)) (node (lf 8412526040113556504708) (lf 14832771277) (lf 7584194637) (lf 1278059))) (node (node (node (lf 40134926082057) (lf 117659958689846) (lf 40134926082057) (lf 40134926082057)) (lf 12819243183) (lf 52232641372183) (lf 69827176546398)) (node (node (lf 99516071190675) (lf 139653412798566) (lf 99516071190675) (lf 99516071190675)) (lf 4228309039) (lf 69825498701915) (lf 3326251)) (node (lf 7969822190145161576584) (lf 7896134315035445444742) (lf 60480052543558) (lf 9663963152)) (node (lf 100616656707719) (lf 7449862223) (lf 110620845065368920025317422) (lf 15435874334))))) (node (node (node (node (node (lf 155653) (lf 17046683678) (lf 155653) (lf 155653)) (lf 8486285992611741450374) (lf 14966972615) (lf 140203907735759)) (node (node (lf 110510650499207) (lf 15772074038) (lf 110510650499207) (lf 110510650499207)) (lf 12819226767) (lf 122610110881991) (lf 140203773386943)) (node (node (lf 86321931657349) (lf 17046683755) (lf 86321931657349) (lf 86321931657349)) (lf 8523341855) (lf 69825498701903) (lf 3227955)) (node (lf 120407060603027) (lf 40136939708425) (lf 131407277777095) (lf 13087408144))) (node (node (node (lf 1409359877) (lf 15033720928) (lf 1409359877) (lf 1409359877)) (lf 101716705222823) (lf 62128917192777) (lf 141303419363537)) (node (node (lf 147339658502148) (lf 117661166649416) (lf 147339658502148) (lf 147339658502148)) (lf 97318390276241) (lf 136903762043033) (lf 3195139)) (node (lf 30238650343447) (lf 42336097181701) (lf 123710025162959) (lf 3293511)) (node (lf 88521223381137) (lf 8560262142083443769480) (lf 136904835915977) (lf 12080840728))) (node (node (node (lf 1543577607) (lf 109962437656616) (lf 1543577607) (lf 1543577607)) (lf 876591) (lf 132505178579089) (lf 811091)) (node (node (lf 44533509398537) (lf 136353669906516) (lf 44533509398537) (lf 44533509398537)) (lf 30239925518358) (lf 8255152219) (lf 3178773)) (node (lf 118207768879251) (lf 125908377247941) (lf 123709890961617) (lf 3162463)) (node (lf 1315073083908046852) (lf 1794243) (lf 9150666052578913616040) (lf 1335452))) (node (node (node (lf 1122313) (lf 15033860192) (lf 1122313) (lf 1122313)) (lf 15906218125) (lf 46734814781461) (lf 1040507)) (node (node (lf 3422740499) (lf 139653010145376) (lf 3422740499) (lf 3422740499)) (lf 101716973658265) (lf 6241820749) (lf 3326245)) (node (lf 1677885448) (lf 12027664488512367419398) (lf 55531981545509) (lf 3211631)) (node (lf 30239321546759) (lf 15906611405) (lf 132507057627309) (lf 286750)))) (node (node (node (node (lf 1161947396767268868) (lf 1474723) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 22542605918217) (lf 16040714383) (lf 8855513644349823500462)) (node (node (lf 84122371432581) (lf 13423370312) (lf 84122371432581) (lf 84122371432581)) (lf 3288719401) (lf 122060287959190) (lf 1153061708313116862)) (node (node (lf 117108257235077) (lf 139654620758136) (lf 117108257235077) (lf 117108257235077)) (lf 11732696719070564040734) (lf 52232909938719) (lf 3211583)) (node (lf 88521223348365) (lf 40136872591368) (lf 130857454854342) (lf 123154966773776))) (node (node (node (lf 4630683653) (lf 15436374118) (lf 4630683653) (lf 4630683653)) (lf 101716705222821) (lf 101553310987325458780586000) (lf 141303419314353)) (node (node (lf 112710479126669) (lf 13422649416) (lf 112710479126669) (lf 112710479126669)) (lf 797232803100295312) (lf 119311307448473) (lf 3293443)) (node (lf 47832447000599) (lf 55531042086981) (lf 140202699579599) (lf 3244363)) (node (lf 88521156264080) (lf 876621) (lf 132506789388489) (lf 116558433779736))) (node (node (node (lf 4764917767) (lf 125355600674856) (lf 4764917767) (lf 4764917767)) (lf 1532077) (lf 132506252353681) (lf 2040037)) (node (node (lf 6493974569610265067656) (lf 126458199326806) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 105015642742935) (lf 4501428942933745877018) (lf 3326229)) (node (lf 118209782145171) (lf 8412634141899923931268) (lf 141302345441441) (lf 3293535)) (node (lf 125905692598437) (lf 5436448837) (lf 876643) (lf 1597596))) (node (node (node (lf 40134925950983) (lf 1925300) (lf 40134925950983) (lf 40134925950983)) (lf 4228259887) (lf 46734747664404) (lf 1007725)) (node (node (lf 84672462880915) (lf 131956697071716) (lf 84672462880915) (lf 84672462880915)) (lf 833265998702641304) (lf 123709890928845) (lf 3309863)) (node (lf 101715631349911) (lf 127007486189767) (lf 55531914428452) (lf 3342703)) (node (lf 56628540203047) (lf 1695823) (lf 69826572574823) (lf 12214255646)))) (node (node (node (node (lf 1597573) (lf 1597603) (lf 1597573) (lf 1597573)) (lf 26391030841380) (lf 62128917192783) (lf 62129856946225)) (node (node (lf 110511187370117) (lf 15302418532) (lf 110511187370117) (lf 110511187370117)) (lf 3288670225) (lf 119311441764553) (lf 141304358904033)) (node (lf 117110136348821) (lf 139650796044462) (lf 69825364418591) (lf 3195205)) (node (lf 990879889489035404) (lf 110514274869385) (lf 1071984270166769830) (lf 131951059927056))) (node (node (node (lf 13221568645) (lf 16107044899) (lf 13221568645) (lf 13221568645)) (lf 128105521160329) (lf 132505178595529) (lf 9445818464107210014896)) (node (node (lf 918828891648401540) (lf 139651399532616) (lf 918828891648401540) (lf 918828891648401540)) (lf 1378131176212152338) (lf 136904298930329) (lf 3178761)) (node (lf 30238650327047) (lf 11953940561512800755716) (lf 53332622934096) (lf 3178833)) (node (lf 303139) (lf 1486246157188972620) (lf 136905372803273) (lf 126454038577176))) (node (node (node (lf 11208302727) (lf 131952670539816) (lf 11208302727) (lf 11208302727)) (lf 1925295) (lf 8855446076609906966672) (lf 1876149)) (node (node (lf 7674638256168252850312) (lf 136353804124246) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 101167352037526) (lf 122060556427418) (lf 3293463)) (node (lf 963870386017198226) (lf 47834058006599) (lf 9445746397716005126304) (lf 3228003)) (node (lf 99517413499013) (lf 7315497029) (lf 1941613) (lf 15033663584))) (node (node (node (lf 22541666230281) (lf 13087719478) (lf 22541666230281) (lf 22541666230281)) (lf 7449600047) (lf 990910679573102740) (lf 2089087)) (node (node (lf 1243006692703223812) (lf 15772467302) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 12819325083) (lf 995415378645057692) (lf 3244331)) (node (lf 7969714099905612644488) (lf 127008023109831) (lf 61029808365639) (lf 83572547584016)) (node (lf 88859811120685952352403462) (lf 5436465167) (lf 69826572574767) (lf 14362001438)))) (node (node (node (node (lf 1335443) (lf 14228414548) (lf 1335443) (lf 1335443)) (lf 97318121824421) (lf 62127843418185) (lf 62129789829168)) (node (node (lf 110512261177481) (lf 16107724912) (lf 110512261177481) (lf 110512261177481)) (lf 11216124826914795094032) (lf 136904298930391) (lf 141304291786976)) (node (lf 17044108140563) (lf 1630403) (lf 105785658228184424664121374) (lf 3162439)) (node (lf 423355409148067854) (lf 8560262142083443769540) (lf 128108608659625) (lf 10200793112))) (node (node (node (lf 13221798021) (lf 17046986878) (lf 13221798021) (lf 13221798021)) (lf 8560118005452542083208) (lf 132505178579145) (lf 9445818463007429755056)) (node (node (lf 113811198713999) (lf 126458065109076) (lf 113811198713999) (lf 113811198713999)) (lf 30239992635415) (lf 9150562459341049888920) (lf 3326217)) (node (lf 84022336846697872777953286) (lf 112713432342661) (lf 123710025212121) (lf 3293521)) (node (lf 1351843) (lf 1925325) (lf 9150666052579048063176) (lf 136349643374616))) (node (node (node (lf 13355835527) (lf 1597620) (lf 13355835527) (lf 13355835527)) (lf 11879686309) (lf 6107619411) (lf 16712016057)) (node (node (lf 1812111379) (lf 15033262176) (lf 1812111379) (lf 1812111379)) (lf 136901614297269) (lf 6241869909) (lf 3195173)) (node (lf 13745439023113) (lf 47833655336967) (lf 13060772241828668530722) (lf 3244397)) (node (lf 1368103) (lf 15906513101) (lf 7315693645) (lf 1925276))) (node (node (node (lf 79790579942186610048679940) (lf 123157516910646) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879702671) (lf 51682885648454) (lf 69827176546366)) (node (node (lf 117108257235091) (lf 16107044971) (lf 117108257235091) (lf 117108257235091)) (lf 4228309023) (lf 53332690034719) (lf 3178801)) (node (lf 7969822190145161560200) (lf 8486430125394151096454) (lf 60480052543526) (lf 10939924496)) (node (lf 127005875314855) (lf 6375989263) (lf 110621361578709332567638062) (lf 876574))))) (node (node (node (node (node (lf 286725) (lf 11274616867) (lf 286725) (lf 286725)) (lf 8486322024707295297670) (lf 16040714439) (lf 140203907735727)) (node (node (lf 92919001325703) (lf 131953610063926) (lf 92919001325703) (lf 92919001325703)) (lf 16040583343) (lf 122609976533143) (lf 140754603065566)) (node (node (lf 99516339658901) (lf 17047576702) (lf 99516339658901) (lf 99516339658901)) (lf 69823216672815) (lf 53332689936415) (lf 3277107)) (node (lf 120409073885339) (lf 44535120453641) (lf 131407277777063) (lf 109960827043856))) (node (node (node (lf 2483101701) (lf 15301640227) (lf 2483101701) (lf 2483101701)) (lf 97318121824393) (lf 53331750363153) (lf 132507191877809)) (node (node (lf 86321394720901) (lf 123158724870216) (lf 86321394720901) (lf 86321394720901)) (lf 132503030833321) (lf 123709622493385) (lf 3227907)) (node (lf 47830836387863) (lf 55531042054213) (lf 140202833862871) (lf 3342663)) (node (lf 123705863938201) (lf 8560262142083443753096) (lf 136904835915945) (lf 100065759117336))) (node (node (node (lf 2617319431) (lf 116559507521576) (lf 2617319431) (lf 2617319431)) (lf 163834346455074) (lf 132506252353737) (lf 811059)) (node (node (lf 216182128902242312) (lf 139652204838996) (lf 216182128902242312) (lf 216182128902242312)) (lf 34088551759894) (lf 6376087635) (lf 3227925)) (node (lf 100615582834823) (lf 117111747289221) (lf 141302345474257) (lf 3211615)) (node (lf 1315106069256880132) (lf 1925339) (lf 1925227) (lf 11275567144))) (node (node (node (lf 13745036271623) (lf 15302295652) (lf 13745036271623) (lf 13745036271623)) (lf 1062946280693858444) (lf 51132995510293) (lf 1007707)) (node (node (lf 5570224147) (lf 126459138850916) (lf 5570224147) (lf 5570224147)) (lf 136901614280873) (lf 12839366271999406669900) (lf 3211559)) (node (lf 88520954929301) (lf 12027736546106405347334) (lf 59930162274341) (lf 3244399)) (node (lf 56628540153895) (lf 14832738445) (lf 1080994218401956012) (lf 1335326)))) (node (node (node (node (lf 1106053) (lf 12214255651) (lf 1106053) (lf 1106053)) (lf 26940786663433) (lf 1712209) (lf 9372026984762365821102)) (node (node (lf 92918464454789) (lf 14228676692) (lf 92918464454789) (lf 92918464454789)) (lf 3288719377) (lf 118761685827734) (lf 140203706269886)) (node (lf 117110136316053) (lf 140200551866551) (lf 69825364451359) (lf 3277119)) (node (lf 720662262378037388) (lf 43985364631560) (lf 130857454854310) (lf 125353990062096))) (node (node (node (lf 4630814725) (lf 1925155) (lf 4630814725) (lf 4630814725)) (lf 128105521160357) (lf 101553901283135817486237712) (lf 132506789224625)) (node (node (lf 112711552868493) (lf 15772221512) (lf 112711552868493) (lf 112711552868493)) (lf 1080961229026328744) (lf 136903762026649) (lf 3318163)) (node (lf 30238650327059) (lf 46734412128261) (lf 1008928926708973774) (lf 3260747)) (node (lf 123156108116112) (lf 745551) (lf 132506789388457) (lf 117657945423896))) (node (node (node (lf 4765048839) (lf 126455112319016) (lf 4765048839) (lf 4765048839)) (lf 1925293) (lf 8855446076609906966728) (lf 2040021)) (node (node (lf 7674566190327676371080) (lf 14362173526) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 855785096552431766) (lf 14967087323) (lf 3211543)) (node (lf 118209782145159) (lf 8412670170696942895236) (lf 9445746397716005191888) (lf 3318163)) (node (lf 99517145063557) (lf 6241787981) (lf 1007723) (lf 13423050824))) (node (node (node (lf 22541666164741) (lf 16107602032) (lf 22541666164741) (lf 22541666164741)) (lf 7449485359) (lf 50583239688212) (lf 1007709)) (node (node (lf 1220629) (lf 136354743648356) (lf 1220629) (lf 1220629)) (lf 1116994424628740264) (lf 123709890928797) (lf 3326247)) (node (lf 119309428007063) (lf 127008023060679) (lf 59380406452260) (lf 3252619)) (node (lf 56628540137479) (lf 5436465223) (lf 62129856897103) (lf 1597470)))) (node (node (node (node (lf 1204359) (lf 13422362659) (lf 1204359) (lf 1204359)) (lf 22542538801160) (lf 53331750412305) (lf 62129856716849)) (node (node (lf 110512261111941) (lf 15436636262) (lf 110512261111941) (lf 110512261111941)) (lf 7583703081) (lf 136903762043093) (lf 141303956250849)) (node (lf 117110136283269) (lf 516145) (lf 69825364353055) (lf 3227973)) (node (lf 34636696838159) (lf 128106595147913) (lf 130857387475110) (lf 136349106503696))) (node (node (node (lf 11074117765) (lf 16107462768) (lf 11074117765) (lf 11074117765)) (lf 6789194545579406164104) (lf 132506252353743) (lf 8892402629997261095088)) (node (node (lf 17043571204103) (lf 117661971955796) (lf 17043571204103) (lf 17043571204103)) (lf 101167217803412) (lf 136903761928345) (lf 3211529)) (node (lf 47830836371463) (lf 11953940565911115702276) (lf 6510329948) (lf 3211601)) (node (lf 319523) (lf 1695949) (lf 136905372803241) (lf 10201423896))) (node (node (node (lf 13355786375) (lf 136350717116456) (lf 13355786375) (lf 13355786375)) (lf 1532067) (lf 5839167571) (lf 1745077)) (node (node (lf 7674638256168252833928) (lf 139652339056726) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 104465886920854) (lf 1810525) (lf 3326231)) (node (lf 963870386017198214) (lf 56630151028807) (lf 9445746397715736690848) (lf 3309923)) (node (lf 125905692565637) (lf 7315628109) (lf 7584194661) (lf 15302099044))) (node (node (node (lf 40133852274697) (lf 109963377180726) (lf 40133852274697) (lf 40133852274697)) (lf 4058562945784431820814) (lf 1761367) (lf 69827243532351)) (node (node (lf 1243039678052057092) (lf 131956831289446) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 12752216218) (lf 1826911) (lf 3260715)) (node (lf 7969822190145161576596) (lf 118211393151111) (lf 56631493189671) (lf 10470162448)) (node (lf 100617059377319) (lf 6375989319) (lf 69826438291535) (lf 15033171998)))) (node (node (node (node (lf 1597587) (lf 14362001443) (lf 1597587) (lf 1597587)) (lf 101716168335525) (lf 62128917192781) (lf 62129789599792)) (node (node (lf 110512261243017) (lf 16644595832) (lf 110512261243017) (lf 110512261243017)) (lf 97318524493969) (lf 123709622509721) (lf 141303889133792)) (node (lf 30238247673875) (lf 1613893) (lf 105785658223678075989245982) (lf 3211591)) (node (lf 423372451913875478) (lf 7969930299079227113608) (lf 136905372803303) (lf 10200834072))) (node (node (node (lf 7231862348606289805445) (lf 12080971816) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118009301034123400) (lf 114912724066449) (lf 1007715)) (node (node (lf 113261375774854) (lf 14227955796) (lf 113261375774854) (lf 113261375774854)) (lf 34638307581975) (lf 9150593986187708924056) (lf 3293453)) (node (lf 84023517438318590189256710) (lf 125908377215173) (lf 141302345490649) (lf 3342673)) (node (lf 1368227) (lf 1695939) (lf 9150666052579048063144) (lf 139648178307096))) (node (node (node (lf 11208417415) (lf 13423247432) (lf 11208417415) (lf 11208417415)) (lf 11879686285) (lf 5839151123) (lf 16711884985)) (node (node (lf 3422724115) (lf 15772418144) (lf 3422724115) (lf 3422724115)) (lf 101717107875993) (lf 53332555767885) (lf 3227941)) (node (lf 1677901844) (lf 56629748359175) (lf 1876069) (lf 3309933)) (node (lf 30239724216359) (lf 14832738501) (lf 13429734148749317144652) (lf 16107405424))) (node (node (node (lf 79791760533807327459983364) (lf 125356540198966) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819226791) (lf 51682885648406) (lf 69827176415294)) (node (node (lf 99516339626131) (lf 16108052592) (lf 99516339626131) (lf 99516339626131)) (lf 8523341879) (lf 53332690001999) (lf 3211569)) (node (lf 1269787) (lf 8486466157489704943750) (lf 495452590436827174) (lf 92368640737296)) (node (lf 127004935774343) (lf 14027448519) (lf 110621361574202983892762670) (lf 1925150))))) (node (node (node (node (node (lf 155655) (lf 11275624488) (lf 155655) (lf 155655)) (lf 1384489) (lf 13893165199) (lf 140203773452495)) (node (node (lf 110511187370119) (lf 136351656640566) (lf 110511187370119) (lf 110511187370119)) (lf 16040452239) (lf 122060287959238) (lf 140754603065534)) (node (node (lf 117108525703317) (lf 136355548954736) (lf 117108525703317) (lf 117108525703317)) (lf 69823216672799) (lf 69825498701855) (lf 3309875)) (node (lf 119859250954395) (lf 44535120437257) (lf 128108608413863) (lf 116557896908816))) (node (node (node (lf 4630585349) (lf 15302156388) (lf 4630585349) (lf 4630585349)) (lf 128104984289447) (lf 62127843385361) (lf 141303419347177)) (node (node (lf 95117487743109) (lf 125357748158536) (lf 95117487743109) (lf 95117487743109)) (lf 132503030833297) (lf 123709622493337) (lf 3252619)) (node (lf 30238247673863) (lf 46734143692805) (lf 140202833862863) (lf 3162443)) (node (lf 123705863938193) (lf 647245) (lf 128108608430249) (lf 13087473688))) (node (node (node (lf 4764803079) (lf 117659019165736) (lf 4764803079) (lf 4764803079)) (lf 1433773) (lf 123709085524113) (lf 679987)) (node (node (lf 360314359609671692) (lf 123159664394326) (lf 360314359609671692) (lf 360314359609671692)) (lf 105015777091751) (lf 8255168603) (lf 3277077)) (node (lf 118207768879239) (lf 125908377182341) (lf 123709890896033) (lf 3244383)) (node (lf 99517413531813) (lf 1053962173398220994) (lf 893035) (lf 1474716))) (node (node (node (lf 22541666164743) (lf 15436513382) (lf 22541666164743) (lf 22541666164743)) (lf 1433647) (lf 50583239802948) (lf 8523833435)) (node (node (lf 10134659219) (lf 15301697636) (lf 10134659219) (lf 10134659219)) (lf 136901614280857) (lf 123709890978005) (lf 3227943)) (node (lf 84122774184073) (lf 12027736550504854511622) (lf 59380406698052) (lf 3285391)) (node (lf 56627600613383) (lf 15906480269) (lf 1067481769849749676) (lf 11274616862)))) (node (node (node (node (lf 1204357) (lf 12215148598) (lf 1204357) (lf 1204357)) (lf 26940786647049) (lf 53331750412361) (lf 1974385)) (node (node (lf 110510650499205) (lf 14362894422) (lf 110510650499205) (lf 110510650499205)) (lf 7583703087) (lf 122060220711062) (lf 141304358969585)) (node (lf 99516339626117) (lf 140200551833775) (lf 69825364418639) (lf 3350935)) (node (lf 990879889489084564) (lf 43985364615176) (lf 1071984270166769830) (lf 126453501706256))) (node (node (node (lf 9463472261) (lf 1335403) (lf 9463472261) (lf 9463472261)) (lf 101716705222793) (lf 101553901350691461298487312) (lf 141303419117745)) (node (node (lf 112710479093893) (lf 131954818023496) (lf 112710479093893) (lf 112710479093893)) (lf 1080961229026328720) (lf 136904298930377) (lf 3326211)) (node (lf 47830836371475) (lf 55531042021381) (lf 1843297) (lf 3293515)) (node (lf 123156108083344) (lf 876623) (lf 136904835899593) (lf 123155503644696))) (node (node (node (lf 9597689991) (lf 11275165736) (lf 9597689991) (lf 9597689991)) (lf 1433763) (lf 8265082710607389065360) (lf 2039989)) (node (node (lf 7674638247921714299016) (lf 15772336214) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 104465954168998) (lf 14832853147) (lf 3227927)) (node (lf 819738705199775878) (lf 8412670172895966150788) (lf 8302034753247350751392) (lf 3342687)) (node (lf 125906229469349) (lf 7315529805) (lf 1941739) (lf 14228357204))) (node (node (node (lf 40133852209157) (lf 16644472952) (lf 40133852209157) (lf 40133852209157)) (lf 4228243495) (lf 14564368581) (lf 893021)) (node (node (lf 46730922074131) (lf 139653278580836) (lf 46730922074131) (lf 46730922074131)) (lf 1116994424628641944) (lf 123709890863261) (lf 3162411)) (node (lf 119309428007061) (lf 118210990497927) (lf 1062977070777794724) (lf 3187075)) (node (lf 88858040197222780681601030) (lf 6376005711) (lf 62129856897071) (lf 13422362654)))) (node (node (node (node (lf 1335431) (lf 13423108168) (lf 1335431) (lf 1335431)) (lf 26391030841352) (lf 62127843434513) (lf 62129722499121)) (node (node (lf 92919001391241) (lf 1597547) (lf 92919001391241) (lf 92919001391241)) (lf 62125695639569) (lf 119311441764505) (lf 141304291852528)) (node (lf 7822230220957683957892) (lf 507952) (lf 105785658228184424664186958) (lf 3293509)) (node (lf 52231030431767) (lf 128106595131529) (lf 132506789404901) (lf 139647641436176))) (node (node (node (lf 13221601413) (lf 16644333688) (lf 13221601413) (lf 13221601413)) (lf 8560118009301034123428) (lf 123709085573265) (lf 9445818464107209818288)) (node (node (lf 43432789811215) (lf 123159530176596) (lf 43432789811215) (lf 43432789811215)) (lf 1499191) (lf 9150593986187843240136) (lf 3227913)) (node (lf 47832447049751) (lf 117111747322053) (lf 6510329936) (lf 3244369)) (node (lf 417827) (lf 1679555) (lf 132506789159081) (lf 15771828248))) (node (node (node (lf 10134610055) (lf 139649252048936) (lf 10134610055) (lf 10134610055)) (lf 1925307) (lf 6107603027) (lf 2039929)) (node (node (lf 1204243) (lf 125359358771296) (lf 1204243) (lf 1204243)) (lf 101717107974313) (lf 53332555817045) (lf 3293467)) (node (lf 963870385950048390) (lf 43435608825863) (lf 9445746396616225063072) (lf 3342691)) (node (lf 8412490009117514285188) (lf 14027432133) (lf 62129722662989) (lf 15436316774))) (node (node (node (lf 40134926016521) (lf 116560447045686) (lf 40134926016521) (lf 40134926016521)) (lf 11879702695) (lf 47834326425623) (lf 69826438225983)) (node (node (lf 86321931657363) (lf 136354877866086) (lf 86321931657363) (lf 86321931657363)) (lf 1564735) (lf 53332690034775) (lf 3309867)) (node (lf 7969822186296669536392) (lf 127008023044231) (lf 61029808136231) (lf 9663922192)) (node (lf 127005338443943) (lf 7449731143) (lf 69826438291503) (lf 15301640222)))) (node (node (node (node (lf 873787397950718084) (lf 14362632278) (lf 873787397950718084) (lf 873787397950718084)) (lf 92919941079177) (lf 53331750395921) (lf 62129655382064)) (node (node (lf 7379382255801213173892) (lf 17047249022) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132503030849705) (lf 136903762043081) (lf 3162371)) (node (lf 47830433718291) (lf 46734412161093) (lf 123710025195735) (lf 3227975)) (node (lf 423372451913875470) (lf 8560226109437932765320) (lf 132506789404873) (lf 10939990040))) (node (node (node (lf 1105927) (lf 100066832859176) (lf 1105927) (lf 1105927)) (lf 8560118009301034107016) (lf 132506252353741) (lf 1007699)) (node (node (lf 1187857) (lf 15772319828) (lf 1187857) (lf 1187857)) (lf 34088551858214) (lf 1794139) (lf 3162383)) (node (lf 84023517546408279781031942) (lf 117111478853765) (lf 123710025179297) (lf 3162451)) (node (lf 1351717) (lf 1794255) (lf 9150634525732254580904) (lf 1277982))) (node (node (node (lf 13355901063) (lf 14228553812) (lf 13355901063) (lf 13355901063)) (lf 15906250925) (lf 12470404365078758055954) (lf 141303956185273)) (node (node (lf 5570207763) (lf 131956428636256) (lf 5570207763) (lf 5570207763)) (lf 136901614297257) (lf 6510321749) (lf 3260709)) (node (lf 13745371906056) (lf 56630687948871) (lf 59930162520133) (lf 3342701)) (node (lf 25841275035655) (lf 15906480325) (lf 132507057823949) (lf 16644276344))) (node (node (node (lf 79791760605864921497911300) (lf 126456051843126) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11745419407) (lf 47834259308566) (lf 69826371108926)) (node (node (lf 117108525670547) (lf 16643981419) (lf 117108525670547) (lf 117108525670547)) (lf 4228243487) (lf 69825498701911) (lf 3309873)) (node (lf 155037179535378) (lf 1646665) (lf 56631426072614) (lf 12080775184)) (node (lf 127005875298439) (lf 14966989007) (lf 140203907735783) (lf 16107044894))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xad2486c35908f5 0xad2487c10f03a6 0x244e0878911839a 0xc1c48ac6630cf9) (w 0x246622a847c922f 0x246e338863f08cd 0xd3a48ec63f0cf9 0x120248fc6530caa)) (q (w 0x14ac24349218a02 0x15fc32282c29247 0x249e2838916924b 0x642494c4e10a69) (w 0x2a495c3e107ba 0x572496c06700da 0x17ac33d492f8256 0x24ce03a81609263))) (q (q (w 0x19f449ac6410581 0x24e6323847c926f 0x24ee2938521078d 0x11f249ec45508d1) (w 0x24fe22a81370a26 0x250629183690911 0x1ba2490c1251241 0x15642bc46e98ece)) (q (w 0x2174254885e9287 0x12cc45244a990de 0x12c44584945896a 0x217a4a2c94511c2) (w 0x1ca24a3c85d0956 0xb9c42a49498ee2 0x16e4330494b85c6 0x253e321856a929b)))) (q (q (q (w 0xdb44a8c1fb0b21 0x25561b6848c92a7 0x255e45984b111c5 0x25663f784b10fe9) (w 0x252c41e82e910dd 0x256e1b784889297 0x256a4aec2fd0cf9 0x1b3409d495b8a4a)) (q (w 0x25862d9866092bf 0x4363e3810d0f9d 0x258e42e84b510dd 0x1f4a4b2c4450aad) (w 0x1b4a4b3c7cd0962 0x1d3439746ad8d5a 0x1b4e12283b30dee 0x21724b4c1f905a5))) (q (q (w 0x7a4b5c8b10c9e 0x71c15a496d86de 0x91435886f892df 0x25c61b7848c8df3) (w 0x21824b9c2f7062d 0x1b3a4bac84705c6 0x41c42f46cf8eda 0x2162086c10d020a)) (q (w 0x20fa4bbc83d05ba 0x25de4bb82e305b2 0x25e61d083d70745 0x96236ac6b10da9) (w 0x227400f497b84b6 0x12d4469489d906e 0x128c451497d8942 0x164a4bec97d1162))))) (q (q (q (q (w 0xc3412c497f83f6 0x25b618d896c9303 0x8ea4c1c1a50fe9 0x11aa4c2c1bb037a) (w 0x199c33e498788aa 0x26142db88349313 0x1bde37b8244930b 0x18c24c5c4cf0aa1)) (q (w 0x7ec169498d87be 0x60e0c184d2931f 0x11f24c8c2a5047d 0x1fb400f4993923a) (w 0x51c0a187ed8fca 0xb4c40749958fe6 0x50400f4997837a 0x266644f8889028a))) (q (q (w 0xc5a4cdc09902e5 0x267e17e899d852a 0x26863d582e710bd 0xb6e3d182db0f49) (w 0xb6c17082e710b1 0xb9e17e82be85b7 0x1fc24d1c10302f5 0x13fc29a49a585f6)) (q (w 0xecc4a48762934f 0x19044ae49a98bf2 0xc5a4d5c4ff05ce 0x4dc3cd49ad8606) (w 0x26c63b686a4935f 0x1caa4d9c00b0de6 0x26c61d9800b1362 0x1caa4dac02d0429)))) (q (q (q (w 0x13fc23d49b78eda 0x26ee17e83169373 0x2f24dec645057d 0x1ac4357427f84fe) (w 0x1ac632185668d5f 0xc941c449bf88ce 0x270e32787a29383 0x13fc4e2c45508f5)) (q (w 0x27263318670938f 0x14d24e5c4230a6d 0x137c34289cd89ea 0x14d24e8c589139f) (w 0x275627a89d389be 0x22124ebc32508d9 0x14e24ecc87d0baa 0xb1c34349db8846))) (q (q (w 0x18e412f863093bb 0x278632688b493bf 0x278e33084830d09 0xb944f2c64d10bd) (w 0x1a1c13e82c70402 0x1840de89e113c6 0x193449087f0858f 0x16242c38351058e)) (q (w 0x18c44ef85e6858f 0x270c4e882c693bf 0x2746211838c858f 0x4ac24049e180f2) (w 0x27a6092816093cf 0x5824f5c0790719 0x193c42f49ed8232 0x18cc43649ef8c9a)))))) (q (q (q (q (q (w 0x119a4f8c5d30baa 0xa244dd49f3864a 0x21c4331867113e2 0x16242c3864f10b2) (w 0x14e24f8c1fb09be 0x192c43249f5881a 0x2a4f8c9f113ef 0x27c24fcc6a70d4a)) (q (w 0xf6c2f349f18c9e 0x58a4fdc6330c72 0x141c3f449fd80f2 0xe2a500c53513ff) (w 0x281603c8a03864a 0x193c325883d10ca 0xb1c4f789f106a2 0x271c43049f19386))) (q (q (w 0x25ac438836d138f 0x25ae1a886570c9e 0x281e45385d5115d 0x25aa504c07302c1) (w 0xb1e16389ef13e2 0x122a4b5c1190589 0x1e41c549ef89ea 0x2174192886493e3)) (q (w 0x28361a889f09417 0x572507c6f90ed5 0xc9443a4a118232 0xf4c3384a1390fa) (w 0x285e3278a0a942b 0x285a50cc289062d 0x20f250bc36d0c96 0xdb450b885d141a)))) (q (q (q (w 0xafc3238466941b 0x28340fd885905fa 0x193c26f8a1703b6 0xbdc33d4a0d9386) (w 0x26ce4d98244942f 0x91250dc4230711 0x18fc33846f38de6 0x19043384a1d88d2)) (q (w 0x288631e8566943f 0x21b2395c72b0765 0x28963478a2393b6 0x2834327885d10e2) (w 0xb1e1b682c709be 0x122a506c24b0621 0x48c3f44a278232 0x28ae05e80ce9453))) (q (q (w 0x24b2516c0a50325 0xb12352c6a70d4a 0x190433e46a78246 0x1374233492d85ce) (w 0x1a8434f800a945f 0x1a8603c82148d3f 0x1fa2518c12b08fd 0x14043f44a339242)) (q (w 0x193c1a88a32946b 0x58251bc64f10c2 0x28dc4e14a39824e 0xc0c3f442c7858e) (w 0x3b40ae49c3862e 0x28ee17d82c4946f 0x1faa51ec3031339 0x283c2fc4a3f824a))))) (q (q (q (q (w 0x283e33c867d04e6 0xb0a520c06302c1 0x11fa521c47f0c8e 0x4ac5214a458c8e) (w 0x292632c82d0948f 0x217a525c4f50a6d 0xb1e326864f058e 0x332526c0a901a1)) (q (w 0x25c0694a4f8116 0x294e17d880294a3 0x14d24d5c1db1355 0x295e26f8a558a0e) (w 0x19c252cc3030cf9 0x141c2404a5b8baa 0x297e181891494bb 0x1d12530c1371005))) (q (q (w 0x14744a4c3b31292 0x293e0528a4e94c7 0x11fa532c09d02f5 0x5242454a678232) (w 0x29ae13e868c94d3 0x2172536c5d50fed 0x289626f864f144a 0x21c4537c4df1401)) (q (w 0x193c4f28a250c9e 0x28d44e24a2586da 0x2184326885f06a2 0xaa45284a25944a) (w 0x28963278a2494a3 0x21c44e3c351138d 0xde4201868510be 0x193433084a3096a)))) (q (q (q (w 0x6f410082e90c9e 0x16242c380610636 0x271a538ca25058e 0x19e24e3c8710946) (w 0x29743f84a738be6 0x19f417b82d10232 0x22d446284ff0cc6 0xde42018685138e)) (q (w 0x198432784a3096a 0xc6c1a882e10c9a 0xb1c2c4858700c2 0x198c4ae49c7944a) (w 0x21da53ac4ff14bb 0x19824d5c64d1356 0x26ac45a84a31342 0x1934462864d02b2))) (q (q (w 0x26ae52d88649343 0x27ec33184df10da 0x1a1c4d0864f0c96 0x91c129827704fa) (w 0xb1c51289c714e2 0x21c2163c5870b12 0x1a1c16389a18c9e 0x28944e38a7104fa)) (q (w 0x100c1bc42c78b12 0x19844f184b50d0a 0xba410049c78636 0x1a1c13e89c705c2) (w 0x271e03081bd1342 0x6f4100827d0d0d 0x11545184a2580c2 0x2164497886094e3))))))) (q (q (q (q (q (q (w 0x7c07580ed0f46 0x24ec21c83a50676 0x554188825705e6 0xde434381bd095e) (w 0x7dc11486850806 0x16242c38a250c9e 0x231a114c0610636 0x8a43d7887b13ce)) (q (w 0xb1c1a8868509ea 0x1a9c43d42298b12 0x76c34285250fea 0x1a1249dc68705ee) (w 0x24ec3d789e78a4a 0x277416385890452 0x12bc43142298b12 0x193c342840306f2))) (q (q (w 0xc6c114866113c6 0xb1c2c4858700c2 0x161c2c489c71342 0x162622a847e8453) (w 0x1fd249dc3fd0a9d 0x193c43149c785f6 0xb1c11489a10d22 0x26862898a588453)) (q (w 0x18ca4eec6450ad1 0x85a1edc63907b6 0x5c0a849e380f2 0x190c2bc4a258036) (w 0x19e253bc47f14b3 0x11142de4a798bd6 0x29ee24c839d0742 0x29f6007800d02a1)))) (q (q (q (w 0x96253fc0a90325 0x147c2434a818c12 0x2a160a5848c9507 0x18ea543c14b1139) (w 0x217a2c2c6370b0a 0x1dfa544c64d1232 0x15642bd4a8b884e 0x1c4e3b88712951b)) (q (w 0x1841694a8f8e6a 0x6fc15a4a9180be 0x2a56202860c9527 0x2a5e2fa85f70da5) (w 0x153254cc6430afd 0x9f41014a9b89aa 0x2a7e0298178953b 0xb4c1688a911539))) (q (q (w 0x15ea54ec149091a 0x144c48b4aa18bd6 0x2a9631e85789547 0xdfc22a8a0b08d5) (w 0x2aa60a48996954f 0x148c2aa4a9d953a 0x24c4d14aab886a 0x2ab62f486849347)) (q (w 0xb4a557c5d50ad9 0x161e0a4848d0b0e 0x2ac60ed811905a5 0xc60bc803102e9) (w 0x2ace34a859d0cc1 0xe3a55ac1050569 0x2ae603b8ab7884e 0x120254cca9908fd))))) (q (q (q (q (w 0x12442454abb86b2 0xb2c02e8200957b 0xd6423f4abf84fa 0x25ee13c897a9583) (w 0x1702561c0550b21 0x144c48c45c18b2a 0x1abe357800a958b 0x1222563c51f0911)) (q (w 0x2b144674ac98a4a 0x2b1608c81490ffa 0x1ffa565c1ff05a5 0x2602566c885026e) (w 0xa041674981861e 0xb4413e82d2959f 0x2b4e292848a95a3 0x2b56007800d02ad))) (q (q (w 0x2b5e17b85e90d19 0x2b6614a82930f25 0x187a56dc2f7059d 0x26041684add884e) (w 0x2b8622580d495bf 0xd64571c5590afd 0x2b9e33189a095cb 0x2ba6222859f0745)) (q (w 0x54e0aa801502a5 0x1a120aac2b71551 0x198c33d4aa98b06 0x2586257896095d7) (w 0x1a22574c37115d1 0x26dc38a4aed85ee 0x24524dbc3330766 0x9840eb4aef8a26)))) (q (q (q (w 0x16413f41d7806a 0x9fe0de8abe80b3 0xdf20ebc1bb03ad 0x1744305437d8636) (w 0xdee18d837a8c17 0xd3a1bcc31b06f1 0xc6448f434f8632 0xd2618c8348923f)) (q (w 0xd321a5c3190695 0x12644a0434d8632 0x8060de82009283 0x80a102c1bd0409) (w 0x17443064203837a 0x17962e785e48c1b 0x7622f3c5cf0bcd 0x6ec4bd41d98376))) (q (q (w 0x2a562e88a9492f7 0x17724b0c69512c1 0x6d40f745dd8b8e 0x7ce0da81f283df) (w 0xaca0f8c1b503e1 0x6cc0e142b3836e 0x17ee2e485fa8387 0x17e22fec5c90bf9)) (q (w 0x172c2ad45f98b92 0x7160d981c48ab7 0x26624adc49912b5 0x68c52749999076) (w 0x28ee09b8a3a949f 0x2a2254bc5c9152d 0xadc54e4a898c9e 0x1aae355800a953b)))))) (q (q (q (q (q (w 0x2a351c6a30015 0x1bbc122400b8d52 0x1bbe37882448d53 0xaca122c6f50489) (w 0x1c1415946f18e06 0x1c0e38382b28deb 0xaca380c7010565 0x1c9c1d942b38e12)) (q (w 0x1c1e39483b28e0b 0xeca384c72d0765 0x1cc41d947278e5e 0x117e39f845e8767) (w 0x156a394c7530ab5 0x1d542ad472d8eae 0x156e3a8855a8e5f 0x1c6a35fc76f0d7d))) (q (q (w 0x1dbc3a1471b8ede 0x1cfe3b787608e63 0x1c02354c76f0d51 0x1dbc38247018ede) (w 0x117e3b7845e8e0b 0x1b6a2adc76f0ab5 0x1dc435146db8ee2 0x1bbe3b886ee8d47)) (q (w 0x1ada383c7710e0d 0x1db436246b78eda 0x1b763b686dc8d8b 0x1c52373c76d0dcd) (w 0x1db438f47158eda 0x1bc63b686f08e3f 0x1b7a394c76d0e51 0x1d9c39046df8ece)))) (q (q (q (w 0x1ce63b387388e43 0x912005c7670015 0x1d9c38442458ece 0x1ae63a686b88e13) (w 0x1b0235ec74d0d79 0x1d3436446c18e9a 0x1b5e3a686d68d93 0x1c8a38bc74d0e2d)) (q (w 0x1d3439d47238e9a 0x1d0e3a6874a8e77 0x1c9a355c74d0d55 0x1c3c37147278e9a) (w 0x1bb638786ec8dc7 0x1b2a35dc70f0d75 0x1c3c15946cb8e1e 0x1c3e44c801e8567))) (q (q (w 0x7a1dec3bd003d 0x204400f43198632 0x1d3644b801e8e97 0x7a18dc31b003d) (w 0xf0c00f43b7876e 0x1d46420801e8787 0x7a3a9c893003d 0x223400f47559116)) (q (w 0x1d8644f801e8eaf 0x7a3b3c89b003d 0x21cc00f476d911e 0x1dc644a801e8edf) (w 0x7a3d3c7a7003d 0x216c00f48119122 0x1e0e3c1801e9083 0xf1a00fc7cb003d))))) (q (q (q (q (w 0x204c1e3401d803a 0x4e00983c68f97 0x1f2a00cc019078d 0x20c438743c79062) (w 0x1d2e0d8874a8e1f 0x1cb23a6c82f0e99 0x6e4397472d8372 0x156e0dc855a8e5f)) (q (w 0x1d42394c1b90e51 0x209c3a94751900e 0x1d5640b87548ea7 0x1d823abc81b0ead) (w 0x20d43b347619076 0x1db640f876c8ecf 0x1dc23b7c80f0edd 0x1e7c3d347719056))) (q (q (w 0x1f2e41188108f4f 0x1e0a407c80b1081 0x1f0c00f477b8ef6 0x1e0e0438ae8803f) (w 0x4c00c801d1139 0x50418c48119202 0x50444e4813828a 0x4dc1604841828a)) (q (w 0x149c00c485b85f6 0x96c0ec48738a42 0x175456e488b8476 0xe8a447c299111b) (w 0x219a448c4450b6e 0x27e2449c85d06b2 0x11f4240845d06b6 0x14442858726912b)))) (q (q (q (w 0x21b42f58866912f 0x23bc19288b29133 0xc0c17d88889137 0x2afe14c8316913f) (w 0x2ba629384350a99 0x8ec167830d12f5 0x25ee0fd85a1047a 0x2bc60a28141101d)) (q (w 0x17fc579c1fb0b19 0x2bde388833095eb 0x75e15a81d70325 0x2be62b4863d0ce1) (w 0x2bee22c84571361 0x14e257ec4df13b5 0x6fc2b54aff883a 0x119c0768643056a))) (q (q (w 0x79c4d94b0188da 0x4744fc4b0383c2 0x262627c8988960b 0x2c1e209841d0765) (w 0x2a32584c0fd0ead 0x13ec29a4b0b83ca 0x58415e8216961b 0x171c2e4861a857b)) (q (w 0x6d40d98212961f 0x4fc00586d09623 0x3c407780491627 0x2c440b18161042e) (w 0x2c5e1b68594962b 0x2c6608e80ef02b9 0x47458dc2b10581 0x3bc09086ae963b)))))))) (q (q (q (q (q (q (q (w 0x58c0b08b1501e2 0x2c7e26b8466962b 0x2c8626b84f90a69 0x2c8e2b181f30425) (w 0x572592c4d71619 0xb02593c0ef0236 0x48c0ae4b298c8e 0x2cb62af86489657)) (q (w 0x1b40338b2713f1 0x2c943958b07162a 0x200258ac41d0826 0x137457f4b2f85f6) (w 0x2cce00586c69663 0x1bca529ca53062d 0x1a9617c82bd0d4a 0x2cd62ac81e50afd))) (q (q (w 0x2cde18b82fb0fe5 0x15e259cc3691245 0x35259dc5590bd6 0x190415f4b3d814a) (w 0x1e4192838e967f 0x29404780d49683 0x19c09081609687 0x6e42b48824968b)) (q (w 0xfe430c4b478366 0x2c160938b049693 0x1d825a5c07902c1 0x17542b34b4d829a) (w 0x2d4626f8538969f 0x14e433286f9160d 0x137c57c4b538ce2 0xfe429b4b558baa)))) (q (q (q (w 0x2c3c58383b30c3a 0xc5c1398b5296af 0x137c58785d50c36 0x2c4458a87f696b3) (w 0x2c643524b158a72 0x137c5ac8317162a 0x2d5a352cb0f1622 0x9cc37c8b5309b2)) (q (w 0xc5c30f861b083a 0x2c3c35288b90baa 0x19c2352c2951622 0x1b41984b158b9a) (w 0x1b8258cc2190ada 0x1a925a9c1c50d56 0x77c10b46a58caa 0x2a1e0a68a8696af))) (q (q (w 0x2d66135826d0cf5 0x2d6e135826d0cfd 0x19c0b080490429 0x9a459f8b5896bb) (w 0xac2b64b3f84d6 0x2d86382873296bf 0xdb42434b63885a 0xcc4357871896cb)) (q (w 0x124c2454b678056 0x2dae2ff868496d3 0x2db60b0820d0585 0x15a25b7c02b02c5) (w 0x19142bf4b718b96 0x9ac13482c496e7 0x2c562e38b1496eb 0x17a431b88330da5))))) (q (q (q (q (w 0xa2418a86990cf6 0x2dde3318b590ce6 0x8525bcc5590c91 0x2dda5bdc1b50366) (w 0x13e433885d30bb6 0x2c54352852f0cc6 0x2dde29c83ef081a 0x2df62ed832b137d)) (q (w 0x1bdc192873b0859 0x2c54531845708ce 0x2c943694b7f87de 0x14e41f78b1516fe) (w 0x17fc2cf863496ff 0xd8c2fd857d1052 0x2054399871b0e7e 0x2dec2e98079085a))) (q (q (w 0x6e441c8833168e 0xa2c5bf81b50012 0x14e41f7840d0512 0xd9a2bec29316fa) (w 0xca409f89f11616 0x2884338471b8002 0x3d25bfc5db0796 0x1b4c06c84fb0e36)) (q (w 0x17ec03c816302c2 0x1c8c39d876b085a 0x1bdc37c86c90d5a 0x14e45bf83ef162a) (w 0xcc4547842c8e37 0x6e45bd856b00f2 0xa2c38d80050366 0x1c6e29c8b7f07de)))) (q (q (q (w 0x1c6a547cb3301e9 0x1a945bb857d0526 0x12c2bf457d8a6a 0x9b41348a8c8e37) (w 0x1b407881629667 0x2dee2ac856896ef 0x11a4236832b15f5 0x2e0e1fc85789703)) (q (w 0x1b45b74b8587ea 0x1c6e024871a96df 0x2e1e0e0802b0ad5 0x18e2198c3cb0661) (w 0x15642b34b898bfe 0x2d7e0e08b5e9717 0x2e361e883d50ad9 0x2e3e2e685c90cf1))) (q (q (w 0x159a5b3c46516cd 0x2d9c2b54b9187aa 0x57432282b100f2 0x2e345ae8b6d02c2) (w 0x2db6224863496cf 0x167c5c6c36d0b15 0x1c6a5cac5ff1727 0x2d144d94b978ab2)) (q (w 0x14dc1f886789733 0x171c5b84b9b8a06 0x172c380864896e3 0x49c361845f0e0a) (w 0x58c06c8a8f01ea 0x117e10781c102c2 0x2e6c22f8b710da5 0x2d6426c84e109be)))))) (q (q (q (q (q (w 0x195440c445f8cc6 0x19a42b086488e03 0x2e76207838c8cd3 0x147628e842d0a6d) (w 0x138428e83af0d51 0x1cc426f870109b2 0x1cc632a88bc8a3b 0x14741c6840f0e0a)) (q (w 0x1b1c090804b0e72 0x36407a8a8f0d86 0xa4c145816102c6 0x1364270820f0382) (w 0x117e26f870108be 0x2c4a28ec0d9151d 0xec18c47399732 0x2e7e337856c9627))) (q (q (w 0x46c5d0c6550fe1 0x2dc426f87010e72 0x2dbc5cf473996ba 0x2e8239cc73916df) (w 0xfcc0cd4ba389be 0x2e9636985050a6e 0x1b454780db1746 0x138439c816102ba)) (q (w 0x2dc426f870109b2 0x2dc44d9473996ba 0x2d9c5b7811d0516 0x1c041458b5d0e72) (w 0x1a942be845f09be 0x15f6212838e88bf 0x137c39cc6551171 0x19c51c4b6788be)))) (q (q (q (w 0x2e8e014821496df 0x39607780e508d1 0x1aac36e81c516b9 0x3945aec6f70de6) (w 0x2e9e5bb882511ce 0x2e9c0ae80ef16b9 0x2ddc145882511ce 0x177433847398e72)) (q (w 0x117c5b38738974f 0x140c0cb830a88bf 0xc2c08d8b988e73 0x103c58c81c11736) (w 0x1c4438587390a6e 0x2c4436986a90dde 0x17fc34e4739862e 0x2e825b3c6890d1a))) (q (q (w 0xc5c39c8b9985fe 0x1c2c5cd830a8e73 0x2e6436986ef174a 0x1b40338a8f01b6) (w 0x2c4439c816102ba 0x19bc3368731062e 0x86239cc4e109b2 0xb0a5ccc1c100da)) (q (w 0x2c64158811d0416 0x1aa437b87110d56 0x1cc403c8b991622 0xaf417c84e10cde) (w 0x137c18b873916de 0x17fc2c9473988be 0x2e961f0834e9633 0x1222589c1bb1625))))) (q (q (q (q (w 0x6fc2b64ba989ea 0x3bc4fc87369757 0x19c0398b81085a 0xf2c1e789be975b) (w 0x2ea61a88ba8975f 0x119c26385650ce1 0x1244fc8afb0e56 0x58410c821701ca)) (q (w 0xfbc5bb8b15175a 0x2c4429c8535175e 0x171c0248afa81cb 0x26fc0b0821708ce) (w 0x3c41c78baf081e 0xc9410c81b302c6 0x140c33e4bad80f2 0x2ece17f83169763))) (q (q (w 0x1cc5d084fb16c5 0x2c5429a83ef0d4a 0x2e8639c853916fe 0x9bc37986cf027d) (w 0x2c545888317057a 0x58c06c82170092 0x65c18b413f82c2 0x4fe29a8161027e)) (q (w 0x117c09f80791741 0x172c2b3413f8e72 0x180c34241978b8e 0x1a945d680e49743) (w 0x39609f873908be 0x2d7209fc5e9142d 0x1fdc5bb8b2705fe 0x22e418b882511ce)))) (q (q (q (w 0x7418d46a58caa 0x39422f86a48e73 0xf2c1e7891a81cb 0x1c9c3ae85dc88bf) (w 0x285e3b585f88d4b 0x1a1a5aec5d30c75 0x17fc2c64bad85ee 0x2ede14586f6976b)) (q (w 0x1db25dcc301062d 0x233c00e80130032 0x2ef6386830a9777 0x1a9a5dfc5ff0b15) (w 0x5342464bc185f6 0x26043444bc386de 0x2f1e22b8466978b 0x15aa5e4c3290715))) (q (q (w 0x79410a4bcb8ab2 0x2c2c1fb857e979b 0x2d925e7c1e50ab2 0x1c941b14bd18926) (w 0x4641a8848897a7 0x2f5e1b683a297ab 0xfbc29a4bd98b3e 0x2f7632780e497b7)) (q (w 0x27e22c9c6010b25 0x2d165a28b2716ee 0x2c7a5efc68f16d5 0x175430f4b1f88ae) (w 0x2f8e1fe844c97c3 0x24125f2c41f0a71 0x123a5f3c5d10d0a 0x26fa5f4c11906a2))))))) (q (q (q (q (q (q (w 0x7a5f5c4df0baa 0x1ce208ac113022a 0x14e239cc36906de 0xcec1d24bed960e) (w 0x19c25f8c43d17df 0xdb42444bf38cca 0x25e41a783a097eb 0x406080811497ef)) (q (w 0x80208ac2fd126d 0x24de2c8858b0502 0xe6a5f8c08f17e1 0xe6a5fcc3a30066) (w 0xbec18b4bfb869e 0x1a14142860a97fb 0x10f41ce4bff8d12 0x1222600c08f0676))) (q (q (w 0xe72601c36f029a 0x198c33c4c05869e 0x302630189de980f 0x1a32605c0ab0325) (w 0x1d42be4c0d8622 0xe241fa85368afb 0x212c16b887c981f 0x303e2078c0e9823)) (q (w 0xc5a609c28d1765 0xd545c14c159666 0x30662ed8566982f 0x1b740e14c1b8642) (w 0x48c17d82c0983b 0x30865e08800983f 0xd8a5c2cb850a6d 0x1c5c3ae4c23809a)))) (q (q (q (w 0x309e2ee8333184b 0xafa5edcbdb0a71 0x15e2614c2f903d6 0x2e14615c3f107da) (w 0x30b61a88388970b 0x8f2617c5fb1519 0x1d8c2fd4c318512 0x7d418782ce9867)) (q (w 0x16842ff8634986b 0x30e62828536986f 0x162a61dc529090d 0x2bd261ec5ff0b3e) (w 0x3c42364af58b42 0x8a42c64c3f865e 0xdea114c6730b16 0xde22c1c583080a))) (q (q (w 0x310602f8403090a 0x1552621c4250a6d 0x17ac6034c458862 0x3126201837c988f) (w 0x5ea625c5d50c35 0x2c02626c0930212 0x160c3424c4f864a 0x314e2e9856e98a3)) (q (w 0x18ea561c0531585 0x14c0bb4c558bbe 0x22c0bd4c5785a6 0x316e0a4848c98b3) (w 0x187a62ec68f0cc1 0x140429a4c5f8852 0x318e214853898c3 0x1234245840306f5))))) (q (q (q (q (w 0x17b41aa857898cb 0x31a62f5867e98cf 0x14e459286e3160d 0x2462635c32f0386) (w 0x1440bd4c6d826e 0x10341cf4c6f82ea 0x1a7c388833298e3 0x31d6280853298e7)) (q (w 0xb1e2c582c70b19 0xeca63bc5010a6d 0x2b3a63cc40f0d96 0x17c433c4285850a) (w 0x47c09486ae959f 0x31ee39583b3112a 0x1caa63ec559169d 0xe6a63fc1c30dba))) (q (q (w 0x15aa640c49f06da 0x111431d4c83864a 0x321e358846a990b 0x322626c84f70a69) (w 0xb1458e81eb1365 0x323622285549917 0x13142344c8f8932 0x6dc15f4c918982)) (q (w 0x198c3244c93836a 0x325e0918160992b 0x153264cc293062d 0x154a64dc4450932) (w 0x73c15a4c9d8896 0x148c49d4c9f85c6 0x328605781929277 0x328e30185270d15)))) (q (q (q (w 0x2fea652c09d02ed 0xbc0b94bfb97f2 0x1552653c1030326 0xbcc3464ca9886e) (w 0xdb42d189789957 0x32be2f48578995b 0x19ea658c2f30d11 0x17c2454cb385fa)) (q (w 0xdd42444cb5890e 0x32de14a8bfc86eb 0x123265cc66b0acd 0x6942a84cbb80ba) (w 0x262e268898a997b 0x326265fc4390a9d 0x3e40754cc185f6 0x14942a64cc38286))) (q (q (w 0xdd60a38374998b 0x134a663c2fb157d 0x109c30e4cc98a42 0xa5430e4ccb8532) (w 0x333e367813c999b 0x16fa668c10502e9 0x180c31c4cd3840e 0x335e1bd848699ab)) (q (w 0x85a66cc4df08cd 0xbdc16a8cdb83b6 0xe9266ec293062e 0x7ec11d4cdf888a) (w 0x338e043817899c3 0x51462b4ce5828a 0x339e0d2817498af 0xb52674c9730d19)))))) (q (q (q (q (q (w 0x1a4c5b54ceb92e6 0x33be13885fa99db 0xe92678c4d50a69 0xbdc1684cf3813a) (w 0x33de04e817899eb 0x2b4a67cc2f71431 0x1cec3754cfb893a 0x8ea67fc42f19fb)) (q (w 0xd3a680c5a7012a 0xf7e1cd8bf907be 0x1a4c1da84351811 0x340e49c82c29813) (w 0x64009801d0ead 0x1541be4d05917e 0x341e1cd83a5080a 0xf561ea84c10765))) (q (q (w 0x7ba182c3050da5 0x34262bc857f04e2 0x1e9a685c2df1299 0x1edc0098019003a) (w 0x10c421c80189a1b 0x344649c82c09a1f 0x49423e4d138256 0x26425b4d1588aa)) (q (w 0x8e268bc17102ea 0x346604681c90546 0x346e0a4849d0911 0xd9268ec59b12a1) (w 0xc0c4c94d1f87da 0x115456049938a26 0x348e14a8b109a43 0x27a2692c1fb059d)))) (q (q (q (w 0xd642bf4d2780f2 0x1c02694c1b9036a 0x198c3248d2b88aa 0x2072696c1b70372) (w 0x15fc1a88d2d18b6 0x2072696c1b9036a 0x34b441485871a56 0x198c0dc81b70c92)) (q (w 0x161c54e4d2b85b2 0x20cc55088288b0f 0x6d42d585991543 0x128440a4d2d8372) (w 0x206422a8325103a 0x194c412856b0caa 0x6cc0db8d2b0c92 0x1a82695c6630372))) (q (q (w 0x2a82350c1b3036a 0x1a84402859b0b5a 0x6e40da8d2d102a 0x18c18e8a7a9543) (w 0x2f7410a83511042 0x167c40288290afe 0x175440a88330b6e 0x20945a3856b064a)) (q (w 0x192422a881d1542 0x6e40d981b7036a 0x5344b44a7b8cc6 0x1e7453d87009543) (w 0x39253dc64f1a56 0x1a4c41084b908ea 0x17a41a8839d0c6e 0x174c2bd857f063a))))) (q (q (q (q (w 0x20945a388290ad6 0x1de42d5859f0892 0xa5414980631066 0x56458882150512) (w 0x11840dc81b3036a 0x17ec39f86b281cb 0x15fc14983f700fa 0x20a458882150af6)) (q (w 0x140da860f0b3e 0x9040dc81b30012 0x348c419400586fe 0x29ec41c80e5000a) (w 0x2d1a002c64f0e02 0x16dc41288330baa 0x1600288050b62 0x6cc3298c831049))) (q (q (w 0x1c0400288150372 0x7e40a282d2800b 0x5140a0874a8013 0x394084891081cb) (w 0xb5c15a40e585ae 0x96417980ea8483 0x24443a58241038e 0x2b4441681b10e03)) (q (w 0x39416981f905a2 0x4243a5473f85ae 0xb4c0fc873f01f2 0x1f02072c2d701ca) (w 0x43c3e0473f81fa 0xb4c0fc873f0e96 0x3943ce8a1105ae 0x4944c9473f81da)))) (q (q (q (w 0x7e4074815094f7 0x964691c2cf05ea 0xad40e38adf1302 0x1cfc16b882d0362) (w 0x1f8c53d883908ea 0x20e461a80e50f3a 0x1e7416b87e314f6 0x73411b40e581ca)) (q (w 0xb3c0a582790e96 0x2a8400281f515a2 0x24443a5427985ae 0x207416b8aa10296) (w 0xb423a5c73f01ca 0x2a8413c874b0e02 0x20b40d880e5103a 0x11f2072c73f05ae))) (q (q (w 0x20520d8c68d09ea 0x198c41c427996da 0x12e422a86930c92 0x2dec412833d1032) (w 0x18d41cf83a30ba6 0x20cc3bc84490c72 0xa4c03183510bd2 0x15fc2bd8289052a)) (q (w 0x6dc0da8b11042a 0x1c0623a81b90366 0x1cfe22581a901a5 0x1f023a5c1050f81) (w 0xa4c3bc47c18346 0x2c443a581710f82 0x6cc0da821500c6 0x1d2e16c80e5100a))))))))) (q (q (q (q (q (q (q (q (w 0x15ec69485e904f1 0x208213cc1b9036a 0x18d4349840d18ee 0x9e441485ff0c66) (w 0x264c41987791072 0x174c14482950526 0x20943f1881d0ad2 0x1d2c08c86530292)) (q (w 0x2c4400281b90366 0x209213cc0e5100a 0xe9418e833d0ad6 0x6cc22a8819094a) (w 0x1a6431d474b8372 0x112431a85ff0f83 0x6d410a80730ef2 0xa5441982890366))) (q (q (w 0x205438088291622 0x201413c879d0d42 0x2066327800501ca 0x20e440c874b1929) (w 0x20a422486350bfe 0x6dc14a87011066 0x2c4414480050372 0x1de4350881500c6)) (q (w 0x85413c879d00e6 0x39440281b3036a 0x1cec3b441b78c9e 0x19e45cd85f9085a) (w 0x13fc29b8535079a 0x174c3298b468e03 0x12641d241b7836e 0x15ac410831d088e)))) (q (q (q (w 0x2074329882517ba 0x1cc40a8779036e 0x18c13c879d0d42 0x6e40d981b5042a) (w 0x160728805000a 0xbba072c07302c5 0xbec3f141b3840e 0x103429b41b59926)) (q (w 0x6e61e98388836f 0x9e633184ff0cf1 0x2032177c4df1279 0x14e2002c005036a) (w 0x7dc2c941b5884a 0x163420283788b27 0x51404281708d43 0x1600288088e97))) (q (q (w 0x8fa3bcc5e90c31 0xd44533479d8392 0x20162ff82288fc7 0x2592404c3511a39) (w 0x12c466f480d8962 0x20662588a64902b 0x5d40b8809d096d 0x208604e8172903b)) (q (w 0x1922412c3ff0aad 0x12942ab48298cce 0x1674402482d888a 0x20ce18e83a0900b) (w 0x255241cc09102f5 0x135429c49558286 0x6a4225855492cb 0x69c2238b429327))))) (q (q (q (q (w 0x2556250895494cb 0x2ba23c1c4b10f05 0x127c6564a678d26 0xf562e383d495d3) (w 0x1d2a2c9c5a10b25 0x138c5be474b85ba 0x2d1e1e08c089623 0x2dfa5b6c3cd175d)) (q (w 0x138c22f4b7d879a 0xe8401c8bf688bf 0x215404d87948073 0x2154044889c96ff) (w 0x135c26e83b2975f 0x30d629386849813 0x17243794c938c0e 0x1cb43244cad800a))) (q (q (w 0xd6409882b90d5e 0x11ec23e891506b6 0x11544f942b9800a 0x31ce0028c729a53) (w 0x11fa64ec6931939 0xd64695c45d023e 0x154c22284ba9a5b 0x26f42bd4d2f8aa2)) (q (w 0x9ae136826b137b 0x1564698c3590af1 0x34d6095815e9a67 0x34de22284a50a99) (w 0x34e6292849d1325 0x11f269dc04503dd 0x7e411d4d3d823e 0x50c3b04d3f810a)))) (q (q (q (w 0x3408b4d41828e 0xd7c4d84117802a 0x1448c847b023e 0x1c1c3a2851a9363) (w 0x159a6a2c9031a87 0x351e32183210bae 0x31cc1d984db08cd 0xb0a6a4c0050d5e)) (q (w 0x119a6a5c1310562 0x26ca6a6c4e3142a 0x1423484670056 0x353e13885fc9367) (w 0x1434f86c301e5 0x2076171881c9aa3 0xd4c4e283ef0719 0x3c40778b529aa7))) (q (q (w 0x1403c821502be 0x31660848c5896a7 0x35560a180f902e9 0x23526abc12b1a05) (w 0x200a6acc5070a02 0x35666ac87f309fe 0x2a026adc5011395 0x1dea540c5950ba2)) (q (w 0x1e4400c8013003a 0x209641285509abb 0x4ac09881391aa1 0x3586292848e9abf) (w 0x358e21f84ef0aa5 0x359613482710c39 0x154a567c63f159d 0x4f26b3c4310a4e)))))) (q (q (q (q (q (w 0x35a616082bf0092 0x35ae02e80610911 0x35b602880550911 0x30126b7c36d1505) (w 0x19e2602c00d0106 0x11f26b8c6670a12 0x19ea6b9c1250a16 0x1c941b24935926a)) (q (w 0x11c07886af1aeb 0x14593816102ba 0x35de09284551462 0x35e62a784d508d1) (w 0x14284850f0da5 0x283e0028a0e9af7 0x2c0a54bc005152d 0x1434f4b03800a))) (q (q (w 0x2e002800a8d3f 0x2bea351c0050d45 0x143574afb800a 0x27e600289f88d5f) (w 0x1bda355c0050d55 0x1437c46f7800a 0x1bce00286f28df3 0x1bba354c0050d51)) (q (w 0x1412246ef800a 0x22560028894848b 0x1b4a5c0c0051701 0x145db46d3800a) (w 0x2d160028b44976f 0x1472547c005151d 0x14582451d800a 0x322e0028c8a960b)))) (q (q (q (w 0xc1263dc00518f5 0x103c3694005800a 0x1b4c1908566860b 0x35fe04b87809afb) (w 0x1bda6c0c5991719 0x36c0ce4d838d56 0x24a4369419d81b2 0x361e21188a29b0b)) (q (w 0x36260fd859b0b19 0x362e03f869f0d65 0x363637986e703dd 0x1f2a6c7c4230c39) (w 0x237400e80130032 0x364e35783b29b23 0x365616186450af5 0x64a6cbc14b0915))) (q (q (w 0xb645684d9984c6 0x51c6b6817295a3 0x1c143a084e49adb 0x7560ea856e89cb) (w 0x17c433c83ef0c31 0x143c1a9847a8e83 0x257e351895e9b37 0x16426cec12502b9)) (q (w 0x266a6cfc1fd06ee 0x3646a84da18942 0x13f427b872a9b47 0x369e13685f89b4b) (w 0x364a6d4c9810d19 0x12ac2394dab863e 0x16526d6c33f0216 0x11143184daf83f6))))) (q (q (q (q (w 0x16526d8c5cf0ba2 0x1541bc4db383b6 0x36de2b788e89b6b 0x162a6dcc5970b19) (w 0x36ee2e8858d00c2 0x36f6395871f06c9 0xb4a6dfc1050fb5 0x39c0bd4dc18292)) (q (w 0x5143874dc382f2 0x7943534dc58282 0x371e33189308d4f 0x355a6e4c0fb0e1d) (w 0x79410b4d5783ca 0x31c61a88c709b97 0xb3a6e6c4c10da5 0x17442c54dcf83b6))) (q (q (w 0x7ec4f188509ba3 0x374e2e8858d03b6 0x21aa6eac073042d 0x1abc6ba4dd797ba) (w 0xb0c3238a309aeb 0xd4452388829bb3 0x16342c581db03f6 0x376e2e88b8d119e)) (q (w 0x11f26eec68d1209 0x4243874ddf8262 0x17454f4de181f2 0x167c2d382ac80bb) (w 0x18c254fc253049a 0xb1c46e86950896 0x1ff26f1c5cf0ba2 0x195445f4de58606)))) (q (q (q (w 0x1ff26f4c4551bcf 0x1a4c4828deb94f6 0x17442e7844b0c62 0x94c12682ab055a) (w 0xdb46e988ac9bdb 0xb643db8ded119e 0x36ec100828910d6 0x37b62e8858d04a6)) (q (w 0x1edc0d4814902f1 0x22b410b8dd300c6 0x2b9c3fe4def86da 0x37b46f788cf1be3) (w 0x16346dd81db0402 0x1a4c48288510512 0x17442e7844b0c62 0x94c12682ab055a))) (q (q (w 0x37be55187fc9bdb 0x1b4235802d0421 0x14241d986af01e2 0x11ec08f81290a1e) (w 0x22fc22a85891a9a 0xde425884a50f6e 0x198c2e283c108ea 0x374c3db421186a2)) (q (w 0x233c1b6849d115a 0x36ec0ed82010422 0x24146e88ded0b1a 0x174422586310d26) (w 0xab442882890b9e 0x846129824d0556 0x173c18e83251b6d 0x247418087009b6f))))))) (q (q (q (q (q (q (w 0xdfc27f89b90c7e 0xd441e088cf06f2 0x22fc0df8db68e03 0x1edc24b82130712) (w 0x1a643188dd3081a 0x2414380836d115a 0x21442b882890b9e 0x84446e860f017e)) (q (w 0x93415582ad1bc6 0x36ec10081db06a2 0x1c062e8858d04a6 0x17441bc848319d1) (w 0x1ff2241c2890782 0x37a4435491d8a02 0x2e3446789b988f6 0x2e34467891d0ba2))) (q (q (w 0x17446dd87010906 0x120e1a8821111ba 0x2414380c9ad0ff9 0x26e26f1c2891ba7) (w 0xc6a4dcc351123a 0x68c0b9810301ee 0x1edc0a487db1bdb 0x22b410b806300f2)) (q (w 0x8044dc88cf06da 0x120c2c68dbb03b6 0x174410888dd1ba2 0xaac42882891062) (w 0x21aa108c253049a 0x120e108858705b2 0x161e14485251ba5 0x23742c3870117cd)))) (q (q (q (w 0xa2424187b71bae 0x8442cb862b10a2 0x11d4129824d055a 0x1edc50288be8907) (w 0x33624dcc49d0922 0x1c420c840f15f6 0xc941c5838900d6 0x375c3db8497117e)) (q (w 0xd4424189b911ba 0x2a7c45688510b8a 0xab4108859711d2 0x120e23a8253049a) (w 0xc944dcc4df1601 0xb6432a88bf140b 0x23a46eb87b710d6 0x1645274dbb88ea))) (q (q (w 0x1274542870f0fb6 0x7fc31682ab0782 0x120c2ca8dbb11ba 0x165c54f88ad0ba2) (w 0x844129824d055a 0x278c3db462d90a2 0x120c2ca81db0c5a 0x22b442882890ba2)) (q (w 0x1ff2241c211153e 0x214403c862d93d2 0x120c4678a9f115a 0x379c4354dbb8422) (w 0x23a41c583251ba3 0x37ce32a886a9ba7 0xf3426083ef1b25 0x11ec23f838901b2))))) (q (q (q (q (w 0x1154192846b08ce 0x374c0388dd10b8a 0xf041a88379007e 0x233c47488ad10a2) (w 0x19a606e86689ba7 0xc9423580ed0569 0x37a416c8655117e 0x76c10981bf10d6)) (q (w 0x36ec3db8dd30b2a 0xa242e88483119e 0x23a454f88ad10a2 0x93415682110b2e) (w 0xc44343448384a6 0x120c12b85d11b77 0x93415682110c56 0x26ec482421184a6))) (q (q (w 0xa2424188830422 0x120e67489048423 0x2bca674c3511381 0x2ca45184dd38ba2) (w 0xa243804df58256 0xa242e884831bef 0x37e637786e48907 0x1242f98dfb83e2)) (q (w 0xbf449681150cfe 0x13d410385710b8a 0x8442d088fd0906 0x37fe5fe87fc9bfb) (w 0x25cc1664e018512 0x220c0fd8dd30462 0x8441448c411c02 0x17446d742cd8906)))) (q (q (q (w 0x2a046fe89049c07 0x20c42e8824d0b1e 0x844701888304ae 0x37f4113858a9bfb) (w 0x37226fec2110ba2 0x22fc25581770216 0x1edc68189c50232 0x233c1a884f51bb6)) (q (w 0xdc40ed8223044a 0x374c441848306da 0x8446fe82cd153e 0x37f41668a9f0b1a) (w 0xbec3fe42118ba2 0x23f2241c883059b 0xa24206862f0c3e 0x17444fa8630953f))) (q (q (w 0x14943464d038b9e 0x37944824dc98ba2 0x14b43464ddb9b92 0x38160e6870e9bfb) (w 0x23a2703c2d7059d 0x11e41624e098ca6 0x70a706cae31c17 0x6c2707c569065e)) (q (w 0x220c3fe8311026e 0x241412b82530ba2 0xb5c4b982ce9c23 0xa246f48df11c22) (w 0xa40e14e1190d6 0x384670888ce9c27 0xb5c5508e050475 0x220c16b82d30296)))))) (q (q (q (q (q (w 0x3806708886b1c02 0x4640a481610f6d 0x37fc4414e0585a6 0x3804031822f1c0a) (w 0x279a6ffc2891c22 0x9cc3694e018ba2 0x384609187fc9c0b 0x335a70ac0990745)) (q (w 0xf042c38e17996a 0x2dcc17345878422 0x1abc3924e1983ca 0xc4c16a4e1b86c6) (w 0xeec48f886a9c3b 0x38562508e149c3f 0x174422586930c61 0x4e454c46318b9e))) (q (q (w 0x274c6e84a9986c2 0x33e434684f51c43 0x241431888dd0ba2 0x37fc15582ad1bee) (w 0x1a1a6fbc253049a 0x1c3a6ffc5d119f2 0x2b6c50c4e2381ee 0x93412982ad0462)) (q (w 0x120c6fb8dff0c56 0x1b7437942319432 0x19c2315c1c30907 0xcc456dc66509b6) (w 0x1cd438987070663 0xb41e58c2b0856 0x17142b485670c3e 0x84447985590512)))) (q (q (q (w 0x194c43547138baa 0x2eb62e88bac9bef 0x2dce0f28b73057d 0x355e0f28e0d1aad) (w 0x24b24e2c3591389 0x8c46f14e0d89ea 0x3864705892c8463 0x80a6f1c1e505fa)) (q (w 0x32ea705c053044a 0xb2c1024cbb80c2 0x1a4c6ff4e259ad6 0x1be43b54dff855a) (w 0xaac60282029c4f 0x157457183511122 0x76c47983bb049a 0x94c10882311c16))) (q (q (w 0x21aa602c4451be6 0x38ae6028e299c12 0x15ba716c06106f5 0x233a717c2270436) (w 0x22b47148ae50b0e 0x76c10888f31c56 0x2a6c23345878462 0x29e418e84f50d2e)) (q (w 0x18f4321840d1c5e 0x2a342bd861d11d2 0x161c47e82ad0bd6 0xa242e78253049a) (w 0x23cc32b823103b6 0x19cc6f988bf0422 0x233c1ac88ac8b0f 0xb4254dc49d0962))))) (q (q (q (q (w 0xad444180ed1422 0xc5c17b82fd10d6 0x1edc10d82230512 0x38a42c38ae31536) (w 0x844479823103b6 0x37ae6f588ce9c57 0x85c03c88ad0932 0x161c14481db10a2)) (q (w 0x38a2715c2311c56 0x38ac3db8a9b15c6 0x23cc11881db0b0e 0x89c1d145878422) (w 0x301415782ad088e 0xd441298e0b049a 0x76c10888f315c6 0x346c1024c058462))) (q (q (w 0xd6446785251ad6 0xd4454d8c05115a 0x76c1298e2915c6 0x241410888f30462) (w 0x25cc6e44e2b8b0e 0x37cc32b82890976 0x38ae7158587120a 0x173c71783411c3d)) (q (w 0x18c41564e1f8462 0x94c1268e1f0556 0xaae7158587120a 0x93411385ab0559) (w 0x38ac155823104a6 0x9341138dfe8557 0x161c482823104a6 0x36c63498db08c63)))) (q (q (q (w 0x23f415780bf0e25 0xaac47486311b62 0x94c1268e2b06fe 0xaae46e8587120a) (w 0x14946e48e251591 0x22b47168359119e 0xf041298c0515c6 0x844479823103b6)) (q (w 0xaac46e8587120a 0x137c68142ab9c52 0xa2430f8a9f11fa 0x10341558df3117e) (w 0x161e2f786d2855f 0xe7c318c40d16a1 0x15ac18e8db7115a 0x37cc45f82531c16))) (q (q (w 0xaac57183510ab2 0x8444798df711d2 0x8c410d822703b6 0x1594157839e8e27) (w 0xd441298e0b063a 0x23cc6fb88e915c6 0x8c411381db0422 0xaac6f988bf1372)) (q (w 0x21ac3898df711d2 0x275a113c2310446 0x3b411388ad09be 0x23a46f988bf056a) (w 0x88c43582ab1bee 0x14d2113c2310436 0x1dac60485fb0cee 0x183c18b82730df2)))))))) (q (q (q (q (q (q (q (w 0x94c1268227055a 0x37cc45f82890b8a 0xaac5718a8d07ee 0x8444798df711d2) (w 0x2402108c23103b6 0x84643582110c9e 0x36ea113c64f10d5 0x8c62e8825704a6)) (q (w 0xaae0df85d516f5 0x1baa157c4ff1395 0x115423347138d56 0x2a7e19285669203) (w 0x1ff2602c6650da5 0x175c3694d038a0e 0x36c6192846a8baf 0x38041c68359119d))) (q (q (w 0xeec3c8844f00ea 0x113e456840d0782 0x233a6dbc06f1609 0x4740ae4dbb8912) (w 0x37fe0ed8a8c9be7 0x3742700c1c30ad5 0x387e29c8e0b89be 0xd7428ec02b0a39)) (q (w 0x18d42068e1e9c4b 0x23f410885cf0ba2 0x30fc63f856a9c53 0x171426f8325163e) (w 0x15645c28de71836 0x23f410385ad11d2 0x137c7124e2b90d6 0x1e429c89eb071e)))) (q (q (q (w 0x19943af8ba69c4b 0xc5c14586d30df2 0x14d427a868d05ee 0x103c2e285d11c16) (w 0x5840b18e250832 0x21442df80790aba 0xdfc2b88e291c56 0x89c29786990f6e)) (q (w 0x76c5e087fc9c17 0x16846e9858d1106 0xd444f54e258ba2 0x174431a858b081a) (w 0x2f72714c2110b9e 0x165c316c86b0c5a 0x389442880791c52 0x1edc47e8e0b11e6))) (q (q (w 0xd441ac8dba9c17 0x38444414dbb871a 0x4646dd88f31ba6 0x112c3c8807502c2) (w 0x18d420685410a92 0x150610885cf0ba2 0xe3c6ddc3251bcd 0x2c742fb8d829ba7)) (q (w 0x38462e282fd15d6 0xe242b5835518fd 0x22fc1928b0109b6 0x384444182d70caa) (w 0x17146e9806f00d2 0x21ac2ac8c1b040e 0x374e37081c29603 0xc94078856b0d56))))) (q (q (q (q (w 0x3645cb8655117e 0x23a42ac816102c6 0x33f46844e2590d6 0x1a41c28e11085e) (w 0x30ac60d806f00ea 0x33f64748e250ab2 0xc94712c4db178d 0x23a467e8b009c53)) (q (w 0x15042d085ad11e6 0x23743498905040e 0x3646c1454191fa 0x58c02683010052) (w 0x278c18b821902c2 0x112c4f587910526 0x33f603c85c5081a 0x852715c6a90eb1))) (q (q (w 0x37dc2df4e2f8aee 0x18d4113837f0ae2 0x2374482885119fa 0x174447e82110f6e) (w 0x1aac5db45bf8b9e 0x12c1948a8e9bef 0x1e44f5838f1682 0x2edc4f14e3181b2)) (q (w 0x165439181db1c67 0x17142e8847506ce 0x233a71ac35111e6 0xfb471a8a0f08f2) (w 0x27c2507c5c50096 0x21ac7188a0f1b76 0x23a4331816102c6 0x33f431a88f30b2e)))) (q (q (q (w 0x173c2e888fd0422 0x2d842174a0f80f2 0x21442df8a0e96c3 0x237434989050a82) (w 0x15063db88fd1c16 0x11142dfce1f11b9 0x16dc31a840d141f 0x22b410885cf0ba2)) (q (w 0x14d427b8dd69b77 0x18b40398b6309b2 0x23a42ac8b7d170a 0x387c20686350b56) (w 0x8442e785c50ba2 0x14da316c8ad11fa 0x18d4467840d123a 0x18b4479859f172a))) (q (q (w 0x173c2e8852f0d32 0x214445682270422 0x85a316c8fd1b76 0x17143558b03176e) (w 0x58c5cb80d9170e 0x1c3a34cc55902c2 0x365c60181a71686 0x379448a84f50fb6)) (q (w 0x1cc3c882110932 0x19c0368e111106 0x1edc47988510d32 0x57a34cc7b71bd6) (w 0x15aa5c3c11f01de 0x2b8a6ebc1c1065e 0x23726f2c1e706c2 0x16ac2cf88e90d32)))))) (q (q (q (q (q (w 0x11143498635120a 0x22b46dd862d11ba 0x8442e785d10a82 0x22b22a0c7b711fa) (w 0x174431b840d141e 0xc5a316c2110b9e 0x1e444828293175a 0x174431b844b19fa)) (q (w 0x1a6631682110b9e 0x136427083f50e55 0x1a6446e85390a6e 0x12c06c802b13f2) (w 0x1e41c7816102c6 0x10342e2862d13d6 0x8442e785d10c6e 0x113c58089048c5b))) (q (q (w 0x16dc456840d0896 0x16b447485a111e6 0x18cc31b862d10a2 0x23f42e785d10422) (w 0x150431b840d0b7e 0x23f410885cf0ba2 0xf4429c444f8f6e 0x15aa2a0c419071e)) (q (w 0x1a8c37e45bf8052 0x18b614d806f00d2 0x11ea34cc6f10c91 0x1c0237ec3ed159e) (w 0x113c4288701852a 0x2b3e1378dd4941f 0xe3a580c4e30ce1 0x111c2a74bad80f2)))) (q (q (q (w 0x1bcc0f189f899fb 0x375614a861e9b77 0x24646f5c1250ff9 0x6c422e89f89c17) (w 0x49403680670de6 0x17443fe82ff13d2 0x233a708c2f70b8a 0x384617b8e111b92)) (q (w 0x241270fc1e511e5 0x21443db8a0f1c22 0x214414a831711ba 0x13043384e11889e) (w 0x1a743434e318cca 0x283c482860f0ba2 0x113c1138e110a5e 0x13645834a0f85ee))) (q (q (w 0x1aba708c5350a6e 0xc5a71ac11f0252 0x7941624a0f941e 0x214414a8a0e9c6f) (w 0xbdc6ed4a0f889e 0x38e616b82d09bb7 0x11c22e8023151d 0x494240847d02ba)) (q (w 0x1edc70587fd13d2 0x233c6ed88dc9c17 0x263c1bd4ddb9c16 0x365c0a584991ac2) (w 0xb5c4898aa10e1e 0x2414292886b0fb6 0x237450783c1122a 0x38ee6ed8e0b119e))))) (q (q (q (q (w 0x38f62ac8325169d 0x245448283111b91 0x233c46e825704a6 0x376e6ed8e3b1c16) (w 0x2f9a705c04d1b19 0x14b61e283c10a5a 0x14e26edce211bb5 0xa3c36944dd89ba)) (q (w 0x11c0228dd89c43 0x380c4794dd98256 0x38ee02686ae9c07 0x376c71885d51c11) (w 0x70c2b64e3f889e 0xecc23286e31c83 0x1714331850f0ce2 0x3c46ed8a0f040e))) (q (q (w 0x390e22785d50f6e 0xbdc2888e21062d 0x390c482868d0ffa 0x376c27a85c50ba2) (w 0x194c4748b111c7e 0x572721c44f10d6 0x1edc4678e431bd6 0xf3430c47b79ba2)) (q (w 0x23ca6f5c5d90ce2 0xc0c1678dc703f6 0x94c16b87fd0626 0x19cc2278a0f04ae) (w 0x184c58086d2941f 0x171471f8317051e 0x19ec2f88dd1089e 0x113c5078883059a)))) (q (q (q (w 0x175430c4a0f8cc6 0x23a41f783f91603 0x1be43a786530a2e 0x171418b8e3f051e) (w 0xbdc23a844f1bb6 0x283c48287b71b92 0x376a28bc86b11ba 0x1a123dbc5171a06)) (q (w 0x17443db89050d3a 0x14bc6ed84f50c1e 0x113e113844f0a2e 0x24c228bc3010ded) (w 0xc4c16847b7954a 0x3822507c8cf0292 0x283a552c1db15c6 0x95c12982d91be2))) (q (q (w 0x3532507c673089e 0x27bc52e4d0388aa 0x37c4467844f093a 0x36ea6e8ca0f1106) (w 0x9c416082b10b8a 0x8417e8119058a 0x113c0a381430e1e 0x214417188389bb7)) (q (w 0x50c6f0870f1bb6 0xbf433d8dd1028e 0x12743318a0f1106 0x1c3e2278df1119e) (w 0x1c3c41cc1a50fb5 0x36fc227470f889e 0x36fe0198472941f 0x1c3e46e870f10d5))))))) (q (q (q (q (q (q (w 0x37461ca83930add 0x2b162278ac51bcd 0x113c1a88a9b1c05 0x1a4c22585849537) (w 0xa5414988fd0f22 0x18c02982170406 0x76c10885cf04a6 0x14fc5f3405390a2)) (q (w 0x2a94479453f8a96 0x5c40298a9b131e 0x152e22782d905a6 0xde447982cb1501) (w 0x4640a28ac10362 0x934507853f0a96 0xf0412b88310ba2 0x12c44568475120a))) (q (q (w 0x113c25388bf08aa 0x23cc71e8e088a7f 0x152e47e88bf115a 0x94c2e8853d1819) (w 0x18da29ec23104ae 0xe3c47e840d0d26 0x194c4748325111e 0x174403180970f22)) (q (w 0x161622782110b9e 0x14f6482853f0a79 0x113c0bb805305a5 0x2d3c04988328a7f) (w 0x23f42a585bd0ab2 0x1a142ca869311e6 0x6c427a83510596 0x174423089190b12)))) (q (q (q (w 0x194c47481191bd2 0x283c16c853f1b8a 0x6c66f3844f044e 0x76c4798ae51159) (w 0x5dc169898f013a 0x24446e2453f889e 0x6c432988e90a7e 0x6c6507844f05b2)) (q (w 0x23cc54083950b19 0x2643c882931b96 0x95c41885d1049a 0x2a021cac063089e) (w 0x8c4349854b1b6a 0xf0412b8831049a 0xe54029846108ea 0x14e428888300a6))) (q (q (w 0x113c029883902e5 0x113a029c1b1141e 0x14c6f342319072 0xb142ca8e1e80a7) (w 0x174434682f704fe 0x13d41a8811910a2 0x1c3c48289190b12 0x220c0298de70232)) (q (w 0x1c3c482853d0362 0x16146f3405391ba 0xb8c0bd8819115a 0x14f4507823100a6) (w 0x1c3c48288dd089e 0x1274534405390d6 0xc44292844f0363 0x233c6e4825704a6))))) (q (q (q (q (w 0x2374387890500a6 0x8c6380890480a7 0x36120dbc1b700a5 0x26b45c289890516) (w 0x23a42ac85c50606 0x18d42cf88f30b56 0x84402984ff036e 0x1ff447e85cf0ba2)) (q (w 0x24a4182427f90a2 0x26b463b89890516 0x14c27f85c50606 0x241413f88ad0ffa) (w 0x220a118c8510462 0x6dc31a427f9bde 0x2d6c5c28d84836f 0x26844d689890c7a))) (q (q (w 0x14c27f85c50606 0x2b144c788f30ffa 0x113c11882e3120a 0x2072118c90504fe) (w 0x18f42bd427f820a 0x17442db81b6872b 0x21aa0dbc2110b9e 0x7946a542118462)) (q (w 0x174417b8dfc8463 0x84423a83c50782 0x1b4a1e0c0530a5e 0x24a414583c589b2) (w 0x31dc1f683170a6a 0x17146f487fd08f6 0x21444358053123a 0x6dc45643c18782)))) (q (q (q (w 0x1a7457a88f3121a 0x14b448e82271bd2 0x14bc108867308ea 0x6de43583c100a6) (w 0x216a108c1e31aa1 0x1404113c1371272 0x14b62708be48783 0x220c02983c10ff9)) (q (w 0x7b454c41b7836e 0x9bc139857a8a7b 0x152e2508ca48a7f 0xc9447e859711d1) (w 0x16341a8838b13a2 0x76c0f288f30b2a 0x22fa2c2c0530ba2 0x1716029865513a6))) (q (q (w 0x76c0f28b1711e5 0x171443545cf8ba2 0x113c16e8aa08b8b 0x304c20a86d28e03) (w 0x20c6193846c8e1f 0x122a419c4a119ed 0x171427a844f0942 0x23a241cc1b7119e)) (q (w 0x20e44568653140a 0x20e6029844f05b2 0xdb4322857f11e5 0x173c24482bf06a2) (w 0x6dc467844f0942 0x253a2e7c5c509ea 0x141c6ee48dd864a 0x94c2e887fd0622)))))) (q (q (q (q (q (w 0x171427a805304ae 0x11640358d5084a7 0xc944f989d70716 0x194c24788e906a2) (w 0x6dc467844f02b2 0x95e43585c509ea 0x1c40e085850429 0x21ac329825711d2)) (q (w 0x137c16685cf115a 0x214443588391106 0x40c711425780a6 0x125c24542cd889e) (w 0x95c2e7c8bf0b0b 0x13d40db88cf089e 0x1c0416642578b8a 0x64c2128964859b))) (q (q (w 0x24404b80b30f22 0x113c1dd824d02e2 0x10945a840b380a6 0x14c22781a30f22) (w 0xb342a588ad0166 0x6dc467844f05ba 0x173c3ed825304ae 0x13d40db88cf089e)) (q (w 0x52412940538b8a 0x113c0db88cf00a6 0x2ce1fb861c80a7 0x1a8c38e8d1f06ca) (w 0x246423d811f0252 0x4a40af41b788aa 0x13410b424d80ce 0x95e1b2804704a7)))) (q (q (q (w 0xecc38e8e3508fe 0xfb405942cd8e0e 0xfe41f7861c8777 0x152e64882cd089f) (w 0x17160db89150f79 0x1ef457585f31af5 0x1714648844f059a 0x1154234846b07a2)) (q (w 0x368a166c295161e 0x246423d85c58096 0x2db46bd45cf88aa 0x2c3c18086770c3a) (w 0x95c06c85888ba3 0x1cac365871f01e6 0x152c0db47018766 0x1154234846b07a2))) (q (q (w 0x17cc59141b7961e 0x38c3338d710c92 0x1c9435187070dda 0x152e02582570e3a) (w 0x2c3c2a586fd0165 0x4bc3cd40b388f6 0x95c38e86a30a97 0x246423d83bb0096)) (q (w 0x1154235832f036e 0x1ef42e882cc8777 0x11ac14a832f036e 0x304c2fe42cd88aa) (w 0x10ac16686730a36 0x1da42ea861b0c3e 0x1c2439387330e92 0xeec648844f0e0a))))) (q (q (q (q (w 0x11a41e88295161e 0x11fa166c45508d6 0x9bc37b43bb87ea 0x4a418b82170d56) (w 0x71410945d182b6 0x1c261b0847e8dfb 0x2f1a3c8ce350d5e 0x1c641d983330982)) (q (w 0x85c02185888fb7 0x159a0f3c1e706c2 0x1cac195846707aa 0x246423f83f5098e) (w 0x3bc07884550ba2 0x27e438186490b9a 0x3c422a87910d56 0x79e2ac81e701de))) (q (q (w 0x1ff61958b9108cd 0x173437ac6f50c91 0x3bc0788df69073 0x3c422a800b1072) (w 0x3794428c55901de 0x3bc0788d8290d7 0x19142fd857a9107 0x1dac16282c305fa)) (q (w 0x22b6095879103ca 0x17245b8820b1519 0x26c41af8b82917f 0x1c0c32485cd0766) (w 0x233e22a87910d56 0x2a32474c1e10da5 0x2dc447448f3952e 0x1c1a479c8f30416)))) (q (q (q (w 0x23cc28d8745117e 0x2e1c48c847f07ea 0x115426d88cf023e 0xf446ce8de50ab2) (w 0x1154235832f08d2 0x233e1fb8c06917f 0x22fe6ce88bf0ff1 0xe841cf84450971)) (q (w 0x23f6336864891e7 0x4a42b186ab0e06 0x11545c3815f0432 0x9bc1094905865e) (w 0x19242e585630dee 0x1aac18b87030cda 0x23cc1a8847f023e 0x167c482806300ce))) (q (q (w 0x56423a84610cae 0x11ac197831d08d2 0x6dc3ff490588aa 0xcbc1928d9d120a) (w 0x6de2b8845508d6 0xd4423f811f1b05 0x19c10788f316e2 0x195c2cf816300c6)) (q (w 0xc740ac847508c2 0xa2c22a846b065e 0x22fc0db82950ffe 0x36743f741b79b3a) (w 0x6dc22a846b064a 0x22fe26f8468836f 0x1f9a0dbc2ef036d 0x79c0dbc1b71b3a)))))))))) (w 0x94a435c1b710d6 0x38d4357847f00ce 0x11fc1fa825684a7 0x482c4551232))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,38387305887874955239481399),(4,828762948092764295),(5,220453289377796),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,85771705958532),(24,7969822190145161576581),(28,574473094970082794893888102536),(41,235),(44,13825794191),(46,7969822193993922060423),(89,778592300716800210342934762271976431853458508117738446852),(114,22541666254865),(128,117110136283270),(134,10268876884),(138,69825297047574),(139,954862087519248519),(159,131404458352762),(169,117659959230615),(170,968375087236669593),(193,999920078253432979),(203,7181475908),(206,423372451913834515),(216,1013431976378949785),(217,1116994424628510761),(218,53332488560657),(219,415984426932565277688419524628),(220,490936345016475718),(225,160531382312964),(226,160535408844804),(234,8707908163811694452869),(235,564567155623429272985993978004),(236,1026919682631049348),(243,2089338279361330466813582587928597),(247,10846928735012546469894),(248,10847144907794660253702),(249,10847144912193109417990),(256,819750800968704134),(257,1035923583082487942),(258,1035927981531652230),(264,16624242828368776351858692),(275,51682885427231),(276,1148554810150944999),(280,463918594066292755),(288,824258248953856148),(290,26911522862),(294,391835709247488007),(297,1012661249297499906464179961860),(299,98531217785703672605704233),(309,463901001477644326),(316,69826371133527),(319,41210611658986026595257867047414210710),(322,131403989049519),(341,90717293437029),(343,572019281593294921),(345,224853752176658),(348,2576168107259961646738215520362500),(350,2324537477657939615752),(355,1121527164670107745),(358,25257624084768911157259807704696037396),(365,136901613240344),(371,69822679760934),(375,53332153114644),(386,32040113293506474567868462),(396,887298196832829572),(397,896305396087570564),(408,97926976295376985558392836),(420,954875284611965060),(421,1026932878649892996),(422,1026937276696404100),(423,1026937276964839556),(442,8191327264457945718919),(444,963883583378350214),(445,1035941177416278150),(446,1035945575865442438),(458,67627347927078),(473,1837526928123871308),(475,923326993851793540),(477,427889798859579414),(478,932334193106534532),(480,53332152868895),(481,986377388634980484),(482,3911146643922805686318),(483,119860593524899),(490,1837528577726980174),(493,9445818464106941358256),(495,586853704731496090487578239174),(551,62128782958640),(559,5704917069),(577,19663765550),(596,977380083239649352),(622,53332018856013),(626,32040076413534074370113612),(651,222109872504895),(654,378340303393955846),(662,6510190609),(670,56630687752199),(671,56631426015279),(672,53331481927688),(677,684594973726924819),(685,213861857525859),(702,436889300592959505),(705,1076488417469587590),(706,999917329071677590),(707,34156250058735829096448076),(708,47834460635158),(713,1085494517078286505),(735,454917442997755909),(736,614090803816425121863823589542),(738,319768769226514436),(743,3468379745755831902212),(744,2150150834062535302098471841054724),(747,34156176271758434746613806),(750,1639371844329701452),(754,131957301805228),(755,130307430383788),(764,13503521126143398363182),(765,13503584177088541343790),(766,13503584176538181550126),(773,1080995317645164718),(774,1144046262788145326),(789,477406851953369092),(790,2271810629665761323893946283327497),(792,14026547285),(820,32946955245681382145564691),(844,14647264287561496313874),(847,213856219611140),(848,70126220897290830721892486),(849,216055242866692),(850,33853944816854227697123404),(851,3800308532600386084889),(852,26106216494),(853,222652312633348),(854,3318039),(855,224851335888900),(856,59380406575172),(859,3252489),(860,3318025),(861,3350793),(862,3318029),(863,3186959),(864,3318031),(866,3252501),(868,3318037),(869,3350805),(871,3252503),(873,477431043759636526),(874,3350807),(875,3318043),(877,3219749),(878,3252517),(879,3285285),(881,3350821),(883,3252519),(884,3285287),(886,3350823),(887,26374651950),(888,218256682410002),(889,26575978542),(890,14757944752003753623570),(891,27112849454),(892,27448393774),(894,10773348925400146034692),(896,9683585807838466065069596074077593027167293448196),(897,222104973107218),(898,1751958535203831884),(899,1769972933713313868),(900,463918595878076423),(903,32040113293506474567524369),(905,162179173105668),(906,3252549),(907,3318085),(909,56631425687559),(911,3252551),(912,3285319),(913,3318087),(915,1824016129241759820),(916,218259904036963),(917,1783483732595425356),(918,224307217989731),(919,222108194734179),(920,12147581012),(924,579421832775745762476176982148),(925,3318097),(927,72846082459332233862955144),(928,572024230469533775),(929,3318111),(933,6752269527285920596103),(934,80273342496875),(936,756685010740740136),(937,1026900988382969956),(938,900800198816596040),(939,954843394345042004),(944,1143994578694602878),(947,1080944183911415920),(950,963850593599782998),(951,819735405523927094),(952,1035908187637710950),(956,131399223705680),(957,657604719426961424),(961,8892371098750474723463),(968,123616465476733266517180420),(974,70124486732196270763475077),(979,684627416702812184),(987,4685981961960171290686),(992,628948502250182907256033116336),(997,1008886589873487968),(1005,8275485591804860788177345702330372),(1009,109411541114962),(1014,80273342496798),(1022,454917444139106381),(1026,140204444623079),(1028,1040457420286271559),(1030,77380144799410671112683673),(1031,98965845491844),(1032,1117012568181407864),(1033,7268841412844082880644),(1034,72846340934452039239540872),(1036,68009493773195773224362132),(1038,41210611658986026595257867047145750676),(1040,65289410611503914898604180),(1042,9445746396616225054880),(1044,572011034853392434),(1046,77380144799410671918325920),(1048,414377899861377029),(1049,64987179224159200287596694),(1052,14757877198009343066130),(1056,9150409303414520447096),(1064,17115859184528019184141372159938437126),(1069,47832447205407),(1077,3407744426036554182489154831851545),(1081,9408893443614701092999),(1089,3911092574885196767238),(1093,4706083584322330999130647692378244),(1094,508962288129409041),(1095,62129185562641),(1096,72846082639502610793832584),(1097,1035937877538299975),(1098,14647138180724011745284),(1099,14942340133497879494687),(1100,1080990366486749295),(1101,9371972920119111884869),(1102,1116972980930379896),(1103,139650191056927),(1110,152463615955798843683676421415329069154308),(1119,53332018872340),(1127,69825297244231),(1134,454910297179234340),(1140,32040334654433709814784039),(1145,41210956504515735694680840013048119432),(1150,53882311557170),(1152,50583374045252),(1154,807167736432584426657612636182),(1158,463922444504809545),(1159,828761848849604741),(1161,828761848581169285),(1162,8523595838),(1163,69825297047583),(1164,51682885672982),(1165,59379802611780),(1167,112163407962244),(1168,436896997308620825),(1169,1148536666665377990),(1170,463909248217432086),(1171,69825498374175),(1172,6510329933),(1173,923346236043640980),(1174,572008833883758630),(1175,47832447000596),(1176,572024230469492798),(1177,40133852315665),(1178,572017629976780822),(1179,8560329690579020873862),(1180,51682885394454),(1181,68010194893611054185111712),(1182,50583374045204),(1183,572004987136565279),(1184,1013428127551529110),(1185,60480052568134),(1186,977365239832772680),(1187,977380085454241864),(1188,1580821749363753036),(1189,101715094208552),(1190,9445854480807251869865),(1192,1044962120432017577),(1193,8560329699926144901289),(1194,1040449724912705683),(1195,9371923354684687646792),(1196,977365238221963294),(1197,9408852905719019782279),(1198,69827176415287),(1199,16321605477540953080250372),(1200,1121528813467541688),(1201,977380085454536776),(1203,977366891314806856),(1204,828762948092739719),(1205,83017289097254),(1206,7933005284632488460420),(1207,828761848849703060),(1208,972895730502123655),(1209,1564720),(1210,963872035351216168),(1211,101715093667880),(1212,8560262140434176327816),(1213,631422266450292380783674204296),(1214,977365239832690760),(1215,8781695141206178586793),(1216,9408893424920318804130),(1217,725165861937872926),(1218,7416419872882348327024),(1219,47834460618772),(1220,69825498669118),(1221,9445746396066468855963),(1222,77380144857964063808397509),(1223,1040432681274646678),(1224,72846340749789059542712456),(1225,77380144799411771630887057),(1226,689133764974657566),(1227,101166009729078),(1228,9371635123209427206198),(1229,65289410570967669760229521),(1230,7583809577),(1231,69826572116009),(1232,69827176357919),(1233,65289410679057909577621637),(1234,116553870204983),(1235,69825498677335),(1236,277332120402588647808677019694),(1237,1026919679275180124),(1238,8523218975),(1239,684594975807307799),(1241,32039928803548287077597190),(1242,310770916827136005),(1243,262473514794756239832910438404),(1244,6789217026189516513348),(1245,8523276336),(1246,495452588020785190),(1247,486444291267928132),(1248,454910296977907782),(1249,12080635952),(1250,463922444504834121),(1251,123151745278007),(1252,8523710556),(1253,62128917299273),(1254,14966071388),(1255,1153061708312092757),(1257,6510329941),(1258,14966071381),(1259,454914145604149268),(1260,1080989267109191734),(1261,62128917282889),(1262,59380406312996),(1263,633898146676450631113330262220),(1264,4169401049959085973529),(1265,328789163828887577),(1266,16711581780),(1267,1153061708313141463),(1268,47830836387848),(1269,360328107062009881),(1270,10133643272),(1271,118761685434463),(1272,328801260268757017),(1273,454914145604223049),(1274,14026547292),(1275,16711581796),(1276,218254266122244),(1277,633898146676450631113330000044),(1278,40134926082068),(1279,98964570120287),(1280,98964570120284),(1281,454910296508121096),(1282,6789217026189516513353),(1283,1080989268317151304),(1284,22541666271249),(1285,1026930678283542597),(1286,105015575691437),(1288,10133643284),(1289,8412616117598292582454),(1290,67076383940677),(1291,15053047628335000698926),(1292,1450046),(1293,508960089106333764),(1294,59379802611732),(1295,7248511027),(1296,67627213692996),(1297,1080962873125732425),(1298,117658684162199),(1299,122060287959063),(1300,98959737692183),(1301,515045322516465967765447049350),(1302,8117288054694178070661),(1303,436895898602676292),(1304,391858252256043033),(1305,810701265079681049),(1306,98962556837975),(1307,9999425558),(1308,30238247550983),(1309,47832447107103),(1310,69826572001311),(1311,819702964561322007),(1312,9194119190),(1313,391851654179504150),(1314,47833453846550),(1315,391851654179504153),(1316,1157562006184059030),(1317,14966071376),(1318,62870636653085369849487502),(1319,7674552683927042113669),(1320,72845455238512379174199438),(1321,139646432895024),(1322,69825498677279),(1323,69825498619935),(1324,60480052420678),(1325,67077793423452),(1326,8523595831),(1327,8523595807),(1328,1143983580423577623),(1329,311992929939422362203222278174),(1330,8301940153461960220805),(1331,9408924968811891458255),(1332,999917878961954969),(1333,1148548761762783399),(1334,125351909761054),(1335,98964570120277),(1336,391859901523484697),(1337,572024230469419055),(1338,69825498636343),(1339,495452589698629654),(1340,572024230469492830),(1341,69824827088921),(1342,117657945956485),(1343,8117346603139205333137),(1345,1013430327178879174),(1346,972895730301067411),(1347,9150553435095270719608),(1348,136895506604054),(1349,810727105347854409),(1350,60480052568102),(1351,378313914779222020),(1352,109413756493959),(1353,101167217672229),(1354,1144046262788087982),(1355,572018182484344908),(1358,69521204589656107308613785),(1359,486444291670581321),(1360,968375087236718727),(1361,69824827285535),(1363,8412525993378942885908),(1364,9445881511752878506183),(1365,77380144799408473029337248),(1366,140754602934383),(1367,62129185521700),(1368,101167350997015),(1369,9187564043226247266488),(1370,828761848245624985),(1371,508946894630821896),(1372,508946894631018513),(1373,463922444504735766),(1374,1013431976379195542),(1375,7583809553),(1376,463918595878494230),(1377,127558852092039),(1379,8302021240249378193558),(1380,9408852906269715513494),(1381,1040432681274491015),(1382,1080963973643952151),(1383,2324505951910792208401),(1384,824258249356419222),(1385,1148541614534877334),(1386,117659959222405),(1387,140202631618623),(1388,131951059410985),(1389,7248502869),(1390,508966136420106257),(1391,77077654905422054251839638),(1392,72846082459336082153635976),(1393,56631627399206),(1394,463926292795432998),(1395,8523538463),(1396,9187518998432538239112),(1397,8523726910),(1398,140754602934335),(1399,69824827342879),(1400,824257698124193924),(1401,1071984270166646953),(1402,1148550411634270377),(1403,14315051745353585434628),(1404,59380406648868),(1405,32039670540121858879045636),(1406,62128917225545),(1407,62128917282893),(1408,62129789771856),(1409,3911173636930649866244),(1410,1787959290313760772),(1411,15053052129185513554001),(1412,64079746868077093224218708),(1413,495452590638030889),(1414,53332488708127),(1415,7584178224),(1416,6778691661),(1417,108312969494662),(1418,876636),(1420,9408924972660920205478),(1421,34088551628819),(1422,34088551653395),(1423,53332421550148),(1424,69825498669141),(1426,53332421550111),(1427,46731324760083),(1428,45633893752854),(1429,30238650343444),(1430,4501496501875354673202),(1431,136347495424055),(1432,62128917225549),(1433,56631627227183),(1434,463926291654434857),(1435,117653515984944),(1436,1148536666665377993),(1437,572019281996062790),(1438,62870636594536924620849285),(1439,69822679752751),(1440,3726625152843020312601),(1441,62871559003799854209179781),(1442,1787975784061984793),(1443,9408924972660719100111),(1444,508966137896763471),(1445,40134926082070),(1446,76774722469722402436710526),(1447,62129185767492),(1448,6510256208),(1449,247613700224152169088502906886),(1450,508962289740324900),(1451,216198623388565511),(1452,69827176046639),(1453,69825296998447),(1454,9445818460806795624557),(1455,486444287844851717),(1456,277330608876325199904686833680),(1457,277330608654923736974124187664),(1458,1040453574210543817),(1459,9408956497308086419646),(1460,999917329072070806),(1461,1153061708514517214),(1462,55531042119757),(1463,30239321432071),(1464,7181475876),(1465,463909248687333417),(1466,30239858483222),(1467,46731995848709),(1468,549495786166698034),(1469,59380540940324),(1470,6778658893),(1471,9150490359409638965264),(1472,262473817100029646078455365636),(1474,56631426293839),(1476,77380661380308928101482672),(1477,59380540940356),(1478,1071984270166909129),(1479,8523702366),(1481,1085498367583903945),(1482,1148550411634532553),(1483,56631627014151),(1484,454889953395154949),(1485,69827176439887),(1486,436892599463755784),(1487,55531578884132),(1488,1153061708514443471),(1489,184668476852469765),(1490,1026937276494618756),(1491,13429779186394455572556),(1492,972895727079120967),(1493,90716957876292),(1494,360328106927792153),(1495,74960817064825511073480744),(1496,572024229395554366),(1497,3221610527),(1498,1148550411701772454),(1499,222108462751785),(1500,8523218991),(1501,981902380337037398),(1502,14757962747158930505758),(1503,1148550411701772486),(1504,30239120154649),(1505,972895730502393991),(1506,77380661348778229930229922),(1507,50583642480708),(1508,454903699236519941),(1509,56631627382820),(1510,463901000940683272),(1511,463926292258414633),(1512,1040453574143418569),(1513,15052930516600733884422),(1514,999917878961037335),(1515,70126220906306276918108296),(1516,72846304000439192561197192),(1517,6510313551),(1518,8412530502476195242009),(1519,1148554810352263390),(1520,62129185620016),(1521,8855446076609772716231),(1524,122060219670551),(1525,508962289740324932),(1526,15053052129185513570394),(1527,70125667467949770584162437),(1528,8560262140434175893637),(1529,7248511067),(1530,8523395679932774949014),(1531,574473094970082794893887996036),(1532,8560262142083443769477),(1533,574473094970082798742581878982),(1534,3691380767),(1535,9445881515601102094542),(1536,7969916788280344584325),(1537,8191327264457543311495),(1538,554001033517957166),(1539,8523726942),(1540,15053020599040051159118),(1541,8117490718327281189009),(1543,53331616145476),(1544,8412548563055132721192),(1545,3154370577),(1546,56631627333679),(1547,463924644064911433),(1548,55531914502212),(1549,55531914502217),(1550,218255742771204),(1551,30239925461017),(1552,1116958681976848409),(1553,12027664488512367419431),(1554,2990405),(1555,33853944789819434585333764),(1556,56628540227631),(1557,56631426162767),(1558,109406776270916),(1559,906210194052750820848292970534),(1560,8560118005452541853745),(1561,14462814868921438027822),(1562,1153061708313141455),(1563,77077913394052657503928489),(1564,53331683303455),(1565,1148538315999994054),(1566,1148550411634417862),(1567,454914145603756037),(1568,122608969900183),(1569,53332622778385),(1570,77379554490087314904653984),(1571,69826572509278),(1572,1035950524204638342),(1573,62129789771824),(1574,65289410679069454651039877),(1575,6789217026189180969033),(1576,77380661344274631443931270),(1577,1044961020786016365),(1578,77380144830940816776732848),(1579,7969822202789545279623),(1580,65288783476248604302254213),(1581,972895730301067417),(1582,9408961006405808750776),(1583,508966138030718993),(1584,53332488675359),(1585,62128917282833),(1586,8486475169636828758150),(1587,508963389319012425),(1588,572019281996005438),(1589,18777495625973131563187436888925708319),(1590,423386199433338911),(1591,7969822190145161560199),(1592,8560194581487600410695),(1593,30225949719762040749342724),(1594,436899747228942367),(1595,53332153073695),(1596,83722024154955344087973961),(1597,2150168177918503742550628840448004),(1598,62129320009796),(1599,32039854985043495910416388),(1600,75264192600710592740270276),(1601,454917444139032612),(1602,77380144848956865694474416),(1603,486444290798026772),(1604,6510305367),(1605,262474420455999671844724588548),(1606,77380144799411771631280288),(1607,77380144799411771564171424),(1608,52232909922324),(1609,1153061707843379407),(1610,69825565704242),(1611,30238650343432),(1612,4161085457),(1613,77380144799411771899830473),(1614,77077913344508114605703313),(1615,1031423831812808852),(1616,8117490718327281188997),(1617,9445881516150522241214),(1618,65289410679062857111486612),(1619,66498889792906709446082693),(1620,77379554490087314904318097),(1621,1148548761762881691),(1622,26576019502),(1623,131398552535110),(1624,1153061707239088283),(1625,69827176546359),(1626,122060287959175),(1627,62126098292767),(1628,67626743906372),(1629,118761685573767),(1630,77379554490089514531528857),(1631,68010268698602297154412704),(1632,30239321481233),(1633,968373436022988947),(1634,77380661308244735987212496),(1635,62126098210833),(1636,1148541614803345562),(1637,62129789542417),(1638,62129789599785),(1639,119989060571853808136765446),(1640,65288783476248604570755222),(1641,9150634525732254580777),(1642,77380661380308926557970608),(1643,69521425955105635424600198),(1644,53332018872388),(1645,91812442480648),(1646,824241197932486664),(1647,72846340934460285912645768),(1648,70126220762173494038659208),(1649,65289410679057909309161607),(1650,65289410679070554162667655),(1651,68010047175511386971357332),(1652,896271856888840265),(1653,100616455241776),(1654,1148550411634614494),(1655,13503584177088541343783),(1656,14831853662),(1657,70125667467947571225632921),(1658,101167351906367),(1659,65289410679062857581273238),(1660,1564849),(1661,1148541614467260566),(1662,68010268698602296885641361),(1663,89162411699641512257749008),(1664,69822882502617717389164677),(1665,67076048461901),(1666,981901280825409620),(1667,591805464962424588981524570308),(1668,88859848212345678522023942),(1669,9445854480807251861673),(1670,981897982155882520),(1671,8634089656273023344775),(1672,423386197889835030),(1673,423386197889835033),(1674,423386199433142297),(1675,41210611658986026705897795244264685713),(1676,8560068465856640852101),(1677,8302034750497363517593),(1678,1040457421293019305),(1680,463918596079820822),(1681,529895767690485499058088771735),(1682,1040435979876753577),(1683,391853302507364377),(1684,454914145738465353),(1685,47833453633555),(1686,463918595274121235),(1687,42540326499454122751438858546780045464),(1688,495452590436966473),(1689,495452590638293065),(1690,391843405828882440),(1691,77380144799411771899814089),(1692,77380661380305078736593041),(1693,10846928735012546469897),(1694,423386199231766547),(1695,70124486763719268796407943),(1696,9371914347487110922366),(1697,311992929976338370547801489438),(1698,628911624662493794067850821662),(1699,508962288800735305),(1700,17614299395585093018868973558772580356),(1701,47832447107091),(1702,67075914219597),(1703,13503584176538181550119),(1704,108097937136992260),(1705,391859902127611912),(1706,65289927187903518518485139),(1707,31133566489226846711128089),(1708,139652338819167),(1709,508960090045882399),(1710,981897982155816976),(1711,391843405694672900),(1712,1148541614467629206),(1713,77380144799411770892746909),(1714,62127776063527),(1715,77380661308244735383117984),(1716,688320656035437137980463185938),(1717,999917878961823879),(1718,67103352950413652806238343),(1719,8523409192380991725769),(1720,69826371084375),(1721,409875400349704217),(1722,30830486416546749686530052),(1723,252566065287092007151639715865),(1724,557140121031340012155456602132),(1725,4685950428515368796206),(1726,267427088746545632187410620462),(1727,6715376035289136283664),(1728,1071983720276877513),(1729,477406850476720132),(1731,7896107245602079424593),(1732,1071983720276615337),(1733,21762140573662811898560516),(1734,3910952963297755062278),(1735,508967237542551600),(1736,1008926177124515936),(1737,32039854985043494433767428),(1738,495452587550883862),(1739,999917878961954963),(1740,8744747577974843482260),(1741,572004986935435337),(1742,47830836387860),(1743,1044962121572753543),(1744,64987179116064012466552977),(1745,108099036849946628),(1746,14610298741271156154444),(1747,13503521126143398363185),(1748,77077802704576066511798434),(1749,2150158272886700121074966288449540),(1750,990909029500002437),(1751,1071983718196240553),(1752,454910297112125460),(1753,130857387474983),(1755,14647043587536429703177),(1756,1085498367584018598),(1757,32038563568823906645196804),(1758,262474119257666047147497807878),(1759,8117540287059636330629),(1760,968375087236694169),(1761,7969822190145161552008),(1763,69826572509246),(1765,463901001410486280),(1766,3911137636723550945326),(1767,104465954168871),(1768,8707894637619850805385),(1769,222104033468420),(1770,62129655382057),(1771,454917444138770437),(1772,391843405828792327),(1775,423386199232012307),(1777,572013783363805225),(1778,463926292795170823),(1781,67077793497165),(1782,4381493223491685054086858595696774),(1785,30238247649299),(1786,391851654649405465),(1788,19797983278),(1789,3911169136079868846086),(1791,91816603738213),(1792,10773353456489376055300),(1794,4095654615407280095295),(1795,855784546662424742),(1797,3911029528889869533223),(1798,1004372540053184550),(1799,88255569783505295155699752),(1800,1837530777488466014),(1801,160531382312981),(1802,70125630574459423940616337),(1803,8486502191785355886792),(1804,572013782222954537),(1805,25994783138088232987705348),(1806,9371783759592135377046),(1808,4169441591702118301745),(1810,6107603012),(1811,24629821486),(1812,55531444805705),(1813,24495603758),(1814,1035941177416278183),(1815,4095641094160554164232),(1816,7248535643),(1817,14905446633252745166873),(1818,1842020078028251140),(1819,463904850170945558),(1820,855784546662424726),(1821,1842011282874712068),(1822,508963389520388169),(1824,10773384983336035090436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b940f982430ba1 0x56c09482170d46 0x11541298725120a 0xeca482c0ef01e2) (w 0x27c41a9891189b6 0xc944f98b6d032e 0x115412989051682 0x20e248ec0ef01e2)) (q (w 0x19c0b0494f8b96 0x220a4d8c12912cb 0x1154094800b129e 0x274614580ef01e2) (w 0x11fc1fa89651ae9 0x3c422a89d11232 0x10ba507c91d01de 0xd6c1a986af0e7a))) (q (q (w 0x2d041928b6d13e2 0x183c07780f1141e 0x1ffa39ec91d0526 0x2c4a785d1052a) (w 0x115448c8d150252 0x174248ec0ef01e2 0x4a44e8800b129e 0x174607780f108aa)) (q (w 0xc9471481970765 0x3c422a890504a6 0x27e2129cb1101de 0xa2c47d86f312ca) (w 0x11fc1fa8253052a 0x3bc07884550ba2 0x6dc435873d123a 0x379442881e684a7)))) (q (q (q (w 0xfb426b872a83cf 0x14dc23d89290a6a 0x2db429c44d788aa 0x135c27e8da51812) (w 0x38d44fc800b129e 0x35d226bc4550252 0x58427e806700f2 0x115426b891908fe)) (q (w 0x3bc078825303ce 0x4943f341e7836e 0xecc6b987e684a7 0x1ff4129847f06be) (w 0x213c22a85590f22 0xecc714836489af 0x79c129473d8e4a 0x1cf6357873c84a7))) (q (q (w 0x1cf402389e90fcd 0x246423f83f51622 0x3c422a84d704a6 0x79c0db884f01de) (w 0x79e1958466836f 0x2c2c6a585c91b25 0x2dc4383425383ca 0xd946a5871d0416)) (q (w 0xcbc6ec82531aea 0x34d464883d1064a 0x28c41fa846908d6 0x135e095891908aa) (w 0x2c2c4fc82f91959 0x1cf2428cde51aae 0x2d041928b6d032e 0x3bc07883f51aea))))) (q (q (q (q (w 0x3c4077885116de 0x246422a8a3109ae 0xbe464544d78256 0xecc26089b30e7b) (w 0x15641b087910ffa 0x246422a8a3107ea 0x24bc07780f10256 0x21460db84d7109e)) (q (w 0x27cc2608b110765 0x28c41fa86af1aea 0x3c4095891908aa 0x135c427892f01de) (w 0x1f9a435c851036e 0x2144435835b1aee 0x28c448c83f509ae 0x6de22a81b70256))) (q (q (w 0x85410c826903e5 0x2146026821489af 0x21ae094806708fe 0x1b84482c1c509ad) (w 0x1aac03c891d8dca 0x47c0958c730d46 0x31ca4b2c3d10252 0x25924e8c35916ee)) (q (w 0xf444e8496596ee 0x11ec234846b12ca 0x2464094811f08aa 0x8540f0888292cb) (w 0x1b844a78905038a 0x1a8c355800b0dca 0x6dc4b280f102b6 0x2464094811f0256)))) (q (q (q (w 0xfbc1d9496588aa 0x2c639894f13d6 0x11e408f812b1c6a 0x93423483d116ee) (w 0x11ac0db89651922 0x186447d424d88aa 0x936126815c93a3 0x1746126812b0ba1)) (q (w 0x1abc435c1c510d5 0x21ac0054a0f8dc6 0x1922435c94f0dbe 0x1bf438186750aea) (w 0x35d43708bb7062e 0x2a060b080670d56 0xf345d6874f0a36 0x3bc507886b0766))) (q (q (w 0x11fc1fa81b701e2 0x259426084550ba2 0x21ac604824d08ca 0x283c4b2847f07ea) (w 0x93407880ef0ba2 0x35d254cc455036e 0xbf46f182c503c6 0x2a6423283cd175a)) (q (w 0x11fc1fa84c10a36 0x1744507874f12ca 0x6dc12680f101de 0x17246594a9b88aa) (w 0x146c54d83b30b9a 0x283c3a7847f07ea 0x93407880ef0ba2 0x25942608455036e)))))) (q (q (q (q (q (w 0x22b46ba4a9b9532 0x90c2e48bad0c32 0x2a6c604853116de 0x283c1ea84651532) (w 0x6dc12680f101de 0x11542e8847f07ea 0x138c1d943d592ca 0x3c40778a0f10d6)) (q (w 0x1a9c6ba453188aa 0x27a417d8b6f00f2 0xfd426083d50a62 0x3bc2e8896508fe) (w 0x11540db824d01e2 0x1a8c355891c87ab 0x1e41ac835b0a63 0x1a9e28d83a90fb6))) (q (q (w 0x14241d9831f1501 0x21ac507847f07ea 0x1a9c22a80f101de 0x1d3c23f83f510d6) (w 0x115407880ef141e 0xecc18f8d748d4f 0x24d416285c903c6 0xfd428482fd1bc6)) (q (w 0x1bda435c45508fe 0xd6c3558b5303ba 0x146c1d883a90fb6 0x11fc1fa86a710d6) (w 0x1744507874f12ca 0x6dc12680f101de 0x1a9e22a83d508ce 0x14e403c83cb0665)))) (q (q (q (w 0x283c38c86a702c2 0x93407880ef0ba2 0x11541ea8467036e 0x2edc58186fc8d4f) (w 0x1c6423383330756 0x35d435586e1141e 0x3c422a847f00ce 0x1a9c4f4807901de)) (q (w 0xfd412681b707aa 0x259422a85d108fe 0xeae0e28214849b 0xf56013838318e5) (w 0xfd40138383136d 0xb122e8c47f02be 0xbf449a86a78aee 0x1a8c6ba87450a36))) (q (q (w 0xa6430f46fd87ea 0x24760238160915b 0x6dc4b2c6531095 0xf2c29c41b7849a) (w 0x27e2540c467141f 0x1fa254ccda5123a 0x2a9648c8a9b824a 0x1b4a562c5770cfd)) (q (w 0x2c5e6038b8f07ee 0x1fa2591cd9d0fd1 0x1aac3814b5393d2 0x198c68183b29707) (w 0x2c5a5c3c5090a1e 0x2c5e603891504e6 0x20f25c8ce3502b9 0x17e20dbc1b7049a))))) (q (q (q (q (w 0x1c8c3b48bb70166 0x38c324855906ca 0x25744d0830112be 0x11ec025867d1ae2) (w 0x6dc22a84c3075a 0xc9419783d11232 0xf4458b847a8167 0x2f9622a846908d6)) (q (w 0x38c5bccb7906c9 0xecc39586af0e3e 0x12c603866307ee 0x11a40598be497cf) (w 0x1aba059c45508d6 0x2f9602583b30a96 0x1ea41668c3d0f71 0x1ecc22a846b064a))) (q (q (w 0x30263498d2e859b 0x1ef45f2835f0599 0xd441e88919036e 0x2cc26d832f08f6) (w 0xb3622a846908d6 0x8265bd82091519 0x2f962cf84450735 0x1fe2606c2d919a1)) (q (w 0x12c4222839b0b3e 0xe6a656c7ef159a 0x33344364cd18b3e 0xfdc1af886717ca) (w 0x1fa268ac35107da 0x34541d986af025e 0x23f268aca0b0962 0xd7c1d986af01c6)))) (q (q (q (w 0x303268fc04b0ab2 0x2f944844c0d834a 0xc744ab889b11f2 0x1f5a6abc3250aba) (w 0x12c44068be5034a 0x69408281d697cb 0x35c643a87cd05b2 0x1f725f2c69317c9)) (q (w 0x12c45f28885181a 0xfdc6668d571ae2 0x115468f8dbd07da 0xf4418e84d50232) (w 0xcbc2ae804b06a2 0x2c046564be5864a 0xecc1f683f706be 0xadc63681310d5e))) (q (q (w 0xd441e8831d17ca 0x246422a847b0096 0xc7468a8325065e 0x115423d804b07a2) (w 0x136c197855d1232 0x2c0461e88de97cb 0x36f446c83ed07ee 0x2f9445288e31a3e)) (q (w 0xf4405984db059a 0x11ec025835108d2 0x11ac192832f1232 0x94c6ba40b388aa) (w 0x1924071800b1072 0x17341d783b10b96 0xf4419783250166 0x11ec025846908d6))))))) (q (q (q (q (q (q (w 0x2412005c91908aa 0x1c1439586d90dce 0xf4426d8b168167 0x31ca129c45508f6) (w 0x2412166c04b0a96 0x1b8c37686af0262 0xd4c1c183590766 0x3432166c04b059a)) (q (w 0x359c64e85df0a42 0x69c34985ab0c76 0xa543b987b9088e 0x1ea410c82890526) (w 0xb341938027005a 0x94c3de84db0f32 0xf4426a847b1232 0x1ebc22a846908d6))) (q (q (w 0xae448242538f62 0x198c4db838306b2 0xae61d986ed0dc6 0x9c0168e2f1b79) (w 0x301c1fb82b9064e 0x1bb448242b989b6 0xb362ad872d0db2 0x11ec02583d10571)) (q (w 0x2ca15cc91908aa 0x38c16686490986 0xb6416940b38a62 0x237c2cc8b188987) (w 0x235c45288e311b2 0x1c442ad88fc8a97 0x31cc199835f01c6 0x20e602583d1136e)))) (q (q (q (w 0x135a580c4db0da5 0x9a4580835f1bf2 0x9c0168219042a 0xd640594b1787a2) (w 0x2c5c41c83530706 0x136c02583d108aa 0x7944da8c728167 0x364a41cc3d506b2)) (q (w 0x152a4dac32706a6 0x8540ed8ccd195a 0x36f401683ed07ee 0xf5441c89b518e6) (w 0x2cc15b8c6d0262 0xf4418e82b909b6 0x12c1a8846908d6 0x94c48c845508f6))) (q (q (w 0x2c3a059c1b70016 0x194c4734253852a 0x2cc1eac8690573 0xd7c474400b8016) (w 0x152e32987b08167 0x137c00548398f46 0x1642005c45508d2 0x8c5d148e983fe)) (q (w 0x8c01482189747 0xa547138da697cb 0xfdc13885cf17ca 0x378c17e867f125a) (w 0x30365c7845508f6 0x4ec26b83031589 0x2edc37986ad0dce 0xa45f282150516))))) (q (q (q (q (w 0x368c02580d90046 0x2c0db8b8f181a 0x246422a847b0096 0x26046cc8636958b) (w 0x327434982d50d06 0x1dcc3dc844b034e 0x1ebc3de87a50f32 0x130a606c0530f3e)) (q (w 0x2d841c74cad83b6 0x21d468fc3531a2b 0x22140d28693101a 0x2204444887b0f92) (w 0x303427184db195a 0xa24149829503b6 0x8c0148be5042a 0x119426a80ed0b9e))) (q (q (w 0x115423d89190232 0x31e063807c981b 0x32b62e685cb0c91 0x2b34349880d0fdd) (w 0x167c58c4d57834a 0x236446f88a51acf 0x136c6568d1f1aae 0x1e6c40187bf09c6)) (q (w 0xa540ed82bb03ca 0xa45f282150526 0x119426a85cf0046 0x115423d83511232) (w 0x355e6068c6d056e 0x18626b8c1a90eed 0xc5a6bbc3ed07ee 0xc942984d85976e)))) (q (q (q (w 0x16ac1cd45318056 0x1c9a6ccc4b1088a 0x190433c870307ee 0x1b9c26b4b8f971e) (w 0x37162cb8bbe9b6b 0xd4c1ac87270e5d 0x1c441af855a9b93 0x19246e48333136e)) (q (w 0x20326edc3d10cda 0x136c3954ddd834a 0xbfc3794de189c6 0x22146cc887c9bcf) (w 0xe0c2984de990ea 0xf3467f453186b2 0xe3c26b8293052a 0x173c011802917ca))) (q (q (w 0xd4c1ac853108ce 0x6a44cd4cff88aa 0x1e8c42e877f0962 0x119c1498c0d10c6) (w 0x33fc2e7802b17ca 0x4640768ac5036e 0x11ec025800b01b2 0x2a4cdc91908aa)) (q (w 0x1fa22e7c1b70b9e 0x119c09b81b71aae 0x246400585cf0056 0x2e22a899b158a) (w 0xac2e245cf89be 0x115448c846708f6 0x2c2e785348b8b 0xc7c1ad89b48017)))))) (q (q (q (q (q (w 0x266e2588c8c8b9f 0x852428c04710a1 0x214423f80490086 0x2b1609a847e90a3) (w 0x1602606c1bd059d 0x4bc0f0851b152e 0x1b4c35787290e8a 0x32361d9872b0e0e)) (q (w 0x36e267fc4c70c91 0x4ec23f4d578bfe 0x37be0f285809b73 0x11fc56083831209) (w 0xccc35780e31be3 0x36666cc886c9bef 0x34be3d78d2f0f71 0x1f2a6fcc6e909ad))) (q (q (w 0x94c47d4dfd828a 0xd6c562851a9c07 0x438389b70e8a 0xccc38b86e0958b) (w 0x10c024838d0756 0x41fa83ef08fe 0xeac024847e9c13 0x26dc370835b00d6)) (q (w 0x387e0008e090e4e 0x388e28585111b26 0x36437086eb1be1 0x225c70f89b71be3) (w 0x142c288802b1c46 0x257c298847e9c5f 0x37c4298c02b08aa 0xac18f8e1f0e4e)))) (q (q (q (w 0x144c3f44df188aa 0xac6f889b69c7f 0x36f2721ca0f1be3 0x11fc0f282b1136a) (w 0x4dc2888a3b10b6 0x19d43244e4588aa 0x94c6ab88fa8ceb 0x391447888e71206)) (q (w 0x28ec0ed81e303ca 0x11a423583d11922 0x2c6a722c51308aa 0xac433a8b1b8262) (w 0xd9415d847e8ceb 0xb41938027042a 0x1cbc33a86490d5e 0x85233ac50f08aa))) (q (q (w 0x352c357802d004e 0x219c6ab886c9c8f 0xe3a724c86510e2 0x11c1d54e4b8046) (w 0x1a8c09c81e308fe 0x78c3574e4d8db6 0xbf458d886b058a 0x1bcc2e6867a90d7)) (q (w 0x27e418b828b1b4e 0x1d8c4358139133a 0x143c22a802b1c9a 0x378e6f182fd1636) (w 0x27ea12cc05304b1 0x14c4ef49fb80a6 0x2606029898093bf 0x25ea56fc05315bd))))) (q (q (q (q (w 0x14c009497b80a6 0x6602980188027 0x21ca00ec0530039 0x14c39c487380a6) (w 0x2f160298bc48e73 0x36a2687c0531a1d 0x2e8c079405380a6 0x283c1d94da99a96)) (q (w 0x712726c02b0d5e 0x39463638e4f8dbe 0x1bd26fec1411bf9 0x71436c86df0ab6) (w 0x93458a8df1098e 0x2144003802b08ca 0x1154103800b1c12 0x19241c182cc8deb))) (q (q (w 0x14c406c80dd08fe 0xac103824d08aa 0x1c442ad8648859b 0xb346a4833301ba) (w 0x2c22a8df1098e 0x1bd40158207049a 0x14c606c895e859b 0x2c37a82cd0776)) (q (w 0x81c126802b07aa 0x10c1d542cd88aa 0x21421d5c47f0092 0xd9423f43bb838a) (w 0x1b6c39083bb0a62 0x272428d87450e92 0xe9c1d4831f07a6 0x2c1268455059a)))) (q (q (q (w 0xb360158465040e 0x20ec41a8d571055 0xeaa1ddc1bd104e 0x1b1c38286df07ea) (w 0x407983d50d86 0x32546a143ab800e 0x3741fa8dbd1b92 0x156e2988d5108fe)) (q (w 0x1c1c35683f51b71 0xa426b86e50dd6 0xeac2ad80030046 0x36a40ee8d7a8ab7) (w 0x9345c384e30d96 0x3ca356c2070016 0x26dc3658ac101b2 0x214237ac02b0766))) (q (q (w 0x3cc6a886c71c9e 0x1b1e103824d08aa 0xfd4704853108fd 0x1a4c4cd4531874e) (w 0x1c7c0f28674992b 0x4c40746759c8e 0x1c9c70f86749a93 0x142422a8b871bc2)) (q (w 0x198c103800b0a1e 0x934721467589c6 0x2c27b84fd0a02 0x336410384df162a) (w 0x8c43634d5788aa 0xb140f18e4c8463 0x340c3694d7b9636 0x13dc27e86d29b53)))))))) (q (q (q (q (q (q (q (w 0x357c6bd82f9141e 0x336458a802b1aae 0x115427e84f709be 0x1f526abc2070016) (w 0x7841094d7b8ca6 0x1b6c5db86ef038a 0xb3428d87450e86 0x119c0158d570016)) (q (w 0x368a6dcc455040e 0x194c46b4e09826a 0x2414609807c9c87 0x1b6c37786ed0d76) (w 0x1aee1b2871d0e4a 0x1c4288e5101e5 0x268c6378752920b 0x69432988a70962))) (q (q (w 0x391c16c8de89c8f 0x3b46bd854b1c86 0x3664432454b863a 0x152c44988630f46) (w 0x1aec06b85711baa 0x11fc1a889051aa2 0xf2c18f83d31c12 0x355c126800b1c5e)) (q (w 0x81c233802b063a 0xa2c109454b88aa 0x15d437186f9038a 0x11fc56086490fb6) (w 0xea426380d901ba 0x152c1668db90d8e 0x119c0158d570016 0x14c2166c455040e)))) (q (q (q (w 0x119c01582cd0a22 0x81c005824d08aa 0x84c2ba872e859b 0x19b45db81c50c92) (w 0xfd46f087270dba 0x35446d180dd08fe 0x2c260824d08aa 0x1b32298c4e3040e)) (q (w 0x11fc2a5c13b0dde 0xa2c58083f50a22 0xeac298800317ca 0x115416684c109c6) (w 0xf54103824d0016 0x1ca467f851a859b 0x77412286f30e92 0x24146a880dd1a96))) (q (q (w 0x355c6af847f07ea 0x934233802b0462 0x81c0058455059a 0x28ec58d82108463) (w 0x119c015823105f6 0xb34103824d08aa 0x28ec1fa8d428423 0x14c46af81e308fe)) (q (w 0x13041668d5708aa 0x84427182070016 0x1bcc39486488463 0xaee15d85318cda) (w 0x79458083f508fe 0x8c45f28ba30516 0x2c22a821109c6 0x8461ea82cd040e))))) (q (q (q (q (w 0x19242b9851715d5 0x1b1c6d180dd08fe 0x156c28787270756 0x355c3318d030a26) (w 0x93410884550a12 0x2c02118c2070016 0x119c1188be50516 0x144c12684551be2)) (q (w 0x340c005850f0a12 0xf5410382110cc6 0x119c2e486ac8463 0x8c417e8de30cf6) (w 0x2c22a82110cc6 0x9bc18b4211840e 0x714166c2130463 0x14c4396828b0dc6))) (q (q (w 0xc5a1d5c66d0c92 0xccc185838d041a 0x1be412287190e1a 0x38c1d5858103c2) (w 0xfbc1fc847f12be 0x83670f8d4307ea 0x1c546fb8ddb08fd 0xecc37086eb025e)) (q (w 0x144444b8e230e56 0x11ac1268e1f041a 0x138c177800b1922 0x81c22a821108d2) (w 0x2c04288854a841b 0x2c5c10c847f0516 0x387c001802d004e 0x324423484e308d6)))) (q (q (q (w 0x81c126800b0422 0x323423f43ab88aa 0x1c546fb86491b92 0x1cac4db86e30dda) (w 0x8342878663170e 0x32442358e1f0756 0x11a427182ef0016 0xf5410384550422)) (q (w 0xeae17c86f6841b 0x1aac298cbb7062e 0xfd423f81311c3e 0x324423586751a86) (w 0x11a42718e4505de 0x1154103800b0422 0xa2c15d454b841a 0xb40138219042a))) (q (q (w 0xfe423f8def0a96 0x11ac33a8d4307ea 0x11a427182ef1922 0x8441068e4508aa) (w 0x39143fd82070016 0x81c0058211041a 0x85c021847e841b 0xaee5498af88423)) (q (w 0xace4e482b31659 0x214432480dd1aa1 0x131c71885650abe 0x375c2ac84d68a97) (w 0x3cc00080230052 0x9cc64c807c8ab7 0x1c0f08a8d042e 0x2edc07987010df2)))))) (q (q (q (q (q (w 0x27cc19786b70d8a 0xbbc6d283b30e4e 0x13f427b84df19b2 0x2c44126800b08aa) (w 0x85a0f0c207041a 0x2edc177cc1300fa 0x1c9c3698d430d6e 0xfd46de80b30e56)) (q (w 0x19d600380d908fe 0x2edc1fa81df0421 0x1b0c36487050d52 0x27220efc0f31aa2) (w 0x37433a8663165a 0x119c197854b03be 0x93422a893d13e6 0x81c1068b110016))) (q (q (w 0xa14029421183c2 0x1f4c16c8ab4850b 0x152e3d7886310f6 0x2edc36980b305dd) (w 0x36f439586b70e4e 0x13046a1812f08fe 0xb3437b40b3800e 0x31c10c42cd976e)) (q (w 0x1bcc03e8db4818f 0x28c063828b0526 0xcbc16686b90d7a 0x1a4c697407d864a) (w 0x23f2063c7bd0f72 0x38c4a1807d0ac6 0xfbc1fd83f908fe 0x115400380b307ea)))) (q (q (q (w 0x81c588800b049a 0xc94197821103c2 0x2edc12b407d841a 0x27e409a8de508fe) (w 0x1cac3938d430e3e 0x19b434c86f28167 0x214410b85630516 0x11fc4af80490086)) (q (w 0x1f405983f50a22 0x93422a832f064a 0x13040f0820d1622 0x126103800b0422) (w 0x350c3698bb71765 0x36423f83f50e4e 0x1b9c2ad407d8982 0x37e436842cd8d8a))) (q (q (w 0x21446a8813b0046 0xbbc01481de85df 0xfe4288847f1286 0x1f41668de107ea) (w 0x93422a804908d6 0x13040f0820d1622 0x126103800b0422 0x143c39385171b09)) (q (w 0x844260820d1622 0x126103800b0092 0xb640df8ab50fb1 0x1ed4434888116e2) (w 0x834103824d0092 0x1f61fa86d28093 0x4c46a5847f03ba 0x8340248b1108aa))))) (q (q (q (q (w 0x786103800b0982 0xfe40ee82f904e9 0x37843798bb707f6 0x2ca13ac9f90d56) (w 0x4e4435847f07ea 0x1154197832504ea 0x137c10680491622 0x784103800b0982)) (q (w 0x19bc10840498422 0x2cc5af81de8167 0x13040f0804908d6 0x2c12684550422) (w 0x1261068b11040e 0x111425881a51af1 0x137c45588db0fb2 0x2c5447d832508ca))) (q (q (w 0x1243da8253032e 0x2c27a824d08aa 0x1e6a005c20d040e 0x6dc3d040498a26) (w 0x70c5aa40b38016 0xfd41fc8942836f 0x1154233832b1a86 0x7862ea82ba83bf)) (q (w 0x8361fa83ef0711 0x84604e85b719bd 0x27444887e302ed 0x646a4424d8962) (w 0x1fda13ac01d04a7 0xb3628082bb8ca6 0x15ba177c653104d 0xfee2d681cb0bc2)))) (q (q (q (w 0x156e1d383a90a35 0x19b6009801d0ea1 0x19d656f8d2304b1 0x1e8c43380ef0f21) (w 0x37644fc469988aa 0x1e8c0778b0502c2 0x4e45ba46ad90b2 0xbe458d831713f2)) (q (w 0x369439386b78dee 0x13dc27e83cb0d73 0x26da35dc45508ce 0xe042f488a9151a) (w 0x88423f868d074a 0x4640ed81fb043e 0x1fac56f8981059e 0x14e420683cb0d76))) (q (q (w 0x13d415a81bb038e 0x3b427b84fd0a02 0x1154233802b063a 0x11d425c80b3127a) (w 0x87e29784610cae 0xac1e586ad1b49 0x1154233893d0a72 0x87e10f8a348443)) (q (w 0x3bc71a8a9908fd 0xecc01584550f4a 0x1adc27e84f70796 0x13f41e58da50e4e) (w 0x1154233802b09ee 0x2cc49e82d70a72 0x20fa10fc21f146a 0x1adc3f544b98d6e))))))) (q (q (q (q (q (q (w 0x1c6c68446ad8056 0xd442ac847f0d77 0x16dc4bd839f0ff2 0xb344f987ef013a) (w 0x1b9c35682b70fce 0x10341e58da50e4e 0x13dc27e85010016 0x1154233831d127a)) (q (w 0x87c29786570d3a 0x1adc42c42cd8a72 0x24f422a84670056 0xb361668a348d5b) (w 0x13f46d287270971 0xb64507802b09ee 0x12e622a846705c6 0x13f46d287270d59))) (q (q (w 0x12e441e82dd09ee 0x283c356c00b127a 0x1154233821f059a 0xb3600587e6843f) (w 0x11c23f46c58a02 0x38d40b086c78d5e 0x1e92366c45501de 0xecc39386cd0d6e)) (q (w 0xac27b84fd1b4a 0x1e6a368c45508ce 0x140450783b30d9a 0x119c01584f709fa) (w 0x1ada366c93d08aa 0x24f422a84670056 0x14046d287270fd6 0x21f2380c4f709fa)))) (q (q (q (w 0x283c380470d8ca6 0x2642380c45508ce 0x26142db8bc5038e 0x7843f787ff013a) (w 0x1c0432987f713e6 0x13d422a86c50d9a 0x87c49e80ed0a02 0x1b4210fc5010fd2)) (q (w 0x119c00584b9141e 0x88225cc93d08aa 0x119c50784b90d5a 0x2ca110c21f08aa) (w 0x1ae225cc2d905ae 0x1ab601584f709fa 0x1ab4195865311dd 0x2224438845508ce))) (q (q (w 0x3562110c93d0442 0x88423a84b9043e 0x1b1c4f4421f946a 0x88622a80ef024a) (w 0xbec356cb1b01e5 0xecc36582210f4a 0x28c43cd46b99a86 0x1444363c7eb0d8b)) (q (w 0x119c01586b907ea 0x1ae649e8455043e 0xe0c4d9873d1ae9 0x115423f84671bb2) (w 0x1e6c077838382c2 0x119c01587eb1abe 0x142c1d6893d08aa 0x93444243ad8d72))))) (q (q (q (q (w 0x1c342ae81e11426 0x3b4005883f10f6 0x1ae622a8467127a 0xecc17d86cb0d59) (w 0x357c23f46ad9a86 0x1154233802b07ea 0x325442946cd927a 0x1b464f981e11086)) (q (w 0x13435482f90589 0x1c060798d510d86 0x157c2ba86f90e59 0x2c6c6a5864905f2) (w 0x357c23f870101ba 0x15d635684c71c62 0xac10f86b90d9a 0x56449e845508ce))) (q (q (w 0x2c6c71d847e8d5b 0xecc17d81371476 0x1ab41d646b99a86 0x1d1c3a186b68d5b) (w 0x340c320885b0a36 0x119c1d483a70056 0xcac38683a788aa 0x1ab422a84670d6f)) (q (w 0x1b12356c93d043e 0x1b1622a83f50a22 0x15d400585110fcd 0xeb40ac897705c6) (w 0x119c015821f0016 0x1adc356893d08aa 0x1154233893d043e 0xe0a356c859075b)))) (q (q (q (w 0x1e8c36280ef0256 0x115423484670056 0x1ade28887e88707 0x1ab41c181590aea) (w 0x11a4233802b043e 0x21621c1c3ad08aa 0x11a410f8383074e 0x20821c1c455075a)) (q (w 0x25bc5e243a78962 0x1ec40f087b90d26 0x194c3d787bd0f3e 0x350c11083b2875b) (w 0xccc0ef87f88aeb 0x56c4c78719071a 0x144423f81191c6a 0x87c2ba83f507de))) (q (q (w 0x24f422a84670056 0x23aa0efc3830972 0x14c34985e90c32 0x235c15a81c7178a) (w 0xf2c1e982ef11de 0x194c1d681df0656 0x3b410f84f50166 0x12e422a8467127a)) (q (w 0x6943e241df8706 0x1ab436889648d5b 0x2c22a88571092 0x24f4076821f09ea) (w 0x2b7a356c3830972 0x7340e383c3028a 0xd844fc854b01ae 0x10ec21988d91b22)))))) (q (q (q (q (q (w 0x2742db839f12f6 0xadc41188a511be 0x56425c8467063a 0x1b161a8845513e6) (w 0x206412681a50fb9 0x243c5e246cd88aa 0x6943a587550022 0x3b407987cd01ae)) (q (w 0x1b34457869302b2 0xecc39586cb0d8a 0xac10f84f507ea 0x27cc0ef86ad08ce) (w 0x3b425c81e108aa 0x23d2362c383127a 0x2b8c46c88a9049a 0x4644c784c303b6))) (q (q (w 0x1ab410f86c508fe 0x78422a89f303be 0x24f407683830972 0x22cc12689088d8b) (w 0x27cc0f086c511c6 0x24f4076821f08aa 0x77c35683830972 0xb3c4878980849b)) (q (w 0x23943a581fb0ea6 0x35c6bd86f5034a 0x14443958ac513f2 0xbbc47788d70fee) (w 0x87c3568653049a 0x1154233802b01da 0x5641c184b9127a 0x69440c424d83be)))) (q (q (q (w 0x212c45387d505df 0xcac18f8e430ca6 0x87c00581df049a 0x1154233893d01da) (w 0x11fa0efc3830972 0x19245c18129123a 0x1154233802b0abe 0xeb43fb893d01de)) (q (w 0x12e432982b70166 0x1fda126c93d01da 0x69440c87ef189e 0x93435687bf0fea) (w 0x142c2638e310ca6 0x87c27a84b903be 0x77e49e80ed0706 0xcac3d186b70ae9))) (q (q (w 0x24f4233802b043e 0x1e8a126c45503be 0xe3463943ad83be 0xfbc23f815b0252) (w 0xeb4077857507ea 0x1154233802b043e 0x1fa1d6c24d127a 0x27a437986b31826)) (q (w 0xd842ad89f90d3e 0x347434c88670e9e 0x1a663d180ef06a2 0x49471a874f0ab5) (w 0x1e8c432869908fe 0x2c12683ad063e 0x119c0158383043e 0x2cc0ef893d08aa))))) (q (q (q (q (w 0x93428587e8849b 0x6943e3424d83be 0x282c2adc819075b 0x20f416e855d10c6) (w 0x2c0ef883c8d33 0x11fc40488668d5b 0x2b144fc80d90dea 0x219401584550e56)) (q (w 0xc7c2ad885c8d67 0x1fa4288850b0d66 0x77c34c815910c6 0x24f4076845508ce) (w 0x1ab416e800b043e 0x22420efc383049a 0x11fa10fc4b1013a 0x142c35c424d86b6))) (q (q (w 0x12c410843838a22 0x156e2f4868a8423 0x1efa34cc1390499 0x68c3bb46ad9306) (w 0x260416746b38f7e 0x1b362db8c848d8b 0x1b1a368c4df03bd 0x13046a183f508aa)) (q (w 0x15d2363c1df09c6 0x77c2608d9d01e2 0x1aba2bac7a50a22 0x58459380f11bb2) (w 0x1b4a37ac137125e 0x1dcc17d8317051a 0x19bc30d4701834e 0x1b4c5ba82710e53)))) (q (q (q (w 0x1ebc38080c71476 0x11842ba81370dea 0x135427a865708ea 0x130427185110766) (w 0x1bd43cc40c783be 0x14441d980c70f92 0x77c26084e30d8e 0x138c6a140c78da2)) (q (w 0x15d636881df0982 0x1fba363c81d1091 0x20640b880631aa6 0x41436382cd05c6) (w 0x2c32b847508c2 0xfd42c481190d5a 0x1c060318d528d8f 0x1b442ba86c70f7d))) (q (q (w 0x304c37b4575818e 0x1e2c363c4e3112e 0x16dc11e472f8346 0x3594369473d8552) (w 0xdfc46f842b0e87 0x25c0bd84b70e7a 0x28ec0ed86c70f16 0x1cbc27187050e66)) (q (w 0x11d423087d3020a 0xb8c28884c10cae 0x77c43d800b1092 0x1cbe2ba80c70da2) (w 0xad443e89d91755 0xa0c3464733993e 0x327c50987328507 0x1cce0d281051032))))))))) (q (q (q (q (q (q (q (q (w 0x1a2c0c782f30621 0x1ccc34985930bfe 0x11fc560835110fe 0x206443a84550232) (w 0x694005883f020a 0x103434985528b27 0x284c447838f110a 0x25c3c0865310fa)) (q (w 0x21d42c9817100c6 0x1f2408281a51032 0x164e005883f12ee 0x1346de81eb0da5) (w 0x8c3948d1e8d17 0x353c0f8898716ea 0x13040058359064e 0x77c6f086e709c6))) (q (q (w 0x1a2c394c589009a 0x162451d83830d8e 0x1b4409b84c108aa 0x138c44b87690b26) (w 0x1cbc27a84d50a22 0x31e0ef80c70aea 0x8866ce80f10441 0x1fd428883838766)) (q (w 0x1ebc0ef84c109c6 0x37f456f45758da2 0x152c41181c7039a 0x2c424857502b2) (w 0x31c25c82b70da2 0x69432981d68a97 0x15d63e2810503af 0x164e25c800b0166)))) (q (q (q (w 0x263c0ed85810ff1 0xfe42c4811905a6 0x138c2608d4307ea 0x77c26a859303be) (w 0xa1433a468b8972 0xa1615a81c71302 0x19d60de8a2505a5 0x26040e38a190469)) (q (w 0x7e402882cf05ee 0x7e4169867502a2 0x3f40878d9d0f4e 0x13542c9828501da) (w 0x1a2c33a84f503be 0x31c25c86d10a96 0xe0c3cc428588ea 0x19d64b789808707))) (q (q (w 0x1a2c28882850705 0x152c27186d10982 0x1dc2142c1df018e 0x11fc489875506b2) (w 0xb3c08c814103f6 0xe0e08286751c72 0xe0c345c1bb0569 0x4140d288190e96)) (q (w 0xb3a1c1c4b908aa 0xb2c0bb472f8cea 0x1f344b3868d013a 0x2b8c54683590bd2) (w 0x1cbc0ed81fb0fae 0x1cce3e186530faa 0x7c39ec1f90985 0x3e408481650e8f))))) (q (q (q (q (w 0x1f0c39741658e66 0x7ec57287d68e5f 0x1f543e6872f03b6 0x1cf2397c6531032) (w 0x3e4084801f028a 0xa141c181650e5e 0x77c26a84f50b26 0x152c06384b90da2)) (q (w 0x2742588176818f 0xecc37a8d4282cb 0x77c26084df09c6 0x1e8c142ca7107ea) (w 0x1b1c394454b818e 0x350c35c87691476 0x115423f83f50e4e 0x77c27184df0982))) (q (q (w 0x5c43808d428b27 0x1ae62c98119026e 0x20f4260881910ba 0x1f1c0d284e30016) (w 0x1b460ef84df10c6 0x1b1e22386c70efd 0x164c2a787e910ba 0x135427a811902d2)) (q (w 0x1f1c26f8863034a 0x4dc3f4416983be 0x1c0642e85930deb 0x2140b481790962) (w 0x1b4407b8103101e 0x1f1c0d2800b107a 0x77c26f88630a96 0x1b1c6a14169818e)))) (q (q (q (w 0x164c2a783f510ba 0x115408c816d08fe 0x138c26084d509ea 0x137c43187c7034a) (w 0xe9c380416d83be 0x218c3e381a5107a 0x5b400581df09be 0x5b6063854b02d2)) (q (w 0x1fa428887431475 0x153c349840d10da 0x5a40b6816f0aa2 0x138c43187c7034a) (w 0x130426a84f509be 0x5a62a580c703be 0x28d20b6ca3510c5 0x8846a1416f818e))) (q (q (w 0x8860ef84c10766 0x138c0b787a30d6e 0x39022a5c0c703be 0x347443285938baa) (w 0x11fc01083511126 0x1b1e41e811915e2 0x18c04b8a8b071d 0x20f416e86c702e2)) (q (w 0x18c4bd46c790ba 0x10341c4838f1126 0x1b1c43686930aa6 0x20f416e881910ba) (w 0xd4468e88928d8f 0x1abc097847f0da3 0xc945058327158a 0x115440c885d0d8e)))))) (q (q (q (q (q (w 0x20f416e84d509ea 0x1f1c2a581a50016 0xecc431816910b2 0x5bc27184c11a86) (w 0x31c0ef8de10dba 0x2bc44b4880e82df 0x1b1e16e80f70206 0x152c36386b702dd)) (q (w 0x2164005883d0f8e 0x962063c0c702d2 0x8e40b4c29f054a 0x4d4126416f8b6e) (w 0x152e2888802849b 0x22244c789131331 0x1ca62ac8d088e03 0x93438088f906b2))) (q (q (w 0x206432988b311de 0x1b9c3de81a5020a 0x152c6a28de10442 0x130422a88710972) (w 0x238c271800b10ae 0x22240ef87e109be 0x1ae44594221818e 0x130417181051032)) (q (w 0x694271800b10ae 0x1f8411082850f7a 0x31c0ef84df11c6 0x274c063c0c710e2) (w 0x886095891883bf 0x93611089af1231 0x100c142c4050d09 0x19d471c440386fa)))) (q (q (q (w 0x1ae672188628a97 0x1e92380c1bf0ad1 0x43c3d3472f947e 0x19d4399c79901fa) (w 0x19d407e87ec8e7b 0x1cf409287bf121e 0x2b7c16882d303f2 0x4644cb80b30e5e)) (q (w 0x1e8a059c0c71232 0x2ce06380b3154a 0x1cbe48c84b90e5d 0x24643978a9b0f45) (w 0x31c12680c70166 0x936206838e8167 0x11a2397c269057d 0x171622a81590b8a))) (q (q (w 0x260c636854b10f5 0x1f4c171810504fe 0x11d423088491046 0x89431c427f8cae) (w 0x5c42d085ff1632 0xe3c0d2887f081a 0xd4443a87c906b2 0x1f5a112c69302ca)) (q (w 0xe0c4c787cd06b2 0x5c42138d7e8707 0x8941c781a5110a 0x5941c188750f92) (w 0x8940eb87c4844b 0x3b42328da30046 0x25dc26a804b02b2 0x162a0ebc1190016))))) (q (q (q (q (w 0x327c50942258b36 0x2c2ba81650706 0x4243a387c88707 0x15d41c1810501f2) (w 0x11544bb81d708d6 0x75e26a81190016 0xd643fc85a1177d 0x5941a88acd0fde)) (q (w 0x194c3c643838232 0x2adc3f7454b812e 0xa41c18aaf0a96 0x12c0ac84651b46) (w 0x4640b8806302ca 0x11ac4da87ee8707 0x46422a81650706 0xadc26d84e30096))) (q (q (w 0xe0e0eb8131026e 0xe0c2a5c1050f7d 0x75c09b86ad059a 0xb3417187e6859b) (w 0x2c13f81d7026e 0x246422a847b0232 0x263c44941d78b8a 0x25dc42c86c702ca)) (q (w 0x218c3e386f5107a 0x246408c847b03ae 0x18e20ebc00b08aa 0x8d213fc4450b6e) (w 0x75c05942cd8512 0x2542059c0c703be 0x199432441d78b4e 0x6940d4877483bf)))) (q (q (q (w 0x15d600c866c8707 0x17164ab8cf71165 0x200a336c5ef0c39 0x31c3de8919024a) (w 0x298448c46c78166 0x246237ac0b3018e 0x6943f0473d8232 0x215c171873d0b8a)) (q (w 0x1b1c4e988e30016 0x23e448680b3018e 0x1bd4444873d131e 0x215c063845505c6) (w 0x31e363800b0166 0xbe42e2c28f062d 0x2cc06388708d8f 0x31e0eb87708167))) (q (q (w 0x9620ebce35170d 0x1bb45c346f583ea 0x15dc138804d03e2 0x115423f8935058a) (w 0x11ac011838a8e7b 0xc9c6d54743864e 0x1d2657387e68e8f 0x17e4235841b1c95)) (q (w 0x1c8c3b5832d06ca 0x1bac37687070d46 0x15dc13881f10dca 0x19fc496866707ee) (w 0x2c17e895d0262 0x246422a847b0096 0x2c3a441318166 0xcbc5c841f18166))))))) (q (q (q (q (q (q (w 0x3c4357432d88ca 0xcb42e845f981de 0x11545c38509127a 0xcb605986631a06) (w 0x3c423282b3136d 0x143c284832d01de 0x198c6818455170e 0x37438142b38166)) (q (w 0x26dc4e4855f0c92 0x1c9c331802b08ca 0x31e0638754865b 0x1ecc2ac8e130ad5) (w 0x17e46d8456b8f62 0xb3c09f858e8ba3 0xd843fc81fb0b4e 0x1fbc159846b0bf2))) (q (q (w 0x11fc5c3866306a2 0x2cc28987eb08aa 0xacc1ad85d08567 0x1fac25c86530fee) (w 0x144c0f88b870f36 0xace22a80b308fe 0x17e4235832f0e19 0x2cc22a8b8703ae)) (q (w 0x174615987a50252 0xcb42b5c6e30ad5 0x14240058455170e 0x2cc3318d030a1e) (w 0x1c3607881d68e07 0x263c32980b30e06 0x174425c82b30232 0xc942b5470383e2)))) (q (q (q (w 0x2cc00587b1170e 0x194c05987030e1a 0x12e41598119131e 0x1ca22b5c1f10ba2) (w 0x1c0e3d887b3172e 0x1c0c0eb832f0575 0x15ac2358b870dda 0x2cc289800b08aa)) (q (w 0x4644c7865308f2 0x7c42e884b90566 0xbf4005873c83af 0x12405942b38166) (w 0x1260eb82b30256 0x17740ebc5f30cf5 0x36a44e483250a2e 0x1d7422a8465065a))) (q (q (w 0xcb63318d030e4e 0x15ae43d881910e9 0x174635c8819114d 0x1bb600380dd16f1) (w 0x40148bcb06c9 0x194c2e886ed01e6 0x16522e8c2e302b2 0x1fe40fd82cf027e)) (q (w 0xd442e88ac10fd6 0x1c7433182e308fe 0x1ab4284850f0e0e 0x3ca09fc4ff0a26) (w 0x4fc06c813b0002 0x144c0f88455065a 0x198c681850f0a12 0x5645c386d50d96))))) (q (q (q (q (w 0xaea09fc0b30092 0x2064454432d864a 0x25644d145d191b2 0x50406387ef0f7e) (w 0x1d2c17185d1131e 0x20643f740c78d5a 0xb8c19687f50ba3 0x115409f846b0d5a)) (q (w 0x7c4059851309fe 0x2cc289854b0092 0x174440e413f8092 0x195c23a84610d5a) (w 0x357c235432d85c6 0x2c6c22a87470e86 0x4e609c80b305fa 0x194c453816511ad))) (q (q (w 0x13fc08c832c8a97 0x11e409c81f10a26 0x143c024813f0566 0x33da196c0b30a12) (w 0x174635687cd12ce 0x5e43ff8abf1ae1 0x1fbc4ac8211013a 0x3b4235831d0fea)) (q (w 0x46423c8139065a 0xb8c09f82fd0566 0x144c284850f0092 0x7c4059845509fe) (w 0x1b3c6f089b28093 0x2b9c48a813b0602 0x246422a847b0096 0x246406c81398166)))) (q (q (q (w 0x56405984551b36 0x2b9c15d413b8092 0x115409d846b064a 0xd7c09c413b8166) (w 0xd44356856b018e 0xb8c0ac845508f6 0x152a063c91901b2 0xac2df413f85c6)) (q (w 0x4fc3fe83b30d5e 0x18f4333867f07ee 0x7c406389a10606 0x115423d804b0232) (w 0x12448c80d90276 0x31e02489d30166 0x4fc19784db17cd 0xf4422a847b0232))) (q (q (w 0x31c49e846b13a6 0x2cc024891908aa 0x1742063c13b03e2 0x246408c8ae705c6) (w 0x31c08289d30166 0x31e02481f10276 0x136c1d980f11c69 0x119c3318d030272)) (q (w 0x246422a846b01b2 0x12e44c741398166 0x4e209dc7a50f66 0x4fe05984551b36) (w 0x38d45c1872d1051 0x47c19383250b9e 0x7c41ac813b027e 0x115423d804b0232)))))) (q (q (q (q (q (w 0x31c05980491232 0x301c1fb8138818f 0x4e6059845508f6 0x11944d9413b8092) (w 0x38c5c7413f81b2 0x136c6de85730c92 0xc041fb813f127a 0x198c48a8c071a06)) (q (w 0x246422a847b0096 0x31c09d813f8166 0x12602481310092 0x31e0248e3f0165) (w 0x29ec3f441318272 0x4ee3688a0a8273 0x11ec09d837f027d 0x2c41e885908aa))) (q (q (w 0x31e06381310092 0x31c098caa30fd1 0x186a024c0b30092 0x6941d340b38be6) (w 0x4ee1e68388818f 0x4fe17e8b3f062d 0x35c2b3832f1705 0x244c329874d11ce)) (q (w 0x21a42e585c70fb2 0x239c68e88f083e3 0x11fc5b8835106c2 0x7ec2bd88f08423) (w 0xace2e585c903b6 0x23c468e8a9f11cd 0x172c2e485c71a62 0xaee0058049109e)))) (q (q (q (w 0x1c840f7857b06c9 0x5140f8432d8dd2 0x253c06e8d9d0f6a 0x11fc1a882bb065a) (w 0xacc16981190ff6 0xebc2e684550c92 0x213c2e585c90486 0x21a444084b90016)) (q (w 0x46410841f18092 0xacc36f82d30386 0x7c40038001129e 0x12e4005884f08aa) (w 0x1e02488691102 0xae20f8c1970571 0xbba108c049064a 0xae60a982b3820a))) (q (q (w 0x236c0f882111156 0x11d433884df0fb2 0x21a4005884f0b8e 0x1242e68007056e) (w 0x1ed408281648577 0x1f6446d87fb1b3a 0x171c33884df08ca 0x17340f882111156)) (q (w 0x124434800b109e 0x41406341658576 0x19c426f87d911b6 0x7c2063c5cd0b8e) (w 0x9c37e42bb88ca 0x57c6ce82111bb2 0x19c426f82bb08d6 0x29c409583b10b8e))))) (q (q (q (q (w 0x213c43482e30f6a 0x59432482b10016 0x1242e584550b9a 0x31c4554165800e) (w 0x246408c81f10422 0x1c0b282210f6a 0x2c024884f10d2 0x200432787e8800f)) (q (w 0x202c32788368017 0x31e35085908093 0x144c00541658b4a 0x3a417a41f1800e) (w 0x244c0e3889d04b2 0xb3c0fa81f9056a 0x84648586751c72 0xbbe00382bb8c9e))) (q (q (w 0xdfc43388931285 0x5945488590865b 0x11d41bf832d0b4a 0xe9e257894c865b) (w 0x219416585e90659 0x217432586890d0a 0x1c4378691074e 0x69425981748597)) (q (w 0xebe5608866865b 0xcb43d18125131e 0xe9c42e82cb0763 0x21bc43887e90d22) (w 0x1154003804905de 0xb2c15d816c8597 0x5b627a80070092 0x23dc15dc1db15c9)))) (q (q (q (w 0x142600387de8973 0x7c40b687c70c9e 0x2b9c400416d81da 0x2a287c00703e3) (w 0x1fa2005c00715ce 0x16944a8451395ce 0x15ae4e988628a97 0x1c177864f0fbd)) (q (w 0x1c4c69d42ef81da 0x31042a583ae8ae7 0x1c43784550232 0x3b422a83b110ba) (w 0x1fa442e800710de 0x3b41658691074e 0x15ac438800710de 0x1240b6800b05de))) (q (q (w 0x2c17787c7000e 0x269a005c0070092 0x383c235416d89be 0x15642ea8de10dba) (w 0x246422a851108d2 0x223c45885a711ee 0x5a415189070f2a 0x194c11d823511da)) (q (w 0xc344c08801038e 0xb4c167811900a2 0x3f4087889d03f2 0x20dc00582070422) (w 0x1424003850f1216 0x1a441d341698c9e 0xb2e0b485128423 0x218c177c50113a5)))))))) (q (q (q (q (q (w 0x1fa4553885d0422 0x1fa21d3c8710c96 0xb2c1d343b198c2 0x1c0b4886f0016) (w 0x5a632988ec8017 0x2c16f82d710dd 0x2a8c400400b800e 0x2462165c007110e)) (q (w 0x2c16543a789fe 0x143e300858c8597 0x10d42a5c4e91021 0x16fe2aa85511ac6) (w 0xad411d80fd175d 0x16fa2e7c913040e 0x348447b45bf8d26 0x181414f89fb0b42))) (q (q (w 0x17462ae80070d26 0x2dac10d8c410b1d 0x1a4c2ff85a113f6 0x46469088f70aba) (w 0x241a300c0071162 0x6fc0e38601155e 0x11d40a98105056a 0x1c45883251216)) (q (w 0x181414f89fa82a7 0x152a300c5b70d26 0x1a4c6048d63168e 0xae40a946a18b6e) (w 0x54e165800b08ea 0x174415cc18104b1 0x241c15a81c701d6 0x22743ca8137111e)))) (q (q (q (w 0x24404280971002 0x20dc08281a502e2 0x4ac49945d1800e 0x148427788108d97) (w 0x16fc2ab86df8a4e 0x16fe0d386930896 0x3b415a81bf155d 0x16fc48389870dd3)) (q (w 0x1eec25d86cb0f2a 0x118445883250ba2 0x1746003890b08ea 0x1bb66a183f51461) (w 0x1bf62ed8c130da5 0x2ebc030831d11e5 0x3b407e8205130e 0x11d423082b50b9e))) (q (q (w 0x1c042db8913040e 0xacc47b85590dfa 0x69c3ca8b6b000e 0x13d4288850b0d42) (w 0x1c2ae847508c2 0x18022e7c6930566 0x221c11085cf048e 0x1c15987bb0aba)) (q (w 0x17544ee8c1e8b9f 0xad40768d9c8c03 0x173c4838601037e 0x174415987bb1002) (w 0x242c005888702a6 0x20020a9c0070596 0x2384159c4df18c2 0x54e2848153000e))))) (q (q (q (q (w 0x20020b4c00702d1 0x54c0b442cb826e 0x16d434a866082a7 0x14265108a5a82d3) (w 0x27ca0a9c64f02a5 0x17e41d945cf89be 0x2abc2328af88ba3 0x1a8618089148c03)) (q (w 0x138c26d86ed1231 0x15ea37ec12b08aa 0x1b4a380c5ef03d6 0x2e2c43347038bb2) (w 0x21c2386ca0b10ca 0x198434881318262 0x21b42ea870d0b4a 0x21bc43184b302d2))) (q (q (w 0x34a2386c865000e 0x21643d1870d09be 0x54c432885d0016 0x1c4e2d283ae8e1b) (w 0x762390c13110b1 0x1cb612d8165001a 0x1c821d7c3af10b9 0x34a390c1530016)) (q (w 0x1864144840d00b2 0x8f2069c5d50c36 0x34a396c23b0e5a 0x223c3e3877f034e) (w 0x17a4396815310c6 0x20141148c9310da 0x1c4c23a8d2110ce 0x2c42c870d0256)))) (w 0x1a4422a885d10ca 0x54c43788630e42 0xd3800e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,38387305887874955239481399),(3,8120885333),(4,828762948092764295),(5,824251647655600213),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,85771705958532),(24,7969822190145161576581),(28,574473094970082794893888102536),(36,1335416),(41,9408911456361258516642),(44,13825794191),(46,7969822193993922060423),(62,3911137635074149244974),(89,572019282331172911),(99,8560329699376321839238),(105,4624884621265118323087618689654869),(114,22541666254865),(128,117110136283270),(134,10268876884),(138,69825297047574),(139,954862087519248519),(152,139650057035831),(156,98964570038297),(157,418877101442646084),(159,8523276335),(169,6789217063573515853909),(170,968375087236669593),(178,75264155630653002701127814),(180,9187564039927108141225),(182,69825498636373),(183,596747854320938922644857962632),(193,999920078253432979),(203,7181475908),(206,423372451913834515),(216,1013431976378949785),(217,1116994424628510761),(218,53332488560657),(219,88255754250945482495164420),(220,490936345016475718),(225,160531382312964),(226,160535408844804),(234,8707908163811694452869),(235,572024230469156911),(236,1026919682631049348),(239,53882177339442),(240,6789217052029113639004),(243,454914145604223053),(247,10846928735012546469894),(248,136347965653079),(249,10847144912193109417990),(256,819750800968704134),(257,1035923583082487942),(258,1035927981531652230),(260,4058770141607484596265),(262,52232104517700),(264,9408960997607635091625),(271,8892344063958369771673),(272,423386199433338905),(274,1071983720276738217),(275,51682885427231),(276,1148554810150944999),(280,3221610535),(288,824258248953856148),(290,26911522862),(294,114903864606728),(297,981897982156112018),(299,98531217785703672605704233),(300,102266259734690),(309,463901001477644326),(314,119860593524916),(316,69826371133527),(319,77380144857960215047700649),(321,1148548761762783375),(322,1153061707239252167),(341,90717293437029),(343,572019281593294921),(345,1116958684795822165),(348,6420241645857810899091),(349,752157769398411337),(350,2324537477657939615752),(355,1121527164670107745),(357,1116958684124471319),(358,6789163018732612681777),(365,136901613240344),(371,69822679760934),(375,53332153114655),(386,32040113293506474567868462),(396,887298196832829572),(397,896305396087570564),(406,75263934134592488791523476),(408,97926976295376985558392836),(420,954875284611965060),(421,1026932878649892996),(422,1026937276696404100),(423,1026937276964839556),(442,8191327264457945718919),(444,963883583378350214),(445,1035941177416278150),(446,1035945575865442438),(449,123705863905296),(458,67627347927078),(467,572010484829167638),(469,222108462866487),(470,123707139039385),(471,8486403092793753485334),(472,98962556813399),(473,1837526928123871308),(475,923326993851793540),(477,734156016010969188),(478,932334193106534532),(480,53332152868895),(481,986377388634980484),(482,3911146643922805686318),(483,119860593524899),(490,876644),(493,9445818464106941358256),(495,586853704731496090487578239174),(509,1085493417432424617),(513,9445881510102470025350),(551,62128782958640),(559,5704917069),(577,19663765550),(596,977380083239649352),(604,74961887070548030472773705),(609,824258248752439446),(619,88859811120683203371794438),(622,53332018856013),(626,32040076413534074370113612),(644,508966138299514948),(647,1085495069048692902),(649,12080635991),(651,222109872504895),(654,378340303393955846),(662,6510190609),(664,222108462800937),(670,56630687752199),(671,56631426015279),(672,53331481927688),(677,74961702846348959168045176),(685,1153061707239112815),(693,123157382676565),(697,133711428365661814103054794756),(698,981897982156013608),(702,436889300592959505),(705,1076488417469587590),(706,999917329071677590),(707,34156250058735829096448076),(708,47834460635158),(713,10773407501334171942916),(735,631424382328704119409340457080),(736,614090803816425121863823589542),(738,7583809583),(743,454916894383292489),(744,262470492295739762519723646982),(747,34156176271758434746613806),(750,1639371844329701452),(754,131957301805228),(755,130307430383788),(764,1842018978516606982),(765,13503584177088541343790),(766,13503584176538181550126),(768,4169450604949156429845),(773,1080995317645164718),(774,1144046262788145326),(789,477406851953369092),(790,2271810629665761323893946283327497),(792,14026547285),(820,32946955245681382145564691),(822,508963388110798895),(826,631407153032656616115714408596),(837,101167217795220),(844,391858252457369607),(847,213856219611140),(848,8523595823),(849,216055242866692),(850,33853944816854227697123404),(851,4095641094161963606038),(852,26106216494),(853,222652312633348),(854,88520954478622),(855,224851335888900),(856,59380406575172),(857,88520953937936),(859,98962422554703),(860,15033204832),(861,88859848212345678522023959),(862,3318029),(863,3186959),(864,3318031),(866,9408668240540165521570),(867,7583752239),(868,3318037),(869,391853303446839313),(870,77380144848953015792959657),(871,3252503),(872,69218382694824703269986375),(873,477431043759636526),(874,3350807),(875,3318043),(877,3219749),(878,3252517),(879,77078171598925696362324088),(881,3350821),(883,3252519),(884,6789217032786854576149),(886,171519927146443693482922404675263320539161),(887,26374651950),(888,218256682410002),(889,26575978542),(890,6863013048721104756898),(891,27112849454),(892,27448393774),(894,2555846082366090131044342962569241),(896,508963389318815791),(897,4169455111297898758190),(898,1751958535203831884),(899,1769972933713313868),(900,463918595878076423),(902,564561110994277122554832003096),(903,32040113293506474567524369),(905,616564566134700951755914027030),(906,3252549),(907,3318085),(909,56631425687559),(911,3252551),(912,9371774744691735191637),(913,3318087),(915,1824016129241759820),(916,88859848225856477404135430),(917,1783483732595425356),(918,338959789750933655956196196517401809174664),(919,279253416822579247),(920,12147581012),(921,815235105438089240),(924,65894390187793823386845316),(925,3318097),(927,72846082459332233862955144),(928,572024230469533775),(931,262470492295739760873408970758),(934,80273342496875),(936,756685010740740136),(937,1026900988382969956),(938,900800198816596040),(939,954843394345042004),(944,1143994578694602878),(947,1080944183911415920),(950,963850593599782998),(951,819735405523927094),(952,1035908187637710950),(956,131399223705680),(957,657604719426961424),(961,8892371098750474723463),(968,123616465476733266517180420),(974,70124486732196270763475077),(979,684627416702812184),(987,4685981961960171290686),(992,628948502250182907256033116336),(997,1008886589873487968),(1014,80273342496798),(1026,140204444623079),(1030,77380144799410671112683673),(1031,98965845491844),(1032,1117012568181407864),(1033,7268841412844082880644),(1034,72846340934452039239540872),(1042,9445746396616225054880),(1046,77380144799410671918325920),(1048,414377899861377029),(1049,64987179224159200287596694),(1052,10201366552),(1056,9150409303414520447096),(1069,47832447205407),(1081,1148541615004549255),(1089,3911092574885196767238),(1093,4706083584322330999130647692378244),(1094,508962288129409041),(1095,62129185562641),(1097,1035937877538299975),(1098,14647138180724011745284),(1099,14942340133497879494687),(1100,1080990366486749295),(1101,9371972920119111884869),(1102,1116972980930379896),(1103,139650191056927),(1110,62129655382033),(1119,53332018872340),(1127,69825297244231),(1134,454910297179234340),(1140,1044962120432017543),(1152,50583374045252),(1158,463922444504809545),(1159,828761848849604741),(1160,15053020596840490975308),(1162,8523595838),(1163,69825297047583),(1164,51682885672982),(1165,59379802611780),(1167,112163407962244),(1168,436896997308620825),(1169,1148536666665377990),(1170,463909248217432086),(1171,69825498374175),(1172,6510329933),(1173,923346236043640980),(1175,47832447000596),(1176,572024230469492798),(1177,40133852315665),(1178,572017629976780822),(1179,8560329690579020873862),(1180,51682885394454),(1181,68010194893611054185111712),(1183,572004987136565279),(1184,1013428127551529110),(1185,60480052568134),(1186,977365239832772680),(1187,977380085454241864),(1188,1580821749363753036),(1189,101715094208552),(1190,9445854480807251869865),(1192,1044962120432017577),(1193,8560329699926144901289),(1194,1040449724912705683),(1197,9408852905719019782279),(1200,1121528813467541688),(1201,977380085454536776),(1205,83017289097254),(1206,7933005284632488460420),(1208,972895730502123655),(1209,1564720),(1210,963872035351216168),(1211,101715093667880),(1212,8560262140434176327816),(1213,77077913371508819166044296),(1214,977365239832690760),(1215,8781695141206178586793),(1216,1148522920622260386),(1217,725165861937872926),(1220,69825498669118),(1221,9445746396066468855963),(1222,77380144857964063808397509),(1223,1040432681274646678),(1225,77380144799411771630887057),(1226,689133764974657566),(1227,101166009729078),(1229,77380144799411770624311449),(1230,7583809577),(1231,69826572116009),(1233,65289410679057909577621637),(1234,116553870204983),(1235,69825498677335),(1236,277332120402588647808677019694),(1237,1026919679275180124),(1238,8523218975),(1240,47831507476487),(1244,6789217026189516513348),(1245,8523276336),(1246,495452588020785190),(1247,486444291267928132),(1248,454910296977907782),(1249,12080635952),(1250,463922444504834121),(1251,123151745278007),(1252,8523710556),(1253,62128917299273),(1254,14966071388),(1255,1153061708312092757),(1256,1080924390957080656),(1257,6510329941),(1258,14966071381),(1259,454914145604149268),(1260,1080989267109191734),(1261,62128917282889),(1263,77380144857964065150599372),(1264,4169401049959085973529),(1265,328789163828887577),(1266,16711581780),(1267,1153061708313141463),(1268,47830836387848),(1269,360328107062009881),(1270,10133643272),(1271,118761685434463),(1272,328801260268757017),(1273,454914145604223049),(1274,14026547292),(1275,16711581796),(1276,218254266122244),(1278,40134926082068),(1279,98964570120287),(1280,98964570120284),(1281,454910296508121096),(1282,6789217026189516513353),(1283,1080989268317151304),(1284,22541666271249),(1285,1026930678283542597),(1286,105015575691437),(1288,10133643284),(1289,8412616117598292582454),(1290,67076383940677),(1291,15053047628335000698926),(1292,1450046),(1293,508960089106333764),(1294,59379802611732),(1295,7248511027),(1297,1080962873125732425),(1299,122060287959063),(1300,98959737692183),(1301,515045322516465967765447049350),(1302,8117288054694178070661),(1303,436895898602676292),(1304,391858252256043033),(1305,810701265079681049),(1307,9999425558),(1308,30238247550983),(1309,47832447107103),(1310,69826572001311),(1312,9194119190),(1313,391851654179504150),(1314,47833453846550),(1315,391851654179504153),(1316,1157562006184059030),(1317,14966071376),(1318,62870636653085369849487502),(1319,7674552683927042113669),(1320,72845455238512379174199438),(1321,139646432895024),(1322,69825498677279),(1323,69825498619935),(1324,60480052420678),(1325,67077793423452),(1326,8523595831),(1327,8523595807),(1329,311992929939422362203222278174),(1330,8301940153461960220805),(1331,9408924968811891458255),(1332,999917878961954969),(1333,1148548761762783399),(1334,125351909761054),(1335,98964570120277),(1337,572024230469419055),(1338,69825498636343),(1339,495452589698629654),(1340,572024230469492830),(1342,117657945956485),(1343,8117346603139205333137),(1344,436899747094741069),(1345,1013430327178879174),(1346,972895730301067411),(1347,9150553435095270719608),(1348,136895506604054),(1350,60480052568102),(1351,378313914779222020),(1352,109413756493959),(1353,101167217672229),(1354,1144046262788087982),(1355,572018182484344908),(1357,98961885175831),(1358,69521204589656107308613785),(1360,968375087236718727),(1361,69824827285535),(1364,9445881511752878506183),(1365,77380144799408473029337248),(1366,140754602934383),(1367,62129185521700),(1368,101167350997015),(1369,9187564043226247266488),(1370,828761848245624985),(1371,508946894630821896),(1372,508946894631018513),(1373,463922444504735766),(1374,1013431976379195542),(1375,7583809553),(1376,463918595878494230),(1377,127558852092039),(1379,8302021240249378193558),(1380,9408852906269715513494),(1381,1040432681274491015),(1383,2324505951910792208401),(1384,824258249356419222),(1385,1148541614534877334),(1386,117659959222405),(1387,140202631618623),(1388,131951059410985),(1389,7248502869),(1390,508966136420106257),(1391,9408668240540165488790),(1392,72846082459336082153635976),(1393,56631627399206),(1394,463926292795432998),(1395,8523538463),(1396,9187518998432538239112),(1397,8523726910),(1398,140754602934335),(1399,69824827342879),(1400,824257698124193924),(1401,1071984270166646953),(1402,1148550411634270377),(1403,14315051745353585434628),(1404,59380406648868),(1405,32039670540121858879045636),(1406,62128917225545),(1407,62128917282893),(1408,3911128625126249693230),(1409,3911173636930649866244),(1410,1787959290313760772),(1411,15053052129185513554001),(1412,64079746868077093224218708),(1413,495452590638030889),(1414,53332488708127),(1415,7584178224),(1416,6778691661),(1417,108312969494662),(1418,876636),(1422,34088551653395),(1423,53332421550148),(1424,69825498669141),(1425,98961885175828),(1426,53332421550111),(1427,46731324760083),(1428,45633893752854),(1429,30238650343444),(1431,136347495424055),(1432,62128917225549),(1433,56631627227183),(1434,463926291654434857),(1435,117653515984944),(1436,1148536666665377993),(1437,572019281996062790),(1438,62870636594536924620849285),(1439,69822679752751),(1440,3726625152843020312601),(1441,62871559003799854209179781),(1442,1787975784061984793),(1443,9408924972660719100111),(1444,508966137896763471),(1445,40134926082070),(1446,76774722469722402436710526),(1447,62129185767492),(1448,6510256208),(1449,98961885175816),(1450,508962289740324900),(1451,216198623388565511),(1452,69827176046639),(1453,69825296998447),(1454,9445818460806795624557),(1455,486444287844851717),(1456,277330608876325199904686833680),(1457,277330608654923736974124187664),(1458,1040453574210543817),(1459,9408956497308086419646),(1460,999917329072070806),(1461,1153061708514517214),(1462,55531042119757),(1463,30239321432071),(1465,463909248687333417),(1466,30239858483222),(1467,46731995848709),(1469,59380540940324),(1470,6778658893),(1471,9150490359409638965264),(1472,262473817100029646078455365636),(1473,243222418632523780),(1474,56631426293839),(1476,77380661380308928101482672),(1477,59380540940356),(1478,1071984270166909129),(1481,1085498367583903945),(1482,1148550411634532553),(1483,56631627014151),(1484,454889953395154949),(1485,69827176439887),(1486,436892599463755784),(1487,55531578884132),(1488,1153061708514443471),(1489,22542538678277),(1490,1026937276494618756),(1491,13429779186394455572556),(1492,972895727079120967),(1494,360328106927792153),(1496,572024229395554366),(1497,3221610527),(1498,1148550411701772454),(1499,222108462751785),(1500,8523218991),(1501,981902380337037398),(1502,14757962747158930505758),(1503,1148550411701772486),(1504,30239120154649),(1505,972895730502393991),(1506,9445881505702342918306),(1507,50583642480708),(1508,454903699236519941),(1509,56631627382820),(1510,463901000940683272),(1511,463926292258414633),(1512,1040453574143418569),(1513,15052930516600733884422),(1514,999917878961037335),(1515,70126220906306276918108296),(1516,72846304000439192561197192),(1517,6510313551),(1518,8412530502476195242009),(1519,1148554810352263390),(1520,62129185620016),(1521,8855446076609772716231),(1522,26391030702085),(1524,122060219670551),(1525,508962289740324932),(1526,15053052129185513570394),(1527,70125667467949770584162437),(1528,8560262140434175893637),(1529,7248511067),(1530,8523395679932774949014),(1531,574473094970082794893887996036),(1532,8560262142083443769477),(1533,574473094970082798742581878982),(1534,3691380767),(1535,9445881515601102094542),(1536,7969916788280344584325),(1537,8191327264457543311495),(1538,554001033517957166),(1539,8523726942),(1541,8117490718327281189009),(1542,104465954168995),(1543,53331616145476),(1544,8412548563055132721192),(1545,3154370577),(1546,56631627333679),(1547,463924644064911433),(1548,55531914502212),(1549,55531914502217),(1550,218255742771204),(1551,30239925461017),(1552,1116958681976848409),(1553,12027664488512367419431),(1554,2990405),(1555,33853944789819434585333764),(1556,56628540227631),(1557,56631426162767),(1558,109406776270916),(1559,906210194052750820848292970534),(1560,8560118005452541853745),(1561,14462814868921438027822),(1562,1153061708313141455),(1563,77077913394052657503928489),(1564,53331683303455),(1565,1148538315999994054),(1566,1148550411634417862),(1567,454914145603756037),(1568,122608969900183),(1569,53332622778385),(1570,77379554490087314904653984),(1571,69826572509278),(1572,1035950524204638342),(1573,62129789771824),(1574,65289410679069454651039877),(1575,6789217026189180969033),(1576,77380661344274631443931270),(1577,1044961020786016365),(1578,77380144830940816776732848),(1579,7969822202789545279623),(1580,65288783476248604302254213),(1581,972895730301067417),(1582,9408961006405808750776),(1583,508966138030718993),(1584,53332488675359),(1585,62128917282833),(1586,8486475169636828758150),(1587,508963389319012425),(1588,572019281996005438),(1589,18777495625973131563187436888925708319),(1591,7969822190145161560199),(1592,8560194581487600410695),(1593,30225949719762040749342724),(1594,436899747228942367),(1595,53332153073695),(1596,83722024154955344087973961),(1597,2150168177918503742550628840448004),(1598,62129320009796),(1599,32039854985043495910416388),(1600,75264192600710592740270276),(1601,454917444139032612),(1602,77380144848956865694474416),(1603,486444290798026772),(1604,6510305367),(1605,262474420455999671844724588548),(1607,77380144799411771564171424),(1608,52232909922324),(1609,1153061707843379407),(1611,30238650343432),(1612,4161085457),(1613,77380144799411771899830473),(1614,77077913344508114605703313),(1616,8117490718327281188997),(1617,9445881516150522241214),(1618,65289410679062857111486612),(1619,66498889792906709446082693),(1620,77379554490087314904318097),(1621,1148548761762881691),(1622,7181320242),(1623,131398552535110),(1624,1153061707239088283),(1625,69827176546359),(1626,122060287959175),(1627,62126098292767),(1628,67626743906372),(1629,118761685573767),(1630,77379554490089514531528857),(1631,68010268698602297154412704),(1632,30239321481233),(1633,968373436022988947),(1634,77380661308244735987212496),(1635,62126098210833),(1636,1148541614803345562),(1637,62129789542417),(1638,62129789599785),(1639,119989060571853808136765446),(1640,72846304000435343800713412),(1641,9150634525732254580777),(1642,77380661380308926557970608),(1643,69521425955105635424600198),(1644,53332018872388),(1645,91812442480648),(1646,824241197932486664),(1647,72846340934460285912645768),(1648,70126220762173494038659208),(1649,65289410679057909309161607),(1650,65289410679070554162667655),(1651,68010047175511386971357332),(1652,896271856888840265),(1653,100616455241776),(1654,1148550411634614494),(1655,13503584177088541343783),(1656,14831853662),(1657,70125667467947571225632921),(1658,101167351906367),(1660,1564849),(1661,1148541614467260566),(1662,68010268698602296885641361),(1664,69822882502617717389164677),(1666,981901280825409620),(1667,591805464962424588981524570308),(1669,9445854480807251861673),(1670,981897982155882520),(1671,1013429776953188487),(1672,423386197889835030),(1673,423386197889835033),(1674,18611342114118500549486968396732039176),(1675,41210611658986026705897795244264685713),(1676,8560068465856640852101),(1677,8302034750497363517593),(1678,1040457421293019305),(1680,463918596079820822),(1682,1040435979876753577),(1683,391853302507364377),(1684,454914145738465353),(1685,47833453633555),(1686,463918595274121235),(1688,495452590436966473),(1689,495452590638293065),(1690,391843405828882440),(1691,77380144799411771899814089),(1692,77380661380305078736593041),(1694,423386199231766547),(1695,70124486763719268796407943),(1696,9371914347487110922366),(1697,311992929976338370547801489438),(1699,508962288800735305),(1700,8043708269822869651590),(1701,47832447107091),(1702,67075914219597),(1704,108097937136992260),(1706,65289927187903518518485139),(1709,508960090045882399),(1710,981897982155816976),(1712,1148541614467629206),(1713,77380144799411770892746909),(1714,62127776063527),(1715,9408924972109151125670),(1716,688320656035437137980463185938),(1717,999917878961823879),(1718,67103352950413652806238343),(1719,8523409192380991725769),(1721,409875400349704217),(1722,30830486416546749686530052),(1723,62129655373895),(1726,267427088746545632187410620462),(1728,1071983720276877513),(1729,477406850476720132),(1731,7896107245602079424593),(1732,1071983720276615337),(1733,21762140573662811898560516),(1734,3910952963297755062278),(1735,508967237542551600),(1736,1008926177124515936),(1737,32039854985043494433767428),(1738,495452587550883862),(1739,999917878961954963),(1742,47830836387860),(1743,1044962121572753543),(1744,64987179116064012466552977),(1746,14610298741271156154444),(1747,13503521126143398363185),(1750,990909029500002437),(1751,1071983718196240553),(1752,454910297112125460),(1753,130857387474983),(1755,14647043587536429703177),(1757,32038563568823906645196804),(1759,8117540287059636330629),(1760,968375087236694169),(1761,7969822190145161552008),(1762,1148550411634647238),(1763,69826572509246),(1765,463901001410486280),(1766,3911137636723550945326),(1767,104465954168871),(1768,8707894637619850805385),(1769,222104033468420),(1770,62129655382057),(1771,454917444138770437),(1774,77380144799410671112659097),(1775,423386199232012307),(1776,1783483732796809294),(1778,463926292795170823),(1779,217710416355359),(1781,67077793497165),(1782,4381493223491685054086858595696774),(1783,495452588557656105),(1785,30238247649299),(1786,391851654649405465),(1789,3911169136079868846086),(1791,91816603738213),(1792,10773353456489376055300),(1793,16107003945),(1794,4095654615407280095295),(1795,855784546662424742),(1797,3911029528889869533223),(1798,1004372540053184550),(1800,1837530777488466014),(1801,160531382312981),(1802,70125630574459423940616337),(1803,8486502191785355886792),(1804,572013782222954537),(1805,25994783138088232987705348),(1806,9371783759592135377046),(1808,4169441591702118301745),(1810,6107603012),(1811,24629821486),(1812,55531444805705),(1813,24495603758),(1814,1035941177416278183),(1816,7248535643),(1817,14905446633252745166873),(1818,1842020078028251140),(1819,463904850170945558),(1822,508963389520388169),(1823,98964570103895),(1828,6641575533350331662436),(1829,360328106927628293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cf627484ef0039 0x1cf42a984f50441 0x69c046840d101e 0x223c3e3877f0c32) (w 0x218c348800b10b2 0x1754003815310de 0x2b0c649886d0bd2 0x34c1d788050452)) (q (w 0x4ac38987210d22 0x219400588590e1a 0x1154003886f10ba 0x21942e7815310c6) (w 0x192c0a9885d08aa 0x34e0a9800710de 0x8f2098c2110261 0xdf400680611116))) (q (q (w 0xc741d283a107fa 0x16e422a847508ce 0x1862108c00710de 0x119c18e83a5081a) (w 0x175410882c70bd2 0x21b426f845510ca 0x16e433088710d1e 0x5b4325800710de)) (q (w 0x258c04e813110c6 0x2c42c800710de 0x5b6069837f02a6 0x34c003813110dd) (w 0x34e005815310b2 0x11540698cd910c5 0x6dc436413182a6 0x1b743c88867100a)))) (q (q (q (w 0x4c41958da50766 0x22fc27e80ef01e2 0x81c22a8c890a6a 0x21c426f800710de) (w 0x4ac0698863074e 0x2c42c816d0f46 0x1c43789f702a6 0x370c40740d382a6)) (q (w 0x2002098c1a51346 0xb940058887127e 0x1e520a9c00701a6 0x22c425d85bf0d96) (w 0x242c470847508c2 0x5b600387bb0fbe 0x17fc13f82230b19 0x322a108c5b70d26))) (q (q (w 0xbec595870901e2 0x5b410888f71002 0x1eec095890b11c2 0x5b622a800705ca) (w 0x18020f4c1e90589 0x175444b86e10386 0x1bf448c821181e2 0x1eec49784e30256)) (q (w 0x38c43764221800e 0x8462ea84550422 0x17540958a1f0581 0x252c3dd8221165e) (w 0xb940058887040e 0x186a110c00701a6 0x241a111c61f07e2 0x252c0a9816d0442))))) (q (q (q (q (w 0x23b40058887040e 0x54e06982e5000e 0x34c17280070565 0x9c235415382a6) (w 0x54e329815282db 0x17e41d983530715 0x344a110c4550d32 0x1a42fc83b3041a)) (q (w 0x119426d84e30442 0x21b455182108443 0x13542a684450fd2 0x88442e84af09c6) (w 0x13d4003886f10c6 0x88628988708423 0x21bc43182110d22 0x2164003894b0f46))) (q (q (w 0x54c103800b01a6 0x252c3d1812b1232 0x1c0058859040e 0x4ac0ae815301a6) (w 0x2164103894b0f46 0x219406980070016 0x7a42fc421182a6 0x142c28883b30da6)) (q (w 0x4ac22a81e70fd2 0x34c42c894b0f46 0x1c0a982070016 0x81c4a587a31a26) (w 0x34c003800b10b2 0x1154108846902a6 0x1fa2069c15310ca 0x216406981e785f6)))) (q (q (q (w 0x21bc32581530016 0x137c005c00702a6 0x2e0a9800b0762 0x30b2069c4b302d1) (w 0x13bc2a54153881a 0x177c19c856e83d3 0x148429388108423 0xebe27a8b6a874f)) (q (w 0x94a25dc4b51299 0x1dfa129c4e90e7a 0x16fe0b0854b80ea 0xa3c05945cf834e) (w 0x57e034815e8c03 0x2cea34ccd770d75 0xc7462946bb86b2 0x7441a0856e8d97))) (q (q (w 0x7ec0b246ed8b62 0x1bf657387f482cb 0x812384ca910635 0x8fc11d870d84ee) (w 0x1c862cd8ce08e27 0x17723a1c4e31601 0x27e46f347499c56 0x1e3621f85568e97)) (q (w 0x1cb2069c2e901a5 0xb7c0fd81651586 0x12ea0b2c64b0b4a 0xd7c6c944bb85d2) (w 0x7b46c1472d86c2 0xa8c14e82588f23 0x1ad636d86b4853b 0x317a36dc28f0c3d)))))) (q (q (q (q (q (w 0x12cc2aa47d98532 0x21b44b0885c8fb7 0x21c44e47e390c6 0x4c00c87548ffb) (w 0xf7c31d4809803a 0x145e28b831687bf 0x19e23fec0930ff9 0xd40c94679952e)) (q (w 0x12cc0d285569033 0x20861e087e8903b 0x28b22c3c5ed0b0d 0x1ac10b48298206) (w 0x20fe24c8d6e80d7 0x29a2428c529091d 0xb5c4c7486b892e 0x8462d582109117))) (q (q (w 0x34e2448c2dd1a7d 0x116c6b948978d26 0x19d616b8674917f 0x175a381c5c70e05) (w 0x17242c345d78b8e 0x9ae0f5826a8b0f 0x34d2098c4b10261 0x21a400548f380f2)) (q (w 0x241603a816291fb 0x244e21c84310025 0x5ca48cce270bf9 0xe54498491d8116) (w 0x21cc00e8d48925b 0x24c629388738a42 0xe461c883d70691 0x24f60de8bb51075)))) (q (q (q (w 0x45a49fc1fb0d89 0x1e441e4117834a 0x253e18187e6929b 0x64a0f9c04503e5) (w 0x2ef24abc0a50222 0xc6c4a84245848a 0x116c6a3872a92a3 0x203a4acc47d112a)) (q (w 0x7418c40ff81fe 0xd1c1a183c70032 0xd1e1e5838a8687 0x11f24aec1830039) (w 0x4d444a495f88b6 0x11746ef496393f2 0xa5414c877c92cb 0xb740a0898e8efb))) (q (q (w 0x25a637c8a1692cf 0x28324b7c1bf16f5 0xaec1674985848e 0x261e2908b6a8577) (w 0x2b924c8cd271161 0x26661ac84811562 0x26860f28359148d 0x37d453b82f70ab5)) (q (w 0x10c42a649af8256 0x216c3238ac09367 0x13d424049b5826e 0xc5a4d7c12b135e) (w 0x277618089b78516 0x84a150c2a104b1 0x2641ce41f383e6 0x28360f28d9493f7))))) (q (q (q (q (w 0x225644a812f12c5 0x258e2f6835f1285 0x2562507c10708e5 0x12ac652495986a6) (w 0x288602289f8942f 0x28962e48d3311e1 0x27462e385c913a1 0x2b9438382711865)) (q (w 0x26ba512ca251a66 0x9c2b649af86b2 0xd644f84a2d804a 0x283e2558a0e946b) (w 0x2b02215cabf0855 0x10ec0094a3f9652 0x1bc5e444338866 0x298622e8d3c948f))) (q (q (w 0xe2a538c1a719f9 0x1d14351832300de 0x17241fc851b1a86 0x29dc24082fb08b6) (w 0x4ac29e8a3f1462 0xde2191cd2d06b2 0xde62c5858d00c2 0x381a28dc9590901)) (q (w 0x1aa437d453d83f6 0x246430c46fb8536 0xc945f545d78bae 0x149424c84868e8b) (w 0x28c6329886892b3 0x240c2928ced11e1 0x154e0d38552947f 0x8d253dca3f1c05)))) (q (q (q (w 0xa240fd81cd05ae 0x23ec7018b0f109e 0x23c40b08a3f00c6 0x9060e68240947f) (w 0x236c58a84df0e61 0x23c4445884f14f6 0x169c2c84731919a 0x108c4e84a7b86da)) (q (w 0x1a0c2c74a8b91f6 0xb243444a91891e 0x2a6624d85250cc2 0x213a54fc325032d) (w 0x3b446d8bdd0482 0x1ed43a6815d147e 0x4640a4814b029a 0xf542ae88690e62))) (q (q (w 0x15e2120c8cd1102 0x121c1a885cb0b92 0x1e42b943d58a4a 0x4640ae816101e2) (w 0xd743fd8b27091e 0x90c2bc857b06a2 0x22f445585cb0b92 0x14941ea84910932)) (q (w 0xc5c0e982cc8ae7 0x2f7417b8981109e 0x76c4348653059e 0x172c2e4882f0af6) (w 0x18c0a5814d0e9a 0x236c440811902c2 0x233448182410ae6 0x239c6ff82d283a7))))))) (q (q (q (q (q (q (w 0x22042e481d31462 0x258430541d38482 0x32d418784050b06 0x19843448685090e) (w 0xb3624d85250d22 0x137c45e865510d1 0x3582398cb150ae7 0x172c2e4857906a2)) (q (w 0x12442434a3191b6 0xb5c03c884e947f 0x1264455886902c2 0x28c4440811907aa) (w 0x1ed40e9873111b6 0x74e1208903119a 0x14d2120c14919f5 0x236c53484f50ae6))) (q (q (w 0x137c58a43d58482 0x236c1ea8497117a 0x220448181d30482 0xc0c3fd41d3919a) (w 0xf562e485cd0cf6 0x15ce2e585c90af5 0x1cc624c8369090d 0x162a0e9c3d503a5)) (q (w 0x2a8c43043d58b46 0x7746dd48818fd2 0xb52552c2bf1463 0xf4c2ee4aa78292) (w 0xfbc321847a9563 0x16d462e4ac39856 0x108c63b87f0958b 0x2b9628087f0959b)))) (q (q (q (w 0x16342c580610401 0x2c0665a837a8403 0x2c5e0b08be90719 0x2c665058c8710c9) (w 0x2e2a4d9c5231365 0x148c3984b1b864a 0xd442f485c08e63 0x75e18481d68b83)) (q (w 0x2ca624c85231889 0x2cb61fe801906f5 0x1132597c5231951 0x1a3434484010c46) (w 0x5340a583188c47 0x584011815c96e3 0x112415380d496f3 0x2e3e58788fa970f))) (q (q (w 0x5740b180431701 0x26442e4b91987e 0x13641d94bab8efe 0x2e6c27f89a71252) (w 0x1bbc385830b0cc6 0x9c57d430b8df2 0x58c23684690086 0x11c2bf470b82ba)) (q (w 0x269e5cb8161008a 0xa36146828f16c5 0x360a5cbcb75062d 0xb145bc8161008a) (w 0x121a5d7cb1d172e 0x19543ab4bb58636 0x1f025f3c4df177b 0x1fc23e0c5a1186e))))) (q (q (q (q (w 0x193c0b24c0995ce 0x30b62598ab282cb 0x80c62b811700b9 0x34c16882d304fa) (w 0x1e1a08bc2e10966 0x39c0a84c338346 0x30de60d86d282a3 0x25420b4c49b02d1)) (q (w 0x7ec11d88910122 0x1642448c96705ba 0x254640f836d037a 0x259e295852904e9) (w 0x1c72622c4e9078d 0x17ea1b1c3630dde 0x38c70d4c539c4e 0x372c16282bf008e))) (q (q (w 0x315e0f2826b0a7e 0x1f9262ec1bd0b29 0x193c4074c6d85f6 0x5c008801b190f) (w 0x323633285869917 0x1dba0aac2d902a9 0x31b617b8aa718da 0x6f400b80110036)) (q (w 0x31162778c44992b 0x5c008801b003e 0x17942b78826993f 0x103422083911382) (w 0x12740d48c9f0a9e 0xd440dd82490a4a 0x16441278a9506e6 0x20d440d8ccb0ef6)))) (q (q (q (w 0x6c0de858d0bd2 0x209a124c0170022 0x1d1430c83890d96 0x92441181bb0846) (w 0x24f441a859106a2 0x17a440d8c9515d6 0x202a124c1bd0b1a 0x1d5412483918caa)) (q (w 0x20ac00d80170022 0x6f400b80c68493 0x1d5a063c82b0492 0x5c00d80110722) (w 0x4ee1e8813a8493 0x201c2d08e211069 0x17964178727176e 0x207c365c0070491))) (q (q (w 0x31b60de8c6c952b 0x6c00b8011152a 0x25264a48518992b 0x15442a786290d2d) (w 0x1f0c24e81a5188a 0x245449384f51046 0x2a9c3b786730cae 0x93c0de86730626)) (q (w 0x20ac62e837304aa 0x5c00880c7152a 0x18a63f28c950036 0x209c652c6531015) (w 0x153c20689c11953 0x149424e81a5188a 0xdcc1a889d31046 0x4400d801f18ba)))))) (q (q (q (q (q (w 0x117c2f24cd9802e 0x13ec28283170a72 0x27043a945e589be 0x202c2a7840d0ca6) (w 0x6c3e181a5188a 0x208c24e80170022 0x1d8466c84f50bca 0x92464a87e50c52)) (q (w 0x2a5462e835106e6 0x5c00887551056 0x153a2f2c0c70036 0x1dec1c18c9f0882) (w 0x149441a83c71996 0x6c2ff86071876 0x12742f480170022 0xbf4553876e878f))) (q (q (w 0x4400d8aeb05ee 0x209a314c1bd002e 0x186440385d50b36 0x20d44118423199a) (w 0x18a43b085ff078e 0x17a400b80110036 0x18a618187ec878f 0x1d523e1c2fd1269)) (q (w 0x160c00d8011078e 0x20ac06385e5002e 0xa5462540c7952a 0x1d4c41a8751078f) (w 0x6c2cc859f0b4e 0x25422f2c0170022 0x31c41585e50d96 0x44636876c8bcb)))) (q (q (q (w 0x179249ac0170036 0xdb462e45e58bd2 0x31c2f28a95154f 0x194441340c79056) (w 0x1b2c02445e58eae 0x30ac1aa83888d97 0x7a636c6d3152b 0x5c008880b020a)) (q (w 0x37415f4c958036 0x2bec4fc83ab1b62 0x306c1ae872b0e4e 0x2b8c2ac882f1c52) (w 0x123449a896a993f 0xd4464f88170942 0x7946eb8bcf15c6 0x156434582e30ea2))) (q (q (w 0x1dbc64a86530ea6 0x5c008801b0eda 0x31c40586cb0492 0x202c0aa879f0092) (w 0x44365876d0f3e 0x32fa063c0170036 0x1164234415589de 0x1b2e1bd8a3e8d17)) (q (w 0x17a433b868d1075 0x179233bc2f709ea 0x19dc30c84df0baa 0x444ed89cb0846) (w 0x1b4a2f2c0170036 0x20bc270866f1692 0x276c18b828f0982 0x17962f284231396))))) (q (q (q (q (w 0x19de18f85d91235 0x20ee2bd8c230af1 0x1b643b786c70d51 0x2f7440381c305ae) (w 0x206c00380f116aa 0x6ec40582b50caa 0x157406380ed105e 0x5c00d8011113a)) (q (w 0x25ae26c8bf2926b 0xc2a49ac9351951 0x24bc18b8c4b04e6 0x202c5ee8d9d052a) (w 0x31c2ae882f0ea2 0x6c00889351952 0xb5c4cb430b802e 0x5c008801b0ede))) (q (q (w 0x1f646c5811d101e 0x58c08c8043145a 0x32a42ea80c702ba 0x5c00d8011126a) (w 0x322c18582070bca 0x179627684728617 0x1f9249ac5251579 0x256430647e5983e)) (q (w 0x1cc41278aa706da 0xefc28f86ca954f 0x2d260038bbc8d97 0x381418b4bbd913a) (w 0xa546ea8c4b07e2 0x287426d8b11105e 0x28b46c14bf38baa 0x58c3638127023a)))) (q (q (q (w 0x28b62ea882f02ba 0x201c51682d70edd 0x5c008801b17e6 0x287c2328b4e97e7) (w 0x1f94611c5d50c8a 0x5c008801b0ede 0x2a9c2e1858c8fcb 0x118c0ef4aa7837a)) (q (w 0x2e2c2ac85871846 0x312c2f48aa70ee2 0x1f9416b8751052a 0xc2c411860f17e6) (w 0x322c3a98b110baa 0x77e00b80110036 0x3b45168a11132d 0x1d4c0dd81df056a))) (q (q (w 0x194c00b801b0022 0x6ee06386551036 0x22740dd8b49103d 0x5c008801b1916) (w 0x5c00d8011101e 0x77e24d84868377 0x14f43a98e3d0ee1 0xbdc1d5876f0ca6)) (q (w 0x1e43a8880f0e9a 0x3c40b080690d56 0x358408c815d01de 0x12743d389590eaa) (w 0x149451f8757176a 0x1bca185c1bb0636 0x27e41858317051e 0x3bc078816100d2)))))))) (q (q (q (q (q (q (q (w 0x1d5c24e87a702ba 0x28fc5da81190eaa 0x1d342928d6112b2 0x1d52185c1bb0636) (w 0x2f9c29a44639396 0xa3c59886d28a7b 0x2ed42498757062e 0x13d427d85051012)) (q (w 0x203c5f3853d13b6 0xc2c6c8874d0fda 0x6ec1e183b7077a 0x1f965928bec8a7b) (w 0x1f92404c5d90ce1 0x2f9c3f682ff0df2 0xef46c8853d0e9a 0x6ec18583c3076e))) (q (q (w 0x11ca185c6550eae 0xc2c407453d946e 0x1f9609187ec8617 0x1d843a682fd175e) (w 0x17a46d74a118616 0xc6c634867f0ee2 0xc5c14a87510376 0x28b627186768ea3)) (q (w 0x3c403486af0766 0x1d5c0ae816101de 0x364424c84910eaa 0x1fb4283850d0a2a) (w 0x13d42478bb50232 0xef418d83c30e9a 0xc2c3b081bb076e 0x28dc3148750946f)))) (q (q (q (w 0x28443b7830b0ec2 0x12842318d908c53 0xedc3148d0d093a 0x118e0dd83c3077a) (w 0x4640a481150edd 0xc2c3b0831b091a 0xef41db86291a1a 0x118e23181bb0786)) (q (w 0x141c6c8475189ea 0x123c5da8995093a 0xedc1de831b0786 0x1d843a8846308ea) (w 0xedc3148d0d0616 0xc2e0dd83c3077a 0x118e07780f10d55 0x16442c582810c19))) (q (q (w 0x183629281de8503 0x2274314c0070ead 0x2eec3278bbc8ea3 0xf0c1db83bd0616) (w 0x170a4cac80f0376 0x28462ca858b03f6 0x28de22d8e3108f5 0x2a9e3ab8655101d)) (q (w 0x222f2c4a70bc9 0x147c65a400985ba 0x2ef631f847e9693 0x14760b0851d02c5) (w 0x301a5f6c43d073d 0x27ca5f9c44f0be2 0x1db2611c6710c7e 0x1db2645c0f90212))))) (q (q (q (q (w 0xb0264ac141028a 0x37546174c9f81b2 0x1b645be81c30416 0x1b4c33586630ed6) (w 0xe00186f90d52 0x82e2ac853f1829 0x82c001866b0ad1 0x3743248cad098e)) (q (w 0xe2ac816102ba 0x1fe0e186b500fd 0x343c00e8013190d 0x20942ab85210872) (w 0x131e25786910aa2 0x19ae2d1836b17f5 0x1b4a46ec8dd08cd 0x138429c4c158416))) (q (q (w 0x84a643c419185f 0x13f42404cbf852a 0x2f3603c8bcc99b3 0x33c25a6c14b1699) (w 0x147c2454ce189ea 0x1e36275878c99e3 0x63251cc0691471 0x62267bc0e701d2)) (q (w 0x20c1cf4189899e 0xbe45cb44cf86e2 0x14d41f7842c972f 0xf2c19a4cfb8a72) (w 0x10d434a854c866b 0x8ec65d871299fb 0x32e631e8cb89977 0x2e222f2c1070bc9)))) (q (q (q (w 0x2aa42434b898d26 0x149424d8691059a 0x2a6456942cd8cb6 0xb36348849b059a) (w 0x1cac7148665174d 0x137c20c8423081e 0x379c18b475b8eb6 0x137c3ad85389533)) (q (w 0x117c29c475b968a 0x19444324aa989be 0x340e2f48d3319ff 0x3426449894310c9) (w 0x17fc4338d0310b9 0x3422681c00710be 0x18ec2f485b30b52 0x10fc31b85ff10ce))) (q (q (w 0x11cc0c587c68b53 0x129419b882d07d2 0x1c42f8d0309d6 0x10fc31b85a910de) (w 0x16a60a1848c8317 0x4a416c09b0efd 0x19aa39cc73906d2 0xf5414083b50802)) (q (w 0xf565e8885c8503 0x13341ff83d904e9 0x19ae694886487ff 0x340e220843704e9) (w 0x9d2650c4ef1941 0x5ec32c88251316 0x64c0c7802f015e 0xbe08181a50966)))))) (q (q (q (q (q (w 0x1f1c01784d50ce1 0x192c43286630baa 0x17a41e3894a805f 0x21c434882290cc2) (w 0x12cc32b802f805e 0x1dfa114c64b10ca 0x12144c9898b9932 0xb6c17d893702ae)) (q (w 0x30b441e87e905c2 0x8a443680d30d2a 0x3400784b302b2 0x29744f7886082af) (w 0x1fa416d88711546 0x12cc0ac8c2d100a 0x2b9c430415782ae 0x27be08181728453))) (q (q (w 0x195c0ab802f10d9 0xbe32588650966 0x2c6c42e809312f1 0x14942938c4904ea) (w 0x15ec2f486850a42 0x219c2ac800d0baa 0x79451d886082af 0x5ac6474c4990ce)) (q (w 0x14943068ad306f6 0x2f2684c6910966 0x34246244287850e 0x55c4368b470fd2) (w 0x217c4a582db03ca 0x564348864d0cc2 0x192c43284b30cae 0x55e0178867001a)))) (q (q (q (w 0x1cfc31c8409050d 0x1dfc22589930116 0x26ec00682890526 0x252c0ac82db0966) (w 0x1a540ab88710cae 0x252c16d8b0b1132 0x192c432865702b2 0x55c438802f10ce)) (q (w 0x1a541e3886c8813 0x192c43284b30cc2 0x2444b7823a8e7f 0x2a340ed873f107a) (w 0x1a5443688990baa 0x55c43884090cc2 0x219c32588650966 0x5ac4a0402f805e))) (q (q (w 0x328412941579652 0x196c01744098206 0x2a3608187c68e7f 0x22c594c88f0efd) (w 0x217439f84b302f6 0x1cfe3258865151a 0x219439f81a91651 0x218239fc85d0c96)) (q (w 0x1a146948583090e 0x2194259864d10be 0x2174017800d0c96 0x10243e345838d2a) (w 0x2a3634a87db086a 0xc0c54684f50cf9 0x2182546c7e90cc6 0x1934292885f1a52))))) (q (q (q (q (w 0xeb454688710b06 0x192c432873f10da 0x1f1a2c1c85d09aa 0x160c049800d0262) (w 0x5cc0ab8ad48263 0x1f1c0d281030812 0x24c09882e10cbe 0x4c601784b30b06)) (q (w 0x15443e3865f1345 0x131c4388c4709ea 0x168c4368867075a 0x4c401784b30b66) (w 0x1dfc14b8adc82af 0x1142170c5d50116 0x20944148193015e 0xb840bd865f0aae))) (q (q (w 0xbc32588650966 0x183c0ab885d0262 0x296a057c103034a 0x102643282e18cc6) (w 0x1832057c0af0f8d 0x2c430852518a2 0x21a4348864d10be 0x160e0ab802f001a)) (q (w 0x218451f8b1b10bd 0x217459d86bb06a2 0x192c43285d502ae 0x21c401785a510ce) (w 0x1836057883d0b06 0x198c30684f514f1 0x1694433858310e2 0x2be01780af107a)))) (q (q (q (w 0x167443389c510b9 0x217c01780af10da 0x160e0ab84f50c9a 0x169621f881d0f8d) (w 0x148c28f860d84ea 0x1a54098858310c2 0x21822c1c0af10da 0x330442c8ae71a36)) (q (w 0x33f44c9837b0efe 0x4c400684b30b06 0x20f4017859d02ae 0x21b434a87e901a6) (w 0x18843424157815e 0x148430645838a9a 0x55c4388a670b06 0x4c4057886d0d2a))) (q (q (w 0x45a017c4b3005e 0x1a442d240af8c9a 0x131c447885c822f 0x21b43258865075a) (w 0x155a08bc871022e 0x217a098c1a91a06 0x2e434864d0016 0x12cc09881170efd)) (q (w 0x308a08bc8710d22 0x13bc3e341318baa 0x14842938275022e 0x13d452e411790e2) (w 0x2ae441e4117822e 0x2143bf885d1416 0x434407808119ca 0x694196817901ee))))))) (q (q (q (q (q (q (w 0x56416d864b0966 0x1f1c017885915e2 0x17c43a14085822e 0x2bc461680ae82af) (w 0x21b408b885905b6 0x2160178159010a 0x21425983ad0aa1 0x45e2ea88ac815f)) (q (w 0x1dfc206886d10ca 0x2141d687db0c96 0x192c0988864865b 0xcb4223885d10be) (w 0x2bc26a83ad0fb6 0x4c6326808510da 0x32d4196c143101d 0xbc25985838916))) (q (q (w 0x34a44f245a5810a 0x2bc26a85a510c2 0x192c432852f0fc6 0x20f2057c1310c1e) (w 0x2d1c1bd45a59932 0x196c2438b6b196a 0xb6c17d85a48c1b 0x264c3f4877f015e)) (q (w 0x12cc0ac813101a6 0x51c19640af810a 0x21c42c1822881a7 0xbc04280af0d22) (w 0x1652017c7e90966 0x17e448240858ef2 0x4c64ff8536815f 0x8a621a843f04e9)))) (q (q (q (w 0xb6e0a6814b101d 0x15442ab851f1a05 0x2cbc2778274865b 0xcb60d3832d09d2) (w 0x223c259c77f0f8e 0x15422cac64b10ca 0x94e5558d6304a6 0x1836292864b0c19)) (q (w 0x20f416f8c9710b1 0xbc3d180750526 0xcb43bf87e91386 0x1654436860d10e2) (w 0x2d4a306c7c706fe 0x188601787a300f2 0x12bc307855d0501 0x2174326836d0b46))) (q (q (w 0x2fe4407465b93ee 0x18ec2e989be8cbf 0x1cfe2098a628d77 0x27c2335c64b0cd5) (w 0xd441b6885d1416 0x21941a88ae28fb7 0x1f8e0f2864b090e 0x315240ecc5718a5)) (q (w 0x36b406948258876 0x27165ad86d29327 0x30ea4f2c9670915 0x27b424749ff9602) (w 0x29e652f87e894cf 0x102c1434a8d89ea 0x1bc03489f8850f 0x2184003885e8817))))) (q (q (q (q (w 0xd2a555c49d094e 0x13544fa4ad58ca2 0x121a580c86315cf 0x12845344b29892e) (w 0x249e49387e8965f 0x2d6e218883f04e9 0x10c4616c53910c5 0xf6426a840d04ea)) (q (w 0x31242738c2c9893 0x30b2624c4d5081a 0x217c003886116b6 0xf6426a840d1892) (w 0x31464ed88629893 0x31563d189ed0911 0x1d462a89e910c1 0xffc1fe84370efe))) (q (q (w 0x1fa4624885d0f46 0x1f1a62acb010a86 0x339613a8c5789d2 0x31561ec8b0118aa) (w 0x85a67ec3d919c9 0x20f414b80771b66 0xa4461b4d0990da 0x296c30f863d0cca)) (q (w 0x89443242918baa 0xfac20688690522 0x10dc3bf83fd0802 0xff421b877f1a12) (w 0x21b426a8cfd0802 0x1fa2112cc4910ba 0x218c26a840d18ea 0x2ca44304291844a)))) (q (q (q (w 0x2f8c1df84f10522 0xf641ff8225089a 0x8a2112cc551892 0x896580822518ae) (w 0x2b9c431843119c9 0x94c3e3429187b2 0x15142a383ff0a86 0x332a129cae710c6)) (q (w 0x1dfc49188711132 0x315c13a8d03165a 0x2174129886d07b2 0x121a112c2250522) (w 0xf641ff822517c6 0x30b2112c29104a6 0x135420682250a86 0x94e27687c6844b))) (q (q (w 0x1c42f8ae710c6 0x26aa112c22510c2 0x1354114886d0c96 0x315c112886f0cc6) (w 0xffe62b88628523 0x1dfc42e8a9b1265 0xffc13a8d030862 0x218c01787a307b2)) (q (w 0x248a112c22510de 0x8944308ce507fa 0x218c2a1829110e2 0x2eb2112cae707b2) (w 0xa4603c89b10a3a 0x35321ecc5d51ba9 0x32cc1608a970c8e 0x20f21fec66305fa)))))) (q (q (q (q (q (w 0xbec71b43ff968a 0x13c62ea8cfe8803 0x150e22388ad0efd 0x1dfa2a2c64d10dd) (w 0x19442238865022e 0xb463f4117881a 0x2e2c60d8c6707b2 0x21942ac85d516f6)) (q (w 0x217425f840d10d2 0x151e42f8651022e 0x269c016807f0a39 0x15645bd8b8b07b2) (w 0x1e8c32888650baa 0x11341bf885f081a 0xefc1dc8453017e 0x219203fc5470c1e))) (q (q (w 0x283c18e833d18fa 0x151c22687c700fe 0xee41df885f044a 0x17ac3db407f8c1e) (w 0xcf64ab87c6817f 0xcf2229c15d0f45 0x3a41e187c7034e 0x11442488abd1692)) (q (w 0x259c2698bd1089a 0xee41df82251016 0x1b6c2eb433d8c1e 0x216436888650baa) (w 0x20f460f847f0a22 0xa4406e845d14c2 0x4946ce8b79151e 0x1792148c85d10d2)))) (q (q (q (w 0xfc14887a315aa 0x69c3f48957101e 0x12fc112840d0306 0xefc228844d0ce6) (w 0x183c19e88610772 0x1f1c42f807f10ce 0xa462db8cf28307 0x1fa219ec96716d5)) (q (w 0x2c943f4444d9782 0x151e39c848888a3 0x190c24383510af1 0x1b4658983a08baf) (w 0x270a1ffc3ff0f45 0xffc3f446db8512 0xc9c014846a87ff 0xc7c51747b7838a))) (q (q (w 0x255e114854c915b 0xd9a4d5c04b02c1 0x270e1c4838f008e 0x2cf2507c40f0a65) (w 0x166c6cf4a2f811a 0x1554112855095ab 0x3c457d846695cf 0xfc28e857c9603)) (q (w 0x15c2474b2980ea 0x26244e2405780b6 0x27162838303062e 0x1ce2596c14b05a5) (w 0x16a45b480eb09a2 0x11cc19b880b1326 0x124c4b845a98926 0x2f0c52e885892e3))))) (q (q (q (q (w 0x21742498cb509ea 0xe74112853c9327 0x264c4388967066e 0x25c408c8051196a) (w 0x2174249836f0f46 0x25c60a3848c8a7b 0x2174249836f0a7a 0xcc2f287c68a7b)) (q (w 0x16162c2899381a6 0x125c06981671b7d 0x1616546858482cf 0x1614438899315a5) (w 0x6d442e4585892e 0x22c04984d50efe 0x122a0b3c0d302ce 0x59c24b84d5139a))) (q (q (w 0x203c07d85a91327 0x16a642e853d0126 0xc7424683510715 0x3ec4c98b3d88e6) (w 0x16a40318497101e 0x125c02a848c9327 0x1094525848a97c7 0x2f8c4c9808b0efe)) (q (w 0x218a2d4c4970b52 0x16a62d485858b0a 0x59e2d481670b09 0x68c06a82250325) (w 0xc5c3e38289014a 0x161642c82fb0216 0x6840cc84c902fd 0x1bdc36b86ab016a)))) (q (q (q (w 0xac42c2877f1826 0x8443482fb0582 0x13ec36944c990b2 0x4640b384c88b0b) (w 0x13263f4814901a6 0x11cc26a8c0514b5 0x272c29e45a9863a 0x218c08580fb0616)) (q (w 0x125c24584f515a6 0x16a45c5410b8992 0x21a42f6810b0baa 0x125c26489e50792) (w 0x2e144348c528217 0x250c57182710216 0x2b4c43186730ab2 0x132424b848d06a2))) (q (q (w 0x1dfc6f687c68217 0xdb41bb885d1886 0x59c405810b10ce 0x13d45698863091a) (w 0x33fc26484970916 0x59e48b88708217 0x13d43f488590216 0x132626484970916)) (q (w 0x1fa443884f514bd 0x42c264886b0b53 0x3fe08880fe8217 0x148c088c4eb04e9) (w 0x13262668ce110c6 0x2cf471681fb1299 0x21645b8848d05aa 0x217448a82f7060e))))))))) (q (q (q (q (q (q (q (q (w 0x9d43f48345066e 0x1e8c405851f0a46 0x132423984f50216 0x24a45cd83c48993) (w 0x245460382730a6a 0x13d433184c910c6 0xf1429a44c990d2 0x245449483091736)) (q (w 0x141c43483098cc6 0x218c26a8a00878b 0x218c1e287e8899b 0xf0a435c253078b) (w 0x1ce419f84d301d2 0x153c0d387c6922f 0xe2403a840d0efe 0xd4448b885d0716))) (q (q (w 0x121c18e848b196a 0x202c1e2886b08e6 0x21ae264810b0f46 0xecc5bc8a390d5d) (w 0xc1c48a85150a1a 0x21743f4885901ae 0xd1419b8b71176a 0x1e8c405886908e6)) (q (w 0x46465a83c90216 0xc1e43584c90916 0x21ac18384eb0999 0xd16546848a860f) (w 0x464076810b08a5 0x9d2183c307068a 0x2af21a2c51f0a46 0x4c443144c98232)))) (q (q (q (w 0x1fa2098c3070922 0x4c420c840f138a 0x218c249885d10d2 0x2eba098c3070922) (w 0x4843f4430785fa 0x13ae5148858899b 0x3fc2398337122d 0x124c5b4853d090e)) (q (w 0x1a3228fc80b06fe 0x3fc239486b8ef2 0x217429e8493066e 0x1e8c4348bae8a7b) (w 0x1e8c09189178216 0x1fa442c82fb0216 0x135429e87c6929b 0x264e098887112ce))) (q (q (w 0x271618b82ff0da5 0x272c4368af51299 0x1c9c4e28bb7107a 0x264c27a8537081e) (w 0x259c43484d90792 0x21c429288630fd2 0x177c1f4494d8262 0x219c60a88650686)) (q (w 0x103c3bf80ab129a 0x21b429b8c43081a 0x21a426c87c71396 0xf24294852b09ea) (w 0x21c44b3852510c6 0xd0e4c984d50262 0x21c4248869312ad 0x25361a184d50262))))) (q (q (q (q (w 0x27c406782a91079 0x1561a8805500b6 0x245e42c82fb122d 0x123c08c814d0fd2) (w 0x15f43bf805512af 0x1561a1810b0f46 0xbcc12c827d0b19 0xfa40c885e30c4e)) (q (w 0x1dfc3e085a484fb 0xa2413e80ab07ce 0x2dac5b382f7062e 0x123c237837b0bfe) (w 0xed409888710916 0xd0c32680ff0a3e 0xee44a6880b09aa 0xa1c123805284fb))) (q (q (w 0x2a3c06b80bd029e 0x1a405582a9019e 0x5843bf883d00c6 0x5744998b4b16f2) (w 0x21c4230827d0232 0xd0c29e83b50262 0x42c3d1880b09aa 0x110c2a58b1684fb)) (q (w 0x1e8c29e827d081a 0x9f626a83430216 0x110430c869d1559 0x1de4342454b881a) (w 0x21b4431869d0846 0x189e0d3854e8b4b 0x1dfc2a585a50922 0x9f443685d5111e)))) (q (q (q (w 0x193409888710a7a 0x194443284d50686 0x21b42ea85a484fb 0xaa402b80ce8a97) (w 0x14740318079107a 0x2ac2a5844300aa 0x12444318b290efe 0x14f413e803f196a)) (q (w 0x118432888650f8e 0xd0c326813110e2 0x15608587a309aa 0x219c2ac8b851829) (w 0x1364270886906ee 0x33a02bc34312ae 0x14c4c082870c46 0x29401e81c9029e))) (q (q (w 0xaa454780d7101e 0x1dfc41e806300d2 0x24cc5a58b7902c2 0x2174405811902ba) (w 0x87416a427d8f46 0x72448b898105a2 0x35c40780a5007a 0x20f40318069151e)) (q (w 0x24cc5a581610efe 0x4c4438846102ba 0x42c3d1851f10ba 0x87640584d50686) (w 0x1cac221c40f1871 0x87408d812113f2 0x1e8c28f885d10d2 0x1fa426a83430216)))))) (q (q (q (q (q (w 0x9f42478351148e 0x21c4230847108de 0x147c42e80550262 0x13541a1810b0f46) (w 0x218c02b84d909c2 0x2f41438282843b 0x103415480cf080e 0xd444f88389107a)) (q (w 0xdc2be80330efe 0x11cc243831d0696 0x21c402b80ff043a 0x217443180550262) (w 0xd0c08587a30a3e 0x15e67f855d09aa 0x1a4c65a833d0d95 0x21c402b8491129a))) (q (q (w 0xd0c28f80550262 0x173c2a7405789aa 0x60c42e84910992 0x135428f810b0f46) (w 0xd0c230805710da 0x219210ec13110e2 0x87413ec6510a96 0x4c4438864d00ae)) (q (w 0x13541a1851f10ba 0x21c402b827c843b 0x193428f885d0262 0x173a02bc4d50686) (w 0x2b4c51f893b0232 0x87413a80570922 0x217402a813110e2 0xd0c08587a30a3e)))) (q (q (q (w 0x38844e2405589aa 0x15602a87c680af 0x44210ec51f0f8d 0x13344fc411189ce) (w 0x6940818ca084fb 0x31421080a28507 0x27e435e80b50192 0xa6417f8de70dee)) (q (w 0x2ccc4d38d828147 0xf841a440b58ab2 0x175458c4037806e 0x1ac46d840c590ca) (w 0x1b4219ec3250baa 0xd0e250895506da 0x1d5a1a4c3ed1585 0xcd21a5c1450282))) (q (q (w 0xb42b28ab1184a 0x11be2b88a24866b 0x11c608d81210e95 0x46e08d812113f1) (w 0x23a2264c2ff0d51 0x2aa436944cd86e2 0x14764ca876689cf 0x2b2a28fc1bb1069)) (q (w 0x534565453d828a 0x3f4087851c8a97 0x16963af8ab08afb 0x2182311caab10dd) (w 0x1ac642f886f000e 0xe8235ece310da5 0xc6c18c851d0b3e 0x11c0228a428d97))))) (q (q (q (q (w 0x21945a7886c8da3 0x1d9e4d889f88e97 0x2123bcc64105cd 0x190c23f83510702) (w 0x24f2042c56d0ad2 0x1f060dd88350b3e 0x12642a68b391889 0x20d434984450a4a)) (q (w 0x2d441348e98376 0x1c2c07780f10ca6 0x274c5a88aa907de 0x23a4411831709be) (w 0x202c00f80070eda 0x20bc00b80110036 0xbdc33987c11056 0x1f061c8881b018e))) (q (q (w 0x16841a889f1100d 0x24f42ff8c5d064a 0x20d4339882b0776 0x33bc4a143bb8376) (w 0x10bc1c7482795c6 0x11b422c84df0816 0xd742fc89051b62 0x1c1c39a8763104e)) (q (w 0x156454a872b0766 0x20ae1928b111c52 0x32722a9c44b0aa5 0x20ac6544835834e) (w 0x19cc41781bb0776 0x31c3e08249102e 0x92613386f28377 0x14d429b84d90609)))) (q (q (q (w 0x19543f443059252 0x11646d843bb8fe2 0x1b64370869f08c6 0x2a623e0c06900de) (w 0x21a43f4882b968a 0x120e24181c4905f 0x20be3d18295105d 0x1bca48bcb0108d9)) (q (w 0x185c30885810462 0x19b2118cadb10d2 0x8c4308c6f3051e 0x3c407789f910d2) (w 0xecc20886108463 0x17e433b88690462 0x8c607880ef13f2 0x389a30bccaf0d19))) (q (q (w 0x6e2336cda7167e 0x6e609d89c9079e 0x325233bc93d0a3d 0x44c07f493b8292) (w 0x44e0d1882881ff 0x2092414c4991365 0xbc31148258b56 0x24f621c8b5a8c47)) (q (w 0x33624a6c5c912d1 0xc9446e495786a6 0x1b4c121828c91bb 0x25a658a86f2851b) (w 0x354066827b0179 0x9ee2228b88819b 0x18d42c682770401 0x261e349898684ef))))))) (q (q (q (q (q (q (w 0xeca4c9c1bb1301 0x4ac71a8b83195a 0x277a094c129023e 0x4c28e498d931a) (w 0xc6c62d876e9367 0x58409385f8944b 0x106426e4a2982c6 0x1abc2fc8df289bb)) (q (w 0x290e514806f00d2 0x2c605885e307d1 0x92c128860b00a5 0x50c0a387ca84a3) (w 0x182e2748cbc87d3 0x28c2555c5251969 0xfd44674aad8562 0x20261e88808919f))) (q (q (w 0x2ab61608aad0589 0xfbc6034ac385fa 0x9cc2c04acb87e2 0xf9406a4b0184de) (w 0x2c5e17d8d1287cb 0x2fea4f7c09313dd 0x249258cc39b07ba 0x55439c492583ca)) (q (w 0x2cce2508bf49653 0x2e1a3cec0950f39 0xce45f64b3d8152 0x1b4602186d096b7) (w 0x1c225c3c36d1c29 0x29a25dac10901f2 0x18945c64be389ea 0x115c22c87468c4b)))) (q (q (q (w 0x338a5c6c46d08d2 0x2b4a5f6c1470942 0x19c25fac49d0286 0x19b4369870309c2) (w 0x15c43318aeb1762 0x26ec17e8989167e 0xc1c09187f897f7 0x138c5b0430797f6)) (q (w 0x12c2fc4bfb89b6 0xecc5b080e502c2 0x2c447148b4107da 0x2d8603c832513e2) (w 0x306c271864313e5 0x1436a8d68980b 0x191c22b84590766 0x137c1ff8968800b))) (q (q (w 0x81c0ac83170516 0x81c0ac82f119ea 0xa2c19a86bc87ff 0x1e44f18541042a) (w 0xd4442e89e113e2 0x13d41f7848f16d2 0x217c02a85390a6a 0xcd643481db07fe)) (q (w 0x9f41dd84fb0e55 0x150429c83ef10d2 0xd444f8802b00f2 0x21744fe80d9091e) (w 0x15429a84f516d2 0x2a0213ec85f0232 0xffe42f886108aa 0x26c44fc8da50a69))))) (q (q (q (q (w 0x3c407783ff10d2 0x218442f845508d2 0x15062a2885e87ff 0x13dc1d98b07185d) (w 0x389a35ece1109fa 0x219436ac8270416 0x121c43383510ca2 0x14d427a83ef17a2)) (q (w 0x15409884930a72 0x278642e885f10d2 0xec64f083b110c1 0x379435583ab1931) (w 0x219c5e581c110d2 0x24de41e82b7126e 0x24dc42c8af119b9 0x11cc18e83970726))) (q (q (w 0x2eac031810b10c2 0x194443280d7107a 0x21c40780fb013a 0x217c4a3885d0126) (w 0x13b463088628727 0x42c43087e90f8e 0xe4e1c984d510be 0x5ea1cbccc10fd1)) (q (w 0x1dfc3e381a3020e 0x251c42f82ed072e 0x81c1c985410cae 0xf9c2f342ed856e) (w 0x13fc350426384c6 0x1e8c1ac8a32872f 0x102c1a3838c87cf 0x17ec3b187650e0e)))) (q (q (q (w 0x1e344988ae6868f 0xeb443146a18d26 0x1e361d68ae68ecb 0x9d249bc6230a4a) (w 0x2a0a1bacb4906ea 0x34da4a3c27506f6 0xc744f84a338d26 0x3fc42e835108e6)) (q (w 0x13b45558bd1147e 0x42c3d184910a4a 0x276c4e683d481ff 0x1543e380ff10c6) (w 0x17f4139831681ff 0x21a44b587270ed2 0x2df41f882950baa 0x17f63828af687ab))) (q (q (w 0x296c0e086651972 0x10aa3b4c5d515f2 0x1c7c377873704e6 0x139451b82570e3a) (w 0xfc433983d50ed2 0x37545be82951896 0x219c42f80ff10c2 0x163a12bc8690baa)) (q (w 0x10ae1a8838519b6 0x9c465c8387042d 0x28dc27286d314b6 0x95c1bf85c30856) (w 0x17a41f88b7d07aa 0x3fc4308c4b1baa 0x81c2ae886910be 0xa5443385d50c1e)))))) (q (q (q (q (q (w 0x160a07fc6730cae 0x218c08985250c46 0x2ae426a84df0efe 0x17541928c23105e) (w 0x1f1c32b84610d62 0x149424c8b6484af 0x195c23086b107ab 0x273a12bc25710ba)) (q (w 0x218c34e8c4b0bd2 0x219c30780ff04ae 0x29e207fc657052a 0x2cc5be86d31c62) (w 0x21c433187411baa 0xa542ea886901fe 0x3fe5a987a28167 0x95e42f80b30a89))) (q (q (w 0x2a413382b9101d 0x64c37c803f014a 0x37841d989f9031e 0x3b45af80ef09aa) (w 0x202c19e89bf1c52 0x1f1c0d385d510d2 0x218c3bf802f0f46 0x108c20d8411084e)) (q (w 0x157442e8a0b17c2 0x55c62542b9852a 0x153c43884f514e6 0x135414a8869098e) (w 0x17e220dc2b9095e 0x1cc1d9874316ae 0x106c0d3877f082e 0x18f4321886308d6)))) (q (q (q (w 0x21a42b38beb137e 0x2b6c3d1840d052a 0x320220bcb7d0baa 0x137c1ff441b8b46) (w 0x13d457643ff88c2 0x18c07f88608857 0xffc43184af074a 0x168c20b831d0836)) (q (w 0x1f1c3d1840d0572 0x219c059886f04ae 0xe9418e8bea81ff 0x12d443184291756) (w 0xdfc20680ff005e 0x21bc12b82b90b46 0x379a059c8670166 0x2cc30f40ff968a))) (q (q (w 0x11f2059c5d5052a 0x4a631f86650252 0x8262ea82091895 0x25ac42f85e510c5) (w 0x8245be858715b6 0x2e2c18e87c71baa 0xcc2104c0b30baa 0xf2c37b86d30e2e)) (q (w 0x17544b58b0684af 0x12a41ff88628573 0x195c42e849f095e 0x2e2c12b8dd48663) (w 0x21a42f785ed0baa 0x8243d182951732 0x95e14a8c4b0166 0xffe26f805510bd))))) (q (q (q (q (w 0x154430811f1575 0x2b6c7188a5b10be 0x199443489e31606 0x2e6412b8c1b0b0e) (w 0x8243d182950ab2 0xa5462585d50166 0x95e5a988608413 0x123220bc743122d)) (q (w 0x1834559441b93da 0x2d82257c6950936 0x12d6297820910d2 0x124443889ed15a5) (w 0x1e412b84c78262 0xc845be838e84af 0x12d412b885e8b07 0x168e54d8480896b))) (q (q (w 0x135a1a9c3531739 0x1bac324896b0ac2 0x1aac5c18c7b0252 0x160c0ac83e710d2) (w 0x1e425a886306a6 0x7046d982148253 0x11e423b812886a7 0xd4c5a5811f0256)) (q (w 0x17fc03c835106b6 0x5641f3886710da 0x47e10484b510c6 0x168c6d2825710c5) (w 0xc8432b86b110d2 0x291c3b3847513e2 0x8244fb41299a56 0x219223bc86d04af)))) (q (q (q (w 0x135e43685af0412 0x1af2177c2ef0fd1 0x158643485c50df2 0x20f22c1ca450581) (w 0x217c47e825784ae 0x79c42c45af8c9a 0x170e11786cc83cf 0x20f2150c2a70541)) (q (w 0x622e2c00b0c42 0x1f1c1be83dd09d2 0x15343428b191a0e 0xdf427a8a8886fb) (w 0x20145a387e9024a 0xcc4325844508ea 0x151434a883d0f46 0x21b42d9802f0016))) (q (q (w 0x171442e86570b5e 0x10144ef400b8442 0x126c2da84870c96 0x289c50443318d2a) (w 0x218424d802f0f46 0x9d4198883d0016 0x153419684e90efe 0x218424d8695068a)) (q (w 0x12bc4a343318016 0x126c13a8b4910ba 0x1f1a1bec00b10c2 0x170c66f43318662) (w 0x21c21f1c3dd07c6 0x153427a852514ba 0xcc434a849b07c6 0x5a416f88590b6a)))))))) (q (q (q (q (q (q (w 0x2172198c00b10c2 0x126c0b483310c1a 0x5a634a800b10c2 0xbc3d184b510b9) (w 0x5a441e864b10ca 0x126c64c84b28663 0x1fa4181800b10c2 0x258417582cd10e2)) (q (w 0xbc0b4883d0662 0xbe34a800b10c2 0x111421f843506f9 0x126c2ca402f805e) (w 0xbc436800b10c2 0xa64196877e82d3 0x216417d83170f8e 0x126c0b4885d1a16))) (q (q (w 0xbc436800b10c2 0xbc43682570fd2 0x10dc5a4894682d3 0x2a0a12bcd030882) (w 0x1dfc2068d0319d2 0x21743258865111e 0xbc436813110be 0x21c400588610936)) (q (w 0x64a166c1690d22 0x2ac06282eb81da 0x69c166854f068a 0x1dfc20484d50f8e) (w 0x21743258865111e 0x217c017886d0936 0x5a434888710262 0x311a062c00b10c2)))) (q (q (q (w 0x2cec1a881df09ea 0x219c438864b10ca 0xbc436837f0cb6 0x5a4348800b10c2) (w 0x1b640db400b818a 0x141427d80f10e0a 0x193442f89d31656 0x192c432820710d2)) (q (w 0xbe00588630792 0x96c12382050479 0x32ec1b7833b03b2 0xba457483a3074a) (w 0x2fba062c5b9013a 0xbc3f44169812a 0x192c15b80c50f46 0x31628286d2805f))) (q (q (w 0x2c43185d518bd 0x1dfc32588650532 0x2d52017c02f087a 0x1fc32c8cbb037e) (w 0x1fe005886310ce 0xec38982e9029d 0x27945ff807f074a 0x219c59d887112ce)) (q (w 0xd441b4836d0e72 0x183c2dc82b71016 0x3c017864b10ca 0x4a03fc095001a) (w 0xb1c14086071876 0xc7419f8c7d10ce 0x218c04a807f0742 0x219430785b90016))))) (q (q (q (q (w 0x59a03fc02f0c96 0x20b20b3c4f512ce 0x19341a783a5157e 0x122c07484d3044a) (w 0x121c1b787390616 0x1fc3f482fb02ce 0x16e4405864b005e 0x18ec11783a4805f)) (q (w 0x261426985e7044a 0x192c34480e9069e 0x2b144b389e50c9a 0x217a03fc5b90d1e) (w 0x6de098816794de 0x21c40efc00b10c6 0x202c39c807f040b 0x203c017886d056e))) (q (q (w 0x2754431407f86de 0x98c67b42818016 0x26c11781af0c76 0x3a43e3892b074a) (w 0x192c140848b01ce 0x1a3c2a08ac50976 0x203c03f843b040a 0x16e4005865706de)) (q (w 0xf7a03fc02f10da 0x2fdc4b3822f0876 0x2b14326864b090e 0x21c20d7c5b90d1e) (w 0x218c03f81af124e 0x1fe017886d0016 0x6be005892710c5 0x5a6009843302d1)))) (q (q (q (w 0x5a41dc814f13c9 0x21c434784bb1672 0x1fc007800d035e 0xadc2dc802f10da) (w 0xba40a78c64805f 0x314203fc805158a 0xadc03f886d0016 0x34007802f10ba)) (q (w 0x218a007c1af10e2 0x21c203fc00b07fe 0x218c330868f1402 0x16d416f807f0016) (w 0x2c43189db10da 0x217403f800f10b2 0x1a6c317823e829f 0x121c1d089670076))) (q (q (w 0x16e40058bf912f2 0x1e7437a403b812a 0x259c128829d047a 0x21b4631877f17e2) (w 0xda40ef8871158a 0x25468589530076 0x2c431880b0b72 0x1fc007885905be)) (q (w 0x2454438400f829e 0x292427a82f70d02 0x2f0c407814b1b2e 0x3c01788591a16) (w 0x1a3c5d08e16801f 0x21b40ef8871100a 0x217c32588650e8a 0x218c007885d0c9a)))))) (q (q (q (q (q (w 0x274c42f400f8016 0x13d400588630c9a 0x37b2007c00f005f 0xee244836f0132) (w 0xd441b68b3510cd 0x122c0a48859090e 0x3c41e864b10ca 0x1f8c41e414f805e)) (q (w 0x21920b4c00f005e 0x3c40778b0315c6 0x122c08c886902ba 0x21646cb880f0682) (w 0x20f430789e102d2 0x1e8c007837f005e 0xd440058863029e 0x11dc1b6886706de))) (q (q (w 0xbc243800f107a 0x3c23b883c82d3 0x5a431883a4835f 0xdfc0d7860f13c2) (w 0x5820b4c00b10c6 0xbc0b48063144e 0x135a0a7c14f0f46 0x3c41e814f0b66)) (q (w 0x5a63ad87e8829f 0x1fa20d7c54510be 0x4640a488590802 0x8be017848a83bf) (w 0x219c5ef8a5510e1 0x219410481df10da 0x1e8c11787e90c96 0xbc007883d00fe)))) (q (q (q (w 0x21740d7800b10c6 0x21a4007883d029e 0x3e32b800b10c6 0xeac4ed84e10e4d) (w 0x2c1778862805f 0x217c0078861029f 0x29bc431400f8c9a 0x137c48041af8016)) (q (w 0x137c335885c83bf 0x12b442f800b10c6 0x8be00784a310c2 0x2a3a0b2c16510b1) (w 0x322401742519a56 0x21a4095856112ae 0x2192017c00b10c6 0x59441e864b0166))) (q (q (w 0x2174402886d005e 0xbe43085710f46 0x2ce00582af10c5 0x167416385e904f1) (w 0xbc43880b310da 0x2c431885d10c2 0x2ce37c85a4805f 0x288a0b2c205005d)) (q (w 0xbc03f8165100a 0xbe005886310ba 0x2c431807f13b5 0x816207853682cb) (w 0xaea017c22f005d 0x13fc42c891505ee 0x217c098886114ea 0x21740058863035e))))) (q (q (q (w 0x1974432802f10ce 0x103c29c41af801e 0x28d45238e008503 0x116c23d429d8ab2) (w 0x1b8c14e42af89ee 0x21a41408c190766 0x2c43182af0ab2 0xa7627e85348503)) (q (w 0x38d4696840b02c1 0xa7415dc3b30e56 0xabc14083210652 0xa06005886310d2) (w 0x136443484e10575 0x291c00588630502 0xa0427e82048503 0x218c11787a31126))) (q (q (w 0xbc433885d0016 0x16d415486ba805f 0x8140b4883c840b 0x2d4420684250efe) (w 0x217c4368a0b0d1e 0x218424a807f02ca 0x21a40d78871005e 0x218c11787a3001e)) (q (w 0x192c42e88650016 0xecc2ee8ada8017 0x53c254402f8ebe 0x127c430865706fe) (w 0x5c00f0016 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,255046176974984318072771493907),(2,21103644581454906052675932435052216344),(3,8120885333),(4,100616656593031),(5,2039988),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,85771705958532),(23,123314566148801228547145804),(24,7969822190145161576581),(27,116561655931021),(28,574473094970082794893888102536),(29,4503229787094821243468457153052817),(36,1335416),(41,9408911456361258516642),(42,118211795648605),(43,4169441591702118301727),(44,13825794191),(46,7969822193993922060423),(53,328789163828887559),(62,3911137635074149244974),(66,4685647648692717969927673024380950),(81,279806487737145104572929343492),(87,15089819498396591988742),(88,72845898136035275568423069),(89,4132561623151150669870),(90,32040334703957359374516228),(95,572019281995808830),(98,32040113316029420506824735),(99,1335320),(102,62871743399174749788635270),(105,968372886200049796),(114,22541666254865),(127,3911092584232119427097),(128,117110136283270),(133,118211795648665),(134,10268876884),(136,1013431426489106612),(137,990878239953133701),(138,69825297047574),(139,8301994214802383601777),(141,1787946096174227460),(143,631403825424060754705265270809),(148,445694987875414397690002612249),(152,118211795648639),(156,98964570038297),(157,51132458672198),(159,8523276335),(168,963853893275656326),(169,114912320364612),(170,68010268680581851062206621),(171,38387564236882973651804206),(175,328776518169952263),(179,116560313180257),(182,382851049645481989),(183,596747854320938922644857962632),(193,631416523499147818687896887380),(196,121508518387858),(197,5192928280801351680877521748230231),(203,7181475908),(206,423372451913834515),(216,1013431976378949785),(217,1116994424628510761),(218,53332488560657),(219,118209580621921),(220,69824156344390),(221,140200551669881),(225,160531382312964),(226,160535408844804),(233,7181353014),(234,8707908163811694452869),(235,572024230469034015),(236,1026919682631049348),(239,53332153114692),(240,6789217052029113639004),(243,12215287871),(244,9150598491985956544632),(247,10846928735012546469894),(248,136347965653079),(249,727939572700668332718904606729),(256,8781695141205104771240),(257,1035923583082487942),(260,98963630628905),(261,6913040431),(262,52232104517700),(264,1085493418036633764),(270,8191345278856858247348),(271,8892344063958369771673),(272,17047126103),(273,62129655373872),(274,14832771252),(275,51682885427231),(276,1085491219885858996),(280,29909922072489276302008331783947591686),(288,1148541614467506329),(290,4649056922773548810270),(292,26576543850),(294,114903864606728),(296,26297235944888286975148036),(297,123709890928820),(299,569520428118590078019473670289),(300,102266259734690),(305,15906668685),(309,56628540219439),(314,119860593524916),(315,596759038729728527849284354216),(316,69826371133527),(317,77077913376038260135502000),(318,64986404069048199674011671),(319,77380144857960215047700649),(321,1013422626637553797),(322,1153061707239252167),(323,16040190086),(326,32039854998555396720361521),(328,72845750562080486868721817),(336,1085469776657268881),(341,90717293437029),(345,1116958684795822165),(348,15053052129185782046801),(350,2324537477657939615752),(357,1116958684124471319),(365,968374537279430788),(368,69826572492892),(371,69822679760934),(373,990879889488969749),(374,6641516963462746923049),(386,477434893124050990),(387,4685950432364330410009),(388,572015433302655007),(389,968354193227153521),(396,887298196832829572),(397,896305396087570564),(401,38084963779533401053650969),(410,5030569951237504806076552776589337),(414,508962288934920212),(417,574474001627504458328219648134),(418,1013432526134935732),(419,171520924371703910905134335326792523653138),(420,56630687965263),(421,7822243730107432730708),(422,1026937276696404100),(423,1026937276964839556),(425,71939609554600744015953925),(433,32039707411088709291196422),(442,557140121031371561548479930503),(444,8781695141207252517064),(445,1035941177416278150),(449,123705863905296),(456,1745059),(457,810732054760816712),(458,67627347927078),(459,69825498636335),(467,9408956494009484279928),(469,222108462866487),(470,123707139039385),(471,1153061708514517087),(472,6641332323026192728136),(473,1837526928123871308),(475,923326993851793540),(477,688158),(478,932334193106534532),(480,53332152868895),(481,986377388634980484),(482,15033860223),(483,62129789771817),(490,1148544913673740489),(492,62129185620009),(493,9445818464106941358256),(498,66800826302577616448790664),(499,6641512470310158000201),(500,8265109703064537825376),(509,1085493417432424617),(510,4685936914967573225494),(513,9445881510102470025350),(517,1787969185918369801),(523,262468980880201815605429608454),(525,972895730299772936),(533,140754601893951),(545,53331616145439),(550,98959737798681),(551,62128782958640),(552,98962556805205),(553,98966247227412),(559,5704917069),(561,1824004580007124998),(567,2555860939762476901350322098241609),(568,3910993487447057424388),(577,477436539169972228),(604,74961887070548030472773705),(609,824258248752439446),(611,8302003224199251042312),(612,213862125658143),(614,1044962120633344135),(615,70126220870269782511984775),(622,53332018831433),(626,32040076413534074370113612),(627,3911146642274008023086),(629,100067637927959),(632,117110068879469),(644,508966138299514948),(647,1085495069048692902),(649,12080635991),(651,222109872504880),(653,279806489139381418888288976900),(654,131951194325124),(655,1966243),(662,6510190609),(664,222108462800937),(670,1040432681274515591),(671,56631426015279),(673,68009788997668190401953872),(675,549711271869839665271319838870),(677,1040449723772100743),(681,77380144799411771899355281),(685,1153061707239112815),(693,123157382676565),(697,7181492262),(698,981897982156013608),(702,1080963426908545158),(705,391851654649405462),(706,32040113316022823437058079),(707,508967787701157964),(708,47834460635158),(713,10773407501334171942916),(721,810699615812239385),(724,17047478452),(735,810727102663041046),(736,614090803631809044744690851911),(743,68008718906355283084386326),(744,262470492295739762519723646982),(747,8191327264451435749459),(750,1639371844329701452),(754,1013427027301343385),(764,1842018978516606982),(765,13503584177088541343790),(766,262470492258846274375459053572),(768,69826572550191),(773,77379554490088964775714969),(776,1783487581960069200),(779,9408839381169665228870),(785,123709622223001),(786,72846340961481334457966769),(787,68010268698602297355378833),(788,7822077086474584399959),(789,477406851953369092),(790,2271810629665761323893946283327497),(815,574469467897426504580634656902),(820,32946955245681382145564691),(822,314470623997090421445619015729),(826,77076068480927015890075796),(827,127558852305022),(828,4686022490507923112012),(837,50583239294995),(844,5963308230567267200852988780675095),(847,213856219611140),(848,77077913344504815601221792),(849,216055242866692),(850,33853944816854227697123404),(851,4095641094161963606038),(852,26106216494),(853,222652312633348),(854,88520954478622),(855,224851335888900),(856,136353804878004),(857,88520953937936),(858,2400521),(859,98962422554703),(860,15033204832),(863,3186959),(864,3318031),(866,9408668240540165521570),(867,7583752239),(868,3318037),(869,571993587560425658023180025988),(870,77380144848953015792959657),(871,3252503),(872,47832446869511),(873,477431043759636526),(874,38085295865971522071543878),(875,3318043),(877,12081045631),(878,3252517),(879,77078171598925696362324088),(881,3350821),(883,3252519),(884,6789217032786854576149),(886,1062975419631083653),(887,26374651950),(888,218256682410002),(889,26575978542),(891,27112849454),(892,27448393774),(893,4132548081012563050512),(894,123153825923159),(896,508963389318815791),(897,508966687317016622),(898,1751958535203831884),(899,1769972933713313868),(900,7342632904284024488068),(901,32039928803546090067664916),(902,1035927981732978822),(903,32040113293506474567524369),(906,3252549),(909,56631425687559),(911,3252551),(912,69823915520293541906776200),(913,3318087),(915,1824016129241759820),(916,88859848225856477404135430),(917,1783483732595425356),(918,262474421489161483201370275844),(919,279253416822579247),(920,123709488226505),(921,815235105438089240),(924,8043748802220925706402),(925,3318097),(926,1013431426018943123),(927,20937633108370245921905885530626293790),(928,572024230469533775),(929,477432693496856622),(930,508962289740324937),(931,262470492295739760873408970758),(932,4132561623151150727214),(933,1080989266974883908),(934,80273342496875),(936,9150539903954282643543),(937,1026900988382969956),(938,900800198816596040),(939,954843394345042004),(944,1143994578694602878),(946,98966852280416),(950,963850593599782998),(951,819735405523927094),(952,1035908187637710950),(956,69827243204646),(957,657604719426961424),(958,92368641335345),(961,8892371098750474723463),(966,9445746397715736461465),(968,32040334496790128187555844),(979,684627416702812184),(987,10773348945743862898725),(992,10810246937490304999433),(993,69826370789398),(997,1008886589873487968),(1004,62129655521297),(1005,571997214854559987849058656281),(1010,5387052824444715343895),(1014,80273342496798),(1022,9150490368207477612664),(1028,67077793226821),(1030,77380144799410671112683673),(1031,98965845491844),(1032,1117012568181407864),(1033,7268841412844082880644),(1034,72846340934452039239540872),(1036,8117310574342186369157),(1038,11510574386814963468921623389523424519971185958916),(1040,98962556772407),(1042,9445818459157327061168),(1043,110621361578704934185582662),(1044,9445746396616157946057),(1045,3911092575985782218777),(1046,905322492490489872),(1047,810731503394398249),(1048,414377899861377029),(1049,64987179224159200287596694),(1050,77077913344508114605678737),(1052,10201366552),(1053,98531513046213137300832328),(1055,1040455223679312073),(1056,9150409303414520447096),(1064,1148538315932745878),(1069,47832447205407),(1077,9408839381170336399440),(1081,9408852910117402280116),(1088,117659824807991),(1089,3911092574885196767238),(1093,1040432131384615062),(1094,508962288129409041),(1095,62129185562641),(1096,70126220757662197494333593),(1097,1035937877538299975),(1098,14647138180724011819012),(1099,9408924968811555397777),(1100,1080990366486749295),(1101,9371972920119111884869),(1102,1116972980930379896),(1103,139650191056927),(1110,436895898602676297),(1119,50033617788953),(1127,8523472967),(1134,454914145604149284),(1140,9408852905719019888797),(1145,3210062261837581459476),(1154,40133852299281),(1158,463922444504809545),(1159,828761848849604741),(1160,15053020596840490975308),(1161,1013429776953188485),(1162,8523595838),(1163,262471096758649569837196713990),(1164,4649079464414407147566),(1165,59379802611780),(1166,65287897906426778783719557),(1167,112163407962244),(1168,436896997308620825),(1169,1148536666665377990),(1170,463909248217456662),(1172,6510329933),(1174,4685981961960171225126),(1175,47832447000596),(1176,1148541615004549300),(1177,40133852315665),(1178,1148541614467752086),(1179,9445881507353757909145),(1180,51682885394454),(1181,824242854582845526),(1182,8523409190181498593460),(1183,77077544224957611994587298),(1184,1013428127551529110),(1185,60480052568134),(1186,977365239832772680),(1187,4665511347147489905626929790615686),(1188,262472306053458114634320543774),(1189,101715094208552),(1190,504464188006580270),(1191,92367500075048),(1192,1044962120633180246),(1194,1040449724912705683),(1196,1148541614467653830),(1197,9408852905719019782279),(1198,8191345273908451582099),(1199,51683154124822),(1201,508963389520404559),(1202,51682885427219),(1204,26575863854),(1205,7248552027),(1206,7933005284632488460420),(1207,90716957892709),(1208,972895730300821639),(1209,1564720),(1210,963872035351216168),(1211,101715093667880),(1212,8560262140434176327816),(1213,77077913371508819166044296),(1214,977365239832690760),(1215,8781695141206178586793),(1216,1148522920622260386),(1217,725165861937872926),(1219,1148550411634614491),(1220,69825498669118),(1221,98965710684201),(1222,77380144857964065150599365),(1223,1040432681274646678),(1224,74960780054216279444414489),(1225,1148522920622260345),(1226,80273342496881),(1227,101166009729078),(1228,55617339674530212997685321),(1229,77380144799411770624311449),(1230,7583809577),(1231,69826572116009),(1232,3800421132487614603289),(1233,65289410679057909577621637),(1234,116553870204983),(1235,463926293533237255),(1236,277332120402588647808677019694),(1237,39034340573191),(1238,8523218975),(1239,77380660758732454326886425),(1240,47831507476487),(1241,8855419053362740609158),(1242,463918595274367007),(1243,4161134633),(1244,6789217026189516513348),(1245,8523276336),(1246,495452588020785190),(1248,454910296977907782),(1249,98531217821736868141146180),(1250,3911115110478942437407),(1251,123151745278007),(1252,8523710556),(1253,62128917299273),(1256,16107003984),(1257,6510329941),(1258,14966071381),(1259,454914145604149268),(1260,1080989267109191734),(1261,62128917282889),(1262,8523210793),(1264,7932910661207195287624),(1265,328789163828887577),(1267,1153061708313141463),(1268,47830836387848),(1269,360328107062009881),(1271,65289410570969868984828037),(1272,328801260268757017),(1273,454914145604223049),(1274,14026547292),(1276,218254266122244),(1277,65289669010057028514816145),(1278,40134926082068),(1279,631418941461512557183219908808),(1280,98964570120284),(1281,454910296508121096),(1282,6789217026189516513353),(1283,1080989268317151304),(1284,22541666271249),(1285,1026930678283542597),(1286,495452587550908438),(1287,436900847076106313),(1288,614090803816416130057866100919),(1289,8412616117598292582454),(1290,67076383940677),(1291,64382716314351885230456980),(1292,1450046),(1293,508960089106333764),(1294,59379802611732),(1295,7248511027),(1296,1787950493750861828),(1298,534855082711522775972787028022),(1299,122060287959063),(1300,1842018980529905672),(1301,515045322516465967765447049350),(1302,62128111853641),(1303,62870636635070971340005509),(1304,3910957464148536082436),(1305,77077913344508114606137545),(1307,59379735519302),(1308,40135865606151),(1309,47832447107103),(1310,69826572001311),(1311,1013431976379195590),(1312,9194119190),(1313,1842018981738111001),(1317,14966071376),(1318,62870636653085369849487502),(1319,7674552683927042113669),(1320,72845455238512379174199438),(1321,139646432895024),(1323,69825498619935),(1324,60480052420678),(1325,67077793423452),(1326,8523595831),(1327,8523595807),(1328,51682885181459),(1329,311992929939422362203222278174),(1330,8301940153461960220805),(1331,999917328063995912),(1332,999917878961954969),(1333,1148548761762783399),(1334,125351909761054),(1336,68010268698602296885616785),(1338,69825498636343),(1339,495452589698629654),(1341,1040449724912836774),(1342,117657945956485),(1343,8117346603139205333137),(1345,1013430327178879174),(1346,972895730301067411),(1347,9150553435095270719608),(1349,131948576776265),(1350,14966751359),(1351,378313914779222020),(1352,631419546256445733528854118550),(1353,101167217672229),(1354,463924642991120452),(1355,572018182484344908),(1356,217710416232479),(1357,98961885175831),(1358,69521204589656107308613785),(1359,58830650777673),(1360,968375087236718727),(1361,69824827285535),(1362,32038821863778283161796612),(1363,80273342496852),(1364,6510256205),(1365,1148541614534877319),(1366,3910988997042643320836),(1367,62129185521700),(1368,1639371844329701445),(1370,828761848245624985),(1371,508946894630821896),(1372,508946894631018513),(1373,463922444504735766),(1374,1013431976379195542),(1375,7583809553),(1376,463918595878494230),(1377,4685950406522048790532),(1379,8302021240249378193558),(1380,9408852906269715513494),(1381,8523489359),(1382,7821928447342895857737),(1383,2324505951910792208401),(1384,824258249356419222),(1385,1148541614534877334),(1386,1040457422433755271),(1387,140202631618623),(1388,131951059410985),(1389,7248502869),(1390,508966136420106257),(1391,9408668240540165488790),(1392,72846082459336082153635976),(1393,56631627399206),(1394,954816453692547156),(1395,9445746397715736461472),(1397,8523726910),(1398,140754602934335),(1399,69824827342879),(1400,824257698124193924),(1401,1071984270166646953),(1402,1148550411634270377),(1405,32039670540121858879045636),(1406,62128917225545),(1407,62128917282893),(1408,56629546967087),(1409,3911173636930649866244),(1410,1787959290313760772),(1411,15053052129185513554001),(1412,64079746868077093224218708),(1413,495452590638030889),(1414,53332488708127),(1415,7584178224),(1416,6778691661),(1417,108312969494662),(1418,876636),(1419,423386197419876377),(1420,574473095154568256077478568134),(1421,486445391383535689),(1422,34088551653395),(1423,53332421550148),(1424,69825498669141),(1425,98961885175828),(1426,53332421550111),(1427,46731324760083),(1428,37389040616189916651943964324111057053),(1429,30238650343444),(1430,968375087236694163),(1431,999917328266616985),(1432,62128917225549),(1433,8523395679382079217814),(1434,463926291654434857),(1435,117653515984944),(1436,1148536666665377993),(1438,72845197002109746018394248),(1439,69822679752751),(1440,3726625152843020312601),(1441,62871559003799854209179781),(1442,1787975784061984793),(1443,9408924972660719100111),(1445,40134926082070),(1446,9371914363979785339006),(1447,62129185767492),(1448,6510256208),(1449,98961885175816),(1450,508962289740324900),(1452,69827176046639),(1453,70126147069782688925884552),(1454,9445818460806795624557),(1456,277330609060819664438233997337),(1457,277330608654923736974124187664),(1458,1040453574210543817),(1459,9408956497308086419646),(1461,1153061708514517214),(1462,55531042119757),(1463,30239321432071),(1464,7932987261437885997188),(1465,463909248687333417),(1466,30239858483222),(1467,46731995848709),(1468,1677901829),(1469,59380540940324),(1470,6778658893),(1471,9150490359409638965264),(1472,262473817100029646078455365636),(1474,56631426293839),(1475,70126220901798828529885329),(1476,77077913376038260135559344),(1477,59380540940356),(1478,32039928803546089866297350),(1479,16107003952),(1480,32040260876468462656102420),(1481,1085498367583903945),(1482,1148550411634532553),(1483,3691372566),(1485,69827176439887),(1487,55531578884132),(1488,1153061708514443471),(1489,22542538678277),(1490,1026937276494618756),(1491,13429779186394455572556),(1492,972895727079120967),(1494,360328106927792153),(1495,477415649052925974),(1496,572024229395554366),(1497,3221610527),(1498,60150848751905175040630933),(1499,222108462751785),(1500,8523218991),(1501,981902380337037398),(1502,67625804152854),(1503,1148550411701772486),(1504,30239120154649),(1506,9445881505702342918306),(1507,50583642480708),(1508,454903699236519941),(1509,56631627382820),(1510,3800358072196287201305),(1511,463926292258414633),(1513,15052930516600733884422),(1514,999917878961037335),(1515,70126220906306276918108296),(1516,72846304000439192561197192),(1517,6510313551),(1518,8412530502476195242009),(1520,62129185620016),(1521,972895729294188639),(1522,26391030702085),(1523,6678378953904592003165),(1524,122060219670551),(1525,508962289740324932),(1526,7933005276386017091719),(1529,69826572312624),(1530,1148541614467260563),(1531,574473094970082794893887996036),(1532,8560262142083443769477),(1533,277330608876338712902793543696),(1534,3691380767),(1535,9445881515601102094542),(1536,7969916788280344584325),(1537,8191327264457543311495),(1538,55531042086985),(1539,8523726942),(1540,116556756082772),(1541,8117490718327281189009),(1542,104465954168995),(1543,53331616145476),(1544,8412548563055132721192),(1545,3154370577),(1546,3911173669919421743180),(1547,463924644064911433),(1549,55531914502217),(1550,218255742771204),(1551,30239925461017),(1552,1116958681976848409),(1553,486444291267928137),(1555,33853944789819434585333764),(1556,56628540227631),(1557,56631426162767),(1560,8560118005452541853745),(1561,7822144653114787659792),(1562,1153061708313141455),(1564,53331683303455),(1565,1148538315999994054),(1566,1148550411634417862),(1567,454914145603756037),(1568,122608969900183),(1570,1013431426018992285),(1573,62129789771824),(1574,65289410679069454651039877),(1575,6789217026189180969033),(1576,1008905280161546313),(1577,4649083970763082022958),(1580,65288783476248604302254213),(1584,53332488675359),(1585,62128917282833),(1588,572019281996005438),(1589,18777495625973131563187436888925708319),(1590,262474421784322899179739840558),(1591,7969822190145161560199),(1592,8560194581487600410695),(1593,30225949719762040749342724),(1595,53332153073695),(1596,83722024154955344087973961),(1597,2150168177918503742550628840448004),(1598,62129320009796),(1599,32039854985043495910416388),(1601,454917444139032612),(1602,77380144848956865694474416),(1603,6510190665),(1604,6510305367),(1605,7896021699202881994838),(1606,554004884023468108),(1607,77380144799411771564171424),(1608,52232909922324),(1609,1153061707843379407),(1611,30238650343432),(1612,4161085457),(1613,77380144799411771899830473),(1614,77077913344508114605703313),(1615,279253416822349843),(1617,9445881516150522241214),(1618,1876131),(1619,66498889792906709446082693),(1621,1148548761762881691),(1624,1153061707239088283),(1625,69827176546359),(1626,122060287959175),(1627,62126098292767),(1631,62125158744100),(1632,30239321481233),(1633,968373436022988947),(1634,77380661308244735987212496),(1635,62126098210833),(1636,1148541614803345562),(1637,62129789542417),(1638,62129789599785),(1639,119989060571853808136765446),(1640,72846304000435343800713412),(1641,9150634525732254580777),(1642,77380661380308926557970608),(1643,69521425955105635424600198),(1647,72846340934460285912645768),(1651,68010047175511386971357332),(1653,100616455241776),(1654,1148550411634614494),(1656,1013430327178879126),(1659,720662262176702604),(1660,1564849),(1661,101553901355201108105560080),(1663,14295662692),(1664,69822882502617717389164677),(1665,1013429776953016465),(1666,981901280825409620),(1667,591805464962424588981524570308),(1672,423386197889835030),(1673,423386197889835033),(1674,18611342114118500549486968396732039176),(1675,41210611658986026705897795244264685713),(1676,8560068465856640852101),(1678,1040457421293019305),(1680,463918596079820822),(1682,1040435979876753577),(1683,391853302507364377),(1685,47833453633555),(1686,463918595274121235),(1688,495452590436966473),(1689,495452590638293065),(1690,391843405828882440),(1691,77380144799411771899814089),(1696,9371914347487110922366),(1697,311992929976338370547801489438),(1699,508962288800735305),(1701,47832447107091),(1702,67075914219597),(1704,108097937136992260),(1706,65289927187903518518485139),(1709,508960090045882399),(1710,981897982155816976),(1712,1148541614467629206),(1713,77380144799411770892746909),(1714,62127776063527),(1715,9408924972109151125670),(1717,999917878961823879),(1718,67103352950413652806238343),(1722,30830486416546749686530052),(1723,62129655373895),(1726,267427088746545632187410620462),(1728,1071983720276877513),(1729,477406850476720132),(1731,7896107245602079424593),(1732,1071983720276615337),(1733,21762140573662811898560516),(1734,3910952963297755062278),(1735,508967237542551600),(1736,1008926177124515936),(1738,495452587550883862),(1739,999917878961954963),(1742,47830836387860),(1744,64987179116064012466552977),(1750,990909029500002437),(1752,454910297112125460),(1755,14647043587536429703177),(1760,968375087236694169),(1761,7969822190145161552008),(1762,1148550411634647238),(1763,69826572509246),(1765,463901001410486280),(1766,3911137636723550945326),(1767,104465954168871),(1768,8707894637619850805385),(1769,222104033468420),(1770,62129655382057),(1771,454917444138770437),(1774,77380144799410671112659097),(1776,1783483732796809294),(1779,217710416355359),(1781,67077793497165),(1783,495452588557656105),(1786,391851654649405465),(1789,3911169136079868846086),(1792,10773353456489376055300),(1793,16107003945),(1797,3911029528889869533223),(1798,1004372540053184550),(1801,160531382312981),(1803,8486502191785355886792),(1804,572013782222954537),(1805,25994783138088232987705348),(1806,9371783759592135377046),(1808,4169441591702118301745),(1810,6107603012),(1812,55531444805705),(1816,7248535643),(1817,14905446633252745166873),(1822,508963389520388169),(1823,98964570103895),(1828,6641575533350331662436),(1829,360328106927628293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751072 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c2007c1c91a01 0x29ec430407f8272 0x30746f0413983f6 0x2abc0788741029f) (w 0x198c19e85d505c2 0x2baa0b2c32510d2 0x36242f481698606 0x21b4103816510ca)) (q (w 0x4c442f813910ba 0x1fa4438807f10c2 0x5962d08af28273 0x6be2f481690fd1) (w 0x4e6438813902ca 0x21b20b2c1af10e1 0x4c442f883d105e 0x4e4438807f10c2))) (q (q (w 0x2b2c01741af82b2 0xc7c19381c50dc6 0xd4410a89eb0716 0x165c2c6858b03b6) (w 0x217403c81af0c1e 0x21a443281651b02 0x1fc430813110be 0x59609c883d10e2)) (q (w 0x1cac38f89ab06cd 0x2d0471489f107da 0x6be588832500f2 0x24f45428c030cbd) (w 0x6de0db88630932 0x126449e8a850cbd 0x163c0ff856b040b 0x6dc27a8c070bd2)))) (q (q (q (w 0x21a40d7885d0b3e 0x1f6c104886d0ae2 0x1574430813110be 0x1fc09c883d02ca) (w 0x2a34534407f90e2 0x1fc3d1849d10e2 0x884430413990c6 0x59c43841398272)) (q (w 0x3dc40741398272 0x596289886081ef 0x1e8c43881390216 0x38fc48a407f80fe) (w 0x166c0e588908273 0x69c2768a7e82cf 0x367443180ed0f8e 0x2c43086b11ab6))) (q (q (w 0x27c01981d4835f 0x1c84151825f1ba2 0x24fc0e58167046e 0x7ec68e859b00be) (w 0x2342df87a28067 0x21744c781190122 0xa8c446877e813f 0x25ec11a886d0512)) (q (w 0x263c019886503f6 0x1e8a0b3c80b00fe 0x18c04f8af102c2 0x263c42e811902ce) (w 0x1e8c08c8a40813f 0x1754042416795e2 0x534185408590c2 0x21b408c8085165a))))) (q (q (q (q (w 0x6fc0e4816712f6 0x217443281fb013e 0x202c03f898f0066 0xce03f880b127e) (w 0x58418b80631861 0x2bc43d18d2505ee 0xcc2d3893f001e 0x1fc405898f0232)) (q (w 0x13b4358400f83f6 0x64426a8c6110c6 0x1f1c019c8610016 0x18c2d3823904c2) (w 0x1944fc409f82c2 0xc5c3bf8de702cf 0x2de404f82890546 0x39c07487e902c2))) (q (q (w 0x7ec43481190296 0x81c15b89770f46 0x362a04fc0d7001e 0x5f40cc80c10082) (w 0x57413080ed0066 0xa2411c87c716f2 0x2a6c0b0831700c6 0x169c1bf820710c2)) (q (w 0xdb4548403385ee 0xb543f480330083 0x7ec03f80d7013e 0xadc00789770f46) (w 0x1332019c5a7040e 0x105c42f409f8b4e 0x194139842107e2 0x186c30f831d067e)))) (q (q (q (w 0x3b401e831702c2 0x33aa032c86902ba 0x21942ea80650232 0x97412f886d0dda) (w 0x8e40b7877f0512 0x203c0e480951a32 0x202c1258033013e 0x25dc3d185a703f6)) (q (w 0xce10382b7001e 0x12141a8848110c1 0x464029897f09ea 0x26040fd85a705aa) (w 0x19603f880b0066 0x3c4bb8a7b14f9 0x7ec16a8207056e 0x1fc40580331302))) (q (q (w 0x1fc2ff8064813f 0x1624328885e8183 0xb5408c8d1d06a2 0x202c019898103f6) (w 0x20b411c40d780fe 0x186c0ec82890532 0x35c43285d5013e 0x169c0fd80650bd2)) (q (w 0x196060886d0066 0x5340a5809f0615 0x304436806510c2 0x202c019898105aa) (w 0x3142019c1fb00fe 0x217c3e385cf00aa 0x1bdc01a84630196 0x21a4144828f0472)))))) (q (q (q (q (q (w 0x342f482871896 0x584034806302ba 0x14c620897e806b 0x464499877f006a) (w 0x1fc405898105aa 0xadc4bb87a303f6 0xcc42e800f040e 0x9cc0ca8244806b)) (q (w 0xa6466580c9062e 0x196213893300ea 0x21a401a8d190efe 0x1e8c0fd807f0ce6) (w 0x3c10382b712ee 0x2a6201ac03310ba 0x1e8c43487e90236 0x3c10382b712ee))) (q (q (w 0x1fa408d86f2813f 0x1e8c434809f051e 0x3c10382b712ee 0x314204fc86d0042) (w 0x2e2060c055126a 0x6741478199041a 0x132434f831701b6 0x1b642c940c98d7e)) (q (w 0x1a40ae88690192 0x1f1a064c86502c2 0x32418e803d014a 0x27c3f4815d01da) (w 0x8401a822d0466 0x219443680650efe 0x25dc3d1803310ba 0x1fc339800f040e)))) (q (q (q (w 0xd9a01ac869056e 0xe2c1c7872507da 0x380201ec15b0bf2 0x36c403787c10c86) (w 0x48401e409f82c6 0x3c42b884750192 0x30442f8a0b013e 0x2194032803505b6)) (q (w 0x217403f88690ce6 0x25dc3d1886d0066 0x1fa410382b7001e 0xb5201ac07f15ea) (w 0x102c6f3403d85b6 0x1fa40b08b27062e 0x8e414482d50232 0x21a401e81d1011a))) (q (q (w 0x1dfc328885f0b36 0xadc4bb87a31996 0x36242f4800f040e 0x19cc01a855d1c92) (w 0x21742b881fb00fe 0xbac0b1403d8066 0x12f403181a70e7a 0x2a4407848b0472)) (q (w 0x1a0c0e58d190546 0x1f1c01e89930592 0x19443038ad50b36 0x25dc3d18ccb0efe) (w 0x2c4378207056e 0x39246c485e9001e 0x1fc33980350aba 0xcc42e857103f6))))) (q (q (q (q (w 0xf632886b0806b 0x2d4a04fc00b006a 0x27a46a140c180c6 0x21ac2978411070e) (w 0x146c27a8e3116ce 0x21a460d874b0652 0x175400587a30ce6 0x1392064c86510da)) (q (w 0x17a45b38deb0a5e 0x13d410683511422 0x296c23e847f0982 0x260431e86430ac6) (w 0xb5408c80850192 0x7ec01a8861000e 0x217404f886510da 0xadc10389770066))) (q (q (w 0x3c434800b10de 0x21603f880b1302 0x1dfc04281af0fd1 0x19cc434886d00ca) (w 0xadc4bb87a310ba 0x1fc0198035040e 0x3e03f8af5001e 0x2c437811f0251)) (q (w 0x2de4547403390c2 0xcc61e885c806b 0x824436807f0f46 0x2c8a019c00f107a) (w 0x21bc4308007151e 0x373c10a40658016 0x26c4032806d0382 0xbc401983511a56)))) (q (q (q (w 0x2c430883d0f46 0x1c45e44033801e 0x111463b886280cb 0x13443464085881a) (w 0x203c13a80fb01d6 0xe9419f833715e2 0x30f41b58371010a 0x167c25583930fd2)) (q (w 0x17fc00386b106fe 0x20f403f820910da 0x3c005886f10c2 0x1d9435040858066) (w 0x2e7a04fc8630c46 0x1cac44a81c10652 0x31dc49484d9081e 0xd4a064c50118c2))) (q (q (w 0x196032807106a2 0x21442e80c90fd1 0xcc04f886110d2 0x20f4358820910da) (w 0xce03f800b001e 0xcc432800b0079 0x218c13e8b4a8067 0x1e8c03c8461098e)) (q (w 0x2e5442e403d8216 0x2194104886d007a 0x1fa042c83d0ca2 0x27d41cf409f972a) (w 0xd04631877f011e 0x21942cc820510c6 0x34007883d0412 0x218c26f885d06da))))))) (q (q (q (q (q (q (w 0x8244328599040a 0x21741b6809f10da 0x217c006800f107a 0x214417885e813f) (w 0x20f4436807f0066 0x292c34640c9801e 0x27c2118ccd0bd2 0xcc436807f010a)) (q (w 0x2b4a04fc00f107a 0x27c43180cb8c46 0xcc03f80c90292 0x27c2ff868c813f) (w 0x14942b5409f80fe 0x217c04f80c989ea 0xcc007807f010a 0x17fc064868c813f))) (q (q (w 0x1a7206bc03300fe 0x20ba073c00b0a5e 0x1a2407388630c46 0x27c16d807f0916) (w 0x21b4007883d0066 0xcc03f80c901ae 0x218c19a82d481af 0x217c08589350f46)) (q (w 0xcc04f82db01ae 0x3c41e807f0016 0x62c153898a8067 0x33b429382750bc6) (w 0x267443689870d26 0x4bc0bf409f90c2 0x2d8c1f981a1033e 0x1bdc18284d90dae)))) (q (q (q (w 0xa2c29a8c771252 0x140418b82950526 0x214430809f10c6 0x21641e886910be) (w 0x2c9455480c513a5 0x21a418b828b013f 0x264c3f48085107a 0x1fc007803305ee)) (q (w 0x33b2062c00b10de 0x1c43080d78a4a 0x21bc4c987e9010a 0x3c01982f70016) (w 0x21b4062886300fe 0xbdc41e8317052a 0x2e2a007c00f0066 0x2d461f832f0cde))) (q (q (w 0x1b3401b82648067 0xde2f083fb0396 0x2d1403fc28b0de5 0xcc4328037107a) (w 0x2c9c57683170512 0x3c43388690f46 0x202c3498bc508c2 0xdc24e878c806f)) (q (w 0xfc4a340378d26 0x118c22284350a92 0x16b423686330c6a 0xf2441e85d31562) (w 0x2a5c3af8b451392 0x1bdc379874310ca 0x17d4019850d0df2 0x2bac48a8b590bd2))))) (q (q (q (q (w 0x26b41448b270cc6 0x21c418181b10f46 0x3c4338869006e 0x199c54b40338c1e) (w 0xde181867d0cfe 0xda01fc5250b51 0x14941a288710792 0x3c433803309ea)) (q (w 0x14146098b628067 0x2c944e9809f16a2 0x21a41bf80379552 0x21601988630c1e) (w 0x58c0b081210bf1 0x2c9c1d9872b0816 0x9b41ca8670816b 0x82c18b85dd04d2))) (q (q (w 0x1c9c3ae86d305fe 0x137422184df018b 0x218c042885d164a 0x3c43388690066) (w 0x118400586b10c1e 0xee250803a8067 0x14144e2828f013d 0x21a459289d31662)) (q (w 0x332042c03310da 0x111c04780a51672 0x28a073c499034e 0x1dfc55f8de702ce) (w 0x21a43d18b2701ce 0x1184358886d0f8e 0x27ba051c0210016 0x203c0518149034a)))) (q (q (q (w 0x1f1c24c8d971806 0x1ac4064808510c6 0x28e00584610066 0x1842073cde1122d) (w 0x378407382310702 0xe32073ca2d10d2 0x46c073841106aa 0x58c0b080f10242)) (q (w 0x16046b281ee823f 0x4a62f6841106aa 0x2bec6f080e708d1 0x102c35586eb0252) (w 0x2c9c08f806f00d2 0x28b40d887a3105e 0x21443180a310ba 0x219c15b88690192))) (q (q (w 0xcc43684610d62 0x2d2037c00b001e 0x21659284dd0886 0x1bc438889902d1) (w 0x2472019c00f0066 0xcc3f4406f8206 0x28e09881648067 0x219205ac03310be)) (q (w 0x13641a48651182a 0x21a46308c771252 0x217c08588610a02 0x3c43387a30fd2) (w 0x298401a40e78066 0x4946ce8361006b 0x2712081c9210a02 0x107402b411f851e)))))) (q (q (q (q (q (w 0x14d429c841309f6 0x40c430805513c2 0x1fa4433885f10d2 0x218c0738033001e) (w 0x1541f388608207 0x13ec06241298a6a 0x14e420c840f0fd2 0x21a4430805513b6)) (q (w 0x39c0ac81030252 0x219c019885f10c6 0x56408183e7001e 0x3c433886301ce) (w 0x1adc26084e481cf 0x4ec073852f10d2 0x217c02a886106b2 0x40e00788670066))) (q (q (w 0xd444498a3f10c1 0x9a413685808253 0x156460b8826825f 0x2c0409783168277) (w 0x217c09d8cfe825f 0x21a409786f90ed6 0x296c60d8c8c8277 0x194443285591286)) (q (w 0x4a408188670276 0x2d407384f506fe 0x40e007803310be 0xcc42f825301cd) (w 0x2ef409a8d8c8253 0x17f443088090fd2 0x38c45bd802d043a 0x2d3c2ea82710bda)))) (q (q (q (w 0x156457189430412 0x1944519886510da 0x217415b88690252 0x21c407384f50206) (w 0x219c019885f016a 0x2742294129801e 0xc74239839d01da 0x8245a78117107a)) (q (w 0x28cc432886d0ab2 0x11e412984a50ca2 0x4a41a88a3f10c2 0x3c433810310ba) (w 0x2d443880e709ea 0x1a82081c03310be 0x4d642f8129875a 0x285c07d8009101d))) (q (q (w 0x2194104883d12ee 0xadc6d6865115e2 0x21b442e803310be 0xcc42f80e704a6) (w 0x1cc4088821c8013 0x2e406d819a81f7 0x24cc034840b07d6 0x1b0407d885d06f6)) (q (w 0x58409789690dee 0x4643f4835102ba 0x12442928aab090e 0x219c4348055126a) (w 0x21c4019885f001e 0x1e8c08180e7016a 0x219c54d8aba8173 0x3041ce40fb801e))))) (q (q (q (q (w 0x21742d18351094a 0x2e4081886101f6 0xcc42f80e70f46 0x1d2c1298a328183) (w 0x21b209dc8650ab2 0xc740608445022e 0x3ec42e86510276 0x2d4438803310be)) (q (w 0x21843d1810301ce 0x30600788670172 0x120407dcb790e59 0x9d409288bf0792) (w 0x30429085270fd2 0x1e8c05c886114c2 0x21c4007886710d2 0x2e608180e7016a))) (q (q (w 0xcdc21c83930739 0x219c1a8889306b2 0x218407384a7001e 0xcc42f80b90216) (w 0x45e25381288183 0x116c08b858710d9 0x2194060847b1286 0x149c13a86510792)) (q (w 0x21c400788670a42 0x21840738103016a 0xcc42f80b90216 0xbdc4ce8d8c8183) (w 0x34c42bf86170bde 0x243455d86430e36 0x21a4436800906b2 0x40c05a8871056e)))) (q (q (q (w 0x3c43380c110c2 0xcc42f80b90216 0x129c05a8871026a 0xcc42f80b901ce) (w 0x14cc1e786708013 0x298407d400f89c2 0xce2808921024a 0x1ac205ac1250901)) (q (w 0x4bc35440b98016 0x31cc199804b0e22 0x217c43480d91552 0xbe41fb8c528183) (w 0x3046ca82c5124a 0x21a423484671746 0x21640f2885f09be 0x2fa42bf40c18012))) (q (q (w 0x36632386430586 0x2f3c57185591039 0x11a40608ba31616 0x2e5443381e501b2) (w 0x11d4307886910ba 0x20f442c80c909be 0x2e4438885f0012 0x137c1c085388183)) (q (w 0x30a4059867081cf 0x39c2bf86450c7a 0x79406c89f308ce 0x216442f84df10d2) (w 0x29ac10040b38012 0x27cc4328e490b2e 0x17fc004860f10be 0x1aa206cc87110ce)))))))) (q (q (q (q (q (q (q (w 0x1d6415f80e785f2 0xc9c1928ab11462 0x37140a982768207 0x1b4a08bc5ff0b2e) (w 0x28c415f82f9181e 0x45c4328b1100ca 0x116433885d30206 0x364323863f08ae)) (q (w 0x30405988670bfe 0x183c43488710192 0x216442f84df0172 0x137c5008009107a) (w 0xcca032c86310be 0x2c1c5e38c910056 0x14e44b486f90e2a 0x2ce3638b310a6a))) (q (q (w 0x216443484df15fa 0x24431886d0412 0x19641e806510be 0x9e013802d0431) (w 0x19401e882110c1 0x216441e886310ba 0x359c433403d8012 0x34ac0ed81e506a2)) (q (w 0x5745bc8a8f1a96 0x27845b788610256 0x82443682ed0f46 0xf41bf865110ca) (w 0x218c032846110e2 0xf6004883d10b2 0xf40988a7510c1 0x194004886310b2)))) (q (q (q (w 0x244108858807b 0x15429a406590c6 0x218443189d310be 0x2dd44e240b980ca) (w 0x30653186d30246 0x2e443184fb0fd1 0x216443484190182 0x2e429c83ef078a)) (q (w 0x19443080550f46 0xae2064c00910c6 0x194436388650df2 0x15429c80c90762) (w 0x218442c886910be 0x156431800900ca 0x2d441f784510181 0x1941e288691552))) (q (q (w 0x216402a87a30172 0x1fa202ac00910c6 0x1b1c42f8869013e 0x42c004885910da) (w 0x218c032886100aa 0x1fa4663877e8183 0x2c7c5cb86d28193 0xa44245831d0232)) (q (w 0x13d401e88690942 0x14e41f7840d1552 0x216442f80c109be 0x218402a810b0012) (w 0x36605c886300ca 0x2e427a8407091d 0x154032886101a6 0x16c13380bc8207))))) (q (q (q (q (w 0x9d425f88510da6 0x35406980ab0206 0x68c1548a51145e 0x2174212877f012e) (w 0x14e420683ef01b2 0x1f1c06084df1552 0x21c401e886310d2 0x42c42f80b9078a)) (q (w 0xf6032886100aa 0x15601e84a70d41 0x2184292849d15cd 0x21bc02a885f000e) (w 0xeb401e86930016 0xeb401e4055807a 0x6e428680c480b7 0xdcc42e8867122a))) (q (q (w 0x21a4244894106a2 0x2442c82fd0c1e 0xd1426a805510e2 0x13bc274827507d6) (w 0x1963e387e9007a 0x253408a850d07f9 0xbf405ccaeb172e 0x19408c80b88183)) (q (w 0x13a413a83eb0fd2 0xbf4307803d09de 0x217c3e3800910b2 0x19602a88710262) (w 0x4640dc8351158d 0xfe460980c10da6 0x12fc17e8aeb122a 0x112c114877f0fd2)))) (q (q (q (w 0xf44348a8d0a9e 0x217c00488590c1e 0x2e602a88710262 0xdbc0b989ef01ed) (w 0x87c04e854f090a 0x19405c885d088a 0x216444087c7007a 0x16c02a88710012)) (q (w 0x196311803c80b7 0xbf401e844b1315 0x154438800910b2 0xdcc70c88668173) (w 0x306004885906a2 0x46406980211585 0x13a413a80c10912 0x6a42a787c709de))) (q (q (w 0x1fa4660803f0efe 0x2442c88690172 0x2184032805510e2 0x2c437885f000e) (w 0x16c051883d007a 0xfe02a887100ca 0x165c4a682670401 0x245443285e907f2)) (q (w 0x14bc4348b6115d6 0x1e8c42c82fd0c1e 0x217c4338009007e 0x15601e883d0146) (w 0x1b645828dd70f6d 0x191432386a90de6 0x372c17382c50516 0x1e402a81e5179a)))))) (q (q (q (q (q (w 0x217c42c82fd10d2 0xfc3d1883d0146 0x2f5416240558012 0x16e17e81e51c32) (w 0x17a402d8b9310cd 0x217424c8aeb151a 0x217c003886100aa 0xf442c82fd0146)) (q (w 0x20f4005886f0012 0x1494689886080ab 0xf4004885909ea 0xfc3d1803d19da) (w 0x79a02ac05510e2 0x15602a80a38012 0x2442c81e50899 0x20f402a88670f46))) (q (q (w 0x48c5d74055807e 0x21a434487e905ee 0xfc3d1800910b2 0x2e601e85250d26) (w 0xf4297832310b9 0x24430885910ce 0x34dc19b88728183 0x11142db84a51a0e)) (q (w 0x1c42f81110182 0x21bc30180b910c2 0x15401f87a30016 0x2e601e86930ce6) (w 0x1e8c0608a1904fd 0x28c3398055007e 0x279c05c803d0d26 0x2e601e86930172)))) (q (q (q (w 0x17d4060c7431391 0x34e57585d30bee 0x3664828a391105 0xba07bc6fb1375) (w 0x36407b41039c52 0x21a442e8aeb0bee 0x219c02a82070c1e 0xfc3d1885f05fa)) (q (w 0x21c4004813110b2 0x34c31a40d98172 0x1b6c06c84450b6e 0xf4434813110be) (w 0x216417e886700aa 0x34e05c88710012 0x4ac57586a71be9 0x366004885910c2))) (q (q (w 0x36406985e915d5 0x219c05c887105fa 0xfc3d1800910b2 0xfe433689ba807f) (w 0x21a417e8aeb122a 0x15c4004860f10b2 0x286431c40b9807e 0x261c2ff82290146)) (q (w 0x168405c88710d26 0xfe01e8055007e 0x1565c6812702bd 0x60a051c9310079) (w 0x194443285d50a86 0x28c206803f10da 0x217c112847307ae 0x2c4378861000e))))) (q (q (q (q (w 0x13c456e40a3807a 0x10c43bf885d0532 0xf5c05182751a06 0x2184003885f08e6) (w 0x21bc01f886d007a 0x1f1a05cc2250016 0x1c42f80b9020e 0x2e6005886f10c2)) (q (w 0x10e421880a304e9 0x24cc497885d01da 0x1e8c430812b007a 0x28e00488590172) (w 0x340c22385210305 0xfc43680a30efe 0x2c4378861000e 0x13b431340a3807a))) (q (q (w 0x2184003885f0f8e 0x2c43780a3007a 0x13d411387e88147 0x218400488590146) (w 0x216466387e88147 0x1dfc01f886d0012 0x2eba051c0a30173 0x3663f480d385f6)) (q (w 0x217c25387a30256 0x218443880a3000e 0x21bc0048859007a 0x362005c8690016) (w 0x28e004885910d2 0xf443889370015 0x3dc05187a281ef 0x84510838c81ef)))) (q (q (q (w 0x32d4541880f06a2 0x35941588d030de6 0x331c16282c10efe 0x1e8c5fa87e905f6) (w 0x217407b85490146 0x2442c8869127a 0x21c4005803d0a4a 0x28e206803f10da)) (q (w 0x2c01e844704ad 0x28c03280c98192 0xfc436800910b2 0x24064885881ef) (w 0x32601f80a310da 0x217407b89330f45 0x2c01e80c90932 0x1dfc21b8bfe81ef))) (q (q (w 0x28c064854901ee 0x2c01e8525007e 0xefc5ff40a390e2 0x293c20389228193) (w 0x13a41ba8275101e 0x6a42a787c709de 0xf4292806517ea 0x1e8a032c8710016)) (q (w 0x2164434806501b2 0x19605c80a30012 0x28e032800909d5 0x46405180cb0f45) (w 0xf4438800b00ca 0xf624c8b288017 0x196005813910c1 0x1c0c2f885f30181))))))) (q (q (q (q (q (q (w 0xfc43685f10be6 0x34a01fc00b10d2 0x143401f40a38246 0x194098885f0fd2) (w 0x216417e800b122a 0x2baa01fc00b0012 0x2442c803f05fa 0x392c35540098016)) (q (w 0x1b4c37b846d08be 0x1d1c4d68b590e86 0x1454331812d0266 0x2e18189150a1a) (w 0x191c1388d4d0da5 0x2bac00582c1058a 0x245428685150cc6 0xf4450a400b8606))) (q (q (w 0x14842938bba807f 0x7943bc867a80cb 0x193c00440b985fa 0x1b4c14786a48183) (w 0x34e29480c88197 0x36626f8c3f1701 0x159407bc3d3184d 0x5cc043851c820f)) (q (w 0x14a4245410b93de 0x35545f6851c8223 0x2f6c5c84115989a 0x11c0198d74822f) (w 0x248429b892907da 0x2de40b085011912 0x14744aa8a9c8253 0x12845f688330062)))) (q (q (q (w 0x52c28e40318292 0x14945e24131829a 0x20a451f84f2826b 0xed41df83690a46) (w 0x4ee00387ac8273 0x1c40f41538f56 0x1c3e7415b9036 0x16ac642415f8fa2)) (q (w 0x2eec0038d0482cb 0x5be2cf895082d3 0x5f646580071175 0x22da0c1c4df0f9d) (w 0xb94004418b800e 0x65622085568323 0x220ccc7450f61 0x6240c6419b97ba))) (q (q (w 0x13bc2748012833b 0x1f3c0878b08835f 0x10441ad85d08363 0x1b4a0dbcb410716) (w 0x1c9c29841b988be 0x13dc4af41cb89ba 0x7562ea850883a3 0x14720ecc1430915)) (q (w 0x220f3c48b028e 0x7640f341ef8caa 0x79e5498b5483b3 0x7fe42183251089) (w 0x8060d7873d0635 0x26ca102c91317f1 0x1cf427482098032 0x74104421589de))))) (q (q (q (q (w 0x6560d381948413 0x87619286e90679 0x82210fc5f10e05 0xa1470b42218872) (w 0xf342c34225890e 0x13ca113c61b0c3e 0xed42a68555034a 0x79465f4229877e)) (q (w 0x6562778194845b 0x14145b181670e55 0x2d440428b25164e 0x5845548b7913a6) (w 0x49409441678246 0x48c499412994c2 0x7ac0f68882845f 0x2b2c281853283d7))) (q (q (w 0x81641f820483db 0x8c60b18db702b9 0xc22119c007108d 0x140409442538a0e) (w 0x95e2cf827a8253 0x27fa082c1050011 0x14d212ec3bf0a52 0x71c004425f89b2)) (q (w 0x9964878008838f 0x22134c2b50011 0x43c0044271923e 0x3f607e8008821f) (w 0x2207cc0f90011 0x194c00441098212 0x9de171800884eb 0x220e6c1cd0011)))) (q (q (q (w 0xb64004427b85ae 0x73e0e7800884fb 0x22080c1010011 0x330c004427f9822) (w 0xa166aa80088503 0x22148cc590011 0x2b44004429d989e 0xad65028008855f)) (q (w 0x2215dc4c30011 0x1ccc00441e183c2 0xb364458008858f 0x2216bc6750011) (w 0x2f9c00442d9956a 0xb7e2be800885b7 0x22171cbb50011 0x322c0044115822a))) (q (q (w 0x6c60d8800885cb 0x220f3c1e70011 0x87400442e99372 0x87606088c28013) (w 0x86212ec49d04b9 0xfe44a442ed852e 0xbbe331867b122a 0xbc656588cf0719)) (q (w 0x15ba184cc911291 0x18741c681db0b82 0x85c18e81bf0ba6 0x2adc1768add084e) (w 0x183c32b829700ee 0x15ba03bc20706fe 0xa5e2ef863b07ae 0x186c7188b590da5)))))) (q (q (q (q (q (w 0x198c6f58c070e82 0x886218822085db 0x1b4a185c1bf04d1 0x375413983f116fa) (w 0x31f2190c5d5078e 0x9cc48c86d30656 0x1b4c19581d48647 0x7562ea8adb0e86)) (q (w 0x2b6c42a88ff0641 0x23b42ea81ef1186 0xa5418b80c1120e 0xc9e060890710aa) (w 0x322194c49917ad 0x15546478221107e 0x1ac35540c98a4a 0x1754241406b9462))) (q (q (w 0x14842748834865b 0xcd6303868c8663 0x1e9a19bc27d05a1 0x22e219fc0c7144a) (w 0x14a434243419796 0xd2605187f0868b 0x9d40cd4353917a 0xa460d4829086ab)) (q (w 0x2dcc17b855b1bdd 0xd860af87de86b7 0x23720cec19d0325 0x5ca1b8c325173e) (w 0xdd604384a1028e 0x2b6a1bec9490cf1 0x1c9a1c5c3a9184e 0x14e429a841909f6)))) (q (q (q (w 0xe4e06088d2871b 0x14e21cac1bf1905 0x4140bd43ad9b0e 0x12c158813c8763) (w 0x7945b982e7058a 0xbf4379894d0d9e 0xb9e05187f4827b 0x1fca1dcc0a30fe5)) (q (w 0x22fc01943c584a6 0xd7c52c847a8067 0x328a1e9c4fd0bda 0x13e412f43d78d26) (w 0x215c12987e684bf 0xf8e4a7891487bf 0x21521f3c40b02c5 0x7bc42280c10466))) (q (q (w 0xfc61f7802e8467 0x5c21f9c4110c31 0x270a040c081028e 0xc0457541718e3a) (w 0x14541d943fb8bee 0x31453143fd8a1a 0x13ec28280c487ff 0x11b41e5870a8803)) (q (w 0x2fac6358b548797 0x17ec41d440589be 0x102638e8763080f 0x2db46158b2516c5) (w 0x7bc422884f0a72 0x9d4425884d0ab2 0x105c2968400882f 0x137c4e98b95109a))))) (q (q (q (q (w 0x94c42b860f06fe 0x1f9c42781ef108a 0x19f437c83fc882f 0x26b4575826d1622) (w 0x213c136c3030cc6 0x7bc42282751096 0x248a20cc7e710ae 0x13a42ba84218e72)) (q (w 0x1494349854d09de 0x212424c84450832 0xc9a20bc807082e 0x2d9458c85bd0cae) (w 0x201c27784e90e72 0x126420b827503de 0xc8c30d43278a4a 0x175418b8adb0446))) (q (q (w 0x213c1938a710efa 0x9d442581ef108a 0x1264339841710a6 0x1df45f043238a4a) (w 0x212c191840d088e 0xc8e20b885304ea 0x274c202896b0e7d 0x212459885d516a2)) (q (w 0x212c42786730646 0x11d40f7884504ea 0xf7c191c41710a6 0x13541704327909e) (w 0xf8a1efc2751096 0x17c417643e389ea 0x175442785170e4e 0x1df442982751096)))) (q (q (q (w 0x2b6c27183e314e2 0x12640f7884505c2 0x212c2ea83271092 0x215c20b885304ea) (w 0x105c42983df0646 0x752191c32310ae 0x175433186010e82 0x5c63838170864f)) (q (w 0x1c14106c20d141d 0x237401481c30db2 0x2c7c26f8b1108da 0x9d442581ff109e) (w 0x7bc42283231086 0x7bc588884487bf 0x374a1f1c2751096 0x11b2202c0f108c6))) (q (q (w 0x1b8c70080290cde 0x2f2c54a8e250766 0x211442785591716 0x212c0f781ff1086) (w 0x105e1f1832304ea 0x401283671405 0x1c1c371871d1c02 0x190c64184570766)) (q (w 0xe3c1f68a028003 0xb0c4bb817a86cf 0x1140d2849d020a 0x1f0434f87a10086) (w 0x18c01281c30db2 0x1164641800106ce 0x211442786470c86 0x7bc0ff884308ea))))))))) (q (q (q (q (q (q (q (q (w 0xf7c42482751096 0x10e191841707c6 0x1f04364866901e5 0x119c2b38e010dc2) (w 0x212c6d8802903fe 0x210c0f7884504ea 0x327c07940458646 0x1b243d0897705f2)) (q (w 0x1b843e082690d52 0x11432281c30db2 0x3b40df8029109e 0x9d442580431b62) (w 0xc8c42181ef108a 0x1141b38c7e808b 0x7fc42780291c4a 0x212c0218db107c6))) (q (q (w 0x210c0f7884504ea 0x210c42283710646 0xc8c13a884b03de 0x239a021c7c50466) (w 0x1ec2022c8ab153e 0x1562368055064a 0x2672035c06b0ded 0xbe403541ff934a)) (q (w 0x8ce107836680d7 0x270a161c5eb1259 0x10bc5c987a9064a 0x26a438f87351826) (w 0x17a42ed872b0e0e 0x2bac4e485150a1a 0x94c00387ad122a 0x1e6c2b887b90f6a)))) (q (q (q (w 0x2ca4244432385ee 0x1bc406e846887bf 0x1bcc54b84c50c92 0x2bac4e485f70bb6) (w 0xc8c3d98559122a 0x198c15b82f70f6a 0x17d42fb874281bb 0xbdc3da87b315d6)) (q (w 0xc945fd89c28647 0x26a43d4871f1826 0xfe45c98de11292 0x15c448a8aeb0bd2) (w 0x136c00387ad0646 0x1ed406e84df09c6 0x37641c87b905ee 0x374191c1ef0f55))) (q (q (w 0x1ec4193832281bb 0x1ed406e8275064f 0xb340a682de81bb 0x267402142cd85ae) (w 0x1e64307879f059a 0x1eb417b80dd0f7a 0x382a166c323000e 0x186c2bd8579051e)) (q (w 0xcac2c383c707c7 0x31f40f787ab15b6 0x1ed43d885590baa 0x1264538432b856e) (w 0x8543d4852507db 0x2c1c1f584110f5e 0xa3c3b986f90da6 0x161c30d86190532))))) (q (q (q (q (w 0xcaa10ac60f0f6a 0xb3616687b304ea 0x13c05e82871869 0x69c3498a4d01aa) (w 0xa1e3cc80a90896 0x1612195c4430719 0x306c182c3050886 0x1eac550813a871b)) (q (w 0x9ec16b81ef058e 0xcac67d413b8f3e 0x1ed43d58aa909be 0x1ebc5db81ef0e76) (w 0x1dcc1508287062e 0x1ed409d80431932 0x1e6c186830f05ee 0x3743de879f1302))) (q (q (w 0x354206ec2cd0f72 0xe3c1c48023008e 0x4ee26f8a1c8047 0xa1e08e81270d3d) (w 0x21e2150c4df10ed 0x67a166c877000e 0x2ee20cfc515016e 0x97c1d986f916b2)) (q (w 0x10a16bc6630a5a 0x73c021423f847e 0x1b2c0b7851c839f 0x295c0f68004871f) (w 0x2fb4142889c800b 0x52415741ed8942 0x50c0a3889c855f 0x51c4ea848a87d7)))) (q (q (q (w 0x230c55588e10726 0x241a20bc39303de 0x1c242474419996e 0x540ac80c704fa) (w 0x23b200ac147001a 0x6fc26f827511ba 0x23fc0e5442584d2 0x141427d84251296)) (q (w 0x5600a888713a6 0x72e26e8a630a69 0x230c4ea80151001 0x25f424e88e1092e) (w 0x22da00ac393082e 0x178431b439395ca 0x8ee11d8042882f 0x128423a8955071d))) (q (q (w 0x1a1c67c83da871f 0x52413e8ade87b7 0x4740938d8a884b 0x253208ec15d02c6) (w 0x10be659842787f2 0x6720f9c1f30431 0x67612580a919ee 0x7c40985e50695)) (q (w 0xb7a10cc141028a 0x24ea218c193106a 0x1e1a219c1410ea2 0x10e63c48795000e) (w 0x93c60681bb0625 0x10ee5a286f28377 0x110616688bd0145 0x1fc2226c2a113b5)))))) (q (q (q (q (q (w 0x27ea228c8b704a6 0x9b43b044538892 0x116e3a685250fda 0xdf454b88cf1285) (w 0x1a4c3b0866304da 0x1d34712845b1936 0xf243a9852f063a 0x1d5c3b8834f07ba)) (q (w 0x11d428e816f03de 0xce4138434f8632 0x2bc1d94271869e 0x2be48b8e2517f6) (w 0xc6219cc6931989 0x9d41a6834f8722 0x1c024427184e2 0x9c43b6834f0eae))) (q (q (w 0x101406c40498632 0x66c2ac8b85134e 0x5bc06387711796 0xc6418e874d0a3a) (w 0x1243e58753069a 0xc740ef40d98eae 0x3643ab80490f96 0x97c3694049869e)) (q (w 0x2de463d40d99736 0x97e0928501117e 0x10a024c2750091 0x5bc28f42718b6e) (w 0x886222822082df 0x192080c1010361 0x9f429e40658a4a 0x1be0d1806e8363)))) (q (q (q (w 0x2d92100cc450401 0x126406443198a56 0xb8e13e82e28193 0x4d208ac4a10229) (w 0x172448c41358d26 0xdf62e38748869f 0x2d9a0ddc2550375 0x171c35243918182)) (q (w 0x87e2f9821e87bb 0x269a196c5c70659 0x265c56f44058ab2 0xa8c0214473856e) (w 0xa9615280428547 0x10a0e4c1c90085 0x16b402141c7838e 0x11e62d8804288ef))) (q (q (w 0x10a23dc5a10085 0xaa402144838b4e 0x86e10d80428553 0x10a14fc29f0085) (w 0x26c0214097812e 0x27604e80428137 0x10a048c0910085 0x224021408d811a)) (q (w 0x7360e680428113 0x10a16ec2dd0085 0x7d4021427b84f6 0x7de0fb804283eb) (w 0x10a0fec1fd0085 0x25402141fb83f6 0x8ae1158042812b 0x10a0fcc1f90085))))) (q (q (q (q (w 0x644021427784ee 0x8de11b80428323 0x10a11ac2350085 0x8e4021423d847a) (w 0x80e10382028087 0x16f211cc2070559 0x81c05042ad840e 0x81e2e483468143)) (q (w 0x2c321a3ca5f0ec1 0x8841cd448589b2 0x100429a42218932 0x128404e83a08923) (w 0x106e18d841a892b 0x9c424a8a670f4d 0x12418d87550a3a 0x124c3ab89d309ea))) (q (q (w 0x10341cf839b00c6 0xf0c1108d910a72 0x147413883b7077a 0xe6e024831b0eaa) (w 0x124c1d080630835 0x1e9c1cd84df0eae 0x9c41108d91092a 0xc6c28e80490eaa)) (q (w 0xe6e1de83c3076e 0xa743b084d50671 0x14743a682770016 0x1b8c0cd81c28673) (w 0x137c1d98371187e 0xe862ae8e251622 0x121a20dc159018d 0x1c3b684a113aa)))) (q (q (q (w 0xe6a249caa70636 0x7bc3ab8169053a 0x31c1de83c3076e 0x9d43a9827702b2) (w 0xce4031824c892b 0xcfc3f6832502f6 0x4140d2839b093a 0x137c3e5801f02d2)) (q (w 0x9dc13a8753092a 0xf0c1db81ef0eae 0x9360ac80c7077a 0x225c3aa800b0ec1) (w 0xcfc6608d5d08a6 0x14743a6849d0fda 0xedc18d87570092 0x56406383bd0786))) (q (q (w 0x9340f786290eda 0x3cc63c80228017 0x275c4f981c101be 0x137c19288dd1c52) (w 0x124c3aa41c19622 0x1d3400587cb0382 0x56406381ef0eae 0x9d43a9400b849a)) (q (w 0x30444e400b8016 0x162a005c00b018f 0x14742ff86770636 0x93628e847b0ec2) (w 0x4a6094844304bd 0x1f9400581610f4d 0x387212fc00b0f4e 0x6f4127825511d2))))))) (q (q (q (q (q (q (w 0x116c3a941bd8636 0x6f411084890b56 0x58408c8cf1003e 0x14740f784990eae) (w 0x1dbc00587a70092 0xd1c3f641bd84be 0x123c110c4f50a4a 0x280c6528752849f)) (q (w 0x2af41a8831b0eae 0x58408c8221049e 0x2c3d381bd0eaa 0x93e5ac86fa837b) (w 0x198c12789ad0fd9 0x57212ac9950e9a 0x4643ab86f708c6 0x82c18d8d61147e))) (q (q (w 0x1d8412687710376 0x1a43a6827b04aa 0x31c13a875300ea 0x2c3d381bd00f2) (w 0x1dbc05187ec80d3 0x2c3d3874d00d2 0x311453840698442 0x1d4c3bd845b003e)) (q (w 0xda413885ab00e6 0xe743ab83a50636 0x1d540f784450932 0x1e9c024851d00d2) (w 0x7e0de80630016 0xba419281bb0735 0x7c3e582750ea6 0x11d41aa8aa7018e)))) (q (q (q (w 0x2c3d3801f0f96 0x1241aa827a8093 0x1e9c00f87cb08ea 0x195c0d940498016) (w 0x1a600580c70092 0x6ce4b589c914c5 0x82c0dec9f912d1 0xc1c1264221880a)) (q (w 0x45c07782210ee2 0x1a413a8753187e 0x1dbc55382db0e9a 0x1e9c00f87cb0092) (w 0x3bc11040498016 0xe6c0b78771022e 0x66c14e8c3f0eaa 0xb6c23a874d0ea6))) (q (q (w 0x1e9c00f87cb154e 0x12613a80490016 0x1243b68007018d 0x2b82034caa70093) (w 0x27411d40c7834e 0x1114194416f85ba 0xb240e4823a84ab 0x10604a80411326)) (q (w 0x1aaa0e4c2dd1b81 0x96212fc4630d16 0x151a164c2a5053e 0x11d441b88b112fa) (w 0xe8a16dc3bf076a 0xfca183c09d04e2 0x13c068431b8bda 0x514034404f81aa))))) (q (q (q (q (w 0x1a2068cdc302f2 0x80a0a0c1450282 0x255459682d1061e 0x24c04e808700d2) (w 0x1e2a043c14902ee 0xca64c181a3198e 0x722075c18101d5 0x35ac10141c983f6)) (q (w 0xcfe60182028673 0x1ce46c8852b0911 0xe421a3c1111046 0x264c167436985ee) (w 0xb740b7823d04b6 0x1641f080ce82df 0x9c4154823d074a 0x5e40d6843d076a))) (q (q (w 0x8fa0bcc09d068e 0x2ea405f425b8552 0x383402d40bf98d2 0xe760e6826880b7) (w 0x1c3411d43a58212 0x15641ca43b5847e 0xede152823e872b 0x30447081ef0315)) (q (w 0x11fc1fa847c8317 0xefe5fe87f4877b 0x1f2046c08d04b5 0x19ec4a18c070a7e) (w 0x1f63318559152e 0x2cbc0a4837b10a1 0x71c11b425b8a52 0x11ec0fb850e846f)))) (q (q (q (w 0xf860f289bc8787 0x11dc2f082a50c75 0xfce21a8228854b 0x114e23b81cf0add) (w 0x116e2928aab19ad 0x96c245816b0769 0x337c589833b09e6 0xc1c04e836f12da)) (q (w 0x111424c852504e2 0x334a0b5c1a517ea 0x10d43018639082e 0xcee08c8d6084b7) (w 0x7941ad82c506a2 0x4c034435b8a4a 0x10d4009c01d0032 0x21d422688848033))) (q (q (w 0x2143fc401d90f6 0x105e45488bb0f66 0xb4a226ca8b1155 0x53613d81f9029a) (w 0x22d223fc6570d39 0x123e45088c1159a 0x1a20c5c18b118d 0xb640c38281074a)) (q (w 0x10940a6824b038e 0x34c00e82770a3e 0xeb446840d388fe 0x123c0c3c00709be) (w 0x34c0c5c18b0497 0x14d427a822481a7 0x13ec02b43ad89be 0x1fc44e58c870886)))))) (q (q (q (q (q (w 0x15e1d688a11182 0x229446f8e3d0d71 0x74c02b88b711b2 0x34c32b84bd08ea) (w 0x16ea02bc18b08fe 0x34e11a823d039e 0x14e4211840111e9 0x62e26f89d309ba)) (q (w 0x11340c58afd0ffd 0x19145c286d2875b 0xa2406981db057e 0xbec5988b250d8e) (w 0x34e226865717fa 0x331c06980970f09 0x34e45788a904ee 0x1fba23fc1c705b1))) (q (q (w 0x1b4a069c3ad01a6 0x14e414784c109c2 0x11345fe84431396 0x1fc445088c10846) (w 0x1ae2069c05701a6 0x229446f82770012 0xba069c0d3116e 0x13741f78917064a)) (q (w 0x290c51c89d316a2 0x113426f8afd0f72 0x1fba1d6c05701a6 0x124e226848f8146) (w 0x125607883331c49 0x34c1d684930f51 0x19bc18d43ad80ae 0x138434e89af14c6)))) (q (q (q (w 0x276c4e584c10146 0x22843d588bb1182 0x15c339844d075a 0xb9a18dc65701a6) (w 0x34c18d87af11b6 0x25c11f405780ae 0x1e0423b81cf0552 0xb643ea40d390fa)) (q (w 0x34c2128275038e 0x6d415a82770836 0x1fba069c4df04ee 0x342154c8a90802) (w 0xb343e880970346 0x6d40698789096e 0x2aa429a83a50552 0x183c32b827709be))) (q (q (w 0x34600381d300ae 0x1f5c47281cf05b1 0x1be417c831704d6 0xaa2069c277005e) (w 0x2c541f780d3056a 0x137c55485390a6a 0x34402b860f04ee 0x174c18e845281a3)) (q (w 0x6d614e88c881a7 0x389456d80d310f9 0x183c43f83ff1c52 0xfbc554800703a6) (w 0xc6e26f85390a6a 0x105c200829d0fed 0x19cc18d827b04ea 0x2aa400381d30c1e))))) (q (q (q (q (w 0x14d415484df0a6a 0x1c0e9860f1552 0x34c3d842a989be 0xffc7148e2515b6) (w 0x2c54003860f0f66 0x40c0e540d389be 0x183c06981671486 0xfbc5548b15000e)) (q (w 0x34e26f85390a6a 0x3bc078822101ed 0x1c2c07bce2515b6 0x34c45487a907fe) (w 0x2aa429c853507de 0x137c58a80070c1e 0x40e0148c7e81a7 0x15c33980d30551))) (q (q (w 0x244034405781a2 0x82c1c687f081a3 0x22f413a88b90ab2 0x15e02b88a11176) (w 0x21da069c3c10fe1 0x82c63641cb8692 0xaa65888e290ab2 0x236c13a88d7064a)) (q (w 0x15c46c88b7114a 0x5ec048801e80af 0x127408281a51ada 0x9d443e417b84ee) (w 0xe361d281d88637 0xeb62928277093a 0x2b6c10a43c180ae 0x1ecc71e8838842b)))) (q (q (q (w 0x9d43fb44178f72 0x11360d387768837 0x58c0b0812108c5 0x2392229cb270816) (w 0x21fc13d82750012 0x379c22986f68927 0x114c379449785fe 0x125c18b828f0dee)) (q (w 0xe04337846688a7 0x4bc30e861b0c86 0xc5412285ef0a7e 0x38f4229841a8937) (w 0x114e00381d30926 0xb7c475839504d1 0x1f740a6827b04ea 0xe5622988f5110a))) (q (q (w 0x274447883850af1 0x28c64b85c90b96 0x1bcc2318230870b 0xc5451c8b0f0756) (w 0x118c1f3423185f2 0x28e41f3c6f70de6 0x8c458e84538d8e 0x124e1ca83850ff6)) (q (w 0x28e418b826b07cd 0x124c3ff43e7963a 0xf0420b8395070a 0xf0613a88c8872b) (w 0x5f400388d11c7a 0x5ec3e64395872a 0x9a220bc52517ea 0xb7c50388a712de)))))))) (q (q (q (q (q (q (w 0x53413d82750f9a 0x22a400388a310ea 0x228c20b87a9091e 0x15c00383951156) (w 0x2fd40bd87ce872b 0xaac13444178a4a 0x9ec13a81011172 0xe143f842ab829a)) (q (w 0x105c3d582ab10ee 0x22ec46088a100ae 0x28dc6be42ab872a 0x258c2ac85d50bde) (w 0x22e21c2c3591a66 0xaac45a838504ea 0x228445e88bb1182 0x127411242ab872a))) (q (q (w 0x1a22112c5250d26 0xfcc22d43858d26 0x14941558693093a 0x14941c2439580ae) (w 0x1814658831087e7 0x1a4c27483451992 0x10d466a43458a4a 0x11dc0e782970026)) (q (w 0x284c15442978d26 0xfcc1a2829710fa 0x1fac24b83170512 0x1e943e4800703a6) (w 0xe5402b82ab10fe 0x105e06e86888553 0x180c0ae837b0675 0x105c134868501da)))) (q (q (q (w 0x9ec0a685250d26 0x7a19dc135038e 0xdee134826501fa 0xaa413d81bb0675) (w 0xaa61ca82ab00ae 0x9ec0e3837b0f99 0x205c43a8135029a 0xaa615580570552)) (q (w 0x2a54337810300a9 0x38a42ac8b1b06e2 0x1ed43d883251622 0xfcc1a2829680ab) (w 0xadc3cd82fb1432 0x1ecc3cc80550207 0xe5415480570556 0x2ff4121862c80ab))) (q (q (w 0x8be0518c97045e 0x8bc3fd83e70ff1 0x1a2430782f7163a 0xaac02a85250d26) (w 0x1ea202ac2a900ae 0x154455822f891e 0x7a02ac3950552 0x7e00d8011002e)) (q (w 0x90e47880a30ff1 0x2f2c0af81bf05b1 0x9dc13a88c9064a 0x19bc14e4297800e) (w 0x9ec13a88c91636 0x1eb41dc8007059a 0x5f445188cd052e 0x9a202ac00700aa))))) (q (q (q (q (w 0x53413d81c70202 0x206c1558877026a 0x1eaa14bc05700aa 0xa5c11282a98692) (w 0x15445e80570556 0x142c288846e80af 0x22e42ac89991836 0x1fc416e867304ea)) (q (w 0x89645a860f10ee 0x22d411289b50fe1 0x4bc2888206844b 0x49405a88bf14ee) (w 0x1eac3f88d2d06b2 0x22ec02b88b5044a 0x183c33980551142 0x104c61c40558556))) (q (q (w 0x1554114816a80af 0x1a4c64d8499088a 0x331c3f8412f8a4a 0x1dac203416b8f0e) (w 0x8961a58ade840f 0x31dc63083cd0065 0x86c36242298fe2 0x5a441282110456)) (q (w 0x264c5e283d70a42 0x8462228693054a 0x10a43c081a30f91 0x86e43d82a10a72) (w 0x21c08480f90735 0x9dc08a821b029a 0x183c28f837f0942 0x3c4110831a8437)))) (q (q (q (w 0x274c1f783cb01de 0x1e9443d82a116a2 0xb1a115c00703a6 0x71c13480ed0e16) (w 0x14e427a83ef178a 0x147c26f8b310a6a 0x1a6214bc27b0c1e 0x1aac0ae83b30dd6)) (q (w 0x2b6c19784650d5e 0x15642028b4f03c2 0xb7c46b85d51622 0x183c00381d304ea) (w 0x2c9c3e9827b029a 0x53414b87af0fea 0x195c34e821b0456 0x183c00381d300aa))) (q (q (w 0x1a7410d82968457 0x8ac46c887f029a 0x1c0e980550cae 0x13ec1ff421b8c1e) (w 0x14d43ff83ef08be 0x19cc46f84df0a72 0x122115c00703a6 0x51c0a183b5039a)) (q (w 0x4143e442ab84ee 0x128413b82ab02ee 0x3dc1ff42c7813a 0x274c1f7845f0796) (w 0xb1c3d280f78a72 0x74c1bf887b0542 0xb8c01c42c7800e 0x2742508275010e)))))) (q (q (q (w 0x3bc0de42dd84f6 0xf2c1058405187e 0x10041f7879b0fee 0x9d455485390a6a) (w 0x1d0c5c841bd89be 0x17e448882208637 0x82c588831b01e2 0x71c1db431b880a)) (q (w 0x18c08c84730677 0xd1613d816302ba 0x88437084651c01 0xd14078834988c6) (w 0x235c5938559080a 0x6f413a87af0fea 0xb1c13d81bb05ba 0x154339822b04e2))) (q (w 0x6ee10d800703a6 0x6ec46c80370ff1 0x1c0e9805506fe 0xb9c3d740378436) (w 0x58c0b6811c8377 0x23b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,144296673280160487534162332966706349637672),(1,255046176974984318072771493907),(2,21103644608691702647850617573237776408),(3,8120885333),(4,828724460621832265),(5,84122438516868),(7,67076719624269),(9,14631420108),(10,77078171274625285733941334),(12,1085491219885859020),(14,8855446078258771574838),(15,15101255843),(17,2951807851951332433938),(19,37936372719621),(23,123314566148801228547145804),(24,72543482182154138043023513),(25,32040334685963855008620569),(26,28412966872728725138612230),(27,5172583969057026186233578726539304),(28,574473094970082794893888102536),(29,549710364621833915466157047953),(30,4564091872093458728512109260570781),(31,8187912261),(32,347126566557003988708954807556446654242856),(33,8560081975006121230376),(34,125357748215893),(36,80273342496853),(39,7674638256168252833927),(41,9408911456361258516642),(42,9408875422067821846568),(43,62128917176351),(44,13825794191),(45,534855081420025464646959177766),(46,7969822193993922060423),(50,1148541615004549206),(52,9798992004),(53,262465353549246062918992281604),(55,7969700589106730508421),(59,8449153783441192722449),(62,4685950432914354946124),(63,217710416240681),(64,64986551926765506207555719),(66,3911146639524423262233),(67,631414709962808406561548083348),(68,110510113611816),(70,72846340749784110129520680),(72,84121834528808),(74,110510113595432),(75,84122371432488),(77,110510650499112),(78,110511187370024),(79,477434892519850015),(80,7379382251952721133609),(81,58277807513625),(87,152464114598846378007772556504097743904774),(88,72845898136035275568423069),(89,279806489102501444289336770615),(90,423386198426509337),(92,572017632728244265),(95,65289927034751441219412030),(96,249),(98,277330609134588629083677622303),(99,72846082459334432886194312),(100,9445881507353758081184),(101,32947139744651717431099441),(102,62871743399174749788635270),(104,689131016531525672),(105,954816453155651639),(107,1148550411634614487),(108,4686022492157391765550),(110,860288144343244824),(114,22541666254865),(115,213862125658167),(117,842259452048605331),(123,20937612825962455732760867021498417177),(124,10268876947),(125,2150190460839210870385625769623570),(126,10537312403),(127,3911092584232119427097),(128,10000318548),(129,42374030993403221504245610532051419160),(130,10537345173),(131,4132561604457372360708),(132,10268876933),(133,4868313155727798286914064020045970),(134,10268876884),(135,10537312389),(136,1148538315999994006),(137,990878239953133701),(138,8855405539813737365657),(139,32040260898990309553414164),(141,1787946096174227460),(142,210474592314395613216523845648),(143,34156065519223753127878687),(148,3911146640624136216601),(151,42374030995879101583064096006571499560),(152,1080982120351064196),(154,77077913344504263832076450),(156,9445746393866841956508),(157,59380138156052),(158,172882053839387663550061933063902654087192),(159,8523276335),(160,100615582834820),(166,118209782013992),(167,32039965697034235070947332),(168,963853893275656326),(169,963886878691368984),(170,68010268680581851062206621),(171,38387564236882973651804206),(173,117661972586617),(175,117661972529273),(178,77380144848955216427032752),(179,33853834095849140107075609),(180,8043744303019680432249),(181,954842293423734839),(183,5172588913864679066201855907274792),(184,2150187984959095424155178775420996),(188,2843673082237131650051588179256018723039608872),(189,68010268676051859934429224),(190,1035945576267456614),(193,116558702321757),(195,8855401035660125806677),(196,121508518387858),(197,72544035156586549396185119),(200,16711622696),(202,9445746394416463192209),(203,7181475908),(204,68914380037192360573607960),(205,1026874047126118425),(206,6383294111765681569937),(207,4685828813179729428497),(215,1013431426018943109),(216,127005875183751),(217,2190762709802665327811794007851038),(218,68916667753210325389451337),(219,10323037390634055798631853363558653531518306263048),(220,3911115114327568924718),(221,1008889886529028151),(224,32040260898986460457541656),(225,160531382312964),(226,160535408844804),(227,11611185192),(228,1040449723704746024),(229,954863183674900505),(230,11074052136),(231,15369281576),(232,53332421566486),(233,7181353014),(234,4169441597749902032942),(235,572024230469034015),(236,8855437073259546484868),(239,53332153114692),(240,828743702880755804),(243,6789068413999151587413),(244,9150598491985956544632),(245,32040334631903064811053077),(246,614083246664772770601980952696),(247,213),(248,136347965653079),(249,88859811120687052333850660),(250,100617059360808),(251,127005338427432),(252,100616522227752),(253,127005875298344),(254,127004801294376),(255,954825249047109673),(256,8302030241950000717958),(257,1035923583015108649),(258,574474001996506921287833665669),(259,67797240162556243585988085001572909102),(260,131956026753228),(261,6913040431),(262,436899746692014148),(264,347128061897959190262577949169774656167976),(266,42373503472468094244155366981094703128),(268,68008829591321131181178964),(270,14228062292),(271,572019282532999258),(272,3800484193325744799748),(273,62129655373872),(274,5172539391125172944655232657293396),(275,4169450606049205370928),(276,64076979613243066456637465),(278,508963386433019940),(279,900803495471939639),(280,4169347006763087880217),(281,250089580524227990205176815653),(282,6789194543930004275240),(283,8560118009301302558760),(284,1080961229026328617),(285,8560118003803140194344),(286,8560118009300832550952),(287,8560118009300698333224),(288,1148541614467506329),(289,126450682748953),(290,4649056922773548810270),(292,26576543850),(293,8855401042262497370209),(294,8523053361275547402280),(295,38387896282779897097945104),(296,26297235944888286975148036),(297,69826102698015),(298,72846340961486832418758792),(299,9408924972110761762992),(300,102266259734690),(301,348491517900040969106030820321029466202153),(302,77077507516136843392909465),(303,14942277077601376845828),(305,15906668685),(306,101166680875141),(308,12349374612),(309,56628540219439),(310,572015433571016735),(312,132506789158952),(314,229),(315,12416393256),(316,69826371133527),(317,12416639016),(318,12416639129),(319,1026922426577371176),(320,118207836004499),(321,1013422626637553797),(322,7969961814928219381907),(323,1751930493294796804),(326,32039854998555396720361521),(328,8302007711854148853893),(331,42540468332698237612710845792446488616),(334,828717862948085833),(335,132503030849576),(336,954863183070994486),(337,97318390079528),(338,9445818459157528158248),(340,954846691000483895),(341,4706088545451736921545129555828776),(342,9150666052579048063017),(343,118209782341785),(345,1116958684795822165),(346,828717863283630153),(348,15053052129185782046801),(349,100616455266454),(350,2324537477657939615752),(353,572019281995743270),(356,1085469776657268776),(357,1116958684124471319),(358,963886880704634934),(363,572015433302523921),(364,101166076895385),(365,614085362801569509209841533000),(367,131951932645510),(368,69826572492892),(369,896316942033559701),(370,963854442897129558),(371,1008864597090164761),(372,828717863283630148),(373,990879889488969749),(374,572019282465882218),(375,314468810054886610900305297438),(376,69824290562056),(386,3911146634576621060127),(387,72845750562080487002808360),(388,2150173131189781296628164590813204),(389,12349243429),(396,9408879927867479810249),(397,32040334703977154140643346),(400,4169441597750237454377),(401,10201235480),(403,8412399914581488386072),(404,67705786457160229979947063),(405,14942340134597726642207),(406,508966684363890692),(408,9408924968811823866001),(410,1148544913472348350),(411,104465886814358),(412,69521425955105633276846121),(413,8892375579808234537000),(414,508962288934920212),(415,4665503919507254170815735641989161),(416,8412670117363044614180),(417,574474001627504458328219648134),(418,77077913376011859439853588),(419,631417127851404185358423998560),(420,17115859211762699531802806757208670212),(421,7822243730107432730708),(422,1026937276696404100),(423,567514582789767214),(425,116553870139417),(426,53332085645337),(429,633902377437118297076432035881),(432,136353804877980),(433,32039707411088709291196422),(435,3726625152293264719880),(436,1148544913606688831),(440,55531042054180),(442,7933005263191407755399),(444,8781695141207252517064),(446,504463088360718382),(449,123705863905296),(450,1148550411231936702),(453,33853612707898658969395204),(454,72543740504142206884585512),(455,69823399088004176815374468),(456,1148544913606688958),(457,1008922871139590228),(459,69825498636335),(461,64985740206965421769293864),(462,101165002956840),(464,2150185511194637060238227968393241),(466,101165338501160),(467,9408956494009484279928),(469,222108462866487),(470,9408920465211928027176),(471,1153061708514517087),(472,7969822190145430036616),(473,1837526928123871308),(474,574473698252265853157117050920),(476,963828600145371161),(477,688158),(478,47834259382294),(479,123151745212464),(480,14362116182),(481,132506654728232),(482,963840146359984214),(483,62129789771817),(485,32039928803547739469324308),(489,508963389251969103),(490,1148544913673740489),(492,62129185620009),(493,9445881516151394861261),(494,4132561619851944771660),(495,37389040616189916651943943983011700886),(496,495452588020785193),(497,279807698323509502542696857640),(498,66800826302577616448790664),(500,8265109703064537825376),(501,9150553418602596302968),(502,68010268698601747129802897),(504,1010192925890979669756246368332),(505,1148550411231879358),(509,8523669551),(510,15053115179580162408479),(512,277330609134611149831533068319),(513,9445881510102470025350),(514,56631627030535),(516,7951016559375078141905445860212782),(517,1787969185918369801),(524,9150665990444895510559),(525,819230),(528,631415314462674765064131125410),(530,9408807852128613974169),(531,504464188006719534),(533,140754601893951),(535,38387896282777701161820206),(536,5172571589052354655896866856730758),(537,74961223059837116264530052),(540,1117010369560313872),(541,3911092574886270591001),(544,64685353588591571968974873),(545,53331616145439),(550,1013398437380734992),(551,62128782958640),(552,1008922873287229524),(553,34156065496703004802490386),(559,5704917069),(561,1824004580007124998),(568,3910993487447057424388),(569,1148519072331563158),(572,128108474212392),(573,132506789404712),(575,828757449729318952),(577,128108608430120),(578,6510305311),(583,900778204422660121),(584,33853834122877337424461855),(586,802215371960107053033738936341),(589,2555863416549323601272442890666014),(604,74961887070548030472773705),(612,213862125658143),(615,70126220870269782511984775),(622,53332018831433),(627,3911146642274008023086),(654,131951194325124),(677,1040449723772100743),(681,77380144799411771899355281),(697,7181492262),(705,391851654649405462),(707,508967787701157964),(747,8191327264451435749459),(764,1842018978516606982),(766,262470492258846274375459053572),(768,69826572550191),(773,77379554490088964775714969),(786,72846340961481334457966769),(789,477406851953369092),(790,2271810629665761323893946283327497),(849,216055242866692),(852,26106216494),(853,222652312633348),(854,88520954478622),(855,224851335888900),(857,88520953937936),(858,2400521),(867,7583752239),(872,47832446869511),(873,477431043759636526),(874,38085295865971522071543878),(875,3318043),(878,3252517),(879,77078171598925696362324088),(883,3252519),(887,26374651950),(889,26575978542),(891,27112849454),(892,27448393774),(894,123153825923159),(896,508963389318815791),(897,508966687317016622),(898,1751958535203831884),(900,7342632904284024488068),(903,32040113293506474567524369),(906,3252549),(911,3252551),(913,3318087),(915,1824016129241759820),(916,88859848225856477404135430),(918,262474421489161483201370275844),(919,279253416822579247),(924,8043748802220925706402),(925,3318097),(928,572024230469533775),(929,477432693496856622),(930,508962289740324937),(931,262470492295739760873408970758),(961,8892371098750474723463),(968,32040334496790128187555844),(992,10810246937490304999433),(993,69826370789398),(1004,62129655521297),(1022,9150490368207477612664),(1030,77380144799410671112683673),(1032,1117012568181407864),(1034,72846340934452039239540872),(1036,8117310574342186369157),(1045,3911092575985782218777),(1048,414377899861377029),(1050,77077913344508114605678737),(1052,10201366552),(1055,1040455223679312073),(1056,9150409303414520447096),(1069,47832447205407),(1095,62129185562641),(1099,9408924968811555397777),(1101,9371972920119111884869),(1103,139650191056927),(1110,436895898602676297),(1119,50033617788953),(1127,8523472967),(1134,454914145604149284),(1145,3210062261837581459476),(1162,8523595838),(1165,59379802611780),(1166,65287897906426778783719557),(1172,6510329933),(1175,47832447000596),(1177,40133852315665),(1180,51682885394454),(1184,1013428127551529110),(1186,977365239832772680),(1194,1040449724912705683),(1196,1148541614467653830),(1197,9408852905719019782279),(1198,8191345273908451582099),(1201,508963389520404559),(1202,51682885427219),(1204,26575863854),(1206,7933005284632488460420),(1208,972895730300821639),(1209,1564720),(1210,963872035351216168),(1212,8560262140434176327816),(1214,977365239832690760),(1216,1148522920622260386),(1219,1148550411634614491),(1220,69825498669118),(1222,77380144857964065150599365),(1224,74960780054216279444414489),(1229,77380144799411770624311449),(1230,7583809577),(1231,69826572116009),(1232,3800421132487614603289),(1233,65289410679057909577621637),(1234,116553870204983),(1238,8523218975),(1240,47831507476487),(1243,4161134633),(1245,8523276336),(1248,454910296977907782),(1249,98531217821736868141146180),(1251,123151745278007),(1252,8523710556),(1257,6510329941),(1258,14966071381),(1259,454914145604149268),(1260,1080989267109191734),(1261,62128917282889),(1262,8523210793),(1265,328789163828887577),(1273,454914145604223049),(1276,218254266122244),(1278,40134926082068),(1281,454910296508121096),(1283,1080989268317151304),(1284,22541666271249),(1286,495452587550908438),(1289,8412616117598292582454),(1293,508960089106333764),(1295,7248511027),(1299,122060287959063),(1300,1842018980529905672),(1301,515045322516465967765447049350),(1304,3910957464148536082436),(1309,47832447107103),(1310,69826572001311),(1319,7674552683927042113669),(1321,139646432895024),(1326,8523595831),(1328,51682885181459),(1329,311992929939422362203222278174),(1330,8301940153461960220805),(1332,999917878961954969),(1334,125351909761054),(1336,68010268698602296885616785),(1343,8117346603139205333137),(1347,9150553435095270719608),(1351,378313914779222020),(1356,217710416232479),(1361,69824827285535),(1362,32038821863778283161796612),(1364,6510256205),(1366,3910988997042643320836),(1367,62129185521700),(1372,508946894631018513),(1376,463918595878494230),(1380,9408852906269715513494),(1381,8523489359),(1383,2324505951910792208401),(1385,1148541614534877334),(1387,140202631618623),(1388,131951059410985),(1389,7248502869),(1391,9408668240540165488790),(1393,56631627399206),(1397,8523726910),(1399,69824827342879),(1407,62128917282893),(1409,3911173636930649866244),(1411,15053052129185513554001),(1413,495452590638030889),(1415,7584178224),(1416,6778691661),(1417,108312969494662),(1418,876636),(1419,423386197419876377),(1420,574473095154568256077478568134),(1421,486445391383535689),(1422,34088551653395),(1423,53332421550148),(1424,69825498669141),(1426,53332421550111),(1427,46731324760083),(1429,30238650343444),(1430,968375087236694163),(1431,999917328266616985),(1432,62128917225549),(1433,8523395679382079217814),(1434,463926291654434857),(1435,117653515984944),(1438,72845197002109746018394248),(1439,69822679752751),(1440,3726625152843020312601),(1441,62871559003799854209179781),(1442,1787975784061984793),(1443,9408924972660719100111),(1446,9371914363979785339006),(1447,62129185767492),(1448,6510256208),(1450,508962289740324900),(1452,69827176046639),(1453,70126147069782688925884552),(1454,9445818460806795624557),(1457,277330608654923736974124187664),(1461,1153061708514517214),(1463,30239321432071),(1464,7932987261437885997188),(1465,463909248687333417),(1467,46731995848709),(1468,1677901829),(1469,59380540940324),(1471,9150490359409638965264),(1474,56631426293839),(1475,70126220901798828529885329),(1476,77077913376038260135559344),(1477,59380540940356),(1479,16107003952),(1482,1148550411634532553),(1488,1153061708514443471),(1489,22542538678277),(1490,1026937276494618756),(1491,13429779186394455572556),(1494,360328106927792153),(1495,477415649052925974),(1496,572024229395554366),(1497,3221610527),(1499,222108462751785),(1503,1148550411701772486),(1504,30239120154649),(1506,9445881505702342918306),(1511,463926292258414633),(1513,15052930516600733884422),(1516,72846304000439192561197192),(1521,972895729294188639),(1522,26391030702085),(1525,508962289740324932),(1526,7933005276386017091719),(1529,69826572312624),(1530,1148541614467260563),(1531,574473094970082794893887996036),(1534,3691380767),(1536,7969916788280344584325),(1537,8191327264457543311495),(1538,55531042086985),(1540,116556756082772),(1541,8117490718327281189009),(1545,3154370577),(1551,30239925461017),(1552,1116958681976848409),(1553,486444291267928137),(1561,7822144653114787659792),(1565,1148538315999994054),(1567,454914145603756037),(1577,4649083970763082022958),(1584,53332488675359),(1591,7969822190145161560199),(1592,8560194581487600410695),(1598,62129320009796),(1603,6510190665),(1604,6510305367),(1608,52232909922324),(1609,1153061707843379407),(1611,30238650343432),(1612,4161085457),(1613,77380144799411771899830473),(1614,77077913344508114605703313),(1619,66498889792906709446082693),(1621,1148548761762881691),(1625,69827176546359),(1627,62126098292767),(1632,30239321481233),(1635,62126098210833),(1637,62129789542417),(1639,119989060571853808136765446),(1640,72846304000435343800713412),(1641,9150634525732254580777),(1647,72846340934460285912645768),(1651,68010047175511386971357332),(1654,1148550411634614494),(1661,101553901355201108105560080),(1672,423386197889835030),(1674,18611342114118500549486968396732039176),(1675,41210611658986026705897795244264685713),(1680,463918596079820822),(1683,391853302507364377),(1685,47833453633555),(1690,391843405828882440),(1696,9371914347487110922366),(1699,508962288800735305),(1701,47832447107091),(1702,67075914219597),(1712,1148541614467629206),(1713,77380144799411770892746909),(1714,62127776063527),(1718,67103352950413652806238343),(1723,62129655373895),(1729,477406850476720132),(1735,508967237542551600),(1739,999917878961954963),(1742,47830836387860),(1744,64987179116064012466552977),(1761,7969822190145161552008),(1763,69826572509246),(1765,463901001410486280),(1766,3911137636723550945326),(1771,454917444138770437),(1774,77380144799410671112659097),(1779,217710416355359),(1789,3911169136079868846086),(1793,16107003945),(1801,160531382312981),(1805,25994783138088232987705348),(1808,4169441591702118301745),(1810,6107603012),(1812,55531444805705),(1816,7248535643),(1817,14905446633252745166873),(1822,508963389520388169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751072 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdfc26f8b150165 0xb4380862a8167 0x25a20b6c559169e 0xb40e186dd0d8e) (w 0x137c0598b5517d6 0xdbc5ad81ac8167 0xaac1da8329068e 0x2742508277022a)) (q (w 0x73c23c860f056e 0x6f605988db0376 0x5b62ea816d16f5 0x236c46c81bd11ae) (w 0x2ce01b80550166 0x1ee40dec0a30ffd 0x8ae13a88ea8437 0x4ec1f78c9107b9))) (q (q (w 0x3b455485350a72 0x128413b82ab02ee 0xb1e26f82b7013a 0x2aa429a84010f35) (w 0xb1c3d984df162a 0xe2a115c22b04e2 0x298c1e58e250056 0x2d444e98aa907de)) (q (w 0xdfc339822b0146 0xae26f8b15000e 0x1ffc5c28b250189 0x137c58a88f50ab2) (w 0xaac24540c59622 0x81a115c09d0942 0x82c4b486f90e3e 0xfbc11587b30ab2)))) (q (q (q (w 0xdfc29a853909ea 0x19cc26f8b15000e 0xac15b80c504e2 0x3bc11087f8818b) (w 0x3140518c3f022e 0xae26f8b150056 0xaac0bb810502f1 0x9c404e84a104ee)) (q (w 0xac46d88df0376 0xdc15b80550166 0xde02b86d28057 0x23243f9820b164a) (w 0x2cc446688cb04ea 0x15e0158007118e 0x1b52059c0ed0275 0xba429c831d18e2))) (q (q (w 0x23242ac8b8509be 0x19cc04e827704ea 0x9c446388cd1196 0x1c015805711a2) (w 0x137c07b40c580aa 0x231c02b80c50f5a 0x19cc01588cb119a 0xae003805506fe)) (q (w 0x5ec02bca690f91 0x149441c80c597ea 0x149406240f78932 0x2b8c1a88958818b) (w 0x9ec06e82cf03b6 0x3dc06287a50f66 0x331c1c140c58932 0x9dc08a86ad01ef))))) (q (q (q (q (w 0xf208bc60f0a5e 0x29c40d383a309d2 0x126400f84470136 0x1dcc663879a807b) (w 0x85204dc479007a 0x26c3d88b110baa 0x31408b87b30f32 0x1494534409b8a4a)) (q (w 0xac04d8054818b 0x136c33782268137 0x88c0dc861e822f 0xb7c134413b95b6) (w 0x2b6c2c383e282f3 0x21f44ec8b110ab2 0x1c0e9860f10fe 0x1b946bb87288373))) (q (q (w 0x101459386a30636 0x1f5c3ea87bf0baa 0xe6c01081cd02f2 0x6e40a6827b1b2e) (w 0x1c1bf81d304ea 0x183c24c801f0a4a 0x90c0b687f68373 0x119408e416d8146)) (q (w 0x239c0cb85d70532 0x172458a8b0f11e2 0x26c0dc827502da 0x15424c852506fe) (w 0x3143dc409b8056 0x2340d5411d910a 0x2d1c58c87090402 0x71c152844504e2)))) (q (q (q (w 0x53409a827b1b2e 0x1a4c64d87a50192 0x149408e812f088a 0x1f7208ec499003e) (w 0x14943dc8bf502f6 0x40e081879882db 0x2c641b782010f31 0x9c424c8103168e)) (q (w 0x14943498c9b088a 0x47400f816d025e 0x7340bc410380aa 0x53413d8d970736) (w 0x4740de8884823b 0x14941bf88fb0fba 0x4a097c499003e 0x7c27784e90842))) (q (q (w 0x14943498c9b0932 0x71c046839a82db 0x4d413d8d970356 0x7e00f8525029a) (w 0x1f2458a80a30f7d 0x32426a816d003e 0x4bc13886931936 0x126404d810302b2)) (q (w 0xac02a837f0a4a 0x2360d283b0803f 0x12c404e827702be 0x82c2028d828137) (w 0x1fca081cc7d065e 0x9d44648103164e 0xb32081c007119a 0x40c3d6412f8772)))))) (q (q (q (q (q (w 0x15641a44103800e 0x232420280ef01e2 0x1c0ad8211068a 0x1c466812f04e2) (w 0x26c3d6810311a2 0x1c015801f1196 0x5c024401f80aa 0xb62015c01b0022)) (q (w 0x11fc239410384ee 0xee40a9412f84f6 0x73c08182a882a7 0x56600f8877117a) (w 0xaa413b81a30229 0x22e42ea87d90f0e 0x22f402a887702b2 0x56600f88b71182))) (q (q (w 0x2dec0168b850bf9 0x15645a784d909c2 0x40445c81e10baa 0x5640a6827b04ea) (w 0x230445e805506fe 0x1f3c00f88b71176 0x331c3c34101803e 0x3140d487f110ee)) (q (w 0x7c4608277022a 0x45608080550932 0x230423c803d02d5 0x2f041588790807b) (w 0x15a401687f1183e 0x15642ea8c7d0e02 0x47443b803d1172 0x149445e881b06fe)))) (q (q (q (w 0x1eac3e788c10932 0x22ec02a8101022a 0x50c005403d803e 0x40c0bb81cd028e) (w 0x2742508277020a 0x1be45e986d48017 0x15641058405170a 0x2c3d582751172)) (q (w 0x22ec45e837f0ce6 0x15401e860f08ea 0x22dc00f87cf003e 0x5b43e7400b803e) (w 0x7c02a803d0016 0xf601085fc8017 0xf2080c0d3116d 0xd2c5a789291912))) (q (q (w 0x40443b812f0726 0x9d445c855907a6 0x22d445e805506fe 0x7c45b88bb1182) (w 0x8a43d5403d8016 0x22d445e88b7007a 0xf600f88bb0016 0x12c404e82770119)) (q (w 0x11740018a608203 0x4946ce8b79151e 0x258c3f88003880a 0x4043d582751172) (w 0x2c45a8055007a 0xf600f88bb1182 0x206c0e381cd0449 0xf43e7410384ee))))) (q (q (q (q (w 0x34c45a403d803e 0x7c45b8877022b 0x1841da411d8016 0x73c1a040618476) (w 0xc1c18e8061037e 0x47422284b119be 0xf4138801f1176 0x47613b8055013a)) (q (w 0x22dc1c981830a69 0x100c183412f916a 0x4bc22286930962 0x40c56f814505b2) (w 0x27413b833b023a 0x9c4005801f1036 0x1fc2081c055007a 0x22f40e5411d8882))) (q (q (w 0x2de41af8250825f 0x10143f881250006 0x9d41a288b9116a 0x9c408187ab025e) (w 0x7c45d800b007a 0x1c463400b80aa 0xe4c4948032803f 0xce45b88bd0fe2)) (q (w 0x1ffa015c02b1035 0x25e4104403d85f6 0x2742508c3b0632 0x5ba02ac36d0906) (w 0x40e0fd8483013a 0x16320acc3db0025 0x11ec2ff815b83f6 0x1ea40cc87b882d7)))) (q (q (q (w 0x21d415a887c82df 0x5e60e4827510f6 0x53414b418384ee 0x260413287d30fba) (w 0x2cb40a682cf049a 0x60c00e827b03f6 0x74c005802b0ce6 0x7632b869d08ea)) (q (w 0x7540d98e31023d 0x14e4209841d13a6 0xa8413a89d910fa 0x47e0e9888510f6) (w 0x53416780410499 0x47c13d81fb165a 0x2c339801d0906 0x2e540bc401d88ea))) (q (q (w 0x106005801d04ee 0x21f429c840f0741 0x21d415082751426 0x2e540e9887b0f4a) (w 0x17fc23d804102b6 0x7623a800b003a 0x332c0e186b500f5 0x944e0835707ee)) (q (w 0x10619283670822 0xc5a03dc0a30fed 0x1c9c51483ab0186 0x30e20f84150766) (w 0x4140f089db114d 0xad43e6411f84ee 0x137c13b811f0faa 0x104c50381b2823f))))))) (q (q (q (q (q (q (w 0x276c05189d31552 0x11d408f816f16a2 0x208fc4df162a 0x30144f98325041a) (w 0x11d408f88af11d6 0x88a08fc4df162a 0x1b6438286a9051e 0x17540168adb0386)) (q (w 0x1ec45888b5517d6 0x1252016c4df162a 0xf2c36987150572 0x2aa420989690df2) (w 0x2c540168b510d8e 0x59c3ff402d89be 0xdfc02a802d0f72 0x15c458a8275023e))) (q (q (w 0x47e00e84df0016 0x8c436c82870581 0x1ebc322802902df 0x9dc2b3856d1c26) (w 0x242ea8325067a 0x237c452827511ae 0x6ea0bcc01d023e 0x47c46d817900aa)) (q (w 0x1cba08fc01d0016 0x2aa406586f7143e 0x2c945fe832b0886 0x137c45387f705f6) (w 0x141414685388197 0x1fbc4e98b2517fa 0x137c0658b11056a 0x137c58a827504ee)))) (q (q (q (w 0x420780228197 0x30144f989d708b2 0x137c3d487b1064a 0xa241b483168003) (w 0x298c56d85d30c6a 0x2aa420684f507de 0x19cc5a881670a6a 0x2c5423d85ff0c1e)) (q (w 0x32c000416789be 0x2c5413a84750ae2 0x11d40b38b9509be 0x6005811f003a) (w 0x8f2065c47b177d 0x5e623d829f03ee 0x73412681810501 0xcec0bc82d904b2))) (q (q (w 0xd441bb8a0300c6 0x19cc13b87d30196 0x9d446b81bb08f6 0x2c08f88db114a) (w 0x2e5400e80010056 0x542000c00b023e 0x71c11d82690112 0x40c16982cf1302)) (q (w 0x76241827b03f6 0x782081c0071191 0x2ce26f85d50166 0x2ca08fc00711a1) (w 0x40c08f802d04ee 0x74166837f04ea 0x4005802b030e 0xb32016c001003e))))) (q (q (q (q (w 0x2c23d85ff02b6 0x228a059c02d0002 0x25d43d64103836a 0x9d400381670206) (w 0x2c94146410389be 0xe4417b87f3062e 0x14d429c84f507de 0x137c58a88c91622)) (q (w 0x9d4081800706fe 0x2c01680010166 0x5ea000c001003e 0x1c1200fc52517ea) (w 0x70c36c87c106ce 0x1e941b8833d0052 0x1f2461184e3003e 0x21d44ec887d15b6))) (q (q (w 0x1c0e988851426 0x1f5400487dc803f 0x9344c082650f9a 0x7ec596814d059e) (w 0xf54339801f04f6 0xac005800104ea 0x104014814e803f 0x175419e8aaf1236)) (q (w 0x1ea016c7b1064a 0x114a020c3d5008a 0xb4020833d01de 0x11410d83d5008a) (w 0xeb411783ad07aa 0x7c13a83d5008a 0x228a00fc0010016 0x9d400e88c90012)))) (q (q (q (w 0x1c005802b04f6 0x1eb4322816e805b 0x25d42b380290386 0x24192833d06e2) (w 0x26c0a940298baa 0xb3446680291146 0x234413a88c9005a 0x7e0008007003e)) (q (w 0x2d1c009869307b5 0x17fc23d898704ea 0x6000800b003e 0x7e09882650f9d) (w 0x7ec16782d31302 0x4005802b04f6 0xb664383048053 0x15445087f10d8e))) (q (q (w 0x21dc46088bd0016 0x10600088b70052 0x1043d58029025d 0x7412540298002) (w 0xa445b800b0056 0x45445b40418002 0x402088770052 0x7e13d801e8053)) (q (w 0x18c04b81610f55 0x223c3c382a3046a 0x71c00f801d1142 0xb4c45c89810232) (w 0x9ec0fd8275059e 0x4460800b0056 0x127414881d8803b 0xd4c3d5401f84ee)))))) (q (q (q (q (q (w 0x23044478787003e 0x7443b82751172 0xa429283d51142 0x22e200fc0010016) (w 0xb641c081cf169e 0x19140268dfb1aca 0x216c51d85830f9e 0x9dc45e813705f6)) (q (w 0x22d400585710fe2 0x228400e8877003e 0x1eaa020c0011182 0x7c0208045823a) (w 0x112020c001003a 0x7401480410136 0x96200ec001003e 0x71c1e1814301d6))) (q (q (w 0x9dc1d28269049a 0x740658377020a 0xaa4339802b0016 0x56c43b87cf117a) (w 0x2c00e85ff08f6 0xb2411b401f8002 0x7ec167830d1302 0x452014c47b04f6)) (q (w 0x740148877003e 0x445b802b0016 0xb041d789388083 0x1fc4022c13705f6) (w 0x7c45a80410d26 0x2c00e802910ee 0x1fd2000c0010056 0x68c605400b9056)))) (q (q (q (w 0x5244b982d0803b 0x11c1b1401f84fa 0x15645e78ae30e02 0x1fe43fb8dcb03ca) (w 0x2b5c5064029852a 0x1eba020c1e5058a 0x2e46d82950016 0x14d2023c47506a9)) (q (w 0x137c14a83170856 0x26e196813a809b 0x8b46e585ef004a 0x132059c29507c2) (w 0x13600086570d3a 0x2641ba8c01071d 0xa54363809a8197 0x19bc12f409b845a))) (q (q (w 0x1b1c18b83ab0276 0x40e5bb8b6f052a 0xa5400f83bf10f5 0x28605080cc822b) (w 0x402681150015 0x13605d82388017 0x293c05280d5033a 0x1e0421b808b00de)) (q (w 0x4c71e887d00ee 0x31443f825d10ea 0x4146b6851d0506 0x22e5fa8525093a) (w 0x84c23384591605 0x17542ec832d0666 0x45c37c813b0e32 0x33205dc2951826))))) (q (q (q (q (w 0x294532819d009a 0x2ec3c08447149e 0x22c1bf810b0126 0x4146b6851d0042) (w 0x11d40e98bf50a4a 0x13624e80c510fe 0x64c2748739090d 0x31402687c88117)) (q (w 0x694000800b093a 0x2c24e80c50f92 0x6243038caa809b 0x1494218818d035e) (w 0x4245fa80a5001a 0x4ec13a89d88177 0xa5423a81d31826 0x2c24e80c50002))) (q (q (w 0x20fc18c8012819b 0x2ec06687808217 0x149402681d9018a 0x1f240d2800b093a) (w 0x1fac005849d018a 0x136005849d018a 0x2ab43c7811900dd 0x8417d8e030166)) (q (w 0x4146b6851d198e 0x1be5fa8525093a 0x6ba059c5250081 0x464653848906e6) (w 0x8424e82fb155a 0x1bc05d8ad9171e 0x35b428e8001009a 0x2fd4292849d020a)))) (q (q (q (w 0x380c556406f8016 0x46448e40c585f6 0x8466380c50eea 0x2ca062c1d90212) (w 0x2ce292848b0232 0x1bc24e85250189 0x3dc026800b0002 0x26a037c04d0016)) (q (w 0x402687f91c06 0x35b428e802100de 0x2fd4292849d020a 0x1dc3fb409b8016) (w 0x1fbc05d8777111e 0x147403780010136 0x149424e81051ada 0xa203bc00b17ea))) (q (q (w 0x1fec1bf847504ea 0x403b81550216 0x1274037804d0a4a 0xa603787bf0016) (w 0x1bc01481a50f7d 0xa5441540298016 0x149408883de809b 0x1764199846680df)) (q (w 0x4ec1e385d70e2a 0x45c17f85e91bce 0x4c418b868d0042 0x74c3d987a501ba) (w 0x1494026829508ea 0x1de1bf847503a6 0xc5c2ea82ff0275 0xa5402682750f62)))))))) (q (q (q (q (q (q (q (w 0x3161b98d608137 0x74c014809b0001 0x126c18b40cd88ea 0x19cc14a87f90fde) (w 0x4066847503a6 0x22c052877681ef 0x4c416f816100e6 0x1bc08c87eb1806)) (q (w 0x1e6c07b849902aa 0x2c29280010056 0x3343df80cd0052 0x1fdc714832080df) (w 0x22e14a83170fde 0x11d40e9800104ea 0x2c03783d5019a 0x1e6c0008cb700df))) (q (q (w 0x380c08140a58052 0x294000806f019b 0x1ed404d879a80df 0x9d4026808a8137) (w 0x26c066847503a6 0x2b4a045c0010052 0xf5424c879b00ee 0x69c3cd87731982)) (q (w 0x22c03780290002 0xa601487990016 0x1342268acf0489 0x69c56c8673062e) (w 0x1efa03bc47503a6 0x1dc23a81d3009a 0x4005802900de 0x2cc478810280df)))) (q (q (q (w 0x2c014808b0932 0x22c1ea806f0002 0x704457400b8016 0x9f447d81a30062) (w 0xc5c56c87dd0f72 0x9f40a482d105ee 0xd5413a87b911d6 0x2c46f8475110a)) (q (w 0x289c02040298002 0x10666087928063 0x23ec457818b0ffd 0x2754018406f91be) (w 0x23d446f806f0942 0xa2c26e86d280df 0x1ffc5fe8b250886 0xa446f88fb115e))) (q (q (w 0x32a03bc0010016 0x8245fe8ad90346 0xdb418c8c3b0ffe 0x1bc08280770942) (w 0x1f74000800b0052 0x23ec014821b0016 0x118c71940298016 0x5845bb81211606)) (q (w 0x1be4fe80ef00f2 0x2a641448a6515b1 0x12646018d970a3a 0x1ffc5a2806f115e) (w 0x1ee447a852511f6 0x2ba037c7dd0482 0x58450183670096 0x12e03c83251682))))) (q (q (q (q (w 0x2c4402583d5115d 0x23ec037827511d6 0x9043dc80010a5e 0xb12037c00b0052) (w 0x12742458119007a 0x27f201ec1e50a4a 0x278c5db8b6f08c6 0x2ca045c1e500ef)) (q (w 0x1dc457409b8932 0x79401e87b90136 0x10201ec8fb11ea 0x7640d287ff0176) (w 0x221401e8525093a 0x4005802900de 0x23ec10d800b0fba 0x2e005806f110a))) (q (q (w 0xa60038295166d 0x76c172830b0425 0x9f416882cf028a 0x71412f86e0807b) (w 0x85c109866f00ce 0x9cc13783c70c36 0x2ddc14a804d048a 0xc5c17b803d0f5a)) (q (w 0x21e414a88cd0ce6 0x1060058001000e 0x1922033cbe51061 0x1aa037c2b108b2) (w 0xa4020406b80ce 0x2c08f800b0002 0x7c1aa87aa8017 0x2c460829508ea)))) (q (q (q (w 0x2c45b88770002 0x1062708afe8053 0x1e1c564820114e1 0x1cc24c895b1282) (w 0x76c4f182171142 0x132a039c52505aa 0x36c06f83ed09aa 0x1b0c50480f50f0e)) (q (w 0x1fc43e788bd0992 0xc8445086651c62 0x57445c80790baa 0x46413a8b7902c2) (w 0x1f3c18b82f700e6 0x1eac29288bd052a 0x230443b80290482 0x2302014c00b0002))) (q (q (w 0x2c014800103fe 0x1174007872c8053 0x11f424080210c7e 0x22f408c834b03a2) (w 0xbfc24280368043 0x22f418b80410fe2 0x2c4608295116e 0x135440c40378002)) (q (w 0xb440f082690696 0xbdc45c81a5020a 0x9f418b82750f9e 0x2c4608295006e) (w 0x1c0c30d40378002 0xfd4285834f0083 0x160c68881dd03ca 0xa5417d81371476)))))) (q (q (q (q (q (w 0x1eac01b88770fe2 0x44608029116a 0x10201bc00b0ce6 0x84c0f985110aee) (w 0x27e40e28a611a56 0x2de419086dd0dce 0x49445f8a9905fe 0x1fc414a83171362)) (q (w 0x230401488b5117a 0x10600580370002 0x1b60368be51a69 0x113c1b280790579) (w 0x78c51889651a56 0xeac391829503ca 0x85c36886aa80e7 0x1b41d580731a96))) (q (q (w 0xa540368aad052a 0x22f401b80410256 0x2c4608029116a 0x2e54452400b8002) (w 0x74c17f809e8053 0xe1c083403788ea 0x85c58f8adb004a 0xfbc1378a630426)) (q (w 0x14e45548535048a 0x4005860f0ce6 0xdc23a81d309be 0x31840e9809e804b) (w 0x1fca01bc4df05fe 0x9401b8041800e 0x7c41587ae804b 0x1c46387f511b6)))) (q (q (q (w 0x96000802510f6 0x14e201bc149066d 0x1be4554853507e2 0x1b626f8b1505f2) (w 0x1ce005860f004a 0x1de5858bcf18a5 0x157c013806f01e5 0x6cc58f86651922)) (q (w 0x14d429c83ef0da6 0xbe417d80e70d86 0x1cc58884df162a 0x9e000802508ea) (w 0x9c0cd855d00d9 0x2c307802508ea 0xbec02040278002 0x92013c025004e))) (q (q (w 0x2a012c027138e 0x9417b802787e6 0xf45a287ac8083 0x400382f71bce) (w 0x10443c80070fe6 0x1fca01ec00703a6 0xf417b82fb004e 0x9618b8025000e)) (q (w 0x9e50f8d4d06f9 0x14e467d840f005d 0x1bdc37c873b1552 0x10ec3fa403d89be) (w 0x1cec67d40418f5e 0xf458881c1176e 0x1c0e984df0336 0x102036c28b0526))))) (q (q (q (q (w 0x94000828b006e 0xaec04082028083 0x524082827d0346 0x1fd43e9843b0f5e) (w 0x21ec3c58041061e 0x4149828b00da 0x74c012800b0c1e 0x33ea020c275000e)) (q (w 0x2edc0cd873b0382 0xf601e855d1622 0x231c149828b09be 0x400381d30082) (w 0x106012800b0c1e 0x1c149828b0079 0x9401ec4df162a 0x1b6000800b0c1e))) (q (q (w 0x1d0c3208647004d 0xf845b982bf07ee 0x9ac0f288db138e 0x236c46c826b00ee) (w 0x2c307867300da 0x9e0008041004a 0x109408281a314fd 0x38a411986d28083)) (q (w 0x2c44145832511ba 0x1c9a039c02900df 0xc941078bb706ce 0x136c58888db06e2) (w 0x9d446b80250052 0x2c0138007118e 0x235c039806d0002 0x1b446d88c704ea)))) (q (q (q (w 0x9c0128001000e 0x11245c340278016 0x2c6c6698b5c8053 0x282036c55d06fe) (w 0x154c054804f035e 0x1f3444b844b034e 0x432b878504b6 0x2c34980250512)) (q (w 0x592027c0270a4a 0x2e8400940738bc2 0x1f242a9833109de 0x1de29286930f02) (w 0x940008293009d 0x1ec421d87f6809f 0x2c03b824104ea 0x4012828b0526))) (q (q (w 0x206013800703a6 0x13543b988350f31 0x2c307806f0096 0x2c4401282930a5e) (w 0x28aa025c001004e 0x365c02480a7011e 0x126460181390eea 0x12c027816d088a)) (q (w 0x1dc09a8241048e 0x2c34982890056 0x149401280010526 0x204013800703a6) (w 0x2c06b80268093 0xc43c740498092 0x40058897093a 0xc541ad40318a4a))))))) (q (q (q (q (q (q (w 0x15cc045404b8f66 0x1a4c025824303ca 0xa4c02480310016 0x12e01380250002) (w 0x13e3d9809b0f51 0x12c02788ab091d 0x12401282930062 0x1f5a018c001004e)) (q (w 0x2c018816d0136 0x35c00080270092 0xf02018c0270016 0x126144865700da) (w 0x266c04c83e500c9 0x6a402488a3101a 0x112c34980070512 0x414986570872))) (q (q (w 0xc40be800b004a 0x10ec3f94049804e 0x9414580490f5a 0x40188007119a) (w 0x1b4c03183668093 0x2b6c0638b11064a 0x174c13188c902be 0x2e2431b88a30b2e)) (q (w 0xa2402485ff04ae 0x1c466828b0d26 0x195c01884390896 0x9c01280010526) (w 0xa2c01640258016 0xbdc18b87f1004f 0x21dc45b88bd006e 0x2282018c001004a)))) (q (q (q (w 0x9443b8031165e 0x11e02387aa8063 0x22dc0188001004a 0xbdc01b4031804a) (w 0x326402087868093 0x1f3c01580418092 0x13540238001004a 0x401884f50a6a)) (q (w 0xc60128877116e 0x2ff2023c0251349 0x22843f88027804e 0x1e1c08c803b0093) (w 0xac0238c99058a 0x43e781e5117a 0x2f043f8403b804a 0x794012803b0f56))) (q (q (w 0xc14216403b8002 0x14dc494873b07ee 0xa2c5db83e116e6 0x1fc45fe82fb0526) (w 0x2c307803b09ea 0xc40008025117a 0xc601288bb116e 0x9f416883930041)) (q (w 0xcc3d5403b916e 0x22ec17b803b0067 0x940188877116a 0xe4c0108d168077) (w 0x195c13e81050346 0xcc01288b5116e 0x1f3c01d8c990f0e 0x401888b51176))))) (q (q (q (q (w 0x22d4069802510ee 0x8601288b70062 0x1fc4145802d1141 0xd543d5801f165e) (w 0x445b88bd116a 0x30cc0c9401f804a 0x14c17b82611932 0x9f408282d90722)) (q (w 0x24a426a81290f56 0xac3f8839318c2 0x2c45b85ff117a 0x1f3c00f80250002) (w 0x1eaa00fc0250042 0xac45a83550082 0x345a016c001004a 0x1e1c0d181130866))) (q (q (w 0x9f40d881050e1e 0x22f432b81290f56 0x9445b802d08ea 0x24a426a84d90fe2) (w 0x7c27a85350a6e 0x21dc01088b70f9e 0x2e54024401f804a 0x2c45a801f117a)) (q (w 0x9400088b70042 0x7c01288b701a6 0x28245f28470803f 0x861498c9901ca) (w 0xcc46b1825b0025 0xa9c349816d034e 0x843c387cf005b 0x195c12087ab0fe2)))) (q (q (q (w 0x2f140008025117a 0x2c00f86930056 0x326417b83848063 0xce000800b003e) (w 0x13a412d8d6302d1 0x6a464e899b0f9e 0x7c34980010cae 0xee00582a7004a)) (q (w 0x27e422e83bd0005 0x1cc45c820b0de6 0x4944d888a116f2 0xa9c01d87ab1a4e) (w 0x1a4c45e80330f0e 0x445d800b003e 0xc43f88025116a 0x2c00f8693178a))) (q (q (w 0xb42001c0250056 0x1eac141827d0432 0x326401087cf05ee 0x863f888bd0056) (w 0x1f3c27781050039 0x298407d80b48057 0xac3d58125117e 0x5a41e480210f0e)) (q (w 0x149429088b50fe2 0x22ec00184f50a4e 0x400f8025117a 0x2c00f8ced0007) (w 0xd2018c02510ee 0x1eac0928d9d1362 0x22d401087870056 0x13d429385250026)))))) (q (q (q (q (q (w 0xc4c387f10062 0x7c012800b10ee 0xd6c45a40038002 0x1fc40f282fb1476) (w 0x2c00f8693004a 0x22d2009c0030002 0x1eac3c38897008a 0x1a4c45e80a31982)) (q (w 0x22ec0018001003e 0x1fc400580250026 0x1d43164001804a 0x2e7108bfc8007) (w 0x1a2009c2e710f5 0x4600d8011002e 0x3342009c8db0025 0x7bc000401786da))) (q (q (w 0x7e070817e8037 0x17342e48cb303a5 0x960a4879a8043 0x368200fc01f0341) (w 0xc0c6e3402b8346 0x2fb46e180688063 0x2312019c09d1346 0x17cc0ab403589be)) (q (w 0x10604883ea8077 0x19c422b831f07b9 0x962022c46908da 0x444c040478022) (w 0x12e0088b708093 0xb8a027c0111789 0x4409a40538022 0x1b6008896c80cb)))) (q (q (q (w 0xb22037c0110849 0x2c4c66f40118022 0x9c40348095047e 0x1d61b6820480e7) (w 0xb6a03bc2a7019d 0x44440840818a56 0x1824023408b8102 0xcd440881850d1a)) (q (w 0x377436f899a812b 0x94c3cd4099834a 0x27e0fa82ce8137 0x236a050c01b1111) (w 0x200a052c5c904f2 0x6c47140af8036 0x6621f80188167 0x2ba05ac01b1205))) (q (q (w 0x277421d40bb8146 0x32e00d88b2818f 0x2312066c01b0fc1 0x176c5c540cf8002) (w 0x8044ae40d3807e 0x11ec04e825481b7 0xce250803281bf 0x3864678acb0711)) (q (w 0x1a4c2ff8b4702b1 0x17c2c840e5930e 0xa241df405f83fa 0x10e46f82710086) (w 0x3ac16881f50625 0x255403440e7965a 0x1d41c740f38126 0x12844b840f381e6))))) (q (q (q (q (w 0x1e0c07940f586da 0xbf40f2805a81e7 0x17d42fb813c80b7 0x46405f40b98172) (w 0x2fe2f582fd0f86 0x1bca05cc2530171 0x17dc1ae80e3199e 0x2bac5b982c5057e)) (q (w 0x10bc52e40e383ca 0x2eb207bc66313ba 0x27241ee83cf007e 0x2441da40fb8cc6) (w 0x8405c410380d2 0x12841bf808a8173 0xa545fe80ae8117 0x87c57541079212))) (q (q (w 0x2ea085c4df1392 0x1bfc14d41119206 0x30c2fc8463160e 0x14d429c85030796) (w 0x2ebc59f812709be 0xbf401089bb1642 0x20c04780688187 0x2dc00f819e8107)) (q (w 0x1bdc3a183fd0dae 0x136c2718c130df2 0x23e3498098803f 0x1d1c3578ba308d5) (w 0x3534071850d07fa 0x233c1ae86470562 0x7945b98915057e 0x1be401740998cc6)))) (q (q (q (w 0x24542138aea805f 0x199c260867c816f 0x43e087806881c7 0x8a06dc0db00d1) (w 0xfc22f804508b2 0x17d401784e31a9a 0x3ea011c66315d6 0x2e9a017c3a909c6)) (q (w 0xfe3af83b309b6 0x2382067c0cf1185 0x446a40fb8166 0x7ac497411391a6) (w 0x2340208174822b 0x9dc24e8105034a 0x1eec00087bc8083 0x2d1403f8316823b))) (q (q (w 0x4400407f81fe 0xa62cf802881ff 0x47e0f788bd08a1 0xc5c45d82950391) (w 0x76c01b82f70586 0x48613e814905a6 0xca093c3c5118d 0x1efc3f782d70d66)) (q (w 0x9dc33182b51762 0xbf412987f70f36 0x144f9403384ea 0xa43f78c0509be) (w 0x326405c87770ff2 0x1fdc3f582fd0066 0x84129879b0ffe 0xe2002c11f04ea))))))))) (q (q (q (q (q (q (q (q (w 0x5dc07c810900da 0x9d42508271013a 0x7340ed80428067 0xcc08c83e9058a) (w 0x10e13b88df013a 0x198c4d6801f049d 0x1b617e829d003f 0x118413b8043114a)) (q (w 0xbf43d788db11ae 0x2362021c2750fea 0xa6250802900b6 0x229417e809901ed) (w 0x10c64c878b0052 0xbf43d788db11be 0x2c44177402990f6 0x1401440439c52))) (q (q (w 0x26240854005823e 0x1fac08f800505fa 0x8fa014c02104a6 0x3d424182890686) (w 0x128405f88d9135a 0x331c3c5809704ee 0x2445240978fea 0x1ebc13b88d7012e)) (q (w 0xa443d899f04ea 0x1faa002c005023e 0x84129819b0186 0x47c002801304ea) (w 0x8fc3128bd8800b 0x50c1f581cd0206 0x2740198271028e 0x2452009c4a104ee)))) (q (q (q (w 0x94c01282d105ee 0x3e408480688053 0x524250809d02ee 0x11a04bc14d04f6) (w 0xa0413482f3038e 0xabc1d2806901f2 0x9ec0a6809b006e 0xa413e879a8133)) (q (w 0xcfc169402984a6 0x9f415784a11666 0xa428184e68137 0xa604c8b2113ba) (w 0xb5c17082b516c5 0x1fdc26f8b511552 0x2c844e985070a06 0xa40cd827b04ea))) (q (q (w 0x1408f82b703a6 0x9b43fa402984ea 0xadc0e9827511ae 0x1608f80050052) (w 0x1600288cd024d 0xb7c014c39d00d1 0x2e60e680688133 0x22b205fc0fd021d)) (q (w 0x7bc45c40c39a8e 0x36207ec00701eb 0x13fc331800f072e 0x1437e8005014a) (w 0x1d4025848c800b 0x11141b680170b3e 0x50c05c400f8932 0x274019836f00c2))))) (q (q (q (q (w 0x7bc222830704e2 0x22e200bc277093a 0x2bac2fb81ef0046 0x15c402d8017114e) (w 0x127417e82b711ce 0x1446488eb0f62 0x31bc068402384ea 0x694082808d050a)) (q (w 0x1424e82770faa 0x167c079403384ea 0x26dc05b404b893a 0x1ec417e80230066) (w 0x1ea011c2751192 0x8e13a802311ce 0x2452019c0c111d9 0xbdc002849d17c6))) (q (q (w 0x8c43e87b1006e 0x1ca030c2751192 0x245414484f51b2e 0x1424c8303135a) (w 0x21f413f87f7029a 0x1fda039c2751192 0x22e40398075818e 0x1ee13a88e703de)) (q (w 0x46a052c27501e9 0x1bcc022816101e2 0x2bac00f80030bea 0x1fdc18189ad164e) (w 0x2941fd866311ce 0x8c030807b114e 0xfa001c27511d6 0x1e437c82f1005e)))) (q (q (q (w 0x1ec45380a50006 0x198c47588e707f6 0xe13a80610046 0xbdc499824f062d) (w 0xb4c16788a70232 0x239c13f81fb00e6 0xc472866311d6 0x9d4011887d00c2)) (q (w 0x239c0f788b900ea 0x9d407e827500c2 0x1a2001c2750066 0xa14068401f80ba) (w 0x8e0d2808d1ada 0x127413b87cf021a 0x9dc0828022805f 0x37c00b4023893a))) (q (q (w 0xbc03687cc802f 0x2bac2e482770006 0xbf448a84f50046 0x13d401187bf000a) (w 0xbe17e8005122a 0x5e00282b7002e 0x245427a802300ad 0x8e002849d0606)) (q (w 0xb443f782f70085 0x1fac01287f1012e 0x1413b852f0046 0xc00b802383a6) (w 0x34c369401783de 0x2d641fc850d016e 0xc0c4d68aeb122a 0x1fcc012c0030cc6)))))) (q (q (q (q (q (w 0x5c01fc8cd0067 0x1f74080802e802f 0x5c4688023000a 0x3da00bc1ef0006) (w 0x15c419c402380b6 0xbdc48a80b709ea 0x277401b82af05a6 0x1424e814904fa)) (q (w 0xbc01287ea805f 0x84002849d0046 0x5e0108033002e 0x5c3da80250f35) (w 0x860828ce6802f 0x176c4e484e30645 0x38c07882208047 0x2c4436980b70612))) (q (q (w 0xfe4002852f027e 0x2bac2e48025122a 0xbf400b8003163a 0xbc0f78352805f) (w 0x2fc014402f802e 0xa40a580e68053 0x19cc3df8029817e 0xce3f5814d04f6)) (q (w 0x1b4a022c0250775 0xc94714830101c2 0x1429787ef0086 0xca021c0451622) (w 0xce01781d3004a 0x101403e84db04bd 0x1bdc00787f91622 0xeec3f589dd16ee)))) (q (q (q (w 0xcc02181d3000a 0x74c0018017004a 0x1ffa001c03f005e 0xe00188fb004a) (w 0x3022007c079192d 0xc00bc00703de 0x940f88002804b 0x9dc1c640038182)) (q (w 0x1424e80030c1e 0xc48a84f5133a 0x129c2a8402585fa 0x13543a181a5116a) (w 0x17cc2f884f50fa2 0x175457589151392 0xbf401288c9119a 0xc3078697000a))) (q (q (w 0x21da012c2750ce6 0x7bc2f985f10e86 0x74c4ec89c905da 0xbe13a80030c1e) (w 0x24542f985f11b99 0x17544e482ed0046 0xbf401287b10f6a 0x8e13a8003005e)) (q (w 0x17cc2f881d50fa9 0x8417b812115d6 0x12740f78149006e 0x9d413e8003000a) (w 0x272401d82ec804b 0x23240f785d5116a 0x8c15b81d30006 0x94193403384ea))))) (q (q (q (q (w 0x8c15b81d30066 0x8e06082750006 0x28c28c8a6d1c61 0x17cc2f886f90e9e) (w 0xbf448a8aeb0b92 0x8c00180050a5e 0x1f3a011c02f04ea 0x365c04c87d503aa)) (q (w 0x2bac27a85150be6 0x9ec001860f122a 0x9d418181ef029a 0x18043a183ba804b) (w 0x106c2ea82e10e82 0xc0028499004a 0x8c33182b703a6 0x1d0c4e188a0800b))) (q (q (w 0x1c941fe89c907a2 0x1be428a86150c26 0x75c6e3891515d6 0xc3318303135a) (w 0x18043a187f0804b 0x106c2ea82e10e82 0xc0f78005004a 0x198c01182b703a6)) (q (w 0xeec0ea87f6800b 0x2fcc4d682b703a6 0x1401189dd052a 0x22d2002c2750006) (w 0x1d042f981d503de 0x175433188cd05da 0x9d400288c90006 0x1eea00bc017000b)))) (q (q (q (w 0x12011c19104ee 0x221c00b88011546 0x2e92012c0c1002e 0xc4001402f84ea) (w 0x12018c0171002 0x7ec16782f715de 0x5c01888f704f6 0x1600b8801004a)) (q (w 0x20040028a3d0005 0x23ba001c0c1002e 0x23b400182750036 0x6c3de400584ea) (w 0xc13b8023002f 0x5e0018016804b 0x1022018c28917f9 0x79c24840338006))) (q (q (w 0x2c440668105015e 0x940f780cf09be 0xc00280b5002e 0x840488d408077) (w 0xfe24e80cd011a 0x2cc0f780010226 0xc01280170076 0x1f7c08281e68077)) (q (w 0x33c0098907000a 0x234c3dd802503de 0x33a009c0030076 0x4c45881ef056a) (w 0xc01d8025000a 0x3ec02087de800b 0x1eec46980050027 0x2ec002c0030076))))))) (q (q (q (q (q (q (w 0xee00180b50142 0x10659581eb1781 0x2002019c6ef0065 0x7bc06788ff0082) (w 0xc002803b110e 0xee0428800800b 0x1c020c1ef019d 0x11600180050087)) (q (w 0x33c02282b301f5 0x15e001800503de 0x15c02dc1010fbd 0x348202bc0450f76) (w 0x140f780cf0596 0x11402b88b1110e 0x45451d40578006 0x7bc06788ff00bb))) (q (q (w 0x11402b8887000a 0x1602288010006 0x11613d830f013d 0x23540a680290199) (w 0x7bc0678001000e 0xa6001800504f6 0x71c0e68a8708e5 0x15e001890b04f6)) (q (w 0x1f7c030c0bf04d1 0x44c0a6805700db 0xa400281ef04f6 0x3e413440578006) (w 0x11cc0fc81c700d2 0x242c13d88410576 0x9ec3dd83a50006 0x182039c0050052)))) (q (q (q (w 0x11cc16981c703f2 0x45c234407584f6 0x3b41448011120e 0x1240e38269046a) (w 0x7e404482cf061a 0x3484458845504f6 0x242c0f780cf00ae 0x460018029000a)) (q (w 0x71c02482f5008d 0x44034806101d2 0x2004092804500ea 0xa4002827b1216) (w 0x1f7c001805700e6 0x73403640118052 0x9ec0148011001a 0xc0884005800a))) (q (q (w 0x240c05d8024801b 0xe945fb40118006 0x274250848306da 0xfc059402584ea) (w 0x33c01280cb056a 0x1447c801703de 0x222400888d511de 0x222400682750006)) (q (w 0xc020400d8006 0x3600d800d000e 0x71c1e180eb008d 0xe9413483eb00d2) (w 0x8c469890b002a 0x23dc00187bb020a 0x23b2008c7df000a 0x22c410e89070e8a))))) (q (q (q (q (w 0x1447b801100aa 0xc3dd890b11a6 0x4c00681ef04ea 0xc00688d30f76) (w 0x2e5401d88b08023 0x7bc008821d11fe 0x1447b80d701f6 0xc006890b11a6)) (q (w 0x13ec282800a8027 0x23fc598880113a6 0x4c483821d110e 0x102a005c1ef001a) (w 0x1bcc0b0833d01de 0x20040918bfd051e 0x2c07d83d51162 0x23b447f81ef043a))) (q (q (w 0x1447b88871216 0x4c483801111a6 0x2e0018275001a 0x460f782b30439) (w 0x2052009c00b001a 0x2d1c4c68379013a 0x17fc34989870032 0x238448588f708f6)) (q (w 0x2c23a80050026 0xc13a800d0f76 0x4c02d88e0802b 0x2200bc00d0f76) (w 0x22c400a89070046 0x7bc10e88ed002e 0x39200ac275001a 0x238448588f708f6)))) (q (q (q (w 0x9d400680050026 0xdac06d40178006 0xbc1d3839f099e 0x69c53280d50156) (w 0xa643ca8b7f088e 0x22c42418bfd0512 0x4c47088f71216 0x241c00281ef0fbe)) (q (w 0x344438801002e 0x102c12440238006 0x25417981610622 0x63c05480ab074e) (w 0x24bc07680ef0326 0x223c26a8795034e 0x242c47f802313e6 0x115400988e111ee))) (q (q (w 0x221c00a87df0256 0x23b400281ef043a 0x3400b89070016 0x23e2005c00304ea) (w 0x502006c0030036 0xb3c06e8013874a 0x9ec00681fb05a6 0x7340768268802b)) (q (w 0x9ec46a8b4d02ba 0xb4c02180030232 0x54006827b03f6 0x6c001800b000a) (w 0x4e13d8012801b 0x1240e3814d00d9 0x23dc0fd82cf1216 0x1e5200ac00304f6)))))) (q (q (q (q (q (w 0x120c15188b1111e 0x544028805f046a 0x5ac48388ed04d2 0x1240e38013002a) (w 0x7ec16982cf1216 0x34005827b11ee 0x30413a8003000a 0x2e17c8032800b)) (q (w 0xc0f780c1019d 0x20041d78b16801b 0x4e00289a111ee 0x9d4001819b01f5) (w 0xf45294015800a 0x1400180a10c1e 0xc0508107001a 0xd429a4017800a))) (q (q (w 0x5c0a4809b09ea 0x1400181ef0f7a 0x11640358aa4802f 0xf44f980670c8e) (w 0x183c006800509be 0x23bc00b88b30142 0x6e13a80031206 0x363c1fb858702e1)) (q (w 0xa5421180c31436 0x1c481801b1212 0x5c44d8b1f1166 0xc006800511de) (w 0x9f4174401b84ea 0x1ef400b889b0036 0x1c089801501f6 0x7bc006890b11de)))) (q (q (q (w 0x386a00bc2750006 0xb14401812d0266 0x79459a8dd70016 0x12c47c8559179e) (w 0xc47789030c1e 0x2e13a800d000a 0x6e484829514a5 0x28408980cb0016)) (q (w 0x14001890b000e 0x3452005c1ef001a 0x8e006832506ce 0x1c40b981191559) (w 0x227c660802300c6 0x1447780a11206 0x38a4057800304ea 0x14bc08281a5180a))) (q (q (w 0x3430788ef093a 0xc06682750006 0x44c050800b0036 0x14001890b000e) (w 0x7a005c1ef001a 0x1e5c0d48291050a 0xdc16982f71932 0x1274005827d0292)) (q (w 0x5c48580070226 0x340f780050006 0x240c03f8802800f 0x474001800d000a) (w 0x1e00181ef000e 0x68c2248b4307d5 0x326414487950056 0x1408282fb17fa))))) (q (q (q (q (w 0x200445887bb0fbe 0x7bc0038001110e 0x221c65b80048017 0x5e0f78001120e) (w 0x234c005801b9002 0x540f780070002 0x1c00088e10566 0x12005c1ef001a)) (q (w 0x444388ff004e 0x440081ef000e 0x447081ef000e 0x2e0f7800b000e) (w 0x2b421e80770559 0x1ff42a581ad0072 0x3e402c806903da 0x204082810900a6))) (q (q (w 0x1bc04382d30116 0x1eec4be827d0292 0x22c400588d3002a 0x9d400280070002) (w 0x4470801103de 0x23b2008c1ef000e 0x1eec13e88e1056a 0x7bc0068001002a)) (q (w 0x1c008800b04ea 0x44476832503be 0x34003800111c2 0x2002005c27503de) (w 0x444b87951982 0x1eea008c1ef000a 0x23dc0f280111842 0x7bc0028001172a)))) (q (q (q (w 0x7bc00280010832 0x7bc00088b11002 0x1c000800b110e 0x20c03b401183de) (w 0x3240d580bd014e 0x1943498139048e 0x1a4120844502da 0x1c2928c031b2e)) (q (w 0x20aa00ac00b0932 0x241c400829511fe 0x3400082410f76 0x4400a81ef000a) (w 0x1c00088b10016 0x23c1b0401183de 0x95a00ac1ef0002 0x23fc02e88f70062))) (q (q (w 0x7bc00680011162 0x22c400a87bb1002 0x7bc00088870226 0x17b40ea40158006) (w 0x15640f2857b0bde 0x3fa00fc00d000a 0x5600a801703de 0x69c0ca83a70aa9)) (q (w 0x282200bc1ef0002 0x2d1a011c005024a 0x13c0f48b3d0732 0x5c0d38001106a) (w 0x7bc13a84450d26 0x57405582ea804b 0x5c01283a70a76 0x11140118439034e)))))))) (q (q (q (q (w 0x44c40081250d26 0x7bc000808f0f76 0x22c400a83610006 0x1c00080110016) (w 0x24c0a0401783de 0x251413e808d0042 0x13400640218a5e 0x843dd8801000a)) (q (w 0x241c00a88b111fe 0x5c1b081ef0002 0x7bc00580070022 0x182c00c85548023) (w 0x1200ac49d034a 0x543dd8801001e 0x2c34985250022 0x7bc0038001110e))) (q (q (w 0x7bc00380010fbe 0x5664c8004801f 0xb40ce80c503d1 0x1e5407681a7193a) (w 0xfcc17b801502c6 0x1943dd80790fbe 0x4008800f0482 0x14003800b0a4a)) (q (w 0x400d800f83de 0x75200ac1ef000e 0x3400282951766 0x1eec5a084111002) (w 0x23fc00a8241002f 0x241c47680110016 0x140038001001e 0x3e13a81ef001a)))) (q (q (q (w 0x98c0c98c9303d1 0x1a4c18b82890c6e 0x642ff8105034a 0x4dc56088f7130e) (w 0x221c089845505f6 0x340f782750002 0x1c00780110006 0x1c00088010016)) (q (w 0x4c3dd401583de 0x44c0058693002a 0x44438011001e 0x4e00181ef000e) (w 0x25200ac3d90009 0x99c054804705e6 0x1be40c9801d031e 0x7bc082800111fe))) (q (q (w 0x6400e83a68033 0x135400a84110766 0x11544f984db09c6 0x23fc476801f11ee) (w 0x3408281a70002 0x2ae421c827503de 0x44c00088ed064a 0x14001800d03de)) (w 0x1584ea 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,17114497145),(1,127),(2,40),(3,2081016),(4,828724460621832265),(5,2031840),(6,84),(7,2031831),(8,2031688),(9,136355616571549),(10,5172628535200634773658599529455671),(11,5030413951749501050779112795873321),(39,1153061707239055532),(88,72845898136035275568423069),(96,249),(137,1117010369560166486),(219,10323037390634055798631853363558653531518306263048),(247,213),(306,101166680875141),(314,229),(318,12416639129),(321,1013422626637553797),(349,100616455266454),(422,1026937276696404100),(432,136353804877980),(467,9408956494009484279928),(569,1148519072331563158),(604,74961887070548030472773705),(1056,9150409303414520447096),(1145,3210062261837581459476),(1224,74960780054216279444414489),(1273,454914145604223049),(1461,1153061708514517214)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2751072 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (w 0x1eec03c81b711e5 0x27cc27184db002a 0x23fc4438013120e 0x447683250016) (w 0x3c0898455000e 0x9d4002800d0022 0xaea009c00303de 0x9944208b6b0972)) (q (w 0x9f400088ed009e 0x11ca00ac1ef04ea 0x13bc1a688410162 0x541d3843f0506) (w 0x1a4c1bf800104fa 0x1eea00ac27503de 0xdfc40080151322 0x140f781130002))) (q (w 0x9f400440038006 0x9d4006800111da 0xc483801703de 0x23b400588ff0026) (w 0x4400780070002 0x9d40f7800d000a 0x3040f7800f06c2 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h28 h30 h32 h33 h44 h52 h58 h59 h62 h64 h79 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3978 u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,Z983,(R u101 Z1987 101),Z2839⟩,⟨⟨Z172,Z4059,Z172,Z172⟩,(R u85 Z1168 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3247⟩,⟨⟨Z495,Z4157,Z495,Z495⟩,(R u32 Z1562 32),Z2389,Z3553⟩,⟨Z650,Z1819,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3902⟩⟩,⟨⟨⟨Z35,Z3999,Z35,Z35⟩,Z1019,Z2027,Z2891⟩,⟨⟨Z191,Z4103,Z191,Z191⟩,Z1218,Z2258,Z3318⟩,⟨Z517,Z1724,Z2411,Z3647⟩,⟨(R (R Z749 u16 16) u143 143),Z1868,Z2680,Z3922⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4021,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1049 21),Z2052,(R u57 Z2925 57)⟩,⟨⟨Z359,Z4120,Z359,Z359⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2278 37),Z3388⟩,⟨Z541,Z1754,Z2469,Z3742⟩,⟨Z899,(R u101 Z1896 101),Z2698,(R Z3941 u14 14)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4040 u26 26),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1108 85),Z2117,(R Z3103 u123 123)⟩,⟨⟨(R u1 Z417 1),Z4138,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1430,(R u62 Z2343 62),Z3495⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),Z1785,Z2548,Z3818⟩,⟨Z943,(R u101 Z1938 101),Z2792,(R Z3960 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3983 u26 26),(R u1 Z10 1),(R u1 Z10 1)⟩,Z990,(R u101 Z1999 101),Z2850⟩,⟨⟨Z177,Z4064,Z177,Z177⟩,Z1182,(R Z2218 u105 105),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z499,Z4164,Z499,Z499⟩,Z1573,Z2394,Z3561⟩,⟨(R (R Z670 u69 69) u79 79),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2639,Z3908⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4003,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1023,Z2031,Z2902⟩,⟨⟨Z287,Z4107,Z287,Z287⟩,Z1227,Z2263,Z3323⟩,⟨Z521,Z1728,Z2420,Z3663⟩,⟨Z821,(R u37 Z1875 37),Z2684,Z3928⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4025,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1061 85),Z2056,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z4125,(R (R Z378 u16 16) u136 136),(R (R Z378 u16 16) u136 136)⟩,Z1373,(R u37 Z2291 37),Z3418⟩,⟨Z548,Z1760,Z2478,Z3754⟩,⟨Z921,Z1905,(R u37 (R u21 Z2716 21) 37),(R Z3945 u14 14)⟩⟩,⟨⟨⟨Z150,(R Z4044 u26 26),Z150,Z150⟩,(R u21 Z1130 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u62 Z3166 62)⟩,⟨⟨(R u65 Z443 65),Z4143,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1440,Z2359,Z3503⟩,⟨Z595,Z1796,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3824⟩,⟨Z953,Z1957,Z2806,(R (R Z3964 u26 26) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3990,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1010 u28 28) u148 148),Z2017,Z2862⟩,⟨⟨Z181,Z4086,Z181,Z181⟩,Z1192,Z2250,Z3296⟩,⟨Z503,(R (R Z1600 u79 79) u96 96),Z2400,Z3632⟩,⟨(R Z722 u94 94),Z1845,(R (R Z2644 u113 113) u123 123),Z3913⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4008,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1033,Z2042,Z2906⟩,⟨⟨Z293,Z4111,Z293,Z293⟩,(R u57 Z1251 57),Z2267,Z3328⟩,⟨Z528,(R Z1734 u33 33),Z2437,Z3670⟩,⟨Z830,(R u37 Z1885 37),Z2689,Z3932⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4029,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1066 85),Z2060,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z403,Z4129,Z403,Z403⟩,(R (R Z1390 u89 89) u123 123),(R u101 Z2317 101),Z3427⟩,⟨(R Z560 u79 79),Z1765,Z2484,Z3765⟩,⟨Z925,(R u37 Z1910 37),(R u101 (R u85 Z2742 85) 101),(R Z3951 u14 14)⟩⟩,⟨⟨⟨Z157,(R Z4049 u26 26),Z157,Z157⟩,(R u21 Z1142 21),(R u122 Z2159 122),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨⟨Z474,Z4148,Z474,Z474⟩,(R Z1446 u96 96),(R Z2376 u126 126),Z3519⟩,⟨Z612,Z1801,Z2594,Z3868⟩,⟨Z959,(R u37 Z1961 37),Z2814,(R Z3970 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3995,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z2022,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z185,Z4094,Z185,Z185⟩,(R u32 Z1202 32),Z2254,(R (R Z3313 u96 96) u126 126)⟩,⟨Z512,(R u101 (R u65 Z1692 65) 101),Z2404,Z3641⟩,⟨(R (R Z745 u16 16) u143 143),Z1864,Z2676,(R Z3918 u14 14)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4015,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1038,Z2048,Z2910⟩,⟨⟨(R Z323 u5 5),Z4116,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1353,Z2272,Z3357⟩,⟨Z532,Z1750,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3692⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1891 101),Z2693,Z3936⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4034 u26 26),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u57 Z2074 57),(R u122 Z3091 122)⟩,⟨⟨(R u1 Z408 1),Z4134,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1423,(R u62 Z2332 62),Z3488⟩,⟨Z565,Z1773,(R u57 Z2490 57),Z3810⟩,⟨Z934,(R u101 Z1933 101),(R u62 Z2767 62),(R Z3955 u14 14)⟩⟩,⟨⟨⟨Z161,Z4055,Z161,Z161⟩,(R u85 Z1157 85),Z2188,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨Z488,Z4153,Z488,Z488⟩,(R u32 Z1558 32),Z2385,Z3525⟩,⟨Z616,Z1813,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3898⟩,⟨Z970,(R u37 Z1972 37),Z2829,(R Z3974 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3980 u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,Z985,(R u101 Z1995 101),Z2840⟩,⟨⟨Z174,Z4060,Z174,Z174⟩,(R u85 Z1169 85),Z2201,Z3257⟩,⟨⟨Z496,Z4160,Z496,Z496⟩,(R u32 Z1563 32),Z2390,Z3557⟩,⟨Z651,Z1822,Z2626,Z3905⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4000,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1020,Z2028,Z2893⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u22 22),Z4104,(R (R (R Z272 u5 5) u14 14) u22 22),(R (R (R Z272 u5 5) u14 14) u22 22)⟩,Z1220,Z2259,Z3319⟩,⟨Z518,Z1725,Z2413,Z3649⟩,⟨Z814,Z1869,Z2681,(R Z3923 u26 26)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4022,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1052 21),Z2053,(R u57 Z2926 57)⟩,⟨⟨Z372,Z4121,Z372,Z372⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2284 37),Z3412⟩,⟨Z542,Z1755,Z2472,Z3750⟩,⟨(R (R Z904 u22 22) u26 26),(R u101 Z1898 101),Z2699,(R Z3942 u14 14)⟩⟩,⟨⟨⟨Z141,(R Z4041 u26 26),Z141,Z141⟩,(R u85 Z1112 85),Z2126,(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u1 Z420 1),Z4140,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1434,(R u62 Z2346 62),Z3496⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R Z1787 u33 33),Z2551,Z3820⟩,⟨Z944,(R u101 Z1939 101),Z2795,(R Z3961 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z3984 u26 26),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z992,(R u101 Z2000 101),Z2855⟩,⟨⟨Z178,Z4080,Z178,Z178⟩,(R u32 Z1187 32),(R (R Z2219 u105 105) u123 123),(R Z3261 u125 125)⟩,⟨⟨Z500,Z4166,Z500,Z500⟩,(R Z1579 u29 29),Z2395,Z3608⟩,⟨Z708,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R Z2641 u113 113) u123 123),Z3909⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4004,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1026,Z2033,Z2903⟩,⟨⟨Z288,Z4108,Z288,Z288⟩,(R Z1229 u96 96),Z2264,Z3325⟩,⟨Z522,Z1729,Z2425,Z3665⟩,⟨(R (R Z824 u79 79) u96 96),(R u37 Z1876 37),Z2685,Z3929⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4026,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1062 85),Z2057,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z400,Z4126,Z400,Z400⟩,Z1384,(R Z2299 u173 173),Z3420⟩,⟨Z554,Z1761,Z2480,Z3755⟩,⟨Z922,(R u37 Z1906 37),(R u37 (R u21 Z2719 21) 37),(R Z3948 u14 14)⟩⟩,⟨⟨⟨Z151,(R Z4045 u26 26),Z151,Z151⟩,(R u21 Z1131 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u62 (R u30 Z3167 30) 62)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4144,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R Z1441 u96 96),Z2366,Z3505⟩,⟨Z597,Z1797,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3825⟩,⟨Z954,Z1958,Z2811,(R Z3965 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3992,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z2019,Z2863⟩,⟨⟨Z182,Z4088,Z182,Z182⟩,(R u32 Z1199 32),Z2251,Z3298⟩,⟨Z504,(R (R Z1603 u79 79) u96 96),Z2401,Z3633⟩,⟨(R Z723 u94 94),Z1848,(R Z2645 u123 123),Z3914⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4009,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1035,Z2043,Z2907⟩,⟨⟨(R Z296 u69 69),Z4113,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1256 u26 26) u29 29),Z2268,Z3351⟩,⟨Z529,(R Z1735 u33 33),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3689⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2690,Z3933⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4030,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1068 85),Z2061,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z404,Z4130,Z404,Z404⟩,(R (R Z1391 u89 89) u123 123),(R (R Z2325 u105 105) u125 125),Z3428⟩,⟨(R Z561 u79 79),Z1770,Z2485,Z3769⟩,⟨Z926,(R u37 Z1911 37),Z2753,(R Z3952 u14 14)⟩⟩,⟨⟨⟨Z158,Z4052,Z158,Z158⟩,(R u21 Z1144 21),(R Z2165 u105 105),Z3211⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4149,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,(R u85 Z1487 85),(R Z2380 u126 126),Z3521⟩,⟨Z613,Z1808,Z2606,Z3895⟩,⟨Z962,(R u37 Z1962 37),Z2815,(R Z3971 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3996,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1016,Z2023,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z186,Z4096,Z186,Z186⟩,(R Z1205 u22 22),Z2255,(R (R Z3314 u96 96) u126 126)⟩,⟨Z513,(R u101 (R u65 Z1698 65) 101),Z2406,Z3642⟩,⟨(R (R Z746 u16 16) u143 143),Z1865,Z2677,(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4016,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1039,Z2049,Z2911⟩,⟨⟨Z336,Z4117,Z336,Z336⟩,Z1355,Z2273,Z3359⟩,⟨Z533,Z1751,Z2462,Z3694⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1892 101),Z2694,Z3937⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4037 u26 26),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1103 85),(R u57 Z2076 57),(R u122 Z3093 122)⟩,⟨⟨(R u1 Z411 1),Z4135,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1424,(R u62 Z2335 62),Z3489⟩,⟨Z567,Z1774,(R Z2511 u33 33),Z3813⟩,⟨Z936,(R u101 Z1934 101),(R u62 Z2770 62),(R Z3956 u14 14)⟩⟩,⟨⟨⟨Z162,Z4056,Z162,Z162⟩,(R u85 Z1158 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨⟨Z489,Z4154,Z489,Z489⟩,(R u32 Z1559 32),Z2386,Z3545⟩,⟨Z617,Z1814,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3899⟩,⟨Z971,(R u37 Z1973 37),Z2830,(R Z3975 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3981,(R u1 Z6 1),(R u1 Z6 1)⟩,Z988,(R u101 Z1996 101),Z2841⟩,⟨⟨Z175,Z4061,Z175,Z175⟩,(R u85 Z1170 85),Z2214,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z497,Z4161,Z497,Z497⟩,Z1571,Z2391,Z3559⟩,⟨Z654,Z1825,Z2627,Z3906⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4001,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1021,Z2029,Z2895⟩,⟨⟨Z284,Z4105,Z284,Z284⟩,Z1221,Z2260,Z3321⟩,⟨Z519,Z1726,Z2414,Z3651⟩,⟨Z816,Z1870,Z2682,Z3924⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4023,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R u21 (R Z1059 u5 5) 21) u22 22) u29 29),Z2054,(R u57 Z2927 57)⟩,⟨⟨(R (R Z374 u16 16) u136 136),Z4123,(R (R Z374 u16 16) u136 136),(R (R Z374 u16 16) u136 136)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2287 37),Z3415⟩,⟨Z546,Z1756,Z2475,Z3752⟩,⟨(R (R Z908 u22 22) u26 26),(R u101 Z1901 101),Z2700,(R Z3943 u14 14)⟩⟩,⟨⟨⟨Z146,(R Z4042 u26 26),Z146,Z146⟩,(R Z1128 u94 94),Z2135,(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R u1 Z421 1),Z4141,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1435,(R Z2351 u14 14),Z3500⟩,⟨Z592,(R Z1788 u33 33),Z2560,Z3821⟩,⟨Z945,(R u101 Z1940 101),(R Z2803 u126 126),(R Z3962 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3985,(R u65 Z19 65),(R u65 Z19 65)⟩,Z995,Z2011,Z2856⟩,⟨⟨Z179,Z4082,Z179,Z179⟩,(R u32 Z1190 32),(R (R Z2220 u105 105) u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨Z501,Z1592,Z2398,Z3610⟩,⟨(R Z718 u94 94),(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R Z2642 u113 113) u123 123),Z3910⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4006,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1030,Z2034,Z2904⟩,⟨⟨Z289,Z4109,Z289,Z289⟩,(R Z1230 u96 96),Z2265,Z3326⟩,⟨Z524,Z1730,(R Z2430 u79 79),Z3666⟩,⟨(R (R Z827 u79 79) u96 96),(R u37 Z1879 37),Z2686,Z3930⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4027,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1064 85),Z2058,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z401,Z4127,Z401,Z401⟩,(R Z1388 u89 89),(R u101 Z2304 101),Z3424⟩,⟨Z558,Z1762,Z2482,Z3756⟩,⟨Z923,(R u37 Z1907 37),(R u37 (R u21 Z2720 21) 37),(R Z3949 u14 14)⟩⟩,⟨⟨⟨Z155,(R Z4046 u26 26),Z155,Z155⟩,(R u21 Z1133 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u62 (R u30 Z3168 30) 62)⟩,⟨⟨Z459,Z4145,Z459,Z459⟩,(R Z1442 u96 96),Z2368,Z3506⟩,⟨Z601,Z1799,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3854⟩,⟨Z956,(R u37 Z1959 37),Z2812,(R Z3968 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3993,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),Z2020,Z2869⟩,⟨⟨Z183,Z4090,Z183,Z183⟩,(R u32 Z1200 32),Z2252,Z3307⟩,⟨Z505,(R u32 (R u30 Z1608 30) 32),Z2402,Z3635⟩,⟨Z741,Z1854,(R (R Z2646 u113 113) u123 123),Z3915⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4010,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1036,Z2045,Z2908⟩,⟨⟨Z305,Z4114,Z305,Z305⟩,(R (R Z1335 u89 89) u94 94),Z2269,Z3352⟩,⟨Z530,(R Z1737 u33 33),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3690⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1889 101),Z2691,Z3934⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4031,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1069 85),(R u57 Z2067 57),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z405,Z4132,Z405,Z405⟩,(R (R Z1393 u89 89) u123 123),Z2329,Z3430⟩,⟨(R Z563 u79 79),Z1771,Z2486,Z3773⟩,⟨Z928,(R u37 Z1913 37),(R u62 Z2764 62),(R Z3953 u14 14)⟩⟩,⟨⟨⟨Z159,Z4053,Z159,Z159⟩,(R Z1154 u151 151),Z2170,Z3227⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4150,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2382,Z3522⟩,⟨Z614,Z1809,Z2610,(R Z3896 u14 14)⟩,⟨Z967,(R u37 Z1969 37),Z2823,(R Z3972 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3997,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1017,Z2025,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z187,Z4098,Z187,Z187⟩,Z1214,Z2256,(R (R Z3316 u96 96) u126 126)⟩,⟨Z515,Z1712,Z2408,Z3644⟩,⟨(R (R Z747 u16 16) u143 143),Z1866,Z2678,Z3920⟩⟩,⟨⟨⟨Z87,(R Z4017 u26 26),Z87,Z87⟩,Z1040,Z2050,(R u57 Z2923 57)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4118,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1358,Z2275,Z3378⟩,⟨Z534,Z1752,Z2467,Z3696⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1894 101),Z2695,Z3939⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4038 u26 26),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1105 85),(R u57 Z2080 57),(R u122 Z3094 122)⟩,⟨⟨(R u1 Z414 1),Z4136,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1428,Z2340,Z3491⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),Z1775,Z2541,Z3816⟩,⟨Z941,(R u101 Z1936 101),(R Z2776 u22 22),(R Z3957 u14 14)⟩⟩,⟨⟨⟨Z163,Z4057,Z163,Z163⟩,(R u85 Z1166 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨⟨Z491,Z4155,Z491,Z491⟩,(R u32 Z1560 32),Z2387,Z3546⟩,⟨Z618,Z1817,(R (R Z2617 u52 52) u179 179),Z3900⟩,⟨Z972,(R u101 Z1985 101),Z2832,(R Z3976 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3982,(R u1 Z9 1),(R u1 Z9 1)⟩,Z989,(R u101 Z1997 101),Z2849⟩,⟨⟨Z176,Z4062,Z176,Z176⟩,(R u85 Z1171 85),(R (R Z2217 u105 105) u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z498,Z4162,Z498,Z498⟩,Z1572,Z2392,Z3560⟩,⟨(R (R Z668 u69 69) u79 79),Z1831,Z2630,Z3907⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4002,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1022,Z2030,Z2896⟩,⟨⟨Z285,Z4106,Z285,Z285⟩,Z1224,Z2262,Z3322⟩,⟨Z520,Z1727,Z2416,Z3661⟩,⟨Z818,(R u37 Z1873 37),Z2683,Z3927⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4024,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1060 85),Z2055,(R u57 Z2928 57)⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z4124,(R (R Z377 u16 16) u136 136),(R (R Z377 u16 16) u136 136)⟩,Z1372,(R u37 Z2290 37),Z3417⟩,⟨Z547,Z1758,Z2476,Z3753⟩,⟨Z920,(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2710 21) 37),(R (R Z3944 u14 14) u26 26)⟩⟩,⟨⟨⟨Z149,(R Z4043 u26 26),Z149,Z149⟩,Z1129,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨⟨(R u65 Z434 65),Z4142,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1436,Z2356,Z3501⟩,⟨Z593,(R Z1791 u33 33),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3823⟩,⟨Z946,(R u101 Z1941 101),(R Z2804 u126 126),(R Z3963 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3986,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1001,Z2016,Z2859⟩,⟨⟨Z180,Z4084,Z180,Z180⟩,(R u32 Z1191 32),(R (R Z2222 u105 105) u123 123),Z3295⟩,⟨Z502,Z1597,Z2399,Z3613⟩,⟨(R Z720 u94 94),(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2643 u113 113),Z3911⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4007,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1032,Z2035,Z2905⟩,⟨⟨Z291,Z4110,Z291,Z291⟩,(R Z1232 u96 96),Z2266,Z3327⟩,⟨Z525,Z1732,Z2435,Z3668⟩,⟨(R (R Z828 u79 79) u96 96),(R u37 Z1880 37),Z2687,Z3931⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4028,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1065 85),Z2059,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z402,Z4128,Z402,Z402⟩,(R (R Z1389 u89 89) u123 123),(R u101 Z2311 101),Z3425⟩,⟨(R Z559 u79 79),Z1763,Z2483,Z3757⟩,⟨Z924,(R u37 Z1908 37),(R u101 (R u85 Z2736 85) 101),(R Z3950 u14 14)⟩⟩,⟨⟨⟨Z156,(R Z4047 u26 26),Z156,Z156⟩,(R u21 Z1140 21),(R u122 Z2157 122),(R u62 (R u30 Z3178 30) 62)⟩,⟨⟨Z463,Z4147,Z463,Z463⟩,(R Z1445 u96 96),Z2370,Z3517⟩,⟨Z607,Z1800,(R Z2590 u113 113),Z3866⟩,⟨Z957,(R u37 Z1960 37),Z2813,(R Z3969 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3994,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),Z2021,Z2875⟩,⟨⟨Z184,Z4093,Z184,Z184⟩,Z1201,Z2253,(R (R Z3312 u96 96) u126 126)⟩,⟨Z510,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2403,Z3639⟩,⟨Z743,Z1860,Z2674,Z3917⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4012,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1037,Z2046,Z2909⟩,⟨⟨Z309,Z4115,Z309,Z309⟩,Z1341,Z2270,Z3353⟩,⟨Z531,Z1749,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3691⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1890 101),Z2692,Z3935⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4033,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1073 85),(R u57 Z2070 57),Z3052⟩,⟨⟨Z406,Z4133,Z406,Z406⟩,Z1422,Z2330,Z3447⟩,⟨(R Z564 u79 79),Z1772,Z2487,Z3774⟩,⟨Z932,(R u101 Z1932 101),Z2765,(R Z3954 u14 14)⟩⟩,⟨⟨⟨Z160,Z4054,Z160,Z160⟩,(R u85 Z1156 85),Z2185,Z3231⟩,⟨⟨Z486,Z4151,Z486,Z486⟩,Z1553,Z2383,Z3524⟩,⟨Z615,Z1811,Z2613,(R Z3897 u79 79)⟩,⟨Z969,(R u37 Z1970 37),Z2824,(R Z3973 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3998,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1018,Z2026,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z189,Z4102,Z189,Z189⟩,Z1215,Z2257,Z3317⟩,⟨Z516,Z1723,Z2409,Z3645⟩,⟨(R (R Z748 u16 16) u143 143),Z1867,Z2679,Z3921⟩⟩,⟨⟨⟨Z88,Z4018,Z88,Z88⟩,Z1041,Z2051,(R u57 Z2924 57)⟩,⟨⟨Z353,Z4119,Z353,Z353⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2276,Z3382⟩,⟨Z538,Z1753,Z2468,Z3697⟩,⟨Z883,(R u101 Z1895 101),Z2697,(R (R Z3940 u14 14) u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4039 u26 26),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1106 85),(R Z2086 u33 33),Z3096⟩,⟨⟨(R u1 Z415 1),Z4137,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1429,(R u62 Z2341 62),Z3493⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1782,Z2547,Z3817⟩,⟨Z942,(R u101 Z1937 101),Z2791,(R Z3958 u14 14)⟩⟩,⟨⟨⟨Z164,Z4058,Z164,Z164⟩,(R u85 Z1167 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨Z492,Z4156,Z492,Z492⟩,(R u32 Z1561 32),Z2388,Z3550⟩,⟨(R (R (R Z643 u5 5) u14 14) u29 29),Z1818,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3901 u26 26)⟩,⟨Z982,(R u101 Z1986 101),Z2837,(R Z3977 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
