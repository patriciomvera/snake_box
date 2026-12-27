import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2755209 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3547567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 57727112224777) (lf 139653278580836) (lf 57727112224777) (lf 57727112224777)) (lf 57729796874249) (lf 9003074085041038983332)) (node (node (lf 110510650499205) (lf 3252619) (lf 110510650499205) (lf 110510650499205)) (lf 35737416572945) (lf 16040845519) (lf 9298226494919463764140)) (node (node (lf 46732801122309) (lf 11275624488) (lf 46732801122309) (lf 46732801122309)) (lf 12819341499) (lf 122610110881943) (lf 17114783975)) (node (node (lf 12684894365) (lf 12885778496) (lf 12684894365) (lf 12684894365)) (lf 12953575585) (lf 1135030266031145164) (lf 3178765))) (node (node (node (lf 4630618117) (lf 3342667) (lf 4630618117) (lf 4630618117)) (lf 1532079) (lf 8560226109437932765320) (lf 9076870067985174806694)) (node (node (lf 95117487743109) (lf 3539327) (lf 95117487743109) (lf 95117487743109)) (lf 11289668610479358230546) (lf 14027448465) (lf 9372022478413690945710)) (node (node (lf 6641530511650192507012) (lf 15302156388) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35738221912093) (lf 136903762043081) (lf 17114833147)) (node (node (lf 123705863938193) (lf 15436636262) (lf 123705863938193) (lf 123705863938193)) (lf 55530236715013) (lf 8523604059) (lf 3522841))) (node (node (node (lf 2617434119) (lf 3359067) (lf 2617434119) (lf 2617434119)) (lf 15906250925) (lf 1679437) (lf 15638241449)) (node (node (lf 10035244958226898321416) (lf 105563317338136) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 12685058213) (lf 5839151123) (lf 679987)) (node (node (lf 14429659287) (lf 116559507521576) (lf 14429659287) (lf 14429659287)) (lf 103915996946589) (lf 9150593986187843141784) (lf 1139548161054703804)) (node (node (lf 1351717) (lf 16644636744) (lf 1351717) (lf 1351717)) (lf 8412670170696942895236) (lf 193520556818512) (lf 3408169))) (node (node (node (lf 22541666164743) (lf 3359079) (lf 22541666164743) (lf 22541666164743)) (lf 11879702695) (lf 1695823) (lf 1925347)) (node (node (lf 7748434236364146507923) (lf 92369446043676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1581209) (lf 119311307530437) (lf 1728691)) (node (node (lf 7969714099905612644488) (lf 123157382692916) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12953575611) (lf 15101288661) (lf 3187075)) (node (node (lf 125906229436549) (lf 15772336214) (lf 125906229436549) (lf 125906229436549)) (lf 118210990497927) (lf 1876069) (lf 3375413)))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 10920940892388331929608) (lf 138553901154406) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 12101532526851584983048) (lf 13208364209916567371814)) (node (node (lf 110512261243017) (lf 3375485) (lf 110512261243017) (lf 110512261243017)) (lf 12953460911) (lf 44535523123217) (lf 13503516619794991923246)) (node (node (lf 117108257235091) (lf 12886237248) (lf 117108257235091) (lf 117108257235091)) (lf 16845856923) (lf 8191327264458147414166) (lf 2023655)) (node (node (lf 4228079639) (lf 139650862661696) (lf 4228079639) (lf 4228079639)) (lf 581699) (lf 1826911) (lf 3211535))) (node (node (node (lf 11074084997) (lf 3342673) (lf 11074084997) (lf 11074084997)) (lf 1417261) (lf 647245) (lf 57731273269289)) (node (node (lf 918828892453707908) (lf 116557896908816) (lf 918828892453707908) (lf 918828892453707908)) (lf 1532083) (lf 15101206733) (lf 16040927409)) (node (node (lf 1237015) (lf 1925283) (lf 1237015) (lf 1237015)) (lf 68723570810925) (lf 136904298930389) (lf 17114816699)) (node (node (lf 123708011454609) (lf 2031811) (lf 123708011454609) (lf 123708011454609)) (lf 97926681079912863791333380) (lf 8523604047) (lf 3440925))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (lf 15906349229) (lf 7315497029) (lf 16712016073)) (node (node (lf 7674566190327676371080) (lf 116558433779736) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466535) (lf 14698602707) (lf 2007267)) (node (node (lf 1253401) (lf 126455112319016) (lf 1253401) (lf 1253401)) (lf 7084401006900703232156) (lf 8255168603) (lf 1720444884832075838)) (node (node (lf 29139809902597) (lf 123159530176596) (lf 29139809902597) (lf 29139809902597)) (lf 56630151028807) (lf 23623114832) (lf 3522857))) (node (node (node (lf 40133852209157) (lf 3506535) (lf 40133852209157) (lf 40133852209157)) (lf 11745419407) (lf 5436465167) (lf 68726792429613)) (node (node (lf 46730922074131) (lf 109961632350236) (lf 46730922074131) (lf 46730922074131)) (lf 2039961) (lf 14295802005) (lf 16712114389)) (node (node (lf 6107144219) (lf 15772057652) (lf 6107144219) (lf 6107144219)) (lf 140200686117039) (lf 14698586269) (lf 3260675)) (node (node (lf 25841275035655) (lf 125359358771296) (lf 25841275035655) (lf 25841275035655)) (lf 127007486173319) (lf 59930162274341) (lf 3506485)))) (node (node (node (node (lf 1335443) (lf 3424585) (lf 1335443) (lf 1335443)) (node (lf 11342749833) (lf 16912449643) (lf 11342749833) (lf 11342749833)) (lf 119311039013063) (lf 131407277777095)) (node (node (lf 7379454317793767399556) (lf 3473789) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 11879686289) (lf 53331750395921) (lf 16040911023)) (node (node (lf 99516339658901) (lf 13423108168) (lf 99516339658901) (lf 99516339658901)) (lf 35738222026781) (lf 9076798001593970114710) (lf 16712114393)) (node (node (lf 6375858191) (lf 14228676692) (lf 6375858191) (lf 6375858191)) (lf 1630403) (lf 53332690001999) (lf 3522833))) (node (node (node (lf 11074183301) (lf 3473749) (lf 11074183301) (lf 11074183301)) (lf 7315267629) (lf 1695949) (lf 128108608659657)) (node (node (lf 5301723143) (lf 16644177936) (lf 5301723143) (lf 5301723143)) (lf 29140480991253) (lf 123709085524113) (lf 130857723101360)) (node (node (lf 5838675991) (lf 16912769148) (lf 5838675991) (lf 5838675991)) (lf 139101174472891) (lf 136903762026649) (lf 208915598884972)) (node (node (lf 303139) (lf 17047249022) (lf 303139) (lf 303139)) (lf 125908377215173) (lf 140202833862871) (lf 3408159))) (node (node (node (lf 11208351879) (lf 3514795) (lf 11208351879) (lf 11208351879)) (lf 4228259887) (lf 1712333) (lf 9150634525732254580904)) (node (node (lf 7674638256168252833928) (lf 126454038577176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1368215) (lf 1744981) (lf 2023651)) (node (node (lf 153933305790484) (lf 138549740404776) (lf 153933305790484) (lf 153933305790484)) (lf 1564735) (lf 1827035) (lf 140203773386943)) (node (node (lf 55528894275589) (lf 15772319828) (lf 55528894275589) (lf 55528894275589)) (lf 56630687948871) (lf 15101272273) (lf 3260715))) (node (node (node (lf 40134926082057) (lf 3309933) (lf 40134926082057) (lf 40134926082057)) (lf 8781505959783715618958) (lf 7449862223) (lf 15906676941)) (node (node (lf 29139004497941) (lf 125354795368476) (lf 29139004497941) (lf 29139004497941)) (lf 16711491737) (lf 52232641372183) (lf 16980549813)) (node (node (lf 119859250946194) (lf 12885450816) (lf 119859250946194) (lf 119859250946194)) (lf 1581121) (lf 15101239453) (lf 3416479)) (node (node (lf 10847144907794593103878) (lf 16644833376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 8486466157489704943750) (lf 13134568226422339960868) (lf 3277117)))) (node (node (node (node (lf 872488965) (lf 3162443) (lf 872488965) (lf 872488965)) (node (lf 1433773) (lf 16913465468) (lf 1433773) (lf 1433773)) (lf 119311039013001) (lf 9076870068535266394310)) (node (node (lf 42333143965709) (lf 3383707) (lf 42333143965709) (lf 42333143965709)) (lf 7084346957107568115856) (lf 123709085573321) (lf 140203773452495)) (node (node (lf 117110136316053) (lf 14362632278) (lf 117110136316053) (lf 117110136316053)) (lf 68723570860061) (lf 119311441764505) (lf 8389615707)) (node (node (lf 1288081174635397134) (lf 15033983072) (lf 1288081174635397134) (lf 1288081174635397134)) (lf 46734412161093) (lf 6510338127) (lf 3408153))) (node (node (node (lf 1105927) (lf 3408215) (lf 1105927) (lf 1105927)) (lf 7315234829) (lf 1794255) (lf 136904835915977)) (node (node (lf 113261375774854) (lf 10200834072) (lf 113261375774854) (lf 113261375774854)) (lf 1387141674136125460) (lf 5839167571) (lf 1007699)) (node (node (lf 10268893331) (lf 105564391079976) (lf 10268893331) (lf 10268893331)) (lf 139101174472885) (lf 136903761928345) (lf 208915598770236)) (node (node (lf 1351843) (lf 125357748158536) (lf 1351843) (lf 1351843)) (lf 125907840311429) (lf 1008928926708973774) (lf 3227943))) (node (node (node (lf 13356032135) (lf 3424613) (lf 13356032135) (lf 13356032135)) (lf 4228243471) (lf 13758931085) (lf 876643)) (node (node (lf 12013707411) (lf 138548666662936) (lf 12013707411) (lf 12013707411)) (lf 1482921) (lf 1531270608053633044) (lf 2056403)) (node (node (lf 10805780629) (lf 13087703092) (lf 10805780629) (lf 10805780629)) (lf 69823350956079) (lf 14967070931) (lf 1148555359906676926)) (node (node (lf 125906229469349) (lf 123159664394326) (lf 125906229469349) (lf 125906229469349)) (lf 118211393167559) (lf 1859683) (lf 3178801))) (node (node (node (lf 110511187370119) (lf 3285391) (lf 110511187370119) (lf 110511187370119)) (lf 35737416622097) (lf 16040730831) (lf 15906480301)) (node (node (lf 46732801155093) (lf 16644276252) (lf 46732801155093) (lf 46732801155093)) (lf 4094124059) (lf 1540282755446259734) (lf 17114800375)) (node (node (lf 1279055281468424204) (lf 117660629778496) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 175926223028284) (lf 16980287693) (lf 3547567)) (node (node (lf 15503515783) (lf 15301697636) (lf 15503515783) (lf 15503515783)) (lf 57729796874311) (lf 9003074085041039229092) (lf 3440961))))) (node (node (node (node (node (lf 1106053) (lf 3178821) (lf 1106053) (lf 1106053)) (node (lf 10920688686960707141640) (lf 15435915366) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 12101532530700077023300) (lf 1892455)) (node (node (lf 110511187370117) (lf 3449251) (lf 110511187370117) (lf 110511187370117)) (lf 11215841098488869093392) (lf 16040714383) (lf 1957999)) (node (node (lf 83418980840616371454885892) (lf 12080021539) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16845873339) (lf 119311441649815) (lf 17114783959)) (node (node (lf 10537312397) (lf 15772155968) (lf 10537312397) (lf 10537312397)) (lf 869299194305052832) (lf 1008926177527169180) (lf 3244301))) (node (node (node (lf 4630683653) (lf 3178833) (lf 4630683653) (lf 4630683653)) (lf 1925295) (lf 8560262138234951729288) (lf 1908841)) (node (node (lf 95118293082253) (lf 83572547584016) (lf 95118293082253) (lf 95118293082253)) (lf 1482931) (lf 123709085556937) (lf 16040960233)) (node (node (lf 7822230220957885309074) (lf 15435874339) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 68723839311917) (lf 119311441666201) (lf 16980599003)) (node (node (lf 123708011454621) (lf 1925187) (lf 123708011454621) (lf 123708011454621)) (lf 55531042086981) (lf 69825364418639) (lf 3277083))) (node (node (node (lf 4764917767) (lf 3391835) (lf 4764917767) (lf 4764917767)) (lf 12684992677) (lf 5436448837) (lf 136904835899593)) (node (node (lf 10035389090457605750792) (lf 10201096216) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12148056213) (lf 14430150867) (lf 1666398938913718322)) (node (node (lf 14429642899) (lf 117659019165736) (lf 14429642899) (lf 14429642899)) (lf 139100905971885) (lf 9150593986187708924056) (lf 2089087)) (node (node (lf 29140078370853) (lf 138551887888456) (lf 29140078370853) (lf 29140078370853)) (lf 8412670172895966150788) (lf 23623114846) (lf 3424553))) (node (node (node (lf 40133852209159) (lf 3408231) (lf 40133852209159) (lf 40133852209159)) (lf 12819243183) (lf 5436465223) (lf 2056427)) (node (node (lf 1220629) (lf 98966515908636) (lf 1220629) (lf 1220629)) (lf 2040001) (lf 14564368581) (lf 9224480056518695862450)) (node (node (lf 1269787) (lf 125356405981236) (lf 1269787) (lf 1269787)) (lf 140200686117051) (lf 16980386011) (lf 3195139)) (node (node (lf 6641602578041397330052) (lf 16644751446) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 127007083520135) (lf 59930162520133) (lf 3391797)))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 1204359) (lf 1204359)) (node (lf 10920940892388331913224) (lf 139653412798566) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 12101532530700077023240) (lf 13208337187768711561254)) (node (node (lf 6198790635083801870468) (lf 3391869) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879702673) (lf 53331750412305) (lf 13503584176538449985582)) (node (node (lf 117108525670547) (lf 1335363) (lf 117108525670547) (lf 117108525670547)) (lf 9224227824150620029082) (lf 9076798002144061571222) (lf 2023639)) (node (node (lf 6375563287) (lf 13422362691) (lf 6375563287) (lf 6375563287)) (lf 680003) (lf 53332690034775) (lf 3244303))) (node (node (node (lf 13221568645) (lf 3375445) (lf 13221568645) (lf 13221568645)) (lf 3288703013) (lf 745549) (lf 57731139051561)) (node (node (lf 1171471) (lf 117657408552976) (lf 1171471) (lf 1171471)) (lf 1466515) (lf 123709085556881) (lf 130857723298000)) (node (node (lf 1677910035) (lf 2031651) (lf 1677910035) (lf 1677910035)) (lf 68723570810909) (lf 123709622493337) (lf 16846119099)) (node (node (lf 864779649611399312) (lf 16912449603) (lf 864779649611399312) (lf 864779649611399312)) (lf 117111747322053) (lf 123710025195735) (lf 3490077))) (node (node (node (lf 10134560903) (lf 3440993) (lf 10134560903) (lf 10134560903)) (lf 15906218125) (lf 5167947789) (lf 16712016041)) (node (node (lf 7674638247921714299016) (lf 117657945423896) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1466519) (lf 14430134419) (lf 2007251)) (node (node (lf 13745439023113) (lf 11275165736) (lf 13745439023113) (lf 13745439023113)) (lf 9298023808194401697948) (lf 6376087579) (lf 1720444884831944766)) (node (node (lf 55528894308389) (lf 125358553464916) (lf 55528894308389) (lf 55528894308389)) (lf 56630687899719) (lf 15101321433) (lf 3162411))) (node (node (node (lf 22541666230281) (lf 3539303) (lf 22541666230281) (lf 22541666230281)) (lf 16040452263) (lf 6375989319) (lf 13429720636300764741676)) (node (node (lf 29139004465171) (lf 116558702215196) (lf 29139004465171) (lf 29139004465171)) (lf 12148088985) (lf 9002984002601856041108) (lf 16712114357)) (node (node (lf 10404369013426366930962) (lf 16644472884) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 17114325179) (lf 16980336797) (lf 3293443)) (node (node (lf 56628003282983) (lf 126458870415456) (lf 56628003282983) (lf 56628003282983)) (lf 127008023044231) (lf 13134568226422340206660) (lf 3522869)))) (node (node (node (node (lf 1597587) (lf 3457353) (lf 1597587) (lf 1597587)) (node (lf 8560081976655523119240) (lf 16913358972) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 128107132035271) (lf 128108608413863)) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (lf 12953460905) (lf 53331750363153) (lf 17114718415)) (node (node (lf 117108525703317) (lf 14227767331) (lf 117108525703317) (lf 117108525703317)) (lf 68723839311931) (lf 123709622509781) (lf 1121531563521933528)) (node (node (lf 1288081172219478030) (lf 14362001475) (lf 1288081172219478030) (lf 1288081172219478030)) (lf 1728707) (lf 69825498701911) (lf 3277077))) (node (node (node (lf 13221666949) (lf 3490133) (lf 13221666949) (lf 13221666949)) (lf 3020201997) (lf 1679555) (lf 16712016103)) (node (node (lf 9961593105863934074886) (lf 138548129792016) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 33538661720085) (lf 14027399313) (lf 130857454665904)) (node (node (lf 47830433718279) (lf 17046683683) (lf 47830433718279) (lf 47830433718279)) (lf 103916399665309) (lf 136904298930377) (lf 1711436586065690684)) (node (node (lf 319523) (lf 116561655005256) (lf 319523) (lf 319523)) (lf 117111478853765) (lf 140202833862863) (lf 3522847))) (node (node (node (lf 13355835527) (lf 3539297) (lf 13355835527) (lf 13355835527)) (lf 7449485359) (lf 15906513101) (lf 1925227)) (node (node (lf 1543675923) (lf 10201423896) (lf 1543675923) (lf 1543675923)) (lf 12819161239) (lf 186922681647172) (lf 2023635)) (node (node (lf 1261021641035644936) (lf 139649252048936) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4362592315) (lf 1794259) (lf 1148555360443678942)) (node (node (lf 88255274414894044026257412) (lf 16644735060) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 56630687883271) (lf 15101272225) (lf 3309867))) (node (node (node (lf 79791760533807327459983364) (lf 3342701) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1450033) (lf 7449731087) (lf 15906676909)) (node (node (lf 46731190542357) (lf 126454307012636) (lf 46731190542357) (lf 46731190542357)) (lf 1116998272785121432) (lf 1540282755446358086) (lf 16443547861)) (node (node (lf 1286173) (lf 13087801408) (lf 1286173) (lf 1286173)) (lf 35738356260913) (lf 16980385997) (lf 3449251)) (node (node (lf 15503532199) (lf 138553498501216) (lf 15503532199) (lf 15503532199)) (lf 1646665) (lf 130307497681061) (lf 3350935)))) (node (node (node (node (lf 1409359877) (lf 3195211) (lf 1409359877) (lf 1409359877)) (node (lf 1532077) (lf 17047683198) (lf 1532077) (lf 1532077)) (lf 128107668906121) (lf 9076870068535266394278)) (node (node (lf 9887797121270329483268) (lf 3408255) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1466419) (lf 14027448521) (lf 140203773452463)) (node (node (lf 117108525670533) (lf 15033172003) (lf 117108525670533) (lf 117108525670533)) (lf 35738221977645) (lf 123709622509769) (lf 8389615675)) (node (node (lf 88521223381137) (lf 15301640259) (lf 88521223381137) (lf 88521223381137)) (lf 55530505183301) (lf 8523620447) (lf 3424537))) (node (node (node (lf 1543577607) (lf 3424599) (lf 1543577607) (lf 1543577607)) (lf 11879686309) (lf 1925327) (lf 136904835915945)) (node (node (lf 1187857) (lf 10939990040) (lf 1187857) (lf 1187857)) (lf 1387137825643986964) (lf 6107603027) (lf 1007667)) (node (node (lf 118207768879251) (lf 11274838056) (lf 118207768879251) (lf 118207768879251)) (lf 106115557073053) (lf 8265118743802991411352) (lf 16980598973)) (node (node (lf 1368227) (lf 126457259802696) (lf 1368227) (lf 1368227)) (lf 125908377182341) (lf 1144037465621479630) (lf 3309863))) (node (node (node (lf 7305658333200028598407) (lf 3457381) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449600047) (lf 1941709) (lf 1007723)) (node (node (lf 10403111059) (lf 139648178307096) (lf 10403111059) (lf 10403111059)) (lf 1482905) (lf 1531270608053633044) (lf 2056371)) (node (node (lf 10805780617) (lf 109963242962996) (lf 10805780617) (lf 10805780617)) (lf 8523358271) (lf 16846151899) (lf 1148553160883421374)) (node (node (lf 125905424130181) (lf 125358687682646) (lf 125905424130181) (lf 125905424130181)) (lf 127007486189767) (lf 6913040483) (lf 3211569))) (node (node (node (lf 110512261111943) (lf 3342703) (lf 110512261111943) (lf 110512261111943)) (lf 35737416605737) (lf 14966972615) (lf 139104127590605)) (node (node (lf 29139004465157) (lf 138548935098396) (lf 29139004465157) (lf 29139004465157)) (lf 4228341811) (lf 12617996332616565440534) (lf 16712130791)) (node (node (lf 1279055281468375052) (lf 123158187999296) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 1441187619047702576) (lf 14295867549) (lf 3358983)) (node (node (lf 8486285992611741450374) (lf 15772450916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 44535120453641) (lf 8707908163813707907236) (lf 3473729))))) (node (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 10920940892388331929636) (lf 15772467302) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 12101424440460528091144) (lf 61029942616103)) (node (node (lf 110512261111941) (lf 3187075) (lf 110512261111941) (lf 110512261111941)) (lf 11215908654132681342992) (lf 1712209) (lf 69826438291535)) (node (node (lf 86321931657363) (lf 12080930868) (lf 86321931657363) (lf 86321931657363)) (lf 16845889723) (lf 122609976533143) (lf 2089207)) (node (node (lf 6936696433977169445004) (lf 16644571200) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1597507) (lf 1135030266031079580) (lf 3293453))) (node (node (node (lf 9463472261) (lf 3244369) (lf 9463472261) (lf 9463472261)) (lf 1532067) (lf 8560262142083443769480) (lf 57731273498697)) (node (node (lf 112710479126669) (lf 92368640737296) (lf 112710479126669) (lf 112710479126669)) (lf 12550840499) (lf 14027432137) (lf 16040960209)) (node (node (lf 7822230220957683957892) (lf 15436374118) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 68723839311901) (lf 136903762043033) (lf 16980598971)) (node (node (lf 123705863905425) (lf 1597547) (lf 123705863905425) (lf 123705863905425)) (lf 55531042021381) (lf 6376054863) (lf 3375389))) (node (node (node (lf 4765048839) (lf 3318163) (lf 4765048839) (lf 4765048839)) (lf 15906218149) (lf 7315529805) (lf 136904835899561)) (node (node (lf 97317584773257) (lf 13087473688) (lf 97317584773257) (lf 97317584773257)) (lf 9002857884217955877012) (lf 14698586323) (lf 2023669)) (node (node (lf 14429642887) (lf 123156577386536) (lf 14429642887) (lf 14429642887)) (lf 139100905971869) (lf 1794139) (lf 69826438225983)) (node (node (lf 24741763391493) (lf 139651399532616) (lf 24741763391493) (lf 24741763391493)) (lf 1630279) (lf 193520556818512) (lf 3457321))) (node (node (node (lf 40134925950983) (lf 3424615) (lf 40134925950983) (lf 40134925950983)) (lf 11879702671) (lf 6376005711) (lf 1941613)) (node (node (lf 15944596496403) (lf 105563585773596) (lf 15944596496403) (lf 15944596496403)) (lf 1384601) (lf 14564368533) (lf 16980582645)) (node (node (lf 1946378259) (lf 126455917625396) (lf 1946378259) (lf 1946378259)) (lf 12953575599) (lf 15101288605) (lf 3227907)) (node (node (lf 8412526037914533249156) (lf 138552827412566) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 127008023109831) (lf 59930430971941) (lf 3424565)))) (node (node (node (node (lf 1335431) (lf 3375433) (lf 1335431) (lf 1335431)) (node (lf 11879653543) (lf 2031723) (lf 11879653543) (lf 11879653543)) (lf 12101532530700077006856) (lf 128108608643271)) (node (node (lf 7379454317793297612932) (lf 3416479) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11879686313) (lf 53331750395977) (lf 17114718439)) (node (node (lf 117110136283283) (lf 1597603) (lf 117110136283283) (lf 117110136283283)) (lf 1548349) (lf 9076770979996205891734) (lf 16712130793)) (node (node (lf 6375858203) (lf 13423370312) (lf 6375858203) (lf 6375858203)) (lf 811075) (lf 69825498701915) (lf 3408145))) (node (node (node (lf 10000375941) (lf 3391829) (lf 10000375941) (lf 10000375941)) (lf 4094042157) (lf 745551) (lf 15638257893)) (node (node (lf 1140973575) (lf 123154966773776) (lf 1140973575) (lf 1140973575)) (lf 1482805) (lf 14027432081) (lf 130857723297968)) (node (node (lf 47830433718291) (lf 2031779) (lf 47830433718291) (lf 47830433718291)) (lf 95509714816837451367415836) (lf 136903762026697) (lf 9372081034554964132026)) (node (node (lf 1008911880453062808) (lf 16913031292) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 125907840344261) (lf 140202833862875) (lf 3522845))) (node (node (node (lf 11208302727) (lf 3473761) (lf 11208302727) (lf 11208302727)) (lf 8707709976289488437388) (lf 7315496973) (lf 15638012073)) (node (node (lf 7674638256168252850316) (lf 123155503644696) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1564839) (lf 14698569875) (lf 2007219)) (node (node (lf 1261021641035644936) (lf 15771959336) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 9298023808194401632412) (lf 6107586587) (lf 14093884496544365527102)) (node (node (lf 55528088969221) (lf 126458065109076) (lf 55528088969221) (lf 55528088969221)) (lf 47833655336967) (lf 15101321377) (lf 3195179))) (node (node (node (lf 40133852274697) (lf 3178861) (lf 40133852274697) (lf 40133852274697)) (lf 16040583343) (lf 7449731143) (lf 13429788191944845393964)) (node (node (lf 46732801122323) (lf 117658213859356) (lf 46732801122323) (lf 46732801122323)) (lf 16711590041) (lf 1761367) (lf 16980549861)) (node (node (lf 120407060603027) (lf 138550545711156) (lf 120407060603027) (lf 120407060603027)) (lf 17114325167) (lf 15101239501) (lf 3326211)) (node (node (lf 56627600613383) (lf 15033262176) (lf 56627600613383) (lf 56627600613383)) (lf 7896134315035445444742) (lf 13134568226422340206628) (lf 3359035)))) (node (node (node (node (lf 873787397950718084) (lf 3490121) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 385069) (lf 17046683755) (lf 385069) (lf 385069)) (lf 114912455614601) (lf 127008828350631)) (node (node (lf 15944059559941) (lf 3539325) (lf 15944059559941) (lf 15944059559941)) (lf 11879653521) (lf 12396576851988690042896) (lf 17114718383)) (node (node (lf 99516071190661) (lf 14228414548) (lf 99516071190661) (lf 99516071190661)) (lf 33539064504349) (lf 119311441764553) (lf 2056315)) (node (node (lf 1288081174635429910) (lf 14362894422) (lf 1288081174635429910) (lf 1288081174635429910)) (lf 1859779) (lf 6510338135) (lf 3293461))) (node (node (node (lf 13221798021) (lf 3539285) (lf 13221798021) (lf 13221798021)) (lf 7315234853) (lf 1794253) (lf 15638257865)) (node (node (lf 96216999387271) (lf 139647641436176) (lf 96216999387271) (lf 96216999387271)) (lf 11363464594523139899412) (lf 15101206673) (lf 129757943038128)) (node (node (lf 5838659603) (lf 17046986878) (lf 5838659603) (lf 5838659603)) (lf 139100906021045) (lf 123709622395033) (lf 208915598884924)) (node (node (lf 417827) (lf 117661166649416) (lf 417827) (lf 417827)) (lf 125907571875973) (lf 140202699612375) (lf 3227941))) (node (node (node (lf 11208417415) (lf 3375461) (lf 11208417415) (lf 11208417415)) (lf 4228243495) (lf 1679557) (lf 893035)) (node (node (lf 5570224147) (lf 15771828248) (lf 5570224147) (lf 5570224147)) (lf 1107989973884518550) (lf 1531270608053633044) (lf 2023603)) (node (node (lf 153933305790472) (lf 105565196386356) (lf 153933305790472) (lf 153933305790472)) (lf 69823350956091) (lf 2056411) (lf 1148555360443678910)) (node (node (lf 95119098552453) (lf 138552693194836) (lf 95119098552453) (lf 95119098552453)) (lf 98531217785703672605851654) (lf 15101206689) (lf 3326251))) (node (node (node (lf 84122371432583) (lf 3211631) (lf 84122371432583) (lf 84122371432583)) (lf 35737416622121) (lf 14027448519) (lf 16980484301)) (node (node (lf 29138736029701) (lf 10469859356) (lf 29138736029701) (lf 29138736029701)) (lf 1531963) (lf 1540282755446358038) (lf 16443547829)) (node (node (lf 33537051025429) (lf 109964048269376) (lf 33537051025429) (lf 33537051025429)) (lf 1441187619047702576) (lf 15101173917) (lf 3482023)) (node (node (lf 11745419399) (lf 139653010145376) (lf 11745419399) (lf 11745419399)) (lf 44535120453701) (lf 128108474179749) (lf 3375425)))) (node (node (node (node (lf 2483101701) (lf 3244363) (lf 2483101701) (lf 2483101701)) (node (lf 1925293) (lf 139654889193596) (lf 1925293) (lf 1925293)) (lf 8560262142083443769540) (lf 9076843046387410583718)) (node (node (lf 9887797121271134789636) (lf 3441023) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3959857203) (lf 15101206735) (lf 131407143362735)) (node (node (lf 117110136348821) (lf 15033720928) (lf 117110136348821) (lf 117110136348821)) (lf 35738221977629) (lf 136904298930391) (lf 8523833435)) (node (node (lf 123705863938201) (lf 15302418532) (lf 123705863938201) (lf 123705863938201)) (lf 55531042054213) (lf 69825364451415) (lf 3473689))) (node (node (node (lf 4764803079) (lf 3473751) (lf 4764803079) (lf 4764803079)) (lf 12685025453) (lf 1794243) (lf 16712016101)) (node (node (lf 44533509398541) (lf 92369177608216) (lf 44533509398541) (lf 44533509398541)) (lf 11363464594523139899412) (lf 5704933395) (lf 811091)) (node (node (lf 10268893319) (lf 13087604776) (lf 10268893319) (lf 10268893319)) (lf 139101174472877) (lf 9150593986187843240088) (lf 16980549869)) (node (node (lf 1466531) (lf 13422649416) (lf 1466531) (lf 1466531)) (lf 7822338331541218279556) (lf 1843297) (lf 3326247))) (node (node (node (lf 1122313) (lf 3506533) (lf 1122313) (lf 1122313)) (lf 7449468943) (lf 1679501) (lf 1941739)) (node (node (lf 12013723795) (lf 10469269532) (lf 12013723795) (lf 12013723795)) (lf 2039989) (lf 186922681532436) (lf 1859795)) (node (node (lf 14563942553) (lf 116560312827956) (lf 14563942553) (lf 14563942553)) (lf 8523341883) (lf 14967070875) (lf 9408965512754617893054)) (node (node (lf 125906229502117) (lf 126458199326806) (lf 125906229502117) (lf 125906229502117)) (lf 113812943986823) (lf 15504023779) (lf 3227955))) (node (node (node (lf 84122371432581) (lf 3482023) (lf 84122371432581) (lf 84122371432581)) (lf 26941055115281) (lf 16040714439) (lf 139104127590573)) (node (node (lf 46731190509573) (lf 139648446742556) (lf 46731190509573) (lf 46731190509573)) (lf 4228341787) (lf 119311441748167) (lf 16712130775)) (node (node (lf 103914654638235) (lf 125357211287616) (lf 103914654638235) (lf 103914654638235)) (lf 175926223028272) (lf 16980287645) (lf 3383707)) (node (node (lf 1384489) (lf 16644866148) (lf 1384489) (lf 1384489)) (lf 57729259986953) (lf 9003056068993060733092) (lf 3506497))))) (node (node (node (node (node (lf 1335429) (lf 3293509) (lf 1335429) (lf 1335429)) (node (lf 10920940888539839889416) (lf 16644882534) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 99135754491495030974873608) (lf 13208364209916567371846)) (node (node (lf 110511187435657) (lf 3219847) (lf 110511187435657) (lf 110511187435657)) (lf 11879702697) (lf 53331750412361) (lf 69826438291503)) (node (node (lf 99516071190675) (lf 12885426211) (lf 99516071190675) (lf 99516071190675)) (lf 12550824091) (lf 9076798002144061571270) (lf 16577781975)) (node (node (lf 1812127759) (lf 138551351017536) (lf 1812127759) (lf 1812127759)) (lf 565315) (lf 1135026967093543068) (lf 3326221))) (node (node (node (lf 10000343173) (lf 3293521) (lf 10000343173) (lf 10000343173)) (lf 1053944579064430754) (lf 8560262142083443753096) (lf 57731273498665)) (node (node (lf 918828892453732493) (lf 98965710602256) (lf 918828892453732493) (lf 918828892453732493)) (lf 12148170899) (lf 114912724066449) (lf 16040927441)) (node (node (lf 7822230220957885309060) (lf 1335403) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 33538661785629) (lf 123709622493385) (lf 17114816731)) (node (node (lf 123708011454617) (lf 2031683) (lf 123708011454617) (lf 123708011454617)) (lf 97926090784102505085681668) (lf 8523604055) (lf 3391773))) (node (node (node (lf 79187223900077411688054791) (lf 3375457) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 12684992653) (lf 5436448781) (lf 128108474212521)) (node (node (lf 6493974569610265067656) (lf 109961363914776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1564851) (lf 14295916691) (lf 2056437)) (node (node (lf 963853893275631750) (lf 125355600674856) (lf 963853893275631750) (lf 963853893275631750)) (lf 139100905906333) (lf 6376087635) (lf 1720444884832075870)) (node (node (lf 55528357437477) (lf 117661971955796) (lf 55528357437477) (lf 55528357437477)) (lf 47834058006599) (lf 193520556818512) (lf 3506473))) (node (node (node (lf 22541666164741) (lf 3457383) (lf 22541666164741) (lf 22541666164741)) (lf 16040468655) (lf 7449747535) (lf 68726792429645)) (node (node (lf 29138736029715) (lf 13087506460) (lf 29138736029715) (lf 29138736029715)) (lf 2039977) (lf 16443416773) (lf 16712114405)) (node (node (lf 3959660571) (lf 12080472116) (lf 3959660571) (lf 3959660571)) (lf 17114341567) (lf 16980336853) (lf 3252619)) (node (node (lf 1368103) (lf 139652339056726) (lf 1368103) (lf 1368103)) (lf 118211393151111) (lf 57731139018789) (lf 3473717)))) (node (node (node (node (lf 1597575) (lf 3408201) (lf 1597575) (lf 1597575)) (node (lf 97318121808009) (lf 2031851) (lf 97318121808009) (lf 97318121808009)) (lf 110514274869385) (lf 128108608643239)) (node (node (lf 7379454317793767399558) (lf 3441021) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 12953460909) (lf 44535388905489) (lf 16040911055)) (node (node (lf 86321931657349) (lf 13422362659) (lf 86321931657349) (lf 86321931657349)) (lf 35738222026805) (lf 9076798002144061472918) (lf 16712114409)) (node (node (lf 6375858199) (lf 14227767363) (lf 6375858199) (lf 6375858199)) (lf 1614019) (lf 6510338139) (lf 3457297))) (node (node (node (lf 13221601413) (lf 3424597) (lf 13221601413) (lf 13221601413)) (lf 3288702989) (lf 12175328519692063703106) (lf 136904835916005)) (node (node (lf 3154255887) (lf 15771762704) (lf 3154255887) (lf 3154255887)) (lf 33538661834773) (lf 15101206729) (lf 1071986469257216176)) (node (node (lf 1677910023) (lf 16912449571) (lf 1677910023) (lf 1677910023)) (lf 106115557187741) (lf 119311307448473) (lf 2072701)) (node (node (lf 1008911880453062800) (lf 17046683715) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 112713432342661) (lf 123710025162959) (lf 3359007))) (node (node (node (lf 13355786375) (lf 3490145) (lf 13355786375) (lf 13355786375)) (lf 3288719399) (lf 14027432133) (lf 136904835670185)) (node (node (lf 7674638256168252850312) (lf 125354526933016) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1564823) (lf 8043744303020015894674) (lf 2056439)) (node (node (lf 1261021641035644936) (lf 16644374568) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 9298023808193998979228) (lf 12765696389844703002650) (lf 1720444884026638398)) (node (node (lf 55528894341157) (lf 14227955796) (lf 55528894341157) (lf 55528894341157)) (lf 56629748359175) (lf 123710025179345) (lf 3244331))) (node (node (node (lf 40134926016521) (lf 3244397) (lf 40134926016521) (lf 40134926016521)) (lf 16040452239) (lf 5302181903) (lf 16980484325)) (node (node (lf 15944596496389) (lf 123155772080156) (lf 15944596496389) (lf 15944596496389)) (lf 16711688345) (lf 52232641470535) (lf 16980549845)) (node (node (lf 120409073885339) (lf 139650057355316) (lf 120409073885339) (lf 120409073885339)) (lf 1144019871287689390) (lf 16980386005) (lf 3350935)) (node (node (lf 10846892702916925472774) (lf 15772418144) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 8486430125394151096454) (lf 13134550210374361710628) (lf 3391803)))) (node (node (node (node (lf 1089541) (lf 3539273) (lf 1089541) (lf 1089541)) (node (lf 10994736881380318609442) (lf 17047576702) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 119311039013061) (lf 131407143297191)) (node (node (lf 24740957921293) (lf 3359103) (lf 24740957921293) (lf 24740957921293)) (lf 12953460881) (lf 12396644407632502292496) (lf 16040714415)) (node (node (lf 117108257235077) (lf 14362001443) (lf 117108257235077) (lf 117108257235077)) (lf 68723570860085) (lf 136903762043093) (lf 8523849851)) (node (node (lf 1288081174635429902) (lf 15033172035) (lf 1288081174635429902) (lf 1288081174635429902)) (lf 1613893) (lf 69825498701903) (lf 3375385))) (node (node (node (lf 7231862348606289805445) (lf 3359063) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315365933) (lf 1695939) (lf 15638257833)) (node (node (lf 113811198713999) (lf 85772107743256) (lf 113811198713999) (lf 113811198713999)) (lf 1387141674136125476) (lf 1728595) (lf 1007715)) (node (node (lf 5838659591) (lf 98967321215016) (lf 5838659591) (lf 5838659591)) (lf 139100906021021) (lf 136904298930329) (lf 1711436586065690684)) (node (node (lf 811043) (lf 123158724870216) (lf 811043) (lf 811043)) (lf 125908377247941) (lf 140202699579599) (lf 3211559))) (node (node (node (lf 13355901063) (lf 3391845) (lf 13355901063) (lf 13355901063)) (lf 7449468967) (lf 15906480325) (lf 909419)) (node (node (lf 10134659219) (lf 16644243480) (lf 10134659219) (lf 10134659219)) (lf 1581237) (lf 186922681647124) (lf 2056419)) (node (node (lf 153933305774088) (lf 12080144436) (lf 153933305774088) (lf 153933305774088)) (lf 4362592303) (lf 1794203) (lf 1148555360443547838)) (node (node (lf 125905692598437) (lf 139652204838996) (lf 125905692598437) (lf 125905692598437)) (lf 98531217821735768159698950) (lf 1013431976446263456) (lf 3440943))) (node (node (node (lf 110510650499207) (lf 3244399) (lf 110510650499207) (lf 110510650499207)) (lf 26941189333009) (lf 14966989007) (lf 16980484269)) (node (node (lf 46730922074117) (lf 15771861020) (lf 46730922074117) (lf 46730922074117)) (lf 4228358203) (lf 1540278906820018198) (lf 16443416757)) (node (node (lf 1279055281468424212) (lf 116561118134336) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 1441187619047702576) (lf 16980385949) (lf 3514795)) (node (node (lf 15503581351) (lf 126459138850916) (lf 15503581351) (lf 15503581351)) (lf 40136939708425) (lf 9003074085041039229124) (lf 3408193)))) (node (node (node (node (lf 4630585349) (lf 3293515) (lf 4630585349) (lf 4630585349)) (lf 1433763) (lf 7969930299079227113608) (lf 9076870068535266164902)) (node (node (lf 86321394720901) (lf 3506559) (lf 86321394720901) (lf 86321394720901)) (lf 3557187603) (lf 123709085573265) (lf 140203773255855)) (node (node (lf 117110136283269) (lf 15301640227) (lf 117110136283269) (lf 117110136283269)) (lf 68723839311925) (lf 123709622509721) (lf 8523833403)) (node (node (lf 106113677893777) (lf 15435874371) (lf 106113677893777) (lf 106113677893777)) (lf 46734143692805) (lf 6376087639) (lf 3490073))) (node (node (node (lf 1543626759) (lf 3539287) (lf 1543626759) (lf 1543626759)) (lf 11879686285) (lf 1053962173398220994) (lf 15638241481)) (node (node (lf 44533509398537) (lf 98966247473176) (lf 44533509398537) (lf 44533509398537)) (lf 1387141674136010772) (lf 6107619411) (lf 811059)) (node (node (lf 118207768879239) (lf 109962437656616) (lf 118207768879239) (lf 118207768879239)) (lf 139101174472861) (lf 9150562459341049888920) (lf 16980484285)) (node (node (lf 1859747) (lf 15772221512) (lf 1859747) (lf 1859747)) (lf 8412634141899923931268) (lf 193520556818512) (lf 3375401))) (node (node (node (lf 22541129293831) (lf 3539301) (lf 22541129293831) (lf 22541129293831)) (lf 91277957943850287122137102) (lf 15906480269) (lf 1958123)) (node (node (lf 14161240211) (lf 10940022812) (lf 14161240211) (lf 14161240211)) (lf 1581225) (lf 14564368595) (lf 1859763)) (node (node (lf 14563877001) (lf 117659824472116) (lf 14563877001) (lf 14563877001)) (lf 8523341871) (lf 14698569883) (lf 3162371)) (node (node (lf 125905692565637) (lf 14362173526) (lf 125905692565637) (lf 125905692565637)) (lf 127008023060679) (lf 8634112179769926238370) (lf 3277107))) (node (node (node (lf 92918464454789) (lf 3391859) (lf 92918464454789) (lf 92918464454789)) (lf 35737416605713) (lf 13893165199) (lf 130307497500845)) (node (node (lf 46732801187861) (lf 11274616867) (lf 46732801187861) (lf 46732801187861)) (lf 94905178124558541550665754) (lf 122610110881991) (lf 2040055)) (node (node (lf 103914386186381) (lf 126456722931776) (lf 103914386186381) (lf 103914386186381)) (lf 175926223011888) (lf 16980222109) (lf 3178761)) (node (node (lf 22542605918217) (lf 138553766936676) (lf 22542605918217) (lf 22542605918217)) (lf 57729796874309) (lf 9003074083391570215076) (lf 3522881))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13ca50fc3cb09e5 0x23e2510c3d10b22 0x220c4254a238afa 0x289e2e18a258f36) (w 0x13d2514c7170e95 0x1ae42694a2b8972 0xda41134a2d8e62 0x1ae43a5436386c6)) (q (w 0x28c64468856945f 0x1e5c3be883709f1 0x28d62ca8a3382aa 0xae251bc59509f1) (w 0x16dc2834a3981f2 0x226441b4a3b8e06 0x222a51fc80d147b 0x290e4248a41911a))) (q (q (w 0x291e2e18a458e62 0x1b243004a498cce 0x1b7c30d45fb8bf6 0x1b643a946018daa) (w 0x28f43cb46d58da6 0x13d2526c4f51497 0x12e426b4a4f8d82 0x294e381850a94a3)) (q (w 0x222452ac899112d 0x1c5c2d387350e96 0x1424369850e94af 0x143e2d783d90a13) (w 0x13aa52cc0f30299 0x297608f8a5b8766 0xc7452fc0f10571 0x4c451b4a618d82)))) (q (q (q (w 0x25b43378962946f 0x1bac3788a1894c7 0x299e2ed860694cb 0x25ac4ad852d12b9) (w 0x25d4296897694d3 0x14e44d94a6b930a 0x14bc4e94a6d8a62 0x2322536ca6d1382)) (q (w 0x29b446b88c70a5a 0x14e429b89b694db 0x27c429a89c094df 0x14cc4664a6f94de) (w 0x29c653788d7118e 0x20aa3d3c88d0f4d 0x29d641b8a739132 0x29de25c84f309aa))) (q (q (w 0x5ec3f288830f51 0x22343fb42b5856a 0x29ee443881a94f3 0x225c53ec899108d) (w 0x1c4a540c5c714ff 0xbb44a74a838dd2 0x220c3f242eb85d6 0x219c43e883c85db)) (q (w 0x2a1e3468754950b 0x20b2544c6bd0bdd 0x2a364248a8b911a 0x135625c85c109aa) (w 0xec4547c66f0bed 0x29f653e88369523 0x1ff4549c851109d 0x2a5e53c87e2952b))))) (q (q (q (q (w 0x143254cc8490b89 0x220c4174a9b87be 0x5ec26d87a9153b 0x2a8635c8746953f) (w 0xbac49b82f112d5 0x2a8e390874085d7 0x1fd2552c3e10a11 0x22644444aa79132)) (q (w 0x1fe417682be9553 0x14e44b54aab86ea 0x1bf44f34aad92b6 0x46449b4aaf8df2) (w 0x1b944b64ab19282 0x1b6c3a04ab38dd6 0x1ddc3d54ab58d9a 0x1b9437789d28f57))) (q (q (w 0x1f4c422881e956f 0x89a55cc217085e 0x2af632f8abb8d2a 0x2afe37886e512d5) (w 0x1f52560c3e10029 0x17ba3eac2170ede 0xd441be4ac38d7e 0x2b1e54a837c958b)) (q (w 0x8ec1134ac98b8e 0x2b3644687e29597 0x26a649689a90029 0x2b3e41988510fd1) (w 0x2b4e26c8ad18576 0x2b56291853913c5 0x2b544e085251369 0x216c43e883095ab)))) (q (q (q (w 0x2b662f784d915af 0x187a56dca8d0b91 0xdac1134add8e12 0x2b86553889695bf) (w 0x2a5c1bf4ae386fa 0x2b9e36084da95cb 0x2b6c26e42bd857a 0x2ba6428883295b7)) (q (w 0x2a92560c3911581 0x22644304aa58b56 0x2bb638e874a95d7 0x10fa577c66f0d55) (w 0x1f4c10b4af18ad6 0x2bce23e86a08fa7 0x11ec2a88455087d 0x4e400a4af58bae))) (q (q (w 0x223a57bc9b1027a 0x220c4474af985da 0x2bf657c873495f7 0x15543714aff857e) (w 0x2c0e139837e9603 0x1214582c05d084d 0x2c2633286ae960f 0x22fa585c5f91395)) (q (w 0x2322586c2e905ba 0x7cc45e4b0f85d2 0x29e653c888a9623 0x22343e04b1386f2) (w 0x1fe258bc7e3162b 0x17f258cc7c31106 0x1cac3714b1b8762 0x2c7e2528426963b)))))) (q (q (q (q (q (w 0x14b43894b218756 0xae2592c6e91647 0x1bec5924b278d82 0x1bec5414b298c26) (w 0x164c2e14b2b8c26 0x10bc53d8874965b 0x1bec3894a7b8d12 0x20ee441883a965f)) (q (w 0xd6c1be4b31913a 0x2cd61ad8a2e9667 0x1df441b889709e6 0x1acc1398b330fea) (w 0x220c4084b378b26 0x102c59cc84b1023 0x1d6a59ec5c71677 0x2cdc46d8b3f859a))) (q (q (w 0x1c843a94b378df6 0x2d0e17188c09683 0x22043b24b37966e 0x2d1e00087cf168b) (w 0x1f0a5a4c343044d 0xcd45a44b4b9106 0x45a2881c866b 0x29142df4b45885e)) (q (w 0x1dc44458734948b 0x2d3652187349693 0x2cda5a7c6b70bd9 0x232c1f6847508f6) (w 0xe445948b2b0a2e 0x185c3098059078a 0x2cae2c984f29653 0x2cde416888d101d)))) (q (q (q (w 0xcde19b8347044d 0x17ba578c57f15e1 0x29fc3a54b518396 0xd6c2cd85c716a7) (w 0x1db63b7876c96ab 0x20623b7c2a701c1 0x1e062178781110a 0x215c26986bd0bd5)) (q (w 0x1b8a5abc771105a 0x72c1024b598552 0x2d7642385c296b7 0x13cc5afc8370efa) (w 0x2d8e07f84d696c3 0x1aaa5b2c8d515e1 0x1c5c3988b678cca 0xf6c2088b6511b2))) (q (q (w 0x1bec1c887130a76 0x13b430b86130b7a 0x20ac5b188b71112 0x164c27988370efa) (w 0x2ca446484b9078a 0xabc2f186c296cb 0x1cd439884d709a6 0x1b9c46c88cf0e2e)) (q (w 0x22244158b650dca 0x1dc443f88370efa 0xf142c984f31072 0x2c3459488c90972) (w 0x2d9633286ac8bc7 0xc7446c8af1116d 0x1cd25b4c8d5063e 0x290c2e44b6b8e2e))))) (q (q (q (q (w 0x10fc39188d90e62 0x1ab424284530cca 0x2db638a88d50d66 0x1ccc113872511b1) (w 0x121435586650482 0x1ddc445884f0b92 0xdfc3fb87fd0ee2 0x235430b8b6d04e6)) (q (w 0x7dc17188c116d2 0xe440dd83e5161a 0x13f416486e30e2a 0x232c30986fb0e26) (w 0x2da646d86150bc6 0x1f9415b81cb1621 0xc7c39a888f0ee6 0x20bc26986c10e2e))) (q (q (w 0xc7c39a888f0ee6 0x18ac2f74b118e2e 0x2c445a14b6d8396 0x232c1ef88c7073a) (w 0x22fc37388cf0bc6 0x2da437288d90dd6 0x178e59488c911b6 0x1d52588c48516cd)) (q (w 0x2dbe3638b69859a 0x2dbc38984ff167d 0x2dc625c88cb16df 0x13ca5b9c4110d65) (w 0x1cd4444877d106e 0x162427f87151196 0xc7c166875b0eaa 0xb8c58688c1078a)))) (q (q (q (w 0x2ca446485e316e2 0x184c37d87130c2e 0x2dc654a83789653 0x230418f8b758b86) (w 0x22fc2c4835106ce 0x1b1c37587530eaa 0x178c30b86fb1652 0x2da63908b689653)) (q (w 0x178c5b48b2911b1 0x17da2f1c6170df6 0x2c4c39a4b298ce2 0x2a5e54b837896d3) (w 0x19e421f4b778572 0xe4435986ad08ea 0x2dee33c86aa96f3 0x2dea5a6cb4d0b85))) (q (q (w 0x89c27f853b0822 0x1c9c394843f0e26 0x1d5423d86630d8e 0x16f41c882cd0eb6) (w 0x1aaa5bec4d10376 0x28da5bfc6b30482 0x7dc5be4b8196be 0x2df630b86130df6)) (q (w 0x14b41f6847b167d 0xe444e386e90e26 0x1b1c3894b3f80b2 0x13fe3ad875509fe) (w 0x1c4a59fcb6f167d 0x16e25b7c6e90a2e 0x1d6c3aa847b0e4e 0x1aac5bf86809707))))))) (q (q (q (q (q (q (w 0x2e1e2088b7e970b 0x1bec27682cd1705 0x89a5c1c6170b7a 0x2e0c59f4b898e52) (w 0x185c30986fb16fa 0x2df653c8732967f 0x2e2e18f8b8386fe 0xb8c16e897912be)) (q (w 0x1acc35582730cca 0x2e361f684750e2e 0xe444f389c70a5a 0x1bec389861700b2) (w 0x11d43594b8f8c26 0xe445b983ed1723 0x28d60988a349727 0x29ac49c8b9580e2))) (q (q (w 0x2e6638983c5172f 0x1aac13986651705 0x184c23a86b31707 0x2e0c5b94b9b8c2e) (w 0xc7c5cd83ed0822 0x184c02c839114d2 0x2e5449b4b838c2e 0x2d9e5b38b8a9737)) (q (w 0x2e6c5b382730d65 0x2e0c1f983ed08ea 0xe4438b82dd1732 0x2e3c1718059078a) (w 0x184c30b86fb0e26 0x1f1c428881496cf 0x14b45ca89c49707 0xf145b3895313ae)))) (q (q (q (w 0x2e3c30986fb0e26 0x2d9c1068b9296cf 0x1bec389861700b2 0x12145aa4b678c26) (w 0x2c2a5c7c6b316ab 0x1f8c15b81c10396 0xdfc33287f70ee2 0x10fa585c31f1716)) (q (w 0x1acc35684530aaa 0x2c2e4e88b0b04e6 0x55c3d0c7790f41 0x2e3e38b8b8e9733) (w 0x1f0c0ab82b10405 0xdfc3fc87730f36 0xc7c5858b8f04e6 0xb2416e86e312ba))) (q (q (w 0x184c0f386fb0722 0x1c438b86150c2e 0xac64d981f31282 0xac43e1c2e312ed) (w 0xf945b784fd13ae 0x1bec3898b6707be 0x142c4e342b18c26 0x213c2e385890b26)) (q (w 0x1ff43558777090a 0x9cc5c5837f0cca 0x25dc18f82d1171e 0x25744eb871705c6) (w 0x1b2c37586e90e22 0x185c30986fb0562 0x552158cb3f0bc6 0xe742694b0b8252))))) (q (q (q (q (w 0x2e3e07988e296cf 0x137454eca9d111d 0x17f433283970e62 0x1ae426b4b9b8bf2) (w 0x223c4198735173b 0x1f943f487730eee 0x1d9c3b280008fcb 0x1d9e3738b9a8ecb)) (q (w 0x1aec0e081cb1402 0xc7c3f282b9057e 0x1dcc41784d6973f 0x1cd415c888f0d82) (w 0x1b9c2fb47738fca 0x2e8e3cc81569743 0xb8c4c44ba58ee2 0x184c4a98b9f174f))) (q (q (w 0x3e459f81f30c2a 0x25e25cfc2b10bc6 0x29d45954ba985c6 0x2ea25d5c4b909ae) (w 0xc7c1e28bab07be 0x2e325d6c7170ee6 0x185c30980590722 0x2e7c5d683c51756)) (q (w 0x2e3615885e301f2 0x13741038b151059 0x89a58ac39d0c56 0x114c339843f0e56) (w 0x10fa5d7c6b30d5a 0x78c39580351652 0x1b8c5d7823b044e 0x6ec17182c91306)))) (q (q (q (w 0x2e6c27e81f70dce 0x1bec1c886e70e26 0xf9430a86170c26 0x2ec61718974975f) (w 0x2c544ba4bb380e2 0x2ebc5d982e312fa 0x1dcc18f82ad03ce 0x3e45cf8bad0e2e)) (q (w 0x2e3415885e303e6 0x2e3636084d6962b 0x25f25d6ca2702ad 0x7040e5876705c6) (w 0x184c3b9831f162a 0xac42f180f90c2a 0x1aaa3b3cb9f0e2e 0xb8c49c4b15890a))) (q (q (w 0x1d9c3b9831f175f 0x7cc07c8b9f0e2e 0x24da3b3c5e30562 0x18ac2044b9f85ba) (w 0x2ed616e89629767 0x1af41398b650bd5 0x215c3e384d30412 0x20543b88777105a)) (q (w 0x1c43158409101e 0x79c5da839d173e 0x10d410d872c8eef 0xef4371896903c6) (w 0x17dc01a82c905ba 0x1c5c39886650bf2 0x25ba40ac72f0376 0x222c40a885785ba)))))) (q (q (q (q (q (w 0x166c2e1481589a2 0x1dc4424885716cb 0x1c4c29d84fd102a 0xf143bb85bd09a2) (w 0x178c0f9876707e6 0x185c30a8b3f0562 0x1b9c1c886fb0c26 0x185c30983c50eee)) (q (w 0x1d9c2f182b103e6 0x257c2c98b808563 0xb741e2895b07be 0x215c2f187670562) (w 0x552158cb3f0ece 0x132458e476780d6 0x19c4113843f0eef 0x2eca40ac65d0ce6))) (q (q (w 0xe744b14b3f80e2 0xc7c3b94b9f92b6 0x11243984bb381f2 0x1f263bc87c8976b) (w 0x85a3bcc7790fd5 0x2ce42e447eb968e 0x1f963f282b8968f 0xc7c07c8bb78d76)) (q (w 0x24e449b8bb39766 0x1f3e3e782169773 0x17aa5ddca9d09ad 0x1c42044bbd8d6e) (w 0x207640e842e977f 0x222c26986b90e69 0x100a5e0c771105a 0x2d6259cc5c91672)))) (q (q (q (w 0x2dfc13082270e4a 0x55a5e1c1bb0d66 0x19bc2fc4bc580ba 0x2f264468798978f) (w 0x28c44074bcb8fc6 0x20b457382ba979b 0x28c43e04bcf8fc6 0x2f4e07c82ba97a3)) (q (w 0x1e745eac87d1025 0x2e3e07c8b8e97af 0x22925ecc7f906f9 0x17225edc07100da) (w 0x2f0a5eec157144a 0x2f7e391843f08a2 0xe4416486e30cc6 0x185c30986fb0dca))) (q (q (w 0x1c4a5f0c3e50c2a 0x1c4a5f1c6e509fa 0x2f8c5f04be58dca 0x1d2a5f0c6130df6) (w 0x2a2c3cc4be38d76 0x1d843af800097cf 0x55c5e48bce8ebf 0x27fc07c839d0396)) (q (w 0x1d8603886e71566 0x27fc0e088150bf1 0xf141c88b3f179e 0x20545d04bc981f2) (w 0x2f241cb839d13fe 0x1e743b887751026 0x25b407c81570f32 0x6ec1c882dd0592))))) (q (q (q (q (w 0x7dc4a8876100e2 0x185430986fb03e6 0x1d861ef89c307ca 0x27fa3bac2e3130d) (w 0x204e3738ab30396 0x178c1588be10ec1 0x20563fb837e8ec3 0x1e743e2c87d0f89)) (q (w 0x16243ad8a1c9793 0x1bec1e284f31656 0x4c40a84bcf8c2e 0x20dc3be879717c3) (w 0x3e425c82cd179e 0x2f3e52584f68efb 0x279416e877d12d9 0x13e23bec5e30ec2))) (q (q (w 0x1de45e94be98252 0x2e263318b8897d7 0x2fb626b8be702a1 0x6d45e94bef81e6) (w 0xac43be4bf18362 0x2fce1cb84d28efb 0x1fe43cdc8830f35 0x2fde154830a97eb)) (q (w 0x2caa5fcc0e302a1 0x2fb25afc59316be 0x1c843aa4bfb8972 0x2f0c2a9843e97fb) (w 0xe44355865d0cea 0xf6c20886150c2e 0x1df437287130a76 0x13443b086130df6)))) (q (q (q (w 0x14b41f647618b7a 0x2ffe1c889c70efb 0x2e4e2768b930e25 0x185c372861300b2) (w 0x2f2c15d4c018df6 0x1a40ab4c0382ae 0x11d426f8bc2980b 0x14ec1f6843b180f)) (q (w 0x16427685bd0722 0xdfc55388369813 0x23ac25b831d1656 0x27444eb8af11786) (w 0xf6c296841114d2 0xf141c88c0907e6 0xb7438987610c2a 0x1b9430982cd17fa))) (q (q (w 0x300413986fb0c2e 0x1d842f183c5172e 0x1b9430986fb0e26 0x8343728b92906f) (w 0x1bec30b8059106e 0x14b44e3420d8c26 0x2f7c371483787be 0x274429d83e509fa)) (q (w 0x185c30985bd0722 0x301a164c2c90c2a 0xb2428b8bff13c2 0x185c02c820d106e) (w 0x1bec38987610c2a 0x83617186e50c26 0x17f2164c3970809 0x2fd40aa44058776)))))))) (q (q (q (q (q (q (q (w 0x55227ec07106fe 0x3d40ab483780e2 0x1d8415889d4954f 0x18ac1034761841a) (w 0x1aec39a4af18396 0x222c5cbc2b91727 0xde23b8c7710fc6 0x29f42e3488b8fee)) (q (w 0x2f5c0aa4bc389f2 0x171c53e8b2a97af 0x2ffe03888e097bf 0x254a600c07115e1) (w 0x2bc2603c9430b26 0x2e0e0388b3f1706 0x270c1738b9512a1 0xf941ed82b113ca))) (q (q (w 0x83610685e3078a 0xe443898b6f0ef9 0x2e6442942b18dd2 0x1df62e180e30bc7) (w 0x2e6644987e9172d 0x1bec3b0820d0561 0x1722106c61300b2 0x21742f84761952a)) (q (w 0xba41064c0990a2 0x302e44c87be841b 0x1f9619580ff0fc9 0x2d32606ca97056d) (w 0x130c2854c0f8656 0xc2418386e29823 0x124c42785c8860f 0x16545b0430990a2)))) (q (q (q (w 0x304e140837e909f 0x134a60ac32b11c9 0x5245864c17945e 0xd2c10d834e9833) (w 0xd3e2988a828697 0x11ec3898b8707d9 0x1d543ad86c71712 0x6ec0fb82cd09fe)) (q (w 0x184c02c83910df6 0xe745c144ff8c2e 0x115c58282029707 0x1acc3558b8504e6) (w 0x30044e24b05895e 0x1f8c44687c1160a 0xc7c0e580f9057e 0x1c4450e8a0113ae))) (q (q (w 0x285c37286e70dd2 0x2c165d2882c8fc7 0x80a5c3c39709b2 0x17f40e082bf162e) (w 0x19bc50e831f170e 0x262435986ab04e6 0x271403889d701f2 0x11d45c18a0112a6)) (q (w 0xfb44eb89c50972 0x1474294853313ce 0xb8c4c487e30e26 0x7cc4a982dd12de) (w 0xba427f88db13ea 0xe441e286fb03ce 0x185c30a861300b2 0x115c2fc44ff841a))))) (q (q (q (q (w 0x2a7426946138bfa 0x81230ac39d0e72 0x130c27547e38f92 0x2e1e192837e9707) (w 0x2e962d3835b0e95 0x17b260dc32b0ee5 0x307e15d8c1d8d7e 0x30865288a9d0e69)) (q (w 0x1ab2611c32b01fe 0x2e2229c6b308a6 0x1c41044c2584d2 0x30a635e8606984f) (w 0x3cc5284c2b89ee 0x59c0b48ab8985b 0x30c6441889c985f 0x1032619c69b044d))) (q (q (w 0x2bec42c4c35966e 0x16ac2834afb8e66 0x132c2864c378992 0x30ee38581431873) (w 0x53a61ec1431351 0x16c43ab414f8252 0x135a61fc70b06ce 0x310e5158c4194ea)) (q (w 0x12e45158b8f1881 0x89a620c6e912ba 0x2182197c32f0676 0x1022554c6071552) (w 0x1a1c55c4bcd979a 0x1af43054c458d0a 0x31262578426988f 0x13da625c5dd0c35)))) (q (q (q (w 0x12e41e58a5114ea 0x3fc19582bc989b 0x313e0b4854e857b 0x2162628ca9d0e6d) (w 0x19244df48599106 0x3156428885c98a7 0x5da62bcad70bd5 0x8404d4c5982d2)) (q (w 0x210444c87a498b7 0x12fc0b48c4f02ee 0x219661888648f4b 0x219a44bca73112d) (w 0x2e7c26c486790fa 0x175a539c3f30972 0x16bc2eb4c31893a 0x302c4304c4f893a))) (q (q (w 0x302e32489b290c3 0x59405680af0fd5 0x6560ca819902ce 0xaf2419cc091065) (w 0x216a15ec8310fce 0x144c608485b90fa 0x317634186189813 0x284a62fc66f0e81)) (q (w 0x98c5654c618e82 0x46608c84ea9597 0x1884631c6d70ea9 0x1a343a94c658e02) (w 0x1db63b6800098cf 0x5dc0bd8097185d 0x31ae380861a98d3 0x1872636c5b10a11)))))) (q (q (q (q (q (w 0x31be2ee862d0e0e 0x5da120c2410bfd 0x20e43d484f30316 0x20b4417888d1106) (w 0x20be1ad8a56905b 0xd321b6c36d15bd 0x176c30448838442 0x2b7e2d88a5294af)) (q (w 0x1b8a638c66f0bfd 0x20043ff4c738606 0x182a1bdc37b0fff 0x31de1e58c758bb6) (w 0x169c5d28b3109e9 0x2e243aa4b318e2e 0x12bc31a842498f3 0x315662a879e98f7))) (q (q (w 0x31f633883ad0bed 0x31fe19e8331044d 0x186262ec3c518b9 0x12e46214c818bba) (w 0x1ece40087b29887 0x31ea419c83309a5 0x1c5c5d24c7b87c6 0x1d5c34a8b889907)) (q (w 0xd6c5714c858eb6 0x1b5c2ff4c879906 0x1d64367875a9913 0x270c1ce89fe8eb3) (w 0x1460288c248eb7 0x1a82396c6630e59 0xe441f846a18cbe 0xfbe1c883ee87e3)))) (q (q (q (w 0xfb22efc3950bbd 0xe4c26743ed8722 0xf0e1c783c2899f 0xefa1dec38f0779) (w 0xe3c1e043bf871e 0x143e28d850e8783 0x1a020fdc1bb03f5 0x6e40f146818cba)) (q (w 0x7960dc81e483c7 0x2dba579c65f15e5 0x1b944094b6f8dfa 0x2b2e0dc8aca9027) (w 0x19aa336c6550cd9 0x6cc0f7466b8caa 0x7c60d981f083df 0xea2150c1b50541))) (q (q (w 0xe241eb43a9870e 0xf561c483d487af 0xe9a345c6570d15 0x195c34443a7870e) (w 0x74e0d881d28d13 0x2c6a57bc93515ed 0x1bcc2024b1b8de6 0x46637b8118880b)) (q (w 0x2bd2612c62518ed 0x8745bc4af5871e 0x306e07f8c1a96f3 0x31123d2c59f0f49) (w 0x1bac6204c458cae 0x1dae3b580009883 0x23b1c7630001 0x1dec02340018ed2))))) (q (q (q (q (w 0x1da63e58216808f 0x85a3bdc7cd042d 0x1f5c12f42178fa2 0x1f2e3ee82a084bf) (w 0xbfa150c7df0541 0x1fbc17f47cd8fda 0x1f4640c842e85ff 0x10ba3ebc81b085d)) (q (w 0x208421747dd903e 0x1f7e420854e885f 0x1b0a2a7c8430a9d 0x22643d746c390fe) (w 0x11e44c80468f5f 0x1f7a3e6c8990f99 0x223417f47df9132 0x153e446854e85ff))) (q (q (w 0x1e3a361c88d0d85 0x21443cf478f90fa 0x1eb640087ac8f3f 0x1da23c8c8010f21) (w 0x22143e84769910a 0x1d8e44387628fa3 0x1f5a3bdc8870ef5 0x22043da47d7910e)) (q (w 0x1ee644087b88f6b 0x1f2a3f6c8811009 0x21e400047cb9102 0x85e43c82168003) (w 0x1e523c2c8450f09 0x21144034795908a 0x200642288268fdf 0x1f723b5c8450ed5)))) (q (q (q (w 0x1fcc3de47dd908a 0x1e1e3f987868f7b 0x5221bc4370029 0xe3c00a43938726) (w 0x1fce4d28014871f 0x521c2c3850029 0xe5400a43918722 0x10ce2198014872b)) (q (w 0x5221ec43d0029 0x267400a4805927a 0x20664c68014900f 0x5240dc9910029) (w 0x26b400a481f92e6 0x209e4d880149043 0x52420c9950029 0x231400a48439342))) (q (q (w 0x21464cc8014908b 0x5243cc9590029 0x4c21f401591ce 0x21f6486843e8027) (w 0x10fa004c009087d 0x24a443e400f801e 0x177e0df85de887f 0xe123f9c9270fe5)) (q (w 0x6fc1ca43859216 0x20164808804872b 0x2062403c921100d 0x245440d48199222) (w 0x207e484881e9037 0x209a410c9311041 0x24644204827926a 0x210e49288429083))))))) (q (q (q (q (q (q (w 0x2142422c8bb1089 0x241443c4851923a 0x5646f801490f3 0x17c243ec1cb183d) (w 0x2b0c15b487f8396 0x1e463d48818396 0xc7418f88fa910b 0xa7c14e87ea910f)) (q (w 0xafc15c81c9111b 0x18fc1d884269133 0x2202473c4af118b 0x26a2440cacd1462) (w 0x283c004800f0026 0x12bc1da84269217 0x4e44d4490d8c7e 0x1c2430e4139827a))) (q (q (w 0x2d8c4168c4c827b 0xf2c25c80ff0656 0x19c425486aa905b 0x24f61cb84ea9253) (w 0x256608481171009 0x195411884491571 0x25924b9c5ed0bde 0x1d924c6c95b0796)) (q (w 0x13d427c84c1079a 0x28041ce89c49323 0xc7c19288e2932b 0xe9404a8a9e9333) (w 0x26860f9861a933b 0x216c2f649a58d1a 0x2b9415b49ad8fce 0x2b0e094850c9363)))) (q (q (q (w 0xe9a60fc30d06fd 0x1adc3984c4d9006 0x31de5188a410bda 0x31ee25e84bb1689) (w 0x1372645c0f309b9 0x32360ab8be797ce 0x2d1c2064c8f81e6 0x95417b8ab8968f)) (q (w 0xdfc1be84bb038e 0x1fe426b820b0412 0x1e743cd8a8b0f8a 0x31ea648c1570f32) (w 0x2b9c15c4c9380c2 0x1dca64acacd1516 0x7b43f54773976e 0x1c843ab4bb783d6))) (q (q (w 0x7040f38204992f 0x2bb62c68aec9933 0x55a64dc6d90a19 0x163c2e14c9d81de) (w 0x1a0c2c48752993f 0x6cc0d882049943 0x135c0338c929947 0x329653f85c29927)) (q (w 0x1db2653c58d15da 0x55407b80e9025e 0x170a654c7a102ae 0x1c0c64b4cab8b1a) (w 0x3a40958150995b 0x295451784d6995f 0x170c42488471516 0x32ce2da890a9963))))) (q (q (q (q (w 0x1c0c5fe8cad0902 0x38c0e082c4996b 0x324265cc2a3196f 0x1fc2648c0f31926) (w 0x82a10bc32d042e 0x2d2c3cd8157196e 0x1e4e0008792865b 0x242a3f8c3dd083d)) (q (w 0x116c65a4c9388aa 0xf6451d4cb79546 0x116c2b3890a9977 0x3943b54cbd9546) (w 0x3c009881e997f 0xe742064cc18012 0x3c4134cc380e2 0x342662ca170012))) (q (q (w 0x1d2a04fc09f0102 0x4bc0aa4cc786ba 0x5144134cc980c2 0x333652a87969997) (w 0x1cc2667c5db03e1 0x1c6c39a4cd18cb6 0x297218cc3190e37 0x15ec4854a5d8dee)) (q (w 0x130c28a8cbb0ad2 0x30f60a28c3c99a7 0x335612882530e91 0x335e1c5838709a5) (w 0x19b266cc12f1689 0x2d9a66dc7d110da 0x195466d4cdd8976 0x1f6266fc23119b7)))) (q (q (q (w 0x208a142c2850ed2 0x338624a87d98fa2 0x2022671c2310cd9 0xe1c01183a70eda) (w 0x130c28a850a9013 0x339e011815699cb 0x1f3a674c6590bd9 0x20823e5c2fb0f96)) (q (w 0x3342675c1450286 0x176c3614cd18caa 0x33be116873899db 0x33c633383a316ad) (w 0x1cc2679c3130e35 0x2ef63338443177a 0x17ba3c9c7930205 0x182a667c207199e))) (q (q (w 0x3dc0ab4cf58086 0xe8c63d4cf780ce 0x33e666b84d709ba 0x181a023c0470f2d) (w 0x339a67dc46b08e2 0x10467a4ce780ce 0x33f634686b299eb 0x81a67fc5db0bd5)) (q (w 0x4ac3b14d0180e2 0x1252681ccc902aa 0x21ca215c42d0856 0x338e32a8ce30faa) (w 0x341632d86570e8d 0x341e1aa871f0e95 0x65a684c68d0eb1 0x1f3c1a9837905f2)))))) (q (q (q (q (q (w 0xde217cccc90eca 0x1c42054d0b861a 0x171c23387469a1b 0x19546744d0f8b2e) (w 0x19a4116873299d3 0x344e1aa83789a23 0xe3a68ac0d30f25 0x1c40ab4d17806a)) (q (w 0xc4c1a983789a33 0x19a45a78d109a37 0x3a406a84d69a23 0x6360c6817881ab) (w 0x24009800f100d 0x33be1188cee9a3b 0x347e0e680670415 0x348626185151535))) (q (q (w 0x3452691c35706f9 0x8240aa81570082 0x1e7c0a84ca39946 0x55c5e4820a9a4b) (w 0x1c0c346861e9a4f 0x34ae35b8d0e9a53 0x32e60ab8cb90415 0x328a68bc1b91a2d)) (q (w 0x63c2e14d2d9a3e 0x1e843e48cb89a5f 0x33064c18cc09973 0x125407487651049) (w 0x335c030806b19f2 0x15242f48730904b 0x1d9463d881d09a6 0x82c10480d50082)))) (q (q (q (w 0x33dc668882502aa 0x1a222a4c46519ae 0x1ee40f8482590ee 0x12543c3882899af) (w 0x1d22698c4470136 0x11542c24d338e3e 0x1a4c5a04d3589d6 0x34e633b8aa29a6f)) (q (w 0xe421a1c6f10686 0x11145164d3b8026 0x32bc5a24d3d8886 0x2d1667b8c9f1992) (w 0x34fe3ee88710cd5 0x1faa6a0c87b0d11 0x346c67b8cc9195e 0x9ec13a87ff0f42))) (q (q (w 0x34f42328ab89a87 0x17242e18c9f19e6 0x350c41a8853112a 0x1ad26a1c27b04ea) (w 0xc8c3f54d458cca 0x33dc6648caf06ae 0x1fae1be837f1a36 0x170c42987ff0f42)) (q (w 0x352651281549a8f 0x344a6a5c6950669 0x9ec3e94d138626 0x7dc30d4d4d84ea) (w 0x3c4204d4f8d22 0x35464f080130012 0x1fe43cd8b4b1a59 0x1ffc6894d2d86fe))))) (q (q (q (q (w 0x1fd452a874a9aa7 0x334c6a189d29aab 0x355e4d38a0d1256 0x55c67380d30205) (w 0x1c46618b4702aa 0xab40b98d571382 0x212c40888530f42 0x29046798d4d0f2a)) (q (w 0x24ac50685c91092 0x1c642cc8ab89ab3 0xc9439c87350cce 0x29046798d5911f2) (w 0x283449585c91092 0x9ec13a8a1b134e 0x33cc53c8d1a9ab3 0x163c6aecab91ab7))) (q (q (w 0x355c4e0848d1abf 0x278c4d38a0d1256 0x119413d82751436 0x1eb40c683789ac3) (w 0x111c39c88950ffe 0x23e46af83250cce 0x9ec6ac84651ac2 0x269c506892b04ea)) (q (w 0x357e4fe818d93c6 0x163c2cc83571571 0x24ac66989d319e2 0xdf44f189a7141a) (w 0xc8c4248a4119e6 0x1ffc1bf832511f2 0x330c6514d6190a6 0xc946b089c100e2)))) (q (q (q (w 0x1f24408837f1a3e 0x214c42587ff0f42 0x358e4d382ad0b92 0xdf419183571ab9) (w 0x2d143cd87f906fe 0x144436e8618968b 0x357631a83df0d1a 0x2834495858f1689)) (q (w 0x35846b18465134e 0x270450d8cd313a6 0x1e643f54d6193c6 0x274c6b08cf10fee) (w 0x269c506892b19a6 0x1fae4e08a1b13c6 0x14546728a5d1879 0x2ef42a489d30986))) (q (q (w 0x28c4520879b1696 0xdfc3fb87f91516 0x27043f588f9064a 0x16244f1870b1256) (w 0x348a2a4ca1b1ac6 0xc8c1968ab90ff2 0x274c69686f70626 0x269c506892b055a)) (q (w 0x2d1465488528fd7 0x5cc2c7842f0fd6 0xa8c4d38a0d1256 0x1fae50d8d6308ca) (w 0xcb464886f713a5 0xdfc3fb87f91516 0x12343f588f9064a 0x358c232854900e2))))))))) (q (q (q (q (q (q (q (q (w 0x269c506892b1abe 0xcb650d82a313fa 0x286c4f18d591ac5 0x1c640698cd88fd7) (w 0x1cd40aa81571a3e 0x1fe4520879b1696 0xdfc038848d0fee 0x1fac232818d0a92)) (q (w 0x2834495832d061a 0x2c2a0c6c9fd134e 0x183c4e082d500e2 0x242c25686af0c6a) (w 0x177c346875d0b6a 0x118437b84c30dc6 0x199c6a18ab913a6 0x1c5438c83510cca))) (q (q (w 0x283c5a683790e72 0x286c151870b134e 0x9cc42987a10ffe 0x33cc13a82811162) (w 0x27f42e188491482 0xcb613d892b141a 0x40c0e68ce7199d 0x55c0698d431992)) (q (w 0x355c4e0807102aa 0x1edc196832511f2 0x9ec6a6877b0f2a 0x283449582ad04ea) (w 0x1e8450d89e3134e 0x33cc51888530f92 0x6342e188491482 0x351c4e9410393fa)))) (q (q (q (w 0x269c506892b19a6 0xdfc19288f913c6 0x15262e188530ffe 0x27040388d471945) (w 0xdfc68f83250a92 0x1ffc3d087c90206 0x286c0c685c310a6 0x269c506892b055a)) (q (w 0x2c64104410393fa 0xdcc514418d86fa 0x211c3ff8a551666 0x166c2e18b4d10a6) (w 0x261408185498e2e 0xb4c36b875c8207 0x1a346948d5d0c32 0x286a169c3df0e0e))) (q (q (w 0x1624169860f8b36 0x355c19288f885a7 0x23e2196ca1b065a 0x351c19289d319a6) (w 0x24ac50d832d06fe 0x214c3ff89a7141a 0x12cc458432d8b86 0x2ccc13982810d6a)) (q (w 0xcb438b87310cca 0x214c42487ff1482 0x188c4c282d30b86 0x18ac4e08627140e) (w 0x1a0c58842d393fa 0x278c1698102865b 0x1c2c61e850a8207 0xf840a2850c85a7))))) (q (q (q (q (w 0xf64649477b8e16 0x38461d84eb0aba 0x1dec4d48143021a 0x297437b82a305a6) (w 0xeac20f455d8986 0x16d4025890b094a 0x1c0c65d85070a1a 0x1d5a3cac3e10986)) (q (w 0x1fae390834306da 0x2c2e3ff8c1f1971 0x1722588c4c30a21 0x7b43054b3b9676) (w 0x16243f5860e968b 0x40c50c8a0f125a 0x32da307c9e30e16 0xd0c1b68bfd1a96))) (q (q (w 0x299450c8a0f125a 0x35541bc47eb8e16 0x2ca60fc311177b 0x1d8c17c878908de) (w 0x2d1c59d83a10086 0x34c3d987ff0c56 0x214c3d0815502ae 0x2ae2237c0710b86)) (q (w 0x5d43ef4c919a0e 0x1ffc1ad8a2f06f2 0x1c43d0815714aa 0x12ec26941758e3a) (w 0x15f466e89d28fbf 0x1234648817511f2 0x9d413d846f090e 0x2c2c5458a550502)))) (q (q (q (w 0x170c4298849108e 0x24ac30787eb1436 0x26144f189a7141a 0x18ac0818a651432) (w 0x5d64e0807113fa 0x11be3cd87f906f1 0x1572307cbf502ad 0x1c7c3a6455d8a2a)) (q (w 0xbe41bc8473042e 0x1e843ff835b195e 0x211c52a88530f66 0x24ac156827b04ea) (w 0x2ccc239c9a7141a 0x15744e988530ffe 0x29543a7474d80ce 0xdf4570874e9617))) (q (q (w 0x328e1ad8cb09927 0x9d413d80b305f1 0x269c3b2878b141a 0x3cc3a68b331256) (w 0x1e843d98ca301d2 0x1ac2e188530ffe 0x286c2cd806700c2 0x274c4c281030fd6)) (q (w 0x1d364f181750aba 0x11cc3c5c7a119ed 0x32bc17c447390a6 0x1ffc3d087b319ee) (w 0x11a41ad874f1142 0x9ec23985c708ce 0x269c506892b04ea 0x79c0e3820288d3)))))) (q (q (q (q (q (w 0xd6409482d5042e 0xdfc0aa835106aa 0x1ffc3d087c906fa 0x32a61ad8c9288e7) (w 0x55c079846908e5 0xab42e188530f42 0xa8c3858a0d1256 0x2ca234c55d13a6)) (q (w 0x332468182f90f12 0x11cc140827504f6 0x55c67b80d501e6 0x1e843d98a8b02aa) (w 0x170c42988490ffe 0x15744e9874d08d2 0xab438582a30b36 0x27f44d38a0d1256))) (q (q (w 0x278c08187eb1436 0x3212059c175130a 0xb5c059410386c6 0x1e745ea840c8167) (w 0xbe60aa849302eb 0xa3c144836318f1 0x11ce347890a88d3 0x157624d84a51215)) (q (w 0x13ac3a6c455077d 0x1ece5898b6a8f13 0x28a23f5c7250e81 0x11942e14b13994a) (w 0x2ce16e80b298f3 0x55a652c59b1439 0x183c1be4c5598aa 0x32bc67b8764996f)))) (q (q (q (w 0x7a41044cb99992 0x333e38b8b4c9993 0x3c68b4cd38b36 0x339e00483be99b3) (w 0x186a681c4eb08aa 0x1a343a98d078dae 0x1b5c30c4d1f8c66 0x347c346820d0ea6)) (q (w 0xc945b44d1f8c66 0x2df65be837896d3 0x34a62cb858d0fb9 0x34b62cb858d1039) (w 0xdd2658c0f31961 0x4c6624d439632 0x2c2c4234cc5942e 0x2b0e1e28ac29617))) (q (q (w 0x170a6a3ca551451 0x2f240aa4d4b952a 0x17226abc2091793 0xa241134d598922) (w 0x1d4c50b4d5d851e 0x171a6afc65f0cc6 0x52512c157144a 0x34ea6b0c11d023e)) (q (w 0x109a69dc3d907c2 0x1cc2253c4a7075e 0x1c643984d638e2a 0x29e653c837e9acb) (w 0x10fa6b0c10d1ac1 0x359e00a83910ad2 0x129a5ecc79b17b1 0x12cc21244a78102))))) (q (q (q (q (w 0x19842ef4d6980ee 0x1094015841c8bbf 0x35b61e1841c9ad7 0x135a6b7c10d09d5) (w 0x35ce2e18d71951a 0x14226baca930b85 0xe4a6bbc3e1028a 0x29fc3a34d798996)) (q (w 0x1c5c3a34a7f8b86 0x35f63498b849af7 0x32a26bfc6950ea9 0x1be43894ca98b36) (w 0x360e27482c49b03 0x121c201846b0b8d 0x361613c8d2288d7 0x361e1cd86670bd5))) (q (q (w 0x171a6c4c3c50a0d 0x171a6c5c4870b32 0x1a2c3034cfb99f6 0xea43f788709b1b) (w 0xe8c51647ef8cd6 0x363e5208a8b0cce 0x181a63ccc790b91 0x33ec6c8c46708c6)) (q (w 0x364e43a868a99f7 0x365606780250199 0x141a13fc27f06fd 0x18d430c4d978b6a) (w 0x18dc4d24d998d1a 0xe9407b84dc934b 0x367634186089b37 0x1d0c30c84ff0c35)))) (q (q (q (w 0xc7c39944ff8df2 0x368623e83ee9b3f 0x14141f64da38c22 0x2a26d2c05708f6) (w 0x9606680cf004a 0x175a248c4910b89 0x60c0544da78932 0x33c11f802d08ba)) (q (w 0x11ec1f8402d8192 0x60e37484ea8153 0x1b8a11fc70517f9 0x2ba426d4da9899e) (w 0x1c0434684689b57 0x36b66d1875288d3 0x17ea6d7c04f07dd 0x19c435a4db18ce2))) (q (q (w 0x36d61e58b3c9b67 0x13d2521ca430b89 0x142a6dbc5c314fa 0x1c5c6074db98282) (w 0x226a6dec59b1b77 0x2d326dfc7171692 0x185c0fd4dc18d72 0x26a6e1c05904d6)) (q (w 0x1e41c947818f02 0x371e23d83ee9b8b 0x132c2868dc98a16 0x1ae46db4dcb8dfa) (w 0x200c1d44dcd969a 0x311c50f43a98ebe 0x19cc0ee85f89007 0x20ce1ce8832988f))))))) (q (q (q (q (q (q (w 0x373e30c820d0c35 0x29d650f8a7516cd 0x2e826e8c5dd0bf1 0x14326e9c62f0bba) (w 0x12143584dd58986 0xe746454dd78cca 0x2d4e5a985c29bb3 0x1bec31785dd1b9d)) (q (w 0x4b4099876c9bb7 0x377640e842f1322 0x325a542ca850c15 0x2bac6154ddf8df2) (w 0x9840fd4c2b947a 0x378e25786b49bc3 0x36da6f2c39d09b9 0xdfa6f3c58b097e))) (q (q (w 0x37a61918cef99de 0x146c6f5c4af0bad 0x37be2a384d69bdb 0x1b9c6f8c5dd0dc5) (w 0x349669287e89be7 0x2f9c0a84df58572 0x37de3248da297cf 0x5426fcc7a102a1)) (q (w 0x2b3c15c4dfb81e2 0x37fe34a87589bfb 0x1862486c0831219 0x1c0434c8e0187b6) (w 0x319e3808c669c07 0x381634985b30eb1 0xae262fc6ed18bd 0x1c1c2864e0781fe)))) (q (q (q (w 0x382e12281e29c13 0x2a6a706c6990c41 0xec42754a9b8e0e 0xf7c2578d6a9c1f) (w 0x35b66b58d6c9c23 0x378c257851b0cea 0x1c8419e87409c27 0x2d4270ac67d0dda)) (q (w 0x217a70bc38d070e 0x127c2eb47e38fc6 0x386e3bc885e9c33 0x143270eca4b02a1) (w 0x142a70fc50b08f6 0x13da710c6fd0a2e 0x19246c04e1d9c3a 0x143423d85ba9c47))) (q (q (w 0x389e3ff837e9c4b 0x28ea714c45509d5 0x16dc7104e2b87ca 0x38be34987589c5b) (w 0x2c7a718c28106f9 0x18cc3894e33875e 0x18bc5974e358df6 0x38e63bc82ba9c6f)) (q (w 0x142a71dc63d0e25 0x142271ec50700ae 0x145c71e43e787ce 0x1c4a71fc6fd0986) (w 0xef2720c6e50dfa 0x14743894e438afe 0xef42fe4e458dfa 0x15602a850c9c8f))))) (q (q (q (q (w 0x13fa68fc6fb1a3d 0x1a346ed44ff8d1a 0x383e3798e0e9c93 0x392e36786d91c79) (w 0x393625183ad083d 0x3a727c5b11bd9 0x1faa552c50f154a 0x98c35847eb8cde)) (q (w 0xf9e09f83e69ca3 0x4fc1f08e4d1549 0x131c7074aa580f2 0x394e6fe84d89c9b) (w 0x395623b84790eb1 0x306a72bc4c91c79 0xc7c15b4c1b8e2e 0x396e2658a9a9cb3))) (q (q (w 0x342540ca810e9d 0x397625680a5814a 0x1ab272fc49b0d65 0x1072730c6b508f2) (w 0x126c31f8e638762 0x7042fd4e6587b2 0x39a634b86ac9ccf 0x582328c1fd0ca1)) (q (w 0x16542e14e6b80f2 0x39be1f785069cdb 0x142a738c35105a9 0x1b742fb4e738992) (w 0x39de3908c3e9ceb 0x1b742fe8e0b0bed 0x4247264e798d96 0x2a3e3768a8e8213)))) (q (q (q (w 0x13ca726c2e9134d 0x1c2c16a4e7b8b4e 0x10d621a85ba9cfb 0xdda73fca551749) (w 0x3a0e1a88e8184e6 0x39fa608c70b1821 0x16c43a94e7f8e2e 0x34de2d98d369d0b)) (q (w 0x5b6266816d01c1 0xde2743c6730bf1 0x20420f4e89863e 0x35ac22b83c29d17) (w 0x12746be4e8d883a 0x4c40d4d7d8862 0x3a3e4e8800f0012 0x142428583eb1af1))) (q (q (w 0x13c1f84d798e0e 0x3a4620e842708fa 0x13a601984e90785 0x1022749c7010c31) (w 0x3a5661283cb03fe 0x2d62690c7071a41 0x1c0430f4b598e12 0x14a4541461f8d1a)) (q (w 0x3a5e38b8a469507 0x239274cc03503c5 0x95c0f74345868a 0x29fa0f7c6070c16) (w 0x4043b64e9b8e2e 0x4c4224e9d81da 0x3a7e46a8009001e 0xae211fc36d047d)))))) (q (q (q (q (q (w 0x13246cb488d911a 0xcac39a4d978e06 0x147c2844ea18e2e 0xcfc3a04ea38282) (w 0x3962752c6c90dae 0x2a5c72cc1b1036a 0x1fa254bc903063e 0x3aa672c8ea79aea)) (q (w 0x542755c3251699 0xf2c51a446f88de 0xa0465b4ead80e2 0x6cc6804cb780d6) (w 0xb744954d018362 0x3ac61ce85ee9d5f 0xde2759c1b70362 0x29545174eb586b6))) (q (q (w 0x312e0fb8c4a9d6f 0x33a637c3df18dd 0x13d275cc4b5034a 0x1ac0ab4aa19542) (w 0x3af633a8aa29d77 0x3afe26185151c1d 0x1a34760c70117f9 0x3b1622b83bc9d87)) (q (w 0x3b1e38b85930e8d 0xfb2764c4930b91 0x240a765c61b08fa 0x24aa766ceaf1cb2) (w 0x3b344838ecf85c6 0x2a4c7364ecd959a 0x397e3498e5e9da3 0x18a448f8e491245)))) (q (q (q (w 0x241a769c62b1c93 0x3b4c4874ed585c6 0x3604541852d1236 0x388a769c6e90c46) (w 0x34044878ed78a5a 0x24ca769c6e91da6 0xc7c3e08ed316d6 0x24ac72c8779112a)) (q (w 0x244c75789031d9a 0x24ac17386ff11fe 0x24aa483cecf120e 0x241c45c8ecd85d2) (w 0x3b3e2998712920f 0x3b4e3f48ae909ad 0x240c07c84b917e2 0x3b3676688b91d5e))) (q (q (w 0xb9c47f4907920e 0x243c759891e9db3 0x2fc417488b89d67 0x3b6e37f8a8297e3) (w 0x55276ececd1226 0x1c43cf8edf8262 0x34045788e489dc3 0x240c0d98ee10f8e)) (q (w 0x374a724c0711d5e 0x3b8e3378ee189c6 0x2bc4314891f1246 0x3abc48181b31a02) (w 0x14b448788ff00e2 0x3b946ba87c69dcb 0x23fc72489330b26 0x22e4296890f05ce))))) (q (q (q (q (w 0x1bbc37f834f0e26 0x241c4978ecd1226 0x2372724cedd1236 0x18f472448dd8afa) (w 0x34044308c249dbb 0x1924319890f1246 0x188c0d98edd123e 0x340617488b91c92)) (q (w 0x1de415d80f111b9 0x247c4918c2510d6 0x193c322863b121e 0x240c0d881b50366) (w 0x24bc76689131d5e 0x23fa31dce49120e 0xba445c863b1a02 0x191634a8c7e8c77))) (q (q (w 0x2caa31dc63b1255 0x193e68784630d72 0x13fa483c7091895 0x3abc54b44ff8c66) (w 0x16c4754891a952f 0x2a5c1a887570b12 0x1b1c31d89170dfa 0x1b944978eaf1206)) (q (w 0x2a5e16787569237 0x2daa581cb031bc5 0x3964625c779112a 0x24cc7578903063e) (w 0x246e372892f1236 0x22e448780f91a31 0x18ec48b85250a42 0x3aca45cceaf1206)))) (q (q (q (w 0x1c4c311863d0c92 0x1fa442d879f1172 0x18ec48b86fd0fce 0x2fc417388ff1236) (w 0x182a45cceaf1206 0x216c10385ef07ee 0x1f843f38aeb0f8a 0x6ce0db81b10366)) (q (w 0xadc497831d11b9 0x243c49181b31cb2 0x18f43248633123e 0x6c40da8b6f0c46) (w 0x22e44898eaf1206 0x3b5476c863b122e 0x6ce071893c8363 0x1a820dac13b1cb5))) (q (q (w 0x6de35686b508f2 0x1ad21fbc0350779 0x2a6a31dc6750952 0x12d42eb48b98a46) (w 0x6c449548dd834a 0x230e72688c28363 0x2a8a274c45509d1 0x130c71048ff8dca)) (q (w 0x42629781089207 0x239a0dac5230369 0x14d444248e78a4e 0x243e37d8dce910b) (w 0x38b2489c7011349 0x1bb43f549178986 0x246e37d8df28fd7 0x3992486c5351219)))))))) (q (q (q (q (q (q (q (w 0x2c6e5491f8a2a 0x24ae2918aa49247 0x330a21dc43b1af9 0x1bbc65e492f8c56) (w 0x1e5628a87949267 0x344207ec0fd1339 0xc048493d8456 0x14093408f811e)) (q (w 0x35c61c40918246 0x19463d84d28247 0x100c204848d090e 0x2d42093c1b10202) (w 0x3bc65f499d8bb6 0x4c66c49a58362 0x2d460e882ba954b 0x2fc60f68061040d))) (q (q (w 0x1ad21d4c1b10751 0x32f633b8c398522 0x135c65fcacf057d 0x33663a0830d1987) (w 0x17e2680c68f121d 0x2302687cc5f0dae 0x3a542f74d1185d2 0x20c45758bd510b6)) (q (w 0x176c25c8b671056 0xfde22a83f69afb 0x4b427b4dcb8bf2 0x375a6e7c3cb0982) (w 0x82c20585ed04e6 0x375e3e28bd510b6 0x37ce15d8e1b0bdd 0x544710ca4b1455)))) (q (q (q (w 0x1b045dd87349c5b 0x17d41df4bbb8d76 0x181a2face29006a 0x39362ed8e498796) (w 0x1b8a68ec9fb1a39 0x396e3908e598e0a 0x34dc2b185731a39 0x16c428f88dc9ccb)) (q (w 0x3aa609684f49d2b 0x49600580030249 0x1442757c3cb09ed 0x134a759c7030992) (w 0x2ed65208a8b176a 0x138c01b845d014d 0x29f653e84f89d9b 0x1c04310865f1865))) (q (q (w 0x17ac11a866c9867 0x144276ac6bd0bde 0x21f276cc7030b62 0xc8c39a4edd9462) (w 0x1c1c1ef8c369dcb 0x3a2e1d98e8a9dcf 0x3ba638e859d0e8d 0x3bae098859f09e9)) (q (w 0x28e21eac80b07a9 0x6c40ca4a39853a 0x30be0d88c2e832b 0x3112634c1b118d1) (w 0x6c444c4c458362 0x2ede0d88bb69133 0x1d7a4b9c1b112e5 0x6c4000475f8362))))) (q (q (q (q (w 0x1d8e0d887628003 0x1db263dc1b118f5 0x6c43b2476d8362 0x1dae0d8876a8ecb) (w 0x1f523e9c1b10fa5 0x6c43e747d58362 0x1da60d887688f9f 0x33e24c8c1b11321)) (q (w 0x6c46484cf98362 0x2ae60d88ab89923 0x35323e5c1b10f95 0x6c41424d4d8362) (w 0x85e0d88216850b 0x1e4a65cc1b11971 0x6c468a47938362 0x20260d888089a2b))) (q (q (w 0x3772671c1b119c5 0x6c44464ddd8362 0x6c60d88e9c911b 0x3a7613984850d69) (w 0x3bb646b851913c5 0x3bb428b85311195 0x271c29288c89ddb 0x41408789a89ddf)) (q (w 0x3bce2a885ba9de3 0x2dd277ac63f1635 0x1f4a77bc35b0b36 0x1d9443b4ef98ed6) (w 0x2cac23683cd0d12 0x3bb47774efb943e 0x276c0e589429ddf 0x17b4224866c9dfb)))) (q (q (q (w 0x3bfe0e585db133a 0x3c06122823b0d5d 0x2d023afc75f0efd 0x1294355477f8df2) (w 0x1db42174f038cea 0x34c02184631e0b 0x28ac2df80230746 0x2a4c26b84d309e6)) (q (w 0x227444f8a8b1076 0x34e2c984b91136 0x20ee2bf856b1d3d 0x182244ec19f0705) (w 0x50c2854f078d7e 0x160a784c4cb0e16 0xaea785c7410e46 0x19145fe4f0d8396))) (q (q (w 0x3c3e228841e8c8b 0x3c461d58e29004e 0x3e4789c0f111d5 0x308c35d87e49e2b) (w 0x2f365e685ea9847 0x38b2608c1411821 0x8841a44e2d8262 0x4bc3b242218432)) (q (w 0x207278cc7cf1e2f 0x1a2278dc5910b16 0x3fc5cb4f1d84a6 0x1d725cbca41159a) (w 0x92c0534f1f86da 0x381e18e8e06814f 0xc2a790c3991e09 0x13d2791c6d70dbe)))))) (q (q (q (q (q (w 0x1afc5b64f258262 0x268638489a09e4f 0x82a794c62d0c35 0x16846224f2b8396) (w 0x54a796c7491452 0x1e840a94f2f81f2 0x38fc2618e6e9e63 0x1f8c2f64f338dfa)) (q (w 0x3cd61ce8d7c8fc7 0x198c261870b0dc5 0x1c043aa4f378cc2 0xf563b683d49e73) (w 0x2fa26a0c7d51a81 0x18845f4c2d5078a 0xb8c5074f3b8e12 0x284c2be88f69e7b))) (q (q (w 0x3cfe01983bc91ef 0x3d062fc8e990bed 0x3d0e330865d043a 0x27bc7a2c4b50d55) (w 0x198432e865f121e 0x3d263ff8b329e8f 0x58408781050721 0x3d1c50741058336)) (q (w 0x88c79e821d0532 0x3d2e0388ede9e8f 0x3d1e7a38633141d 0x1986330865f1341) (w 0x268628e853307d9 0x19867a386370cc1 0x23de18e831f11ed 0x3a127a3c1291ce1)))) (q (q (q (w 0x3a1632f86630e06 0x1f527a6c2e7141d 0x2eda7a7c30f0636 0x27427a8c29d053e) (w 0x1b943748a131766 0xb7446a89690e26 0x1bfc79e898305d2 0x34b63b28d2c9427)) (q (w 0x171c1cd8cf501ce 0x17bc0aa8157154e 0x28c4575879f1526 0x82c3e087bf0f8e) (w 0x1c44fd85db0396 0xb7446a89691e86 0x9cc4d1865305d2 0x25343308a050c52))) (q (q (w 0x12d425989ef137e 0x197c38886ab090a 0x3cf410e82990cba 0x164c6da49bf8446) (w 0x3d344df8a129b6b 0xdbe1b782d4937f 0x283a509c3231571 0xe744ce49bf937e)) (q (w 0x2b161398ac49e87 0x3d1632e865f1e89 0x1ca401c3cb1005 0x121456440738ebe) (w 0x1d4c35583510b12 0x27bc50786f90eaa 0xa644df8a171e8a 0x197c331821d1e9a))))) (q (q (q (q (w 0x260c139865d0446 0xb744b4421d9e7a 0x2d2c10581cb0447 0x1c44fd82730ff2) (w 0x3cf44c1827306fa 0xba446a475f86a2 0x18f43aa875f137f 0x188c32f86630df2)) (q (w 0x283a3afca0f043a 0x1d7e10e875f18a6 0x1d7c4a6864b141d 0xb1c371475f843a) (w 0x3d160988a329593 0xe841cd86851bb9 0x13cc2f78e4d097e 0x1efc41e8a3115d6))) (q (q (w 0x72c1058dd70f82 0xb7446a896900e2 0x268c329865f05d2 0x1d7c50b862304e6) (w 0x18f44fd85db129a 0x281410e8c530796 0x1d7c50b85a70cc2 0x3cdc14d82b68ca7)) (q (w 0x3d0c4e886e911ee 0x82c3e08acd1462 0x198450282730396 0x278431e89fb0c46) (w 0x235403889830ca6 0x3cf4629894d05d2 0x8743258223043a 0x88e038820a843b)))) (q (q (q (w 0x198c186831f18c1 0x36bc0b046538cba 0x87450746618a1a 0x15602c8054843b) (w 0x1d7e51e8aeb1005 0x35f2401c2b306fd 0x218452b48f78c52 0x197c35649a396b6)) (q (w 0x3bda4e8c21d0cba 0x28f47574a57863e 0x7bc3b587ba98c3 0x36be07c8c948f77) (w 0xdfa6ebcd4b06fd 0x2a745b34f378c1e 0x25a43298378953b 0xf2c42980b30ffe))) (q (q (w 0x1c3c3118b3d0b8e 0x18f41a88d5f0b12 0x1ac42428633140a 0xb8c4c1821d0cba) (w 0x198c3868a170eaa 0x253462980710cbe 0x3d12331c9d10c96 0x27bc74289e10796)) (q (w 0x357c2c480710cc6 0x2814325894d18a6 0x27443868a170c66 0x72c15b4663937e) (w 0x25a43298ef6937f 0x1c3c3118db50166 0x197432f86b1090a 0x1c41718983043a))))))) (q (q (q (q (q (q (w 0x18cc502863d11aa 0x2744629864b129a 0x2c6410546638cc6 0x194c0e589e186fe) (w 0x22bc14082dd12d2 0x260c33189ef096a 0x25344fd807105c6 0x314c325863d0d62)) (q (w 0x188c10e865d0cbe 0x87646a89d10e1e 0x872029c05307dd 0xe74646421d85d2) (w 0x19761ce84d88ca7 0xada32fc1c10bfd 0x1a143a34663853a 0x8c68a48af8b2e))) (q (q (w 0x3e41ce8c9491ab 0x12fc2ce84f2929b 0x1da443649698796 0x27465db860a9307) (w 0xdfa4f7c76b1a99 0x9ec10549fb9a9a 0x1f6424b4a05838e 0x7341d285ee892f)) (q (w 0x285e24685c88fb3 0x1a403187630fb5 0x87450742838506 0x1f6e1aa8d32843b) (w 0x1d92507c0710819 0x293c15d4b198982 0x4b4099876c98a7 0xd641aa87d29a2b)))) (q (q (q (w 0x2ed625c8bb49a67 0x142a310c7090c41 0x1adc3044d5f8d96 0x36142458ab88d6f) (w 0x2a261ce8a889b6b 0x1b045b14e8596ce 0x1bb42fc4f3d9c0e 0x1de45458f3c9e9b)) (q (w 0x3d5608087649ea7 0x34543b683d309ed 0x3d661d184d29eaf 0xd12399c6690e65) (w 0x93c0f843458672 0x33027adc2070416 0x81a7aec5650aea 0x367c4c04f5f808a))) (q (q (w 0xafa7b0c6550cb6 0x21e27b1c1cb063a 0x8dc3364f658026 0x3b943354237857e) (w 0x240078f649ecf 0xc6c0e782be9ecb 0x3dae5028d329ed3 0x1072399c3230e65)) (q (w 0x10727b6c635095e 0x18fc35a4f6f8c6a 0xf1c7824f718cde 0x335c3e74f73873e) (w 0x3dd60fc861c99af 0x3d6a7bbc6350c3d 0x9dc3e74f798f6e 0x70c18d82be9ef7))))) (q (q (q (q (w 0x331e38f8cc69efb 0x11b47bfc71d085d 0x10727c0c74f0e96 0x3e0e29a84af0c7e) (w 0x8de0e5823710f9 0xbde38f82f70e95 0x18b434685dd1d25 0x31c63768c709f0b)) (q (w 0xdb27c3c70505a9 0x3e1c10e83671212 0x9f613e8f7a9f13 0x3dee4f4857711e1) (w 0x3e2e4db857711d1 0x3e36337863f0bf5 0x9f41278073040d 0x1ce46187650f9e))) (q (q (w 0x1f3a331c3170cc5 0x7c27c7c35306ae 0x8127c8c37706ae 0x1ce4618bb700e6) (w 0xf2c21787bd03e1 0x21cc11b41f1878e 0x27b42bb88f4846f 0xe641e68f728f7b)) (q (w 0x2d041808aba9ee7 0x6e412186d1190a 0x1bb431f8f8d0bee 0x8743908c5f0cde) (w 0x3e4e29a8dea9577 0x4dc27b803d1ebd 0x1c141b38c969ebf 0x13de09b84f69f2b)))) (q (q (q (w 0xafa7cbcbb70c11 0x3ce27ccc1c3064e 0x11243354f9b8d1a 0x3ca27cfc7391f3b) (w 0x3ca638085dd0d1a 0x3e8638283670ead 0x3e8e1e680650811 0x3d9227bc3cd09ed)) (q (w 0x25bc2b185731a6e 0x17da7b2c21d12c2 0x1bb47d2c5dd0c5a 0x3e9e4b1896514c6) (w 0x89a1b1c21d06c5 0x87457a4227843a 0xcde10e833695eb 0x2e12197c21d065d))) (q (q (w 0x8745654b85843a 0xdb610e836c9597 0xcd263fc21d18fd 0x8740044335843a) (w 0x3e10e800e8013 0x340a009c21d0025 0x8740814d03843a 0x339e10e8ce68207)) (q (w 0x11a26aec21d1ab9 0x87469d4469843a 0x24ae10e892a9a77 0x2a9211fc21d047d) (w 0x87478f4aa5843a 0x87610e86449e3f 0x8120e9c23503a5 0x2443c420584e6)))))) (q (q (q (q (q (w 0x3ea61e28f6c8c8b 0x210a7d5c0131041 0x3eb60048013001e 0x3ebe044864d1891) (w 0x1916009800f0c89 0x20127d8c5891f29 0x17b27d9c0090026 0x33d40f74fb58bb6)) (q (w 0x3ede18f873883df 0x3eaa7dcc6bb056d 0x1f4a7d5c009001e 0x23827ddc30f0636) (w 0x3e44b04fbd864a 0x3ee439a4fbf919a 0x3f0634a83349f73 0x3eba7e1c66f0bf5))) (q (q (w 0x176c2f74faf8a6a 0x20740b287649f8b 0x3fc45f454b8a96 0x233a7e3cb8f116e) (w 0x89a7e4c96301f2 0x37ea7e5c287051a 0xd5c55c4fcd8262 0x3f4623e87529f9f)) (q (w 0x16e27e9c3f108f6 0x16e664b8bfd0902 0x24009800f0029 0x153e38c854e9fab) (w 0x3f5e257864d0d65 0x3f6618d81cf056d 0x18dc346828d0d59 0x3ece0078fb29fb7)))) (q (q (q (w 0x231a7eec361044d 0x3a447eb4fdf8262 0x3f727ebc2930c9a 0x14d4735436586ca) (w 0x3c861cf8f209cd7 0x3f7607480f70ed9 0x3d62344c25b0d11 0x33541bb4f599516)) (q (w 0x2d8c1958c5086ef 0x3f8616e892c98a3 0x3b2c30e4fe3920a 0x23e407988d69d97) (w 0x3f9e1cb84209fcb 0x27c27f4c6c70ead 0x2a4c5964feb8b2a 0x2cc60988b309fdb))) (q (q (w 0x35c625c8d711659 0x25aa7f7c0170ed5 0x186a7f8c2e705b2 0x15944854ff38d22) (w 0x127c255890a9feb 0x16b42ba890a893f 0x16546db44ab8b66 0x1ac27fcc4b91fef)) (q (w 0x3f945f64ffb8d2e 0x2fce5458bf29ffb 0x3c6a54eca9d0e69 0x1a0c58a4fff8eca) (w 0x2c561e58e4d0806 0x3b12798cf31107d 0x3b162fe85f90066 0x40062b285750025))))) (q (q (q (q (w 0x255262bcc5709a5 0x552801c8e3067e 0x1a4c4854bd997b2 0x5d60ba8154a00b) (w 0x1e5a803cd1f12c9 0x199462b500998c2 0x2bac1ce85db162a 0x2d9c4188bd51056)) (q (w 0x2ba45b34b158972 0x3fd62ba8ff4a017 0x403633883ad0bf5 0x16b4807c5b31215) (w 0x404e2a88582a023 0x2fb280ac5dd09fd 0x226c6415017971e 0xdde1ac8376a033))) (q (q (w 0x108c213847507e1 0x1b1436885fca037 0x407e17288d6a03b 0x35c2810cd25057d) (w 0x12e453a502381fe 0x40962ca8e2c94eb 0x260c335502781f2 0x40a625483bc9307)) (q (w 0x2cc2815c7651f1d 0x3e45fd502d8972 0x3fc4817c13117f7 0x2a342df501fa03e) (w 0x129435a45bf89ae 0x183e3078378a063 0x407a819c5751d3d 0x14cc6f5501f85ce)))) (q (q (q (w 0x40d61a883749bd7 0x213a81bc8491cd9 0xf44782484f8796 0x1b2427f4f0587a6) (w 0x134c2ae8fe6a073 0x15cc4854fe78ad6 0x34dc485503b8ac6 0x65a81ec5630ae6)) (q (w 0x5ae0b587f50f5e 0x23e407f8ed31c0d 0xdb42dc41978aee 0x38b281fc56b1da7) (w 0x4c45f650418b4e 0x89a822c4b92087 0x2a2c26b4ff39fe6 0x34e0698f80a08f))) (q (q (w 0x17f2824ca8b09a5 0xe74824504b8382 0x72c1ce8ad2a093 0x2b4656884d6a09b) (w 0x1bec31c85390e25 0x18cc31e89f6a09f 0x414e1718d10a0a3 0x36a270ace1506c5)) (q (w 0x325a6d4c011037a 0x325e39087550902 0xfcc4b18b9f1af9 0x415e2f08a62a0ab) (w 0x38b282cc2dd12a9 0x1afc56c505b81f2 0x28aa826d04d20bb 0x18e47674f319e62)))))))))) (q (q (q (q (q (q (w 0x72c1ce904ca0bf 0x418618682bea09b 0x3cc609885a71e61 0x3cc2790c3871e41) (w 0x3cc820506380e2 0x1de442d887ca0cb 0x38b2833c8351062 0x1a0c48750698b12)) (q (w 0x3b3e3218ecea0d7 0x414c0988bfb20a5 0x26025fdc2e320b2 0x1a3c56e506d85c6) (w 0x41c633b836ca0df 0x24fa839cbcb02a5 0x1aca29cc8bd0a72 0x1a3c35550758d1e))) (q (q (w 0x1cf483bc90b0aba 0x1544485473d8ad6 0x18b46e585f6a0f3 0x41ee2ee86ed0cde) (w 0x23e283ec2e111ad 0x10b4069507f8aee 0x4040d883d50852 0xf565fd907c81a7)) (q (w 0x17f2216c62b13f9 0x1ad283ec3b503c2 0x35741d68aa50936 0x2a962fc85f70e46) (w 0x2a925e3c6ed178d 0x1bb462f87eb0dae 0x1a6c7604aa58cde 0x3c2c22886b49d83)))) (q (q (q (w 0x31a2785c6ed0cde 0x4102634c17b0132 0xb7c4a7508181f2 0xcf41b18ec0a107) (w 0x72c4fe433d98fe 0x4216840896a9d83 0x27f2843cbfb07aa 0x41a47ca50898dda)) (q (w 0x25ac8438a1b01f2 0x2a921eacbfb07aa 0xb5c1ea4aa58c7e 0x3dc62578f7087ab) (w 0x20627cac1cb19b1 0x41a60098009001e 0xafa843c1311b6d 0x18ac8264bcb9796))) (q (q (w 0x418e07c9062a117 0x41ba3f5c7eb1ab9 0x179c15f506f87b6 0x20fc41c8779192a) (w 0x3f6e33b8fdaa11b 0xf561ea8bfb1309 0x1ad25fdc49b20e9 0xf1474650758cea)) (q (w 0x9cc41c86b509e6 0x3fc18e8aab208e 0x12bc47c85a706b6 0x25ac4f881cb0aee) (w 0x12e42688a71165e 0x1a3c41d508f87aa 0x1f240f38204a123 0x20ec42f906f17f6))))) (q (q (q (q (w 0x424448785d90bda 0x3402102d04f0cca 0x8143a0883b0dae 0x22fc0e59023116e) (w 0x17643f14205a09e 0x2fec30c81e704e6 0x242c347906f07b6 0x1f8e2bf86650ad6)) (q (w 0x1f8c680c56b20ed 0x408c38488f90afe 0x423c102896b0396 0x41de33b823e840b) (w 0x236c847c8ff0d1a 0x160a848d04f1176 0x154478187e3201e 0x319c380868d1546))) (q (q (w 0x25ac50d81cb0e42 0x81626882052122 0xd6c076813701a5 0x12e46b98db716be) (w 0x164c46988c30c06 0x1bec82f88cd07aa 0x34e82788bf209e 0x15fc347856b1215)) (q (w 0x3f9c7a488348fc7 0x9cc1308299010e 0x242c359906f07b6 0x19dc3f1856b0aba) (w 0x15fc680857f06e2 0xf5425c902311f2 0xf1474686b48fc7 0x423455584f304e6)))) (q (q (q (w 0x169c1ad80ff063a 0x27c4257857711f2 0x235c0e587e314e2 0x12e426880d312d6) (w 0x2a8a069c20507aa 0x286c3468205a0ee 0x34e0699091125a 0x29fa3f1c4b9210d)) (q (w 0x164c3f14d018d06 0x3d267df90408fc7 0x52437d905f0fc6 0x1a3c6624fe7a10a) (w 0x1a3411f500f8d1a 0x421607c9042a0ef 0x41de482907712dd 0x22d2843c677205e))) (q (q (w 0x12943d08cbd1d76 0x1a448078835044e 0x1c9407c890f09ae 0x24d44b786d70e46) (w 0x12e484388ff0e82 0x27d448e908e8e4b 0x1c9637d905f0e4a 0x3f9c392908512d5)) (q (w 0x32fa069c4b901a6 0x1c967c584d7063a 0x52407c853b0b7a 0xf5425c84ed09a2) (w 0xba44634f8b92b6 0x2cbc0e58f8b1fcf 0x34e06989c112b6 0x3e2e31986351381)))))) (q (q (q (w 0x27a43f1908f1401 0x1bec827905f119e 0x3e2c06989fd1242 0x1fa43cf8be08fc7) (w 0x3e4846c2bf210f 0x41dc848c1cb211f 0x25bc3918f94a0ef 0x1ab4252868d201e)) (q (w 0xd1c11e8b8f0d6a 0xc3425c90770cee 0x1fa45748a508e47 0x9cc5b94f95857e) (w 0x1a440fb837f15ba 0x2e3c7f683370ffa 0x241482083d5061a 0x1aca5b9c30d2122))) (q (q (w 0x2dcc7a4500f8516 0x1bec82f904f0e46 0x10447bb4723965e 0x8fc5b9cb7f059a) (w 0x389a7a4c68d1d86 0x2cac359883f04e6 0x7dc56e83c50822 0x408c45b83370d22)) (w 0x22ec45f8f4911b6 0x413c597872314e2 0xc347c583d50972 0x823)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(18,515044718053547161499015979150),(22,7674566192526900969608),(35,84929621543246900267909127),(40,13825794191),(41,1035941177416278159),(42,9076770979996205637767),(57,27038962371691806019827908198121344988148683292676),(71,900812294652559497),(72,954862087519273109),(79,62871559003799854209179781),(82,62871706577752443885592712),(83,1067465272343003277),(84,1035950524204638342),(89,8412530502476195242009),(105,23112715647029545715983126810009824695771118239785),(106,1531270604228059155),(126,30528513261090074024615941),(129,9408947485158948569250),(130,4381493223491685054086858595696774),(132,1031441426146336915),(140,7969952822025031950489),(145,9076770979995400183955),(146,954862087519248519),(147,31060567259791251540050830394205915729809016954901),(156,136349710737540),(158,1044962122311188646),(167,1261090910469521416),(181,6511351709367420614694228707131406),(182,8080475631340185878675),(186,31435023117832309941911560),(193,9187451443338951557268),(198,31434469665959508711882760),(202,47522051017481406482645613344060481540),(203,626472621580636210329752608818),(216,15089819494550180372486),(217,9002984002601855000597),(218,1040449724912705683),(219,9372008966515296960686),(233,10773389486384832880644),(241,810742502202318980),(242,1026919682362613892),(247,886453928013460644046087454743),(248,17614096576439003086086871210206224390),(253,1035923583082487942),(258,9408979022453988098210),(262,1121523314164293729),(267,307041168527758110209454997532),(270,77078356160925530878091426),(272,864795044384989340),(273,89464347903039054343864345),(275,102266259734690),(283,67797849085458154250345060816981925908),(287,1148557009173708962),(288,73752924623199418436657316),(303,126941269622481847775969294),(318,14610298719827592028177),(319,1441187618913361937),(321,12130544221903226470881691335905116169),(322,32038895664264827462058000),(336,1801471740275482642),(344,75264709114047156589224070),(346,18135842874291025357209612),(350,128150748948012475185659933),(356,12101951365465422479368),(361,9150584978438899777668),(373,10268082216),(374,3449141),(379,1720444882952626235),(380,257520847316015645218132074504),(383,126035017979635242799349786),(387,9076897086833086128283),(388,235851754315793),(396,208915598368797),(406,127550798798929),(407,869298643609600157),(410,1139514621721690274),(411,1139514621251829917),(414,9408979015304142626978),(417,140204712566957),(418,1139514621720789020),(421,1135012671898681500),(423,1121531562716471449),(433,1148524020670759074),(434,106115691282594),(438,140200551743650),(439,628947895979266971046371442838),(443,115464222261428487545389103),(445,1950094376940568624),(450,80273342496835),(455,887298196832829572),(456,896305396087570564),(457,950348591616016516),(458,124804368744580),(467,11953868503918762827780),(468,247610980104290664207699984388),(478,954875284611965060),(479,1026932878649892996),(480,1026937276696404100),(481,1026937276964839556),(490,139094060081216),(491,12027736550504854511622),(499,8191327264457945718919),(502,963883583378350214),(503,1035941177416278150),(504,1035945575865442438),(507,116561655931045),(514,8560320698775009263749),(520,2821383229397716687881279721015506595459170345),(533,1513259508011958288),(534,1117018058960478249),(535,15053020595190753755202),(537,923326993851793540),(538,1144037465621381325),(539,932334193106534532),(541,9408974512256620175567),(542,986377388634980484),(543,119860593524899),(553,130857454641328),(564,1148544911525945506),(565,106397573658627413702680644),(567,2398355985746165415956),(569,1117024114731335884),(584,1585320401457225745),(587,262472305868950137102397882384),(591,1117016417277452433),(595,8560262140434175893637),(597,1148554259522642077),(615,981902380739747986),(618,29319919505400517077008404),(628,15302434965),(635,1540278906820042759),(638,22065294554938933353062422),(639,140204444541154),(644,999917878962077846),(647,1013428127551529110),(668,9187455922190305001496),(676,69827377766465),(677,2150170650171398972028632365580292),(679,15385147559110341443610),(686,136354073288905),(732,77078356160942575187574974),(735,3579091735399373602836),(751,15436906723),(753,194065480187912),(762,4949484888639168088682494141178004),(765,1062977070777794724),(768,1071984270166614182),(775,2398355985746165399560),(777,9003056068993060806820),(778,37782916814587380084842556),(783,1148545463832068262),(784,1071983720075411622),(797,1139538264174731440),(802,981897982156111924),(807,945892588104301574292467490895),(808,9150634525732254580777),(809,3726625148991508217864),(814,12544240880419607224340),(815,9003074083391570214949),(816,334876068736615116461166612390952561721492),(817,1387177408666705956),(821,1639370194458083372),(822,1639378441399271468),(832,1135037413527748780),(836,1648378493358686271),(837,1648386740299874350),(848,1144045712428351662),(859,13208422760010325221414),(865,1878068121400131634),(874,140203706269907),(909,208915598377019),(914,42040892086328875056717834381439565844),(918,1144052860663316666),(921,14020088513049668362285),(926,626472622319168084346303750301),(934,125357748953220),(940,140203706269886),(941,9298185943824139460677),(943,124825428261900238379884582),(944,21542740048),(945,1769950938648330244),(946,1787965337157812228),(947,1261030437330010129),(948,1751958533056086060),(949,1823994134176776196),(950,1842008532686258180),(951,7748447747163028619411),(952,1878069768117198868),(953,562996686692458516),(954,138555176222784),(955,74357940935341591244529842),(956,3547445),(957,972895731106521223),(958,671089677100589064),(959,1148557009912447198),(960,2150158270771006118234128973406212),(962,3318029),(963,3350797),(964,604183655912936430039030988932),(965,1950105370647273477),(967,3481873),(968,3547409),(969,207993875794555023565875363844),(970,9408956488511255027847),(973,3449113),(975,3514649),(976,3547417),(978,4501415429384003887124),(979,3416349),(981,3514653),(982,3547421),(983,3383583),(985,572025876515373116),(986,3252517),(988,3252519),(989,59485062437019034444379781391863300100),(990,139095402348572),(993,136903425425472),(994,3481897),(996,3547433),(997,32038858743756181790359570),(998,124826092160020613624643610),(999,1783483730447679532),(1000,14352044320389790793794),(1001,1819512527466643500),(1002,1842030525603495980),(1003,14499618272979467206722),(1004,107598235323386772274356229),(1005,1720444884026400827),(1006,14942340130748496445506),(1007,186923084324932),(1009,2821376421590321928732408973890237163125669929),(1010,562996686222671901),(1013,9335083931727190958242),(1014,3252549),(1015,32946918275626545650696196),(1016,65289669037080275546341511),(1017,80273342496875),(1023,3547457),(1024,3318097),(1025,11806208970290171781141),(1026,756685010740740136),(1027,1026900988382969956),(1028,25390246441303524251942918),(1032,3449161),(1033,1121531005711491109),(1034,228702781145136),(1036,900800198816596040),(1037,954843394345042004),(1038,14610298737421724516418),(1039,864771401797632064),(1040,1134987379439861884),(1042,1783486482179801134),(1043,1143994578694602878),(1046,37782732284096247601995805),(1047,572025877991792700),(1049,32644834507272616415928356),(1051,1261048030589820950),(1053,1139523965959733272),(1056,963850593599782998),(1057,1035908187637710950),(1058,684627416702812184),(1063,463924093772251209),(1064,1008886589873487968),(1067,139654687866932),(1068,3449189),(1069,3481957),(1072,2941225),(1074,3137895),(1075,3481959),(1084,810728206269186100),(1086,881506399244266231986032812052),(1087,107598382910851808959569961),(1088,126034354072493372836585513),(1089,9298023808193663434908),(1090,1040455222470844551),(1091,1134992872366907445),(1093,228702781161532),(1094,51177427936563469212387987540404125700),(1099,3137877),(1100,51177427936563469212387987541813526534),(1102,7121298999746992775313),(1111,14093884496543895789647),(1116,8523364151435908554902),(1121,548888),(1122,8449581680390435315848),(1130,207994783005536658841307095046),(1134,1013431976445812881),(1139,1031448024021803144),(1147,31133566489239492303028265),(1151,1148557009912430780),(1153,1121518367436087446),(1155,1071984270167023791),(1157,136354073264332),(1158,1031448023216103557),(1159,9187550532977523703905),(1161,140203236540585),(1163,9408960992110882447510),(1165,9224493560170953719986),(1167,1031442526463713481),(1169,75264118746180302954217619),(1172,1071984270032773325),(1173,8449622213886123122823),(1175,99135643833552435346219033),(1177,9408979024651333779644),(1182,114861087508177387602190381),(1190,126034243319974085320417305),(1196,7859069664260307075112),(1204,12618144960200965808201),(1209,484579372508127609298420768501293839138852),(1217,32947139744644019507281964),(1222,8486403092793753395252),(1224,983027757818548728225922727940),(1226,9371972920119111884869),(1228,810733703222796349),(1230,107598235332395619655786537),(1232,9187491977934352736390),(1233,272378244514577812723161440294),(1234,14942159953224739758086),(1236,136349240836228),(1238,11400574283493642354724),(1240,2398346974700297912356),(1247,11363649245956354228265),(1256,3991977687542609296293890848450006720660520964),(1264,31434469656952309457125384),(1271,2150098845719447346883892655210500),(1277,122113314174702019414540329),(1282,89464348029149190027550728),(1287,99135754491495030840434713),(1289,20771337592410081520240230993746149422),(1291,193520556679241),(1295,12618036868861838114889),(1296,12618036870511105556559),(1297,139104865656860),(1298,3579091732646768836616),(1299,18858385502),(1300,1720444885033271358),(1301,1540282755446382614),(1302,14021056788619290386500),(1303,1720444882952806462),(1304,3416421),(1305,3468379737509561810952),(1306,436896997308571656),(1307,1540284404713701401),(1308,11363577188362718978073),(1309,9408812373322977894598),(1310,3383639),(1311,2810185),(1312,3416445),(1313,209463475421264),(1314,4612235516962065334352),(1315,563017030879158366),(1316,4612235513113774637133),(1317,2810137),(1318,1265563178176757782),(1319,1540282755446104086),(1320,186922815889428),(1321,9408839395470833500310),(1322,3383679),(1323,572025878662881333),(1324,10330559503190271901704),(1325,73752444949314405024301189),(1326,7969952822025367494789),(1327,11363464594523139842073),(1328,11363568183911840456729),(1329,1067452076055625780),(1330,16443154556),(1331,13208364209916567396422),(1332,977380080823631924),(1333,977386677893398592),(1334,119302649348120),(1335,119307280056392),(1336,119303454654488),(1337,841868142126996347231526092820),(1338,3800484194429417726025),(1339,3468379745758919294996),(1340,209461327659056),(1341,274854729019115366590001463342),(1342,1589822351347335190),(1343,572024230268117086),(1344,4685968444013859700798),(1345,1121531562716569813),(1346,12654934865557425012774),(1347,1148555360443621566),(1348,107598235323379625314820132),(1349,3416405),(1350,2892117),(1351,1139538264443338948),(1352,76473561146694288361038025),(1353,3514721),(1354,2892097),(1355,1148555360443547799),(1356,228704928907344),(1357,8523368657784919367830),(1358,37783433323421443952287804),(1359,25692699239116720285319180),(1360,115465033918161135642271766),(1361,1148557009576886460),(1362,9335083936125573103778),(1363,1261037034399662085),(1364,14056914437307206746182),(1365,19647332235247981995261972),(1366,977380085454143540),(1367,136905774579798),(1368,6198795141428650868776),(1369,136905640345652),(1370,139104060145843),(1371,16980549716),(1372,262470492037476332793191841836),(1373,9408979014206577254596),(1374,1148549309102653602),(1375,16980549684),(1376,7933005284632488460420),(1377,9076770979996204851223),(1378,175934679687233),(1379,194068164886576),(1380,9224480056518695862463),(1381,105015844151461),(1382,3416373),(1383,2793781),(1384,3136315816840482029588),(1385,25692699239112873404039188),(1386,119307279974472),(1387,2924885),(1388,257522057164249056065618214932),(1389,436895898468384788),(1390,1071984270166769830),(1391,9408852906269715611798),(1392,3137857),(1393,210560839303216),(1394,169878909059120),(1395,1531270607113969684),(1396,3514709),(1397,3383655),(1398,1720444883154198590),(1399,1139541563179573456),(1400,89464237222577360865640456),(1401,1144045712428294318),(1402,8302007725051375820960),(1403,1143998428126150782),(1404,3121461),(1405,1607853794636169276),(1406,169882936098876),(1407,4612235490570833002516),(1408,9076897086833690296498),(1409,96722773477331946982350908),(1410,187468410421256),(1411,8560262138234816569353),(1412,1071984268623085677),(1413,1589840494832894014),(1414,16710533144),(1415,136903425425432),(1416,9076798001594171441302),(1417,572025878663118910),(1418,70121534924342116515225673),(1419,2531625),(1420,14647106653327127003140),(1421,8560320698775009566884),(1422,74357940935341590908985522),(1423,8560262140434176311432),(1424,8560262144832491298952),(1425,9187586568371679437001),(1426,1121531562716471497),(1427,1387154318989631508),(1428,9003056068993060806852),(1429,12618144956902162448454),(1430,193522570109015),(1431,1121530463204991192),(1432,4686035992509906690073),(1433,175930383802416),(1434,1720444882952806465),(1435,2793801),(1436,3837359660480806305860),(1437,3837359660480806305800),(1438,31435650401713008532832264),(1439,99135643779503741924089881),(1440,1148557009711120606),(1441,136899398729752),(1442,108202698242201285109817351),(1443,3837359660480806289416),(1444,229256563998780),(1445,3449129),(1446,563017030140936252),(1447,13134635782615975370788),(1448,11363649242107861958661),(1449,572024229395677246),(1450,941322149296873537),(1451,15385071003414905397316),(1452,9224471042172615540923),(1453,89464348029142593159110694),(1454,27649646686),(1455,572010484829143110),(1456,436900846740586566),(1457,1531270608053510173),(1458,23623360609),(1459,1531279404348096585),(1460,563017027993190429),(1461,208915733127228),(1462,107598124629397786098835497),(1463,136904768676053),(1464,194068164886588),(1465,631421359682140711660104966317),(1466,436900845264027708),(1467,2398355985748044693524),(1468,8781695134059420057773),(1469,1071984268623323309),(1470,4612235516959917588540),(1471,130857454665901),(1472,436900846740488217),(1473,9002984003701568995476),(1474,9298230997419579539660),(1475,1441220604597764125),(1476,1148555905367113890),(1477,4612235516959917514800),(1478,186922681393172),(1479,810733700538114069),(1480,1071984268556165296),(1481,208915598377011),(1482,3579060203604106616857),(1483,15385147554160458506269),(1484,1927609364018274324),(1485,4949482416688577839808586030161940),(1486,186925231808532),(1487,8412616116498780954676),(1488,9187541525778134745284),(1489,228700096462856),(1490,1720444884831887425),(1491,139654687866944),(1492,136903559659584),(1493,4685909891720541683732),(1494,436900842579329032),(1495,136900472471592),(1496,136902620020800),(1497,562996687028002841),(1498,15385147574503235821645),(1499,2150190453584585897409895756611588),(1500,58035080926042198404038681),(1501,562996686692442132),(1502,4686022485558174400572),(1503,99135754459968184181399577),(1504,1878069769795043388),(1505,3579091736498750930966),(1506,153940822007828),(1507,1139538264443338916),(1508,163279154626568),(1509,1265544484197007380),(1510,267426484283635815526437519368),(1511,1265559329550417942),(1512,2924841),(1513,11363577184513824161817),(1514,3481929),(1515,180871340670984),(1516,2398355979149095649288),(1517,756683907134595081),(1518,436893145997934600),(1519,38386973864500975182151750),(1520,153937466564628),(1521,1720444882952634419),(1522,1139547611433074904),(1523,382843353399738388),(1524,846825343151766330858523050071),(1525,15975263202941212065817),(1526,382851049981132820),(1527,382851050249592854),(1528,89464348038143194538647559),(1529,229261395533906),(1530,2629913),(1531,1126004373065261210),(1532,153941627314198),(1533,1044962121036144816),(1534,1148557009711120574),(1535,6198808610442332807177),(1536,89464237222577360865640473),(1537,1955580071587468181512),(1538,1261048029516038149),(1539,9371909852130196578344),(1540,9076811516241478590614),(1541,1121524414547656776),(1542,2398355985748044693540),(1543,4612235510914549719069),(1544,999917878962200729),(1545,1441187618913329169),(1546,7084252354570109820981),(1547,115464960131176044106907710),(1548,16711360564),(1549,572025877857476637),(1550,13134568226422339821604),(1551,38387896201692564689477661),(1552,4612235505416387657748),(1553,562997787881807901),(1554,13208332683068834390054),(1555,89464347903039054343880729),(1556,13208364209916567248966),(1557,124825649627337670324174870),(1558,1531271707766267929),(1559,262466865186185465618499870747),(1560,1013431976446255264),(1561,631419243840446821342454792354),(1562,12581147876616525348872),(1563,9076811514592278274246),(1564,1062977069368320145),(1565,118761685827731),(1566,136353871487108),(1567,1148555359034204353),(1568,616568192026378310131313221654),(1569,423386199433068564),(1570,314470321470415540720478142508),(1571,9003056068993060610221),(1572,8560302678878136598664),(1573,169883070341180),(1574,14315051745353585434628),(1575,1013428677844263072),(1576,37783433354946641343717405),(1577,846844077627690162641904517140),(1578,196264503443464),(1579,32644834507279763442909252),(1580,1279072325979054100),(1581,9887797135016103903245),(1582,9076843046387409870919),(1583,139105000005820),(1584,15237474523479968129046),(1585,1148553160883462334),(1586,9408911461310067622054),(1587,140204511650014),(1588,5760466794301891623963564903137297),(1589,9408911461862038323366),(1590,9408852906269715513494),(1591,1040457422434017446),(1592,1139536614974324900),(1593,74357940935336641697374386),(1594,13208337187768912887846),(1595,15385147566807795408932),(1596,23623114831),(1597,262468981064678267941168398340),(1598,9003056068993060806857),(1599,1139516821281816738),(1600,9076870068535266418886),(1601,1720444885033214017),(1602,9408947485158747242658),(1603,572025877991792688),(1604,9261364533069014925476),(1605,1531270607113789465),(1606,382843353399721992),(1607,382843353668198408),(1608,519972560299795235629690440237428496515116),(1609,4685968442362645954608),(1610,15384967400829514850324),(1611,1148557009710866622),(1612,10921224683490514436137),(1613,9261373529272213880982),(1614,1261023840260128773),(1615,23623114843),(1616,1148555360442638431),(1617,4685909895568832339988),(1618,1144052852139499615),(1619,69825498669118),(1620,572017632325673008),(1621,193522570109019),(1622,1148557008100319422),(1623,153937332346899),(1624,38386973864499874327928857),(1625,9408956492909435797708),(1626,9408979024651467980990),(1627,2398355975300804935697),(1628,14647975849154721423385),(1629,9408812373322977894601),(1630,1139538263033618577),(1631,1535760461839237140),(1632,981897982156210240),(1633,3136315820688974053396),(1634,1144034165945630846),(1635,210015244501051),(1636,89464347790448513903558663),(1637,9371914346387263750270),(1638,3137817),(1639,572025878663118908),(1640,25502392427),(1641,69827377766460),(1642,1720444884831576111),(1643,32040297616812779986280454),(1644,5132068673496697549942326563209236),(1645,37480722203628425615786028),(1646,1531279404750774345),(1647,37480722203628425615786033),(1648,262470492148165809933201719312),(1649,37480722140567033904218156),(1650,9076798001594171465878),(1651,8412697195593711812805),(1652,1603340298196131876),(1653,1135025313731870844),(1654,15385134053259932745778),(1655,14020966716623857090605),(1656,15385147564608570695757),(1657,208915598417979),(1658,13208337187768711176199),(1659,1261054627659587589),(1660,841831266974903526344485814276),(1661,108211847831768195333365839),(1662,1148545463832150192),(1663,13134568226422474448964),(1664,1076430138117988446),(1665,4949472509843348838667799039115412),(1666,210015244607582),(1667,9261373541367982907558),(1668,140203236507838),(1669,175934544551998),(1670,99135754491495030974652441),(1671,76473561164710336339083428),(1672,136902083084312),(1673,1441221708136063035),(1674,15089828501747556081668),(1675,108312969494662),(1676,1261048030589820948),(1677,175930249584699),(1678,1026940575633997924),(1679,1148554809681100897),(1680,1040449725718405270),(1681,175926222913583),(1682,169876224393236),(1683,31433842382078812268691464),(1684,122408425186410819356295234),(1685,14094897809208564785231),(1686,2576128492272046993798198600974340),(1687,193520556564503),(1688,24483625863555102978187268),(1689,14905541226988472623148),(1690,5111771402567281864138860839272596),(1691,1148557009711014095),(1692,1148557009576493229),(1693,65894390187793823386845316),(1694,14021056788617746849869),(1695,269902968788186869195566759980),(1696,33551602663459632861003820),(1697,1337604827618181168),(1698,127557308907629),(1699,1860056473481756734),(1700,194065480204296),(1701,21542740062),(1702,14905446628855839596585),(1703,1108013067185963183),(1704,981902380337037398),(1705,1950128466028929083),(1706,1445725307562344510),(1707,31433842382079911780335624),(1708,193520556679185),(1709,8389140539),(1710,106115355779234),(1711,9076901588234093125782),(1712,959366236432547868),(1713,208924054626412),(1714,208915598770267),(1715,527424723942450029182210572316),(1716,8560262138234951311495),(1717,8560262142083443769477),(1718,574473094970082798742581878982),(1719,73752444949314404689027219),(1720,572010484829167636),(1721,436900846606368788),(1722,28790497374),(1723,999917878962102407),(1724,69823657410009289765077124),(1725,1720444885033402462),(1726,257522661737848336671320866857),(1727,1148555360443285679),(1728,1148554810553598168),(1729,73752334196780272759226532),(1730,175926222905361),(1731,107599010100150317097787465),(1732,9076798002144061571143),(1733,193520556695625),(1734,7424248318089640411994315257593902),(1735,1878069770868924493),(1736,13208337187768711651407),(1737,1765480330611507246),(1738,7674638256168252850309),(1739,1148538315999994054),(1740,9408947490108965724358),(1741,1531279404347629573),(1742,13208945174268498165798),(1743,14020088513050138124341),(1744,1076486768202145926),(1745,1076488417469587590),(1746,122608969900183),(1747,8302034751047723458720),(1748,619044377583625478490983923875),(1749,1932090974889607188),(1750,631424986976117399559463297158),(1751,15384967400829514850329),(1752,1044961021390258340),(1753,1044961021591658672),(1754,435579043897361968613270922097335309008913),(1755,436900846740586518),(1756,9076798002144061571225),(1757,4686035998008270037021),(1758,572025878662783005),(1759,210565000568892),(1760,563003286044172348),(1761,131404995559591),(1762,63778253305456582278062212),(1763,1035950523265114246),(1764,4990042280206309504225034221305990),(1765,604186074354943536047022735557),(1766,4612122919274128310294),(1767,12618036865012607426579),(1768,9003074085041173471396),(1769,1121526065091354820),(1770,9076770979996407218326),(1771,436900845264011312),(1772,12544240880419002884121),(1773,1121527164602982497),(1774,465523892125557326400555437718122614956036),(1775,1148557009912316094),(1776,1035925232349929606),(1777,1062977070509400240),(1778,1531279404348022804),(1779,53332421566486),(1780,1711543788650373165),(1781,1121520017173192864),(1782,1013431976379097248),(1783,1531276106215890964),(1784,75566940623003906559590578),(1785,257522057164172478927826354196),(1786,2213848007114865426452),(1787,1121527714492768390),(1788,238045945315348),(1789,1261037034668236822),(1790,1535760461839351828),(1791,140202632265903),(1792,74357719601440902302261449),(1793,9408884439714182586569),(1794,140202833731774),(1795,11363577191111095369757),(1796,8523368657784919343254),(1797,1067452079008948356),(1798,77078097838972647616594086),(1799,8449581680390569533588),(1800,70126220946839223790018693),(1801,5132024102819174754963721633185968),(1802,9408979014204631015586),(1803,13134550210372281212969),(1804,8302034751047723122833),(1805,2924853),(1806,3210102802479491235860),(1807,9076770979996205965462),(1808,1265563178176782358),(1809,1148554810553467081),(1810,5152341173534926822957440892027030),(1812,9002984002601856114836),(1813,9408879927867479834831),(1814,423386199433093140),(1815,140202632405182),(1816,1441187619047546897),(1817,8560262140434175819909),(1818,136905574113496),(1819,1121530463137865944),(1820,1950087779065298964),(1821,1121531563521908952),(1822,9076798002144061571207),(1823,1121518367436087431),(1824,1139547610493419735),(1825,9335007374382420172932),(1826,1121530463204942039),(1827,4949482416688578056024804088381572),(1828,108202919607636519910301769),(1829,1130525566757953671),(1830,108202919607636520111628361),(1831,1148541614467653792),(1832,1071986467646464175),(1833,25692699239116721896177684),(1834,140201759989950),(1835,9076798003793396162695),(1836,9408965511654300860594),(1837,9408979022453182972082),(1838,7563957791726800871560),(1839,1148545462221480112),(1840,129757943029936),(1841,70126147119328882568274118),(1842,9408979023552828940388),(1843,1062977070777794597),(1844,1062977069301235887),(1845,68009493665100585403318407),(1846,23623114839),(1847,4990042282019735149658621567631494),(1848,1107983376009314367),(1849,9076798003793396162710),(1850,9003074085041039106244),(1851,1148557008301646017),(1852,70126147096801536703266948),(1853,1540300897388216390),(1854,968378385436033174),(1855,1860056473481699393),(1856,1441249191900201020),(1857,1441256895997812796),(1858,107606942200102011332534308),(1859,9003056068993060544676),(1860,1441220604597878837),(1861,65289853509024612403519621),(1862,586853704731496090487578239174),(1863,981901280825409620),(1864,591805464962424588981524570308),(1865,9408911461862038323398),(1866,1148541614467260561),(1867,572025879401341022),(1868,887308094182588581),(1869,572025879535558750),(1870,129757941997617),(1871,981897982155882520),(1872,1711437685778194461),(1873,1013431976379072665),(1874,1139540463332106397),(1875,20737433694),(1876,12617996332616565071891),(1877,4612235510914549817373),(1878,3800466176181677662233),(1879,12618036865013211799574),(1880,107598235323386772274618404),(1881,9408839397120100843670),(1882,175930383802428),(1883,1860056471401291838),(1884,8301827550826086908040),(1885,1261030437329993745),(1886,1148557009576632508),(1887,1031442526463664276),(1888,1117018055470555173),(1889,140204712976574),(1890,604184865318429938479321612437),(1891,14093884498193632993367),(1892,193520556646417),(1893,609136625549358436973267959942),(1894,4401810298439009532121807196323973),(1895,9187586568371478208713),(1896,28790497367),(1897,631425893670441575936614039714),(1898,901327947572963502295234478148),(1899,1148554810553442505),(1900,9408852905719624155286),(1901,136904768757973),(1902,1032535084037082625523725967380),(1903,153937466564616),(1904,9187541525228378857685),(1905,9335174024613211087061),(1906,1711436586065338413),(1907,8523409192380991725769),(1908,1720444884026613847),(1909,1540281106178916377),(1910,119311306506264),(1911,1121515609998917656),(1912,1116979029519540358),(1913,139653010940110),(1914,1031448573777617060),(1915,69825498456124),(1916,262463237744553761983627837444),(1917,3813600310836138461948333715317828014259191812),(1918,8412679160296561352741),(1919,7383678546517717019819654160678953),(1920,1071984268623061157),(1921,1139541563179376841),(1922,2150190460839210870385628521054212),(1923,13208364209916566986790),(1924,122060287959187),(1925,626467786025557776227445899420),(1926,11363649242107862130708),(1927,7969916788280345002120),(1928,604180029024783608161655898245),(1929,7822122094977765023765),(1930,954848886466486293),(1931,14647012045846229434372),(1932,2150098843603384418173728676003844),(1933,119687567288493311217205314),(1934,1648378493358686257),(1935,77078245480485829779751074),(1936,262470492295739760873408970758),(1937,1022421581635739802),(1938,1540282755446358041),(1939,107598124516805045628854313),(1940,140203236565158),(1941,89464348029142593159110664),(1942,63473212974271282552515532387802103852),(1943,10330559516384411435016),(1944,4685864854620729409544),(1945,616563660990074482535658275016),(1946,31435871794170939535073321),(1947,2398346971949840891912),(1948,1148555359906750654),(1949,6937173413731375992848760355668055),(1950,12545173125541331902493),(1951,954875284611965077),(1952,604186074354943536044875022504),(1953,881444743842984925567394422825),(1954,423386198426460168),(1955,1107983376008601623),(1956,77078356097896028627869858),(1957,1261055729318830105),(1958,9335115478367811158180),(1959,15089914069593136472110),(1960,2150190453584401461496005454520324),(1961,15976758415610691887133),(1962,119989023840511190087385094),(1963,8296352310013454361379438493581316),(1964,1878056575655624781),(1965,732949363142068955020605325318),(1966,1013423178742210624),(1967,846840451219166216171825692679),(1968,1711473419906539573),(1969,93091014645392451370721300),(1970,9335160485769869262900),(1971,940944446718709457690254999617),(1972,11363649248705133256724),(1973,67132017694849742826171789060352581640),(1974,8523409190730717511876),(1975,8523368653936024666308),(1976,1139536614907257008),(1977,2150158273491421285300415744196626),(1978,9076843046387410583687),(1979,1148544912062988454),(1980,970634455147771775115824529414),(1981,1139536056761974812),(1982,11363487112520941248532),(1983,123315119627687931564097602),(1984,8276168942867201469388755357417534),(1985,8449622206189340754073),(1986,140203236565190),(1987,1148522370530853014),(1988,9408641212894684561472),(1989,15638257736),(1990,1139536613296603300),(1991,1783483730917580844),(1992,792370484953813609180878397446),(1993,1013431975439237273),(1994,3210116307782694371348),(1995,3991983132392807325053001755931206494487461892),(1996,11363433064927097757716),(1997,140204511649982),(1998,1639370194458026028),(1999,114861382656080365784367148),(2000,140204511576257),(2001,99135754523020228232028167),(2002,1099008066954502340),(2003,76471790025018298937933876),(2004,8523409190730717495367),(2005,1135026966690889852),(2006,1035947774888738918),(2007,1013420430231675033),(2008,140204712665183),(2009,981897982156013608),(2010,13134568226422474448932),(2011,1711436585125814325),(2012,14020912673427993042980),(2013,14905446628856040955950),(2014,6198808639032118452264),(2015,8264952076524132671509),(2016,9408979019701920637090),(2017,1139538264443093156),(2018,13134550211474074664996),(2019,810733705034899477),(2020,8412526029114077519893),(2021,102266461036706),(2022,1261055727976554521),(2023,2150158270771006118245676999983148),(2024,9408965512753544028359),(2025,77078245480481431196590214),(2026,981897982155915292),(2027,4665511347147453021144332090482857),(2028,11363649248705133297709),(2029,1148557008703955113),(2030,15089819494548301324294),(2031,900803494196871191),(2032,1482915),(2033,1335348),(2034,1116978479696093205),(2035,136902620020760),(2036,1148553161353183422),(2037,136354475008087),(2038,235853767778391),(2039,1824030971037630470),(2040,1384500),(2041,609136625549358421578226122914),(2042,136354543026333),(2043,53332153090070),(2044,53332153114646),(2045,1062963875161702575),(2046,74959156884851884319514646),(2047,2150175607069896720337864199553028),(2048,123708883837075),(2049,9334903780586948034588),(2050,1148554260462125260),(2051,77078208478879397412872244),(2052,10367534088020646502422),(2053,1932099771184070729),(2054,1044961021390299300),(2055,1071984268623077521),(2056,1148554259522642124),(2057,1008928926306238620),(2058,140204444541157),(2059,6641530474812055691286),(2060,1873567272363810881),(2061,574473699433001609407595872390),(2062,1112516666678870180),(2063,11342110805),(2064,2213847999418284032020),(2065,4685909891720541544477),(2066,436896998315204628),(2067,436896998315434009),(2068,8301989711202689261700),(2069,262463238002884740209226858500),(2070,4686035992510108016665),(2071,47834460495897),(2072,1062977069167222960),(2073,8302016731148299993112),(2074,1441256888481579056),(2075,27918082135),(2076,140204444655847),(2077,139104865755342),(2078,1148557009845403873),(2079,631425893670441573734772129949),(2080,572004987136319508),(2081,391859902328545300),(2082,47834460266516),(2083,229253879316500),(2084,1878056575655624777),(2085,9003056068993060732965),(2086,257522056684620194401478844436),(2087,1121530463137636505),(2088,136904834859108),(2089,16710631448),(2090,4624835079482595324678381412712489),(2091,1067479017848799284),(2092,136902083084340),(2093,423386199433322521),(2094,257522056684620191652565516308),(2095,9187586568371612426441),(2096,1387212592636002324),(2097,38386604889079405816913945),(2098,572004987136352281),(2099,103064911087296948547690516),(2100,981897982156275784),(2101,9187523510829667180641),(2102,16710983744),(2103,1044962121036144806),(2104,1148557009106755746),(2105,1391626030229389320),(2106,1139538263033880752),(2108,136354408808652),(2109,1139537714687410376),(2110,73753035317191153861173381),(2111,139104865755164),(2112,572004987136548889),(2113,16644579368),(2114,391859902328774681),(2115,169880385167380),(2116,139104865919076),(2117,30528513261097222461005844),(2118,3210003713942578470932),(2119,3210116307782694371353),(2120,30528587061577169355743257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755209,get4 s2755209 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755209 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c8e33b823d0d59 0x24b4713c68d047e 0x424e77b83d4a0ef 0x21c75c5095861a) (w 0xa045fd88b10172 0xd6c07f8aab04e6 0x15dc44288f90442 0xc347c5837113e2)) (q (w 0x286c77b88d712d6 0x25ac0e5909120ee 0xc347c583d50822 0x3d248208a008823) (w 0x413c5978fc9119e 0x1f8c20889fd1242 0x3e2c71344119f16 0x420446347e39222))) (q (q (w 0x1f8c4e2895b05d2 0x10444e089b901a6 0x9740b540d39f16 0x1f4c3d18ca91666) (w 0x4dc3b580011a9a 0x3fe418d830f194e 0x408c2c9835b1dee 0x3bda0b5c0ed0202)) (q (w 0x3c0c83c425d861a 0x1046633868d1c06 0x1cf23d1c68f1c01 0x2afc81188f90afe) (w 0x13ca39ec6e51436 0x13642d383971f52 0x1fa45388a3d15d2 0xc7415f90910fc2)))) (q (q (q (w 0x27c42bb88f901fe 0x72c1ea84b90e7a 0x1b944e08a1b157e 0x984356473d9f16) (w 0x2fee5f182ba8fc7 0x27044fe84110e79 0x34c36386c90dca 0x162c2e040d39f16)) (q (w 0x3454414842f092a 0xe8c75d81511442 0x1e6441c8849074a 0x189c2ed904715b2) (w 0x280450580f90396 0x12e450a89af11b6 0x1b8c00884ce8823 0x15ac2dc82c706da))) (q (q (w 0x19dc37287210dfe 0x2b246ef473d91fe 0x3af42c185510aa6 0xba420887210e7a) (w 0x177c27684d10dfe 0x8fa208c5bd0dca 0x23fc564c6770d46 0x192448889c51c03)) (q (w 0x271429989f49c07 0x3ae629989ea9c4f 0x3c0e41a87a117c1 0x1bfc389908514e1) (w 0x380c20886e50972 0x15446ef441181a6 0x19dc39e836d0b06 0x360447f8ebd0a66))))) (q (q (q (q (w 0x24144ad896f0c92 0x177c27684d10822 0x35ca208c6e501a6 0x5ac26b473d81f2) (w 0x1cf4461885d15d2 0x3402701c4b90b26 0x19943a086ab0e2a 0x72c24d8e030bda)) (q (w 0x22dc41d86270bb6 0x1cf446888cf11a6 0x408c2c986e50972 0x13442de853b07aa) (w 0x1b94174871309da 0x3d5c11b4d018dfe 0x20c414f877910b6 0xe9426b8ad1106a))) (q (q (w 0x72c2ed8ad90746 0x8de31380f90972 0x27ac4cb90471072 0x3e439784b913d2) (w 0x26e40e587249c07 0x29c407c8e030a66 0x1b9425c87131a02 0x3f9a680c6ff07aa)) (q (w 0x380e2c984b90e7a 0xba446380f90e49 0x19244dc81cb1c06 0x104406984b91a02) (w 0x3dac7c0472587aa 0x52c3b587c914aa 0x211c07481331a2a 0x2d7c1d283a310a6)))) (q (q (q (w 0x315c2e18d731b6e 0x164c25c87410cca 0xbec150414b87aa 0x1b0c52a80011f02) (w 0x3dc0998d151eb2 0x2d7c424884701d2 0x12e42e18d731b6e 0x52c38a85930bb6)) (q (w 0x1c4c586853312c2 0x255c4b386e50dfe 0x25942ed86270c92 0x1044392895b12c6) (w 0xd1c81f400181a6 0x3e47e388db1176 0x12e4276873f19b2 0xa8634a823e8297))) (q (q (w 0x52c390908f11b5 0xbee2de830d0396 0xbec4678fc92049 0xbee37f86e505d2) (w 0xa8619b83470541 0x26ea208c6271f69 0x216c20847259d72 0xafc66c87e70cca)) (q (w 0x39944f44c578396 0x1c8407c872518ae 0x34063728e2714e2 0x271407c872118ad) (w 0x192446389b91376 0xbec680871305d2 0xc3437280d30972 0x1aaa17dc6ff0002)))))) (q (q (q (q (q (w 0x9ac3f14c578d2e 0xe1c51e82368fc7 0x176c15f8ad90fc2 0x1cbc25c81cb0c4e) (w 0x27a211bc0f9061a 0x1c9411b89b90a66 0x8dc463472594e2 0x192417489b91376)) (q (w 0xbec84a87250e26 0x437280d30dfe 0xa840989016846f 0x35ca17dc9050972) (w 0xf4c30547258972 0x35345db876b1a03 0xde41bf835504f6 0x3dc7f687fd10d2))) (q (q (w 0x25bc2c9872501d2 0x2c34299896105f6 0x1b941ea86ff0e26 0x19244ab8967061a) (w 0xbee2ed862712b6 0x2592392cae117c5 0x411b896305f6 0x416c46b400181a6)) (q (w 0x1d5a11bc59512d6 0x8fc1b6869320f2 0x24b455186770cea 0x1ca17dc7050e42) (w 0x283418d830f026a 0x3d7c5158cc31c07 0x2b643e08839074a 0x72c1ea84b9208e)))) (q (q (q (w 0x3bfa661c5db0c4e 0x380c43987c11462 0x269c39781370362 0xc6c08086270396) (w 0x219c68080729c07 0x28ac41f883d0f92 0xc6c1878bb71c06 0x72c1ea89a7141a)) (q (w 0x3b408085db0c4e 0x9cc1bd4d019986 0x19dc77f86b110be 0x1a4c1a8836d0452) (w 0x24b4397890b0b72 0x15ac2ae87050c4e 0x13b409b81b110e6 0x3fc47c857f134e))) (q (q (w 0xd4474086b086f7 0x15ac48585b90d26 0x10442e08665090a 0x28f43ff8a31108e) (w 0xdec515883f1072 0x3fc47c857f1a02 0x13b411b81491986 0x25ac0e583d51382)) (q (w 0x1c144fe80d3140e 0x8de00085950b7a 0x5da1bdd0470f31 0x1fa47af87ab0a96) (w 0x20e41d283a30b4a 0x2b6466182bf0f82 0x23e407f831d208e 0x283425c902f0aee))))) (q (q (q (q (w 0x189c0e583d5134e 0x286c11b89f10bb6 0x27f40698a0712d6 0x12e439e42378002) (w 0x1cc14f8ad08a97 0x2b641d2831b061e 0x424c31385db0396 0x310c3e0886319ea)) (q (w 0x176c31384b9208e 0x5ac2c983d50a96 0x1ce4d38a0d07aa 0x4d4782871d0f49) (w 0x169c18e8c4309e6 0xe941d1857711f2 0x12e48238ad91072 0x72c1ea89a7141a))) (q (q (w 0x152e4f885db0c4e 0x27c42a580ff20fd 0x72c7ca407380e6 0x281c03982368a97) (w 0x44b589fd01a6 0x1ce11d86b48003 0x34e7a085f9082e 0x8de31e85dd1ba6)) (q (w 0x14ec11b8be111a1 0x1c4c33784ed09a2 0x1bb431e82e90dfe 0x12e426b88350f42) (w 0x1cf65f08a708e3b 0x1bfc389871d0b7a 0x20d43d0863d0dda 0x231a38ec4b909ae)))) (q (q (q (w 0x1c7407c88d1046e 0x1bb437f871305d2 0x372a38ec63d0cde 0x17746e98b2f046e) (w 0x90c2fc42378c7a 0x1b3c3688c5f1e82 0x1e9631e866f0dda 0x1b5c2598cbd1e81)) (q (w 0x1bb447f8741116a 0x1aaa45ac63d0cde 0x17ec30484170d06 0x7040ff82010d7e) (w 0xc3439d814b0572 0x19bc75d8157116a 0x2bac41a87790f42 0x14ec25c84d71056))) (q (q (w 0x1c4c27684d10b7a 0x1e94174863d0dda 0x8f41b68dde8297 0x105c2c186b50aa2) (w 0x33640e085fb201a 0x236c3908aa30542 0x19bc25c814b1176 0x13b426885bd0a76)) (q (w 0xba431e86ed0e26 0x2a2c4248b2d0f4a 0x2e820a5c4b909ae 0x1cf2069c63d01a6) (w 0x135c41a87a10296 0x1bb43d287130972 0x52e000871d0c7a 0x1aac62f8697066d))))))) (q (q (q (q (q (q (w 0x20ec069849b0dae 0x3e47e388c71176 0x1c4c33782e90296 0x431e86ed0f4a) (w 0x182681289608297 0x164c6db8f4716e9 0xcdc15087e312de 0x317c1868609171e)) (q (w 0x34c4b086d70dbe 0x24144ad88bf1d9e 0x1e94389814b155a 0x1bb41ea84b90c7a) (w 0x3c120a5c0010cde 0x13542a2829f088e 0x160c7298a9f14ee 0x281c2fd900d072e))) (q (q (w 0x41dc47c81c10392 0x2a8c1508cd9061a 0x1bb425c84d10e42 0x24b44d38a0d0cde) (w 0x13562ca85bd0c7e 0x1ce7a080730bf1 0x1d042b586d70aba 0x160e31f866f0dda)) (q (w 0x286c81188f904ba 0x13564b583d509aa 0x17e2304c7052079 0x237238ecf410476) (w 0x120414c82f314de 0x177462f86a1047a 0x99c304871d0dae 0x27c47b884af0d56)))) (q (q (q (w 0x270431f866f0dda 0x1cf677b8a1a8c13 0x160c18687e38542 0x182426a80ff11f2) (w 0x25ac49683d506e2 0x6000814b1382 0x1bfc38990270a71 0x24dc49f86490dca)) (q (w 0x135637f87128297 0x14e632486e50a66 0x24fc29c814b1289 0x14ea000c001129e) (w 0x52e37f871305d2 0x14e614f829d13a1 0x2bac15c85838d7e 0x294441a882b0ef2))) (q (q (w 0x336418681c30392 0xf2c3908ac91546 0x24844cd90511402 0x1b9425c908b13f2) (w 0x2ba409346098c46 0x41241e5885d101e 0x282c50a89951e86 0x230c1f984b91402)) (q (w 0x162453a412781f2 0x2b245a08921124a 0x18cc37f88ff0d46 0xfcc37285bd0296) (w 0x23c245ac4d109da 0x36a24cac8f31e6a 0x22d44ca82a10ad6 0x182407f81270e42))))) (q (q (q (q (w 0x18cc2ef86230dfe 0xfcc37285bd0296 0x2eaa093c4d109da 0x12e484590510796) (w 0x20ce0e588328c13 0x3e44618a0302d5 0x26561e58b5e916b 0x182431984b9116a)) (q (w 0x1b942de814b024e 0xf5426884ed07e6 0x1740f38af0824f 0x49c82a89648c13) (w 0x13440a586230c66 0x1b9400083f309da 0x15dc7e341278b7a 0x38044fa48b585d2))) (q (q (w 0x28ae372891d0296 0x22d48458e651401 0x12e427684d11456 0x52a515c6ff07e6) (w 0xfcc27684d1116a 0xba446848b58dca 0x412441c8e7a94df 0x22d43198a6f0796)) (q (w 0x12e4315904d01f2 0x29d66a78226916b 0x29de4678fc92081 0x22d651588b505d2) (w 0x236c45d82a11f8d 0xf1473d4a2b85d2 0xcdc0fb869115ba 0x2c545374ac99176)))) (q (q (q (w 0x12e41748fc71592 0x29ba515ca2b0c56 0x20e451586331afa 0x41341ce888101f2) (w 0x28ae18684b90c56 0x39941748a771401 0x1bfc45a8a2b13d2 0x29ca45ac1270002)) (q (w 0x15dc5c74a2b960a 0x1c417488bf1456 0x22d44b082e9117e 0x2e82093c001024e) (w 0x1b9462f86d71b96 0x32245ac63d0cde 0xbc01580090906 0xa640e085fb077a))) (q (q (w 0x1aac35a8cd9047a 0x17442e98fc70442 0xba42b985630aee 0xdc425c84ed0296) (w 0x18f4389866f07aa 0x22d439d87a50dca 0x29ce1f98a2b89a2 0x1c47b28fc71e61)) (q (w 0xba458685bd0aee 0xfcc27684d10296 0x18f43d28a730dca 0x1362093c001024e) (w 0x12e41ce80f91e06 0x29ce49b82e9117a 0x24dc5398a2b128d 0x49e00083f3024e)))))) (q (q (q (q (q (w 0x1882515c4b92015 0x12340f38403078a 0x21cc6a6866d16b6 0x1a3c7af81b10ed6) (w 0x20c44858a3d17aa 0x15fc5b3856b1056 0x23e407681010e5e 0x1f1c25c908b01fe)) (q (w 0x17c47a18a070bb2 0xadc1878fd90c56 0xe7442e8b6d0d7e 0x28344d38a2b0fd2) (w 0x27c22f8c3d50396 0x3fc47c85f10aee 0x3c2a2f8c4b92116 0x1c7412180351c86))) (q (q (w 0x17747a085f70bf2 0x188633786ed0c5a 0x2a8c50d816b1755 0x1bb44d38a0d07aa) (w 0x27c42f889fd0cde 0x23e20b5ca070796 0x20e45458b630fc6 0x24b425c8595143e)) (q (w 0xc3450389f107aa 0x17c44fe862102d6 0x25ac4a784d107e6 0x39220b5c001024e) (w 0x3e8c50388990d0e 0x17e41cb86230c5a 0x3e6415f81c10bfe 0x20c43bc8aeb17aa)))) (q (q (q (w 0xc7426b88351056 0x286c35f88f901fe 0x2a8c36b81970aee 0x269c50684b918be) (w 0x27f433786ed07aa 0x15dc0b546218be2 0x21ce3168dd08fc7 0x281c31483cb13a1)) (q (w 0x70c0e48aeb10e6 0xa7466c882b0382 0x1cec26b86bf053e 0x269c50684b9032e) (w 0x27f433786ed07aa 0x23e407f86210be2 0x253c0b587e312d6 0xcda000c001024e))) (q (q (w 0x2b72093c23f0d36 0xd1c093416b859a 0x65e37d905e824f 0x5522f8c06b1a4d) (w 0x1c4512462180c2 0x1cee18083488d37 0x40d23f1c0711e6d 0x70c15b48998ffe)) (q (w 0x28ae52a8be2944b 0x133a392c72516ed 0xc2c06fc0df0abe 0x29a185c2a916b2) (w 0x146c77340a788be 0x29ce2da8eb28abf 0x403253bc5191821 0x18d48374aa38c7e))))) (q (q (q (q (w 0x2b463738e369593 0x3b3a4cec6271339 0x1bd483e4b158dce 0x2eae3848d4e965f) (w 0x31ea3d1c6350f45 0x8c46714c118716 0x310e25f8eea8463 0x3c7a1d4c3870751)) (q (w 0x145c7994c7b8e0a 0x33663158f429987 0x3dca671c72f1f4d 0xe247824d018712) (w 0x35f67b88e129a9f 0x268a272c4e51d99 0xf340f849a38c4e 0x34e37380d283e3))) (q (q (w 0x23da6d4c6251c99 0xcac5cb48f7873a 0x372e0988ff6972f 0x349a0f8c38903e1) (w 0xb740004dd180e2 0x380e37281969c03 0x38026bac5891ae9 0x1a5c3594e1385ce)) (q (w 0x1b40ab4e278936 0x199474886aa9c6f 0x286a721c411072e 0x393670988d72082) (w 0xb6c729d01f0001 0x12640044e4d9c9a 0x3f0411f44a38946 0xd0c378892d05f6)))) (q (q (q (w 0x384c7298e4d0687 0x2fee5668bfa8de3 0x2fea709c1c90575 0x2fee3fa87f714aa) (w 0x270481d85b31b4d 0x1c941bc4e4d93e2 0x317662e874e8e4b 0x2f62732c04d0841)) (q (w 0x22043e04bd980d6 0x9ec17b82169cf7 0xd6c1be837904ea 0x3cc7f687fd113e) (w 0x1bc439788d701f2 0xf542c9894f141a 0xf5616d800085ef 0x38044f88a1b05ee))) (q (q (w 0x55402e842085ef 0xbdc1a18000913f 0x1f40b040019c02 0x22f407988e080fb) (w 0x319c2e58e3485ef 0x2740c7210dca 0xf547f240018aee 0x670086f10002)) (q (w 0x21eac6e51b01 0x1d02000ce5305b2 0x19dc391861b0d92 0x3b0c346836d059a) (w 0xef216cc7090e42 0x3174279444f889e 0xdb2378c35b0b4e 0x244a62ecec31fb6)))))))) (q (q (q (q (q (q (q (w 0x1d3a489cc5d037e 0x1b7c34182d506a2 0xf14094861d15ba 0x28f452a8b2b09ea) (w 0x31aa62ec5930e12 0x6ec0df89350d1a 0x4c004839498d7 0x2c8c4eb4e01801e)) (q (w 0x164c7924e539436 0x27c459189c89d67 0x38e60e58e389d73 0x3a9c15d4ecd90a6) (w 0x27f4773c1cb1d9f 0x2502775c96b129e 0x29a429689cb1dce 0xc7477b4ee78e26))) (q (q (w 0x3c0e1ad87249dff 0x380c782c56f13a5 0x2b24158861c9e17 0x6ec0df892d1036) (w 0x18d40088007001a 0x235c53687128563 0x4c45264ac9956e 0xfcc5648f1f97c2)) (q (w 0xac416c8e530b26 0x431a8709156e 0x1b047738eea9593 0x394c1f985931592) (w 0x1c2455b82b105b2 0x22c2158c0010c6a 0x3c2c75c4ac980d6 0x18d43848ab70562)))) (q (q (q (w 0xc3c11842b18002 0x214c15f887d142e 0x1e8413a8acd1462 0x394e0ab8d270f32) (w 0x25bc03881cb0c56 0x3ae64e289531402 0x23a418e8ea7057d 0x44d985930afa)) (q (w 0x3b3e3608ece9d4f 0x24fc4dc81cb1d4d 0x52c4e94ea792b6 0x24dc31589629dcf) (w 0xff42008bde9dd7 0xfe42e343fd8b26 0x1e8451e88531656 0x164c1fe81570f2e))) (q (q (w 0x55c5308bfe87f3 0x170a1fec7a10ef2 0x15f41fe840190a6 0xfe62c98eeb07f2) (w 0x2a4c59583fb0b8d 0x3da43f087e9147a 0x1dac18e87251a66 0x24ec4a5894711c2)) (q (w 0x4b4099807100d2 0x289c2c9815102ae 0x9d46484bdf8b26 0x79c50282091956) (w 0x295462e87c510a6 0x12343cb879d0f42 0x1c434d8157090e 0x24dc4b3896312ae))))) (q (q (q (q (w 0xfe42c9857d17be 0x55c038893687f3 0x15f420087a107fa 0x13b47538ee707f2) (w 0xb6475c85930b7a 0xfe63978001156e 0x26cc1feca83136d 0x351443e4bdf9382)) (q (w 0x22a45668a31096a 0x55c13982810f32 0x18ac0e580711a4e 0x272c4ae89411392) (w 0x3d7c14e8cd690fb 0x28f43e282bb15e2 0x1e7413a827b159a 0x55c69387990f2e))) (q (q (w 0x27b4038862b0396 0x180c2b7894513d2 0x25ac541896097ff 0x1c24000887d17fe) (w 0x300e0e58c0297ff 0x27a44b08d4580e2 0x2ffc360856f128a 0x1c240008bdf10fa)) (q (w 0x1c472943f987f2 0x1e645f0487d8396 0x2ffe2b789f097bf 0x25ac4a789fd10fa) (w 0x188c3198f8b13a6 0xac4000872f07f2 0x18ac43e891c87f3 0x244440d86331506)))) (q (q (q (w 0x24b44808921120a 0xfe40088007001a 0xac438480010e5e 0x171c1fd8af087f3) (w 0x1f145498b2b03ce 0x1f9c3f48a3d18ba 0x22dc18e82bf0fc2 0x72c00088c90afa)) (q (w 0x164c0e58ecf0b26 0x2a0c16c88cd11b6 0x231c45d88c90c66 0x235c45f88bd119e) (w 0x438482b107f2 0xfe652681508563 0xaea43ecbfb06f9 0x247614f812d1a4a))) (q (q (w 0x34cc7dd8ae51ef9 0x247443e876b06b2 0x21f603380610b26 0xfe6260812d07f1) (w 0x3da415f81d11119 0x1c966998724949b 0xde2572cacd1db9 0x380c4e44bfb9a66)) (q (w 0x19bc0694e5393a6 0x14ea069c5dd1c6a 0x3a9e71a866f1dc2 0x1e8475cc8531659) (w 0x3b7603881571d9f 0x3a9a770c2751571 0x3b9e27685bd01a6 0x1bec55b8b231ca5)))))) (q (q (q (q (q (w 0x2a0c11b4e538c5e 0x18bc37d866f1d4e 0x13b47738e53046f 0x394e1588001156e) (w 0x177455b86311521 0x286a548c00113a6 0x24b431682d91dba 0x274c5ff8a911382)) (q (w 0x2a461588e530002 0x394e2b385791f65 0x1bec3178b23046d 0x2a444a789411d4f) (w 0xac40008ab709da 0x235c75388c89523 0x2adc27682b11522 0x2c8c3e142b18002))) (q (q (w 0x2adc37d86390002 0x2622548c2b10002 0x1c416c81571d9e 0x3a9e17189751212) (w 0x325a767c2e312a9 0x18cc7534edd86ce 0x25ea548c2b11522 0x1f0c5418ea785c6)) (q (w 0x454886330df6 0x2d0c1588baf0562 0x289c5f042b18562 0xedc2394a918b2a) (w 0x17dc38e86ad0ace 0x11ce2ee862d0cde 0x314a38eca9111ad 0x1e643cb8acd147a)))) (q (q (q (w 0x1c76158871c9523 0x27c45a1c0011e09 0x206a158c2b10e3a 0x1c00688df0afa) (w 0x15f445b471d8022 0x158c2b98e8e91bf 0x17743188b1a98a7 0x244c75c8a1a8c63)) (q (w 0xb9c09881510f42 0x15e448549138562 0x1b0478f4eb98ace 0x98c1134ee78572) (w 0x3c2e17389f084c7 0x3b9a489c2b11226 0x3b9e0a88799159a 0x1e5a792c2e71685))) (q (q (w 0x169c5f08f1f1d6e 0x3c944894eb786b6 0x15e47ea49138562 0x18045f44f258ace) (w 0x1d1c1a8868315ba 0x164c62e86b9145e 0x180652a8a3d0e12 0x2fa62b7857711d5)) (q (w 0x1f4a0bfc17f018d 0x1f4a62ec3110642 0xae2798c315064e 0xb9c46b4f33853a) (w 0xdfa158c2b11226 0x8ae18d82bf0456 0x37ca46fc31d11bd 0xa0410549138742))))) (q (q (q (q (w 0x3c009838e9e6b 0x3cde1dd83b7087e 0x274c15880f11445 0xe2c2794f438002) (w 0x11b441244f38712 0x209627c8aa11322 0x3d1e03183cd1465 0x3ba457683591df5)) (q (w 0x164c2438ddd097e 0x3bee3b18f789dd3 0x18827a4c4430811 0x4cc7a346218266) (w 0x13d412d8a2e9e8f 0x25aa412c8251542 0x3d7e1738a2f9e86 0x23ba401c8030415))) (q (q (w 0x38d42948f658afa 0xac40788a2f0dca 0x285c77485c69ed3 0x3dae2c98d051526) (w 0x3d6c15981c317f5 0x34147b587fd0f8e 0x1d8c3db876b0b26 0x2caa159c0f501ce)) (q (w 0xaca1c5c3890716 0x1c4412862b0266 0x239447088e911e2 0x28f452a838b0afa) (w 0x164c07a80f10c06 0xacc4238b2c8567 0x3da471a852d046e 0xac451786e509da)))) (q (q (q (w 0xace51782e31ebe 0x2cb60008be91391 0x28f452a8b351d65 0x2cb42c98b5d0b26) (w 0x28bc00082b30f86 0x2092159c2b101e2 0x38d2412ca3d14aa 0x2572596c6e50a52)) (q (w 0x41598b358afa 0x20943cb815497f7 0xde41aa8d4c9d67 0x1ff43e38c271eb7) (w 0x29543008f6b03ce 0x3d6c1bf4601947a 0x180630087f51eb7 0x2b1a7afc7ff06f9))) (q (q (w 0xc442e18d331a9a 0x4cc4d286010642 0x8dc0388eeb1d66 0xb8c1738955126e) (w 0x164c4ab896709da 0x14b453486030c66 0x3bc07286e51c6a 0x2cb44b08bfb11c6)) (q (w 0xac4517800112ba 0x1f2440142378566 0xb9c4a942b38ffe 0x8dc2be88fc8623) (w 0xb62300c2b101e2 0x8dc300863318d6 0x3a044e446019e86 0x15ac83885b89007))))))) (q (q (q (q (q (q (w 0x200c2de812711fe 0x23ac48a86fb09da 0x8dc4eb82b101e2 0x49e30080011e86) (w 0x159c158c5790c89 0x200e31982d88c03 0x49c482896f145e 0x12fc27a4237846e)) (q (w 0x1d9409b8990945f 0x2fee11b88d6958f 0x1daa740c6c1056d 0x3bfc45b4f43853e) (w 0x23047b5c57d1ed3 0x2cb446688bf05c6 0x411b88c911b6 0x22ec4014f7397f6))) (q (q (w 0x8de11b8f7317f6 0x200e0e58c1d137d 0x21ca58bcb17057d 0xc745114bfb8dda) (w 0x18fc73a8e0e983b 0x39d6377866f0762 0x1c0419e8edd1265 0xd9c10e433d925a)) (q (w 0x1e645668a60843b 0x24ce0788fcd1e3e 0x1a4c5a084770d61 0xdb433b823d1d72) (w 0xbee17d8705125a 0x293c15c4edd8dde 0x1e643cb8acd147a 0x2a426fdc0f11bf6)))) (q (q (q (w 0x3c44fe8fcd0396 0x1bbc46b84730262 0xb7c170894f055a 0x286c2c9857d11f2) (w 0x2a461398b5a88e7 0x1c1476e85670b71 0x1d9a2dcc5bd09da 0x360c2ff4f1f8f42)) (q (w 0x3dce1a1896a9b07 0x3de6458806d1381 0x6fc21f84c50dc5 0x16547734f81837a) (w 0x3c9474f80f10262 0x3e0417482a10ace 0x1bbc39086f90af2 0x159c7694f25861a))) (q (q (w 0x3c94769c8ff0cee 0x16f437784ed1f02 0x3c962bc86f90e42 0x19de33b823d0d61) (w 0xc0433b857d0691 0x1dfc23b86f9192e 0x19da7c0cf250d26 0x1a4c3bf4f9588ee)) (q (w 0x26fc3608b2a9f4f 0x217c42a8779147a 0x1e5c51e8a4e9f53 0x3f063248b229f6b) (w 0x34960788d251e19 0x1c4a142c24f0509 0x218457847a58f4a 0x2f2c0ab4861984a))))) (q (q (q (q (w 0x3f5618e80f11797 0x38d25ebcbd70815 0x2492771c6ef1dc6 0xafa492c1bf09fe) (w 0x35747fd4e1b9c36 0x2d02198c33118fe 0x1a4c382823f1f2a 0x3f662d68c669f2b)) (q (w 0x22b27edcf4b1381 0xe842f74fed8942 0x40363158ff7839a 0x3b9a80bc49b0849) (w 0x35c09050238262 0x40be0e58fd4a04b 0xe4a81ac7991dbd 0x1b04757503d887e))) (q (q (w 0x41062d38f44a07f 0x411e37c8d3718a5 0xdb2807c695201d 0xc34102504996fe) (w 0x121c21742058dde 0x123478d504d891a 0x1f746a6504f8b86 0x415624387dca0a3)) (q (w 0x3cd282fc27506f9 0x19942084f3580de 0x41c61ac905ea0df 0x9606682470049) (w 0x400a83bc28b044d 0x21c20f4345868a 0x14bc0438426a007 0x41f62978e0ea0f3)))) (q (q (q (w 0x26464c88135158d 0x3272563c0671a29 0x19c5534c9d80ce 0x28f432785c6a0ff) (w 0x2024786464f94aa 0x424e36089bea117 0x4256190827b06fd 0x1a2a344c6890e8d)) (q (w 0x7bc27c509783d6 0x7be50f83cb0d7a 0x181c305887b212d 0x13be26084ef0eda) (w 0x207284bc35f0e9d 0x1ae425f87b9115e 0x2bac51e8a1f03de 0x280a0f7ca551a0a))) (q (q (w 0x364a3dcc6571b52 0x36a461287d704ae 0x9cc35a47b98f72 0x3d4073876c9b27) (w 0x191c1d88420a133 0x2efe1e58bbea137 0x2e942d386b9143d 0x31725d2ca55147a)) (q (w 0x13c20e509d934a 0xc741bc509f884e 0x428e07383f8a143 0x429624d84a50011) (w 0x13e2853c0f50ed5 0x3aa2854c13307a6 0x373c3dd4ea98982 0x1c8c39d47bb8796)))))) (q (q (q (q (q (w 0x219472447238d26 0x373e108842690cb 0x1daa1b0c36117ed 0x2612602c9a5180a) (w 0x3ea2724c2e905c2 0x8c260ec3cb183a 0x2dd46eb835506b2 0xe6c2be88f9063a)) (q (w 0x286c60e85ef0822 0x176c39785950b72 0x253c50386270396 0x2e965d28854983b) (w 0x27044fe8c1d12d5 0x307672482e913e2 0x11846eb84bf19bd 0xb8c4bf4995932a))) (q (q (w 0x253a724ca0719bf 0x3ab44604baf975e 0x42ae75389f09f53 0x3ea2856cead11ad) (w 0x2ebc60e90ad05c6 0x27025d7ce492156 0x24da5d7cbaf1762 0x22fc4b0895b1d5a)) (q (w 0x3e047694bb192ca 0x1eea724c6f909da 0x1a44238a3d15d6 0xf2c59e85c700c6) (w 0xc7438e82048f77 0xd445a0858916ea 0x1be47928c970d26 0x8165d780010b72)))) (q (q (q (w 0x2334038902f1ec9 0x307410289e9128a 0x7bc5ae4205975e 0x176c31287bb091a) (w 0x24ec45e8c0712a6 0x7be2768949128e 0x22dc74f831d1329 0xe6c2be85670af2)) (q (w 0x164c5d284110bde 0x233c46d85db0396 0x3ab4314872f1186 0x3f542be88f28b73) (w 0x27dc46881cb00e2 0x41020f7c1ef0b72 0x1eee1e585b980e2 0x27ac4a289f5119a))) (q (q (w 0x30745d7820503de 0x8162be88e883df 0x3c41024995a05e 0x1dac7dd8724974b) (w 0x21f448e827504f6 0x26f44ca8067174a 0x164c46381cb1316 0x28ca392c9b7138a)) (q (w 0xf4e099806107a6 0x39244e285930e4a 0x231c48889c106e2 0x26e449f89bb136e) (w 0x7be5d781ef183a 0x10bc392c4bf16c1 0x2ec243ec0ef1a2a 0x253a0f7cc1d03de))))) (q (q (q (q (w 0x15bc0f7499585d2 0x7bc16d88d683df 0x3ba25d2c1ef05ba 0x28c451e8a551fee) (w 0x21f40ab87990f2e 0xb5c4c28a33025a 0x286c59e8487091a 0x189c03883430b2a)) (q (w 0x27f44a788f90bb6 0xf2c4f889a7141a 0xb745d281ef0afa 0xb745034ba583de) (w 0x2ae25d2cba503de 0xb744e04baf86aa 0x7be2b78ba503de 0xcf64b5833d08e5))) (q (q (w 0x288a239cedd1d85 0x11cc50d896b1dfe 0xcf60f7833d130a 0x4c475b80ef1d65) (w 0x164c16d88d700e2 0xb5c4c283431436 0x23e44a789a70c06 0x27040f7833d0afa)) (q (w 0xb7411b40ef93e2 0x3bc37d8633069e 0x220440a40ef83de 0x3bc59681ee867b) (w 0x3be0778b4303df 0x22e21a1c1e71ce1 0x2de4113434f8282 0x1c9c3948bab0c32)))) (q (q (q (w 0x1a342348f390dae 0xc7c5be447386ce 0x1c2c2d88a96902b 0x2cb616e89669173) (w 0x2400780131acd 0x145c71485b50a1a 0x240c37489170986 0x38c07c80f1139e)) (q (w 0x15a47158ce69687 0x13ac71483b30776 0x23d437484c30a2e 0x1fcc07c80f1139e) (w 0x5040a1814511a6 0xba44694b7d81c6 0xb744b38b7d1686 0x2df650a89df0e16))) (q (q (w 0x2e9681c86331b01 0xe746f986c115b1 0x27e256cc1cb0c56 0x26f44e78ad9202a) (w 0x252c5d285210a2e 0x2ec650a865905ce 0x2cb2603c51d1b01 0x28344ef8b7d1762)) (q (w 0x1ba47e04b2d9406 0x216c4488d9e96fb 0x196c32a81cb19d2 0x2b5e56b8cfe9763) (w 0xd1e33e834711fd 0x3c00480130fe5 0x377c64b85b5183b 0x23d42bf834706da))))))))) (q (q (q (q (q (q (q (q (w 0x1e645668a8b1e7a 0x2b6403889f902ae 0x3e43858659124e 0xf521a3cbb31422) (w 0xd1c4de85210c92 0x38e21a3cbb31422 0xa6c165885f1686 0x177c0e58e5b19d2)) (q (w 0xb9c4a5870b13f2 0x284214dc2dd12ce 0x18f44fc829b1762 0x1ba42618b6f0c46) (w 0x259c4c08347139e 0xb9c16e82e31296 0x277c50a8603141a 0x27e214dc8d3165a))) (q (q (w 0x147450642cb95b2 0x23d65208d9e868f 0x249e26185130a0d 0xa6c4fcc2e91419) (w 0x29541ad87488537 0xb2e1658966965b 0x1ef44e784b717dd 0xf6409489270a0e)) (q (w 0x16f4385851b0a1e 0x18f4165894a9687 0x19641738e4105ba 0x174c4e780f3141a) (w 0x27e446987bd0ade 0x2d0c4de85bd13be 0xb2e4ef89f911a6 0x277c1658347189d)))) (q (q (q (w 0xd1e3478c808597 0x22223dec6cb0a0d 0x196c32a8731165a 0xb8c4c08a110cae) (w 0xb2c596ca0d13f3 0x2cb414d42cb8536 0x158c2b98c1c965b 0xb2e1658b2d1687)) (q (w 0x27e240ac35b1029 0x35ac1c749f99686 0x16bc4fc8a0c965b 0xb2e4ef829b0596) (w 0x29fa4fccb2709ad 0x196e2cd86570cb6 0x27b25a1c0f902a1 0xa6e14d82cb0cb6))) (q (q (w 0x10c425286a11e01 0x113404d49ed8432 0x2ec60a082d48137 0x2fbe07f8dfd16c5) (w 0x278a60ece3d07dd 0x6fc3714c8185d2 0x16416a4ce7837a 0x2574000895e99d3)) (q (w 0x37f62d68fa09acf 0x420a71cc2e313c5 0xb8c4e94e4985c6 0xb8c4964e5b8ade) (w 0x3ade1ec85069d67 0x1c4578824f0415 0x18342ef4ec38396 0x3b4e1ce8cfe8c1b))))) (q (q (q (q (w 0x3c3276ec47d0d61 0x471c49ad935a 0x146c75b4e399cb6 0x2e347864eb78b5e) (w 0x1e645c6cacd1516 0x2ae413b8cc89dd3 0xc544e083991e42 0x12f425d82b91d6e)) (q (w 0x3e6426b86c1096e 0x1e745668a8b0f8a 0x11840ab8c8d0f32 0x269c2bb903b11f2) (w 0xb5c4b580f900d6 0xb2c71c870b05c6 0xb8c4588e5b0002 0x7a466a820884ef))) (q (q (w 0x304415c87dd1e62 0x135c36086b90976 0x2b345458a550f8a 0x1e5c3ce839f0732) (w 0x3e40ab8c8d0f32 0x175c28d89c100e2 0x40ec47c84610b5e 0x127c16b896b0aee)) (q (w 0xb2c2b182770352 0x286c4d38e5b0002 0x253c71c82e31cee 0xe4a13bc2e305be) (w 0x3adc6bb8f091ad6 0x1c2c28d849907b2 0x41ec50342cb8b5e 0x40ec16589c10c52)))) (q (q (q (w 0x24b43118e5b09a2 0xb7c4a788d704ee 0x27042168e3905c6 0x9dc311903b0596) (w 0xb7c496894f11ae 0x369a13bce3905c6 0x3db216fc51b0b5e 0x247d6838f1a76)) (q (w 0x10b628d800f0026 0x127e6a880011d1d 0x191213bc2e104ed 0x16bc70c4cc98952) (w 0x1ef636287bc9b4f 0x3522367c6cf1935 0x15642dd4c9b80e2 0x17ea2acc5090a1a))) (q (q (w 0x3a4a70cc3b10c8e 0xe3a71cc69907ca 0x54272dc1450286 0x278200dc1550036) (w 0x3424f0c27b0646 0x33e273bc4b30522 0x366c0a881570076 0x3e1402c8f2899f3)) (q (w 0x28961948a2480b3 0x3a4e36686e11c51 0x135c01d801f1821 0x3c960a8815709ba) (w 0x132c155814301c1 0x1c4c6fb85069e53 0x18bc2fe4df78a3a 0x3cf68358d7a9e63)))))) (q (q (q (q (q (w 0x82a7c0c59516e9 0x350e140806f1a86 0x3d427d4ca5713ad 0x215450289bf1fee) (w 0x18942ed87bf0fc2 0x30ac65084f89fef 0xb9c4a04ca1947a 0x13bc07a8912a02b)) (q (w 0x13e475784710d82 0x3fdc51e8aeb1856 0x1c40e5886103da 0x263c18f82e71282) (w 0x1d0c17488c9139e 0x27541e586250bb6 0x11c63e189cb208e 0x361c75785470f71))) (q (q (w 0x11945188a3d15d6 0x5545eb87990f2e 0x18942ed86031466 0xb744ae44ef8796) (w 0x232409884710a8f 0x1b5c27f447185d2 0x1aca3dcc6ff150e 0x18cc34684b50522)) (q (w 0x25dc18f8d431152 0x24541a8836706da 0x27543dc81cb0c56 0x151c17482ad046e) (w 0x11c44e682e71282 0x40e40a544719396 0x273427683f30c66 0xf2c5ca90148297)))) (q (q (q (w 0x232423889c90296 0x1eec4a0414b85d2 0x23240a589d705ce 0xc7c5a6447185d2) (w 0x2754489c5930e2e 0x273417482ad046e 0x11c43e189d70a8e 0x39fc3df44718296)) (q (w 0x1de442c88028a8f 0x19946cf8895111e 0xa0445484b50d6a 0x72c2a3820b04e6) (w 0x2754319831f0e2e 0x25dc16e895d046e 0x1c40a589d705c6 0x11c44e482e91192))) (q (q (w 0x4102238c9cb0c56 0x1c423889cd0796 0x52c4eb82e91192 0x2984757414ba02a) (w 0x1e643cb8acd147a 0x283a238c0f102a2 0x2e7c4ad89371dd6 0x1af432e454792ba)) (q (w 0x6fc30e480395b2 0x16d43224a618376 0x2cb273fc5b7150f 0x6d4291841d00aa) (w 0x2e8202ac3df0e0e 0x18f437385fd1c16 0x1b9c3218d80965b 0x3fde3738d809c17))))) (q (q (q (q (w 0x22ee45d82e91259 0x175a5fdc66f17f5 0x3476550158a3e 0x1432765c1bf0376) (w 0x1c2c0a08a771b8e 0x100a6e3c5190986 0x41066c890398792 0x31c2823c72118bd)) (q (w 0x3d52638c1bf0372 0x6e477a4f5581da 0x2be47504ef5837e 0x36262c48d8895f3) (w 0xfba835c3ef0a21 0x16c480a508388ea 0x6fc0dc8612a02b 0x24146b082c48c27))) (q (q (w 0x339c21c872c9ac3 0x130c11286fd1986 0x200e07c8802a157 0x1cb2856c5b11811) (w 0x339c11290ab0b56 0x3582396c6fd0986 0x6f4186831f064a 0x141a6b0c1b9001a)) (q (w 0x1daa855c6fd0a3a 0x60a857c0e901ee 0x1c479750b18a2e 0x42ce2d890aa9e5f) (w 0x90272cc2a31cb1 0x16ac71e42418476 0x55446a8156a16b 0x42de08b84ea91ab)))) (q (q (q (w 0x408a85cc0e70ec5 0x1bfc59150bb81f2 0x290439c4b238dd2 0x192459150bd8fee) (w 0x18e41ed8d6c9647 0x3ee65208fb88c73 0x2b345208b93137d 0x3ee65668fb89727)) (q (w 0x33ea5f7c32b17dd 0x247285fc5db0c4e 0x134a860c0e70396 0x2a265458a311512) (w 0x82a861c2e71435 0xf941a350c59792 0x8ec12281b6a18f 0x215c50d41b78432))) (q (q (w 0x17d62fa84ea90af 0x1bfc864c63d1505 0x15c47ea88fca197 0x70403882e31312) (w 0x2c8c4e250cd92a6 0x3312866c8db219a 0x15ec286890308f6 0x55447e81290ad2)) (q (w 0x1e645d384c31faa 0x286a662c6ff00e2 0xc7c7dc50cf974e 0x3f5447e857d143a) (w 0x70466290cf21a3 0x2c8c4e2895300e2 0x2e9a662ca1b11b6 0x254c03881c121a2))))))) (q (q (q (q (q (q (w 0x286c46d8b23138a 0x1d9482785c8974f 0x55455380e70266 0x2e9c3cc884902ae) (w 0x26bc50a8cc513ce 0x2c8c4e2895300e2 0x286c86689f511b6 0x33161d88e78974f)) (q (w 0x40d2827c31f1795 0x236c4e2807121a2 0x7044c4851713ce 0x433617189530a5a) (w 0x2e9a867c63d1651 0x383a5d3ca1b219a 0xc7c6064cc5998a 0x124c3b08c12a19b))) (q (q (w 0x434685284268ec3 0x2e9e50d82e9174d 0x434e2c884871785 0x2e9a858c4c32161) (w 0x215e4eb88572186 0x3cda5d3c70b1d6d 0x35e4286855108f6 0x14226bcc7070986)) (q (w 0x552861c47d0902 0x332a86ac0630082 0x2f245784ccb8286 0x15a40044bc980e2) (w 0x176c6f950d78af6 0x35be37b8d6ea1b3 0x61286dc5dd0279 0xafa86ec0d701b6)))) (q (q (q (w 0x5c286fc0f10656 0x131c6b741718aae 0x170c23284949adf 0x26946a644958b92) (w 0x43660e590d8934b 0x3cc2870c5ab1ce5 0x2cf2798c6e70bba 0xf7c7b650e380e2)) (q (w 0x42de1d990b69edb 0x31423d2c63d0f49 0x2122628c6bb0d82 0xea27a9c8531ea6) (w 0x35403080710896 0x32740ab817b09ba 0x1e7c3d58ae902a2 0x2a9445a43a981e6))) (q (q (w 0x14843248e408897 0x42263729088a1cb 0x439e01880d90721 0x1d4c167861118d9) (w 0x1d62308c5b10eae 0x42cc874cda3059e 0x184436c8e4b15be 0x16c428e86ff032e)) (q (w 0x37dc3ac46118e1e 0x1b647258adf059e 0x1c3c2d8851d0dfe 0x37de7e38c8c8e1f) (w 0x256c5cf857500e2 0x191431e864912ba 0xb3c861890321c2 0x2c3438787570ea6))))) (q (q (q (q (w 0x16c428e86ff05d2 0x2b7a387c2e7126e 0x1b1c875c6cb1172 0x1c3c877cc0721db) (w 0x3e3c82f470f8a3a 0x346c6f48cb90f9e 0x21243ff87a11482 0x255c2c485c310a6)) (q (w 0xb3c285505f92ce 0x24dc4aa905f0eae 0x2c3436386cb1566 0x1bfc38982e705c6) (w 0x2dbc4ae870f12c2 0x321414888a6a1e3 0x199424284930d6a 0x290442987310b92))) (q (q (w 0x1e643d0896d0e2a 0xb3c41b8cad0eae 0x4a428082e7126e 0x1c3c4b089050dfe) (w 0x149445f852112b6 0x353469150f3a1e2 0x121c3ee8ab91a47 0x37a42e48c9f091a)) (q (w 0x29043fe885319e6 0x43d63cc879f0f42 0x337438c8f670e61 0x21bc2468487103a) (w 0xdf266eca411516 0x1ffc6f48f679f1e 0x353466e85c910a6 0x413266eca4119e6)))) (q (q (q (w 0x2124826c5c9193e 0x4bc3b5876d19ba 0x32e46578cf7106e 0x4c47fc4cdda1ea) (w 0x14847fcc95f19ef 0x259c4ab8cdd12b6 0x16f426881490a7a 0x43d64b585210a7b)) (q (w 0x43de8388d290fa5 0x1612818c6792061 0x398a87cc4310872 0x164c6674e638c86) (w 0x34ec1ec8008999f 0x11dc22886449a77 0x326c2e350fb8aa2 0x43f613780b89937))) (q (q (w 0x25bc87fc35b0f65 0x440e19290fea203 0x321a882c7ff1c61 0x14c456851078502) (w 0x18f45b75109846e 0x1b8c306850ca217 0x1be455982c7059e 0x145c4b68b6f0e42)) (q (w 0xac2163d10b0986 0xb1c6ef8c970b6a 0x2e02158c96d0df2 0x26343008fa70b12) (w 0x14c44b088bf046e 0xac44af85290a5a 0x192c0f742c792da 0x2acc16383d51c46)))))) (q (q (q (q (q (w 0x7be158895f12da 0x385431e872318bd 0x24142be8601192e 0x7bc4b687210df2) (w 0x377c64b8a8683df 0x241433d867d06da 0x2e3c6e842b18df2 0x9cc0e08629161a)) (q (w 0x439435a85fb12b6 0x15fc6e989650c7a 0x16d487d864508aa 0x24dc37c8ddf192e) (w 0x323a158c2b105ce 0x2c341cb82c780e2 0x25744ad863d0bf6 0xf52306c2e7126e))) (q (q (w 0x359c30685210c86 0x1dfa306c96d03de 0x15ac32285b70d3e 0x1834471857f066e) (w 0x7bc6b3890511fe 0x9b4113460d92da 0x377c3bf83010cf7 0x31fc39d82b08cfb)) (q (w 0x19f473f857f12ba 0x241447f860d0486 0x415c4b681ef1ace 0xac410e82208563) (w 0x90c33e8e7f0afe 0x241482b88ff0c1a 0x25b40f78d670df2 0x39fc7d386448563)))) (q (q (q (w 0x2c32306c57f0ad6 0x256c5cf88e3058e 0x359c4ae90e50c1a 0x24dc158896d03de) (w 0x15ac32241ef85ce 0x183617389368563 0x25b426890e51acd 0x1bfc7e0467d92b6)) (q (w 0x25744ad8ab30d3f 0x21f42f1467d8cfa 0x438c51985c3091a 0x22fc471846100e2) (w 0x1e94298857d0c02 0x259c4ab86290796 0x7bc4b785931566 0x13b46b380ef126e))) (q (q (w 0x178e33e83f312da 0x3bc2f1910912c9 0x13b46b3867d07e6 0x39022f1c2e712da) (w 0x128432246018c96 0x21f625690748e47 0x2e7c3128ad71bb1 0x25b4332866f14c6)) (q (w 0x88435048ff87e6 0x37641cb8ce294c7 0x1c44b68b051916 0x2a1e17389370cfa) (w 0xb9c49b80711609 0x11e45314ad78cfa 0x9cc35686b505c6 0x18f42fd81c11a4e))))) (q (q (q (q (w 0x322c1cb8b9f116a 0x180c31488ff15ae 0xfcc0f7896d150e 0xb9c49b867d00e2) (w 0x238c0a48fc709a2 0x298e001812091ff 0x387c49183ef1a06 0x130c28b86fd0a1a)) (q (w 0x9c0d6802c9247 0x229c85882e3204a 0xfbc249839708fe 0x15c8418d0d0812) (w 0x188c03885bd078a 0x20dc3ce8bd51c82 0x1e942b389230252 0x2acc1f981491c6a))) (q (q (w 0x23fc4ae85170cfa 0x178c4af82e7126e 0x40943c4402d92da 0x141c2c485c2950f) (w 0x20dc3d08853005a 0x1e942b389230252 0x257428b84c31c6a 0x2acc4b6814911fe)) (q (w 0x257c37e867d07e6 0x2c3417389370bc6 0x17ac5e88208805b 0x19942ec827303ce) (w 0x1aac48786b315ba 0x15fc15845eb8c66 0x12145a342b18d1e 0x342c3a048ff8bd6)))) (q (q (q (w 0x205c33283510ffe 0x83459f8bcd1cfa 0x2e7c47f83c50a06 0x25741f989631dd6) (w 0xb9c49b80710a2e 0x1b5c71a8525117e 0xac448785d90dbe 0x257c01686331566)) (q (w 0x376c4b6867d0bc6 0x140e4b6802d0562 0x203c2f584850a8d 0x19945e68b57078a) (w 0x2e7c48785d91d4a 0xac44ae89631dd6 0xfcc2be8633116a 0x1c40168173068a))) (q (q (w 0x140c4aa82ef117e 0xb9c49b867d12da 0xcfc482844a8563 0x25b42be896d005a) (w 0x39a432242ef805a 0x15fc453856b0516 0x18f418683370ec2 0xfcc4828517116a)) (q (w 0x257c01682e7126e 0x25544b6867d0bc6 0x2acc3d2905705de 0x336a177c96d05ce) (w 0x3b4c85f8345942e 0x2bac4268a050fbe 0x2f543e48a8b1462 0x18a440b880f101a)))))))) (q (q (q (q (q (q (w 0x28c476a865c8897 0x3f740ab87991516 0x140e3ee842f10e2 0x140c6558a8d0fbd) (w 0x2cfc243848d079e 0x13445cf844b0a8e 0x18a41f9896712ae 0x2cd449b807112c6)) (q (w 0xb417381ef12de 0xbbc15889650cfa 0xb67678b0d12da 0x37da0f7c49d1991) (w 0x25b41f98b9f0aee 0x22fc33e80710bc2 0xac601689611832 0x2584158856f12b9))) (q (q (w 0x1802158c96d005a 0xb44b0896d0a3a 0x359a158c2b1126e 0x25b415882ef8ade) (w 0x25b2158c02d12c2 0xbbe016896105de 0x1bf428e8ab31c75 0x2584158896305de)) (q (w 0x3dc693402d805a 0x15d432241cd839a 0x6842b28da70563 0x33cc07b8f1885df) (w 0x38dc0aa8caf1dca 0x1d24343857112ba 0x1fe452a8a410f36 0xd6c1be87f50fee)))) (q (q (q (w 0xb44b389570e2e 0x22fc17788a700da 0x1022225c9651832 0x1e6c5cf81551586) (w 0x1ba43fc895d1022 0x2b4471a837d0d96 0x1b41f986fd0896 0x306445f82ef114e)) (q (w 0xa04306444b86b6 0x25bc17788a70896 0x43fa225c9550e1e 0x1c3c4b7844b1332) (w 0xb8c225c02d12aa 0x392c6d190b28a07 0x16c428e85478db2 0x17ae3738e3a8bc7))) (q (q (w 0x1ad435982490cf5 0xf3c20446018602 0x1aac14486a08cf7 0x1e962c48b4c8cfb) (w 0x203637c8c63121d 0xc1a40bc32f0705 0xb8c4b540df81be 0x23fe2908e22909b)) (q (w 0x257425c8fc717d9 0x1ad2491c8bf12be 0x3fe445f467d8cfa 0x2a365348aad0a42) (w 0x36ca556c3c514e5 0x31fc3f54ab3894a 0x156c37147eb8512 0x36606b80d90a16))))) (q (q (q (q (w 0x35e406ec0dd0dc5 0x130c06c84eb0aaa 0x3662ee87070de6 0x3e922adc707218d) (w 0x2b5e79b8ac38ce2 0xfba06cc00501b1 0x43f2582cd971cae 0x18c3b244838906)) (q (w 0x1c2c6dc406380d2 0xfb259fc523166b 0x40a02ccf8500b2 0xf247904b478e0a) (w 0x1b5451d4b57879e 0x26647e38c209703 0x7bc2b0856512ba 0x21344aa87171832))) (q (q (w 0x22525cfc96b005a 0x3f1c09487351bf2 0x1594739895d1332 0x1c5c60c88bf0ac2) (w 0x112a5e6c6fd005a 0x256c3898bd18c46 0x191423a84990f7a 0x2e7c4af86fd179a)) (q (w 0x25544b5845121f6 0x22fa24cc5d1109a 0x20d43d08c1917c2 0x37aa5cfc4b909ae) (w 0x2f364b590fb0baa 0x15944ae8fc7173d 0x25ac4b08c190ac2 0x2e025cfc96103de)))) (q (q (q (w 0x420a610c47908ea 0x256a631c3f3174a 0x395c6cb8c63179a 0x2e7c4af8c210c8a) (w 0x174424c896f0df2 0x25ac22890fb12c2 0x39cc20990f28933 0x365c4b586f921f6)) (q (w 0x104c68f90828827 0x126487d8e571b2e 0x25aa209c96b0df2 0x9e43ea45d1974a) (w 0x10bc1be8cf31bd2 0x9e63ff8a411b1e 0x2d8442988490b22 0x24da5cfc4b90b92))) (q (q (w 0x12cc4ad88f7203e 0x255c4b28b9f114e 0x2554016848512ce 0xd442a28499109a) (w 0x15544b586f90eae 0x257c4b58ba521f6 0x9e44244b9f8826 0x12cc45385c910a6)) (q (w 0x17444b2898d07a2 0x12144b38957173e 0x151442689550932 0x155437c875706a2) (w 0xb4209895f21f6 0x1a9c389427992d6 0x1d4c13c895d0dd2 0x155487d896b0df2)))))) (q (q (q (q (q (w 0x104e37c85ea84f3 0x174637c86a70ea5 0x25ac209827912c5 0x26645b885c884f3) (w 0x43d430646a78ad2 0x25742de84ed0a76 0x29ca5b8c8bf005a 0x25aa5cfc3c521e6)) (q (w 0x18a46864bcd8c1a 0x347c4b28b9f179a 0x2dc44af852112b6 0x212c40885d1117e) (w 0x1be43ab83510d4e 0x12142e490fb0aaa 0x25ac016849904f2 0x25ac60c884d12aa))) (q (q (w 0x25545aa849884f3 0x9e44b78717109a 0xb213cc96b005a 0x17464238a551906) (w 0x1a9e22882790e45 0x39541a88e3105d5 0x214c2e887ff12de 0x9e4322884d12aa)) (q (w 0x172445f896b08a2 0x229a2e8c499090a 0x141a2e8c5d10d4e 0x257c37e86a78986) (w 0x43ec45f85310ba2 0x1cbc24c85bd0b02 0x191423a896b005a 0x1a9a298c45104f2)))) (q (q (q (w 0x283a2e8c6fd0a2e 0x1a9e038862111aa 0x256c353864b126d 0x16140b984d112ae) (w 0x212c40888530f42 0x11d42e8895f0b92 0x16f413c85810c8a 0x121487d872f08a2)) (q (w 0x25ac01684990a62 0x1ba4389849b0c46 0x16f413c85810c8a 0xb424c872f08a2) (w 0x376c4b2472392d6 0x24dc35386291dd6 0x1bfc3918a6905ce 0x214c42587a11022))) (q (q (w 0x14c42e8895f0b92 0x11e423a84d102e6 0x9e432285810b0a 0x114487d848512ae) (w 0xb424c85bd0e5e 0x19cc7d2427992d6 0x11d42e8858088f3 0x319a24cc4510872)) (q (w 0x405c32245319cfe 0x14222c0c9051a76 0x20c6e246a79a76 0x10d621884348e47) (w 0x227246ac7031681 0x16dc46a489d852e 0xb44b548d58d26 0xe642694b418e5e))))) (q (q (q (w 0x156e316855a96ab 0xf5a344c6890e95 0xf6201840d007a 0x134a1ebc2790bad) (w 0x40a3a5c0f71822 0xfac7044b718e06 0x1ec1ee909a973f 0x287c58c881c979b)) (q (w 0x2cf258cc5930d0a 0x143428583c50b12 0x31fe2c78ab898c7 0x256a664c2e912d5) (w 0x1bf4374844b1f82 0x112e5b78623109a 0x1e5c1ad859b1a8d 0x192c4ad8937106e))) (q (q (w 0x1ba448181291f82 0x25845b7802d0dfa 0x255466488bf0896 0x15446814ce3909a) (w 0x55c09480e31c3e 0x24dc0388a27106e 0x3f04325863d12b6 0x2dbc37e86e90986)) (w 0x332445f844b12c2 0x225cce30b12 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(13,153933305790469),(18,515044718533180521813973803150),(22,136901278269492),(30,6653437518339196800118881595760708),(35,84929621543246900267909127),(40,13825794191),(41,1035941177416278159),(42,4706091021332848757699276466045081),(44,9408879935014238273736),(49,14647043593583743614985),(57,604186074354943536046754136232),(62,65287897906426778783719557),(71,900812294652559497),(72,954862087519273109),(77,9887945740058032709636),(79,62871559003799854209179781),(82,62871706577752443885592712),(83,130302598054029),(84,1035950524204638342),(89,8412530502476195242009),(105,626472924513724995156837826728),(106,1531270604228059155),(108,571997517233665424539738456211),(110,75566940623001156504969363),(111,74357940935338842264133787),(119,9335079439123485098071),(126,30528513261090074024615941),(129,9408947485158948569250),(130,4381493223491685054086858595696774),(132,1031441426146336915),(140,7969952822025031950489),(145,9076770979995400183955),(146,954862087519248519),(147,76473081297118850762317849),(156,136349710737540),(158,1044962122311188646),(165,9187505485976468881481),(167,1261090910469521416),(181,1071984270166769855),(182,8080475631340185878675),(184,12483518610),(186,31435023117832309941911560),(191,467994533489602041545992814728),(193,9187451443338951557268),(198,31434469665959508711882760),(202,47522051017481406482645613344060481540),(203,1121530463137833161),(216,15089819494550180372486),(217,9002984002601855000597),(218,1040449724912705683),(219,1144041864137384101),(230,257522056684467054420082884613),(233,10773389486384832880644),(241,810742502202318980),(242,1026919682362613892),(247,1013429776953016372),(248,262470492369517729969126883367),(253,1035923583082487942),(258,1139527817135456284),(262,1121523314164293729),(267,307041168527758110209454997532),(270,9408979023550479835298),(272,864795044384989340),(273,89464347903039054343864345),(275,102266259734690),(277,11807303351597028188180),(280,4575283464424686755886),(283,1139537711398584407),(287,1148557009173708962),(288,9003042556542897758381),(302,103912372445249),(303,126941269622481847775969294),(305,860289795288826018),(315,16980385985),(316,14027227188),(318,14610298719827592028177),(319,1441187618913361937),(321,12130544221903226470881691335905116169),(322,32038895664264827327799312),(333,876630),(336,1148557005885292701),(344,8302016731149843537972),(345,1072087508490764745174706987016),(346,18135842874291025357209612),(350,128150748948012475185659933),(355,3136275292689568866329),(356,12101951365465422479368),(357,8560302678328783478946),(361,9150584978438899777668),(364,1148557008771539106),(367,1013428127551529120),(373,10268082216),(374,3449141),(375,68010047315135620071956532),(379,6198808653876867432469),(380,257520847316015645218132074504),(381,9408979024653414211775),(383,126035017979635242799349786),(387,9076897086833086128283),(388,235851754315793),(389,5071206585475893846513996392792251),(392,139654687866920),(396,208915598368797),(406,127550798798929),(407,869298643609600157),(408,76473265890690621108625570),(410,1139514621721690274),(411,1139514621251829917),(414,257522056057354327554863267881),(417,1107983374934859815),(418,7139715222561938421753404415557676),(419,9076843046387611984070),(421,1135012671898681500),(423,1040449725517078681),(432,1126006022332702874),(433,1148524020670759074),(434,106115691282594),(438,140200551743650),(439,628947895979266971046371442838),(443,115464222261428487545389103),(445,154487088627732),(450,80273342496835),(453,1540300898059345987),(455,887298196832829572),(456,896305396087570564),(457,950348591616016516),(458,124804368744580),(467,11953868503918762827780),(468,129660983885322677324587033),(478,954875284611965060),(479,1026932878649892996),(480,1026937276696404100),(481,1026937276964839556),(489,3800452665380647936007),(490,1148557009912398040),(491,8302034751045911183412),(499,8191327264457945718919),(502,963883583378350214),(503,1035941177416278150),(504,1035945575865442438),(507,116561655931045),(508,423386195406520339),(510,75264709114047156185727048),(512,28991823966),(514,8560320698775009263749),(520,13134568225872583925796),(521,140204444524760),(533,1513259508011958288),(534,557138912068617926376649146470),(535,15053020595190753755202),(537,923326993851793540),(538,139653010940109),(539,932334193106534532),(541,9408974512256620175567),(542,986377388634980484),(543,119860593524899),(549,75263602232841538605408308),(551,954878033391034500),(553,130857454641328),(564,1148544911525945506),(565,106397573658627413702680644),(567,2398355985746165415956),(568,255041944922882352690147565590),(569,9408947490659057016994),(572,1099005318040944813),(577,16040190086),(584,1585320401457225745),(586,12988021090697735634960),(587,262472305868950137102397882384),(588,76171514123198722114986191),(591,9335034403677772824780),(593,1013429776953188485),(595,8560262140434175893637),(597,1148554259522642077),(615,981902380739747986),(618,136905574121688),(626,537330358696168155776319291525),(628,15302434965),(631,20937876489859058136833828505528745992),(633,188022797295683),(635,1540278906820042759),(638,22065294554938933353062422),(639,140204444541154),(641,616562149611434512516278460468),(644,999917878962077846),(647,1013428127551529110),(664,77078245412919189777580084),(668,3991977687542609296293890848427492571015880708),(670,36059650267017221163637539352871247897),(675,42374233867021091497122782124558704840),(676,69827377766465),(677,30528587061577169355743252),(679,15385147559110341443610),(684,628947897159993720095716720790),(685,127008962699471),(686,136354073288905),(687,1040455223679312073),(704,4706058835194243242142125840728116),(705,487301963811353665401371977905545115148292),(732,4685864848026679713817),(735,3579091735399373602836),(744,1121518367436087494),(751,15436906723),(753,631425289318279795305770311880),(757,136905708314840),(760,31433842382078812268691473),(762,604185167070210948325499510932),(765,1062977070777794724),(768,8560226103939770482850),(772,89466672481051857104838697),(774,136901277679656),(775,2398355985746165399560),(776,9408961002007695204567),(777,1099005867796832419),(778,37782916814587380084842556),(783,1148545463832068262),(784,1261055727171215367),(792,1040457422299799716),(796,5050891988524157447601058555199689),(797,1139538264174731440),(802,981897982156111924),(807,124834577955048839111696463),(808,9150634525732254580777),(809,3726625148991508217864),(813,8523702369),(814,12544240880419607224340),(815,9003074083391570214949),(816,334876068736615116461166612390952561721492),(817,1387177408666705956),(821,1639370194458083372),(822,1639378441399271468),(827,1139541561568633005),(829,99135754595077822269685767),(830,76775497453693314849685697),(832,1135037413527748780),(836,115465919361883271307444302),(837,1648386740299874350),(845,29319919473868719998050324),(847,136905573966025),(848,1144045712428351662),(851,549711271869839665271319838870),(859,13208422760010325221414),(865,1878068121400131634),(871,1130522268155822230),(874,140203706269907),(888,63477573991950807351800166225254432833),(903,9408960997608574582836),(909,208915598377019),(910,139099160346652),(913,7785431311701242953865),(914,436900847009062982),(918,42208100649959091711274280184993874083),(921,14020088513049668362285),(925,7084410015749225414812),(926,1144050651304042556),(933,6896281734222448145957669457534982),(934,125357748953220),(940,140203706269886),(941,9298185943824139460677),(943,124825428261900238379884582),(944,3578997148810605830161),(945,1769950938648330244),(946,1787965337157812228),(947,1261030437330010129),(948,1751958533056086060),(949,1823994134176776196),(950,1842008532686258180),(951,7748447747163028619411),(952,1878069768117198868),(953,562996686692458516),(954,138555176222784),(955,74357940935341591244529842),(956,3547445),(957,972895731106521223),(958,671089677100589064),(959,1148557009912447198),(960,2150158270771006118234128973406212),(962,3318029),(963,3350797),(964,604183655912936430039030988932),(965,1950105370647273477),(967,3481873),(968,3547409),(969,207993875794555023565875363844),(970,9408956488511255027847),(973,3449113),(975,3514649),(976,3547417),(977,1108012517094449353),(978,1004371444568432700),(979,3416349),(981,3514653),(982,3547421),(983,3383583),(985,572025876515373116),(986,3252517),(988,140204444541118),(989,4685936913317500362777),(990,1103503968993730758),(993,136903425425472),(994,3481897),(996,3547433),(997,32038858743756181790359570),(998,124826092160020613624643610),(999,1783483730447679532),(1000,14352044320389790793794),(1001,1819512527466643500),(1002,1842030525603495980),(1003,14499618272979467206722),(1004,107598235323386772274356229),(1005,1720444884026400827),(1006,14942340130748496445506),(1007,186923084324932),(1009,22065294554938933353062420),(1010,562996686222671901),(1013,1139536612759576738),(1014,3252549),(1015,32946918275626545650696196),(1016,65289669037080275546341511),(1017,80273342496875),(1023,3547457),(1024,3318097),(1025,102762421292392473237463065),(1026,756685010740740136),(1027,1026900988382969956),(1028,25390246441303524251942918),(1030,77078208550965587410927713),(1032,3449161),(1033,1121531005711491109),(1034,4686036011753105006645),(1035,58337681351883070110957725),(1036,900800198816596040),(1037,954843394345042004),(1038,14610298737421724516418),(1039,864771401797632064),(1040,1134987379439861884),(1042,8376949633909195151592244694401028),(1043,1143994578694602878),(1046,37782732284096247601995805),(1047,572025877991792700),(1049,267426484283577273679285231657),(1051,1261048030589820950),(1053,1139523965959733272),(1056,963850593599782998),(1057,1035908187637710950),(1058,684627416702812184),(1062,12953485364),(1063,463924093772251209),(1064,1008886589873487968),(1067,139649050722388),(1068,3449189),(1069,3481957),(1072,255046176679795866753950859272),(1074,115758705980227952252215369),(1075,3481959),(1081,1099008066954502308),(1084,810728206269186100),(1086,1139538262832316561),(1087,107598382910851808959569961),(1088,126034354072493372836585513),(1089,9298023808193663434908),(1090,1040455222470844551),(1091,1134992872366907445),(1093,228702781161532),(1094,51177427936563469212387987540404125700),(1099,3137877),(1100,1950163646374445104),(1102,869299194304897169),(1103,693316547372101469488722157590),(1111,14093884496543895789647),(1114,9335174023512558469308),(1116,1148555359034204311),(1117,1335320),(1121,548888),(1122,8449581680390435315848),(1130,140204712845519),(1134,1013431976445812881),(1135,76472417088183577151447064),(1139,1031448024021803144),(1146,15385147574504644943925),(1147,3800484190580992712745),(1151,1148554810553458889),(1153,1121518367436087446),(1155,1071984270167023791),(1157,136354073264332),(1158,1031448023216103557),(1159,9187550532977523703905),(1161,4686035998007800373301),(1163,9408960992110882447510),(1165,9224493560170953719986),(1166,3209972179398599802899),(1167,1031442526463713481),(1169,64685353579603618731294742),(1170,140204443983974),(1171,9076811516241478590662),(1172,1071984270032773325),(1173,8449622213886123122823),(1175,99135643833552435346219033),(1177,3468379734762661847065),(1182,114861087508177387602190381),(1190,126034243319974085320417305),(1196,7859069664260307075112),(1204,12618144960200965808201),(1209,484579372508127609298420768501293839138852),(1217,32947139744644019507281964),(1222,8486403092793753395252),(1224,119998505593084561551015940),(1226,11275542568),(1228,810733703222796349),(1230,13134545706772720951337),(1232,9187491977934352736390),(1233,33249260523574189116170278),(1234,17613609744133712665672854680073576454),(1236,136349240836228),(1238,2190757759251544510709586683265044),(1240,2398346974700297912356),(1247,11363649245956354228265),(1256,3991977687542609296293890848450006720660520964),(1264,37782769078483210838769672),(1270,76775349870719781553152165),(1271,2150098845719447346883892655210500),(1276,12545173125540996358164),(1277,122113314174702019414540329),(1282,89464348029149190027550728),(1287,99135754491495030840434713),(1289,20771337592410081520240230993746149422),(1291,193520556679241),(1295,12618036868861838114889),(1296,12618036870511105556559),(1297,139104865656860),(1298,11363757328498919055401),(1299,18858385502),(1300,1720444885033271358),(1301,1860056471401119795),(1302,14021056788619290386500),(1303,1540282755714834454),(1304,3416421),(1305,3468379737509561810952),(1306,436896997308571656),(1307,1540284404713701401),(1308,11363577188362718978073),(1309,9408812373322977894598),(1310,3383639),(1311,2810185),(1312,3416445),(1313,209463475421264),(1314,4612235516962065334352),(1315,563017030879158366),(1316,4612235513113774637133),(1317,2810137),(1318,51177428023221085793878941840464576518),(1319,1540282755446104086),(1320,186922815889428),(1321,9408839395470833500310),(1322,3383679),(1323,572025878662881333),(1324,10330559503190271901704),(1325,73752444949314405024301189),(1326,7969952822025367494789),(1327,11363464594523139842073),(1328,1108013067185733795),(1329,6641530511650192507015),(1330,16443154556),(1331,13208364209916567396422),(1332,977380080823631924),(1333,977386677893398592),(1334,119302649348120),(1335,136904633532440),(1336,119303454654488),(1337,1148538315932745878),(1338,74357498236005666696560802),(1339,122060220833945),(1340,209461327659056),(1341,274854729019115366590001463342),(1342,1589822351347335190),(1343,572024230268117086),(1344,4685968444013859700798),(1345,1121531562716569813),(1346,12654934865557425012774),(1347,332153477494243710764112797055557597061252),(1348,126034354072502719557959716),(1349,3416405),(1350,75263639063261143728980020),(1351,1139538264443338948),(1352,89467041267314542250369062),(1353,3514721),(1354,2892097),(1355,1148555360443547799),(1356,228704928907344),(1357,8523368657784919367830),(1358,37783433323421443952287804),(1359,25692699239116720285319180),(1360,115465033918161135642271766),(1361,125907840344228),(1362,9335083936125573103778),(1363,1261037034399662085),(1364,14056914437307206746182),(1365,19647332235247981995261972),(1366,1148538315932352583),(1367,136905774579798),(1368,6198795141428650868776),(1369,1044961021390299312),(1370,139104060145843),(1371,16980549716),(1372,262470492037476332793191841836),(1373,9408979014206577254596),(1374,1148549309102653602),(1375,16980549684),(1376,7933005284632488460420),(1377,1099005318041018564),(1378,175934679687233),(1379,123615875086324775648419849),(1380,1116971875176751113),(1381,105015844151461),(1382,3416373),(1383,2793781),(1384,136904701681880),(1385,25692699239112873404039188),(1386,119307279974472),(1387,73752998423698609201070285),(1388,30528992889953937791459348),(1389,436895898468384788),(1390,1071984270166769830),(1391,9408852906269715611798),(1392,3137857),(1393,210560839303216),(1394,126034501659974902867107860),(1395,1531270607113969684),(1396,3514709),(1397,3383655),(1398,1720444883154198590),(1399,1139541563179573456),(1400,89464237222577360865640456),(1401,1144045712428294318),(1402,8302007725051375820960),(1403,1143998428126150782),(1404,1391682112234889245),(1405,1607853794636169276),(1406,169882936098876),(1407,4612235490570833002516),(1408,9076897086833690296498),(1409,96722773477331946982350908),(1410,5172623584951930333818784113606856),(1411,8560262138234816569353),(1412,1071984268623085677),(1413,1589840494832894014),(1414,16710533144),(1415,136903425425432),(1416,9076798001594171441302),(1417,572025878663118910),(1418,1121531562515243209),(1419,1337602078234935316),(1420,31241013746371141844342455478259598410942477549572),(1421,8560320698775009566884),(1422,74357940935341590908985522),(1423,8560262140434176311432),(1424,8560262144832491298952),(1425,16711852233),(1426,1121531562716471497),(1427,1387154318989631508),(1428,9003056068993060806852),(1429,12618144956902162448454),(1430,75264081897717705106325636),(1431,8560320698774204096645),(1432,4686035992509906690073),(1433,175930383802416),(1434,999917878962176153),(1435,2793801),(1436,3837359660480806305860),(1437,3837359660480806305800),(1438,31435650401713008532832264),(1439,999917328870744217),(1440,16980017204),(1441,1261054628464893974),(1442,108202698242201285109817351),(1443,1148539963723579554),(1444,229256563998780),(1445,3449129),(1446,563017030140936252),(1447,13134635782615975370788),(1448,11363649242107861958661),(1449,572024229395677246),(1450,1531270608053706825),(1451,262474421489152474352848510994),(1452,9224471042172615540923),(1453,89464348029142593159110694),(1454,27649646686),(1455,572010484829143110),(1456,436900846740586566),(1457,1531270608053510173),(1458,23623360609),(1459,1531279404348096585),(1460,563017027993190429),(1461,208915733127228),(1462,107598124629397786098835497),(1463,136904768676053),(1464,9408839394919600980130),(1465,631421359682140711660104966317),(1466,436900845264027708),(1467,2398355985748044693524),(1468,8781695134059420057773),(1469,1071984268623323309),(1470,136905708183753),(1471,130857454665901),(1472,77077802650529574596239558),(1473,9002984003701568995476),(1474,9298230997419579539660),(1475,1441220604597764125),(1476,1148555905367113890),(1477,4612235516959917514800),(1478,15385039467768931754004),(1479,810733700538114069),(1480,1071984268556165296),(1481,15385147562956551528489),(1482,3579060203604106616857),(1483,1878069769794920477),(1484,1927609364018274324),(1485,4949482416688577839808586030161940),(1486,186925231808532),(1487,8523368657784918950023),(1488,9187541525778134745284),(1489,228700096462856),(1490,140204444541144),(1491,1013428127752904905),(1492,136903559659584),(1493,127558852821167),(1494,436900842579329032),(1495,21103644591356310488466182758950354988),(1496,9076766462650535428249),(1497,562996687028002841),(1498,15385147574503235821645),(1499,2150190453584585897409895756611588),(1500,58035080926042198404038681),(1501,562996686692442132),(1502,4686022485558174400572),(1503,812120101642940573180854870041),(1504,1878069769795043388),(1505,3579091736498750930966),(1506,153940822007828),(1507,1139538264443338916),(1508,30528070408617471045214230),(1509,2213847999418284015624),(1510,69218862422775455957721223),(1511,1265559329550417942),(1512,5050896939377620237913187246743604),(1513,11363577184513824161817),(1514,3481929),(1515,31435023117833409453539336),(1516,19647332181198187853430801),(1517,756683907134595081),(1518,436893145997934600),(1519,228704257253396),(1520,153937466564628),(1521,1720444882952634419),(1522,1139547611433074904),(1523,382843353399738388),(1524,139103321096220),(1525,15975263202941212065817),(1526,382851049981132820),(1527,4612068869479248314397),(1528,89464348038143194538647559),(1529,229261395533906),(1530,2629913),(1531,1126004373065261210),(1532,153941627314198),(1533,139103724937380),(1534,1148557009711120574),(1535,139104865656928),(1536,89464237222577360865640473),(1537,30527332525343722908581896),(1538,1002816059322052934992117514246),(1539,9408961008055076266199),(1540,9076811516241478590614),(1541,1121524414547656776),(1542,2398355985748044693540),(1543,4612235510914549719069),(1544,32039670540121858879045636),(1545,1441187618913329169),(1546,7084252354570109820981),(1547,115464960131176044106907710),(1548,16711360564),(1549,572025877857476637),(1550,4990042282019735149658621567631559),(1551,38387896201692564689477661),(1552,9408839395470833492175),(1553,562997787881807901),(1554,13208332683068834390054),(1555,89464347903039054343880729),(1556,13208364209916567248966),(1557,124825649627337670324174870),(1558,1531271707766267929),(1559,262466865186185465618499870747),(1560,1013431976446255264),(1561,631419243840446821342454792354),(1562,12581147876616525348872),(1563,9076811514592278274246),(1564,1062977069368320145),(1565,118761685827731),(1566,136353871487108),(1567,1148555359034204353),(1568,616568192026378310131313221654),(1569,188022595969049),(1570,314470321470415540720478142508),(1571,9003056068993060610221),(1572,8560302678878136598664),(1573,169883070341180),(1574,14315051745353585434628),(1575,1013428677844263072),(1576,4612172453919945285661),(1577,1139534415011627092),(1578,196264503443464),(1579,1062977069368598703),(1580,1279072325979054100),(1581,9887797135016103903245),(1582,14905446628856040898589),(1583,139105000005820),(1584,15237474523479968129046),(1585,40878142403238242885338575753989136392),(1586,9408911461310067622054),(1587,140204511650014),(1588,5760466794301891623963564903137297),(1589,127558852305022),(1590,9408852906269715513494),(1591,1040457422434017446),(1592,139103590449315),(1593,74357940935336641697374386),(1594,13208337187768912887846),(1595,15385147566807795408932),(1596,23623114831),(1597,9408965508355497230498),(1598,9003056068993060806857),(1599,2150175607069564678944540112306220),(1600,14362550358),(1601,1720444885033214017),(1602,9408947485158747242658),(1603,572025877991792688),(1604,9261364533069014925476),(1605,1531270607113789465),(1606,382843353399721992),(1607,382843353668198408),(1608,519972560299795235629690440237428496515116),(1609,4685968442362645954608),(1610,15384967400829514850324),(1611,1148557009710866622),(1612,10921224683490514436137),(1613,29319919473868719998050326),(1614,1261030437598470149),(1615,23623114843),(1616,8377266591295115421459993787416598),(1617,4685909895568832339988),(1618,1144052852139499615),(1619,69825498669118),(1620,572017632325673008),(1621,193522570109019),(1622,1148557008100319422),(1623,153937332346899),(1624,38386973864499874327928857),(1625,9408956492909435797708),(1626,9408979024651467980990),(1627,2398355975300804935697),(1628,14647975849154721423385),(1629,9408812373322977894601),(1630,1139538263033618577),(1631,1535760461839237140),(1632,981897982156210240),(1633,75264118773201901591314632),(1634,4706086069875033720009534223843460),(1635,210015244501051),(1637,1144032512986611838),(1638,3137817),(1639,572025878663061564),(1640,25502392427),(1641,69827377766460),(1642,1720444884831576111),(1643,32040297616812779986280454),(1644,107598198429891477224464425),(1645,37480722203628425615786028),(1646,2535563673064374704558034179661849),(1647,136904633532480),(1648,262470492148165809933201719312),(1650,9076798001594171465878),(1651,1126035163149123747),(1652,9076694405056497369223),(1653,1135025313731870844),(1654,15385134053259932745778),(1655,14020966716623857090605),(1656,15385147564608570695757),(1657,208915598417979),(1658,13208337187768711176199),(1659,53332153114649),(1660,841883855432596264896902144020),(1661,108211847831768195333365839),(1662,1148545463832150192),(1663,13134568226422474448964),(1664,262470492369558262365773406226),(1665,4949472509843348838667799039115412),(1666,210015244607582),(1667,9261373541367982907558),(1668,140203236507838),(1670,99135754491495030974652441),(1671,76473561164710336339083428),(1672,136902083084312),(1673,1441221708136063035),(1674,15089828501747556081668),(1675,108312969494662),(1676,1261048030589820948),(1677,175930249584699),(1678,1026940575633997924),(1679,1148554809681100897),(1680,1040449725718405270),(1681,122113314174702019280232489),(1682,30527332525343723177058326),(1683,31433842382078812268691464),(1684,122408425186410819356295234),(1685,14094897809208564785231),(1686,2576128492272046993798198600974340),(1687,193520556564503),(1688,24483625863555102978187268),(1689,14905541226988472623148),(1690,5111771402567281864138860839272596),(1691,1148557009711014095),(1692,1148557009576493229),(1693,8043748802220925706402),(1694,14021056788617746849869),(1695,269902968788186869195566759980),(1696,33551602663459632861003820),(1697,257513593465923049908695498769),(1698,30528070408622419048865812),(1700,194065480204296),(1701,21542740062),(1702,14905446628855839596585),(1703,262474421489161483201370275844),(1704,981902380337037398),(1705,1950128466028929083),(1706,1445725307562344510),(1707,31433842382079911780335624),(1708,193520556679185),(1709,8389140539),(1710,106115355779234),(1711,9076901588234093125782),(1712,9002970464309477908541),(1713,208924054626412),(1714,208915598770267),(1715,1139528367697461300),(1716,8560262138234951311495),(1717,8560262142083443769477),(1718,574473094970082798742581878982),(1719,972894630655205523),(1720,572010484829167636),(1721,436900846606368788),(1722,28791529569),(1723,999917878962102407),(1725,1720444885033402462),(1726,626467785877943291241995747504),(1727,1148555360443285679),(1728,1148554810553598168),(1729,4949492320208892343561805540769956),(1730,175926222905361),(1731,107599010100150317097787465),(1732,9076770979996205047879),(1733,193520556695625),(1734,7424248318089640411994315257593902),(1735,1878069770868924493),(1736,13208337187768711651407),(1737,129757943038001),(1738,7674638256168252850309),(1739,1148538315999994054),(1740,9408947490108965724358),(1741,1531279404347629573),(1742,13208945174268498165798),(1743,14020088513050138124341),(1744,1076486768202145926),(1745,1076488417469587590),(1746,122608969900183),(1747,8302007728900203085969),(1748,13208364209366677250121),(1749,1932090974889607188),(1750,631424986976117399559463297158),(1751,15384967400829514850329),(1752,1044961021390258340),(1754,435579043897361968613270922097335309008913),(1755,436900846740586518),(1757,4686035998008270037021),(1758,572025878662783005),(1759,210565000568892),(1760,563003286044172348),(1761,131404995559591),(1763,8486470664937689784454),(1764,4990042280206309504225034221305990),(1765,53332153090073),(1766,4612122919274128310294),(1767,70125667467947571225632933),(1769,1121526065091354820),(1770,9076770979996407218326),(1771,436900845264011312),(1772,12544240880419002884121),(1773,1121527164602982497),(1774,465523892125557326400555437718122614956036),(1776,1035925232349929606),(1777,1062977070509400240),(1778,1531279404348022804),(1779,53332421566486),(1780,1711543788650373165),(1781,1121520017173192864),(1782,1013431976379097248),(1783,1531276106215890964),(1784,75566940623003906559590578),(1785,257522057164172478927826354196),(1786,2213848007114865426452),(1789,28412966764657727714304022),(1790,1148555359034237121),(1791,140202632265903),(1792,124809201172684),(1793,1139547610426384585),(1794,140202833731774),(1795,11363577191111095369757),(1797,1148554809546834121),(1798,77078097838972647616594086),(1799,8449581680390569533588),(1800,70126220946839223790018693),(1801,11363433067675876753413),(1803,13134550210372281212969),(1804,8707894644217054830756),(1805,1607818055877165076),(1806,3210102802479491235860),(1807,9076770979996205965462),(1808,1265563178176782358),(1809,1148554810553467081),(1810,5152341173534926822957440892027030),(1811,1044948926493753519),(1812,9002984002601856114836),(1813,9408879927867479834831),(1814,423386199433093140),(1815,140202632405182),(1816,1441187619047546897),(1817,8560262140434175819909),(1818,136905574113496),(1819,1261048029516038161),(1820,9408884439714182652111),(1822,9076798002144061571207),(1823,1121518367436087431),(1824,1139547610493419735),(1825,3969848465594639959279380343780892915039281188),(1826,1121530463204942039),(1827,4949482416688578056024804088381572),(1828,1581096),(1829,1130525566757953671),(1830,77078356169945372502523976),(1831,1148541614467653792),(1832,1071986467646464175),(1833,1139527817538895912),(1836,9408965511654300860597),(1837,968382232652865668),(1838,7563957791726800871560),(1839,1148545462221480112),(1840,129757943029936),(1841,75264081852691056560775366),(1842,70125372288515545213755527),(1843,1062977070777794597),(1845,68009493665100585403318407),(1846,23623114839),(1847,4990042282019735149658621567631494),(1848,1107983376009314367),(1849,9076798003793396162710),(1850,9335083944373252595860),(1851,7416370328337436999816),(1852,70126147096801536703266948),(1853,89766579484054497595400233),(1854,968378385436033174),(1855,9408843898519966613556),(1856,1387154318989631524),(1857,1441256895997812796),(1858,107606942200102011332534308),(1859,9003056068993060544676),(1860,1441220604597878837),(1861,65289853509024612403519621),(1862,586853704731496090487578239174),(1863,981901280825409620),(1864,591805464962424588981524570308),(1865,972894631259168916),(1866,1148541614467260561),(1867,572025879401341022),(1868,887308094182588581),(1869,572025879535558750),(1870,129757941997617),(1871,981897982155882520),(1872,1711437685778194461),(1873,1013431976379072665),(1875,136904230830144),(1876,1540282755445891091),(1877,4612235510914549817373),(1878,3800466176181677662233),(1879,12618036865013211799574),(1880,107598235323386772274618404),(1881,1581219),(1882,175930383802428),(1883,9076811512392852299977),(1884,139104865657038),(1885,1261030437329993745),(1886,1148557009576632508),(1887,1031442526463664276),(1888,1117018055470555173),(1889,732891939054826197901163962393),(1890,604184865318429938479321612437),(1891,14093884498193632993367),(1892,193520556646417),(1893,9076843046386605293731),(1894,13023856208741721776148),(1896,28790497367),(1897,107598382910852910686052425),(1899,1148554810553442505),(1900,9408852905719624155286),(1901,136904768757973),(1902,1062963875161890992),(1903,153937466564616),(1904,17614096554156082120668583234478899241),(1905,1139547610426417365),(1906,1711436586065338413),(1907,28412966764657727445843988),(1908,10367525079719933714452),(1909,8412526037910505988148),(1910,119311306506264),(1911,1121515609998917656),(1912,1116979029519540358),(1913,139653010940110),(1914,125908377215139),(1915,69825498456124),(1916,262463237744553761983627837444),(1917,49183545467200383874201322732220628996),(1918,8412679160296561352741),(1919,572010483352510493),(1920,1071984268623061157),(1921,4685896368825353805844),(1922,139104865755220),(1923,13208364209916566986790),(1924,122060287959187),(1925,15033770080),(1926,11363649242107862130708),(1927,7969916788280345002120),(1928,604180029024783608161655898245),(1929,7822122094977765023765),(1930,954848886466486293),(1931,14647012045846229434372),(1933,119687567288493311217205314),(1934,1648378493358686257),(1935,1950081180317696017),(1936,262470492295739760873408970758),(1937,1022421581635739802),(1938,841883855432524203454439301140),(1939,107598124516805045628854313),(1940,118207835963539),(1941,89464348029142593159110664),(1942,63473212974271282552515532387802103852),(1943,84627943648308485461057558),(1944,1121523316177797284),(1945,1387141674538803220),(1946,89464347903048400192700433),(1947,1031444175731146949),(1948,1148555359906750654),(1949,6937173413731375992848760355668055),(1950,7748497032860723172618638864425054),(1951,954875284611965077),(1952,604186074354943536044875022504),(1953,14942159966420623998980),(1954,423386198426460168),(1955,423386198627786759),(1956,99135754496000829826842632),(1957,1261055729318830105),(1958,9335115478367811158180),(1959,15089914069593136472110),(1960,2150190453584401461496005454520324),(1961,1589817402068475933),(1962,14647097636781151133702),(1963,8296352310013454361379438493581316),(1964,1878056575655624781),(1965,122113314269300151913250857),(1966,1013423178742210624),(1967,238048629997616),(1968,1711473419906539573),(1969,93091014645392451370721300),(1970,1139533865322020892),(1971,14611262516537202180140),(1972,47153715347179428869742616),(1973,626462040786679106993566162968),(1974,8523409190731657060548),(1975,8523368653936024666308),(1976,1139536614907257008),(1977,140204713115700),(1978,9076843046387410583687),(1979,1148544912062988454),(1980,1117002668414541833),(1981,1139536056761974812),(1982,11363487112520941248532),(1983,123315119627687931564097602),(1984,436896996973330492),(1985,8449622206189340754073),(1986,140203236565190),(1987,1148522370530853014),(1988,9408641212894684561472),(1989,15638257736),(1990,1139536613296603300),(1991,1783483730917580844),(1992,792370484953813609180878397446),(1993,1013431975439237273),(1994,1148557007093473442),(1995,3991983132392807325053001755931206494487461892),(1996,11363433064927097757716),(1997,140204511649982),(1998,1639370194458026028),(1999,114861382656080365784367148),(2000,140204511576257),(2001,99135754523020228232028167),(2002,1099008066954502340),(2004,76774611528019490816663605),(2005,1135026966690889852),(2006,1035947774888738918),(2007,1013420430231675033),(2008,140204712665183),(2009,981897982156013608),(2010,1265563178176503830),(2011,1711436585125814325),(2012,1878069768117198884),(2013,14905446628856040955950),(2014,6198808639032118452264),(2015,8264952076524132671509),(2016,1121531563521777865),(2017,1139538264443093156),(2018,13134550211474074664996),(2019,810733705034899477),(2020,8412526029114077519893),(2021,102266461036706),(2022,1261055727976554521),(2023,2150158270771006118245676999983148),(2024,9408965512753544028359),(2025,77078245480481431196590214),(2026,2398315440155648008200),(2027,4665511347147453021144332090482857),(2028,1148555359436939483),(2029,10331293683941938372633),(2030,15089819494548301324294),(2031,900803494196871191),(2032,1482915),(2033,1335348),(2034,1116978479696093205),(2035,136902620020760),(2036,1148553161353183422),(2037,136354475008087),(2038,1008921229388414992),(2039,1824030971037630470),(2040,1384500),(2041,609136625549358421578226122914),(2042,136354543026333),(2043,1148554809748267224),(2045,1062963875161702575),(2046,74959156884851884319514646),(2047,2150175607069896720337864199553028),(2048,123708883837075),(2049,65289669010057028514816145),(2050,1148554260462125260),(2051,77078208478879397412872244),(2052,10367534088020646502422),(2053,1932099771184070729),(2054,13134536697924534214661),(2055,1148545462288375953),(2056,1148554259522642124),(2057,1008928926306238620),(2058,9408852905719489626265),(2060,1873567272363810881),(2061,574473699433001609407595872390),(2062,1112516666678870180),(2064,2213847999418284032020),(2065,3468379732013882744852),(2066,6641530511650326749316),(2067,436896998315434009),(2068,8301989711202689261700),(2069,262463238002884740209226858500),(2070,4686035992510108016665),(2071,30527775260712291088408584),(2072,1044947826982125741),(2073,8302016731148299993112),(2074,228704257253384),(2075,27918082135),(2076,99135754595081671299113028),(2077,139104865755342),(2078,65894242622850078675615876),(2079,12618036865012607639574),(2080,886464203882927368394676707396),(2081,391859902328545300),(2082,47834460266516),(2083,140204712960188),(2084,9408911461860494532770),(2085,9003056068993060732965),(2086,15054128489496454963266),(2087,37781330178397317089099784),(2088,2150158270771006118245676664365097),(2089,16710631448),(2090,1002763471934451529142858489922),(2092,136902083084340),(2093,423386199433322521),(2094,257522056684620191652565516308),(2095,4523423037810976155588368028475417),(2096,1387212592636002324),(2097,38386604889079405816913945),(2098,572004987136352281),(2099,103064911087296948547690516),(2100,981897982156275784),(2101,4990042282019698233650276585357446),(2102,16710983744),(2103,13135149190224514719780),(2104,1441221704109383721),(2105,1391626030229389320),(2107,837766849014022289),(2108,70125556787483128968192145),(2109,1139537714687410376),(2110,8449568167941815607444),(2111,1261037035473543173),(2112,572004987136548889),(2113,1035942826683719814),(2114,391859902328774681),(2115,169880385167380),(2116,16980549732),(2117,419244659253953566905695262797196106547206),(2118,3210003713942578470932),(2119,3210116307782694371353),(2120,30528587061577169355743257),(2121,11363649258601207734313),(2122,1441187617906696221),(2123,1720444884026638383),(2124,15089733919008555704326),(2126,2150098845719558013830939430526982),(2127,8560262142083443753095),(2128,1441187619047645213),(2129,423386197285609491),(2130,119860794826885),(2131,122406174444903459155230726),(2132,12618036868861837647879),(2133,9187491980683735875782),(2134,9408947486809692741782),(2135,14942245541958624911366),(2136,1121514519011033236),(2137,9408960997608574828742),(2138,74357239927539943622721671),(2139,73752444949314405024342149),(2140,118779396986059571631013892),(2141,3468379745758248083481),(2142,176480005750844),(2144,3726634145196720463891),(2145,1076479072627450006),(2146,31433842382078812268707848),(2148,1121531562515243221),(2149,136904567431381),(2150,4611978786491584626724),(2151,9187577552925684768964),(2152,70125741290952663082532997),(2153,3579060206902843064342),(2154,1261048030455603207),(2155,117111814070405),(2156,257522661737762750684671057940),(2157,1044962122512515238),(2158,6936696433976968110220),(2159,11363757328497979400217),(2160,9076811514592278274198),(2162,139104932782281),(2163,7342610376390283010182),(2164,77077618183080040333500550),(2165,9408965512203989614807),(2166,1148552610255143127),(2167,9408961001457536663767),(2168,77078208523935192479858740),(2171,435582533303409925842092692381444505698345),(2172,138553499181212),(2175,69827377504316),(2176,9371756706101218213940),(2177,69827377504285),(2178,1950094376940412945),(2179,4686035992508765642769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755209 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe42664c24b0d01 0x174471f890301ae 0x342e1ad846e99c7 0x1912531c00b14c5) (w 0x25aa6a3c5ab0b5e 0x145c4b5444b8896 0xd5c509444b8896 0x284e68d837d06fe)) (q (w 0x301a55ecabd18f5 0x36044b74bd197a2 0x43a428b86e90896 0x25ac2e88e3f1206) (w 0x2d8a2e8c44b12de 0x214c3bc80ff164e 0xef2593c8491516 0x42e2017c02f08b2))) (q (q (w 0x1ca47e5445981ea 0x193a5b1c6b30ea6 0x8f4131464f8b26 0x3c447642638602) (w 0x4bc81543019196 0x4ac78b4c7b8256 0xd5c1a987689af3 0x1b0435e8df29b67)) (q (w 0xf8c7ba4db989b2 0x133458043e38e12 0x2c762668b1c9603 0xb523b7c2d10edd) (w 0x1c240fb890704da 0x4c63e83ec84db 0x177409e847d18fb 0x1334265800b0dea)))) (q (q (q (w 0x37463d180129b8b 0x17f42fc8457077a 0x1774384830b0582 0x131c36c80050dea) (w 0x186a185c4cd0996 0x1c2418582cd1b8a 0x50c63e430b8bba 0x4f430d82d508fa)) (q (w 0x1b8c182872b0016 0x1c242ee82a30616 0x115c6e844cd8dea 0xb0c76285fd0bf2) (w 0x1cac266876f021a 0x1c2418586e3060e 0xc1e37a82a30bba 0x17740fb8c47044d))) (q (q (w 0xc2e18380110dea 0x9b411382c31d0d 0x4437a82a301ae 0xb12266c5dd060e) (w 0x1bd40ee85f90492 0x31f664189d88edf 0xc2c266876f1fe5 0x17743848011060e)) (q (w 0x133c63943078546 0x19cc21c82c5044e 0x2cbc2fc83ed1d8a 0xe4437a800303c2) (w 0x186448381bb03f2 0xa8c2ee87090c36 0xf8c1c7430b860e 0x1dbc2fe80331d8a))))) (q (q (q (q (w 0x1bd415185dd03ba 0x154c26744cd860e 0x15c16a83050dc6 0x177438481f9027a) (w 0x1dbe18386f50546 0x1dbc483c2dd1351 0x1dbe2668227060e 0x1a3c37185530011)) (q (w 0x3b141dc82c50606 0x1dbc0f08b2f0bfa 0xa8c2ee8709044e 0x1dbe266830b0dea) (w 0x15c1c88b2f07d9 0x7dc34e826d027a 0xc1c15185dd0ede 0x3b2a136cfe10616))) (q (q (w 0x1bd4623430b9dea 0x3cdc594800e8d3b 0xb5418286e3098a 0xa8c30b83ed00ae) (w 0x2eac34e82270dea 0x1c24136830b0bba 0x7844d443058d1e 0x10141c743ed83f2)) (q (w 0xb741f644058bfa 0xc1430e81f9080a 0xc2c2ee86f5060e 0x1012182c70904da) (w 0x18640fc839103c2 0xc1c37a85dd0c36 0x9b6384826d0616 0xc141f18b2f120d)))) (q (q (q (w 0x9b618385dd04da 0x1014182c1e1120d 0x3f8437a85dd060e 0x1c241f58f7487db) (w 0xee4347800887d7 0xc142fe4405871e 0x13341138777080a 0x187430c8a6103ee)) (q (w 0xc1c37a82a30e12 0x177413683eb07da 0x243bb8a74860b 0xe440f085fd0772) (w 0x1bd41518709099a 0x17741f583ed060e 0xc1e136830507ca 0x1c0dc86131c8d))) (q (q (w 0xfb418283df060e 0x1bd42ee826d07d6 0x320c4a9426d8c5a 0x26d464189c4860b) (w 0x446543079386 0x44a143ed9192 0x3fc5dd44059282 0x3cdc2fb44cd8fca)) (q (w 0x44f146178de6 0xfa4706461993a6 0x298a0fcc1f90e12 0xfa626284eb0ad2) (w 0xbca2a7c4bb0a9d 0x3eca34ec2d50546 0x2e1a3b7c5610ada 0xec423c47e58502)))))) (q (q (q (q (q (w 0x111455c44798de6 0xdfc1bc873904a2 0x369a222cde919e6 0x3c40ab49078352) (w 0x3274310876494c3 0x3e941fb8bfa94eb 0x1bdc48243f78cde 0x3d32594cd61063e)) (q (w 0x6fc0dc866f0c7e 0x2eee3798df0837f 0x13725fdc7032159 0x96c6bd474b8e96) (w 0x32fc26c4c479452 0x15842b6890a98e7 0x314e2b78c52993b 0x439a04dc2390135))) (q (q (w 0x69c80a41b98372 0x35863938dfc997f 0xd1a5d8c70b1761 0x132485a43478c5a) (w 0x374637390ce9b8b 0x398a559c63f1565 0x146c7b64ddf8a5a 0x37ce3728fc09be3)) (q (w 0x11ca610c5b71841 0x18a45df44738e0a 0x18061318600977f 0x12625c0c5b71701) (w 0xcac266449988ee 0x350632b8d40899b 0x34a6fbca711c99 0x10fc21640d38dca)))) (q (q (q (w 0x1560dd8054885b 0x434a21fc4310c71 0xe745444639878e 0x37e631390d89513) (w 0x2f622f8c2810be1 0x1bd46c14bd98502 0x2476073891c9b07 0x3e02279c4f31321)) (q (w 0x1ba43964991864a 0x198670f86608e5b 0x11120e6c0670399 0x99405c444599a2) (w 0x33f2064c0d10192 0x3e44b64265895e 0x19947334cd191b2 0x29041cb8fb71f72))) (q (q (w 0x5bc1b04dfd863e 0x2b0a0b7c72b065e 0x1c9c7ec4361875a 0x2fbe6288bee9587) (w 0x32120b6c2ab02d9 0xc8c13f4c5186da 0x31463828c5084ff 0x1b5c5c482610c35)) (q (w 0x167434442618e02 0x1a267bf887b085e 0x156c2af83ad0859 0x220a216c6031be2) (w 0x1c6439a48838432 0x12a424e8d1c990b 0x276c00089ca9be3 0x2c0a1906a9c13))))) (q (q (q (q (w 0xcac52f400b8e16 0x19bc6448c5e94bf 0xb744ad46ed8dda 0x1c0c2d88e3c9c1b) (w 0x38ee31e8e449c2b 0xb744ad80f917d9 0x391e4e084b90262 0x175a726c6491c89)) (q (w 0x15d40d18fab1842 0x39562d8851d0aca 0x1c464684130eb5 0x2a5a3adc51d1386) (w 0x14248598e578db2 0x398e2d8851d0dfa 0x15d43ad80f311f5 0x38fc4ea864b12a2))) (q (q (w 0x1bf43a98c071b46 0x398c28e90eb0b62 0x368e17488d88eb7 0x378c1c080c50355) (w 0x115422d86491892 0x1bf43ab875b0aea 0x368c0a485b10a3a 0xe043638e4c8703)) (q (w 0x1d6c30883ee8eb7 0xe043638e4b180e 0x16c428e84311cc6 0x143c72b8eb68703) (w 0x7b4608475b8b62 0x2a2c3e284d70412 0x1e643ce81c90732 0x270c71b85f1191a)))) (q (q (q (w 0x188c3088a090eb6 0x334423086fd1422 0xa046d1806b0292 0xb744b682e712a2) (w 0x17c487687128be3 0x30842eb81a11166 0x39544ea8fab130e 0x147437e85710aca)) (q (w 0x147487745f18b62 0x240c87085868c23 0x42aa3adc51d0dfa 0x1b6439385e31a76) (w 0x184416787570eb2 0x17c43ad85b10dfa 0x175a2f1c5b11262 0x178c1c085f188a2))) (q (q (w 0x28221c0c51d0b62 0x18c33d45e387be 0x12f4820881d1822 0x30743de467b8976) (w 0x30861738950983b 0x391232ec4b90cb9 0x18ac7954e558c96 0x36ae35e8daa9caf)) (q (w 0x398e20e84551ad9 0x3cba733c2dd0059 0x292e25c8eaf1496 0x2a2c5284e698262) (w 0x270c03881570f32 0x3e428e89e51842 0x275473382e911b2 0x1afc5f54e878a52))))))) (q (q (q (q (q (q (w 0x72c4018ad9106a 0x270c733880381f2 0x27fc17488d91842 0x40bc2b888fa97d7) (w 0x270c03882dd12da 0x27fc17488d91842 0x17ac5f589d50eea 0x39c22f5c6ff1d0e)) (q (w 0x20844f28aab0286 0x13c85d8dc304e6 0x312444386ab1bc6 0x2bd42ba845b094e) (w 0x398c2c4847b1f56 0x12bc0fe8deb0aa2 0xb74668896d162a 0x204c3668b7d13aa))) (q (q (w 0x261c61086ff0e26 0x17ac324853305c6 0x178a23dc2e911b2 0x378c3328e8d0822) (w 0x28741ad837504e6 0x1fdc5f089e50702 0x1fa4566885b0f3e 0x23ec4438f630fce)) (q (w 0xb74668896d095e 0x2c544ff8b7d13aa 0x308437f87131026 0x192429982e3130e) (w 0x178e17488d90bd6 0x11ee2f181a108f5 0x2bac78687d90a71 0x1f043df8acd1462)))) (q (q (q (w 0x28242ed86270416 0x26ac50883c507be 0x30ec6b588208a73 0xd6c555831b0a72) (w 0x12bc1c0877b143a 0x275416e8cd112da 0x1b2c58a89ff16fa 0x1ac37f87131026)) (q (w 0x22cc14082e911b2 0xb8c4c38c2108f6 0xe062f586490a66 0x33441c0904513c9) (w 0x23645be82dd13aa 0xe062f586ff05d2 0x193a23dd05d15a5 0x14e63cb87a110a6))) (q (q (w 0x28622f1c0a31ced 0x2dcc1b645eb8702 0x1e2c41a47758d1a 0x399c50c478b9a2a) (w 0x204e346880c8fb3 0x22ce6e18e6503f5 0xab446c8cd11c59 0x165450c82e90fb2)) (q (w 0xfc22f5c5eb13e6 0xf1451a4ad38c6a 0x1cac2628bba96e7 0x1e8c1138fab0552) (w 0x177449887091756 0x11e6379836108f2 0x3c825f5d0a5083d 0x137426b84bb097a))))) (q (q (q (q (w 0x4ec2658ade9843 0xb744f1413b8a3e 0x2726e1c80312be 0xfc10180c10466) (w 0x1c45d6403f8082 0x10447f895a8083 0x162473f8e2901c6 0x25ac48186e90a2e)) (q (w 0x2574261844b12de 0x11c310409d8252 0x3dc7ee8d1500c2 0x135c3c58bec808f) (w 0xdf412a8259008e 0x10bc3ee8ab91a9a 0x11e2c585910972 0x25ba060ca8b206d))) (q (q (w 0x14f438b896b1c16 0x3f242e48849176a 0x2d541d1844312b6 0x52406084d709a6) (w 0x257c6b385eb0972 0x348c3e9423392ba 0x1e846f48621215e 0x135c4ab89670ffe)) (q (w 0x25742f58cf30972 0x401a12ac95f1ace 0x25ac4b7842f1eae 0x16242c985910b16) (w 0x95441f88530b86 0x3a4119895712ce 0x257c25c84d701ee 0x3ffc2e1425592ba)))) (q (q (q (w 0x224c3d08a930c42 0x3a407b8255112a 0x12e44ab896709ae 0x956119895d12be) (w 0x13c42178fdd02a1 0x33cc02385910b16 0x224c6f486210b86 0x2ba43ff87a11092)) (q (w 0x8cc12a88351516 0x259c4ae8d670bd6 0x55a023c95f12ae 0x388a119c151158e) (w 0x25ac53482558dd2 0x25ba12cc95d12b6 0x1ffc68984f1a1e2 0x25544b58cf3112a))) (q (q (w 0x42f41bf453d909a 0x1e2e13d83230cd2 0x25544b5907109e1 0x359467044f1909a) (w 0x80c104803f0bca 0x3f7403081e902aa 0x17242328cf901e6 0x1e3c5498d9b0b86)) (q (w 0x29046c78b4b0f36 0x1fe43fd87fd1516 0x1f5413a84f10fee 0x1e2c4ab89670f0e) (w 0x25ac29086490a7a 0x21344aa84d1008e 0xfe4ad8b4112da 0x2574225825912dd)))))) (q (q (q (q (q (w 0x92c22f868083d3 0x112e2c98c468497 0x1f5c0318f490815 0x117e345887510ee) (w 0x13c632283ef186d 0x31322f2cedb12d5 0x134402347878fa2 0x1f4665c8f66808f)) (q (w 0x25823ebccb91f1d 0x14842998a69008e 0x25b6426895512b6 0x1b5c0f790491e71) (w 0x241427f868d1586 0x29a609884ee83df 0x2efa563c51d0a05 0xa4483b4b41872e))) (q (q (w 0x25bc816895c975b 0xb431981ef1506 0x306445f884d12aa 0x2f3c76f4bb58dfe) (w 0x2a0c4ae84b90262 0x24dc60c88bf00e2 0xfcc4c686ff05ce 0x16247a24bcf976a)) (q (w 0x30642dc88be97db 0x2ed44c682e7126e 0x18f44b18a6907e6 0x255c5da8965179e) (w 0x306445f8071005a 0x3a5dac2e7126e 0x248c1f884550aca 0x248e3a98e631d22)))) (q (q (q (w 0x16242d682b11881 0x7bc21d81311246 0x2c5425784ed0e5e 0x25b437f87130d8e) (w 0x179449b802d117e 0x256c3248c1905ce 0x2cc44b741ef976a 0x17944ae84b903de)) (q (w 0xb45da895b0c92 0x306445f884d12aa 0x21c45b38f9c83df 0x42bc269873112b6) (w 0xc8c5458a410a1e 0x1ecc3fb8129025e 0x255c7188bd9196e 0x7bc4af8c19117e))) (q (q (w 0x25541ad802d0e2e 0x11f45c242b1909a 0x395432587bd0dce 0x12dc28545ad8a3a) (w 0x22fc5ec82b10252 0x257c28e86fd1832 0x21344aa835b03de 0x256c32482ca8563)) (q (w 0x17960f7895f120a 0x2f44491c6c70ea5 0x1794158896f0d26 0x257432285ad126e) (w 0xbbc2b88565114e 0x1bf4016872f109a 0x7bc4af851d1a8e 0x161c5be85d08563))))) (q (q (q (q (w 0x1bf4016872f0872 0xac40f7895f1a8e 0x2b1c5688eea8b5b 0x19146e2895b09e2) (w 0x7bc4af851d0dfa 0xb445c910089e3 0x7bc4af884d12aa 0x1d6c2d686450aaa)) (q (w 0x1cbc6a382b11332 0x257c4268955005a 0x1b9c71d42b183de 0x17963658c1c8b5b) (w 0x14744ad8eeb0a05 0xb9c0f7895f0b5a 0x229c17789988a07 0x14740168e3106f2))) (q (q (w 0x21344aa81ef12be 0x1c5c2c4835b1aaa 0xbbe4268955005a 0x15d443c84a70355) (w 0x25bc17783d71e12 0x3934365870f0ef6 0xb9c49b85030c92 0x147460c884d0562)) (q (w 0x13c20f7c1ef12be 0x12bc254849d05ce 0x58c07041ef83de 0xac62cd8b5281c3) (w 0xdf445383090ff9 0x7bc4b08273052a 0xac2177c84d12aa 0x15244b742b186b6)))) (q (q (q (w 0x130c67187888613 0x7bc158896087af 0x25bc38b884d12aa 0x32e43e744f1805a) (w 0xb2387d0710a07 0x2584426895520be 0x2fe4714475b83de 0x257404e86e90986)) (q (w 0xb9c49b88bf0eb6 0x39fc2e188530f42 0x13c42c481ef12c2 0x199c622409d85d2) (w 0xf8404381048eb7 0x34ec7198878820b 0x39cc265872307c2 0x504482850b0a12))) (q (q (w 0x22e604e86fd0c92 0x21a46c78a930929 0x31d44b1486990c6 0x21ac78f886892db) (w 0x21a45db896c90d3 0x259c5f380f701d2 0x21344aa878b12ae 0xfc4148627005a)) (q (w 0x4a40f7896112c6 0xed41d785811ce6 0x7a429e8f0910f2 0x27449b86fd005a) (w 0x22e445f82e707e6 0x103c1f083c5072e 0x1602207c3df12ca 0x132472d802b075e)))))))) (q (q (q (q (q (q (q (w 0x241420785070a12 0x13c2207c09d0dfa 0x3c7a278c6e71c46 0x229c73988530252) (w 0x12942598d3b0b92 0x24142138423090a 0x103c04e89370dfa 0x22fc0f7896105ce)) (q (w 0x3fa447f440f9172 0x43dc5ec896f06a2 0x1ff442985c3092a 0x1e643cf87a11b1e) (w 0x1bf44ab896702aa 0x7a401f88290f16 0x25844268955005a 0xc2201fc3f303de))) (q (q (w 0x4a428586cb1c46 0x258c207805d007e 0x1bf4016853d09e2 0x22fc173809d126e) (w 0x25540f789611172 0x257201fc649109a 0x255c4b385d119ba 0x24dc4268955005a)) (q (w 0xfc4ad809d05ce 0xfe58681ef12c2 0x192402e8279084d 0x39e40148b1a813b) (w 0x1f2c67641e98dba 0x4b4424846d1a82 0x170c5b0831306b2 0x1e2c6678b531b6e)))) (q (q (q (w 0xc262c9871714fe 0x324455c8d531141 0x9ec53c8732881f 0x259c184446d8646) (w 0x21344aa81ef12c2 0x2b842254309805a 0x2a4c32744f1a0e2 0x191229ec7f50ffa)) (q (w 0x55c0718e290ad2 0x344c3e7876500ce 0x118429c86210a7a 0x12fc26084f1081e) (w 0x238c2368309096e 0x1c5c2c98a491d56 0x1ba44af895712ce 0xb9c49b804712ba))) (q (q (w 0x258401f884d12aa 0x29a229ec02d03de 0x2e9412c896500e2 0x257c4ab853d12de) (w 0x25541738937008e 0x2584016803f109a 0x7144f0425983de 0x2cf42468ab91632)) (q (w 0x12fc2c990a90c52 0x1df470741c59656 0x2cac25b81c512b6 0x28f4278895712ce) (w 0x25944578a2906aa 0x164c6bd86831bb6 0x25bc52a871712be 0x9644b1863d1b02))))) (q (q (q (q (w 0x24dc023895d0dd2 0xfc426895505ce 0x7160f78961005a 0xf144c682791bbd) (w 0x35ec3418ddb038a 0x36044b7859314aa 0x1ba412c89630c7a 0xb9c49b804712ba)) (q (w 0x2584016884d12aa 0x2d7401f895f03de 0x18f46c0896f0b26 0x2574374825912c6) (w 0x25541738937008e 0x257c0f78961109a 0xec404e41c5807e 0x258c0e2807112b6))) (q (q (w 0x24dc023895d04b2 0x2584426895505ce 0x22fa01fc03f03de 0x360201fc03f05d2) (w 0x29f473640478c7a 0x2d220e2c595013b 0x39b45b088490d72 0x12145bf42598b2a)) (q (w 0x18cc52a8f3c84f3 0x7bc4b085c3108e 0x7bc4b0859b005a 0x2cf229ec4ff12de) (w 0x103c2c0c487078e 0x13c42368a49097e 0x259c38b85930612 0x7bc4b0802d12ae)))) (q (q (q (w 0xc26038884d12aa 0x4c41b682791935 0x347c34688130b12 0x24dc775830912de) (w 0x258445f890505ce 0x257c319896303de 0x114c177893684f3 0x204c298905f06a2)) (q (w 0x25540168d1f0d1a 0x18cc0f78961109a 0xbbe01f851712ba 0x1c5c0f78b5312c1) (w 0x7bc4b0859b005a 0xd6c36b82ef12de 0xbbc4b7884d12aa 0x14f42ee82790dae))) (q (q (w 0x9e660c88bf12b6 0xbbe24383c91671 0xc261738cdd126d 0x1832207c58b0e49) (w 0x22fc0f789611d5a 0x9e44b28c1912b6 0x12fe3398c3884f3 0x256c4ab89670611)) (q (w 0x7bc4b08c19117e 0x145c4ae884d12aa 0xb401f827912be 0xb41f98a8c805b) (w 0x25ac0f78961007e 0xfe3798872805b 0x7be1f285af1d45 0x2d6213cc62d08e5)))))) (q (q (q (q (q (w 0x1f3a184c2271712 0x3ebc0f144f184ea 0x2a8c1d6890d13da 0x4bc7ee45318c7e) (w 0x2074031815702aa 0x285c6c58caf085e 0x43c03e453d993e 0x43e1e281c480fb)) (q (w 0x174619284450b91 0x3382306c01b1a9d 0x3aa430646459a7a 0x18362ca8a370262) (w 0x24a2327c0690819 0x11fc02947259d22 0x1cce23a8d5080a7 0x1d023bec5b31861))) (q (q (w 0x12bc7eb43318662 0xce619c802c8f97 0x1e1a426cdc3138d 0x165464d40238046) (w 0x21a63418b7e8f0f 0x2e7a439c5b71965 0x17ac4ea4879827e 0xb7401648a793ca)) (q (w 0x22e608d8a5a915f 0x2cb245fc0f90ee5 0xec47078b1b0062 0x3122471c52d0c92) (w 0x12bc57a80a9009e 0x23fe0e590de809f 0xc5c12d80431df1 0x3b40808b530652)))) (q (q (q (w 0x1c5c6678e9b1b6e 0x12e42c98d7116be 0x36dc35c8b528087 0x2be486f49058b26) (w 0x1fbe22487ee926f 0x255638185b51ce5 0x10724abc32b15f9 0x31e467c43dd87ba)) (q (w 0xb5e16b802c92b7 0x35aa4aec5b118a1 0x161a4afc63507be 0x29824b0c5af124e) (w 0xf644b0496380d6 0x3c4a4b0c4310872 0x40c24b2c02d171e 0x15442eb4967851e))) (q (q (w 0x25b631f8de292d7 0x50c72d83910839 0xe3c20e496f828a 0x438469d800f0026) (w 0x1c2c28d82cb12de 0x5c60b88184931b 0x2d60fa80b504e1 0x9c615689652041)) (q (w 0x13724b2c0352051 0x1b9c1fb4a5b966e 0x298677180d307ef 0x43dc55c84870d35) (w 0xc3c51c4a79a0e2 0x285c6558a791473 0x2b343fe88531efa 0x55c3cc879f0f42))))) (q (q (q (q (w 0x29f60388a7981f2 0x3df43ed90710fa9 0x2b3452a87fd0d12 0x1e5c3cf8539091a) (w 0x1c40ab869b0f32 0x3eec7ad47db8b26 0x1dac6a58a8da0e2 0x1f6c07a80e7158f)) (q (w 0x145c4f285931e8e 0x28444d58a7d13aa 0x11e429088a68fb7 0xba446c87db1386) (w 0x180c1738ad112a2 0x243c341826d005a 0x177427f8a1d0c5e 0x17e452b885688f3))) (q (q (w 0x9b401684ff15f3 0x2bf6373862f0bba 0x14ea586cb1d0025 0xeec1da80090eee) (w 0x19c41138b0d071e 0x1b9c37d8afd0ce6 0x243c3478bab0b7a 0x2ecc0a4862f0bba)) (q (w 0x14ea57ec26d005a 0x2bf41f183eb09c6 0x52431785dd0b7a 0x295476389c687c7) (w 0x367c3718889098a 0x89c38b87770e56 0x199433988570012 0x374c7988b2d1ba2)))) (q (q (q (w 0x1a0c37386fb07c6 0xb9c3478bab09fe 0x2ecc31785dd121e 0x2be21f1c26d005a) (w 0xf8c15482270ce6 0x18bc2ee8bab09fe 0x9b40168bb30dce 0x245428b830a87c7)) (q (w 0x18bc37d8bb307c6 0x236a185c26d005a 0x36fc76343e394ae 0x243c34182e911b6) (w 0xc7c2ee84ff0c5e 0xb2371c26d005a 0xc2c13684ff07c6 0x279a1f1c4790bba))) (q (q (w 0x1b8c1f1852514ae 0x11e42ee84ff0616 0xc2e568826d005a 0xf8e2e18fb91091) (w 0x9b418582e714c1 0xaa43bb80088617 0x3d0411381e30ce2 0x2e84227807288f3)) (q (w 0x2e6c23c867303be 0xba4460853b01f2 0xb437386fb15a2 0x24243178bab04da) (w 0xfdc4c3871712ee 0xb8c2ee84ff1312 0x18bc487868f0b7a 0x1e847a543f78bba))))))) (q (q (q (q (q (q (w 0x145c4bc8ec71142 0x18bc48789390d06 0x13fc4c48ee3130e 0xba44608ad10bba) (w 0xc2c173897507ee 0xb4428643f785c6 0x31bc1ef84c9089f 0x294223cc6fb0a42)) (q (w 0x131447146e381f2 0x226c54586e312ee 0x330423c89791d8e 0x34c1b088c1130e) (w 0x262417383f705d2 0x1b9c27f82e30d1e 0x243c341826d005a 0x34e185862f0bba))) (q (q (w 0xae433286bb1b3d 0x7043bc88930bf2 0x1364639883515d2 0xc2e18f80f90972) (w 0x26821fbc38113e5 0x9b4530447988fa 0x1dde18f882e8dc7 0x145c4bd89d913ea)) (q (w 0xb8c136802d0a52 0x1b8c1fb85dd09fe 0x3efc2928c7c91c7 0x22243bc8a55057e) (w 0xc7c38b8d9f112a 0xb44bd89f51392 0x236c07c89d6922b 0x222451e8a550de2)))) (q (q (q (w 0xafc35d86c11b3e 0x236a378c31f056e 0x1e7c1838c831e96 0xc1e3f087e914aa) (w 0x1f841838a550609 0x1c5c40a43058de2 0xc16016830513ce 0x25d44c4906312f1)) (q (w 0xc1449c88c112ee 0x1c47ea4305805a 0x14dc28e8304860f 0x19940e089150a66) (w 0x9b437d8dd31e62 0x177431784ff05c6 0xc1647186e307ee 0x1ce2fc896500e5))) (q (q (w 0x14de4e3882f13ad 0x2392378d1071145 0x23044bb897920ca 0x1cac2a9891a902b) (w 0x2d6418181848aa7 0x174c2a984cf0b0e 0xef4154800501be 0x19cc33882271e7e)) (q (w 0x14740178ecb00e6 0x9b437386fb0a66 0x1b8c2ee862f1756 0x1ce17488cc805f) (w 0x18bc37389d90616 0xbc4bd85dd1392 0xc141cb82e311c6 0x9b401686e307ee))))) (q (q (q (q (w 0x32540388ba281bf 0x14844668fbf136e 0x272418f80df05d2 0xe5c017894512f6) (w 0x9b401688e3060a 0x38d437183f705c6 0xbe17380d30dce 0x34e4ed902d1401)) (q (w 0x31da06fc14b1365 0xf945c0414b8396 0xc8c3ea41858d32 0x271c40189b48607) (w 0xc1620289db07da 0x25f44bb880312e9 0x7c612781f08617 0x133e2e18b931091))) (q (q (w 0x1fa22a9c595063e 0x216c74245d3a016 0x18be3f48ae90fce 0x23c20b5c16b1019) (w 0x2f5a34cc8e91006 0x318c0948c9b1b12 0x200c4ff46e380e2 0x2ce059802c8e57)) (q (w 0x270a406ceff11d1 0x4c43c34889906e 0x2b6435e847a8f0f 0x12cc6b5885091c7) (w 0x1fdc60988ad1ad2 0x30ec18f82bf159a 0x43941ef852107ee 0x18cc40180f9136e)))) (q (q (q (w 0x2722456c0730396 0x27a431988ad16de 0x423c03948ad805e 0x272400085eb063e) (w 0x27a40e588ad13b2 0x1bec4db8b7d005e 0x1ce401807291e3 0x3ee4038903513b1)) (q (w 0xc7c17488cd0396 0x1cc4e480ef07ee 0xbc45689d913d2 0x3a9c0fe88f107e6) (w 0x1cc173894480e7 0x12745c24073915e 0x2302456c9a10862 0x37c4e3430b8616))) (q (q (w 0x26d440188ca81bf 0x11e445648f193b6 0x14cc4af814688f3 0xc00288ad895e) (w 0x246e18f90fe922b 0x2a0c16e802d0616 0x22b401786fb0c66 0xc00282e905c6)) (q (w 0x1fa46d58b6c800b 0x3fc15e82bf10b6 0xb215ec1cb0656 0xb7406f823711e2) (w 0x1b947018e4505d2 0x2a0c01780050702 0x1012002c6fb0c66 0x2a0c3728e4505ce)))))) (q (q (q (q (q (w 0x342a456c6fb0c66 0x24e44a080f9063e 0xba417182e7117a 0xb409486fb1506) (w 0x22b41c0863305ba 0x13fc1884005800a 0x187c4a943118d92 0x38d417382d108f2)) (q (w 0x18cc01788ad0622 0x236a456c0050006 0x259650089c51006 0x23c411b84790c3e) (w 0x65c17482d101be 0x2a0c0178e351c8a 0xb400280030df6 0x11e6456863305ba))) (q (q (w 0x236c40189151389 0x2a0c27f89d705d2 0x18cc16e802d0df6 0x11e436484ff1402) (w 0x160178005115a 0xb8c4c4831f2119 0x72c4f388db01f2 0x28044eb8ccb15ee)) (q (w 0x1b9418884ff0702 0x1bec541802f0d92 0x18cc16e802d000a 0x22b64b2895288f3) (w 0xb9c16780df0f72 0x11e4722819705d2 0x2a0c01782dd005a 0x1dca23cc6fb0c66)))) (q (q (q (w 0x20544cc85371f8e 0x51c01687432002 0x15c17182e905ba 0x21144018818828f) (w 0xf7c40388051036 0x15c34781470286 0x1b9409e861b0702 0x1bec541802f0d92)) (q (w 0xb740168479000a 0xb4417382e90c66 0xc2c3bb88f0800b 0x250c3bb8938828f) (w 0xb740168479028e 0x37c17382e305d2 0x2a0c0028e45032e 0x51e01786fb0c66))) (q (q (w 0x11e601682370609 0x65c23c81470701 0xba417380051c8a 0xb7437d8a83005e) (w 0xc2c49c40058c66 0x160028072828f 0x251c49f894d17bd 0x186e18f80f91286)) (q (w 0x34746f88b7b06d9 0x10ec40186d70eaa 0x391c27f868d1586 0xb401786fb115a) (w 0x34a3dcc63305ba 0x186c47887b90e86 0x37c01682e3028e 0xba417384790702))))) (q (q (q (q (w 0x1bec3198a8305ba 0xafa40ac073005e 0x1ee440a81cb1896 0xe0418f861b11e2) (w 0x37c23c814701f2 0x1bec54182e9005e 0x18cc03982dd005a 0x2c0a23cc2e705c6)) (q (w 0x1fdc44a8d9f0cca 0xc7c38b8acd0ef2 0xc7c07c85368c37 0x20bc77e4537805a) (w 0xc7c30d8537057e 0x162482d4537805a 0xcac7ae88e48f73 0x25dc5d489392122))) (q (q (w 0x12bc21f802d0a6e 0xbc37d86331506 0x14cc5d28e030702 0x272c069897c8a6f) (w 0x18cc541802f0a6e 0x2e9470183810df6 0x1e7c5e240d38a66 0xafc1cb87e9084e)) (q (w 0x3e425c831f18e6 0x275c4f389890396 0x2e9406983111402 0x380c29981970702) (w 0x2a0c0178479095e 0x1cc16e802d0df6 0x34e17382e30c66 0xc7c07c8f031159)))) (q (q (q (w 0x1fd451590cc832f 0x272c0e58eb506b6 0xc7c0cb894113ae 0x2a6c28581470b12) (w 0x184472086cb0702 0xbc0698e450a3a 0x1bec541800505d2 0x18cc03982dd005a)) (q (w 0x222a069c2e705c6 0xe74016831f1102 0xbc467862b161e 0xba41ad82e7117a) (w 0x1cc16e86fb1506 0xfb20cbd0530c66 0xe02188c6e51c8a 0x2a0c1748311032e))) (q (q (w 0x65e31980730df6 0x1d4c3aa85cf2091 0x2e9427f868d0dae 0x40ca23cc6330df6) (w 0x684378450b92d6 0x2a6c7e388cb0a16 0x10fc30d86cb057e 0x29c44638e35095e)) (q (w 0xc7c23c88db032e 0x414c0e583110702 0x34c45e88cf161e 0x2a0c00282e9005e) (w 0x1cc16e802d0df6 0xdba039c2e70c66 0x6ec10f8225124a 0x180c1718073037a))))))))) (q (q (q (q (q (q (q (q (w 0x2db2002c0050df6 0x3b1a039c88f10b2 0x26244bc8a51112e 0x226a069cbb301f2) (w 0x72c763831f1f72 0x22f446788cb20a6 0xba406988db05d2 0x429c15f419785c6)) (q (w 0x1e843bc8a8d0c42 0x72c45090c10ffe 0x25dc4a08ec7063e 0x273c4c789d7138e) (w 0xb8c0cb8b0f1396 0xb74016802f114e 0x13fc37286e905ce 0x14364890f0d06))) (q (q (w 0x285c69441978c66 0x83422741bb8b86 0x22b20dec0050df6 0x51c7d4831f19a6) (w 0x1c440de861d07be 0xbc37d82e905c6 0x1b2c17382dd005a 0x1436484ff0dd2)) (q (w 0x4f2106c1970c66 0x18cc29083df037a 0x4f60cb86cb0d92 0x4f44e188031b45) (w 0x8344ff895113aa 0xb401786e90dca 0x275209ec2e705ba 0x27fc4a88da31006)))) (q (q (q (w 0x6f62cd8ca2832f 0x240416c88ad01f2 0x29f4456420d9006 0x266c490894705b2) (w 0x836276829b041a 0x2ba45b386b90561 0xb42ec8b6d10ba 0x72c471421f873a)) (q (w 0x3f1a188c39d0c56 0x243c34783111076 0x233c16c88ad043e 0x1410688bb117a) (w 0xb9c71a8517028e 0xb409e82e905c6 0x836017863305ba 0x87e2b5857f1d1d))) (q (q (w 0x2bc42888d750f8d 0x2b7436e81e705a2 0x87c34783e5121e 0x2504038902f11d6) (w 0x65c1068b0f1396 0x145c0a380050df6 0xba417182e71c6a 0x18cc16e802d027a)) (q (w 0x1b047664197805e 0x3e42cd8d730b86 0x22b44dc893f118e 0x145c4d9891105b2) (w 0x4f417482e71c6a 0xbc31982dd005a 0x65e0cb89c3000a 0x8364e182371369))))) (q (q (q (q (w 0x40bc1b7c57d11d9 0x2ea4465838180e2 0xbc11b894313b6 0xba417382dd005a) (w 0x1db450b8688887f 0x1f1c07a8a551526 0x24741118d270f7e 0x164c2c08f470396)) (q (w 0x1a6a227c0710c56 0x1acc43a848508b2 0x1a0c22782731e3a 0x164c3ed8f470b02) (w 0x28444d5802d0c06 0xbc4ff862b13ca 0x368c173895100e2 0xb74106843f130e))) (q (q (w 0xba42de853b0c66 0x4f417181971c6a 0x2dcc0b5444f800a 0x1c42278a1d0d1a) (w 0x10fc4a88da313ca 0x16f40cb853b041a 0xb9c31982dd000a 0x65e09e82e91c6a)) (q (w 0x55c106c6c106f5 0x3c321bdc0f91806 0x1ff43f48a8d1e86 0x2ba4549895a887f) (w 0x19c030843f0f3e 0x3e416c89e706f6 0x276c4c989c71752 0xfb420289190536)))) (q (q (q (w 0x2df429088a7046e 0x1401786fb032e 0xb9c31982dd005a 0x65e09e82e91c6a) (w 0xb6618f8b930f31 0x18ac57890d51df5 0x31ec744437b80e2 0x20dc1bd87c50ff6)) (q (w 0x2f2c07380f505b2 0xdee315807113c2 0x2ecc4e38b7d136a 0x264c77e8ba9063e) (w 0x1bec301894313b6 0xb40cb82e7005e 0xdea1f6c29b05ba 0x263c4a089b30396))) (q (q (w 0x51c18f8bb31396 0x180c1f685170a42 0xba471a82e7005e 0xb40cb813d05c6) (w 0x1cd20a3c29b05ba 0x26fc35d86bf00e6 0x231c315839d0c5e 0x414c0e58521063e)) (q (w 0x22f44678eef1196 0x38d4173802f028e 0xb40cb813d05d2 0x3ee481b407385ba) (w 0xb42a99052828f 0xbc467819705ba 0x1cc00282e7117a 0xcb474b437b85d2)))))) (q (q (q (q (q (w 0x3e425c80d30b7e 0x34e2c9874309da 0x1cc17389131271 0xb7401682e3032e) (w 0x12145e1432d800a 0xdb40b58b7f078a 0x1654319868d1026 0x141bd80730262)) (q (w 0x271416c883687db 0x254c50089d716fa 0xbc37d8bb307da 0x65c17382dd005a) (w 0x31ac1bd80730262 0x2e544ba42d98c66 0x204c0b58775078a 0xb644c489390d1a))) (q (q (w 0xb9c002863318d6 0x1cc09e82e31c6a 0x7c4862416b86f6 0x1c43158bc9146a) (w 0x260453581cb1492 0x34c1968de712fa 0x4c40b5871714ae 0x65c039837b0b2a)) (q (w 0xb409e8e3505c6 0x14319802f05ba 0xbe5d980b2800b 0x22f4039c2dd1771) (w 0x4f65708a2881a7 0x2a6a0b5ca5711b1 0xba446d419792de 0xb6664285d083e3)))) (q (q (q (w 0xa9e153810d0589 0xe4a17ec2fd1571 0x1d60b0807d00ea 0xdf2196c58b145d) (w 0x2a4c5cc437b9a9a 0x10fe86b878887db 0x1e7c52087fd19dd 0x367a227c3230f32)) (q (w 0xe744a04459969e 0x128c6b54479927e 0x13fe004903c8947 0x14de49c8fbd12a1) (w 0x25e22a9c84d13b5 0x13fa2dfc97b0a3a 0x145c4da44ff801e 0x14844e345cf8a5a))) (q (q (w 0x170a2e7c5cf1366 0x2a2c61045d19616 0x18ce2c489028c3b 0x1162344cbb3138d) (w 0x1f9c3bc885b112a 0x18a22cc31f056e 0x38da34dc15501ce 0x552364c0f90f32)) (q (w 0x15c447246f180c6 0x3c48398a5e8df7 0x1d5c2a387588e23 0x151e2d8851d0df2) (w 0x1b1c3de8fd10bc9 0x2e2a3bac5b10bcb 0x1a046f147898e2e 0x2e1457982670432))))) (q (q (q (q (w 0x161a340c4af1ada 0x10e421885d7033a 0xeb46e78aa28f7b 0x36044a947db894a) (w 0x205637e8c369027 0xf2c25c81311c39 0x22ba426c0051292 0x213645e884d01f2)) (q (w 0x159442cc5751f65 0x365243ac51d1b4e 0x2f6c17c488b975a 0x1dd460342f9914a) (w 0x1dd637c80050a3a 0x223e37e8d5f0e25 0x225e07c8a8b09b9 0x15fc2b588d51f65))) (q (q (w 0x67c14b80a4915b 0x120e24180c6814b 0x238e36386d909d5 0x2c22478c2e3129d) (w 0x3214222490f8d06 0x24861a88cac922b 0x1ac4065863d1991 0x253a492cbad0d66)) (q (w 0x253a4b2c949000a 0x18d413249998a66 0x3c44091880484cb 0x3c3a091c4c31c52) (w 0x37541d581230096 0x145465d87031f66 0x48e28a8d970986 0xc7c08ec11d0059)))) (q (q (q (w 0x268649c872f0a6e 0x27ce4aa8e1f1f65 0x3e430890451285 0x19243758941005a) (w 0x22f437c8e2316fa 0x21d60d088749457 0x28be46a85731f65 0x1bcc3378f371f49)) (q (w 0x1a54728875494bf 0x1d5433b873a94c3 0xba445e46778e42 0xb8c49c8bb30e77) (w 0x170a54dc8af1282 0x268416e802d07da 0x330c714858901c6 0x1ba428b84c316fa))) (q (q (w 0x10c417180051536 0x2a9a16ec9510dfa 0x643b243ed80c6 0x5ec099812d1e36) (w 0x1eac0a881570b86 0x1dc45cc87991092 0x1dc43cc4aa781e2 0x2a9c2bd88e095a3)) (q (w 0xc7c220894b1276 0xbf2553c2e31272 0x9442c58591045e 0xdfc2e1817b02ee) (w 0x1fdc42487ab06f2 0x8be18f87711732 0x22bc4a18aa70e75 0x353a17ec2dd12a2))))))) (q (q (q (q (q (q (w 0x165412c8b4d0e32 0xc7c3b980ed0202 0xb8c49c894b05d6 0x254400289490882) (w 0xb744a182fd1282 0x25044a882e301a6 0x30452840d385fa 0xc7c3b940c19286)) (q (w 0x238429b82d885bb 0x288416e802d0222 0x1ffc51e88491126 0x20d44158a8b15d2) (w 0x254449d84b914a2 0xb8c49c80051292 0x111c0bd42d981c6 0x2e6442487ab0b92))) (q (q (w 0x44c470822f0ee2 0xb644a08ab11342 0x24e44a8894b1276 0x254a117c0e305c6) (w 0x387c7d985b514ae 0x130c4ac8e3d027e 0xf9a16cc9411562 0x254c4aa8fb30b6e)) (q (w 0x14dc402813f19a6 0xb408a8111020e 0x1bf429282d905ba 0x24e44a8822f1286) (w 0x41e07180d305c6 0x4464a884d11535 0x3ad41ad859b0279 0x45617189a11272)))) (q (q (q (w 0x43e42da8e231985 0x514402811b0b0a 0x1ba42de800501ae 0x2504069811512a6) (w 0x254c4f989510222 0x4444a084c3022a 0x44606989510dfa 0x4c42ca8ee7115d)) (q (w 0x3044a089a11286 0x2502060c2e301c6 0x145c45e82e300e6 0x41c45e80c10222) (w 0x2a6c4a8407392a2 0x255406e88048183 0x177c7d983e10e4e 0x3afc65d83b30246))) (q (q (w 0x16d458240dd8986 0x11c1eb41078872 0x11e28b86e91202 0xbe449287290ea5) (w 0x4a42de84991202 0x1894015847f08fa 0x28ec02383bb128e 0x3ecc48b85b70986)) (q (w 0x24fc4a48397020e 0x1ba428b90b101ba 0x34c03986fd0182 0x50445e4047800a) (w 0x41c7d98917008e 0x1bf4069800501ba 0x30485885170dd2 0x15244a8404780e6))))) (q (q (q (q (w 0x11c4a982e31272 0x1ce2968254808f 0x372a060c7191699 0x165418f80d39b82) (w 0x22bc39d82e31272 0x3764a880471286 0x3222088ca8b16a9 0x1aec5bb41158d8e)) (q (w 0x2b5a08dc31d16d2 0xd0401641238de6 0x4fe162802c827b 0xb2090c2ad0241) (w 0x47c016410d821a 0x8be161802c823f 0xb212ac6eb0059 0x1bd401642c38dee))) (q (q (w 0xb6616d802c858b 0xd22151c2a30059 0xa9401642db855a 0xbae199802c854b) (w 0xb20ecc1d90059 0x78401641dd83ba 0xbce15682f283c3 0x7920f1c2ad03c5)) (q (w 0xab41a541e5855a 0xb06160802c85f3 0xb217eca650059 0xcd401641198232) (w 0xcd652e802c8667 0x3a621a0c2ad1cf1 0xab40924349855a 0x2461568090824b)))) (q (q (q (w 0x3efa110c2ad0441 0xab47e3434b855a 0x11fe597802c87af 0xb2093c2ad024d) (w 0xab459644999b06 0x8de15682368a4b 0xb2375c2ad2049 0x35bc01646f59cb2)) (q (w 0x1dce1568a868def 0x3342136c26d0059 0xab41f44805855a 0x20ae1568a6287d3) (w 0x7a2298c2ad0a61 0xa9c01641e9855a 0xa9e1568cc4805b 0x2d42156c2ad0ced))) (q (q (w 0x2f4a33bc3a515ce 0x2732492c4d90d82 0x41a4acc9d3000a 0x70c15f49a18a3e) (w 0x19bc36b8ba093e7 0x271a510c63d18be 0x3d47094a3b8afa 0x256400089dc94bb)) (q (w 0xa94175813e92b3 0xbae16f8ff4854b 0x2702531c7031621 0xc4c1814a659a32) (w 0x2a1e2d78c9c8607 0x2a6e2a884511215 0x32ea521ca431d41 0xfe2553c4c30a2a)))))) (q (q (q (q (q (w 0x289c53a40e581ca 0x3aaa1fcc0e5134e 0x1ba47264a758d72 0x2b5e38b8f2c9563) (w 0x2ac464e84c3174d 0x2b6612a8e4c9563 0x1c0c39385b50ea5 0x17ae00085ea95bb)) (q (w 0x27e2544c62b1511 0x161a4fccacd1516 0x40ea570c4310872 0x327c7704ae7989e) (w 0x203c424837d08d6 0x18fc2fb446b8fee 0x78a579c3ad0ce2 0x2e840c18031048a))) (q (q (w 0x2bde36886d3203a 0xc7c18e836f13c9 0x173c57b871286df 0x190c1d886e907e6) (w 0x40743894af9938e 0xec437483f30b9e 0x1cca321c643138e 0x109c21183e908a2)) (q (w 0x1417882112036 0x190c4e383b115f2 0x29045b542f1915e 0x1cd2399c7f70c87) (w 0x2a4c0dd4af9863e 0x1ccc5468af91126 0x25ca57cc31f0e2e 0x18fc86849738cc6)))) (q (q (q (w 0xaf61ce82bc95fb 0x1ab65fe82630d59 0x2f02581c25d1169 0x2eba582c31f1bfa) (w 0x2c261bc9071212a 0x25e2585c11320f9 0x14bc4624b0d86de 0x1c8e0848ef50e46)) (q (w 0x13fa462c4510b09 0x131439184510936 0xcac3b847238212 0x2c442ca8a989623) (w 0x2a664f888f91432 0x109c20e80790721 0x108c04485249633 0x3bd41c889a9072a))) (q (q (w 0x42dc1d881190212 0x18fc379852f0e46 0x32040718a98963b 0x108c2b383e105d2) (w 0x46458e8079001e 0x11442428e0f1616 0x18fc58c849b095e 0x14bc3798723216e)) (q (w 0x42677a83b10212 0x1614700866f0c2d 0x18fc1088b1a8233 0x23e42c98dba8c2f) (w 0x1d4c5be8a1b1432 0x84470c47238d4a 0xbc44f147238e46 0x3c2a178c6f309a2))))) (q (q (q (q (w 0x12bc31f82f10e46 0x1bac28486170da2 0x155470780270116 0x46426285510ace) (w 0x114425784b30936 0x4241d88423083a 0x2c1c0ab46178c7e 0x1c8e2b381188dd7)) (q (w 0x247e48f863f0af2 0x259c018829303c5 0x259e31f8aa31566 0x6a470780270115) (w 0x2a43e585d703d2 0x12bc31f81090762 0x31435947cb91ce 0x7a470740c58bae))) (q (q (w 0x7a61d88085004e 0x290a54cc20f03c5 0x27c447c8a1b0b36 0x1a945b78add1432) (w 0x2bf421385fb090a 0x18fc1d880270062 0xe42521cab11d7e 0x290e77a8a431e12)) (q (w 0x2c1e55181c1126d 0x46c585c1890299 0x1ea44c2879f02ee 0x437c17689670fd2) (w 0x134458388571c46 0x7043798ebf01c6 0x109c02e85851546 0x2ac448f8551118a)))) (q (q (q (w 0xbb619583b10c7e 0x388c4f687db03c5 0x23e23d4caa30c7e 0x1ea446b8a1905da) (w 0x231455184270052 0x247c52185510b0a 0xec43798ab107be 0xa630b863f0212)) (q (w 0xbb6218836107e1 0x1abc44a86651f6d 0x78c86f820f0ef2 0x11f43e58f01130a) (w 0xfc420a81e921f2 0x185c31f83b12036 0x23e408488d70052 0x2eea107ca190382))) (q (q (w 0x333c0dc88570e02 0x27c426285551c1e 0x83c1ed8c9d0232 0x18fc2688a190656) (w 0x23e4379861705da 0x1aba0dcc02913c6 0x11f480d8f011532 0x3ae4093855d0062)) (q (w 0x6e42b38e750cde 0x235c30b863f0762 0xc601489e30212 0x9cc3c48b631435) (w 0x1acc062808b0cca 0x43e423e87cb130a 0xfc450c841503d2 0x3e342fd901b0152)))))))) (q (q (q (q (q (q (w 0x3bd4018901d0c62 0x185c31f81090762 0x2bdc5be40298052 0xa431f83b105ce) (w 0x2bcc47385848053 0x39d415386dd00f6 0xc41583e91c1e 0x4241d886f30052)) (q (w 0x126c5e640298c7e 0x131c27f83410726 0xc631f83b11dea 0x1ee007849b07b9) (w 0x2c6c25982110115 0xe441ca8423083a 0x3bd40188e0f0216 0x15ec2b4807b0212))) (q (q (w 0xc61d8863f0052 0x15a401881e915f9 0xa631f83b10052 0x13fc03d847f086d) (w 0x15ec70785690dba 0x1bdc31f8ef5023a 0x462018c3b10052 0x10cc21b841d095e)) (q (w 0x1bdc31f8ef50722 0xc601883b10052 0x1ee03d84a5213d 0x22e23f86dd0669) (w 0x22c1d8807b0061 0x17ea018c63f0052 0xa431f8e0f045e 0x1ee01884c50762)))) (q (q (q (w 0x286c38b85931489 0x1d4c1788a1913e2 0x158403d86650d4a 0x427c24285550ace) (w 0x22c21e86d11c7a 0x154437b8ef50c7e 0xc426283b10052 0x1bcc31f86d10e26)) (q (w 0x1ec1178b1a80f7 0xa401884c51c1e 0xdb43aa40298c7e 0x1ee2be87228063) (w 0xb52045c2931565 0x2a6210804d0096 0x17ea062c05719d1 0x1ea08cc67303ba))) (q (q (w 0x15e455d86ab0902 0x149c31f83b10cde 0xbe45fb41278052 0x15442ab8b47157a) (w 0x6e61b687270ad2 0x1c5c53f890f148d 0x2a606280a883d3 0xd9450d854914d5)) (q (w 0xfcc77a80a906da 0x46429389f109a2 0xa429683b1203a 0x83e31f8b1b0dbe) (w 0x1ce4108ced11125 0x26a4016822f861a 0x47c117813e805b 0x14544f186f3005a))))) (q (q (q (q (w 0x83c2fd86650dbe 0xa4293852d13e2 0x83e31f8b1b0762 0x23e2117d0d709c9) (w 0x89c3f280e3054a 0xb5c0fa8a6b1d76 0xd440aa812905aa 0x1ffc3d08a551452)) (q (w 0x164c2e38853108e 0x3fc44a78a6d00d6 0x8bc0188a1b005a 0x126c20c86a51162) (w 0x199410784850966 0x2c6c2fd86d70dbe 0x3bd426883f3203a 0x278c29389f10de6))) (q (q (w 0x46401485150a5a 0x2612016c3b10c7e 0x181410141f585ae 0xb5c53582810416) (w 0x211c3e48a551af6 0x7042c985c710a6 0x14544f1826d140e 0x1ac29389f1090a)) (q (w 0x7644a784b31162 0xa4536852d005a 0x3142101c4d107e6 0x3bd41018a1b1536) (w 0x126c1d8863f0232 0x291a101c0290a5a 0x1bd2107c7170b26 0x29041078a1b1ac6)))) (q (q (q (w 0x137c73689e31092 0x14b44f1852713e2 0xa42fb86650a2a 0x8be37983b10c7e) (w 0x3c8a153c63f0d55 0x3784113869d01b6 0xa9c35a86d104ce 0x42405489a90582)) (q (w 0xec408c80290a5a 0xb5c151826d03c2 0x80c11786d10be6 0x3bd431f802d03b2) (w 0x1ad41398c868153 0x29ac054836d1436 0x80c11785f305ae 0x278c26883f31dea))) (q (q (w 0xec431f81190a2a 0xb6014852d005a 0x227a054c59513c5 0x27442983c50f42) (w 0x315c199409d8b86 0x1b5c75c849b18be 0xb450c866f0bee 0x18fc1d886f31dea)) (q (w 0x317a016c0290a5a 0x170c429877920c2 0x49c0788a1b0b26 0x70424d88f90dae) (w 0x3e3475c857d0bee 0x18fc1d886f30cde 0x27c426883f314da 0x145429689e30a4e)))))) (q (q (q (w 0x3eda06dc02d0052 0x4012084c6650422 0xd8c08187550aa2 0x4641078a1a8233) (w 0x19943398109130a 0x2a8c58d85fb0dae 0x18fc1d88ef5203a 0x14544f1852713e2)) (q (w 0xa429680db1432 0x24747f74109805a 0x1f4c0f18a3d2152 0xa4c423825b1a82) (w 0x2d4c53f83170652 0x269c66781e90b86 0x164c38b81c1141a 0x46648584610aba))) (q (q (w 0x157408c823b03d1 0x303c47c85690af6 0x46650d87170b26 0x397c36b8a9b1f41) (w 0x19cc11d85f70d6a 0x42408c83b10de6 0x278c01680db1432 0x29b429389f10a2a)) (q (w 0xa429684d107e6 0x2b245e541278c7e 0x22c559894f052e 0x23e42c2832b01e2) (w 0x8b9432 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(2,2040039),(4,119860593524869),(5,69521425950599287018160275),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(13,153933305790469),(17,2150158272584468679683760567369749),(18,515044718533180521813973803150),(20,125908578640073),(22,125908377215028),(23,564538440425052069116923682841),(24,9408965512754617483426),(30,6653437518339196800118881595760708),(31,1062976521022120100),(32,3579091728799551922196),(33,314474552821496187610827604021),(35,9298280527665604337704),(39,4706088548475564387357162179453088),(40,13825794191),(41,126457260597391),(42,574474001627545014367587459225),(44,9408879935014238273736),(49,14647043593583743614985),(57,140204444393673),(58,35893435875760034625076810092987433105),(61,76473118411322970798145740),(62,65287897924442826694860933),(69,343045836569401765830847629152581207752729),(71,900812294652559497),(72,954848893111279669),(77,1207024624592855044),(78,4706034071859284252762977247371286),(79,62871559003799854209179781),(82,7674768878700193783944),(83,130302598054029),(84,136353803935839),(89,8412152194057900466201),(90,8781505959783715446919),(96,563003286044237884),(98,1107994922492248199),(100,62871743399174749788635270),(105,4612122919274128310297),(106,1531270604228059155),(108,571997517233665424539738456211),(109,139103590588617),(110,1135044006570106920),(111,9187505487084370067540),(112,7748434234164989026331),(114,423386195674996755),(119,9335079439123485098071),(126,30528513261090074024615941),(129,9408947485158948569250),(130,4381532849361518494536726897410193),(131,77078097834465200302645448),(132,125908377215140),(134,117107988783156),(135,109407917236246),(136,1878047779361235017),(138,1130533264211607716),(140,2832532238873307238649162559755443714832900121),(141,4611978786491584454676),(142,117108525670452),(143,117107988668468),(144,5756068780064155664437),(145,8523427206229543993549),(146,954848892909838389),(147,1031441426146664621),(156,136349710737540),(157,1148541614467260563),(158,103915459944500),(159,9002857882567748780084),(163,4612122915424025616420),(165,126035128867289459990110249),(167,1261090910469521416),(181,76167935017930529062690840),(182,986374640124461203),(183,8080543201828881580189),(184,56826376431345253139759244),(186,31435023117832309941911560),(191,467994533489602041545992814728),(193,9187451443338951557268),(194,1148544913069760719),(198,31434469665959508711882760),(202,47522051017481406482645613344060481540),(203,4706091021635264689054720682377348),(216,15089819494550180372486),(217,9002984002601855000597),(218,1040449724912705683),(219,1144041864137384101),(220,77078319145851187428081717),(221,122416726315824528765820994),(222,572010484694786068),(223,139103590490275),(226,53332152991766),(230,31435797935115607229014021),(233,10773389486384832880644),(238,125905692565556),(240,125905155432500),(241,774711505958502453),(242,1026913085091250229),(247,1040455223410811033),(248,139654687866904),(250,16643522612),(252,1148544913740783751),(253,1035923583082487942),(258,1139527817135456284),(262,154487088373780),(267,307041168527758110209454997532),(270,9408979023550479835298),(271,1139527267782991956),(272,864795044049289269),(273,89464347903039054343864345),(275,102266259734690),(277,11807303351597028188180),(280,4575283464424686755886),(281,123622995624126564679229460),(283,1139537709519003701),(287,1148557009173708962),(288,9003042556542897758381),(293,138554371768461),(298,16712114228),(300,563003285574303804),(302,103912372445249),(303,126941269622481847775969294),(304,631425288912419899384035377314),(305,105016045478050),(306,1148544913673625776),(310,15504023604),(312,64078824093971460756021270),(315,16980385985),(316,1148544913941995682),(318,14610298719827592028177),(319,1441220604597739537),(321,12130544221903226470881691335905116169),(322,32038895664264827327799312),(333,876630),(336,1148557005885292701),(337,1466420),(338,9002853371271070253108),(342,5172640920948773853858716319973429),(344,69827176439873),(345,1072087508490764745174706987016),(346,18135842874291025357209612),(350,37782658488106155097006109),(353,16443416628),(354,16443547700),(355,3136275292689568866329),(356,12101951365465422479368),(357,8560302678328783478946),(361,9150584978438899777668),(363,1581108),(364,1253428),(365,7084401006900166230069),(366,562996687028002836),(367,1013428127551529120),(373,9150598488687086141597),(375,3837386691424822042692),(377,1116998271979683893),(379,6198808653876867432469),(380,1135012671898484789),(381,9408979024653414211775),(382,16442687540),(383,126035017979635242799349786),(384,7895909108658213396501),(385,15089999660526313381934),(386,5132014195067140420346216924758069),(387,22065294523409887335260185),(388,631423173033954123608208277666),(389,564564738362135384879714967593),(392,3726625148993387438100),(396,208915598368797),(406,1540284404982276118),(407,869298643609600157),(408,626473226745202405267799023778),(409,1139514621251829812),(411,1139514621251829917),(412,139101174472756),(414,257522056057354327554863267881),(417,1107983374934859815),(418,7139715222561938421753404415557676),(419,1108012517295775942),(420,887303695867617333),(421,8264825944947502260245),(423,1040449725517078681),(433,1148524020670759074),(434,106115691282594),(438,140200551743650),(439,7896165777551680577589),(443,115464222261428487545389103),(445,122113314174702019548758057),(448,42041176329746131223739668675355287577),(450,80273342496835),(453,1540300898059345987),(455,887298196832829572),(457,950348591616016516),(458,124804368744580),(467,11953868503918762827780),(468,129660983885322677324587033),(478,954875284611965060),(479,1026932878649892996),(480,1026937276696404100),(481,1026937276964839556),(489,3800452665380647936007),(490,1148557009912398040),(491,702645110458195989),(497,4612122919272316313636),(499,8191327264457945718919),(501,1044962122311327879),(502,983009018693486863787871059973),(503,1035941177416278150),(504,1035945575865442438),(507,138555176222816),(508,982999348172499781774869766169),(510,75264709114047156185727048),(512,28991823966),(514,1139528367697362984),(519,53332421566534),(520,13134568225872583925796),(521,140204444524760),(533,1513259508011958288),(534,1040457423105220809),(535,15053020595190753755202),(537,923326993851793540),(538,139653010940109),(539,932334193106534532),(541,9408974512256620175567),(542,986377388634980484),(543,4949472509238775234883043886080148),(546,7708107968795030046200775557259324),(549,14093884498192760496175),(551,154489772843053),(553,130857454641328),(556,309517654655852330344134361124),(559,29962188663334002545867735297581394841262658625554),(564,1148544911525945506),(565,38000224651672581066525489626851418401052071133225),(566,4612235513111626752041),(567,2398355985746165415956),(568,255041944922882352690147565590),(569,1148545463832027298),(572,7822320299544079278120),(573,257522056684620191652699734036),(577,72239811696543703319511174),(584,1585320401457225745),(586,12988021090697735634960),(587,262472305868950137102397882384),(588,584376917884760118676025540660),(591,9335034403677772824780),(593,70125999554385140944257157),(595,8560262140434175893637),(597,1148554259522642077),(607,1044961021591396497),(614,68725181423645),(615,37782658542160895967404073),(618,136905574121688),(628,15302434965),(631,20937876489859058136833828505528745992),(632,119687567144357779625836585),(633,14648255077280830267396),(635,1540278906820042759),(638,22065294554938933353062422),(641,5679337158002905117586178705793049),(644,999917878962077846),(645,557138307347453677837919387672),(647,1013428127551529110),(658,75264081897717704300724277),(664,628943061641223229214865694773),(667,9298023796647515365416),(668,1265581320789745743),(670,871594416375427377095636434969),(675,77078208528443739909718206),(676,69827377766465),(677,30528587061577169355743252),(679,15385147559110341468186),(681,68916667879307815548166169),(684,628947897159993720095716720790),(685,127008962699471),(686,136354073288905),(687,1040455223679312073),(704,31435650401716857226207240),(705,487301963811353665401371977905545115148292),(726,136904567431383),(732,4685864848026679713817),(735,9187455935386055524416),(743,1121515609998917704),(744,572017632325910590),(745,1391667815899611209),(751,15436906723),(753,7416370328338242347144),(754,631423778013390785985061249224),(757,8322211925),(760,1013431976446238880),(762,604185167070210948325499510932),(765,1062977070777794724),(768,1044949475578585250),(772,89466672481051857104838697),(774,6937277362911205783909408464011289),(775,2398355985746165399560),(776,1148554809748234455),(777,1099005867796832419),(778,37782916814587380084842556),(780,139104865665236),(781,765117070277842784901568929845),(782,126034427787417572067147782),(783,1148545463832068262),(784,1261055727171215367),(791,11400556267444791484452),(793,1121514519010656351),(796,436896997912944662),(797,1139538264174731440),(801,229256698241084),(802,517285692445210994337682371364177278681104),(807,99135754491495030840303621),(808,9150634525732254580777),(809,3726625148991508217864),(813,8523702369),(814,12544240881519320178708),(815,9003074083391570214949),(816,40878426359450087458611458900663386260),(817,1387177408666705956),(821,1639370194458083372),(822,1639378441399271468),(827,102770058316503180099354629),(829,267917366081851534907446259885672749303423917843750916),(830,76775497453693314849685697),(832,42208100607864899061415723891162710217),(836,64685353331867150480482329),(837,1648386740299874350),(844,564561109960881122918252380185),(845,983009018693486863787871092757),(847,136905573966025),(848,1144045712428351662),(851,549711271869839665271319838870),(854,631425893670504636228209975458),(859,13208422760010325221414),(865,1878068121400131634),(868,15348073915430404825105),(871,1130522268155822230),(874,140203706269907),(881,40878142403238241188206586428999933977),(885,693316547667249373560845836308),(886,1139536612960993444),(888,119996218102232281298157586),(893,1013427027032145948),(903,435607955214782193932870705013816843116569),(904,37780887443024900887068680),(909,208915598377019),(910,139099160346652),(914,38552277399015948238422725936553730244),(917,623990693146725068796143673369),(918,5152356036371442906053851458633891),(921,176480140107836),(925,136900472274968),(926,1144050651304042556),(933,841831266384576189692098322438),(934,125357748953220),(940,140203706269886),(941,21104030009141631691574042389962506284),(943,124825428261900238379884582),(944,3578997148810605830161),(945,1769950938648330244),(946,1787965337157812228),(947,1261030437330010129),(948,1751958533056086060),(949,1823994134176776196),(950,1842008532686258180),(951,1013427027972522024),(952,1878069768117198868),(953,332153477494243710764112688966967449649205),(954,9408961001457536655560),(955,572025877991792693),(956,3547445),(957,972895731106521223),(958,1148541614534811808),(959,1148557009912447198),(960,2150158270771006118234128973406212),(962,3318029),(963,3579060207452598640665),(965,563005483120959529),(967,3481873),(968,3547409),(969,207993875794555023565875363844),(970,9408956488511255027847),(973,3449113),(975,3514649),(976,3547417),(977,1108012517094449353),(978,1004371444568432700),(979,3416349),(981,3514653),(982,3547421),(983,3383583),(985,572025876515373116),(986,3252517),(988,1004350551364116505),(989,4685936913317500362777),(990,623989790068512244248981659801),(993,136903425425472),(994,3481897),(996,3547433),(998,124826092160020613624643610),(999,1783483730447679532),(1000,53174799168554637821301394886822797337),(1001,1819512527466643500),(1002,1842030525603495980),(1003,5679337158002905149120721946222617),(1004,16912449588),(1006,14942340130748496445506),(1007,186923084324932),(1009,22065294554938933353062420),(1010,11806479192864413949969),(1013,1139536612759576738),(1014,3252549),(1015,4021840607618468773892),(1016,65289669037080275546341511),(1017,80273342496875),(1023,3547457),(1024,3318097),(1025,3726625148993387438105),(1026,9297843628468399939605),(1027,1026900988382969956),(1028,25390246441303524251942918),(1030,60452046936892939937783861),(1032,3449161),(1033,75264635327072508467724328),(1034,9187491979034535583942),(1035,58337681351883070110957725),(1036,900800198816596040),(1037,954843394345042004),(1038,14610298737421724516418),(1039,864771401797632064),(1040,1134987379439861884),(1042,8376949633909195151592244694401028),(1043,1143994578694602878),(1046,37782732284096247601995805),(1047,572025877991792700),(1049,267426484283577273679285231657),(1051,1261048030589820950),(1053,1139523965959733272),(1056,963850593599782998),(1057,1035908187637710950),(1058,684627416702812184),(1062,75261831061614410355777576),(1063,463924093772251209),(1064,1008886589873487968),(1068,8302016731149038231592),(1069,3481957),(1072,255046176679795866753950859272),(1074,115758705980227952252215369),(1075,3481959),(1076,127557308883055),(1081,1148554259388358860),(1082,75263934274210124822356008),(1084,8523368657784918974599),(1086,1139538262832316561),(1087,107598382910851808959569961),(1088,126034354072493372836585513),(1089,1135012671898640540),(1090,1040455222470844551),(1091,1134992872366907445),(1092,84634105432825289790136342),(1093,62871005538427247334113413),(1094,51177427936563469212387987540404125700),(1095,9187523505881194619030),(1099,1878047778421514265),(1100,1950163646374445104),(1102,869299194304897169),(1107,138552828133500),(1110,9408979006506371620904),(1111,2039860),(1113,4848070368971887026478075889385639),(1114,9335174023512558469308),(1116,73752444949314405024374917),(1117,1335320),(1119,562996686692458521),(1121,548888),(1130,140204712845519),(1134,1013431976445812881),(1135,76472417088183577151447064),(1137,1130522268021588116),(1144,12953387048),(1146,15385147574504644943925),(1147,3800484190580992712745),(1151,93091900251237576014536729),(1153,1121518367436087446),(1154,572010484828979222),(1155,8302007728900203356305),(1157,136354073264332),(1158,1031448023216103557),(1161,4686035998007800373301),(1162,940931148534509032139899019324),(1163,9408960992110882447510),(1165,69827377504309),(1166,391842307055493139),(1168,1148557008100319295),(1169,1148553161353314526),(1170,841892317138421679822616076308),(1171,9076811516241478590662),(1172,1071984270032773325),(1173,8449622213886123122823),(1175,99135643833552435346219033),(1177,3468379734762661847065),(1179,4686035973815121715225),(1182,114861087508177387602190381),(1190,126034243319974085320417305),(1194,1148538315999994006),(1195,1391681012521934877),(1196,1139537163924963430),(1197,7140250064340820585500926894350356),(1198,1148541614467416226),(1199,8523368657784785150085),(1200,76171403447234030657413276),(1201,10330415394599534272529),(1202,11275124776),(1204,12618144960200965808201),(1205,1013430327178821792),(1206,1062975421241958576),(1207,574469468155712448458019496068),(1209,32521845915531629119176253086813916266607652749348),(1217,32947139744644019507281964),(1222,574472188238806583025547362436),(1224,4612122915424361234461),(1226,11275542568),(1228,1013429226660233256),(1230,13134545706772720951337),(1232,631423777459965944126303174809),(1233,33249260523574189116170278),(1234,17613609744133712665672854680073576454),(1236,136349240836228),(1238,2190757759251544510709586683265044),(1240,2398346974700297912356),(1247,11363649245956354228265),(1256,3991977687542609296293890848450006720660520964),(1264,37782769078483210838769672),(1271,2150098845719447346883892655210500),(1273,11363464594522804396052),(1276,1878047777884643348),(1277,122113314174702019414540329),(1282,89464348029149190027550728),(1287,99135754491495030840434713),(1289,6490680590218210865775342848057392),(1291,193520556679241),(1295,12618036868861838114889),(1296,1139547610291929276),(1297,139104865656860),(1298,11363757328498919055401),(1299,18858385502),(1300,1720444885033271358),(1301,631424683969822672065683193896),(1302,14021056788619290386500),(1303,77078356066363684276207656),(1304,3416421),(1305,3468379737509561810952),(1306,436896997308571656),(1307,1540284404713701401),(1308,11363577191111498047513),(1309,1139528364005703764),(1310,3383639),(1311,2810185),(1312,3416445),(1316,4612235513113774637133),(1317,255041945365640239257001074710),(1318,51177428023221085793878941840464576518),(1319,1540282755446104086),(1320,186922815889428),(1321,9408839395470833500310),(1322,3383679),(1323,572025878662881333),(1324,10330559503190271901704),(1325,180875367579668),(1326,11363433067675876794373),(1327,9335092958719668560078),(1328,9408965512754483560623),(1329,9408839394920943370390),(1330,10331293683938851233812),(1331,13208364209916567396422),(1332,2555893126203498307718973206241288),(1333,977386677893398592),(1334,119302649348120),(1335,136904633532440),(1336,119303454654488),(1337,1148538315932745878),(1338,4612122919273859915805),(1339,122060220833945),(1340,172881056634385093000932292736330879934472),(1341,274854729019115366590001463342),(1342,21103644608689586547965367765665390617),(1344,4685968444013859700798),(1345,1121531562716569813),(1346,12654934865557425012774),(1347,1117016417613045973),(1348,15385039467770273931300),(1349,3416405),(1350,122113314269300151913193513),(1351,1139538264443338948),(1352,89467041267314542250369062),(1353,3514721),(1354,2892097),(1355,1148555360443547799),(1357,136354408833230),(1358,37783433323421443952287804),(1359,25692699239116720285319180),(1360,115465033918161135642271766),(1361,125907840344228),(1362,9335083936125573103778),(1363,1148536116775346377),(1364,14056914437307206746182),(1365,19647332235247981995261972),(1366,1148538315932352583),(1367,136905774579798),(1368,123709488275657),(1369,125907840344240),(1370,139104060145843),(1371,16980549716),(1372,262470492037476332793191841836),(1375,16980549684),(1376,7933005284632488460420),(1377,140203236532443),(1378,175934679687233),(1379,172881056634407373805982297717736447459332),(1381,105015844151461),(1382,3416373),(1383,2793781),(1384,1265580218794811412),(1385,8597146621932096512134),(1386,119307279974472),(1387,7748194943147648823083879971110956),(1388,1121520016703430708),(1389,436895898468384788),(1390,140203706245335),(1391,9408852906269715611798),(1392,138552693874844),(1393,210560839303216),(1394,126034501659974902867107860),(1395,9335169517714176401568),(1396,3514709),(1397,3383655),(1398,1720444883154198590),(1399,1139541563179573456),(1400,89464237222577360865640456),(1402,8302007725051375820960),(1404,2576175536713696705847059521380393),(1405,1607853794636169276),(1407,4612235490570833002516),(1408,9076897086833690034323),(1409,626472923960237088604745900097),(1410,126039077015468332544434229),(1412,435582533303392589543607963695422059651101),(1413,10330460422898958106632),(1414,7896165835827206135861),(1415,136903425425432),(1416,1878069767647240212),(1417,572025878663118910),(1418,1121531562515243209),(1419,1337602078234935316),(1423,8560262140434176311432),(1424,8560262144832491298952),(1425,16711852233),(1426,1121531562716471497),(1427,1589817401732931613),(1428,959356339216719933),(1433,175930383802416),(1434,999917878962176153),(1437,3837359660480806305800),(1438,31435650401713008532832264),(1439,999917328870744217),(1440,99139185689483229163495449),(1441,1261054628464893974),(1442,108202698242201285109817351),(1445,3449129),(1446,563017030140936252),(1451,262474421489152474352848510994),(1453,89464348029142593159110694),(1456,436900846740586566),(1458,23623360609),(1459,1531279404348096585),(1461,208915733127228),(1462,107598124629397786098835497),(1463,136904768676053),(1464,9408839394919600980130),(1466,436900845264027708),(1468,8781695134059420057773),(1470,136905708183753),(1471,130857454665901),(1472,9408911453064871403718),(1473,9002984003701568995476),(1475,1441220604597764125),(1478,15385039467768931754004),(1480,1071984268556165296),(1481,15385147562956551528489),(1483,1878069769794920477),(1484,1927609364018274324),(1486,186925231808532),(1488,9187541525778134745284),(1489,228700096462856),(1492,136903559659584),(1493,127558852821167),(1494,102266460979345),(1496,968378385436033177),(1497,562996687028002841),(1499,2150190453584585897409895756611588),(1502,4686022485558174400572),(1503,99135717629532080812924953),(1504,1878069769795043388),(1506,153940822007828),(1507,1139538264443338916),(1508,30528070408617471045214230),(1509,2213847999418284015624),(1513,11363577184513824161817),(1514,3481929),(1515,31435023117833409453539336),(1516,2398355975300804952081),(1518,436893145997934600),(1520,153937466564628),(1521,1720444882952634419),(1522,1139547611433074904),(1524,139103321096220),(1525,65894427067769522454855813),(1526,1004350550357254152),(1527,4612172453921891459101),(1528,89464348038143194538647559),(1529,229261395533906),(1530,2629913),(1533,1148541614467752086),(1534,1148557009711120574),(1535,139104865656928),(1536,89464237222577360865640473),(1538,1002816059322052934992117514246),(1540,9076811516241478590614),(1541,1121524414547656776),(1542,2398355985748044693540),(1544,32039670540121858879045636),(1545,1441187618913329169),(1546,7084252354570109820981),(1547,115464960131176044106907710),(1548,16711360564),(1549,572025877857476637),(1551,38387896201692564689477661),(1552,102762605759835960454053894),(1553,562997787881807901),(1554,13208332683068834390054),(1555,89464347903039054343880729),(1556,13208364209916567248966),(1557,124825649627337670324174870),(1558,1531271707766267929),(1559,262466865186185465618499870747),(1561,631419243840446821342454792354),(1562,12581147876616525348872),(1565,118761685827731),(1566,136353871487108),(1567,1148555359034204353),(1569,188022595969049),(1570,314470321470415540720478142508),(1571,1720444885033271343),(1572,8560302678878136598664),(1575,1013428677844263072),(1576,140202632118434),(1577,139103322095700),(1578,196264503443464),(1580,1279072325979054100),(1581,9887797135016103903245),(1582,14905446628856040898589),(1583,139105000005820),(1584,15237474523479968129046),(1586,9408911461310067622054),(1587,140204511650014),(1588,5760466794301891623963564903137297),(1590,9408852906269715513494),(1592,139103590449315),(1597,262463238002884740209696759812),(1599,2150175607069564678944540112306220),(1600,14362550358),(1602,208915598630972),(1605,1531270607113789465),(1606,382843353399721992),(1607,382843353668198408),(1609,4685968442362645954608),(1610,15384967400829514850324),(1611,1148557009710866622),(1612,10921224683490514436137),(1613,29319919473868719998050326),(1614,136354543083726),(1615,23623114843),(1616,8377266591295115421459993787416598),(1617,4685909895568832339988),(1618,1144052852139499615),(1619,69825498669118),(1620,572017632325673008),(1621,193522570109019),(1624,38386973864499874327928857),(1626,9408979024651467980990),(1628,14647975849154721423385),(1629,9408812373322977894601),(1630,1139538263033618577),(1631,9408852905719489896601),(1633,75264118773201901591314632),(1635,210015244501051),(1638,3137817),(1641,69827377766460),(1642,1720444884831576111),(1643,32040297616812779986280454),(1644,107598198429891477224464425),(1645,37480722203628425615786028),(1646,2535563673064374704558034179661849),(1647,136904633532480),(1648,262470492148165809933201719312),(1650,9076798001594171465878),(1651,1126035163149123747),(1653,1135025313731870844),(1656,15385147564608570695757),(1657,208915598417979),(1658,13208337187768711176199),(1659,53332153114649),(1660,841883855432596264896902144020),(1661,108211847831768195333365839),(1662,1148545463832150192),(1663,13134568226422474448964),(1664,262470492369558262365773406226),(1665,4949472509843348838667799039115412),(1666,210015244607582),(1667,9261373541367982907558),(1668,140203236507838),(1670,99135754491495030974652441),(1671,76473561164710336339083428),(1672,136902083084312),(1675,108312969494662),(1677,175930249584699),(1680,1040449725718405270),(1682,30527332525343723177058326),(1683,31433842382078812268691464),(1684,122408425186410819356295234),(1685,14094897809208564785231),(1686,2576128492272046993798198600974340),(1687,193520556564503),(1688,24483625863555102978187268),(1689,14905541226988472623148),(1690,5111771402567281864138860839272596),(1691,1148557009711014095),(1692,1148557009576493229),(1693,8043748802220925706402),(1694,14021056788617746849869),(1695,269902968788186869195566759980),(1696,4095636594410358423596),(1697,257513593465923049908695498769),(1698,30528070408622419048865812),(1700,194065480204296),(1701,21542740062),(1702,14905446628855839596585),(1704,981902380337037398),(1707,31433842382079911780335624),(1708,193520556679185),(1709,8389140539),(1710,106115355779234),(1712,140202833830081),(1723,999917878962102407),(1724,1787965337627713540),(1725,1720444885033402462),(1726,626467785877943291241995747504),(1727,1148555360443285679),(1728,1148554810553598168),(1730,175926222905361),(1731,107599010100150317097787465),(1733,193520556695625),(1734,7424248318089640411994315257593902),(1736,13208337187768711651407),(1737,129757943038001),(1739,1148538315999994054),(1740,9408947490108965724358),(1742,13208945174268498165798),(1744,1076486768202145926),(1746,122608969900183),(1748,13208364209366677250121),(1750,631424986976117399559463297158),(1751,15384967400829514850329),(1752,1044961021390258340),(1753,1751958533525987372),(1754,435579043897361968613270922097335309008913),(1756,841830662511993713534555160596),(1758,572025878662783005),(1762,9076811514592278274183),(1763,8486470664937689784454),(1764,4990042280206309504225034221305990),(1765,53332153090073),(1766,4612122919274128310294),(1770,9076770979996407218326),(1771,436900845264011312),(1772,12544240880419002884121),(1774,465523892125557326400555437718122614956036),(1777,1062977070509400240),(1778,1531279404348022804),(1779,53332421566486),(1780,1711543788650373165),(1782,1013431976379097248),(1783,1531276106215890964),(1785,1139547611432919241),(1786,2213848007114865426452),(1787,77078356169914581881782296),(1788,31133566403653505653219348),(1789,28412966764657727714304022),(1791,140202632265903),(1794,140202833731774),(1795,11363577191111095369757),(1796,1139536064413335652),(1797,1148554809546834121),(1798,136902620020788),(1800,70126220946839223790018693),(1802,9408852906269715611783),(1803,13134550210372281212969),(1805,1607818055877165076),(1806,3210102802479491235860),(1807,9076770979996205965462),(1808,1265563178176782358),(1809,1148554810553467081),(1810,5152341173534926822957440892027030),(1811,1044948926493753519),(1813,9408879927867479834831),(1815,140202632405182),(1816,1441187619047546897),(1819,1261048029516038161),(1820,9408884439714182652111),(1823,1121518367436087431),(1824,1139547610493419735),(1825,3969848465594639959279380343780892915039281188),(1826,1121530463204942039),(1828,1581096),(1829,1130525566757953671),(1830,1121530462735098057),(1831,1148541614467653792),(1833,1139527817538895912),(1835,89464237222577361335427080),(1838,7563957791726800871560),(1840,129757943029936),(1841,70126110225840185393356998),(1844,31133049971391630768676889),(1845,68009493665100585403318407),(1846,23623114839),(1847,4990042282019735149658621567631494),(1853,89766579484054497595400233),(1854,968378385436033174),(1856,1387154318989631524),(1857,1441256895997812796),(1860,1441220604597878837),(1861,65289853509024612403519621),(1865,972894631259168916),(1866,1148541614467260561),(1870,129757941997617),(1871,981897982155882520),(1878,3800466176181677662233),(1879,12618036865013211799574),(1880,107598235323386772274618404),(1881,1581219),(1882,175930383802428),(1884,139104865657038),(1885,1261030437329993745),(1886,1148557009576632508),(1888,1117018055470555173),(1889,732891939054826197901163962393),(1892,193520556646417),(1897,107598382910852910686052425),(1899,1148554810553442505),(1900,9408852905719624155286),(1901,136904768757973),(1902,1062963875161890992),(1903,153937466564616),(1906,1711436586065338413),(1907,28412966764657727445843988),(1908,10367525079719933714452),(1910,119311306506264),(1912,1116979029519540358),(1913,139653010940110),(1914,125908377215139),(1915,69825498456124),(1918,8412679160296561352741),(1919,572010483352510493),(1922,139104865755220),(1923,13208364209916566986790),(1924,122060287959187),(1926,11363649242107862130708),(1930,954848886466486293),(1936,262470492295739760873408970758),(1938,841883855432524203454439301140),(1939,107598124516805045628854313),(1940,118207835963539),(1945,1387141674538803220),(1946,89464347903048400192700433),(1949,6937173413731375992848760355668055),(1951,954875284611965077),(1955,423386198627786759),(1957,1261055729318830105),(1959,15089914069593136472110),(1960,2150190453584401461496005454520324),(1961,1589817402068475933),(1962,14647097636781151133702),(1964,1878056575655624781),(1967,238048629997616),(1968,1711473419906539573),(1969,93091014645392451370721300),(1970,1139533865322020892),(1972,47153715347179428869742616),(1973,626462040786679106993566162968),(1975,8523368653936024666308),(1976,1139536614907257008),(1977,140204713115700),(1979,1148544912062988454),(1980,1117002668414541833),(1981,1139536056761974812),(1982,11363487112520941248532),(1985,8449622206189340754073),(1986,140203236565190),(1987,1148522370530853014),(1988,9408641212894684561472),(1989,15638257736),(1991,1783483730917580844),(1992,792370484953813609180878397446),(1993,1013431975439237273),(1994,1148557007093473442),(1995,3991983132392807325053001755931206494487461892),(1996,11363433064927097757716),(1997,140204511649982),(1999,114861382656080365784367148),(2001,99135754523020228232028167),(2004,76774611528019490816663605),(2006,1035947774888738918),(2008,140204712665183),(2009,981897982156013608),(2010,1265563178176503830),(2011,1711436585125814325),(2012,1878069768117198884),(2017,1139538264443093156),(2018,13134550211474074664996),(2022,1261055727976554521),(2023,2150158270771006118245676999983148),(2025,77078245480481431196590214),(2026,2398315440155648008200),(2029,10331293683941938372633),(2031,900803494196871191),(2033,1335348),(2034,1116978479696093205),(2035,136902620020760),(2037,136354475008087),(2038,1008921229388414992),(2040,1384500),(2042,136354543026333),(2043,1148554809748267224),(2045,1062963875161702575),(2046,74959156884851884319514646),(2049,65289669010057028514816145),(2052,10367534088020646502422),(2054,13134536697924534214661),(2055,1148545462288375953),(2056,1148554259522642124),(2057,1008928926306238620),(2060,1873567272363810881),(2065,3468379732013882744852),(2067,436896998315434009),(2069,262463238002884740209226858500),(2070,4686035992510108016665),(2071,30527775260712291088408584),(2072,1044947826982125741),(2075,27918082135),(2076,99135754595081671299113028),(2077,139104865755342),(2079,12618036865012607639574),(2081,391859902328545300),(2083,140204712960188),(2085,9003056068993060732965),(2086,15054128489496454963266),(2087,37781330178397317089099784),(2088,2150158270771006118245676664365097),(2089,16710631448),(2090,1002763471934451529142858489922),(2092,136902083084340),(2093,423386199433322521),(2099,103064911087296948547690516),(2100,981897982156275784),(2102,16710983744),(2103,13135149190224514719780),(2104,1441221704109383721),(2105,1391626030229389320),(2108,70125556787483128968192145),(2109,1139537714687410376),(2111,1261037035473543173),(2112,572004987136548889),(2113,1035942826683719814),(2114,391859902328774681),(2115,169880385167380),(2116,16980549732),(2117,419244659253953566905695262797196106547206),(2121,11363649258601207734313),(2122,1441187617906696221),(2123,1720444884026638383),(2124,15089733919008555704326),(2126,2150098845719558013830939430526982),(2127,8560262142083443753095),(2128,1441187619047645213),(2129,423386197285609491),(2132,12618036868861837647879),(2135,14942245541958624911366),(2136,1121514519011033236),(2137,9408960997608574828742),(2141,3468379745758248083481),(2144,3726634145196720463891),(2145,1076479072627450006),(2146,31433842382078812268707848),(2148,1121531562515243221),(2149,136904567431381),(2155,117111814070405),(2157,1044962122512515238),(2158,6936696433976968110220),(2159,11363757328497979400217),(2160,9076811514592278274198),(2162,139104932782281),(2172,138553499181212),(2175,69827377504316),(2177,69827377504285),(2178,1950094376940412945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755209 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d642c481310139 0x22c2bd890b0d26 0x49c1b181b90aba 0x18fc1d88ef50232) (w 0x27c426883f314da 0xb428a89e30a4e 0xa429680db1432 0x51a045c1090382)) (q (w 0x7040458a6b063e 0xfcc06d8a190212 0x278c29389f109a2 0xb401485150a5a) (w 0x8cc31090988053 0x22e621860c805b 0x1db43ce87c517e1 0x164c550409d805a))) (q (q (w 0xaea06dca55147a 0x253a084c1ff1ea2 0x49e4a2811981ba 0x5520a3c1dd027d) (w 0x166c66341b99af2 0x254c46a8e5283b3 0x80e77f88ae83d3 0xb8c49c857d11c2)) (q (w 0x15bc4a281e9129e 0x2fec167854683d3 0x145c37489531026 0x7a402389451562) (w 0x43fc49c420f929e 0x15c429b820f12a2 0x253c1718047128a 0x11c4457404783d2)))) (q (q (q (w 0x22f40988b7d127e 0x20bc4a986f9132a 0x15c44a888e10a6e 0x24e400289490ade) (w 0x11c4a1894f05c6 0x1dfc3498e5283d3 0x253c0f4894501ba 0xb8c1018938841f)) (q (w 0x25141078953129e 0x15f4470420383d2 0x7a44a280dd0406 0x120435541e9929e) (w 0x18f43378e5308ee 0x37ca101c94f03d2 0x80c077820f8dfe 0x80e4a780471286))) (q (q (w 0x3744a285b30edd 0x7a60f4894f0406 0xc7c0f4882f12a5 0x250c1718939115e) (w 0x253c1018951008e 0x7a637f8b14808f 0x2cd2101c0f91c6d 0x70449242118a3e)) (q (w 0x3e42fb85f9072e 0x20546e283ee845f 0x100a119c6fd0a3a 0x1ada11dc399091a) (w 0x17aa127ccd5049e 0x10e4119425b9846 0x1fdc8504233800a 0x3cc457831d13f2))))) (q (q (q (q (w 0xb8c49c80471282 0xb8c49c835b0e76 0x11c426894081e7 0x24fc4ca894f1286) (w 0xaee4a785ad054f 0xaec4a2872f0231 0xbb6549853c8583 0x19bc19986950d59)) (q (w 0x1c84480863d18be 0x17ac4a1870312a2 0x253c02389410582 0x1624490837885e3) (w 0x3d4c4fc85c30fee 0x11c4a080ff063a 0x238219ac8f11272 0x25141788335115a))) (q (q (w 0x17ac4a189510576 0xbc602389410582 0x24e219acf551841 0x253c17188b504ba) (w 0x254402382bb128a 0x97617889530582 0x3c9215dc8af129d 0x1012160c4dd0886)) (q (w 0x97406e804721ca 0x439406e42f1929e 0x119418f89148683 0x9740f4894e86c3) (w 0x143a12ec2f1128a 0x17a47dc42f18282 0x290418f8fb71782 0xe461a0894e86c7)))) (q (q (q (w 0x1a021d8d0e5129d 0x253c00286490aea 0x251428d804704ba 0x2e021d8c3b10722) (w 0x3ecc1edcd3b0d26 0x146c1d885750aca 0xe464808391128a 0x3721d8c1010ced)) (q (w 0x19ea1eec94f115a 0x3e439d43e9942e 0x17bc42e8ae91b72 0x251c00289490bb6) (w 0x22bc023894104ba 0x251c312804708f2 0x25241c8893f04ba 0xd1220ac94f000a))) (q (q (w 0x21244318cfb1956 0x11c4a0893b112e 0x9744a386250bb6 0x144a4872f0e76) (w 0xfa426c434592a6 0x2a4c17488bd01f2 0x215442e8aeb15d2 0x7440e783451da6)) (q (w 0x24ec4a584150576 0x464023894108f2 0x9744a386250bb6 0x144a48391127e) (w 0x1cea08cc3dd129e 0x46440782bb112e 0xe4423c8941129e 0x46612e8947008e)))))) (q (q (q (q (q (w 0x9744a3862512c9 0x313c42c41d1927e 0x251428e83910466 0x225c36442bb8232) (w 0x11c23c893f1282 0x22f4457825d128e 0x21d445282bb033a 0x253c1c88119128a)) (q (w 0x2fe05f837e8233 0x14324843b0d01 0x15d412e80471f66 0x253c20289990aca) (w 0xa9a15dc119008e 0x101409382bb0232 0x22ba08cc0470232 0x2384023894101fe))) (q (q (w 0x410c45e41278232 0x12e44a78127132a 0x3062153c0471282 0x381a15dc2f701fe) (w 0x136c36086b912ae 0x22bc17bcb9915d2 0x23844a089510a6e 0x11e417189390232)) (q (w 0xd1612e8947008e 0xd1451780f312a5 0x250c119811911c2 0x11c4a082bb054e) (w 0x336a079c11911c2 0x3b4c7588235193e 0x2a2c246885b1092 0x49c6f28adb1062)))) (q (q (q (w 0x251406e872f05de 0x24fc23c81d101e6 0x176c02389411276 0x9744a380051292) (w 0x14841748a2a81bb 0x250c06e8341128a 0x296445e40f3854e 0x29342f38cf505d2)) (q (w 0x186c38b8377057e 0x312402e80f312a6 0x1e64431889b072e 0x2b645cb82f70fee) (w 0x251409389510a6e 0x14841a0864921ca 0x252449c85db01ba 0x24ec4a5800505c6))) (q (q (w 0x11c4a0825d128e 0xa9c4a1811911c2 0x147d64047929e 0x15bc30c40dd9216) (w 0x4662d5890a81e7 0x49e78a83d71191 0x74683f876b1519 0x31fa11acff1008d)) (q (w 0x28b212ec5c31b16 0x343a153ca8b1482 0x2e8a15dc66f0c7a 0x1c418682ef93f2) (w 0x3e418289b5116a 0x2a0c38989c70a66 0x320446586e5115e 0xd0617380470dfe))))) (q (q (q (q (w 0x19244da856f0aa5 0xb9c02383410c7a 0xc121a0cc811196 0x276c05989b50702) (w 0xd044ec863d0c92 0xc1664088cb03fa 0x3204465857d0aa5 0xdbc4e343458bc2)) (q (w 0xdbe64088cb01f2 0x19940848a910d69 0x20d483387c90ef2 0x15ac6a8846119f2) (w 0x55c75d88ab0966 0x189c2bf899313be 0xdbc4da800513ba 0x1b9418284d50b9e))) (q (q (w 0xc6c18e88ed068a 0x173c7748c811196 0xc1426a834506de 0xd1618e88ed0dca) (w 0xaec51081b70691 0xd263728005208e 0x2a2c1d88b0d138d 0xd1483f8799159a)) (q (w 0x232c186834913b6 0x32041b881fd060a 0x3d40338bca868b 0x2a4c4ad85ce86df) (w 0x1fa4038879f15d2 0x27644ef82bf1796 0x320426a88cb0682 0x276c77e83450dca)))) (q (q (q (w 0xd260fe83050692 0xc0607c8a3b0601 0xd2664088cb0692 0x1e843e48bf103a1) (w 0xc0446543778ffe 0x3540e843019902 0x1fdc5748bcb00c2 0x1fa43cf8151159a)) (q (w 0xe5c4594061857e 0x23b41548c8b05aa 0x403c5fe8337044e 0x32f403089e7155e) (w 0x54425981290c02 0x2ba445589b50b9e 0x1fa403580710f3e 0x264c4ef82bf1796))) (q (q (w 0x135446580051232 0x1b9464081fd060a 0x3561808349068a 0x8040ff8d9d0d55) (w 0x27e4646841710c6 0x138c2ec89c70a76 0x19bc2fd85f9072e 0xc0406a81c11dfa)) (q (w 0x277437284d5068a 0x232c0fe8341000a 0x35645783051902 0x3540ffc2e7008d) (w 0x3e46fa40d59752 0xb96172804685ab 0x194022c0450811 0xbde07f82f68603))))))) (q (q (q (q (q (q (w 0x3f12149c293008d 0x16544e443059462 0xd1632580468683 0x395a06ec56d01b9) (w 0x1ce21a4c1cb162e 0x19cc35843818656 0x1642348b908723 0x1663168f850d1a)) (q (w 0xec63aa8ac508a5 0xdfc1aa827b0fa9 0xf768388f4f06f2 0x5c21f4c28f0499) (w 0x86c09e80a321ba 0x86e2be821e82e3 0x400a10fc641151d 0xfbc85944058966))) (q (q (w 0xefc39684c30862 0x105600285ad0782 0x2ac420bc4550785 0x10862d689a88833) (w 0x10544d444198832 0x105620c838f0e5e 0xf0420a856f1261 0xf061c784190842)) (q (w 0x3bc20ac2e71259 0x2ca45c9880e8833 0x24244578047177e 0xb8c17388bb1086) (w 0x201c1cb892d000a 0xedc40c84191042 0xe3c1e088410756 0xede17189a88757)))) (q (q (q (w 0xf044208b29105d 0xf061c783b71212 0x149c2738e231351 0x24b432484d48833) (w 0x209c1e089310dde 0xeac1df85270832 0xe3c49690cb071e 0x18f437c8a828757)) (q (w 0x184c0f483bc877f 0xeac496863d0dce 0xeae1d58417071e 0x1cd21e0cbb3115d) (w 0xb8c44889091652 0x11c059899d10b6 0xeac428839705ce 0x1c540028843100e))) (q (q (w 0x105c26186e919ce 0xe3c420892d0dfa 0x24c4872874c8833 0x21041c7892d0832) (w 0x108631381fe8833 0x10661c784191175 0x217a211c8bb071d 0x72c4ce90c106ee)) (q (w 0x388c4218827115e 0x24b400286e90a5a 0xe143f983b71212 0x105c403838f072e) (w 0x22ba20bc4190846 0x2efc4078a31133a 0x201c1cb80051086 0x20644d484230832))))) (q (q (q (q (w 0xe3c49681ff082e 0x142108842882f 0x105e4d48417100e 0x206c17183c11211) (w 0x1c5447a880e8783 0x13844208ce7177e 0x2be449a8d8116de 0x1fcc17186ff1212)) (q (w 0xeac4288397070a 0x208400288431176 0x1b9c2fc8665178e 0x206468b83950c7a) (w 0x11c20b838f1dea 0x20841e088af05ce 0xe5431e88bb178e 0xe3e20b838f1a2e))) (q (q (w 0x26a21d5c3671139 0x40bc38e438f871e 0x214405984d100e2 0x22ec27689090ade) (w 0xf061c78c71100e 0xf0448890e505e5 0x13b42b788510166 0x31c402388bb0292)) (q (w 0x83c49643c1871e 0xe3c638884101de 0x200c7f143c18782 0xe3c63888071032) (w 0x43944d444179176 0x17ac42084170833 0x208402383c11036 0x11a1e0ceb3082a)))) (q (q (q (w 0xb8c48544158166 0xf042198437087a 0x108617489a8882f 0x10f421b82e91215) (w 0x242a211c3c10866 0x10dc21e8433115e 0x1a7c07744538782 0x482077c6ef0a4a)) (q (w 0x3ba23cc1830afa 0xe54485845305ce 0x10cc21e8437071e 0x1052077c8210782) (w 0x145c31e864b08f2 0x15bc42889a916de 0x108c42280ef1082 0xe3c41083c10726))) (q (q (w 0xb9e326804681df 0x10f424f841920d1 0xf0421b84331042 0x200c0ff439381de) (w 0x10dc219843d1216 0x3bc40d83930782 0x1492077c423108a 0x3bc403421f843e)) (q (w 0xe3c1ca890b043e 0x10dc2198821087a 0x2a6a077c8af0782 0x14661421f88ee) (w 0x6fe0df8aa48727 0x1f20b7c22502dd 0x10c4091407d8336 0x41e38181068247)))))) (q (q (q (q (q (w 0x35fa052c4ad0149 0x18ac761422586d2 0x2e265800a86d3 0x222a1e0c7031341) (w 0x1c140184415800e 0x106632a89828063 0x35f2211c82d0bd5 0x195c53d44339562)) (q (w 0x10f632a8d3e886f 0x8a082c5230209 0x16442c04023870e 0x11de36285e488a7) (w 0x93a03dc56f00f5 0x1c346d6424f84a6 0x10e02185ea88f3 0xbda03ac19b00e9))) (q (q (w 0xa3402342f78656 0x7560ea8046851b 0x11a23fc641008d 0x18dc02344818c8e) (w 0xa5614a8046893f 0x11a143c287008d 0x1fc02340898112 0x7ce0f9804680ff)) (q (w 0x11a0ebc1d7008d 0x21402341db83b6 0x11e1098046810b 0x78a0fdc1fd03f5) (w 0x7f40f241e383fa 0x23e0fe808e83cb 0x232109c1fd0531 0x7f4179408d83fa)))) (q (q (q (w 0xa6632b845e83fb 0x2072077c0ef1351 0x9140f142f3993e 0x117e3738ba10bfa) (w 0x160a262c7011b31 0x1944f744d58392 0xb8c5d9881e89b3 0x108442280ef09bf)) (q (w 0xedc40f44e19352 0x117e31e845e89c7 0x206a272c2e3103d 0x1392273c4e116de) (w 0x192440c8071209e 0x117c40381cb09ce 0x3bc85880e303fe 0x10844228395071e))) (q (q (w 0xa12270c4e11036 0xa161058207127a 0xc1a270c4e11351 0xd1440c88070396) (w 0x1b4c3898b7d0c7a 0x544d486e90306 0x1084422838f0242 0x562b883b7103e)) (q (w 0x5600a85291351 0x10bc7a8866708b1 0x103c4f0886108a6 0x247404e83cb00e2) (w 0xc7c0e5836f0c4e 0x1e6431081d0813b 0x388c5c988270fee 0x27448e88190a5a))))) (q (q (q (q (w 0x7fc22f88070396 0xe1400286e91086 0x21041ca838f0fe6 0xc7c210884509c2) (w 0x3bc00a885109c6 0x137c4d440159352 0x211407780151036 0x22bc4d440158842)) (q (w 0x2c94453409d802a 0x7fa077c6f909da 0x28dc41f87a11112 0x4c407789c30796) (w 0xd6c48240ef87ee 0x4c44c380ef143a 0x19240028a0907ee 0x11a077c9c305c6))) (q (q (w 0x4fa090c1f3093e 0x3f9462c41838586 0x1b0454f430791f2 0x7400f8019056a) (w 0x768368a0c8033 0x261c4bc90e512e9 0x41bc198401f85c6 0x24b469086cf140e)) (q (w 0xad601489fd0a2a 0x35c013804b082d 0x26741cb8b83083e 0x72c28a8a19056a) (w 0x1b0435e89ac804f 0x12e0e5906709ae 0x89a06bc00514dd 0x2a22143c28d050e)))) (q (q (q (w 0x362c7e742b58396 0x2124315839d08d6 0x13645ad4331941a 0xcc21c2c62b15e2) (w 0x21fa198c30f0636 0x1f7c418885b0cda 0xc7c315839d0662 0xc447aa886f0636)) (q (w 0x10a4246803c8663 0xe740d8880b0662 0xe145db880f0c56 0x3b4187831b0f82) (w 0xc041888101141a 0xe74506830f070a 0xc4408080ed0c56 0x81a180c80f0f82))) (q (q (w 0x203c3e08065008a 0x30442e982b6808b 0x35342468463053a 0xe7472b840d0812) (w 0x4043b5862b0396 0xada198c31101da 0x18ac0e5829d0c5e 0x1fdc1e48f90871f)) (q (w 0x1dac6a687630f6e 0x18ac022838f070a 0x1f04180839d0396 0x283418880ed0202) (w 0x2d9a1c7c1491186 0x216c41887e71d02 0xfec1c7803d133a 0xcc418881b11016)))))))) (q (q (q (q (q (q (q (w 0xe740e5862b008a 0x28343e0880f0602 0xada01ec1491186 0x20c43bc885b1e4e) (w 0x121c60884d3106a 0x11401e84030476 0x524461880f0602 0x18ac0e5839d141a)) (q (w 0xf615a83110202 0x52477689d315aa 0x116640851f13e2 0x24b44e08ad50d4d) (w 0x6c621c843109da 0xad604482e70849 0x27208cc5af0231 0x26009800f0012))) (q (q (w 0x17c46278ded0466 0x12406640138a3a 0x15b474f404981a2 0x104c4f440cd8ac2) (w 0xcc661781768603 0x2e0a1c7cdc91ba9 0x18fc58f43958776 0x386c66c43b7875a)) (q (w 0x2b8c3a443fb8396 0x5147128e3e8813 0x10362b384c30dfa 0x13da1c7c4c3071d) (w 0xf2c31481ed150a 0x105e18b8f32881f 0xafa210c2e913e1 0x73c2f64429a0e6)))) (q (q (q (w 0xca43348afb0cd2 0x116623a8edc839f 0x3af4199845114c1 0x117e55f87210cea) (w 0x14220eac1d5008d 0x11ae1f78a630a86 0x2cfc0a083ef14e5 0x170223ac5b50992)) (q (w 0x79c5e444c98916 0x2afc19c874089b3 0x13862b1800889bf 0xa3435a44e38ae6) (w 0x1ef2272c47f0ce6 0x385473744e7893a 0x27227fc7030b62 0x161a284c90d1256))) (q (q (w 0x2b0462483af08ea 0xb9c15a808907c2 0x67409d84af0a36 0xebe3628922856b) (w 0x198c0b387cd0fc1 0xafa23ac32b053a 0x218c3bc88810366 0x6120d9c1cb10d6)) (q (w 0x18b449441858a26 0x9865bf82608a4b 0x2362296c68d19fa 0x45229bc9d50e56) (w 0x77e33f81df0772 0x249c3ac847d09fd 0xee62d884c30a26 0x1a4c35983910ca1))))) (q (q (q (q (w 0x1b5476c4391893a 0x14ee0d1881688fb 0x1ac229ec49d0011 0x522a1c4a90cf2) (w 0x3b622a8c007001a 0x77c00a8145018a 0x257433c86b50ca2 0x2c36c86db0aa2)) (q (w 0x12a438285b1187e 0x35841b38e050012 0x562b680088017 0x522a8cc4f0011) (w 0x154e2898c4f0ac2 0x313c2b285750011 0x19cc01f4557834e 0x175c2d98008807f))) (q (q (w 0x149c2b684af0ac2 0x25ac22d80088ac3 0x141a16fc51b05be 0x1d6436c8e4b1b42) (w 0x284222dc7030eae 0xbe412645079ec2 0xbe62c7854e849b 0x222a7cd3709c5)) (q (w 0xf04273819d0be2 0x2721e0c5b10a3e 0x1e0088007001a 0x1f4a006c7030a9d) (w 0x235441d40119b0a 0x15ac00444e791b2 0xad22a7c8d50afe 0x146c25785d70f7a)))) (q (q (q (w 0x2215ac5b1001a 0x1c2ba856507b6 0x108446643db8a36 0x38e425480088843) (w 0x16c463386d70a5a 0x2b7400445819586 0x40aa22fc8d508be 0x9ac0fd44f789ee)) (q (w 0x3143ae826b9f0e 0xb1409e81468b07 0x51e1f2847c827b 0x2b7c63686d90b05) (w 0x9721f2c5b10e06 0x362c3ee447d942e 0x10622c1cc9f142e 0x3e7c5e044498892))) (q (q (w 0x18d413045859482 0x12bc3468f9b04ca 0x19cc05183e884c3 0xfa60328f2084cb) (w 0x38143ab87270011 0x14222c7c5b10e06 0xd4c23e413b8276 0x2f0467984488a13)) (q (w 0x112618f8a411f6e 0xcca2d5c3170e35 0x1c0c823845f0d2a 0x171e339896c88bf) (w 0x2212ec35304b9 0xf6c2b285750722 0x149400445cf8522 0x2a292c68d1586)))))) (q (q (q (q (q (w 0x2e16b895d051e 0x22141c06d0505 0x15e446a85d38ace 0x1c24f85808bcb) (w 0x28403f80ca8b03 0xa1c27281ab0ee6 0xdac1b6836714ee 0xee423b855317f6)) (q (w 0x249c70a908300a6 0x130c2c085710e06 0x1fe00385131562 0x22143c6f30729) (w 0x66c72e43958af2 0x11de18f8c148773 0x187a2c0c3df1edd 0xf7421745e783e6))) (q (q (w 0x102a1eec58d091a 0x2ae21f4c40307d2 0x235a201cc45212e 0xbb2205c1ff05ca) (w 0xbb63fc87fd0f36 0x3e4176822b0a11 0x214c3cc8acd06ae 0x1de411545098f42)) (q (w 0x11fc7e1422b8ffe 0xafc4fe83970382 0x2b3407c894d192a 0x17b61bc87f70bd3) (w 0x165c24386851501 0x22846958cfa8bdf 0x286a2f8c85310d6 0x2a5474445f39dfe)))) (q (q (q (w 0x11be34d846e8bfb 0x11bc09583ed1af1 0x1e6c5498d8b103a 0xc7c74487f90ffa) (w 0x326c83f8c7a87db 0x214c24385990f42 0xd4c1ab825d1572 0x48c485425d87da)) (q (w 0x70c4f041238ab6 0x2ec4304816088df 0xc7c1bc83510282 0x72c70d899c8b33) (w 0x115c6c9833c8c03 0x2a5c447433d872e 0x1e840e844578dfa 0x19bc11746058ffe))) (q (q (w 0xf2117c5dd0c5a 0x153c50d403d89da 0x1de42f88ab88c13 0x349c4d1810903d6) (w 0x311431381cb039a 0x2b9444d874e839b 0x353411883731a52 0xc3c62281cd04ea)) (q (w 0x189c0e580610636 0x7362be88c880c3 0xdea118c63d1c81 0x1e7c3fe85830a12) (w 0x2b3451c87a110a6 0x1b0423d43738f32 0xdee31381cb1bf2 0x27d223dc57713d5))))) (q (q (q (q (w 0x2f1421343018602 0x286c2d8807e8a13 0xdf45fa8a6480ff 0x184e2be89768c1b) (w 0x315230bc32913e5 0x261230dc99d00e2 0x5b469d462f9c92 0x18c61cf864e82db)) (q (w 0x97e622835f04bd 0x2d5a2abc51f0aad 0x3ae231bc4bd0976 0x11fc33786419cc2) (w 0x1a464742938526 0x15a40044647873e 0x124c5ee464b8af6 0x19364e088b11ef2))) (q (q (w 0x1f3a0eac08503a9 0x1702327c3170652 0x192a0c8c0c30322 0x435c1694655954e) (w 0xb4e2618431086a 0xecc21c83d917d5 0x3ae221ad0d7010a 0x179450c467791aa)) (q (w 0xde22f2c7991622 0x214c3ff822b18f6 0x1a4095876d209a 0x17940a881570076) (w 0x269c5068eff1436 0x19e64c280f1063a 0x17b450d85891241 0xc745938eff0b86)))) (q (q (q (w 0x19e44e98bb31432 0x235c724898511f2 0x17222f6c9c113e2 0x1ff442985c306c2) (w 0x1e643cf87a11482 0x94c095828286c3 0x1e841be815102ae 0xc6c2e888530ffe)) (q (w 0x3bdc1ad859b16ca 0x1f3a33cc9c1134e 0x2ccc12982830372 0x174442987ff0f42) (w 0x166c5b2831b061e 0x3d40738ef706b6 0x26144d38a0d0cf2 0x3a220dcc9c113e2))) (q (q (w 0x5443fb88491a5e 0x269c1b0831f0ee2 0x20740c786f084a7 0x285c6c58c9f07da) (w 0x5521f6c3610b86 0x37a41ab828318f6 0x1ffc5208e8906fe 0x39c1f688531092)) (q (w 0xc7c1b0825301ea 0x6e450d854f1432 0x27c44c289a7141a 0x235c72485ed1382) (w 0x339459088728373 0x5440ab812900ba 0x145477f8a1b0bca 0x94e38580f1130a))))))) (q (q (q (q (q (q (w 0x643bc822b1119 0x55c41a82510076 0xb041bc837f1686 0x17243fb879908ca) (w 0x274c59389f90b86 0xc744d38a0d04a6 0xb9c01dc0f1130a 0x42c2bd816c8457)) (q (w 0x1dec61e809d0a1a 0x130c28a84350e16 0x42e003822b11f2 0x28642a781bd1435) (w 0x274c07c816d9766 0x8ac47c89850216 0x39244f888d70372 0x214c5b28a1a8217))) (q (q (w 0x1c40ab87a10bca 0x3c44f8810b1382 0xf6401341b991ae 0xd7c75c80279a82) (w 0x2f8c242848b0e8e 0x3c342e286bb053a 0x28c452a88531f32 0x1e643cb87a1159a)) (q (w 0x1bbc397802913fa 0x6f633b8a1b0b36 0x4a43858e1f1d71 0x9a115c5150986) (w 0x1d1c1af8eb908ce 0x12cc35d829d17c6 0x22c47cc8f0d0b8a 0x2b345188a5510a6)))) (q (q (q (w 0x1e643cb87a1037a 0x1bbc397802913fa 0x9e33b8a1b0b36 0x34ec70f8e8b1879) (w 0x12cc38585671d72 0x9c0a6806b1162 0x130c08589850456 0x145446b80f113e2)) (q (w 0x1c47c81b90af2 0x27c433b8a1b1dfe 0x132440e402791f2 0x2540a68d790316) (w 0x188c142418b80d6 0xa5c06586b500ba 0x2e40c588b10966 0x269c5068985044a))) (q (q (w 0x2c2a049c0930e06 0x35343c2809b00ce 0x24c08d87e5170e 0x113433287150e32) (w 0x5ec18c83810e6a 0x1e5442d889502ee 0x1f9c3bc87ab154e 0x1e643e088491436)) (q (w 0x24dc86f8b990fee 0x9c50c832b1622 0x6e401489fd0396 0x235c50688f901e2) (w 0x10f2013c10b13e2 0x1cc450b8ab906d2 0x1f144298617082e 0x1e743d08acd1482))))) (q (q (q (q (w 0x55c2c685970f32 0x19e38b80710082 0x286c5b8833b0755 0x193402080670b12) (w 0x28344e0857d1432 0x42c4f888d7134e 0x30f2049c007004e 0x242c1d38e1f002e)) (q (w 0x35042a287ed133a 0x122c6bd8ab90c9e 0x2f8c2e2866706be 0x29544298f0d0e62) (w 0x1e845668a311482 0x269c50687990f2e 0xc5c2cd84c309a2 0x72c38b8aff0652))) (q (q (w 0x387c77940178e16 0x130c28a870b19ca 0x22c400b814c8317 0x126c20f8e8b00ba) (w 0x30f486b83b307b2 0x2864169818b0252 0x19544fe8a1b0afa 0x24c1f980290a2a)) (q (w 0x42c4f888d7130a 0x15f450c4017804e 0x1c40ab83610127 0x24a0dcc9a71382) (w 0x195450d809394ae 0x235c00b81b9037b 0x5e013810b13e2 0x20dc6bc8c470c9d)))) (q (q (q (w 0x214c42387a114aa 0x3d42cd8b6519a6 0x8ae0e18fb88373 0x30c057864f0fa6) (w 0x4bc6bc876b04fa 0x1e4452088370b56 0x172442988490f42 0x1c407380f50926)) (q (w 0x37fc38a87a4815f 0x2274186832f044a 0x1c0c1b380af1162 0x15f450c81b91436) (w 0x26144d38a0d1382 0x35245b240af800e 0x81c0ec8bb6844b 0x64a0ecc7c11136))) (q (q (w 0x2b42a687bf0f5e 0x8c40486c3040e 0x26741578667176e 0x28c45c9814b0cc6) (w 0x176c0e781d9159a 0x188c02e8a071162 0x10745f585811d16 0x10e423083d90936)) (q (w 0x4a461e90d70766 0x72c38b859b0316 0x15f44fe8a1b1432 0xfcc01485150caa) (w 0x27c44d38a0d015e 0x8e07380f509a2 0x894429812f0c09 0x346c4fd40af96ca)))))) (q (q (q (q (q (w 0x4bc3ff876b0297 0xc7c1f6883710a6 0x27042be8a1906c2 0x8c0de89a7141a) (w 0x9c00b80f501ce 0x5e08589f111ae 0x12f41ff83f513a1 0xc542e48a070d7a)) (q (w 0x214c1178f9909ae 0x2b3454589f915d6 0x1e5c3d089fd2112 0x200c16386470f32) (w 0x269c50689c114ca 0x8e2668a1901f2 0xd7c3d083270a05 0x32c44298b2706ba))) (q (q (w 0x170a013c59b16ca 0x27f45c688491f62 0x286c381821d208e 0x269c5068985004e) (w 0x27c42668a1901f2 0x5c4e9810b11ae 0x2b3c7b14027800e 0x18fc3cc89fd12b6)) (q (w 0xc747a9803b13f2 0x2834011802706e2 0x274c07c89f10216 0x2862011c8d7002e) (w 0x70c376843d0e62 0x1ae42438bd30382 0x37bc18685c90d82 0x29044fc885309ae)))) (q (q (q (w 0xe5c1cc8acd1516 0x10464687990f42 0x1c407c89a714ca 0x42c4e0880313fa) (w 0x235c00b89d313e2 0x1b0452e87ee804f 0x290426b84dd0e62 0xee07c8acd1516)) (q (w 0x2e344248b650c11 0x3e419f81bf13fa 0x21245c6803a837b 0xca407c8b650e2e) (w 0x2e7401d41bf917e 0x22c201dc0f91516 0x73e07c8ebb0756 0x73c3cc8b8d0075))) (q (q (w 0xca418681bf1436 0xfcc0de8a19117e 0x27c40858985004e 0x235c00b89d301f2) (w 0x23e40b6802311f2 0x5c4e980f90046 0x1e0200bc9f111ae 0x5dc0bd81c902d2)) (q (w 0x2b347cc87a71796 0x8e07881570f32 0x1ad4439867316e1 0x9e003863f1566) (w 0x35e40c3827d0185 0x59c0358095029a 0x30e2db8e2e8077 0x42e28989071939))))) (q (q (q (q (w 0x5b61cf8a5b0c61 0x220c3cf7902ad 0x6f628d850f21c2 0xcda0e7c007044d) (w 0x1c19741d9800e 0x89e003836c843b 0x40a117c0070665 0x1c6ae4103800e)) (q (w 0x9f6003846884a7 0x8fa141c0071a75 0x1c619423f800e 0xa760038364850b) (w 0x3e52150c0070541 0x1c16542af800e 0xb1e00384728583 0x1faa06cc00701b1))) (q (q (w 0x1c13142cb800e 0xb4e0038c5084c7 0x2eb2184c0070611 0x1c0824315800e) (w 0xc5e003896e820b 0x65a03ac00700e9 0x1c4c64197800e 0xc9e003895c8633)) (q (w 0xc2194c0070d59 0x1c02c4031800e 0x9e6003827880b3 0x14ea15ac0070569) (w 0x1c296432f800e 0x98600382608667 0x2a19bc00708bd 0x1ac0a64007800e)))) (q (q (q (w 0xd7c2d481948017 0x25404c8419087a 0x185c20b873702d2 0x29043d7817702f6) (w 0x1e643cb87a7159a 0x1c5c19580f1029a 0x4a45438c08812b 0x269c50685e1012a)) (q (w 0x18bc03882771432 0x42c458870b11ae 0x26142a981a311f2 0x2f401d4099802e) (w 0x1e7c3d5817702f6 0x437c3f387e90f1e 0x3c403881cb0692 0x9e4003403b8656))) (q (q (w 0x27f404c80079436 0x68c45888f90076 0x269c50685530216 0x261413b8a1911ae) (w 0xee4e0862f002e 0x27e404cc79914c9 0x9dc50c832b017b 0x274c07c8017130a)) (q (w 0x42e31788d70076 0x144433984591fe9 0x1c2c1c182cf053a 0x7b412f414d8346) (w 0x304455c8a07015a 0x5bc48584610ab6 0x53413982530512 0x12dc4d38a0d0aea))))))))) (q (q (q (q (q (q (q (q (w 0x16bc7fa40ad8976 0x105c26b830d015a 0x2b3454589f90c2e 0x1e643cd839f0732) (w 0x286405d8187191a 0x27f407c807104ee 0x270401d89d31006 0x42c47c862f11ae)) (q (w 0x992056c017130a 0x22745e9829d0382 0x27e426b830d0d82 0x26407c8acd1516) (w 0x3e44c280ad1162 0xec4e9880313fa 0x23e431788d71382 0x200c4fe80070216))) (q (q (w 0x235c4e0803b13a6 0x1e3178985002e 0x22c4094806b0129 0xb7c33881a9037a) (w 0x269c50687430cfa 0xb0438585e1095e 0x9dc50c862f085a 0x18fc00b88d7130a)) (q (w 0xa3c013403b800e 0x12bc01d8a1b064e 0x9e4c28017000e 0x176c62280211f2d) (w 0x398a010c99d0c4e 0x8450383df1f16 0x1c5c39b86690cce 0x2ac41f989a7141a)))) (q (q (q (w 0x23e419584af0a36 0xee4fe82771432 0x22c452981290015 0x393c61f81a90db2) (w 0x59401d8a1b0b62 0x5dc0bd830702ce 0x216c3cf87ab112a 0x1f9c3f4877915d6)) (q (w 0x27f40e590df0fc2 0x286447c832b004e 0x261428d862f04ee 0x1c55889d301f2) (w 0xbaa005c8d7002e 0x1c00580278346 0x5a003c017130a 0x2ecc4e9400b9e0a))) (q (q (w 0x1ad414a88b08077 0x40ec3cc849d0406 0x19bc2b789d30bd2 0x11fc4e088d7002e) (w 0x26618e90fe812b 0x1fc056c00711f2 0x286401d807f802e 0x23e418e88d7012a)) (q (w 0x189467f4095800e 0x4843c18a070136 0xa5414f81c100c6 0x1b470382bf02f6) (w 0x216c02e8f7900d2 0x20c464687790f5a 0x269c6ec839d106a 0xc7446b80f11382))))) (q (q (q (q (w 0x2c03f8a1880c7 0x2544fe806313a6 0x5a005c00711f2 0xee50c803b0ae2) (w 0x235c00380170aee 0x15dc00b400b8016 0x1a605e89d280c7 0xe42036c56f002d)) (q (w 0x61411381ab0522 0x154c2b68c9d0b1e 0x28640568a1b00ff 0x3c418e806900da) (w 0x1c1b8801711f2 0x18c005c8d70016 0x235c003800b0076 0x17ec25880a68017))) (q (q (w 0xed40ed8037084e 0x10ca01bc481010a 0xee2b1863b0506 0x2b9c01d82950355) (w 0x146c003837105ce 0xc6201dc0170016 0x1c5c57f81c11546 0x235c55889d301f2)) (q (w 0x1a600b800b095e 0x1a450d84e5064d 0xc74048851b006e 0xec17384af1432) (w 0x1c00b8ab111f2 0x26450c40378016 0xee00388f90076 0x2740de82d103a9)))) (q (q (q (w 0xc9c784828d2062 0x1c0c2d88e6307c2 0xb9c01b803b1436 0x2c558851b095e) (w 0xee0318037802e 0x286c01d891b1431 0x2c003803707b6 0xb04350400b802e)) (q (w 0x18fc2168aef04ce 0x32a00bc4af1ee2 0x7f400540378522 0x272003c00706e2) (w 0x45c143400b81b2 0x18e2db81b08077 0x2a034c31113f9 0x3bb443c81230076))) (q (q (w 0x2e26184ed0292 0x1a01dc4cd13a5 0x2164c2806d85c2 0x23e404286770be5) (w 0x21477f88f88123 0x42542438c2e812b 0x1fdc1ab81770b8a 0x2c4408d87ab1526)) (q (w 0x2dfa04cc31d1732 0x194425682270ea2 0x3a4c37981af018a 0x2640718d350cc2) (w 0x41c439844105ca 0x24450c80951436 0x371c53b8dd50b12 0x283427684c31dda)))))) (q (q (q (q (q (w 0x270447c8149134e 0x504385808506e2 0x40e2048c9f1000e 0xb940034095890e) (w 0x32c35485fa814f 0x22c4001804d03c6 0x2ec4249805103f6 0xaa422a845d0b82)) (q (w 0x73c65a8589043e 0x1c11382d30062 0xc633788d50e42 0x14c2288a731215) (w 0xdd2026c0c701a2 0xa04249806f0322 0x5740af804c80a3 0x1d4406283ee809b))) (q (q (w 0x1b7c36e8b350a1a 0x115422885ff055a 0x50438581070012 0x134823866f11aa) (w 0x91c12180511162 0x411c1108031047a 0x17cc1b888d52112 0x27f459380070282)) (q (w 0x1e343fb8a0707f6 0x27c44e080a713f2 0x274c07f8085063a 0x2862018c8f90122) (w 0x2444e98031099a 0x17cc042403191f2 0x1a2026c9f111f2 0x19dc4e9907b01fe)))) (q (q (q (w 0xc44e088f9009a 0x269c57c4069814e 0x21405389c1141a 0x2460348a1913e2) (w 0x346c74983430709 0x38c07580fb06f2 0x2e4c04c87f70f82 0x162443989fd0882)) (q (w 0x269c28c8a770016 0x23e418e89c1141a 0x50405380310e0e 0x2140348a19000e) (w 0xec0488a1b13e2 0xc647c80691432 0x15bc50d90ff1431 0xc447c831d17f6))) (q (q (w 0xee0038141010a 0x1d0411e82210425 0x387c46e86b10db2 0x40ec08c90c3093a) (w 0xdc4844866f0ae6 0x1c0a080310a3e 0x3fc1fd89fd0e16 0x29c47c8085063a)) (q (w 0x281c4e0803b13a6 0x115432f8d4280d3 0x116c458858706a2 0x3a5436586dd0ce6) (w 0x286c56f83270b62 0x27f40348a191836 0xec4e980ff07f6 0x18a40a0870b21c2))))) (q (q (q (q (w 0x23e418e89c1140e 0x29c00380310a3e 0x7bc81d4069810a 0x24603480070062) (w 0xe5c0e0862d1b61 0xaf417b8aff13fa 0x43844e9890b01fe 0x1c5c0a0803b03de)) (q (w 0x147c47c831d1382 0x21405380070062 0x24450c80690e0e 0x16c436a82108077) (w 0x1a401d8a1b0d1a 0x82018c0070062 0x8e40b4816702ca 0x1eac208817702f6))) (q (q (w 0x1fa41d18aeb10b6 0xafc30087e10fce 0x23e2010c1cb01fe 0x133c50c403b8be6) (w 0x29dc33b89fd0b12 0xc7401880070052 0x90c109406991f2 0x2a8c8238ab3010e)) (q (w 0x9d45ad4091876e 0x5944368bb70ed2 0x5ec11c866d02ce 0x216c3d5841102ee) (w 0x1f9c3f483a50f8a 0x72c3138f630c02 0x19d4530809113fa 0x28344d3872f0e42)))) (q (q (q (w 0x3fc220831d06e2 0x5ec3c28c5a8123 0x1eac60990950fa6 0x2e643fb835306ae) (w 0x286417b8b970236 0x1a44e980ff0122 0x25542ae890b0882 0x1c0c053814100c6)) (q (w 0x281c042831d0076 0x148c1f988f9141a 0xee4f880070062 0xd3c2ac86dd0f45) (w 0xf7c38385230282 0x1b742ae805480d3 0x1562628f771b2e 0xec31a83df009a))) (q (q (w 0xee00380310a46 0x1c0a0850f2075 0xbda026c0310076 0xb9c0448c49072e) (w 0x274c47c80070a46 0x2864018803b1562 0x14c44fe4089809a 0x1c2c0448f63037a)) (q (w 0x28645b588950ef2 0x261418e8141009a 0x3fc0038a1b00da 0xec55889d311f2) (w 0x1b841f2404d8062 0x2aac0a08b3f06a2 0x27f418f82810396 0x4ec50c88b1130a))))))) (q (q (q (q (q (q (w 0x16c474a82b5197e 0x1c291804d001a 0x2ac44e980ff095e 0x13647c80310076) (w 0x6d4442895f1351 0x148c01d84af009a 0x1d2018c0070062 0x2ae201dc6610996)) (q (w 0x1ae442486870222 0x174418d830f0bde 0xd6c1588ca70b86 0x1872026c59b1dee) (w 0x21241e783c90566 0xa047648b3b10a6 0x1b6314806f0926 0xc203ac04d13a5))) (q (q (w 0x28344d380750126 0x1c2c01d40759382 0x281c03a8a1a8113 0x153c50c4075810a) (w 0x3ee40e185848123 0x24c3fb814a8127 0x4152049c31f10e2 0x204411d8b3b190a)) (q (w 0x212c1e780651482 0x24c2c1876b1092 0xc7c16e80ed0202 0x29c31480450122) (w 0x269c276851913a6 0x281c0188007141a 0x11603a80851382 0x274c53b857b10e5)))) (q (q (q (w 0x19603a8031000e 0x22c40a0819b0075 0x24416e806d01c6 0x1c0c02280a700ca) (w 0x28344e0808500ea 0x27c45038031000e 0x217c88288b08077 0x27f41e1899d00fa)) (q (w 0x109420f863f072e 0xc4218849b07b2 0x100a022c0070a46 0x29545498aed0922) (w 0x32a43fa87fd0d0a 0xd6c2cd82811c62 0x414022855880cb 0xc3c03288b1010e))) (q (q (w 0x62c77b835b0636 0x269c50d81410e16 0x148c4f88031141a 0x281c01d80a7000e) (w 0x9cc1dc4045810a 0x1fdc609837f1162 0xc7c1db89fd1726 0x70c245843c80cb)) (q (w 0x2a4c2e282f91f6e 0x58c5208b931f72 0x3ca43fb87fd0b12 0x26a47788c131e12) (w 0x21c04180791162 0xc44d3844100ca 0x19618f80070a46 0x50403189551215))))) (q (q (q (q (w 0x195450c89d300ca 0x21405380450a9e 0x27c401d83f30a46 0x155c01dc031000e) (w 0x222022c0070062 0xd6c71888b10282 0x3bc45b588950ffe 0x16bc1f3831f1436)) (q (w 0x15c47fa8a190782 0x29c02289850aee 0xc401d819d0a3e 0xbc47fa4045800e) (w 0xc4003803b008a 0x29c01e80068077 0x10fa01ec9f11382 0x38ac0cd85990d9a))) (q (q (w 0x286c45887f70f82 0xc7c52b87611726 0x130c0058a1913fa 0x1c2be81130a32) (w 0x27c44e0803b0062 0x160a005c0a7010a 0x1160498b051092 0x28344d3907b1432)) (q (w 0x27f431689d31382 0xec00589d3007a 0x2e04280a713e2 0x1c00581ef1fe9) (w 0xea005c03b0062 0xc6003800b00d2 0x18d41ef852300a9 0x221425189a8807b)))) (q (q (q (w 0x18d401e80310abe 0x2c29181b507be 0x822003c0070076 0xf72005c1eb049e) (w 0xf3c696403197ea 0x135c68685c1097a 0x1e845458bd510a6 0x55c1cc87990f3a)) (q (w 0xee0b68071191a 0x135c61086bd1689 0x121c5458aeb007b 0xec1fa87990f2e) (w 0xee0388c8d02ae 0x135a02acc3509b9 0x1e5c5458aeb1852 0x32340ab83f50f32))) (q (q (w 0x135c31b8d0c80c7 0x1e643ce8a8b17aa 0x18c02ac07100aa 0x4a431985c280c7) (w 0x1963b881511092 0xbba00ac5af0029 0x55a034c0f9063a 0x275a031c07100c6)) (q (w 0xa0a036ca1d1766 0x18203ac2ab1602 0x82030c8491956 0x7fc0034079863a) (w 0x27dc40189cc80fb 0x21617180068107 0x1e747a887c51801 0x55c6a283a1045a)))))) (q (q (q (q (q (w 0x72c30d8bcb1a4e 0x6e4033408980e2 0x27a440189c880cf 0x239407880888123) (w 0x24e314898112e2 0x184c033c067130d 0x26044b8897d0126 0x1f4002897f1312)) (q (w 0x134404289751182 0x39040334093800e 0x1c28b80930c7a 0x1f44c4898112e2) (w 0x19e04289751182 0x19c4bb80f90075 0x18a4460898112e2 0x25fc4c4897500fa))) (q (q (w 0xee0038005010a 0x53a033c0f10df5 0x24e3f489030f3e 0x19c47290df0b9a) (w 0x15bc1fb85711182 0x25f418581cb0aa6 0x1c401d897b0b5a 0x1c04289751182)) (q (w 0x23541ca403b80fa 0x263c04489ca80cf 0xfd401e40a78c52 0x1545458aeb090e) (w 0x32340ab87990f2e 0x145c2df897701f2 0x1c44c084ed0826 0x144bf86291182)))) (q (q (q (w 0xb3c48b403d92ea 0x38c04440558186 0x1ba408380551a06 0x25f418584c30a2e) (w 0x25fc4c08629007a 0x2144ba88c112e2 0x1c002807d0076 0x2ecc58189c28077)) (q (w 0xfda01ec9c51366 0x13446440859766 0x282c57c8a08815b 0xc40ab40bb933e) (w 0xc624380710082 0xc4057c0e7015d 0xa6c4d58a1d017b 0x2aa2061c07109da))) (q (q (w 0xe241c68b4d0e8a 0x2be438b87b316d6 0x16ea063c31f0c52 0x23f44818e1f0ad2) (w 0x19441b80f10252 0xc7c06389af06c2 0x2ec31486e30186 0x130c2d686fd000a)) (q (w 0xa6c31e85171c82 0x295c4e140c389da 0x145c72080c3138a 0xfda061c1ff0c7a) (w 0x30c4fa80cb9236 0x18f42d685171c82 0xc60188bdc8187 0x1c44cf8a791399))))) (q (q (q (q (w 0xc6038803081b3 0x2c0c4eb80f905dd 0x7fc03888b5061a 0x29f44ea41018186) (w 0x36606c80c71356 0x13b414d810100da 0xf406181ff000a 0x3fb4355403d8186)) (q (w 0x243cc86970406 0x7642bf856b13f2 0x18f445a866f061a 0x26dc038806911de) (w 0x214036c5ad1392 0x30c01e89c90696 0x5aa01ec1ff0b5a 0x233431e85171c82))) (q (q (w 0x236c46680ad0b5a 0x230c46988d1118e 0xf600285ad007a 0x2164d98bb31385) (w 0x4a440680710449 0x14206857d071e 0x145c2de81ff0dfa 0x2f2056c03b000e)) (q (w 0x18a406386e31356 0x14038865b0176 0x1c28b84c30dfa 0x1f045f8876a8177) (w 0x3ee407a80e71a66 0xc7c38b8aff0f66 0x270c0e586270f16 0x262c4de89bb1372)))) (q (q (q (w 0xf400280ad0176 0x2b601d800703fe 0x28740948361106d 0x23f421f857d1c3e) (w 0x1c4044902f01c6 0x28544e28a010c52 0x1ba40568a0b135e 0x1bf400284c30a2e)) (q (w 0xec00381ff007a 0x1c40578030815b 0x263c401899a8063 0x7fc01e865b0062) (w 0xc6003803b015a 0xdec5c683a300c1 0x26ec4dc89b301f2 0x1cbc018898b137a))) (q (q (w 0x1c0ff803d000a 0x362018c03b015a 0x13b401880850536 0x1c01d81ff000a) (w 0x200c5004031815a 0xc4030c9c513ae 0xec0ff803d015a 0x40bc4794031800e)) (q (w 0x27a2056c9f708f6 0x15bc7b240af8ade 0x1c406580af205e 0x15bc06540af800e) (w 0x7fc01e80af136e 0x2be018803b000e 0x1734078809321bd 0x72c1fb857111fa)))))))) (q (q (q (q (q (w 0x280403885530ade 0xf405789c513ea 0xc401d800703fe 0x272c0348f7a8127) (w 0x11843d58330815f 0xe6c13a827b0fd2 0x18041a48f6318a6 0x263c5f4831d01e2)) (q (w 0xa6c04180af1006 0x1427680710122 0x1a62041c1ff007a 0x26f44c5857700f2) (w 0x26cc4dc80051376 0x7fc01e8083136e 0xc404980610196 0xec00381ff007a))) (q (q (w 0xec0e68f688063 0x5ac268803111b6 0x18601d803111b6 0x15c446c888721fd) (w 0x236c03088cd0ade 0x132030c03b0062 0x232446888d31186 0x3d8c45b404d918e)) (q (w 0x6842a84079824e 0x147411980790aea 0x3cd4451804d119a 0x336442f87c90ef2) (w 0x18a40e580611192 0x234446388db119e 0x1401e81ff0062 0x1112018c03b000e)))) (q (q (q (w 0x1c642e288951b22 0x2bfc3fb88490ef2 0xc7c5c981b3057e 0x26e44e181cb0bb6) (w 0xf6020898b1376 0x26dc4f589970111 0x1624071803d13d2 0xa6c1c984ff1a06)) (q (w 0x188c1a2806700aa 0x1ba45b78413020e 0x1427684c30a2e 0x27345d98a08807b) (w 0x18604d817a809b 0x544424812b07d9 0x1e61b0831f0ee2 0x283c04a848d0045))) (q (q (w 0x214c2fd8051072e 0x7043c78bd50ffa 0x2f2c3ce879f0f42 0x23ac038862902ae) (w 0x8e4d989cd131e 0x381c08482011e0d 0xea43f482bf1efa 0x1c44c589bb11d2)) (q (w 0x1e64431907f02ae 0x49c341802313f2 0x19bc2a7830d0652 0xf437e8005116a) (w 0x7fc14d863d0bc2 0x346c6a6402389da 0x214c3b587ff0566 0x39c41b83ed025e))))) (q (q (q (q (w 0x275403c836101ea 0xdca03cc071131e 0x3e45d981571356 0x134038862900f2) (w 0x13b414d8023010a 0x8e0ff803d000a 0x20e4d980a71399 0x1fa43c187ab00c1)) (q (w 0x189c0258f631972 0x1e644c589bb1372 0x644fc806b00e2 0x20c34c831d00d2) (w 0x13b42a7829b024e 0x8c0ff803d000a 0x66003803b0062 0x18a401789cf00f1))) (q (q (w 0x64042804d0a6e 0x1427681ff0046 0x1c01d8031007a 0xfdc18f82ee8033) (w 0xd2c0ff807100da 0xf42d689c9136e 0x12e04889b68047 0x7942ba845d0499)) (q (w 0x1a4c3548003001e 0x1b6436a84790d46 0xc9c1678adf18da 0x16c43ba845b001a) (w 0x7fc025851d0466 0x1401e80190046 0x1c018803b06e2 0x2642bd88b6801f)))) (q (q (q (w 0x162446680e30882 0xe4c27f8d030012 0xd14033805511b2 0x1ba45b78413020e) (w 0x230c00284c30a2e 0x17ea00cc8c711a6 0x11547c382731932 0x140480982a910fa)) (q (w 0x19bc169822705b6 0xac24140238a9e 0x21f42fd83bd0006 0x8c11e8243048e) (w 0x1e343e080511146 0x6b44fc8f530fee 0xc341948127116e 0x1bf445a866f0a9e))) (w 0x18a400c85bd1192 0x104c00288d1118e 0xe1b881ff0c7a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979255381),(1,347130056145610963531523508723730308571160),(2,2040039),(3,16644759605),(4,14631420108),(5,7748766923128263027132948168384520),(6,140204712927447),(7,968383881248415769),(8,122113314174702019280207889),(9,1121520017173307552),(10,1013432526336352469),(11,9372085526059359592649),(12,5172631008058362095548659971563544),(13,153933305790469),(14,876608),(15,1121464482708127808),(16,21103644623549703165390244601403875357),(18,515044718533180521813973803150),(19,9150598488687086411933),(20,15369674953),(22,123622995624126565484666905),(23,564538440425052069116923682841),(24,1144032516275109941),(27,7674624737122832187528),(29,968383881248505909),(31,1040457422299570340),(32,3579091728799551922196),(33,38387305919405101037404213),(34,2587198162448989481225300806431542488871641129),(35,8560081975006121230376),(36,7674638256168252833927),(38,76170813092814744858304537),(39,4706088548475564387357162179453088),(41,126457260597391),(44,9408879935014238224577),(49,2231327531125883969358122218364948),(50,46528030704841961622299707765707448340),(57,140204444393673),(58,609140252142300295030304727187),(61,9335097462318960328908),(62,14428839976),(63,42374172960363904363513199876830855209),(69,846835615589746799793427546137),(70,7379382251952721133609),(71,900803498022608937),(78,9798992004),(79,62871559003799854209179781),(82,923344037020311688),(84,136353803935839),(86,42041500885438293429381609814940131336),(89,8412152194057900466201),(90,8781505959783715446919),(95,11806281034482084618249),(96,563003286044237884),(98,1107994922492248199),(100,62871743399174749788635270),(102,1013427027972390936),(105,4612122919274128310297),(106,139104932773974),(107,16710942744),(109,15237582622516415488022),(110,1013429777221664870),(111,9187505487084370067540),(112,7748434234164989026331),(114,423386195674996755),(119,9298280477632389251097),(121,139104865755350),(126,30528513261090074024615941),(129,1148553159809441964),(134,117107988783156),(135,109407917236246),(138,1130533264211607716),(142,117108525670452),(143,117107988668468),(146,954848892909838389),(156,136349710737540),(158,8449410521610939695156),(159,9002857882567748780084),(163,631421359645220204664640364694),(181,76167935017930529062690840),(183,986394433817002141),(184,52291945363584463420923956),(186,31435023117832309941911560),(191,467994533489602041545992814728),(193,7859159749997756579892),(198,31434469665959508711882760),(203,574474001664461021613125083268),(219,1144041864137384101),(221,122416726315824528765820994),(223,314474552489400742840042332185),(226,53332152991766),(231,12483674284),(232,435607955214782188190436114303638191620102),(233,10773389486384832880644),(235,125905692565544),(238,125905692565556),(239,1130529414310109317),(240,125905155432500),(241,774709854475821097),(244,136904567431369),(248,139654687866904),(249,15503515688),(250,16643522612),(252,1148544913740783751),(253,1035923583015108649),(255,2039848),(258,1139527817135456284),(262,154487088373780),(263,139104932765897),(267,307041168527758110209454997532),(269,139102046625876),(270,106115557081245),(273,89464347903039054343864345),(274,572010480667901960),(275,17114325164),(277,15385147540416093331497),(279,139100905914420),(280,1139547610292093143),(282,426024),(283,1139537709519003701),(287,140204713033900),(288,9003042556542897758381),(293,138554371768461),(297,12953534641),(298,16712114228),(300,563003285574303804),(301,47834460495901),(302,1393940870750453478199875775019639134916780057),(304,1148544913673625790),(305,12819341489),(309,631421661839623969993938485289),(310,15504023604),(312,64078824093971460756021270),(315,16980385985),(318,140203236270257),(319,1441220604597739537),(321,981902929958609095),(322,77077544414117043620905126),(323,8449581681490282053765),(326,11879686184),(329,9335169519912998150184),(330,11879456808),(332,3657493733317098383164714666171748146913419282),(333,876630),(334,12953575596),(336,140204712632477),(337,1466420),(338,9002853371271070253108),(339,1878069771338686532),(343,140204712779965),(344,69827176439873),(349,9335174031760036429988),(350,37782658488106155097006109),(352,1044958823038181577),(353,16443416628),(354,16443547700),(355,140203303690433),(356,12101951365465422479368),(357,139103590424753),(361,17114579116),(362,3136216737648679788566),(363,1581108),(364,1253428),(370,1253416),(371,15638011944),(373,9150598488687086141597),(374,97020208170713515693719577),(377,119696643127111071870582850),(381,9408979024653414211775),(382,16442687540),(383,126035017979635242799349786),(384,9187487473779600031840),(385,15089999660526313381934),(386,15385052988466639962148),(388,77078024051996352979517612),(392,3726625148993387438100),(394,12483698833),(395,70125667499476617243320452),(403,140202833797292),(406,1540284404982276118),(407,8301904132362797957277),(409,1148555909259911376),(410,8052958443916097734495101457440774),(411,1148557008570081332),(412,139101174472756),(414,38551831126575079402658185603998720041),(416,1008922871139590228),(418,16712015912),(419,1108012517295775942),(432,10367633172708932984885),(433,15385147562958229348405),(436,89464237222577361268318233),(439,2213848002167801323525),(443,4828284216538656316666435257155900582643572754),(445,31133566480222945857052692),(453,1540300898059345987),(456,5172628536712198101752331728429097),(471,140204176163038),(472,792358703388123861765890613313),(475,1031443075682607240),(479,1148554809546907861),(489,3800452665380647936007),(490,1148557009912398040),(491,702645110458195989),(493,1148541614467653789),(497,4612122919272316313636),(500,446468079780808867878734050117595882135570),(501,1044962122311327879),(502,58488567378209362339718685169532739602),(504,1035945575865442438),(507,138555176222816),(508,982999348172499781774869766169),(510,75264709114047156185727048),(512,28991823966),(514,7969898772232433508497),(516,4686022494354267422768),(517,327704),(519,31133455808773400778055687),(520,13134568225872583925796),(521,140204444524760),(522,7674683292164526555269),(524,4021840609816753848364),(528,15033171992),(529,3800421139085892427805),(532,18135842811234582790307848),(533,1513259508011958288),(535,15053020595190753755202),(539,33551455035463848864268334),(541,9408974512256620175567),(542,32946918338680239438708780),(546,7708107968795030046200775557259324),(548,1032479775385601762875501035564),(549,14093884498192760496175),(551,154489772843053),(553,3837359664329499680776),(555,77078245493993330127339735),(565,347129224992735438205502181885393776066694),(566,4612235513111626752041),(567,37782769078487609153757192),(568,255041944922882352690147565590),(570,37783433147766762887217181),(571,864776898751209525),(574,871541827770124650562340634668),(575,15638241320),(586,12988021090697735634960),(587,262472305868950137102397882384),(588,584376917884760118676025540660),(591,15638257704),(595,8560262140434175893637),(597,1148554259522642077),(607,1044961021591396497),(618,487301963811353665401371977905545115148325),(620,50476379540005569981259798),(623,1139548160517480500),(624,139103322095820),(625,16980385998),(626,125908041441320),(627,9408807837833620324376),(628,15302434965),(631,20937876489859058136833828505528745992),(632,119687567144357779625836585),(633,14648255077280830267396),(635,465523891983560647902682038612027393589252),(638,22065294554938933353062422),(641,5679337158002905117586178705793049),(643,1711506409751666741),(644,693316547667280901514734018580),(645,557138307347453677837919387672),(647,1013428127551529110),(658,1148544913942257870),(668,1265581320789745743),(670,123709689569484),(673,1071980420131061933),(675,77078208528443739909718206),(676,69827377766465),(677,30528587061577169355743252),(685,127008962699471),(686,136354073288905),(688,1148541614333436064),(711,1148541614467678398),(726,136904567431383),(732,4685864848026679713817),(739,1031448023216292013),(743,5172628536712198137766284065120297),(744,572017632325910590),(745,139102516789452),(751,15436906723),(753,7416370328338242347144),(755,1148545463832068136),(757,8322211925),(760,15938558894019246301263),(762,604185167070210948325499510932),(765,1062977070777794724),(766,1589839392301105205),(768,31133566403657354145243156),(770,71947041400341473385902101002742546438),(774,614078708174885326958870339604),(775,2398355985746165399560),(776,1148554809748234455),(778,37782916814587380084842556),(780,139104865665236),(783,1148545463832068262),(784,1261055727171215367),(791,16643522600),(796,436896997912944662),(800,9335169523762564079792),(801,229256698241084),(802,517285692445210994337682371364177278681104),(805,14295875741),(808,9150634525732254580777),(809,3726625148991508217864),(814,12544240881519320178708),(817,1387177408666705956),(821,1639370194458083372),(832,42208100607864899061415723891162710217),(836,64685353331867150480482329),(837,1648386740299874350),(874,140203706269907),(885,693316547667249373560845836308),(903,435607955214782193932870705013816843116569),(904,37780887443024900887068680),(914,38552277399015948238422725936553730244),(921,176480140107836),(926,1144050651304042556),(933,841831266384576189692098322438),(940,140203706269886),(941,21104030009141631691574042389962506284),(943,124825428261900238379884582),(944,3578997148810605830161),(946,1787965337157812228),(947,1261030437330010129),(949,1823994134176776196),(952,1878069768117198868),(954,9408961001457536655560),(955,572025877991792693),(956,3547445),(957,972895731106521223),(958,1148541614534811808),(959,1148557009912447198),(963,3579060207452598640665),(965,563005483120959529),(969,207993875794555023565875363844),(973,3449113),(975,3514649),(976,3547417),(981,3514653),(982,3547421),(983,3383583),(985,572025876515373116),(986,3252517),(988,1004350551364116505),(989,4685936913317500362777),(993,136903425425472),(994,3481897),(999,1783483730447679532),(1000,53174799168554637821301394886822797337),(1002,1842030525603495980),(1003,5679337158002905149120721946222617),(1004,16912449588),(1006,14942340130748496445506),(1009,22065294554938933353062420),(1010,11806479192864413949969),(1016,65289669037080275546341511),(1023,3547457),(1024,3318097),(1026,9297843628468399939605),(1032,3449161),(1042,8376949633909195151592244694401028),(1047,572025877991792700),(1049,267426484283577273679285231657),(1051,1261048030589820950),(1063,463924093772251209),(1069,3481957),(1074,115758705980227952252215369),(1075,3481959),(1076,127557308883055),(1088,126034354072493372836585513),(1089,1135012671898640540),(1100,1950163646374445104),(1102,869299194304897169),(1107,138552828133500),(1111,2039860),(1116,73752444949314405024374917),(1121,548888),(1134,1013431976445812881),(1135,76472417088183577151447064),(1137,1130522268021588116),(1147,3800484190580992712745),(1151,93091900251237576014536729),(1153,1121518367436087446),(1157,136354073264332),(1161,4686035998007800373301),(1165,69827377504309),(1166,391842307055493139),(1172,1071984270032773325),(1175,99135643833552435346219033),(1177,3468379734762661847065),(1179,4686035973815121715225),(1196,1139537163924963430),(1200,76171403447234030657413276),(1201,10330415394599534272529),(1204,12618144960200965808201),(1206,1062975421241958576),(1209,32521845915531629119176253086813916266607652749348),(1224,4612122915424361234461),(1230,13134545706772720951337),(1234,17613609744133712665672854680073576454),(1236,136349240836228),(1240,2398346974700297912356),(1247,11363649245956354228265),(1256,3991977687542609296293890848450006720660520964),(1264,37782769078483210838769672),(1271,2150098845719447346883892655210500),(1276,1878047777884643348),(1282,89464348029149190027550728),(1289,6490680590218210865775342848057392),(1291,193520556679241),(1295,12618036868861838114889),(1296,1139547610291929276),(1297,139104865656860),(1298,11363757328498919055401),(1299,18858385502),(1300,1720444885033271358),(1304,3416421),(1305,3468379737509561810952),(1306,436896997308571656),(1310,3383639),(1311,2810185),(1312,3416445),(1316,4612235513113774637133),(1317,255041945365640239257001074710),(1319,1540282755446104086),(1320,186922815889428),(1322,3383679),(1323,572025878662881333),(1326,11363433067675876794373),(1327,9335092958719668560078),(1329,9408839394920943370390),(1330,10331293683938851233812),(1331,13208364209916567396422),(1332,2555893126203498307718973206241288),(1334,119302649348120),(1336,119303454654488),(1338,4612122919273859915805),(1345,1121531562716569813),(1349,3416405),(1350,122113314269300151913193513),(1353,3514721),(1358,37783433323421443952287804),(1365,19647332235247981995261972),(1366,1148538315932352583),(1367,136905774579798),(1368,123709488275657),(1369,125907840344240),(1370,139104060145843),(1371,16980549716),(1372,262470492037476332793191841836),(1377,140203236532443),(1379,172881056634407373805982297717736447459332),(1381,105015844151461),(1382,3416373),(1384,1265580218794811412),(1385,8597146621932096512134),(1387,7748194943147648823083879971110956),(1392,138552693874844),(1395,9335169517714176401568),(1396,3514709),(1397,3383655),(1400,89464237222577360865640456),(1402,8302007725051375820960),(1407,4612235490570833002516),(1408,9076897086833690034323),(1410,126039077015468332544434229),(1412,435582533303392589543607963695422059651101),(1415,136903425425432),(1417,572025878663118910),(1418,1121531562515243209),(1423,8560262140434176311432),(1425,16711852233),(1433,175930383802416),(1437,3837359660480806305800),(1438,31435650401713008532832264),(1440,99139185689483229163495449),(1445,3449129),(1446,563017030140936252),(1456,436900846740586566),(1459,1531279404348096585),(1462,107598124629397786098835497),(1463,136904768676053),(1466,436900845264027708),(1468,8781695134059420057773),(1470,136905708183753),(1471,130857454665901),(1478,15385039467768931754004),(1481,15385147562956551528489),(1484,1927609364018274324),(1492,136903559659584),(1493,127558852821167),(1497,562996687028002841),(1499,2150190453584585897409895756611588),(1502,4686022485558174400572),(1503,99135717629532080812924953),(1504,1878069769795043388),(1509,2213847999418284015624),(1514,3481929),(1515,31435023117833409453539336),(1516,2398355975300804952081),(1520,153937466564628),(1522,1139547611433074904),(1524,139103321096220),(1526,1004350550357254152),(1527,4612172453921891459101),(1528,89464348038143194538647559),(1529,229261395533906),(1535,139104865656928),(1538,1002816059322052934992117514246),(1540,9076811516241478590614),(1541,1121524414547656776),(1542,2398355985748044693540),(1545,1441187618913329169),(1547,115464960131176044106907710),(1551,38387896201692564689477661),(1554,13208332683068834390054),(1555,89464347903039054343880729),(1557,124825649627337670324174870),(1558,1531271707766267929),(1559,262466865186185465618499870747),(1565,118761685827731),(1566,136353871487108),(1569,188022595969049),(1572,8560302678878136598664),(1582,14905446628856040898589),(1583,139105000005820),(1584,15237474523479968129046),(1586,9408911461310067622054),(1587,140204511650014),(1588,5760466794301891623963564903137297),(1597,262463238002884740209696759812),(1600,14362550358),(1606,382843353399721992),(1609,4685968442362645954608),(1611,1148557009710866622),(1613,29319919473868719998050326),(1614,136354543083726),(1615,23623114843),(1616,8377266591295115421459993787416598),(1617,4685909895568832339988),(1618,1144052852139499615),(1621,193522570109019),(1624,38386973864499874327928857),(1628,14647975849154721423385),(1629,9408812373322977894601),(1638,3137817),(1643,32040297616812779986280454),(1644,107598198429891477224464425),(1646,2535563673064374704558034179661849),(1647,136904633532480),(1648,262470492148165809933201719312),(1653,1135025313731870844),(1656,15385147564608570695757),(1657,208915598417979),(1659,53332153114649),(1664,262470492369558262365773406226),(1666,210015244607582),(1667,9261373541367982907558),(1668,140203236507838),(1672,136902083084312),(1677,175930249584699),(1682,30527332525343723177058326),(1687,193520556564503),(1688,24483625863555102978187268),(1689,14905541226988472623148),(1691,1148557009711014095),(1692,1148557009576493229),(1694,14021056788617746849869),(1697,257513593465923049908695498769),(1701,21542740062),(1702,14905446628855839596585),(1707,31433842382079911780335624),(1708,193520556679185),(1709,8389140539),(1712,140202833830081),(1723,999917878962102407),(1724,1787965337627713540),(1728,1148554810553598168),(1731,107599010100150317097787465),(1733,193520556695625),(1734,7424248318089640411994315257593902),(1746,122608969900183),(1748,13208364209366677250121),(1751,15384967400829514850329),(1753,1751958533525987372),(1754,435579043897361968613270922097335309008913),(1758,572025878662783005),(1765,53332153090073),(1766,4612122919274128310294),(1771,436900845264011312),(1774,465523892125557326400555437718122614956036),(1777,1062977070509400240),(1779,53332421566486),(1785,1139547611432919241),(1786,2213848007114865426452),(1787,77078356169914581881782296),(1789,28412966764657727714304022),(1794,140202833731774),(1796,1139536064413335652),(1797,1148554809546834121),(1798,136902620020788),(1800,70126220946839223790018693),(1803,13134550210372281212969),(1806,3210102802479491235860),(1807,9076770979996205965462),(1808,1265563178176782358),(1809,1148554810553467081),(1811,1044948926493753519),(1816,1441187619047546897),(1825,3969848465594639959279380343780892915039281188),(1826,1121530463204942039),(1828,1581096),(1830,1121530462735098057),(1831,1148541614467653792),(1835,89464237222577361335427080),(1838,7563957791726800871560),(1844,31133049971391630768676889),(1845,68009493665100585403318407),(1846,23623114839),(1853,89766579484054497595400233),(1854,968378385436033174),(1857,1441256895997812796),(1860,1441220604597878837),(1861,65289853509024612403519621),(1870,129757941997617),(1878,3800466176181677662233),(1879,12618036865013211799574),(1882,175930383802428),(1884,139104865657038),(1888,1117018055470555173),(1899,1148554810553442505),(1901,136904768757973),(1903,153937466564616),(1906,1711436586065338413),(1907,28412966764657727445843988),(1910,119311306506264),(1919,572010483352510493),(1924,122060287959187),(1936,262470492295739760873408970758),(1940,118207835963539),(1946,89464347903048400192700433),(1949,6937173413731375992848760355668055),(1951,954875284611965077),(1955,423386198627786759),(1957,1261055729318830105),(1960,2150190453584401461496005454520324),(1964,1878056575655624781),(1967,238048629997616),(1969,93091014645392451370721300),(1973,626462040786679106993566162968),(1977,140204713115700),(1980,1117002668414541833),(1982,11363487112520941248532),(1985,8449622206189340754073),(1986,140203236565190),(1987,1148522370530853014),(1988,9408641212894684561472),(1989,15638257736),(1991,1783483730917580844),(1993,1013431975439237273),(1997,140204511649982),(2001,99135754523020228232028167),(2004,76774611528019490816663605),(2010,1265563178176503830),(2012,1878069768117198884),(2022,1261055727976554521),(2025,77078245480481431196590214),(2026,2398315440155648008200),(2029,10331293683941938372633),(2031,900803494196871191),(2034,1116978479696093205),(2035,136902620020760),(2037,136354475008087),(2042,136354543026333),(2043,1148554809748267224),(2045,1062963875161702575),(2046,74959156884851884319514646),(2052,10367534088020646502422),(2054,13134536697924534214661),(2056,1148554259522642124),(2060,1873567272363810881),(2065,3468379732013882744852),(2067,436896998315434009),(2070,4686035992510108016665),(2071,30527775260712291088408584),(2072,1044947826982125741),(2075,27918082135),(2079,12618036865012607639574),(2083,140204712960188),(2085,9003056068993060732965),(2088,2150158270771006118245676664365097),(2089,16710631448),(2092,136902083084340),(2093,423386199433322521),(2104,1441221704109383721),(2108,70125556787483128968192145),(2111,1261037035473543173),(2112,572004987136548889),(2113,1035942826683719814),(2114,391859902328774681),(2115,169880385167380),(2117,419244659253953566905695262797196106547206),(2121,11363649258601207734313),(2122,1441187617906696221),(2124,15089733919008555704326),(2126,2150098845719558013830939430526982),(2127,8560262142083443753095),(2129,423386197285609491),(2132,12618036868861837647879),(2135,14942245541958624911366),(2141,3468379745758248083481),(2146,31433842382078812268707848),(2148,1121531562515243221),(2157,1044962122512515238),(2160,9076811514592278274198),(2162,139104932782281),(2172,138553499181212),(2175,69827377504316),(2177,69827377504285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755209 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18f4001804511b1 0x231c46988c30bc2 0xe0ff80191192 0x139c5b3831f2125) (w 0x217c42e877915d2 0x233c1888cd907ae 0x1446881ff0006 0xe00c88c9118e)) (q (w 0x350c45b81a11145 0xd440e5831f057a 0x233c311834511b2 0x1dd400685470026) (w 0xc46685b10b5a 0x3c46380191192 0xe003803b0062 0x27461d857b00e9))) (q (q (w 0x1dec49b88e51172 0x1ba42ef897d0396 0x1bf400280290986 0x13b400f82e30a42) (w 0x6fc4bb400f87e6 0xb8c4c4807d001e 0xfcc00384ed003e 0x11dc010400f8006)) (q (w 0x7fc2ba897111ca 0x16b44bb897d0d02 0x2624007897b1562 0x13b400e801f12fe) (w 0x148432490e5000a 0x1c00183f305c6 0x20146528ca2801f 0x3ea2009c9d5143a)))) (q (q (q (w 0x16ea009c0131766 0x240c70f82ab1602 0x23ec45c8ceb013a 0x16f437e8a1d1dfe) (w 0x130c290877b0dd2 0x346c5f889ee8033 0x1fdc3e080e706fe 0x72c3138b9300ca)) (q (w 0x26bc500836120fe 0x6418f8a571416 0x13b401485df0536 0x4c0ff90e5000a) (w 0x43fc4fa4013a1ca 0x43941fb831f1562 0x7e5d989c88033 0x199410582731bc5))) (q (q (w 0x216c624841100ba 0x18043f383970f8a 0x72c31380f9057e 0x246c5058a0113ae) (w 0xc7c00c801f0b5a 0x3c0ff801307ee 0x148432490e5000a 0x2362007c0070006)) (q (w 0x3c46088db1236 0x1c00182e321ca 0xe5c37585c0801f 0xdec2c487991092) (w 0x3e40ff8457171a 0x144bf897712fa 0x1b1c7fb8b6f05c6 0x3c32485211c46))))) (q (q (q (q (w 0x1422009c0070006 0x2e341bd8799072e 0x664ea880513fe 0xec4282835104d5) (w 0xcf43fb841d1d12 0xbc4e586271726 0x242528019063e 0x7fc3bd84570b6a)) (q (w 0x142768013009a 0x3fdc5b790e50dfa 0x32ec32486cd0d8e 0x3c2908e230d96) (w 0x1842009c0070006 0x17458f40198c92 0x16d40ab83970012 0x7fc22b87990c02))) (q (q (w 0x272418f80f913f2 0xfdc4bd89eb0602 0xb8c87280050026 0x19243638b6f0e86) (w 0x148471186cb1976 0x1c001800f0032 0x7ec18b8f868027 0xd444518695094e)) (q (w 0xde460983b1094a 0x2e4c2da87f70012 0xc7c205877b08ae 0x4c46088d9119e) (w 0x1b1c36586cd1976 0xb8c0078e231fee 0xc87286490a42 0xba400386fd000a)))) (q (q (q (w 0xc746fd4003800e 0x1e5c3608c60800f 0xc7c5f08df5001f 0x4e00189e30262) (w 0x1c4388800f02a5 0x27044f180f11c92 0x73a007c8d70006 0x1644fe401982de)) (q (w 0x258c458401f9436 0x1e844fe896d052e 0xcac41a86650a96 0x9dc50c8c2d17de) (w 0xc4f184b901f2 0x389c485402191ae 0x152c4fe863f1566 0x278c1c1832f061a))) (q (q (w 0x3ab431740238006 0x27044f188d7140e 0x13644fe402b8006 0x164346836718ca) (w 0x293c52e88251436 0x1e5c1e28acd147a 0x1c441b8a350f32 0x270401586030c5e)) (q (w 0x235c0988985134e 0xae00189e30b2a 0x22c27a86b91491 0x3f32017c5950262) (w 0x16540988d251f6a 0x293c333908a8063 0x28f44ce84112152 0x1e643cb8acd1462)))))) (q (q (q (q (q (w 0x9bc10e403b8396 0xa7414b889d0d62 0x34406780a30496 0x22c42598297033e) (w 0xec0aa876700ba 0xc447c857d1432 0xa44fe81cb123a 0x2614503905b13a6)) (q (w 0x278c2ca88d70262 0x18bc01583f30006 0x36c22584368063 0xf63cb853914aa) (w 0x92c35786910031 0x1184068890b0146 0x12cc14b819f014a 0xb402e88b1085e))) (q (q (w 0x292401e81550ece 0x274c47c802913fa 0x1c5c0218dbd1bce 0x3e2c50c82c71436) (w 0x18bc0188603046e 0x269c2ca802b07e6 0x278c0988985141a 0x274a00cc8d70006)) (q (w 0x2704525802b8ae2 0x2864503800f11f2 0x278c098862f04ee 0x27c44c288d70006) (w 0x169c00f400f8032 0xcac2148ee70396 0xc4f1813101e2 0x644f882771432)))) (q (q (q (w 0x27043178071130a 0xcba00fc00f11ae 0x177486d8bab059a 0x18ac6c3402d8c5a) (w 0x377435e802d13fa 0x293c62184f514ba 0xf1c5668a31147a 0x28cc3cc8797078a)) (q (w 0x4c450689a702aa 0x644f882771432 0x27043178071130a 0x7c47c800f11ae) (w 0xc4f18a1b0b4e 0xf345128cd6805b 0x13e45278af106d2 0x2b3451e87c50cc6))) (q (q (w 0x1c43cc87970f3a 0x369414240318396 0x1ca419d81f71f12 0xe0c19786d70db6) (w 0x1a341b387551a12 0x68c0078709005a 0x27c44c2801f11f2 0xd1c06e402d8032)) (q (w 0xc41e289d313fa 0x1d9c2d38a3320b6 0xa244588a1b02de 0xb414b825304fa) (w 0x180c384801f11f2 0x27043178071001e 0xc4f18131141a 0x27c413b8a1911ae))))) (q (q (q (q (w 0x27f2007c9850032 0x1e640148acd11fe 0x278c0108fcd13a6 0x9dc50c88d70006) (w 0x3c4c2801913e2 0x1ee4081401f8c5e 0x1c146b08023051e 0x3e48408a1b06ce)) (q (w 0x23e42b881a313a6 0xc4f1862f003e 0x261400c89f111ae 0xcac773400f801e) (w 0x71200cc13101e2 0x278c50383cb0262 0x235c4f880031382 0x7cc087861e803f))) (q (q (w 0xc7c098882f1436 0x7c11b849f1432 0x3c4f8800313c6 0x4264020401f91ae) (w 0x20fa010c48d085e 0x4b401089690c0a 0x164c7a38a33167a 0x1c431484530796)) (q (w 0x8dc7568a068047 0xc4e089e31432 0xb600f89f111ae 0x3c401ec36102ad) (w 0x123413d825c808b 0x16543c384fd0182 0x7c016831f0262 0x278c50689a713e2)))) (q (q (q (w 0x235c00189c1001e 0xc50c80f3003f 0x127c0f98d06805b 0x281c346870118ce) (w 0x3c441780131436 0xc4e089e311f2 0x3c016831f11ae 0x190c3cc404b8b12)) (q (w 0x28f481f82b880a3 0x54c3cc8797159a 0x1662b8853e80ab 0x75c2fd84850591) (w 0x27f423f84e50ce6 0x1864d383cb09de 0x1a345618b790c3d 0x184503849f03e6))) (q (q (w 0x1e745ea82d3051a 0x286c09889c11dbe 0x3c18f88d7105e 0x7c016800313c6) (w 0x16602c85d680c3 0x1847bc84b50342 0x7c46b80030096 0x2d0408a404b8b12)) (q (w 0x281c01f89d280c3 0x11c452889fd0382 0x1c4078902f1faa 0x1e641698a8b0262) (w 0x16244e0804b1e96 0xc7c46b882f1436 0xb400189e3001e 0x19cc1d785f8807f))))))) (q (q (q (q (q (q (w 0x27f434685dd0c5a 0x4c0e081cb140e 0x12c16980711796 0x20bc50d85891382) (w 0x278c007831f11ae 0xaa009c02d0006 0xfc47c801301f2 0x55a009c01f11ae)) (q (w 0x179a015c31f15a2 0xf141e58a07093e 0x4c44178a331436 0x235c00189c113c6) (w 0x4c007802d063e 0x12e1aa89ee807f 0x2a34699822b0fed 0xac07a80e70ed6))) (q (q (w 0x1c5c18f8f47177a 0x19641789e28057 0x3c016831f0006 0xc47c289fc80cf) (w 0x28cc1e283cb140e 0x19c50d81311e96 0x27044f18a0d007e 0x4c01688d70006)) (q (w 0x278c00c88f88063 0x235c009802d0006 0x397480880588027 0x19c50d80130342) (w 0x3de403884b5052a 0x270400f803100ba 0x278a009c8d70006 0x3faa00cc0030b4e)))) (q (q (q (w 0x7e00189e301e6 0x172405f844719c1 0x1eac54987f702f6 0x16440228b990ee2) (w 0xb6078831d0b16 0x327481782e70875 0x30b44e9802913fa 0x278c0ab87991516)) (q (w 0x3c4009800f0006 0xb343ab403191ae 0x91448580470e4e 0x13946f190310876) (w 0x1c1425782e7051a 0x421c7b1403f85a6 0xa442e389fd008b 0x17401f806b1162))) (q (q (w 0xc4f182d30062 0x235c078800f0026 0x7c50c802d13e2 0x269c47c80191436) (w 0x3c00189e3141a 0x162400983f311ae 0x6600180a88027 0x274c25c908511ad)) (q (w 0x4c00c89f10ae2 0x24cc009c00313c6 0xc4f1800f11f2 0x15f430c401991ae) (w 0x64001801f9432 0xc81189e2805b 0xb418f801311ae 0xddc200402d801e))))) (q (q (q (q (w 0x62018c1cb0c4e 0xb407c89d30afa 0x4c6e6403f91ae 0x286418f88d70262) (w 0xc4f1800f007e 0x3c2b889f0801f 0x6401680f913a6 0x4e170800f91ae)) (q (w 0x18a43af4019930a 0x286c77f8018805b 0x11e172800e807f 0x7a02cc73d0031) (w 0xc00c8059063e 0x13da00fc03f11f2 0x4d413d81c9147a 0x37346eb83e3108e))) (q (q (w 0xc7453a85c31322 0x325c75c403f8b2a 0xd445ba40598e0a 0x274c01f8a1900b2) (w 0xc742ca804704b6 0x6400f8a0d134e 0xfe00189e31382 0x28947c781c909e5)) (q (w 0x1de451e8379056e 0xc7c42988470ffe 0x2d32033c5951cda 0x11c2ca80670d76) (w 0x28342be8a19063e 0xc4f189c10032 0x112201fc03f11f2 0x2124128827b0396)))) (q (q (q (w 0x170c5ba8dd707c6 0x1654034c5eb063e 0xfc036c9d3008e 0xfe00189e30032) (w 0x134455b82fb00b1 0x62423184fa80b3 0x1ae444a8177088a 0x2e6457f87790f56)) (q (w 0x3ee441c87f71ec6 0x41e203ac31d0396 0xecc74590f915a6 0x5e203cc4b30a5e) (w 0x111469888950f5a 0x38203ec1930162 0x131c155807d0272 0xe409b8079013a))) (q (q (w 0x38c07580fb0eca 0x1714411842b00ea 0x22c42ca8f8f1b66 0x1ec442487e506f2) (w 0xc743c58fb90fee 0x16f450689a711f2 0x3c1f9800313c6 0x27f402381cb0032)) (q (w 0x16450c803f0052 0x2e4c4fe4075803e 0x286418f80470052 0xfc00c801f00b2) (w 0x27c09c816080f3 0x9cc0cd80870966 0x1fdc609837f1162 0x1d418f811300f2)))))) (q (q (q (q (q (w 0x14bc02380591432 0xfc00c801f001e 0xc4f1801900da 0x18b441989fc8033) (w 0x1ac435986650c46 0x278c25c80470d1e 0x20ba00fc3910006 0x274c2b78a190656)) (q (w 0x286c00189e304b6 0x27c4170898511f2 0xbfa01fc00f0032 0x7ac7a88419185e) (w 0x1cdc2038209091e 0xe5c52088111696 0x1fdc3fc81cb0392 0x1b5c38a86510482))) (q (q (w 0x8a41c883751a86 0xd443a983af16fe 0x1274702869305a6 0x269c64e84610b66) (w 0xf2c18e8705141a 0x2704037862913c6 0x4c4c280470502 0x3cc50c88f9007e)) (q (w 0xc00c89f1140e 0x1d621189d280db 0x23e400189e300da 0x1862036c9c1140e) (w 0x404446e407980b2 0x1d403ec52b0ada 0x278c503806d1162 0x270400c89f1001e)))) (q (q (q (w 0x1b6001803f11f2 0x188c3168ec11a85 0x381463383510666 0x270402385b3093a) (w 0x644f8806d063a 0x23e401f8013130a 0xaf464e89d28027 0x11c009852513fa)) (q (w 0x23e44e0801913e2 0xc01f80791432 0x18b4355401380da 0xaf45f789fd0cca) (w 0x12d403e89d30972 0x1b434680131162 0x23e401f80791432 0x11c007800313c6))) (q (q (w 0x4e4e0801913e2 0x3cc50c831f00c9 0x27c417089850006 0xfe50d800f0032) (w 0x18ac72b839d1cf5 0x19cc5f9811480cb 0x350c4fe87f70382 0x1bc140806506ea)) (q (w 0x3cc50c831f008e 0x12e400782e1130a 0x278c4e0857113a6 0x1d4c70283510006) (w 0x1a4c5bf86230e0a 0xfc2ba901105a6 0x27c40098ff5093a 0xa4400f40658032))))) (q (q (q (q (w 0x127416980651162 0x15d47fa89d32022 0x2704009803f0ae2 0x4e023801913e2) (w 0x20d200fc159001d 0x155426d87571132 0x161c25c80ff072e 0x18fc1db89d31892)) (q (w 0xc7400189e30052 0x4c29a803f11f2 0x19600c89f1001e 0x281c3fb83970609) (w 0x188c31a837511c6 0x1a4c21d83510ea6 0x1b64fe8c9d1c0a 0x1a0c1e8862714cd))) (q (q (w 0x9843ac8c69140e 0xd441ab8aeb0f56 0x3d8c55587e10fd2 0x72c03689d301fe) (w 0x269c00f806513fa 0x1c1418e89e3141a 0x69c4c2828100f2 0xfc00188f9008e)) (q (w 0x27c400780130a6a 0x7e007815b0032 0x5942ed862713a1 0x5dc503809707a2) (w 0x1eac130817b18d2 0xd441a9835715d6 0x3d8c55587e10fd2 0x274c25c80ff01fa)))) (q (q (q (w 0x28344d381cb0ada 0x7c808831d13c6 0x69c4c282810006 0x27c4009803f008e) (w 0x19600788f90032 0x18fc1d685250e49 0x40442d9806513fa 0x3c29a8003003e)) (q (w 0x27c401f8013095e 0x13c7c1401f8032 0x16cc29a863f0a4a 0x189c105404f9f26) (w 0x1d94130805f140e 0xa041ba8f8f06a2 0x25c0b282e1130a 0x1eac3fb817b02ee))) (q (q (w 0x1f9c3f48acd0f8a 0x27f40e580fd057e 0x115425c80ff009e 0x286480889d30656) (w 0x7c6fb8f930ac2 0xc4f18a0d134e 0xfc1f980470292 0x644f8800f0026)) (q (w 0x15c735401f91f2 0x11540648405024a 0x37dc570901108ba 0x21c0d2807d11ba) (w 0xfcc0a4801f1162 0x3c00984af0a6a 0x7e00c89f1007e 0x11e0ce84ab1f25)))))))) (q (q (q (q (q (q (q (w 0x27c4009803f003e 0xdba007c00f0032 0x4cc02540138392 0x232a00ccb751bae) (w 0x3544f2401f9902 0x13e51e832c807f 0x275a02bc00519bd 0x17e29989cb1c16)) (q (w 0x19600780031751 0xc007803f14ae 0x1be0ff800e80db 0x17f201ec0710079) (w 0xd8441b83ed18f6 0x4c01e80e708de 0x2df44da862900e2 0x277c4c9806d155e))) (q (q (w 0x1bc4e3800513ba 0x3c01f8065063e 0x3f54476403d8006 0x276c0e580710ae2) (w 0x19437f8a830c7a 0x3c4e3803d13b2 0x26d201ec06f0006 0x271c37f803d16fa)) (q (w 0x19201ec003001e 0x1344001803f0d12 0x3a01ec00f007a 0x1a4c2e9406585c6) (w 0xf2036c5790efe 0xa450040758eee 0x15c0074079938a 0x1e5c027802080fb)))) (q (q (q (w 0x3d1c31c88371936 0x267c50185930262 0x3c002803d00de 0x13e3bb8a088043) (w 0x27ac541863d015a 0x14038807d0042 0x3c37f806f007a 0x25fc6f9804e8043)) (q (w 0x1401082e31376 0x8601e800f0dfe 0x13e01e8ead00dd 0x8403787bb0079) (w 0xe2c51f8bbe8107 0x21946824085870e 0x21401186570cb2 0x1f72011c6290b26))) (q (q (w 0x1ff45df8a8d0886 0x5543ce879f17aa 0xf2c314807117ae 0x183a042c5a30b3a) (w 0xc743f180130096 0x742025c07101e2 0x14409681330e66 0x1c4015831f010a)) (q (w 0x28c45b6899a8057 0x2efc541880f0c7a 0xf41c3838d132e 0x14600786ff00de) (w 0x72c48e803b02a9 0x1bfc5be89748077 0x216007808305c6 0x1c07280130031))))) (q (q (q (q (w 0x81200cc593063a 0x20c00786ff1be6 0xf403780850032 0x20c007891301de) (w 0x385a00cc085007a 0x20e44cd8a310c4e 0x21e4c5838b0052 0x37cc44d8a410a0d)) (q (w 0x21c00c89bd1a0a 0xf437f806f0b26 0x3c04182e30042 0x37cc2b789b68033) (w 0x64041800f0dfe 0xa431e83fc8043 0x20c5be89b88107 0xfdc03a80848107))) (q (q (w 0x6600780190042 0x132010c04f00f9 0xc010802312b2 0x1bc01e800f000a) (w 0x10c4bb40238032 0xf400c801d12e2 0x2b1a00ec00f05c6 0x428c4c789cf0026)) (q (w 0x1403489cd07a6 0x164c00e8019001e 0x78a009c03d00de 0x288415d83b5036e) (w 0x26cc3a18013061a 0x244c4ea86e51816 0x1a400c80050046 0xf400e806f0b26)))) (q (q (q (w 0xc47044013801e 0x244c4ea90a30026 0x1a44e689cf131e 0x140018593003a) (w 0x6401e806f001e 0xb8c84089768027 0x7600c803d001e 0x11c409681330095)) (q (w 0xf400e806f17d2 0x263c4e78005139a 0x6400989c9001e 0x8c01588a68047) (w 0xc4e689cf131e 0x7400c800f000a 0x17aa011c06f007a 0xf4011802ba05a))) (q (q (w 0x1ddc4534023803a 0x302c4e4853317ca 0x1bfc01e80031366 0x740098019001e) (w 0x7401e802b0046 0x3c17189708027 0x25ec1df897c8033 0xfda00ec2e31312)) (q (w 0x1944bd856f14d2 0x640108057003a 0x1bc01e80710f86 0x25da00cc013001e) (w 0x64171897516fa 0x1f200cc00f0dfe 0x6401e806f1cd2 0xf48138018803b)))))) (q (q (q (q (q (w 0x107484f8fd28043 0x25f4363837b072e 0x14cc2578b151c46 0x25fc324802112f6) (w 0x7417189751312 0x14001801901f2 0x4c00786ff00de 0x293c0338a088033)) (q (w 0x1e5c4798a3d0afa 0x4c42ca8f4b000e 0x280c00c806f007a 0x144e6800f000a) (w 0x1bc01e8ead001e 0x40bc2b888f2803b 0x27344f583bf13ee 0x4c00780051416))) (q (q (w 0x7403780710032 0x280486489f48043 0x2fb4036402393ae 0x1af412b860a8063) (w 0x30ac5ea8eaf0532 0x167c0738a3d15d6 0x1543cb879d0b4a 0xc7c0988f4b1466)) (q (w 0x1c400c803107ee 0x841e5806f0c52 0x4c00e8023007a 0xb4a018c00f0dfe) (w 0x16242428c2b10d2 0x3d2c5198bd70f2e 0xc406f863d0262 0x3c37f80030046)))) (q (q (q (w 0x7403883f30026 0x841e5806f0c52 0x15c447e4023807a 0x1b41fb403193ea) (w 0x4c451984ef0b12 0x178481780df0062 0x4c00780030046 0x7403883f30032)) (q (w 0xf401083cb00de 0x8c028898e8047 0x387200ec01d0042 0x167c14f8daf1a02) (w 0x3d2c85d8df50f32 0x3c0028a030262 0x17ac18f80f90972 0x1bc00c801d007a))) (q (q (w 0x8e5bf82268043 0x82018ce050d26 0x1bc01e801d1cd2 0x27345be89ba803b) (w 0x20e40174021800a 0x287418f8b930f32 0x275c4e280791be6 0x74010806f142a)) (q (w 0xf400786ff0026 0xc7c6e6402f8032 0x1c474857d1386 0x5245be8fdf0b2a) (w 0x6401e86ff003a 0x1a4c11f4007801e 0x23ac1508d390436 0x6437283411266))))) (q (q (q (q (w 0x3c01785bd007a 0xd04069402f800e 0x1c01788a7063e 0xf400c80030b7a) (w 0xbe0788044800f 0x26dc017857111d1 0x1bc01e808316fa 0x3c37f801d0032)) (q (w 0x28c44b9402f800e 0x16942cf8275159a 0x3b7c01d90c50f32 0x4c42ed86270396) (w 0x22a40d08af48077 0x1740358c49084a 0xc7c09882710076 0x17c1ea81cb114e))) (q (q (w 0x26cc4e48533095e 0xbc4eb898f1816 0xf40018021000e 0x4c00786ff00de) (w 0xb52003c01d0032 0x3e40988be1041a 0xf400385eb063e 0x390c44040078032)) (q (w 0x40345db40139462 0x1c829800e8033 0x1c7b5816a803b 0xbe174800e8043) (w 0x740078b0f0042 0x1c0f84021800e 0x35a010c021001e 0x1ea01dc00f000e)))) (q (q (q (w 0xf62bc9047055e 0x10e46c831f04b1 0xf2c007863d007a 0xf60038003003e) (w 0x62022c3cb0389 0xd4c13d802d10b6 0x30344d887e10fce 0x1c00f88c3137e)) (q (w 0x662ed81cb0006 0x4d400c86c116c1 0x1b446f8589008a 0x234c001801f0796) (w 0x1c01e88cf001e 0x1c00f83cb0086 0x3c01082e90006 0x2c3c01d806f003a))) (q (q (w 0x236200cc007001e 0x3c00388c7041e 0x86007801905d2 0x848298a5703e1) (w 0x3f9a010c007001e 0x3c37480211c46 0x2c3c003801914da 0x3b6a00cc007001e)) (q (w 0x3c0038421068a 0x3c2b783f68043 0x4062016c0070842 0x1c4c31e88cf1726) (w 0xc00f88db0dfe 0x344418f85290dd2 0xba4007800705c6 0x1084010800f005a))))))) (q (q (q (q (q (q (w 0x1382016c0070032 0x13aa01ec5791a6e 0x173407186930daa 0x220415f8397019a) (w 0x1ba46c08623159a 0x14a420988cf0396 0x1f52021c007001e 0x1c54114887b08ea)) (q (w 0x1d4c169868b06a2 0x3342e684611c0a 0x1a0c12b81a1116e 0x3cd46d48c251146) (w 0x7c02187c110c6 0x188c37c87430006 0x72c46986e91b02 0x23442948413119e))) (q (q (w 0x1c18f800f000a 0x10c3be80cc8087 0x1c1718d110a52 0xf41fb82e9001e) (w 0x1084010802d0df2 0x6600780070032 0x641748b23118d 0x3c587800f000e)) (q (w 0x213c01d4019800e 0x1c00f80190972 0x1ddc00e40218006 0xc00f80190bd6) (w 0x3df426a402d800e 0x218c3bc82b9057e 0x230c52889f9106a 0x642f5801d063e)))) (q (q (q (w 0xc00f83cb11a6 0x3c00288d10c52 0x363201dc06f000e 0x17dc10a88670bb2) (w 0x287c332866b107a 0x21dc38c859f0e6e 0x230c19a8f2110de 0x234c2f5801d063e)) (q (w 0x1446886290796 0x233c373863d00de 0x290401d80ed001e 0x2a2c2698399072e) (w 0xb4001801f0972 0xada01ec019000e 0x10e35f85d92096 0x1a0c49485650011))) (q (q (w 0x287c41e88670c0e 0x103c01e84610b4a 0x2a2c26983970086 0x7418f84b9159a) (w 0x18a400f83cb0bd6 0x18f4037800511a2 0xf5c00788cf0dce 0x8421080190076)) (q (w 0x3a72010c0070006 0xb4c1f483750ce6 0x16242d2859f031e 0x203c41c8a1f1d5e) (w 0xec07680210fee 0x233c31e802d11b6 0x17ac00e831f0972 0x7c1e588d30032))))) (q (q (q (q (w 0x1446886290006 0x23dc0378007001e 0x64007800511a2 0x1bc0018007003e) (w 0x3a00ec00f05d2 0x8600388c703d2 0x842108b05206d 0x23044638649119e)) (q (w 0x17ac007801d05c6 0xc003801f0032 0x17ac1b190368043 0x3c17188c10042) (w 0xc003801f0032 0xee41788da805b 0x192400280030025 0x4e31381cb001e))) (q (q (w 0x17421280c507e1 0x1f041ba820b06a2 0x228c14080130fee 0xec21d850b0342) (w 0x12bc37f87130d9a 0xf5c016842114e2 0x1bc0e586270a96 0x192418f80210bc2)) (q (w 0x1446888c71182 0x7c00c85eb0002 0x741718003000e 0x14f2000c02f001e) (w 0xfac04e40038952 0x1e2ad8a5e800b 0x3e0dd8c5d1611 0x8d2009c00105b1)))) (q (q (q (w 0x159c00340198002 0x7600082d6800f 0xa1a00fc0010fb1 0x3bb41184021823e) (w 0x7c276801311ae 0xbe2be801e805b 0x104343812f2139 0xd6c2e88b75044a)) (q (w 0x1c44d38a0d0b36 0x270401689850032 0x281c19b8a1b0052 0x7c01788f9000e) (w 0x285c00740078002 0x214c2f8800b1956 0x2bac52a87c50ffa 0x1e5c3ce879f0f42))) (q (q (w 0x1c5ff400b8c52 0x145c1184007803e 0x1e00e801f000e 0x4274699871f1779) (w 0x41c40ab8c050f9e 0x214c3ff87a1212a 0x3d1c1fc80e50b86 0x1c44d38a0d0b26)) (q (w 0x3c02c8a1a801f 0xa44e0857d11f2 0x1c4f1801311ae 0x2ffc00c89851432) (w 0x38c2fa400f9432 0x1b642c984990082 0x2ad43208a1b0dae 0x19bc165904709be)))))) (q (q (q (q (q (w 0xce401489c1058a 0xa4c000827713e2 0x278c00782770a82 0x4c46b8a190052) (w 0x44574007800e 0x82003c007001f 0x438400a401f8002 0x27200ac5131812)) (q (w 0x5400f8143028a 0x235a00ac70b0a26 0x1a010c00105b2 0x278c00a89f10a92) (w 0x128405b8414805b 0x5fa017c64b0302 0x3e1c794826902fa 0xbc61e89a9011a))) (q (q (w 0x1d844588315016a 0x60c0e7830d0d2a 0x5244e082c5054a 0x8400a89f10032) (w 0xa8c09e82270052 0x284a017c001023a 0x327c6c58d1b20a2 0x1f1454987fb142e)) (q (w 0x3e1c0f382070f8e 0xbc0e081e1187a 0x18a403889a7141a 0x9b450389c10032) (w 0x544f880290042 0xa8c09e8227000e 0x375a017c001023a 0x298c2c48041134a)))) (q (q (q (w 0x89c1a680c505ea 0xe41b8870b0546 0x242a01cc001028a 0x12842568b3b155a) (w 0xa441238049090a 0x269c50681450072 0x1d8445888f900e2 0xee429847c8073)) (q (w 0x13f43d0844f04ea 0x3e1c17a8129106e 0xa8c3978227069a 0x9201ec00106e2) (w 0x11ac02990830862 0xd445ba85890a22 0x438582a31cfa 0x140408a8756804b))) (q (q (w 0x30f4167801f0776 0xf43398291004a 0x1cbc441803903f6 0x281c31489a7141a) (w 0x22c438584c304da 0x1c47c83250ec2 0xa44f880191382 0x52400a802f035a)) (q (w 0x7e00083710042 0x113c1ab83530075 0xc940ab860f0f42 0xa8c00f8182804b) (w 0xbc47c802501c6 0x64038801513e2 0x269c01489c10042 0x7e0008007141a))))) (q (q (q (q (w 0x285c64f8d8b0879 0x1f1c5208a930e72 0x3e1c0f382070f82 0x7844f08227187a) (w 0x178400f81c103ba 0x18a403882a3134e 0x9b450389c10032 0x23e419280290042)) (q (w 0x544f88007005e 0x278c0168a1b0002 0x62003c00103ea 0x1c1e580210b72) (w 0x9b450380291382 0x2f5403040158002 0x3d2c3cb879d1942 0x19cc1e586290262))) (q (q (w 0x1c145f682d303ba 0x6403880151436 0x270400383cb0042 0x41368a070052) (w 0xfa003c001115e 0x20404e40158bd6 0x409f401f80ee 0xa6000810c804b)) (q (w 0x952016c001023d 0x4161402f8002 0xee00082c48073 0xbf201ec0010545) (w 0x4117403f8002 0x10e00082168083 0x2ca022c0010f25 0x482c40498002)))) (q (q (q (w 0x13600081d28097 0x9b2027c0011ee5 0x470640518002 0x156000817080a7) (w 0x4f202bc001066d 0x14c4e040018002 0x1661fb8a1880a7 0x5645380150c31)) (q (w 0x278c25c81491ff9 0x3c00389d280bb 0x1abc34185d080bf 0xd6c31f866f04e6) (w 0x1862b5855d0b36 0x1962cd8d4b1665 0x1940308cb111f1 0x27c402f835b0b36))) (q (q (w 0xac2030c01311ae 0x2c02140678e3e 0xde413d80670e1e 0xd6c176806520e2) (w 0x1844e08071134e 0x281c276829b0032 0x4c46b89f100a2 0x286a005c05f1432)) (q (w 0x2c021ca1900ae 0xc3438a8c5e8017 0x1a0c1ad8eb50e92 0xa0445884b50d62) (w 0x1e5c52a866f04e6 0x3f94532879f0ffa 0x17c00988d70aee 0x15e00c8743002e))))))))) (q (q (q (q (q (q (q (w 0x317c0128f3f0229 0x88c18681c10ae6 0xec1ad805706ea 0x18a4337803d000e) (w 0x1f140288a071382 0x29943cf87fd0f3a 0x4c46b85771fca 0x643a1801700be)) (q (w 0x2e021800b1432 0x32e468d84f106f9 0x152400540178fae 0x3fd447c403b93e2) (w 0xb0400587b3064a 0x333465c40438c7e 0x2fc202bc7cf15ae 0x1f1407b90af009a))) (q (q (w 0x1e643ce8c8d054e 0x178402b8cb90732 0x1f3c3da801900e2 0x27043d983131a9a) (w 0xa6c13a827b0086 0x281c4d3805f09da 0x4c46b800b00a2 0x140a026c03b0032)) (q (w 0x29043cd8ee519e6 0x10243fb87f90d0e 0x13b414d804d06fa 0x2c38b89a700be) (w 0x4c46b8051140e 0x10a026c35b0032 0x13431489c106b6 0xec00c8051140e)))) (q (q (q (w 0x172469e84948077 0x1e845458a4110a6 0x200465c80438f32 0x9ec13a8d4d0f9e) (w 0x1366ad8cdd0502 0x17c276829b0032 0xbca02bc9a70016 0x170c2328d3d1972)) (q (w 0x29043cd8a930b92 0x1fdc3fc87fd1516 0x4c46b805706fa 0x269c276829b0032) (w 0x15e02f800b13e2 0x269c276829b0099 0x235c00c800b13e2 0x36d2030c05f0026))) (q (q (w 0x214c2e48c9f1ab2 0x5e13f80170f42 0x1e6c5498d2f0ecd 0xd4c00b87f90ffa) (w 0x1f444148042802f 0x33741bf83230606 0x327c23286448087 0x290454985c90b86)) (q (w 0x10c3fb87fd1516 0x5e66e8357002e 0x15c00988d700c2 0x13b414d801913e2) (w 0x2e4d3805f0016 0x12bc72784bf0355 0xc9c00983db0c7e 0x3f9434180628087))))) (q (q (q (q (w 0x22c425a85cf0d62 0x13b414d82730502 0x235c02f83270ce6 0xec50d800b0026) (w 0x14450389c10c52 0x47f240578032 0x1832000c03d01c6 0x446b801900ae)) (q (w 0x286c0058013064e 0x3e1a030c05f0076 0x309c0ef81e7187a 0xd443e2858f0eae) (w 0x299403086290f3a 0x402189c100ae 0x4c2d8832711ae 0xdc400c803d0016))) (q (q (w 0x144503805f0e16 0x6007803b1436 0x40038619114d 0xee00780208017) (w 0x274c816800113c5 0x2e01d80070016 0x18fc25780311fe9 0x27048048fda8063)) (q (w 0x27c402e80310262 0x12e450d8a0719ee 0x2c4e989e30262 0xec0008051000e) (w 0x2612000c00f0032 0x3c0008007803a 0x2e02480188003 0xa6014802d0139)))) (q (q (q (w 0x27c4009800b11ad 0xb6007800b8002 0x164c13d83211bad 0xd641aa87ce8063) (w 0x14638f8c1e8087 0x1443e78d4b20e1 0xc402180310b26 0x288c506859307f2)) (q (w 0x844c2802d1432 0xb42f589d30032 0xd6c2c98b128063 0x3c0188985005a) (w 0x3c4f8402d803a 0x27f2016c02d0063 0x3fea021c001001e 0x104271873f093a))) (q (q (w 0x12020c0410516 0xf7c0cb8c3b0dba 0x12bc28d86351c22 0x3f940388652800b) (w 0x2612028c1491382 0x143c271404b8096 0xd4019802480af 0x12bc2b98283083e)) (q (w 0x204020851b0ac6 0x15dc0d58057187a 0xfc726851b15ce 0xce01e85bd00b2) (w 0x3c021805113a5 0x16f402c85770ade 0x5241b880330032 0x9dc0254033805a)))))) (q (q (q (q (q (w 0x16f402c803b0066 0x3544f14033805a 0xb42de80590066 0x2a2c678874a8067) (w 0x33cc3ad8730806b 0x29545208a290b42 0x38c420487f50fee 0xbac0d088b10502)) (q (w 0x1c5c236802d134e 0x9c4c2403f86b6 0xb40028a07007e 0xd4244892e804f) (w 0x1fdc3fc812f1022 0xfe1ce8e3117b2 0x35340c682571925 0x4bc6bc876b0f9e))) (q (q (w 0x295460b404186b6 0x5543cc87971516 0x3a407b835b0082 0x1fdc8384041991a) (w 0x4bc6bc80350f9e 0x1ecc189871708da 0x33c424b403586b6 0xd40aa81750f32)) (q (w 0x3dc02085a90b42 0x1ecc646803f0626 0xb42de846d06b6 0xec03889a70e2e) (w 0x9c02189c1073a 0x274c00e89850032 0xcc021802d0ae2 0x3f9432940278536)))) (q (q (q (w 0x1a01ac14913a6 0xcc01388f92206 0x145034027801e 0x6431586271382) (w 0x160168043004e 0x188c002802f1c89 0x278a002c02d004e 0x20ba002c005001e)) (q (w 0x23e40798a19064a 0x9c2b8802c804f 0x9e4c284ed005a 0x2614013802b13a5) (w 0x160028021003a 0x12013ce2102a9 0x16546e64005801e 0x17543f88c9c8057))) (q (q (w 0x3c50d402d8a4e 0x3b5c4f8402f800a 0x1cc0278a188067 0x646e580488083) (w 0x6c02284c10002 0x1cc4d3862117c2 0xec0248131005e 0x165451380010032)) (q (w 0x400c803b0092 0x4c4015401b82e6 0x1cc00d88f9064a 0xbc020803b0092) (w 0x1a00dc0010032 0x6c019400780e6 0x14c0178039000e 0x91412480248037))))) (q (q (q (q (w 0x327414886930d62 0xe42b6901105a6 0xae257800f007a 0x1dc016800109d1) (w 0x15c40d5802b0052 0x3c01d81490ac2 0x1c1b8801b005e 0x274a003c053005e)) (q (w 0x1e003801b801e 0x327c23e82751425 0x1ff44298a051a36 0x1e7c3d0848d0f8a) (w 0x3b7c3c384530f3a 0x27f44d38a190c56 0x640248071141a 0x13a015c00f0002))) (q (q (w 0xac018402d801e 0xbc003803b005a 0xb600e804a8057 0x9cc2a1402b8056) (w 0x3c2b8807e8063 0x29a450340338032 0x16f42b7805900e2 0x6400789fd134e)) (q (w 0xc22020c0050002 0x79c0fb8d570062 0x162436b86d91e76 0x38143ac8f9b0012) (w 0x64561868d007a 0x7e401480248063 0x1ac400482450492 0xc941ba82730a86)))) (q (q (q (w 0x319c36b857111f2 0x1640078039007a 0xc34685bd0ade 0x16c01440099586) (w 0x23c01281e7059e 0xc5456582631aae 0x150c1e280ab04e6 0x16248088bed0332)) (q (w 0xd441b582270012 0x1ebc51e87fd0062 0x4c476f87970f3e 0xcc4f180410d1a) (w 0xe400789fd0c56 0xec038814907e6 0xac0178371000e 0x6c0008019007a))) (q (q (w 0x262688007805a 0x3d7a002c0051435 0x39b40268853002e 0x235c00c80070bd6) (w 0x26144d38a0d0026 0xda005c9f10016 0x6ac05c80a1003e 0xc9c4b082191c9e)) (q (w 0x1c0c257804f07b6 0x35dc784809d0026 0x2c28d80050b62 0x40442eb40179382) (w 0x2ae200dc1a10aea 0x16942cf81c71eb2 0x43143cc835306ae 0xa043b38bd9004e))))))) (q (q (q (q (w 0x189c09884b900d6 0x10ea00fc019000e 0xb4c7fa85e30836 0x4257801b0342) (w 0x7c458801b0b96 0x18644d389fd141a 0x11c46b89e3095e 0x8a00fc0010012)) (q (w 0x12bc130868d0c6a 0x278c098805c8047 0x281c00f8021000e 0x2c4e080170046) (w 0x286200bc005130a 0x283401f400d801a 0x6400389fd0c56 0x15d42c7401f8002))) (q (q (w 0x3fd434681468043 0x38c0d085cf00aa 0xd4400f8c8d1162 0x235c03880350042) (w 0x26140068013064e 0x16c44fe8017073a 0x1c00c80050016 0x42006c0010012)) (q (w 0x3e8c68d88b1215e 0x1ff400d865d140a 0x121454587c517aa 0x5d43cc879d0f3e) (w 0x14fc03881311fb6 0x269c506801311ae 0x27f4315839d07e6 0x2400389e3002a)))) (q (q (w 0x2c4c280010032 0x4600b800d000a 0xc3588e830ea9 0x1fdc3808ac30d1a) (w 0x2f0438a8665140e 0xc9454e861511ee 0x5425c801111f2 0x5c1ce800d13c6)) (w 0x2c00289fd130a 0x40048019000e 0x1d001e 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  intro h15 h16 h28 h44 h58 h59 h64 h91 h92 h110 h120 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755209 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3620,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1005,Z4147,Z1005,Z1005⟩,Z1837,Z2593⟩,⟨⟨Z180,Z3854,Z180,Z180⟩,Z1199,(R u101 Z1998 101),Z2804⟩,⟨⟨Z479,Z3982,Z479,Z479⟩,(R u85 Z1475 85),Z2203,(R u121 Z3036 121)⟩,⟨⟨(R u110 Z713 110),Z4073,(R u110 Z713 110),(R u110 Z713 110)⟩,(R u92 Z1638 92),(R u110 Z2376 110),Z3372⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1066 85),Z1867,Z2646⟩,⟨⟨Z285,Z3886,Z285,Z285⟩,(R Z1256 u27 27),(R u120 Z2047 120),Z2858⟩,⟨⟨Z506,Z4002,Z506,Z506⟩,Z1514,Z2257,(R u121 Z3132 121)⟩,⟨⟨Z818,Z4090,Z818,Z818⟩,Z1728,(R u15 Z2398 15),Z3439⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3733,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1106 85),Z1905,(R u120 Z2686 120)⟩,⟨⟨(R Z374 u16 16),Z3925,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u92 Z1325 92),(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨⟨(R u91 Z548 91),Z4023,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1543,Z2274,(R Z3206 u128 128)⟩,⟨⟨Z883,(R Z4111 u60 60),Z883,Z883⟩,Z1762,(R (R (R Z2457 u16 16) u44 44) u46 46),Z3509⟩⟩,⟨⟨⟨Z149,Z3784,Z149,Z149⟩,(R u85 Z1156 85),Z1958,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z455,Z3943,Z455,Z455⟩,(R u92 (R u91 Z1426 91) 92),Z2145,(R u121 Z2944 121)⟩,⟨⟨Z613,Z4041,Z613,Z613⟩,(R u91 Z1580 91),(R u110 Z2356 110),Z3318⟩,⟨⟨Z929,Z4128,Z929,Z929⟩,Z1800,Z2541,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1014 u28 28),Z4152,(R Z1014 u28 28),(R Z1014 u28 28)⟩,(R Z1842 u44 44),(R Z2616 u59 59)⟩,⟨⟨Z187,Z3873,Z187,Z187⟩,(R u120 Z1217 120),Z2018,(R Z2829 u56 56)⟩,⟨⟨Z489,Z3988,Z489,Z489⟩,(R u85 Z1493 85),Z2218,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u15 Z736 15),Z4078,(R u15 Z736 15),(R u15 Z736 15)⟩,(R u37 (R u1 Z1672 1) 37),Z2382,Z3384⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3696,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1076,(R u37 Z1873 37),Z2657⟩,⟨⟨(R Z298 u69 69),Z3907,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 (R u91 Z1274 91) 121),(R u120 Z2051 120),(R u120 Z2892 120)⟩,⟨⟨Z512,Z4008,Z512,Z512⟩,Z1518,Z2261,(R u121 Z3144 121)⟩,⟨⟨Z823,(R Z4098 u60 60),Z823,Z823⟩,Z1735,(R u15 Z2402 15),Z3454⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1111 85),(R u37 Z1911 37),(R u120 Z2690 120)⟩,⟨⟨Z401,Z3929,Z401,Z401⟩,(R u92 (R u91 Z1369 91) 92),(R u121 Z2102 121),(R u121 Z2932 121)⟩,⟨⟨Z565,Z4027,Z565,Z565⟩,Z1547,(R u37 Z2290 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z897,Z4115,Z897,Z897⟩,Z1771,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3515⟩⟩,⟨⟨⟨Z156,Z3791,Z156,Z156⟩,(R u85 Z1167 85),(R u37 Z1962 37),Z2771⟩,⟨⟨Z463,Z3949,Z463,Z463⟩,(R u92 (R u91 Z1430 91) 92),(R u110 Z2161 110),(R u121 Z2975 121)⟩,⟨⟨(R u15 Z622 15),Z4045,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1588,(R u110 Z2362 110),Z3323⟩,⟨⟨Z942,Z4133,Z942,Z942⟩,Z1810,Z2560,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3654,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 Z1029 92),Z4158,(R u92 Z1029 92),(R u92 Z1029 92)⟩,Z1849,Z2626⟩,⟨⟨Z193,Z3877,Z193,Z193⟩,(R u120 Z1224 120),Z2026,(R u120 Z2839 120)⟩,⟨⟨Z497,Z3994,Z497,Z497⟩,Z1503,Z2222,(R u92 Z3094 92)⟩,⟨⟨(R u15 Z744 15),Z4082,(R u15 Z744 15),(R u15 Z744 15)⟩,(R u101 (R u65 Z1698 65) 101),Z2387,Z3399⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1080 21),(R u101 Z1889 101),Z2676⟩,⟨⟨(R u15 Z318 15),(R Z3915 u60 60),(R u15 Z318 15),(R u15 Z318 15)⟩,Z1296,Z2055,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u15 Z519 15),Z4014,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1530,Z2265,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4102,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1752,Z2414,Z3462⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1131 21),(R u110 (R u101 Z1933 101) 110),Z2697⟩,⟨⟨Z405,Z3933,Z405,Z405⟩,(R u92 (R u91 Z1375 91) 92),Z2117,(R u121 Z2936 121)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4032,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1553,(R u110 (R u101 Z2304 101) 110),Z3257⟩,⟨⟨Z903,Z4119,Z903,Z903⟩,Z1782,(R u110 Z2472 110),Z3522⟩⟩,⟨⟨⟨Z161,Z3816,Z161,Z161⟩,Z1180,(R u37 Z1972 37),(R u120 Z2791 120)⟩,⟨⟨Z471,Z3953,Z471,Z471⟩,(R u92 Z1440 92),Z2188,(R u121 Z2979 121)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4065,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1606,(R u110 Z2368 110),Z3331⟩,⟨⟨(R Z962 u27 27),(R Z4138 u60 60),(R Z962 u27 27),(R Z962 u27 27)⟩,Z1817,(R Z2567 u58 58),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3661,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1060 85),(R Z4165 u60 60),(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1862,Z2641⟩,⟨⟨Z262,Z3881,Z262,Z262⟩,Z1229,Z2042,Z2849⟩,⟨⟨Z501,Z3998,Z501,Z501⟩,Z1510,Z2253,(R u57 Z3111 57)⟩,⟨⟨(R (R u15 Z749 15) u16 16),Z4086,(R (R u15 Z749 15) u16 16),(R (R u15 Z749 15) u16 16)⟩,Z1723,(R u15 Z2391 15),Z3433⟩⟩,⟨⟨⟨Z88,Z3718,Z88,Z88⟩,(R u21 Z1086 21),(R u101 Z1895 101),Z2681⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3920,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R (R Z1311 u28 28) u58 58),(R u57 Z2067 57),(R u57 Z2924 57)⟩,⟨⟨(R u91 Z541 91),Z4019,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1539,Z2269,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4106,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1757,(R Z2430 u79 79),Z3501⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3778,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1143 21),(R u101 Z1938 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z440 65),Z3938,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 (R u91 Z1422 91) 92),(R (R Z2141 u44 44) u58 58),(R u121 Z2940 121)⟩,⟨⟨(R u92 Z603 92),Z4037,(R u92 Z603 92),(R u92 Z603 92)⟩,Z1562,(R u101 Z2313 101),(R Z3261 u128 128)⟩,⟨⟨Z924,Z4124,Z924,Z924⟩,Z1796,Z2488,Z3545⟩⟩,⟨⟨⟨Z176,Z3823,Z176,Z176⟩,Z1190,(R u101 Z1987 101),(R u120 Z2795 120)⟩,⟨⟨Z475,(R Z3958 u60 60),Z475,Z475⟩,(R u21 Z1455 21),(R (R Z2195 u44 44) u59 59),(R u121 Z3026 121)⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4069,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u110 Z2372 110),Z3339⟩,⟨⟨(R u91 Z982 91),Z4142,(R u91 Z982 91),(R u91 Z982 91)⟩,Z1824,Z2589,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1010 u28 28),Z4148,(R Z1010 u28 28),(R Z1010 u28 28)⟩,(R Z1839 u44 44),Z2594⟩,⟨⟨Z182,Z3861,Z182,Z182⟩,(R Z1205 u56 56),(R u101 Z2000 101),Z2806⟩,⟨⟨Z484,Z3983,Z484,Z484⟩,(R u85 Z1482 85),Z2205,(R u121 Z3037 121)⟩,⟨⟨(R u110 Z715 110),Z4074,(R u110 Z715 110),(R u110 Z715 110)⟩,(R Z1656 u128 128),(R u110 Z2377 110),Z3375⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1068 85),Z1868,Z2647⟩,⟨⟨Z287,Z3895,Z287,Z287⟩,(R u121 (R u91 Z1265 91) 121),Z2048,(R u120 Z2886 120)⟩,⟨⟨Z508,Z4003,Z508,Z508⟩,Z1515,Z2258,(R u121 Z3137 121)⟩,⟨⟨Z819,Z4092,Z819,Z819⟩,Z1729,Z2399,Z3446⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3735,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1107 85),(R u37 Z1906 37),Z2687⟩,⟨⟨(R Z378 u16 16),Z3926,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u92 Z1328 92),(R u121 Z2093 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u91 Z554 91),Z4024,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1544,Z2275,Z3211⟩,⟨⟨Z894,Z4112,Z894,Z894⟩,Z1763,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3510⟩⟩,⟨⟨⟨Z150,Z3786,Z150,Z150⟩,(R u85 Z1157 85),(R u37 Z1959 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z459,Z3944,Z459,Z459⟩,(R u92 (R u91 Z1427 91) 92),(R u110 Z2154 110),(R u121 Z2945 121)⟩,⟨⟨Z618,Z4042,Z618,Z618⟩,Z1583,(R u110 Z2358 110),Z3319⟩,⟨⟨Z930,(R Z4130 u60 60),Z930,Z930⟩,Z1801,Z2547,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1015 u28 28),Z4153,(R Z1015 u28 28),(R Z1015 u28 28)⟩,(R Z1843 u44 44),(R Z2618 u59 59)⟩,⟨⟨Z188,Z3874,Z188,Z188⟩,(R u120 Z1218 120),Z2020,(R Z2830 u56 56)⟩,⟨⟨Z492,Z3991,Z492,Z492⟩,Z1496,Z2219,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u15 Z737 15),Z4079,(R u15 Z737 15),(R u15 Z737 15)⟩,(R u37 (R u1 Z1677 1) 37),Z2383,Z3385⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1077 21),(R u37 Z1875 37),Z2663⟩,⟨⟨Z300,Z3908,Z300,Z300⟩,(R u121 (R u91 Z1277 91) 121),Z2052,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u15 Z513 15),(R Z4011 u60 60),(R u15 Z513 15),(R u15 Z513 15)⟩,Z1519,Z2262,(R u121 Z3150 121)⟩,⟨⟨(R Z824 u79 79),Z4099,(R Z824 u79 79),(R Z824 u79 79)⟩,Z1749,Z2409,Z3456⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1112 85),(R u37 Z1912 37),(R u120 Z2691 120)⟩,⟨⟨Z402,Z3930,Z402,Z402⟩,(R u92 (R u91 Z1370 91) 92),(R u121 Z2106 121),(R u121 Z2933 121)⟩,⟨⟨Z567,Z4028,Z567,Z567⟩,Z1549,(R u37 Z2291 37),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z898,Z4116,Z898,Z898⟩,Z1773,(R u110 Z2462 110),Z3517⟩⟩,⟨⟨⟨Z158,Z3792,Z158,Z158⟩,(R u85 Z1168 85),(R u37 Z1969 37),(R Z2776 u56 56)⟩,⟨⟨Z465,Z3950,Z465,Z465⟩,(R u92 Z1434 92),Z2167,(R u121 Z2976 121)⟩,⟨⟨(R Z643 u5 5),(R Z4047 u60 60),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u91 Z1592 91),(R u110 Z2365 110),Z3325⟩,⟨⟨Z943,Z4134,Z943,Z943⟩,Z1811,(R Z2562 u58 58),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3656,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1038,Z4159,Z1038,Z1038⟩,Z1850,Z2630⟩,⟨⟨Z247,Z3878,Z247,Z247⟩,(R u120 Z1226 120),Z2029,(R u120 Z2840 120)⟩,⟨⟨Z498,Z3995,Z498,Z498⟩,Z1504,Z2250,(R Z3099 u128 128)⟩,⟨⟨(R (R u15 Z746 15) u16 16),Z4083,(R (R u15 Z746 15) u16 16),(R (R u15 Z746 15) u16 16)⟩,(R u101 (R u65 Z1703 65) 101),Z2388,Z3417⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1082 21),(R u101 Z1890 101),(R u120 Z2678 120)⟩,⟨⟨(R Z323 u5 5),Z3916,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1305,(R u120 Z2056 120),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z521,Z4015,Z521,Z521⟩,Z1532,Z2266,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4103,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1753,Z2416,Z3467⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1133 21),(R u101 Z1934 101),Z2700⟩,⟨⟨(R u1 Z408 1),Z3934,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u91 Z1384 91),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u121 Z2937 121)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4033,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u15 Z1556 15),(R u110 (R u101 Z2307 101) 110),(R Z3258 u128 128)⟩,⟨⟨Z908,(R Z4121 u60 60),Z908,Z908⟩,Z1785,(R u110 Z2474 110),Z3524⟩⟩,⟨⟨⟨Z163,Z3817,Z163,Z163⟩,Z1182,(R u37 Z1974 37),(R u120 Z2792 120)⟩,⟨⟨Z472,Z3954,Z472,Z472⟩,(R u92 Z1446 92),(R (R Z2191 u44 44) u59 59),(R u121 Z2980 121)⟩,⟨⟨Z671,Z4066,Z671,Z671⟩,Z1608,(R u110 Z2369 110),Z3333⟩,⟨⟨(R u91 Z971 91),Z4139,(R u91 Z971 91),(R u91 Z971 91)⟩,Z1818,Z2574,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3663,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 Z1062 85),(R Z4166 u60 60),(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1864,Z2642⟩,⟨⟨(R Z270 u5 5),Z3882,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1235,(R u120 Z2043 120),Z2850⟩,⟨⟨Z503,Z3999,Z503,Z503⟩,Z1511,Z2254,(R u57 Z3112 57)⟩,⟨⟨Z814,Z4087,Z814,Z814⟩,Z1724,(R u15 Z2392 15),Z3434⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3719,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1103 85),(R u101 Z1896 101),Z2682⟩,⟨⟨Z353,Z3921,Z353,Z353⟩,(R (R Z1312 u28 28) u58 58),(R u57 Z2070 57),(R u57 Z2925 57)⟩,⟨⟨Z542,Z4020,Z542,Z542⟩,Z1540,Z2271,(R u110 Z3194 110)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4107,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1758,(R Z2432 u79 79),Z3505⟩⟩,⟨⟨⟨Z139,Z3780,Z139,Z139⟩,(R u21 Z1144 21),(R u110 (R u101 Z1939 101) 110),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z443 65),Z3939,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 (R u91 Z1423 91) 92),(R (R Z2142 u46 46) u58 58),(R u121 Z2941 121)⟩,⟨⟨(R u92 Z608 92),Z4038,(R u92 Z608 92),(R u92 Z608 92)⟩,(R u15 Z1563 15),(R u101 Z2316 101),(R Z3262 u128 128)⟩,⟨⟨Z925,Z4125,Z925,Z925⟩,Z1797,(R u57 Z2490 57),Z3546⟩⟩,⟨⟨⟨Z177,Z3825,Z177,Z177⟩,Z1193,(R u101 Z1995 101),Z2796⟩,⟨⟨Z476,Z3959,Z476,Z476⟩,(R u21 Z1458 21),(R Z2196 u59 59),(R u121 Z3027 121)⟩,⟨⟨(R (R Z697 u16 16) u46 46),Z4070,(R (R Z697 u16 16) u46 46),(R (R Z697 u16 16) u46 46)⟩,(R (R Z1630 u16 16) u64 64),(R u110 Z2373 110),Z3340⟩,⟨⟨Z985,Z4143,Z985,Z985⟩,Z1825,Z2590,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1011 u28 28),Z4149,(R Z1011 u28 28),(R Z1011 u28 28)⟩,(R Z1840 u44 44),Z2601⟩,⟨⟨Z183,Z3866,Z183,Z183⟩,(R Z1206 u56 56),Z2011,Z2823⟩,⟨⟨Z486,Z3984,Z486,Z486⟩,(R u85 Z1488 85),Z2214,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z718,(R Z4076 u60 60),Z718,Z718⟩,Z1659,(R u110 Z2379 110),Z3378⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3691,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1069 85),Z1869,Z2650⟩,⟨⟨Z288,Z3900,Z288,Z288⟩,(R u121 Z1268 121),(R u120 Z2049 120),(R u120 Z2888 120)⟩,⟨⟨Z510,Z4004,Z510,Z510⟩,Z1516,Z2259,(R u121 Z3138 121)⟩,⟨⟨Z821,Z4093,Z821,Z821⟩,Z1732,(R u15 Z2400 15),Z3451⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1109 85),(R u37 Z1908 37),Z2688⟩,⟨⟨Z396,Z3927,Z396,Z396⟩,Z1339,(R u121 Z2096 121),(R u121 Z2930 121)⟩,⟨⟨(R u91 Z558 91),Z4025,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1545,Z2276,Z3231⟩,⟨⟨Z895,Z4113,Z895,Z895⟩,Z1765,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3512⟩⟩,⟨⟨⟨Z151,Z3787,Z151,Z151⟩,(R u85 Z1158 85),(R u37 Z1960 37),Z2753⟩,⟨⟨Z460,Z3946,Z460,Z460⟩,(R u92 (R u91 Z1428 91) 92),(R u110 Z2156 110),(R u121 Z2973 121)⟩,⟨⟨(R u15 Z619 15),Z4043,(R u15 Z619 15),(R u15 Z619 15)⟩,(R u91 Z1584 91),(R u110 Z2359 110),Z3321⟩,⟨⟨Z933,Z4131,Z933,Z933⟩,Z1808,Z2554,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3652,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 Z1020 92),(R Z4156 u60 60),(R u92 Z1020 92),(R u92 Z1020 92)⟩,(R Z1844 u44 44),Z2623⟩,⟨⟨Z191,Z3875,Z191,Z191⟩,(R u120 Z1221 120),Z2022,(R u120 Z2837 120)⟩,⟨⟨Z495,Z3992,Z495,Z495⟩,Z1500,Z2220,(R u92 Z3087 92)⟩,⟨⟨(R u15 Z740 15),Z4080,(R u15 Z740 15),(R u15 Z740 15)⟩,(R u37 (R u1 Z1678 1) 37),Z2385,Z3393⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1078 21),(R u37 Z1879 37),(R u120 Z2674 120)⟩,⟨⟨(R u15 Z305 15),Z3909,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1288,(R u120 Z2053 120),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z516,(R Z4012 u60 60),Z516,Z516⟩,Z1525,Z2263,Z3155⟩,⟨⟨(R Z826 u79 79),Z4100,(R Z826 u79 79),(R Z826 u79 79)⟩,Z1750,Z2411,Z3458⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1128,(R u37 Z1915 37),(R u120 Z2692 120)⟩,⟨⟨Z403,Z3931,Z403,Z403⟩,(R u92 (R u91 Z1372 91) 92),(R u121 Z2109 121),(R u121 Z2934 121)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4029,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1550,(R u37 Z2294 37),(R Z3235 u64 64)⟩,⟨⟨Z899,Z4117,Z899,Z899⟩,Z1774,(R u110 Z2465 110),Z3519⟩⟩,⟨⟨⟨Z159,Z3810,Z159,Z159⟩,(R u85 Z1170 85),(R u37 Z1970 37),(R Z2777 u56 56)⟩,⟨⟨Z469,Z3951,Z469,Z469⟩,(R u92 Z1436 92),Z2170,(R u121 Z2977 121)⟩,⟨⟨Z651,Z4048,Z651,Z651⟩,(R u91 Z1597 91),(R u110 Z2366 110),Z3327⟩,⟨⟨Z946,Z4135,Z946,Z946⟩,Z1813,(R Z2563 u58 58),Z3589⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3658,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u21 Z1044 21),Z4160,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z1851,Z2636⟩,⟨⟨Z258,Z3879,Z258,Z258⟩,(R u120 Z1227 120),(R Z2034 u56 56),(R u120 Z2841 120)⟩,⟨⟨Z499,Z3996,Z499,Z499⟩,Z1506,Z2251,Z3105⟩,⟨⟨(R (R u15 Z747 15) u16 16),Z4084,(R (R u15 Z747 15) u16 16),(R (R u15 Z747 15) u16 16)⟩,(R u101 (R u65 Z1704 65) 101),(R u15 Z2389 15),Z3418⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1083 21),(R u101 Z1891 101),(R u120 Z2679 120)⟩,⟨⟨Z332,Z3917,Z332,Z332⟩,(R Z1309 u28 28),(R u120 Z2057 120),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u15 Z525 15),Z4016,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1533,Z2267,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4104,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1754,Z2420,Z3491⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3775,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1140 21),(R u110 (R u101 Z1936 101) 110),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u1 Z421 1),Z3935,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u91 Z1393 91),(R (R Z2139 u44 44) u46 46),(R u121 Z2938 121)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4035,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1557,(R u110 (R u101 Z2310 101) 110),(R Z3259 u128 128)⟩,⟨⟨Z921,Z4122,Z921,Z921⟩,Z1788,(R u110 Z2476 110),Z3525⟩⟩,⟨⟨⟨Z172,Z3820,Z172,Z172⟩,Z1187,(R u101 Z1985 101),(R u120 Z2793 120)⟩,⟨⟨Z473,Z3955,Z473,Z473⟩,Z1447,(R (R Z2193 u44 44) u59 59),(R u121 Z2981 121)⟩,⟨⟨Z677,Z4067,Z677,Z677⟩,(R (R Z1627 u16 16) u28 28),(R u110 Z2370 110),Z3335⟩,⟨⟨(R u91 Z979 91),Z4140,(R u91 Z979 91),(R u91 Z979 91)⟩,Z1819,Z2583,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3665,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1064 85),Z4167,(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z1865,Z2644⟩,⟨⟨(R Z272 u5 5),Z3883,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u57 Z1242 57),(R u120 Z2045 120),Z2851⟩,⟨⟨Z504,Z4000,Z504,Z504⟩,Z1512,Z2255,(R u57 Z3117 57)⟩,⟨⟨Z816,Z4088,Z816,Z816⟩,Z1726,Z2394,Z3436⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3721,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1104 85),(R u101 Z1898 101),(R u120 Z2684 120)⟩,⟨⟨Z369,Z3922,Z369,Z369⟩,(R Z1313 u58 58),(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨⟨(R u91 Z546 91),Z4021,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1541,Z2272,(R u110 Z3201 110)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4108,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1760,Z2435,Z3506⟩⟩,⟨⟨⟨Z141,Z3782,Z141,Z141⟩,(R u21 Z1145 21),(R u110 (R u101 Z1940 101) 110),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z446 65),Z3941,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u92 (R u91 Z1424 91) 92),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u121 Z2942 121)⟩,⟨⟨(R u92 Z610 92),Z4039,(R u92 Z610 92),(R u92 Z610 92)⟩,(R u15 Z1569 15),(R u101 Z2317 101),Z3263⟩,⟨⟨Z927,Z4126,Z927,Z927⟩,Z1798,(R u121 Z2516 121),Z3557⟩⟩,⟨⟨⟨Z178,Z3830,Z178,Z178⟩,Z1194,(R u101 Z1996 101),Z2797⟩,⟨⟨Z477,Z3960,Z477,Z477⟩,(R u21 Z1461 21),Z2198,(R u121 Z3028 121)⟩,⟨⟨Z700,Z4071,Z700,Z700⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u110 Z2374 110),Z3341⟩,⟨⟨Z989,(R Z4145 u60 60),Z989,Z989⟩,Z1828,Z2591,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1013 u28 28),(R Z4151 u60 60),(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1841,(R Z2615 u59 59)⟩,⟨⟨Z185,Z3868,Z185,Z185⟩,(R u120 Z1215 120),Z2016,Z2824⟩,⟨⟨Z488,Z3987,Z488,Z488⟩,(R u85 Z1490 85),Z2217,(R u121 Z3039 121)⟩,⟨⟨(R u15 Z735 15),Z4077,(R u15 Z735 15),(R u15 Z735 15)⟩,(R u37 (R u1 Z1666 1) 37),(R u110 Z2380 110),Z3380⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3694,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 (R Z1075 u69 69) 85),Z1870,Z2651⟩,⟨⟨(R Z297 u69 69),Z3901,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u121 Z1271 121),Z2050,(R u120 Z2891 120)⟩,⟨⟨Z511,Z4007,Z511,Z511⟩,Z1517,Z2260,(R u121 Z3143 121)⟩,⟨⟨Z822,(R Z4097 u60 60),Z822,Z822⟩,Z1734,(R u15 Z2401 15),Z3452⟩⟩,⟨⟨⟨Z113,Z3758,Z113,Z113⟩,(R u85 Z1110 85),(R u37 Z1909 37),Z2689⟩,⟨⟨Z400,Z3928,Z400,Z400⟩,(R u92 (R u91 Z1368 91) 92),(R u121 Z2100 121),(R u121 Z2931 121)⟩,⟨⟨(R Z560 u79 79),Z4026,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1546,(R u37 Z2287 37),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z896,Z4114,Z896,Z896⟩,Z1770,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3514⟩⟩,⟨⟨⟨Z155,Z3789,Z155,Z155⟩,(R u85 Z1159 85),(R u37 Z1961 37),Z2770⟩,⟨⟨Z462,Z3948,Z462,Z462⟩,(R u92 (R u91 Z1429 91) 92),(R u110 Z2160 110),(R u121 Z2974 121)⟩,⟨⟨(R u15 Z621 15),Z4044,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u91 Z1586 91),(R u110 Z2361 110),Z3322⟩,⟨⟨Z936,Z4132,Z936,Z936⟩,Z1809,Z2557,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3653,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1027,(R Z4157 u60 60),Z1027,Z1027⟩,Z1848,Z2624⟩,⟨⟨Z192,Z3876,Z192,Z192⟩,(R u120 Z1223 120),Z2024,(R u120 Z2838 120)⟩,⟨⟨Z496,Z3993,Z496,Z496⟩,Z1501,Z2221,(R u92 Z3093 92)⟩,⟨⟨(R u15 Z743 15),Z4081,(R u15 Z743 15),(R u15 Z743 15)⟩,(R u101 (R u65 Z1692 65) 101),(R u15 Z2386 15),Z3395⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1079 21),(R u37 (R Z1888 u5 5) 37),Z2675⟩,⟨⟨(R u15 Z308 15),Z3913,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1294,(R u120 Z2054 120),(R u120 Z2908 120)⟩,⟨⟨(R u15 Z517 15),Z4013,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1529,Z2264,Z3158⟩,⟨⟨(R Z827 u79 79),Z4101,(R Z827 u79 79),(R Z827 u79 79)⟩,Z1751,Z2413,Z3460⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1130 21),(R u101 Z1932 101),Z2693⟩,⟨⟨Z404,Z3932,Z404,Z404⟩,(R u92 (R u91 Z1373 91) 92),Z2112,(R u121 Z2935 121)⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4031 u60 60),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1552,(R Z2299 u46 46),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z901,Z4118,Z901,Z901⟩,Z1775,Z2466,Z3521⟩⟩,⟨⟨⟨Z160,Z3813,Z160,Z160⟩,(R u85 Z1171 85),(R u37 Z1971 37),(R u120 Z2790 120)⟩,⟨⟨Z470,Z3952,Z470,Z470⟩,(R u92 Z1439 92),Z2181,(R u121 Z2978 121)⟩,⟨⟨Z654,Z4049,Z654,Z654⟩,(R Z1603 u79 79),(R u110 Z2367 110),Z3328⟩,⟨⟨(R Z957 u27 27),Z4136,(R Z957 u27 27),(R Z957 u27 27)⟩,Z1814,(R Z2565 u58 58),Z3591⟩⟩⟩,⟨⟨⟨⟨Z35,Z3660,Z35,Z35⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4161,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1855,Z2639⟩,⟨⟨Z261,Z3880,Z261,Z261⟩,(R u120 Z1228 120),(R Z2035 u56 56),(R u120 Z2842 120)⟩,⟨⟨Z500,Z3997,Z500,Z500⟩,Z1507,Z2252,(R u57 Z3106 57)⟩,⟨⟨(R (R u15 Z748 15) u16 16),Z4085,(R (R u15 Z748 15) u16 16),(R (R u15 Z748 15) u16 16)⟩,Z1712,Z2390,Z3432⟩⟩,⟨⟨⟨Z87,Z3716,Z87,Z87⟩,(R u21 Z1085 21),(R u101 Z1894 101),(R u120 Z2680 120)⟩,⟨⟨Z336,Z3918,Z336,Z336⟩,(R (R Z1310 u28 28) u58 58),Z2064,(R u57 Z2923 57)⟩,⟨⟨(R u15 Z530 15),Z4017,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1536,Z2268,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4105,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1755,Z2425,Z3500⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3776,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1142 21),(R u101 Z1937 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z434 65),(R Z3937 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 (R u91 Z1421 91) 92),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u121 Z2939 121)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4036,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R u15 Z1561 15),(R u110 (R u101 Z2311 101) 110),(R Z3260 u128 128)⟩,⟨⟨Z922,Z4123,Z922,Z922⟩,Z1791,(R Z2486 u128 128),Z3539⟩⟩,⟨⟨⟨Z174,Z3821,Z174,Z174⟩,Z1188,(R u101 Z1986 101),(R u120 Z2794 120)⟩,⟨⟨Z474,Z3956,Z474,Z474⟩,(R u21 Z1449 21),(R (R Z2194 u44 44) u59 59),(R u121 Z2982 121)⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4068,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,(R (R Z1628 u28 28) u64 64),(R u110 Z2371 110),Z3337⟩,⟨⟨(R u91 Z980 91),Z4141,(R u91 Z980 91),(R u91 Z980 91)⟩,Z1822,Z2588,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3668,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1065 85),Z1866,Z2645⟩,⟨⟨Z284,Z3885,Z284,Z284⟩,(R u57 Z1245 57),Z2046,Z2852⟩,⟨⟨Z505,Z4001,Z505,Z505⟩,Z1513,Z2256,(R u57 Z3118 57)⟩,⟨⟨Z817,Z4089,Z817,Z817⟩,Z1727,(R u15 Z2395 15),Z3437⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3724,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1105 85),(R u101 (R Z1904 u69 69) 101),(R u120 Z2685 120)⟩,⟨⟨Z372,Z3923,Z372,Z372⟩,(R (R Z1314 u28 28) u58 58),(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨⟨Z547,Z4022,Z547,Z547⟩,Z1542,Z2273,(R u110 Z3204 110)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4109,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1761,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3508⟩⟩,⟨⟨⟨Z147,Z3783,Z147,Z147⟩,Z1154,(R u101 Z1941 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z450 65),Z3942,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 (R u91 Z1425 91) 92),(R u110 Z2144 110),(R u121 Z2943 121)⟩,⟨⟨(R u92 Z611 92),Z4040,(R u92 Z611 92),(R u92 Z611 92)⟩,(R u15 Z1573 15),(R u101 Z2320 101),Z3317⟩,⟨⟨Z928,Z4127,Z928,Z928⟩,Z1799,Z2537,Z3559⟩⟩,⟨⟨⟨Z179,Z3835,Z179,Z179⟩,Z1196,(R u101 Z1997 101),Z2798⟩,⟨⟨Z478,Z3981,Z478,Z478⟩,Z1470,Z2201,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z705,Z4072,Z705,Z705⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u110 Z2375 110),Z3351⟩,⟨⟨Z992,Z4146,Z992,Z992⟩,Z1830,Z2592,Z3619⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
