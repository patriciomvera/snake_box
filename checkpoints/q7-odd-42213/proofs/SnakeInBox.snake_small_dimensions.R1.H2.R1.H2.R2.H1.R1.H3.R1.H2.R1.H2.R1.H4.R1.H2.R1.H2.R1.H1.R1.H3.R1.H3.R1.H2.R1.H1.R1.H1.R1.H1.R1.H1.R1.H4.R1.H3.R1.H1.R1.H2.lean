import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2612989 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12953460905) (lf 119311441764505) (lf 3293515)) (node (lf 1187857) (lf 68723839311917) (lf 6510338135) (lf 98966247473176)) (node (lf 972878684850667668) (lf 13758931077) (lf 909419) (lf 123157382692916)) (node (lf 1384489) (lf 16040845519) (lf 17114816699) (lf 1384489))) (node (node (lf 11074117765) (lf 103916265447589) (lf 136903761928345) (lf 3490139)) (node (lf 46732801122323) (lf 139101174472861) (lf 123710025212121) (lf 92369446043676)) (node (lf 532509) (lf 7896134315035445444742) (lf 69826438291535) (lf 14362894422)) (node (lf 368675) (lf 123709085556881) (lf 1720444884026638398) (lf 368675))) (node (node (lf 40134925950983) (lf 12953526453) (lf 1810525) (lf 3359091)) (node (lf 99516071190661) (lf 12953575599) (lf 129757540286628) (lf 1597603)) (node (lf 6510092313) (lf 647245) (lf 130857723298000) (lf 138552693194836)) (node (lf 15906349229) (lf 14698569875) (lf 3514795) (lf 15906349229))) (node (node (lf 92919001391241) (lf 136902151184537) (lf 121510733455517) (lf 3506559)) (node (lf 118207768879251) (lf 106115624272048) (lf 15638257833) (lf 16912449571)) (node (lf 12148088997) (lf 14832738501) (lf 1859795) (lf 139654889193596)) (node (lf 35737416622121) (lf 1761367) (lf 3391797) (lf 35737416622121)))) (node (node (node (lf 1597573) (lf 3959857203) (lf 136903762043081) (lf 3375445)) (node (lf 936845489248256140) (lf 68723570810909) (lf 69825364418639) (lf 109961363914776)) (node (lf 120407060603027) (lf 47834058006599) (lf 2056427) (lf 13087801408)) (node (lf 89464347790445215167578120) (lf 53331750412361) (lf 1711436586065690684) (lf 89464347790445215167578120))) (node (node (lf 13221798021) (lf 846777897163571348) (lf 6376104027) (lf 3490145)) (node (lf 46732801187861) (lf 139100905906333) (lf 1013431976714764496) (lf 116558702215196)) (node (lf 794649) (lf 12101532530700077023300) (lf 13503584176538449985582) (lf 2031811)) (node (lf 1925293) (lf 14027399313) (lf 140204511707326) (lf 1925293))) (node (node (lf 40134926016521) (lf 12953526441) (lf 68725987057749) (lf 3219847)) (node (lf 117108525670533) (lf 17114325167) (lf 13208364209916567142438) (lf 14228414548)) (node (lf 417827) (lf 1679555) (lf 130857454665904) (lf 138552827412566)) (node (lf 7449600047) (lf 1531274456545771588) (lf 3375385) (lf 7449600047))) (node (node (lf 7379454313395251101828) (lf 12819341499) (lf 123709890928797) (lf 9663963152)) (node (lf 14429642899) (lf 1630403) (lf 136904835915977) (lf 98967321215016)) (node (lf 12148056197) (lf 8707854109071898083468) (lf 16712007896) (lf 12148056197)) (node (lf 106114751783081) (lf 1540282755446259734) (lf 3522869) (lf 106114751783081)))) (node (node (node (lf 1335443) (lf 12148170899) (lf 136904298930389) (lf 3490133)) (node (lf 12013707411) (lf 103916399665309) (lf 140202833862875) (lf 126454038577176)) (node (lf 846763051944411276) (lf 118211393167559) (lf 1941709) (lf 123158187999296)) (node (lf 97318121808009) (lf 123709085573321) (lf 139105067049149) (lf 97318121808009))) (node (node (lf 11208302727) (lf 12819308711) (lf 14967087323) (lf 3424615)) (node (lf 99516071190675) (lf 9298010295745849426076) (lf 123709823844560) (lf 138548935098396)) (node (lf 1946361873) (lf 119310502125765) (lf 17114718415) (lf 117661166649416)) (node (lf 7315267629) (lf 6107603027) (lf 3162371) (lf 7315267629))) (node (node (lf 92919001325703) (lf 16711622825) (lf 68725718556749) (lf 3441021)) (node (lf 7822122132367603810436) (lf 1441187619047702576) (lf 1071984270166999238) (lf 15033720928)) (node (lf 1466531) (lf 1794243) (lf 1007667) (lf 139653010145376)) (node (lf 16040468655) (lf 119311307530437) (lf 3408169) (lf 16040468655))) (node (node (lf 112710479126669) (lf 12550824091) (lf 139103053717709) (lf 13087408144)) (node (lf 1261021641035644936) (lf 46734412161093) (lf 1908905) (lf 123156577386536)) (node (lf 56627600613383) (lf 7449731143) (lf 136904768684216) (lf 56627600613383)) (node (lf 12953460911) (lf 999917878962176198) (lf 3547567) (lf 12953460911)))) (node (node (node (lf 9463472261) (lf 1387141674136125476) (lf 136903762026649) (lf 3424599)) (node (lf 14161207443) (lf 106115557138589) (lf 1144037465621479630) (lf 138548666662936)) (node (lf 990895282651824268) (lf 118210990497927) (lf 16980484301) (lf 138551351017536)) (node (lf 8560118005452542083208) (lf 14027448465) (lf 139104060407996) (lf 8560118005452542083208))) (node (node (lf 11208417415) (lf 104465954128022) (lf 14967070931) (lf 3211631)) (node (lf 117110136283283) (lf 4362592303) (lf 15906709669) (lf 12080930868)) (node (lf 6509797393) (lf 8560226109437932765320) (lf 131407143362735) (lf 139651399532616)) (node (lf 12684992677) (lf 14698586323) (lf 3293443) (lf 12684992677))) (node (node (lf 110510650499205) (lf 101716973658265) (lf 123709890978005) (lf 3383707)) (node (lf 5838675991) (lf 869299194305118384) (lf 57731273269289) (lf 1925155)) (node (lf 29139809902597) (lf 7315628109) (lf 1666398938913718322) (lf 2031723)) (node (lf 16040583343) (lf 990910679573217428) (lf 3309867) (lf 16040583343))) (node (node (lf 5301985295) (lf 68723570860085) (lf 9298167940976811278492) (lf 85772107743256)) (node (lf 119307280490633) (lf 14295834821) (lf 16712016073) (lf 105565196386356)) (node (lf 11745419399) (lf 14027448463) (lf 17114833147) (lf 11745419399)) (node (lf 11879686313) (lf 999917328870719638) (lf 3162443) (lf 11879686313))))) (node (node (node (node (lf 1106053) (lf 11879653521) (lf 123709622509769) (lf 3342667)) (node (lf 792713258540826760) (lf 68723839311901) (lf 69825498701903) (lf 105563317338136)) (node (lf 7969822186296669536392) (lf 14295801989) (lf 1941739) (lf 16644472884)) (node (lf 22542605918217) (lf 14966972559) (lf 16846119099) (lf 22542605918217))) (node (node (lf 13221601413) (lf 101716973625493) (lf 9150593986187843240136) (lf 3277149)) (node (lf 29139004497941) (lf 103915996946589) (lf 123710025179345) (lf 98966515908636)) (node (lf 794653) (lf 8486430125394151096454) (lf 69826438291503) (lf 15033983072)) (node (lf 10994736881380318609442) (lf 14027432081) (lf 14093884496544365527102) (lf 10994736881380318609442))) (node (node (lf 40134925950981) (lf 12416622761) (lf 68725987057755) (lf 3252619)) (node (lf 117108257235077) (lf 17114341567) (lf 129757942939812) (lf 13422362659)) (node (lf 1335331) (lf 745551) (lf 130857723297968) (lf 139652204838996)) (node (lf 15906218125) (lf 8043744303020015894674) (lf 3547567) (lf 15906218125))) (node (node (lf 110511187435657) (lf 136901614182553) (lf 139103053766813) (lf 3539327)) (node (lf 10268893319) (lf 106115490054320) (lf 16712016103) (lf 16912769148)) (node (lf 11342749829) (lf 15906480325) (lf 1859763) (lf 11342749829)) (node (lf 35737416605737) (lf 1540282755446358086) (lf 3424565) (lf 35737416605737)))) (node (node (node (lf 1204359) (lf 3557187603) (lf 119311441666201) (lf 3391829)) (node (lf 936845489248256136) (lf 106115557187765) (lf 6376054863) (lf 116558433779736)) (node (lf 120409073885339) (lf 56630151028807) (lf 1941613) (lf 109964048269376)) (node (lf 10920940888539839889416) (lf 53331750395977) (lf 1711436586065559612) (lf 10920940888539839889416))) (node (node (lf 1105927) (lf 828761849185206420) (lf 6241869907) (lf 3514795)) (node (lf 46732801122309) (lf 7084401006900703232156) (lf 123709958095064) (lf 117658213859356)) (node (lf 532497) (lf 12101424440460528091144) (lf 17114718439) (lf 16913031292)) (node (lf 1532079) (lf 15101206673) (lf 140204511576254) (lf 1532079))) (node (node (lf 40134926082057) (lf 12953526425) (lf 53332555767837) (lf 3375485)) (node (lf 117110136348821) (lf 1144019871287689390) (lf 128108608413863) (lf 14362001443)) (node (lf 811043) (lf 1794253) (lf 129757943038128) (lf 15772418144)) (node (lf 91277957943850287122137102) (lf 1531274456545771540) (lf 3408153) (lf 91277957943850287122137102))) (node (node (lf 7379454317793297612932) (lf 12685107355) (lf 139103322218701) (lf 10939924496)) (node (lf 14429642887) (lf 1728707) (lf 136904835915945) (lf 105564391079976)) (node (lf 6641602578041397330052) (lf 1695823) (lf 16712007864) (lf 6641602578041397330052)) (node (lf 97318524493969) (lf 119311441748119) (lf 3375425) (lf 97318524493969)))) (node (node (node (lf 1597587) (lf 1532083) (lf 123709622493337) (lf 3539285)) (node (lf 14161191059) (lf 139100906021045) (lf 123710025162959) (lf 10201423896)) (node (lf 990878240020267148) (lf 127007486189767) (lf 1941677) (lf 126456722931776)) (node (lf 101716168319113) (lf 14027448521) (lf 139105000063196) (lf 101716168319113))) (node (node (lf 13355786375) (lf 12416508055) (lf 14832853203) (lf 3457383)) (node (lf 117108257235091) (lf 9298023808193998979228) (lf 1859683) (lf 11274616867)) (node (lf 4362313753) (lf 119311039013061) (lf 17114718383) (lf 123158724870216)) (node (lf 11879686309) (lf 5704933395) (lf 3187075) (lf 11879686309))) (node (node (lf 110511187370119) (lf 16711622809) (lf 68725718556701) (lf 3506557)) (node (lf 7822230220957683957892) (lf 106115691421881) (lf 1071984270166999206) (lf 15435874339)) (node (lf 1859747) (lf 1053962173398220994) (lf 811091) (lf 16644882534)) (node (lf 12819226791) (lf 121510599237829) (lf 3457321) (lf 12819226791))) (node (node (lf 112711552868493) (lf 16845856923) (lf 121510330736797) (lf 109960827043856)) (node (lf 119307280507029) (lf 46734143692805) (lf 16712016073) (lf 16644374568)) (node (lf 11745435815) (lf 100949364644900102929432590) (lf 2056315) (lf 11745435815)) (node (lf 11879702673) (lf 999917878962176150) (lf 3375433) (lf 11879702673)))) (node (node (node (lf 10000343173) (lf 1387141674136125460) (lf 136904298930377) (lf 3473751)) (node (lf 14161240211) (lf 139101174472885) (lf 1144036915530088654) (lf 139648178307096)) (node (lf 516119) (lf 127007083520135) (lf 16980484269) (lf 139650862661696)) (node (lf 8560118009301034123400) (lf 123709085556937) (lf 2089087) (lf 8560118009301034123400))) (node (node (lf 13355901063) (lf 101167016493206) (lf 16846151899) (lf 3244399)) (node (lf 86321931657349) (lf 8523358271) (lf 129757943185604) (lf 12885426211)) (node (lf 6510092317) (lf 8560262138234951729288) (lf 9372022478413690945710) (lf 117661971955796)) (node (lf 11611185293) (lf 14295916691) (lf 3326211) (lf 11611185293))) (node (node (lf 92919001325701) (lf 136901614280857) (lf 139103322218715) (lf 3408255)) (node (lf 5838659603) (lf 869299194305118384) (lf 1908967) (lf 1925283)) (node (lf 99517413531813) (lf 14027432133) (lf 2056419) (lf 2031851)) (node (lf 16040452239) (lf 972894631594852500) (lf 3440943) (lf 16040452239))) (node (node (lf 96216999387271) (lf 35738221977645) (lf 9298154428528259072156) (lf 10200834072)) (node (lf 119309428007061) (lf 117111478853765) (lf 15638012073) (lf 13087703092)) (node (lf 15503581351) (lf 14966972615) (lf 16980599003) (lf 15503581351)) (node (lf 106114751766673) (lf 123709622509781) (lf 3195211) (lf 106114751766673))))) (node (node (node (node (lf 1204357) (lf 12953460881) (lf 136904298930391) (lf 3457359)) (node (lf 936828446616682632) (lf 33538661785629) (lf 69825364451415) (lf 10201096216)) (node (lf 972878684850667656) (lf 7822338331541218279556) (lf 1958123) (lf 138550545711156)) (node (lf 10920688686960707141640) (lf 16040714383) (lf 2072701) (lf 10920688686960707141640))) (node (node (lf 11074183301) (lf 103915996881045) (lf 8265118743802991411352) (lf 3342685)) (node (lf 46731190542357) (lf 139100905971885) (lf 123709890961617) (lf 105563585773596)) (node (lf 204817) (lf 8486466157489704943750) (lf 61029808201775) (lf 15436636262)) (node (lf 1433773) (lf 15101206729) (lf 140203773386943) (lf 1433773))) (node (node (lf 22541666230281) (lf 12416622745) (lf 68725718605909) (lf 3449251)) (node (lf 117110136316053) (lf 140200686117039) (lf 13208364209916567371846) (lf 13423108168)) (node (lf 303139) (lf 12175328519692063703106) (lf 1071986469257216176) (lf 123159664394326)) (node (lf 8707709976289488437388) (lf 1744981) (lf 3383707) (lf 8707709976289488437388))) (node (node (lf 110512261243017) (lf 9150449853405299277976) (lf 123709890928845) (lf 83572547584016)) (node (lf 118207768879239) (lf 565315) (lf 15638257865) (lf 17046683683)) (node (lf 12148121765) (lf 13758931085) (lf 1728691) (lf 12148121765)) (node (lf 35737416572945) (lf 1540282755446358038) (lf 3473717) (lf 35737416572945)))) (node (node (node (lf 1335431) (lf 1482931) (lf 136903762043033) (lf 3424597)) (node (lf 936845489248239752) (lf 106115557187741) (lf 8523604055) (lf 117657945423896)) (node (lf 119859250946194) (lf 56630687899719) (lf 1639370194860736556) (lf 116561118134336)) (node (lf 92919941079177) (lf 53331750363153) (lf 14020088513050138345532) (lf 92919941079177))) (node (node (lf 9597689991) (lf 846776247694688404) (lf 6376087635) (lf 3359079)) (node (lf 83418980732527781374738436) (lf 9298023808194401697964) (lf 123709958095056) (lf 123155772080156)) (node (lf 794641) (lf 12101532526851584983048) (lf 16040911055) (lf 17047249022)) (node (lf 1053944579064430754) (lf 1728595) (lf 140203706269886) (lf 1053944579064430754))) (node (node (lf 84122371432583) (lf 16711688377) (lf 68725987057741) (lf 3391869)) (node (lf 117110136283269) (lf 1581121) (lf 127008828350631) (lf 14362632278)) (node (lf 1351843) (lf 1695939) (lf 1007715) (lf 16644833376)) (node (lf 11879702695) (lf 1531270608053633044) (lf 3522841) (lf 11879702695))) (node (node (lf 86321394720901) (lf 16845873339) (lf 123709890863261) (lf 92368640737296)) (node (lf 963853893275631750) (lf 1859779) (lf 2040041) (lf 13087604776)) (node (lf 1368103) (lf 5436465223) (lf 16711876792) (lf 1368103)) (node (lf 11879702697) (lf 122610110881991) (lf 3408193) (lf 11879702697)))) (node (node (node (lf 873787397950718084) (lf 1466515) (lf 136903762026697) (lf 3359063)) (node (lf 10403111059) (lf 139100906021021) (lf 140202833862871) (lf 15771828248)) (node (lf 990895282651873428) (lf 113812943986823) (lf 16980484269) (lf 15772155968)) (node (lf 6789194545579406164104) (lf 15101206735) (lf 139105000063164) (lf 6789194545579406164104))) (node (node (lf 11208351879) (lf 12819161239) (lf 16846135515) (lf 3178861)) (node (lf 99516339626131) (lf 1564735) (lf 1892579) (lf 11275624488)) (node (lf 6509797401) (lf 8560262142083443769540) (lf 16040714415) (lf 16644636744)) (node (lf 12685025453) (lf 6107619411) (lf 3227907) (lf 12685025453))) (node (node (lf 110512261111943) (lf 106115288703145) (lf 68725718491165) (lf 3539325)) (node (lf 1237015) (lf 106115691421873) (lf 1044962122311188646) (lf 15436374118)) (node (lf 1351717) (lf 6241787981) (lf 811059) (lf 138553901154406)) (node (lf 11745419407) (lf 119311307415701) (lf 3195179) (lf 11745419407))) (node (node (lf 112710479093893) (lf 9224227824150620029082) (lf 139103053717661) (lf 123154966773776)) (node (lf 119307280507017) (lf 117111747322053) (lf 16712016041) (lf 138549740404776)) (node (lf 11342766215) (lf 14027448519) (lf 8523849851) (lf 11342766215)) (node (lf 106114751766697) (lf 972895731106496662) (lf 3408201) (lf 106114751766697)))) (node (node (node (lf 11074084997) (lf 1387137825643986964) (lf 123709622395033) (lf 3490135)) (node (lf 7748434236364146507923) (lf 106115557073053) (lf 1843297) (lf 10469269532)) (node (lf 778263) (lf 127008023109831) (lf 15906480301) (lf 13423370312)) (node (lf 8560118009301034107016) (lf 14027432137) (lf 1720444884832075870) (lf 8560118009301034107016))) (node (node (lf 13356032135) (lf 104465954029718) (lf 14967070875) (lf 3285391)) (node (lf 99516339658901) (lf 12953575611) (lf 129757943185572) (lf 12886237248)) (node (lf 4362280977) (lf 8560262142083443769480) (lf 16040960209) (lf 123159530176596)) (node (lf 15906218149) (lf 14698602707) (lf 3350935) (lf 15906218149))) (node (node (lf 110511187370117) (lf 106115288604825) (lf 123709890977949) (lf 3441023)) (node (lf 5838659591) (lf 106115624304824) (lf 16712016103) (lf 2031651)) (node (lf 11611218085) (lf 14832771277) (lf 2056403) (lf 16913465468)) (node (lf 8781505959783715618958) (lf 990909030104334484) (lf 3178801) (lf 8781505959783715618958))) (node (node (lf 113811198713999) (lf 35738221977629) (lf 1826911) (lf 10939990040)) (node (lf 828746454143238280) (lf 13490495621) (lf 136904835670185) (lf 116560312827956)) (node (lf 15503515783) (lf 16040714439) (lf 16980598971) (lf 15503515783)) (node (lf 12953460909) (lf 119311441764553) (lf 3244363) (lf 12953460909))))) (node (node (node (node (lf 1335429) (lf 7084346957107568115856) (lf 123709622509721) (lf 3342673)) (node (lf 7674638247921714299016) (lf 68723570810925) (lf 6376087639) (lf 13087473688)) (node (lf 972878684850651272) (lf 1630279) (lf 1925347) (lf 139650057355316)) (node (lf 10920940892388331929636) (lf 1712209) (lf 1711436586065690716) (lf 10920940892388331929636))) (node (node (lf 13221666949) (lf 846777897163571364) (lf 9150562459341049888920) (lf 3318163)) (node (lf 46732801155093) (lf 139100905971869) (lf 1013431976714764496) (lf 13087506460)) (node (lf 532505) (lf 1646665) (lf 13503516619794991923246) (lf 2031683)) (node (lf 1532077) (lf 123709085524113) (lf 140204511707358) (lf 1532077))) (node (node (lf 40133852274697) (lf 16711622837) (lf 68725718605853) (lf 3187075)) (node (lf 99516339626117) (lf 17114325179) (lf 13208337187768711561254) (lf 14227767331)) (node (lf 319523) (lf 1695949) (lf 130857723101360) (lf 16644751446)) (node (lf 1433647) (lf 51132995510293) (lf 3178773) (lf 1433647))) (node (node (lf 6198790635083801870468) (lf 4228341787) (lf 139103322218709) (lf 85771570872336)) (node (lf 14429659287) (lf 1614019) (lf 15638257833) (lf 17046986878)) (node (lf 11611185285) (lf 15906611405) (lf 137454121795762) (lf 11611185285)) (node (lf 11215908654132681342992) (lf 1540278906820018198) (lf 3506485) (lf 11215908654132681342992)))) (node (node (node (lf 1597575) (lf 12550840499) (lf 123709622493385) (lf 3473749)) (node (lf 10134659219) (lf 139101174472891) (lf 123710025195735) (lf 123155503644696)) (node (lf 1286173) (lf 47833655336967) (lf 2072813) (lf 117660629778496)) (node (lf 128104447402121) (lf 12396644407632502292496) (lf 139105067180221) (lf 128104447402121))) (node (node (lf 10134560903) (lf 846777897163456660) (lf 104576584825608357357961242) (lf 3408231)) (node (lf 86321931657363) (lf 9298023808194401697948) (lf 123709958062288) (lf 16644276252)) (node (lf 794689) (lf 12101532530700077023240) (lf 16040911023) (lf 116561655005256)) (node (lf 1417261) (lf 5839167571) (lf 1148555359906676926) (lf 1417261))) (node (node (lf 92918464454791) (lf 12416524441) (lf 68725987057693) (lf 3416479)) (node (lf 6641530511650192507012) (lf 4362592317) (lf 131407143297191) (lf 15033172003)) (node (lf 1368227) (lf 1794255) (lf 1007699) (lf 138553498501216)) (node (lf 12819243183) (lf 1531274456545656852) (lf 3375401) (lf 12819243183))) (node (node (lf 95118293082253) (lf 16845889723) (lf 139103322218653) (lf 105562780467216)) (node (lf 1253401) (lf 1613893) (lf 1908937) (lf 109962437656616)) (node (lf 56628003282983) (lf 7449747535) (lf 136904768684216) (lf 56628003282983)) (node (lf 106114751783057) (lf 122610110881943) (lf 3522881) (lf 106114751783057)))) (node (node (node (lf 1089541) (lf 1482805) (lf 119311307448473) (lf 3408215)) (node (lf 12013723795) (lf 106115557138605) (lf 140202833862863) (lf 16644243480)) (node (lf 990895282651873420) (lf 127008023060679) (lf 15906480301) (lf 16644571200)) (node (lf 8560118009301034123428) (lf 123709085573265) (lf 139104999932092) (lf 8560118009301034123428))) (node (node (lf 13355835527) (lf 104465954128038) (lf 14832853147) (lf 3244397)) (node (lf 117108525670547) (lf 4362592315) (lf 15906709701) (lf 12080021539)) (node (lf 4362313745) (lf 7969930299079227113608) (lf 140203773452463) (lf 138551887888456)) (node (lf 15906250925) (lf 14430150867) (lf 3252619) (lf 15906250925))) (node (node (lf 84122371432581) (lf 136902151184565) (lf 105181121531399715726917660) (lf 3359103)) (node (lf 1677910023) (lf 106115557171377) (lf 1908841) (lf 876579)) (node (lf 29140078370853) (lf 7315529805) (lf 679987) (lf 139653412798566)) (node (lf 16040452263) (lf 990910679573217476) (lf 3244331) (lf 16040452263))) (node (node (lf 5301739535) (lf 1548349) (lf 139103053652125) (lf 16644177936)) (node (lf 101715094446217) (lf 13758963909) (lf 15638012073) (lf 139649252048936)) (node (lf 15503532199) (lf 14966989007) (lf 8389615707) (lf 15503532199)) (node (lf 97318390276241) (lf 999917878962077846) (lf 3457353) (lf 97318390276241)))) (node (node (node (lf 13221568645) (lf 1387141674136010772) (lf 136904298930329) (lf 3539287)) (node (lf 1220629) (lf 139101174472877) (lf 1585320401457348688) (lf 10940022812)) (node (lf 237593) (lf 127008023044231) (lf 1957999) (lf 14228676692)) (node (lf 385069) (lf 15101206733) (lf 1720444884831944766) (lf 385069))) (node (node (lf 1122313) (lf 104465551376534) (lf 14698569883) (lf 3482023)) (node (lf 117108525703317) (lf 140200686117051) (lf 127558517031076) (lf 548899)) (node (lf 6509764625) (lf 8560262142083443753096) (lf 16040960177) (lf 16644735060)) (node (lf 12684992653) (lf 14430134419) (lf 3449251) (lf 12684992653))) (node (node (lf 110512261111941) (lf 136902151184553) (lf 139103053766869) (lf 3473791)) (node (lf 10268893331) (lf 106115624304816) (lf 15638257865) (lf 2031779)) (node (lf 99517145063557) (lf 15906513101) (lf 2056371) (lf 17047683198)) (node (lf 1450033) (lf 990910679573102740) (lf 3375413) (lf 1450033))) (node (node (lf 113261375774854) (lf 68723839311925) (lf 69825498701911) (lf 92369177608216)) (node (lf 972861642219094152) (lf 14295867589) (lf 893035) (lf 117659824472116)) (node (lf 8486285992611741450374) (lf 13893165199) (lf 17114816731) (lf 8486285992611741450374)) (node (lf 11879686289) (lf 136903762043093) (lf 3260747) (lf 11879686289))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8e23b1c30d07c5 0x57c1174765841a 0x15d42cf4767818e 0x1dae1d783e48ed3) (w 0x1db60dc81bb0221 0xafe15f82c50359 0x17cc3b7c6590c29 0x136419683e90ee3)) (q (w 0x193c3264773861a 0x1dd62b184d28c9b 0x164a3bbc1610459 0x1dee2bd87798a1e) (w 0x44c08c826b0219 0x1dfe3b785c88efb 0xf2a3c0c55707c9 0x196432b4783875e))) (q (q (w 0x167c3c2c64b0caf 0x1e1e2ba848d0b16 0x1e26249831107ed 0x33606682fb07b5) (w 0x1baa3c5c0a30435 0x1cba3c6c71704c6 0x1cfa397c4190842 0x1cbe3978735082e)) (q (w 0x1a5c34484150d15 0x107c399478f8e5e 0x107439a47338842 0x1a3a399c7330e9a) (w 0x1ccc34b86890836 0x1e4e2bc85968f23 0x1e5630a86590c11 0x17ea130c2610f19)))) (q (q (q (w 0x97437945fb8c92 0xf3212ec78d04c2 0x1562130c3e30f2a 0x1bca2acc5c50c82) (w 0x186a12dc25904b6 0x182a320c6330c7e 0x13dc25d478d8c9e 0x18a631586288f2f)) (q (w 0x1a5a3ccc31707e9 0x97433f868304be 0x1e76322860c8f37 0x1c0a3cfc54f0b39) (w 0x96e12d86e904c6 0xfda3d0c5790b29 0x13e42b847a38632 0x1e960fa81ac8ae3))) (q (q (w 0x12c217ac2f507bd 0x143c2cc47a7874a 0x176431386008f53 0x8ea300c1a3068a) (w 0x13f42b747ab82ea 0x1ebe0ad822e8f5b 0x6b23d8c1750479 0x11d41ec47b38afa)) (q (w 0x1ede0d981ac8f6b 0x523dcc64f0bc1 0x179a394c6df0e52 0x1d1a3ddc6110c56) (w 0x1cc23dec40b0842 0x1cc63de8735081a 0x8f23dec2a70451 0xb1c0d647bf82e6))))) (q (q (q (q (w 0x1f0e31586108f83 0x18b23d1c48f0f45 0x159411d462d8cb2 0x19662ab83cc8acb) (w 0xd4a2ecc5d90345 0x12c41bd843106c2 0x80417047c5895e 0x53c0a8823a8f8f)) (q (w 0x1ef610687bc8f93 0xbd23e5c44f0b15 0xbe41ed42f588e6 0x1f3e03181048f9b) (w 0x1a023c2c7850b11 0x17423e8c253048e 0x41a3e9c5e10c9e 0xbe425f47d58176))) (q (q (w 0x1f662c185668faf 0x86a3edc01d0fad 0x17ec31c47dd8aae 0x18622fdc527068a) (w 0x1f8632e87df8c8a 0x1a0a3f1c5790b4d 0x1f9e09787e5849a 0x16d23f4c0490cc9)) (q (w 0x190e00085d70c86 0xa4e14982a50359 0x8aa152c50b0b11 0x1f9c2b547eb841a) (w 0x193c2fa47e78996 0x1c4042460b8c16 0xa5415481ac8fdb 0x1fbe0ea807e852b)))) (q (q (q (w 0x2722ddc5bd0b75 0x84c2b342118422 0x1fc63b7864a8b7b 0x6b230ec62b0c39) (w 0xb3c3b447f38426 0x16fc325865d0b16 0xf8c30a86190b8a 0xb3e2248575075e)) (q (w 0x171610c8155097d 0xb7230ac5750b15 0x145c1a94619857a 0xba42a4854306ea) (w 0x15240db85408a2f 0x16b41f685688feb 0x1fde1ff856887db 0x17323fcc5810359))) (q (q (w 0x4a43f345cd8b86 0x1fee05286a28fcf 0xf3c3fec79d0ca1 0x12fc28582ef0b0e) (w 0x153c1e547ff897a 0x170432886110b16 0x153e2f185e70b7e 0x16d62db85b50001)) (q (w 0x155c2df860d0795 0x153c2c5821b0ca2 0x16fe126856a8b6f 0x15aa2e0c4250ad1) (w 0xef43ec45e3848e 0x29c13f85b68c1b 0x16cc31a850c8b6f 0x8e2308c3450bf2)))))) (q (q (q (q (q (w 0x1f660a7817b0fe6 0x159a400c20d044d 0x6b43ec821304de 0x17a2401c17b029e) (w 0x190c0d145c38b86 0x190e0b288008bd3 0x86a402c2470fd5 0x29c2a8854f8a9e)) (q (w 0x68a2dbc5b704fe 0x12c19645d78bae 0x17f62fe8344900f 0x6b2404c28b0359) (w 0x1a94148c2a30522 0x143c25e480b8e2a 0x178432785ca901b 0x193e01282288bc3))) (q (q (w 0x8a2407c01d00d5 0x29c10e48118372 0x17de31f85f69027 0xf323fdc0a70ff5) (w 0x91c400460b8c16 0x205e1238764902b 0x167a40cc51b0979 0x16c4000481b8aa2)) (q (w 0x18fc2e945b18b66 0xb3e23f82ce8b67 0x204a2e9c5090ff1 0x16a23fcc1450292) (w 0xc0c25f481d8af2 0x20860378088903f 0xcfa411c30307bd 0xbe41eb482585f2)))) (q (q (q (w 0x20a6129856e904f 0x2a42a7482b8832 0xedc1f9454f8512 0x9cc1388566905b) (w 0x9ce1c5849e84e3 0x20a417c7df07c5 0x9ac156483183aa 0x202614b880884d7)) (q (w 0xaca419c1690455 0x15aa157c2af034e 0x1f9c26582b384a6 0xcc428e84ba8fcf) (w 0xdec2b483530642 0x16b4284857f0ba6 0x5ec11883ed0b52 0x132c01e82e9029e))) (q (q (w 0x132c2b584cf099a 0x7c01180848663 0x1f4c0c243ed860a 0xfb425f8155043e) (w 0x81c287876104fe 0x15243fa854103be 0x12c3a180a70e36 0xdd41bf86f70e72)) (q (w 0x104420d8321068e 0x15ac1268569080a 0x5dc0bd85e30e0e 0xacc198869b0ea2) (w 0x132c01e82e902da 0x6163f384cf099a 0xace25f83630979 0x153a198c3b707b5))))) (q (q (q (q (w 0xaec2cf437f88a6 0x1ff42c543ed891a 0x2a422987830997 0x106c2b844cd8512) (w 0xc3424683e88a13 0x1d86202856c8a9f 0x15d422984cb0795 0x1f4e22983ca8997)) (q (w 0x15aa3fac4110ad9 0x69c165483589c6 0xc0764837834a 0x193c40a4839800a) (w 0x3a4394464f841a 0xb0c24a85aa9077 0x20fe246875e907b 0x1e563b587950795))) (q (q (w 0x11602580450ce5 0x19ce146829d0359 0x210601d803d0475 0x1802421c1bb0231) (w 0x131a300c5210a46 0x1dc419648458aa6 0x212625a84d2908f 0x19ca425c0310209)) (q (w 0x213617082e30582 0x7c40d686730c31 0x163230cc84d03fa 0x18fc319484f8ffa) (w 0xe5424984ae8c67 0x123c22e84aa90a3 0x734071817e90a7 0x215611b8239029e)))) (q (q (q (w 0x40242bc05d0fa9 0xb8242cc1050036 0x7f40d6485b839a 0xb7417182bd0582) (w 0x217e15e81ac90bb 0x1342430c2c3046d 0x143c2ca48638a3e 0x219e203810490cb)) (q (w 0x23dbc1cf0f6d 0x136c26a45bb8b76 0x132c3af4869896a 0x21ae0f888088997) (w 0x216e160885b046d 0xb8c17082c11011 0x21be18684c890db 0x152a438c2690595))) (q (q (w 0x21d61d2887389de 0x1f0243bc2bb0f0d 0x147c2d447c18592 0x21ee0eb823690f3) (w 0x8343b281d30475 0x21f62be81ad03a7 0x21c63b281d310e1 0x8aa43fc5110a8d)) (q (w 0x12541f948119022 0x182e305832c9103 0x21da441c26d0acd 0x17ba141c28308a6) (w 0x73411e45ef8be2 0x22163e087648be3 0x12341f687e107c9 0x21c411447e18aea))))))) (q (q (q (q (q (q (w 0xb0c3b24871841a 0x22262e985a8910f 0x222e1d284e50679 0x223601880350105) (w 0x8da447c4ed0ad5 0x191431848918072 0x144417b84ba8c63 0x224e0e885d28c8b)) (q (w 0x225614f828f0359 0x1f4a431c30710c5 0x6ac15848978152 0x74440e42b1834a) (w 0x157c2d44899912a 0x227625a84d09137 0x17c616085f105c1 0x20ba3cac3af0f29))) (q (q (w 0x1da2417c65d091a 0xc6c44547858f0a 0x227e2ba83ec9117 0x16b42d585330ba5) (w 0x21b4435885c9143 0x21b62ad84c090d7 0xd43f748a38b26 0x1416282853a8fdf)) (q (w 0xc8a192c2e90649 0xba4190432385d2 0xf0e17583c28643 0x1e22182c2e70609) (w 0x53c0bf453b8806 0x5ae0a6816a82ff 0x1eda3c4c241110d 0x13fc28647b7829a)))) (q (q (q (w 0x14a628085288a1b 0x202a293c5010a4d 0x91c327480b8d7a 0x221e204856e8c9f) (w 0x1f122a7c0d90a9d 0x6a428b47c585ce 0x180628086008a2f 0x68a000c5b90001)) (q (w 0x176c0e541a38baa 0x16e62fc83448397 0xd122eac5ff0689 0x18141b943458c06) (w 0x10be310842e86e7 0x10ba1b9c63f06e5 0x191c2dc442f8c56 0x68e32481a28b73))) (q (q (w 0x22eac63d0ba9 0xd3400a40018c4e 0xbae1758014869b 0x52173c2e70029) (w 0xbb400a42e985d2 0xd261a4801485db 0x521a8c3510029 0x1c7400a45db8dda)) (q (w 0x17fe38f80148bf3 0x52301c7090029 0x1cb400a46058e56 0x189e39080148c43) (w 0x52315c7250029 0x1c8c00a463d8d0e 0x191e37d80148c7f 0x52324c6710029))))) (q (q (q (q (w 0x4c1a940158d4e 0x19c636083528027 0xd4a004c00906a5 0x1b6c338400f801e) (w 0xbb60a982ec86a7 0x17e22edc6b50bb5 0x1b242ff45f98d8a 0x180e35e86028bff)) (q (w 0x1882302c6e30c09 0x1b3431346218dce 0x18ae36a862a8c4f 0x18fa31ec67d0c79) (w 0x1ae4323463f8da2 0x192633586488c8f 0x8f200ac69f0029 0xb5444c466b8fb2))) (q (q (w 0x38c06f860285ab 0x1a1e029888a8ce3 0x1a9e10582090bd1 0x1b0610f821b02b2) (w 0xe9436ac4ef1049 0x3c00987288db7 0xcfa373c75b0012 0x1bb627783a505fa)) (q (w 0x1bee07180df05cd 0x1c2607180df0e51 0x150238ec17709a9 0x8e238fc511073e) (w 0x13ec19e47218f82 0xb1c3db4723874a 0x1dd40cd8199046e 0xb1e0bb852b09ce)))) (q (q (q (w 0xb82392c1b51125 0xb5644a82d5058a 0xb740f781fb10bd 0xb04170472b85c6) (w 0x1cac44a81ef0e5b 0xb5616a82dc8fb3 0x86a42fc88d0475 0x19663dc878d0cb2)) (q (w 0x16642cb81b70f65 0x5bc0b885e8836f 0x17a62bc85aa82df 0x7be0fd81ef0359) (w 0x61e0a38145030d 0x1b7c3ad81ef0ced 0x1ece120880083f7 0x1b9a445c3670b2d))) (q (q (w 0x1e842cb836708be 0x4c30148938af2 0x23244cc009001e 0x20a02cc06d00b2) (w 0x3ac41d48a580de 0x83412082289077 0xa6c14c86b0914f 0x22a614d88a68d63)) (q (w 0x2002455c04b0315 0x1512456c2410536 0xdbc2ce48af8752 0x53401482e69163) (w 0x1c5638a88989167 0xba244cc5310fc5 0x78c2ec48b58026 0x5ec26941e383c2)))))) (q (q (q (q (q (w 0x20ec1f945d98a5e 0x7c415f88889077 0x14b4373488983fa 0xe4c1ce86e6916f) (w 0x22ee2be85949173 0x6b245ec00f1165 0x89a0f8c1fd03e2 0xb8a45fc151029a)) (q (w 0xa6445f48c1840a 0xc6445a469f8d3e 0x7cc04448b58622 0xcf400f8334917f) (w 0x231605c83da9187 0xfda445c88b0f41 0xbaa463c31901d6 0x15d42ce48c9877e))) (q (q (w 0x233629985a89197 0x1312294c5290989 0x8da1b6c36f06da 0x61426948cf82e6) (w 0x16220c2c59b09a2 0x10542b848d184fe 0x234e1c884ae8ae3 0x15b246ac37b0649)) (q (w 0xb0c16a48d7883e 0x22540f8872c85ab 0x40246cc85d051e 0x14ac44448db81ce) (w 0x2376288854a9113 0x41a46fc0e707e5 0x15941fa48e180ae 0x14c17548e381ce)))) (q (q (q (w 0x239e1bd832291cb 0x23a6080802f020d 0x12f2422c8450ec5 0x134a475c51302ca) (w 0x12f23f3c4d10fce 0x12d425d48ed896a 0x76443d48ef89ba 0x23c617c83de90f7)) (q (w 0x22461068891102d 0x2182479c30d07d1 0x226e0bd85371136 0x176a47ac03902fd) (w 0x8e411b808f0072 0x137425a87e68bb7 0x23e6279856a91ef 0xf5a320c641098d))) (q (q (w 0x13cc44348fb876e 0x16ac43d85d2910f 0x209a43dc7c10b5a 0x7340bf48fd881e) (w 0x17ce2f9832e91ff 0x1daa480c3a50a95 0xa8c321490388fa 0x24161d284ae8c87)) (q (w 0x10a6214842d0795 0xf62216c4b50acd 0x1f52483c3d7004e 0x13cc2b447d580b6) (w 0x242e3dd821a9213 0x1342486c3ab0959 0x14ac2d3490f8626 0x1d603a877c8b4f))))) (q (q (q (q (w 0x16b2488c5790ef1 0x86a489c531092e 0x6f40b549158152 0x24661508598922f) (w 0x146c2bc829f0b29 0x98e13187ac9237 0x1eb61f9837b07e9 0x15a248ec2570451)) (q (w 0x10142b4491f89c6 0x248e18284be9243 0x98a492c2210979 0xe4c19f42638842) (w 0xe6c17b8336924f 0x23c606288f0866f 0x1e8e29d87a3001d 0x22ea494c3bb07b1))) (q (q (w 0x174376492b8a1e 0xc6419b87a28ddb 0x1f3218cc05301ca 0x242c1e643378776) (w 0x24b617c83348f47 0x862497c55d0b25 0xefc3cc493184fe 0xe8c038808c8f33)) (q (w 0x24ce12b856a8747 0x23da153c2a70f51 0xe4c2a449358a56 0xe4c277892c926f) (w 0x105c478492d8622 0x23ee17c88fa91e3 0x12ea49cc3bd07e5 0x85411d493b8ac2)))) (q (q (q (w 0x12fc48b84ba927b 0xcfa49fc561122f 0x5dc0cc4941874a 0xcde05983369287) (w 0x223a4a2c48d07c5 0x2526393894784a6 0xf5a4a5c2c30479 0x5dc11d494d88ce)) (q (w 0x2546062822a929f 0x238e018803311c5 0xfb224cc34b0931 0x20a21f6c5750cae) (w 0x255620f895389da 0x20a24abc40d12a5 0x412210c42109e6 0x2262414c41d00ca))) (q (q (w 0x6ec0b54899892e 0x276084809c92b3 0x42612181610fd5 0xfdc1f9831f1191) (w 0x11b4038811287ef 0x58410782268fd7 0x1e960f487a49193 0x5aa4adc4110ad1)) (q (w 0x12ec0dc895d8052 0x164c2ad84bd12bf 0x1c724b0c50f0f52 0x2ac2dd4963896a) (w 0x4c31e49658142 0x1a5634a8009001e 0x164c0e082690359 0x1a9c10d49678b2e)))))))) (q (q (q (q (q (q (q (w 0x15d414487ca8d4f 0x258e27089628f97 0xab60d281ab0559 0x24c60a281491261) (w 0x233a4b4c247111d 0x13d42b5496b8582 0x51c18684c692db 0x91c46b496f8296)) (q (w 0x25c607383f491af 0x22aa4b9c9690db9 0x1eaa455c145028e 0x25407647ab81d6) (w 0x5ec424497582ea 0x21a618b88689093 0xf924bbc3ab0115 0x103c412479f8f3e))) (q (q (w 0x22ba412c3af0d8e 0x412457c1df0a3e 0x59440c497991c6 0x25f61b1830492f7) (w 0x25fe2ba847f0b39 0x23224c0c4490f05 0x1f32464c2550516 0xb0c3e34983882e)) (q (w 0x134c1be83208f8f 0x38c02880fc930b 0x1b7420c856c930f 0x1b1c49886bb0496) (w 0x26264b986b70f72 0x1a7436c81430c31 0x1ee40a2821d0146 0x50e0a489730d6e)))) (q (q (q (w 0x8764b989310d6d 0x1ee410e81430d75 0x1b720a1c9890cf6 0x1aec0a1869d849a) (w 0x24da0a1c7b9043a 0x24d4369421d8a62 0x105436786c309b2 0x1b6626b856912b6)) (q (w 0x1b0c49ac4151211 0x1b3a36cc6d91156 0x13e441288af12fe 0x1b0c01f86690752) (w 0x61c455818b03ca 0x196c2e88145028e 0x52c0a485590dba 0x15d42c4850b0bbe))) (q (q (w 0x9fc49885c30caa 0x209a0a2c9730d6e 0x22c41954147882a 0x16e417783090912) (w 0x1434369863511de 0x51c361804b09b2 0x142c36b86bf0342 0x10ac1ac83ad028a)) (q (w 0x18542ac85890882 0x52436c86e50aea 0x196c2fa85d10296 0x170c32a85df04fe) (w 0x1adc0a186dd1262 0x94435986c712e6 0x51634e86bb0dba 0x51433d82530db9))))) (q (q (q (q (w 0x25bc41a86d2828b 0x50c31785710d86 0x50e36386dd028a 0x135c36e81450ad5) (w 0x14ac0c241438286 0x51e1098236828b 0x15ba0c2c9470db9 0x9442b5418784a2)) (q (w 0x5120d0c4f50317 0x135c26c86d3096a 0x16cc0d086b31156 0x25cc35b87f90bca) (w 0x177c3fc41e58cf6 0x15a2195c9730d6e 0x112436783598836 0x1fe42f387c30796))) (q (q (w 0x1b940f286c309e6 0x52419585590aea 0x1adc05383af0296 0x50c0c2867b12e6) (w 0x10743d341438dba 0xf2c2208778830b 0x179c2ac87c30ae6 0x19ec05387f90bbe)) (q (w 0x52c0a4856b04a6 0x1b740a186e1075e 0x1b7427689730d6e 0x52623785968287) (w 0x52e0a1895b0d8d 0x19ea0f2c3d311dd 0x1b1c415832b8282 0x1aec0a586cf0286)))) (q (q (q (w 0x22520a1c4ed0b7e 0x19407f414b8a66 0x15661bb84b08857 0x12c20a1c1430db9) (w 0xf2a2d9c3a5081e 0x138c0a245d18f76 0x103419586ce828b 0x50e0a186cb080a)) (q (w 0x50c195c4ed0ad1 0x50c12686ba8287 0x1e620a1c4ed0ad6 0xa418244e381c2) (w 0x18d61d584ae8bcb 0x1b72334c24b0201 0x252434241438286 0x1a1612388908cf7))) (q (q (w 0xcda34ec3fd11f5 0x102c2714337882e 0x1ace20786da89c7 0x1bb2343c41d0d0d) (w 0xff449646b7883a 0x1aee127898687fb 0x222a35fc45f0ef5 0x102c18c46c38af2)) (q (w 0x1b1e120886a8633 0x2582365c2c91135 0x11bc15346cf89da 0x1b4e00988bc854f) (w 0x1b5e02287e90d11 0xf2c36cc7bb043d 0x164c2ca844104ee 0x1b7623786a48db7)))))) (q (q (q (q (q (w 0x15b2370c3630b31 0xd842f246e5848e 0xe9421346ed897a 0x19c23ccc4ab095a) (w 0x1ff43e946718182 0x1e9e2a885570b16 0x12c23ddc30d0989 0x1fa61d2840f08d2)) (q (w 0x34e005800301a5 0x23823fcc30d07cd 0x104c08347fd8182 0x48c0968666904b) (w 0x15662ac84aa904f 0x1dda435c49507f1 0x15841ee4777841a 0x18060a186009117))) (q (q (w 0x5ba360c1430d81 0x50c2d8416f8286 0x16ee0a185ba8b63 0x22dac1430b69) (w 0x50c2eb40018286 0x68e0a181a28baf 0x1a9a0f1c14303c5 0x50c4b246a78286)) (q (w 0x1a5c20087468287 0xffc20c868c9123 0x5d40cd48919122 0x226e39484f100a2) (w 0x22ae05780bb0e51 0x134a0c3c4fd030d 0x22be25a817709c2 0x15f411d81730359)))) (q (q (q (w 0x6cc2a248b18abe 0x3c31f48bd837a 0x1d2e3a580130012 0x1a521a2c5bb0689) (w 0x3a41f945bb892e 0xd8437048e1877e 0x52e0a5881c8dc3 0xdfa47dc4070961)) (q (w 0x462496c4cd0aa2 0x74a498c1c30382 0x39c4164937848a 0x6940d582aa905b) (w 0x200612188008357 0x8f439081730fe5 0x30412288328fe7 0x16be3e085ae9293))) (q (q (w 0xd1248ac27d1229 0x3641f2496185e2 0xcc1904965891a 0x414047810692df) (w 0x261e18284c292e7 0x3c24c4c0a701e1 0x9343b0498b8b9a 0x8dc47a82388ec3)) (q (w 0x2096061882491eb 0xc124c6c0c3020d 0x257425d498f804e 0x140c0d48991897a) (w 0x2ec07e41a98a0e 0x141e01c884a8a07 0x40a425c24b11b5 0x241a46dc0e10166))))) (q (q (q (q (w 0x5ba4c9c467076e 0x16da4cac2090416 0xc3442249978892 0x26662338778908b) (w 0x21163b7862d1089 0x15ac2f182510351 0x266e3b787f88353 0x1eea4cec155043d)) (q (w 0x1f7c31887630aa6 0x154e23f897f0cba 0x127a0d4c4ed0351 0x2fc080499f88fe) (w 0x268e012816a9343 0x16720d4c1a90eb5 0x5bc263459d8c02 0x1d6e01d83208c03))) (q (q (w 0xf7a4d2c09f0211 0x32441149a7803e 0x26a61d585469047 0x1f5a281c05b0a05) (w 0x2ac2da49ab89de 0x17543118456935b 0xd0e1a184568bab 0x22a4456802501a1)) (q (w 0x3c009864688af 0x143c43946238012 0x2f412287bc90e7 0x26c6122823a935f) (w 0x26ce38289110e0d 0xd1617983090689 0x8e24dac24b1295 0x21f24dbc24b0586)))) (q (q (q (w 0x5f426a487d8352 0xb040a781ac9373 0x6a411c823b057a 0x26ee10689b08473) (w 0x9ee0ab827b043d 0x10741d284ef0669 0x114422285fc937b 0x143c27784c2937f)) (q (w 0x1b7636e87109383 0xade15b82b90bad 0x228a1a0c3410685 0x143c3d48277133a) (w 0xbc418783448687 0x175e20e8904868b 0x17a2482c02112b1 0x3741f349598586))) (q (q (w 0x5440a7823687cf 0x55c142821e933b 0x270e29585a8850b 0xcb24e2c2c30b55) (w 0xf9a4e3c30f0082 0x2264311430f861e 0x1c1c4d9845b08d6 0x12ea1f3c1a90e02)) (q (w 0x136c25d46238ab6 0x6a415f49b3896a 0x6b60d481ac857f 0x19aa3e2c1a90f89) (w 0x6a4401466b8352 0xa560d482949007 0x2022148c1a90521 0x6a433948098352))))))) (q (q (q (q (q (q (w 0x21360d4884c8ce7 0x1eda363c1a90d8d 0x6a43e047b78352 0x21760d4885c8f83) (w 0xa4a44ac1a91129 0x6a444242938352 0x1c860d48720910b 0x22163c1a9058d)) (q (w 0x6a439540098352 0x6de0d481b68e57 0x3a0f7c1a903dd 0x6a4009400f8352) (w 0x7c60d481f08027 0x2362444c1a91111 0x6a416a48d98352 0x18660d4861885ab))) (q (q (w 0x21ea45ac1a91169 0x6a418c487b8352 0x1f660d487d88633 0x1e924b3c1a912cd) (w 0x6a436947a58352 0x16be0d485ae8da7 0x1fca0a5c1a90295 0x6a445847f38352)) (q (w 0x191e00486468353 0x22c603284fb1281 0x191a4e4c1731011 0x12f2323c013001e) (w 0x144c26149cb8a26 0x1e924e6c4f102ba 0xb8e17182dd057a 0xa3c44a87a50e59)))) (q (q (q (w 0x25d411b428f85c6 0x1fcc0d6821304ea 0x10ae20e842a8e5b 0x25d634780a70e01) (w 0x1c8e20e80650e45 0x8ae0a8814d0455 0x1a02458c41d1161 0x273e3fd86790152)) (q (w 0x20024e8c2950f25 0x1f0446749d382c2 0x1af410682a31016 0x1f0414887ae9017) (w 0x5d44d847af8592 0x19420e81029363 0x16ac16489d08207 0x38c3d849d18af2))) (q (q (w 0x7b40fc81ac8f63 0x275614c89d283db 0x1cb24ebc0d50f29 0xb0c16d81e903ea) (w 0x1cb63e087f283eb 0x1a623f9c1b90b31 0x31c31e49d981b2 0x26c24edc679016a)) (q (w 0x13ec2a449dd841a 0xbc0ca49df874a 0x278e15e81ac93c3 0x1c724f2c20d129d) (w 0x1b8a38ec94f0ac6 0x278a371c14d115a 0xbcc4b049e38582 0xa4c0e7819492c3))))) (q (q (q (q (w 0x27a61ca84ac93cf 0x28405585b5137d 0xf8a4f5c3cd0792 0x1c72423c30d108e) (w 0x143c311471d89ce 0x2742311c77909e2 0x7a433949d188de 0x213a0f4c2e3109a)) (q (w 0xb8e44b84530512 0x53435c88050dbd 0x26164c284d4909f 0x13f627e841b0add) (w 0x15be35780a50d2d 0x8dc0b982910eed 0x27b6106875f0f5e 0x8dc0ca81b50f81))) (q (q (w 0x27c606a87e093df 0x26944f9c1a10e05 0x27d63848884934b 0xad430e86610b3d) (w 0x15d406a82370ed6 0xa4438c887102e6 0x8a42cd87bd0532 0x8e4438459f841a)) (q (w 0x1c6a3dec20d1022 0x202e08782991016 0x1a5a4b5c96b1011 0x42405e89f7824e) (w 0x274c11289e693f3 0x1ec40ba82830eba 0x304058872900a2 0x4cc34b42838dbe)))) (q (q (q (w 0x1abc08482830f63 0x190c3e0428393f2 0x31c3948175046e 0x1b7c10689ed016a) (w 0x1ca2141c2830ebe 0x30405887091362 0x3424d8c20d0212 0x1ec24f3c08f1072)) (q (w 0xa0e14186af1362 0x8dc0e789e101d9 0x894106829102e6 0x3b61f089d3016a) (w 0xa0a112c0f30ad9 0x38c06842838342 0x3423d8c08f0006 0x56c4f140d1844a))) (q (q (w 0x26c64ea8716844b 0x8a4405848d0b3d 0x3b22cfc20d109e 0x1a7c35e40ed817a) (w 0x205411286029017 0x74c11d829102ea 0x31c40580ed102e 0x43c4d8859f016a)) (q (w 0x1d7a05ac283041a 0x162c0b9857510c2 0x1b7c10682771012 0x1f0c3298777018f) (w 0x22a43ae84530fa6 0x194c06389d281db 0x1d7422987d30f86 0x1ec439480c108ae)))))) (q (q (q (q (q (w 0x1abc07683c5011e 0x1efa063c3af0e2e 0x3b614b880913c6 0x3b4400815b0471) (w 0x83436f8717018e 0x42433889e6818f 0x233a076c3e1078a 0x2474408880913c6)) (q (w 0x8344b54109841a 0x89432780d0844b 0xf140768109011e 0x34411540ed818e) (w 0xf140768011000e 0x4a438840d1818e 0x1c2c13184fd0d06 0x162c2a684c7061a))) (q (q (w 0x18243e1862d0ca6 0xa4c38c84530fa6 0x1c4c4e983af04ee 0x5b40e989e50d4a) (w 0x834063823b029e 0x8e40ad881481db 0x8ec0a780ed044a 0xa0c05a80c701a2)) (q (w 0x2d64f989a5041a 0x227a063c96f0335 0x13ac0c540d1905e 0x944121870281db) (w 0x134a05ac0b50213 0x1174373418b8a5e 0xe5c1d086e683a7 0x98e1d584b0844b)))) (q (q (q (w 0x12f2141c0510e51 0x6b214bc50f09e2 0xd8418244578a36 0x12fc4be84bc89d7) (w 0x2f4148822e89fb 0x167e4c5861e8a9b 0x12fc25e802712f9 0x19c60ec89668c07)) (q (w 0x130a0e9c46d03a5 0x1b9a3bbc51105ee 0x31a3e9c491092e 0x84c3ba837d03da) (w 0x31e0bb894f0e3a 0x1943ea87090209 0x7b639a849d0e66 0xcec19f83750649))) (q (q (w 0xe6e1cd86e68e3b 0x58c17e89430e39 0x13dc127870901c6 0x27c215477580ca) (w 0x18543f8876a8857 0x210417447d588fe 0x200610a87288fe3 0x27aa405c2491295)) (q (w 0x1f7c1f18309068a 0x196c32e84450f1a 0x123443b80db01ba 0x1cd4184c7e1113e) (w 0xebc12789f11052 0x2d43ae827f0e4e 0x174c43c43458e9a 0x5cc11a81f90992))))) (q (q (q (q (w 0x58c0cc819d02da 0x1fe430d863309e2 0xebc1638753061a 0x16c12780d50dbe) (w 0x1dd439a44c98e12 0x1d7c1f084c90f22 0x132638b8697068a 0x140c07e80af1135)) (q (w 0x1cb40fc81210d5e 0xc123bac24f0dbe 0x27342a58817873e 0x85411d818f0a26) (w 0x1dd402d80510e52 0x1b7c39683c503f2 0xd143af8327049e 0xc923bac74d0e2e))) (q (q (w 0x13ec39182c7043a 0x34c032824f03f2 0x1dd439a81ed0206 0xf1412784c90e5a) (w 0x2d436f821707c2 0x1a5c1a2875f0e9a 0x144c2a340d38e2e 0x34a0f6c5310207)) (q (w 0x1c5c0938717025e 0x13340f486ae81a7 0x6043cd86df0aea 0x1f1c3af42c7859a) (w 0xb340c0879b058e 0xb1e069875d016a 0x19da1a2c39f0961 0x12c41d584c9824a)))) (q (q (q (w 0x36424687950882 0xc9c21380a70ebe 0x13361e280ef07c2 0x1f1a298c11f0d5d) (w 0x1d32266c4cd0492 0x2d4266872d8252 0xad412482e0899b 0x1dac30e86610b46)) (q (w 0x1d7c2ba80d9091a 0x169416f47758402 0x1b7c0e986730f32 0xf841e285310a66) (w 0x1dd410e820101de 0x13ec10089df0a3e 0x1d7426687350e5a 0x7a2069c2c701a6))) (q (q (w 0x684069421d8492 0x140c400894e81a7 0xc1c1778260858f 0x133609186ae84c3) (w 0x140e22d846b0dcd 0xfc16388470ea5 0xb1e12786bb01fa 0x27442d2c1210d5d)) (q (w 0x34c41f847d0dbe 0x156c14b46bb8e9a 0x1abc23782978ef2 0xa5a3bac74d0152) (w 0x58c3ba87950882 0x188a3bac6970e12 0x11bc163879985de 0x2a421586af0e6a))))))))) (q (q (q (q (q (q (q (q (w 0x1e62163c3af013e 0x1e54215c3cd0882 0x1dac30b878d058e 0x1a5c3a68775075e) (w 0xa5c0ae81a8858f 0x1cd20d4c50f0b26 0x1c8c3a983e3061a 0x18241be852d0ede)) (q (w 0x2a41ca83cb0a82 0x116c23586af0dce 0x143c0d4844108de 0x35436f83af09e2) (w 0x1d3434b824f058e 0x2a42e88914858f 0x1746220846f0d5e 0x34c05a86bb058d))) (q (q (w 0x1c5c3cd828e858f 0x1b7c0698181058e 0x1b7c14742c7825e 0x60416387170f36) (w 0xa3a163c12701a6 0x1c5c36f828f8492 0x7d2069c0d3058e 0x5220fac2490af2)) (q (w 0xdd425642c78542 0x93444746bb86f6 0x1dd44a386828eeb 0x16a41c085e88f33) (w 0x25a437c479b8af2 0x15ac27984248f8f 0x1274279c24d0ada 0x1e6407783e1078a)))) (q (q (q (w 0x1dae2cf876a9003 0x1f621acc4e906b1 0x11602580450d8a 0x1fe2274c41b1211) (w 0x93447c459f8b3e 0x20a6246876a8d8b 0xb944b0482f81b2 0x20fe022882e85cb)) (q (w 0x1b1612680a70d8a 0x19b43778047105d 0x1ad437887d90836 0x29c126856d0d8a) (w 0x19b6025882e808f 0x21342af885b036d 0x1a8c150814908de 0x27c05288a9109e))) (q (q (w 0x106c41f4149849a 0x5260a4824d0ada 0x193c2ed816513c5 0xa6c10688a9115a) (w 0x52412686e90d6a 0xf14400804709e6 0x1e6407781a107c2 0x5260948798808f)) (q (w 0x15e4383829b1239 0xa6c3fd41b78abe 0x1e6c32344f38542 0x1ae43fd82bf08c6) (w 0x12e411744638e0e 0x146c23182571266 0x6dc2cb859506ce 0x167a0dbc4f3013e))))) (q (q (q (q (w 0x1143ab825781b2 0x15ac28484dd0e72 0x1d2a022c751049a 0x15b4218879b0942) (w 0x1e4c12689590586 0x267416a44638d86 0x29c022824d0586 0x20040238799075e)) (q (w 0xa6c35c82d48943 0x9340db804508c6 0x20040238799075e 0x47c35040458942) (w 0x1bdc3788579058e 0x6840238801008a 0x106c38540458f32 0x3c41cb804b095e))) (q (q (w 0x184c09885cd0cde 0x1b7422d83cb0e2a 0x11e388844108d6 0x1c44274866d0e15) (w 0x29c0d086eb0292 0x1daa0dbc0450f32 0x1bac274870b0096 0x1c440d08799014e)) (q (w 0x19c2163c0450292 0x11f42f487e3008e 0x1af437583af058e 0x5240d08799014e) (w 0x1140db871b0af2 0x1143e3879901b2 0x11e2f080f0808b 0x1e4c1b384310dcd)))) (q (q (q (w 0x1e6c29b88950f42 0x246c15f85e9103a 0x1b7c46c41498dbe 0x1a5c15fc24b036f) (w 0xd9e0298728858f 0xbf617e8169097d 0xbdc36983930a95 0x12f425d857b03e2)) (q (w 0x143c432892b0ab6 0x13bc39a86df072f 0xb1a231c0450e6a 0xa8429842c7808a) (w 0xe5e27783968943 0xb1a25cc3a510e5 0x118e02284630942 0x11438180a70cda))) (q (q (w 0xa3c37944a1858e 0x128602286df0942 0xa6c0b289e305b9 0x22b412086df0537) (w 0x1d4a250c0450942 0xebc025814904ae 0x52a0a4c703014e 0x52437981f50586)) (q (w 0x52636f80ef07c2 0x52436f824105a9 0x118c16380450ebe 0x11438b41498942) (w 0x1741b340458292 0x52e296890e8293 0xccc0fac1b30a95 0x23bc12bc991097a)))))) (q (q (q (q (q (w 0x1e42163c4ed096a 0xb1c37642d5824e 0x13b425a88ef0ad2 0xcce0978044858f) (w 0x95e27682570975 0x13b42b4833305a9 0x4ec35742d5808a 0x26440fa84bc86cf)) (q (w 0x244444c850283eb 0x26440d984bc88c7 0x99439986348943 0xaac103826911ea) (w 0x141423781b50702 0x158c25a877910ca 0x74423184a10ab6 0x1d3425c83a50a82))) (q (q (w 0xccc39a84ef0a1e 0x74616a8045059a 0x15ac2b482530849 0x82c104860084cb) (w 0x1b5c19642d58aaa 0x13ce2ec81ac8973 0x1792284c55b0afa 0x156c25d84bd0dc2)) (q (w 0x14de276850f10ca 0x7c00483850109 0x55426183050046 0x152c36d81b5040e) (w 0x12944e781ab0a82 0x94c235845b08de 0xb341d783e104ca 0x15ac2b4850f008a)))) (q (q (q (w 0xf1429b859109da 0x81e19381ab8d9e 0x12c1f389cf105d 0x94c3e8849d08de) (w 0x16141f083c504ca 0x1b3c103856b064e 0x1ba2103c1d109da 0x74419382070356)) (q (w 0x81e199874c8357 0x148c3dd42658356 0x136c4e387530d82 0x130425e82ef09ae) (w 0x17dc142821f02aa 0x182430785c30c5a 0x2a413e83cb0c26 0x11bc3af85550d5e))) (q (q (w 0x1e842ad84410ba2 0x1d641d788650f52 0x9f628780450e4e 0x1e0c21484890ba9) (w 0x179c3b787c307c6 0xbbc17883430bbe 0xa1624e8585075e 0x1042e1827b0d81)) (q (w 0xa141e6860b0c26 0x1df2020c045075e 0x228c0b580050042 0x11bc3bc857b0a1e) (w 0xcce1868944850b 0x181c3128341071d 0xca40a1804906aa 0x17dc1e489c7065a))))) (q (q (q (q (w 0xccc30b861b0f1a 0x10404f828505de 0x135c26d8753061a 0x71c3af855b1322) (w 0xaa414a89110ef2 0x16141d7810f08de 0x143c36f87270eb2 0x99413e8277093a)) (q (w 0x7440d587030de6 0x50e26d88ec8083 0x1d4c26c830d0c01 0x55c0ac862d0286) (w 0x82436d860902aa 0x16441e585550416 0x1d641d784410ba2 0x9f428780450e4e))) (q (q (w 0x182c021816e838f 0x15541058209098e 0x19643d1830d0c5e 0x12f4177875309ae) (w 0x6bc0dc88a30286 0x1de42ad857d0556 0x1d6416683af038e 0x9dc28780450e4e)) (q (w 0x1c0c35780a904fa 0x6ac37982650082 0x15f422b404183a2 0x146423b85928087) (w 0x165c021859882df 0x1fcc40c4043852a 0x10f408641ab8a36 0x26c21f83c2838f)))) (q (q (q (w 0x1ee440d821a8137 0xb442f585ed0cae 0x26c13a41d18576 0x20b2132c2130b7a) (w 0x8344a4427d8802 0xa561fd8992850b 0x236a154c4ef0eed 0x13940a542ab8802)) (q (w 0x7a612581e88297 0x1eba199c4530f4d 0x139c06343418486 0xd0e4b48040818f) (w 0x15221aac1270089 0xd0a1c7c3930a6a 0xd5434b43e78342 0x157c11f435587ce))) (q (q (w 0x1c8c13088b08853 0x4bc3a64261875e 0x81e1f38206887b 0x258c063837d0eb5) (w 0x10ac1e540c7915e 0x1d4c3b186170f1a 0xf841308735018e 0x93c24686df075e)) (q (w 0xf9c3af804106aa 0x118c1034261840e 0x21f2130c3e704c2 0x834432822702ca) (w 0x89c49b8292844f 0xd5412282850e12 0xf9c13082278dbe 0xd56455810084c3))))))) (q (q (q (q (q (q (w 0x1682215c24b11b1 0x91c47c443f90c6 0x109437244578082 0xf141f084570082) (w 0x50434b4457928e 0x26bc1b34463808a 0x1d342318041008a 0x20444fa436788ae)) (q (w 0x1b7c122820d050a 0x118e02b80fe88af 0xd0c1b382a70b49 0x93c020c0450082) (w 0xf9c13080a70d2e 0xa5c0148708808b 0x11bc36f81a90c46 0x81c05486af008a))) (q (q (w 0x98405386970082 0x89c1f3870307ce 0xd6c182404187ce 0x12d44af8142808b) (w 0x123421f83e28353 0x12442dd42078576 0x4c00482ec844f 0x10542b44261801e)) (q (w 0x1cfc1ac873c852f 0x247c2878256854f 0x7942124257896a 0x79648f850f0d9e) (w 0xd0e1f0849d04ae 0xa5e26e8297054d 0x1b3c0f2895b058d 0xd0c14b84dd0a1e)))) (q (q (q (w 0x1ed20f2c04107c2 0x1e6a14bc0b70776 0x9343fa42a78586 0xd0e23a8918858f) (w 0x22da1acc52f0a91 0x12842a186bf05fe 0x12d426d850f0976 0x7960f280410e7e)) (q (w 0xc0c40f802507bd 0xf8e23385b286cf 0x4621f3c1ef0111 0x1f5a21fc06d0192) (w 0x1b9a235c4b509be 0x1c5a238c45f08e2 0x11de0f280ed024e 0x31a244c0ed0e59))) (q (q (w 0x3b436f824907c6 0xf84076873f0912 0x31e0f284770082 0x86a076c213047d) (w 0x68434b42098412 0xb9a063c1e5018e 0xbfc1a9800f0026 0xed41f241e58606)) (q (w 0x171c05643e3890a 0x1df2056c67b0b62 0x16c14143e58046 0xbac173894c8507) (w 0x3c004801306a6 0x12c42ac86bf073e 0x19aa23bc41308ce 0xac360448993c6))))) (q (q (q (q (w 0x13bc49d87cc8057 0xf5a250c50f05f2 0x6a222fc45f0772 0x139e28781a989b6) (w 0x146e100825505b5 0x3c17580cf07b9 0x7941a980130012 0xf4c25d452f8a32)) (q (w 0xf4c3bd81e48a6b 0x143c47b88ef0a5a 0xe042a343d3923e 0xf722a0c39513d2) (w 0x169a2a1c4c11346 0x10644a945498922 0x1b3c2ad89248af3 0x143c3bc888f0f52))) (q (q (w 0x13b44ad457d89da 0x14bc497894c8b23 0xbaa297c46703ca 0x5bc007859586a6) (w 0x253414b88230aba 0x5be23381e50a5e 0xb820f9c1f30359 0x5f411b42978496)) (q (w 0x13dc17c83388a5f 0x167e18688068673 0xcd22d0c0c3127d 0x222d3c33f0066) (w 0x6522d8c393073a 0x57c2a681eb1062 0x964030800700da 0x134428b81ac83d7)))) (q (q (q (w 0x156c2bf85810bb2 0xb0c29588890b52 0xfae1f5856484b3 0x227228bc64d11a1) (w 0x137426845658a5a 0x16a60f283d68b03 0x22f22d9c7dd0795 0x6941a3839d0a0a)) (q (w 0x26fc22380ac8b77 0x2b633d85b50bfa 0x16861ef85a107ad 0x171e054890b112d) (w 0x116e2bd845b0ef1 0x159a2bdc2490f7d 0x19ba0a8c15102a6 0x8fa2e8c127024a))) (q (q (w 0x10437f45d5807a 0x12444e245db8dfa 0x10436488d88bc3 0x17943fa81b68bcb) (w 0x1cfc12685e4836f 0x1cfc12681b68bcb 0x22b4120829a836f 0x6de4cc81b68537)) (q (w 0x150c16b854103c9 0xa7c44a858f10b6 0x157c2ad828f08b6 0x1ea42ae84670536) (w 0x6de0db85e508ce 0x6dc36482c70dbd 0x1614371829a836f 0xa6e18883f0851f)))))) (q (q (q (q (q (w 0x6dc39d87610e7d 0x20ec249816e853f 0x1d1c1db83fb052a 0xa3c14f845b058e) (w 0x1b3446c416f836e 0x6de0b7824d0082 0x7be16b88bb03dd 0x5bc02081b70e8d)) (q (w 0x124c201829a82df 0x5bc3b084c8836f 0x10a40eb8546851f 0x7bc2c9889505a6) (w 0xfbc37385190b32 0x89425684b10926 0x1b7c14787d908b6 0x14c20f7c16f0ec2))) (q (q (w 0x5bc3b081ef08de 0x238446182ea83df 0xe4418881b7118e 0x1a5a0dbc4930806) (w 0x5be0b7876103de 0x7be201849311a5 0x5be0b78955057d 0x89607580e905cd)) (q (w 0x73c10987a50595 0x16020e7c23d0476 0x92c30c428f896a 0xa6e26e84be852b) (w 0x1d8a14fc67305b9 0x135215fc3b5090a 0x245a163c14f02a6 0x20ac18242cb89da)))) (q (q (q (w 0x12f41b180070842 0x54c0a684ed097e 0x50a169c67d0dbe 0x261216bc14d0a1e) (w 0xe460a9814f001a 0x39c13e88e707e9 0xca213ec401076e 0x26b2185c36d0616)) (q (w 0x5344d543ef8142 0xc8c1fc43f182a6 0x54c0a682b28803 0xace23483de82a7) (w 0xc141b2835b0119 0x123c22c84aa8853 0x119e35d832088b7 0xd4e232845906a5))) (q (q (w 0xb72237c04b1311 0x12162d682e10e4a 0x24c426081b91085 0xace20982b28a33) (w 0x90e12181750329 0x21822a0c0c307b5 0x83412087890072 0x150e07189dc8073)) (q (w 0x15922a3c2890b8d 0xbe449f4581863a 0x2341bc80828b0b 0x163e28884ba86f3) (w 0x6b22c2c5850f99 0x7922ccc2390426 0xfdc1fa843106f6 0x11941a243f7876e))))) (q (q (q (q (w 0x23c04a8110868b 0x46421b810c8b8f 0x10de1dd88c4821b 0x9ae089826b0231) (w 0x24e22f2c24b12f1 0x12d414d45e7891e 0xbee17d85408537 0xaca2a0c46107b1)) (q (w 0x155c17142b3817e 0xe5c29b45e98aa2 0x9404882e8872f 0x17b63b6816a8bd7) (w 0x11e2300c4ed1241 0x22303c347069e 0x1d2188c8b50622 0x1fa03ac34b08da))) (q (q (w 0x4d4351460b83b6 0x106423a86810c1f 0xf842ed832b0afa 0x106644782510e0a) (w 0x1bfa311c003019d 0x183c340841912ae 0xa8435c83968c1f 0xd0a150c7050c1e)) (q (w 0x11d41eb87f7096e 0x1c1415083ff076e 0xa8630784190dfe 0x10340a0c1410d01) (w 0xa8437c84190dfe 0x16442ed42a18656 0x180415087010e0a 0xb7a150c2a10e02)))) (q (q (q (w 0x26c13843438ce6 0xe5e12687028137 0xe5e1cb888f0e05 0xa3c269803d08cd) (w 0xf627484dd096a 0xa3e277839d11b9 0x159a076c2bd01d9 0x23c04883f30876)) (q (w 0xfdc04b85668123 0x2441ec83db086a 0x26ca048c4b5076e 0xaf60f280978a22) (w 0x96a048c0050121 0xe14305425b8302 0x17602e88e487e7 0xb7a1fbc3470931))) (q (q (w 0x136c2c042df840a 0x120c1c4849e8833 0x5760ae81948713 0x8ea0cac31f07e9) (w 0xce221dc21501d2 0x26a219cc055062a 0x30c4d34475840a 0x126600586228907)) (q (w 0x1d225bc89107b1 0xc122c0c0050176 0x17fa1b2c02306ca 0x26e22edc0e301be) (w 0x12d4475431b8636 0x8cc10844df89be 0x13f2108c20d0452 0x137e25a816509be)))))))) (q (q (q (q (q (q (q (w 0x5ec42481d9047d 0x4c322832083b3 0x12d426a837d09fb 0x182e1e083bf0016) (w 0x83413482310451 0x52e0a5801284d3 0x12fc25e8363060a 0x12d413287650442)) (q (w 0xefc1dd855d000a 0x134a04cc3c10132 0x24c04c82690c16 0x3a427e4093896a) (w 0x1354269823f06fa 0x159c13785830016 0x26625a820d0126 0x12fc25e83630295))) (q (q (w 0x23c3b282230c06 0x9bc04c82110172 0x159c138826d0b06 0x24e10684b50126) (w 0x12d40bd88eb0359 0x272a04cc0930022 0x76411d81ad0446 0x24c008820d011e)) (q (w 0x8b2047c4b50132 0x2e60b284bd0382 0x1d343af82cf0e8d 0x1d120a5c73f0e2e) (w 0x62c0d64211913e 0x24c04c808f0172 0x23e10684b50022 0x5a417e86031065)))) (q (q (q (w 0x6b41e188828127 0x180c289834f045a 0x5a417e84bd0642 0x52c3ae40998006) (w 0x165c27584ba8297 0x764149850f0a12 0xc6c0be84d50076 0x62e25a897b041a)) (q (w 0x62c2ff80410c4d 0xa4c1164221811e 0xbf441c860303b2 0x83425a822102d2) (w 0xb9c25d4221848a 0x884049818b0a1e 0x23c10684b505ae 0x1a3a0a5c14b0317))) (q (q (w 0x1d1c06c8683025e 0x20dc4014221848a 0x884049876505d6 0xb1c047820d01aa) (w 0x52c18384d502fa 0x17443414221896a 0xeb43ae875f0fc2 0x14f413680870ace)) (q (w 0x8b43a381ad0a7e 0x180c00f80230172 0x5a417e84bf097a 0xfcc1108729050a) (w 0x1344163817b02fa 0x12d40a5830709aa 0x7e0c5808f041a 0x137c30289e30a5d))))) (q (q (q (q (w 0x904049808f0dc6 0x275a011c4b5041a 0x27c401848d0892 0xbac310863f02ca) (w 0x1ecc45385ff0c4e 0x176426a880902fa 0x904049808f0fe2 0x62c01184b5041a)) (q (w 0x1a7c09186d08047 0x7e00f82410046 0x53c0be809905d1 0x12d426984d11092) (w 0x14ac011c08f041a 0x180c18d82e6810f 0x59405c84bf004e 0x266047820d096a))) (q (q (w 0xc1425d853d094d 0xf0c21c84330696 0x109c00f826f0ace 0xec1238245047e) (w 0xc6c0be84d51082 0x8c047820d096a 0x52e2f187288173 0x21c0d6808f0172)) (q (w 0x10cc25340b98132 0x14f42b380090872 0x7c213826d0a5a 0x180c1238301045a) (w 0xbf404984bf097a 0x21c05c828502d2 0x8c10684b5035a 0xbf4190401f8132)))) (q (q (q (w 0x76426a803b05d2 0x12d400f817b0a72 0x7e011808f041a 0x7c011c5e30dbd) (w 0x21e1f88390803f 0xee40f2858f001d 0xec11f826f0ace 0x6b410684cf0642)) (q (w 0x21c25a85d911d6 0x1ca2049c52d003e 0xb9a05cc17d02d2 0x2e20b2c4bf103e) (w 0x13540be81650bc6 0x21c25a808f0126 0x5a40b24093803e 0x134c268817d05d2))) (q (q (w 0x7c043808f096a 0xc6c17e814a803f 0x23c25a801f0126 0x21e0b4814a803f) (w 0x8c25a808f02ca 0x24e18f89b88047 0xb9c180852d0011 0x2e404384be8173)) (q (w 0x5ec04c81ad0c1a 0x83426a84d1058e 0x7c0498023011e 0x18342794087896a) (w 0x5a425f83010012 0x23c106809905d2 0xc7425a80930046 0x248a047c01f010e)))))) (q (q (q (q (q (w 0x23c003814d02a6 0x24c0118087062e 0x7e26d84b5003e 0x834408872110e1) (w 0xdfc05483328047 0x23e0f284ba810f 0x26639f80410e8d 0xf6c1eb84610931)) (q (w 0x84c3db40b98772 0x253c19183f48297 0x6c42c441658f56 0x232a0b4c28105a2) (w 0xf320bdc7690392 0x1194373417d8db2 0x5342f5418b88b2 0x726160857a829b))) (q (q (w 0x15920ecc57f0bc1 0x1403a41e589b6 0x88626c859e80eb 0x21a111c0e30bc9) (w 0x8ac01140878512 0x73e3e481ce8047 0x462013c02707c9 0x8ae482826b0372)) (q (w 0x152204bc2f7012d 0x17a42a342698afe 0x175c218818484df 0xa4e3e088a08503) (w 0x25c20a3c7c1028d 0x1002160c2e905d6 0x1e2a163c00b01d2 0x2dc49442cf8512)))) (q (q (q (w 0x936126861885af 0x1bd2183c3ab117d 0x49c38c431b8342 0x27c05282290d62) (w 0x1fe43b785c901e2 0x83400f875513b2 0x1cdc02582a1048e 0xebc4aa86990636)) (q (w 0x10443a084050e92 0x1fe43bf846e814b 0xc7e06c82a1875e 0x10143a4831b0eaa) (w 0x10443a089550d32 0xc8609386988637 0x16fc38c432392aa 0x1cdc18d84dd0646))) (q (q (w 0x2502052c32b014a 0x13a4052431b8f8a 0xee422c88fc814b 0x23243d281968647) (w 0x1d720b0c25502c2 0x1dd43ae4197814a 0x1d7421083210e32 0x17044a3875c84ab)) (q (w 0x1d740cb83c507c2 0x65e3ae84ed04aa 0xf2c1d883b305c9 0xefc4404255879e) (w 0x7ca190c40701c2 0x49c37c41f383fe 0xcce4aa8681072e 0xd2e2b087db127d))))) (q (q (q (q (w 0xd8e07787d1111d 0x1be419981410e01 0x5063818363072e 0x5aa12cc4db04b1) (w 0xbdc35b85bb1162 0x118a154c4ef0552 0xd5c2c340bb8176 0x222199c44d093e)) (q (w 0x11a4254435780e2 0xdfe24b89e886c7 0x116a1cbc8090281 0x91401143ad87f6) (w 0xec615e87148047 0x6521d9c01f0281 0x15d43c2419581ca 0x1f5c01282ca8783))) (q (q (w 0x105427c82f90f9a 0x23540198940879b 0x1e521e7c3a50f8a 0xc5419a43db814e) (w 0x5864e48160862b 0xa4a120c2410281 0xc5c46143e5892a 0xbc11e440189ca)) (q (w 0xba419a402f8062 0x3a607580e9044a 0x3c00982e70669 0x6dc07485e70622) (w 0x3a61d284ef0806 0xa74086c10d0221 0x5e403d81dc836f 0x27610a809c80f7)))) (q (q (q (w 0x23fa0b0c16113a5 0x77616d851b1112 0x1a2a112c029102d 0x139c29b42db928e) (w 0x22188c01f0342 0x5ac28882130c1a 0x7d221cc991035a 0x144c0b384bb008a)) (q (w 0x109405387ff0872 0x20d448f82530d06 0x13742ec801f0282 0x1c642ba870d0d7a) (w 0x12d40a2871b0622 0x1f9c296849d0eea 0x1c6422484b509ba 0x1163ba870d0622))) (q (q (w 0x45403782710359 0x10fc16583d50232 0x9dc15281a8822b 0x4fc230866f022a) (w 0x196c09a864d0d4a 0x147c1ff870f12fe 0x14b41d883b90d7a 0x1c642ba84dd0fce)) (q (w 0x12d40a2871b07a6 0x1144158683123e 0x12d40d0801f0bb2 0x1163ba812f09ba) (w 0xc5c1de823307e9 0x456204888710d2 0xf3209fc0a71301 0x1e3409f870d0772))))))) (q (q (q (q (q (q (w 0x454387897f0cb6 0x25c34187190e2a 0x684022842104ae 0x5143ba852d0e36) (w 0x1f9c28f801f0282 0x11609784dd096a 0xc42052c0a50e9d 0x247c2be82570a6a)) (q (w 0x7c26e84b50a1e 0x6a6093868e822b 0x137441584110e22 0x103410842338eea) (w 0x170c32b821f12ea 0x15d446886550c96 0x1c443a8873d04fe 0x29c3a142118282))) (q (q (w 0x1dbc32b82070d36 0x15442ab88d10c96 0x81e13f8219043e 0x195c44f81270d35) (w 0x1a32103c2070bbe 0x81e0a08207024e 0x36402580a71051 0x1c34385871b0e1e)) (q (w 0x50410386eb0d06 0x95e2c18264840f 0x106c20f8405040d 0xa6c28581550422) (w 0x5143ba801f11de 0x45405284b509ba 0x8940fa42078466 0x14f401e41f5897a)))) (q (q (q (w 0x95a108c405094a 0xe0426a80090462 0x12b401e8467055e 0x7c26e84b504d6) (w 0xd9441a81150006 0x8442888305131e 0x7c0fa8513035a 0x137420d83910bb2)) (q (w 0x10b201ec4b5080a 0x442108c5830866 0xf0c23d85bd04da 0x1404d803d0422) (w 0x6b44c783050426 0xe440fa85130a22 0x7c20d840506ca 0x45425a84dd0bb2))) (q (q (w 0xf241d78744807b 0x1944347879d081a 0x26e13f86150b6e 0x5143a883ed0c95) (w 0x454052803d0e22 0x81c11984b50eea 0x5f404f822a83eb 0x234428584bd02aa)) (q (w 0x13743a283af03ea 0x21c356857504fe 0x1d4439e809b0882 0xf438884b5028a) (w 0x81c17787750466 0x7c0a08115014a 0x180c289826a82fb 0x203c21441f5897a))))) (q (q (q (q (w 0x7d44ae80290366 0x1a3c1b2813d0cea 0x5f44ab80930812 0x21c356809b0882) (w 0xf438887510e7a 0x1374119820705de 0x5143ba801f0282 0x247c08a80a5096a)) (q (w 0x1f9200fc1a1008a 0xe9418d403d84a6 0x2ec02682ea808b 0xee42a0404d81fe) (w 0x24e0ed8088810f 0x1c3a04dc0090b29 0x26a052c711080a 0x11c167409b801e))) (q (q (w 0x11a416b40478146 0x93409386ea8177 0x50208ac67f0d6a 0xc0c198413d8532) (w 0x5f605f8982828b 0x76e20b82f90b41 0x502065c0cb0281 0x4bc37541f592d2)) (q (w 0x2f40a042078eea 0x8461518140817b 0x5020adc15b0281 0x8a40a042258eca) (w 0x8ae12381408453 0x502118c28b0281 0x8b40a040c5818a 0x8be1178140845b)))) (q (q (q (w 0x33a119c7670281 0x2c40a040cf842e 0x30606081408163 0x5020afc15f0281) (w 0x8340a04245848a 0x83e1078140841b 0x5020b5c21702d5 0xa440a04247902a)) (q (w 0x94e4028140849b 0x50212bc5e30281 0x22140a0426590e2 0x9c610b82b084db) (w 0x502145c8a70281 0x1a140a040cd819a 0xa6647881408523 0x50214dc6430281))) (q (q (w 0x85c15642a392a2 0xab610b893e854b 0x502157c7fd0281 0xa140a042b1926e) (w 0xb2e4dd8140850b 0x273a167c7bd0281 0x276c0a04303842e 0xc5e36381408623)) (q (w 0x50218dc3410281 0x115c0a043318a9a 0xbf617e81408683 0x502063c217018d) (w 0x235c0a041eb83d6 0x9ae10b826a86cb 0x5021c8c5430281 0x10dc0a042438486)))))) (q (q (q (q (q (w 0xe601c81408763 0x5021e1c2170bd9 0x85c05c43cd8dca 0xf4e10b84988173) (w 0xd2a154c2170551 0x5840a0434b842e 0x8e011814082c3 0x16120a0c1dd0281)) (q (w 0x85c0ed41dd842e 0xe94277833c83b7 0xa7e2f8829e842f 0x130a0abc157043d) (w 0xcf6288854b06b6 0x9340e681d50115 0x73622084aa8117 0x74c429839b0961))) (q (q (w 0x16a20f7c1ef0806 0x1b9a1adc3fb076e 0xf56218839b86ba 0xfb6248845d1219) (w 0xff41a9800901d1 0x3a634e845908ca 0x8be060825b045d 0x1caa020c041032d)) (q (w 0x1a5c33986770496 0x48c09486af025a 0x1b7c25a84db0bb2 0x4a434b41978ea6) (w 0xa2a1a9c24b04b7 0x15bc09f813d827a 0x4fe04f80410d2e 0x1c2409680570ced)))) (q (q (q (w 0xd4c09f8669020e 0x185c3c68981013e 0x120421181970ec6 0xf8419383c5093a) (w 0xa5209fc041075e 0x2a426541978dbe 0x2a60208289075e 0x166406a87810a8d)) (q (w 0x1b2c17082dd036a 0x1d8c3a980a90586 0x18243b7824b0dbe 0x65c35783af112e) (w 0x12144e240a98082 0x11f4246875f0586 0xc5c12586df0152 0x87429840a98dbe))) (q (q (w 0x65e05486970dbe 0x1dbc3c189030399 0x11bc2e585c90f1a 0x4fc3a681970de6) (w 0xc9c1e283e1084e 0x2a434b80a701b2 0x34c26b8160827f 0x15ba069c6df0eb2)) (q (w 0x1734078809f027a 0xecc3a987f90c3e 0x4fc06986f30096 0xebc054869701b2) (w 0xe8403983e68153 0x1fc0b286e700d2 0x101c2f381050f5a 0x69c0d283bf0dbe))))) (q (q (q (q (w 0x92c39482150472 0x22ac266407381ce 0x1cc3a6866901a7 0xe6c410413d81ce) (w 0x208209fc1a500fe 0xc741fc83770706 0x2740378119027e 0xefc07380f900d2)) (q (w 0x22ac07e409d8e52 0x48c357829d013a 0x5fc09e80730e9a 0x85411c81a50876) (w 0x276073824b0e52 0x7ea069c0d301f9 0x8e40d3809d025a 0xc9c039874d0496))) (q (q (w 0x2760738729042a 0x27409181e90d5d 0xc9c039874d0dbe 0xc140e184c080e7) (w 0x71c1fb83c30222 0xf1407c803307f2 0x101c2cd800b064e 0x71c1ea81168067)) (q (w 0x2341bc803707f2 0x19dc0fd806f0106 0x158c14e8033025a 0xfac11e823b13c6) (w 0x1d3400580e701da 0x92c0398223080e 0x7ec45240338dbe 0x166409681a70cee)))) (q (q (q (w 0xcc01a803102f2 0x48c357824b0dbe 0x1cc11184070e9a 0xb0c14f403381ce) (w 0x92c36f80330ebe 0x101c3a681230d5e 0xce07380730446 0x202c2cc81cf02b9)) (q (w 0xcc0e481750506 0x92c36f80730016 0x69c0db400b81ce 0xcc4f1829e8067) (w 0x1b7c45580fd0032 0x133400180050496 0x92c42c84070e9a 0x16ca005c00b01ce))) (q (q (w 0x1d1a00cc7b90f1a 0x1562005c0a90016 0xce1a3834f08f6 0xde42885030961) (w 0xbdc28884ef0975 0x13bc2d8833e80e7 0x2764a387468107 0x1b52054c7750e1d)) (q (w 0xcdc1f8805d082e 0xd741c9809a81db 0xcdc1dc80ed0223 0x45c27781da822f) (w 0xd7c1ba809a822f 0xbe427b87970676 0x1741dc8561082e 0x45c076833707e2)))))))))) (q (q (q (q (w 0x174088829880bb 0x17619b83b901da 0x3b621084cd0e99 0xcfc19a805305d1) (w 0xe940be80ec80a7 0x17417d84ef00a6 0xfc417c8337082e 0x984287808e80a7)) (q (w 0x4e433b405d88f2 0xea449a86af011f 0x3b40c3874c81db 0x1f3400d8067074a) (w 0xea41c9805d0772 0xcec19a835d074a 0x3b6277805305f2 0x4461d288d5095d))) (q (q (w 0x17c00d834b0f99 0x6440b5401b85f2 0x1d3409a86ae80bf 0x13bc02987f70d2e) (w 0x25c192411781d2 0x4443034097868e 0x45c0768111864a 0x1f340a6842c826b)) (q (w 0x62c02e83b9086a 0x25c27781350626 0x151204bc11701da 0xdf438e88bd00be) (w 0x11c406388b9004a 0x25c22f84a10a1e 0x14c07684ef05f2 0x442012c1170e8e)))) (q (q (q (w 0xbe4012846b1382 0x9649a811701da 0x15403986b308f1 0x1f3425081dd0ac2) (w 0x9400183d30172 0x96277805305f2 0x15841dd8367019d 0xbe401283d707be)) (q (w 0x3a012c4ef00a6 0xbac0398055124e 0xb5c2b083b9055a 0xbe41f883d71046) (w 0xce202fc02509de 0x26c15682eb0726 0x13bc17c83f10776 0x3c1c9831480e7))) (q (q (w 0x64c2b88728812f 0xcd43eb83a900ce 0x2dc17482ed0676 0x14c1f880730f9a) (w 0x17c2398461012e 0x19e17c84ef004a 0x1184033801b0105 0x13bc17c802500be)) (w 0x25c17e834c8037 0x1f3404385610136 0x13bc1f880cb05ea 0x9617c801b0762)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994134176776196),(4,119860593524869),(5,9150454339406364483637),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,15384998935372755279892),(13,118761551634485),(15,2040039),(17,864775251162202164),(18,118761551634589),(19,8117549285463402102917),(21,51178016225478991900676069276831260692),(23,104465953792135),(25,9298172441827256950940),(27,9335169517714176401616),(28,140200685658164),(30,136901613322264),(32,8322211925),(33,1139531663682060445),(34,8560302678878136623240),(35,37780887443024900887068680),(38,4381522934052627903213456376086673),(41,14295834777),(44,7674750854955835465861),(46,574471886228757649197180223644),(58,1013422626637512837),(61,8781505959783715446919),(67,986407079945412756),(69,515040184249637175666559483956),(71,136349106315293),(72,69823546729544850930417811),(73,8818480512724427219084),(75,70125741290954312686010503),(76,139104865665236),(77,981900731069595794),(78,14362550358),(82,9187455935386055524416),(84,136903559659584),(86,20771337599837721755763337266649415684),(88,84122639949876),(90,761165517469425716),(93,1013428677709635731),(94,86321931657268),(96,84122639835188),(98,117108257234996),(102,7969952822025367101492),(104,4686035992509906731073),(105,74960189907059349434450017),(116,123709488275657),(129,130855843791021),(132,12416524340),(134,6936813527567078408332),(138,1121488676729323560),(160,5172492351217253351113412259659828),(161,15839584420),(162,972895731307413637),(163,9408681751888803446946),(164,1117003218775326857),(165,105015374389413),(168,16778936483),(169,15570935971),(171,11363464594522804396052),(173,95119098552372),(175,92919806599220),(180,114859759342613973703311405),(181,774711505958502453),(183,16980385985),(189,1720444885033271343),(191,1035923583082487942),(194,123709823721625),(197,1117016417478811854),(202,8523368657784918974599),(208,2039977),(209,1769972931565568044),(212,123155503644737),(213,1139538264241963181),(214,102266259734690),(227,122608030015634),(229,126941269622481847775969294),(232,38386863053417298377703444),(233,1117016417478754461),(236,140202833830081),(241,14905446628855839596585),(242,15503843526),(245,6235706646177697013812),(246,1148532268081741997),(247,1117016417076060317),(248,106115355779234),(249,102266460979345),(250,2039860),(259,136900472741928),(260,1387141674538803220),(262,1466420),(263,12550823988),(264,103915459944500),(267,1013428676904665224),(272,99135717629532080812924953),(273,972895729965277319),(274,104465953898548),(275,9408852910117267636248),(276,846777896961998900),(277,16711622708),(278,846774597487591476),(279,6936736970222039244852),(280,106115557187636),(281,6936804526965497307188),(288,12953526324),(289,6494015112451869171764),(290,12416393268),(291,136901815468084),(294,851275997957562420),(297,136900204724276),(298,841831266642862133021270769670),(299,16712007732),(300,140203236270242),(301,16644243553),(302,101715093749800),(305,123709823844497),(306,9371810781738044653620),(308,140203236532443),(309,623988277804234892915739033653),(310,9408668234492180348980),(311,4612172453921891459101),(312,1135011021691519029),(313,12986944728738600427593),(317,11363487112520941248532),(318,8486470664937689784454),(320,123709756612761),(322,10268745780),(327,13758963888),(328,136901949448244),(329,140202632118434),(330,106113745002649),(331,106115624206489),(333,101166680875060),(336,255041945365640239257001074710),(337,7859141735599247138868),(338,1135012671898640437),(339,140204712779969),(340,76775276061225488577929269),(341,7933059319581075726472),(343,7969822186296333869108),(344,96217536315444),(345,1013427027301343385),(347,1783483730917580844),(350,1040451374985887949),(351,12618144960200965808201),(352,65289927088808932613865604),(355,69521425950599287018160275),(357,91269733990452),(359,1144015470489403444),(361,1335320),(362,487301963811353665401371977905545115148292),(365,136903425425432),(367,106115624304785),(369,37783433354946641343717405),(370,262470492295739760873408970758),(371,887298196832829572),(372,896305396087570564),(373,950348591616016516),(374,124804368744580),(382,1044959371853865012),(385,702645110458195989),(386,954875284611965060),(387,1013406133157740684),(388,172884213733421723996520405304915589038133),(389,886464203882927368394676707396),(391,1540278906820042759),(392,5608481308422950846488),(395,12953337908),(396,1013428127148482695),(397,77076068417866174941003828),(399,31133049971391630768676889),(400,1148541614467260563),(401,123709756711113),(405,2040024),(408,55617007907890002828402740),(409,114860939934234693262360653),(414,127557107581092),(416,1148554254690189364),(417,7121298993149788831901),(418,123709555384525),(420,923326993851793540),(422,932334193106534532),(424,986377388634980484),(426,74961370638295504725917830),(427,7674768869354344947854),(428,1044962121103048879),(429,8302025744948517314766),(433,8302034751048126169245),(434,136904298405940),(438,13208337187768711651407),(441,128452427041132916653998094),(447,140202833838287),(452,12987079838376689000521),(455,1044948926493753519),(456,92919001309236),(459,869298643609600052),(465,923334691171475592),(470,123709756727509),(472,972894630654926900),(473,1892404),(480,4686036004055584063548),(486,16711876660),(487,574473699765083543378559836359),(493,28413151353713248545480726),(497,1540300897656692758),(498,1148541614467416226),(502,1148541614735728785),(503,14647097636781151133702),(504,14295834787),(505,16040190086),(512,8523368657784785150085),(524,15503909071),(533,139101174251673),(535,129661795582611912733114394),(542,16644833345),(543,8117526762517462917253),(567,84627943648308485461057558),(570,1071986468787331217),(571,139103322153113),(577,8117540287059971874949),(580,8523265057948509159574),(603,8117526774611486359576),(604,6653125571957956327228293180325929),(612,16644177945),(625,1040449724912705683),(628,16711950537),(642,1144045712428351662),(643,972878685790216327),(646,200118431744044),(651,15385147574504644943925),(652,8338919220998489481364),(659,1648378493358686254),(660,7424248318089640411994315257593902),(664,16644276249),(669,1013428127551529110),(679,12618144960200697258009),(681,314474552969101674194794111049),(700,16711852185),(704,1013422626637553797),(712,16711950549),(718,63473212966837899587181743815665336364),(722,16644276289),(723,8560262142083443753095),(727,9408965508355497230498),(730,1787965337157812228),(732,14352044320389790793794),(737,3547445),(738,93095848417497919636545586),(739,846763051743076492),(742,3547417),(745,1148555905367113890),(746,896320791397974151),(747,123709957939353),(749,954847243776589908),(755,1013430327178879126),(759,3547457),(761,15200585535083281694728),(763,3481929),(764,900800198816596040),(765,274854729019115366590001463342),(766,14610298737421724516418),(767,954843394345042004),(768,16711950551),(770,1134987379439861884),(776,32947139699609123953328172),(780,106115221438621),(782,3514711),(787,963850593599782998),(788,3514721),(789,1035908187637710950),(792,3449191),(793,3481959),(798,684627416702812184),(799,1008886589873487968),(800,12654934865557425012774),(804,657604719426961424),(806,3416445),(811,3383679),(812,15384967400829514850324),(820,972883632652992660),(829,548888),(835,1040455222470844551),(842,981897982155882520),(851,51177427936563469212387987540404125700),(859,123708548259973),(864,51177427936563469212387987541813526534),(875,900803498021822473),(883,136354073264332),(893,887298197302730884),(900,136349710737540),(911,130857454805197),(912,9408668237791386419350),(916,136349240836228),(919,119307279958088),(920,119307279974472),(945,12618036868861838114889),(948,1720444885033271358),(951,3383639),(952,2810185),(953,255044061059611549399232200712),(954,2040001),(956,16980590812),(961,1531274456680013844),(963,4686035995259021279292),(966,3416405),(967,119302649348120),(968,119303454654488),(975,115465033918161135642271766),(984,954848893044170887),(988,3416373),(992,140200551743650),(997,14020097521897922011165),(999,7969898764532966408337),(1001,1148554259522642124),(1002,314474552489432276285918773270),(1007,3449175),(1008,4686035992509906690070),(1012,123709353959581),(1013,8301958157414907936913),(1014,7674768858908179153032),(1015,13825794191),(1019,136904768676053),(1020,12618036865013211799574),(1030,139103792021668),(1033,11363577184513824161817),(1040,7674638263315883761806),(1042,8301994201055266668677),(1043,10470162529),(1048,6494042135699504857224),(1052,117657945956485),(1053,9150584978438899777668),(1054,1148555359034204353),(1058,124825428261900238379884582),(1061,972895729965277332),(1064,123709555400911),(1065,1013430327178879133),(1066,69520245219349387025907865),(1067,7969898764533234868357),(1068,972878684850667653),(1070,106115490054306),(1071,55617155535879190158082183),(1075,8302003208254521524360),(1077,9408852905719624155286),(1078,138004548583588),(1079,108202919607636519171989542),(1082,129757473218736),(1083,4686035995259021303868),(1085,9408839377876164116642),(1087,130855844028592),(1093,1022438075987951764),(1094,792725353370058887),(1095,2039992),(1096,119311306506264),(1097,9408979024651333779644),(1103,1720444885033214017),(1109,1116979029519540358),(1113,108312969494662),(1120,106115490054289),(1125,1720444885033402462),(1126,140204511314095),(1132,139101174431906),(1135,999917878962176153),(1137,7969961814927749488775),(1140,972878684850651271),(1145,12618036868861838041110),(1146,8486358059002610696360),(1149,1013430876867526809),(1151,1035925232349929606),(1152,1062977070509400240),(1155,990910679573217413),(1158,123709958094993),(1161,140202833731774),(1174,562997787881807901),(1182,101166211055763),(1187,2039961),(1194,16711950489),(1195,16711868569),(1202,1540300897388216345),(1206,16711614633),(1209,972878684850643080),(1211,1013406682913554568),(1219,71335183601388607151308932),(1222,7969952807728494739589),(1226,2150190453584401461496005454520324),(1227,4612122914324849532953),(1229,15237474523479968129046),(1230,12752191651),(1231,12987079838376689066064),(1232,7969952807728763314326),(1242,1148524018992881814),(1243,1148524019798188182),(1246,1013420430366113945),(1249,140204511649982),(1251,99135754523020228232028167),(1265,106115691282594),(1271,5172482445883181336213251081650312),(1275,16644243521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612989,get4 s2612989 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612989 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xcd41eb83a500b9 0xba41a4834d05d6 0x6c1d884ef07e2 0x169a02ec02505f2) (w 0x33202fc097073a 0x172033c2fd0ac2 0x6c03382f900be 0x209c33a405d89de)) (q (w 0x14c2b48697024a 0x169c1d48323004a 0xfc4033805d06a2 0xbe4277801b0762) (w 0xeec1dc809a8037 0xee01d85d4804b 0xf1419381290f1d 0x6c20a840f0e9a))) (q (q (w 0x1dbc23f879e8037 0x255437940538cae 0x17e20388de80bb 0x19fc37581330d41) (w 0x1bc43ba805d022a 0x10202ec6f3040e 0xfbc12a4067925a 0x1cd4479874680e7)) (q (w 0x25e23b80988107 0x8da04dc48f0dcd 0x21da05bc20d0636 0x9fc18440b98882) (w 0x68402e40c7875e 0x3360ce805c8197 0x1ca2067c2af0ced 0x9d2070c0e101ca)))) (q (q (q (w 0x157c11440ed841e 0x45600d873e8223 0x45e07782d3062d 0x23ea028c05100b9) (w 0x9f2099c46d073e 0x13d402e41358446 0xb0407281048273 0x39615580ef05a6)) (q (w 0x71209ec19900b9 0x5cc126413f83fa 0x424106899d046e 0x1a541d08356829b) (w 0x7542d68491092e 0x8fc47f817f03ae 0x8ac11d415d841a 0x574164817f0d2e))) (q (q (w 0x217a0aec679041a 0x1a5c123822b0366 0x8343e0821100de 0x1bc0ff888c82c3) (w 0xeac3f6800e82cb 0x6b4076810b1226 0x5e412681650ba6 0x58411f8031006a)) (q (w 0x19e4169820d02ba 0xa4414d87c0806b 0x19e416986970456 0x171c086410b8242) (w 0x4360d3821100de 0x8a443d84a30115 0x834115856d046e 0x22e16986970f82))))) (q (q (q (q (w 0xc9c34b87910799 0xc1c126406b80d6 0x1ac036801d045a 0x434347820d0116) (w 0x1f434a401d85a6 0x16bc035c57f0ba6 0x1d641c8075092a 0x1fac03582270b5d)) (q (w 0xfcc03a863d012a 0x42c188810d003a 0x4bc34782d3006a 0x4ac33281210cf2) (w 0x18f404a80ec803b 0x4341198111035a 0x2dc112814d02e6 0x42433c83110636))) (q (q (w 0x7dc0ad8242806b 0x5d402782370f82 0x199400e8109006a 0xb4c10681210256) (w 0x1aac0738866803b 0x91435486ad016a 0xa8c19884d70242 0x6940fb815b033a)) (q (w 0xd60308245041a 0x7ac0af82530d5d 0x80c3f78976809f 0x1ae030863f069a) (w 0x48403580c1009d 0x1f04136823701be 0x4bc169820d006a 0xd600e8391048a)))) (q (q (q (w 0x27bc11a814d0d5d 0x16c11780fd04a6 0x91410680c102be 0x1ae0958648809f) (w 0x1ac06f80b10045 0x4841c882cd009e 0x8e00e82d3006a 0x176a01ac0cf0e51)) (q (w 0x38c00a86fb0566 0xf3401a404f81be 0x1ae06f80e3048a 0x1ac079841f0681) (w 0x23d2035c01d0256 0x1f0442a82371062 0x2f4036810d00ae 0x1ac35686750c7e))) (q (q (w 0xb4c10680e301be 0x8c090812b048a 0x1aba035c12f003a 0x3f405e86ad083e) (w 0xb2c0bf80310a0e 0x8c090806b0562 0x49c097801d048a 0x8e09781a8803b)) (q (w 0x30405881210029 0x761d9801c8063 0x199a035c41f0b49 0x484095801500ae) (w 0x404474810701be 0x1ec4283823a802b 0x1ac00a80c50062 0x99200ac245041a)))))) (q (q (q (q (q (w 0x7416680bd048a 0xd943734031802a 0xa141a4834d06a2 0x37c07180ef05a6) (w 0xd94095803480af 0xc407180df01ea 0x15c07e4031848a 0x91400a80bd0062)) (q (w 0xa14097863e802b 0xc600a80e301be 0x4bc35680bd059d 0x91400a80310242) (w 0x223c4fb4015803a 0x8ac4fb401d802a 0x1b7a00ac015003a 0xc1200ec2e70b22))) (q (q (w 0x1b7c276815309d2 0x17d200ec2e7003a 0x54411085730a2e 0x15a43fb83d10c4e) (w 0xb4c17787750d7a 0x2034302801f0c56 0xbb427684bd0a16 0xb9c1f885f91166)) (q (w 0xc60fa81a100ba 0x1dd435e899704ad 0x203430280310bfe 0x22cc17684ed05a6) (w 0x1ca400e863f05ce 0xc627d805c803b 0xd602e825f12d9 0x233202bc3470579)))) (q (q (q (w 0xefc163406b858a 0x1f628085fa80eb 0x9a045c4ff0c21 0x53c0a04027800a) (w 0x2c60fc805c812b 0x17205ac20100b9 0x138402e40b789e2 0x306128805c817b)) (q (w 0x172062c24900b9 0x19402e406180c2 0x16e02d805c80cb 0x17202ac05500b9) (w 0x63c02e40cf849e 0x3ce0b9805c81db 0x17207ac17700b9 0x63402e410782c6))) (q (q (w 0x42e0ba805c8213 0x5fa02ec19b00b9 0x6040b5410d8302 0x1a60c080688223) (w 0x12ec25f81bd0221 0x53605a805c8283 0x5020a7c15905a9 0x314170414189da)) (q (w 0xbb400e814082a3 0x54c09c856a82a7 0xbb400e81410182 0x1ca40fa801d8e52) (w 0x4e6062814c8183 0x50600f87750e25 0x144076893d0181 0x26a076c0cf00b6))))) (q (q (q (q (w 0xb4044409b8926 0x84088402d811a 0x144426083690376 0x2cc3344021873e) (w 0x53602d8824811b 0x25cc08280e30181 0x23606f808c81c7 0x416071802f0181)) (q (w 0x54e07180510181 0x216411180af0181 0x2be073824b1096 0x8da0a8c2c302a1) (w 0x238c072410d821a 0x38a072c24b0006 0x52c02e40e3931a 0x6b202ec23d0476))) (q (q (w 0x1f04109823d01e6 0x190418740f38e42 0x52e18684d902e2 0x1d320adc2790411) (w 0x17409e415d928e 0xe404a823680bb 0xe61618241041a 0x154018810b0271)) (q (w 0xa6014811080ab 0xc8435b83190181 0x44626d871e812b 0x14740b3830110d9) (w 0x4f61ca81ec8273 0x4c00780090181 0x3e20984ae8013 0x4e003800d0039)))) (q (q (q (w 0x74075803b10d5 0x157c00983e50272 0x125441e80750aba 0x76416189130012) (w 0x7c4299887e8027 0xe44ce8231072e 0x8201cc2c30482 0x862ad846505fe)) (q (w 0x2201dc3450011 0xd14255839508b2 0x432007c413001e 0x2d40f880030426) (w 0x23412582e1020a 0x92c0a681528007 0xea03ac413011a 0xee1fd8851075a))) (q (q (w 0x3ae0e081b90285 0x214442981330011 0x14402d801c820b 0x302028c215003b) (w 0x1e0088007001a 0x85a006c513130d 0xc4032841d008a 0x1160ae868e8023)) (q (w 0xa5a086c3ef0d4d 0x43415b41338586 0x27c135410d8572 0x144c037813e8273) (w 0x9a40888008827f 0x4c01c41118a56 0xb0c4898009073e 0x30c0a2401383b2))))))) (q (q (q (q (q (q (w 0x4ce10281328073 0x30202bc0570dcd 0x50e1db80b3032a 0x22a0a2c9071075) (w 0x106402b414d835e 0x203401484ba80af 0x13b428787790ab6 0x54e13f81d08053)) (q (w 0x10c0d280290195 0x18044ab80228087 0x13b42ad81aa82bb 0xa601485150b26) (w 0x26a0afc15d13ed 0xde01b84ab073e 0x3dc03f81a504d5 0x1c41d1802d0112))) (q (q (w 0x7fc09c815281ef 0xd5209cc2cd03be 0x1c409c802d01ee 0x19da07bc75d059a) (w 0xe7c07080f70256 0x125404d875f0b02 0x101c01b847d0926 0x1b9c1de805e806f)) (q (w 0xdc2548395073e 0x4bc3a6815f080e 0x5742d2815d0882 0x1c442248718806f) (w 0x112c02186a480bf 0x1c22087110e1a 0x10c01480348087 0xcac1ff80370882)))) (q (q (q (w 0x1dd402f870c8053 0xdc19583ff0052 0xd614381568053 0xa4021c25b0e99) (w 0xa340e381128053 0x324002843f00da 0xedc2208144800b 0x1abc229873f07f6)) (q (w 0xdc38b816f0eba 0x124c1ad405f8052 0x114c39f8441091e 0xdc38b816f0eba) (w 0x17e01486af00be 0x1b600380c50c31 0x1104064c90d0991 0x1412070c0290d2e))) (q (q (w 0x11d410280710126 0xe7c28881250cee 0x38424984950136 0xdc38b869700be) (w 0x32434b405f8052 0x32610284c88127 0x26c1cf85110a96 0x1a5c02f84db0126)) (q (w 0xa401b84410e2e 0x302014c0290c02 0x12dc48380b301ca 0xf8439f83b71122) (w 0x1c5c01480ef0882 0x2c398405f806e 0x1c5c02f802907c2 0x112c35780af006e))))) (q (q (q (q (w 0xdc38b874d00be 0x50c09a405f8052 0x1cfc07484070186 0xa40b7875d08a6) (w 0x12dc02f80370e2e 0xf84229873f076e 0x5bc3ae80ef0882 0x17c01b87170052)) (q (w 0x30e20381048127 0x101c04980af0d5d 0xdc38b802900be 0x1d7a014c02912ae) (w 0x1184004403782a2 0x179c004405f88e6 0x2172049c4030a76 0x1c17540e1800e))) (q (q (w 0x3a600388d881cb 0x186207bc00713c5 0x1c2154105800e 0x4e600384888227) (w 0x2420a1c0070529 0x1c1494091800e 0x54600381f2828b 0x13a026c0070099)) (q (w 0x1c12c404f800e 0xe003800282a7 0x3ca0abc0070685 0x1c0a340f3800e) (w 0x2241f98474800f 0x6fc0e08147805a 0xeac46082e101ee 0x4c6098867682bb)))) (q (q (q (w 0x1abc05a80c502ba 0x1a5c021871700da 0xee01d804282bf 0x4e3af81530025) (w 0x1a5a0a9c11f0d2d 0x55409f4161824a 0x155c16f881301ee 0x1e3400c83cb04ee)) (q (w 0x1b0209fc0a70f72 0x170c2d180350a46 0x106412a87530c26 0x1c9c3ac802906d6) (w 0x1c40a341558aea 0x51e10283ab0a22 0x168c07b851f0205 0x74c0aa827705be))) (q (q (w 0x46c0a3809b121a 0x196c23780d7023a 0xeac102813f0b96 0xa42ba81610cee) (w 0x10c38b816f0eba 0x1cd401d873f014e 0x54c357815f0d2e 0x4e38b80430026)) (q (w 0x4c0f781530d5d 0x7fc09e40138086 0x4e4fb80128053 0x1cfa01dc0910181) (w 0x1cfa021c00b00ea 0xe401d40758016 0x3bc448819500ae 0x4d201cc3b707c2)))))) (q (q (q (q (q (w 0x1d407783e11122 0x4c01c80130e6a 0x1c5c39a801300ea 0xe201dc43d0073) (w 0x1f3c04740398b4a 0x102c35780e70496 0x1d3438b80130072 0x15e3a686af0276)) (q (w 0x4c07382a90125 0x4c04a803900ae 0x1ca2047c03900ae 0x23c27186870802) (w 0xe42058057074a 0x2bc38b40398026 0xec009840b0072 0x4c01c80c3087a))) (q (q (w 0x29201cc7750027 0x1a0c1f0832b0252 0x8a01cc0130072 0x255c00980390c02) (w 0x6c04c40138026 0xe6009875d0047 0x3c42e485571335 0x574062804b008e)) (q (w 0x1d1c0518131040a 0xee34b80130e6a 0x142c43a82050261 0xebc0b7875d04de) (w 0x11e34b80130e8e 0x13bc147838f0dcd 0xd640ab405782ae 0xe0403d8156811f)))) (q (q (q (w 0xeec01280f701ca 0x140a383dd0a32 0x27c234888b121a 0x4942e6867701e2) (w 0x153c3b9861f05de 0xa8439f804b091a 0x1d7401d86af0e6a 0x57c12d874d02de)) (q (w 0x1a5c009874701b2 0x8403540058e2e 0x7641bf81570dce 0x11a4002875f0586) (w 0x1abc39a82a10e7e 0x5bc3ae87530076 0x4c3a380d902be 0x96c3a687170d2e))) (q (q (w 0x1634b87170192 0x23c2a5851301ed 0x19dc1d5802189b6 0x1c5c12d874d024a) (w 0x54c35780050d2e 0x1638b86970192 0x15d408a83af05c5 0x4c3a3816f0eba)) (q (w 0x1401889010a16 0x1c5c03686af016a 0x2d401b825b0e9a 0x11c08a40258e2e) (w 0x1438b825b0e9a 0xd40ad859c8063 0x187c30e85c30cc2 0xf6c4b28451088a))))) (q (q (q (q (w 0xebc06c8575091a 0x32402b4035814e 0xd43af82c303b2 0xc435787e90e7e) (w 0x1d1c3938753004a 0x5bc3ae86970026 0x1438b825b0e9a 0x19dc1028020804b)) (q (w 0x9408f86af024a 0x1d3434b8005074a 0x164fb871704b6 0x8638b875d0226) (w 0x5ec1b8827300f9 0x18a404183e907c6 0x194c3b7865700a6 0x1c9c22787cb0c96))) (q (q (w 0x1d1c3af847f0e6a 0x92c00240258026 0x11243ea875e8063 0x1cbc4d086ae806b) (w 0x50c35740378e7e 0x9600280250077 0x11e09681330ced 0x17ca012c025000a)) (q (w 0x12e18684d9108a 0x1abc42b87091341 0xd4091873f0e5e 0xc9c00280130e8e) (w 0x14e0968676806b 0x1401880470069 0x8638b8021004a 0x2fc07e806100a5)))) (q (q (q (w 0x1cfc06a81230d5e 0x1c5c39a80050016 0x96002825d0042 0x94032805501a5) (w 0x35438b800504ba 0xc438b40258042 0x1c5c074875c8063 0x12e1c6804a806b)) (q (w 0x16240c481b103cd 0x2114040864b0b9e 0x8f4017816d00d2 0xf02017c4d9007e) (w 0xbc15a80f7029a 0x16d42ee801702b2 0x148429185fd0b72 0x15d423f84d90aa6))) (q (q (w 0x4640378052802f 0x5c3a98139053a 0x2fc07e80db01ba 0x1124227873f0d5e) (w 0x1c9c2208443089a 0x1c5c01a875f0eb2 0x35401280310e6a 0x4c3a380050042)) (q (w 0xbe26c8844802f 0x18e40d782670345 0x149c09c83b5085e 0x5b4017875300fa) (w 0xe2415a838b047a 0x1da4465817b133e 0x192c32986570c52 0xd42ba80170b16)))))))) (q (q (q (q (q (q (w 0x1d64393875f08fe 0x4c3a3873501aa 0x1c5c01080250062 0x1d4c024804a802f) (w 0x16ac4e1867708fa 0xb0c099855f02da 0x1cd400b89b7136a 0x1c5c00280130e8e)) (q (w 0x5e012802101aa 0x96224844f006d 0x192c32b811b0ed1 0xe42ba80250b16) (w 0x4c3a3875f08fe 0xc401080d5000a 0x140238017064e 0x3dc16c40178e2e))) (q (q (w 0x14c010c20500de 0x9639f80bf0232 0x92017c4410892 0xa2435787350016) (w 0x5c13b8031006a 0x1d4a012c0050e2e 0x151426d808b057e 0x18a419985870a16)) (q (w 0x1974330864d0fbe 0xad41c287690cb6 0x841cc82d90112 0xdac0968677040a) (w 0x94005873f00be 0xa2414386af005e 0x11fc01880350aea 0x1c5c00287270ebe)))) (q (q (q (w 0x1d1c39a801704ee 0xa9c44940218026 0x1c5c009875d0132 0x86010801704ee) (w 0x84012c2890075 0x6c00b8717000a 0x6e009875d0132 0x105c046814901c5)) (q (w 0x9400d40218496 0x5e0028717002e 0x3d411d805100b9 0x5a00dc0cf017a) (w 0x10c0024017825e 0x172012c0170e9a 0x38a017c10b016e 0x5c3a68413019e))) (q (q (w 0x37c0804031800a 0x104c018801d0166 0x1406780170e9a 0x9406887168063) (w 0xc439f8041075e 0x6e00d8753061a 0x1abc07e802f1155 0x1c5c00280cf0242)) (q (w 0x512017c735004a 0x160406687d30162 0x48435780b7020e 0x35438487e10ebe) (w 0x33c00b874d005e 0xebc0128717000a 0x1cd4018873f0082 0x6a012c0130e8e))))) (q (q (q (q (w 0x14012801d01be 0x6e39a80130e8e 0x2c4084833d0019 0x1d7c07980ed0476) (w 0x16c06f82150036 0x33c0188025003a 0x44002400d800a 0x3600680170e9a)) (q (w 0x104c1a287d3001d 0x2c06387168023 0x1cd400287590e4e 0x4c3a3875f0082) (w 0x2084016807e8017 0x9ac15281b500de 0x19c39f401b8232 0x1400987470826))) (q (q (w 0xdca00ec0170e9a 0xe1c04580770a42 0x115432684b10b12 0x196c32f8441088e) (w 0x3dc3b48787035e 0x11f41388003056a 0x1c9c125800f01c2 0x15d4144830d003a)) (q (w 0x19c39f84770eba 0x1abc3a980130e8e 0x1400b874d0e6a 0x4dc38b40038ebe) (w 0x19dc3578003004b 0x92c102815c8007 0xc62d28716805f 0x1d340018035805e)))) (q (q (q (w 0x4e2001c005002e 0x38c241870901d6 0x1cd403a824b01c2 0xdec0f24037800a) (w 0x1d34002800f0316 0x2c39f400f802e 0x7401b800f0017 0x1c5a007c677004a)) (q (w 0xc007802f0242 0x1abc00b874d000a 0x1400880748007 0xc400b874d0e6a) (w 0x4ac38b40038006 0x14001800f8286 0x2ec02683d88023 0x43c1a78027009e))) (q (q (w 0x2fc1598413078a 0x74043849a803b 0xc2098363017e 0x1d341d58013000a) (w 0x4433b800b002e 0x1d7413f87470172 0x50c38b8013012e 0x1400b874d0006)) (q (w 0x1fbc003400b8ebe 0xb404281ff02a2 0x6c45580fb01f2 0xfb413186e700e2) (w 0xdfc00886770756 0x4c00280970286 0x5c3a680030016 0x440148676800f)))))) (q (q (q (q (q (w 0x11b40e987d3028a 0x1d34001800b000e 0x4c0118003802e 0x126c0108032800f) (w 0x1c09587170502 0x14001841d0bae 0x19dc00980170e9a 0x1e0028677001e)) (q (w 0x1400b874d006a 0x27c01588aa8017 0x78402c870901fe 0x1934168816903be) (w 0x198c32d85ef0b86 0x1c5c13f889f0576 0x1d742ba800b0286 0x1c1d38063012e))) (q (q (w 0x1d1c3ac87270ebe 0xc20e800d0026 0x1e00b874d000a 0x13bc08883cf1379) (w 0xd842eb8497083a 0x4c2eb81850fa6 0x1d340028003000e 0x2743464003802e)) (q (w 0x1e0658002800b 0x49c00180130151 0x360a080028017 0x1c32007c5910e21) (w 0x13a438840118eea 0x4a43ba800e802f 0x32007c0030022 0x3c0058007063e)))) (q (q (q (w 0x1c2c09480168017 0x49c001800b0eea 0xc3ba86828017 0xb6c00185790016) (w 0xa006c00b0006 0x4bc006400f928e 0x1142c88002801b 0xc16d800b001a)) (q (w 0x223c001400d8016 0x460058003007a 0x19ec0634017825e 0x1a4c00680410022) (w 0x6e0058013000a 0x14940f180790395 0x4360810d0c62 0x26540a584c705ca))) (q (q (w 0x56c17985550416 0x1ee432c821b04f6 0x4413f83af0cf6 0xc34349800d0082) (w 0x1a4426c8013000a 0x1c0058003003e 0x243417284b88003 0xc3c23e848b01b6)) (q (w 0x17d430b87630ff2 0x13641868327075e 0xc3c3b889c6803b 0x60c10c402189b2) (w 0xc2c1b7855510de 0x17dc3198329065a 0x2b424587630c36 0x28405583c70042))))) (q (q (q (q (w 0x111400e87b90002 0x1141d7844108a2 0x104008827f002e 0x141868693001a) (w 0x7c34884d90026 0x6003800b0006 0x86c10f827b029d 0x64309862f0b86)) (q (w 0x4413f867b0f06 0xc34349800d0082 0x1a4426c8013000a 0x1c0058003003e) (w 0x18cc25985288033 0x143430d84bb033e 0x121c2c687630a16 0xb9431b863b0aee))) (q (q (w 0x4413f867b00e6 0x136418686930082 0x13b4003801f0d22 0x193400c80a10006) (w 0x1e341e482f105de 0x40098005075e 0x76006800b0036 0x862aa84b30b89)) (q (w 0x1c7c36b83ed0011 0x13141b6851f065e 0x1d8c30d85f70c66 0x52c00e836b0916) (w 0x1e341e482ef0042 0x9fc19383af0f72 0x1418680410022 0x1c00f869109b2)))) (q (q (q (w 0x64181800309da 0x6c34d800d0002 0x2c0098017008a 0x1d8c08e87f88003) (w 0x341d780010c2e 0x7c3488013000a 0x1144aa800b0006 0x6001800b002e)) (q (w 0x2c34484e90005 0x140978044800b 0xc00087750d06 0x7d4000c00f0016) (w 0x45c00a87168007 0x52002c0010d2e 0x412040078002 0x408285308003))) (w 0xc00280070e2e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h28 h44 h58 h59 h64 h91 h114 h120 h122 h123 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612989 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z1226 120),Z2253,Z3668⟩,⟨Z353,Z1515,(R u15 Z2389 15),Z3923⟩,⟨(R Z614 u80 80),(R u114 Z1757 114),(R u37 (R u21 Z2716 21) 37),Z4041⟩,⟨Z989,(R u101 Z1998 101),(R u121 Z3144 121),Z989⟩⟩,⟨⟨(R u65 Z67 65),Z1325,Z2269,Z3739⟩,⟨Z469,Z1542,Z2462,Z3943⟩,⟨(R u16 (R u15 Z780 15) 16),Z1813,Z2823,Z4084⟩,⟨(R u21 Z1045 21),Z2052,(R (R Z3236 u59 59) u64 64),(R u21 Z1045 21)⟩⟩,⟨⟨Z151,(R u91 Z1421 91),Z2329,Z3833⟩,⟨Z499,(R u91 Z1584 91),(R (R u114 Z2592 114) u122 122),Z3992⟩,⟨(R u16 Z796 16),(R u37 Z1873 37),(R (R u120 Z2906 120) u128 128),Z4122⟩,⟨(R u85 Z1111 85),(R u121 Z2109 121),Z3337,(R u85 Z1111 85)⟩⟩,⟨⟨Z184,Z1439,Z2362,Z3885⟩,⟨Z542,(R (R Z1657 u80 80) u128 128),(R u114 Z2677 114),Z4013⟩,⟨(R u114 Z924 114),(R u101 Z1936 101),(R u121 Z2942 121),Z4167⟩,⟨Z1187,Z2170,Z3564,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z1242 57),Z2257,Z3707⟩,⟨(R Z403 u80 80),Z1519,Z2399,Z3928⟩,⟨Z651,Z1770,(R u101 (R u85 Z2746 85) 101),Z4066⟩,⟨Z1012,Z2016,(R (R Z3180 u58 58) u64 64),Z1012⟩⟩,⟨⟨(R u65 Z71 65),(R Z1337 u122 122),(R u37 Z2278 37),Z3762⟩,⟨Z478,Z1546,(R Z2483 u80 80),Z3950⟩,⟨(R u16 (R u15 Z784 15) 16),(R Z1839 u44 44),(R Z2830 u56 56),(R Z4098 u60 60)⟩,⟨(R u85 Z1064 85),(R u120 Z2056 120),(R (R Z3259 u123 123) u128 128),(R u85 Z1064 85)⟩⟩,⟨⟨Z160,(R u91 Z1425 91),Z2341,Z3868⟩,⟨Z503,(R u91 Z1597 91),(R Z2619 u59 59),Z3996⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1890 101),(R (R u120 Z2910 120) u128 128),Z4131⟩,⟨(R u21 Z1144 21),(R (R Z2138 u44 44) u58 58),Z3432,(R u21 Z1144 21)⟩⟩,⟨⟨Z190,(R u85 Z1475 85),Z2368,Z3898⟩,⟨(R u91 Z554 91),(R u101 (R u65 Z1698 65) 101),Z2681,Z4017⟩,⟨(R u114 Z929 114),Z1957,(R (R (R Z3099 u122 122) u123 123) u128 128),(R u114 Z929 114)⟩,⟨Z1213,(R (R Z2195 u44 44) u59 59),Z3570,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1271 121),Z2261,Z3713⟩,⟨(R u65 Z440 65),Z1532,Z2411,Z3933⟩,⟨(R Z718 u80 80),Z1796,(R u120 (R u114 Z2791 114) 120),Z4070⟩,⟨Z1027,Z2042,Z3194,Z1027⟩⟩,⟨⟨(R u65 Z117 65),(R u91 Z1372 91),(R u101 Z2304 101),Z3787⟩,⟨Z488,Z1551,(R (R Z2487 u80 80) u128 128),Z3959⟩,⟨(R u16 Z788 16),Z1846,(R u120 Z2840 120),Z4104⟩,⟨(R u21 Z1080 21),(R u57 Z2070 57),Z3317,(R u21 Z1080 21)⟩⟩,⟨⟨Z175,(R u91 Z1429 91),Z2346,Z3876⟩,⟨Z507,(R (R Z1628 u28 28) u64 64),(R Z2641 u123 123),Z4000⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1898 101),(R u57 Z2925 57),Z4140⟩,⟨(R u85 Z1159 85),Z2145,Z3509,(R u85 Z1159 85)⟩⟩,⟨⟨Z288,(R u85 Z1490 85),Z2372,Z3905⟩,⟨(R (R Z589 u28 28) u44 44),Z1723,(R u120 (R u114 Z2686 114) 120),Z4025⟩,⟨Z946,(R u37 Z1970 37),(R (R Z3104 u122 122) u128 128),Z946⟩,⟨(R u120 Z1217 120),(R Z2217 u123 123),Z3620,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1310 u28 28) u58 58),Z2265,Z3719⟩,⟨(R u65 Z447 65),Z1538,(R Z2432 u79 79),Z3938⟩,⟨(R Z723 u80 80),Z1800,(R u114 Z2796 114),Z4077⟩,⟨Z1039,(R u120 Z2047 120),(R (R Z3210 u122 122) u128 128),Z1039⟩⟩,⟨⟨(R u65 Z128 65),(R (R u91 Z1390 91) u123 123),(R u101 Z2313 101),Z3820⟩,⟨Z495,(R u15 Z1561 15),(R u114 Z2580 114),Z3984⟩,⟨(R u16 Z792 16),Z1867,Z2851,Z4113⟩,⟨(R u85 Z1107 85),(R u121 Z2096 121),Z3325,(R u85 Z1107 85)⟩⟩,⟨⟨Z180,Z1434,Z2356,Z3881⟩,⟨(R u15 Z519 15),(R Z1653 u80 80),Z2657,Z4006⟩,⟨Z897,(R u37 Z1913 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4156 u60 60)⟩,⟨(R u85 Z1170 85),(R Z2166 u122 122),Z3524,(R u85 Z1170 85)⟩⟩,⟨⟨(R u15 Z320 15),Z1507,Z2379,Z3918⟩,⟨Z606,(R u114 Z1752 114),(R u120 Z2690 120),Z4035⟩,⟨(R u91 Z979 91),(R u101 Z1988 101),(R u121 Z3132 121),(R u91 Z979 91)⟩,⟨(R u120 Z1221 120),(R Z2222 u123 123),Z3661,(R u120 Z1221 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z1227 120),Z2254,Z3670⟩,⟨(R Z400 u80 80),Z1516,Z2390,Z3925⟩,⟨Z615,(R u114 Z1758 114),(R u101 (R u85 Z2736 85) 101),(R Z4047 u60 60)⟩,⟨Z992,(R u101 Z1999 101),(R u121 Z3150 121),Z992⟩⟩,⟨⟨(R u65 Z68 65),Z1328,Z2270,Z3746⟩,⟨Z471,Z1543,Z2466,Z3944⟩,⟨(R u16 (R u15 Z781 15) 16),Z1814,Z2824,Z4086⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u120 Z2053 120),(R Z3237 u59 59),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z157,(R u91 Z1422 91),Z2332,Z3854⟩,⟨Z500,(R u91 Z1586 91),(R (R u114 Z2593 114) u122 122),Z3993⟩,⟨Z830,(R u37 Z1879 37),(R (R u120 Z2907 120) u128 128),Z4123⟩,⟨(R u85 Z1112 85),Z2112,Z3339,(R u85 Z1112 85)⟩⟩,⟨⟨Z185,Z1440,Z2365,Z3886⟩,⟨(R u91 Z546 91),(R (R Z1658 u80 80) u128 128),(R u120 Z2678 120),Z4014⟩,⟨(R u114 Z925 114),(R u101 Z1937 101),(R u121 Z2943 121),(R u114 Z925 114)⟩,⟨Z1193,(R (R Z2191 u44 44) u59 59),Z3566,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1245 57),Z2258,Z3708⟩,⟨(R Z404 u80 80),Z1527,(R u15 Z2400 15),Z3929⟩,⟨Z654,Z1771,Z2753,Z4067⟩,⟨(R Z1013 u28 28),Z2022,(R (R Z3181 u58 58) u64 64),(R Z1013 u28 28)⟩⟩,⟨⟨Z88,(R Z1338 u122 122),(R u37 Z2281 37),Z3763⟩,⟨Z479,Z1547,(R (R Z2484 u80 80) u128 128),Z3951⟩,⟨(R u16 (R u15 Z785 15) 16),(R Z1840 u44 44),(R u120 Z2837 120),Z4100⟩,⟨(R u85 Z1066 85),(R u120 Z2057 120),(R (R Z3260 u123 123) u128 128),(R u85 Z1066 85)⟩⟩,⟨⟨Z161,(R u91 Z1426 91),Z2342,Z3873⟩,⟨Z504,(R Z1603 u79 79),Z2630,Z3997⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1891 101),(R (R u120 Z2911 120) u128 128),Z4136⟩,⟨Z1154,(R (R Z2140 u44 44) u58 58),Z3433,Z1154⟩⟩,⟨⟨Z191,(R u85 Z1481 85),Z2369,Z3899⟩,⟨(R u91 Z558 91),(R u101 (R u65 Z1703 65) 101),Z2682,Z4019⟩,⟨Z930,Z1958,(R (R (R Z3100 u122 122) u123 123) u128 128),Z930⟩,⟨Z1214,Z2200,Z3614,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 (R u91 Z1274 91) 121),Z2262,Z3715⟩,⟨(R u65 Z441 65),Z1533,Z2413,Z3934⟩,⟨(R Z719 u80 80),Z1797,(R u120 (R u114 Z2792 114) 120),Z4072⟩,⟨Z1029,(R u120 Z2043 120),(R (R Z3205 u122 122) u128 128),Z1029⟩⟩,⟨⟨(R u65 Z118 65),(R u91 Z1375 91),(R u101 Z2307 101),Z3789⟩,⟨Z489,Z1552,Z2488,Z3981⟩,⟨(R u16 Z789 16),Z1855,(R u120 Z2841 120),Z4105⟩,⟨(R u85 Z1103 85),(R u57 Z2074 57),Z3318,(R u85 Z1103 85)⟩⟩,⟨⟨Z176,(R u91 Z1430 91),Z2348,Z3878⟩,⟨Z510,Z1633,(R Z2642 u123 123),Z4003⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2926 57),(R Z4151 u60 60)⟩,⟨(R u85 Z1166 85),Z2154,Z3512,(R u85 Z1166 85)⟩⟩,⟨⟨Z289,(R u85 Z1493 85),Z2373,Z3906⟩,⟨Z595,Z1727,(R u114 Z2687 114),(R Z4031 u60 60)⟩,⟨(R u91 Z967 91),Z1983,Z3105,(R u91 Z967 91)⟩,⟨(R u120 Z1218 120),(R Z2219 u123 123),Z3652,(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1311 u28 28) u58 58),Z2266,Z3721⟩,⟨(R u65 Z450 65),Z1539,(R Z2434 u79 79),Z3939⟩,⟨(R u16 (R u15 Z730 15) 16),Z1801,(R u114 Z2797 114),Z4078⟩,⟨Z1040,Z2048,Z3211,Z1040⟩⟩,⟨⟨(R u65 Z129 65),(R (R u91 Z1391 91) u123 123),(R u101 Z2316 101),Z3821⟩,⟨Z496,(R u15 Z1563 15),(R (R u114 Z2588 114) u122 122),Z3987⟩,⟨(R u16 Z793 16),Z1868,Z2858,Z4114⟩,⟨(R u85 Z1108 85),(R u121 Z2100 121),Z3327,(R u85 Z1108 85)⟩⟩,⟨⟨Z181,Z1436,Z2358,Z3882⟩,⟨(R u15 Z525 15),(R Z1654 u128 128),(R u120 (R u114 Z2674 114) 120),Z4008⟩,⟨Z920,(R u101 Z1932 101),(R u121 Z2939 121),(R Z4157 u60 60)⟩,⟨(R u85 Z1171 85),(R Z2167 u122 122),Z3539,(R u85 Z1171 85)⟩⟩,⟨⟨Z332,Z1511,Z2380,Z3920⟩,⟨Z607,Z1753,(R u120 Z2692 120),Z4037⟩,⟨(R u91 Z980 91),(R u101 Z1995 101),(R u121 Z3137 121),(R u91 Z980 91)⟩,⟨Z1222,Z2250,Z3663,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z1228 120),Z2255,Z3684⟩,⟨(R Z401 u80 80),Z1517,Z2394,Z3926⟩,⟨(R Z616 u80 80),Z1760,(R u101 (R u85 Z2742 85) 101),Z4048⟩,⟨(R Z1010 u28 28),(R u101 Z2000 101),Z3158,(R Z1010 u28 28)⟩⟩,⟨⟨(R u65 Z69 65),Z1331,Z2271,Z3749⟩,⟨Z472,Z1544,Z2472,Z3946⟩,⟨(R u16 (R u15 Z782 15) 16),Z1817,Z2825,Z4090⟩,⟨(R u85 Z1060 85),(R u120 Z2054 120),Z3257,(R u85 Z1060 85)⟩⟩,⟨⟨Z158,(R u91 Z1423 91),Z2335,Z3861⟩,⟨Z501,Z1588,(R Z2615 u59 59),Z3994⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R Z1888 u5 5) 37),(R u120 Z2908 120),Z4124⟩,⟨Z1128,Z2117,Z3341,Z1128⟩⟩,⟨⟨Z187,Z1446,Z2366,Z3895⟩,⟨Z547,(R u37 (R u1 Z1666 1) 37),(R u120 Z2679 120),Z4015⟩,⟨(R u114 Z927 114),(R u101 Z1938 101),(R u121 Z2944 121),(R u114 Z927 114)⟩,⟨Z1199,(R (R Z2193 u44 44) u59 59),Z3568,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 (R u91 Z1265 91) 121),Z2259,Z3710⟩,⟨(R Z405 u80 80),Z1529,(R u15 Z2401 15),Z3930⟩,⟨(R (R Z670 u69 69) u79 79),Z1773,(R (R Z2776 u50 50) u56 56),Z4068⟩,⟨Z1018,Z2029,(R Z3183 u58 58),Z1018⟩⟩,⟨⟨(R u65 Z115 65),(R Z1339 u122 122),(R u37 Z2287 37),Z3784⟩,⟨Z481,Z1548,(R (R Z2485 u80 80) u128 128),Z3952⟩,⟨(R u16 (R u15 Z786 15) 16),(R Z1842 u44 44),(R u120 Z2838 120),Z4102⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2064,(R (R Z3262 u123 123) u128 128),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z172,(R u91 Z1427 91),Z2343,Z3874⟩,⟨Z505,Z1606,Z2636,Z3998⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1894 101),(R u57 Z2923 57),(R Z4138 u60 60)⟩,⟨(R u85 Z1156 85),(R (R Z2141 u44 44) u58 58),Z3439,(R u85 Z1156 85)⟩⟩,⟨⟨Z284,(R u85 Z1482 85),Z2370,Z3900⟩,⟨(R Z560 u79 79),(R u101 (R u65 Z1704 65) 101),(R u120 (R u114 Z2684 114) 120),Z4021⟩,⟨Z936,(R u37 Z1959 37),(R (R (R Z3101 u122 122) u123 123) u128 128),Z936⟩,⟨(R u120 Z1215 120),Z2201,Z3615,(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 (R u91 Z1277 91) 121),Z2263,Z3716⟩,⟨(R u65 Z443 65),Z1536,Z2414,Z3935⟩,⟨(R Z720 u80 80),Z1798,(R u120 Z2794 120),Z4074⟩,⟨Z1036,(R u120 Z2045 120),(R (R Z3206 u122 122) u128 128),Z1036⟩⟩,⟨⟨(R u65 Z126 65),(R u91 Z1384 91),(R u101 Z2310 101),Z3810⟩,⟨Z491,Z1553,(R u121 (R u114 Z2516 114) 121),Z3982⟩,⟨(R u16 Z790 16),Z1865,(R u120 Z2842 120),(R Z4111 u60 60)⟩,⟨(R u85 Z1104 85),(R u57 Z2076 57),Z3321,(R u85 Z1104 85)⟩⟩,⟨⟨Z177,Z1431,Z2349,Z3879⟩,⟨Z512,Z1634,(R Z2644 u123 123),Z4004⟩,⟨Z883,(R u37 Z1907 37),(R u57 Z2927 57),Z4152⟩,⟨(R u85 Z1167 85),Z2158,Z3519,(R u85 Z1167 85)⟩⟩,⟨⟨Z291,Z1496,Z2374,Z3909⟩,⟨Z600,Z1749,(R u114 Z2688 114),Z4032⟩,⟨(R u91 Z970 91),(R u101 Z1985 101),(R u57 Z3106 57),(R u91 Z970 91)⟩,⟨Z1219,(R Z2220 u123 123),Z3653,Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1312 u28 28) u58 58),Z2267,Z3722⟩,⟨Z455,Z1540,Z2435,Z3941⟩,⟨(R u16 (R u15 Z731 15) 16),Z1808,(R u114 Z2798 114),Z4080⟩,⟨Z1041,(R u120 Z2049 120),(R (R Z3232 u59 59) u64 64),Z1041⟩⟩,⟨⟨(R u65 Z130 65),(R (R u91 Z1392 91) u123 123),(R u101 Z2317 101),Z3823⟩,⟨Z497,(R u91 Z1580 91),(R (R u114 Z2589 114) u122 122),Z3988⟩,⟨(R u16 Z794 16),Z1869,(R u120 Z2888 120),Z4115⟩,⟨(R u85 Z1109 85),(R u121 Z2102 121),Z3328,(R u85 Z1109 85)⟩⟩,⟨⟨Z182,Z1437,Z2359,Z3883⟩,⟨(R u15 Z530 15),(R (R Z1655 u80 80) u128 128),(R u114 Z2675 114),(R Z4011 u60 60)⟩,⟨(R u114 Z922 114),(R u101 Z1933 101),(R u121 Z2940 121),(R Z4165 u60 60)⟩,⟨Z1180,(R Z2168 u122 122),Z3545,Z1180⟩⟩,⟨⟨Z336,Z1512,Z2382,Z3921⟩,⟨(R Z612 u80 80),(R u114 Z1754 114),Z2693,Z4039⟩,⟨(R u91 Z982 91),(R u101 Z1996 101),(R u121 Z3138 121),(R u91 Z982 91)⟩,⟨(R u120 Z1223 120),Z2251,Z3665,(R u120 Z1223 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1229,Z2256,Z3696⟩,⟨Z402,Z1518,(R u15 Z2395 15),Z3927⟩,⟨(R Z617 u80 80),Z1765,(R u101 (R u85 Z2745 85) 101),Z4049⟩,⟨(R Z1011 u28 28),Z2011,(R (R Z3179 u58 58) u64 64),(R Z1011 u28 28)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1336 u122 122),Z2273,Z3756⟩,⟨Z475,Z1545,(R Z2482 u128 128),Z3948⟩,⟨(R u16 (R u15 Z783 15) 16),Z1818,(R Z2829 u56 56),(R Z4097 u60 60)⟩,⟨(R u85 Z1062 85),Z2055,(R (R Z3258 u123 123) u128 128),(R u85 Z1062 85)⟩⟩,⟨⟨Z159,(R u91 Z1424 91),Z2339,Z3866⟩,⟨Z502,(R u91 Z1592 91),(R Z2618 u59 59),Z3995⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1889 101),(R (R u120 Z2909 120) u128 128),(R Z4130 u60 60)⟩,⟨Z1129,Z2135,Z3412,Z1129⟩⟩,⟨⟨Z188,(R u21 Z1461 21),Z2367,Z3896⟩,⟨(R u91 Z548 91),(R u101 (R u65 Z1692 65) 101),(R u120 Z2680 120),Z4016⟩,⟨(R u114 Z928 114),(R u101 Z1939 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u114 Z928 114)⟩,⟨(R Z1206 u56 56),(R (R Z2194 u44 44) u59 59),Z3569,(R Z1206 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z1268 121),Z2260,Z3712⟩,⟨(R u65 Z434 65),Z1530,Z2409,Z3931⟩,⟨Z671,Z1774,(R u120 (R u114 Z2790 114) 120),Z4069⟩,⟨Z1025,(R Z2035 u56 56),Z3193,Z1025⟩⟩,⟨⟨(R u65 Z116 65),(R Z1340 u122 122),Z2299,Z3786⟩,⟨Z486,Z1549,(R (R Z2486 u80 80) u128 128),(R Z3958 u60 60)⟩,⟨(R u16 (R u15 Z787 15) 16),(R Z1843 u44 44),(R u120 Z2839 120),Z4103⟩,⟨Z1076,(R u57 Z2067 57),(R Z3263 u123 123),Z1076⟩⟩,⟨⟨Z173,(R u91 Z1428 91),Z2345,Z3875⟩,⟨Z506,(R u16 Z1609 16),Z2639,Z3999⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1895 101),(R u57 Z2924 57),Z4139⟩,⟨(R u85 Z1157 85),(R (R Z2143 u44 44) u58 58),Z3508,(R u85 Z1157 85)⟩⟩,⟨⟨Z287,(R u85 Z1488 85),Z2371,Z3903⟩,⟨Z565,Z1712,(R u120 (R u114 Z2685 114) 120),Z4022⟩,⟨Z943,(R u37 Z1961 37),(R (R Z3102 u122 122) u123 123),Z943⟩,⟨Z1216,Z2203,Z3619,Z1216⟩⟩⟩,⟨⟨⟨Z35,Z1288,Z2264,Z3718⟩,⟨(R u65 Z446 65),Z1537,Z2416,(R Z3937 u60 60)⟩,⟨(R Z721 u80 80),Z1799,(R u120 Z2795 120),(R Z4076 u60 60)⟩,⟨Z1037,Z2046,(R (R Z3207 u122 122) u128 128),Z1037⟩⟩,⟨⟨(R u65 Z127 65),(R (R u91 Z1389 91) u123 123),(R u101 Z2311 101),Z3813⟩,⟨Z492,(R u15 Z1556 15),(R u114 Z2579 114),Z3983⟩,⟨(R u16 Z791 16),Z1866,Z2850,Z4112⟩,⟨(R u85 Z1106 85),(R u121 Z2093 121),Z3322,(R u85 Z1106 85)⟩⟩,⟨⟨Z178,Z1433,Z2353,Z3880⟩,⟨(R u15 Z517 15),Z1643,Z2647,Z4005⟩,⟨Z894,(R u37 Z1908 37),(R u57 Z2928 57),Z4153⟩,⟨(R u85 Z1168 85),(R Z2164 u122 122),Z3521,(R u85 Z1168 85)⟩⟩,⟨⟨(R u15 Z309 15),Z1500,Z2375,(R Z3915 u60 60)⟩,⟨Z605,(R u114 Z1750 114),(R u114 Z2689 114),Z4033⟩,⟨(R u91 Z971 91),(R u101 Z1986 101),(R u57 Z3111 57),(R u91 Z971 91)⟩,⟨Z1220,(R Z2221 u123 123),Z3656,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1314 u28 28) u58 58),Z2268,Z3724⟩,⟨Z459,Z1541,(R (R Z2456 u44 44) u64 64),Z3942⟩,⟨(R u16 (R u15 Z778 15) 16),Z1811,Z2806,Z4082⟩,⟨(R u21 Z1044 21),(R u120 Z2051 120),(R (R Z3234 u59 59) u64 64),(R u21 Z1044 21)⟩⟩,⟨⟨Z141,(R (R u91 Z1393 91) u123 123),(R u101 Z2320 101),Z3830⟩,⟨Z498,Z1583,(R (R u114 Z2591 114) u122 122),Z3989⟩,⟨(R u16 Z795 16),Z1870,(R u120 Z2889 120),(R Z4121 u60 60)⟩,⟨(R u85 Z1110 85),(R u121 Z2106 121),Z3333,(R u85 Z1110 85)⟩⟩,⟨⟨Z183,Z1438,Z2361,Z3884⟩,⟨(R u91 Z541 91),(R (R Z1656 u80 80) u128 128),(R u114 Z2676 114),(R Z4012 u60 60)⟩,⟨Z923,(R u101 Z1934 101),(R u121 Z2941 121),(R Z4166 u60 60)⟩,⟨Z1182,(R Z2169 u122 122),Z3563,Z1182⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1513,Z2388,Z3922⟩,⟨(R Z613 u80 80),(R u114 Z1755 114),(R u37 (R u21 Z2710 21) 37),Z4040⟩,⟨Z985,(R u101 Z1997 101),(R u121 Z3143 121),Z985⟩,⟨(R u120 Z1224 120),Z2252,Z3666,(R u120 Z1224 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
