import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2507515 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17046986878) (lf 57349) (lf 57349)) (lf 385069) (lf 12175328519692063703106) (lf 132507192107241)) (node (node (lf 9887797121270329483268) (lf 16912449608) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11215841098488869093392) (lf 132505178595473) (lf 2089087)) (node (lf 1319063) (lf 12416639145) (lf 52232909938719) (lf 3326251)) (node (lf 55528894341157) (lf 12819308721) (lf 1925227) (lf 131951059927056))) (node (node (node (lf 1089541) (lf 12080144436) (lf 1089541) (lf 1089541)) (lf 1925307) (lf 7315497029) (lf 811091)) (node (node (lf 26940249612297) (lf 17046683744) (lf 26940249612297) (lf 26940249612297)) (lf 8855234388183685070992) (lf 120960373522580) (lf 9445881521099733975230)) (node (lf 1286173) (lf 12550824091) (lf 1859683) (lf 3342661)) (node (lf 1368103) (lf 1153025970560958624) (lf 68726792429645) (lf 15771861020))) (node (node (node (lf 1543577607) (lf 12214599734) (lf 1543577607) (lf 1543577607)) (lf 15906218149) (lf 6375989319) (lf 17114783927)) (node (node (lf 12013756563) (lf 17046683755) (lf 12013756563) (lf 12013756563)) (lf 32988906012708) (lf 16846135515) (lf 3326211)) (node (lf 34636831121431) (lf 139100906021045) (lf 1044961022799544484) (lf 3211615)) (node (lf 127004935774343) (lf 11953940561512599404548) (lf 9298226494919463764140) (lf 876574))) (node (node (node (lf 1122313) (lf 15436636262) (lf 1122313) (lf 1122313)) (lf 11879702671) (lf 1712209) (lf 2072701)) (node (lf 12147990677) (lf 34088551858198) (lf 14832853149) (lf 3244321)) (node (lf 1335331) (lf 69823216672799) (lf 128108608413863) (lf 3187075)) (node (lf 26391030841352) (lf 98531217821735768159698950) (lf 140203907735727) (lf 704547)))) (node (node (node (node (lf 286739) (lf 13087604776) (lf 286739) (lf 286739)) (lf 876591) (lf 1925325) (lf 132507057856689)) (node (node (lf 112710479126669) (lf 15435874390) (lf 112710479126669) (lf 112710479126669)) (lf 11879702673) (lf 6107619411) (lf 69827176546398)) (node (lf 1515669) (lf 1515689) (lf 69825364353055) (lf 3244349)) (node (lf 99517413531813) (lf 17248542881) (lf 1007723) (lf 10469269532))) (node (node (node (lf 2483200005) (lf 12080382004) (lf 2483200005) (lf 2483200005)) (lf 4094042157) (lf 15906513101) (lf 2056439)) (node (node (lf 7674566190327676371080) (lf 131956697071716) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3557187603) (lf 52232641372183) (lf 141304359002353)) (node (lf 33537319477269) (lf 33539064504349) (lf 8634112179769926238370) (lf 3195211)) (node (lf 56628540153895) (lf 581699) (lf 110016824868412175078228012) (lf 286750))) (node (node (node (lf 4764917767) (lf 15772074038) (lf 4764917767) (lf 4764917767)) (lf 1433647) (lf 7449731087) (lf 8523849851)) (node (node (lf 29139004465157) (lf 139654889193596) (lf 29139004465157) (lf 29139004465157)) (lf 32988905898004) (lf 9224371956933029675162) (lf 3178765)) (node (lf 52231030431767) (lf 12684992669) (lf 61029808365639) (lf 3309923)) (node (lf 6715398561535624495238) (lf 1026932878448541828) (lf 62129856897071) (lf 17046683678))) (node (node (node (lf 40133315338245) (lf 16107724912) (lf 40133315338245) (lf 40133315338245)) (lf 16040452263) (lf 53331750412305) (lf 68726792364093)) (node (lf 47830836371475) (lf 105015642841255) (lf 1135028616763637916) (lf 3227941)) (node (lf 811043) (lf 12819325111) (lf 8781695141208057757862) (lf 10939924496)) (node (lf 128104447402149) (lf 126457193447558) (lf 140203773255855) (lf 15301640227)))) (node (node (node (node (lf 1335429) (lf 125355600674856) (lf 1335429) (lf 1335429)) (lf 1433773) (lf 1794243) (lf 9445818464107210014896)) (node (node (lf 918828892453707908) (lf 16912449622) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030833321) (lf 1794259) (lf 572024230268092478)) (node (lf 828750302433935496) (lf 4228341811) (lf 53332690051105) (lf 3244351)) (node (lf 125906229469349) (lf 17248526513) (lf 2056427) (lf 100066027552796))) (node (node (node (lf 9463472261) (lf 15772057652) (lf 9463472261) (lf 9463472261)) (lf 7315365933) (lf 13758931085) (lf 2056419)) (node (node (lf 1204243) (lf 15772467302) (lf 1204243) (lf 1204243)) (lf 12550840499) (lf 51682885550102) (lf 141304291885296)) (node (lf 51131384602653) (lf 68723570810925) (lf 59380406698020) (lf 3342667)) (node (lf 88858040197222780681601030) (lf 1630403) (lf 139104396091597) (lf 12214255646))) (node (node (node (lf 13355786375) (lf 589891) (lf 13355786375) (lf 13355786375)) (lf 4228243495) (lf 16040730831) (lf 8523833403)) (node (lf 12147925139) (lf 846777897163571348) (lf 68725718605853) (lf 3277077)) (node (lf 53328528793629) (lf 139100905971869) (lf 60480052543558) (lf 3342701)) (node (lf 26940786663461) (lf 43435608825863) (lf 69826438291503) (lf 12080930868))) (node (node (node (lf 9740205138888510980100) (lf 17047249022) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 8781505959783715618958) (lf 53331750395921) (lf 68726725247036)) (node (lf 47832447049751) (lf 9076653869361651925142) (lf 53332690034719) (lf 3227943)) (node (lf 1859747) (lf 17114325167) (lf 132506789404901) (lf 13087408144)) (node (lf 128105521225897) (lf 43985364631620) (lf 62129856946257) (lf 1925155)))) (node (node (node (node (lf 1597575) (lf 131952670539816) (lf 1597575) (lf 1597575)) (lf 1433763) (lf 5436448837) (lf 9445818463007429755056)) (node (node (lf 113811198697607) (lf 876640) (lf 113811198697607) (lf 113811198697607)) (lf 11879653521) (lf 14161584277) (lf 140204578824383)) (node (lf 102265051635858) (lf 12685107355) (lf 436900847076114464) (lf 3195205)) (node (lf 125906229436549) (lf 855787295642878112) (lf 62129722662957) (lf 10469769244))) (node (node (node (lf 13221601413) (lf 12214362166) (lf 13221601413) (lf 13221601413)) (lf 11879686285) (lf 1695823) (lf 1859763)) (node (node (lf 3422740499) (lf 16107044971) (lf 3422740499) (lf 3422740499)) (lf 1482805) (lf 8255152219) (lf 3227907)) (node (lf 6936696433977169445004) (lf 11658900734477227884572) (lf 130307766132901) (lf 3277139)) (node (lf 96218610196615) (lf 55530505183301) (lf 139104127590573) (lf 704542))) (node (node (node (lf 11208417415) (lf 786499) (lf 11208417415) (lf 11208417415)) (lf 7449600047) (lf 13893165199) (lf 16980598971)) (node (lf 12147925125) (lf 1499191) (lf 68725718491165) (lf 3277083)) (node (lf 10805813393) (lf 69823216705591) (lf 131407277777123) (lf 3285391)) (node (lf 216195324652584968) (lf 56630687948871) (lf 140203907735783) (lf 1335363))) (node (node (node (lf 92918464454789) (lf 15435874376) (lf 92918464454789) (lf 92918464454789)) (lf 62125695688721) (lf 62127843385361) (lf 1153060609606910140)) (node (lf 12282159251) (lf 12416639157) (lf 69825498701903) (lf 3195179)) (node (lf 29139809902597) (lf 12819341497) (lf 131957033582820) (lf 125353990062096)) (node (lf 8560081976655523119240) (lf 43985364615176) (lf 62129789829200) (lf 16107462768))))) (node (node (node (node (node (lf 155653) (lf 98967321215016) (lf 155653) (lf 155653)) (lf 368675) (lf 1695949) (lf 141303419363565)) (node (node (lf 86321394720901) (lf 17046683720) (lf 86321394720901) (lf 86321394720901)) (lf 11216124826914795126800) (lf 131955422773452) (lf 69827243663455)) (node (lf 1237129) (lf 12416622761) (lf 69825364418639) (lf 3178801)) (node (lf 55528894275589) (lf 17248542905) (lf 893035) (lf 138548129792016))) (node (node (node (lf 1409359877) (lf 13087703092) (lf 1409359877) (lf 1409359877)) (lf 1053944579064430754) (lf 7315628109) (lf 811059)) (node (node (lf 44532435656713) (lf 126459138850916) (lf 44532435656713) (lf 44532435656713)) (lf 1466419) (lf 52232641470535) (lf 9445881521099197104318)) (node (lf 18143888236565) (lf 16845856923) (lf 6913040483) (lf 3211591)) (node (lf 30239724216359) (lf 1153024871049330848) (lf 68726792429613) (lf 131951865233436))) (node (node (node (lf 2617319431) (lf 125356540198966) (lf 2617319431) (lf 2617319431)) (lf 15906349229) (lf 7449731143) (lf 16577781943)) (node (node (lf 7748434236364146507923) (lf 17047576702) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 32988906012692) (lf 14832853147) (lf 3350935)) (node (lf 52229017165847) (lf 12685058221) (lf 1062975421309026468) (lf 3318163)) (node (lf 127005875364007) (lf 15369609413) (lf 1957999) (lf 1925150))) (node (node (node (lf 40133315338247) (lf 1925187) (lf 40133315338247) (lf 40133315338247)) (lf 16040468655) (lf 53331750412361) (lf 68727732019293)) (node (lf 12147925125) (lf 30239925518358) (lf 16980353229) (lf 3293473)) (node (lf 303139) (lf 69823216607263) (lf 131407143297191) (lf 3219847)) (node (lf 26391030824968) (lf 127007486173319) (lf 132507191861423) (lf 1335382)))) (node (node (node (node (lf 9518817198302440767492) (lf 11274879016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483363) (lf 1695939) (lf 141303419347121)) (node (node (lf 95118293049477) (lf 876630) (lf 95118293049477) (lf 95118293049477)) (lf 16174686383) (lf 5839151123) (lf 69827176546366)) (node (lf 1319049) (lf 1531963) (lf 105785658228184424664121374) (lf 3277117)) (node (lf 95119098552453) (lf 12685090993) (lf 1941739) (lf 10940022812))) (node (node (node (lf 4630683653) (lf 125356405981236) (lf 4630683653) (lf 4630683653)) (lf 7315267629) (lf 14027432077) (lf 2023651)) (node (node (lf 7674638256168252850316) (lf 138553766936676) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3959873587) (lf 51682885648454) (lf 17249067261)) (node (lf 51129505521685) (lf 68723570860085) (lf 1876069) (lf 3244363)) (node (lf 56627600613383) (lf 680003) (lf 139104396091621) (lf 1335326))) (node (node (node (lf 4765048839) (lf 131953610063926) (lf 4765048839) (lf 4765048839)) (lf 3288719399) (lf 4058707078566841466894) (lf 8389615707)) (node (lf 1243008891726479364) (lf 103915996995749) (lf 1810525) (lf 3326221)) (node (lf 3468132018089646800910) (lf 16980091053) (lf 61029808365607) (lf 3342691)) (node (lf 8486285992611741450374) (lf 1630279) (lf 69826572574799) (lf 11274616867))) (node (node (node (lf 40134925950981) (lf 16912449603) (lf 40134925950981) (lf 40134925950981)) (lf 12819226767) (lf 53331750395977) (lf 68727664902236)) (node (lf 47832446984211) (lf 105015642742935) (lf 1826911) (lf 3260709)) (node (lf 1351843) (lf 17114325179) (lf 9076843046387410583718) (lf 92368640737296)) (node (lf 128104984289447) (lf 44535120453701) (lf 8855513644349823500462) (lf 15302156388)))) (node (node (node (node (lf 1597573) (lf 126455112319016) (lf 1597573) (lf 1597573)) (lf 1417379) (lf 1925339) (lf 8892402629997261095088)) (node (node (lf 1171471) (lf 17046683734) (lf 1171471) (lf 1171471)) (lf 11879686289) (lf 1728659) (lf 141304358887647)) (node (lf 1269787) (lf 8254906427) (lf 53332689952801) (lf 3277119)) (node (lf 125905424130181) (lf 17248526497) (lf 1941613) (lf 13087506460))) (node (node (node (lf 11074084997) (lf 131953475846196) (lf 11074084997) (lf 11074084997)) (lf 7315234829) (lf 15906611405) (lf 2056403)) (node (node (lf 1543675923) (lf 131956831289446) (lf 1543675923) (lf 1543675923)) (lf 12148170899) (lf 1794139) (lf 3162371)) (node (lf 51131384569877) (lf 68723570810909) (lf 55531914428452) (lf 3178833)) (node (lf 88859811084653856798556166) (lf 1728707) (lf 139104396091565) (lf 548894))) (node (node (node (lf 10134610055) (lf 1597512) (lf 10134610055) (lf 10134610055)) (lf 3154436111) (lf 14027448463) (lf 8255135803)) (node (lf 10537312389) (lf 828761849185206420) (lf 68725987057741) (lf 3211543)) (node (lf 53328528793617) (lf 9298010295745849426076) (lf 60480052543526) (lf 3162479)) (node (lf 22542605918217) (lf 56630687899719) (lf 110620845065368920025317422) (lf 12214255651))) (node (node (node (lf 9731907719) (lf 704584) (lf 9731907719) (lf 9731907719)) (lf 1450033) (lf 62127843418129) (lf 139105067180221)) (node (lf 47832446984199) (lf 9076626847213796245654) (lf 53332690001999) (lf 3309863)) (node (lf 1351717) (lf 140200551866551) (lf 128108608659625) (lf 9664266256)) (node (lf 128104984289417) (lf 360328107062231048) (lf 62129856946225) (lf 1335403)))) (node (node (node (node (lf 1335443) (lf 138549740404776) (lf 1335443) (lf 1335443)) (lf 1532079) (lf 6241787981) (lf 1007715)) (node (node (lf 113259362508934) (lf 1925216) (lf 113259362508934) (lf 113259362508934)) (lf 16174686377) (lf 1810629) (lf 140203773386943)) (node (lf 119857237680274) (lf 16845873339) (lf 53332622934048) (lf 3227973)) (node (lf 6641602578041397330052) (lf 1153025970829459632) (lf 68727060930637) (lf 125354795368476))) (node (node (node (lf 11074183301) (lf 13087719478) (lf 11074183301) (lf 11074183301)) (lf 15906250925) (lf 5436465223) (lf 1728691)) (node (node (lf 5570224147) (lf 16108052592) (lf 5570224147) (lf 5570224147)) (lf 33538661834789) (lf 6376087635) (lf 3252619)) (node (lf 8117288054694580748428) (lf 12685107381) (lf 130307497435301) (lf 3178845)) (node (lf 127005338443943) (lf 42336097181701) (lf 130307497500845) (lf 786462))) (node (node (node (lf 13355901063) (lf 1597536) (lf 13355901063) (lf 13355901063)) (lf 4058562945784431820814) (lf 16040845519) (lf 17114816731)) (node (lf 1220741) (lf 34638307680279) (lf 12839366271999406604316) (lf 3326235)) (node (lf 1319069) (lf 69823216705567) (lf 131407277777095) (lf 3309935)) (node (lf 26391030841380) (lf 47834057990151) (lf 132507192058063) (lf 1597603))) (node (node (node (lf 11342520453) (lf 876616) (lf 11342520453) (lf 11342520453)) (lf 26941055115281) (lf 62128917192721) (lf 1153060609606779068)) (node (lf 12282159239) (lf 12416639157) (lf 53332689936415) (lf 3244331)) (node (lf 55528894308389) (lf 12819341489) (lf 128108541542568) (lf 126453501706256)) (node (lf 8560118005452542083208) (lf 647245) (lf 62129789829168) (lf 16912449571))))) (node (node (node (node (node (lf 286725) (lf 100066832859176) (lf 286725) (lf 286725)) (lf 483373) (lf 1679555) (lf 132507192107185)) (node (node (lf 95117487743109) (lf 786518) (lf 95117487743109) (lf 95117487743109)) (lf 11879702697) (lf 114912791199888) (lf 69827243532351)) (node (lf 1515671) (lf 1515701) (lf 52232641437727) (lf 3260721)) (node (lf 88255274378863047984037892) (lf 12819243169) (lf 909419) (lf 139647641436176))) (node (node (node (lf 2483101701) (lf 12080185396) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 7315496973) (lf 679987)) (node (node (lf 97316510998665) (lf 15301697636) (lf 97316510998665) (lf 97316510998665)) (lf 3691421747) (lf 52232641470487) (lf 9445881518900173848766)) (node (lf 33537319477275) (lf 9224227824150620029082) (lf 106993846205060452603936802) (lf 3227975)) (node (lf 56628003282983) (lf 1597507) (lf 110016382146554406048989228) (lf 138548935098396))) (node (node (node (lf 4764803079) (lf 126456051843126) (lf 4764803079) (lf 4764803079)) (lf 15906218125) (lf 5302181903) (lf 139654554501302)) (node (node (lf 1220629) (lf 138554572243056) (lf 1220629) (lf 1220629)) (lf 29140413874196) (lf 14967070875) (lf 3178761)) (node (lf 52231030448159) (lf 12685058205) (lf 1062977070777794724) (lf 3195235)) (node (lf 127005338427527) (lf 13758931077) (lf 69826572574823) (lf 16107044894))) (node (node (node (lf 40134925950983) (lf 1597547) (lf 40134925950983) (lf 40134925950983)) (lf 12819226791) (lf 62127843434569) (lf 68727732019261)) (node (lf 1237015) (lf 34088551759894) (lf 14832738461) (lf 3326241)) (node (lf 319523) (lf 11732412989545260630046) (lf 9076870068535266394310) (lf 85771570872336)) (node (lf 97318121824421) (lf 126457663250626) (lf 140203773452495) (lf 786467)))) (node (node (node (node (lf 1106053) (lf 11274993704) (lf 1106053) (lf 1106053)) (lf 876603) (lf 1794255) (lf 141303419314385)) (node (node (lf 918828891648401540) (lf 1925206) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686313) (lf 6107586579) (lf 69827176415294)) (node (lf 1515681) (lf 4228358203) (lf 14967062734) (lf 3162431)) (node (lf 125905692598437) (lf 17248526521) (lf 1958123) (lf 92369446043676))) (node (node (node (lf 4630814725) (lf 126455917625396) (lf 4630814725) (lf 4630814725)) (lf 4094009381) (lf 14832738501) (lf 2023635)) (node (node (lf 7674638256168252850312) (lf 139653278580836) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3691405331) (lf 51682885648406) (lf 17249067249)) (node (lf 33537319477261) (lf 68723570860061) (lf 59930162274341) (lf 3260747)) (node (lf 56628540203047) (lf 811075) (lf 132507057823949) (lf 11274616862))) (node (node (node (lf 10134560903) (lf 138550679928886) (lf 10134560903) (lf 10134560903)) (lf 4228259887) (lf 14027448519) (lf 8389615675)) (node (lf 12147925139) (lf 99517816152213) (lf 68725987057755) (lf 3178773)) (node (lf 1318945) (lf 16980091037) (lf 56631493189671) (lf 3178861)) (node (lf 8486322024707295297670) (lf 47834058006599) (lf 69826572574767) (lf 11275624488))) (node (node (node (lf 40134926016521) (lf 16913031292) (lf 40134926016521) (lf 40134926016521)) (lf 16040583343) (lf 62127843418185) (lf 68727664902204)) (node (lf 30238650327047) (lf 7010591510958326464662) (lf 53332690034775) (lf 3309861)) (node (lf 1368227) (lf 12819292335) (lf 9076870068535266164902) (lf 98965710602256)) (node (lf 128104984289445) (lf 44535120453641) (lf 9372026984762365821102) (lf 15435874339)))) (node (node (node (node (lf 1204359) (lf 11275165736) (lf 1204359) (lf 1204359)) (lf 1532077) (lf 1053962173398220994) (lf 9445818464107209818288)) (node (node (lf 96216999387271) (lf 15301640288) (lf 96216999387271) (lf 96216999387271)) (lf 16174686381) (lf 1810643) (lf 141304358887615)) (node (lf 32437673631771) (lf 4501284810151336230938) (lf 53332555735073) (lf 3350935)) (node (lf 125906229502117) (lf 17248493745) (lf 68727060930661) (lf 10469572636))) (node (node (node (lf 13221568645) (lf 138550545711156) (lf 13221568645) (lf 13221568645)) (lf 11879686309) (lf 14832738445) (lf 2056371)) (node (node (lf 3422724115) (lf 138553901154406) (lf 3422724115) (lf 3422724115)) (lf 12550856883) (lf 6376104027) (lf 3187075)) (node (lf 2213753419977885646860) (lf 68723570745373) (lf 59380406452260) (lf 3293521)) (node (lf 88859811120685952352403462) (lf 1859779) (lf 132507057627309) (lf 1597470))) (node (node (node (lf 11208351879) (lf 704579) (lf 11208351879) (lf 11208351879)) (lf 7449468967) (lf 14966972615) (lf 17114833147)) (node (lf 12147990677) (lf 846776247694688404) (lf 53332555702301) (lf 3277079)) (node (lf 53328528777233) (lf 1564735) (lf 56631426072614) (lf 3211631)) (node (lf 26940786663433) (lf 47833655336967) (lf 110621361578709332567638062) (lf 12215148598))) (node (node (node (lf 11342520455) (lf 786504) (lf 11342520455) (lf 11342520455)) (lf 26941189333009) (lf 62128917192777) (lf 139104127525053)) (node (lf 10256632915856606773254) (lf 9076653869361651826838) (lf 69825498701911) (lf 3326247)) (node (lf 29140078370853) (lf 140200551833775) (lf 132506789404841) (lf 9664380944)) (node (lf 6789194545579406164104) (lf 40136872591368) (lf 62129856716849) (lf 1925283)))) (node (node (node (node (lf 1597587) (lf 139649252048936) (lf 1597587) (lf 1597587)) (lf 1925295) (lf 7315529805) (lf 1007699)) (node (node (lf 113261375774854) (lf 16107044960) (lf 113261375774854) (lf 113261375774854)) (lf 132503030800529) (lf 1810581) (lf 9445881521099734106334)) (node (lf 119859250954395) (lf 12819325083) (lf 53332622835744) (lf 3260741)) (node (lf 8412490009117514285188) (lf 1153025970829459616) (lf 68727060930605) (lf 126454307012636))) (node (node (node (lf 13221798021) (lf 12214403126) (lf 13221798021) (lf 13221798021)) (lf 12684992677) (lf 6376005711) (lf 1126035161941164210)) (node (node (lf 10134659219) (lf 16912449643) (lf 10134659219) (lf 10134659219)) (lf 33538661834773) (lf 4501428942933745877018) (lf 3260675)) (node (lf 8117414157133615939732) (lf 12685107357) (lf 1062977070778040516) (lf 3277149)) (node (lf 100616656707719) (lf 55530236715013) (lf 8855504637150434525356) (lf 15301640222))) (node (node (node (lf 13356032135) (lf 15301640259) (lf 13356032135) (lf 13356032135)) (lf 11879702695) (lf 14966972559) (lf 17114816699)) (node (lf 1482901) (lf 34638307581975) (lf 12839492372788972978204) (lf 3178785)) (node (lf 10805813393) (lf 34638307647519) (lf 131407277777063) (lf 3342703)) (node (lf 216195324652584968) (lf 56630687883271) (lf 132507192058031) (lf 589859))) (node (node (node (lf 11342585993) (lf 1925192) (lf 11342585993) (lf 11342585993)) (lf 62125695672361) (lf 101553901283135817486237712) (lf 1139548160517701820)) (node (lf 100065692762246) (lf 12416639145) (lf 69825498701855) (lf 3260715)) (node (lf 55528088969221) (lf 12819341473) (lf 131957033582760) (lf 9664552976)) (node (lf 8560118009301034123400) (lf 745551) (lf 62129789599792) (lf 16912769148))))) (node (node (node (node (node (lf 155655) (lf 11274838056) (lf 155655) (lf 155655)) (lf 385059) (lf 1794253) (lf 141303419347177)) (node (node (lf 95118293082253) (lf 15301640278) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849705) (lf 1728595) (lf 69826438225983)) (node (lf 1319061) (lf 12416622761) (lf 69825364418591) (lf 3178813)) (node (lf 88255274414894044026257412) (lf 17248542897) (lf 876643) (lf 10469228572))) (node (node (node (lf 4630585349) (lf 12080300084) (lf 4630585349) (lf 4630585349)) (lf 3288703013) (lf 3984911095072614285324) (lf 67076786634802)) (node (node (lf 6493974569610265067656) (lf 15772450916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959857203) (lf 47834326425623) (lf 9408965512754617893054)) (node (lf 51129237069845) (lf 1548349) (lf 15504023779) (lf 3162443)) (node (lf 30239321546759) (lf 565315) (lf 110016824881924623630434348) (lf 139648446742556))) (node (node (node (lf 2617434119) (lf 12214689846) (lf 2617434119) (lf 2617434119)) (lf 8707709976289488437388) (lf 7449862223) (lf 2056315)) (node (node (lf 29139004465171) (lf 139654083887216) (lf 29139004465171) (lf 29139004465171)) (lf 270245118056103956) (lf 16846119067) (lf 3211529)) (node (lf 34636696870935) (lf 16980091061) (lf 1892455) (lf 3228003)) (node (lf 127005875298439) (lf 15369543813) (lf 62129856897103) (lf 16912449566))) (node (node (node (lf 22541129293829) (lf 1925315) (lf 22541129293829) (lf 22541129293829)) (lf 11745419407) (lf 62128917192783) (lf 68727731888189)) (node (lf 30238650327059) (lf 101717107859607) (lf 16980353181) (lf 3178789)) (node (lf 417827) (lf 11732696719070832476190) (lf 9076870068535266394278) (lf 9663922192)) (node (lf 101716168335525) (lf 113263053914246) (lf 140203773452463) (lf 1335392)))) (node (node (node (node (lf 1204357) (lf 11275075624) (lf 1204357) (lf 1204357)) (lf 10994736881380318609442) (lf 1925327) (lf 141303419314353)) (node (node (lf 918828892453732493) (lf 16107044950) (lf 918828892453732493) (lf 918828892453732493)) (lf 97318390276241) (lf 12470404365078690807826) (lf 69826371108926)) (node (lf 1515657) (lf 4094124083) (lf 53332690051153) (lf 3211583)) (node (lf 99517145063557) (lf 12685025441) (lf 1925347) (lf 98966515908636))) (node (node (node (lf 2508919334607006007301) (lf 12080472116) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 7315234853) (lf 15906480325) (lf 2023603)) (node (node (lf 7674638256168252833928) (lf 15435915366) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282405043) (lf 47834259308566) (lf 17249050865)) (node (lf 51129505521677) (lf 33538661785629) (lf 59380406698052) (lf 3293515)) (node (lf 56628540137479) (lf 1614019) (lf 132507057823917) (lf 12080021534))) (node (node (node (lf 11208302727) (lf 139650191573046) (lf 11208302727) (lf 11208302727)) (lf 7449485359) (lf 14966989007) (lf 8523833435)) (node (lf 1220755) (lf 846777897163571364) (lf 53332555816989) (lf 3227925)) (node (lf 18144022470673) (lf 139100905971885) (lf 61029808136231) (lf 3309933)) (node (lf 1384489) (lf 56630151028807) (lf 69826438291535) (lf 12080021539))) (node (node (node (lf 9740061023700435124228) (lf 17046683715) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16040452239) (lf 62128917192781) (lf 68727664771132)) (node (lf 47830836371463) (lf 9076653869361651925158) (lf 69825498701915) (lf 3211559)) (node (lf 1466531) (lf 17114325175) (lf 9076870067985174806694) (lf 100065222246416)) (node (lf 128104447385737) (lf 44535120437257) (lf 1974385) (lf 15436374118)))) (node (node (node (node (lf 1335431) (lf 15771959336) (lf 1335431) (lf 1335431)) (lf 1925293) (lf 1679437) (lf 9445818464106941382832)) (node (node (lf 113811198713999) (lf 15435874400) (lf 113811198713999) (lf 113811198713999)) (lf 132503030833297) (lf 1728661) (lf 141304358756543)) (node (lf 10404369013426501148690) (lf 12685107379) (lf 53332622934096) (lf 3178821)) (node (lf 125905692565637) (lf 17248428193) (lf 62129722662989) (lf 10469687324))) (node (node (node (lf 11074117765) (lf 139650057355316) (lf 11074117765) (lf 11074117765)) (lf 12685025453) (lf 15906480269) (lf 1859795)) (node (node (lf 5570207763) (lf 139653412798566) (lf 5570207763) (lf 5570207763)) (lf 12282388627) (lf 6241869907) (lf 3195139)) (node (lf 3394471143134332141580) (lf 11658617006051033448476) (lf 130307766132933) (lf 3162451)) (node (lf 100617059377319) (lf 1613893) (lf 139104127590605) (lf 589854))) (node (node (node (lf 13355835527) (lf 1597526) (lf 13355835527) (lf 13355835527)) (lf 4228243471) (lf 16040714439) (lf 16980599003)) (node (lf 1286293) (lf 846777897163456660) (lf 68725987057693) (lf 3326231)) (node (lf 1297054836638056464) (lf 34638576148511) (lf 60480052314150) (lf 3244399)) (node (lf 26940786647049) (lf 56629748359175) (lf 110621361574202983892762670) (lf 1597475))) (node (node (node (lf 9731907717) (lf 15301640264) (lf 9731907717) (lf 9731907717)) (lf 62125695688745) (lf 53331750363153) (lf 1153060609606910172)) (node (lf 10256777031044682629126) (lf 9076653868811560468630) (lf 53332690001951) (lf 3162411)) (node (lf 55528357437477) (lf 1144019321196298414) (lf 132506789388457) (lf 9664462864)) (node (lf 8560118009301034123428) (lf 43985364631560) (lf 62129722499121) (lf 16107044899)))) (node (node (node (node (lf 873787397950718084) (lf 100067638165556) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532067) (lf 6241755205) (lf 1007667)) (node (node (lf 1187857) (lf 16912449632) (lf 1187857) (lf 1187857)) (lf 16174686353) (lf 14832672917) (lf 9445881521099734106302)) (node (lf 119859250946194) (lf 16845889723) (lf 53332488618016) (lf 3293509)) (node (lf 8412526040113556504708) (lf 1153025970829394080) (lf 62129722466349) (lf 10469859356))) (node (node (node (lf 7231862348606289805445) (lf 12214517814) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11611185293) (lf 7449747535) (lf 17114783975)) (node (node (lf 10403111059) (lf 16913358972) (lf 10403111059) (lf 10403111059)) (lf 33538661720085) (lf 14967087323) (lf 3293443)) (node (lf 8117414157133615890572) (lf 16980091067) (lf 1062977070778040484) (lf 3342685)) (node (lf 127005875314855) (lf 11953832472922519257092) (lf 9298240007368015970476) (lf 15435874334))) (node (node (node (lf 7305658333200028598407) (lf 15302418532) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819243183) (lf 16040714383) (lf 9372081034554964132026)) (node (lf 10537312389) (lf 34088551858214) (lf 16980353243) (lf 3211553)) (node (lf 1319057) (lf 69823216672815) (lf 135805324288167) (lf 3252619)) (node (lf 22542538801160) (lf 98531217785703672605851654) (lf 140203907735759) (lf 1335368))) (node (node (node (lf 24740957888517) (lf 16107044936) (lf 24740957888517) (lf 24740957888517)) (lf 62125695639569) (lf 101553901350691461298487312) (lf 1153060608667254972)) (node (lf 10805764233) (lf 1515703) (lf 69825364451415) (lf 3309867)) (node (lf 29140078338053) (lf 17248542909) (lf 131957033566376) (lf 15771762704)) (node (lf 8560118009301034107016) (lf 876635) (lf 62129655382064) (lf 17046683683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbd2465c3d30955 0xbc2176c2ed0c5e 0x192434642f5855e 0x4e2467c361119b) (w 0x88a468c23d047e 0x1a32469c36b06e2 0x10c404648d58c3a 0x236627b84b091af)) (q (w 0xd1446dc30505a1 0x155431182e291bb 0x23861e984b091bf 0xb7a471c4fd119d) (w 0x614107835f0346 0x1ad435d86e70df6 0x239600586b30d72 0x239e31786390acd))) (q (q (w 0x47a474c5c50d15 0x4ee09d813f0632 0xc66346861f05c1 0xb82475c6250959) (w 0x23be07888ed854a 0x19ba478c6550ced 0x148c2a848f38c92 0x1954355867a91eb)) (q (w 0x23e63b1872891ef 0x201247dc34711ed 0x1a2247ec2ff0612 0x240625588ff8c3a) (w 0x88a481c6550cf1 0x5ac0c48191114e 0x241e0ad8786920b 0x88a484c6d301e9)))) (q (q (q (w 0x3743c7490b8312 0x243e31782d0921b 0x1eb2488c28d0445 0x94c16f49138612) (w 0xa6c1d1425384ae 0x245615282c484af 0x19fa48bc0dd1049 0xc2440149198b56)) (q (w 0x37441b491b860a 0x1bfc3a1872e923b 0xb4248fc20f0802 0x2402490c0d10566) (w 0xe6a222c4450892 0xd1c33d44498536 0x83c36187009247 0x249632082f08e03))) (q (q (w 0xbc2493c1bd05d9 0x188c2994929856e 0x24b61a8867a9257 0x2432497c6590445) (w 0xc0440f490d81ae 0xbec40249319006 0x1b5a498c931060e 0x8d411146d78d86)) (q (w 0x24d61a882d09267 0x88a49bc1b705d9 0x164c33f493986e6 0x24f6327868c9277) (w 0x24fe316863b05e5 0x1a3a37fc6ff041d 0xa6c1d049418b8a 0x251646a84ac9287))))) (q (q (q (q (w 0x1ed63d587b5003d 0x7a49ac2af1269 0x21c442780fb01f2 0x56c1a683a2928f) (w 0x135c199866e9293 0x253615282c29297 0x135c337494f8666 0x99412e839892a3)) (q (w 0x25560bd82c092a7 0x12aa4abc61f0cdd 0x11d428e495989ea 0x100447c875492b7) (w 0x145a4aec5d311f3 0xa9416f495f8996 0x1bec3af86b892c3 0x9042df49638016))) (q (q (w 0x76a4b2c53d0a82 0x132c250496782f6 0x242e48582d292d3 0x17fa4b5c3c712c9) (w 0x11d41f8496d8b2a 0x25c615282c092df 0x14c24b9c75f0e55 0x5ec29949758c36)) (q (w 0x1b0636186c092ef 0x18f2061c2b30185 0x17c434446c3856a 0xd54323868c92f3) (w 0x25f615a822292f7 0x10524bfc3690739 0x185c308844d0b6a 0x197411145b58762)))) (q (q (q (w 0x260e23a83f69303 0x14724c2c2a505c5 0x1ae4005498788f6 0x9741cd46b98d76) (w 0x165443f46bb84ca 0x1084335498990ee 0x70c4be82f09317 0xabc167498d82da)) (q (w 0xad418f863c931f 0x70c0b68223131a 0x264e0dd82229323 0x19aa4b1c963041d) (w 0x11dc28f49958b26 0x1bee37d820e932f 0x10024ccc62305bd 0xcec111472b8e56))) (q (q (w 0x26762ca86709337 0x164431a831b1215 0x267e11e82d09217 0x268623a847b0ee5) (w 0x14fa4d1c083027d 0x187c34649a58b72 0x1ad4359800a934f 0x1ad619383988d67)) (q (w 0x39425849a984e6 0x26062c889809357 0x1eb24d6c6550d3d 0x189417149af91c6) (w 0xf1c2a049b1895e 0x26d626b88f29367 0x2724dbc9570585 0x13dc3e3426784ce)))))) (q (q (q (q (q (w 0x26ee27a85169373 0x2aa4dec6491295 0x13f446649bf852e 0x270e06284a09383) (w 0x271640684f51039 0x271e24982b70c79 0x14724e4c4f70f5d 0x1dc05449cb829a)) (q (w 0x29c2158482939b 0x1f405649cf815a 0x1b413f81e093a3 0x27560a8851a93a7) (w 0x18f24ebc5950cd5 0x19b2190c3230642 0x442191c59d0662 0x27324ecc0e500c2))) (q (q (w 0x3c425849cd8106 0x12aa4eec4f713b7 0x238c3d749df8c3a 0x266e1a1899a93c3) (w 0x1a224e8c29d13a1 0x10bc29f49e38b9a 0x188c29849e58a82 0x18424f4c2c513cf)) (q (w 0x2ba214c6170852 0x18842a849eb829a 0x266a4f7c4af13db 0x27c61d0839d0512) (w 0xe741d1829311a5 0x18d411a82ce93e7 0x1a224fac23b0cf2 0x21c09f49f78b8a)))) (q (q (q (w 0x27ee2f3822293f3 0xe7413182370541 0x22fc4cd49fd8742 0xd2411149ff868e) (w 0xedc2a14a01867a 0x281629185529407 0xb3a38cc7630e31 0x281e10a82b1033a)) (q (w 0x282602d805d05e5 0x17b2505c17305ad 0x174448f45ed88ae 0x18842aa4a0d8b9e) (w 0x28462938566941f 0x233a509c1a90aad 0xa2c1d04a158a0e 0xe8c1b68a00942f))) (q (q (w 0x28044bf4a198742 0x286414a828b0446 0x286e06e82d292ff 0x72a50ec6490d11) (w 0xbc40b6825d01f6 0x16543364a1f85de 0x288e1e5856e9443 0xd544664a258b86)) (q (w 0x1a7c2ae82ee944f 0x3941794a2986de 0x3741684a2b8342 0x28be06a82d6945b) (w 0xfe2518c05b0add 0x28d60368a3388f2 0x88a12ec25d0741 0xe8c1b4836d052a))))) (q (q (q (q (w 0x70c1774a37873a 0x28ee50784ae9473 0xbba51ec3690445 0x14ca51fc64106de) (w 0x1640e44a41876e 0x19e2175c26505d6 0x141c4664a438b56 0x223c1e9887e948b)) (q (w 0x24ce12f8932948f 0x24ca524c0510ad5 0xe8c16882d70562 0x29362e28a1c9497) (w 0x18fc2b786310d3d 0xb4a528c5e7149f 0x98c34f4a538c72 0x1b06360800a94ab))) (q (q (w 0x185252bc63f0acd 0x296614583a104da 0xfe252dc6490cd5 0x9741774a5d80da) (w 0xdb44cd425d86da 0x1e1252fc3a30742 0x12ba530c8c704fe 0x3c43e24a6387a6)) (q (w 0xf4c2ab4a659096 0x24e61ba893894cf 0x1a7a534c19905a5 0x9a41774a6b8b86) (w 0xbd413282f294db 0x190c51c4a6f855e 0x267e4cf82d29473 0x29c6007800d01f9)))) (q (q (q (w 0x29ce0d0835505d9 0x282a53ac5c50bf5 0x170c3534a0b864e 0x29e623c85fe94ef) (w 0xf4c53dc5230aa9 0x164c323867c94fb 0xdbc32082f494ff 0x2a0e4c0869e9503)) (q (w 0x2a163c1827f1189 0x2a1e43f827f0ee5 0x2a26454827f0ef1 0x2a2e0b5816f1435) (w 0x2a361a5833f0445 0x2a3e108821b06a5 0x2a4654682631359 0x1a2a549c6350d3d))) (q (q (w 0x17844c04a958c92 0x1c6a54bc6a50d42 0x21324b9c40112e6 0xe8a54cc7c701e2) (w 0x150a54dc343052a 0x2a7e33b8a9d8c62 0x292c31a858b0cf1 0x292e1a3839d05a2)) (q (w 0x1a8e35186290d49 0x1a963df80f11089 0x2a8601b823f0339 0x99a46bc03911ad) (w 0x5b4175405580aa 0xbae0b58aa084cf 0x17aa32fc5910cbd 0xec41f245eb8b1a))))))) (q (q (q (q (q (q (w 0x14a61da852887cb 0xf221f3c3b107cd 0x5b40e443c9875e 0x7360b681cc8393) (w 0xfa20e5c16d0395 0x162c2de43e98762 0x16fe2c585be8b7b 0x6722e0c58b0b81)) (q (w 0x5ac0cd419d82d6 0x67e0b5819e8337 0x24ca540c2f91501 0x16342f6493382d6) (w 0x237606a88dc8bdb 0x169a2d4c5830b51 0x160c2d245a78b06 0x6c60b281b08b4b))) (q (q (w 0x6ca0dac1650369 0xeac24741b382ca 0xf061d383c0891f 0xf7a1f0c3a907c1) (w 0x16142ea43df8752 0xefe1d383be8bab 0x174a2ebc5850bad 0x161c29245d38b0a)) (q (w 0x6160b181848a4b 0x251a0c3c163030d 0x5644e649479002 0x27d61a789f4939b) (w 0x16d24c6c6431319 0x87c50345b5842e 0x11162818444843f 0x2a42503c4d713a9)))) (q (q (q (w 0x19045144a918722 0x28362c28a0c9453 0x23924c8c6431321 0x1afc00548e582c6) (w 0x1ade35b800a8d7f 0x83a005c6bd0015 0x1be410746bd8dee 0x83e37e820e8def)) (q (w 0x100237cc7270801 0x1cb420046fd8e52 0x1ca639784008e4f 0x123a200c7310801) (w 0x1cdc247472d8e72 0x1cbe3a38524891f 0x1492398c74b0a49 0x1d2429247378e8a))) (q (q (w 0x1c363b0870c8a4b 0x1af239cc7610ea5 0x1d8437c46bd8ec2 0x123e3b0848e8df3) (w 0x1bda35bc7630d6d 0x1d8c37e46f78ec6 0x1cde3b187368dfb 0x1ba2367c75f0d9d)) (q (w 0x1d7c37846e98ebe 0x1c6e3af871a8de3 0x1cba392c75f0e49 0x1d64375472f8ebe) (w 0x1c763ac871c8dd7 0x2a382c7590e09 0x1d64107400b8eb2 0x1c9e3ac8726841f))))) (q (q (q (q (w 0x1c7a371c7430dc5 0x1d0c39a471f8e86 0x1afe3a186be8e6b 0x1b6a394c7430e51) (w 0x1c5437a46db8e2a 0x1b2e38a86ca8deb 0x7a372c7150dc9 0x102c00f471590ce)) (q (w 0xece1d9801e8817 0x7a1d7c3af003d 0x219400f47438fae 0xe961d2801e8e8b) (w 0x7a1d8c3b1003d 0x101400f43b5876a 0x1046208801e880b 0x7a3a3c809003d))) (q (q (w 0x214c00f474990be 0x1d4e436801e8e97 0x7a3acc871003d 0x215c00f475f90d2) (w 0x1d8e41d801e8ec3 0x7a3ebc861003d 0x208c00f480990b6 0x1dc63b8801e9047)) (q (w 0x105200fc793003d 0x1f6c20a401d803a 0x4e00984148f27 0x1e4a00cc0190829) (w 0x1fd438a44158fea 0x14a60b885288e2b 0x1d123a1c1610e85 0x1f641d247458fe6)))) (q (q (q (w 0xed60b883b4874b 0x1492398c1690e61 0x5a439b452582d2 0x1cbe0b4872e8e6f) (w 0x1d223a3c7cd0e8d 0x1f7c3a547498fd6 0x1d4e3fe87528f27 0x1d7a3acc8010eb1)) (q (w 0x1f8c3b0475f8ff2 0x1d8e3ea87628ec3 0x20223ebc7ef0fad 0x1f4441147db8fce) (w 0x1da63b487709013 0xbb200fc78b003d 0xdec5484771931a 0x20ee0bd89e89047))) (q (q (w 0x14d2429c5930a85 0x24ac160485782f6 0xa9c4b1485b82f6 0xb0c0bc885f8552) (w 0xcc0ce48618592 0xeba432c2d3133e 0xb02433c0fb01f2 0x3c4170486993ce)) (q (w 0x21c6321856a90db 0x90c33d498d837e 0x23ba548c5bd13d3 0x24e44924aa186c2) (w 0x2a962ca8a789547 0x2a9e41283d31059 0x2aa62ba85d90c21 0x12c424583d50d71)))))) (q (q (q (q (q (w 0x17144164aab895a 0x63c1694aad9066 0x24fc0de83b2955f 0x2a465488676927f) (w 0x7ec17783731265 0x17642ba88e703fa 0x1d1a558c1bf0c82 0x2022559c0fb01f2)) (q (w 0xe8255ac0fb01f2 0x2a344118ab786e2 0xa241498a3c9047 0xe8251ec3a3073a) (w 0xedc2504ab986da 0x208e411839c9577 0x2af6510861f12a9 0x2afe12f826b014d))) (q (q (w 0xac4560c03b059d 0x97c111821f843e 0x292c1d1839d13ea 0xb5c175813e93eb) (w 0x14c430d866a9587 0x2b1e23a83f8958b 0x10cc564c2410b79 0x19e433d82cf1597)) (q (w 0x24ba566c6290c5e 0x24be33f867b0476 0x2b3e0d281ab12c5 0x27d2568c6550d41) (w 0x9040ce49f5868e 0x18d416782d10076 0xb42569c67f0cf6 0x88a10fc2b1043e)))) (q (q (q (w 0xe6256ac2930512 0x6a42a94ad786aa 0x24f256cc5230b8a 0x11bc2004adb89de) (w 0x6a45024add88ce 0x2b86278851a95bf 0x2b8e2c185850bf5 0x2b960b2816303b5)) (q (w 0x1dbc42487d515a9 0x1ca43a785a895cf 0x2ba615682e08b53 0x240a575c4ef0a35) (w 0x2174437852f0b26 0x1f2242ec3a7075a 0x263a576c7b106de 0x10cc2de4aef85f2))) (q (q (w 0x133c5754af18cf2 0x2bce218809095d7 0x2bd6217803d0791 0x1a3a57bc1a90aa9) (w 0x154257cc36109fa 0x1a2257dc5230b8a 0xb7a53fc5f914fe 0x69c1714afd8c3e)) (q (w 0x4c00c875895ff 0x1aac5684b019186 0x2c161ad868c9607 0x2c1e2c185850bf1) (w 0x14ba584c0c512d1 0x19b445e4b0b8b2a 0x2882586c5830b12 0x1c1c19b4b0f8c92))))) (q (q (q (q (w 0xe641b786b0866f 0x83c3894b118746 0x1a9a589c30d06ce 0xd541cf4b1586de) (w 0x10c401c83c8962f 0x2c6615586268863 0xcb458dc64d0cdd 0x17240d28552865b)) (q (w 0x934127868a963b 0x2c863558902963f 0x160c37c874d0b4d 0x77a592c22b1647) (w 0x2bf458f4b2782e6 0x1c0a57ec24d0496 0x14d2594c2830d7a 0x1be43994b2b8056))) (q (q (w 0xefc3608720965b 0xb42597c3a70056 0x14c2598c2af05f2 0x188c2aa4b338b0e) (w 0x93412582e4966b 0x2ce612682de966f 0x2cee0b2816303bd 0x155259ec2290ce1)) (q (w 0x92c5024b3f8092 0x148c2984b41849e 0x2d1622385509687 0xd1c5984b478882) (w 0x2cfe0238b3e9693 0x185a5a5c419077d 0x148c2974b4d8bb2 0x2cae0be8b2a969f)))) (q (q (q (w 0x263a5a8c4630e55 0x212a4c7c2f9068e 0x14d25a9c84d0d5e 0x123a5aac41f0846) (w 0xbd2247c4b7016e 0x18d433d42f585f2 0x108c5924b5785aa 0x16242c28688964b)) (q (w 0x2d6e328868c96b3 0x2d7635586af118d 0x2d7446286ad1191 0x2d7e2ec86a296bb) (w 0x13e428e843f0d11 0x2cce2c18b3296c3 0x2d8e2d182290cd9 0xfda5b2c3591199))) (q (q (w 0xf41d74b6788c6 0x168c4ba8b6296d3 0x2dae2d9819c96c7 0x1d225b6c02903bd) (w 0x2dbe009801d0032 0x27fa59ec22b1679 0x1a324ffc3470ffa 0x5ac5b44b7186aa)) (q (w 0x2dce0b9853496d3 0x2dd6425829f0edd 0x231a5bbc7570ba5 0x1a2a5bcc785053e) (w 0x45c09b4b7b8ca2 0xd3c2d9890296fb 0x2dfe35687a6869f 0x2e06394874f0b49)))))))) (q (q (q (q (q (q (q (w 0x19ba5c1c75d0ba5 0x70c2b34b858c96 0x643b04b878bba 0x2e26446801d0026) (w 0x2e2e17c836d0735 0x2a0a5c6c4630a39 0x1ab414a828b11a6 0x2e3e1de83f49507)) (q (w 0x2cc25c8c5230a65 0x77a5c9c34501c2 0xaac1704b958352 0x2b7c2218554972f) (w 0x1a225ccc1a90a46 0x196433c4b9b8b86 0x2e7e27e851a973b 0x1ca25d0c4d70a35))) (q (q (w 0x1caa5d1c4f909de 0x2c025d2c4f909de 0x17ea580c8c3003a 0x13ac28e4ba78bae) (w 0x115c3534ba988ea 0x11c6238851e9757 0x2eb614a828b0445 0xb3a5d7c4770a39)) (q (w 0x234a5d8c16f02d6 0x18d4169434f869e 0x234c2f386a29767 0x189a5dac3431336) (w 0x2e943444bb785b6 0x7400c875e9773 0x10642974bbb9176 0x2efe325866a977b)))) (q (q (q (w 0x15ac2b282690391 0x14a62c785289783 0x16545e1c47b0bfd 0x2b0656082d0978b) (w 0x1efa5e3c1a903b5 0x22409f4bc98b8a 0x16c427188f08113 0x2f2e0d485d68b63)) (q (w 0xb3a24fc49f05a9 0x18bc33c8ac116d6 0x59c1714b6b8c52 0xf3c5a24bcd82ca) (w 0xee42d0852e968b 0x2f4621783c8979f 0x14721f9c3cb07e5 0x6bc1714b47968e))) (q (q (w 0x10fc21d855097a7 0x17525a3cb4717ab 0x13ec28e4bd78eaa 0x2f6e30e866e97b3) (w 0x16c5eec45507cd 0x2f8605f811e97bf 0x12825f1c4f70f59 0xc40484be58a76)) (q (w 0xbb2055c0ab015a 0x2fa60d08be781ca 0x1d1a5f5c5950bf5 0x16ac33b4bed809e) (w 0xdbc320882297df 0x2a345d68ab89047 0x23ca5f8ca37067e 0x17645414bf38996))))) (q (q (q (q (w 0xadc5f64bf58c7e 0x29260278a4897db 0x2a341cd86051641 0x281a5fbc9ad0bc2) (w 0x1aac4114bf989fa 0x2fee35589ac9047 0x15425f8c6af17e1 0xe721e7c5c7079e)) (q (w 0x2b325feca9b11a6 0x267c0ce4acd96d6 0x1734328891e96d7 0x12ac347868d0886) (w 0x3006149839897ff 0x232a601c4f70a2d 0xbb40d08c05941e 0x301e470835501ca))) (q (q (w 0x14fa604c3d3119a 0x296a605c5af032a 0x1cc0464c0d8b2a 0x304627b851c981f) (w 0x442609c5270a7d 0x305e0698c1580ee 0x2fda536c26d14d9 0x2a4c51f4c19869e)) (q (w 0x72a60dc1c30bce 0x11d42ff4c1d80b2 0xd3427388f6983f 0x170c13985fa9843) (w 0x30962e586889847 0xf34222c4450895 0xf4c1fb444b8b96 0x30a60b98ac4984f)))) (q (q (q (w 0x30ae0b2816705bd 0x2da212bc30304ad 0x128416b82d10566 0x30be2f086a2985b) (w 0x30c625780f10f65 0x2752619c153130d 0xea461849d589ee 0x64416b4c318756)) (q (w 0x176434e4c35860e 0xea44ac4c378c7e 0x30c441c4c398756 0x2e460bd8b909073) (w 0xe9e1d683a712ed 0x252261dc34d0cfd 0x17942b74c3d8536 0x31061a6867a987f))) (q (q (w 0x19f2621c3c70941 0xd2c33c4c4589ce 0x1a32623c5b90caa 0x131408f4c4989fa) (w 0x20e641c8854898b 0x312e1d583a90955 0xb0a626c46107e1 0xc240fe4c4f818a)) (q (w 0x53428d4c5180ea 0x186262ac4cb18a7 0x16ac5ce4c578536 0x316612285be973b) (w 0x1a8a62dc2990745 0x17f262ec44f08a2 0x13dc3d94c5f88f2 0x132c28f47b39896)))))) (q (q (q (q (q (w 0x318e367870898c3 0x1842632c0c51299 0x317430a4c678bc6 0x1ece3d9885498d3) (w 0x19da635c1a10aa9 0x31b632a85ab0d52 0xbca637c36f05d9 0x1ecc42c4c71837e)) (q (w 0x31ce06e8b488f67 0x3360c880cd05a5 0x66a63ac6f10369 0x23ac1714c77847e) (w 0x64415882ce98f3 0x24461428910859f 0x31ee0dd828703f9 0x159263ec64305dd))) (q (q (w 0xf9c2b44c7f8c7e 0x108c25a84009903 0x1b0e32186c29907 0x32161ac835f123d) (w 0x8f4643c03d0335 0x9540d84c898a7a 0x2632645c5510aaa 0x107c1f84c8d8a4e)) (q (w 0x323e2cd846d0cd6 0xc34107870b0671 0x3440614c9184b2 0x23ac1704c938926) (w 0x22ec0098bba992b 0xa43608c829777 0xb0433782c30cda 0x217e42f82c29907)))) (q (q (q (w 0x147264bc3310cdd 0x150a64cc47702a6 0x15cc6464c9b8b76 0x3cc57f8184991b) (w 0x1bfc37d86bf0dd2 0x327e1178670993b 0x117e137845f0bd5 0x17ae1988c9f0581)) (q (w 0x3cc171804b095d 0x328621d83de993f 0x1f2a651c3d30aa9 0xf2c25841d983b2) (w 0x1d0c06c8a68994b 0x329e15780fb01f2 0x328e0b481651945 0xb441938bf30941))) (q (q (w 0x38c5574bf381ba 0x28fc02c8a8081c7 0x3ec07c8742955f 0x32ae1578a1a9953) (w 0x1282656c5951589 0x135c3f24a419482 0xd143fd878911e6 0xc9c32087ff1692)) (q (w 0x25123fdc2af05a2 0xd541ba87ff0a0e 0x59453e87dc8fff 0x1ffc17781c30fda) (w 0x1ea43f08ca70fd2 0x1fec1578a6f01ca 0x1a9c27584ac8ff7 0x28460e18a108fff))))) (q (q (q (q (w 0x190c0e1836d05dd 0xbe406e87fa94df 0x266c06e8b308ff7 0x5863fd87f102c2) (w 0x292a3f8c8ff0959 0x3c43d447fb81ba 0x1f4a47fc1610fa6 0x1f8447f8161179a)) (q (w 0x23fe0ca89a482c3 0x329e2ec863f1359 0xfc236bc6d715b9 0x1c9c3964caf8842) (w 0x32c627586a28e5b 0x164c6094cb38b86 0x192427a89f6996b 0x192427a8688996f))) (q (q (w 0x32ee26b851e9973 0xb3a65ec4d71219 0x285a167c3030676 0x2ff454d899b11a6) (w 0x23e647c85d4942f 0x35c16383330f11 0x1f3c0b18167018a 0xdbc4a142c782c2)) (q (w 0x159c22b83e69287 0x3ec03a81109537 0x1ec15b874297fb 0x6fc5fe811105e6) (w 0x23643d447438c86 0xf2c1f4874301ca 0x15d40fe43e997fa 0x14c42ca87f70536)))) (q (q (q (w 0x1fb464681bf0fd2 0x1ec3d484f711c2 0x5a40b180e51952 0x7620b4c7e507d2) (w 0x1a0435882730536 0xd541b3839d0732 0x3c408880611856 0x58c0b28bcd01ca)) (q (w 0x56c330820b040e 0xe7c2f786b083b3 0x1b413986810506 0x2cec572835506ce) (w 0x1f2c5e680f11856 0x81c10181d90612 0x7660ad86610416 0x1d0c03081df0f95))) (q (q (w 0x5960b181650222 0x9cc14185ef1621 0x80c59d8ae500da 0x1f2a103c2ff040e) (w 0x1fb40b2820702d2 0xbfc0ad86611946 0x1c3438281d90fa6 0x1e2406586cd0da2)) (q (w 0xb1416083270666 0x2400282c70fba 0x59c0b087cf02c6 0x5a62e185f882cb) (w 0x1ea20ecca9b1319 0xad4177420789ee 0xb1e193893a8507 0xfa621b82450b79))))))) (q (q (q (q (q (q (w 0xe82382c72307bd 0x1784546474382be 0xce463180ca8f13 0x82c1018009000a) (w 0x4a4103851a800b 0xb140b280050266 0x1f3c0b181670582 0x146a002c7e502c2)) (q (w 0x106c26e400989ea 0x10ec30e895882c3 0x190c508416396c2 0x19041b78bfa82cb) (w 0x12c451287f082cf 0xbb417780e50c72 0x16f2101c4f50c86 0x57c1d142078476))) (q (q (w 0x1600287e08417 0x1cba292c3ad0a49 0xeb4398472f875a 0x1cde1d687368e63) (w 0x311a21bc43718b1 0x1aa465347a98d56 0x1f3e2ba8c7a8f97 0x2ff2066c3070199)) (q (w 0xbe452f43078602 0x16a62c185a88fa7 0xd3a3eec6ad142d 0x190c60d434f8d5a) (w 0x1f961138b628fc3 0x3062225c5030895 0x1aac5fb47e98d5a 0x15a4315856c8fdb)))) (q (q (q (w 0x33615980cc8ad3 0x112a2b6c3750fc1 0x5ec48a444b88ca 0x2d5c3198be48fc3) (w 0xd44273867b0cfe 0x2bd425047f781c2 0x2d5c33f863311b3 0x139c0708351125a)) (q (w 0xfa61f4813e925b 0x2cfc4b1493b8cfe 0xb04126830d0166 0x258417181db058a) (w 0x258e00281a9054a 0x258c0ed82290581 0xb124b1c1a9054a 0x20e415289630046))) (q (q (w 0x148c0d481df05b2 0x258e56f858502f6 0x1752508c71b077d 0x1d5c2c286fb0b32) (w 0x1cc43134a17800a 0x3ac16d86c114bf 0x12b446683d507a6 0x1416c88390956)) (q (w 0x2b960c182c485b7 0x18f257ac1a905c5 0x1cd43a74b3b8a52 0x2d86217867e8e6b) (w 0x31e25b1c1a914f9 0xc3c16f4bcd8352 0x26642a94be5861a 0xeca4ccc24f049a))))) (q (q (q (q (w 0x18ec019886500ea 0xf4c2a84bf782d6 0x2aea60cc52317fb 0x306e25583f1090e) (w 0x7ea5b7c8a716dd 0x2282615c075037a 0x22dc44188e109ee 0x39402d88930ade)) (q (w 0x6e413687c90222 0xb343ac822300ea 0x2004461818f0312 0xacc31c862f060a) (w 0x37416b42cd8562 0xb361828399059a 0x142e37e87410a15 0x18841dc85970a5d))) (q (q (w 0x3ac15682e28e83 0x61e1138186988f 0x316613e827b08fd 0x2dae06e8b6b1435) (w 0x6ec44b8a7d1109 0x266c48881f50342 0x4444d889510ea 0x63c16b82b100f6)) (q (w 0x318e18280e301ba 0x126c01f8435011d 0x10d626b8b9e811f 0x1e5c44887b91126) (w 0x31ee1e983f08937 0x1e5444184350f6d 0x10d43df4ca39102 0x31ec3ce88b5116e)))) (q (q (q (w 0x1854230849b1946 0x6ec134869f0af2 0x1dfc26b8996886b 0x266c4ff887d0f42) (w 0xf1c1e285c1086a 0x7fc04784a1076e 0xdf41c7839303ea 0x1ec008814d02be)) (q (w 0xd1c1a186350c5e 0x3740c782d7068a 0x23e18280e30c76 0x224445a84f511c1) (w 0x55428f43c59102 0x265e26b8477086b 0x7d263dc15512b5 0x16344cd891104d2))) (q (q (w 0x32a61578a70994f 0x15dc21b40e381c6 0xf1c4d98543007e 0x23c0718110997f) (w 0x294c1a38cbf18c6 0x37403d818f05ae 0x13a4250408f860a 0x101420883af01c7)) (q (w 0x7ec14d8578831f 0x16402d856f03ea 0x18ec1598ca7031e 0xb4c529862f02de) (w 0x318e1a2833b068e 0x130465fc3c90941 0x16443ee865f080e 0x2382260c33b068e)))))) (q (q (q (q (q (w 0x22343e188b109ee 0x18f432287dd10fa 0x256a660c5750982 0x1e9c3e48cc382a2) (w 0x224a662c8cd118e 0x1f22663c4fd09ee 0x332666387b909ea 0x33164668cc51105)) (q (w 0x1e943e38cc31101 0x3324662ccc5118a 0x1ac41d083551997 0x1ac41d04ccd8c7e) (w 0x15bc485826d0bce 0x33042bc8ccd0c7a 0x5ac1a2834703da 0x13dc4ad41ed8596))) (q (q (w 0x1f0c45d814f1217 0x1dfc43e87a1111a 0xcec14c89110536 0x332a660c16b068a) (w 0x1564138835511a6 0x163c294899b0f9e 0x16c6608c5103da 0xd0c07d805900a6)) (q (w 0x4040728345068e 0x23c0818c6302d6 0x19c2029c0dd060a 0x267444741ed89ae) (w 0x135c28d84f7110e 0x1884256452982a2 0x1e8c27b85950a62 0x14a6294879b0f2e)))) (q (q (q (w 0x1e1c3e284d71959 0x242a294c5290f7a 0x1f1c440889102a2 0x14a629488c50f4a) (w 0x1edc3ee81511945 0xd141a3887d0f2a 0x13dc44687dc8ab3 0x1f3c3ce490b998e)) (q (w 0x1e843cb899b11c2 0x242c503899d868a 0x1f7447987c8998f 0x331c3c387c309ae) (w 0x2cea663c345064e 0x27fc3ee87cf0c8a 0x1562322c347117e 0x191459dc16b198e))) (q (q (w 0x63c07c85290982 0xd141a3832700a6 0x5cc0b5810101ca 0x23c0818c630596) (w 0x2382029c0dd060a 0x1f1c44888b51216 0x31442ac85751676 0xecc02c85291982)) (q (w 0x5ac0b980530926 0x23c18280dd18c6 0x3941a28347064e 0x2382029c1030202) (w 0x21f444688b11992 0xe441bd89110d3e 0x16402d81f50ade 0x5bc31d8ca7031e))))) (q (q (q (q (w 0xb4c529862f0c6a 0x40c02980cd0322 0x23c18280dd01ca 0x14e1a2833b068e) (w 0x266c4ff8ba10f41 0x1a7c0fa8cc90372 0x5341be838f0726 0x63c03a8111194e)) (q (w 0x18bc31a816f0c76 0x374066819105a6 0xcec1a3808f060a 0x1852260c053068a) (w 0x1024207858b090a 0x7040dc85791336 0xe3c1c981f503fe 0x1d40888ca702be))) (q (q (w 0x5bc31d82b3031e 0x23c18280dd05a6 0x15661a2833b068e 0x4441be83930d3d) (w 0x18b424988c317ee 0x13a426b84a111e6 0x104c45f87a10792 0x3742c8858d0812)) (q (w 0xd141a38327060a 0x1e44078899c8c8b 0xd1428d84d70f0e 0x2a6447088b49217) (w 0x242e66483471216 0x328c02b856f0af2 0xd1c34f82710936 0xf924cec1b9068a)))) (q (q (q (w 0x9bc02f855b08ae 0x24fc0dc8c51133a 0x18b431986370766 0xf9402f455b860a) (w 0x32fa49fc26f0bc6 0x26762868407097e 0x1a8c24d890b1945 0x24fc1388099133a)) (q (w 0xbb41a283470af2 0x256c53240998372 0x126e664849b1946 0x1a8c52784551339) (w 0x1f3c294849b0bce 0x6e41768c510132 0xd1c193855b031e 0x24444cd8173068a))) (q (q (w 0x5ac19d808f0c8a 0xdf40a684c10ab2 0x14c18281110726 0x130c65f409981ba) (w 0x124c649811d080e 0x23c06e8099023b 0x130402983450676 0x3745fb818e8133)) (q (w 0xf24071449b82d6 0x11d423b878081c7 0x135c3c145298a3e 0x47424d455b8eca) (w 0x13042ac809900ea 0xd1c19d834500a6 0x14e047830501ba 0x1da429481530f69))))))))) (q (q (q (q (q (q (q (q (w 0x30b43c9807d0996 0xacc31d8c5103fa 0xa1418280dd05a2 0x1e4c26585288133) (w 0x6e40a6815f185a 0xb44159863b12a6 0x1a9a24dc0dd060a 0x13ac66484c18bce)) (q (w 0x87428d8cc911a6 0x3f41368a308a53 0x1ac2322c1110732 0x100c33e899d0982) (w 0x132c25083c9085e 0x19140a683890a52 0x126c04c81ef0af2 0x2ec461a808f050a))) (q (q (w 0x18e431a862f1662 0x62416882b30c76 0xc1406e805305ae 0x7be27b87c28133) (w 0x11d425084cb0a2e 0x21f444688bb0792 0x23c04c82230812 0xac431d8bb1186a)) (q (w 0xc1416b818905a2 0x22ea04cc0dd00a6 0x24143bf887d154a 0xa1414c8911117e) (w 0xb5c1d18a4b04e6 0x162c33c80e28937 0x3312260c4090826 0x332428d84cb1246)))) (q (q (q (w 0x24441cd835511a6 0x126c0a6815b0982 0x18d45d88c35011e 0x62416882b10c76) (w 0x374029830505ae 0x56c26040998132 0x18d461a808f04ae 0x37418282d10c76)) (q (w 0x13d45b883988937 0x230c0ad84c18c92 0x1abc35688bf09d2 0x22341e484a10936) (w 0x30d404784090826 0x14c18282d10c76 0x126e04c829b01ba 0x1f44e8860d03f9))) (q (q (w 0xb3446683c489d3 0xf16182839906aa 0x1f1c3c181530a35 0x128426582cd119a) (w 0xb4431d8c350792 0x1ab466486af01ba 0xc1414d839906aa 0x44407283c4859b)) (q (w 0xb3420280750f9e 0xe644a9826b09d2 0xc1416882b31762 0x3324357829b01ba) (w 0x135c3ca42cd8d5a 0x156c28e84771102 0x5340ad815f0a36 0x1abc3568cc9059a))))) (q (q (q (q (w 0xb441588223011e 0xb5c0c480990936 0xc140298bb101ba 0x100c20680e2859b) (w 0x63c02f83e501c7 0xf16664851a831f 0x1f3c0c789230996 0x40408588d304d6)) (q (w 0xe6c35d814d02b6 0x126c11182cd04ae 0xac40c480990536 0xb5c31a863b0566) (w 0x14c61a82d11762 0x14e047830501ba 0x228402f85071949 0x1f9c44d88d304d6))) (q (q (w 0xd844a240998372 0x95e0788507031f 0x179c13880570add 0x95c45086ad0af2) (w 0x19142bc40578736 0x262166c3890d5e 0x227c16683a30202 0x234c4508507119a)) (q (w 0x1eec078805706aa 0x88c03a81b918a2 0x21040c487db1222 0x18bc31c82b30562) (w 0x30d41688b3105ae 0x226c047830501ba 0x15e02988850fce 0x1a8424885e90a19)))) (q (q (q (w 0x15e204cc63d0d3e 0xb361a18bb5152e 0x262071c0e31339 0xb3407186330c6e) (w 0x2664cd8345068e 0x38c2bc893f0d45 0x228404c862d0c7e 0x1f6c0dc8c51142a)) (q (w 0x3742ac811d0596 0x266c1a28885011e 0xcec4888347113e 0x14c3dd87e71136) (w 0x42c080805706fa 0x1f6c0dc81f48133 0x42c04c80cd0322 0x24444cd808f060a))) (q (q (w 0x1f9c44d80570676 0x2854450409980a6 0xc1404c83a111a6 0xd1c44f8343110a) (w 0x226c02b833b1222 0x26602987bb0fce 0x6dc071c10105d9 0x21043e982cb86da)) (q (w 0x24444cd83050132 0x1f9c44d80570676 0x3e43ed409980a6 0xc1e18382ed059b) (w 0x126e2ca89751441 0x285445087dd113a 0x7d40b98191112a 0x472274c7e71136)))))) (q (q (q (q (q (w 0x40c03a87db019a 0x13a4420411d81ba 0x2252183c305060e 0x334274c3d314f6) (w 0x6e40dd87db112e 0xe4c08e83070342 0x3743dd809906fe 0xc9c4428875011e)) (q (w 0xcec488899b068a 0xd1c44f87e71136 0x14d2029c05300ae 0x2e8444840578b2a) (w 0x5543c3408f8f2e 0x54c3b240998ece 0x27ea04cc09902a2 0x33631f856f0b1a))) (q (q (w 0x11ec43e8ad50ee5 0x11dc43f411d88ea 0x743b4430788f6 0x14a63bf80190026) (w 0x156625b84bb0a2d 0x191612582550bf9 0x16a23e9c61d1849 0x24162fc85fd0456)) (q (w 0x14c42108599123d 0x1a22485c0050a66 0x247a49fc64f09fe 0x254e00284ff0a06) (w 0x146a31bc6370941 0x28324bac51d0836 0x14430499d800a 0x27460028ace90c3)))) (q (q (q (w 0x2a359c0050d65 0x1435b400b800a 0x1b0600286c08d6f 0x1afa35cc0050d71) (w 0x1437f46bf800a 0x1c0600287008dff 0x1af237dc0050df5 0x1437b46bd800a)) (q (w 0x83e002820e8def 0x247a4fdc0051555 0x14594491f800a 0x28c60028b2e941b) (w 0x2ffa525c0051625 0x146484a53800a 0x2a960028c84952f 0x320a42fc00510bd))) (q (q (w 0x1464e4aab800a 0x2b3e25f850c800b 0x14ba589c463123d 0x6ca594c91f0772) (w 0x1cf2597c6bf0de6 0x5860b0873d8e4e 0x12b259dc3d70aa9 0x239c1794bb581de)) (q (w 0x6fc2b9856697ef 0x5ec4064bff8a4e 0x1f40fa4c51910e 0x320e0d081f498c7) (w 0x321644084770f05 0x184e12082350c25 0x1bb2362c6b30d89 0x6c2648c1850d7e))))) (q (q (q (q (w 0x17f20d8c6fb0de2 0x13d43474c9d88ea 0x4c00c87da9947 0x1002653c89b003a) (w 0xf341f84cbf8d82 0x5741cf4cc188c6 0xb8c3118552998b 0x6b41af8960998f)) (q (w 0x10b62168b609997 0x2fea5b0c17b0589 0x168448f47898f12 0xcc0fb4ccd8c96) (w 0x18d433b4ccf83fa 0x264e0b6899299a3 0x334e37c873b09b5 0xb0416180291921))) (q (q (w 0x2b5404280a69923 0x8ec1cf4cd580ee 0xb0c41b4cd78486 0x3366337861f0c92) (w 0x172c344843d0bf1 0x140c1e684aa99b7 0x242635b890899bb 0x337e27984ed0e55)) (q (w 0xbb455181b712f9 0x36417d8a6892fb 0x338649c86a694d3 0x23a2638c64318e1) (w 0x5ec0f148e98c92 0x162c2c8867899c7 0x339e0d0856e99cb 0x23325ffc64317fd)))) (q (q (q (w 0xdbc4618ce99992 0x23bc3e14ceb86aa 0xd54675884919db 0x1dfc14f88ba99d7) (w 0x33c602883e699df 0x2d2c12a86bd0e2d 0x14d42ff85fb004e 0xcc4195896703c6)) (q (w 0x33ce0bd8595157a 0x33d61bd838719c9 0x10244468ceb194d 0x159a67bc413081e) (w 0x33dc45f4cf98ae2 0x125c31e4cf599ea 0x16441578b310c86 0x15cc29f44978b1e))) (q (q (w 0x78c4ec82e099ef 0xb4440b81730546 0x9cc06e805305ae 0x21241aa8381070a) (w 0xdec67a8831092e 0x1cac39283de870b 0x27663178ac0892f 0x205c560c1a905bd)) (q (w 0x2cc4151884900a6 0xdec1aa80dd05a2 0xe161c083851162 0x22fc19980d70f41) (w 0x2b061528ac099f7 0x33f607c80fb0e29 0x20c267fc53f114d 0x1f0a1c2c38519ea))))))) (q (q (q (q (q (q (w 0x6a40f04cf589fa 0x340e0b98a029a03 0x163c2c581e307f2 0x341643e806d08ee) (w 0x226a683c06d03c5 0x14a440b82731a0a 0x1024209840f053e 0x14fc2a3857c9a0b)) (q (w 0x163c2c581db02e6 0xf467e4d09902e 0x163c2c5857d0a7e 0x6a442482ed0a8e) (w 0x14f2685c1a1102e 0x163c2c58d0b0afa 0x33d450e4d0b8a8e 0x342c6844cf58b8a))) (q (q (w 0x229c682838504e6 0x15f429f4d09872a 0x2122685c58f0b16 0x1a7c3208bc7978e) (w 0x2ee2686c58d0b22 0x31c30f846f0d72 0xb2416085fd0356 0x66c0108ca703b6)) (q (w 0xd1c19387a11062 0x102410b8ce5069a 0x218c2c08413081e 0x2ee62e28173102e) (w 0x2ee445f8cf5194d 0x342c0b98d0d1186 0x104c207840904e6 0x341445d8547070a)))) (q (q (q (w 0x2ee66848817114e 0x261267ac59d123d 0xc1450d4d058352 0x76c0b9817b1062) (w 0x190442481a904e6 0xe1440b869f0c5e 0x34265dc85910b1a 0x8843fa811d0bfd)) (q (w 0x22ec35588bf0b2a 0x10242078ca70d5a 0x9cc5dc8d090826 0x103c2098b889a13) (w 0x30741784d0b8812 0x29f443e4c1d85de 0x2fcc4ff4d0d8352 0x32ac0ce803d13b2))) (q (q (w 0x21241578a1f0c5a 0xe1410e82171a1a 0x205c5dc852b0a8e 0x27666858d091186) (w 0xf4c162848b1461 0x141c25888eb095a 0x6ac17680e50f86 0x2d0c21081db0342)) (q (w 0x230c1c282731722 0x2ee40bd8d0b1a12 0x2f1c4ec8831102e 0x9cc4ec883102f6) (w 0x21224ecc8171772 0x5ec0ed81a905fe 0x2ee44ec881704e6 0x2ee418288309773))))) (q (q (q (q (w 0x31ec65349d993b2 0x104c207840910fa 0x13ac33c834d0f42 0x14a42c586ab0d46) (w 0x1024209840f0532 0xe144ec829b1176 0x226a5dcc5910b1a 0x22fc2ca85ff08f6)) (q (w 0xa6429482731772 0x22ec2048413081e 0x21f25e3c9d90536 0x3c43e14c7b91c2) (w 0xaac64888309957 0x1334334891f00a6 0x31ec28b80eb01e6 0x329c0e788630b02))) (q (q (w 0x7bc2098409081e 0x166c2ce85c90b8e 0x329c23d85ff0bfa 0x1024209840f0a52) (w 0x342628686a698f7 0x223463d88490c82 0x104c20785910b1a 0xa6c45d829904e6)) (q (w 0x2f1e5e3838513b2 0x2ee65e38bb9117d 0x14a41398c5f10f9 0x1024209840f0532) (w 0x276414d88bb0b8a 0x1f0a4eccbb91186 0x18fc34f4bb984ae 0x317e5dc8848978f)))) (q (q (q (w 0x33ba63dc3590009 0x8843fa811d08ee 0xf2c4d5411d90fa 0x190c2b789ab85ee) (w 0x163c2c5853c99df 0x343e0368ce29a1b 0x10242b8887d16de 0x33fa688c413081e)) (q (w 0x78c67fc17302f6 0x162c139806d1a27 0xa6c40b829f0a52 0x102420784130b1e) (w 0x163c2c58d129a2b 0x14fc643853c9a27 0x163c2c58217190f 0x345668a887c9a2f))) (q (q (w 0x33fe0d08cff03b5 0xf2c2b481e50a7d 0xedc43e847907e2 0x163c2c5858d1a1a) (w 0xa6429489d91162 0x34362048413081e 0xa941718cab1119 0x6840df88491a33)) (q (w 0x7ea68dc9d91162 0x3204028800d033e 0x163410b8d1b0ad2 0x2764458858f081e) (w 0x22ec15c8d0d0612 0x162c67f40519a2a 0x320267fc58f102e 0x184207811100b6)))))) (q (q (q (q (q (w 0x32062c6858f0ad2 0x16542ff83ef10ad 0xe5433c88bf19e6 0x31416083271902) (w 0x2dbc15287e102f6 0x159c3218d171092 0xa840af8d1319fe 0x345445d8051102e)) (q (w 0x16342c8821704e6 0x104c2078409043a 0x22c42c7858b0b02 0x15fa028c2b913b2) (w 0x189a640c5ef0a56 0x1cc435f8cf38916 0xcc419587010dfe 0x33fe0e9806b0582))) (q (q (w 0xb6c170835912a5 0x218c2c0848b0166 0x2aac5b242db8c92 0x19b421182db000a) (w 0x218c2c082bf11e6 0x189a16dc649054a 0x1bec2458b658e5e 0xb6c161832b11ca)) (q (w 0x33fc0f1817502f2 0x21f445f844b0c92 0x68c0d38c8119ca 0xa9440b88630b02) (w 0x5e41af8c7a85b7 0x259c16f8c4702ea 0x218c2c082db03b6 0x2d9216dc2a5102e)))) (q (q (q (w 0xd6447286fb0176 0x5d40bc806506be 0x76c0f082e305be 0xb6c5c440bb854a) (w 0x104c207840904e6 0xa7c688852885b7 0x230c16d88bb16cb 0xe2c17f8bc71092)) (q (w 0x16342c88273072a 0xe14209840f0812 0x205c02889d91162 0x10241398b6485b7) (w 0x27644588413081e 0x23946238b8896cb 0x5d40bc804106b2 0x7844b382e305be))) (q (q (w 0x104c207840903b6 0x31ee15288630b02 0x103c2048bb91711 0x31940884bb98826) (w 0x17fc28b80610cd2 0x21f45ef811d1306 0x13ac1e588bf194e 0x18fc35380cd17f6)) (q (w 0xa840af8bb91186 0x85c1398b651176 0x8743fa858d0b22 0x104c20784090442) (w 0x276445883850b1e 0x47616d881700a2 0x13ac28386a71185 0x22343e18bb98962))))) (q (q (q (q (w 0xbb42b780e50796 0xb6c08e88490c86 0xe142c7858d0b22 0x24a208ec9d91162) (w 0xfa16dc71519fa 0x150a38ac083078e 0x5ec4538929878e 0x163c2c581db02e6)) (q (w 0xb6c13981a1102e 0x4742af82ff038e 0xe1402889d91162 0x2fec67d82c2914f) (w 0x31ec08888c3018a 0x2ea632c2a50b1a 0x339446188bf0c92 0x31941ca838b178e))) (q (q (w 0xa840bd815f10fa 0x2d940ed8059009e 0x157c45388490392 0x9cc40b811d0342) (w 0x8742c68591042e 0x22c41c288630b02 0x145a02cc05113b2 0x329c3438a970266)) (q (w 0x31408880e505c2 0x2ee15289150582 0x13fc08ec0eb0959 0x1adc37e888d0916) (w 0xfe403181b30dde 0x346405d81830a5a 0x103c20485cd0b96 0x11e443185810826)))) (q (q (q (w 0x2ee2ca85990b2e 0x19fa10ec63f17f5 0xe5c1c78ca718c2 0x73c2c580bb029a) (w 0x230c2fe81f303e2 0x17fc2ca88bf043a 0xa64294887d08f2 0x2dbc14d88bb04e6)) (q (w 0x104c02880590ae6 0x2764458840f0812 0xf9a05dc58d070a 0x190c176856f01f6) (w 0x7c40f580bb1092 0x103c2c6805100b2 0x276445883850b1e 0x14a403681e080a3))) (q (q (w 0x9cc43e857f053e 0x684209840f0812 0x190c17a8cfd14d2 0xabc63e81bf102e) (w 0xe140288831060a 0x2ee202cc9d91162 0x1f0c02c85650796 0x190c17a80e5111a)) (q (w 0xe142c7858d0b22 0x14441889d91162 0x230c31f8d0880a3 0x103c2c6859104ae) (w 0x223402888490826 0x1f0c4ec88b1070a 0xabc17d8a1a80a3 0xabc17d8b6a80b3)))))))) (q (q (q (q (q (q (q (w 0x7ae4d382de8177 0x7c611682310a61 0x27420f9c8d51195 0x3012150c2a70552) (w 0x1b1403842f587a6 0xf740798a3a80e3 0xe5e0d482f4870b 0x2382294c6e90df5)) (q (w 0xd545f3455f81e2 0x1a1e380875c8b03 0x2d0a362c5c9123d 0x22362ca886382f6) (w 0xb22453c6490cd9 0xf4c57d49d982e6 0x28ee0ad87a09437 0x2a5e465862117f9))) (q (q (w 0x26ea5b2c4d70f41 0xef42994b6b88ea 0x165c48f4bb982fa 0x11b42ff4be78b32) (w 0x319601d819a980b 0x302263dc4cd0a2d 0xd5456d4c0989ea 0xd145b288f29903)) (q (w 0xa9c1604b65864e 0x33ee07284ac99cb 0x33f627c85cf0d11 0xf4c24484ff0955) (w 0x342635e874c99ff 0x29ea23fcb2d08fd 0x2d0a596c1ab07ba 0x1ae2686ca0503a2)))) (q (q (q (w 0x19f2688c6fb034e 0x12d43354d13869a 0xcac3364d158c96 0x346648f8d178c9a) (w 0x17e268dc5cd0df5 0x17e268ec5fd0456 0x1bdc3774d1f8846 0x19ac20d85f89a43)) (q (w 0x34840d94d238b36 0x3496691891e9a43 0x16342c886411629 0xfdc1e988b0962b) (w 0x33b61aa8cec9a4f 0x22fc06e8b651661 0x230c62f889b18e6 0x317e30d855296cb))) (q (q (w 0x1e82694c5c513ee 0x256c3588151069a 0x4ea695c89b0bde 0x71c16d800f0106) (w 0x22c406b86430406 0xd4c4798c090996 0x34ac45d86af117e 0x57c1cc83a1064e)) (q (w 0x85c43e8c990efe 0x13d402884130442 0x1f0c550884905fe 0x2d9441888c31136) (w 0x34ae04c851c85b7 0x120c2658d130155 0x164410b85ef16d6 0x1442c5840f0812))))) (q (q (q (q (w 0x10260af887d1136 0x11843d081510a39 0x22ec35786151292 0x190c2b780550812) (w 0x3264465877f1162 0x22fc4ac83cb10fa 0xb6c1aa8ceb11aa 0x1f0c550884905fe)) (q (w 0x163c2c5840f0b1a 0x226c46184f500a2 0x2c5216dcb651062 0xb6c209840f0a1a) (w 0xb7465280cc8813 0x8843fa82170342 0x134c238458b8b1e 0x164612c85fc88e3))) (q (q (w 0xb840d4858b1161 0x13dc0788c7911d6 0x21242c5c7c31136 0x205a3d0c2db0812) (w 0x1e8641887a100a6 0x1ae23e1c4ed0801 0x162c40b483181e6 0x162e16d84091092)) (q (w 0x1acc40bc6cd0195 0x230e6558c789163 0x21f4066847b1a4d 0x18403e8cf10efe) (w 0x85c46181a103ea 0x163c20782210fea 0x162c18482db00a2 0xa9444d82c102e6)))) (q (q (q (w 0x85e3d084091092 0x103c2c6850d0d45 0x28ec1cc42218826 0x22fc10b83270666) (w 0x88435686ab1176 0xb6c0288ced0612 0x162c3d084091092 0x85e0d7838480a3)) (q (w 0x88612882590aa5 0x342c44d81ef00a1 0x7be23a851680a3 0x78216dc4430bf9) (w 0xe161ef80450096 0x1026223843d0bf9 0x2872207c0f30d81 0x140c25584138886))) (q (q (w 0x163665084aa8b17 0x1e422c7c5a30cd9 0x6d23bfc7a71502 0x1e860ef81e30496) (w 0xd9a3fac04b03bd 0x191c34448498e1e 0x1934336487d8cfa 0x22ee2fc88b89137)) (q (w 0x17fa45fc273073d 0x61c0f048c38452 0x83c385418783be 0x8a6114870b8672) (w 0xc1406a83451585 0x15262a486269477 0x35606a82fb1269 0x1bea49ac2ff18dd)))))) (q (q (q (q (q (w 0x56c51d4b1598ea 0xbfc1b782f09477 0x34a4539894096cb 0x2324540884c98eb) (w 0x19ec4bd839c9943 0x191c5b882f0994b 0x5b41114cab8c52 0xbc4179836906da)) (q (w 0x164c5b94ceb80a2 0x2db25abc67f16ae 0xa40f14b6d8046 0x161c3134b738046) (w 0x149c0664ced8b12 0x10ec22185f89a17 0x349e5a488409a27 0x2c1213ac2750df5))) (q (q (w 0x193c2004b058ca2 0x34be11581e29a5b 0x20ec16482310b4d 0x5d447245a782f6) (w 0x1a32472c17b054a 0x31fa698c651061a 0x34ce2b885d90a4e 0x149269ac64116c9)) (q (w 0xf341e98d378e52 0x149629286269a73 0x26b269dc34d0f21 0x1bea69ec64106de) (w 0x9d269fc27d04ee 0x1c40ef427584f6 0x1ae437d82750496 0xcac67242758f66)))) (q (q (q (w 0x274413a81da84f7 0x1bd40da42758f66 0x33961e683d30802 0x150a6a0c34d0f4d) (w 0x23ec44f4d438cea 0x19aa6a2c8a11052 0x1dfc3c74d478c3e 0x20dc5a4884e8eff)) (q (w 0x352e18282d69a93 0x27fe18289ff05ad 0x2a7a6a4cd491191 0x16ac48c832713b2) (w 0x1fd602287f493b3 0x12bc023804103bd 0xdc63b47f58fea 0x19041b78b02953f))) (q (q (w 0x2d9631a8b649607 0xbba15dc2bb0c4d 0x228263bc16f02da 0x2d943534d4d8d56) (w 0x353e03081e096cb 0x35460ba832f0591 0x12ba6a9c2a90d81 0x1a1452f4d5581d6)) (q (w 0x1a1617182e10352 0x33e252fc5d9178d 0x33e631f85270bb2 0x355e320836f0d41) (w 0x35661ea806507e9 0x14926adc2ff147d 0x1d4a292c6830b8a 0x18c429e468381f6))))) (q (q (q (q (w 0x2ba60758ae89abb 0x1b04016802703bd 0x1444694d5f988e 0x88e028822291a7) (w 0x1dc24b5c05112d5 0x1444c8477180a2 0x259602889649323 0x28024cdc0511335)) (q (w 0x14450c4a0180a2 0x24ce02889329433 0x28da49cc0511271 0x1445464a3780a2) (w 0x27c602889f0951b 0x2ac2551c0511545 0x1440094ab180a2 0x27d602889f48027))) (q (q (w 0x27ca51ec0511479 0x14449749f380a2 0x2b560288ad4925f 0x7200cc0510031) (w 0x144541401d80a2 0x1fa602887e89507 0x2eb23f6c0510fd9 0x1443ee4bad80a2)) (q (w 0xd3e028834e8fbb 0x2fc25fac05117e9 0x1444114bf180a2 0x25fe028897e9047) (w 0x3382488c0511221 0x14466a4ce180a2 0x264e028899299ab 0x25f23c4c0510f11)))) (q (q (q (w 0x2cc484405180a2 0x33e43f7497d8f66 0x5b43f588010ff2 0x175c13b85fe9ac3) (w 0x193458c4d638bf2 0x1e9c1a28b309633 0x56c3cc4d65909e 0x35a600988089acf)) (q (w 0x1d8a6b5c5d918fd 0x282c3384d6d9ab6 0x94454a4a0b958a 0x1af419b4d6f84aa) (w 0x247c1ab850a866f 0x349c4144d71954a 0x2ec44fa4d27913e 0x743b149f5868e))) (q (q (w 0x643eb4d738026 0x22726bac013003a 0x16545054d778d5a 0x35e61528c9e9417) (w 0x35a26bdc64d066d 0x234a6b4c01d0032 0x35f61ce83a3051a 0x55a031c06307ed)) (q (w 0x1041fb427984f2 0x5c0b68d6c9aff 0x35b600d816f0022 0x9e637082790df5) (w 0x1d1a224c34f0891 0xe826c0c013003a 0xd2c19f88d31222 0x11226c1c6ab1afa))))))) (q (q (q (q (q (q (w 0x11261a38bb10d56 0x6c00880170f69 0x2ec618489071b06 0xe8c1ce83691221) (w 0x2a344888ab89b0b 0x322a55ccd85067e 0x187c1604c8b967e 0x12ba6c4c66f1b0f)) (q (w 0x170c3514d8b87aa 0x362a6c7c5f91b1b 0x3ec4934d8b81e6 0xa1c1488222924f) (w 0x208e6b688229b23 0x364e40d8b031009 0x20d26cacc8d116d 0x116c2864ca19942))) (q (q (w 0x1424d6cad1135a 0x6400f40519272 0x21326cbc013003a 0xadc63846838d06) (w 0x360600c8d809b33 0x88a6b9c0191ae5 0x18e44c6436986d2 0x9440d94d9b98e2)) (q (w 0x367e6238ae91b3b 0x227a6d0c1bf18f9 0xda26d1c8411692 0x1d40fa436986da) (w 0x173434541b98372 0x12bc02083f49b4b 0x8bc1604da787aa 0x36ae64687be9b53)))) (q (q (q (w 0x35726cdc5751b35 0x35765f785770b56 0x36b6667819f03ed 0x21fc3ca86af1879) (w 0x1bc43954c3d9102 0x106e20d83f09b5f 0x361450c82851401 0x15aa6d8c15b1b0b)) (q (w 0x10dc01f4db39536 0x2b1a6dbc5451b6b 0x36ee0118db98056 0xcda5cfc151173d) (w 0x29da6dec2590462 0x33c40fe4a7789d6 0x370601086be9b7f 0x18524d2c18d1349))) (q (q (w 0x15dc29f4dc38bc6 0xd445174dc58b56 0x371e0ae8398945f 0x17ea6e4c6b919bd) (w 0x6b42a94dcb844e 0x33d62cd8cf49b9b 0x24126e7c61b1215 0xd343c74dd18b86)) (q (w 0x17fc21f85fa9ba7 0x115c6c88dbe9bab 0x31c46cd82b511ce 0x170c2b44457837e) (w 0x366e1ea8cbe9b23 0xb8a504ca090761 0xc9c56b4dbf8342 0xb8c1288a4a95af))))) (q (q (q (q (w 0x31be17e8c6e9baf 0xa0a684cd090b49 0x145a1c3c911070e 0x3e4179458d8b1a) (w 0x3e407d87929bb3 0x37765008d7c9bb7 0x377e0ad8a010745 0xe826eec15b1bb9)) (q (w 0x37766ee8371050a 0x37860b5816d03ed 0x32fa6eec15b1bb9 0x36426f1c3dd07b2) (w 0x14a40c24d918796 0xd34142892e8a53 0x8b43854de59292 0x16cc1b4839a9bcf))) (q (q (w 0x1fe26f4c2fd0536 0x23926e2c16b1b8a 0x97c49748e582f2 0x12b40728c7484bf) (w 0x37ae23b8a5c98eb 0x1a7a6f6c7a911a5 0x1e2c54688d30bce 0x19541a5834d0f3a)) (q (w 0x37c603689829bdf 0x195434f845b15a1 0x256449f8de288b7 0x37d607884ac9be7) (w 0xa4c32c8af1125d 0x2bc61cf8ad50512 0x1e840f186f11a7d 0xbbc35d8c1c9bef)))) (q (q (q (w 0x37e613482ec8d77 0x20ea6fdcd5110c1 0x234a163c2c9058e 0xd2c0cf4dfd8b66) (w 0x380611e819a9bff 0x380e3e58dfd1205 0x1a342e685cb1b9d 0x18426e7cb050d1e)) (q (w 0x2fd42ec87cb1bfa 0x7f407f84569c0b 0x87207fcde1037e 0x12fc4d6421d8bce) (w 0x18fc6f688f715a2 0x2b462f3856688af 0x2694488899303ed 0x381e29382cf0322))) (q (q (w 0x38261b480f90ee1 0x2a341a588d30439 0xbf40db8dac843b 0x382e5ce8bac9b5b) (w 0x18fc111899315a1 0x17642ed8b009327 0x38362d9822295a3 0x18c432c8b870cfe)) (q (w 0x190c5fb4e0f8cf6 0x36460d08d9097ef 0x1472609c5711825 0x18c4643446988d2) (w 0x23941604e118cee 0x3856024897c9c27 0x1b1270bc1590221 0x5d416046c58b8e)))))) (q (q (q (q (q (w 0x268e06989a29c33 0x2bca70dc06503c1 0xabc53440398072 0x249e180892694d3) (w 0x30aa579c121120d 0xc0c2244c2b8602 0x37160b88dc48893 0x33825c3c643170d)) (q (w 0x1ecc0384ce18c82 0x24263d9890880e3 0x208a4a1c6ad1285 0xbf46c2482385b2) (w 0x37761848ddc9b0b 0x2ae26d8c2ff1b61 0x1aac6f74ab985fa 0x38163568e049bdf))) (q (q (w 0x30ca704c01b1c11 0x4466a4e1d89fa 0x125e1d4849699ab 0xe1a1d6c3ad1a71) (w 0x160c67a4387872a 0x2f9e2c18be6872b 0x37a267ac3a91bc5 0x15cc7034d398d5e)) (q (w 0x1b162c286c49bc7 0x32aa4ccc1ad1331 0x1c6cf4cab8c6a 0x367e1848de4800f) (w 0x242a672c3d519c9 0x345e8490b9666 0x18ec250853b185a 0x139c16886350cfa)))) (q (q (q (w 0xd461a880e105ae 0x250a3fbc7f71259 0xbfc411492d85fa 0x379617f8e089287) (w 0xeb266ac15f19a9 0xc0c6f143ad8b0e 0xea61d48ce48607 0x32fa672c1a105e9)) (q (w 0x38326f1c46d00d6 0x37a633d867f0cb2 0xe8a703c3551581 0xbda103c679040e) (w 0x142704c6290c6a 0x378c1fa4e0d80b6 0x1bdc3824de387e2 0x387e34385d68e0b))) (q (q (w 0x1e8a710c2ff17e1 0xd0410f4e2388ea 0x389611286fa8683 0x25640f58d910d1d) (w 0x18e41784d9189ea 0x32246094e278c56 0xd543474c898a4e 0x15a431c85c305ee)) (q (w 0x12b41e580e50ad6 0x38a627a864312b2 0x5c440085d914ad 0xad44c94a5782da) (w 0x6fc49c8c7d0c72 0xb1e0bd82c69327 0x6d2715c93f123d 0x138c6c041b58086))))) (q (q (q (q (w 0xdbc22d4d8189be 0x30ee2738c3a9c5b 0x24ba717c21d11ed 0x23c2497c39f0512) (w 0x1f224f4c65513d2 0x1e2a718c7ab1c5e 0x5b41794e3389ce 0x58c28e4e3582de)) (q (w 0x16342448adc9c6f 0x70c1114e398a2e 0x164c2f8887c9c77 0x1c1c12c86bc9c7b) (w 0x34c419c89a710fa 0xb2416285930b32 0x21f6330817b1076 0x228271fc7f51211))) (q (q (w 0x5e43d04e418d52 0x188c1df85329c87 0x8bc11385fe9c8b 0xe7412f83a29c8f) (w 0x333c120819e84bf 0x149c67b4e4983ee 0x6fc32181d899ef 0x392e23685f883b3)) (q (w 0x393626f84e31b2d 0x170c2b488e71355 0x187446a868906aa 0x26ae32184f51c52) (w 0x26361da83b11319 0x13fc244864f0979 0x10042cb8e4a9c53 0xcbc37f4e4b927e)))) (q (q (q (w 0xef4495432f8652 0x392a495c18315ca 0x604360885f0b9a 0x392e16182c90552) (w 0x27ec24487410e55 0x13d42258741895a 0x394615382c29c9f 0xd542b7863918f9)) (q (w 0x1fc446a83cb0b86 0x394e32184ad0962 0x23542e18a230955 0x3956283868f8d1e) (w 0x2bf42e6864504b5 0x1c1c35e835f04a6 0x2dac4ad81310672 0x1c1e27a8d3108ea))) (q (q (w 0x2bf627a88d51b21 0x3cc171804b0961 0x347e68f89049b23 0x18d43238b9b19dd) (w 0x2dc63238b710c62 0x24025cdc4870959 0x32345ff83cb0b86 0x21a60bd88689203)) (q (w 0x70c5ffc0e51ca5 0x6400e83ae99df 0xf0e1e383c3082a 0x395e2ba81bf1355) (w 0xfe41fb83b91b35 0x27ec2218b769b37 0xf025bbc4b10fe2 0x96446a4e598e2e)))))))))) (q (q (q (q (q (w 0x2dde5bb87f1095a 0x160bd81750009 0x1ffa72dc2570f75 0xa940024e5d8bce) (w 0x23ba002c2d91072 0xa946df4e5f86aa 0x100c203850c9b7f 0x398e4ad88249cc3)) (q (w 0x12b2031c47900c5 0x399e27f8e658912 0x12245bb8e150955 0x22c270ac7b309fe) (w 0x167c68d48b18f66 0x34fc23685ff0bfa 0x3bc4fd459f8e56 0xa41604d1b8d72))) (q (q (w 0x22c2735c8b11cd3 0x122c08e4e6d8046 0x14745758b50823b 0x122c2564b5192ea) (w 0x2552737c8b112fa 0x68c4b04e718252 0x2d4273ac35f1ce7 0x2ddc07986b91ce2)) (q (w 0x31c06482a509ea 0xc0407c8d989cef 0xd5472a87ba9b33 0x190c17982ed0c72) (w 0x33c06d87da9cab 0x22541dc89769cf3 0x186c327852714a6 0x32ac46a868d0c7a)))) (q (q (q (w 0xbc41aa87bb0a0e 0x379424982b7044a 0x203c44c86430f66 0x25de17f8e55037e) (w 0x1dc0f0827f0eed 0x274c3bb4de580c2 0x1f6c6f2811102be 0x6fc40781a112ee)) (q (w 0xbfc72a81c71cf2 0x167a4bbc89d10ea 0x3796256848913f6 0x6fc3e9880f10ea) (w 0x2c140108e53095a 0x3e43dd87db0a0e 0xbfc4bb80e501f6 0x1ecc44c88a1113a))) (q (q (w 0x23bc42747d39052 0x1a14128870092ef 0x3ac6238ae9023a 0xa943f088e50916) (w 0x1a1648a894d045a 0x1a1457fc0f315fd 0x1afc2924685854a 0xb8457481a7094a)) (q (w 0xd645f28b7b1a62 0x24543f081790d0a 0x2a843dd4525854a 0x20a44508e559082) (w 0x279c4aa47d38fa6 0x22542c9886893cf 0x2aea73dcbef0cee 0xb1c42d8e7d818a))))) (q (q (q (q (w 0x33743fa8cbe9cff 0xaa401583b91c2a 0x255442d82c90c4a 0x2e0a65fc7b302f6) (w 0x99c1cd4b838e02 0x32ac2ba860904cf 0x19ec707867f16e2 0xa6c07f46098c86)) (q (w 0x1dc207fc2ff0aea 0x19e42d98e0f86d2 0x33bc3b84e159956 0xdf61be834b151a) (w 0x1f6c0108b7710e9 0x385407280fb01f2 0xbfc3dd850706fa 0x1ecc2a386af1c42))) (q (q (w 0x1afa5bbc7e70bde 0x3952677c0c70192 0x20a43e988a116ee 0x385607887ba96ef) (w 0xcba740c8ef0f75 0x1b443a4cef99de 0x280e2c98a029d07 0x24ee06b84e71275)) (q (w 0x1fb2742c2a512a9 0x3a1e32082ff06de 0xe841d182651519 0x19d41c78dc29d13) (w 0x19047164e8b951a 0x3a360ce82d49c5b 0x33d4572c0c915c9 0x26b426f8a909d1f)))) (q (q (q (w 0x1904581836f1cc2 0xaa45184e918caa 0x29945e64e938592 0x29942584e959096) (w 0x380a74bc7c509ee 0xd746904e03843a 0x26a74dcd911d33 0x5cc351845d0372)) (q (w 0x2a3416085e104e2 0x6841aa839b064e 0x3c41528c7911de 0xc246c1815f0536) (w 0x2c846fe839a8137 0x32c665882f48373 0x1fbc6fec8e10fbd 0x19d4634850c9d3b))) (q (q (w 0x15ba33ac6a309be 0x5c0b6817117ba 0x195461b8e0317bb 0xe6a61bc63f0bb2) (w 0x3222634c29b0612 0x380e2d58c898ae2 0xef41e684cf1b35 0x11dc6f583f70a32)) (q (w 0x18ec1774e9f80da 0x11dc4414ea18c5a 0x34e433f84cb0a32 0x57c3c288ef109e) (w 0x31a418483550746 0x1f24664880102a2 0xea38536 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(3,10847144930335655264275),(4,572010485164728352),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(28,108313439338637),(40,77075810226505036154028182),(41,1482921),(42,13825794191),(43,563012082606833700),(44,12282405028),(49,508946894765039623),(56,2656412220204165152772),(68,66498484090639526938181777),(71,9297861628024106696736),(76,85771571437601),(77,348491518001452998685845624595494983868447),(85,515044718053547161499015979150),(93,1026921332502495364),(97,7748447747163028619411),(102,631419243840446821342454792354),(106,139100503318685),(113,855785096552431777),(127,1085494516071604385),(142,51682885427219),(157,66498963579883003948712076),(176,2515281262251981717995589676318748),(177,4685909891720273322016),(178,8781695141208258961583),(179,140204713033911),(180,131399223705680),(194,10773348923201055662084),(195,88255274414892394825711620),(199,4685896380919645986838),(205,810742502202318980),(206,1026915284316102788),(207,1026919682631049348),(216,262460819745340580137078677510),(217,10847144907794660253702),(218,10847144912193109417993),(220,633902378470253105531911012514),(228,819750800968704134),(229,1035923583082487942),(230,1035927981531652230),(236,8560329705972250779782),(245,572008833883758630),(246,563009333559263261),(247,508960090515800137),(248,55531914371117),(249,4685936917166730846270),(257,571985728915503451014106456151),(259,5192923331761425220952177134469280),(261,1153024871049330833),(263,1806001728584532012),(267,56630687752199),(270,1148557008704086178),(271,8412562077158187901096),(272,56631426015279),(273,102266259734690),(276,37480611392548597236351004),(297,30239925592079),(299,69824827285535),(302,77380329082183480977514656),(303,77380587498732848678191264),(307,77378189259867081707675799),(314,17614360210620208143006427687684194308),(316,8032114009533614246626035360841756),(317,68723436593188),(321,9076653871010986516646),(336,2150190453584401461496005454520324),(349,4501446951832683716645),(355,77380587498685011130130452),(357,828762948495548577),(358,824241753930367072),(359,125906632220841),(365,508950743660159024),(373,125355601207437),(374,855785096552431766),(378,463922444504735782),(385,9335092958717185171618),(387,131947905556497),(396,572008833883758614),(400,1108009767241474203),(401,563017031214342189),(406,68725651234845),(407,14905446626656480772125),(411,32038784983802034472189980),(416,9335079424828760301736),(423,9408979020801566482594),(424,139100570427549),(436,105015642783906),(446,42041521071313360206264849586857951319),(450,98531217785703672605704233),(451,77682560532580239504883874),(458,309519165997544756919495245870),(459,3800452665382795665449),(466,80273342496835),(467,55529833930793),(468,2150158273491089243907087965470759),(470,30226798351064124178899015),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(474,124804368744580),(479,1459208065542299652),(480,1459221259950268420),(481,125908712800453),(482,139644487041056),(484,125358017388676),(487,508963389319012425),(495,12027736546106405347334),(496,12027736550504854511622),(498,15436726471),(499,13826056326),(500,594282856124500891624589729940),(505,896260311211343880),(512,15053020595190753755202),(514,923326993851793540),(516,62128782958640),(517,932334193106534532),(519,123615875086332472095555588),(520,986377388634980484),(521,572025878461669447),(522,119860593524899),(525,418877101442646084),(532,9445818464106941358256),(534,1153060606586691772),(536,15302434957),(538,436899746758762513),(539,138554573168781),(546,38387453479846891496267846),(548,1148557009375109289),(549,572019280922140745),(555,77380661434351573739733154),(557,9445881522749001294014),(559,131957436235919),(564,436900846203306001),(568,563003284902903825),(575,2271892347914856037619194541916176),(583,1751951388109856789),(587,262474119257666047147497807878),(589,563012082606768164),(591,8154348193072454975652),(608,465521071852979816017626406999),(610,122608030015634),(628,8412179221155571900454),(645,2555846082366163931527589801771038),(658,21103786607840337021428047131567267860),(660,262473513614020486333089488900),(676,4501505510174121058354),(684,53332421533776),(685,9297861653862831333392),(687,3800452665382795665439),(692,1071984270166769830),(694,9445881510650212442287),(704,828762947890700311),(709,572025877991931983),(710,6612318099878378303702498200322054),(711,563017030409093165),(712,508950742586228783),(719,65799361937179488204363274760380432425),(722,13429734148748914294828),(723,901257829432690471489281269780),(724,307042076661112988414421516332),(728,1153061709319905485),(730,633898146676441616215547707565),(734,1080994217999302828),(735,1135039063399170220),(736,1135037413527748780),(745,13503521126143398363182),(746,13503584177088541343790),(747,13503584176538181550126),(757,563000534513369133),(758,1144046262788087982),(772,2854839791214922906231074669412106180903026775),(777,8892402627796626940069),(795,124809335308436),(802,62127776063527),(815,1144052860663316666),(826,5192928284428313665717738287898800),(833,9297839136966555172918),(834,2576128489248662452534512252690452),(835,1652879341253935148),(839,609136323133165828765366542398),(849,1153061708313116862),(850,1035927976699158551),(857,1751936540138848260),(858,855785096082620477),(859,1769950938648330244),(860,1787965337157812228),(861,5192905994554401272992831171346600),(862,1751958533056086060),(863,1823994134176776196),(864,1842008532686258180),(865,9224412492627606724791),(866,279808000370424893023302664236),(869,3350797),(871,3252501),(875,84326745359715936150102082),(877,3350811),(881,3318049),(882,3350817),(884,3252517),(885,3285285),(888,3252519),(890,3350823),(891,1769972931565568044),(892,14352044320389790793794),(893,1783483730447679532),(894,14499618272979467206722),(895,1819512527466643500),(896,1842030525603495980),(898,2150187981331801415933833607741446),(899,172884047721946163456052756028985149112364),(901,37480611392548597035008028),(902,3187007),(906,69217054412140212074381445),(908,3219781),(909,3252549),(910,3285317),(911,3318085),(914,3252551),(915,14794766178158820032578),(916,14942340130748496445506),(917,14610298737421724516418),(918,262470492332655769768214151186),(919,218259904036963),(920,224307217989731),(922,2990417),(923,216060880781411),(924,3187055),(926,12876304794493026664514),(928,18777495625972224684323762183325532164),(929,1153025970560958609),(930,80273342496875),(931,756685010740740136),(932,1026900988382969956),(933,729663412976517192),(937,1134987379439861884),(940,1143994578694602878),(943,1080944183911415920),(944,80273342496854),(945,819735405523927094),(948,657604719426961424),(952,8523251547150365327510),(959,5756059760214342533148),(964,77078356160951919157158050),(969,80273342496840),(976,88859811120683203371794438),(980,140204712960173),(985,67),(986,80273342496798),(993,1010191112170186332089059213378),(997,1148557009375518910),(999,8892371076208741654664),(1001,9372026980360694530135),(1003,1035908187637710950),(1005,80273342496864),(1006,9408924946269285400736),(1008,454893802491289620),(1010,68726255132717),(1012,77078356160951918754439330),(1014,77078356160951919157117090),(1016,572017632124526614),(1018,391858250309730311),(1019,140754468380829),(1021,9445872477612232949920),(1023,631424986976139899957829845014),(1028,810728206269186100),(1035,1747412049991974916),(1041,1148557005549920416),(1048,119989097627488584571437060),(1052,1491011),(1053,486444288650321940),(1060,14462814841979846115358),(1065,1031448572636463213),(1067,486444289657053225),(1069,454900949786730537),(1070,9445872501801958228035),(1071,2150098844208105591415719610859524),(1072,2150098844208105591415721020260358),(1073,486445391383273513),(1074,68915560935102388437680265),(1075,887309742778802308),(1076,486444289120182313),(1078,391847256133091359),(1080,8560329705973257527462),(1086,2821343747336448300023792045909265098477895700),(1094,4612194981816908029993),(1101,68726724984891),(1107,69827377856572),(1112,126112335646474244),(1117,1080924390957080656),(1119,1153025970829262897),(1121,508966136889974829),(1125,463922444504809545),(1126,69827377741886),(1127,572025878461472799),(1128,6383316631413488566420),(1129,140200551743650),(1130,69825297276990),(1131,108313439240333),(1132,8744783632613741207700),(1133,103366241173652),(1134,12148162717),(1135,463909248217432086),(1136,463922444504735766),(1137,572025878662799391),(1138,21103644531929143198848045331077283846),(1139,1071984270166614182),(1140,572025879736934462),(1141,51682885394454),(1142,34088551882774),(1143,391847256133115935),(1144,1153061709319864540),(1145,69827377725500),(1146,60480052568134),(1147,140204712886460),(1148,2555860942180513008015369606545454),(1149,140204712886453),(1150,12415582248),(1151,9335097462319832539309),(1152,69823915515782242878865495),(1153,1153061709319864508),(1154,2515298598550835422096582739853378),(1155,10804772892),(1156,1992383480595044417540),(1157,2292162378722577750530310229311524),(1158,9999646748),(1159,1112492474403037332),(1160,102266461036706),(1161,12415467550),(1162,30240126828564),(1163,9999810612),(1164,9445872508951536042172),(1165,12415565864),(1166,139647976980532),(1167,262470492037476332793191841836),(1168,103366442524819),(1169,1153060609606779061),(1170,9408695262688423854230),(1171,104465886945415),(1172,1062975421308764293),(1173,454903698095767557),(1174,1148550408412930208),(1175,633901772789628505770020831377),(1176,101708449873960),(1177,105015844151461),(1178,140200014823574),(1179,7010591510958125162646),(1180,1148522920622260386),(1181,77380587588826831726575773),(1182,69825297342526),(1183,69826371084375),(1184,572019281996005438),(1185,140204712583328),(1186,572008835561537558),(1187,1143997327339405366),(1188,1153060605177233565),(1189,563017030140600349),(1190,32989040254996),(1191,562980193548083220),(1192,563017030140657693),(1193,2576128491667288936085707345477676),(1194,454896551270432809),(1195,68725651243059),(1196,572010484829143110),(1197,508960090515644448),(1198,2271904730338006202848682145497134),(1199,121502545199184),(1200,34088551882790),(1201,463926290647785513),(1202,76171182117838041390874820),(1203,454892702644117542),(1204,115461875466333),(1205,76171182117838041390874757),(1206,563012082606932016),(1207,508960089106333764),(1208,32989040255012),(1209,11990861078954968186946),(1210,53332622811168),(1211,76773504727873168836304927),(1212,4686022496006487916625),(1213,138001528119390),(1214,1992383480595245744132),(1215,77380144614742742808133789),(1216,1148555905367113890),(1217,508960089106333704),(1218,30240126844950),(1219,508960090515308561),(1220,1080989263283986504),(1221,563017029805252677),(1222,574474000446768720772995268740),(1223,139100503318692),(1224,571996610207115187458072174742),(1225,631419546256306113692793381026),(1226,130300517498972),(1227,563003284634443793),(1228,56628540219439),(1229,103915996954786),(1230,314470321470415540720478142508),(1231,828761849185280148),(1232,79172421296209),(1233,8117414157133615865989),(1234,9335097462319832473769),(1235,69825297104947),(1236,855785095008067633),(1237,70126220757660545743331415),(1238,9445881522749001384126),(1239,6198678034645072142376),(1240,391851654179504150),(1241,1044961022799282309),(1242,572025878662840349),(1243,563000534983155732),(1244,1134975282328625239),(1245,572010485164728400),(1246,572025878662783005),(1247,72845455256526777146785932),(1248,572025878662856735),(1249,120960373522453),(1250,1144006670839177256),(1251,1126035161940942995),(1252,810701265616691252),(1253,88517196365904),(1254,936835043887792261),(1255,72543150028157623897014408),(1256,2150190453584585897409895756611588),(1257,508946892819054609),(1258,436899747228540957),(1259,563017031214735452),(1260,633901773564567414845756317716),(1261,423386198426705951),(1262,436896997308817439),(1263,67626274054214),(1264,6641399892414101381172),(1265,572024230469419055),(1266,1044961022799618212),(1267,3984951616472533508132),(1268,1153061709319733421),(1269,7674638247921580048417),(1270,60480052420678),(1271,495452589698629654),(1272,77378263046846124922241169),(1273,77380661141591754940874897),(1274,77380587534759446472622240),(1275,572024230469492830),(1276,66497856833787026402869393),(1277,119989355976491107170304004),(1278,633897844481691030827545395344),(1279,815247201072742524),(1280,103915527094429),(1281,1031448570488528965),(1282,60480052568102),(1283,563003286043746333),(1284,609126650177158998776142250116),(1285,55617266090229096805867612),(1286,33853833920188962826453008),(1287,56630419439654),(1288,1787970838340345860),(1289,495452588557656105),(1290,572025877991710751),(1291,980486596373007170792585642030),(1292,77378041681410892001181853),(1293,4685981958111746515017),(1294,69827377872990),(1295,609136019573626447386241278120),(1296,563017031214735420),(1297,9076870067985174544455),(1298,9076838540034976899143),(1299,105011884302430),(1300,633902378359536635932134793394),(1301,9076626847213795205143),(1302,103366442524850),(1303,1139511872942538909),(1304,2804229396311583113222),(1305,508946894630821896),(1306,508946894631018513),(1307,77380144632757692482732192),(1308,8523251547150365376687),(1309,1026941673467609245),(1310,77378189259870929595662481),(1311,1148519072331612326),(1312,8117513229724589768740),(1313,9445872513900143747260),(1314,572025877991768095),(1315,131948912369735),(1316,9076843046387410083975),(1317,38085074311364760144543774),(1318,572025879736934494),(1319,77380661366797577248817318),(1320,77380661335254237378371750),(1321,172882219891445379294602827415091591757868),(1322,77380661420849018577494191),(1323,1085495069048594558),(1324,77380144848943668803264672),(1325,69827377856604),(1326,360328106927792145),(1327,9445881521099398504638),(1328,9372026932528314458153),(1329,463918595878494230),(1330,1080963973643952151),(1331,495452589698654246),(1332,125906363785349),(1333,9445881521099733713007),(1334,9076874545743393079471),(1335,1040432681274720431),(1336,12215050373),(1337,828762946816958503),(1338,572019282331623472),(1339,9408965512751395758175),(1340,508966136420106257),(1341,56631627399206),(1342,463926292795432998),(1343,626464157735029014700822872144),(1344,140200014946454),(1345,9408947495607328972962),(1346,9298239956233342033961),(1347,1080943080238358569),(1348,8855464055267173736489),(1349,12349513891),(1350,139100905914530),(1351,1135011022027219100),(1352,77380587633869427754893516),(1353,9445881518900173586611),(1354,69827377872958),(1355,495452590168531017),(1356,1135007169977704471),(1357,74357498236005667568926854),(1358,1130533264211607716),(1359,98967322140813),(1360,572004985123282975),(1361,77075810226508334890238102),(1362,2576128490155799620174094440783916),(1363,1035926876180766772),(1364,77380661380311127124476073),(1365,170161456337575601869779096912309474443270),(1366,8855473082259450224692),(1367,9408668240540769599623),(1368,77077913371508819166044296),(1369,824251100920053800),(1370,824257697989820468),(1371,9445881484811152253088),(1372,9445872477061671829664),(1373,120960373129285),(1374,4612194980714644938793),(1375,7047444454062500708488),(1376,463904850171043881),(1377,4624934140076169162931527503552660),(1378,563009333827960868),(1379,508960089106317320),(1380,1080994217999302821),(1381,1080994217999442085),(1382,633901773785923822537653264552),(1383,14967087310),(1384,8892407130847169839230),(1385,633901773084911518939671339176),(1386,102266460979345),(1387,828759099197349949),(1388,4685981958111746252841),(1389,69825498669118),(1390,123314603042287727034376258),(1391,495452590638030889),(1392,436899747496984607),(1393,7584178224),(1394,454892702778236933),(1395,837769598127751184),(1396,47832917008403),(1397,572010485097168925),(1398,105011816611870),(1399,103366375415972),(1400,5192923328738667778912251490336913),(1401,10805813278),(1402,463901001544704022),(1403,463924642386993193),(1404,572017632325591071),(1405,572019281996062790),(1406,70126220505421030774784055),(1407,391843407506776071),(1408,1144034165945630846),(1409,140204712902839),(1410,69825297080351),(1411,7584178256),(1412,115461875015701),(1413,563012082607079492),(1414,16912310332),(1415,572025879736918076),(1416,76171181919654915889037472),(1417,17614238560735380151456110419145769004),(1418,262474118076966323544475885574),(1419,1153024870512328767),(1420,563003834994483255),(1421,68725651243067),(1422,508963389318750249),(1423,69827176046639),(1424,140204713017532),(1425,307042983687519092713074475052),(1426,307042983687532610109160570929),(1427,90712461066248),(1428,147019596829555599771721415410340885545004),(1429,486444287844851717),(1430,463926292795170823),(1431,252559716987521837668862312452),(1432,103366375415956),(1433,7181475876),(1434,56629546868774),(1435,30239858483222),(1436,247725470584791078),(1437,463924642588180487),(1438,68725651152941),(1439,56631425687559),(1440,56631627227183),(1441,59380540940324),(1442,463924644064911433),(1443,463924644199129120),(1444,139100503318676),(1445,1459210814321369092),(1446,77380661380308928101482672),(1447,59380540940356),(1448,8032148671856153285989410246230045),(1449,1157525168114761782),(1450,55531578957860),(1451,633901772789619494721535385668),(1452,8523702366),(1453,69825297104955),(1454,141295700902000),(1455,9445881516150925017278),(1456,454892702778335252),(1457,3800484190580187258921),(1458,77078097870495644843958422),(1459,436892599463755784),(1460,108312969494662),(1461,4685981954812607651913),(1462,22542538678277),(1463,1026940575633997924),(1464,75868618400830034323161175),(1465,26391030702085),(1466,819752446477123600),(1467,9372085527155850346583),(1468,1144011620587798544),(1469,69826370846779),(1470,46857153055949163572167315174467977228),(1471,1157557605855379484),(1472,2271899778577775274351287710793772),(1473,277332120402588641210264829996),(1474,68725651497020),(1475,8892375605650314944687),(1476,119860593524822),(1477,9445579743086698168495),(1478,436900846203641888),(1479,454903699236519941),(1480,463926291520200745),(1481,12282405021),(1482,463901000940683272),(1483,34088820334614),(1484,463926292258414633),(1485,116004785676310),(1486,9445872508951535780027),(1487,572010485164269597),(1488,563003286043754525),(1489,122408425186410819356295234),(1490,119688342092277903713206338),(1491,906210194089666827543604756526),(1492,1004364845820747808),(1493,77078245480477032680317118),(1494,132503634845858),(1495,436900845800652817),(1496,1148557004542033948),(1497,1130504673687797908),(1498,423386199231815687),(1499,4501446951832817950743),(1500,454917443333464069),(1501,1080983771162443888),(1502,486444291670548557),(1503,68726725247067),(1504,609136625549358428175966994566),(1505,508966138030718993),(1506,4612194980717127925777),(1507,9445881521099197178046),(1508,1035897740867788830),(1509,906210194015744717419274641447),(1510,3800452665381587591190),(1511,563005485335814217),(1512,130307430326404),(1513,463901001544548359),(1514,56631426162767),(1515,14462814868921438027822),(1516,436893149621911583),(1517,68725651431484),(1518,1108016365720821923),(1519,14966907031),(1520,119859250946199),(1521,756658070088245288),(1522,33539064520742),(1523,279807395833728110513388732462),(1524,855785096551391255),(1525,563012083211083824),(1526,55314960938444228576444456),(1527,9445872513900143747292),(1528,9335137969974581412000),(1529,63475837482206775001211005),(1530,1148550411634221218),(1531,71939646596753318401589398),(1532,572025878662602781),(1533,1148557009711120574),(1534,495452590436966473),(1535,571983915489803971482922762327),(1536,7010609525906256167057),(1537,436899747228942367),(1538,508966136688746544),(1539,455617246613719975830416310335),(1540,455617247499303311754627047497),(1541,8892375604550803300525),(1542,572025879736918108),(1543,7527046278734169563268),(1544,436896997979717663),(1545,1085497268072390820),(1546,6789122477538799657093),(1547,6789122481387224572037),(1548,495452590638293065),(1549,66496380738436621734060102),(1550,609136019573626447386241253544),(1551,508966138030923824),(1552,17114833053),(1553,131403518713964),(1554,572024230469419087),(1555,463918595744276488),(1556,743162665241452636),(1557,1044935730206638215),(1558,66498668558093459783843974),(1559,9445881516150320775343),(1560,5839020087),(1561,508960090515300369),(1562,1031427680908943508),(1563,1153061709319905511),(1564,69825498636355),(1565,140754468831389),(1566,6789162995639378313244),(1567,77078097838972647616594086),(1568,1153060609606779037),(1569,1031445275040972933),(1570,1139548160517439645),(1571,47832447107091),(1572,572024229395415071),(1573,6308945987),(1574,114903864623172),(1575,81917643235378),(1576,1026913079789002789),(1577,88517196365916),(1578,121506840191070),(1579,9445818463007429755049),(1580,831924723608170158329017245737),(1581,9445579743635648544913),(1582,1153061706366836926),(1583,67627347927078),(1584,121502545084448),(1585,6789194545579406164113),(1586,810742502202318997),(1587,77380144848956864486310063),(1588,1153054008510218409),(1589,91816133935174),(1590,1148557009375502556),(1591,1148518521636176022),(1592,8523224525002509721750),(1593,16980041909),(1594,455617247499249268558897274962),(1595,1107989974287311011),(1596,423386197419933718),(1597,563003286044237904),(1598,8523251547150365376678),(1599,9408911461862038323398),(1600,105011884073051),(1601,6789194545579271716903),(1602,1134986279256858705),(1603,71335183677961894102401192),(1604,72846488535441619373424808),(1605,88859848212345678522023959),(1606,1040457421293019305),(1607,4612235519709502054470),(1608,2028404386586195586886435954900998),(1609,99516138307731),(1610,423386197889835030),(1611,563017029805056045),(1612,436900845800644625),(1613,8449626711987856973988),(1614,508967237542551600),(1615,391858251249369095),(1616,9297834622371274080308),(1617,572017632325853246),(1618,633901772789619496371608346718),(1619,119860593524832),(1620,99517816037509),(1621,9261094287949012394078),(1622,563012082607030308),(1623,490936345016475718),(1624,633902377916621053003873984550),(1625,1153061705090981983),(1626,1044962122512236653),(1627,4686036006804967399511),(1628,572025879535558743),(1629,563003285104230429),(1630,671105070465261620),(1631,1416249784221415149939042254214300699915001886),(1632,436896997912944708),(1633,4169401061504159309853),(1634,9445588753034396278929),(1635,495452587550883862),(1636,17046446175),(1637,572013781216305199),(1638,20771682440423528494610438377968091180),(1639,8560118009301034123397),(1640,1153060608667254963),(1641,262472305979671133941301526556),(1642,837764648178663557),(1643,1153051809486839968),(1644,9371756706103030153236),(1645,572024230469533775),(1646,572004986935435337),(1647,119687567288493311217205314),(1648,77078245444448234050519202),(1649,454892702644117512),(1650,752157768928649289),(1651,9076870067985174806567),(1652,1143984132729872446),(1653,9076626847213796294806),(1654,7181320242),(1655,262463237855265752723526688774),(1656,13826056329),(1657,549493036447842323),(1658,262474421489161483201370275844),(1659,1062976521021759652),(1660,1148550411634647206),(1661,83019436843090),(1662,572024229798355023),(1663,572013783632502857),(1664,463901001410486280),(1665,1062975421307985957),(1666,463901001746030614),(1667,328789163828871185),(1668,277331515939669825596911108140),(1669,631419243951127285784712102050),(1670,4058770141607484596265),(1671,3726571094802407170065),(1672,17613609726801645310645872814238875652),(1673,62129655373895),(1674,68726725271643),(1675,68726724976693),(1676,20771378196846996932004104412875571244),(1677,982952804159415149939734495236),(1678,62129789599789),(1679,2515298598550835435612879314337858),(1680,262474118076930293647676858374),(1681,563017031214809165),(1682,170161456479589615759885613378070143942700),(1683,666600921014648884),(1684,572019281996005414),(1685,702640713217327184),(1686,123315119627687931564097602),(1687,490917101146767368),(1688,69825297096763),(1689,1148550411634647238),(1690,140200014921878),(1691,262474119626695511910847709250),(1692,76473450488725301366169762),(1693,1139514621787815964),(1694,1153061709319880887),(1695,14610330271413866733609),(1696,1144053406257627164),(1697,76473007717346079250292900),(1698,990861195576344628),(1699,68726725247027),(1700,9371612591466857545780),(1701,103366241058964),(1702,141304223744096),(1703,75319768064038),(1704,238715522013962260),(1705,15089733919010300411908),(1706,391858252256043027),(1707,1153061709118423223),(1708,391853304319385607),(1709,140200014921894),(1710,77380587593330983257538729),(1711,1012661248817965633038679588870),(1712,734156016010969188),(1713,906210194089666827543739220009),(1714,9371761222349322895388),(1715,10805313564),(1716,981897982156111924),(1717,9408924972660920434886),(1718,17114095670),(1719,69827377356839),(1720,144295676237479092629783422816950273032236),(1721,981897982156128310),(1722,1035947774888738918),(1723,141304357847136),(1724,391858251249393671),(1725,309522188201282710365987504156),(1726,77380661141591755410653344),(1727,360328107061862407),(1728,1139532215585407016),(1729,9408978989464008540320),(1730,9445557217390704722077),(1731,67623992074276),(1732,563000534983155748),(1733,391858252457369607),(1734,1153061707239112815),(1735,77380661294717437517594704),(1736,423386197420032007),(1737,9408839369076446249000),(1738,76775239046128054444212326),(1739,981897982155915292),(1740,127005875314835),(1741,144296506903556983148246651605430898327556),(1742,10847144917140509089798),(1743,9445872497402636943517),(1744,8523251547150365376681),(1745,815232904736800822),(1746,572024230469156911),(1747,391858252457476103),(1748,490925348289396781),(1749,8449500599101850173470),(1750,574473093752453557095543177385),(1751,10884056434532395089986),(1752,1153022121263513757),(1753,9076843046387410321542),(1754,623994324093648022934819766405),(1755,5111761501465224958596606862622853),(1756,4169401049955797368837),(1757,508960089105932293),(1758,274855635860932423614562992156),(1759,91812912341014),(1760,1824030971037630470),(1761,77380144848943670346776751),(1762,1139536611148849264),(1763,7010609525906457469073),(1764,2150175607069896720337864199553028),(1765,508967238280519717),(1766,495452590436704303),(1767,21103786607844569294944976898525265951),(1768,4847802938558336163927536299507778),(1769,1139514621653581852),(1770,62129655373872),(1771,2555846072391271383468504592400406),(1772,9076626847213796245651),(1773,100615448461384),(1774,1153061703682113693),(1775,9445561724839428112541),(1776,1044936280432255139),(1777,153825243944818340661019213899207897399302),(1778,1416251145350720539751025711291582032141008900),(1779,37480611392548597034950684),(1780,77380587593326033307549858),(1781,436889300593090577),(1782,1148557008569884834),(1783,9408979023550210687004),(1784,4169401049959085973521),(1785,172881721430969244987477809657993226240004),(1786,423386199232012319),(1787,2292174759330715724226834555011078),(1788,8818399452329718177942),(1789,2150098844208105591414070947512326),(1790,734143370419167254),(1791,9335079425928003362948),(1792,851279296895164548),(1793,76473450461726243993059496),(1794,9408979020804318355618),(1795,860244157368016937),(1796,1130507972356915350),(1797,77380587593330981109899426),(1798,631409570884295840426261495943),(1799,8523224525002107011222),(1800,5192923327529889708908190853595304),(1801,172881056005568493751888534610895322628102),(1802,52782397054999),(1803,6789108966739917545608),(1804,270245118056177705),(1805,328789163828887559),(1806,572019281592836113),(1807,311994441502579288907440308268),(1808,1139543209158131872),(1809,8855139770254204936220),(1810,1783520567308533806),(1811,1022421581367271574),(1812,572007736318550042),(1813,21103725760611526509206193100902744108),(1814,1153061709319626935),(1815,1148557008704340130),(1816,1139537714082725918),(1817,139103053307932),(1818,1107986675685154966),(1819,4685909895568966672416),(1820,4549795767484207653078654483685065601673871366),(1821,8523233532201361793186),(1822,626464157735029014700755763281),(1823,1764772674006149489206113163427844),(1824,1157564208629399648),(1825,727939572700690847966047551493),(1826,97926717973401010002231300),(1827,62127776047141),(1828,586853704731351957705168593062),(1829,11601929382714265736136714428289439852273080516612),(1830,1139532215585308700),(1831,21103786607844569405611934390459482116),(1832,32989308690452),(1833,571983915489803958286568579094),(1834,819724957612957749),(1835,72846303851795110653861975),(1836,1747451636101980164),(1837,69825431527479),(1838,5172633493308279806085889004290070),(1839,860235361274994719),(1840,1827021),(1841,6641336826625954054176),(1842,51683154124822),(1843,69825095983126),(1844,270245118055981061),(1845,18135842874286626773811206),(1846,126112335646498822),(1847,232759023514611593209610027012),(1848,30527332525343723445526549),(1849,279253417023889449),(1850,571987392802971689),(1851,95042914159344295185001653690608000865206953725632533),(1852,10000318560),(1853,5192923331761462078352145315700777),(1854,120960372482069),(1855,633901772789718529926966452265),(1856,432393397144576053),(1857,52779309735945),(1858,454896551404675113),(1859,1148557009375125666),(1860,77380587336596663882236064),(1861,5192923329040641060474117315379361),(1862,564557484106178382911016960132),(1863,144296839433669864773165352837227412168722),(1864,9445881522748598812855),(1865,188188649182051792399852929030),(1866,72542264296180370182430761),(1867,8855256872091927633990),(1868,17614339905927684190041041413173665798),(1869,1182078346348020445500741730946190732085747743),(1870,1035917530801823766),(1871,1182076985717155296459112654789294965095809041),(1872,950363987329343654),(1873,348491351847953531314017553326820743880733)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507515,get4 s2507515 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507515 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12aa5e6c0f11799 0xbd43db4ea58c42 0x26e63c809b0d4a 0x26c4228b4f1085) (w 0x2f4401e81f50342 0x31b42508593076e 0x1a8c33a88f109d6 0x2a343f685e10c5a)) (q (w 0x41c19f891111a6 0x360c08080510216 0x3a5a04dc34b0612 0x14404d88b3148e) (w 0xc241a58d830202 0x13dc0788e9c80a3 0x14602887ab1ada 0x3a5a04dc29b0371))) (q (q (w 0x22cc5238bbb1c5a 0x1eac4778d6c8d4b 0x1a94634809b06aa 0x23dc26f84e30612) (w 0x49c0a5405180a2 0x26e0a880f10a32 0x1ef43d68b910f7d 0x26e04d894c824f)) (q (w 0x211447e8b911085 0x47404d88b08297 0x52c152894d1b22 0x29c0108093024e) (w 0x12841db803917a2 0x57c1d0810f0212 0x185c2308c5d090a 0x18b42758c6d0af6)))) (q (q (q (w 0x1e24351867511e2 0x2a344698bad0bc2 0x3084193834b067e 0xe7a049ce870b62) (w 0x16cc46981b9021a 0xf4c405409b9642 0x43607884b1179a 0x49e3bd847710f1)) (q (w 0x52e3b384770f6d 0x4343b784771079 0x13ac28c81270296 0xa7c30280990d46) (w 0x132c2d988d30136 0x3a1c04988f71642 0xbfc5f440939842 0x3a5417a84b106de))) (q (q (w 0x21fc523881909ee 0x432093c7c51166 0x1fbc3d58d6d09ee 0x14602881270126) (w 0x3a441aa88ef1095 0x87426f8457135a 0x30dc3fc87c51c5e 0x38a028c0510c7e)) (q (w 0x213c55c81b706d2 0x3a8c1a58a8d13b6 0x252444187a707a6 0x1f2466488010612) (w 0x39f442b40938536 0x146603683f681c7 0xb2e18482cb1571 0x1a9624386211481))))) (q (q (q (q (w 0x190440f855f1049 0x20b446984f70f12 0xd1c1a587d10f5e 0x157c3d747ed986e) (w 0x46c007819d13fe 0x2eb44d6862f064a 0x26c469829b0516 0x16cc32a8a430cc2)) (q (w 0x27fc3e8409b9642 0x243a08dc16b0432 0x26b44168219860a 0x198408d88d30136) (w 0x26e59085b3186e 0x3a3208dc2191049 0x86659085b30892 0x16cc469811b1359))) (q (q (w 0x1f4204dc09b1642 0x46e0b780110432 0x26e32a8a430136 0x210c16a81731685) (w 0xc96317881f108a 0x1ebc2ef80130431 0x26c27584f70d46 0x26b43178641064a)) (q (w 0x164c2d9811b11a6 0x2c8452184df093a 0x308432a87ed11ee 0x207204dcc370b62) (w 0xe7a08dcbcd00a6 0x3a7c5bc878502be 0x47417083551106 0xd1c43788c111d6)))) (q (q (q (w 0x86641b87f70f4e 0x184447f85dd0445 0x149c2b88e0b173a 0x207410c88ad0b56) (w 0x3c408d88b700a6 0x1e9c0a883471002 0x150a08dc8370fee 0x8541bb4219893e)) (q (w 0xc143fd43258422 0xd2c469878886ef 0x127623d87788893 0x19e224fc24b1419) (w 0x39240fb8ccf1bfe 0x1fb62738c408f13 0x2fbc6ae86570785 0x18d456486788ff7))) (q (q (w 0x218c44b48ff85ae 0x218e414880f112a 0xe2c65385df0ce9 0x31b459084df06f2) (w 0x177e45085ab0b62 0x37b462e8e8b14b1 0xcfc3f38ca70446 0x1ea46368b2109be)) (q (w 0x39ea33ac5ab0b62 0x215a520ce7f0c66 0x18cc2c984a1076e 0x2904193867b0cfe) (w 0x2102520c2c7018a 0xb041528a4785fe 0x245457f8cee9593 0x21025a7c2a51cea)))))) (q (q (q (q (q (w 0xf4c28c4bd19542 0x118424088750eee 0x138c65385e30c2a 0xbfc72a451989be) (w 0x3946754be99052 0x141c08684b11082 0x18a43dd887507a6 0xd2c2d58bef19a2)) (q (w 0x225c28c8e03112e 0xcfc7018a8d175a 0x14662d5880f0fce 0x15c40368c27112d) (w 0x1854308877708c2 0x141c34885c302be 0xe6c1d183550f76 0x21d45218e0b0c8e))) (q (q (w 0x1f9c4078be90a32 0x3144ec45198b56 0x319425046918942 0x2eb46e149d98a86) (w 0x2b325f4c33f151a 0x137c653845b060a 0x1f9c1a388fb069e 0x3c40c745b18b62)) (q (w 0x37472d8d26831f 0x236a566c2b90cc2 0x290c31a88db81ba 0x2aec5ab4c27868e) (w 0x248e4918633068e 0x1a8c43a84eb0abd 0x178446988971082 0x1f9c3dd8c371d0e)))) (q (q (q (w 0xb2c5e8455f8422 0x228441487e70f76 0x2a346f442cb8abe 0xb2e3f382cb16af) (w 0x1eec5e8c2571081 0xb2e02982ca9883 0x31a413884531d15 0xa6c55c81b706d2)) (q (w 0x22845e885e30422 0x138c26f8ca70abe 0x29f22afc7e70f76 0x141c1e984b11456) (w 0x225c314863510ea 0x210469c80ff0cf2 0x6e445087bb04ae 0xc2414d83a30fce))) (q (q (w 0x22543f3855f151a 0x137c2718ca681ff 0x2a322afc7fb0373 0x218a2f1c29b18ce) (w 0x38bc47888fb0b26 0x2fea515c8a10fce 0x3142e184a10c5a 0x210415282c311ea)) (q (w 0x21d42bc83d31b5a 0x38bc44b88fb112a 0x2a34142832711a6 0x10bc51587e711ee) (w 0x2a446a288f113d2 0x28ae45086550cc2 0x378a4ffc0dd13fd 0x311c06285c71576))))) (q (q (q (q (w 0x6a457f894d1426 0x2a5a55dc3d3054a 0x2c0c69e84eb0b86 0x226442c8abb1082) (w 0xc9c3f38e2f112e 0x1244259887511ee 0x351447885b7194e 0x203c45086610372)) (q (w 0xa9470a82e29577 0x236a632c1a917a3 0x18bc6328829068e 0x203c22d863f112e) (w 0x227455d8e2d1082 0x2aee45087e71bda 0x41e24881070941 0x14dc29d810b03fd))) (q (q (w 0xa141848d83020e 0x23dc2db8a8d194e 0x22843f381b911e2 0x32cc4f741079576) (w 0x21d41e989db0217 0x18fc44b87bb01e2 0x21043f38ded08b6 0x22a229bc8a11c5a)) (q (w 0x1f1229dc81910d2 0x170c5fd4c6584ae 0x1284518862d1832 0x253410b80c5018e) (w 0x1282633c5230a5e 0x9cc6a7462d8c5a 0xee40f88b229967 0x5ec5c889551686)))) (q (q (q (w 0xa2c5464b238a46 0x17bc028880e999f 0x17bc02888969a4f 0x2d1450b4d39986e) (w 0x306453e88cb04aa 0xa9c0158a310d72 0x25541648625016a 0x10842c98b21064e)) (q (w 0x5ec5968b910a62 0x2d634083a70a46 0x34e405a80511129 0x20a21d3c5ef1a4e) (w 0xe9e1d3809b0b62 0x238446582dd11a9 0x20744e285b185ea 0x285e4b1880f1016))) (q (q (w 0x28c640e82570f59 0x33bc35284e70f4d 0x23bc078835d095a 0x3145998c3104ae) (w 0x30ec2c98b2a968b 0x1edc73b87871162 0x25545998b450f92 0x3644518817b0fc2)) (q (w 0x30c41528cc9023a 0x11ac23184009463 0x48c0958e290a2e 0xa436086b916a2) (w 0x474618894d0582 0x2dca5a2c2a51b22 0x474114c8b10452 0x13d473a8b4f1a62))))))) (q (q (q (q (q (q (w 0x34e61528aff1862 0x225a518c5ef1461 0x285c5188d4596ee 0x57c7104a178572) (w 0x1eb464c876b1463 0x332440587cd100a 0x35760af87849a9f 0x213c3e48c991c42)) (q (w 0x2c8a6d6ccc91106 0x306431284890b9e 0x2dcc1df4dc39196 0x132c5928717058e) (w 0x2bac28d8b470df2 0x1edc61d879502a2 0x312c29186611b86 0x2d0c21085931666))) (q (q (w 0x36b2592cb9102f6 0x33246a78b251002 0x32468d4b258bde 0x2d4426582c7018e) (w 0x1fb26f4c1510a36 0x34ec3c8839f12f6 0x25ee5ba876f02be 0x3884518815b0ec9)) (q (w 0x17bc64c8de912f6 0x5340a5851c92f7 0x25ec3d88e211462 0x33246258dad1992) (w 0x18220a5c17b1666 0x5341be851b0996 0x21e441e82ff1c42 0x52e6648dad0296)))) (q (q (q (w 0x2dc46f487ed0f15 0x1f543d587df0fde 0x2ccc0a5816d1002 0x33246258d4f02f6) (w 0x354c591414b964a 0x10841de84ff0802 0x218c5c88b2d1b86 0x22845bb8439112e)) (q (w 0x203c43a8a410372 0x285c0a588591132 0xae41d385ef0cc2 0xdf612b87bc8297) (w 0x28c43de8c990ef1 0x22b427a837d1086 0x52c44a87eb10ee 0x46c3e4414b874e))) (q (q (w 0x213a08dc5ef1992 0x182641b811b18e6 0xc144918c5513e9 0x218e3d787ed81ba) (w 0x5f41de806b005d 0xf341ea872b0d72 0x1354097812b099e 0x218a017c5171836)) (q (w 0xe9c30484f504ae 0x28c43b6412f8296 0x207c3e887af1932 0x218c27a87ec90c7) (w 0x52c30484f5025e 0x1fb4412412f874e 0x52c30484f5025e 0x2b34450412f874e))))) (q (q (q (q (w 0x4bc0a58829074e 0x182626a851e825f 0x141c3dd47ed88d6 0xdf4639884290c7) (w 0x52c09788ad1056 0x164c4f3412f874e 0x5ec33d88f1064e 0x17bc028414b8caa)) (q (w 0xe9e05a889686fb 0x26a491cacd1051 0x31324bdc81d1a4e 0x202c4f3cbe907a6) (w 0x276440983b70786 0x195c1a583471c06 0x2fbc48c86310c66 0x1eb250bc7cd0b56))) (q (q (w 0x2b3628d8a4182a2 0x25ec27a8a170996 0x4bc2d58c3b0f1a 0xf0c4f3888292f7) (w 0x380c4ec88b7076e 0x18cc32b834b068e 0x2fbc48c88010c62 0x33224f3c5ab18da)) (q (w 0x146c27b87af06fa 0x1f2250bc9e70996 0x2c963d38b2382a2 0x285c4f384e706fa) (w 0x279c04d883693cf 0x285e15c809a93cf 0x263c5c581950445 0xd1c4278b9d1c16)))) (q (q (q (w 0xae450b88010236 0xd64709498f93ce 0x279e1528aff023a 0x18543ea838b18ed) (w 0x1204695438b97d2 0x279c61d838b08c2 0x2d6461c86910786 0x195c31986290b56)) (q (w 0x1a242e18919064e 0x2fbc323868d06aa 0x31321c5c98f09ea 0xedc30a8825154e) (w 0x380c3e889d9175a 0x24642d583470696 0x2fbc32c86330c62 0x191c34485c30716))) (q (q (w 0xe2e4c784f517de 0xb0457f8b5b11c9 0x2d64152811d13ce 0x296417f8d728caf) (w 0x138c26f8a8d17d2 0x5443d54691829a 0x1a444f3c78b13b3 0x30e427a83270cae)) (q (w 0x5543b4469189ce 0x6c00880170f16 0x170c30a829f1c16 0x1a4452186470d12) (w 0x1a4627384f50b56 0xd1c3e88be91ad1 0x5ac10c87d0942f 0x1a242e186151c16)))))) (q (q (q (q (q (w 0x290c31886350c8e 0x138c26f85ab142e 0x146c28b84610d22 0x263c27a838b0996) (w 0x19d210cc12f12f6 0x309c28c88a10bbe 0x25ca097c219025e 0x146c28e8b4b099e)) (q (w 0x60c6c984eb12b6 0x2d0c6338b470a5e 0x38bc3c688130a46 0x2074401834d11a6) (w 0x20443e688151032 0x164c1938661100e 0x90c2de842f082e 0xe2e062862c8433))) (q (q (w 0x210c469894d17f6 0x21da0a5c14b1a7a 0x52c2e185f908ea 0x14ec43487eb115a) (w 0x16f42178593064e 0x2d8c412414b8486 0x38bc4168d3d103e 0x17ea28cc8370fa2)) (q (w 0x20b428c85c31a1a 0x20ac3e888371c5e 0x164c10c814b1066 0x1466520878c8433) (w 0x5443d745df869a 0x19d61a6878f0c5b 0x52e10c85df0296 0x201447e83690e85)))) (q (q (q (w 0x8663d687cd04ae 0x261c19f876b15aa 0x1a4627a87cd1032 0x14ec434895b10ed) (w 0x76a29dc4f5064e 0x2d0c0dac1e3036a 0x2c14380817704fa 0x1bcc3d78b59031e)) (q (w 0x92457587290802 0x1f441a68a8d0f1e 0x1a4429d88331056 0x105c2c9851d02c6) (w 0x2d6461c82430b7a 0x1ef20a5c14b09ea 0x21a41a6879b02a2 0x52c2ef8675064e))) (q (q (w 0x39fc41b414b8b26 0xf9a20bc8ad103a 0x15fc2b38565038a 0x27dc5468813038b) (w 0x22a2348c7cd1032 0xc9c29d8e7f0be2 0x20ca29dc4f50a3a 0x170c348853b1cc6)) (q (w 0xc9c20b84f50d12 0x18a431886330c8e 0x1d0e0a588f10cee 0x1fac54682ff04b9) (w 0xc9c32b8e7f1086 0x2ab40e28a8c84bb 0x1d0c0a6825d0fa2 0x30e434485c30d22))))) (q (q (q (q (w 0x18cc323841709ea 0x19dc66886290c62 0xd1c193814b11e2 0x57c055414b825e) (w 0x11840e2cad5012e 0x100c4c3851d0ed6 0x15fc2b246778f9a 0x2b5404b80ab089a)) (q (w 0x5340aa876b0d23 0x2a34409878d0cee 0x20644fb8c3b0696 0x19de27a84030f9a) (w 0xd2c54681c50ed9 0x1f44230847b1876 0x19dc29d851d1066 0x105c27a86890b86))) (q (q (w 0x195433983270c66 0x18a431886470cb2 0x1db20e2c4031522 0x2a343c781550d22) (w 0x1f445568c3b0696 0x19dc0e2814d04ba 0x13d461c86890b86 0x18c43148327082e)) (q (w 0x196432386350c66 0x100c54886730caa 0x52e097814b068e 0x17a435184eb1599) (w 0x25c05541c586e2 0x11843b5809795aa 0x146c28b814d02aa 0xd2c54681c5138a)))) (q (q (q (w 0x1f346c0878d067e 0x71627184e70996 0x2c0405a821d1ae9 0x2d65b784151ad2) (w 0x2a3446985e90d45 0x3a143ea425d8696 0x38b412e87eb0fa2 0x9244854415864e)) (q (w 0x25545468623054e 0x21bc41b88c702f6 0x2d420a88ad1002 0x13d427984ed064e) (w 0x3a143e8441789d6 0x27c56a8ae70fd6 0x105422e80990156 0xcfc0a683271c5a))) (q (q (w 0x32471f40ab8696 0x189415282a911d6 0x5ec4aa81510592 0x2ac45688370f4e) (w 0x25e2055c327016a 0x35a44aa88690c3e 0x242205acb6f1776 0x23ac01587f50282)) (q (w 0xb2431289a70552 0x195c42d817b12aa 0xcfc04b8a8c882b 0x1db43e880978696) (w 0xcfe230883308f6 0x1fac45480970939 0x30e405a833f082a 0x145c0a684610156)))))))) (q (q (q (q (q (q (q (w 0xd1c19384170a36 0x139c26f84e3038a 0x2ae097814b0996 0x2d65208be30a35) (w 0x308447b878d0996 0xcfe0af892e8297 0x5340aa893b0f19 0x1f3419f876b130e)) (q (w 0x191c34683551032 0x52c4e2881d0cf6 0x139c28c851a882f 0x52c4e284170996) (w 0x38e07182c6882f 0x18d407188db106d 0x19ec45685930c66 0x2ba163c8f70cfe))) (q (q (w 0x8ec1228099021e 0x195448182070b7a 0x145c2308b25029a 0x31c711410f8a36) (w 0x1fd438d86c11696 0x10643108cdf0802 0x215c59985311656 0x13b4279817b1076)) (q (w 0x13dc3de87af040f 0x217466489030b26 0x1f8409488688477 0x2bb43de87af0f0e) (w 0x240c2c985bd19ae 0x39c43f04519829a 0x1e145788aed054a 0x20043d3883702aa)))) (q (q (q (w 0x147c0a68519115a 0x132c08784f70476 0x105c16384e309ce 0x53418289f4821f) (w 0x1466265823b8a36 0x16f4120821113fd 0x43c33084e31206 0x14646648417058e)) (q (w 0x43e20b82c7021e 0x4a428d82070a3d 0x1de2103c8691076 0x1fac4548987067e) (w 0xcfc3b642c789ea 0x38c41987d1130e 0x18cc33f8593058e 0x191c27a868d06aa))) (q (q (w 0x42425042c78cf6 0x329466b85bd085a 0x1a341aa82c7029a 0x191c319867f09ea) (w 0x319442541098cf6 0x18d446d8108858f 0x2ac08784170cf6 0x335c2de4109825e)) (q (w 0x2b9c69c87e0885b 0x10540bd81e30146 0x9cc27a8b591872 0x11ec578876c8147) (w 0x127228cc8330fa2 0x28c3f588a915e2 0x10b433c86590a32 0x19841cf839d05fe))))) (q (q (q (q (w 0x294c41940a3829a 0x14c4297817b0832 0x11bc529442d91aa 0x16f4112842d1152) (w 0x191c30d86790b26 0x30e43468adb11aa 0x28a216c4f516b2 0x146c28b842d06aa)) (q (w 0x132c271823b09ea 0x43c27a84170212 0x202a051c12f0156 0x372c64840ab92b6) (w 0x85c2e182c1018e 0x364c35182a5129a 0x23c42c980ab09d6 0x1e344018813038a))) (q (q (w 0xd341a38ded043a 0x201c3e68819103a 0x426193852b0cc2 0x1fe4463821d024d) (w 0x324360410f825e 0x474152894d15fe 0x20e456e883d024f 0x17ec57185c31a7a)) (q (w 0x164c4ad851d064e 0x71628d84cf11e2 0x30c4093887b15b9 0x250c0af8a86824f) (w 0xc9c0e28127107a 0x146c267851d12b6 0x22c20e2c95b104a 0x25341608aff02f2)))) (q (q (q (w 0x1e7a11dc11d054a 0x30846cb4417869a 0x374c193823a885b 0x12cc2168e2d1a76) (w 0x19840e2841702c2 0x147423389750a36 0xd1c47885b71896 0x37b20e2c95b1106)) (q (w 0x17e42e186a30f56 0x2041068b7c8477 0x1b0436486d915ba 0x31c0ba86b30016) (w 0x25341608aff0192 0x83623d846f054a 0xc9c11d850f0f62 0x355c41c84f709da))) (q (q (w 0x331a11dc4eb0caa 0x1a8c2e18a130952 0x8ec4e444178352 0x33244788593068e) (w 0x6a462388b08477 0x1e72216c2a515fe 0x12761a68def0c7e 0x6a44a68b6d0859)) (q (w 0x14661a38dd2885b 0x355c24e842d1a75 0x350428c83270caa 0x7160e284eb0476) (w 0x43a11dc91d1a91 0x4bc0518109038a 0x10b6216849c838b 0x147c1938c31041a)))))) (q (q (q (q (q (w 0x83628d84f709da 0x2c0c3ea825d1ae5 0x1f4412e8d68893b 0x13ac24e820d068e) (w 0x138c28d8cc90a36 0x43c0e284cb09be 0x426051812f0212 0x88437f41c58bbe)) (q (w 0x38e430d86531582 0x49c1ff8489097a 0x48c095851708ea 0x1b0435f8175129a) (w 0x30c408e86b70e46 0xa9457f82c102f2 0x49e193842c8247 0x93c2eb8e070d45))) (q (q (w 0x1d6c2fc85ff0b86 0x1afc27584f30a26 0x253461880c70246 0xa94160817915fe) (w 0x83608e88b08247 0x164c19381230859 0x124255412391e2 0x93c31288eb10c2)) (q (w 0x17fc1618d510b0a 0x312c28a812b0bf2 0x11d44a1883c885b 0x164c0a6842d0a2e) (w 0x250c69d453b91e2 0x14ee0a683270a76 0x13dc2898aed1b1d 0x23c42c9853b09d6)))) (q (q (q (w 0xd1c3d741238246 0x48c29dc51902a2 0x48c1a68b248247 0x1eac04b87668247) (w 0xed46a14097959e 0x6400983c3003a 0x9722efc4e309be 0x118423a80970fbe)) (q (w 0x18a62ef84e309ce 0x145c27587ab04b9 0x5440b985df0c52 0xa9409382c102aa) (w 0x49e265814d064e 0x13ac28b8461012d 0x5340aa8151093a 0x138c26f84e70996))) (q (q (w 0x39347168d3a812f 0x139c0518127012e 0x48c2738b250a76 0x25e0e2810f0212) (w 0x1f12084c14b1039 0x48e3d1810f82a2 0x11d4093c1510f6d 0x52e26584eb0a2e)) (q (w 0x37b41cf8c230d45 0x164c0a8814b0f56 0x53432a867b1206 0x144c5e687868297) (w 0x9cc31f85ff0f3a 0x37b43c8839f08b6 0x52c7268e331c5a 0x19ec27389030b26))))) (q (q (q (q (w 0x22ca0a5c14d0caa 0x115c42584f7179a 0x1fe45dd8e2d0f8a 0x240c2db812f0212) (w 0x195433d84df0146 0x105c3df41c5812e 0x1ec43d584571bda 0x13ac27b8d5709d6)) (q (w 0x195433d84cb0a36 0x97605180970212 0x25c084814b0389 0x220a0a5c25d0146) (w 0x1e120e2c4f712b6 0x9764638a611786 0x71646381c50f91 0x24bc1aa836912ed))) (q (q (w 0x164c2dc87c904ba 0x2c9220bc8010cfe 0x105e0a6841709ce 0x105c41b87f71649) (w 0x25c084814b038a 0x86204bc0a3025e 0x13d44c3876b0512 0x29041a587cd151a)) (q (w 0x28e40c834d0f1a 0x31c3128bb50d71 0x5d46a882c10192 0x2bac124872b123e) (w 0xc9c3fc87a3151a 0x13d44ba8c39069a 0x31c02180708213 0x35440f181db0192)))) (q (q (q (w 0x2bac48f817504fa 0x58c4ba8b591872 0x261c4ad8b050a3a 0x9243ca807189ea) (w 0x13d44ad834d151a 0x2c14084895b0fbe 0x13d428e816316b2 0x27dc18983648213)) (q (w 0x256c3db414b9282 0x42608487c509ea 0x7160af82ff0741 0xa240c7881f06da) (w 0x2a344c3876d0f5e 0x13d408488330fa2 0x712084c3470146 0x70c10142198512))) (q (q (w 0x105e1a681228627 0x34ec22bc3690431 0xd2c1a681510132 0x115c3d8449d951a) (w 0x187c61244578132 0x133c6a882c30b52 0x13d426a812b085a 0xd3422b442d9872)) (q (w 0x279c24e8a8d0696 0xc9c27a8c390cae 0xd1c0518675069a 0x28e09780970212) (w 0x4264fb861d18e9 0x115e4fb861d1195 0xd5419f83070f01 0x132c33d86470d1a))))))) (q (q (q (q (q (q (w 0x13d43fc851b0a3a 0x14ee09780970146 0x195c29282bf1a71 0x149627a8b591872) (w 0xd543ef833f0ee5 0x132c33d86470d1a 0x14ec4ad851b130e 0xcfe051809709ea)) (q (w 0x14ee4198c731095 0x34c434288e51a71 0x195c1528d91023a 0x139c04c45df89ea) (w 0x53417f825f147a 0x212c0c787c484bf 0x18a63fc84f504be 0x2014329c18f0f59))) (q (q (w 0x195e27a87cd04be 0x17fc3468273162d 0x19fc33d85930c8e 0x13d423a8b6b0996) (w 0x32944ec8e328cb3 0x196441e82ff04be 0x13d433086570a4a 0xddc3d74657829a)) (q (w 0x53412f883d031e 0x236c3e8437789ea 0x195c32c837702de 0x6a46944377829a) (w 0x4bc1bb86288caf 0x25e19f80a3012e 0x20a2051c1a9198d 0x1f9c1a3821d074e)))) (q (q (q (w 0x374250433f901e 0x25c19f889486ef 0x4bc04b88a11576 0x27dc51c8896867f) (w 0x1664420895306d2 0xa8c30f82a5054e 0x25544348ac90842 0x226442c817b10b6)) (q (w 0x38421d3c2490fce 0x151c53a85930afa 0x21041aa82188c53 0x1eec2838aa11282) (w 0x18a410cc27f0eee 0x22543408b77112e 0x2a341a38829074e 0xc9c19f834b0fce))) (q (q (w 0x25c407812f113a 0x3240d586c08c53 0x5d46a881db018e 0x17f420e84010b52) (w 0x19ce2e28a75127e 0x10e45bb88970432 0x20a41d386290372 0xd2c1a38a8d0f32)) (q (w 0x226442c8661069a 0x25c44e880f0fce 0xcfc3408327025e 0x1eec72f845a8433) (w 0x225c716863f1082 0x164c44a817b1686 0x240c097880f1576 0x228432a867b0372))))) (q (q (q (q (w 0x27fa19fc0970432 0x84412088290cc2 0x240c219812f0b7a 0x25c10c86550cf6) (w 0x2284097833f1576 0x236c414433f812e 0x164c319863501c6 0x864407867f0cf6)) (q (w 0x3512071c097112a 0xa9c154802b13a2 0x255442d82c90b32 0xae444c885910d2) (w 0x242a1d3c17b12ce 0x171429181a5127e 0x259c1d383291a8a 0xae421c868110b2))) (q (q (w 0xa9c71543a782f6 0x21a44aa85970be6 0x82a22dc27d04ee 0x2d3c420820b85fe) (w 0x9cc13f877708b6 0x226442c817b074e 0x23fc46d43a78872 0xe9c41480dd060a)) (q (w 0x225407184e30372 0x864097889d101e 0x27da071c097067e 0x191c5bb889710c6) (w 0x4bc04b889d0cf6 0xe9e19f86810432 0xcfc340809716ed 0xe7c703884088b7)))) (q (q (q (w 0x9fc3bb815f0416 0x116c44b867304e6 0xae41d381b90872 0x203c44c88590cc2) (w 0x8640978097113a 0x368a097c52b067e 0x248a0dcc0dd1cb6 0x25c19f80e3025e)) (q (w 0x139c3fb83a681c7 0x25e04b80e30f32 0x2bec63a84a70fe1 0xc4c54640e38b8a) (w 0x11d4405412f86fe 0x82c520851c8417 0x1abc40c86ab138a 0x10c4250420b812e))) (q (q (w 0xfa409f8c450c66 0x139c06b815b0433 0x82c3c68313869a 0x182219fc0970d5e) (w 0x179440943a788de 0x32468d8cbe87d3 0x169c5a28dc3018e 0x58c394874f0e56)) (q (w 0x2bac27a89750a3a 0x27ec0748d1a8863 0x16660648b4a88b7 0xba2f9c5a710b6) (w 0x1cf426e402f92be 0x1826357809689bb 0x10c63d984310be5 0x17ce4198c73058d)))))) (q (q (q (q (q (w 0x17cc2d381330861 0x1ca4395874f0e36 0x22e44548b5d02c6 0x58e26787b30cc2) (w 0x5ec42d85990591 0x30b452480ae8863 0x18ec56a82eb10f2 0xb5c4878ad90c72)) (q (w 0xc1441e88db0682 0x20945a4815f068e 0x15fc48b87df0ee6 0x4cc71e883a85d7) (w 0x1c6c1758431064e 0x1ecc4418b590e56 0x21dc35584610996 0x58c4ad846708f6))) (q (q (w 0x133c4ba833f012e 0x4ce304851d0a36 0x4cc0a886090f89 0x4c409582c882c7) (w 0x2554749885a85d7 0x12f436b434182f6 0x189415488eb01ea 0x4945b087e10c3e)) (q (w 0x78c02183410252 0x11bc23a85f712ce 0x2ccc1758517040e 0x54409087b302f6) (w 0x247408e802e8253 0x81e3d988c10476 0x211431c80731781 0x236c48781110ede)))) (q (q (q (w 0x1ebc1a3830518e6 0x4741e58e4f01ca 0x1ecc0178c1b0006 0x132c0a88155029a) (w 0xbe50d8b590a2e 0xbc11dc0dd0f5d 0x544330857f040e 0x5443db80970d56)) (q (w 0xcfc09981630252 0x11d43db402f8c12 0x58c0998151005e 0xbe09981510f7a) (w 0x442094c6ab1991 0x4a4017413380e6 0x256c3ca402f812e 0x22c40358df682c7))) (q (q (w 0x12b43fa87950166 0x1e7c43e80c50d4a 0x2dac3ca420782f6 0x105469882070996) (w 0x38c3ce812f02c6 0x1984292879105fe 0x1e2c35587a70f66 0x132c46c867c82c7)) (q (w 0x18ec16b879516d6 0x243446d83050c6a 0x1e9c0b185190f1e 0x25c35583130f46) (w 0x58e0178609067e 0x1e9a103c3130f35 0x13d4175c6ab0626 0x25c017820702c6))))) (q (q (q (q (w 0x474207402f8c12 0x23ac6c841639896 0x47462586c102c6 0x11bc26a8516840f) (w 0x103e5ac88c0867f 0x52a20ac4f51c6d 0x52e694894104a2 0x206435589c50155)) (q (w 0x37ea055c0970d5e 0x122c19786b91cd2 0x23840d280470c4a 0x174a218c2f51196) (w 0x2354237c68904b2 0x116c3e244bd8c3a 0xfb43d081790aff 0x10c425e84ab07aa))) (q (q (w 0x19845ae87b30bbe 0x19845ae85f31172 0x1ca4377875510fe 0x22e471b86fd0e56) (w 0x133c3d9866116ba 0x4d2218c51d0a36 0x1fc53a8b730462 0x51c6f986ff04fa)) (q (w 0x69430e865101d2 0x25044fb814b0fe2 0x1ca42e286571a52 0x147423387270e26) (w 0xd9203fc51b099e 0xe640388ad50616 0x187446a89e306aa 0x12b4024849680e3)))) (q (q (q (w 0x4bc03841358956 0x57c292883d05fe 0x1f7c3b9882510f2 0x147423d895b0cc2) (w 0xc140998c2c80e3 0x1c40af834701ba 0xe1425880e50ee6 0x187424386890bea)) (q (w 0x1c4c391807f026a 0x103c44187270dfa 0x256c23d84670d56 0x147426584cf0862) (w 0xf02038c7b30a36 0x11d44c183f100d6 0x175c10085a880ff 0x1d5403f83d31ac6))) (q (q (w 0x161437c86fd0e2e 0x1c20a3c475120a 0x1aac46040718252 0x51e3d981468297) (w 0x256c100c6ab1105 0x1dc2118c66116ba 0x31945a9838585fe 0x57406b813f010e)) (q (w 0x1e04459834d0f46 0x11d423b88cb0f46 0x39456d83550996 0x38dc0b08489095a) (w 0x147428d823116b2 0x25c055860900e2 0xd42218c6611896 0xe1441e44bd860a))))))))) (q (q (q (q (q (q (q (q (w 0x21c25e88250a4a 0xd3406b815b027e 0x19843ca877310f2 0x10c443f847b13ee) (w 0x2b6c256835501ca 0x38dc0b084890c9e 0x1474265823116b2 0x1c43308c4b0a36)) (q (w 0x4a404b80ab0c12 0x4a44ba4071812e 0x1eb2038c09700e2 0x122456d84ad0282) (w 0x25c355881d138a 0x4a632988fc8157 0x207446a83550732 0x4a40884231869a))) (q (q (w 0x18411884ad01ca 0x107c2ff8ac704e6 0x35c05584dd0846 0x112c23a820b0f1a) (w 0x20744e2881916d6 0x198440a86ab0d5e 0x1ecc038814d012e 0x43e357810e8157)) (q (w 0x37ac08880a50f01 0xedc1e388670732 0x121c46a84a106aa 0x303a094c2ff0ff2) (w 0xc43af85b90b6e 0x32ac08889c70cfa 0x22cc07285270c86 0xbfc09488cb095a)))) (q (q (q (w 0x4fc41985df16a6 0x139c1a680d7097a 0x19845ae810f0f46 0x103c35787b3029a) (w 0xb0c48e40318d56 0xf342558c1b0c4a 0x133c098812b028e 0x11d428b84cb067e)) (q (w 0x1ac4fd8756821f 0xedc2118ac71ac6 0x122425384a1028e 0x306c1e983cd090e) (w 0x4a623a85170996 0x55c31387370dbd 0x383a105c0f1054a 0x21c105884f05fe))) (q (q (w 0x22dc3d38801013e 0x340c0f1420b81ca 0x9740368a5d0b26 0x25f2118ca610f0a) (w 0x1ac162845b040e 0x2b1c3ae875703ae 0x164c20f8d630bfe 0x191c25c867d028e)) (q (w 0x12b4118820b0c3e 0xf4c45b85270252 0x306c41b83cd07aa 0xd3406b84bd027e) (w 0x14ac330810f0f4e 0x145c26587b3029a 0x9f4552410f88ea 0x2b1c01681e30f42))))) (q (q (q (q (w 0x122c46a86c100d6 0x1ca4379840108ae 0xb7413e8a528253 0x2b1c0168d5f03c6) (w 0x12b4200820700d6 0x10b20a3c44b0252 0xc143d7420b8262 0x82c11d82318222)) (q (w 0xc1e08ac700c2 0x12b4072814701ea 0x1b5403f83d50252 0x133c37c87270e2e) (w 0x534330833f02a2 0x145c355840f0f66 0x55a03fc44b08ea 0x379435c8b050dc2))) (q (q (w 0x28d41f8806b094e 0x137420f8d59158e 0x11d43d984890916 0x1ac13e81e0828f) (w 0x55a105c6b70dee 0xd6410586df13a6 0x5043d9811d05ba 0xd9418886268417)) (q (w 0x1b7c36e87370e1a 0x15f211dc14102ae 0x5cc2a185450a4e 0x17fc0f183b70b26) (w 0x97613f806d14ba 0x167a0f5c20b03d5 0x8c2188cb0508b6 0x1bdc69882c9121a)))) (q (q (q (w 0xc440ab897d0dbe 0x754030806b03d6 0x2b1c2e6827d03ae 0x108c20f85f90bfe) (w 0xf543d9814d09ba 0x51c25680e50956 0x103c23a85170896 0x8ea0f5c6610d56)) (q (w 0x2b6c49f82590416 0xf5412e81eb0c9e 0x1fc0a384ab095a 0x145c087844b08ae) (w 0x1984207803108ea 0x2ac038802f0a56 0x332404b86af0d56 0x1c5a017c0970d56))) (q (q (w 0x1abc43f40318d66 0x31d203fc02f012e 0x27dc41e861d05fe 0xbc09340ab8cae) (w 0x376c707410f80e2 0x4fc3ef89a3010e 0x1eda0a3c2ff01ae 0x20f40a387731c3a)) (q (w 0x12f443c88250a4a 0x1e5405584e7069a 0x202c03f814d0cc2 0x1aac087888300e2) (w 0x220c27a802f012e 0xbe01780970d56 0xf4c3108c8b0961 0x121c62140719196)))))) (q (q (q (q (q (w 0x2ff42c288f880ff 0x232c0d686210912 0xdf445b40ab85ea 0x17745ab410f8d5e) (w 0x15d452b81478c2e 0x20b20f5c29b0d5e 0x132c05581eb021e 0x146c4ba846108c6)) (q (w 0x2ae2f7802f0a3a 0x1f40aa837d0f09 0x31401481111162 0xc9c152894d0582) (w 0x1abc184814d0746 0x3c43d7802f0536 0xd5464a80e501e6 0x1ecc055814d0742))) (q (q (w 0x1abc08e830900a6 0x51a055c02f0536 0x147428d84610996 0x5341d041478d5e) (w 0x2bf46f08355028e 0x63c2d887bf0aea 0xa6c35783090156 0x1abc1be40ab805e)) (q (w 0x24e01786af0126 0x26e357809b0235 0x51a049c093021d 0x30dc52b87a71646) (w 0x252404d80930aea 0xbc18486af0536 0x26c0c787b68137 0x14446340ab8156)))) (q (q (q (w 0xc246c18b2480a3 0x20ca087c9e7029a 0xbc029895b00a2 0x25341c589ac80a3) (w 0x2a441938407085e 0x27a446988f111ee 0x3a3c4ed411b8caa 0x1e9c45b87c9099e)) (q (w 0x47408d88ad081e 0x43c28d84cb12ea 0xa9401780ab0626 0x10ec267849683d7) (w 0x151c4ed840f0f4e 0x36440f58e310236 0x146c2658975054a 0x43c28e80510fbe))) (q (q (w 0x7ae01780ab0626 0x360c23d815f0ed9 0x1f7c0f588371066 0xc24087851d00a2) (w 0xbc02980ab0626 0x4c4095894c83d7 0x256c23a85170417 0x146c2678adc8463)) (q (w 0x2b941038b230a3a 0xbac4568837054a 0x7ac3558b5d0296 0x14c05587b30cc2) (w 0x8c43db414b805e 0x63c3c382d9058e 0x1ebc05583130296 0x52c0c7802f00a6))))) (q (q (q (q (w 0x7ae064892a8297 0x24c2ba8a57028d 0x1abc14d8949021e 0x1efa0a3c02f0612) (w 0x228a103c7b11cae 0x81a11dc8431cae 0x1c411d81eb08b6 0x1ecc0e78b510de2)) (q (w 0x28c43b2420796b2 0x11dc103878b0f22 0xc24357829b1292 0x32472242078a3a) (w 0xcbc0c082c90582 0x1cac394891f0e36 0x2c1443b8c3d15d6 0x1f7c5ab87b70492))) (q (q (w 0x146c4ba84cb040e 0x17bc3d986611c6e 0x81e5ac83090d5e 0x12448481511161) (w 0xb0425580b30052 0x269c46a89450586 0xe8c1d0832706aa 0xc240a38207029a)) (q (w 0xbc14d86af0296 0x1ebc64c8824828f 0x207c3e88a310eda 0x52c0178053028e) (w 0x1444ad8b5c828f 0x3a4446340518cc2 0x57c6c142079096 0x8ee184884f0ede)))) (q (q (q (w 0x8ec55c8e911ab9 0x1f7c100820708f6 0x43c017851d00a2 0x2ae2103c313005e) (w 0x1fe4425878102be 0x2a3211dc95b08ee 0x2b41d183a104d6 0xc2414c807d02be)) (q (w 0x21fc4c38772858f 0x118411d87df058e 0x105c12f423b8a3a 0x1ec212fc7f91096) (w 0xbae0a6849d1572 0x1f543f78bff18e1 0x115c175816f02da 0xc460a683090cb2))) (q (q (w 0xc241758c5b0131 0xc443ef82eb829a 0xc4c017823b04be 0x8ee0a58147040e) (w 0x1e8c0f5857f16a1 0x2d643d9895b1152 0xefc2f8852e84bf 0x18743108ae50d12)) (q (w 0x1be438b81350c4a 0x25d428e8b5915d6 0x20f443b80e30f2a 0x1ecc71b825f10fe) (w 0x189425540e38612 0x393c72582c30092 0x1e440f581310256 0x7ae2258b591086))))))) (q (q (q (q (q (q (w 0x1b54255804901e9 0x1c9c31282a911d6 0x4c409584cf0586 0x1263d9833f02a2) (w 0xda41208c630131 0x80c5b883870cfa 0x1e740df8643025e 0x132c0f580490f16)) (q (w 0x1ecc5b584570896 0x1e5207acb590612 0x38c09180f5024e 0x81c189802f0476) (w 0x398a071c14b028e 0x38c29d878f0c5a 0x14c0a581470626 0x39ac4a640e3805e))) (q (q (w 0x1bc467e872a81eb 0x232c038861d0912 0x33ec088412f96b2 0x137406b81590912) (w 0x51e45c87b30f46 0x1e54180807d1c2d 0x1d020a5c83d0ee6 0x36ec45841eb879a)) (q (w 0x63c04d8050840f 0x26e3578c5680a3 0x118411dc5770b56 0x256c3e2825f8a3a) (w 0x1460718051005e 0x1ebc0a882310f89 0x1440a8802f00a6 0x139c6cf40518156)))) (q (q (q (w 0x19846e287a316ba 0x11d468f85168463 0x1bd43ae85d70462 0x12241e983cd0366) (w 0x12c4170804b04a2 0x3c463c84ad11d6 0x1ecc0e78661031e 0x1c1c3e443118a56)) (q (w 0x81c4a68915045a 0x19845d8840f0f8a 0x1440558311023a 0xa946c8802f01c6) (w 0x146461a87ae8627 0x2ac1888313121a 0x14601780e300a2 0x97c055c6af05d5))) (q (q (w 0x38c01785ef1b8a 0x231a175c12100a2 0x32340ec89a51c1a 0x22cc29385731202) (w 0xc0420086f500e2 0x133c4258dc51172 0x146c4ba895b08c6 0x7663d981cf0a3a)) (q (w 0xf3448285850091 0x1ecc16186250956 0x133c098812b067e 0x1eba024c4750a2e) (w 0x124017813180a6 0xbac0ec81510246 0x14ac01786610242 0x2aa024c05101c6))))) (q (q (q (q (w 0x23f4357829b1292 0x97c2f78dc5039e 0x2ae01780e300a2 0xf4c097846b1835) (w 0xc0403e81468247 0x118c23b884b0f02 0x147428d897512b6 0x240409188b2825f)) (q (w 0x1e8c11884e701ae 0x1ecc01781cf1096 0x2ac024805101c6 0x115c480879c8247) (w 0x51e3c889430f4e 0x3f20eccd95109d 0x15a408881c1017e 0x1dbc422807d0ae6))) (q (q (w 0xe643f7836881fb 0x32343bd8299010e 0x3f60a6815301fa 0x170c07e8dab0f61) (w 0x4fc09e81d914fe 0xf2c1e98c21069a 0x132c0a380d71836 0x23f409184750a2e)) (q (w 0x4bc0a680e3039e 0xbc02880490156 0xb1c3b940498cc2 0x63c3ef83070402) (w 0x14743db84610476 0x49c017804901c6 0x8ec01740518092 0x12246fa87b68157)))) (q (q (q (w 0x2ac43f846702c2 0x146c4ba846110f6 0x2ae3d986610a3a 0x63c4418c21021d) (w 0x43e273879481fb 0x14405580fd0f6d 0x14602480e3005e 0x3946ed807f0959)) (q (w 0x6341b4407f8222 0x1e4c0de892703ea 0xa6403f80db019e 0xc1c3b9807d02be) (w 0xc0423087df0476 0x147428d84cb107a 0x14402480e3005e 0x1dcc0418dda80ff))) (q (q (w 0xd340a5813f107a 0x1edc0a9879501ae 0x1fc0a68127021e 0x126017804900a2) (w 0x5ac0b68c630ed1 0x14600d8011002e 0x11842288c610ff5 0x1abc14d809b0c22)) (q (w 0x20c203fc5ab0aee 0x38c404940ab81d6 0x1eac355811a81c7 0x13d407184f71992) (w 0x185a071c04909ee 0xa6c049857515a2 0x11d45ae87c5005e 0x137c271851f08c2)))))) (q (q (q (q (q (w 0x13d433080e30996 0xbc098804909ee 0x22ba049c04909ee 0x22ea071c5851832) (w 0x2f5a07ec5830b0a 0x306453e86fd04aa 0x1fc01740e381c6 0x3744351407f8126)) (q (w 0x2ec46f684750fda 0x19843d587c50d56 0xf02087c52b0f66 0x46e1fb83f1004e) (w 0x13b427984eb021d 0xbc03f8cc909ee 0x1ec203fc0930092 0x13dc2758cc91606))) (q (q (w 0x337a03fc07f0092 0x360a049c11b0e36 0xbc3d581cf1226 0x12403f814d09ee) (w 0x1adc2458d54805f 0xfdc013806f0d8e 0x1ecc1e9821707e2 0x1fe063894c80df)) (q (w 0xbe024802f1991 0x124087c4f70f6d 0xa9407a402f805e 0x1fec27184848093) (w 0x26c518861108a2 0x37142d5829b0d5e 0x218c22b409b8bde 0x21d404b8d4d01eb)))) (q (q (q (w 0xbc44b889d005e 0x3fc16541238c12 0x240a07fc02f0d5e 0x1e24146838f0b7a) (w 0x28ac32a8d8309c6 0x286c0d08d4d1142 0x48c2bc887514fa 0xbc44e88950fce)) (q (w 0x48c029830901fe 0x4be23985f8824f 0x21043dd82571141 0x157c2f18b208263) (w 0x39042d585771142 0x41a0a3c5ef1b8a 0xbc6a681470a6e 0x51e0918127020f))) (q (q (w 0x52e4f782dd0aad 0x227204dc5770135 0xbc43a809b01ea 0x3d630d8bfc8137) (w 0x48c017809b1881 0x225a04dc147024e 0x1f4a04dc09b005e 0x25c357809b0572)) (q (w 0x6e44144123805e 0x1aac01786610246 0x25e01780971a9a 0x3a444d68e5f1081) (w 0x28ac31f84df0f76 0x3fc04d88a11a9a 0xbc04b80531052 0x48c34087d28247))))) (q (q (q (q (w 0xbc04d80ff00a6 0x7ac25840ff812e 0x49e05988b08247 0xc0c5bb8681020d) (w 0xbc3f380ff0136 0x13d422b402f812e 0x26e35e8702812f 0x1a3207fc93d1b9d)) (q (w 0x88a083c65106b2 0x19745c385650b6a 0x2fd45e386310cb6 0x51e1b786ad0bb2) (w 0x586452817b1665 0x3f645c847501f9 0x63e2c385850aa1 0x19b20dcc0fd10f5))) (q (q (w 0x68c68841c1872a 0x1cac26888b083b3 0xc520f5c7b30d72 0x10940404201822a) (w 0x8c621085a48103 0x8ee5ea843d1d49 0x159c2b2805d0391 0xfdc1e68d9a84bf)) (q (w 0xb2e17e8936858f 0xbae2d9834b0cfd 0x149c2b7816d1c75 0xc1e19a8a4a8607) (w 0xc462ce85951921 0x176699805d19f1 0x2e82189c3311c31 0x834737432f82aa)))) (q (q (q (w 0x1cbc5db84ac867f 0x9641ca86fb096e 0x23344fb81070b96 0x41e2ce8649143a) (w 0xaac58c84a505c1 0x3694474872f0dfe 0x12d4552872b0e52 0x108c32481070a06)) (q (w 0x133420041078b3a 0x19c46bd866a86fb 0x97623c825c870b 0x88c4c083171451) (w 0x15b41d0839d046e 0x13dc5d0423786de 0xe1e15a8bac862f 0x19bc1c5c64b0729))) (q (q (w 0xe2a20bc4d7065a 0x1b142fc438b8c9a 0x30ac03d898c884b 0x366418081bf03f6) (w 0x10be0178826885b 0x3782218c0f10f5d 0x8ac0ed44738536 0x32c224bc1771686)) (q (w 0x12761e985570b86 0x36ca252c5ab1825 0x12de0b8816d002e 0x12e624484b50955) (w 0x46a20dc41f0835 0x238225ec5950bee 0x1aa452144cf85ba 0x110448f45198caa)))))))) (q (q (q (q (q (w 0x14be0aa8bae8a4b 0x32ea29bc333003d 0x13dc6fe453b88ea 0x1eac3f180f10fce) (w 0x145c0a2851e8a8b 0xd5452287b4828b 0x23a42c089ee8aa3 0x6c2a8455f8b8a)) (q (w 0x1ed22a8c0170022 0xbb407288e10a0e 0xbc3fe87930aa2 0x35b417f88010fc6) (w 0x4400d85450ec6 0x2a2a2a2c16d002e 0x15b63e88551860a 0x27922bfc32717b5))) (q (q (w 0x14fc2df817102d6 0x166627b87aa8b03 0x28fc3eb80971001 0x440b7801b18fa) (w 0xbfc3f1816d002e 0x169e0178760812f 0x13f41aa88cd0ffa 0x25c3da836f1002)) (q (w 0x1d8c008801b002e 0x25e00b80110036 0x48a0b4c1690add 0x1ff22d4c7f30fb2) (w 0x18841de802f1616 0x16022d4c4ad0b52 0x16060b8816b0426 0x4a41fc8a031ac5)))) (q (q (q (w 0x16042b9874700d6 0x1cac39489fb0eb6 0x145c1e683d509a6 0x12b43f784890962) (w 0x5ac2f7866111c2 0x11d43f987d902e2 0x1fac00b801b0022 0xbc3fe41298b52)) (q (w 0x1f8440441298252 0x6c3a487471476 0xb1a0b8c0170022 0x14440480a11256) (w 0x9cc0b8830900a6 0x1f643a485950bfe 0x5c00d80110fe6 0xa94333862680a3))) (q (q (w 0x202425383ad129a 0x14429588dd1836 0x13343c5820701ae 0x145c26584d709a6) (w 0x3ac01787fd12b6 0x5bc00d812901e6 0x25c23a80170022 0x5c00d80110ec2)) (q (w 0x25e04d828080a3 0x6c3b0859900a1 0x2dea028c0170022 0x1443ef409b86b2) (w 0x4a62668bbe80a3 0x1f9a0b7c8530cd5 0x24cc1d1405180a2 0x1443a54171873a))))) (q (q (q (w 0xcc40c08d86840f 0x36bc0d942c78646 0x345425541b3879a 0x133465345818912) (w 0x11d427685168b33 0x1d4c2cc8ca70b53 0x10142058b89005e 0x16c610380510822)) (q (w 0xe5413b864503b5 0x189c2b9830f0e8e 0xf4c25183ad0fae 0x150c38d81730236) (w 0x166c2798cdf12ca 0x19ac28b8b6f0b26 0xed42f789d70cde 0x1d4c1d783a50e8a))) (w 0x10142058b89005e 0x11d42d880510822 0x5b1840e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(3,10847144930335655264275),(4,572010485164728352),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(23,2072663),(24,1463706163987136516),(28,108313439338637),(36,2213857015963588902918),(40,1335409),(41,1482921),(42,13825794191),(43,563012082606833700),(44,12282405028),(46,1148550411634647175),(49,508946894765039623),(55,31133049948873632766033936),(56,88859848194340627136561192),(63,270246217769000979),(64,9887945740058032709636),(68,66498484090639526938181777),(71,9297861628024106696736),(73,17614299425299583302691257629165535298),(75,32038674262801896899411984),(76,85771571437601),(77,69826370822199),(81,495452587550908438),(85,14647106643980540108804),(90,6198542908513637957661),(93,1026921332502495364),(97,7748447747163028619411),(102,631419243840446821342454792354),(106,139100503318685),(113,313080715180081920597080500675855549800514),(122,554003234219024457),(126,131948576776265),(127,2576145826152901525248643592126495),(131,21104030014093391959391525982865735735),(132,55617339782623201728381015),(133,633902376145341804362129260566),(134,6198569931210913931295),(135,53332690001992),(141,11953940563712092479558),(142,51682885427219),(145,2292174759029812583532866251702276),(147,126113435359428612),(148,68726725288027),(151,508967238280781841),(152,139650191327319),(153,6789122477538799657095),(154,2150187986168168849249794175631432),(157,66498963579883003948712076),(162,436899746759041055),(163,77078097884011944035672226),(165,4058747614811174461495),(176,125351506649129),(177,15089860038491833032708),(178,8781695141208258961583),(179,140204713033911),(180,609136323133309965395194380368),(183,69219341984054532276961372),(184,9445579744736166846624),(194,10773348923201055662084),(195,88255274414892394825711620),(199,7181492294),(205,810742502202318980),(206,1026915284316102788),(207,1026919682631049348),(216,262460819745340580137078677510),(217,1182078345683406479799258878105598260983160838),(218,88859811120687052333850660),(220,16107004001),(224,2535603291981519605144082547425326),(226,1153025970493849745),(228,819750800968704134),(229,1035923583082487942),(230,1035927981531652230),(236,2150098843603716459575852614696964),(245,2535563671855190644012429787316228),(246,563009333559263261),(247,508960090515800137),(248,55531914371117),(249,4685936917166730846270),(256,36874525164759746403885085),(257,571985728915503451014106456151),(259,657599221734449224),(261,418865005472260125),(262,28412966742125985145077764),(263,1806001728584532012),(267,56630687752199),(268,626470203840285489743847989396),(270,1148557008704086178),(271,8412562077158187901096),(272,56631426015279),(273,102266259734690),(276,20605184021130399021559871264281214982),(280,13429734148748914237484),(283,633902377732338304388164763808),(285,463918595811434566),(297,30239925592079),(299,69824827285535),(302,72543998542330374161506321),(303,609138438975003871658447847592),(307,77378189259867081707675799),(314,17614360210620208143006427687684194308),(316,8032114009533614246626035360841756),(317,68723436593188),(321,9076653871010986516646),(336,2150190453584401461496005454520324),(349,4501446951832683716645),(355,563012082606710829),(357,855784546259771542),(358,824241753930367072),(359,125906632220841),(365,508950743660159024),(373,1153060609002799277),(374,855785096552431766),(378,463922444504735782),(385,609138438938101360918879723692),(387,311998672742772290377430056989),(392,20771479616315401206964439781539463174),(393,562979093835259945),(395,4612122915422146387997),(396,572008833883758614),(400,1108009767241474203),(401,563017031214342189),(402,139650796011693),(406,68725651234845),(407,563003286043729937),(411,32038784983802034472189980),(415,28412966629535994460815364),(416,30528181174660752589791238),(423,9408979020801566482594),(424,139100570427549),(436,105015642783906),(443,120960373522613),(446,1010196854899879905402200621122),(450,309517654729598767095030841372),(451,1085468127524167842),(453,37783470270965980770877486),(458,309519165997544756919495245870),(459,3800452665382795665449),(466,80273342496835),(467,508960089374457885),(468,2150158273491089243907087965470759),(470,30226798351064124178899015),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(474,124804368744580),(479,1459208065542299652),(480,1459221259950268420),(481,125908712800453),(482,139644487041056),(484,125358017388676),(487,508963389319012425),(495,12027736546106405347334),(496,12027736550504854511622),(498,15436726471),(499,13826056326),(500,9408915951713541472296),(505,896260311211343880),(512,15053020595190753755202),(514,923326993851793540),(516,62128782958640),(517,932334193106534532),(519,17046528094),(520,986377388634980484),(521,572025878461669447),(522,572010484829118496),(523,2535581007852144903101537122107421),(525,51132458672198),(530,2292179711394285029385142635282476),(532,9445818464106941358256),(534,8560329682331811217570),(535,16980017204),(536,810695765373911063),(538,436899746758762513),(539,138554573168781),(546,38387453479846891496267846),(548,9408979023553701060770),(549,572019280922140745),(555,4685981958111276752969),(557,119989355976491107170377732),(559,131957436235919),(564,436900846203306001),(567,906210496653181138927253831743),(568,563003284902903825),(569,1085495065894527139),(575,2271892347914856037619194541916176),(583,1751951388109856789),(587,463926289976598566),(589,563012082606768164),(590,77380661150554418940813350),(591,33853833920188962692194320),(594,1139543212379906212),(603,135255501365411),(604,51133398310982),(606,802222928558244470100425490481),(608,465521071852979816017626406999),(610,122608030015634),(615,31133308234815862628343847),(622,307041169708493860410606764060),(628,8412179221155571900454),(645,2555846082366163931527589801771038),(652,1148557009375502524),(658,2150170653798176453410861072367660),(660,262473513614020486333089488900),(663,436900845800628241),(667,47153494017794987226800181),(669,4612194978516493926429),(674,1335399),(676,4501505510174121058354),(680,1482915),(684,53332421533776),(685,9297861653862831333392),(687,3732416503301393357200823033716806),(692,1071984270166769830),(694,1335348),(703,103912238186579),(704,563009333156831302),(709,572025877991931983),(710,6612318099878378303702498200322054),(711,563017030409093165),(712,508950742586228783),(716,8043708269819178229851),(719,65799361937179488204363274760380432425),(722,13429734148748914294828),(723,139098019905668),(724,4169401060405856100425),(728,44130736737887947642904668),(736,1135037413527748780),(745,13503521126143398363182),(746,13503584177088541343790),(747,13503584176538181550126),(757,563000534513369133),(758,1144046262788087982),(777,8892402627796626940069),(795,124809335308436),(802,62127776063527),(815,1144052860663316666),(833,9297839136966555172918),(834,2576128489248662452534512252690452),(835,1652879341253935148),(839,609136323133165828765366542398),(849,1153061708313116862),(857,1751936540138848260),(858,855785096082620477),(859,1769950938648330244),(860,1787965337157812228),(861,5192905994554401272992831171346600),(862,1751958533056086060),(863,1823994134176776196),(864,1842008532686258180),(865,9224412492627606724791),(869,3350797),(871,3252501),(877,3350811),(881,3318049),(882,3350817),(884,3252517),(885,3285285),(888,3252519),(890,3350823),(891,1769972931565568044),(892,14352044320389790793794),(893,1783483730447679532),(894,14499618272979467206722),(895,1819512527466643500),(896,1842030525603495980),(898,2150187981331801415933833607741446),(901,37480611392548597035008028),(906,69217054412140212074381445),(908,3219781),(909,3252549),(910,3285317),(911,3318085),(914,3252551),(916,14942340130748496445506),(917,14610298737421724516418),(918,262470492332655769768214151186),(919,218259904036963),(920,224307217989731),(922,2990417),(924,3187055),(930,80273342496875),(931,756685010740740136),(932,1026900988382969956),(937,1134987379439861884),(940,1143994578694602878),(943,1080944183911415920),(944,80273342496854),(945,819735405523927094),(948,657604719426961424),(952,8523251547150365327510),(959,5756059760214342533148),(969,80273342496840),(980,140204712960173),(985,67),(986,80273342496798),(993,1010191112170186332089059213378),(997,1148557009375518910),(999,8892371076208741654664),(1003,1035908187637710950),(1005,80273342496864),(1006,9408924946269285400736),(1008,454893802491289620),(1010,68726255132717),(1012,77078356160951918754439330),(1014,436891499951816733),(1018,391858250309730311),(1019,140754468380829),(1023,631424986976139899957829845014),(1028,810728206269186100),(1035,1747412049991974916),(1041,1148557005549920416),(1052,1491011),(1053,486444288650321940),(1060,14462814841979846115358),(1067,486444289657053225),(1069,454900949786730537),(1071,2150098844208105591415719610859524),(1073,69825431593047),(1074,68915560935102388437680265),(1075,887309742778802308),(1078,391847256133091359),(1080,8560329705973257527462),(1094,4612194981816908029993),(1101,68726724984891),(1107,69827377856572),(1112,126112335646474244),(1119,1153025970829262897),(1121,508966136889974829),(1125,463922444504809545),(1126,69827377741886),(1127,572025878461472799),(1128,6383316631413488566420),(1129,140200551743650),(1130,69825297276990),(1131,108313439240333),(1133,12617949362),(1134,12148162717),(1135,463909248217432086),(1136,463922444504735766),(1137,572025878662799391),(1138,21103644531929143198848045331077283846),(1139,1071984270166614182),(1141,51682885394454),(1142,34088551882774),(1143,391847256133115935),(1144,1153061709319864540),(1145,69827377725500),(1146,60480052568134),(1147,140204712886460),(1149,140204712886453),(1150,12415582248),(1155,10804772892),(1156,1992383480595044417540),(1158,9999646748),(1159,1112492474403037332),(1160,102266461036706),(1162,30240126828564),(1164,9445872508951536042172),(1165,12415565864),(1166,139647976980532),(1167,262470492037476332793191841836),(1168,103366442524819),(1170,9408695262688423854230),(1172,1062975421308764293),(1174,1148550408412930208),(1176,101708449873960),(1177,105015844151461),(1178,140200014823574),(1179,7010591510958125162646),(1180,1148522920622260386),(1183,69826371084375),(1185,140204712583328),(1187,1143997327339405366),(1188,1153060605177233565),(1189,563017030140600349),(1190,32989040254996),(1191,562980193548083220),(1192,563017030140657693),(1193,2576128491667288936085707345477676),(1194,454896551270432809),(1195,68725651243059),(1196,572010484829143110),(1197,508960090515644448),(1198,2271904730338006202848682145497134),(1200,34088551882790),(1201,463926290647785513),(1202,76171182117838041390874820),(1203,454892702644117542),(1204,115461875466333),(1205,76171182117838041390874757),(1206,563012082606932016),(1207,508960089106333764),(1208,32989040255012),(1209,11990861078954968186946),(1210,53332622811168),(1215,77380144614742742808133789),(1216,1148555905367113890),(1217,508960089106333704),(1218,30240126844950),(1220,1080989263283986504),(1221,563017029805252677),(1224,571996610207115187458072174742),(1225,631419546256306113692793381026),(1226,130300517498972),(1227,563003284634443793),(1228,56628540219439),(1229,103915996954786),(1230,314470321470415540720478142508),(1231,828761849185280148),(1232,79172421296209),(1233,8117414157133615865989),(1236,855785095008067633),(1237,70126220757660545743331415),(1239,6198678034645072142376),(1240,391851654179504150),(1241,1044961022799282309),(1242,572025878662840349),(1243,563000534983155732),(1244,1134975282328625239),(1245,572010485164728400),(1246,572025878662783005),(1247,72845455256526777146785932),(1248,572025878662856735),(1249,120960373522453),(1251,1126035161940942995),(1252,810701265616691252),(1253,88517196365904),(1254,936835043887792261),(1255,72543150028157623897014408),(1256,2150190453584585897409895756611588),(1258,436899747228540957),(1259,563017031214735452),(1261,423386198426705951),(1262,436896997308817439),(1263,67626274054214),(1264,6641399892414101381172),(1269,7674638247921580048417),(1270,60480052420678),(1271,495452589698629654),(1272,77378263046846124922241169),(1273,77380661141591754940874897),(1276,66497856833787026402869393),(1277,119989355976491107170304004),(1278,633897844481691030827545395344),(1280,103915527094429),(1282,60480052568102),(1283,563003286043746333),(1284,609126650177158998776142250116),(1285,55617266090229096805867612),(1286,33853833920188962826453008),(1287,56630419439654),(1288,1787970838340345860),(1289,495452588557656105),(1290,572025877991710751),(1292,77378041681410892001181853),(1294,69827377872990),(1295,609136019573626447386241278120),(1296,563017031214735420),(1297,9076870067985174544455),(1298,9076838540034976899143),(1299,105011884302430),(1302,103366442524850),(1303,1139511872942538909),(1304,1139543209158131857),(1305,508946894630821896),(1307,77380144632757692482732192),(1308,8523251547150365376687),(1309,1026941673467609245),(1310,77378189259870929595662481),(1311,1148519072331612326),(1314,572025877991768095),(1315,12415926326),(1317,38085074311364760144543774),(1318,572025879736934494),(1319,77380661366797577248817318),(1320,77380661335254237378371750),(1322,77380661420849018577494191),(1323,1085495069048594558),(1325,69827377856604),(1327,9445881521099398504638),(1329,463918595878494230),(1330,1080963973643952151),(1331,495452589698654246),(1332,125906363785349),(1333,9445881521099733713007),(1334,9076874545743393079471),(1335,1040432681274720431),(1336,12215050373),(1337,828762946816958503),(1339,9408965512751395758175),(1340,508966136420106257),(1341,56631627399206),(1342,463926292795432998),(1344,140200014946454),(1345,9408947495607328972962),(1346,9298239956233342033961),(1348,8855464055267173736489),(1350,139100905914530),(1351,1135011022027219100),(1353,9445881518900173586611),(1354,69827377872958),(1355,495452590168531017),(1356,1135007169977704471),(1357,74357498236005667568926854),(1358,1130533264211607716),(1359,98967322140813),(1360,572004985123282975),(1361,77075810226508334890238102),(1362,2576128490155799620174094440783916),(1363,1035926876180766772),(1364,77380661380311127124476073),(1365,170161456337575601869779096912309474443270),(1367,9408668240540769599623),(1368,77077913371508819166044296),(1369,824251100920053800),(1370,824257697989820468),(1371,9445881484811152253088),(1374,4612194980714644938793),(1375,7047444454062500708488),(1376,463904850171043881),(1377,4624934140076169162931527503552660),(1378,563009333827960868),(1379,508960089106317320),(1381,1080994217999442085),(1384,8892407130847169839230),(1385,633901773084911518939671339176),(1386,102266460979345),(1387,828759099197349949),(1389,69825498669118),(1390,123314603042287727034376258),(1391,495452590638030889),(1392,436899747496984607),(1396,47832917008403),(1397,572010485097168925),(1398,105011816611870),(1399,103366375415972),(1401,10805813278),(1402,463901001544704022),(1403,463924642386993193),(1404,572017632325591071),(1407,391843407506776071),(1409,140204712902839),(1410,69825297080351),(1411,7584178256),(1412,115461875015701),(1414,16912310332),(1415,572025879736918076),(1416,76171181919654915889037472),(1417,17614238560735380151456110419145769004),(1418,262474118076966323544475885574),(1420,563003834994483255),(1421,68725651243067),(1422,508963389318750249),(1423,69827176046639),(1424,140204713017532),(1426,1144000075715584033),(1427,90712461066248),(1428,147019596829555599771721415410340885545004),(1429,486444287844851717),(1431,252559716987521837668862312452),(1432,103366375415956),(1433,7181475876),(1434,56629546868774),(1435,30239858483222),(1436,247725470584791078),(1437,463924642588180487),(1438,68725651152941),(1439,56631425687559),(1440,56631627227183),(1441,59380540940324),(1446,77380661380308928101482672),(1448,8032148671856153285989410246230045),(1450,55531578957860),(1454,141295700902000),(1455,9445881516150925017278),(1456,454892702778335252),(1457,3800484190580187258921),(1458,77078097870495644843958422),(1459,436892599463755784),(1460,108312969494662),(1461,4685981954812607651913),(1462,22542538678277),(1465,26391030702085),(1466,819752446477123600),(1468,1144011620587798544),(1469,69826370846779),(1471,1157557605855379484),(1472,2271899778577775274351287710793772),(1473,277332120402588641210264829996),(1474,68725651497020),(1475,8892375605650314944687),(1476,119860593524822),(1478,436900846203641888),(1479,454903699236519941),(1480,463926291520200745),(1481,12282405021),(1482,463901000940683272),(1483,34088820334614),(1484,463926292258414633),(1485,116004785676310),(1487,572010485164269597),(1488,563003286043754525),(1489,122408425186410819356295234),(1490,119688342092277903713206338),(1491,906210194089666827543604756526),(1492,1004364845820747808),(1493,77078245480477032680317118),(1494,132503634845858),(1497,1130504673687797908),(1498,423386199231815687),(1500,454917443333464069),(1502,486444291670548557),(1505,508966138030718993),(1506,4612194980717127925777),(1507,9445881521099197178046),(1508,1035897740867788830),(1509,906210194015744717419274641447),(1510,3800452665381587591199),(1511,563005485335814217),(1512,432393396674797606),(1513,463901001544548359),(1516,436893149621911583),(1517,68725651431484),(1518,1108016365720821923),(1519,14966907031),(1520,119859250946199),(1521,756658070088245288),(1522,33539064520742),(1523,279807395833728110513388732462),(1525,563012083211083824),(1526,55314960938444228576444456),(1528,9335137969974581412000),(1529,63475837482206775001211005),(1530,1148550411634221218),(1531,71939646596753318401589398),(1532,572025878662602781),(1533,1148557009711120574),(1534,495452590436966473),(1535,571983915489803971482922762327),(1536,7010609525906256167057),(1537,436899747228942367),(1538,508966136688746544),(1539,455617246613719975830416310335),(1540,455617247499303311754627047497),(1541,8892375604550803300525),(1542,572025879736918108),(1544,436896997979717663),(1545,1085497268072390820),(1546,6789122477538799657093),(1547,6789122481387224572037),(1548,495452590638293065),(1549,66496380738436621734060102),(1550,609136019573626447386241253544),(1551,508966138030923824),(1552,17114833053),(1556,743162665241452636),(1558,66498668558093459783843974),(1559,9445881516150320775343),(1561,508960090515300369),(1562,1031427680908943508),(1567,77078097838972647616594086),(1568,100064081739863),(1571,47832447107091),(1572,572024229395415071),(1573,6308945987),(1575,81917643235378),(1576,1026913079789002789),(1577,88517196365916),(1580,831924723608170158329017245737),(1582,1153061706366836926),(1583,67627347927078),(1588,1153054008510218409),(1589,91816133935174),(1591,1148518521636176022),(1596,423386197419933718),(1597,563003286044237904),(1598,8523251547150365376678),(1599,9408911461862038323398),(1600,105011884073051),(1601,6789194545579271716903),(1602,1134986279256858705),(1603,71335183677961894102401192),(1604,72846488535441619373424808),(1605,88859848212345678522023959),(1606,1040457421293019305),(1607,4612235519709502054470),(1608,2028404386586195586886435954900998),(1609,99516138307731),(1610,423386197889835030),(1611,563017029805056045),(1612,436900845800644625),(1613,8449626711987856973988),(1614,508967237542551600),(1615,391858251249369095),(1616,9297834622371274080308),(1617,572017632325853246),(1619,119860593524832),(1620,99517816037509),(1621,9261094287949012394078),(1622,563012082607030308),(1623,490936345016475718),(1625,97315973308454),(1626,1044962122512236653),(1627,4686036006804967399511),(1628,572025879535558743),(1630,671105070465261620),(1632,436896997912944708),(1633,4169401061504159309853),(1634,9445588753034396278929),(1636,17046446175),(1637,572013781216305199),(1638,20771682440423528494610438377968091180),(1639,1139543209560907938),(1641,262472305979671133941301526556),(1642,837764648178663557),(1644,9371756706103030153236),(1645,572024230469533775),(1646,572004986935435337),(1647,119687567288493311217205314),(1648,77078245444448234050519202),(1649,454892702644117512),(1650,752157768928649289),(1651,9076870067985174806567),(1652,1143984132729872446),(1653,9076626847213796294806),(1654,7181320242),(1655,262463237855265752723526688774),(1656,13826056329),(1657,549493036447842323),(1658,262474421489161483201370275844),(1659,1062976521021759652),(1660,1148550411634647206),(1662,572024229798355023),(1663,572013783632502857),(1664,463901001410486280),(1666,463901001746030614),(1667,328789163828871185),(1668,277331515939669825596911108140),(1669,631419243951127285784712102050),(1671,3726571094802407170065),(1673,62129655373895),(1674,68726725271643),(1675,68726724976693),(1676,20771378196846996932004104412875571244),(1678,62129789599789),(1680,262474118076930293647676858374),(1681,563017031214809165),(1682,170161456479589615759885613378070143942700),(1686,123315119627687931564097602),(1687,490917101146767368),(1688,69825297096763),(1689,1148550411634647238),(1690,140200014921878),(1691,262474119626695511910847709250),(1695,14610330271413866733609),(1699,68726725247027),(1701,103366241058964),(1708,391853304319385607),(1709,140200014921894),(1712,734156016010969188),(1713,906210194089666827543739220009),(1714,9371761222349322895388),(1715,10805313564),(1716,981897982156111924),(1717,9408924972660920434886),(1719,69827377356839),(1720,144295676237479092629783422816950273032236),(1723,141304357847136),(1724,391858251249393671),(1726,77380661141591755410653344),(1727,360328107061862407),(1728,1139532215585407016),(1729,9408978989464008540320),(1730,9445557217390704722077),(1732,563000534983155748),(1733,391858252457369607),(1734,1153061707239112815),(1736,423386197420032007),(1739,981897982155915292),(1742,10847144917140509089798),(1744,8523251547150365376681),(1746,572024230469156911),(1747,391858252457476103),(1748,490925348289396781),(1752,1153022121263513757),(1754,623994324093648022934819766405),(1755,5111761501465224958596606862622853),(1756,4169401049955797368837),(1758,274855635860932423614562992156),(1759,91812912341014),(1760,1824030971037630470),(1763,7010609525906457469073),(1764,2150175607069896720337864199553028),(1766,495452590436704303),(1770,62129655373872),(1771,2555846072391271383468504592400406),(1772,9076626847213796245651),(1773,100615448461384),(1774,1153061703682113693),(1775,9445561724839428112541),(1777,153825243944818340661019213899207897399302),(1779,37480611392548597034950684),(1781,436889300593090577),(1782,1148557008569884834),(1784,4169401049959085973521),(1788,8818399452329718177942),(1789,2150098844208105591414070947512326),(1792,851279296895164548),(1794,9408979020804318355618),(1796,1130507972356915350),(1797,77380587593330981109899426),(1799,8523224525002107011222),(1802,52782397054999),(1805,328789163828887559),(1807,311994441502579288907440308268),(1810,1783520567308533806),(1811,1022421581367271574),(1812,572007736318550042),(1814,1153061709319626935),(1815,1148557008704340130),(1818,1107986675685154966),(1825,727939572700690847966047551493),(1827,62127776047141),(1832,32989308690452),(1833,571983915489803958286568579094),(1836,1747451636101980164),(1838,5172633493308279806085889004290070),(1840,1827021),(1842,51683154124822),(1843,69825095983126),(1846,126112335646498822),(1849,279253417023889449),(1850,571987392802971689),(1852,10000318560),(1856,432393397144576053),(1857,52779309735945),(1858,454896551404675113),(1860,77380587336596663882236064),(1868,17614339905927684190041041413173665798),(1869,1182078346348020445500741730946190732085747743),(1872,950363987329343654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2507515 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x135c6cb80d70941 0xecc1d785b10996 0x102c5c4802f0ea6 0x329c0288411080a) (w 0x14420884050816 0x145c27b87b48b63 0x102c5c4820708ea 0x329c0288411080a)) (q (w 0x14420884050816 0x2cf41278384840f 0xe1633285f90bfe 0xebc1d98969040d) (w 0xddc4048c4f00a2 0x187c10384cb0cce 0x2e2401787530b62 0xebc20584050766))) (q (q (w 0x12ba103c0510822 0xcd433645b18c3a 0x2aba19ac701072a 0x1d822d9c2af05f2) (w 0x1d822dac0f901f6 0x1d822dbc07700e6 0x25522dcc07500f6 0x2cfc53145bd92ae)) (q (w 0x21bc2958c911106 0x37222dfc8b7039e 0xedc2cd85171b4e 0x220c2a188c708ea) (w 0x21bc46085271826 0xf4c44145df8b26 0x177c45b89d10aaa 0x230440e817b115a)))) (q (q (q (w 0x19bc30e861b10de 0x177e338822f02e6 0x168467a8cc90955 0x230445b85bf115a) (w 0x192c30e861b0c3e 0x177c338822f0cde 0xae466c80c9018e 0x135c199832d1b12)) (q (w 0x1c8c660858c8b7f 0x1ae435b872b19be 0x15d4216884f193e 0x165429685a1118e) (w 0x5cc43788c11002 0x33dc456452d8a8e 0x31c2ef85bf0a5a 0x192c0b985930192))) (q (q (w 0x19c466c861f0c3a 0xccc196866f1b12 0x1e9a296c2b909ae 0xf34394458d89ae) (w 0x11ac269851e8b7f 0x2bc22980a68bbf 0x14f22f8c15d0bc7 0xa2450045f38b5a)) (q (w 0x17de1998d888beb 0xad4111460989ae 0x17c4009461199d6 0x4a314c4e509c2) (w 0x23b2316c4e509c2 0x2fc09c463186aa 0xa6c35840bd817a 0xbf41b48d850732))))) (q (q (q (q (w 0x4fc261811e817f 0x4fc11f80be8987 0x194e3e1851a817f 0xe232bc32b03b1) (w 0xc040884039847e 0x2ba180c84f128e 0x11843c2814d00fa 0x8fc28b8c990a36)) (q (w 0x1966441819f046a 0x383c1768ce5116d 0x251c32c818d06d2 0x13dc42783091002) (w 0x27ac3c246599106 0x326428d8b7908c2 0x22b456285950a2e 0x196401980370326))) (q (q (w 0x196644184f702e6 0x40c47087cf116d 0x28041bf893701ca 0x36c40ad86b1017e) (w 0x132c26b87a701ae 0xc2440088830cb2 0x213c01788c900a6 0x1e1205fc8a109ee)) (q (w 0x1f43e48cc91932 0xcc41958e988cb3 0x23bc4708c791b22 0x1f2466482a512e2) (w 0x224c0e788c10602 0xb6405f430181ca 0x2fe44987c914e2 0xc0232ecdd705c1)))) (q (q (q (w 0x220c0b98103017e 0x14b43d3815b01ae 0xbc4648053106e 0x44205fc8a11126) (w 0x56c44180bf0cb2 0x20dc29687a701ae 0x232418488a100a6 0x283205fc893005e)) (q (w 0xcac0a9888308ea 0x92c6c4851b0a2e 0x4fc0f181df0996 0x66c3d38225047a) (w 0x230415c852d153e 0x23243e4881d02e6 0x281c3d34301805e 0x324c06088dd0cb3))) (q (q (w 0x32643c280730eb2 0x232418088371106 0x30603087c9005e 0x2bfc339c06b1161) (w 0xc0448a82a5023a 0x220c41b884f0a5a 0x304088830505fe 0x2fc40e81731992)) (q (w 0x2284449802f1192 0x13dc0d18a4a8183 0x22c408e8c4715d2 0xa94160831315fe) (w 0x20dc427852d122a 0xcc088830505fe 0x5cc46080c10042 0xbc46480bf103a)))))) (q (q (q (q (q (w 0x1e9a019c8931142 0x232448e80d70a5a 0x39b2060c893005e 0xa94180811d15fe) (w 0x5cc4a38cc9122a 0x14b406080bf103a 0x2fe449802f1192 0x22c2180c2d914e1)) (q (w 0x220c16283d50916 0x332447584b1095a 0x5cc29680bf0042 0x224c01788c901ca) (w 0x135c2bf84ac817f 0x213c6b28cc91662 0x2eb4358452d9126 0x2324180852c8aff))) (q (q (w 0x39444988a1005e 0xe74158857e8603 0xc141a288dd0732 0xb841aa86590a5b) (w 0x251c3e48cc911d6 0x200405f88370602 0x394449802f1192 0xce45080c10066)) (q (w 0x56c3d38cc91741 0x23244508033029a 0x2e12019c893005e 0xf0205fc72b03d6) (w 0x35c3d340c18832 0x10664fe869e8603 0x157a2bfc06507c1 0x7622afc5570342)))) (q (q (q (w 0xe1c1cd42ab8556 0x56c55b8dde8cb3 0x11d40ea83f68ceb 0x19de13e85fe83ab) (w 0x28f233cc4f51199 0x197a2faca190bea 0x131e190863d098e 0x15ee30c85d90af5)) (q (w 0x18661458a8d1c15 0x243232fc90d0221 0x265c3b6467d8242 0x34cc02e83e68cff) (w 0x1a9660187ae8d23 0x46a354c1530a3d 0x2cfc5e946c58e36 0x186635786188d8f))) (q (q (w 0x29ea364cc010ee1 0xa7c66246d78342 0x11be237868c8db3 0x118c344844307e1) (w 0x1141f0468d89f2 0x145a1f0c3f107f2 0x2872383c4f908c6 0x23cc186866b1b7a)) (q (w 0x20d2386c649119a 0x2dc3964723885e 0x11dc35444bb8976 0x57c33f88288e4f) (w 0x1cb6278891e8cff 0x1a2a39bc4fd1985 0x28041cc473d8442 0x1d0e3568b5e8e83))))) (q (q (q (q (w 0xbba3a5c46317b1 0xbbe32086a70c6a 0x378a11dc43b0475 0x38a3c4c4890916) (w 0x96434340e38a8e 0x24fc466846f1a62 0x322a343c64909fe 0x1e2e25884ab0c42)) (q (w 0x1e861f384551755 0xabc16882e70185 0x59413682f68187 0x21c20b2c6430386) (w 0x149c00a826d9536 0x34406147b58c86 0x18f4190831b0f6a 0xabc29386430926))) (q (q (w 0x90c06882d48187 0x70c11181950a7e 0x30c00d82af0a4e 0x14fc12182d48187) (w 0x30c13640d1832a 0x562938643002a 0x5ac02884a50ff1 0x17cc00c40c38ffa)) (q (w 0xc7c31e84910786 0x158c1f3805b05ee 0x2e1c6058223055e 0x176c32184b70a4e) (w 0xecc17d899084db 0xb560e385270332 0xc7e2a089b3075d 0x181416a82e704cd)))) (q (q (q (w 0x18f418d8c8d0c06 0x71c18f81990766 0xabc00a826d0ad6 0x149c5c38c0b0446) (w 0x2da429e8643096e 0x9b42b581c7063e 0x190c25b80150a4e 0xec40cc831e84cf)) (q (w 0x149c2b38565038e 0x9b632184b7002a 0x66416ac2070ebd 0x12642a042e7863e) (w 0x24e431e819501a2 0x59417b85ed0d32 0xb9c0e3887100b6 0x12dc00a82af0a4e))) (q (q (w 0x9b4133826d0c86 0x34602887f8802b 0x29a417d8dd91411 0x3942d84165855e) (w 0x3442b0816484cf 0x59632180150ae2 0xcec4cd8a6d0605 0x190c17c8b31133e)) (q (w 0x542b880d1055e 0x654577401582ca 0xe620b2c3691336 0x281a136c2ff06de) (w 0xf0c29e42e789ee 0x24d217dc5bb05f3 0xf8c61f431b838e 0x102a18fc1c70c86))))))) (q (q (q (q (q (q (w 0x24ca190c0cf01b6 0x10c4d843e3856a 0xacc1034043808a 0x126616b819905a2) (w 0x1afc17086251b15 0x5a2252cae90156 0x148425783cb07d6 0x5a629a85310c42)) (q (w 0x168c31081f10cd9 0x23bc3b043eb8c3a 0x6c1aa85510fa2 0x1f543d580170022) (w 0x2c4a25bc36f11a6 0x25d428d851d099a 0xb846ce82e28a6b 0x16941de83f08aa3))) (q (q (w 0x1614394844b087e 0x296c20e8cae8ac7 0x35fc35c45658836 0x122c48f8563087e) (w 0x287425884ab0912 0x1c0437d89530ea2 0x96450e45638dfe 0x1446b0456b919a)) (q (w 0x16ee52b80d080a3 0x2022edc6ab1c59 0x11cc06840818466 0xb2e1b682ca8467) (w 0x592239c21519a9 0x5b4744416586da 0x51e320814686db 0x1c52181c6430605)))) (q (q (q (w 0x16145c140df81be 0x17ce62589fa8bdb 0x48a22dcc4b08b5 0x2ccc07f41239896) (w 0xe16583838481ff 0x27212ec1cf04b9 0x2a605780a904c2 0xa0a130c593114d)) (q (w 0x4c16a42839272 0x33b469b86268c07 0x100427f846e8c0b 0x25c231ecd2d0eba) (w 0x1a6619888a7045e 0xe5419a84db14b5 0x1be439d84010c92 0x192c25a866e866b))) (q (q (w 0x1cee59c81da8e2b 0x2872209c4410825 0x304221ec43f087a 0xe6221fc47b02a6) (w 0x12dc11188d70512 0xac409f81950942 0x14c51d8d4b0c76 0xd1418288dd02b6)) (q (w 0xbc40d40e181c2 0x94412c85568ebf 0xfdc06083f48f57 0xa6c18483a08f6b) (w 0x1f3e0bc86c08f87 0x272a3e9c0f90d05 0x1f1c27b815f190a 0xabc43247d5913e))))) (q (q (q (q (w 0x26e428e4015802a 0x1f663c18c8502aa 0x13d445a8ce505d9 0x2134650801502ca) (w 0x219444082b90ffa 0x1cc03b87530566 0x227c3ea81110fb2 0x1f1a00ac7a500a6)) (q (w 0x23143ee88c904ae 0x59644f87fd08ea 0x145c1db84cb06ed 0x540b289b907f2) (w 0x1dc03987530926 0x1f5408880610fb2 0x563d2889f1102 0x520b2c2571191))) (q (q (w 0x17cc5a847d58202 0x356c27b81511192 0x114c02a87c714e2 0x22f456a80af014e) (w 0x8407287fd10d6 0x78c3ee8a8480ab 0x1b428e84f51192 0x1543c18c8502aa)) (q (w 0xb4c19d8173006e 0x1e943fe8ca905a2 0x220402987d51036 0x15644f80150206) (w 0x5922f9c7d31099 0x17cc4ad88c50fba 0x1543e384f702a2 0x1e943fe8881113e)))) (q (q (q (w 0x10a00ac7d5002a 0x33bc48a40418082 0x1cc3a9404392e2 0x1ab45a6405580ee) (w 0x11d44dc851682cb 0x3843ee84cb118a 0x224400a815b0ffa 0x227c440830501ba)) (q (w 0x256451188b481c3 0x23540f981a10b86 0x13d41aa82df1946 0x18e407088c90a5a) (w 0x23740ad862f0546 0x227c06e87fd002a 0x38618288911102 0xf4c27a8c0703e5))) (q (q (w 0x3845c9884c83e7 0x3744488305002a 0x3861b08318802b 0xc6628d81510e19) (w 0x14b62d181f1114d 0x146c47981250e19 0x49627a84cd1c52 0x1aa22f9c4f50ad5)) (q (w 0x29dc2fe46a988f6 0x272428e470d8a2e 0x20cc23a88248fa7 0x306a3eac8330bfe) (w 0x12aa3ecc517197a 0xedc02b47eb9a26 0x17bc3ea88288fe3 0xb8a3eac7230b2a)))))) (q (q (q (q (q (w 0x9b469f881f0156 0x74441b864d064e 0x275c6a3867102fa 0x20844178ac514b6) (w 0x1db40af82730b2a 0x1c8c41387d504fe 0x344c4c188248fe7 0x1934298891f03ae)) (q (w 0x9dc410882f0c36 0x165409487d504fa 0x1fe639187f309a6 0x9b440f843105c1) (w 0x13d469847fb82be 0xc3418787fb106e 0x1fe45108327066e 0x9dc139882f09ae))) (q (q (w 0x1f5413f876d04fa 0x20a43f98723104e 0x176460c882c84fb 0xf345b3430f8b86) (w 0x148467381de8fab 0x1f4a0becbb902fa 0x188c57b47d388ea 0x1fe604389be8fe7)) (q (w 0x20ca3fdc1c71011 0x150c26585af16d6 0xf1c0cb88250942 0x18ec0e3880901b6) (w 0xd544e382f105da 0x13d432188cd1956 0x20d441b8829104e 0x17b23fec527085e)))) (q (q (q (w 0x200638388f31a62 0x12844ae83b70d19 0x209440084cb09a6 0xadc0e3880901b6) (w 0xbb465c85f30c76 0x494466835505e2 0x8943fe882b04fa 0x208441787d11c1e)) (q (w 0x209c27a86430a8e 0x10bc41a86491052 0x17b23fec2ff106e 0x1ae42588cb907b6) (w 0xd6c1b1848b0df6 0x20ac13e88cd095a 0xf6e27a8821105e 0x121c25084cb0631))) (q (q (w 0xf1c27a882f095a 0x36c2178835104e 0x204631085309003 0xf6c25685a302ee) (w 0x843d788011056 0x151c3fe80e5156a 0x20dc414882709ea 0x80a0bbc42f106a)) (q (w 0x209c1edc4f5144e 0x200c0df82d91262 0x20a4391883702ee 0x15cc0c6842c82ef) (w 0x6fc6378176885b 0x15cc21689928e47 0x6fc14681f4885b 0x202415b8a3e8ffb))))) (q (q (q (q (w 0x1ff4026807b1003 0x1ff60bb8723037e 0x20d2026c04d1001 0x209c21781690b2a) (w 0x62c0268ab11066 0x6fc32187fd02e6 0x10b4412882b01ca 0x1363e881770e46)) (q (w 0x3342f38bdf0d4d 0x18d431c82b50446 0x1f4402689391b42 0x1c8c0df81770c86) (w 0x1ac5c7404d85fa 0x1ac1e5817c82d3 0x19fc3c7416982d2 0x1f4417f82370cea))) (q (q (w 0x2094217883502ee 0x176435681471506 0x190c3e8827d1066 0x5f6026880302ee) (w 0xbf61e18c9b1ad1 0x10b611189810d85 0x26042d786130a7d 0x1a440e187a1089a)) (q (w 0x33e402e85711a66 0x242202ec5270c86 0x12bc255806b0a02 0x35643c483f51bc6) (w 0x259440483b70162 0xf9c201843912d6 0x31fc2b383cb038e 0x5dc3218821105e)))) (q (q (q (w 0x13416c85271006 0x209c412842f1066 0xbbc0828e08809b 0x149c18f84550f42) (w 0x20ac02e804d0ac2 0x190c0bb87d102fa 0xf9c07d8934820b 0x1740268561020a)) (q (w 0x5f441587d102ee 0x41615b8d34809b 0x5dc18fcab51012 0x190c026856f038e) (w 0xf9e0be882b0a4e 0x260417ec19705f9 0x34d221cc7d10cb6 0xad424387ff01ca))) (q (q (w 0x209c17e8303085a 0x70c1f384390fa2 0x149c321804d0ade 0xbf60bb817d1056) (w 0xbf424884bf0941 0x36c1e384390d4e 0x15bc0e1817707ce 0x20ac2938643009a)) (q (w 0x27343c742fd82fa 0x32644ad876d02a2 0x113c22e87af1052 0x132c0b7430389d6) (w 0x191c4c084a1032e 0xf1c18186a70c66 0xbf4190831f0fa2 0x1342b781c3038e)))))))) (q (q (q (q (q (q (q (w 0x190c3e8805d1066 0x149c217883502ee 0x1360be882b104a 0x271c32d82fb1ad1) (w 0x190c0e3855d1012 0x24d40bb85e50a4e 0x20ac29387d1085a 0x5dc02685e702fa)) (q (w 0x1fec17b405d956a 0x2ad402e863b0926 0x11d4414405d8c86 0x14f40b7c5930bf2) (w 0x15746ad42f7878e 0x170c293863b05ee 0x20ac41285d91066 0x5dc026805d02fa))) (q (q (w 0x65c0b7854285ef 0x1741e382f7085a 0x170c2f385d91066 0x20ac2938825009a) (w 0x1360bb87d102fa 0x13202ec90d027d 0x1002026c17706de 0x93c2ab416f8476)) (q (w 0x107433541778496 0x20da0bec4d30a2e 0x68417f89351812 0x209447082f501ca) (w 0x20d427b804d105a 0x20a43d78827085e 0xbde27e8c98809b 0x61a17dcba31439)))) (q (q (q (w 0x1ba435c81a700ca 0x61e026881f1042 0xbf6013802d03c5 0x175a181c59d0ced) (w 0x1c6c3ad811b07a6 0x13cc2768cdf0e52 0x1d6c5e58be4863f 0xc8648f87291136)) (q (w 0x133419083cd0fb1 0x93c18f85170996 0x208441785ff0bf2 0x13440f84750606) (w 0x1ac08e8030863f 0x1f54279811b0082 0x380402e4031879a 0x149c1db8543153e))) (q (q (w 0x840358aa7158e 0x1e3c38d81870236 0x132c26684d70e56 0x4744ad8517029a) (w 0x11d4018882b105e 0x2084026881f1006 0x327412c82e48083 0x2c641ca82770346)) (q (w 0x46c25183ad0952 0x1042768cdf0e36 0x20bc18f85930062 0x134401881f1042) (w 0xeec252403188ea 0x4b437f8307084e 0x19341c282770df6 0x19ac33885ff09ee))))) (q (q (q (q (w 0x134c2cd851f0a2e 0x20bc23a83030062 0x134401881f1042 0x1064e488268063) (w 0x1761e58d33154d 0x10402e84310961 0x13440f80311066 0x20944158827106e)) (q (w 0xd5c1f581d88063 0x325463c84ad023a 0x5a43d780f109ee 0xc3c5b1882d0c7e) (w 0xc413e8833104a 0x20a4410882f104e 0x20dc0268803103e 0x106209895c8063))) (q (q (w 0xc402689e1103d 0xc621788351052 0xe5455288c3114d 0xd641af844b02fa) (w 0x20cc23a88cd024a 0x13d44128821105e 0x176026881f0c92 0x197a096c4cf05e9)) (q (w 0x14744dd814d09ae 0x73c48d87d500c2 0xf3425880e50062 0x1742f7812d12ba) (w 0x32e4324817d024a 0x20bc41088cd06be 0x20d4026881f104a 0x20a441384f5085e)))) (q (q (q (w 0x32e4096895d08c6 0x2334092835f02fa 0x13d44128821105e 0x17bc026881f0c92) (w 0x209c217883500ba 0x1ab43e1405d9052 0x135c21d8516824b 0x19d4078878f0962)) (q (w 0x1f4414d86ad0f5e 0x17441b804d103e 0x20a4279842f106a 0x145a096c0310612) (w 0x20cc0b4c46709e6 0x1843ea41879052 0xf3425880e50222 0x24340ad882504fb))) (q (q (w 0x4b40c384d70f1e 0x10bc41a80310612 0x3772096c82909e6 0xc43e881878d5a) (w 0x135c3c7805d106e 0xc1e21788351052 0xc1c41987d31049 0x23ac2a843079052)) (q (w 0x1ca43798031039e 0xc1c288804d103e 0x20d441484cd09a6 0x2084096882f085e) (w 0x134218881e861f 0xc3e1ea83d3061e 0xfc41fb802702c5 0x13440f830f0962)))))) (q (q (q (q (q (w 0x20d426684d30802 0x4b4410882f085e 0x20a418385150a22 0x27543c7404d904a) (w 0xc43e881870f5e 0x134414805d106e 0x20a423a86a48063 0x20940188833009a)) (q (w 0x13c0e64031904e 0x634026c1f703fe 0x10202ec2910aee 0x8ac04b40418912) (w 0x24204bc5f90bfa 0xa2455f80ad0856 0x87c5d640918422 0x4b614d83470c32))) (q (q (w 0xe8c0b1ccc918a5 0x4b41cd834f110a 0x1f8c18286af068e 0xc1e48c8ad2839b) (w 0x1abc18384cb0399 0x7360298305068e 0x1f72183c1a30e75 0x97a187c031060a)) (q (w 0x18fc2ec85270ae2 0xe841c38a1e84bf 0x266c018431f85fe 0x12fc2718b888643) (w 0xc21a7c5db1606 0xd1c01842cf859e 0xe1e20f898a870b 0x17f21ddc02f10e5)))) (q (q (q (w 0xaaa1f3c3f1144a 0x162c09a42ab855a 0x4b41d143eb89ea 0xdbc60e412d868e) (w 0x23340be8aa4883f 0x96a213c6490d32 0x94c2e881ad1332 0xcac58d442f86be)) (q (w 0xd9e1b384d30863 0x2c8447d8acb05ad 0xaa46794347868e 0x11764a988cc8873) (w 0x229a233c6590d75 0x291444144878666 0x21cc1aa836f0f6e 0xd2426181388923))) (q (q (w 0x22e10a808b094b 0x12c40be80410959 0x21cc66485f31972 0x1e540458e0f01ca) (w 0x151c43d8851137a 0x2204441864910ea 0x36c17f87df17e2 0x1244178404190fe)) (q (w 0x22e17f82b701f2 0x1e4c0e383db10e5 0x13f418c43db85fe 0x2e4c3ca87b709ae) (w 0x21ec1ed80410062 0x2fc4440808b1106 0x21d432182ff0fbe 0x51a020c87f0d5a))))) (q (q (q (q (w 0x23cc441408b846e 0x1e5419384d70116 0x2204020897f146e 0x21d43ef887f17e2) (w 0x2fe4440404185fe 0x56c3ca87b70776 0x2204275832e828f 0x220c1b787cb0e86)) (q (w 0x1dcc0ad8795028e 0x21d443f804102be 0x220418b88728083 0x1edc0a688750776) (w 0x26d20a3c15b0f2a 0x236c4418795064e 0xc415787dd1726 0x1f7c5f8888110ea))) (q (q (w 0x190420f423785fe 0x4844de8a8f1106 0x33d218cc2b91102 0x332425884ad0916) (w 0x3946ed802110e6 0x5ec5c043bb90f6 0x6840f081df044e 0xeec08882ed00c2)) (q (w 0x214447984d3099a 0x33f4453880b10f6 0x220c43c82370c92 0x1040a38bf11102) (w 0x21d417f87df10fe 0x1ab41bf80d7044f 0xc9c18c879512fe 0x21fc0a38bf1046e)))) (q (q (q (w 0x10443a82ff0fbe 0x10e417e89d08633 0x21dc2918b9112ce 0x182c3158c8710e6) (w 0x9cc14a8a1f0c1e 0x89c1cc832b0662 0x202c15c887b10a2 0x26f43ca80d70c92)) (q (w 0xc6451b86ad1106 0x2fc44408879046e 0x1f7c43f8041028e 0x1eda17ec87505fe) (w 0xf6e1aa88cd09fa 0x28dc356888305fa 0x2fc444088750632 0x21fc0a382ff0fbe))) (q (q (w 0xf6c35a822685fb 0x220c4de879501ae 0x51c5f88881046e 0xad45d6887505fe) (w 0x89e43f87df05fa 0x89c1b786ad0741 0x1f7c17e82b5175a 0x89e43f814705fe)) (q (w 0x1e541dd82cb1401 0x23cc26984d7099a 0xe6419388830fbe 0x2204496829b10f2) (w 0x8de17f87df17e2 0x8dc1aa8c490f6d 0x89c49688830c92 0x1040a38bf11102))))))) (q (q (q (q (q (q (w 0x21d43ef887f05fe 0x51e5c980308083 0xcc4453822f0591 0x11f439a85a4844f) (w 0x2b5c479422f883a 0xbc4444237919a 0xbf601788848597 0xd9218cc17503bd)) (q (w 0x120a1ddc6f70e1e 0xadc49243db88a2 0x107e068886705aa 0x334a1edc42b07b5) (w 0xdd451c442b96aa 0x15c1c383be88a3 0xd5452287ba877f 0x90e12185c088fb))) (q (q (w 0x7b2248c4ed1cc9 0xf5425841ed8666 0x1c06544bf81e6 0x133e1918d188987) (w 0x20e417082ab05c9 0x7c459442ab85b2 0x20e4198865683e3 0x37401842e585b2)) (q (w 0x140626b88b081bb 0x180a28ac27f03c5 0x28543dd45518032 0x154600e85508abb) (w 0xe522b0c4ed18f5 0x138c2a8458b8b96 0x135c3cb44df89be 0x154637c8e5889c7)))) (q (q (q (w 0x17961988da90cd9 0xc2301cd810cf5 0x166c08d4345868a 0x1684395460b8b2a) (w 0x32464f86b91922 0x19c430e864b018e 0xccc2f5866f129a 0x10ec4ef460f854a)) (q (w 0x184e199860f0cde 0x20343af82e70f59 0x185432389948c33 0x50c476462b8d3a) (w 0x51628b851f028a 0x4340d9463388ea 0x5f440a88071016 0x31e4170861d06ba))) (q (q (w 0x364425684910962 0x206c27b80f111d6 0x2cdc2c8410d9842 0x203408687ac8367) (w 0x43640e86190f1a 0x4422c8cbe31019 0x2acc49a8d3517da 0x9f4395845b0042)) (q (w 0x133426980d7101a 0x23f43c689431036 0x2054403814d02a2 0x18662c888051016) (w 0x1a7c2c986470cd9 0xc9c50085e10c2a 0x1f3426b878d0db2 0x180a32bc29f0d5a))))) (q (q (q (q (w 0x206c32a85db0892 0x206423086ad0cae 0x1dac30c895b0a3a 0x16441b786411932) (w 0x1eb440587cd100a 0x2d640680b50b23 0x5f4395845b1015 0x12b4258861d0876)) (q (w 0x843d684f70a2e 0x201c0728ab30922 0xfa4353443b902a 0x145c1fb84eb07a6) (w 0x1dac25084770c5a 0x202c3a38c17006a 0x18ec15b8061009e 0x34d449a81110c6a))) (q (q (w 0x23f40ad80d70876 0x1644402836f0c82 0x1e34610881b101a 0x203c40e810d016a) (w 0xe84667839c806b 0x2d61828030809f 0x348c281835f0669 0x24fc50e8a950136)) (q (w 0x1d54237410d8c92 0xc16231850f0dfa 0x26da1afc4f31719 0xacc01843e989ae) (w 0x10ee31285e48567 0x118e2e68b1f0bf9 0xbaa2c8c02f1179 0x11d418142eb8d5e)))) (q (q (q (w 0xfe219ac91f066a 0x12ba301c38708da 0x1eac3c486050172 0x2fac1f683ef0d72) (w 0x3694231859f1a46 0x192410485cd163e 0x1ecc03580650896 0x17bc07e88988173)) (q (w 0x215c39884388413 0x171433b83370e02 0xe1c691846d09b2 0x8242cf83350d72) (w 0x2e41ca88a714b6 0x1ac032844b0c92 0x1c4c1b240b98f66 0x1bec107845b0156))) (q (q (w 0x15ac25683ed0606 0x122427f84ab119a 0x1ecc03580b907fe 0x826129825a8173) (w 0xc20c4c1890061 0xb4c018433591ba 0xb46168803085a7 0xc219bc33b0061)) (q (w 0xb5c018433b8686 0x36606c803085af 0xd4a157c2af0061 0xac401843438572) (w 0x6460c880308563 0xc20cac1950061 0xae40cd41998332 0x67e15c819e8337)))))) (q (q (q (q (q (w 0xc21a9ca810061 0xae4547436593e2 0x87e10f803087ff 0xc2231cb310061) (w 0x2b0c01844ff8fd2 0x18b63ee80308c33 0xc232acc2d0061 0x2fcc0184657986a)) (q (w 0x14e02980308cb3 0xc232fc7f70061 0x29a401840bb8176 0x35606a80308cef) (w 0xc233dca3b0061 0x243c018467f9416 0x1ad651780308d4b 0x321a1a8c3510061))) (q (q (w 0x236c01846bb8572 0xae615c8c888d87 0xc236ccd4b0061 0xddc01846e9945a) (w 0x1bce490803086ef 0xc22d9c5b30061 0x5401844998932 0x1c3e5d98030802b)) (q (w 0xc202cc0590061 0x734018412d825a 0xc61a38030839b 0xd1e24780b7102d) (w 0xfda247c35b123d 0x442389c43d0826 0x1bfa391c3a11966 0x1b5407b835706ba)))) (q (q (q (w 0x972005c00b0d7e 0x23cc44946d58bde 0x1cee60f88848e6b 0x183a3a3c35911c9) (w 0x184c28b460f89ae 0x19bc2c4860f09e6 0xccc16c883909ae 0xb5c2658c288b13)) (q (w 0xc9c24d460f8c32 0x432307c5950c1e 0x1fcc16f410d9972 0x1a741c486a68c27) (w 0x18660af830e8713 0xcc40ed822b114d 0xbc3e3469d82ea 0xb4e31782d28eb7))) (q (q (w 0x284a309c1a90c25 0x184e30983551b1a 0xb8a10ac2150949 0x34ba252c1a701da) (w 0x26a4742462f82ea 0x974447476d99c6 0x1e26357804e84bb 0x9cc5fa8d011111)) (q (w 0xd8444986ad0742 0x1db4443825d0f72 0x203403687e306aa 0xae413088908f1f) (w 0x1f8c1ce804f064e 0x9864718884809f 0x224c02786af1122 0x20343b6888719f2))))) (q (q (q (q (w 0x345c28485ec809f 0x224418988cf152a 0xc9435d85930b56 0x149c67c85711126) (w 0x68c0d082a505b2 0x2034560888912c2 0x2212192c5ef0f72 0x10c458802b1bd6)) (q (w 0x222c4438c510fc2 0x13a284c80d10aa 0x39c284825d064a 0x69c0d0806d0f72) (w 0x222447689610346 0x13e406878f1582 0x197a01bc0370119 0x69e44883510706))) (q (q (w 0x14d2192c4230b49 0x16d41a943839746 0x147c0a887b88847 0x1864447850988ea) (w 0x135c43989970eea 0xe143cb8891110a 0xe622d5c7e3068a 0xe6a32fc28902be)) (q (w 0x21ca145c6ad0516 0xa2c3ba888f0daa 0xac446982230cbe 0x16ac16b82d1032a) (w 0x203405a80dd0fc6 0x341c43945ab80a6 0x265c3cb476d84fe 0x1ee23c7c15b110a)))) (q (q (q (w 0x734448826184c2 0xb5c0b9876d111e 0x69a3b6c0b501ba 0xd54048888519d2) (w 0x57c2db80950cbe 0x20fc111876d0eea 0x6640ca82b10ec2 0xb5c16886f308c6)) (q (w 0x203405a80dd0fc6 0x2562d5889300a6 0x16ac39a84d71109 0x22441a28797064e) (w 0x1dd204ac095070a 0x5340af851f08ee 0x101c24180a88333 0x34c041813b081a))) (q (q (w 0x3e0ac800f001a 0x2b12054c095110d 0x34e2ca860f09c6 0xe8c44386ab1122) (w 0x5cc0c48933032a 0x18b436c888f110a 0x4ee1b584b70fc6 0x11c4398db91161)) (q (w 0x18448a896111da 0x85405880bd0222 0x221444786090f2e 0xe8c35586ad1122) (w 0xd540b98933047e 0x2f609d836b096e 0x13c0f18ac71419 0x22c4011802b10e6))))))))) (q (q (q (q (q (q (q (q (w 0x245413d81a301ce 0x222c4b088ed094a 0x13e40682a50f72 0x39c0ec82e51635) (w 0x13c0bc896111da 0x1ee442a888b101a 0x1f43548774809f 0x223c4b081a103ea)) (q (w 0x1f8c027828d030e 0x1ee425b822506aa 0x193418a404f8242 0x191437f81878656) (w 0x256c4b084fb0e52 0xa9442a888b10e6 0x54c356888f08f6 0x8e408987750746))) (q (q (w 0x134c09f813d010e 0xd5402784cb099a 0x4ec3dc84b7044a 0x3084448404f817a) (w 0x3142027c885009e 0x4540c340bd8f52 0x5e46f681d91122 0x68c073804318a2)) (q (w 0x20344b088ed094a 0xd5442a87e31116 0xa943dc84b7044a 0x4560a8853a8227) (w 0x1ab4439888f110a 0x44c6c18d7d1122 0x1f8c09d804f0f2e 0x253c448404f8f72)))) (q (q (q (w 0xb1209dc7e31b06 0x25341998891017a 0x35c15287970276 0x13c06284b701ba) (w 0xd240898796809f 0x1f8c1b8804f0642 0x265c44240bd896e 0x6840fa807d0eea)) (q (w 0x224405e887312c2 0xdec546823d0f2e 0xdc402783210692 0x13e3f18355096e) (w 0x21cc44281150f71 0x2f63f18a010f2e 0x44e12a825912c1 0x387c1c585590a91))) (q (q (w 0x1bfc2cd84430e52 0x1bfc38f860b0b3a 0xb3c1528113022b 0x16542ce88870bfa) (w 0xc2c42a888b14f2 0x22143ba887308f6 0xe6413982991222 0x13c092888f017a)) (q (w 0x224c3f18d831122 0x19342ca8528817b 0x4ee33785eb0ce2 0x2cc2dc8c831309) (w 0x28840c241878162 0x46a0d3c6bd0c9a 0x1c741e881a70302 0x1b3436886f90dd6))))) (q (q (q (q (w 0x134c0c380490196 0x5cc014813b099a 0xd0c4a682c10242 0x73c42a888b054a) (w 0x21cc4428475064e 0xa141cc80531122 0x2f4108821b0492 0x49444787e31b06)) (q (w 0x260a05ec893009e 0x486204844103ae 0x49613b81130bf9 0x151c290857d0d75) (w 0xd1c1a486050c4e 0x105c3378797099a 0x221c2f788550716 0x203419382c102f2))) (q (q (w 0xb6a09dc59b0b26 0xedc56383f103ae 0x198c31385210a86 0x256c28b820b068e) (w 0x221c2c9813b0242 0xb040bc8173129a 0x11d409282a5064e 0x2b1a090c80d10e6)) (q (w 0x75c269871f0782 0x226c2ff86710dfe 0x21cc23a81250242 0xc9c44282c102f2) (w 0xc4c027888b0732 0x452090c80d054a 0x9743ba8ad50616 0x17bc42a87e31116)))) (q (q (q (w 0x49413985ff0bfa 0x221423a82a50626 0x224c443812110e6 0xefa08ac0bd101a) (w 0xe6438f82730e76 0xc9c59586ff0c36 0x1654183827b0a62 0x4540bd8abd16c2)) (q (w 0x224c027888b0626 0x45615280bd101a 0x3144c280e50e45 0x486444894d0352) (w 0xe841ce8bf5064e 0x203402787e30d5a 0xc9c10e81208277 0x45444886ab073a))) (q (q (w 0x13c3f1813b111e 0x45605e880d1126 0x48638782d30831 0x135c33885950151) (w 0xe143cb8891110a 0x332054c327068a 0x149c02d82d10562 0x34c443405b8932)) (q (w 0x6a4088888900b6 0x78c0ed80610342 0x5cc11a88851122 0xe6436c86ab04e6) (w 0x18b4447804f073a 0x223c054880d0fc6 0x45406e87e30c5a 0x46a027c0bd1126)))))) (q (q (q (q (q (w 0x5ec192405b9a26 0x2a6102827b1a2e 0x13ac0a6815b011d 0x1f8c3a1808b0f96) (w 0xbfc1b788850d5a 0x22443c788728117 0x19043f18449011f 0x2f60af8775111e)) (q (w 0x34e17f8c6908cd 0xdbc320808b017a 0x2f63f1888f0d5a 0x22c05e892d063d) (w 0x1ab43f1836f0c82 0x5d4005408b911e 0xa944a682c116da 0xc4c033800a817b))) (q (q (w 0xa7c4488d010eea 0xc9c1cf851904e6 0x258c0738887017a 0x6a45608985094a) (w 0xa9435688551116 0x31442c982b880cf 0x191c19382c10cda 0x1f2c5e3839f1122)) (q (w 0x19c4448bf50bb2 0x203415286ad0fc6 0x15bc1f9887280cf 0x14cc30a852108c2) (w 0x8c595802b0b26 0x2d8402188b10c7e 0x176412f888718a2 0x222407381a10346)))) (q (q (q (w 0x2b0425282e105be 0x19c1aa838106e2 0x13c1528309101a 0x21543f1888b061e) (w 0x20fc3dc86ad0d02 0x68c628804280cf 0xd541b882df04be 0xa9440688551116)) (q (w 0x191c4a54115907e 0x4543e58bc71122 0x203435682a5094a 0x23a08ac5d9107e) (w 0x22143dc8115039a 0x57c3ba815b0f2e 0xa8c361408f80ce 0x2d41cd835505be))) (q (q (w 0x45410f8bac822b 0x2d404a86ad0fc6 0x19c41248ccc822b 0x45419383210cde) (w 0x135c24b832d1732 0x73404a8891110e 0x6a442a87e31116 0x5e40054115901a)) (q (w 0xd74073804302ea 0xa945608985094a 0x23c44481a9022a 0x22143dc88551116) (w 0x2034033815b0f2e 0x7b4448408f907e 0x2aa42ba85931c0a 0x14c14d86ad0fc6))))) (q (q (q (q (w 0x4ee25b86a2822b 0x224426584eb05d6 0x1e3c23b81990a3a 0x57c3ba86ad10e6) (w 0x25c20c3c14d110a 0x5cc63481a7864e 0x15dc02e804d096e 0x14c14d83090d5a)) (q (w 0x56c3cb8115107e 0x1804478405d80ce 0x66402688910996 0x10c43981730f1e) (w 0x148c50286c7035a 0x170c2f0805d110e 0xa9408a8889030e 0x23c18480530536))) (q (q (w 0x56c0af87970eea 0x22c41f8067110a 0x223c35688551116 0x150c122803e809b) (w 0x10fc3e3405d832e 0x22444628783113e 0x188c58e885e80cf 0xb24161817502f2)) (q (w 0x23e19983e88117 0x224a08ac47b0869 0x24e434f4175809a 0xf644f684aa830f) (w 0x23f20ebc4f30b8e 0x114360420b85b2 0x19244a8878c808b 0x1ba41938035028e)))) (q (q (q (w 0x1d7c4028931055e 0x26bc01a4239901e 0x8e611c880f0ebe 0x80c14f81c30e81) (w 0x30242fa88130d62 0x201447e83550ed6 0x1a044718a451932 0x13dc01a815b1016)) (q (w 0x1d7c3e6878d0f5a 0xd2101c80f005e 0x1d7c11c8203137a 0x13f45824035901e) (w 0xd601a880c8407 0x17fa044c4e50111 0x92c62f4239917e 0x11c4764245963e))) (q (q (w 0x187c2f5404792c2 0x97618480348497 0x23ba12fc48b14c5 0x11fc36242b986ae) (w 0x140c22242cf8e56 0x1cb216dc43d0b9e 0x2cea175c5350e96 0xaa40bc808b13a2)) (q (w 0xb0c1648623054e 0xfc401180448117 0x1c2419c404587f2 0xc5668b86fe8617) (w 0x2f418fc4a50f71 0x6a456082e3018e 0xd3c41f82a5129a 0x1e5c19388551116))))))) (q (q (q (q (q (q (w 0x1f8c10e82cb069a 0x14740958516817b 0x17e42e186a309d6 0x4ae3cb887308ea) (w 0x6ac2a985c302cd 0x25346fd8623107e 0xc9c42a888b0586 0xd343cb8a8d0492)) (q (w 0x59e3f1821d0596 0x59c47885930255 0xd2c1a688d3017a 0x13444286ab0fc6) (w 0x11d40cc8238817b 0x1aac3f18ded10e6 0x2c842c98885009a 0x10a095c8f70996))) (q (q (w 0x4ac6288307063e 0x1e5c0e788551116 0x176c41f82a51842 0x17bc05e88f709be) (w 0x54c3ba40bd809a 0x224413f8bc48257 0x3740298031006a 0x2d404a88870bde)) (q (w 0x134442815f0eea 0x51c3cb41679126 0x224406c867f09ae 0x20fc44289430846) (w 0x221c340804d009e 0x224c0b380b5012a 0xb7c0d4895c81b3 0x1c1c1aa84ef152a)))) (q (q (q (w 0xc1c4398399046e 0x20fc1518bad02e6 0x118c374821f0db2 0x296c193888f0b42) (w 0x222c3d988f3181a 0x2d404a88870fc6 0x364029803501ba 0x135c33d8796828f)) (q (w 0x59e02980950996 0x1a040b38163028d 0x1cdc439414781b2 0x22440e6888f0f72) (w 0x3fa0b1c0d9028e 0x1ad441f817306c2 0x1ee40b1879701aa 0x25444380d90f66))) (q (q (w 0x22440e6888f016a 0x3643408cc9028e 0x13fc0184095910a 0x3660ff803481ab) (w 0xb4207fc70f0d3d 0x2e5401a41478c72 0xd20b1c06100ea 0x265c3d341678322)) (q (w 0x1fba0c8c8830f0a 0xd1436c41cd8a8a 0x9042bd41ff8cfa 0xa5416b862b032a) (w 0x145210ec6ad0676 0x87e3b287a300da 0x231a096c6af0259 0x8e63d187c5173e))))) (q (q (q (q (w 0xe8c1ce82b11265 0x2d40ad81ff066a 0xb5e31a82d083ff 0x234c1118a550735) (w 0x39842278484863f 0x225a192c3890c2a 0x1ef219ac84115be 0xce644a879b05ce)) (q (w 0x53428f84610439 0x6245d6839b0d36 0xb5c15886ad063e 0x13fc00a86c3061e) (w 0x1b640b580b50d4a 0x1e444368786843b 0xd54151821d09ae 0xac43568bad0736))) (q (q (w 0x13fc00a830f02b6 0x1b0c15780b50d4a 0xcd404a86d902d6 0xd419c85c30bb2) (w 0x1ab418f81950312 0xc3c0ad82d70562 0x2d435284ff002a 0x1b640b586c3055e)) (q (w 0xc7c1208325012a 0xc3c30c86ad175a 0x5ac05a82d70d4a 0x87636182b10db2) (w 0x22743d182e70f89 0x132c3f884a0864b 0x32b21a1c67f066b 0x65419c8325066a)))) (q (q (q (w 0x3a0c28a433582e6 0x1eda1a5c173068f 0x2644ad87731866 0xd2e1a58776869f) (w 0x12dc111865f069e 0x25431d821d066a 0x1b640b586c30562 0xc940298035016a)) (q (w 0xcd425b86a709d6 0x2d416b86a5012a 0x874361863b0db2 0x234456a803686d7) (w 0x398426283990272 0xde0b8816b0d2e 0x1a9c25b823f0429 0xb5c352815b006e))) (q (q (w 0xacc15886d9016a 0x37b45fd40378d86 0xdc1b540318062 0x5ac10e8031002a) (w 0xc605a86a50db2 0x14f44b2843306ed 0x58c28a877a806f 0x1aa43b7416380c2)) (q (w 0x1efa11fc8410f62 0x6a444b877b0d52 0x58c02f80e505c6 0xf0c26484cb047e) (w 0xd42be83e5006e 0xde0b9800d033a 0x195419c84cb0cfd 0x14c19280370932)))))) (q (q (q (q (q (w 0xe6400a815b0232 0x9bc2f486ab0d26 0x197c2f3826904c6 0x51c3528223063e) (w 0x1b640b580b505ae 0xac431d82a3012a 0x87436182b3055e 0x56c19a40378062)) (q (w 0x8d406a8399002a 0x1a9404a8037032a 0x18ec36c816b016a 0x5201bc21d0d86) (w 0x6546ef80d5066a 0x12dc1b889330d2a 0xac410e8031006e 0x1a9404a86c30c76))) (q (q (w 0xc636c816b016a 0xde00a802f0129 0x22743d184d70471 0x3562ae884080bf) (w 0x1b0c31d83430671 0x17c36c8173016a 0x46604a8031006e 0xcc1a584f5069d)) (q (w 0xd4158817102be 0x17c08c865705a2 0x25401b86610d62 0xde01886d9016a) (w 0xdc0ff80310d61 0xde05a803706a2 0xe641aa8ce91881 0xcc23182b1175a)))) (q (q (q (w 0x25409680150d86 0xc436c816b016a 0x32643ca4037806e 0x146c26b855b0f0e) (w 0xcc6208cc90cc2 0xdc0af815b029a 0x1b6415780950062 0xc401780148063)) (q (w 0xc605a86e9012a 0x121201bc1310129 0x10a430b811998ba 0xc8446986190bc2) (w 0x1fba096c0310676 0x4b2098c5450b76 0xc419b8131175a 0x398408c412d8d02))) (q (q (w 0x14e416980fe8233 0x398408c86150b82 0x234c30c85e1185e 0xc41c2833b0642) (w 0xcdc5d680b5025a 0x1e1a07fc56d0062 0x146c26b855b087e 0x6841e58a508233)) (q (w 0x2f3463c84b1112e 0x4643dd884101e2 0x13cc28287ba8233 0x225c07880a2825b) (w 0x452051c7bb1082 0x241c3b3813189ae 0x170c2f380a309ee 0xc9408c84eb0d46))))) (q (q (q (q (w 0xc841c28015068a 0x5340af8053006a 0xcec2b688d30742 0x25401880ff016a) (w 0x1e640a787768147 0x1dda04cc0990f76 0x5a420b4119868e 0x1e520a3c4d70ce2)) (q (w 0x1ecc08c8147043e 0x1e8c4cb87808233 0x25408c889d10fe 0xe1400a8345064e) (w 0xc42b683210492 0xe3c0908173006a 0xcdc4888ad501fe 0x15b446980a3016a))) (q (q (w 0x52051c0310676 0x1e1207fc3850262 0xc9c26b80ff11e6 0x229a07fc385002a) (w 0x28741ac8c7b0b16 0x1e4427a867908f6 0x1ecc07f87a70eca 0x541a28327012a)) (q (w 0x3441908249070a 0x41c33740ff8bde 0x210432488a70b2a 0x1ecc07f88a11132) (w 0xe1400a8327012a 0x2e8207fc0310146 0x41e46687a7164a 0xd541c28015068a)))) (q (q (q (w 0x2d4664815f06ca 0x3fc01b85ef01a2 0x41a07fc0a30062 0xd9401b83551992) (w 0x541a280b50ada 0x57c0518031070a 0xdc33c8190820f 0x2541c28015068a)) (q (w 0x4862c6851a8233 0xc408380a30231 0x15b45d683a106aa 0xd1402f8337016a) (w 0xe1400a80a301fe 0x95c3c8405f8062 0xd1400484d7120e 0x48404a8385002a))) (q (q (w 0xe1400a83451992 0x264051805f006e 0x260188345020e 0x12b201bc681006d) (w 0x19c45ed838b0a0a 0x2e5c1ca405f8cde 0x3c444c812d1ae2 0x342a04cc59d0f76)) (q (w 0x31e444b83cb0342 0xce404c88e10962 0x1eec07887e70b2a 0x18fc72e40999082) (w 0x191c30e8af5112e 0x136404c866d0c3e 0xd443a805f09a2 0xcec19387b300a6)))))))) (q (q (q (q (q (w 0xd143cc837f066e 0x25442087bb01e2 0x35dc3f383210492 0x5400480371142) (w 0x70201bc031070a 0x12b424883570c3a 0x3c43ca8c9504fa 0x51c3c8878709ee)) (q (w 0xc9c05a83250f66 0xe4c1c28015068a 0xc841248095006e 0xc400486ad01a2) (w 0x95c26b87868013 0x2fe43d8405f91e6 0x1f2202fc05f0f22 0x2402f87a705ce))) (q (q (w 0xd141938095006e 0x260188385002a 0x12ac26884d90a15 0x171c30d86210cde) (w 0x6a41e98a130aaa 0x140c21e8c1a806f 0x29e42ca889480bf 0x1ffa04cc27f0daa)) (q (w 0xd4c32080e514da 0x2f6c33780330c8e 0x1caa051c2af11e6 0x75c23a83d30d8a) (w 0x1e743d187950936 0x28c26b84d3099a 0xd1419387b3161a 0x1640b9833b06d2)))) (q (q (q (w 0x29bc1c28015012a 0x2d4018856d0642 0x1be207fc009055e 0x46c60d8717025a) (w 0xd4a083c0950f66 0x157a08cc5b3059a 0xf4c08c88a10b8a 0x126c44a867710ea)) (q (w 0x25402c8173064e 0x15b41908a6f112e 0x227400482af016a 0xc41c2801501fe) (w 0x3a8432c88a081ff 0xda41c280151ab6 0x2d4018856d0676 0x1b5c090c009055e))) (q (q (w 0x16405d8895007a 0x29bc44b83d300a6 0x2d4018856d0642 0x3fc2f78041055e) (w 0x48201ec0950012 0x8ac1db81dd0342 0x229c0368b8107ea 0x134402f810708fe)) (q (w 0x228447985650996 0xf429586770232 0x22643cc889707a6 0xd41a283270f66) (w 0xe1400a805902e6 0x15b41908a6f00a6 0x10415780b50062 0x25400480ff0bde))))) (q (q (q (q (w 0x1dfc080830e807b 0x135c3ce81f30066 0x17bc020803d0146 0xd14193809501fe) (w 0x16416c8385002a 0xc84537833b06d2 0xabc05a80310ada 0x1d401a40098012)) (q (w 0x2606e8008802b 0x11cc05784530139 0x1dc0af82110526 0xf653388748063) (w 0xd2029cc990ec9 0x326443c405983f6 0x1cc203ac7bf0ef6 0xccc15c8b19006e))) (q (q (w 0x3042538de2806f 0x49438b898508ca 0x5ec00286b305ca 0x122c1528aff02f2) (w 0xfd203bc32b0912 0x1ac01586030b7e 0x245418388b10dfe 0x1224024832b00ee)) (q (w 0x2bfc3d9861d0916 0x1ca203bc2a50626 0xf3423686270c96 0xfd41fc80570e62) (w 0x1ac5b6802b0352 0x1ca42368d62812b 0x276324864b0cca 0x16544eb8d150855)))) (q (q (q (w 0x110404e86270e62 0x2ac08e84af14c6 0x1c043ae80950d72 0x25c413d86fb0dfe) (w 0xc4c57f8915060e 0xe2c5d34095854a 0x1d740e886270c92 0x1bec3808c470e5e)) (q (w 0x5ec0bc82a5000a 0x166c25a83ac813b 0x2c644a6866f067e 0xcac32682b91a2e) (w 0x782051c2a515fe 0x4940d1827707da 0x1ecc1e980a3013a 0x5e403b82a50626))) (q (q (w 0xafc34240a382f6 0x22842c988a71a2e 0xf4c44b8d331826 0x226416c88390796) (w 0x2d60bd889502e6 0x1d0c3568613112d 0x25841aa87471142 0x1acc38b87b503a6)) (w 0x12ac25784eb01d6 0x20e40bc817b016a 0xa9457f889905b2 0x177)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(3,10847144930335655264275),(4,52),(5,17614015394803177156301048845757890564),(7,8855428033620000964741),(9,119860593524869),(10,9195020328),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(23,2072663),(24,779202459524448389),(25,17047003262),(26,1376296),(27,20489232535601150247711689972539273741478166734250606984503325),(28,108312969576589),(30,495452590302748710),(32,12281839688),(33,262463237633904823839481896966),(34,123615616863447787264712722),(35,34088551882759),(36,2213857015963588902918),(38,17113677910),(39,828750300822814775),(40,89618654216292),(41,47153420064164611965050908),(42,1134987380178100348),(43,563012082606833700),(44,8560118003803140194344),(45,802219301596277655278585479241),(46,69219341984059481622904965),(47,544738352226929054744784216134),(49,508946894765039623),(51,138554572406908),(55,31133049948873632766033936),(56,88859848194340627136561192),(58,1035907085978312798),(59,20771479608894108680445437068150382620),(63,270246217769000979),(64,1207024624592855044),(68,7564011834922329342097),(69,18777495630917637206067979594068467732),(71,563003283292266516),(72,472945991415284149890908749956),(73,17614299425299583302691257629165535298),(74,11419241678047072103873791772093600119605879406620),(75,279807698249605407915045617680),(76,4612194977966738186257),(77,69826370822199),(78,766332336755259649652655858479221937878390495480916549669),(81,1393950400152047917457832493078084165705179164),(84,110016861775403971802210345),(85,14647106643980540108804),(90,40045528911931831502944232637802553381),(92,314474553079705560948094083081),(93,40045528911931831834994633163829223461),(94,1148556998972186665),(95,539028040540329225041730897541738329587716),(97,127008962273404),(102,631419243840446821342454792354),(104,1966243),(105,633899657944387576351117729954),(106,819724959559188567),(108,8560118009300698333224),(111,8449347462419258081413),(112,572008833413799958),(113,20937612818534210775861838628795260994),(122,554003234219024457),(126,131948576776265),(130,140200014692499),(132,55617339782623201728381015),(133,633902376145341804362129260566),(134,314474553079809161883411824695),(135,53332690001992),(137,61026586763311),(138,508960090381066257),(141,11953940563712092479558),(142,51682885427219),(145,279806489139381418888288976900),(146,4169324478868675223593),(147,126113435359428612),(148,68726725288027),(149,648571678426931231),(150,6376054863),(151,508967238280781841),(153,6789122477538799657095),(154,2150187986168168849249794175631432),(157,1153061708313116844),(162,3579082725449527631903),(163,309519165554809381754111377437),(165,4058747614811174461495),(176,125351506649129),(178,9408924972660920287408),(179,125905154768936),(180,508960090381541455),(183,1010191112391524742975638306882),(186,8456634454),(187,56629546852399),(190,563017030140936269),(194,10773348923201055662084),(195,633902378359595186575514108066),(196,95119098552372),(199,7181492294),(200,9371648630159615959137),(204,725132872495317065),(205,774711505958502453),(207,1026915284114505781),(211,103907540246564),(216,262460819745340580137078677510),(217,4169324483266855952406),(218,88859811120687052333850660),(220,16107004001),(226,1153025970493849745),(228,819750800968704134),(229,1035923583082487942),(230,1884323),(234,34155733401264832832151591),(235,508963389251969103),(236,2150098843603716459575852614696964),(245,2535563671855190644012429787316228),(246,563009333559205917),(247,508960090515800137),(248,147019596829555599771721415410341086969902),(249,55617339782617703767531593),(256,36874525164759746403885085),(257,69825498406943),(259,80273342496881),(260,33247747683392912806502438),(261,12416639016),(262,28412966742125985145077764),(263,1806001728584532012),(266,6383294111765480226956),(267,56630687752199),(268,626470203840285489743847989396),(272,56631426015279),(273,102266259734690),(275,572025875709927444),(276,20605184021130399021559871264281214982),(279,277331515718223329419927584784),(280,13429734148748914237484),(281,127555698237603),(283,55617081676832655555674204),(285,56630687965263),(289,1135037413527748797),(290,572017632728195119),(293,563017579560869933),(297,30239925592079),(299,69824827285535),(302,1515560),(303,463918595274096659),(304,69827377676343),(307,83021383000134),(310,1148521271354851488),(314,17614360210620208143006427687684194308),(316,8032114009533614246626035360841756),(317,68723436593188),(321,631423775873361286408464285858),(325,9408924949568290226351),(336,2150190453584401461496005454520324),(341,32038821863774984626946052),(348,391845606865674271),(349,4501446951832683716645),(355,563012082606710829),(357,16980426854),(359,152464114680003253823326610698850307424272),(362,131951194325124),(365,4686036001306335371334),(371,563003285573984285),(373,170158797698995302372518127502883069100063),(374,855785096552431766),(375,77077802650515278864507046),(378,463922444504735782),(379,572010483889201169),(380,8707908163813708087502),(381,1002769819828112259811612655682),(382,2072672),(384,139647976980508),(385,563012081197359145),(386,1416263396513094116433585431682831959747797058),(387,247725470450524196),(389,14610379786270756143132),(392,20771479616315401206964439781539463174),(393,562979093835259945),(394,122106119953543011462660140),(395,4612122915422146387997),(396,238715522014035976),(397,1148544910854635655),(401,563017031214342189),(406,68725651234845),(407,563003286043729937),(415,28412966629535994460815364),(416,30528181174660752589791238),(431,436896997912944672),(435,6450118252633641988763771331788830),(436,105015642783906),(438,9445872477611897446560),(446,1010196854899879905402200621122),(449,4516073786916184632641059841157147779404234784),(451,68727664648261),(453,37783470270965980770877486),(458,309519165997544756919495245870),(459,3800452665382795665449),(466,80273342496835),(467,508960089374457885),(468,2150158273491089243907087965470759),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(474,124804368744580),(477,32038858770779428822024222),(480,1459221259950268420),(482,139644487041056),(484,125358017388676),(487,508963389319012425),(493,131957436063885),(495,12027736546106405347334),(496,98531217821736868141146180),(497,860288146155643045),(499,4990044759106894406187790411268144),(501,21104029996760115457125443911306281032),(511,1135011021691519029),(512,15053020595190753755202),(514,923326993851793540),(516,62128782958640),(517,932334193106534532),(519,17046528094),(520,986377388634980484),(521,69827377619015),(522,572010484829118496),(523,2535581007852144903101537122107421),(525,51132458672198),(527,631421962853593768087151231108),(530,2292179711394285029385142635282476),(531,21104029996758604189170456233704349749),(534,631419243840500862888850063522),(535,572013781216280623),(536,68725651234869),(539,138554573168781),(540,549493036447866899),(541,563017029201076269),(543,508960090045538321),(549,572019280922140745),(552,9408879910273146044591),(555,4685981958111276752969),(557,14647138180724011819012),(558,21104029996755581210430537819536867372),(559,131957436235919),(564,436900846203306001),(567,110621398517234025747955790),(568,563003284902903825),(574,860257356205523031),(579,572025879400980509),(583,21103644591356310488466181658297860127),(584,53332421566486),(590,77380661150554418940813350),(591,33853833920188962692194320),(594,247725470047789063),(603,17114325164),(604,51133398310982),(605,262472003489930288054682533909),(606,802222928558244470100425490481),(607,423386198628032519),(608,465521071852979816017626406999),(609,5963711797206095015914077228802052),(611,76776087812551869449257115),(615,170161456479584663999728471862468642512942),(622,307041169708493860410606764060),(628,8412179221155571900454),(640,37782510950153772788137988),(644,4169401060405520441373),(658,2150170653798176453410861072367660),(660,262473513614020486333089488900),(662,572025878931587117),(663,436900845800628241),(666,20771337609746077662833545067477958688),(667,47153494017794987226800181),(674,1335399),(680,262473514794756239832709087236),(688,563003285842878544),(689,1416267479403036632131254762764965254745407532),(690,572025877320769606),(692,1071984270166769830),(693,69827377741871),(694,1335348),(703,807167736395659413864101257225),(704,563009333156831302),(708,37782510923150869070675997),(711,563017030409093165),(712,8322375767),(716,8043708269819178229851),(719,65799361937179488204363274760380432425),(722,13429734148748914294828),(723,139098019905668),(724,4169401060405856100425),(728,67625804152854),(730,100615448461398),(731,80274080735318),(734,4612140932571314167849),(745,13503521126143398363182),(746,13503584177088541343790),(747,13503584176538181550126),(751,563003284903239712),(753,7637744768020833730696),(754,563017027187785773),(757,563000534513369133),(758,33854018585804027250196524),(760,7637744766371566289032),(761,572025878663061551),(762,77378041681403195285545105),(763,563000534513254429),(769,4612235519709502054408),(770,2474706541639984282934696663859250),(773,97927603583770077184991302),(776,74355727132373220223893654),(788,66799645494767073151221893),(791,490921499461754888),(792,105007051874326),(793,34155733486834875422384159),(795,124809335308436),(798,8275537588913694137928542201675842),(802,62127776063527),(809,8275485590898055752009130818682912),(814,311992928684886119410523422742),(815,855787295642869905),(825,22064408967093362268119046),(826,9445881484811152146589),(828,572025878663061566),(833,9297839136966555172918),(835,21104030011616605038841566175724806188),(838,4686022487208381456452),(839,609136323133165828765366542398),(840,1148550411634647246),(844,572025875844210733),(846,4686035973815725793318),(849,1153061708313116862),(857,1751936540138848260),(859,1769950938648330244),(860,1787965337157812228),(862,1751958533056086060),(863,1823994134176776196),(864,1842008532686258180),(867,463924641380319239),(868,571985729063081916551474102417),(869,3350797),(871,3252501),(874,1031386441974095889),(877,3350811),(881,3318049),(882,3350817),(888,3252519),(890,3350823),(891,1769972931565568044),(892,14352044320389790793794),(893,1783483730447679532),(894,14499618272979467206722),(895,1819512527466643500),(896,1842030525603495980),(898,2150187981331801415933833607741446),(899,572010485164662857),(901,37480611392548597035008028),(902,5172633493306766826251792895574064),(905,572025877454987272),(906,68725852823612),(908,3219781),(909,3252549),(911,3318085),(914,3252551),(915,436899746289016849),(916,14942340130748496445506),(917,14610298737421724516418),(920,224307217989731),(923,4685981954811332124701),(924,3187055),(926,4686022494356817854511),(928,57430765626243213715308701),(929,1148550411634589886),(930,80273342496875),(931,21103644531930654356122563617545666566),(932,1026900988382969956),(933,436892599463444511),(937,1134987379439861884),(940,1143994578694602878),(941,8322211870),(944,80273342496854),(945,819735405523927094),(948,657604719426961424),(952,8523251547150365327510),(964,9335137973273183404192),(965,88859848194340626935234600),(969,80273342496840),(976,9408965512752000385158),(981,56629546967087),(985,67),(986,11953940559863398596612),(999,123615100264526885496700934),(1002,436896997912944648),(1003,1035908187637710950),(1005,80273342496864),(1008,454893802491289620),(1010,68726255132717),(1013,4169450601101000327247),(1014,436891499951816733),(1018,391858250309730311),(1020,72845455256526777952116878),(1032,59380406575140),(1041,1148557005549920416),(1052,1491011),(1053,486444288650321940),(1060,14462814841979846115358),(1067,486444289657053225),(1069,454900949786730537),(1073,69825431593047),(1075,887309742778802308),(1094,4612194981816908029993),(1107,69827377856572),(1112,126112335646474244),(1125,463922444504809545),(1126,69827377741886),(1129,140200551743650),(1135,463909248217432086),(1136,463922444504735766),(1137,572025878662799391),(1138,21103644531929143198848045331077283846),(1139,1071984270166614182),(1141,51682885394454),(1142,34088551882774),(1143,391847256133115935),(1145,69827377725500),(1146,60480052568134),(1150,12415582248),(1155,10804772892),(1162,30240126828564),(1167,262470492037476332793191841836),(1172,1062975421308764293),(1178,140200014823574),(1180,1148522920622260386),(1183,69826371084375),(1188,1153060605177233565),(1189,563017030140600349),(1190,32989040254996),(1191,562980193548083220),(1194,454896551270432809),(1196,572010484829143110),(1197,508960090515644448),(1198,2271904730338006202848682145497134),(1200,34088551882790),(1201,463926290647785513),(1203,454892702644117542),(1206,563012082606932016),(1207,508960089106333764),(1208,32989040255012),(1209,11990861078954968186946),(1215,77380144614742742808133789),(1216,1148555905367113890),(1218,30240126844950),(1220,1080989263283986504),(1227,563003284634443793),(1228,56628540219439),(1230,314470321470415540720478142508),(1232,79172421296209),(1233,8117414157133615865989),(1237,70126220757660545743331415),(1245,572010485164728400),(1246,572025878662783005),(1248,572025878662856735),(1249,120960373522453),(1255,72543150028157623897014408),(1256,2150190453584585897409895756611588),(1261,423386198426705951),(1262,436896997308817439),(1271,495452589698629654),(1273,77380661141591754940874897),(1276,66497856833787026402869393),(1280,103915527094429),(1282,60480052568102),(1283,563003286043746333),(1286,33853833920188962826453008),(1287,56630419439654),(1288,1787970838340345860),(1289,495452588557656105),(1290,572025877991710751),(1292,77378041681410892001181853),(1294,69827377872990),(1296,563017031214735420),(1304,1139543209158131857),(1305,508946894630821896),(1307,77380144632757692482732192),(1311,1148519072331612326),(1314,572025877991768095),(1315,12415926326),(1317,38085074311364760144543774),(1318,572025879736934494),(1319,77380661366797577248817318),(1325,69827377856604),(1327,9445881521099398504638),(1329,463918595878494230),(1330,1080963973643952151),(1333,9445881521099733713007),(1335,1040432681274720431),(1336,12215050373),(1337,828762946816958503),(1341,56631627399206),(1342,463926292795432998),(1346,9298239956233342033961),(1348,8855464055267173736489),(1350,139100905914530),(1353,9445881518900173586611),(1354,69827377872958),(1355,495452590168531017),(1356,1135007169977704471),(1358,1130533264211607716),(1360,572004985123282975),(1361,77075810226508334890238102),(1365,170161456337575601869779096912309474443270),(1374,4612194980714644938793),(1376,463904850171043881),(1378,563009333827960868),(1379,508960089106317320),(1384,8892407130847169839230),(1386,102266460979345),(1387,828759099197349949),(1389,69825498669118),(1390,123314603042287727034376258),(1392,436899747496984607),(1397,572010485097168925),(1398,105011816611870),(1401,10805813278),(1402,463901001544704022),(1403,463924642386993193),(1404,572017632325591071),(1407,391843407506776071),(1409,140204712902839),(1410,69825297080351),(1412,115461875015701),(1414,16912310332),(1415,572025879736918076),(1416,76171181919654915889037472),(1418,262474118076966323544475885574),(1422,508963389318750249),(1423,69827176046639),(1426,1144000075715584033),(1427,90712461066248),(1429,486444287844851717),(1431,252559716987521837668862312452),(1434,56629546868774),(1438,68725651152941),(1439,56631425687559),(1440,56631627227183),(1441,59380540940324),(1448,8032148671856153285989410246230045),(1450,55531578957860),(1454,141295700902000),(1458,77078097870495644843958422),(1460,108312969494662),(1461,4685981954812607651913),(1462,22542538678277),(1465,26391030702085),(1466,819752446477123600),(1468,1144011620587798544),(1469,69826370846779),(1471,1157557605855379484),(1472,2271899778577775274351287710793772),(1475,8892375605650314944687),(1478,436900846203641888),(1480,463926291520200745),(1485,116004785676310),(1487,572010485164269597),(1489,122408425186410819356295234),(1490,119688342092277903713206338),(1492,1004364845820747808),(1498,423386199231815687),(1500,454917443333464069),(1502,486444291670548557),(1505,508966138030718993),(1508,1035897740867788830),(1511,563005485335814217),(1512,432393396674797606),(1517,68725651431484),(1518,1108016365720821923),(1520,119859250946199),(1523,279807395833728110513388732462),(1525,563012083211083824),(1530,1148550411634221218),(1531,71939646596753318401589398),(1532,572025878662602781),(1534,495452590436966473),(1535,571983915489803971482922762327),(1538,508966136688746544),(1540,455617247499303311754627047497),(1542,572025879736918108),(1545,1085497268072390820),(1546,6789122477538799657093),(1547,6789122481387224572037),(1548,495452590638293065),(1549,66496380738436621734060102),(1568,100064081739863),(1571,47832447107091),(1580,831924723608170158329017245737),(1589,91816133935174),(1596,423386197419933718),(1598,8523251547150365376678),(1600,105011884073051),(1602,1134986279256858705),(1607,4612235519709502054470),(1608,2028404386586195586886435954900998),(1611,563017029805056045),(1612,436900845800644625),(1614,508967237542551600),(1622,563012082607030308),(1626,1044962122512236653),(1627,4686036006804967399511),(1628,572025879535558743),(1636,17046446175),(1637,572013781216305199),(1645,572024230469533775),(1646,572004986935435337),(1647,119687567288493311217205314),(1648,77078245444448234050519202),(1649,454892702644117512),(1655,262463237855265752723526688774),(1656,13826056329),(1660,1148550411634647206),(1662,572024229798355023),(1663,572013783632502857),(1666,463901001746030614),(1668,277331515939669825596911108140),(1671,3726571094802407170065),(1673,62129655373895),(1674,68726725271643),(1675,68726724976693),(1678,62129789599789),(1680,262474118076930293647676858374),(1681,563017031214809165),(1682,170161456479589615759885613378070143942700),(1688,69825297096763),(1689,1148550411634647238),(1690,140200014921878),(1708,391853304319385607),(1709,140200014921894),(1713,906210194089666827543739220009),(1715,10805313564),(1717,9408924972660920434886),(1719,69827377356839),(1720,144295676237479092629783422816950273032236),(1723,141304357847136),(1724,391858251249393671),(1732,563000534983155748),(1733,391858252457369607),(1736,423386197420032007),(1754,623994324093648022934819766405),(1755,5111761501465224958596606862622853),(1759,91812912341014),(1760,1824030971037630470),(1763,7010609525906457469073),(1766,495452590436704303),(1770,62129655373872),(1773,100615448461384),(1779,37480611392548597034950684),(1781,436889300593090577),(1784,4169401049959085973521),(1788,8818399452329718177942),(1799,8523224525002107011222),(1802,52782397054999),(1805,328789163828887559),(1807,311994441502579288907440308268),(1810,1783520567308533806),(1811,1022421581367271574),(1815,1148557008704340130),(1818,1107986675685154966),(1825,727939572700690847966047551493),(1827,62127776047141),(1832,32989308690452),(1833,571983915489803958286568579094),(1843,69825095983126),(1849,279253417023889449),(1850,571987392802971689),(1852,10000318560),(1856,432393397144576053),(1858,454896551404675113),(1869,1182078346348020445500741730946190732085747743),(1872,950363987329343654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2507515 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6a457a8b6d0155 0x185a060c2d91072 0x17643488bf5089a 0x3762b886ad1a66) (w 0x158c52d858109b5 0x1c0439f88a10aca 0xd5474040ff9132 0x1f9c5fa86ad073e)) (q (w 0x1cc42d08856820f 0x18f425183870c4e 0x3fc32483cd08de 0x30444b81071142) (w 0x1bec3cc875d02b6 0x9ec0218701064e 0x20e448a830712e2 0x2bfc2f7889905b2))) (q (q (w 0x2282060c2a50626 0x74c4b0874701ba 0x1c5c57b87b5112e 0x188424586b3016a) (w 0x5e40bd80bb112a 0xb6441c8aff0182 0x2d615287e71132 0x1eec1aa88ef0011)) (q (w 0x2ee1b78841110a 0x31e2060c7e701b9 0xe6c52380ff81e2 0x293c30a81a10486) (w 0x100c22a844f0f76 0x13ac17e87e717ea 0x1ab42ec80bb0e86 0x1d0c28680c1110a)))) (q (q (q (w 0x18fc05d869f0cb6 0x2dea05dc6ad0bb2 0xa5412340c1861a 0x1ab4469839e820f) (w 0x48622385ec8233 0x11c093c029024d 0x53e01787968263 0x20fa02fc3cd00bd)) (q (w 0xc241194163805e 0x1da20b8c1cd0aea 0x1e4c1e48deb0112 0x7c0ad80d7064e) (w 0xd43ed885b0666 0xedc3a482d502e2 0x1d8401787530ada 0x2dc0224089875e))) (q (q (w 0xc1415e84010c0a 0x296c45384d3099a 0x304c324868d0b26 0x15140e6856d00a2) (w 0x1d1410382d50a56 0x1e4c5b483b7074a 0x1161d780890fb6 0xfc42f987250afd)) (q (w 0xc1448f872b07f2 0x296c68b84d3099a 0x1924113868d0b26 0x15b40288c13006a) (w 0x1142a281cd02e2 0xe943a2820705aa 0x1e4c2958b69076e 0x1163ed8089075e))))) (q (q (q (q (w 0xebc02280c30399 0x169c3a940458112 0x2260ac8c1680a3 0x17d2061c3710515) (w 0x38d4308417182ba 0x6762c28e1e832b 0x34220c3c641030d 0x3401841c18b06)) (q (w 0xc61d584ba801b 0x2e020eec58512b9 0x20c31441fb8b06 0x246135809083ff) (w 0x166210ec24f0489 0xf6416d421f8966 0x160bc80048457 0x2a119c59b0979))) (q (q (w 0xff4343400b8f66 0x8e61468034846b 0xd211fc28f0069 0x62c01a42438522) (w 0x6260c480348317 0xd2122c2850069 0xa6c01a42478532 0x98e2bb8034849f)) (q (w 0xd2134c5730069 0xa7401a426f8aea 0x7960f2803484fb 0xd2142c2870069) (w 0x1ec01a407d80fa 0x1e603c803480f7 0xd20dbc1b70069 0x6fc01a41bb8376)))) (q (q (q (w 0x6360c68034837f 0xd20c9c1930069 0x7a401a41e783ce 0x6f60de803483d3) (w 0xd20fbc1f70069 0x7f401a41f583ea 0xd60fc803483fb 0x72a0e4c1cf0391)) (q (w 0x73c0cd41cb839e 0x73e0e7857c8337 0xd5c0a4835d0a69 0x2b044c283130282) (w 0x229a0a4c1a9054a 0x2b820fcc3310c5e 0x59c2a04287899a 0x132c4e189148517))) (q (q (w 0x1504120819a851b 0x93c0fe419b8a7a 0xa3e2e8873c8483 0x7da148c2630a81) (w 0x5b40e6825d04de 0xda43a0416d82d6 0x29f43b041cd82b6 0xa560d087490f26)) (q (w 0x164c3ac828d14b5 0x240cf82f91a66 0xed402282d500a2 0x10441d883b302e6) (w 0x14da146c16b0816 0xd541cc897102b6 0x1d8c14cc05112c2 0x62414a87d7037e)))))) (q (q (q (q (q (w 0x6840b9818d047a 0xa320c4c1e503ce 0xa62146c18903d2 0x59c14a41a7834e) (w 0x5cc14687d7034e 0x59e0f281e70342 0x170c3568981030d 0x5ac45385570066)) (q (w 0x164c0e6801f0666 0x1d8417c828b07a6 0x6fc0db87d7052a 0x1440c481670ec6) (w 0x102c20883b505aa 0x1e4c0f281e70342 0x59e022816b03d2 0x6261b786ad01a5))) (q (q (w 0x274416086650871 0x168c3b08a7d0542 0x5ec5dc8b4304f6 0x1e4c0288745074a) (w 0xc9c0c441a78a46 0x356a0c4c64105aa 0x1904356836f1526 0x29f42e181a103cb)) (q (w 0x1e4c16a87611832 0x1ae419686fa83cf 0x60409380b309ae 0x7a64b8894d0306) (w 0x93c145c25d0ce9 0x144199801f0d5a 0x298c3b0428d85aa 0x2dc2808bda852b)))) (q (q (q (w 0xe940f482948533 0x25c40c182990e8a 0x148c15286c7129a 0x44c6e6418380a2) (w 0x79c3b1828d0306 0x148c3ed8793034e 0x292c55541a78012 0x186c623811309e6)) (q (w 0xe5c56081490626 0xf4c57b81a91426 0xbb20a4c2a5042e 0x164c25b866d04ce) (w 0x82c17c8167031a 0x11416a82630522 0xb220f3c051076a 0x61a0f4cd891612))) (q (q (w 0x18042d7866d0c8e 0x5cc2a185930c0e 0xf4c0f3819b03d2 0x6243a487930ec2) (w 0xed402282d5034e 0x10441d9854700a2 0x1d820c3c5450816 0x1d6417f879303e6)) (q (w 0x19c40284187830e 0x4e418e811e8313 0x132c0c483270732 0x7c06b815b0942) (w 0x1f404687db03da 0x104412e824f03fa 0x6342c985ad0766 0xa4429e816b02ce))))) (q (q (q (q (w 0xed402282d504c6 0x13d43b0408d80a2 0x974127815b046e 0xccc146801f0eb2) (w 0x1f5a08fc2d500a2 0xed416a81a71ad6 0x132c4dd41678762 0xecc02284a10ec2)) (q (w 0x265c00f80d702d7 0x1d2402881670eb2 0x6263b48477011a 0xcac08f821f123d) (w 0x102c2028745074a 0x148c5e7828f0a5a 0x1d64028864919fa 0x47e0468749034e))) (q (q (w 0x1d8c1058c090ec1 0x1924147811f0306 0x1f5c29181a70eb2 0x47e046874900a2) (w 0x21c0cf825d01b1 0x5640b58461015e 0x1f44de801f01ae 0x59c0c4875904fa)) (q (w 0x1d2416a811f04de 0x5b2046c051011a 0x2343ed411f849e 0x23616a811f0f26) (w 0xac3fa85010fb5 0x16f416486250552 0x1440bd895510b6 0x52427a8396823f)))) (q (q (q (w 0x1d141d281870ec6 0x1140cd85710fae 0x23416a8793076a 0x1163ed876100a2) (w 0x1d244b181870ec5 0x52604687db008a 0xe7c13682650391 0x1ab431f8bf50ade)) (q (w 0xed416a875915a2 0x59e20884050762 0x2b142d0870703b9 0x19a44088cdc82d7) (w 0x32e411a816b0bda 0x2f7409d416b8be6 0x1ab431f85d90426 0x1e4c0b5875902ce))) (q (q (w 0x7c0ad81490fae 0x9ec19383330662 0x1d141d287db023e 0x1d8416a8051040e) (w 0x234022874902f6 0x1f9424f401f8012 0xe82022c1e303be 0x338c12740518416)) (q (w 0x18943fa408d84e6 0x90208fc2c10682 0xa14111413b8416 0x82c51f41498486) (w 0x4c00f4167837e 0x20f2009c01d0032 0x6641f884511c2 0x7644888a71125))))))) (q (q (q (q (q (q (w 0x136c140859b1809 0x1c0435e873f0e06 0x23cc268839482d7 0x283c531416d890e) (w 0x18dc2a1418387a6 0x2a545e487c4830f 0xc8c37d4189948a 0xd5431c868e831b)) (q (w 0x394c07282ed05e6 0x5aa0d3c643037e 0x33243dd416b80d2 0x1a0410581a70a0e) (w 0x40358e428393 0x38920f3c6f108b6 0x399c0728e0f0b9a 0x103c0f3859f127e))) (q (q (w 0x3443408507160a 0x11720f4c2d90bde 0x192405c83bb0c06 0x26f40b887868173) (w 0x1b543dd86b10ece 0x3443408b0f0f7a 0x81e3e382ff0bde 0xcac05c85f30f75)) (q (w 0x1f043248323040e 0xbfc0f4802f0f8e 0x112c3d982d90392 0x2dac26684268173) (w 0x1f043d880d509ea 0x112c3d9802f0f8e 0x167c327818c81ab 0x21020c6c50703ce)))) (q (q (q (w 0x141c733814112b6 0x5f40b586028393 0xe54394866b090e 0x1bfc37d845b0392) (w 0x15ac0c686490646 0x103c0b1884d148a 0x3542838aa1160a 0x1a043d9844b0172)) (q (w 0x1ca40be88748173 0x1bfc50e85cb0f66 0xc8c2838b050ad6 0x21ec01788810c92) (w 0x2ed41ef84aa81ab 0x172c39280d50912 0x2c1450e856b0df6 0x1924283887b0646))) (q (q (w 0x2e43db802f1102 0x356199816c8173 0x225c358817100e9 0x34434080d50f3a) (w 0xd6c1b1844b0f66 0x141c43c88cd05fe 0x22d450a88450bde 0x1d605c87bf0596)) (q (w 0x115c05cc02f1101 0x29ca068c5c5143a 0x155c0c480e505fe 0x1f1c3db83d313de) (w 0x17bc0688507005e 0x35603a85c50a8e 0x1f1c3e0810d0f61 0x1d42e287b3005e))))) (q (q (q (q (w 0x141c06840d581aa 0x61203ac07501aa 0x62c0fa40d18052 0x1461b7805081ab) (w 0x2812086c2ff12fd 0x34d40d0863514d6 0x5ae1b78641126a 0x5b607d81bd1269)) (q (w 0xbb417983e303f9 0xbb40db82228313 0x6365518939056a 0x100437a886300e1) (w 0x21641e98cff0aca 0xbf444f822b1132 0x1c643a8c4105b2 0x1cac3dd850708b5))) (q (q (w 0x21d41e9856519fe 0x216417e889f0456 0x316448f41bd9132 0x77c1fb81e3034a) (w 0x1ccc0bc806b04f6 0x6f442c88990df2 0x21d41e98cff0aca 0x1c417e889f0456)) (q (w 0x141c0d3406b8012 0x1ac44b820b0f76 0x227c23e82ec80e3 0x6f644b8bff05fa) (w 0xc4c22180750bd9 0x287400488eb0962 0x1c42838b050ad6 0x1c617e889f00d6)))) (q (q (q (w 0xadc37f8dc10fb5 0x3a470782f1044a 0x71c03880e501de 0x15ac5828355037a) (w 0x1f9c42c8507148a 0x1ac44b86431132 0xbfc3dd82fd113e 0x1f4088406b9882)) (q (w 0x6fc13781fc80e3 0xbb40e3841e81d3 0x1eea077c2ff10ce 0xf1c077884106ba) (w 0x149c0ed81730a86 0x164c2ca889504d2 0x1f9c05d889d0bf6 0x1ac45082fd113e))) (q (q (w 0x964128824d06aa 0x6f601e889681df 0x3be12c825101de 0x6f612c82510379) (w 0x14f41cc8a010071 0x91c03e80af0a7e 0x22543bb852702be 0x164c2ca846108f2)) (q (w 0x97443a85fb0bfa 0x227417e889f0fce 0x5cc65a40398176 0x259c0ed85fb112a) (w 0x6f405d889d0072 0x934128825901de 0x92403588a106aa 0x9544b340ef8012)))))) (q (q (q (q (q (w 0x21020dec27717d6 0x77e1b781c99d02 0x3e42168197003d 0xbfc49a8ea101f6) (w 0x76c0d081a31082 0x9dc12487e702e6 0x65e29380bb113a 0x3e42c98929003d)) (q (w 0x95449a85fb01f6 0x21400641e38342 0x3e4216801f001b 0xbfc49a8ea101f6) (w 0xf1c6da854283d3 0x39e408880f9003e 0x78403081e9038e 0x9243f382ff03c6))) (q (q (w 0x1ddc0af852704ee 0x22540cb88750132 0x2ec44e889f037a 0x39cc42041978012) (w 0x228417e81df032e 0x65e00480ef00d6 0x72c31a80fb1a69 0x22746bb81e50d3e)) (q (w 0xdbc01e85c30b92 0x6944b088410c82 0x1ac4508197112e 0x65e07780090492) (w 0xe8431a81011a69 0x22746bb824f0d3e 0x190412e85c30b92 0x27bc1e988748203)))) (q (q (q (w 0xf40d0893501ca 0x65c03588a10202 0x6b44b04101912e 0x4020e5c8970012) (w 0x22840e5884106de 0x352080c0ef00d6 0x10b400f823900f6 0x6fc31c863b056e)) (q (w 0x35612e816702da 0x3bc0cb81010392 0x22843f382490012 0xac48a40ef80d6) (w 0x292c1884101805a 0x175c0788d1d0bf2 0x2cbc3aa8961130a 0xf341ea81010d6e))) (q (q (w 0x11e451980b107ee 0x1f443a87db0eee 0x2164030801500f6 0x22742a380ef1132) (w 0xbf444f82a50176 0x2c6004806b1142 0x345c0cbc6f71091 0xe20e4c595058e)) (q (w 0x159c13982450b86 0x18fc134852703fa 0xe612e806b1142 0x21d4510812d03e1) (w 0x187431084890962 0xb1c6908d790096 0xae401c88950b2a 0x261417083550f76))))) (q (q (q (q (w 0x3bc44c88591c2a 0xa9405d889d0a8e 0x1ac45082fd113e 0x2f4201cc0b10012) (w 0xe600480390342 0x12058c0770129 0x72e48a894d0656 0x216402180b110e9)) (q (w 0x3bc17e889f1132 0x1ed2058c2a515fe 0x166c0f58875079a 0x22c468b832d0e2e) (w 0x5e400281d30d66 0x226442c80b102f6 0x2bfc07782fd113e 0x21d2058c985054a))) (q (q (w 0xbf444f88990146 0x9ec04a870483a7 0x122c257844103a6 0x216405880c7023a) (w 0xc4c57f80ef1132 0x25615282fd113e 0x47424584090139 0x25340e581d10656)) (q (w 0x38544c28095122a 0x216415280390626 0x151c00480ef1132 0x2ec44e82fd113e) (w 0xaea01cc06b1142 0x17ec0da87310716 0x359c136827317d6 0x1bc400483270666)))) (q (q (q (w 0x2761958e50812b 0x12b2058c19d1a45 0x21d20dac4af0882 0x4b609684b1079a) (w 0x166c13d87cf0801 0x2c426741d3872a 0xc4c1ea81d31a2e 0x12c430e848b0912)) (q (w 0x17e2058c4ad11d6 0xc620efc303033a 0x11b41f6891f0752 0x78e68b8d1503be) (w 0x1bec0ce80950e29 0x226442c83950e02 0x2562ce88411142 0xcac15387150c09))) (q (q (w 0xe2c2ca859b012a 0x226442c84a303c6 0x21d401c854701de 0x1ac45080bb113a) (w 0x25617e889f0012 0x46ac871b0781 0x16542cd81d30e56 0x19ac20d84ce833b)) (q (w 0x16c42458489033a 0x21d40588095095e 0x3bc44c8859025a 0xbf444f85470012) (w 0x1ac45080bb113a 0x18e43d080cc812b 0x6fc108821b0c6a 0x18fc06a816702da)))))))) (q (q (q (q (q (q (q (w 0x39e460a40b186de 0xadc0e3815f0fb6 0x26469a89350eee 0x2c404a887501ca) (w 0x227401c884105fe 0xbf444f87e70176 0x21d201cc06b1142 0x170c35384eb05ea)) (q (w 0x24d431a81a1007a 0x2284320836f1a6a 0x25601c889700d6 0x2bdc44e8621006d) (w 0x49c1e980b50d82 0x253443a8179000a 0x3ac1898a4b12e2 0x2b0457f896301e2))) (q (q (w 0x39404a8841054a 0x3bc035889910b2 0x227c01c88970012 0x60c43a403785fa) (w 0x25601b8039112e 0x27bc27585c305dd 0x26643a83d30962 0xbfc1b780950342)) (q (w 0x228401b8d051082 0xe444b800900d6 0x24d40728098806f 0x225c03588a106de) (w 0x25601b825d0072 0x35dc2f28c8f1ae1 0x170c27584470d46 0x52c25885b10912)))) (q (q (q (w 0x2164170835514c6 0x228417e889f1132 0x2415280ef00d6 0x26601c889707a6) (w 0x25442088751c2a 0x2cd416040958342 0xf4c04a80d902e6 0xccc01c889710ea)) (q (w 0x1f9c35686750f32 0x1ac450803704ba 0x2d617e889f0012 0x21d404a826309d1) (w 0x2ee01b8039112e 0x262082c0f90209 0x7c082884101e2 0x2ec05a801500f6))) (q (q (w 0xdc03588a10f76 0x292c648409990ea 0x25840788c471b16 0x3bc035889910b2) (w 0xc8c3118a7b006e 0x188453180090c36 0x21d404a83d30aaa 0xe444b82fd113e)) (q (w 0x19041b78b64816b 0x13ac07280b51082 0x170c31088cb14c6 0x1ac450803d0aaa) (w 0x225c43a83d3012a 0x93c04c40398072 0xde01b8039113a 0x150201cc6410505))))) (q (q (q (q (w 0x149c2b881a1164e 0x62402c403d99f2 0x2874110852480d7 0x148c4ce868b11ea) (w 0x60429840958c92 0x9744a440998b46 0x2db448a40b5849e 0x30a005c00b02f2)) (q (w 0xf6c05340bb87fe 0x117c2fe8273015a 0x1ec00f40a78b86 0x1ee15b8015802a) (w 0x147a01bc0371109 0x6840fb40ad82a2 0x3b40d788de8187 0x8c48a40ef87ae))) (q (q (w 0x4b60808ac7004a 0x133426986690849 0x59e1238dc68297 0x245404e83310a51) (w 0x1fc35c4181929a 0x1fe48f872b0652 0x3a20c1c59503d9 0x3e41b980150292)) (q (w 0x239c1058bf718fa 0x5262ec826f037e 0x9bc14281bb03f9 0x12fc08e8b2e8313) (w 0x23bc27b80ff06ba 0x18e1ea8062833b 0x6be2ef8cdf12b5 0x8b40c2827912d9)))) (q (q (q (w 0x24544a6809d0dda 0x162408e833f0d7e 0x6cc0e48180830b 0x2ac00388ed0196) (w 0x3382003c6cf0de2 0x6ce10883751bf2 0x119403283d107ed 0x9dc1ae8208838f)) (q (w 0x72615281a30226 0x1bea0e9c2731621 0x78e155835706ba 0x79615283070085) (w 0x34140d480e70015 0x2e15284a51582 0x6cc56a8a0104d9 0xbfc69a8635056a))) (q (q (w 0x344c26741a982be 0xea20d9c1bd0b2a 0x7a623a86450ac2 0xf7c0a286691a25) (w 0x1dc3928add12e2 0x12b437d8701000a 0x124468289db023a 0x13dc0e482b905ce)) (q (w 0xa941898aff01e2 0x2bfc45881ca83e3 0xdbc0e241f7854a 0x1ab40ad810c840f) (w 0x2cc17142098f3a 0x55c28f40b3855a 0x2132108c3ef00da 0xa94189421386de)))))) (q (q (q (q (q (w 0x47e0bd811e8437 0x7a10fc71f0235 0x4600d8011002e 0x37a00bc15d139d) (w 0x7ec68b401b8326 0x1ab402840df840a 0x1bfc0e386be80a3 0x7b41968417018e)) (q (w 0x71e19984d7011e 0x22a110c0db003d 0x27423a83030296 0x2d635780b48117) (w 0x52e48a8de71299 0x8d60ad825d0731 0x1002060c0c10e15 0x702120c1570dca))) (q (q (w 0x1a32121c31312aa 0x5e40fd871f0782 0x2a413d89550e9e 0x8141538d170656) (w 0x81626684d30c92 0x1e72132c2690a7d 0x64c01a426781ae 0xb601683c0806b)) (q (w 0x2bc0db860d0275 0x268c04180791402 0x82c127815d02e2 0x8e41b440798022) (w 0x4a041c0111432 0x1bea009c4e509c2 0x88a057c32b0662 0x444c0415d8022)))) (q (q (q (w 0x9f60088a008447 0x28da140c0111431 0x4454642838022 0xa3600889f2850b) (w 0x219a147c01115a9 0x445fa42918022 0x33600880cc852b 0xda214cc01119c1)) (q (w 0x44717429b8022 0xa8e0088a30853b 0x5c2153c0110ce9 0x4421641718022) (w 0xab600887888557 0x462069c01101a5 0x4406e41198022 0x2c600880b081bb))) (q (q (w 0x3520a4c0110291 0x4414540d58022 0x73600881cc8517 0x632086c0110219) (w 0x4401c418d8022 0x6a600881a88073 0x41a008c0110411 0xec04841078b5e)) (q (w 0xe8c08881f5050a 0x57c03e836d055a 0x1ab4145403b849e 0x3b407386b88123) (w 0x69410e81e081db 0x87611182988413 0x2872142c421123d 0x992145c5cb0a06))))) (q (q (q (q (w 0xa7c1cc42658a4e 0x70c4738a6e855b 0xabe1c6827d0bba 0x80c4ce83310b1d) (w 0x25ca158c6491972 0x17fc2fe860b0b8e 0xdfc4fc84b68567 0x7f4134819e856b)) (q (w 0x9f41a481bb03ea 0x2420cfc24702ce 0xde44fc4091849e 0xa7c10341fd896e) (w 0x9ac206801684d3 0x44418e815d17c2 0x1f41238167010e 0x20c1ce401782b6))) (q (q (w 0xa6c1cc40838d62 0x9ae14f815d810e 0x6fc179807b00d5 0x1ae105864304de) (w 0xd203dc0cf0441 0xf1c2bc403584c6 0x7d406c803f037e 0x82c06d818b010a)) (q (w 0x150a042c23f00fa 0x3e400a40cf886e 0xb0467782c481b7 0x1f1c12b884c8443) (w 0x24e2878092847f 0x38e27684f301c5 0x134c2668cdb0e51 0xcac60685950dfe)))) (q (q (q (w 0x15945d142b78c92 0x44c4cc8c9c8577 0x172c27c8688857b 0x9ec2ca802c857f) (w 0x1c9437f84cf07c2 0x2e8c27784f50e36 0x11d42ef895b174a 0xb2c45a402d8c92)) (q (w 0x53e0a787a4858b 0x42e1e9810b11c1 0x17ac2cd82790bfd 0x6142888cdf0862) (w 0x1c370815700c6 0xa940968589033a 0x25c2031c4750f66 0x6d4257865d0146))) (q (q (w 0x71c0fb807701d6 0xa940f8812d024a 0x1de23a83030f66 0x1bf2051c4cd0b51) (w 0x1ce436f8d630b36 0xf3408d41258dba 0x1b7c38c812507f6 0x8cc3f28314824b)) (q (w 0xacc2a8871b1682 0xfdc013872b0e52 0x1be03781b0804f 0xeec46681211529) (w 0x5040a188cc8243 0x2f605e88928283 0x50e19885a3114d 0x192458f8d6f03c1))))))) (q (q (q (q (q (q (w 0x6c61028430830b 0x6d62c28cb91131 0x2520e3c17b0089 0x58c42641f7891a) (w 0x2e8c5c6872882c7 0x2452102c7ed15d6 0xbea116c94d045a 0xfe44c2854f08d6)) (q (w 0x9407bc0f707ea 0x1ecc00180010202 0x7dc35f402591c6 0x148c3638bcf0c4e) (w 0x1bfc36980250302 0x1ecc48a809d0dee 0x963248ccb054a 0xc080802301ed))) (q (q (w 0x2872001c8e30f66 0x189c2a5854d0576 0xa9432480b3016e 0x32c00080028047) (w 0x83c37f86d10046 0x64de8ccb0f66 0xd6413d813105c1 0x1b4c0004003854a)) (q (w 0x26f401280030dee 0x8e29180988003 0x7ac5fe84471195 0x5fc20d861b0c3a) (w 0x25c407585eb0bca 0xf4c1528217045a 0x108433840258662 0x2ce23584d307e2)))) (q (q (q (w 0x2de324843b12b1 0xa9401285b10bc9 0x61435e402587a6 0x22c406580650d9a) (w 0xb2442d82a90056 0xae0bd827b0582 0x192458f8d6f12cd 0x1b40a081568197)) (q (w 0x104c3ea86df0962 0x6c429a85ed0dee 0x17cc4de84f51972 0x6c437f40f78f66) (w 0x82448f41318be6 0x159416780df00da 0x5ec13d80948283 0x159439481310282))) (q (q (w 0x2561e98cff0456 0x70408d858102dd 0x46e380872107a6 0x145c19984f70421) (w 0x134c05983f107ee 0x1bfc371811b08d6 0xbd2098c3d30f66 0x135c04981270356)) (q (w 0x274218827b09a6 0x87a049c3d30f66 0x2a40fd874f0476 0x10c468b841b0972) (w 0x1b416740a987a6 0x25401181f9016e 0xf4c67f822b0aca 0x19bc2ea80f48047))))) (q (q (q (q (w 0x1c041fd841b0eba 0x8c1e980a90236 0x25541de82a0812b 0x25604a8b9114fa) (w 0x2a64b880d11299 0x34648f8be7025d 0x193c34480310c4d 0x2ef42fc403181a2)) (q (w 0x10441f40d18b2e 0x3d62c8888a8083 0x194c08dc4d306f9 0x5061258c96825f) (w 0xc8c55e81bd056d 0x164c0c3416f8c92 0x9ec68b84cb02e6 0x2b6c142417f8862))) (q (q (w 0xeec67e8b911686 0x32c0a1827b0242 0xc8a065c64902f6 0x47a090c3130c3e) (w 0x47e0bd85bd16aa 0x30435e86e70151 0x3a6c47740a98136 0x3492060c4f701fe)) (q (w 0x1620c0c54f0c3a 0x1ac01980f9002a 0x9bc10581bf0292 0x3e603a884a80b3) (w 0x49e16081270585 0x13c14e84cb0331 0x52601b825d1126 0x994443859502e9)))) (q (q (q (w 0x7b46c4859302e6 0x224401b84d70666 0x13a0a4c8730292 0x1e5a0c3c25d02b6) (w 0x3620a4c1870292 0x6ae12e807d048e 0x4440fa80e51b7d 0x7ae12e807d048e)) (q (w 0xa40fac19d0f8d 0xa943d982c10586 0x7de4408547006e 0xdc3d9812d03e9) (w 0xe6c54c863083eb 0x7d44628b5d052a 0x151c16c81f7064e 0xbc12e88811192))) (q (q (w 0x1c0d741f58292 0x6742c4847500c6 0x130a003c0370f66 0x49a031c6cf0de2) (w 0x832079c2a501e6 0xb0c16080291b22 0xd9c66f419d854a 0x2614128819d09ee)) (q (w 0x18c38880f311da 0xb041618b0d0052 0xdc2c482a50f66 0xdc09680068053) (w 0x11dc03483f8800f 0xcc06182de80c7 0xe8c1cc86ad06aa 0x13dc0294069849e)))))) (q (q (q (q (q (w 0x14e483815b02be 0x302034c26f00d1 0x1f14060c037054a 0x30c00387b68187) (w 0xa94060890700d2 0xcc419380370b12 0x52401780290656 0xa612e81f50a8e)) (q (w 0x23043cf809101f9 0x7d42c4802910f6 0x213a014c0370292 0x1ec2034c0590122) (w 0xe7412286b101aa 0x3060ad8aed046a 0x132c0b382b50519 0x212c64c81ef0ede))) (q (q (w 0x13dc0ad80b1107a 0x20c42740c3806e 0x20c06180c08107 0x23f406b815b00d2) (w 0x1e9a060c02f0052 0x442061c7910162 0x1dbc03e819f14e2 0x20f43d884f71932)) (q (w 0xdc47e80b106e2 0xa0206ac15b01ae 0x91406a884f0d62 0x56c03480c104fa) (w 0x1a6017802911fa 0x1184056c0ad0f61 0x9bc127884f02ca 0x2b202cc03700b2)))) (q (q (q (w 0x135c41e884b08ea 0x2c941e240ad806e 0x135c02c80ad0162 0xdc01480690186) (w 0x2324058884c80b3 0x166014802f00b2 0x16441f80b11125 0x93c35840298052)) (q (w 0xd541938399073a 0x1624466819d120e 0x97412b84f50d02 0xa416c823f00b3) (w 0xa2034c02f006e 0x93c47e80370982 0x185a056c15b00d2 0x1164226827106fe))) (q (q (w 0x17740dd856919e2 0x1e44056827d0312 0x93c137806911fa 0x1ac06d80e8815b) (w 0x1a447e824f015a 0x2b40d380f8815b 0x23f401b802909ea 0xdc01489bd00d2)) (q (w 0x2b40d3884c815b 0xbc27a806911fa 0xa2034c029006e 0x2242056c06904c2) (w 0x2b4034814f016a 0x326400b87748163 0x4fc09e87b909fa 0x21cc44884e7069a))))) (q (q (q (q (w 0x2b40348029006e 0x53c0ad80d704ba 0x772056c0ad0162 0x2b6c26a874b04aa) (w 0x2be45cf815112c2 0x1ecc43987b906c2 0x1a405685ef006e 0x1ee2058c5470052)) (q (w 0xdc05680290e6e 0x1a4439888f00d2 0x40c09d40ad8162 0x1ae0df826f00d6) (w 0x1ac44ad81710255 0x2fe43cb806b111e 0x20fc43987b91992 0x23f40148681006e))) (q (q (w 0x2c63308069015a 0x1dd409f80170279 0x54c06b84e7069a 0x1cdc4ad814f029a) (w 0x1ee4664806b111e 0xdc41f88731122 0x2b447e80290d02 0x96a00bc0b100d2)) (q (w 0x94c4cc81130f56 0x22ca014c2a5035a 0x1624003879d0122 0x22d445788b710f2) (w 0x97c0244007802e 0x2992024c21701e6 0x2ac09687870122 0xa9416c87b30cba)))) (q (q (q (w 0x1e12034c0af0b12 0xc0408081eb00c6 0x197403480ab0066 0x9402480af13ba) (w 0xf4c029818f0052 0xbc00382a50f66 0xd740c040258b12 0x277425680ff0922)) (q (w 0xae427b80f111de 0x75c43d87b30f6e 0x16243ca809110fe 0xbc00380251106) (w 0x25c42878e468053 0xa42f58331033a 0x220c3ca809110fe 0x961528589004a))) (q (q (w 0x22041e989dd0f8d 0xdc0178007004a 0x1fc7238042800f 0xaf41d384fb01de) (w 0x11d409687b909e2 0x1e5c0a6888512b6 0x9740c38175009e 0x1c445888910e6)) (q (w 0x1ec2003c0170f66 0x96048879105ce 0x5dc2aa8b3f00dd 0x2cf430d85b10142) (w 0x177c6478d170bfe 0x9c1fb842109a6 0x28c23a81d712de 0x211c3d980251096))))))))) (q (q (q (q (q (q (q (q (w 0xdc00b884507a6 0x96003884f107a 0x21e43ce89970ef5 0x36413188768053) (w 0x5ac0d0823d093a 0x93c12e8935032a 0xdbc0698105002a 0x10e32086ad002e)) (q (w 0x42c3ca83170f6d 0x534014804301ca 0x1ab405d8051038a 0x97400b836f0122) (w 0x1c43c24049849e 0x33244708c9901ca 0xdc12e80d70f92 0x22b2027c017116e))) (q (q (w 0x2f6c13188cb01c6 0x135c19981ab0166 0x17bc3d987a70322 0x5c45b888307a6) (w 0x1440ad804e80a3 0xbc02480331106 0x1e72024c025006e 0x1dec0a888a30036)) (q (w 0x13dc21f895b0246 0x8400b80e50f7e 0x2140ad80288037 0x22cc00d818d0222) (w 0x6e412e801710f2 0x41400f801500f6 0x31ac177401b82da 0x27bc27586210b86)))) (q (q (q (w 0xa61e988e114c6 0x1e52027c1ff001d 0x1dcc123804f140e 0x1edc43f84f7087e) (w 0xdbc12e80e50052 0x5b4082801f002a 0xf1c02e401b8036 0x8e40c580d90af2)) (q (w 0x7c00d818d1c4e 0x4141b7807b002a 0x6e12e801702da 0x7b419380830f4d) (w 0x177c2cd80b3029a 0x11d40eb896f004e 0x220c46383d30146 0x1240dc801b116e))) (q (q (w 0xbc00380170f66 0x6e012803704ba 0x6dc0af804300cd 0x5407289350222) (w 0x84c082802900f6 0x58c464888102da 0x1c00b801b058a 0xda00dc25d005e)) (q (w 0x3c2da402585ce 0x35c27381590222 0x10e123804e804f 0xf1c01f8637019d) (w 0x264175403f8326 0x25b42ca8b411a2e 0x132c01f88870a46 0x1dd40a9872708e2))))) (q (q (q (q (w 0x222c3d987b90086 0x540b6876100f6 0x11d42f78893020a 0x1c41f888510e6) (w 0x5c00d888902ea 0x13ac14c403f8cc2 0x29c0c983c7153a 0x164c0cc81ef010a)) (q (w 0x7b426b8775110e 0xfc3cb89970306 0x41400a816d0ec2 0x21cc23a85ef1126) (w 0x5d4003883f110a 0x2ea200ac0170036 0x22444118b03029a 0x82c4498873002a))) (q (q (w 0x5d4003883f110a 0x33fc37e40078036 0x173c2b2878b0dde 0x211c41e8a1d07a6) (w 0x1ecc27a8059108a 0xbc0038037002e 0x560178007047e 0x132c266805f03b9)) (q (w 0x1d4459824f046e 0x26f40be805304ce 0x1ecc33c8a1d04b2 0x21e427a86490416) (w 0x6dc13e401b802e 0x376a01fc23505da 0xbb443b8103006a 0x9f426681b70562)))) (q (q (q (w 0x56c11a82370f6e 0xd544de817d0f2a 0x93c32487b30cf2 0x302427a810910fe) (w 0xfa00dc20b0036 0x6c01b40358416 0x220200dc015000e 0x6c162803703e6)) (q (w 0x5c01780150416 0x222c0004015800e 0x21cc00386991996 0x221400b80151112) (w 0x132c03c4001802a 0x91c01a82370b6a 0x29343ba8355111e 0x1ee46648c991382))) (q (q (w 0x21cc4de879702b6 0x5c44480070d02 0x441f888504ba 0xf3c0184001802a) (w 0x2a40a5852301a2 0x26c152842f0f66 0x554102401b8b8a 0x347437f80970036)) (q (w 0x1ecc2e284750136 0xea00dc2a5085e 0x3264070877501ca 0x1abc05a87b91992) (w 0x974442801b111e 0x222c003868110e6 0x444880171112 0x1cdc3cb4017802a)))))) (q (q (q (q (q (w 0xa8c03e8027111e 0x1ee46648c990eea 0x1c3408873110a 0x58c10580151122) (w 0x802000c001002e 0x39c47286510652 0xd8425282e103ca 0x1e00087b3054a)) (q (w 0x23b40738229024d 0x129447182030296 0x39d4152800706c2 0x1d6c3dc40078002) (w 0x1e07a8006802b 0x25c448a82210451 0x13dc1ae811d000a 0x43d988ef0572))) (q (q (w 0x2242002c2a501ea 0x12940038005017a 0x58c00a82a50002 0x1fd44584005806e) (w 0xb2431282a9077a 0x40bd895510b6 0x247c38d805a800f 0x1ecc19580af0cd2)) (q (w 0x1c6c1e083e6802f 0x26140f181a103a2 0x133400b8971024e 0x11d4096814509a6) (w 0x221c29388730392 0x222431f82a5094a 0x224c445821b0016 0x2612005c00111c6)))) (q (q (q (w 0x21cc0d98dd503aa 0x2cac1c3891f01da 0x9ec05786670252 0x16540de8057195a) (w 0x1ecc0bd8e850fc2 0x5e44580010436 0x2c26b863310e5 0x2e4718175002e)) (q (w 0x1694118841d07f1 0x1ecc389811b14b6 0x55c2ef8382802f 0x1b8c3a6801700da) (w 0x6c437f86bd0e02 0x5e4de80010f66 0x49a001c0030139 0x6e15288ed008e))) (q (q (w 0x109a005c00b0f71 0xb7424884b10826 0x1bec0e586b916da 0x13d40da8003023a) (w 0x1ecc73a89bd0cf2 0x41528aff0436 0x247c0a984688007 0x72c5b9817d141a)) (q (w 0x12b408e81d90c3a 0x7c41ae89850922 0x23bc07882b909ee 0xc6000821b0f66) (w 0x283201ac00b0f6e 0x72c0808b7300c6 0x2bc32e80eb0156 0x86c15287b30656))))) (q (q (q (q (w 0x134c06f403b8002 0x12440cb84f30862 0xec079801b033a 0xc000821b0f66) (w 0xd7c097401b8062 0x78403681570bbe 0x1b04359824d0dba 0xc1c623896102f2)) (q (w 0x2bfc3d9801b0346 0x6e0188001054a 0x5ec74283070075 0x145a01dc2a50002) (w 0x169420e80b30952 0x1b040ec8751130a 0x7b406380c90862 0x6c4a784d70666))) (q (q (w 0x86c3d980350076 0xc00082a515fe 0x1eda00dc00b0062 0xc000801b00ee) (w 0x51a00dc00b0062 0x22ba018c7b30666 0x21ec0dc8bfd01ba 0x16142c388c102c2)) (q (w 0x400580030036 0x1ecc35c80be8007 0x1400180368017 0x325c26683a88007) (w 0x8c07b80b70d3a 0x17cc32480010f66 0x13d40be883d0037 0xc41f8847006e)))) (q (q (q (w 0x337201ac0050c92 0x1bec2e983130c4a 0x1ecc01181e70eae 0x23341ad8a1d0ad6) (w 0xc4c09840238002 0xbd412a80930c4a 0x2a5c00c88cb0077 0x20fc42380050002)) (q (w 0x374422883d006e 0x212c4218035109e 0x188c18940198006 0x24c2e1813117fa) (w 0x127408586a3034a 0x6427584f715da 0x210c41e80dd108a 0x20fc42380050002))) (q (q (w 0x212c01a884f0d5a 0x20f200cc003006e 0x17c4009403f8006 0xe7c08c81fd010e) (w 0x1c06b82a7064e 0x213c356883f0f22 0x2dd401f884b006a 0x71c030876f02be)) (q (w 0x5ec13d8003108e 0x9400280010032 0x20fc00284f71932 0x1ec401f8003006e) (w 0x79c39540198006 0x134c60d83d3079a 0x28c01ac1ef0996 0x43d9883d08ea))))))) (q (q (q (q (q (q (w 0xdc27b8019108e 0x14012879101ae 0xb2002c003107e 0x32dc15f817d0482) (w 0x19244de85f309ea 0x405181210f66 0x4940eb86fc8033 0x134c26b81570dbe)) (q (w 0x43d981ef12b6 0x1ec2012c0a308ea 0x1dd2001c003000a 0xa8c00a8cc91932) (w 0xc16c86810082 0x5d444780371122 0x4fc052815c800b 0x56417f834d004e))) (q (q (w 0xc43986d50eea 0x139c06b80010bde 0xd3410c40279122 0x35c273802702b6) (w 0x52013c5ef1122 0x9c3cb88730e6e 0x400280bd006e 0xbdc00b40059122)) (q (w 0x222c03681f9030a 0x5e0008175000a 0x7e415480650ce5 0x740e08243044e) (w 0xd541b18399064e 0x198427e89c102fa 0x1e5c0ad800305fe 0x5d40d8804d0c92)))) (q (q (q (w 0xa7c3d98001000a 0x1ee444780170eea 0x1dd200bc52b10e6 0xc9c64c8355055a) (w 0x32c01584fd1382 0x5c443814310e6 0x1444582d90f66 0xc17f8175111e)) (q (w 0xdc000879702b6 0x132c111870c802f 0x13c00782730512 0x16dc08885b5001a) (w 0x1ac4320810506de 0x17bc002866102e2 0x11d40ad82ff01ae 0x7601b800310e6))) (q (q (w 0x954025817f1629 0x7841db854f110e 0x37ac6f8896d193a 0x743ba827f00da) (w 0x35c43984750242 0x222c00182d90002 0x5c01b8797000a 0x144de8174802f)) (q (w 0x21ca00ec885002e 0x221426b801d0a12 0x872002c005002e 0x70c22a84590ff2) (w 0x1a4467c8d330902 0x124c26340178bb2 0x73409c82e9042a 0x1e0c14f826b0732))))) (q (q (q (q (w 0x541578b871932 0x190c2b885271356 0x1ab427a81f3058a 0xbfc029810d16ba) (w 0xbc0018881118a 0x1a7200ec0d7000a 0x247c0ee80b70a9e 0x54c1018287082a)) (q (w 0x5f465c85f30f66 0x14324800109ea 0x1ab444187b7004f 0x21fc3b9815b021a) (w 0x432015c00310f6 0x14c3c2802d8d5a 0x32643be87810046 0x1400182d909ee))) (q (q (w 0x13d40be801a8047 0x1400182d90c92 0xf41e980108037 0x11dc03683b707ee) (w 0x1400080031bd6 0xfe01687c8807b 0x1063e28af30006 0x8c02081b50035)) (q (w 0xdc00e80050056 0x18942a783ea8057 0x70412180b70d3a 0x19240be8cb90be6) (w 0x4453800509ea 0x10c1ad87b68087 0xd542668399064e 0x220c33c84f5046e)))) (q (q (q (w 0xbfc086829f0d5a 0xdc001887b10fe 0x10e0ac852b000a 0xe6413581070535) (w 0x232c3128312808f 0x400287b3012a 0x22dc2b882ae8093 0xc9c13e82490092)) (q (w 0x2de417f810d008e 0x56404f80030066 0xec54b40338036 0x1400088e11196) (w 0xcc00b80108077 0x14ac01d81590006 0x3945cd82aa8023 0x9b4364865f0526))) (q (q (w 0xc1b782ff000a 0x18d43d080cc802f 0x1dc422881c301f6 0x5c1a4827d067a) (w 0x190417f836f0a4e 0xec00888c71166 0x56429580030036 0x103c01688b88023)) (q (w 0x460ac80030022 0x13dc3e28159007d 0xac021801109ea 0xdc0028003003a) (w 0x220436a87828023 0x76002802f0002 0x143b9843f0f6d 0x1ecc27b80348057)))))) (q (q (q (q (q (w 0x42b0800305b2 0x1b543b3802d800a 0x35c4d0801d0056 0x7600085ef0372) (w 0x389c039841f0335 0x56400081110112 0x5fc0b982748057 0xf1c6db83dd0916)) (q (w 0x40c25884ad0042 0x73c01580e51bb6 0x6e406b80030a8e 0x1401788810002) (w 0x376c081804e8043 0x5c1a483910ee2 0xdc01088790a4e 0x5c4358836f02b2))) (q (q (w 0xc002802f05fe 0x44408121021e 0x17bc01b8005005e 0xe4429380168043) (w 0x5402782c509ee 0x44407286830052 0x1ac4109810500aa 0xc16c82ff02e2)) (q (w 0x35c0028037005e 0x1254155401782b2 0x13c00785270512 0xa400f87bf001a) (w 0x6a407280fb0206 0x1f2417f8aed020a 0xb400c802509d6 0x27c0108475002e)))) (q (q (q (w 0x442f781b9003a 0xdc00182d90a56 0x220a006c0d7000a 0x4343568773004e) (w 0xbc440887f02b6 0x220a007c003000a 0x43435688770196 0x21fc440800f15e6)) (q (w 0xbc00182d90f66 0x3e000800502c2 0x26ec26e8c810731 0xee43ea808d064e) (w 0x37ac036800716ba 0x321417f8053021a 0x1ecc46287831156 0x400281610006))) (q (q (w 0x8c00d80408023 0x584017800f0022 0x19e2007c001000a 0x21dc441811f15ae) (w 0xbfc0b8829f0d5a 0xc000887f1102 0x460ac8005005e 0xa5c09f85e30025)) (q (w 0x8941854013810e 0xe6400a829b03ce 0x13d40f983271a62 0x22ac5ae829f000e) (w 0xbc00082d9118a 0x5c40088159000a 0x5e00182ff001e 0xe6403080130535))))) (q (q (q (q (w 0x1c13d8327008a 0xa7c35688ad02f6 0x4002816101ae 0xbfc0b88159013e) (w 0x68401c40138006 0xa3c14981db003b 0x1c1938b1104e6 0x4c45488c702f6)) (q (w 0x4417f80170036 0xbc001800f02b2 0x140068161006e 0x134c508400f8002) (w 0x32b441d8b2b015e 0x5ec55e81bd00ae 0xbc44088771312 0x17bc000800502c2))) (q (q (w 0x1e0c68788aa8023 0x782009c001150a 0x37c4036859b03d2 0xb643bc8a891786) (w 0x142f781610006 0xc9c0e940178002 0x4c00b8abd12da 0x1400182ff00a6)) (q (w 0xdc23a85ef0002 0xa4c00e89668027 0xc9c5888273051e 0xbfc0b880070d62) (w 0x1400080031156 0x13cc3f5401782b2 0x9ec29881df0c42 0x5bc2ca81bd111a)))) (q (q (q (w 0x1400087b302f6 0xb43de401d88ea 0x11d40098017003a 0x58400785ef0022) (w 0xbc00080d7001a 0x1e54006c005006e 0x6c01e87a6801f 0x1e7c00086d50f46)) (q (w 0x1e9c35682068023 0xc3d1801b053e 0x5f424740138f3e 0x19e427a828b0032) (w 0x4843d985f30c92 0x5e00080050146 0x22c07d831b0f39 0xb40f780c500f6))) (q (q (w 0x400187b309ee 0x5c3d38475000a 0x3c00887650026 0x3401b814f0f3e) (w 0xa0a008c00d0f0e 0xc9c3d1801b16fe 0x443cd8007003a 0x1e7c17f800f00a6)) (q (w 0xc01b800d029e 0x2e40024007800a 0x1dec11d822e801b 0x297c275832f0a2e) (w 0x1ab41b782690d42 0x50444186470c82 0x7b44de894b023e 0x21fc006833309ae)))))))) (q (q (q (q (w 0x1400380010006 0x45c0408136801f 0x1b6c365851309ee 0x19041b7870d026a) (w 0x192c13b8b1d0802 0x166c44186470c36 0x4545ed80c9018e 0xc458681690862)) (q (w 0x23c0f689bd1296 0x3c006833309ae 0xbc00080030f66 0x360028037000e) (w 0xf4c09881a50aa9 0x9dc70d800a801f 0xc40b4859b0c8a 0x13dc00a400b88ea))) (q (q (w 0x4e01b80050023 0x1ecc0a881e716a1 0x14000800305b2 0x9a200bc1f3002a) (w 0x5c46288c916ba 0xbc009852f0f06 0x340028037000e 0x4e07a800305fe)) (q (w 0x1c4ad81510029 0x440068013006e 0x4c2008c037000a 0xdbc3bd849d034a) (w 0x1de43c28c130d5a 0x344cb89bd0006 0xccc2de802f161a 0x7b42c984310282)))) (q (q (q (w 0xdc26b85f702e6 0x1400380010022 0x400780048027 0x22b460988b6801f) (w 0x543568268802b 0x164c4de80030026 0x3c2fb817303da 0x504218894b0c36)) (q (w 0xccc58684d70b7a 0x140178001000e 0x4e01b800d0022 0xf1c1488133083d) (w 0x149c0af836f0a86 0x22cc4548781118e 0xc17f800f0026 0x2c340068997137a))) (q (q (w 0x50419985bd005e 0x164c04780c50862 0x5cc4a5861b03da 0x4401b84d70bee) (w 0x2c00280070002 0x7b458680c9018e 0x4419984d7011e 0xbc0008037001a)) (w 0x48007000a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h44 h52 h58 h59 h64 h76 h79 h96 h106 h108 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u107 := (R u108 (R u106 (R u76 Z2253 76) 106) 108)
  have u112 := (R u108 (R u106 (R u76 Z2262 76) 106) 108)
  have u100 := (R u108 (R u106 (R u76 Z2264 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2265 76) 106) 108)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2507515 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4016,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1044 21),(R u37 (R Z1888 u5 5) 37),Z2886⟩,⟨⟨(R Z270 u5 5),(R Z4112 u100 100),(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1203 u32 32),Z2047,Z3211⟩,⟨(R u108 (R u76 Z598 76) 108),(R u76 Z1428 76),Z2395,Z3525⟩,⟨Z901,(R u96 Z1637 96),Z2700,Z3914⟩⟩,⟨⟨⟨Z35,Z4036,Z35,Z35⟩,(R u85 Z1073 85),(R u37 Z1911 37),(R u57 Z2926 57)⟩,⟨⟨Z370,(R Z4140 u112 112),Z370,Z370⟩,Z1231,(R (R u106 Z2168 106) u122 122),Z3260⟩,⟨Z671,(R u85 Z1490 85),Z2488,Z3641⟩,⟨Z936,(R u96 Z1657 96),Z2770,Z3956⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4056 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1109 85),(R u37 Z1969 37),(R u121 Z3038 121)⟩,⟨⟨(R u65 Z449 65),Z4160,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2310 101),Z3327⟩,⟨Z730,Z1533,(R Z2591 u122 122),Z3752⟩,⟨Z972,(R Z1737 u42 42),Z2804,(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z141,Z4090,Z141,Z141⟩,(R u85 Z1158 85),Z2011,Z3158⟩,⟨(R u106 Z504 106),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u106 Z2362 106),Z3471⟩,⟨Z830,Z1572,Z2630,Z3866⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1791,Z2841,(R Z3997 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4021,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1052 21),(R u101 Z1892 101),Z2898⟩,⟨⟨Z288,(R Z4126 u107 107),Z288,Z288⟩,(R u96 Z1216 96),(R u57 Z2076 57),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u108 (R u76 Z607 76) 108),(R u96 (R u76 Z1437 76) 96),Z2402,Z3601⟩,⟨Z920,(R u96 Z1642 96),(R u37 (R u21 Z2720 21) 37),Z3941⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4041 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1078 21),(R u101 Z1934 101),(R u121 Z2935 121)⟩,⟨⟨Z401,Z4144,Z401,Z401⟩,(R u57 Z1245 57),Z2188,Z3292⟩,⟨Z683,Z1506,Z2537,Z3663⟩,⟨Z945,(R u37 (R u1 Z1672 1) 37),Z2778,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4060,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1129,(R u37 Z1974 37),(R u57 Z3106 57)⟩,⟨⟨Z476,Z4167,Z476,Z476⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2325,Z3372⟩,⟨Z743,(R u96 Z1540 96),Z2606,Z3773⟩,⟨Z983,(R Z1761 u100 100),Z2813,(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z154,Z4096,Z154,Z154⟩,(R u85 Z1168 85),Z2020,Z3178⟩,⟨Z525,Z1378,(R Z2379 u112 112),Z3491⟩,⟨(R u21 (R u1 Z849 1) 21),(R u96 Z1580 96),Z2643,Z3899⟩,⟨Z1019,(R (R Z1815 u100 100) u107 107),Z2852,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4026,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1060 85),(R u101 Z1898 101),Z2907⟩,⟨⟨(R Z298 u69 69),(R Z4131 u107 107),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1221,(R u121 (R u106 Z2096 106) 121),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u76 Z612 76),(R u21 Z1458 21),Z2439,Z3609⟩,⟨Z924,(R u96 Z1647 96),(R u101 (R u85 Z2746 85) 101),Z3945⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4045,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1085 21),(R u101 Z1938 101),(R u121 Z2939 121)⟩,⟨⟨Z406,Z4149,Z406,Z406⟩,(R u121 Z1268 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3311 u112 112) u124 124)⟩,⟨Z687,Z1518,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3670⟩,⟨Z957,(R u101 (R u65 Z1698 65) 101),Z2793,(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4079 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1140 21),(R u101 Z1987 101),(R u57 Z3118 57)⟩,⟨(R u106 Z495 106),(R Z1337 u122 122),Z2339,Z3417⟩,⟨Z781,Z1545,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3817⟩,⟨Z990,Z1772,Z2824,Z3984⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4102,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1180,Z2026,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z531,Z1390,Z2386,Z3501⟩,⟨(R u85 (R u65 Z875 65) 85),(R u96 Z1588 96),Z2674,Z3905⟩,⟨Z1033,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2862,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4030,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1065 85),(R u37 Z1906 37),Z2911⟩,⟨⟨Z345,(R Z4135 u112 112),Z345,Z345⟩,(R u96 Z1225 96),(R u106 Z2152 106),Z3252⟩,⟨(R (R Z665 u69 69) u79 79),(R u85 Z1481 85),(R (R Z2457 u44 44) u176 176),Z3633⟩,⟨Z929,(R u96 Z1653 96),Z2766,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4051,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1105 85),Z1958,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z420 1),Z4154,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1288,(R u37 Z2284 37),Z3321⟩,⟨Z718,(R Z1524 u32 32),Z2580,Z3703⟩,⟨Z968,Z1724,Z2797,(R (R Z3971 u79 79) u107 107)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4085 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1144 21),(R u101 Z1997 101),(R u121 Z3138 121)⟩,⟨(R u76 Z499 76),Z1341,Z2349,Z3446⟩,⟨(R u76 Z814 76),Z1566,Z2621,Z3823⟩,⟨(R (R Z1010 u28 28) u148 148),Z1782,Z2837,Z3991⟩⟩,⟨⟨⟨Z179,(R Z4107 u100 100),Z179,Z179⟩,Z1192,Z2030,(R Z3206 u122 122)⟩,⟨(R u76 Z541 76),(R u96 Z1421 96),Z2390,Z3519⟩,⟨Z897,(R u96 Z1633 96),(R (R Z2694 u100 100) u124 124),Z3910⟩,⟨Z1038,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4017,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1045 21),(R u101 Z1889 101),Z2887⟩,⟨⟨Z284,(R Z4113 u100 100),Z284,Z284⟩,(R Z1206 u32 32),(R (R Z2058 u100 100) u112 112),Z3225⟩,⟨(R u108 (R u76 Z600 76) 108),(R u96 Z1431 96),Z2399,Z3545⟩,⟨Z903,(R u96 Z1639 96),(R u37 (R u21 Z2710 21) 37),Z3916⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4037,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1913 37),(R u57 Z2927 57)⟩,⟨⟨Z371,Z4141,Z371,Z371⟩,Z1235,Z2181,Z3261⟩,⟨Z672,(R u85 Z1493 85),(R u57 Z2490 57),Z3644⟩,⟨Z941,(R u96 Z1658 96),Z2771,Z3957⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4057,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1111 85),(R u37 Z1970 37),(R u121 Z3040 121)⟩,⟨⟨Z455,Z4161,Z455,Z455⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3328⟩,⟨Z731,(R u96 Z1537 96),(R Z2592 u122 122),Z3756⟩,⟨Z980,(R u106 Z1755 106),Z2806,(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z148,Z4092,Z148,Z148⟩,(R u85 Z1159 85),Z2016,Z3166⟩,⟨(R u106 Z505 106),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u106 Z2372 106),Z3473⟩,⟨(R u21 (R u1 Z836 1) 21),Z1573,Z2639,Z3868⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1810,Z2842,(R Z3998 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4022 u100 100),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1053 21),(R u101 Z1894 101),Z2900⟩,⟨⟨Z290,(R Z4127 u107 107),Z290,Z290⟩,(R u96 Z1217 96),(R u57 Z2080 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u108 (R u76 Z609 76) 108),Z1447,Z2406,Z3602⟩,⟨Z921,(R u96 Z1643 96),(R u101 (R u85 Z2736 85) 101),Z3942⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4042,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1080 21),(R u101 Z1935 101),(R u121 Z2936 121)⟩,⟨⟨Z403,Z4146,Z403,Z403⟩,(R u57 Z1248 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u96 Z3294 96)⟩,⟨Z684,Z1507,Z2541,Z3665⟩,⟨Z946,(R u37 (R u1 Z1677 1) 37),Z2790,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4061,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1130 21),(R Z1983 u167 167),(R u57 Z3111 57)⟩,⟨(R (R Z481 u12 12) u42 42),Z1319,Z2329,Z3380⟩,⟨(R Z746 u143 143),(R u96 Z1541 96),Z2607,Z3774⟩,⟨Z985,Z1765,Z2814,Z3981⟩⟩,⟨⟨⟨Z157,Z4099,Z157,Z157⟩,(R u85 Z1169 85),Z2022,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z528,Z1384,Z2382,Z3493⟩,⟨(R u85 (R u65 Z862 65) 85),(R u96 Z1583 96),Z2644,Z3900⟩,⟨Z1022,Z1819,Z2855,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4027,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1061 85),(R u101 Z1901 101),Z2908⟩,⟨⟨Z300,(R Z4132 u107 107),Z300,Z300⟩,(R u96 Z1222 96),(R u121 (R u106 Z2100 106) 121),Z3245⟩,⟨Z618,(R u21 Z1462 21),Z2444,Z3610⟩,⟨Z925,(R u96 Z1648 96),Z2753,Z3948⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4046,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1086 21),(R u101 Z1939 101),(R u121 Z2940 121)⟩,⟨⟨(R u1 Z408 1),Z4150,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1271 121),Z2276,Z3317⟩,⟨Z690,Z1519,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3689⟩,⟨Z959,(R u101 (R u65 Z1703 65) 101),Z2794,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4080 u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1141 21),(R u101 Z1988 101),(R u57 Z3124 57)⟩,⟨(R u76 Z496 76),(R Z1338 u122 122),Z2343,Z3424⟩,⟨Z786,Z1551,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3818⟩,⟨Z992,Z1773,Z2829,Z3985⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4104 u100 100) u107 107),(R u76 Z172 76),(R u76 Z172 76)⟩,Z1182,Z2027,Z3193⟩,⟨Z532,Z1391,Z2387,Z3505⟩,⟨Z883,Z1592,Z2677,(R Z3906 u100 100)⟩,⟨Z1034,(R (R Z1840 u44 44) u164 164),Z2863,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4032,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1066 85),(R u37 Z1907 37),(R u57 Z2923 57)⟩,⟨⟨(R (R Z348 u69 69) u79 79),(R Z4136 u112 112),(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R u96 Z1226 96),(R u108 (R u106 Z2154 106) 108),Z3257⟩,⟨(R (R Z666 u69 69) u79 79),(R u85 Z1482 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3635⟩,⟨Z930,(R u96 Z1654 96),Z2767,Z3953⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4052,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1106 85),(R u37 Z1959 37),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z421 1),Z4155,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1293,(R u37 Z2287 37),Z3322⟩,⟨Z719,(R u96 Z1527 96),Z2586,Z3742⟩,⟨Z969,Z1725,Z2798,(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4086 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1154 u151 151),(R u101 Z1998 101),(R u121 Z3143 121)⟩,⟨(R u106 (R u76 Z500 76) 106),Z1353,(R Z2351 u42 42),Z3449⟩,⟨(R u96 (R u76 Z815 76) 96),Z1569,Z2626,Z3824⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1783,Z2838,Z3992⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4108 u100 100),(R u76 Z181 76),(R u76 Z181 76)⟩,Z1194,Z2031,(R Z3207 u122 122)⟩,⟨(R u76 Z546 76),(R u76 Z1423 76),Z2391,Z3521⟩,⟨Z898,(R u96 Z1634 96),(R (R Z2697 u100 100) u124 124),Z3911⟩,⟨Z1039,(R u37 Z1873 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4018,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1046 21),(R u101 Z1890 101),Z2889⟩,⟨⟨Z285,(R (R Z4124 u107 107) u112 112),Z285,Z285⟩,(R u96 Z1213 96),(R (R Z2059 u100 100) u112 112),Z3227⟩,⟨(R u108 (R u76 Z601 76) 108),(R u96 (R u76 Z1432 76) 96),Z2400,Z3548⟩,⟨Z906,(R u96 Z1640 96),(R u37 (R u21 Z2716 21) 37),Z3917⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4038 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1076,(R u37 Z1915 37),(R u57 Z2928 57)⟩,⟨⟨Z391,Z4142,Z391,Z391⟩,(R u57 Z1239 57),Z2183,Z3262⟩,⟨Z674,Z1496,Z2511,Z3645⟩,⟨Z943,Z1659,Z2776,Z3959⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4058,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1112 85),(R u37 Z1971 37),(R (R Z3050 u107 107) u124 124)⟩,⟨⟨Z459,Z4163,Z459,Z459⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3351⟩,⟨Z734,(R u96 Z1538 96),(R Z2593 u122 122),Z3767⟩,⟨Z981,(R u106 Z1756 106),Z2811,(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z151,Z4093,Z151,Z151⟩,(R u85 Z1166 85),Z2017,Z3167⟩,⟨Z512,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u106 Z2373 106),Z3475⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1574 u32 32),Z2641,Z3896⟩,⟨Z1016,(R (R Z1812 u100 100) u107 107),Z2849,(R Z3999 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4024 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1057 21),(R u101 Z1895 101),Z2902⟩,⟨⟨(R Z296 u69 69),(R Z4128 u107 107),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 Z1219 96),(R u57 Z2083 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u108 (R u76 Z610 76) 108),(R u21 Z1449 21),(R (R (R Z2430 u79 79) u107 107) u112 112),Z3606⟩,⟨Z922,(R u96 Z1645 96),(R u101 (R u85 Z2742 85) 101),Z3943⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4043,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1081 21),(R u101 Z1936 101),(R u121 Z2937 121)⟩,⟨⟨Z404,Z4147,Z404,Z404⟩,(R u57 Z1251 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u96 Z3299 96)⟩,⟨Z685,Z1510,Z2560,Z3666⟩,⟨Z954,(R u37 (R u1 Z1678 1) 37),Z2791,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4063,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1131 21),(R u101 Z1985 101),(R u57 Z3112 57)⟩,⟨(R u76 Z488 76),Z1322,Z2332,Z3412⟩,⟨Z777,(R u96 Z1542 96),Z2610,Z3810⟩,⟨Z988,Z1770,Z2815,Z3982⟩⟩,⟨⟨⟨Z160,Z4100,Z160,Z160⟩,(R u85 Z1170 85),Z2023,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z529,Z1388,Z2383,Z3495⟩,⟨(R u85 (R u65 Z868 65) 85),(R u96 Z1584 96),Z2645,Z3901⟩,⟨Z1028,Z1825,Z2856,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4028,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1062 85),(R u101 (R Z1904 u69 69) 101),Z2909⟩,⟨⟨Z332,(R Z4133 u112 112),Z332,Z332⟩,(R u96 Z1223 96),(R u108 (R u106 Z2144 106) 108),Z3246⟩,⟨Z621,(R Z1470 u157 157),Z2450,Z3613⟩,⟨Z927,(R u96 Z1650 96),Z2764,(R Z3949 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4048,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1103 85),(R u101 Z1940 101),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z414 1),Z4152,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 Z1274 121),(R u37 Z2278 37),Z3318⟩,⟨(R Z692 u142 142),Z1520,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3694⟩,⟨Z962,(R u101 (R u65 Z1704 65) 101),Z2795,(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4083 u107 107),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1142 21),(R u101 Z1995 101),(R u121 Z3132 121)⟩,⟨(R u76 Z497 76),(R Z1339 u122 122),Z2344,Z3427⟩,⟨Z792,Z1553,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3820⟩,⟨Z995,Z1774,Z2830,Z3986⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4105 u100 100) u112 112),(R u76 Z175 76),(R u76 Z175 76)⟩,Z1188,Z2028,Z3204⟩,⟨(R Z533 u12 12),Z1392,Z2388,Z3506⟩,⟨Z894,Z1597,Z2680,(R Z3908 u107 107)⟩,⟨Z1036,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2869,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4033,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1068 85),(R u37 Z1908 37),(R u57 Z2924 57)⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z4137 u112 112),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1227,(R u108 (R u106 Z2156 106) 108),Z3258⟩,⟨(R (R Z668 u69 69) u79 79),(R u85 Z1487 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3637⟩,⟨Z932,(R u96 Z1655 96),Z2768,Z3954⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4053 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1107 85),(R u37 Z1960 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z434 65),Z4158,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1294,(R Z2299 u173 173),Z3323⟩,⟨Z720,(R u96 Z1529 96),(R Z2588 u122 122),Z3746⟩,⟨Z970,Z1728,Z2802,(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4087,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1156 85),(R u101 Z1999 101),(R u121 Z3144 121)⟩,⟨(R u106 (R u76 Z501 76) 106),Z1358,(R Z2354 u42 42),Z3469⟩,⟨(R u96 Z817 96),Z1570,Z2627,Z3825⟩,⟨(R (R Z1012 u52 52) u148 148),Z1785,Z2839,(R Z3993 u100 100)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4109 u100 100),(R u76 Z184 76),(R u76 Z184 76)⟩,Z1195,Z2034,(R Z3209 u122 122)⟩,⟨(R (R Z564 u79 79) u107 107),(R u96 Z1425 96),Z2392,Z3522⟩,⟨Z899,(R u96 Z1635 96),(R (R Z2698 u100 100) u124 124),Z3912⟩,⟨Z1040,(R u37 Z1879 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4020,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1049 21),(R u101 Z1891 101),Z2896⟩,⟨⟨Z287,(R Z4125 u107 107),Z287,Z287⟩,Z1215,Z2064,Z3231⟩,⟨(R u108 (R u76 Z604 76) 108),(R u76 Z1434 76),Z2401,Z3598⟩,⟨Z908,(R u96 Z1641 96),(R u37 (R u21 Z2719 21) 37),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4040 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1077 21),(R Z1931 u166 166),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z400,Z4143,Z400,Z400⟩,(R u57 Z1242 57),Z2185,Z3263⟩,⟨Z678,Z1500,(R u121 Z2516 121),Z3661⟩,⟨Z944,(R u37 (R u1 Z1666 1) 37),Z2777,Z3960⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4059,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1128,(R u37 Z1972 37),Z3105⟩,⟨⟨Z465,Z4164,Z465,Z465⟩,(R (R Z1313 u58 58) u154 154),(R u101 Z2322 101),Z3352⟩,⟨Z736,(R u96 Z1539 96),Z2594,Z3769⟩,⟨Z982,(R u106 Z1758 106),Z2812,(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z153,Z4094,Z153,Z153⟩,(R u85 Z1167 85),Z2019,Z3168⟩,⟨Z524,Z1375,(R u106 Z2374 106),Z3488⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1577 u32 32),Z2642,(R Z3897 u79 79)⟩,⟨Z1017,(R (R Z1813 u100 100) u107 107),Z2850,(R Z4000 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4025 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1896 101),Z2903⟩,⟨⟨(R Z297 u69 69),(R Z4129 u107 107),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1220,(R Z2086 u42 42),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u108 (R u76 Z611 76) 108),(R u21 Z1452 21),Z2437,Z3608⟩,⟨Z923,(R u96 Z1646 96),(R u101 (R u85 Z2745 85) 101),Z3944⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4044,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u21 Z1083 21),(R u101 Z1937 101),(R u121 Z2938 121)⟩,⟨⟨Z405,Z4148,Z405,Z405⟩,(R u121 Z1265 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u96 Z3305 96)⟩,⟨Z686,Z1517,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3668⟩,⟨Z956,(R u101 (R u65 Z1692 65) 101),Z2792,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4064,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1133 21),(R u101 Z1986 101),(R u57 Z3117 57)⟩,⟨(R u106 (R u76 Z489 76) 106),(R Z1336 u122 122),Z2333,Z3415⟩,⟨Z779,Z1544,Z2613,Z3816⟩,⟨Z989,Z1771,Z2823,Z3983⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4101,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1171 85),Z2025,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z530,Z1389,Z2385,Z3500⟩,⟨(R u85 (R u65 Z873 65) 85),(R u96 Z1586 96),Z2646,Z3902⟩,⟨Z1031,Z1831,Z2859,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4029,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1064 85),Z1905,Z2910⟩,⟨⟨Z336,(R Z4134 u112 112),Z336,Z336⟩,Z1224,(R u108 (R u106 Z2147 106) 108),Z3247⟩,⟨(R Z644 u5 5),(R u85 Z1478 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3632⟩,⟨Z928,(R u96 Z1652 96),Z2765,(R Z3951 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4049,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1104 85),(R u101 Z1941 101),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z415 1),Z4153,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u121 Z1277 121),(R u37 Z2281 37),Z3319⟩,⟨(R Z695 u142 142),(R Z1521 u32 32),Z2579,Z3697⟩,⟨Z967,Z1712,Z2796,(R (R Z3969 u79 79) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4084 u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1143 21),(R u101 Z1996 101),(R u121 Z3137 121)⟩,⟨(R u106 (R u76 Z498 76) 106),(R Z1340 u122 122),Z2345,Z3430⟩,⟨(R (R Z798 u12 12) u32 32),Z1565,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3821⟩,⟨Z1001,Z1775,Z2832,Z3990⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4106 u100 100),(R u76 Z178 76),(R u76 Z178 76)⟩,Z1189,Z2029,(R Z3205 u122 122)⟩,⟨(R Z534 u12 12),Z1393,Z2389,Z3517⟩,⟨Z896,(R Z1605 u79 79),Z2686,(R Z3909 u112 112)⟩,⟨Z1037,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2875,Z4009⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4034,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1069 85),(R u37 Z1910 37),(R u57 Z2925 57)⟩,⟨⟨Z353,(R Z4139 u112 112),Z353,Z353⟩,(R u96 Z1228 96),(R u106 Z2161 106),Z3259⟩,⟨(R (R Z670 u69 69) u79 79),(R u85 Z1488 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3639⟩,⟨Z934,(R u96 Z1656 96),Z2769,Z3955⟩⟩,⟨⟨⟨Z87,(R Z4055 u107 107),Z87,Z87⟩,(R u85 Z1108 85),(R u37 Z1961 37),(R u121 Z3036 121)⟩,⟨⟨(R u65 Z443 65),Z4159,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1305,(R u101 Z2304 101),Z3325⟩,⟨Z723,(R u96 Z1530 96),(R Z2589 u122 122),Z3749⟩,⟨Z971,(R Z1734 u42 42),Z2803,(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z139,Z4088,Z139,Z139⟩,(R u85 Z1157 85),(R u101 Z2000 101),Z3155⟩,⟨(R u106 Z503 106),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u106 Z2361 106),Z3470⟩,⟨(R u96 (R u76 Z820 76) 96),Z1571,Z2629,Z3854⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1788,Z2840,(R Z3994 u100 100)⟩⟩,⟨⟨⟨Z264,(R Z4110 u100 100),Z264,Z264⟩,Z1201,Z2035,(R Z3210 u122 122)⟩,⟨(R u76 Z596 76),(R u96 (R u76 Z1426 76) 96),Z2394,Z3524⟩,⟨Z900,(R u96 Z1636 96),(R (R Z2699 u100 100) u124 124),Z3913⟩,⟨Z1041,(R u37 Z1885 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4015⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
