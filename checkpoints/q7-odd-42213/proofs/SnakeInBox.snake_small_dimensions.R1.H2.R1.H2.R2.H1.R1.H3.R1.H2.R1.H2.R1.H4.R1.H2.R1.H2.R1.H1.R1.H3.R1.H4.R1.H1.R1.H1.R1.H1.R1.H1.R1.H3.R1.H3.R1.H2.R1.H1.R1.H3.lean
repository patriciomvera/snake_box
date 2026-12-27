import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2749552 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772319828) (lf 57349) (lf 57349)) (lf 11611185293) (lf 186923151433796) (lf 3506473)) (node (lf 112710479126669) (lf 4094124083) (lf 122610245099679) (lf 3178845)) (node (lf 18790662152) (lf 1630403) (lf 1958123) (lf 125353990062096)) (node (lf 123705863938193) (lf 1794253) (lf 16980476092) (lf 138550545711156))) (node (node (node (lf 9592613182895642705925) (lf 136354475212896) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 16040583343) (lf 123709622509781) (lf 3424565)) (node (lf 927837191354310790) (lf 95509714830349899919622172) (lf 6913040483) (lf 3506533)) (node (lf 120409073868947) (lf 117111478853765) (lf 13503516619794991923246) (lf 125354795368476)) (node (lf 88255274414894044026257412) (lf 1062963875027648652) (lf 3187075) (lf 12885450816))) (node (node (node (lf 79187223900077411688054791) (lf 16912449643) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 12953460881) (lf 6376087579) (lf 3547567)) (node (lf 117108525670547) (lf 69823350956063) (lf 131407143297191) (lf 3506547)) (node (lf 52231030431771) (lf 118211393167559) (lf 1007667) (lf 126454441230366)) (node (lf 126455515504774) (lf 16040714383) (lf 3457287) (lf 14228676692))) (node (node (lf 4899086345) (lf 1396146124410372118) (lf 53332690034775) (lf 3342667)) (node (lf 47830836371475) (lf 4362575905) (lf 15638257893) (lf 3383707)) (node (lf 4362346527) (lf 12101532530700077023240) (lf 2039929) (lf 16643981347)) (node (lf 876603) (lf 123709085556881) (lf 3293467) (lf 1597566)))) (node (node (node (node (lf 1204357) (lf 123159664394326) (lf 1204357) (lf 1204357)) (lf 3288719399) (lf 52232641372183) (lf 3244331)) (node (lf 17043571204103) (lf 12819325083) (lf 1843297) (lf 3162463)) (node (lf 32437673631771) (lf 55531042054213) (lf 13429720636300764741676) (lf 136349106503696)) (node (lf 303139) (lf 1053962173398220994) (lf 8523849849) (lf 13087719478))) (node (node (node (lf 13221568645) (lf 15301697636) (lf 13221568645) (lf 13221568645)) (lf 4362477615) (lf 136903762043081) (lf 3359031)) (node (lf 82209907356971112272592904) (lf 139100906021021) (lf 55531981545509) (lf 3457383)) (node (lf 51131384602653) (lf 8412670172895966150788) (lf 16040714415) (lf 138548935098396)) (node (lf 125356406513796) (lf 7449747535) (lf 3260675) (lf 117660629778496))) (node (node (node (lf 13355786375) (lf 138555109113976) (lf 13355786375) (lf 13355786375)) (lf 3959873587) (lf 53332555817045) (lf 3211591)) (node (lf 954862087519248530) (lf 69823216672799) (lf 127558852591782) (lf 3408249)) (node (lf 86441664369572064459407374) (lf 118210990497927) (lf 1666398938913718322) (lf 138549069316126)) (node (lf 7046750217) (lf 53331750395977) (lf 3457297) (lf 15033983072))) (node (node (lf 79174032212100) (lf 12282290327) (lf 69825498701855) (lf 3293521)) (node (lf 47832446984199) (lf 12953575601) (lf 15638257865) (lf 3244417)) (node (lf 6509830173) (lf 7969930299079227113608) (lf 8523849851) (lf 105565196386356)) (node (lf 1532079) (lf 15101206673) (lf 3359007) (lf 125357748158536)))) (node (node (node (node (lf 1597587) (lf 15772336214) (lf 1597587) (lf 1597587)) (lf 3154436111) (lf 1540282755446259734) (lf 3408175)) (node (lf 43433863536647) (lf 68723570860085) (lf 123710025113761) (lf 3408225)) (node (lf 10404369013426501148690) (lf 55531042021381) (lf 15906676909) (lf 10469269532)) (node (lf 1351717) (lf 7315529805) (lf 8523817025) (lf 123157516910646))) (node (node (node (lf 13221798021) (lf 15301853284) (lf 13221798021) (lf 13221798021)) (lf 4362477585) (lf 136904298930377) (lf 3522871)) (node (lf 7674638256168252850316) (lf 139101174472877) (lf 13134568224772871192612) (lf 3309933)) (node (lf 846764701413228692) (lf 56630687899719) (lf 15906709713) (lf 105563719991326)) (node (lf 3691307015) (lf 14966989007) (lf 3416479) (lf 12885778496))) (node (node (lf 13355901063) (lf 1482805) (lf 68725987057749) (lf 3457353)) (node (lf 3691175955) (lf 106115691405495) (lf 7047274597) (lf 3539321)) (node (lf 122606218076311) (lf 7896134315035445444742) (lf 2039989) (lf 12885426211)) (node (lf 1333091880531165192) (lf 12396644407632502292496) (lf 3375385) (lf 15436636262))) (node (node (lf 15944059559941) (lf 16711688375) (lf 69825364418591) (lf 3473749)) (node (lf 100615985488007) (lf 106115557105825) (lf 16712016073) (lf 100065222246416)) (node (lf 87046201075363972919820304) (lf 8560262142083443753096) (lf 2072701) (lf 116560312827956)) (node (lf 4094042157) (lf 6107619411) (lf 3244321) (lf 136352864600136)))) (node (node (node (node (lf 2483101701) (lf 125359358771296) (lf 2483101701) (lf 2483101701)) (lf 11879702695) (lf 999917878962077846) (lf 3277107)) (node (lf 113810124972175) (lf 33538661785629) (lf 123709958062240) (lf 3342691)) (node (lf 120407060603027) (lf 117111747322053) (lf 9298226494919463764140) (lf 109961632350236)) (node (lf 6778429477) (lf 14027432133) (lf 8389402689) (lf 15772074038))) (node (node (node (lf 4764803079) (lf 138553901154406) (lf 4764803079) (lf 4764803079)) (lf 11879702673) (lf 1794139) (lf 3277119)) (node (lf 10109185075051814371347) (lf 9298010295745849426076) (lf 13208364209916567371814) (lf 3342703)) (node (lf 52229017165847) (lf 47834057990151) (lf 130857454665904) (lf 116558836432926)) (node (lf 88859811120685952352403462) (lf 16040714439) (lf 3522821) (lf 12885934144))) (node (node (lf 4899020807) (lf 169328817643556) (lf 51132995575837) (lf 3195211)) (node (lf 5838725143) (lf 106115691307167) (lf 66527500738633) (lf 3416479)) (node (lf 1318945) (lf 44535120453701) (lf 1876181) (lf 15033172003)) (node (lf 1333122667527831560) (lf 123709085573265) (lf 3490073) (lf 16644595832))) (node (node (lf 9887797121271134814221) (lf 16644571318) (lf 123710025195679) (lf 3408215)) (node (lf 963857191810515078) (lf 581699) (lf 909419) (lf 109960827043856)) (node (lf 106113677910161) (lf 876635) (lf 8389501021) (lf 126455917625396)) (node (lf 7315234829) (lf 1531274456545771588) (lf 3309863) (lf 123159530176596))))) (node (node (node (node (node (lf 548869) (lf 136353669906516) (lf 548869) (lf 548869)) (lf 15906218149) (lf 14295802005) (lf 3522857)) (node (lf 112710479093893) (lf 4228341811) (lf 1008928926708973774) (lf 3277149)) (node (lf 153933775552520) (lf 1613893) (lf 1941613) (lf 126453501706256)) (node (lf 123708011454621) (lf 1695939) (lf 8523735103) (lf 12080627764))) (node (node (node (lf 9463472261) (lf 138553498501216) (lf 9463472261) (lf 9463472261)) (lf 16040452239) (lf 119311441764553) (lf 3473717)) (node (lf 1187857) (lf 106115557187741) (lf 106993846205060452603936802) (lf 3539301)) (node (lf 837756402579759250) (lf 125908377247941) (lf 13503584176538449985582) (lf 126454307012636)) (node (lf 125905692565637) (lf 1695823) (lf 3195139) (lf 13087801408))) (node (node (node (lf 9597689991) (lf 16913358972) (lf 9597689991) (lf 9597689991)) (lf 3691421747) (lf 8255135771) (lf 3178821)) (node (lf 117108525670533) (lf 34638576148511) (lf 130857454854342) (lf 3539315)) (node (lf 52231030431767) (lf 127007486189767) (lf 811091) (lf 10604077086)) (node (lf 3288653861) (lf 1712209) (lf 3178765) (lf 14362001475))) (node (node (lf 598025) (lf 1396149973036613654) (lf 53332690001999) (lf 3178833)) (node (lf 47832446984211) (lf 4362477601) (lf 136904835916005) (lf 3408255)) (node (lf 6509830175) (lf 12101532530700077006856) (lf 25233924200) (lf 16912449571)) (node (lf 10994736881380318609442) (lf 15101206729) (lf 3391773) (lf 116561655005256)))) (node (node (node (node (lf 1597573) (lf 125358687682646) (lf 1597573) (lf 1597573)) (lf 4228259887) (lf 1540282755446358086) (lf 3260715)) (node (lf 25840603766799) (lf 104466222637210) (lf 53332690051105) (lf 3211615)) (node (lf 50029859676187) (lf 46734143692805) (lf 13429788191944845393964) (lf 138548129792016)) (node (lf 319523) (lf 1679437) (lf 8523849825) (lf 109963377180726))) (node (node (node (lf 10000375941) (lf 15772450916) (lf 10000375941) (lf 10000375941)) (lf 3288719377) (lf 123709622493385) (lf 3408183)) (node (lf 82209907429028706310520840) (lf 106115557138589) (lf 13134568226422340206660) (lf 3539303)) (node (lf 10478164998020239958042) (lf 1630279) (lf 1076488969238724782) (lf 10470015004)) (node (lf 1368103) (lf 6375989319) (lf 3293443) (lf 123158187999296))) (node (node (node (lf 11208351879) (lf 16644030584) (lf 11208351879) (lf 11208351879)) (lf 3691405331) (lf 68725718605909) (lf 3227975)) (node (lf 954862087519248516) (lf 69823216607263) (lf 130857387475110) (lf 3449251)) (node (lf 88521357615255) (lf 127007083520135) (lf 2072825) (lf 10604232734)) (node (lf 3288637449) (lf 44535388905489) (lf 3522833) (lf 15301640259))) (node (node (lf 109960827576454) (lf 104465886920854) (lf 69825364451415) (lf 3375445)) (node (lf 84023517546408279781031942) (lf 12953575585) (lf 136904835915977) (lf 85771570872336)) (node (lf 4362346513) (lf 8560226109437932765320) (lf 8389615707) (lf 12080144436)) (node (lf 128655344124076) (lf 5839167571) (lf 3440927) (lf 126457259802696)))) (node (node (node (node (lf 106662426886276) (lf 136353804124246) (lf 106662426886276) (lf 106662426886276)) (lf 7449600047) (lf 122610110881991) (lf 3440943)) (node (lf 43433863667727) (lf 35738221977645) (lf 123709622460577) (lf 3514795)) (node (lf 102815008792731) (lf 97926090784102505085681668) (lf 16980484301) (lf 98966515908636)) (node (lf 3557138469) (lf 6241755205) (lf 8523620417) (lf 125356540198966))) (node (node (node (lf 7231862348606289805445) (lf 15435915366) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11215908654132681342992) (lf 1008925627905638600) (lf 3178813)) (node (lf 7674638256168252850312) (lf 139101174472861) (lf 1062977070777794724) (lf 3342701)) (node (lf 846764701413228684) (lf 47833655336967) (lf 130857723298000) (lf 10603749406)) (node (lf 6912663591) (lf 16040730831) (lf 3457285) (lf 15772155968))) (node (node (lf 13356032135) (lf 1387141674136125476) (lf 53332555767837) (lf 3490121)) (node (lf 5838659603) (lf 106115691405471) (lf 66527500755017) (lf 3187075)) (node (lf 7010483411371519295630) (lf 8486430125394151096454) (lf 2072805) (lf 13422362659)) (node (lf 1333122667527847972) (lf 123709085573321) (lf 3408153) (lf 1925187))) (node (node (lf 24740957921293) (lf 16711688373) (lf 69825364353055) (lf 3490133)) (node (lf 118209782210711) (lf 12953460897) (lf 1117020816129425608) (lf 105562780467216)) (node (lf 88521357631633) (lf 647245) (lf 8389615709) (lf 117659824472116)) (node (lf 7315267629) (lf 5839151123) (lf 3309861) (lf 138551887888456)))) (node (node (node (node (lf 4630585349) (lf 126458870415456) (lf 4630585349) (lf 4630585349)) (lf 16040468655) (lf 122060287959190) (lf 3309875)) (node (lf 96217938911367) (lf 68723570810925) (lf 123709957996704) (lf 3375461)) (node (lf 120409073885339) (lf 125907840344261) (lf 1957999) (lf 116558702215196)) (node (lf 6778298373) (lf 15906513101) (lf 8120967233) (lf 136351656640566))) (node (node (node (lf 2617434119) (lf 15436071014) (lf 2617434119) (lf 2617434119)) (lf 106114751766673) (lf 6376104027) (lf 3408193)) (node (lf 10134659219) (lf 1564735) (lf 13208337187768711561254) (lf 3482023)) (node (lf 52231030448159) (lf 56630687883271) (lf 129757943038128) (lf 117658348077086)) (node (lf 127005875364007) (lf 13893165199) (lf 3547567) (lf 13422362691))) (node (node (lf 73733) (lf 1499191) (lf 68725718556701) (lf 3244363)) (node (lf 3691175943) (lf 105015911309471) (lf 8121032805) (lf 3441021)) (node (lf 2214846493) (lf 40136939708425) (lf 1876149) (lf 15301640227)) (node (lf 483373) (lf 123709085556937) (lf 3522841) (lf 16912449603))) (node (node (lf 9887797121271134789636) (lf 16644571316) (lf 123710025162959) (lf 3473751)) (node (lf 2214780937) (lf 680003) (lf 876643) (lf 116557896908816)) (node (lf 123705863954577) (lf 12175328519692063703106) (lf 8389369917) (lf 12080472116)) (node (lf 11879686309) (lf 186923151433810) (lf 3375401) (lf 125358553464916))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138552693194836) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218125) (lf 118761551593620) (lf 3162411)) (node (lf 112711552966797) (lf 8254873627) (lf 1008928926708908190) (lf 3293533)) (node (lf 18790744072) (lf 46734412161093) (lf 68726792429645) (lf 9664552976)) (node (lf 123708011454609) (lf 1794255) (lf 8523604031) (lf 105565330604086))) (node (node (node (lf 10000343173) (lf 15033417824) (lf 10000343173) (lf 10000343173)) (lf 8781505959783715618958) (lf 123709622509769) (lf 3506485)) (node (lf 44533509398541) (lf 139101174472891) (lf 1876069) (lf 3359079)) (node (lf 1286173) (lf 125907840311429) (lf 16040911055) (lf 10469859356)) (node (lf 98967590576260) (lf 5436465223) (lf 3227907) (lf 109964048269376))) (node (node (node (lf 10134560903) (lf 1032299) (lf 10134560903) (lf 10134560903)) (lf 3959857203) (lf 14967070875) (lf 3227973)) (node (lf 117110136283269) (lf 69823216705591) (lf 130857454854310) (lf 3252619)) (node (lf 86441664369572614550798358) (lf 113812943986823) (lf 811059) (lf 15771877406)) (node (lf 2617548809) (lf 53331750412361) (lf 3195149) (lf 14362894422))) (node (node (lf 110510650499207) (lf 12819292327) (lf 69825498701911) (lf 3211601)) (node (lf 47830836371463) (lf 11806208975238779502624) (lf 128108608659657) (lf 3506559)) (node (lf 2214830097) (lf 128106595147913) (lf 2040041) (lf 1032227)) (node (lf 1433773) (lf 123709085524113) (lf 3440925) (lf 117661166649416)))) (node (node (node (node (lf 1204359) (lf 126458199326806) (lf 1204359) (lf 1204359)) (lf 7449485359) (lf 1540282755446358038) (lf 3309867)) (node (lf 43432789811215) (lf 1548349) (lf 6510321697) (lf 3277151)) (node (lf 10404369013426501156891) (lf 55530236715013) (lf 16980484325) (lf 9664708624)) (node (lf 417827) (lf 5436448837) (lf 8523849793) (lf 116560447045686))) (node (node (node (lf 11074117765) (lf 136354743648356) (lf 11074117765) (lf 11074117765)) (lf 4362477613) (lf 136904298930389) (lf 3473719)) (node (lf 82209907429036952849072136) (lf 139101174472885) (lf 13134568226422340206628) (lf 3178861)) (node (lf 10478164998020239958028) (lf 47834058006599) (lf 16040960209) (lf 98966650126366)) (node (lf 3691372583) (lf 7449731143) (lf 3326211) (lf 125357211287616))) (node (node (node (lf 13355835527) (lf 16912466044) (lf 13355835527) (lf 13355835527)) (lf 3959840787) (lf 51133398294557) (lf 3342663)) (node (lf 1237015) (lf 96111964126363120197550110) (lf 1908841) (lf 3473785)) (node (lf 122606352326811) (lf 127008023109831) (lf 2040037) (lf 12080021539)) (node (lf 7046733833) (lf 53331750363153) (lf 3358995) (lf 15302418532))) (node (node (lf 109960827576452) (lf 12953510069) (lf 52232909938719) (lf 3391829)) (node (lf 100615985488019) (lf 12953559217) (lf 16712016101) (lf 86871082516496)) (node (lf 6509830161) (lf 8560262138234951729288) (lf 8389615675) (lf 13087703092)) (node (lf 1417261) (lf 6107603027) (lf 3490079) (lf 13422649416)))) (node (node (node (node (lf 1089541) (lf 138552827412566) (lf 1089541) (lf 1089541)) (lf 7449468943) (lf 122609976533143) (lf 3178801)) (node (lf 87420906365063) (lf 35738221977629) (lf 123709958062288) (lf 3539297)) (node (lf 120407194837147) (lf 97926681079912863791333380) (lf 16980484269) (lf 100066027552796)) (node (lf 6778363941) (lf 7315497029) (lf 8389599329) (lf 126456051843126))) (node (node (node (lf 1543577607) (lf 15772467302) (lf 1543577607) (lf 1543577607)) (lf 106114751783057) (lf 1117015867454570708) (lf 3309885)) (node (lf 7674638256168252833928) (lf 139100905971869) (lf 1892455) (lf 3244399)) (node (lf 846764701413179532) (lf 56629748359175) (lf 130857723297968) (lf 13087522846)) (node (lf 6912532487) (lf 14027448463) (lf 3482023) (lf 136352327729216))) (node (node (lf 1122313) (lf 169328817643570) (lf 68725987057693) (lf 3539273)) (node (lf 2080563207) (lf 106115691372719) (lf 8121032807) (lf 3219847)) (node (lf 8191210140627843104918) (lf 8486466157489704943750) (lf 2072789) (lf 14227767331)) (node (lf 1333122666856742920) (lf 14027448521) (lf 3424537) (lf 1597547))) (node (node (lf 42333143965709) (lf 12886393012) (lf 105785658228184424664121374) (lf 3539285)) (node (lf 118209782145159) (lf 869299194305052832) (lf 1925227) (lf 9664225296)) (node (lf 106113677910173) (lf 745549) (lf 8389615677) (lf 123157382692916)) (node (lf 4094009381) (lf 6107586579) (lf 3211559) (lf 13422805064)))) (node (node (node (node (lf 4630618117) (lf 15033262176) (lf 4630618117) (lf 4630618117)) (lf 11745419407) (lf 118761685827734) (lf 3375413)) (node (lf 113811198828687) (lf 68723570810909) (lf 1013431976446263456) (lf 3391845)) (node (lf 102815008776339) (lf 112713432342661) (lf 69826438291535) (lf 117658213859356)) (node (lf 55528894341157) (lf 15906480325) (lf 1729451534465302592) (lf 138550679928886))) (node (node (node (lf 4764917767) (lf 16643981419) (lf 4764917767) (lf 4764917767)) (lf 12953460909) (lf 8255152219) (lf 3440961)) (node (lf 10403111059) (lf 35738356211743) (lf 131407277777063) (lf 3359091)) (node (lf 17044242358287) (lf 98531217785703672605851654) (lf 1007715) (lf 123155906297886)) (node (lf 127005875298439) (lf 16040845519) (lf 3358983) (lf 13423370312))) (node (node (lf 4899020805) (lf 1396149973036711974) (lf 105181121531399715726917660) (lf 3260747)) (node (lf 5838659591) (lf 105015642808479) (lf 7047258185) (lf 3539325)) (node (lf 18144022470673) (lf 12101424440460528091144) (lf 1745077) (lf 15435874339)) (node (lf 483375) (lf 14027432137) (lf 3244315) (lf 16913031292))) (node (node (lf 86321394720901) (lf 1531963) (lf 123710025162911) (lf 3490135)) (node (lf 153933775552520) (lf 811075) (lf 1007723) (lf 117657408552976)) (node (lf 123708011454623) (lf 1695949) (lf 68726792364093) (lf 15772057652)) (node (lf 15906250925) (lf 186922681647172) (lf 3408169) (lf 126458065109076))))) (node (node (node (node (node (lf 1106053) (lf 14228111444) (lf 1106053) (lf 1106053)) (lf 1433647) (lf 1761367) (lf 3195179)) (node (lf 918828892453732493) (lf 12685107355) (lf 1004422578034032798) (lf 3342685)) (node (lf 17044376608787) (lf 55530505183301) (lf 68726792429613) (lf 15771762704)) (node (lf 864779649745649808) (lf 1794243) (lf 14093884496544365527102) (lf 12214362166))) (node (node (node (lf 11074084997) (lf 126459138850916) (lf 11074084997) (lf 11074084997)) (lf 1450033) (lf 136904298930391) (lf 3522869)) (node (lf 44533509529617) (lf 139100906021045) (lf 59930162520133) (lf 3408231)) (node (lf 51131384569883) (lf 8412670172896167502018) (lf 16040911023) (lf 136349911810076)) (node (lf 125356406571173) (lf 6376005711) (lf 3252619) (lf 116561118134336))) (node (node (node (lf 11208302727) (lf 1925246) (lf 11208302727) (lf 11208302727)) (lf 3557187603) (lf 14899962010) (lf 3293509)) (node (lf 810733704834072708) (lf 69823216672815) (lf 1071984270166769830) (lf 3375481)) (node (lf 86441664369572614550765582) (lf 127008023060679) (lf 679987) (lf 136350046027806)) (node (lf 7046750245) (lf 44535523123217) (lf 3244301) (lf 15033172035))) (node (node (lf 110510650499205) (lf 12819292311) (lf 53332690001951) (lf 3244369)) (node (lf 47832447049751) (lf 12953575613) (lf 16712016103) (lf 3539327)) (node (lf 4362346525) (lf 8560262142083443769540) (lf 2040025) (lf 100067638165556)) (node (lf 1532077) (lf 14027399313) (lf 3490077) (lf 123158724870216)))) (node (node (node (node (lf 1597575) (lf 14362173526) (lf 1597575) (lf 1597575)) (lf 4228243495) (lf 1540278906820018198) (lf 3326251)) (node (lf 43432789794823) (lf 33539064504349) (lf 12986944728738600452128) (lf 3318163)) (node (lf 10404369013426366930962) (lf 55531042086981) (lf 15906676941) (lf 86871887822876)) (node (lf 811043) (lf 6241787981) (lf 8523817057) (lf 117659958689846))) (node (node (node (lf 11074183301) (lf 138553766936676) (lf 11074183301) (lf 11074183301)) (lf 3288702993) (lf 136903762026697) (lf 3506487)) (node (lf 97317584773257) (lf 106115557073053) (lf 13134550210374361710628) (lf 3244397)) (node (lf 103914654638235) (lf 56630151028807) (lf 16040960177) (lf 100066161770526)) (node (lf 6912598055) (lf 7449862223) (lf 3350935) (lf 126456722931776))) (node (node (lf 11208417415) (lf 92484965266054652776169490) (lf 53332555767885) (lf 3408201)) (node (lf 2080563219) (lf 96114251527134608856825886) (lf 66527500755045) (lf 3506553)) (node (lf 122606352326807) (lf 127008023044231) (lf 2040021) (lf 12214255651)) (node (lf 7046832137) (lf 12396576851988690042896) (lf 3277079) (lf 15435874371))) (node (node (lf 1155085) (lf 16711606453) (lf 69825364418639) (lf 3424597)) (node (lf 118209782145171) (lf 12953559201) (lf 15638241481) (lf 98965710602256)) (node (lf 6510092321) (lf 8560262142083443769480) (lf 8255135803) (lf 109963242962996)) (node (lf 3288703013) (lf 5704933395) (lf 3211553) (lf 15772221512)))) (node (node (node (node (lf 872488965) (lf 14362329174) (lf 872488965) (lf 872488965)) (lf 91277957943850287122137102) (lf 122060287959238) (lf 3309873)) (node (lf 96217938927759) (lf 68723839311925) (lf 1013431976446263456) (lf 3309923)) (node (lf 102814874558611) (lf 97926681115943859833552900) (lf 15906480301) (lf 105563585773596)) (node (lf 3557072901) (lf 7315496973) (lf 8389599297) (lf 12214689846))) (node (node (node (lf 2617319431) (lf 136354877866086) (lf 2617319431) (lf 2617319431)) (lf 12953460911) (lf 1117012018962530504) (lf 3211583)) (node (lf 1204243) (lf 139100905906333) (lf 13208364209916567371846) (lf 3285391)) (node (lf 1302559) (lf 56630687948871) (lf 130857723101360) (lf 109961766567966)) (node (lf 56628540203047) (lf 14966972615) (lf 3514795) (lf 138551351017536))) (node (node (lf 73735) (lf 169328347856932) (lf 68725718556749) (lf 3162443)) (node (lf 3691241495) (lf 106115691372703) (lf 7047274569) (lf 3391869)) (node (lf 8191210140627843072142) (lf 1646665) (lf 2072757) (lf 14362001443)) (node (lf 1333122667527847944) (lf 15101206735) (lf 3473689) (lf 16643981379))) (node (node (lf 9887797121270329483268) (lf 16644489396) (lf 123710025195735) (lf 3359063)) (node (lf 819742003734659206) (lf 565315) (lf 893035) (lf 13087408144)) (node (lf 123705863954589) (lf 745551) (lf 68727732019293) (lf 125356405981236)) (node (lf 7315365933) (lf 1744981) (lf 3227943) (lf 117661971955796)))) (node (node (node (node (lf 4630814725) (lf 15772418144) (lf 4630814725) (lf 4630814725)) (lf 16040452263) (lf 122060220711062) (lf 3391797)) (node (lf 927837190414786694) (lf 68723570745373) (lf 123709555343520) (lf 3457381)) (node (lf 120409073901723) (lf 125908377215173) (lf 69826438291503) (lf 123155772080156)) (node (lf 55528894275589) (lf 15906480269) (lf 3162371) (lf 12214845494))) (node (node (node (lf 4765048839) (lf 16644923512) (lf 4765048839) (lf 4765048839)) (lf 11879686289) (lf 6376087635) (lf 3522881)) (node (lf 84672462880915) (lf 69823350956087) (lf 128108608413863) (lf 3391859)) (node (lf 34636696870935) (lf 98531217821735768159698950) (lf 1007699) (lf 125354929586206)) (node (lf 100067236438150) (lf 14966972559) (lf 3383707) (lf 14227767363))) (node (node (lf 139273) (lf 1396149973036711958) (lf 1826911) (lf 3293515)) (node (lf 5838921751) (lf 1581121) (lf 8121032777) (lf 3359103)) (node (lf 2214846481) (lf 12101532526851584983048) (lf 1135043460841767092) (lf 1925155)) (node (lf 876591) (lf 15101206733) (lf 3277083) (lf 1032259))) (node (node (lf 95118293082253) (lf 4228358203) (lf 123710025097375) (lf 3539287)) (node (lf 18790744086) (lf 1614019) (lf 1941739) (lf 123154966773776)) (node (lf 106113677893777) (lf 1679555) (lf 14020088513050138345532) (lf 136351522422836)) (node (lf 12684992677) (lf 1531274456545771588) (lf 3457321) (lf 14227955796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x102a427c3310815 0x1032428c33708c6 0x1b6434e485387d6 0x16fc33b841090ab) (w 0x216608188578ba2 0x19da42dc24304a9 0x1b84314485d8dc2 0x97c430c5d110bf)) (q (w 0x1b5a431c24301fe 0x6b412e46d78db2 0x169c30481e3058e 0x3fa432c0050b4a) (w 0x21742e8486781be 0x11fc23c838890d3 0x21b62a3840c90d7 0x21be073824304bd))) (q (q (w 0x1b7a438c3eb07f5 0xd0420c46df8dc2 0x155c424441988f6 0x5f43a448738aa2) (w 0x7aa43ac8230f6e 0x12da169c2d305b2 0x1b642f148778942 0x19dc370866a8bc7)) (q (w 0x1d1c0be87b490f3 0xf8c24a487b9042 0x21fe43c83fc90fb 0x1522440c3eb0816) (w 0x188235ec5bf0d7a 0x1aec33d46218d96 0x217c30e48838d52 0x221e2a184ae910b)))) (q (q (q (w 0x1322444c6d90cd9 0xa14088488b868e 0x187c12b41118886 0xd1c20e42858b62) (w 0x19be365866e8887 0x962446c47d0835 0x18f6172863d0c42 0x972447c3190809)) (q (w 0xf8c24f46298c52 0x224e12182569123 0x22562a8854b0f01 0x179a44bc50d0b01) (w 0x155440145e78b6e 0x1dc244dc54b1133 0x197a44ec5570aaa 0x78c1bd860d0d1e))) (q (q (w 0x155c2a5877e913f 0x78c2d7860e9143 0x228e2a284ae8c1f 0xe661b6839906dd) (w 0x4a452c6d90c3d 0x144c2c047d98fb2 0x19cc3498624914f 0x22ae1fe82571153)) (q (w 0x1aec33848ad8486 0x22be25783fd0d3e 0x22c618c80c10809 0x1602459c6930ce5) (w 0x1b8435248b58a06 0x22de2a383fc8d4b 0x14aa306c60d03c5 0xe7429948b98772))))) (q (q (q (q (w 0x46608c84469177 0x187c12f85b10c55 0x4a45ec8930486 0x115409647358e6a) (w 0x188631086da917f 0x230630f86d90bf9 0x952241c4450905 0x1b142d248c38a8e)) (q (w 0x231e0028609118b 0xdec00288c50cb5 0x23261218252918b 0x102a465c6c50cb5) (w 0x1b6432748cd88ca 0x45422348cf8cda 0x234e121825c91a3 0xaa615482b703d5))) (q (q (w 0x16b215bc199095d 0x1b4c32b45ad8b5e 0x12aa2d7c37b0b86 0x1a741fc88d58a86) (w 0x19f234ec5b10cda 0x235e317867d8d26 0x1e9246cc45307f5 0x14ca46dc7ad0612)) (q (w 0x10420fec53903fa 0x7f428c48dd91ae 0x8640df48df8a66 0x238e2c5881691c3) (w 0x194a472c8d704c1 0x16643dc46538d26 0x176a474c58b11cf 0x23ae08285db8b76)))) (q (q (q (w 0x153c476c58b100d 0x23c618483f891df 0x12337c66f0db5 0x18a22d2c5a70b4a) (w 0x17c38645a78b7e 0x1b6e2e981048c53 0xfac3fa8347102d 0x19cc20083fb0612)) (q (w 0x66412b86250b6e 0x1e7a2dbc54d1062 0x1ee42db824304e2 0x16de47784510b32) (w 0x95c339c54707f5 0x23ce30f866d11df 0x14622dbc58b0b6d 0x23d629a85390736))) (q (q (w 0x239a47bc4dd06bd 0x16dc2c5878304e6 0x239e03188f68b6f 0x23de3b783090eed) (w 0x23e63c983090f15 0x18c2301c5bb0c05 0x44c09946318b76 0x16ee2dd862691f7)) (q (w 0x23f633a86279126 0x78a463c8c703c5 0x151412e46098c12 0x2406031835e91ff) (w 0xdea481c1590209 0x175c082465b8cb6 0x21322dac6510b6a 0x1b642e949058a96)))))) (q (q (q (q (q (w 0x95a484c61f120f 0x187e30f866d116e 0x19b606b82c910c5 0x175c328c6bb0ca1) (w 0x243646783fc9217 0x98a487c1630cd9 0x2184081491181ae 0x245644485d29227)) (q (w 0x245e2d0859f0009 0x187a48cc5931209 0xc240cc8105120e 0x18c2a68895105e) (w 0x246e13887b6920f 0x7940df491d9232 0x5b4385824111ea 0x1fcc2a689071086))) (q (q (w 0x130425f8053123a 0x241e48c87b7068e 0x20ba48ec2c91221 0x247e2a688950332) (w 0x241e2db854b120d 0x103c490c85d0c39 0x248e1f580df1126 0x175c2ffc6bb0bfd)) (q (w 0xcac466884c924b 0x14641cf88fa919b 0xf9c0fe853303d6 0x16843218315094a) (w 0x1c2c3a481730b3e 0xa3439480050fe6 0x15c02f80d301b2 0x2364227801b00c6)))) (q (q (q (w 0x187c08280ff04b2 0x174430e866b11e6 0x19dc33c85bf0b62 0x9c43db816f119a) (w 0xcac491879d0376 0x1d8c42184c1097e 0x21320b7c3eb0fb6 0x21a4207417388ca)) (q (w 0x12fe472840e83fb 0x205444a891f02dd 0x16ec12b416f920e 0xfec48a80fe8b3f) (w 0x6240c682568b43 0x5be2db816e8b63 0x17522dfc1991015 0xaf413145d58d96))) (q (q (w 0x1ea4138878e8c3f 0x1b2e06c872e8cef 0x95a0b7c54b02dd 0x23ce08288cd9212) (w 0x98247dc24304c1 0x2012483c40f0a8e 0x152c0b7854f0b6e 0x66426e81d482df)) (q (w 0x248e03f80b08b6f 0x16da485c90b0205 0x87404f492780c6 0x24ae14e87169253) (w 0x12b2496c88504a9 0x14d2497c2570a8a 0x10421cdc5390736 0x12da498c33108e2))))) (q (q (q (q (w 0x21c2499c40f0a86 0x25c059493588b6 0x24e622d83fa926f 0x24ee084810b113d) (w 0x24f621283e306d1 0x3e249fc4e30991 0xd8a4a0c009000e 0x11ec20b48cf919e)) (q (w 0x251623b84169287 0xff24a3c0ef0839 0x14ea443c309110e 0xfea25ec537097a) (w 0x1be243cc85310f2 0x7aa4a4c06300be 0x227a151c2a3055e 0xdc24a5c51d0a3e))) (q (q (w 0xf6c24f494d87c6 0x19be337857e929f 0xc3c28283ff87fe 0x254e085812a92a3) (w 0x1db43be886b0e59 0x1aa635d86a890d7 0x12724aac47d0939 0x127a4abc3d708f6)) (q (w 0x11dc24c495987be 0x22404588c692b7 0x5140a38109020e 0x11c43a4495d82ba) (w 0x1a7a4afc815109a 0x44c145469f8d76 0x258e210841a92c3 0x1faa4b2c06906dd)))) (q (q (q (w 0x20124b3c4df09aa 0x12426449698b12 0x13bc1f1853892d7 0x16b62d6800492db) (w 0x4ac09680731275 0x22c49d829f02ba 0x17ac0a38145011a 0x1322039c15d0bca)) (q (w 0x16243cf408b89c2 0x25604a80b2828f 0x18fa0aec4a10971 0xfa405a429f8c82) (w 0x17ae25084ba8bcb 0x7aa31fc35b07f9 0xae249dc2b1054a 0x21e20f4c1e503d2))) (q (q (w 0x232c32242b987d6 0x20ba43cc31506f6 0x24a2465c7f30612 0x1404295404b8096) (w 0xd5618083548a57 0xd421a9c30106a5 0xbfc19343518602 0xca617f8328864f)) (q (w 0x146220cc4250831 0x140445c451989fe 0x247e2a5891e9173 0x1422285c4f70a15) (w 0x62c0dc450989ee 0x93e0c6824e8373 0xc5218bc2f7062d 0xbe419f431585ee))))))) (q (q (q (q (q (q (w 0xcf617c833c867f 0xc4a291c4f90a45 0x13e4290431385ee 0x128e27d84a28a43) (w 0x24c20d0c1890341 0x115c4a8492981b2 0x252e27c894a9263 0x12432c18910c9)) (q (w 0x168c00245ab8b56 0x162d480048b47 0x822d4c5b30041 0x16f402040218b72) (w 0x1062e080408b67 0x78a05cc5cd0171 0x181c0f145b98c0a 0x78e30581e28b7b))) (q (q (w 0x85a2e0c611042d 0x186412742178c26 0x93e30d824e8b9b 0xdea302c65706f5) (w 0x19741bd46078cb2 0x184632f837a8c17 0x128a1bdc66106f5 0x1a5c25146138d32)) (q (w 0x186635f85488947 0x152230dc6c30a91 0x1b842f445498d82 0x16ce37085b28bd3) (w 0x186205cc6e10171 0x1aec2e446198db2 0x16a635d85a88b93 0x1762020c6bb0081)))) (q (q (q (w 0x1a4c2f645d98d26 0x172e32085ca8bdb 0x1a22010c6410041 0x1b4c2dc46418da6) (w 0x181636986048b73 0x168a2e2c6d50b89 0x1b542de45a38daa 0x181e36a86068b7b)) (q (w 0x19122fbc6c50bed 0x1b1432546458d8a 0x1635b80048c97 0x182a0f1c6b703c5) (w 0x1a3c2f0460b8d6e 0x191e34786468bc3 0x1a1232bc68f0cd1 0x1a3c2d546598d1e))) (q (q (w 0x184634786108b57 0x4a1c1c3830025 0x1f5400942ff85fe 0xc0618080128cbb) (w 0x4a1bfc37f0025 0x1f340094387870e 0x19863de80128cbf 0x4a334c7c10025)) (q (w 0x1f7400946858f46 0x1a3e3f080128d13 0x4a349c7c50025 0x1f4400946978f12) (w 0x1ade3e480128d33 0x4a35dc76d0025 0x441c440138dee 0x2e00583888023))))) (q (q (q (q (w 0x184a007c00f0711 0x63c2514389831e 0x184e0cc892e8947 0x1afe14a82970e51) (w 0x1b0626f84db0fd1 0x1b0e1238245118d 0x1b1612c8255032e 0xf8c277831f06e1)) (q (w 0x3c00887d88da7 0x97a36ac83f0016 0xf7c29946d98c62 0xe5444f46e18a1e) (w 0x12b425784f703e6 0xfcc19985a48def 0x1fd23b6c40d0822 0x1e2a3c4c8310612))) (q (q (w 0x1f8a3d1c79309b2 0x21323dec7fb09b2 0x12523e0c5970b22 0x1a7c25647c587ae) (w 0x190c18947c98c46 0xfbc1f688c48f9b 0x1f562c5884a8fa3 0x10022dac5b506c5)) (q (w 0x114c3eec105122a 0x222445b82548fc3 0x6d446348b7914a 0x8d40f548c7835e) (w 0x3442d242358476 0x24be0d9815c8477 0x173a240c48111a1 0x97a075c0eb000a)))) (q (q (q (w 0x1e6a2e7c0d10496 0xb5c3a5495184da 0x33c07f496f8f3e 0x25ce06b810292e3) (w 0x1a124bac1b30975 0x25de005800f0022 0x25e6031830906c5 0x1a3a4bdc1b104c1)) (q (w 0x25f6423800b001e 0x1f603e80670169 0x40a04ac0650129 0x8ea4bfc05701aa) (w 0x3d4347423b81b6 0x260e06b825e9303 0x9fc16781e30c71 0xbec17b83f883c7))) (q (q (w 0x1814356850a859f 0x26160f9863989ee 0x185611985b90c29 0x105a331c6050cc5) (w 0x7cc2854987868e 0x262e02d81049313 0x12ea4c6c4fb0959 0x9b43cf498f8a8a)) (q (w 0x264e01e84ba9323 0x2656106820902b9 0x158c256869f0d99 0xc3c3e849978942) (w 0xb3e16783fb0802 0x12da4ccc26d0f2d 0xaac394499b875e 0xec4c9499d855a)))))) (q (q (q (q (q (w 0x158c47586d09327 0x158a4d0c05f133f 0x1b3c2b149a38d92 0x176c36849a58bb2) (w 0x26a62b18103134f 0x16542c785571099 0x20ec274888a9357 0x17c082488b8fea)) (q (w 0x26be03181d4935b 0xdd61bb8375079d 0xf3e2ff86cd0ac5 0x1aca4d8c51505a5) (w 0x26ce27b89890c1e 0x130a4dac9a501fd 0x18c1b049b7868e 0x263627b898c9373))) (q (q (w 0x9aa4ddc0630209 0x163c41849bd8376 0x44007865e937f 0x16c0ec49c18016) (w 0x13a41b549c38336 0x271e2ec80fe938b 0x7624e4c58f0f71 0x1fd24e5c105124a)) (q (w 0x163c40349cd8b1e 0x274611b81ea939f 0x274e1358053083d 0x27224bbc7b312ed) (w 0x18c4cf49c98b36 0xe341c8869c93ab 0xf3e1e781d68d3b 0x9824ebc2410e19)))) (q (q (q (w 0x1aa436649d981ae 0x6ac13546cd8ac6 0xc024eec0cd13b7 0x1ac428449df8022) (w 0x26c429d46118c22 0x6ec26246b185ea 0x3c34949b18a4e 0x204640880110016)) (q (w 0x10724eec9dd03a9 0x7524f0c34901ea 0xfe24f1c26b0356 0x164c42549e587da) (w 0x26ac42549e78f6a 0x27ae186835e93d3 0x1fc24f4c58b13d1 0x14542c049bb9376))) (q (q (w 0x27be0d981d493db 0x26ae4d589e910e5 0x27a6120817905e9 0x9041f381790d61) (w 0x24bc1d684ba8d63 0x27c60d984a109a2 0xdba4f9c6a70975 0x27de27489f5868e)) (q (w 0x27e61ea83dd0da9 0x16924fdc58b1091 0x25fe4bf89711316 0x26aa4fec6310d55) (w 0x169c2fd49ab8aa2 0x211c008897c8b4f 0x27fe2ec80fc92fb 0x24960eb89250205))))) (q (q (q (q (w 0x20124e8c23d13a1 0x162c4174a018b16 0x334195841e9407 0xd041a489de940b) (w 0xe64194836c93bf 0x130c10f81be8733 0xa41b341bf8992 0xca41b3402986de)) (q (w 0x28260228368940f 0x1cea1b7c32b06dd 0x14142554a0b81ae 0xe9425b4307860e) (w 0x35c30f4a0d8752 0x283e18884008c3f 0x11fc508c3d30939 0x28561db83549427))) (q (q (w 0xffe29e854307fd 0xd7a29ec53f0afd 0x11c4b54a178612 0x25ae28784b2808f) (w 0x70250cc50f0a75 0x1306029821f0982 0xc522d7c5af00ed 0x2d250dc9170c86)) (q (w 0x5bc262407f80fe 0xc242004a1d8986 0x138e2718a1c943f 0x1db406980dd0b59) (w 0x12da50ec65b06f6 0x12ea510c4111106 0x1a9449948839106 0x8640e0493390ba)))) (q (q (q (w 0x288e1f1853a8433 0x1252512c8d507f9 0x1272513c47b07a6 0x28ae2128a2987c6) (w 0x10ee21d843f07f5 0x10fe0c5818d04b9 0x1b1a516c0df081d 0x271c3124a2f90be)) (q (w 0x28c62a8876a938f 0x1f1a3f0c1690fc1 0xf0c24d47c78b16 0x28d62a587da9467) (w 0x28de17d82f91459 0x28e617b82fb07f9 0x1efc51b86791112 0x28f645482549477))) (q (q (w 0x1f6a51fc5890fbd 0x158a51fca3f0aae 0x1252520c85d0d8e 0x1012521c3e3084a) (w 0x952522c0c30642 0xfa424d4a47851a 0x292e1a184c29493 0x55a526c47d0931)) (q (w 0xd7a1dac49d076a 0x293e17b82f909be 0x126a528c8551345 0xacc2c04a5388be) (w 0xbf417c897494ab 0x296642e8a2c94af 0x144c503c029140d 0x296e51183e3084a)))))))) (q (q (q (q (q (q (q (w 0x28fe51f856104ed 0x218a36cc6d90cfd 0xaf615e816101ae 0x1a8a431c87f146d) (w 0x297612b887f8b76 0x297e35e861d04a9 0x260a446c4271119 0x90c30c4a618486)) (q (w 0x29961648a6094c7 0x1522533c1830935 0x15a417e82fb0486 0x1f0c43187be94d3) (w 0xbdc17d8427085a 0x29760cc8a5c90c7 0x29ae20b80510835 0x1072536c5ed0c5d))) (q (q (w 0x1daa027c04f0852 0x11c1cc4a6994d2 0x13ac1a5854f0a9a 0x28ec3e14399800e) (w 0x29be03081029477 0x158a538c29d04a9 0x29b412f4a7389be 0x10ac51d4145828a)) (q (w 0x1efa51dc787084a 0x1b245394a6d9472 0x29ca53ac7bb1112 0x1f0c516885d0d8e) (w 0xbe453a8a6d0842 0x28ec3dd878705f6 0x1eec0318a4e9477 0x1b3452b4a4f8ca6)))) (q (q (q (w 0x295e26d85628d9b 0x29b651b885d0d8e 0x27dc3e784cf0d99 0x29b61f18a6d0f86) (w 0x28b406684430f85 0x1b1c2ed885d0206 0x1b342b187cf0da2 0xbe4536805509b6)) (q (w 0x5642ad87cb05f6 0x1e1c51d83e3093e 0x158c52786ce8d9b 0x1f2c36687bb09b2) (w 0x11dc22346cd8ab6 0x154c26d87ca8f9f 0xff444486c90ac6 0x1f2e3df82f705f6))) (q (q (w 0xbdc17d8a3d07f9 0x19ac2ba86bc9477 0x1f2c3ed83fd1476 0x90c17e82f705f6) (w 0x1efc366876b0f0e 0x16242aa87da8aeb 0x9d22bac5750fbe 0x244a366c25105be)) (q (w 0x1dae06b8a6100be 0x1ccc3b582c90fbd 0x1e840c2817d0dea 0x1e1c24f81590d9a) (w 0x1bd62ba87d71462 0x1f7a399c2bf04bd 0xd74329855114d2 0x1f5c3c382f705f2))))) (q (q (q (q (w 0x1bd41e180630aea 0x28d437a83e30f76 0x1e1a37ac5750fae 0x15d43eb86f510c6) (w 0x6fc02784c88aeb 0x1f1a027c4eb068e 0x15d651a87df0aea 0x1f5a37ac9150201)) (q (w 0x105a2bac575147e 0x17dc0dc476b86a6 0x80610081a48f0f 0xca23e3c06706d1) (w 0x1f2e1b38029073a 0x19a2431c86d04c1 0x2004007800b0022 0xee402483549227))) (q (q (w 0x227a024c36706e2 0x1c5a518c2c5058e 0xf6c0074a35856a 0x21b412f4a3b87a6) (w 0x28fe42e885f01be 0x952527c15b01fd 0x3a44bd46c38d86 0x298630685ab12f7)) (q (w 0x29a6317867d10a5 0x26be0c4818b135d 0x12ba536c5890ec1 0x29d60c781890612) (w 0x1d9253bc58f0ec1 0xf9c1b84a798b12 0x29f61f4849e94f7 0x103253fc0df04c1)))) (q (q (q (w 0xaec21f48e591ca 0x2a062a78754887f 0x1d8a541c45110e1 0x15443b0855714f2) (w 0x29e653c8760950b 0x158a543c1650209 0x95c3a64a8989aa 0x22940c4818d150a)) (q (w 0x2a360c1849e9517 0x29e2547c3e30856 0x153c3b04a7984e2 0x1d5453c87510b2e) (w 0x1d5453f874e8eab 0x2a2c315818d0316 0x22cc2b983fa8eab 0x16c430e86250d7a))) (q (q (w 0x63c0c6875507d6 0x1d6a2b9ca850e9a 0x158c26d87630aa6 0x15cc2d888a50d92) (w 0x22d22d8ca850e9a 0x16c43b04755851a 0x15ce2b987630a96 0x1602142c2850bf9)) (q (w 0x22944d145b1851a 0x29e61d8849e916b 0xf8c53fc42b093d 0x29d626e8a749517) (w 0x152c3b1858d0ec9 0xa8c21f82f49523 0x1d7438884e30a4e 0x135c0ac8169044e)))))) (q (q (q (q (q (w 0x26bc3ad810503a2 0x1d643a98a7500c6 0x1d7c0c584270852 0x187442f85730eae) (w 0x1764311869f0bfe 0x9c43a788930c4a 0x1d3454887510312 0xcac1b6443f950a)) (q (w 0x75425d830300aa 0x13c3ae84d1095e 0x15343ad8a750ea6 0x1a942ff869f087e) (w 0x1d3c449861d0c46 0x63c0c4818b04e2 0x2a443a885730eae 0x26ba0c5ca850e9a))) (q (q (w 0x29d43518603099a 0x13b43ad84f10ea6 0x14aa0c5ca810316 0x63e29a853b0766) (w 0x14ea1d9c3e912a9 0x29da21fc51307be 0x15448144e38316 0x10941f189f7093e)) (q (w 0x136426787530eba 0x15cc3ab85530eb6 0x138c3ac86250bb2 0x95c45286c90ac6) (w 0x2a143a68189031a 0x6263b2818b0ec2 0x1d8a0c6c2b3114d 0x62c53641898312)))) (q (q (q (w 0x128a0c4c7650312 0xbf41c4418b85fa 0xe2621586d285fb 0x265a251c4cf0bd5) (w 0x109451344e3899e 0x17ae26e89788ae7 0x1ae035800700d9 0x1b606480090195)) (q (w 0x1a72064c4d1125d 0x136c41340cb871e 0x2ec20e438f89aa 0x1124227837a8d3b) (w 0xade25082b68893 0x1b22369c4cf14a2 0x74a388c563116e 0x13444ca82130b4e))) (q (q (w 0xa12109c0c90366 0x186a142c1990486 0x16ac189856b07de 0x6c1ad83951312) (w 0x1a8c25784ad0dee 0x7540e980390c4e 0x16e432386ad050a 0x27c412d85750c1a)) (q (w 0x12840d984d10976 0x13e40cc82430426 0x186a109c1890192 0x186a1fac56f07ea) (w 0x19142b683130fa2 0x6241ca865b0c72 0x245c1f687cc8627 0xc4c2b783f50c36))))) (q (q (q (q (w 0xd6c1ca81f30426 0x189c35184af095a 0x13e44f8825b0aea 0x75401c81d30192) (w 0x12840d984d10976 0x67c12b43138312 0x15ae0c48a1a87eb 0x15b628a823f0a75)) (q (w 0x16022b7c8a904b1 0x2174431439d873a 0xf9424f45a790be 0xfcc069840e8c73) (w 0x95c43f84ae8c8f 0x126c1f184368e9b 0x21a4429474f8932 0xa0412e475181fe))) (q (q (w 0x23fc25c475384fe 0x836106820b0eaf 0x4023acc331096d 0x26fc40c475b81be) (w 0x1d7e41589c08ebb 0x1d861f1842b0929 0x23123b1c0d30819 0x214c20580d3066e)) (q (w 0x1a2c23a47658312 0xcc4207468b8c0e 0x38c12582608f9b 0x21fe520885290c7) (w 0x25f2454c58b0fe9 0x162442348c58b12 0x240e2c4874a91ff 0x24be2ca858f1099)))) (q (q (q (w 0x20924bcc7d51091 0x29e424c49978b12 0x26fe1ef849a935f 0x16ec4e0c8550c25) (w 0x27c62b186d10d92 0x98a50dc3471289 0x1f1a520c2c901ce 0x11b420647c78642)) (q (w 0x193419e446d81b2 0x29b6122825494a3 0x1ca4aec18912b9 0x6244a540738312) (w 0x1b160c486c49297 0x1bda463c189118d 0x62448b46f78312 0x160c48004922f))) (q (q (w 0x1f422d1c1890b45 0x6242d647d18312 0x16960c485a48b5b 0x18322d5c1890b55) (w 0x624307460d8312 0x18260c486088c1f 0x16f22dcc1890b71 0x6243b645bd8312)) (q (w 0xb3e0c482ce8edb 0x227a075c18901d5 0x62430a489f8312 0x25fe0c4897e8c2b) (w 0x78a4d9c1891365 0x62411d41e38312 0x28760c48a1c8477 0x1b0a518c1891461))))))) (q (q (q (q (q (q (w 0x62453046c38312 0x2986079888c8313 0x29d63c984cf0f29 0xbd253bc5ad06f5) (w 0x143429d4a7982fe 0x2a160cc82569503 0x2a460af81650e1d 0x1d420d1c1a30965)) (q (w 0xc1453b4a9381b2 0x10140128368952b 0x37c12f4a978642 0x3642064a998486) (w 0x22244774a9b88e2 0x23be36886c90b76 0x76254ec5891085 0x14c2614a9f8332))) (q (q (w 0xcf2029c501098a 0x234a550c65b0c96 0x57c0824aa38366 0x2a9e27f8580954b) (w 0x3fa488c1b31221 0x57c0814aa981ae 0x154c47f88429557 0x40247fc54d107e)) (q (w 0x23fc4154aad8bb6 0x2abe0d981d691ff 0xbb44238aa71539 0x2a8c2c180c8953b) (w 0x160e2fd885f0d4a 0x2a9e0d9819903a6 0x6cc0cc828503a5 0x9c413987990efa)))) (q (q (q (w 0x20fc47f84d1044e 0x155c42141d3953a 0x238613888e0850b 0x20d247fc185093d) (w 0x2382558c1d309ce 0x140455884c500a6 0x169a029c1d3106a 0x16b452841d381be)) (q (w 0x14c54e883e8b4f 0x38e071840c80a7 0x14c3d98591108d 0x294618483fc91c3) (w 0x12b254ec591107d 0x4c20fac1f503ee 0x210a015c1330056 0x14c3d9858d0a96))) (q (q (w 0x14e42388e1107e 0x231a421c4d1154d 0x1daa470c245048e 0x16b4326476b94d6) (w 0x2ac618482b6954f 0x18c4352898f04b9 0x6cc2b186d10d8e 0x2ace03181d8931f)) (q (w 0x183e291860f0d71 0x14c27f85010a69 0x2ade42e87cc956b 0x2ad2026c04d06a5) (w 0x2ab43684ab58aca 0x2ad42c7883e9573 0xa1240fc81f108e 0x16dc3be82858b12))))) (q (q (q (q (w 0x26e419584cb0356 0x1b4436786030ca6 0x20ac3f780630ac6 0x20fc42384e109d2) (w 0xf0c29a84cd156a 0x14c27f85010a6e 0x2ad42ad84f29057 0x140429b83e30a6a)) (q (w 0x182255dc05309fe 0xb140cb8abd8476 0x754130820d045e 0x90c0d98aaf1546) (w 0x180c3528abb0efa 0x158c36886c70c62 0x133442387d309ea 0x2ad441f88350a6a))) (q (q (w 0x1fbc1f4870700c2 0x13fc280853707c6 0xa1442344f580a6 0xbd2142cab5107e) (w 0x3ac16b8247148e 0x4140ac815f0e8a 0x1564400830b0202 0xd8c19a833109e6)) (q (w 0x176c2dd865306c2 0x1df42b186d10d9e 0x18427a8799050a 0xf8c1f487ef0e0e) (w 0xf0c4158835103e 0x140429a8537099a 0x1ecc02987d309fe 0x94a029cab5107e)))) (q (q (q (w 0xc2445b40eb848a 0xc2422589e4850b 0x13fe2dc86ac89eb 0x762280c8c70975) (w 0xf420cac195045a 0x34c080422d8cc6 0x66c18884ae8cc7 0x6d419d84a28d5b)) (q (w 0x1d16237865a8e0f 0x2a723bec46f06f5 0x14e0298847156a 0x6c630481b10b49) (w 0x16b23ccc86d04ad 0x241a3d9c0d301ba 0xde06f8039006e 0x9643e9c1930d89))) (q (q (w 0x20061f485368fdf 0x40240fc1990c4d 0x75a415c05701ba 0xfe19e8039007e) (w 0x20d60b080d91369 0x1ecc2d6833b081d 0x211e0ac849a907f 0x13f40f085cd0d79)) (q (w 0x128c1d6852283c3 0x262427181c302ba 0x16444ca86b30d72 0x11fc4be415d907e) (w 0x70e15a88a70e96 0x16441f1849b0f82 0xb940ac872b104a 0x1af412782830502)))))) (q (q (q (q (q (w 0x1a1c22e8439087a 0x94442e883f0b56 0x1a02141c5910942 0xeac22e84750c82) (w 0x34c429840f0876 0x1b4414f85910506 0xbdc41a86c710ba 0xff418883fb0726)) (q (w 0x158c364888907d6 0x158c36386a50e0e 0x1d9419b899a8507 0x140f0837b053f) (w 0x11344da80d30f66 0x1c1c2cb828302ce 0x1b1c352885d0942 0xfec1c982f704a2))) (q (q (w 0x22241f583fd0622 0x20ea141c5630d92 0xa0e14183ad8b22 0x10ec1d5898509c5) (w 0x198c429840f0396 0x1b442ed815d01a6 0xbdc36386a510ba 0xff418883fb0726)) (q (w 0x158c364888907d6 0x78414f865a82bb 0x21741f580050b4a 0x93435e429f8d4a) (w 0xeac27186f70aee 0x198c429840f0396 0x574225829f01a6 0x1b442ed84a10e0e)))) (q (q (q (w 0x1b1c352885d10aa 0xc441fd839305ee 0x1b2444483eb07fa 0x11720aec2290ac6) (w 0xeb20e5c60b0d06 0x576128828302ba 0x1ecc21d868708b9 0x1b1c42e840f0816)) (q (w 0xfec1fe839305ee 0x8a6364888907d6 0xdb41b583e30869 0x1c340bd874a849b) (w 0xa0e2b085910e9e 0x1bfa1b6c40707ee 0x17c1b6843514f6 0x8a422f8167020a))) (q (q (w 0x1584126832b0816 0x1b442ed840707ee 0xc0c41a86c710ba 0x1b2444483eb07fa) (w 0x11721b6c4e90ac6 0x1a1c114803f06ee 0x4143d981670c9a 0x176c1b680550202)) (q (w 0xe4c17b86d10c06 0x22241f583fb07fa 0x165c25a85630d92 0xfac1fe83110612) (w 0xfe2b186c91112 0x102c22f82831049 0x41402a824d0656 0x101c2b0859105c6))))) (q (q (q (q (w 0xddc19e424d89d2 0xfdc126428388ba 0x1b1c42e86d10bb6 0xfac1fe8303106a) (w 0x8c42b186c91112 0x1a1c1418228849b 0x3743d981670c9a 0x1b442ed8101020a)) (q (w 0xfec1fe839305ee 0x8a6364888907d6 0xfe0ae824d007d 0x16443a781c30e31) (w 0xa7c0ac81670872 0xfdc2b08663020a 0x176c3638251080e 0xe4c17b88350da2))) (q (q (w 0x22241f583fb07fa 0x5763f385630d92 0xfa40e1c17b093d 0x574141c949049b) (w 0xc4425285971196 0xfdc2b08407086e 0xc243f388350e6e 0x1b2444483eb07fa)) (q (w 0x1b1c35287070942 0xa0c114415d8ac6 0x10dc18885970fce 0x1cdc1fb8561080e) (w 0xfac1fe8309106a 0x5742b186c91112 0x78201fc59b007e 0x13e453b415d89f6)))) (q (q (q (w 0x3260d980c910c6 0x19240e2898d0c0d 0x3242d3833d10c6 0xe4c1848311006e) (w 0xfec1fe875b0876 0x222436885db0c62 0x28dc35286c910aa 0x214c1f58a2d0756)) (q (w 0x158c363885d01be 0x1eda01fc03f006f 0x25da064c79d04da 0x7863a788a708fe) (w 0x1ee2114c2ad1469 0xa7e3db82838b12 0x155c06485891322 0x8240dc403f807e))) (q (q (w 0x1eaa1b6c1d503b2 0x126a1d6c6f31492 0x1bc43c8843587ca 0x1122291c26d0f16) (w 0x122c23189b50f66 0x1b2444483eb07f6 0x15c08044498ac6 0x17363d985ad08c7)) (q (w 0x1e72320c46f0f71 0xdc01f464d84da 0x158421c81e0806f 0x1ec43d581cb080e) (w 0x5643dc858f0ae2 0xcc419b856b1316 0x34c36885db07ee 0x217420582f901ba))))))))) (q (q (q (q (q (q (q (q (w 0xfec1fe83930d8e 0x158c364888907d6 0xfe43f80d90e62 0x1af40d081db049d) (w 0x17d42f9843d06da 0xbf4031832d143a 0x1ecc2b585a30b56 0xbe406e80d301be)) (q (w 0x6861c9885d0816 0x75427281ab0991 0xc2c00d801f0f4a 0x102c19587af0342) (w 0x1ec43d6885d07d6 0x72c114803e8397 0x22241f583fb07fa 0x1b44301887f0d92))) (q (q (w 0xfe12885630d8e 0xf940edc4ef1501 0x114c0b287ab0de6 0x262c3d287ad007e) (w 0x7c0ec82270bb6 0x72c198856b0036 0x34c12886d10c06 0xbe41fd839301ba)) (q (w 0xff4363885d0816 0x158c364888907d6 0x16243db403f90fe 0xfe3dc803f0397) (w 0x7c4c582e303b1 0xcc42b581e18036 0x5740d0422985f2 0x37406980df000a)))) (q (q (q (w 0x68642e840b05f2 0x682114c3930451 0xff401f822903c2 0x180c2ed825107f6) (w 0x102c36488890da2 0x158c363885d07d6 0xdc43f80dd01a6 0x9b42868792807f)) (q (w 0x37c0f0c2ad0b02 0xcc42b5422990fe 0xbe406e80d30342 0x6861c9885d0816) (w 0xb7c06485891321 0xfc43f80df0452 0xe9c1bd403f806e 0x142b5815d1372))) (q (q (w 0x34c06f82f70f66 0x190430240c98812 0x117434082e30f62 0xb8c14f848b0ae2) (w 0x59c0b283ac82bb 0x76417b845f02ba 0x56400d8603003e 0xe4c064898b0916)) (q (w 0x194c1fe843b1056 0x94401b86c70d9e 0xfac1fd86d10bb6 0xfc2b186c91112) (w 0x1a04237860482bb 0x9b422e89910f2e 0x162423a42298ae2 0xa7e245860b0d1a))))) (q (q (q (q (w 0x19344c8846f1332 0x148a114c48b0452 0x122c0ae822902ca 0x324185898b02b2) (w 0xdc12880df01b2 0x117c36786530d8e 0x176c415803f0876 0xff41c982f70da2)) (q (w 0x1b2444483eb07f6 0x13bc1b5415d8ac6 0x1fb440e870507ca 0x17c24588791052) (w 0xeac02a806300b6 0x103c08089b50656 0xc0c17b839302ba 0xfac1fd83fd0876))) (q (q (w 0x222436885db006e 0x158c363885d0d92 0x60c39e4037807e 0x125c40e403f82ea) (w 0x6c1ad856a82bb 0x6c1ad88788453 0xb8e20781010756 0x1124245801b0209)) (q (w 0xff41fd86d10bb6 0x158c364888907d6 0x214c21d82e285fb 0xfac1fd83fd0726) (w 0xeb62be825886b7 0x962224c9f10332 0x96223ac199052a 0x15ec12c448b8252)))) (q (q (q (w 0x158401b827a892f 0x93c13e89d089cb 0x169c17a84a10d7a 0x1c4c1bb843d0566) (w 0xbe42d583eb08ba 0x1e040be876705ae 0x1aea127c0530eea 0x10fc03380650022)) (q (w 0x11e412084e906d6 0x59437783e50936 0x1de40be8303020a 0xf944e2406580a6) (w 0x19402a805f0dde 0x1d941bd87790746 0x1e0447b824f089a 0x176c3bd872d0eea))) (q (q (w 0xcac06c80df0da2 0x34c06e87b30d0e 0x217420582f910fe 0xfec1c983030d8e) (w 0xfac1fe8309094a 0x1962b186c91112 0x19e12c81f70a15 0x16ec03289f10332)) (q (w 0xbe43d986b30da2 0x21fc363885d0816 0xfac1fd83fd0726 0x1962b186c91112) (w 0x8ac0eb82110155 0x10f435e82450c1a 0x117403d817106f2 0xb342c3884480f7)))))) (q (q (q (q (q (w 0x29b427e81df09f2 0x1ec2268129143a 0xcb40c5836d0326 0x15ac082833106b2) (w 0x176c03281a10452 0x1b442e585bb0c06 0xb7c06c80df0dbe 0x17bc3d986870b56)) (q (w 0x170c2d186370bea 0x102c17c80d3122e 0x21fc06e86c710ba 0xfac1fd83fd0726) (w 0x1962b186c91112 0x112403dc5890f05 0x28742c488448157 0x112c055856b065a))) (q (q (w 0xfec1fe839300ca 0x1b2444486d10b76 0xbe443f80dd01a6 0x1b1c42e83eb0816) (w 0x154c3c040658ac6 0xde422e40ab8eee 0x18cc31a85b90cb2 0x91409481f10542)) (q (w 0xb7c055825704b2 0x4a424b807a8253 0x7c0ea81d90412 0xfec1fe83930622) (w 0x1394032805b1316 0x16ec30185db07d6 0x158c36488890da2 0x3241714065806e)))) (q (q (q (w 0xbdc415885d0ef6 0x13ec12386bc80f7 0x4041ad822909fa 0x5741bd40c9881e) (w 0x4141e183a702b2 0xd5c03189b9086e 0x34c20487b30ad6 0xbdc415845f080e)) (q (w 0x21741fb807b0192 0xe4c17b843b1056 0x1ee1f583fb07fa 0x1dec3d9877d0f05) (w 0x4a621a86ee8193 0x4044da805f02b2 0x117c3ba88f70192 0xff41c982f70876))) (q (q (w 0x1ec25283eb07f6 0x1b2444486cf0ca6 0x158c36386d10bb6 0x1acc285415d8ac2) (w 0x96412381f50b9a 0x27c40cc84a704ae 0xbdc42a85bb02ba 0xfac1fd83fd0726)) (q (w 0x2224367865300f6 0x1b1c36885db0d92 0x1e0a0aec5610ac6 0x17c094418b88de) (w 0x23dc0c180c90202 0x24d422487130eea 0x1ec25284e502ba 0xff421d82f70726))))) (q (q (q (q (w 0x16ec2ed83eb07f6 0x1b1c36488890da2 0xdc2b186cf0ca6 0x1ee032845f0ac2) (w 0x1dec055818b053d 0x262c09c843b0006 0xc441fd839300ca 0xfac1fe85db0202)) (q (w 0x158c36886c91112 0x2ae03d805b006e 0xebc2fa84b706d9 0x764104889f0b7a) (w 0xb5c13540c983aa 0x3243cb87430253 0x151412281f104f6 0x6ac055825704b2))) (q (q (w 0x33420481d503b2 0x40409c8393003e 0xfec1fe843b0eb6 0xc000805b1316) (w 0x176c1f5806500f6 0x222436885bb0c06 0x158c36386a50d92 0x1e0a000c561006e)) (q (w 0xacc17a40038b1e 0x7d42cd82a080cb 0x95c12c8635048a 0x27c40cc85ab094e) (w 0x215436885bb0622 0xbe443f80dd01a6 0x2364363885d0816 0xfac1fd845107fa)))) (q (q (q (w 0x1ee2b186c91112 0x1ec114848d0209 0xc1fd83fd089e 0x102c06980dd05f2) (w 0x1b442ed83eb10fe 0x1b1c42e86c91112 0x211417e407b8ac6 0x403d84651472)) (q (w 0xdc2b186c91112 0xde0be874e8003 0xd9a03dc5910ed1 0x1822055c4e907c6) (w 0x6f426440c98f0e 0x13f427d86bc8273 0x62e2fa836c82bb 0x18220d0c5910395))) (q (q (w 0x7cc0ec41cb8456 0x664033861283bf 0x90c0c9886480cf 0x7de2c4878083e3) (w 0x84622b844b0cb5 0x3aa0e5c22f0395 0x195c1e840eb8522 0xff41c9856a8453)) (q (w 0x26443c1422f87f6 0xb60168200849f 0x962100c8c70971 0x7aa14fc1930532) (w 0x14c16941eb80a6 0xb3602988f48543 0xa8a154c0530551 0x14c46f42a380a6))))))) (q (q (q (q (q (q (w 0xb8e029893a85a7 0x8d2005c0530015 0x14c007423580a6 0x460298010801f) (w 0x274217ec0530d61 0x14c4ef435980a6 0x14e0298a3a86ef 0x1a2a1bcc00b0d75)) (q (w 0xb0e518889f0586 0x1a221d7c17b1491 0x14c00584098022 0x1a62029c3db07a6) (w 0xf4e0058011001e 0x1c3a21ac5951099 0xfe01f871f02fa 0xde6008800f06f1))) (q (q (w 0x117c20383f70e9d 0x112625084ac887b 0x1026005800f0811 0x293a227c4a1095d) (w 0x60c398445d81b2 0x5f4397448d82ee 0x3640ad89b4892f 0x12be1f2849c894f)) (q (w 0x139616e82db03d5 0x7aa27cc01f045d 0x125c3c8452385a2 0x148e16a8522892f) (w 0x2a522bec58f0ee9 0xf5c24d45a78616 0x172e1ac82f48b7b 0x24e422d829d0cdd)))) (q (q (q (w 0x3c407687d88b9b 0xf6c18e83688be7 0x182e37a83fc8c0b 0x18ce1ec83e10da9) (w 0x28b231ac18114f9 0x11fc36a46379106 0x193623f85bc8c83 0x22242ec867d06b5)) (q (w 0x19fa32bc62b0c5e 0x45436a4659955a 0x19be0c08a488cc7 0x1ed2340c65106c1) (w 0xc6c25946838b1a 0x15e425546878a1e 0x1a360b285a08af3 0x103c23780391541))) (q (q (w 0x174c33c810110a6 0xf6c36a403987d6 0x1764459835a8d63 0xd6e30e862510ba) (w 0x227a35cc58d1049 0xff235dc4570896 0x83c0f144a98952 0x13fe27f850883c7)) (q (w 0x1b52284c58d1091 0x12644d7847907be 0xb7413546bd893e 0x11fc4ac86d485bb) (w 0x1f5441046f588f2 0x1c1e45989388def 0x2242387c58d0f49 0x11c4534477d8862))))) (q (q (q (q (w 0x1e1e06f82c910de 0x3fa3eac4311451 0x1634395483582c2 0x21fe484885a90cb) (w 0x2132441c5110a75 0xcdc53b48df8b26 0x7c1fe43378676 0x23d622683fa803f)) (q (w 0x55236cc6d910a5 0x90c39946638cc6 0x132e1a884ca8e67 0x241e2c0851503d5) (w 0x962272c4e504d5 0x229444488b709f2 0x22de238884a89f3 0x24ee22981690b41))) (q (q (w 0x20d2087c10f0291 0x65c0f8414981b2 0x66418488aa83e3 0x9142fb81ca906b) (w 0x17fc12b836d03b2 0x3742e985d7114a 0x5b402f8751020a 0x3640b187508bef)) (q (w 0x4040e28892930b 0x239433f85db0b76 0xfac06f824310a6 0x229442a806691cb) (w 0x5b60b689ac80cf 0x20d641a8545115d 0x214a4c4c1c50201 0xc2441a498d8cb2)))) (q (q (q (w 0x5f424c48358332 0x265614682589323 0x266606c84711319 0x1d422d3c2f70b4d) (w 0x266e06c847102b6 0x1b6623882c90db1 0x19c42dd869f0c25 0x119c4c249c58cea)) (q (w 0x261614f86c488cf 0x274606e86750b76 0x277e13982710ecd 0x16ec42a85030c25) (w 0x103433f86790b02 0x15c3f749e587d6 0x9621adc98d06b6 0xa3433f87ef8b76))) (q (q (w 0x28a60cc89e510a6 0x184e12c87550c25 0x1d561f28431093d 0x1e2a518c96103d5) (w 0x40251ac7910862 0x25841ac4a379212 0x39c36c496185ea 0x28ee17182f48db3)) (q (w 0x2062523c5530d81 0x14d41f1850d09b6 0xe3a29ac4cd0a72 0x136c4184a698aa6) (w 0x1dda53dc55314ef 0x154c4164a9589b6 0x148a556c4d1153b 0x154c39f407f80fe)))))) (q (q (q (q (q (w 0x17645438726956b 0x7643a386010226 0x1c24145805f1332 0x89c17483590482) (w 0x288c23388208c03 0x148c16b85150e8e 0x208423387469577 0x1c22233c18302ea)) (q (w 0x21ec0bc84650bee 0x119c393899b0e8e 0x6643008abb05ea 0x20f42748553105a) (w 0x94413b825b106e 0x17de2a587f10a96 0x6ac24d815109c9 0x17fc46c81d11042))) (q (q (w 0x4142e985d71112 0x47c39389f902ca 0x17c4cc87470226 0xd6412087090516) (w 0x89c17482f3047a 0x664128827707d6 0x5b20a8c553105a 0x236438486750bb6)) (q (w 0x266c3a3887b02f2 0x119e1f584670e4e 0x9dc0a88abb05e9 0x17dc266846704a2) (w 0x152c425854b0fe2 0x17de22f874e82a3 0x152c0a885570efd 0xe4066826a82a3)))) (q (q (q (w 0x22cc1fd844d08b2 0x66412c8625114a 0x1f5c41e83eb105a 0x154c41b81bb0e4e) (w 0x1dfc171828d04ee 0x1c9c4cd87470542 0x54415882ad0566 0xe62a5884b0a96)) (q (w 0x54613581bb1461 0x18042a981991059 0x1d1c16b82f50efe 0x1dfc4f28a9c889b) (w 0x116406c844c88b3 0x11662a5827708ce 0x9dc22c84710899 0x212c2a58aad08ce))) (q (q (w 0x113601c85570a96 0xfac49d89d111b1 0xd6e514835a88b3 0x217445988f50ec9) (w 0xc44187861d0c4a 0x12840cc88af04b2 0xf8c0ed460187d6 0x3743008a9c8ecb)) (q (w 0x1dfc171820706b6 0x1c9c41e87d7051a 0x1d921adc2ad0566 0x1806268882d06b2) (w 0x1804233843d06b5 0xb8c10384591042 0xab415987270efe 0xa9441e87d7051a))))) (q (q (q (q (w 0x152c3f88039089a 0x8ba01cc54b1096 0x222412b8a39048e 0x16c02b81cd0b76) (w 0x214c4c6867f0cf2 0xab600084db07d6 0x20621adc5530f25 0x2454117443d8aa6)) (q (w 0x197c0b28015020a 0x13940a881bd0e42 0x8f402f828b023a 0xbf417a870106b2) (w 0x154c55a817d05ae 0x47626d84cd14d2 0x54617c82f71101 0x29ec2c7811d0879))) (q (q (w 0x3641ad8a4702a2 0x33406f80dd01a6 0x426d83eb055a 0xab62a98a94823b) (w 0x2224117886303c1 0x16c02b81c90c62 0x214c4c6867f0cf2 0x47415684db07d6)) (q (w 0xab20a8c1510002 0x37c1ad811d04da 0x476000815109b6 0x101c1fb80371569) (w 0x119421e847108be 0x29ec00084db023a 0x149c29a40378002 0x163c5238a6906b2)))) (q (q (q (w 0xa941718a7b0002 0x198201bc001006e 0x476008800b001e 0x54606f80d9092d) (w 0x1dea0f0c4cf1075 0xdc01c422f94c6 0x242412c40378a96 0x2a7426e88348073)) (q (w 0x152c01b877f07d6 0xab623f83b4854b 0xa941adc4df0001 0xc2430542a5806e) (w 0xed606f806307d6 0x113606f80631319 0x1194410887b0931 0x10dc226845f08e2))) (q (q (w 0x152c20383f706ae 0x152c1528951006e 0x212a152c03706b6 0xdc1ad82a50a96) (w 0x136c2a987ac806f 0xdc2a587b50002 0xa96292897c806f 0xd6e27384e90fe1)) (q (w 0x292a226c239126d 0x10c441244598a4a 0x14d63f786a288cf 0x1a7c224c4d10891) (w 0xdc16f827a8c03 0x17640a440378a96 0x1402305c2590c4a 0x272a122c247048a)))))))) (q (q (q (q (q (q (q (w 0x1032280c05f02d6 0x6ec16e483591ae 0x436220810c85bb 0x132a220c19304a5) (w 0x26e04e809b0446 0x1a1a04ec4251435 0x134415b44cb89de 0x11662748458856f)) (q (w 0x26ca343c2fb0fa1 0xfc423647d183e6 0x15ae17b856a88db 0x2ac2440c4d5155d) (w 0xbdc43c48d789ba 0x236617c8aa090f3 0x26a19bc2f9066d 0x1d9452d409b843a))) (q (q (w 0x6de0db820c843b 0x1d6a106c1990625 0x14a429c431380c6 0x180431143d587aa) (w 0x1a942ff820c8a53 0x180619b84ba841b 0xdba320c4790c81 0x155c01b436f80aa)) (q (w 0x1d964fe84ba806f 0x95a47ac16701fd 0x151425f4937832e 0x290231bc0df0c6e) (w 0x20d623880e7106a 0x126a49dc1770935 0x190424d495187b2 0x135441d498d82ee)))) (q (q (q (w 0x26ce23c84989333 0x1e0a0f0c1e11061 0x3c434749d18b22 0x27f60cc859e93cb) (w 0x23ce031819911e5 0x66445288550c25 0x215e42b80fe8c27 0x200a4e0c8a51381)) (q (w 0x9c43c64a1b8a96 0x1b6e30986da9453 0xb8c518c5270a71 0x192520c2fd0482) (w 0xbc20240658482 0x29062748a40948f 0x1bea52dc09705c5 0x19438d4a419482))) (q (q (w 0xf940e140658df6 0x298e26d89c08387 0x1e660cc845f0f31 0x29a623f809902ad) (w 0x2640ab83b10165 0x36402f86ec8133 0xec634085d68167 0x1832340c4790e9d)) (q (w 0x228a53dc28f0532 0x67e0cf83f5061a 0x14e21fac0c10fb1 0x123438b48a38482) (w 0x62e2d1818a891b 0x15d412181930311 0x464008418984b6 0x1b2e06f86ca8233))))) (q (q (q (q (w 0x2a8623583f10819 0x2ab62d280e50ed9 0x234a071c3f301c5 0x962163c2c7035a) (w 0x229454248c19182 0x84e3528212955f 0x90c557caaf0c55 0x21fe43f80fe9563)) (q (w 0x9da55ac19909c5 0x2aee12d827784a2 0x229442e886d04a9 0x2afe07f85d30ba2) (w 0x279a560c5430815 0x237443749c99392 0x55a073c2c901ce 0x25c04c81530906))) (q (q (w 0x1c2403087f08133 0x66452e84488907 0x9c43c9486f8486 0xec61d8810491bb) (w 0x4124f3c25b04e9 0xa5614a80398072 0x1d92485c90b06c1 0x151c25f82610a86)) (q (w 0x2ad440d44bf8c6e 0x184c36446379032 0x297626d87658ac6 0x2ad63d585911049) (w 0x39a537c16514dd 0xf7c24a40e788e2 0xaa615481869587 0x6cc19880df097d)))) (q (q (q (w 0x31e05d80c6897f 0x2b1621583db0929 0xc4a496c92d1531 0x66414a48cd919a) (w 0x2ac4130429582ce 0x2b1e12181b31563 0x273a564c52b0a6d 0x1fe444d80370aaa)) (q (w 0x1dc244dc0370aaa 0x36408049cf84da 0x158c36885db1597 0x2b3601b85551006) (w 0xb5c4cac99505e9 0x89c566873902fa 0x16ec301819903b2 0x155440185630da2))) (q (q (w 0x207c3684acd806e 0x18c566481f8ac6 0x136444e881f0f1a 0xdc40187fb0fc6) (w 0x201a567c89b0aaa 0x2b4e3d38ad18b22 0x155401b8803159e 0x2b561288274959f)) (q (w 0x161a567c54b159d 0x135c25f4ad78a7e 0x2b3e2a98ace897f 0x207a56cc3c3093d) (w 0x155401b87fb09b6 0xdc50d8037113a 0x89c4e1481f8aaa 0x1acc14682f5107e)))))) (q (q (q (q (q (w 0x5f416b8547048e 0x1ce4542806704b2 0xe5452a871b094e 0x15c415b84e30a06) (w 0x9c440184db0f7e 0xdc0cc88551136 0x117403240678aaa 0x6142b687390a46)) (q (w 0x2b3402f86fb1482 0xf8c03387fd09d2 0x16ec30185db0d92 0x158c363885d0da2) (w 0x1e34138880309b6 0x1fec567889b103e 0x1e344e78555006e 0x154c2aa8037103e))) (q (q (w 0x286c01b855515a6 0x138a032c0370aaa 0x7aa033c5810a06 0xbec20542398472) (w 0x38455642f985f2 0x66412c40e18eda 0x15b602d87b285f7 0x2402359c0ed13c9)) (q (w 0x3c413547b38662 0x1efe02e89ea81e3 0x40a3b1c3f30ec5 0xa2a40fc0d902b6) (w 0x66c010483f85a2 0x3c60de80f08043 0xc243a68547115d 0x197244dc19909ba)))) (q (q (q (w 0x1976007800b0022 0x1ec244ec0630201 0x21042c6890184e2 0x296c4f449c38a96) (w 0x1c1423e82d702ae 0x1c940ad81650e86 0x20a4066850d14aa 0x414531810102b2)) (q (w 0x18c36886c90bb6 0x1fb4136877b14e6 0x11dc32e470589ee 0x10944a78a2b12ae) (w 0x1d0e17785808e4b 0x11ec23b865d0a26 0xf8c2128725092a 0x21043d8881d0e0a))) (q (q (w 0x20f42c485910b1e 0x3cc534465d9386 0x130e29284c28e0b 0x3fa392c1830931) (w 0x211209dc13b0286 0x50e3cb880f0cba 0x6c232ec8c307f5 0xe5c03b41b1835a)) (q (w 0x28341d38ac080ef 0xe9e50087f8872f 0x116c12a86210afd 0x13742bc4621853a) (w 0x24e23bdc30911e2 0xc2c45548c3947a 0x4bc09148f1832e 0x4be0a580bd050e))))) (q (q (q (q (w 0x204c3e7814b0835 0x152c24c8899006e 0x18426c899e850f 0x1bf41f187e51016) (w 0x154c223814b0836 0x12540bd828700ca 0x26d20a5c49902b2 0x9a4262428781ae)) (q (w 0x3dc2c085310a5a 0x106c53580bd025e 0x12541c287cf0ed6 0x16d2097c4990296) (w 0x1f9403084d90612 0xfa409786fd1016 0xf0c24c81590aa6 0x52e43e8037092a))) (q (q (w 0xdc097854b1025 0x52e24a83e30296 0x1554296c0650fed 0xf8c097814b0a63) (w 0x28141b0412f892a 0x1b3c2ed86530206 0x1f8c03085630da2 0xf0c24983e30e9e)) (q (w 0x1bec0af8561025e 0x126c0c18ad28297 0x52e39c866f0296 0x52c0bb84810e9d) (w 0x154c3de414b8ac2 0x1943fb84250927 0x52e2aa812f0296 0x4022dac5531015)))) (q (q (q (w 0x61452447bd819a 0x1e9c4cf80610df6 0x124e24987e315a2 0x59424d83e90df5) (w 0x108438d849302b2 0x4bc0a58531084a 0x23dc51287768297 0x151c12384f88927)) (q (w 0x14c60b2899e89f3 0x58437646fb80be 0x57c379489982d6 0x275244cc8990e62) (w 0x1dbc396871302b6 0xe1c07a89d29387 0x154c19381a70066 0x48c0f38289010e))) (q (q (w 0x26f40f540878702 0xac44f641238a46 0x107c1a9812303cf 0x21c00680bd0242) (w 0x60c036800d80d6 0x155c1c2817d030a 0x4bc21284210f9e 0xe14006406b88ee)) (q (w 0x1f3c524855700da 0x11dc09784250842 0x25c11a8a3a801b 0x1b4025826a80db) (w 0x47c16b80f302ae 0x148c17a406d870a 0x295408d83590a2a 0x1f3c036800d0566))))))) (q (q (q (q (q (q (w 0x16d2006c06b08ee 0x1dcc2b186c90c26 0x136c2da406b8aae 0x9c4409806b00db) (w 0x16f2006c065001a 0x29743fd406b88f6 0x16dc10481d8810f 0x200a04bc19900c6)) (q (w 0x9c42aa8771010e 0x5644cf408784da 0x21e2a980868243 0x1764367806d0ac5) (w 0x904540406d806e 0x48e26684db1016 0x1f941f2824103b5 0x41402f86fd00c6))) (q (q (w 0xdc138881300da 0x1f2454241db810e 0x76c3b2880a8413 0x1bf43f283e50246) (w 0x1b4082805f00c6 0x9b43b982711026 0x23ba036c087006e 0x76e36885bb0916)) (q (w 0x158c0ed85530b7d 0xfa409141db806e 0x1bf4138881303b6 0x1dcc52a871d02ca) (w 0x1b4043803704da 0x48e286880a80db 0x298c09141db89b6 0x140c13687730d92)))) (q (q (q (w 0x158c043803700da 0x1b4043803703b6 0x1b4138881280db 0x1b6a036c087006e) (w 0x22843a3882d02be 0xb5c02f854b0aa6 0x17f44ee81008247 0x20b40cc86130ba6)) (q (w 0x17c09185531142 0x2a9a091c2710e12 0xf419f88f1019e 0x150c2508101074a) (w 0x193c1b1835f0a8a 0x184c184889b0ba6 0x1fc454e8063006e 0x127c23e84250e8e))) (q (q (w 0x6143eb80870936 0x9b43bf800d0c66 0x48e03682710246 0x16020edc2d70e09) (w 0x1f2c10e823585e2 0x27e41a38425093e 0x134426e88370fe2 0x48c2a984cd105a)) (q (w 0x9c404383f7001a 0x76c39f412380da 0x5640b2815b0e02 0x1fa40318721133e) (w 0x11f40be8a3283b7 0x194c4e1876f0bd6 0x9b436486cf0c26 0x1b409180870d82))))) (q (q (q (q (w 0x87609186c10ac6 0xf84144c47d0935 0x5940ad87010e7e 0x1d7c031899f02b2) (w 0x3410e87e90e42 0xac603681230d82 0x16041fe850311a9 0x1b24146888910aa)) (q (w 0xac2193c5630e22 0x1b04036821d03b6 0x229c3af41db8246 0xacc0c1800d00d6) (w 0x124a035c06d03b6 0x268c44488550c26 0x48c360808700d6 0x76c52a850304da))) (q (q (w 0x1bac52786ec80d7 0x1b442ed89b51522 0x154c03540878ac6 0x1c043b286ee80d7) (w 0x6142a9826d1342 0x28420edc12302b2 0x2aaa10ec42508f6 0x18e400942b180be)) (q (w 0x3342ed87350562 0x105c20e86d108fa 0x4400583770ac6 0x76c4a7821d001e) (w 0x1b40358425001a 0xddc05541db8246 0x4400583d305fe 0x10fa1e9c425001e)))) (q (q (q (w 0xf4c4a78513046a 0x15cc266842509aa 0x1b40358123001a 0x136c405400d83b6) (w 0xdc489406b9026 0xf7c1bc406d9022 0x4be23b812e8247 0x76e23e817d1455)) (q (w 0x8d620e847d01ed 0x4bc1bb800d082e 0x289c00743e5884a 0xf96212812f07ca) (w 0x1141b482ef0739 0xd24212894f07b6 0xdfc2128349083a 0x116008800b07ca))) (q (q (w 0xbfa177c06513f5 0xb3a1f2c0f501de 0x283c07f8105006a 0x110614d8440806b) (w 0x1e32245c5910d1d 0x2012249c78f006e 0x146c51045158b1a 0x193e13887a68c73)) (q (w 0x9c43d380650a29 0x11ac4274515900e 0x16343d346c187e2 0x1c06121892c8ddb) (w 0x1c1644d854314a1 0x1a123e4c0650ee5 0xfbc1fd47cf8b22 0x22862c787d89023)))))) (q (q (q (q (q (w 0x90c30e820d0c45 0x23c64908a2c841b 0x23f60cc88fd0e09 0x26b2490c17d12a9) (w 0x3cc094416b82d6 0x105e21384168253 0x29aa275c4eb037d 0x11dc535492d88f6)) (q (w 0x2686032884892ab 0x230a47fc3e911fd 0x114442648c3853a 0x130e1a684c29347) (w 0x212c4d6c54f100d 0x270e0be8a12937b 0x291a466c2431199 0x156440340318062))) (q (q (w 0x1e7c45a8892939f 0x274e03189ee916b 0x10d24c0c0ef1301 0xd344a144358aaa) (w 0x201c21a89bc869b 0xc62108030886b 0x2094018855d0351 0xc64e78807086a)) (q (w 0x1d320d4c1631551 0x1f043dc44358942 0x273e26f87f49287 0x9624eec55914ed) (w 0x15640d349e5853a 0x11c03441a783fe 0x27a453b8389004e 0x25bc3fa84cd1332)))) (q (q (q (w 0x117453985630e96 0x189445285d90d92 0x194426819113ca 0x3644b7404784b6) (w 0x7ec2ed82f50202 0x18c53981a50da2 0x60c09a87f5005e 0xb4023872b151e)) (q (w 0x20940d3878304b6 0x205c032884d0b2a 0xc44de880704da 0x1b444ee8562805f) (w 0x15740c887830c4e 0x4d61d588d8808f 0x201c01780470f3d 0x137c559402f937a))) (q (q (w 0x1940178942808f 0xbe4de8031102e 0x10d2018c38d062d 0x11dc20d41a78332) (w 0x7fe2cb884a83f7 0x173218bc3470155 0x188221ac5410a8e 0x173621a88c30a7e)) (q (w 0xd061bb83410015 0x126424f83df10d5 0xf841ec837886ef 0x189e2c6878287b3) (w 0x1da2050c2230141 0xd0420e486b8b1a 0x48e1eb812291b3 0xf64396815f0ddd))))) (q (q (q (q (w 0x56424c849f08fa 0x11dc09143d9825e 0x1dc24ccc499093e 0x1c4c44a845b0a9e) (w 0x22543138768937b 0x1cb40ad89728c4f 0x25ce0fd81231242 0x59439683b30ddd)) (q (w 0x334081815902b6 0x60c4cc43b392e6 0x26661e189b892e7 0x1ddc2a78a1f0ee1) (w 0xecc2e988890a9a 0x277c03189730e26 0x189c4b989bd0c4e 0x26f619588768767))) (q (q (w 0x3f24eec3b30edd 0x1aa42ec84bb06de 0x247406b862d0c5e 0xf8c490872d02b6) (w 0x25cc1d987130ede 0x15944ef81b309a2 0x109c2a687770942 0x5f41bb436f8ef2)) (q (w 0x277c0d988350e5a 0xece3b883eb0862 0xecc3b784bf13bd 0xdbc3b987790a9e) (w 0xece3e481f686df 0x159629982370a55 0xbd2232c4650571 0x9240d847798546)))) (q (q (q (w 0x27ae06f89de92e7 0x1e0c3bf858b1129 0x15962b2853a93df 0xa8c15785270599) (w 0x1dbc18989de93f3 0x19fc2ed83770862 0x1dfc2a7877110a6 0x27ac09b89ef0eea)) (q (w 0x277c3bf43778efe 0x6ac28d84c493bf 0x277c164891d0b0e 0x19fc33e86310dca) (w 0xddc39680d910a6 0x139c2a787710ad2 0x1dfc3c1836f112a 0x4c21bbc9ef0eea))) (q (q (w 0x1cb2098c1130546 0x60c0be87131336 0x1dd42a7877106ee 0xdde3bf878313de) (w 0x109c138804f13b9 0x1e0c4f7877506de 0xed44ef436f8efe 0x5f43ea87770ede)) (q (w 0xddc22f84710e5a 0x153c3b8836f0ee6 0x27bc3ba877f0f06 0xc4c48a887086df) (w 0x1dfc2a6836e86ef 0xed61ee8a1886df 0x107a1eec2d104d5 0xf04050477181e6)))))))))) (w 0x143 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,98964167467060),(2,1805979735667294212),(5,119860593524869),(6,139103321989303),(7,119860593524871),(8,119860593524883),(9,657604719426961424),(15,1531270608053379077),(16,15975335268779036835845),(20,8560262142083443769477),(21,846764701413228677),(22,12080947341),(23,11073994836),(24,11953940565911451246596),(26,841883855432596268745663037472),(27,16979255381),(28,270245117116547080),(31,869283245211238428),(32,128450951049373550557331463),(34,626465669999504545310672756929),(35,1333132015054487588),(36,591805464962424588981524570308),(37,113260906021007),(38,1035941177416278159),(39,1121523315238314166),(41,9298172442926567202940),(50,2072663),(51,9334899244554345291812),(53,1117018066275606614),(54,9335034403677772824780),(57,4683326650489069047411050351887272877389692945),(59,9887945740058032709636),(61,864790093025452084),(62,62871559003799854209179781),(63,4219219100147671792618166002262152),(67,5829873768007046332438),(69,127008962560166),(74,62871559003799854343397511),(75,10920940921527537672239),(76,37222724788103240020365959704943403144),(77,8523359642336978264207),(78,1040455223679312073),(80,131402243891334),(85,8523409190730717511876),(89,711647911800397833),(92,15237379927543069720595),(99,810733704968315012),(100,262474118076966323544475885574),(101,15385052987366054699085),(112,983027757818548728225922801668),(113,1540282755446136851),(115,4685864846376405737503),(117,1387177408666705956),(120,1040435979809448071),(134,10404391531424638009371),(135,389329884951174371177438964367626783047694),(136,1270082716897075218),(140,999912380665405587),(142,981897982156275784),(144,88518807060488),(145,1013429776953016372),(148,968380035039019167),(151,1139534415481471191),(152,58337570662403731816161428),(154,262474119442187531080121769990),(156,1044962120432017543),(157,153938003746847),(161,7181353014),(162,232751467765222564116929134614),(163,100063947726902),(164,153937466892319),(165,9335065933273679994964),(168,7121262956101197553687),(174,227056332455986),(181,18791014417),(182,18791276561),(183,1121523314164293729),(185,1134975282328625239),(196,51509734987502575441508606129532452868),(197,49183545467200384353816668648668971012),(198,139101979811997),(199,1062977070844739758),(202,10920940921527000735752),(207,107605761608481293115760645),(208,138551351042169),(209,8707908163811694452869),(211,3837386693623106936882),(212,153938137899039),(216,262463237744594294381683556356),(219,108210298305266000844955695),(220,10847144912193109417990),(223,1044962120432009350),(225,1013428676904345745),(229,1783483730447704081),(233,1860038328989442086),(237,1013428127148810399),(239,10920963441173062778888),(240,1035953267077488745),(241,311992928795602618697113722910),(243,16980123821),(244,1135011022027219100),(245,12483674284),(248,51510160965148391581760664216128339974),(250,13134550210374361653293),(251,1135006070667681844),(253,1013430327178879126),(254,1265559329550417942),(255,136347898585153),(256,487302628465918862921509003409571105095684),(260,32644834507279761295163428),(262,11400551763843150684164),(264,119688268305299409180672066),(265,124825391359385098349092908),(267,126941269622481847775969294),(268,126455716831366),(270,1013428127551529120),(276,14942295089804420415504),(278,262472305868950137102397882384),(279,126037158072189611890327607),(282,557140423262826461907372884102),(284,102266461061265),(285,1787965339640979460),(290,487301963811353673864000347708434151735300),(294,123709554942097),(295,106111328239668),(315,16644489269),(321,105561505865792),(322,15385039467770274086965),(323,544992733207724063),(324,1013428127618302111),(330,454899300049330184),(335,169328347815965),(336,106115691282591),(337,106115557081245),(338,1076487319165960318),(340,76471642491625597658448016),(342,68010047279112320812572822),(344,153933708443665),(347,1603338098971279413),(348,423388948346871830),(350,35737819324447),(353,144295676237479092629783422816950273032236),(355,1396185707164639279),(358,9298230997419579277484),(359,841831266974935055394060419076),(361,9298230997419579539660),(366,1040432130981879958),(369,139101174472878),(375,1116962534630105175),(380,188022797295683),(381,169331569164341),(382,76473118285205137123434641),(383,108311694327940),(384,109411205955716),(387,107599010100150317097787465),(393,153937466957879),(394,11953940561512800755716),(395,8523409190731657060548),(403,76469022671121025300201525),(404,1026937276964839556),(411,262474421489161483201370275844),(414,12027736546106405347334),(415,12027736550504854511622),(416,981902929958609095),(422,1040455223477985487),(424,963883583378350214),(425,1035941177416278150),(426,1035945575865442438),(428,12953534641),(429,128108607766600),(438,732949363142068962167430905862),(439,106114952658996),(442,1513259508011958288),(443,414379000178745399),(444,981897982156111924),(445,15053020595190753755202),(447,112709740839044),(449,113809252466820),(451,120406322233476),(452,1031448024021803144),(455,126459139006569),(459,886468435123296013549608493126),(460,1121523315305422983),(461,130857454641328),(462,139101979844796),(467,1135030265627795540),(470,11363757359288130379812),(471,123709957595281),(472,3837283095438648672264),(473,963869284827602996),(474,1044961021390299312),(487,544992732738011144),(489,68010121102126211715899494),(490,1044948926493753519),(492,76472860098354193690427425),(494,869297544701984918),(498,968382234062151812),(506,74961259836229473207877752),(511,37782916805584029322084412),(516,1135026966690889852),(523,1121520017173307590),(524,1013428127551529110),(538,4612172453919945285661),(541,186923352809557),(542,139103254118496),(543,1139538264174731440),(544,1387177408264028205),(545,1040450275608436886),(548,1603340847884836900),(550,7674633752569565028488),(551,13134550211474074664996),(556,15503843529),(558,153937466613789),(561,18790662151),(562,4685909894469455093782),(563,1121515617716781152),(566,188022595969055),(570,1387164214929825821),(576,120410952949917),(577,1117002668415320073),(581,657599221734514753),(582,8301899612812734611484),(585,1139528367697477686),(587,7121262956101197283358),(593,13208413748962578186278),(595,544992735355199517),(596,12544240888116390019109),(599,8302034751047320469649),(606,1062976519612530855),(607,56630687899703),(608,16040648871),(609,127558852731087),(613,125907840344228),(625,544994935452770340),(626,824253300950163606),(629,9187518990735486926982),(634,12544348975607361216585),(636,8458012418422933938069032061526022),(639,32947139744644019507281964),(640,468410098595954705),(644,1135043454063018049),(645,1639378441399271468),(650,1121512867729432660),(652,1135037413527748780),(656,1648378493358686254),(657,106115691372716),(660,1391671665398423588),(661,131407076245678),(662,139102583947348),(664,544992731462770696),(666,196266852524068),(670,14020088505352483135548),(676,1927607717301207090),(690,8707908164362255843521),(693,30225949719762040749342724),(694,1842020080779714569),(695,187470759501860),(697,123709488226505),(698,1491011),(700,107599010100150317097918532),(702,1008905281101307956),(705,10957937993567776989237),(719,238047824592932),(720,414377900465455126),(721,1769950938648330244),(722,1787965337157812228),(723,262470492295739760873408970758),(724,15680038727219794739205),(725,1823994134176776196),(726,1842008532686258180),(727,2150158270771006118234128973406212),(728,16980475965),(729,124824173590529663033212935),(730,139102583029846),(731,10920927395334150471688),(732,1751958533056086060),(733,3547445),(734,123709957988512),(735,1026938368556441637),(736,125732343802867218601263118),(738,3219725),(740,3481873),(741,869299194305134752),(742,563009332753899549),(743,170428463505427),(746,3449113),(748,3514649),(749,3547417),(752,3318043),(753,3416349),(754,8301827554674377588872),(755,3514653),(756,3383583),(757,1477236208819634249),(758,3514655),(761,9150409306713055330424),(763,9150598488138068525151),(767,3481897),(768,487301963811353673864738312059618219671556),(769,3547433),(770,68010047270111171421732997),(771,14499618272979467206722),(772,1783483730447679532),(773,3210026235790146961439),(774,1819512527466643500),(775,38085258972469627871150124),(776,269902968788186869195566759980),(777,1878140139814559797),(778,32038895664264827462058000),(780,1878068121400131634),(781,1945622115810689074),(783,1396151622304055327),(784,37783433354946639397535773),(787,136902084034612),(788,9664708617),(792,3547447),(793,9150598490336890331256),(794,123709554925713),(795,69521647352011633334157365),(796,591766774650192435390859231254),(798,19647332235247981995261984),(799,12544168821175697858569),(800,9150598493085333971064),(802,3252549),(803,188022327394323),(805,3252551),(806,123708950970527),(807,1121512867729408064),(808,3481929),(809,3514697),(811,93997893635188841955999766),(812,23018520584),(813,14610298737421724516418),(814,12545173129390964834357),(815,1026900988382969956),(816,900800198816596040),(817,41210571074357361143712565876545994872),(820,954843394345042004),(822,571987392802848799),(823,123709957578897),(825,186923151433779),(827,1121513960731312182),(830,3514711),(832,74961702837346158496710815),(833,1116998269227999352),(834,864771401797632064),(835,32039670540121858879045636),(836,1134987379439861884),(837,2555846082366163931527589801771038),(838,3394583760612807065617),(839,80273342496894),(841,963850593599782998),(843,819735405523927094),(844,1035908187637710950),(846,972895730300788883),(847,3481957),(850,3383655),(852,3481959),(854,13134550210374361849861),(856,74961702832839809687953528),(857,824246153117728894),(859,1008886589873487968),(860,123153691705409),(861,2535563671855448907461402672087084),(862,9150598489234090483832),(863,1134992872366907445),(864,12618144960200965808201),(865,6247244621162532862840330510188548),(866,762603103169254499858438782982),(869,100066162040855),(870,12214345781),(873,544992186539212853),(874,1117012568181407864),(875,3416445),(876,4685864854622742921247),(877,9334520931187173883912),(879,3383679),(880,1071984270032773325),(886,954868682642661460),(890,74961702855361653028151416),(891,136354475253880),(893,66527433039889),(896,391847256468676661),(898,1531279404348022837),(899,1932112965323603997),(903,900825487114215496),(904,4464580486932766097461),(914,1013431976446140573),(921,11437553318590417379350),(922,711649014467035166),(929,139104060186785),(930,980486898419931577271290789954),(934,31435797993673398306619428),(935,9150598492536249680032),(936,423386199433150486),(937,1396149423549374502),(938,1121520015763570833),(939,886458763938104537795170590758),(940,108202919607636519910301769),(941,153937466810376),(942,125359358943332),(943,1026940575633997924),(944,123709958037705),(945,188022797295635),(946,1139477233158365237),(949,8486502191785355886792),(950,983027757818548728225922727940),(952,999917328065290399),(956,7121298993149788815517),(957,881516071277998935079553482825),(958,136904298799264),(963,4685864854622742945823),(964,1026930674659663941),(972,103374521775758447600902166),(977,8412616117600708796470),(985,12101532543345400291396),(990,18791718920),(991,12101532542244949114885),(992,16912425025),(994,123709958062287),(995,65289853509024612403519621),(996,139102583685172),(997,586853704731496090487578239174),(998,12618036865013211799574),(999,7084207323526202384505),(1000,4575283464424686755886),(1001,762603103169254499858438725638),(1004,1116972980930379896),(1006,414377899525931016),(1008,436895897662758920),(1015,238048294379556),(1024,1071986468787191953),(1032,186923151433747),(1039,1261055726500159496),(1045,18791194631),(1050,4685864852973475381279),(1055,869298094726373530),(1057,4685936921012873895984),(1059,123709957996577),(1063,12618036868861838114889),(1064,12618036870511105556559),(1065,1540282755446382614),(1066,3416421),(1067,423386198426517526),(1068,3468379737510031573000),(1069,169328817659957),(1070,3383639),(1071,3383607),(1072,2547993),(1073,1396163716931960851),(1074,85770296107036),(1075,153937466810400),(1076,2810137),(1077,864790093025484852),(1078,1540282755446104086),(1079,486445391383289909),(1080,186923151450197),(1081,12147720312),(1082,9297884160865784561694),(1083,13208364209916567396422),(1084,262473514794756239832910438404),(1085,9150310206077084893214),(1086,123709958062281),(1087,270246217769025558),(1088,10921017483819506597896),(1089,1044961021591421101),(1090,2548021),(1091,107606942200102011332534308),(1092,3416405),(1093,968365187806314568),(1094,1121520016703086742),(1095,972894631259349140),(1096,123709555286176),(1097,169328482099236),(1098,16711122996),(1099,16980418748),(1100,105563720646689),(1101,454917444139032629),(1102,18791079958),(1103,262470492037476332793191841836),(1104,9150242659781672165473),(1105,1071984268623224977),(1106,3416373),(1107,16980222140),(1108,109959552180296),(1109,3136315825087020679204),(1110,3136315825087154921508),(1111,31435797993682746101760036),(1112,7969952819276588228755),(1113,3514709),(1114,6715182362910758707236),(1115,1116958684661604383),(1116,131407076188334),(1117,1071984268623323333),(1118,279253417023799318),(1119,85838345315539250143535116),(1120,163281503690788),(1121,4612068869479248314397),(1122,981897982155661433),(1123,262474420603587145679784525828),(1124,1387141674270367780),(1125,9298185943824139460677),(1126,391853303447068708),(1127,12581147876616525348872),(1128,122060488827037),(1129,1396149973036736550),(1130,13134568226422340083780),(1131,13134545706773861965877),(1132,8043753311868068372630),(1133,8412616123095850721344),(1134,1121521664493649974),(1135,138546787393601),(1136,262474420603564631530274086916),(1137,117656133574742),(1138,423386199433338933),(1139,1477236208014245956),(1140,12885925985),(1141,29058400264),(1142,116556621946964),(1143,1697907642758242340),(1144,1391660119116791863),(1145,454903698096013344),(1146,153935990202390),(1147,8412616116498780954676),(1148,8412616117598292582454),(1149,1396146124611698710),(1150,454910296507998261),(1151,123709555220625),(1152,136901479456832),(1153,86869808193566),(1154,16711139452),(1155,139100838903982),(1156,2531609),(1157,31435023117833409923301384),(1158,180875367694404),(1159,572010482681421855),(1160,1396172513494884383),(1161,981901280825409620),(1163,1751936540138848260),(1164,136897519951937),(1165,1135044007576961088),(1166,1396185707164516383),(1167,16711122981),(1168,8302007728900270465183),(1169,62870636653085369849487502),(1170,3837138961006569111560),(1171,1333121019938250790),(1172,12618144960200697258015),(1173,7084252354570109820981),(1174,1013428677844263047),(1175,16912425057),(1176,37783433323421443952320572),(1177,124825649627337670324174870),(1178,1531292598621872157),(1179,169328347856901),(1180,1531292598487629853),(1181,1013431975908991133),(1182,8302003217603390636168),(1183,1121523316177813670),(1184,117658348609669),(1185,138551351033977),(1186,1013430327178879174),(1187,972895730301067411),(1188,13422952457),(1189,314470321470415540720478142508),(1190,8560302678878136598664),(1191,1013428677173125280),(1192,1013431975841890449),(1193,85837127803408787548921885),(1194,1013430327178879111),(1195,1013428677844263072),(1196,123709555318944),(1197,1013430327178879136),(1198,389300641935207681905832873525591345864708),(1199,1135024764445753439),(1200,7121298999745919049885),(1201,1013431976379195542),(1202,574469467897426504578218639492),(1203,126457259958377),(1204,1135023662853726292),(1205,1044961021390258340),(1206,1071982620496699568),(1207,869299739899117598),(1208,153933775626259),(1209,262463237633895815540916764676),(1210,13208337187768711561271),(1211,981897982156210240),(1212,138555109081185),(1213,1396163716932059143),(1214,119860593524862),(1215,1788082988123422751),(1216,968374535333118078),(1217,1396149973036711967),(1218,762603103169254499858438660102),(1219,1040453574210543817),(1220,153934245437462),(1221,18790744069),(1222,74961702787801061480702072),(1223,4464580496828504981559),(1224,1013431976446140575),(1225,13208337187768711176199),(1226,93094409409319595300790308),(1227,123153691910240),(1228,1477295583722545222),(1229,572004987136368669),(1230,869298644079050780),(1231,66527433064456),(1232,136347764326487),(1233,1134976381840236629),(1234,18858582120),(1235,3088665),(1236,544992731664138248),(1237,1482849),(1238,16711139412),(1239,123709555335328),(1240,127558852468911),(1241,1013430327178428575),(1242,66527433064470),(1243,1071984270166909129),(1244,1477237857751474246),(1245,1261144248528338976),(1246,13208765033582005379173),(1247,123709957972128),(1248,1878060425221546037),(1249,8302007724501754192031),(1250,1535786853541388341),(1251,20736901142),(1252,16644571233),(1253,468400751941779464),(1254,109959283744840),(1255,109959619485801),(1256,98964167204916),(1257,10920940922627049316388),(1258,66527433400352),(1259,106114751381520),(1260,1396146124410372127),(1261,104465886789671),(1264,972895730502393991),(1265,89467521238471770718371848),(1266,1387177408263913501),(1267,12886376503),(1268,869299194304913553),(1270,16980082861),(1272,544994935519879221),(1273,15348159500319019548710),(1274,70126220906306276918108296),(1275,8523368657784785150088),(1276,623991906020791995925701984413),(1278,238051045842994),(1279,235847391821832),(1281,1135032458946576481),(1283,574473094970082798742581878982),(1284,65289669010057028514799751),(1285,963857187447693335),(1289,8302007724501753921695),(1290,1035950524204638342),(1291,99135754586077220420763656),(1294,56826646987983072070380302455825514500),(1297,1062977070509400240),(1299,1013428677844263113),(1300,1121512868400496694),(1302,1540278906820018231),(1303,3088695),(1304,1044962121103048879),(1306,9187455929888497270838),(1307,20736819208),(1308,22817710147),(1311,1860038328989499447),(1313,123709958054089),(1314,972894630990553221),(1317,1071984270166843593),(1318,1013428677843878047),(1320,1531279404348096585),(1321,123709018079327),(1322,139104060186781),(1323,25233924197),(1324,1860034480363323447),(1327,4501446951832616607794),(1328,1121520016703283359),(1330,1396185707164639263),(1331,1013431975909269661),(1332,68009715161141307633746065),(1334,169328817692725),(1335,1261048029784490001),(1336,1387177408264028189),(1337,25233924169),(1338,8486529194685113376822),(1339,125352782274665),(1340,7121298999746992775313),(1341,14905446626656480772125),(1342,123709554950289),(1343,1013427028107010208),(1345,1531292599292977237),(1346,169331569106994),(1347,153933574184968),(1348,25233924199),(1349,123709353959584),(1350,1013428677374386333),(1351,1013427027637182621),(1352,86871887847441),(1353,423386199433150495),(1354,1026919679208005684),(1355,7969952820925856006277),(1356,1396163717401862197),(1357,1540300897388216351),(1359,10920940921526195453960),(1360,1540300897656692758),(1361,1396172513494884405),(1362,153933708402696),(1367,170980836548658),(1368,3726490030009248694294),(1370,123158188204128),(1371,15237474523479968129046),(1372,25300221960),(1373,16643448885),(1374,262463237744594295481530769412),(1375,3468379732013882802198),(1377,123709958062285),(1378,1013431976244912329),(1379,463926290647785494),(1380,8707899145068238733486),(1381,153937466613768),(1386,12886392885),(1387,14093884489946221928510),(1388,123709554950225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749552,get4 s2749552 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749552 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16602e80590b49 0x1dde079817502a9 0xcd619a832f0b4d 0x22543eac36f10d5) (w 0x24564e8877e90d7 0x15c444a8a950efd 0x109409749dd8aa6 0x12da4efc7c90eea)) (q (w 0xa1c39644b78656 0x27741ed892113d7 0x343b3842507b2 0x15c444a877f0f92) (w 0xc7404183a087b3 0x1dd41ec807a93bb 0x1ee2b888950efe 0x277c03d8a2706f1))) (q (q (w 0x1e0c3e48775084a 0xf661208a7880f7 0x15c444a80030efd 0x1384261407b80f6) (w 0x1f2612088008987 0x1ec3c085890fa9 0x1ee03d81f68fab 0x1dfa400c56110d5)) (q (w 0x21da2bec8010afa 0x11ec1bc48019296 0xe941cb437988ee 0x9ac0258152872f) (w 0x29bc377404b8226 0x277e23c840890d7 0x27be06780d50b49 0xff41fd83930ad5)))) (q (q (q (w 0x27ee1a581388ad7 0x201a500c589102d 0x280440a4a058b12 0x28362c4868e9403) (w 0x283e2c6858b0f55 0x4e2508c58b1041 0xdc4094139869e 0xb41d0434f9006)) (q (w 0x1b442ed8866805b 0x181c1f683fc9433 0x15bc1fe46078c92 0x1de0fc80768c93) (w 0xed20bdc17b14d1 0x109418b43b589de 0x285e26c8a16862f 0x1dda3d9c4d70f65))) (q (q (w 0x135c4e9477785ae 0x69e26881a693a7 0x14023b6c2f90ed9 0xbe407045018462) (w 0xbe645282fa81c3 0x13f427d822f0f2d 0x174c0e4875a845f 0x15ec1fd42fb8002)) (q (w 0xbec452888910b6 0xfac121865704c2 0x6844a144fd81be 0x213427e879e8eb7) (w 0x15d401b8783108a 0x161417d81d289fb 0x224c45e861d114a 0x21d43a741d381be))))) (q (q (q (q (w 0x101c244845f08e2 0x132a17dc03707ee 0x2502016c50f005a 0xa34135828b023e) (w 0xd6412c81a50a46 0x12cc5118191047a 0x5640e68994834b 0x9ac06688570202)) (q (w 0x694288852f0a46 0xff4181802d0812 0xbec205867f0bb6 0xfac20388a51112) (w 0xdc3c083e3099a 0x139411e8882834b 0x103c20580cd12be 0x16442c481a50cf2))) (q (q (w 0x1324262832b0342 0xfac01b84070ac2 0x4266855b07c6 0x12c3a441a588b2) (w 0x2a1c080872901b2 0xdc38582f300be 0x139629185d304d2 0xdac259802700d1)) (q (w 0x139444483fd0606 0x130411e824106b2 0xfac0d08533097a 0x426689fb07c6) (w 0x9e01b81a508b2 0x1d221b5c0370341 0x12f624488750d02 0x46e151811b107d)))) (q (q (q (w 0x2443a480e50081 0x111c2dc867b08f2 0xc5419c86430816 0x65c0e684f910f2) (w 0xa2c146825904aa 0xdc3ed8841094a 0xe4c452827d0872 0x22241f583fd07f6)) (q (w 0x47c4cd87488083 0x46c394829f0082 0xdac16f852305f6 0x6ac1ab8561114a) (w 0x143c204855b0f02 0x14440f58459006e 0x426689b1004e 0x117425e4041834a))) (q (q (w 0x6842c8811b0e52 0x10240f580410ba6 0x101c013850f0a22 0x26c42b0803707ee) (w 0x9e22c8001099a 0x106244803f0935 0x982013c589004d 0x37c0e98657038e)) (q (w 0x1e743c082430002 0x129401b85891082 0x9e2ad80270aea 0x13341528a4b12f9) (w 0xb2048c0270002 0xf8c048831b0ab6 0xfec14e856e8123 0x39642687830e56)))))) (q (q (q (q (q (w 0x220a08fc4351185 0x1ee408d81eb06b2 0x21341f1856103fe 0x426689b1006e) (w 0x275a048c0270122 0x176c0e68a23150e 0x1ee433a80e50a06 0x165c49c845b023e)) (q (w 0x156c3c180910e56 0x213400084cd07d6 0x13f2048c037004e 0x9c04884a50ab6) (w 0x24623c893a804f 0x20e2072c5891075 0xdc000802709aa 0x71e22f8a66834b))) (q (q (w 0x426a80271075 0x20ba013c1a50b12 0x22ec16941a589b6 0x9c53b8000839b) (w 0xbd4150848683a7 0xe040c189f914ce 0x6920ffc53b0a2e 0x401b81d30b12)) (q (w 0x7dc3c14027804e 0x74e26f87a4834b 0x9c2c484df0fe5 0x44e78001006e) (w 0xc6c1e94001804e 0x12d418b84c3013a 0x20ec15b8830813b 0xf7c1eb875e84fb)))) (q (q (q (w 0x202c01b87fa854b 0x21428b83a085f7 0xa0413f825e810b 0xa0621d868a84ff) (w 0x754106801b0e99 0x90c0d985831192 0xb0a18ac1990942 0x98420683ab041e)) (q (w 0x217c42e8a2d1532 0x4d2161c0df0486 0x103422b844b0366 0xfec4bd8261145a) (w 0x1744444885f10ba 0x90c06f83eb0ba6 0x22cc10882ce826b 0x24fc312864b0fd2))) (q (q (w 0xeac3f58893067a 0x6ac0d981c50656 0x21741308a2d081a 0x90c1f587bb10be) (w 0x4d4080805b1056 0x37c3f680370fe6 0x71432b8862859f 0x19ac4498a850ad6)) (q (w 0x40402d82cf0c3a 0x1fb412181351056 0x1fcc06f83eb0f76 0x16c08041c5806e) (w 0x714139876e80b7 0x7163d280010fe2 0x1d22167c47b0f89 0x21f218dc47d057a))))) (q (q (q (q (w 0x20e218dc31b084e 0x137454f4339868e 0xdae2a78804867b 0xe4e44d85451155) (w 0x103c18783ab0501 0xaf4456873310a6 0x37c42f885d1166 0x205430e862507d6)) (q (w 0x247c417831b1126 0x1f6c420854d112a 0xa062a788050912 0x153444a88fd105d) (w 0xc6e303833e857b 0x201414082bd0fe5 0x21d452642818a9e 0xaf624480d70e92))) (q (q (w 0x18b42ff891f13a5 0x1e0412182bd04c2 0x12fc40a842704e6 0xaf60d982810f6e) (w 0x20bc44a82431561 0x248219fc1b30a9a 0x20543a481fb00a6 0xcfc06680df01ae)) (q (w 0x1edc15e87f30862 0xfac52c40538502 0x224c19588150c3a 0x247c40284eb009e) (w 0x10c42a78399112a 0x14e029883904b6 0x225441788fd06d5 0x14e02987f30a9a)))) (q (q (q (w 0xfac3e688691139 0xfac48687b28503 0x11ac23785a6857b 0xdae48d879c867f) (w 0x20bc46581990725 0x20141f588950a9a 0x1fcc213842d102a 0x19d42a2859e8727)) (q (w 0xeae0cc87051136 0x10d64448855110d 0x26bc3a483e113bd 0x584385849f0932) (w 0x6644e5850102b2 0x1374031826f0f02 0xe4c48d87f3105e 0x1ca221cc0530f3a))) (q (q (w 0x8c414a870b0c6a 0x18c13784390f02 0xe4c48d882f0fe6 0xe4e2a680530f3a) (w 0x1ca421cc177093d 0x1edc1f1805f052a 0x20bc137878104e2 0x14c3ce84310a9a)) (q (w 0x93438542958726 0x9361c98431052a 0xce214ac7550725 0x288c28187cb0892) (w 0x213416082e5044e 0x176431d8149102a 0x188c31288a50d3e 0xf8c39486bf08ea))))))) (q (q (q (q (q (q (w 0x20bc2a7826f0f02 0x1d240b0891f0a9a 0x10c413887b7049a 0xe4c27880530f3a) (w 0xb940c0829485cb 0x2a143568244852b 0x17ec45288550d4a 0x128426881d90bfa)) (q (w 0x210419583471072 0xa434442e58fb6 0x18f414982e5128e 0xf8c4f0884d0582) (w 0x153c402826f0f02 0x58448f854d105e 0x8c402f824d0e92 0x9c43db82950e16))) (q (q (w 0x13c4029879d0862 0x1e6424a41618726 0x174c2e888a510ba 0x58440a80d90292) (w 0x1e04417824d0e92 0x9c4137854d0f6e 0x10c4029879d07c6 0xb243a440538726)) (q (w 0x14c00088488293 0x208c2c7884882c3 0x208a118c84d02c2 0x832126c16111be) (w 0x5cc411420d8622 0x5ce3c088e502c2 0x208c13988df0f6d 0x586118817302c2)))) (q (q (q (w 0x8c40b082710f39 0x169a0b0c24d0f6e 0x10041fd83ed07de 0x8c6164898282e7) (w 0x1dca126c6ad0d0d 0xa4e40a83ab0aae 0xe9414ac4570459 0x17ac473840109ea)) (q (w 0x176c32988b302d6 0xb0618486a30d42 0x100452885430af1 0xb0418484dd05cb) (w 0xce63e1880f0912 0xffa14ac44b0529 0xc24183839105c2 0x168c03c802085c3))) (q (q (w 0xb841e886650b8a 0x9bc3c780d1052a 0x239c0b3803d074a 0x4040b581950bd6) (w 0x176c3018651020a 0xc2426e86750ce2 0xeac3b9843700c6 0x10cc24482930582)) (q (w 0x1f0c40783f706ae 0xfdc1ab84330672 0x9cc3d440218526 0xeac3b984370042) (w 0x1bf2010c3f706ae 0x4140b5815914fa 0x26ac40480630042 0x1e62ed83ab0ee6))))) (q (q (q (q (w 0x1e433a86a305c9 0x1e6149830909ba 0x204a0b3cad90bd5 0x1b3c2b1819584e6) (w 0x1c740c181670ca6 0xc2426e840108b6 0x1dcc4d588090526 0x1e43d480210756)) (q (w 0x150c183824c8043 0x295c0ca416789ba 0x1ea401088890d92 0x861d5877300f2) (w 0x1e607f856d0209 0x656102839f0a31 0x189a102c23f0471 0x26e211cc56106de))) (q (q (w 0x5f4545423f89be 0xa4e11c8914849b 0x25612083e70129 0x69214ac0d90821) (w 0x1da411c877f001a 0xc3ba41a58526 0xe11c877f034a 0x1da20d2c57d0f05)) (q (w 0xa4e11c877f13a2 0x27aa160c05d06c5 0xa4c24d815902fa 0x1d9c11c877f034a) (w 0x21ac38942e18006 0x144c0c6851b0f92 0x16242a087810b0e 0x1cb416480d71306)))) (q (q (q (w 0xb8422f847d06f2 0x1b1c31885db0dbe 0xa4c0d285630da2 0x1dfc3c180030ece) (w 0x1dfc3c183b30472 0x11dc1d940038472 0xa4e0d282390efe 0x1dfc0a5855311ed)) (q (w 0xd8c0fb81a50472 0xa4c2b186cf0ca6 0xfa409186ef00c2 0x6943b780030786) (w 0x1ec3c182390efe 0xe3c182390efe 0x1dba03dc7d50f05 0xc11c877f09be))) (q (q (w 0x57c4d4400380f6 0xeec026407b80c2 0x24445178a88809b 0x158c2a9806a8247) (w 0xa3442d88a50d92 0x225c006878f0ac2 0x295c4fe86d08297 0x1e3c121814b1016)) (q (w 0x155c001414b801a 0x202440a814b034b 0x16442c785890f52 0x94413d414b902e) (w 0x8601087f683ef 0x8e64aa892d001d 0xd6213dc0df1351 0x10844ad42938226)))))) (q (q (q (q (q (w 0xb962c5883085c3 0x25ca19cc58d0f59 0x162c0b0424b8496 0x584402436f806e) (w 0x9cc0014379902a 0x2a1410681a68727 0x17c30a41a78486 0x57409d81e2841b)) (q (w 0xa6c2328261081a 0x90c42d80df1532 0x176c31883eb08a2 0x19ac42e86750b76) (w 0x162c3cf413b9506 0x9c447182df0276 0x1cec17e86fc83c7 0x217c2ec8a6502da))) (q (q (w 0x16fc449861d0c4a 0x1bf217ec0370aa6 0x33439d80550132 0x3fc336810502da) (w 0x1c7431281690bb2 0xb9c17182b304aa 0x205c17e828d05da 0xde424980370486)) (q (w 0x9c4278848903c6 0x162c03283788133 0x2640f1c8070fee 0xb9e2c588388133) (w 0x26217ec58b0f39 0x83204cc3930a9e 0x13dc0f982c70ea6 0x160c557831503aa)))) (q (q (q (w 0x664268886f1086 0x280c0eac1b30486 0x20c20f9c2fd05be 0x836403879f034e) (w 0xbf61218aaf1545 0x83205ec0bd088d 0x15342a7854b03e6 0x162c41d41f384e2)) (q (w 0x13c2a581f31072 0x2661c9809904e2 0x1fca0f9c2710f15 0x63a18ac54b1152) (w 0xba415082d90a22 0xb6617689f8831f 0xba65388909150d 0x209204cc0990629))) (q (q (w 0x2643fa84671122 0x1e4451a8890862b 0x206a1cfc09904e2 0x153440c81d5009e) (w 0x153440c43b385be 0x90c0d98261155e 0x23c454243bb81be 0x20640df83eb0656)) (q (w 0x153c2a683990ff2 0xecc40483bb1036 0x168a0dfc24309e2 0x1f42f786b7016e) (w 0x5c412083e7012a 0x20ac080805f0dfe 0x4d438f805b10ce 0xfac39e88231186))))) (q (q (q (q (w 0x1fe406f8787006e 0x6fc214842f1012 0xe7c121877d103a 0x26416f82710aea) (w 0x1f9203ec3150726 0x10b421387e3038a 0x153c3f1409585be 0x26403e87e7038a)) (q (w 0x293439b41bf85be 0x2a1430e885f14ca 0x6fc3f2854d0fd2 0xc541c98243012a) (w 0x25604c807d0fce 0x7ca04cc19913c9 0x29c203ec07d012a 0x25606b8243138e))) (q (q (w 0x174442f8a650fe9 0x6fe0ac80d701fe 0x1c6437c894905d1 0x6fc39b817502f2) (w 0x1f4138878b0486 0x6fc2a587f2837f 0x5b40bc86f0837f 0x19d42d085db0d96)) (q (w 0x4ec2288a8307d6 0x1e7a0e2c15905be 0x8bc01f813508e2 0x3fc2d085d308b6) (w 0x9440ac83eb0ea2 0xb2438041f382a2 0x5f438d8739053a 0x1fe43c688070306)))) (q (q (q (w 0x7140f141f383e6 0x20220e2c07d03e6 0x299439d817d0b16 0x95c30e885f102e) (w 0x78e3c785bf0486 0xfac433815d0269 0x57643385d10486 0x152c1bc81c503c5)) (q (w 0x27920e2c07d0a9a 0x1c540f1c5030a52 0x7ce0cc81831446 0x7cc3c8858b0419) (w 0x13c43c9879d0f2a 0x75410641f385e6 0x8be172820d85be 0x35c38181790e81))) (q (q (w 0x18942ec80ff02da 0x5641178827150a 0x27fa117c243009e 0x1c0c31280d700be) (w 0x5f40c28a850e82 0x90c0ac88271036 0x29c444289d885cb 0x60c0be87210e7e)) (q (w 0xb940d9820d1032 0x836121804f045e 0x201441781a71071 0x71402781f3041a) (w 0x153403e81bf0a96 0x1f61c9854f04e2 0x54a0dfc47911a1 0xa0a9c155077e)))))))) (q (q (q (q (q (q (q (w 0xd1c014415584da 0x14ac29c41c589d2 0x14aa0f9c3e30ae6 0xbac24f420d8ae6) (w 0x26a2117c3e3084a 0x33420a860500aa 0x2c28b81eb07ba 0x15cc24f847702b2)) (q (w 0x133400381c11486 0x7061f18425038a 0x7cc0e0820d0a6d 0x7061f18425038a) (w 0x7ce4e086a70945 0x8361c7883b1062 0x8320f9c1f3105d 0x836195841513b6))) (q (q (w 0x24f441d89bd1061 0xe8428d80230b12 0xed41c7831d0a6e 0x8e1f18425038a) (w 0x1624172c9c11061 0x1a9436480230a06 0xed41c785630d8e 0x8e1f18425038a)) (q (w 0x1c2c18ac05f150d 0x1b442ed80230e52 0x2c1da838f0ac6 0x7140018a4308ee) (w 0x2a340f482f5030a 0x340e083e3084a 0x127a011c22f04da 0x15cc01181c185e6)))) (q (q (q (w 0xba011c3e3084a 0xbe2c48817004e 0x1ac00084db0ff5 0x1fba117c02f0996) (w 0x1b4414e83998332 0x42b1871b0ff6 0xe7c01784ca873f 0x1fea017c22f0296)) (q (w 0x27c4405422f93e2 0x9e1178027073f 0x7fc0998293090d 0x9c266838f05b2) (w 0x26fc4ee802d0a06 0xf8c01781830106 0xde418e838106fa 0x9e128800d0046))) (q (q (w 0xb60a580011409 0x121a013c02702a9 0x9c017cac5049a 0x9e011837d0702) (w 0xd5401284e91299 0x1c1f18a97080a 0x2aa041c3210856 0x16243a441338686)) (q (w 0x1b2406c82e503ff 0xc5008563010e 0x14641018033018a 0x13341b28503032a) (w 0xbcc29c853712da 0xee424e817d030a 0x291400383e3142a 0xc840418133001a))))) (q (q (q (q (w 0x2a4437540338856 0x21e06c881f0206 0x176c04381ff0e95 0x52c02a85630da2) (w 0xda426689c3001a 0x20c01980290f8e 0xf8c2158a450642 0xb601683788053)) (q (w 0x9c0148033801a 0x288a011c07d0046 0x2314204402789de 0x207c4814029801a) (w 0x20c2c4872a8107 0x20e2b186d10bb6 0x20c3a4845d0e51 0x1542b186d10bb6))) (q (q (w 0x341b38369099a 0x20e547842b07c6 0x20e441786d30005 0x162413e40878aba) (w 0x1b2442a808702aa 0x73426684e90ac6 0xedc0418303063e 0x3424e8a13077a)) (q (w 0x267a041c42b07c6 0x1b442ed80ff0166 0x56426680878ac6 0xb4c292838e8167) (w 0xd9c1a28068818b 0x21c062831f0712 0x56421583e3001a 0xa40be81850166)))) (q (q (q (w 0xa601980290106 0x20e0de84c112c9 0x100c05f80cd10ad 0xd2c1c38069129a) (w 0x127c0ac84c90656 0x20c3b0844508be 0x23fc2ac800d05a6 0x1462041c3e30856)) (q (w 0x20c295856503ca 0xe141f1800d05a6 0x93447f80b30ab2 0x10ac1f18029093e) (w 0xa6011814b0066 0x3bc1f2830106cd 0x13544da408381ea 0x2ce5068688810f))) (q (q (w 0x3bc4a381fb0681 0x106400740bf884a 0x31621280f512aa 0x31400680bf0165) (w 0x4ce23b8a42818b 0xa601180c50051 0x14dc28185890419 0xbcc175826b0982)) (q (w 0xdfc05d8003128e 0x2784202855d0ab2 0xf8c562894f0632 0x2782062c4b5084a) (w 0x145c56441cd884a 0xb4429182d506b2 0xe3c0f941ff86fa 0x140c2af80c5096a)))))) (q (q (q (q (q (w 0x86426083b50a6e 0x6ac4a3832b001a 0x7fc136800304d6 0xdfc07783e3084a) (w 0x20e2062c4b5039a 0x1094221800d01ca 0x3d4077837e81cb 0x223a062c0c501ca)) (q (w 0xbc01940e58856 0xa41be8381018a 0x1fd2011c07d0046 0x34014c7f30b12) (w 0x113417140238046 0xce4e687e6805f 0x5d411b813106b1 0xce0118032818b))) (q (q (w 0x148a07ac0650295 0x4c616a82e313da 0xe3c2c787651031 0x73601181550aa6) (w 0x20c441d819900cd 0x19e2a98155039a 0x13a429789b701e9 0x1ae035839e839b)) (q (w 0x107c222814d0909 0x1ac1a384c904d2 0x140c22c81cd05ea 0x19427485530b02) (w 0x1f40338907107e 0xcc09881550046 0x1ae27489b080cf 0x158c364858f05c9)))) (q (q (q (w 0x19c035838f02aa 0x160428180330aa6 0x1ac0aa80230c6e 0x140c019855300ce) (w 0xe6436840678b02 0xa341c7875d0ac6 0x131c1a380f480d7 0x1ac27485270376)) (q (w 0x19c019802305c6 0x1e12019c55302aa 0x1ae3cf80678b1a 0x1eda07ac2690839) (w 0x109c09741318b16 0x736192800a829b 0x20220f9c0531045 0x1ae43d54203806e))) (q (q (w 0x8662c68806841b 0x1cc43d4899b0e2d 0xff2117c58d0f4e 0x1e4c47c88d511f2) (w 0x9f61f0849e84db 0x1fdc149c3ab0fc9 0xeac3d242d99016 0x1c82171c7ad0f4e)) (q (w 0x20ba172c7190756 0x26ac001431d8756 0xc961d587e6863f 0x20942c6854b1045) (w 0x1e4413887ab0683 0xd162c681f28687 0x1fda1a5c26f0005 0x163417143558a2a))))) (q (q (q (q (w 0xa4e149880a86cb 0xc2a7854d06c9 0xda6138836584de 0x10c40e2843901f1) (w 0xe26003800907c6 0xeac39b436986d2 0xe661f5868c871f 0x1c5c33b86f308b6)) (q (w 0x70c37682710b1a 0xf8c21881c501f2 0x153c138836906ca 0x1e0038009019a) (w 0xc13a83ab00f9 0x1e4c3c685510013 0x1e2a7854d000e 0x1e003854b00a5))) (q (q (w 0xeac3fa41c38f3e 0x1c1a1b2c83104eb 0x205c312872b07d6 0x1fd444582590712) (w 0x9a43dc83ab052e 0x153c40384b504e2 0x20c413780030332 0x1c0e1854b00a6)) (q (w 0xa5c30540078a9a 0x1d2c1d5807d0f72 0x26043598199102e 0x152c0298831100e) (w 0xc003854f0a9a 0x220e1c79f04de 0x152c029806704e6 0xd0c2a7878d0386)))) (q (q (q (w 0xd42004c54d0f26 0x127a139c05110fa 0x8ba07cc0f9029e 0xca41b880690302) (w 0x3b42438381093e 0xd441f1827301f2 0x1982034c05104e2 0xd1c32f86690756)) (q (w 0x144292806901de 0x159c26484c500a6 0x1c2a7854d0a96 0x139c13780030386) (w 0x19416c400784d2 0x1c00440518006 0x16341b240078686 0x14417180530013))) (q (q (w 0xc2a7854d06aa 0x146138834304de 0x191c2d2844b0e89 0xcac41583fb0816) (w 0x2ac42e85d91166 0xc0c188861d0c4a 0x15a4498864904b2 0x2a4a034c19907d6)) (q (w 0x12540ac848d08be 0x1ec4034829d093e 0x16343d386770f42 0x14c2a783e30006) (w 0x153419c84310a96 0x29f2034c54b00a6 0x5ac082870d02b2 0x18941b885d900aa))))))) (q (q (q (q (q (q (w 0xa5c32482590606 0x205c3dc819907d6 0x14c0348831100e 0x1441f1854b0862) (w 0x9bc001854f0a9a 0x14613884e70686 0x862034c38f0e7d 0x14c22182e30012)) (q (w 0x153402884270a96 0x9bc001854f000e 0x14a003c2710686 0xd5c2a5807d00d6) (w 0xa004c343000e 0x153c3c6878b0756 0x1c2a680090f26 0x1e7c2c580078aa2))) (q (q (w 0x242a5879c8013 0xde413888e88013 0x1c2a5854f0012 0x1c0b780f480a3) (w 0x1664171406b8012 0x159c03584c9068e 0x9bc001854d04e2 0x139c003854f0012)) (q (w 0x1ac264400780a2 0x1442738429068e 0x1441d587f280a3 0x152c003882f100a) (w 0x9bc001854d0a9e 0x20c22140078012 0x5842cc813a8013 0x112c1614051806e)))) (q (q (q (w 0xddc2e8819308ae 0x96c2ba889d119a 0x37c01b816107d6 0x17c257870c80d7) (w 0x574218810102b2 0x117c03587f5026a 0x37c02888e5104a 0x205c01b8161108a)) (q (w 0x20e00385510006 0x9d4055c54d1061 0x3be2a8800281db 0x96c02740ed81da) (w 0x26b404180ed000e 0x3a41998410809f 0x3a62c6804e8107 0x1fe2076c58b009d))) (q (q (w 0x92c13140f58406 0x3e612d857504be 0x282a09ac2230161 0x84405413b81be) (w 0x53e0c0827c8043 0x7ca0aec3c30bd5 0x152c098416b8a96 0x70e1d5881882df)) (q (w 0x80e31785d90201 0x984111c8611139 0x15d430481b10476 0x20620d8c24304b6) (w 0x5f4526422f864a 0x35c1118a648497 0x9a6507804e8447 0x3bc12889e7000d))))) (q (q (q (q (w 0x1e92137c35700fa 0x166403b806100fa 0x177c2e181110afe 0x36c00b8005122e) (w 0x22fc09580d701a2 0x179c36e810501fe 0x115431285bb0bb2 0x96c2ba8a71053a)) (q (w 0x3bc13780070486 0x18c3f9400582d2 0x232a00bc54b04de 0x201400b87e10a9a) (w 0x16137854b000a 0x1fdc39c84271499 0x223403440178ff2 0x5c2a68293045e))) (q (q (w 0x41406680d702b2 0x18942ec826f0202 0x152c00281f314e2 0x5e00380ef0486) (w 0x4b42e3805f00ed 0x96c2ba80fb0476 0x29c431285e7053a 0x18c03e40698486)) (q (w 0x153403488f511b6 0x100429f801b0c42 0x1764137845b1186 0x90c53886251166) (w 0x1f8a00dc00701de 0x9bc00b801b00c6 0x153c2a5800503e6 0x9bc18e87f2800b)))) (q (q (q (w 0x153c077854b100a 0x6e07680178a9a 0x1a606b8a4d0e7d 0x293439f8a65009d) (w 0x1a444e85d110be 0x109c07780070756 0x9bc11782e50306 0x1a62a680ef00fa)) (q (w 0x1de034854f0ff1 0x153c1a689591225 0x3b6213818312b6 0x1dc076854f0e35) (w 0x3a438b406980d2 0x564336848c80ef 0x53c44c40e98932 0x11dc39889770cda))) (q (q (w 0xd342c680e908fa 0x1dc21380ef000e 0x13c034854b03e6 0x152c13481f280ef) (w 0x1400d806900ee 0x1f942a78020800b 0x162a6826f000a 0xfcc05c81410219)) (q (w 0x23340cb81890eda 0x2174304860d0bc2 0x217c13081ad1532 0x29c200dc24301be) (w 0x27042fe4021946e 0xa740ad887e80d3 0x40431f840e80ef 0x15242ed86791166)))))) (q (q (q (q (q (w 0x1ffc1f5861b0c32 0x37c12184fb0a9e 0x2e600280ef000e 0x3a60028313000d) (w 0x90c53884410035 0x229442f8a99058a 0x3bc07485d30ba2 0x13c2b480b9000e)) (q (w 0x1c3a002c005002e 0x5c137800500fa 0x14645114005809e 0xb4c45c821b03ca) (w 0x582003c3e3140e 0xa00bc037126a 0x108c458401b8556 0x17602e8100809f))) (q (q (w 0x127a03dc0d700f5 0x12a412b40b9884a 0x1b442dd85450a86 0xa074c6c91112) (w 0x156c00140ed8aba 0x436153800281f7 0xa088c2b50005 0x9440f4414190e6)) (q (w 0xe4ce80028313 0x1ff2063c251018d 0x118a0d6c803000a 0x64c12c41e581b6) (w 0x96410387d283d3 0x8be0308a86840f 0x90c13082c71579 0x9462a184b88477)))) (q (q (q (w 0x16d2134c9d300f9 0xb7c33b8243150a 0x9441fd426f8726 0x188c2ff826884a3) (w 0x9ce16281f084d3 0xe4c1218aaf0b69 0x9ba13ac2df0cee 0x34406d81f104d2)) (q (w 0x9d44698261058a 0x90c3e1880f102e 0xb7c33b81b30726 0x20320f8c005101a) (w 0xb7c33b800504d2 0x9a4139881684d3 0x234c13080d101b6 0x1f0c407861d10be))) (q (q (w 0x19dc0d983930486 0x9a6002880d05be 0x249c07582130bf5 0x11040d9880b0b7e) (w 0x2054134854d0486 0x203416f867703e2 0x7c603e8393000a 0x8ea101c20304c1)) (q (w 0x65c0c988d3058a 0x217c2ff89d30427 0x27d211dc61d0c46 0x60c3934261884a) (w 0x256c358849e84d3 0xfd2137c21d084a 0x11dc3b04273948a 0x153c2c4882c84eb))))) (q (q (q (q (w 0x15644188555105e 0x153c14187b484fb 0x8a141c5550f6e 0xbe44f9429386ae) (w 0x7fc13584d10356 0xa4c41688370942 0x153c1ed8559053a 0xd1c19580bb01da)) (q (w 0x2ee07284250d3a 0x2ec153c0231091 0x2ee2a7855506ae 0x13c05d80230e4d) (w 0x1c9a027c54f06ae 0xd5c01187d9148a 0x2ee138842513c2 0x341388357054d))) (q (q (w 0x17f40ff89e2854f 0x17c0cc82f90016 0x1c242668477082a 0xf8c47f894d092a) (w 0x15644168573068e 0xa9c05d80ed053a 0x1f641908405004a 0x9c421289e10526)) (q (w 0x941f18a96804b 0x10944f082930fb2 0x13c05f402584e2 0x14244254025804a) (w 0x1554141854f0f82 0x15543444025804a 0x15542c48838809f 0x9d41e940bb9076)))) (q (q (q (w 0x2ec41b40bf8ae6 0x2fc18c83170a9e 0xd24504841c8177 0x4243548800817f) (w 0x514316819d0216 0x299406b815b117a 0x16243a487290592 0x2b1a0cec243099e)) (q (w 0x6760ce874b01ae 0x6740a3c1470f39 0x304059419d8aea 0x2fc0728555148a) (w 0x2ce21283db0632 0x30620e8a97018d 0xcac0ce847d1589 0x15541c580250182))) (q (q (w 0x10941ed827d01da 0x2ce05980bb01ca 0x16343a3824d0f69 0x29c430e885f14ca) (w 0x1e6c13987270486 0x9405988491096 0x2fc076854f0aaa 0x39421283db0632)) (q (w 0x2cc22f8ac48167 0x2ee0fd88d88167 0x94212823901ee 0x11f43b040258166) (w 0x2f420d4025804a 0x15cc012801108ee 0x26fa012c4250166 0xdc0b040b382ee))))))))) (q (q (q (q (q (q (q (q (w 0x1ed42aa81a0817b 0x1eb205fc7b9000a 0x29940d240c18ab2 0x158c3db86d10c62) (w 0x1eb2063c7b90b12 0x1ed426d81d3013a 0x71400440e5800a 0x1eda004c4e9084a)) (q (w 0xf3c2c48227087e 0x143da84c90356 0x64406a818a81ef 0xc2c28784b3113a) (w 0x285c1af87ad0606 0x1a1405b80f70656 0x176c25a87a10272 0x1b3c32986d10c06))) (q (q (w 0x1e9403187b90ac6 0x31c3c283df0012 0x1cc423b897701ca 0x2fc3d3847b08fa) (w 0x62a05bc0050f6a 0x22740c880d5019e 0x1eb4181850f0966 0xcac00a8a1706be)) (q (w 0x12d43d080f7016e 0x194c36886030bb6 0x1e9403185630d9e 0x31c3c283df0012) (w 0x11f4398847712ee 0x1ee407280050f6a 0x5605f87a708f6 0xe9418d80d50201)))) (q (q (q (w 0x1eb446d85eb142e 0x1e94031801509c2 0x1ec43d083df0012 0x1e141c584b5080e) (w 0x1cc423b8977018e 0x222436885db08fa 0x158c36786530d92 0x2fc3d3847b01ca)) (q (w 0x290a004c0050f6a 0xbbc425401588fa 0x2fe22d87dc816f 0x31e45288890cb9) (w 0xfea072c19303bd 0x16ec45986dd0a7a 0x7c43d440f78c4a 0x52c0f8881282c3))) (q (q (w 0x1274057853882ef 0x24bc4cb8822833b 0x1b2c09d878e8343 0x2de05b88128277) (w 0x2a20e2c1af1309 0x23ba046c08d078e 0x2a636885bb075a 0x109c4a2895506a5)) (q (w 0x285a0e9c005070a 0x25f20efc363074a 0x1094097821d129e 0x288c178839c83e3) (w 0x7ee27483170a26 0x116212812f0089 0x253a0ffc5130ae6 0x7fc2b980450e86))))) (q (q (q (q (w 0x1940bb41ff884a 0x26420ffc1ff02ef 0x224a10ec42708f6 0x254438442138426) (w 0x8e6336815902be 0x9ce12d854d04ed 0x87439f822306c9 0xbec3fd882d0fd2)) (q (w 0x8762aa81ff04e6 0xb7c244887b0b79 0x9ce2aa834f08f6 0x11ec13982391095) (w 0x6b211cc555069e 0x8742aa83ab158e 0x69c3f5427381ae 0xab20d3c0050fc6))) (q (q (w 0xbf421380cd0576 0x1ce40be852d158e 0x69c1d58273035a 0x15540ff821d0472) (w 0x69c2b08aba834f 0x6b62b08276834f 0x244a0ffc4770da9 0x8761ef82a50756)) (q (w 0x69c48983ab0ebd 0x144c3a1849e8473 0x15342aa821d0472 0x2aec03e8427029a) (w 0x12aa0a6c1a702ee 0x692074c30901d2 0x7344b54177829a 0x77c0b341a78016)))) (q (q (q (w 0x137c3c4883107f2 0x134c4c74167908a 0x8762ca86b6839b 0x8e60cc88c10679) (w 0x12da139c5451509 0x144c29b841d0a36 0x106441d897d0942 0x4bc0c3820513ee)) (q (w 0x20941f1842503e2 0x434088831f1062 0x4462458684821b 0x1a5a0c3c58d0d1d) (w 0x1ada102c00d02ee 0xcc3e742758b1e 0x9f6344854b0fb2 0x152c3ec83d304e9))) (q (q (w 0x474344804f00da 0x9d61c3837f0706 0xa0e344854b1141 0x1cd414180150d6d) (w 0x158c368863114ca 0x9f434b8275099e 0x152c3ec85530cbe 0xe1c027806d023a)) (q (w 0x1a3c344838306fe 0x4762c7868e802b 0x47435b82050221 0xeac32f411d8d12) (w 0x5408e86d50a9a 0xdfc1c3804f0cd2 0x8d420b40158706 0xd2c18f86b7084e)))))) (q (q (q (q (q (w 0x1a241c3806d0602 0x54027838306fe 0x1b62c782ee809f 0x25a08eca830179) (w 0x13dc27f409789ba 0x8d627b8610840b 0x2582025c2db0095 0xfa40ce427582ea)) (q (w 0x77e26c81de833b 0x44213ec2830d1d 0x1a2413e86b702ee 0x1f62088c04f0fb2) (w 0x1a12027c04f0916 0x44434b804f02aa 0x13e5068015802a 0x92430a41118fb2))) (q (q (w 0x18c403d861f13b2 0x5213ec5630da2 0xa8413a42838b12 0x13c2a687d88527) (w 0xa962cb87d88543 0x5403e81870d09 0xa9c2b187d8854f 0x138a153c8a50d92)) (q (w 0x1f43ec85630152 0xa9c12c82970d0a 0x5426881990756 0xa86150865e8153) (w 0xc5c0d040a98152 0x15c417f83ab0cc2 0x1a6400287d9002a 0x19a2054c2a10152)))) (q (q (q (w 0x1f62054c0a90a9e 0x2a634780a90506 0x9c434c84bf0d2d 0x1a4c088800500fa) (w 0x153c15241118152 0x44600a81110d0a 0x872141c2270679 0x2a434980150002)) (q (w 0x672000c1110cd2 0xdc40248367142a 0x1adc00983e30862 0x13c434285990a02) (w 0x664268866100fa 0x1a642a6865f0756 0x19a400087d9000a 0xbfc00a80a90222))) (q (q (w 0x1a140c380148003 0x13c00087d90726 0x17ac1e18a668003 0x4e2b186cf0ca6) (w 0x158a00ac47f13bd 0x38c02c84df1572 0x2a8412d85750cb6 0x161412f404981be)) (q (w 0x12442f80df0a8e 0x1c2c03081008093 0x13e411884707d2 0x29ba02cc1810bc9) (w 0x3b41bc4061934a 0x117c4d2804e8153 0x205406f81f31092 0x208c00a804e81c7))))) (q (q (q (q (w 0x1241c5806d0e92 0x104420682c9065a 0x158c363885d147e 0x20544d285611082) (w 0x40400c8256802b 0x113c1ca84ac8033 0x210419b8559105e 0x20ba024c379102a)) (q (w 0x18240fa804f8ab2 0x94c02481b904fe 0x215431883791082 0xfc42a184110d92) (w 0x168c2fa85a5081a 0x21b400c87630fb6 0x1b442dd86c710ba 0x262440a89a50ac6))) (q (q (w 0xf8c1304019934a 0x44640885aa8093 0x1ec20c0c9530e4d 0x1eda0c3c83d00fa) (w 0x8220cec07d0a96 0x27141fd85470a86 0x147443b41b98332 0x7fe23d81fe83eb)) (q (w 0x12ca104c427059d 0x2c210ec50f0646 0x17ca021c0b50086 0x45c00040b58186) (w 0x30e0dd81bd03d6 0x45e0ea82bf05f9 0x91c470803b0315 0x664542819f0202)))) (q (q (q (w 0x1b2442a85bb0bb6 0x1b44301892700c6 0x67e1488a6c8077 0x297c12388e10c01) (w 0xfec283844b0aee 0x1a9434f88b30892 0xc4430e86230c4a 0x6644578259061e)) (q (w 0x2f41f584a109a2 0xcec0fe882a837b 0x154c0d041fd81ba 0x2062123c4db1032) (w 0x16ec121850d150a 0x16040d285630da2 0x1b442dd885b051a 0x94e12381a50ac6))) (q (q (w 0x160440c850301d1 0xcc3648855112e 0x15543fc87910ac6 0x10f2074c24704a6) (w 0xa3401987110612 0x91c2aa87f901d2 0x1e440aa82530f22 0x3a655a81a104a6)) (q (w 0x163c0d08555100d 0xcc45a424781d2 0xc7c26d83ab0332 0x6842cd87b90eba) (w 0x154c12380e90b1e 0x6cc3ab40338342 0x1b1c35286d10c62 0x6860ac89d481d3))))))) (q (q (q (q (q (q (w 0x16443fa83ab0349 0x432123c5911062 0x33402a86130d4a 0x21c4cf86c90d8e) (w 0x11f44be88a70ac6 0x4bc16f8a430ae6 0x91c0f88159084a 0xcc032814b100e)) (q (w 0x154c418883b03c2 0x11f415440878b22 0x16042998ac30a4e 0x1f2c29d8a07015e) (w 0x21c27483470092 0x91c21283e303e2 0xb7c2c888070aa6 0x21e032814b0066))) (q (q (w 0x1e32057c5431325 0x4363d38177001a 0x1e4c28185b10509 0x222442a855304da) (w 0x6943c585630d92 0xfec0578172825f 0x176c44486a50202 0x2a2436886c90d8e)) (q (w 0xc9a057c4d300c6 0x154c3d688db09b2 0x21c019810d0f4a 0x1e8c09741e1834a) (w 0x7840bb800d0aa6 0x4be0198087021a 0x1eb43d784d50ec9 0x290a0f0c0870aa6)))) (q (q (q (w 0x7840d240098012 0x1940a580870012 0x1bea004c033025e 0x1c540fd86f114ea) (w 0x154c02288ff0306 0x127c0048177001a 0x1940a584250ae6 0x1554019812f07c6)) (q (w 0x1161f4870a8013 0x1d6a043c4e10dc1 0xa1c43a412f8012 0x1e74091874883c3) (w 0xc7440241239072 0x2a244d3889c83e3 0x12fc3ce41fb9072 0x20c00c42479072))) (q (q (w 0x2a6410786c710ba 0x1b4431880df11f6 0x60c4df40198ac6 0x83e0c187788107) (w 0x44007800b0001 0x2401680328017 0x244b48806801f 0xa600480288023)) (q (w 0x92a016c9590015 0x240a3424b8842 0x1624143874a828f 0x14c41d7870a84a7) (w 0x21d43a482f50006 0x6cc440891d044e 0xcc244884d1072 0x1b44301863105be))))) (q (q (q (q (w 0x51c03180090ac6 0x4bc0d6802912ce 0x150c19789748007 0x1cac22d8939015e) (w 0x1d2c0be82f50036 0x89c0db81ef04fa 0x20ec0d989d31102 0x18c0018589108a)) (q (w 0x180c31880110066 0x1a9436488890da2 0x259c01485630d8e 0xe0a3812f035a) (w 0x924306801f0b55 0xf428f81ef0a8e 0x3a4440825d04c6 0x20e40d989d3039a))) (q (q (w 0x2224301884d1082 0x1b4431885cf0d92 0x183a00fc0630ac6 0xcbc0db81ef0492) (w 0x734074888104ba 0x211441d81b313a6 0xaec031801f0b12 0x18c400885750006)) (q (w 0x1b1c35286d10c06 0x259c01480090ac6 0x5240914003828e 0x7bc13e401f909a) (w 0x6cc4e98881036e 0x1624422883b0e96 0x180c3188063003e 0x158c36386a50da2)))) (q (q (q (w 0x51c4b380290012 0xcc007800308fa 0xf606b80608007 0xe0d680ed0005) (w 0xf64107828d040d 0x1c2c394824100c3 0x2be06a815f02b6 0x55c026c04d0ee1)) (q (w 0x2bc3a480e988fa 0x7ec4ea80cd02b2 0x50c4b3812f0012 0xc12d800f080e) (w 0x28e436885bb0066 0x4453986c91112 0x18439541238052 0x57c0ad870d13ae))) (q (q (w 0x3a43a5406181aa 0x1624066815900c2 0x18c091889d133e 0x101c0a18967025e) (w 0xcc001825b001e 0x28e436885bb0bb6 0x4453986c91112 0xf0429540618052)) (q (w 0x3a61f487c91246 0x57c0ad870b0e52 0x20bc28889d505d6 0xcc41c874911ae) (w 0x1b2442a89670012 0xb54014801114e6 0xb441ac82d70a46 0x48e097800300c2)))))) (q (q (q (q (q (w 0x56c38680e90e55 0x5644b7851102be 0xeac4cf85891062 0x148c1ac80630246) (w 0x4403082d505a2 0x259c014812f0066 0xb2030c00304b6 0xb6210895705c2)) (q (w 0x11c19e81970061 0x8b403c8645014e 0xe341cb837b0cb6 0xcc436087b3047e) (w 0x18c0d0802d0296 0x180c42e86a50ca6 0x1b4436386cf0bb6 0x1f6c42088390ac6))) (q (q (w 0x240198489109a 0x1841fb89670052 0xfc449b8a1c8063 0x294c023c84f0a8e) (w 0x8fc1c683c3072e 0xb40a583310f66 0x21143ef80610066 0x16ec01885891076)) (q (w 0x1b1c352885d0da2 0x259c2b186cf0ca6 0x259c01481a10052 0xe097800302aa) (w 0xc64d9847f0015 0x11f40ab83af013d 0x21043ed80af0e92 0x11429d4061819a)))) (q (q (q (w 0x1d241ac851102be 0x18416b82d10a46 0x22740d689b10272 0x130c36885db0b76) (w 0x7c453989d509c2 0xcc00784df0342 0x240148003025e 0x158c0718a18808b)) (q (w 0xa401984890032 0x83a00cc14b0012 0x138426489b104ca 0x62c0cc882f00c3) (w 0x1c2c19583330482 0xa54394805d0ec6 0x129c06c84710562 0x1f6c00184b5025e))) (q (q (w 0x180c2ed814b00c6 0x29cc363885d0da2 0x68401680190f3a 0x137c0198045109a) (w 0x89203cc0090052 0x83c29381bb0136 0xec027409b85ae 0x1f6c04d8729053e)) (q (w 0x1b442dd802d1082 0xa0c02740a78f3a 0x180c03c8749014e 0x29cc01686d10032) (w 0x11426f80630342 0xc09780090066 0xfa438640198052 0x57c4754045845e))))) (q (q (q (q (w 0xfa44dc870d0caa 0x22c29d832b0786 0x25bc29182650a22 0x26c412d8063041e) (w 0x174c022404f89c2 0x116c28180c70a76 0x13c395829d0b9a 0x441d5883109c2)) (q (w 0x1624001812f0066 0x6b401484df0032 0x26c565874a808b 0x642c48003025e) (w 0x176c0a581ad00c6 0x1140168a730da2 0x20c2001c0290066 0x1cac14f803b0ab2))) (q (q (w 0x29cc36885bb0006 0x162442287df008a 0x96c01484df0032 0x1ef41354003835a) (w 0xf3c36881ab0bb6 0x89c11e852314e6 0x18c26f812f0006 0x18c09081ad0052)) (q (w 0x1a1a001c02909be 0x10d40ef80cb0336 0x232c2f581e507fa 0x20bc420806309be) (w 0x38c00a40199112 0x12240a580df04f6 0xa403184df0066 0x4200ac009109a)))) (q (q (q (w 0x1b442ed86c90032 0xb42b186cf0ca6 0x240aa8147002a 0x4bc001803309be) (w 0x35c08040158052 0xc07d80148033 0x4bc0018154802b 0xec01e81468077)) (q (w 0x61443a87290e16 0x2424480150306 0x137c019812f05be 0x18c00c40158052) (w 0x3ec00988308033 0x4400c874b08fa 0x1b442ed8147005a 0x542c481550ac6))) (q (q (w 0x4bc001803309be 0xc4c0a540118052 0x51c39580110027 0x5542b186d10bb6) (w 0xc26f80150b12 0x59a008c029025e 0x18c22d81e501f6 0x1b442ed81470b12)) (q (w 0x194c36488551112 0x137c00a85630d9e 0x4a00cc0290006 0x4400c8807005a) (w 0x158c36885db028e 0x137c00a858902aa 0xa409780030066 0x1c3403d824e8023)))))))) (q (q (q (q (q (q (w 0x440be81850e96 0xc26f80150b12 0xe09780330052 0xf8c05c8a7f001d) (w 0x1d22008c0030066 0x1caa009c84d0cda 0x4c2c4874b012a 0x440be818302b2)) (q (w 0xcc0048023028e 0x46097800306ae 0x51c16f848903c1 0xc1ab80090046) (w 0x94c097803302b2 0x8c0a3800f03b6 0xcc0ac800306ae 0x20ec26a80b9025e))) (q (q (w 0x76c1f1801f0b12 0x240118147001e 0x4bc00183570066 0x127c179853a8027) (w 0x13a404e83470f96 0x3c1f184250026 0x3e09780030066 0x5640c286291351)) (q (w 0x20c406f84db093e 0x2a40118589028e 0x10ac0a583e30ab2 0xd5c008800f004a) (w 0xcc004812f0006 0x2612184408007 0xf62007c2971255 0x44c0a940118566)))) (q (q (q (w 0x12040c685cb0016 0x2722009c1750566 0x14ac1cd401585be 0x7e2cc88de8033) (w 0x8e0cc8535056d 0x1374014c5591059 0x166448c80148067 0xf609981d28077)) (q (w 0x152c0f9854f0431 0x13e01d8340808b 0x1c3426881990a01 0x53c2c6883b1062) (w 0x1534104803d0016 0x152c0f98427000a 0x2192027c04f0076 0xec022816b08b6))) (q (q (w 0xb7c0fb403b809e 0xe9a01dc03b008b 0x1eda027c54b0a9e 0x70a03cc7ab08a2) (w 0x153403e81f108a2 0x152c02783f700f2 0x6cc11d404f8076 0x1ee14d81e880f3)) (q (w 0x152c2a789a3100d 0x13e0278825009e 0x1fc403184dd0db5 0x22940938254812b) (w 0x35c164862b028a 0xa4a053c24314ca 0x1b52054c1e70566 0x26c422c81eb0236))))) (q (q (q (q (w 0x184c22484cd106e 0x1c240b685d310aa 0x243c3cd85230022 0xeac3f880a90e8e) (w 0x225c281882d0332 0xacc0f38a55031a 0x155440184530e4e 0xec02787b51042)) (q (w 0x2122054c04f1096 0x212c02780a91422 0x343cd404f809e 0xc2c160400d82ee) (w 0x127c22d82688153 0x9421283e31006 0x1592057c00d1092 0x20b4279819903c6))) (q (q (w 0x20dc3b585590922 0xb4393800d1092 0x174a065c421059e 0x33441680fd05f2) (w 0x1fc403189630ab2 0x1c418685a881c7 0x3f406780d50316 0x27942e985fd0c46)) (q (w 0xcc416819905f2 0x38c22f8559014e 0x212c38480cb096a 0xb447f874702b2) (w 0xa7440184210496 0x21243eb872708b6 0x2bc3f88063001a 0xce027803b0f6a)))) (q (q (q (w 0x29e08a877704ed 0x32e4a582cb042d 0x6bc11589ef1249 0xd841978211113e) (w 0x194403d819f0152 0x26ec2e985d7114a 0x1b54053874702be 0x19bc1e183d70e12)) (q (w 0x1f5c41e808314ce 0x200c22b844b00c6 0x21240198183005a 0x2bc3f884d7001a) (w 0x2a6027803b0f6a 0x238406a808f0b65 0x954362832f032e 0xb2c2bd86bb0072))) (q (q (w 0x1ec0cf894b0b0e 0x174c2e888a50dbe 0x18c3eb883d1376 0x15a422b844b0fe2) (w 0x20409a852a811f 0x57c38487c90482 0x1d1c1ef850f011e 0x11ec23e81ff1096)) (q (w 0x212441b80a908be 0x200c1d5882d001a 0x1fc40198183005a 0x13c01d87b5015e) (w 0x418181a2811f 0x107c195811906ba 0x7ac107851104ce 0x175c08d865106b2)))))) (q (q (q (w 0x1e6c4dd81391362 0x29c3a3822302be 0x19bc36a83c30e12 0x1384031808314ce) (w 0xeac41684c31096 0x1fc40c1802d1006 0xa2c0d380c28003 0x175c2ff81d10322)) (q (w 0x1c240d5815f1376 0xd64120808b0a46 0x104c1518227047a 0x127c293853b0f36) (w 0xf7c043850f0446 0x11dc23e81ff0e8e 0x130c270884b0002 0x200c1d5882d011e))) (w 0x18c0198183005a 0xec3da80af0fe2 0x1809e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1117010913141694517),(1,121),(2,2040039),(3,5111741693820096719849727261769929),(4,1387177408398270509),(5,14631420108),(6,1139547060267655288),(7,864776898751209525),(8,1139516821348786321),(9,76472491059876182766100630),(10,16643792961),(11,186922815889437),(12,8560325191378983583918),(13,106115556941876),(15,16912228417),(16,4611924736697375571976),(17,463926291520258101),(18,123709488275657),(19,1062975421241958576),(20,136353737015396),(21,846764701413228677),(22,123709488275616),(23,626460531142316860569103245448),(24,8302039254647149166751),(26,841883855432596268745663037472),(27,16979255381),(28,270245117116547080),(29,118203741642805),(30,136904298946775),(31,869283245211238428),(32,8302034746648736022556),(33,7674638256168252833927),(34,16643530805),(35,465557455375871999327139958548685906264117),(36,8560329705424642711688),(37,510087820219872651512143593616),(38,69521425950593787916181647),(39,1008924522084802613),(40,436896998315450421),(41,138555177050236),(44,8301827553025110147208),(45,18790662149),(46,153936527015941),(48,571997517454945276534319349917),(50,2072663),(51,864791192537112630),(52,1337628469937086517),(53,32040076386509727088435253),(54,136347965464663),(57,4683326650489069047411050351887272877389692945),(59,4611933745546032029718),(60,765085331584311428888603844661),(61,169333179719725),(62,16711688264),(63,4219219100147671792618166002262152),(65,1013431975707943069),(66,936861435589664925),(70,673463260349553025464565596168),(72,1013430326641549469),(74,76473708576471758187962400),(75,1333121019938250799),(76,1387177411485278237),(77,4685793756146125205363009529307293),(78,1040457423105220809),(80,131402243891334),(83,614085362949179512587373748277),(85,16711139428),(89,1013431975707664541),(90,614082641537667584993763958904),(91,136353804124257),(92,1013428127618637984),(93,8302007728900002095254),(94,8322211925),(95,4612068861781257461768),(96,117110874079296),(98,869292045533159572),(99,1878051627853119541),(100,262474118076966323544475885574),(101,38365834217467598825421997121301354481091740950542),(112,119998505593084561550729220),(114,10920963441173599723528),(115,4685864846376405737503),(117,1387177408666705956),(118,1744948),(119,2039860),(120,1040435979809448071),(122,1139533865390080096),(123,11400650846885726822460),(124,93695662009130803884376068),(125,1876020),(134,1139534415010627648),(135,389329884951174371177438964367626783047694),(136,122416283436329225825599492),(139,572013784303329333),(141,8080543201829485658269),(142,186923486994517),(143,4612172453921891459101),(148,968380035039019167),(152,1135012667737251904),(157,117659959279639),(160,8322482228),(166,1139534413735321653),(167,1013428677172764817),(168,7121262956101197553687),(169,7637807818416556556438),(170,12953509940),(174,1477295583521316937),(176,136903559659584),(182,18791276561),(183,1121501868855140416),(185,102762605791365006472323078),(189,8301967182756440096913),(192,5760818392849094546946794960715807),(195,65977878904896),(196,1135011021691519029),(197,49183545467200384353816668648668971012),(199,8560325204022562119839),(202,138554371768461),(206,136897519747136),(207,169333179768885),(210,2072628),(212,153938137899039),(216,2150116174764266495434846963384324),(220,3984965149814021595189),(222,262474421894989857770447536181),(223,123709756268701),(224,1013428677374386353),(226,6247244632345318086733580237774854),(227,1013424278320947295),(229,1783483730447704081),(234,4685936921013477892149),(237,1013428127148810399),(249,138555176222816),(250,108203546796935026236317766),(254,56630687973383),(255,9150598493086072537208),(256,487302628465918862921509003409571105095684),(257,247725469846388744),(258,4021840609816753848364),(260,136904298913999),(262,123158188236896),(263,8301904132362797957277),(264,119688268305299409180672066),(265,767615916330996509454211915814),(270,1044961021927202980),(276,14942295089804420415504),(279,153936527073297),(280,1396185707164614687),(282,32946918338680239438708780),(284,3726571098651033468936),(290,487301963811353673864000347708434151735300),(291,9298194941127789568073),(293,1013428127954116767),(294,1013427027637182623),(296,886467830881751647515994398758),(311,9150598488687086141560),(313,169331569483829),(314,869299194304913565),(315,16644489269),(320,463918596079820822),(324,1013428127618302111),(329,869298093719543965),(335,169328347815965),(342,68010047279112320812572822),(344,153933708443665),(347,1603338098971279413),(348,423388948346871830),(350,463918596079820868),(358,9298230997419579277484),(366,1040432130981879958),(368,1013430327111753888),(369,8412670170696606285877),(370,8412616103304641290268),(371,1135033558458220641),(372,4611924736697375531016),(387,107599010100150317097787465),(394,18790719505),(399,794676),(410,262474421489152474352848510994),(412,1026926276680589412),(414,10920927395334150553608),(415,2576128491667288976621953020477446),(418,1135044003818635329),(421,16711606324),(428,12953534641),(429,128108607766600),(437,1135044003617046582),(438,732949363142068962167430905862),(439,69825498636373),(442,1513259508011958288),(444,138552828133500),(445,15053020595190753755202),(457,16711688244),(459,108211478896886720404004943),(460,3394592769461329248273),(461,130857454641328),(469,55531042054197),(471,123709957595281),(472,3837283095438648672264),(474,125907840344240),(490,1044948926493753519),(540,1013428677374107805),(544,1387177408264028205),(548,1603340847884836900),(558,153937466613789),(562,4685909894469455093782),(566,188022595969055),(577,1117002668415320073),(585,1139528367697477686),(587,7121262956101197283358),(607,56630687899703),(609,127008962699471),(645,1639378441399271468),(656,1648378493358686254),(657,106115691372716),(661,131407076245678),(690,8707908164362255843521),(697,123709488226505),(698,1491011),(722,1787965337157812228),(723,262470492295739760873408970758),(725,1823994134176776196),(726,1842008532686258180),(727,2150158270771006118234128973406212),(731,10920927395334150471688),(733,3547445),(736,125732343802867218601263118),(740,3481873),(746,3449113),(748,3514649),(749,3547417),(753,3416349),(755,3514653),(756,3383583),(758,3514655),(761,9150409306713055330424),(763,9150598488138068525151),(767,3481897),(792,3547447),(793,9150598490336890331256),(796,591766774650192435390859231254),(800,9150598493085333971064),(806,123708950970527),(807,1121512867729408064),(808,3481929),(812,23018520584),(813,14610298737421724516418),(817,41210571074357361143712565876545994872),(823,123709957578897),(825,186923151433779),(830,3514711),(833,1116998269227999352),(835,32039670540121858879045636),(847,3481957),(850,3383655),(862,9150598489234090483832),(864,12618144960200965808201),(865,6247244621162532862840330510188548),(870,12214345781),(874,1117012568181407864),(875,3416445),(876,4685864854622742921247),(890,74961702855361653028151416),(891,136354475253880),(914,1013431976446140573),(940,108202919607636519910301769),(945,188022797295635),(957,881516071277998935079553482825),(963,4685864854622742945823),(985,1477237308465422404),(991,12101532542244949114885),(996,1071986468787331217),(997,586853704731496090487578239174),(1000,4575283464424686755886),(1006,414377899525931016),(1050,4685864852973475381279),(1063,12618036868861838114889),(1064,12618036870511105556559),(1065,1540282755446382614),(1066,3416421),(1068,3468379737510031573000),(1069,169328817659957),(1070,3383639),(1071,3383607),(1078,1540282755446104086),(1080,186923151450197),(1085,9150310206077084893214),(1092,3416405),(1099,16980418748),(1102,18791079958),(1103,262470492037476332793191841836),(1105,1071984268623224977),(1106,3416373),(1113,3514709),(1115,1116958684661604383),(1121,4612068869479248314397),(1123,262474420603587145679784525828),(1127,12581147876616525348872),(1134,1121521664493649974),(1142,116556621946964),(1145,454903698096013344),(1151,123709555220625),(1152,136901479456832),(1154,16711139452),(1157,31435023117833409923301384),(1160,1396172513494884383),(1171,1333121019938250790),(1172,12618144960200697258015),(1177,124825649627337670324174870),(1179,169328347856901),(1188,13422952457),(1189,314470321470415540720478142508),(1190,8560302678878136598664),(1196,123709555318944),(1198,389300641935207681905832873525591345864708),(1208,153933775626259),(1212,138555109081185),(1215,1788082988123422751),(1219,1040453574210543817),(1221,18790744069),(1222,74961702787801061480702072),(1228,1477295583722545222),(1232,136347764326487),(1238,16711139412),(1240,127558852468911),(1244,1477237857751474246),(1245,1261144248528338976),(1248,1878060425221546037),(1257,1333122119449894948),(1266,1387177408263913501),(1268,869299194304913553),(1271,1787965338030366724),(1283,574473094970082798742581878982),(1294,56826646987983072070380302455825514500),(1297,1062977070509400240),(1300,1121512868400496694),(1304,1044962121103048879),(1311,1860038328989499447),(1313,123709958054089),(1320,1531279404348096585),(1328,1121520016703283359),(1330,1396185707164639263),(1331,1013431975909269661),(1341,14905446626656480772125),(1342,123709554950289),(1346,169331569106994),(1351,1013427027637182621),(1353,423386199433150495),(1357,1540300897388216351),(1361,1396172513494884405),(1362,153933708402696),(1371,15237474523479968129046),(1375,3468379732013882802198),(1379,463926290647785494),(1386,12886392885),(1387,14093884489946221928510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749552 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x153c38b845b0f4d 0xa740cc80388067 0x5642a6871b0ff6 0x23fc03e83571292) (w 0x60c2a7854b00a6 0xf400583df093e 0x402784270412 0x21c22d82e4810f)) (q (w 0x60c1ab854b00a6 0xf7c24f854d00fa 0x109c104803d0016 0x762043c04f0002) (w 0x14cc113850300d2 0x1f2a034c1990736 0x86c1358a23082a 0x1a4295821f0442))) (q (q (w 0x153c17184f100d3 0x45c268805f0f0a 0x14c019814f0de6 0x1ee43d787ad0a96) (w 0x2c1ef8495010e 0x109c2a68209007a 0xec0278001000a 0xfbc1f683348003)) (q (w 0xce37b88488017 0x229444486731509 0x27a416b82768077 0xb5c0798012807b) (w 0x4a43cd401384ee 0x23cc49382430356 0x175c2ff8553105a 0x16ba027c063020a)))) (q (q (q (w 0x4ac09681970216 0x229414f85e30072 0xcf2043c1050ba6 0x13744e080970fa2) (w 0xa341478897105a 0xf241e283cd010e 0x13c3a38469091e 0x1f5c41e80011096)) (q (w 0x1a542eb85ff0ba6 0x5a403181050bb6 0x13e3f889790ae2 0xbe01e8179005d) (w 0xfec09f83a915ad 0x179c459812b006a 0x12c201ec2590c4a 0xe342dd869f04e6))) (q (q (w 0x196c33a86710722 0xec2e98199006a 0x73c0e485c0806b 0xea4049850b0372) (w 0x29ec165803506e6 0x123c1ba803d0532 0x1ba42d5859d08d2 0x25fc4b886670d5e)) (q (w 0x15c1f3802f0e8e 0x5b4082870900aa 0x1a44371898b01fe 0x20b40cc803b0ba6) (w 0x15c42aa88030aa6 0x5a43eb883d0002 0x1c9c3da804f06ae 0x11441089791042))))) (q (q (q (q (w 0x4f40e580ac805f 0x17c03880fd13de 0x58c04a40358212 0x4c44b8747105a) (w 0x1ed401788210566 0xce41080150066 0x4201ec55512f1 0xf9c120817f00fe)) (q (w 0x6a438480550f36 0xec2e9816d020a 0x154c3a3882d02c6 0x200c3da80010026) (w 0x20840178033007a 0x208400a882112f2 0xb84319849e8023 0x2a92009c1850842))) (q (q (w 0x2ea00ac7090906 0x2843e4402f884a 0x2572019c0430162 0x81411a82cb08e6) (w 0x15fc085807100ea 0x4ac096807b033e 0x178c45286d70bd2 0xa7407e85d30ba2)) (q (w 0x29401a403b8ad2 0x17642f3812b025a 0x279431186250b92 0xa7403181990472) (w 0x60c38487270052 0xb4009874702b2 0x1f5c41e80010496 0x443da800d1092)))) (q (q (q (w 0xfa414440138fe2 0x5640ad87090e8e 0x31c2e989bb045e 0x344248001053a) (w 0x4c40180110f6a 0x130c026402d8fe2 0x29c05981570daa 0x9dc23e82d701e6)) (q (w 0x4c40183ab105a 0xb439381830fe2 0x299a01ac0110f6a 0xcac25984cd1332) (w 0x99c291841f0a22 0x32a01ec18305ea 0x227c41b8089036a 0x1b541d184c30d0e))) (q (q (w 0x89c1ac82370236 0x1f5c41e8083007a 0x224065403d87da 0x1a1c44f8227118e) (w 0x138404682f5106e 0x214259806f0a46 0x7fc1ef850f0742 0xfb412b8191007a)) (q (w 0xfec146854707de 0x1724328807b033e 0xc144528889018e 0x175c2ea83030616) (w 0x57c00a87dd0ba6 0x1f5c41e80010146 0x9dc031800d1092 0x4c40183ab105a)))))) (q (q (q (q (q (w 0xb439381830fe2 0xd43a380110f6a 0x143c0408032802b 0xce12083e90306) (w 0x1c2401981ff0cdd 0x20b400887b5002a 0x1fc400988030756 0x212c01a802d0e4e)) (q (w 0x33402f803a8027 0x143c0c2802f0e12 0x20f400085650172 0x12940ad83e30fae) (w 0x76c3a3809d0ae6 0x443da800d1092 0x56425801309de 0x12844a5801d0401))) (q (q (w 0x288a00ec2b709a2 0x7441b835b0382 0x15fc28185070a0a 0x1f5c41e80010ad2) (w 0xa741f1842506ae 0x20b400688490e4e 0x60408481071096 0x179c36e812b025a)) (q (w 0x18942dd86a50d3e 0x6644f2861d0c46 0xa740ad8015105a 0x3442480010e4e) (w 0x4c3da81db0e8e 0x60c13740158022 0x1ed40098015005b 0x31c2e940118022)))) (q (q (q (w 0x42009c8031376 0x41c00e4011808a 0x4b40fc810b0212 0x1a7c2f384490256) (w 0x188c312830f0d4a 0x66412c80230c3a 0x764678400802b 0x19441fd800b1371)) (q (w 0x742e985d71112 0x6cc109400b80c6 0x5ca00ec5bb0c62 0x1aac128402f81b6) (w 0xce00e81b30cea 0x67c49b80d10361 0x1e4101851f0012 0x18c12181b30066))) (q (q (w 0x20a401987fa8013 0x4201ac25b0aea 0xeac3fe403b8a9e 0xba01ec005104e) (w 0xd410186750a3a 0x20c43fd8063003a 0x96c2ba82431052 0x45c403402f8366)) (q (w 0xbe01780358756 0x1f4000803b007a 0x10e00884ed099a 0xdaa022c54b0021) (w 0x1e7c022804d8b16 0x10e021801104e2 0x11646e83ab1451 0x1441d854b05cd))))) (q (q (q (q (w 0x153c2a58804809f 0x147433a817280af 0x96c2ba8033003a 0x18c10180db09ae) (w 0x210200ec1b30486 0x7448240338a96 0x13c03e80570066 0x65c0888616803b)) (q (w 0x22cc072820b0466 0x2a8c0b689d303ae 0x174c2fe862501ee 0x15d4063885b0c56) (w 0x80c06d84d704b6 0xce0d9824300c6 0x1c341e6800b02d9 0x63c019828d13d2))) (q (q (w 0x23b42c588450e96 0x1410180d7003a 0x1f426b80630486 0x2e2a7804f0366) (w 0x2c01e84d7005d 0x132005c54f00fa 0x2c138879f0a96 0x2e00880010086)) (q (w 0x7640c81d51049 0x20a441880090ff5 0xd42ba854b00a6 0x1f401e825b003a) (w 0x153401e84d7008a 0x4005854f00fa 0x5bc3dc40098022 0xb8a005c0110012)))) (q (q (q (w 0x44004854d0a9e 0x762a5801e8013 0x20c200fc5930011 0xbe3fa88070756) (w 0x442a6803b003e 0xbc2a58344803f 0x442a6801f0076 0x56c00a40098012)) (q (w 0x563d08717001e 0x1bcc521805f00d1 0x29843988015029e 0x1c2b98ad509a2) (w 0xf8c2a687a70f5a 0x1ee400587ab004a 0x40c3819d0f5e 0x10a4278854b000a))) (q (q (w 0x44004835700fa 0x7641138a228003 0x253422480550a06 0x188c18185ff0d3e) (w 0x66426882590046 0x15342c6883b1062 0x740f98297041a 0x13c42a580050002)) (q (w 0x241ab807d0852 0x268440940018022 0x151c55b40078002 0xf5c4c640098ba2) (w 0x24080400b86fa 0x1fc440980630042 0xf2c4a540098002 0x67c03d86c106c2))))))) (q (q (q (q (q (q (w 0x229442e89330ca2 0x4042e985d10bae 0x4626b80630662 0x13cc16684a10c71) (w 0x10422f8559105a 0x20dc26b8331026e 0x4438440158fe2 0x43f888130fae)) (q (w 0x52008c849106e 0x9041f489e9055e 0xb5c00487270022 0x12fc3f840098f36) (w 0x208400480011026 0x21243da884b00da 0x440988370aaa 0x4600080b68013))) (q (q (w 0xa200ac3e90a75 0x19442489e50332 0x174c45280011026 0x2c05a804a803b) (w 0x26c1208359018a 0x74080401f8002 0x9dc031801f0e4e 0x24008882110f6)) (q (w 0x263f881370f6a 0x2f422884651095 0x214a00ec0011026 0x22742e8885d0bee) (w 0x200c00e882110f6 0x1fc409b88130012 0x54c02540098002 0xb5c12083590226)))) (q (q (q (w 0x1a94122401d82ea 0x17442a281970326 0x59411782e90072 0x8e14e84d700c6) (w 0x27a427981890031 0xebc32085590482 0x1c9c011870902f6 0x34424883d0fae)) (q (w 0x440988370662 0x20c33140198fe2 0x1a940fa80468047 0x1a8c34d85bb10ba) (w 0x6642b28503095a 0x156441684f30942 0x1904425838b07be 0x64005802308be))) (q (q (w 0x1f5c41b833109ae 0x43f88813107a 0x55c10e86408033 0xb74416809f09c2) (w 0xe40c8819901e2 0xbe14e870902ca 0x17e41b1832d0451 0x62c1b6830d0f7e)) (q (w 0x279431185ff0ca2 0x1564416819909ba 0x28c1d786410716 0x7c393864d005e) (w 0x21240318019096a 0x44410887b001a 0x3343f881370fae 0x1e6c16b80d301ba))))) (q (q (q (q (w 0x4409800901be 0x169c3d940198f6a 0x1944427885108c2 0x474335867110ba) (w 0xfac06980dd107a 0x12ea00fc0011026 0x151435385bb038a 0x5c46180c70cea)) (q (w 0x2f41f5829d08b6 0x1c9c37a8022805f 0x21ec15684d7005e 0x20dc198801f1042) (w 0x1fc409b883d0fae 0x1e6c16b80dd019a 0x1ed4409800901be 0x400c84371006))) (q (q (w 0x1c241208014803f 0x47c009850302ca 0x2f41f5829d08b6 0x4e00088131006) (w 0x4c393801d041d 0x212c4d8836f1042 0x7c1d5882d09c2 0x1e6c16b80191006)) (q (w 0x1fc400480cd01be 0x263da80011026 0x4e12083150e11 0x6f42ed882d004e) (w 0x47c14e86750a06 0x212441e87d7002e 0x440983eb001a 0xed41ea86d4802b)))) (q (q (q (w 0xa340de882d09de 0x20f43eb82f5041e 0x17ca00cc0011026 0xbb4089801d0056) (w 0x24400c801d86b2 0xb5c1f180150e4e 0x288a00cc24d1006 0x19d428185db0026)) (q (w 0x344248017023e 0x4e000881307d6 0x7400bca31041d 0x20dc1ad80130e4e) (w 0xf8c12688030032 0xb5c008882110f6 0x4dc004835704ee 0x85408740098f6a))) (q (q (w 0x177435a852103ba 0x11b43b1858701c2 0x17b433e86e700ba 0x28fc31786310ba2) (w 0x1dc1648a65065a 0x11c42b480d901ce 0x18c32c89288027 0x243a380d90fe2)) (q (w 0x20dc42580011026 0xa7445b8abe8033 0x243a380d902b6 0x3442480011026) (w 0x763da80111042 0x18441684dd060d 0x103449b8a1d0a86 0x215442e886d08da)))))) (q (q (q (q (q (w 0x1744195832d114a 0x1f5c08188590ba6 0x3442480d9107a 0x18c3da80111042) (w 0x1c9c00c82770fe2 0x1d1c4258471003a 0x7e00088130012 0x5c29d85110a45)) (q (w 0x1104064401789c2 0x21b42db80970666 0x21742ff80eb0822 0x174c2e885d7114a) (w 0x404011c19900c6 0x1c241f48017105a 0x212c238801f02be 0x243a380d9107a))) (q (q (w 0x3442480011026 0x18c3da80111042 0x12d413b825b0fe2 0x7600e87270032) (w 0x2a4c01180291005 0x212c0af82b108e2 0x12d400e82410e12 0x1fc413b825b0032)) (q (w 0x243a380d9107a 0x3442480011026 0x663da80111042 0x156445280991059) (w 0x5422e88030ba6 0x243a380011026 0x44410800d1092 0x5641b80190f6a)))) (q (q (q (w 0x161c2bd82cb0d85 0x16c03d819f1296 0x19f42ed85bb0dca 0x2a6c22b844b0cfe) (w 0x3642b484710572 0x212c00ec3eb03fa 0x543938a8f1006 0x204c41e87d7106e)) (q (w 0x212400487470002 0x1ed40088821001a 0xa7455f40158032 0x16200fc0d902b6) (w 0x288c00b8055032a 0x1c242ed82410202 0x214c3cd815f0cfe 0x2a3c40187871526))) (q (q (w 0x212c238801f0e4e 0xd5c1f1801506b6 0x243a380d90032 0x3442480011026) (w 0x263da80111042 0x212c004858d000d 0x1ed42c689a0800f 0x1406f87948013)) (q (w 0x5603183b08023 0x1e5200bc54b1029 0x6600287af04e2 0x58200bc58d002d) (w 0xc200fc0070002 0x5c00f402392b2 0x440b8001000e 0x7e2a58006802f))))) (q (q (q (q (w 0xd12011c0230931 0x152c1234027803e 0x162c00b8007000a 0x2b1c06087a68053) (w 0x1ebc3c280df00a2 0x1c002802900fa 0x5343ca4029802e 0x1c002881b0f5e)) (q (w 0x12fc2aa84928057 0xae00b80010056 0x10b44ac80310e49 0x1ff401f87410e46) (w 0x90c03580130042 0x206c3d787950022 0xac12380631066 0x1c00280170052))) (q (q (w 0x10b424b849c8023 0x1e3422f84710786 0x18c14088591216 0x12fc3c8833109ae) (w 0x8621680228027 0x1a9443883970421 0x17442d2888910ba 0x4141d8830b0ba6)) (q (w 0x4ec010878d057a 0x4c06980dd02a2 0x135c03185750002 0x12fc3c887970662) (w 0x1bc2009c007002e 0x84397815f14fa 0x842010c159085a 0x194443889b9078e)))) (q (q (q (w 0x8e33c867b1112 0x17c40b8833f109e 0x34c185802f0b4a 0xa0415e801d03fa) (w 0x4c010878d07d6 0xcc43c287970f22 0x91c00884d7097e 0x1400b85750056)) (q (w 0x2b52008c029000e 0x1c008801380fa 0x1441d40118d9a 0x1e7a010c011000e) (w 0x4400b8021097e 0x62008c0070026 0x4e003801104b6 0x1a00cc54f000d))) (q (q (w 0x7c098801104e2 0x164c0138006803f 0x7e2c9801e8043 0x9e01b810d01e9) (w 0x252c1bd84fb0eb1 0x67c03d86c1072e 0x1744452885d0d4a 0x18c00a81050ba6)) (q (w 0x5c200ac33109ae 0xcfc017884f0046 0x17c406c833109ae 0xc2c2d680150b4a) (w 0xa0406983eb03fa 0x240417b82bd060a 0x1c009864f057a 0x7c01383790022)))))))) (q (q (q (q (q (w 0x4e00c8001002e 0x1eb40de8439001d 0x74218854d0e62 0x1e843d387ab07c6) (w 0x1f43d281870f5e 0xde400380050026 0x400b801f004e 0x1ee2000c0210032)) (q (w 0x1c000801104e2 0x44d68006801f 0x1f7c0de80aa8023 0x1c002883b108a) (w 0x5c05e82970002 0x60018011001e 0x40aa400581f6 0x3e000834a800f))) (q (q (w 0x3ba008c0010725 0x40d240138002 0x5e00080ec802b 0xc7a00cc0010281) (w 0x400d401d8002 0x6e001884a8003 0x2e0df800b0da9 0xae4384845f075d)) (q (w 0x228a00fc45b0732 0x161c384851b07d2 0x19f42e886e50562 0xb242388a9b147e) (w 0x4441b402181be 0x7441040238f5e 0x20ba00ec0130006 0xce200ac005002a)))) (q (q (q (w 0x54001882d0022 0xc00c4015800a 0x1c240c280b88033 0x244431785d90562) (w 0x76c3a380d707c6 0x1c242ea8072804f 0xe2c47f80fd08be 0x1245038055130e)) (q (w 0x9c011835b068e 0x116c0ad80d70592 0xb40ed87270e8e 0xf8c401858d0f6a) (w 0x741ab8025084a 0x1441e825b0aea 0x8e2c68018800b 0x217c118854714a1))) (q (q (w 0x4042e985d11112 0x1d1c00b880301ae 0x6400287f100c6 0x102012c003002a) (w 0x26ec2eb865102ba 0x9e09b81250fe2 0x18c01380bf0e4d 0x2a013c7f10612)) (q (w 0x1c22005c47d0166 0x2c3938165075e 0x11f41258803004e 0x1401187b5004a) (w 0x640018015003a 0x1c34140058026 0xc002879b0032 0x4400780668017))))) (q (q (q (w 0x1600280190016 0xc409802302c1 0xb7c13c4005800a 0x20dc3bd835a8017) (w 0x6cc2a2866b0d36 0x8441a86d9147e 0xb2400b880307d6 0x1400a874708e2)) (q (w 0x3442485690f36 0xc00e800b0f6a 0x3e40f68292801f 0x174433f805b0c62) (w 0x37c41e8a3f10a6 0x1e6c00281c70002 0x200c007800b0f6a 0x741f18003002e))) (q (q (w 0x600082748023 0xaec00884370d79 0x3c0be84070002 0x5c00e800b0f6a) (w 0x1c9a000c0050006 0x5c4018001003e 0x1ed40068849001e 0x743cd80df0016)) (q (w 0x22000c003000a 0x140018001000e 0x9801b0026 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  intro h10 h12 h20 h28 h44 h58 h59 h64 h81 h92 h110 h120 h122 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2749552 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4119,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1108 85),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3514⟩,⟨Z288,(R u21 Z1452 21),Z2421,Z3742⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2742 85) 101),Z3910⟩,⟨Z818,(R u101 Z1891 101),(R (R (R Z3208 u110 110) u125 125) u128 128),Z4048⟩⟩,⟨⟨⟨(R Z61 u10 10),Z4138,(R Z61 u10 10),(R Z61 u10 10)⟩,(R u85 Z1170 85),Z2250,Z3566⟩,⟨(R Z352 u69 69),Z1524,(R u57 Z2490 57),Z3782⟩,⟨Z663,Z1753,(R Z2829 u56 56),Z3953⟩,⟨Z908,(R Z1957 u110 110),Z3318,Z4065⟩⟩,⟨⟨⟨Z113,Z4158,Z113,Z113⟩,(R u120 Z1228 120),(R u37 Z2291 37),Z3620⟩,⟨Z492,Z1563,Z2639,Z3840⟩,⟨Z740,Z1796,(R u57 Z2925 57),Z3974⟩,⟨(R (R Z985 u81 81) u84 84),(R u101 Z2000 101),Z3345,Z4082⟩⟩,⟨⟨(R u12 Z159 12),(R (R Z1365 u28 28) u59 59),Z2383,Z3670⟩,⟨Z525,(R u64 Z1622 64),(R u120 Z2674 120),Z3881⟩,⟨(R u12 Z783 12),(R Z1843 u44 44),Z3052,Z4011⟩,⟨(R u21 Z1057 21),Z2052,Z3447,(R Z4102 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4124,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1130 21),Z2188,Z3521⟩,⟨Z305,(R u85 Z1487 85),Z2435,Z3750⟩,⟨Z621,Z1726,(R Z2776 u56 56),Z3915⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R Z1904 u69 69) 101),(R u64 Z3265 64),Z4052⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4142,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u20 Z1187 20),Z2257,Z3572⟩,⟨Z375,Z1536,Z2551,Z3789⟩,⟨Z687,Z1763,(R u120 Z2842 120),Z3959⟩,⟨(R (R Z933 u81 81) u84 84),(R u37 Z1961 37),Z3323,Z4069⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4165,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 Z1248 57),Z2330,Z3644⟩,⟨(R Z508 u76 76),Z1572,(R (R Z2644 u113 113) u123 123),Z3859⟩,⟨Z750,Z1800,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3979⟩,⟨(R u20 Z999 20),Z2022,Z3395,Z4086⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R u92 Z1375 92),Z2392,Z3694⟩,⟨Z532,(R u92 Z1637 92),(R u120 Z2679 120),Z3889⟩,⟨(R u12 Z790 12),Z1866,(R u57 Z3106 57),Z4035⟩,⟨(R u85 Z1066 85),(R u120 Z2057 120),Z3460,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4128,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1141 21),(R (R Z2195 u44 44) u59 59),Z3538⟩,⟨Z319,Z1507,Z2470,Z3759⟩,⟨(R Z644 u5 5),Z1732,(R u120 Z2792 120),Z3941⟩,⟨Z883,(R u37 Z1908 37),(R u64 Z3271 64),Z4056⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4147 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u20 Z1199 20),Z2266,Z3579⟩,⟨Z403,Z1541,(R Z2566 u58 58),Z3816⟩,⟨(R Z720 u110 110),Z1773,(R u120 Z2897 120),Z3966⟩,⟨(R u20 Z944 20),(R u101 Z1986 101),Z3331,Z4073⟩⟩,⟨⟨(R u65 Z129 65),Z1288,Z2341,Z3656⟩,⟨(R u12 Z515 12),Z1580,(R u20 Z2651 20),Z3864⟩,⟨Z763,Z1813,(R u122 (R u121 Z2976 121) 122),Z3987⟩,⟨(R (R u20 Z1010 20) u28 28),(R Z2035 u56 56),Z3432,Z4090⟩⟩,⟨⟨Z258,(R u92 Z1427 92),Z2401,Z3712⟩,⟨Z555,Z1646,(R u120 Z2690 120),Z3902⟩,⟨Z801,Z1870,Z3158,Z4039⟩,⟨(R u21 Z1078 21),(R u57 Z2076 57),Z3471,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4133,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1156 85),(R Z2218 u105 105),Z3559⟩,⟨Z335,Z1517,(R (R Z2484 u110 110) u128 128),Z3774⟩,⟨Z651,Z1749,Z2804,Z3949⟩,⟨(R u20 Z898 20),(R u101 Z1932 101),(R u64 Z3280 64),Z4060⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4152,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u120 Z1218 120),Z2276,Z3610⟩,⟨(R Z429 u10 10),Z1551,(R Z2616 u59 59),Z3825⟩,⟨Z731,Z1783,(R (R u120 Z2910 120) u128 128),Z3970⟩,⟨Z962,(R u101 Z1996 101),Z3338,(R Z4078 u127 127)⟩⟩,⟨⟨(R u12 Z150 12),(R (R (R Z1314 u10 10) u28 28) u58 58),Z2347,Z3663⟩,⟨(R u12 Z519 12),Z1587,Z2661,Z3875⟩,⟨Z777,Z1819,(R u122 (R u121 Z2980 121) 122),Z3999⟩,⟨(R (R u20 Z1015 20) u28 28),Z2046,Z3437,Z4098⟩⟩,⟨⟨(R Z271 u5 5),(R u92 (R (R Z1445 u76 76) u84 84) 92),Z2412,Z3718⟩,⟨(R Z560 u76 76),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2716 21) 37),Z3906⟩,⟨Z811,(R u37 Z1885 37),(R u64 Z3172 64),Z4043⟩,⟨(R u21 Z1086 21),(R (R Z2138 u44 44) u58 58),Z3505,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4121,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1109 85),(R u122 Z2163 122),Z3515⟩,⟨Z291,(R u21 Z1458 21),(R Z2429 u127 127),Z3746⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z1712,Z2753,Z3911⟩,⟨Z819,(R u101 Z1894 101),(R u64 Z3220 64),(R Z4049 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4139,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1171 85),Z2251,Z3568⟩,⟨Z353,Z1529,Z2511,Z3783⟩,⟨(R Z665 u69 69),Z1755,(R Z2830 u56 56),Z3954⟩,⟨Z928,Z1958,Z3319,Z4066⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4159,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u57 Z1239 57),(R u37 Z2296 37),Z3632⟩,⟨Z503,Z1565,(R (R Z2641 u113 113) u123 123),Z3841⟩,⟨Z743,Z1797,(R u57 Z2926 57),Z3975⟩,⟨(R u20 Z990 20),Z2011,Z3372,Z4083⟩⟩,⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z1366 u28 28) u59 59),Z2387,Z3689⟩,⟨Z528,(R u64 Z1626 64),Z2675,Z3882⟩,⟨(R u12 Z784 12),(R Z1844 u44 44),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4013⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u120 Z2054 120),Z3452,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4125,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1131 21),(R (R Z2191 u44 44) u59 59),Z3522⟩,⟨Z308,(R (R Z1496 u89 89) u125 125),Z2439,Z3752⟩,⟨Z622,Z1727,(R Z2777 u56 56),Z3916⟩,⟨(R u21 (R u1 Z842 1) 21),Z1905,(R u64 Z3267 64),Z4053⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4143,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u20 Z1188 20),Z2260,Z3574⟩,⟨Z376,Z1538,(R Z2562 u58 58),Z3792⟩,⟨(R Z694 u10 10),Z1765,(R Z2858 u127 127),(R Z3960 u127 127)⟩,⟨Z936,(R u37 Z1969 37),Z3325,Z4070⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4166 u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 Z1251 57),Z2335,Z3645⟩,⟨(R Z511 u76 76),Z1573,(R (R Z2646 u113 113) u123 123),Z3861⟩,⟨Z751,Z1801,(R u122 (R u121 Z2973 121) 122),(R Z3980 u127 127)⟩,⟨(R u20 Z1001 20),Z2024,Z3399,Z4087⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z1393 u89 89) u123 123),Z2394,Z3707⟩,⟨Z538,(R u92 Z1638 92),Z2681,Z3896⟩,⟨(R u12 Z794 12),Z1867,(R u57 Z3111 57),Z4036⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u57 Z2067 57),Z3463,Z4107⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4130,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1144 21),Z2201,Z3539⟩,⟨Z320,Z1511,Z2479,Z3763⟩,⟨Z647,Z1734,(R u120 Z2793 120),Z3944⟩,⟨(R u20 Z894 20),(R u37 Z1910 37),(R u64 Z3274 64),Z4057⟩⟩,⟨⟨⟨Z87,Z4148,Z87,Z87⟩,(R Z1206 u56 56),(R Z2271 u76 76),Z3598⟩,⟨Z404,Z1542,(R Z2590 u113 113),Z3817⟩,⟨(R Z721 u110 110),Z1774,(R (R u120 Z2906 120) u128 128),Z3967⟩,⟨(R u20 Z945 20),(R u101 Z1987 101),Z3334,Z4074⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1310 u28 28) u58 58),Z2342,Z3658⟩,⟨(R u12 Z516 12),Z1582,Z2655,Z3866⟩,⟨Z771,Z1814,(R u122 (R u121 Z2977 121) 122),Z3993⟩,⟨(R (R u20 Z1011 20) u28 28),Z2042,Z3433,Z4092⟩⟩,⟨⟨Z261,(R u92 Z1433 92),Z2402,Z3713⟩,⟨Z557,(R u92 Z1649 92),(R Z2697 u84 84),Z3903⟩,⟨Z805,(R u37 Z1873 37),(R u64 Z3161 64),Z4040⟩,⟨(R u21 Z1080 21),(R u57 Z2080 57),Z3495,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4134,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1159 85),(R (R Z2219 u105 105) u123 123),Z3560⟩,⟨Z343,Z1518,(R (R Z2485 u110 110) u128 128),Z3775⟩,⟨Z654,Z1750,Z2806,Z3950⟩,⟨(R u20 Z899 20),(R u101 Z1934 101),(R u64 Z3283 64),Z4062⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4153 u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1222,(R u37 Z2278 37),Z3615⟩,⟨(R u65 Z434 65),Z1553,(R Z2618 u59 59),Z3830⟩,⟨Z734,Z1785,(R (R u120 Z2911 120) u128 128),Z3971⟩,⟨Z980,(R u101 Z1997 101),Z3339,Z4079⟩⟩,⟨⟨(R u20 (R u12 Z155 12) 20),Z1341,Z2348,Z3665⟩,⟨(R u12 Z520 12),Z1591,(R u20 Z2662 20),Z3876⟩,⟨(R u12 Z778 12),Z1822,(R u122 (R u121 Z2981 121) 122),Z4001⟩,⟨(R u21 Z1046 21),Z2048,Z3439,Z4099⟩⟩,⟨⟨(R Z272 u5 5),(R u92 (R (R Z1446 u76 76) u84 84) 92),Z2413,Z3721⟩,⟨(R u12 Z570 12),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2719 21) 37),Z3907⟩,⟨Z812,(R u37 (R Z1888 u5 5) 37),(R u64 Z3174 64),Z4044⟩,⟨(R u85 Z1103 85),(R (R (R Z2140 u10 10) u44 44) u58 58),Z3508,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4122,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1112 85),(R (R Z2165 u105 105) u110 110),Z3517⟩,⟨Z293,(R u21 Z1467 21),(R Z2432 u127 127),Z3747⟩,⟨(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),Z1723,Z2770,Z3912⟩,⟨Z823,(R u101 Z1895 101),(R u64 Z3221 64),Z4050⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4140 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1180,Z2254,Z3569⟩,⟨Z369,Z1530,Z2541,Z3784⟩,⟨Z671,Z1757,(R u120 Z2838 120),Z3955⟩,⟨(R (R Z930 u81 81) u84 84),(R u37 Z1959 37),Z3321,Z4067⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4160 u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 Z1242 57),(R u101 Z2317 101),Z3635⟩,⟨Z505,Z1566,(R (R Z2642 u113 113) u123 123),Z3854⟩,⟨Z747,Z1798,(R u57 Z2927 57),Z3976⟩,⟨(R u20 Z992 20),Z2016,Z3373,Z4084⟩⟩,⟨⟨Z174,(R u92 Z1372 92),Z2388,Z3690⟩,⟨Z530,(R Z1627 u28 28),Z2676,Z3885⟩,⟨(R u12 Z788 12),Z1854,(R u122 (R u92 Z3093 92) 122),(R Z4015 u127 127)⟩,⟨(R u85 Z1060 85),Z2055,Z3454,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4126,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1133 21),(R (R Z2193 u44 44) u59 59),Z3524⟩,⟨Z309,Z1500,(R u64 Z2451 64),Z3754⟩,⟨(R Z642 u5 5),Z1728,(R u120 Z2790 120),(R Z3917 u127 127)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1906 37),(R u64 Z3268 64),Z4054⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4145,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u20 Z1193 20),Z2261,Z3577⟩,⟨Z378,Z1539,(R Z2563 u58 58),Z3810⟩,⟨(R Z697 u10 10),Z1770,(R u120 Z2888 120),Z3964⟩,⟨(R u20 Z941 20),(R u37 Z1970 37),Z3327,Z4071⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4167 u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 Z1254 57),Z2336,Z3651⟩,⟨Z512,Z1574,Z2647,Z3862⟩,⟨Z754,Z1808,(R u122 (R u121 Z2974 121) 122),Z3983⟩,⟨(R u20 Z1005 20),Z2029,Z3401,Z4088⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R u92 Z1421 92),Z2395,Z3708⟩,⟨Z550,(R u92 Z1643 92),(R u120 Z2684 120),Z3897⟩,⟨(R u12 Z795 12),Z1868,(R u57 Z3112 57),Z4037⟩,⟨Z1076,(R u57 Z2070 57),Z3465,Z4108⟩⟩⟩,⟨⟨⟨⟨Z35,Z4131,Z35,Z35⟩,(R u21 Z1145 21),Z2214,Z3545⟩,⟨Z331,Z1512,(R (R Z2482 u110 110) u128 128),Z3764⟩,⟨Z648,Z1735,(R u120 Z2794 120),Z3945⟩,⟨(R u20 Z896 20),(R u37 Z1911 37),(R u64 Z3276 64),Z4058⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4149,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1216,(R Z2272 u76 76),Z3603⟩,⟨Z405,Z1545,Z2594,Z3821⟩,⟨(R Z723 u110 110),Z1775,(R (R u120 Z2907 120) u128 128),Z3968⟩,⟨(R u20 Z946 20),(R u101 Z1988 101),Z3335,Z4076⟩⟩,⟨⟨Z141,(R (R (R Z1311 u10 10) u28 28) u58 58),Z2345,Z3660⟩,⟨(R u12 Z517 12),Z1584,(R u20 Z2656 20),Z3868⟩,⟨Z773,Z1817,(R u122 (R u121 Z2978 121) 122),Z3995⟩,⟨(R (R u20 Z1013 20) u28 28),(R u120 Z2043 120),Z3434,Z4093⟩⟩,⟨⟨Z262,(R u92 (R (R Z1441 u76 76) u84 84) 92),Z2406,Z3715⟩,⟨Z558,(R Z1656 u128 128),Z2700,Z3904⟩,⟨Z806,(R u37 Z1875 37),(R u64 Z3162 64),Z4041⟩,⟨(R u21 Z1081 21),(R u57 Z2083 57),Z3500,(R Z4113 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4135,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1167 85),(R (R Z2220 u105 105) u123 123),Z3563⟩,⟨Z346,Z1519,(R Z2486 u128 128),Z3776⟩,⟨Z656,Z1751,Z2823,Z3951⟩,⟨Z901,(R u101 Z1937 101),(R u64 (R Z3286 u56 56) 64),Z4063⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4156,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u120 Z1223 120),(R u37 Z2284 37),Z3616⟩,⟨(R u65 Z443 65),Z1559,Z2627,Z3833⟩,⟨Z735,Z1788,(R u57 Z2923 57),Z3972⟩,⟨Z982,(R u101 Z1998 101),Z3340,Z4080⟩⟩,⟨⟨(R u12 Z156 12),(R (R Z1363 u28 28) u59 59),Z2353,Z3666⟩,⟨(R u12 Z521 12),Z1596,(R u20 Z2663 20),Z3879⟩,⟨Z779,(R Z1840 u44 44),(R u122 (R u121 Z2982 121) 122),Z4003⟩,⟨(R u21 Z1050 21),(R u120 Z2049 120),Z3445,Z4100⟩⟩,⟨⟨Z284,Z1447,Z2415,Z3722⟩,⟨(R (R u12 (R Z586 u10 10) 12) u28 28),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2720 21) 37),Z3908⟩,⟨Z813,(R u101 Z1889 101),Z3178,Z4045⟩,⟨(R u85 Z1106 85),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3509,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4123 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1129,Z2170,Z3519⟩,⟨(R Z297 u69 69),(R u85 Z1481 85),(R Z2434 u127 127),Z3749⟩,⟨Z619,Z1724,Z2771,Z3913⟩,⟨(R Z824 u76 76),(R u101 Z1898 101),(R Z3237 u59 59),Z4051⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4141,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1182,Z2255,Z3570⟩,⟨Z373,Z1533,Z2547,Z3786⟩,⟨Z681,Z1759,(R u120 Z2839 120),Z3958⟩,⟨(R (R Z931 u81 81) u84 84),(R u37 Z1960 37),Z3322,Z4068⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4161 u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 Z1245 57),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3639⟩,⟨(R Z506 u76 76),Z1571,(R Z2643 u113 113),Z3858⟩,⟨Z749,Z1799,(R u57 Z2928 57),Z3978⟩,⟨(R u20 Z993 20),Z2018,Z3375,Z4085⟩⟩,⟨⟨Z180,(R u92 Z1373 92),Z2389,Z3691⟩,⟨Z531,(R u92 Z1633 92),(R u120 Z2678 120),Z3886⟩,⟨(R u12 Z789 12),Z1865,(R u122 (R u92 Z3094 92) 122),Z4034⟩,⟨(R u85 Z1062 85),(R u120 Z2056 120),Z3456,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4127,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1140 21),(R (R Z2194 u44 44) u59 59),Z3525⟩,⟨Z318,Z1506,(R Z2457 u44 44),Z3756⟩,⟨(R Z643 u5 5),Z1729,(R u120 Z2791 120),Z3940⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1907 37),(R u64 Z3270 64),Z4055⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4146,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u20 Z1194 20),Z2263,Z3578⟩,⟨Z396,Z1540,(R Z2565 u58 58),Z3813⟩,⟨Z700,Z1771,(R u120 Z2889 120),Z3965⟩,⟨(R u20 Z943 20),(R u37 Z1972 37),Z3328,Z4072⟩⟩,⟨⟨(R u65 Z128 65),Z1256,Z2340,Z3653⟩,⟨(R u12 Z513 12),Z1577,Z2649,Z3863⟩,⟨Z757,Z1811,(R u122 (R u121 Z2975 121) 122),Z3985⟩,⟨(R u20 Z1008 20),(R Z2034 u56 56),Z3427,Z4089⟩⟩,⟨⟨Z247,(R u92 Z1424 92),Z2399,Z3710⟩,⟨Z554,(R u92 Z1644 92),(R u120 Z2685 120),Z3901⟩,⟨(R u12 Z796 12),Z1869,(R u57 Z3124 57),Z4038⟩,⟨(R u21 Z1077 21),(R u57 Z2074 57),Z3470,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4132 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1154,(R (R Z2217 u105 105) u123 123),Z3550⟩,⟨Z334,Z1513,(R Z2483 u110 110),Z3773⟩,⟨Z650,Z1737,(R u120 Z2795 120),Z3946⟩,⟨(R u20 Z897 20),(R u37 Z1915 37),(R u64 Z3277 64),Z4059⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4151,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u120 Z1217 120),(R Z2273 u76 76),Z3608⟩,⟨Z406,Z1546,(R Z2615 u59 59),Z3823⟩,⟨Z724,Z1782,(R (R u120 Z2909 120) u128 128),Z3969⟩,⟨Z954,(R u101 Z1995 101),Z3337,Z4077⟩⟩,⟨⟨(R u20 (R u12 Z149 12) 20),(R (R (R Z1312 u10 10) u28 28) u58 58),Z2346,Z3661⟩,⟨(R u12 Z518 12),Z1585,(R u20 Z2657 20),Z3874⟩,⟨Z775,Z1818,(R u122 (R u121 Z2979 121) 122),Z3997⟩,⟨(R (R u20 Z1014 20) u28 28),(R u120 Z2045 120),Z3436,Z4097⟩⟩,⟨⟨(R Z270 u5 5),(R u92 (R (R Z1444 u76 76) u84 84) 92),Z2409,Z3716⟩,⟨(R Z559 u76 76),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2710 21) 37),Z3905⟩,⟨Z807,(R u37 Z1879 37),Z3166,Z4042⟩,⟨(R u21 Z1085 21),Z2117,Z3501,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4136,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1168 85),(R (R Z2222 u105 105) u123 123),Z3564⟩,⟨(R Z349 u69 69),Z1520,(R (R Z2487 u110 110) u128 128),Z3780⟩,⟨Z660,Z1752,Z2824,Z3952⟩,⟨Z903,(R u101 Z1941 101),Z3317,(R Z4064 u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4157,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u120 Z1224 120),(R u37 Z2287 37),Z3619⟩,⟨(R (R Z455 u89 89) u105 105),Z1560,Z2630,Z3835⟩,⟨Z736,Z1791,(R u57 Z2924 57),Z3973⟩,⟨(R (R Z983 u81 81) u84 84),(R u101 Z1999 101),Z3341,Z4081⟩⟩,⟨⟨(R u20 (R u12 Z158 12) 20),(R (R Z1364 u28 28) u59 59),Z2382,Z3668⟩,⟨(R u12 Z522 12),Z1606,(R u20 Z2667 20),Z3880⟩,⟨(R u12 Z782 12),(R Z1842 u44 44),(R u122 Z2998 122),Z4006⟩,⟨(R u21 Z1052 21),(R u120 Z2051 120),Z3446,(R Z4101 u127 127)⟩⟩,⟨⟨Z287,(R u21 Z1449 21),Z2417,Z3724⟩,⟨(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2736 85) 101),Z3909⟩,⟨Z817,(R u101 Z1890 101),(R Z3183 u58 58),Z4047⟩,⟨(R u85 Z1107 85),(R (R Z2142 u10 10) u58 58),Z3512,Z4118⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
