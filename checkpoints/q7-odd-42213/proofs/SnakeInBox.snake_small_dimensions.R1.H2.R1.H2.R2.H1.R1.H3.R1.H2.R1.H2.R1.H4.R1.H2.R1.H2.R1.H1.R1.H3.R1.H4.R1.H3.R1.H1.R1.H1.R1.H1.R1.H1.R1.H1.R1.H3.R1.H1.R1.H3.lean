import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2715733 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 47834058006599) (lf 3547567) (lf 9518817198302440767492)) (node (lf 99516339626117) (lf 123709622493337) (lf 3539327) (lf 99516339626117)) (node (lf 100616656707719) (lf 843849) (lf 116560447045686) (lf 100616656707719)) (node (lf 136901614280873) (lf 1720444884832075870) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 13221666949) (lf 5436448837) (lf 3539285) (lf 13221666949)) (node (lf 47832446984199) (lf 53332555702301) (lf 139648178307096) (lf 47832446984199)) (node (lf 7315267629) (lf 1941613) (lf 16643981379) (lf 7315267629)) (node (lf 8389107741) (lf 3326211) (lf 8389107741) (lf 8389107741))) (node (node (lf 92919001325701) (lf 14966989007) (lf 3514795) (lf 92919001325701)) (node (lf 1286173) (lf 53332690001951) (lf 15033171998) (lf 1286173)) (node (lf 401449) (lf 1657385143260282928) (lf 136353669906516) (lf 401449)) (node (lf 8523341879) (lf 3326235) (lf 8523341879) (lf 8523341879))) (node (node (lf 46732801155093) (lf 51132995510293) (lf 3449251) (lf 46732801155093)) (node (lf 1351843) (lf 193520556802128) (lf 16644333688) (lf 1351843)) (node (lf 103366442524820) (lf 3080313) (lf 15772450916) (lf 103366442524820)) (node (lf 581699) (lf 3424565) (lf 581699) (lf 581699)))) (node (node (node (lf 1335431) (lf 56630687883271) (lf 3342663) (lf 1335431)) (node (lf 6641530511650192507012) (lf 6376087635) (lf 85772107743256) (lf 6641530511650192507012)) (node (lf 6789194545579406164104) (lf 6912811049) (lf 126456051843126) (lf 6789194545579406164104)) (node (lf 4094124083) (lf 1153061708313116862) (lf 4094124083) (lf 4094124083))) (node (node (lf 1543626759) (lf 14027432133) (lf 3490135) (lf 1543626759)) (node (lf 1261021641035644936) (lf 105181121517887267174711324) (lf 116558702215196) (lf 1261021641035644936)) (node (lf 15906250925) (lf 139104127590605) (lf 15033172040) (lf 15906250925)) (node (lf 139100906021045) (lf 3514795) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 10134659219) (lf 6510223439) (lf 3342691) (lf 10134659219)) (node (lf 88521223397525) (lf 52232909938719) (lf 17046683678) (lf 88521223397525)) (node (lf 3959857203) (lf 1666398938913718322) (lf 126458199326806) (lf 3959857203)) (node (lf 69823216705591) (lf 3178789) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 83417800140907063963435012) (lf 1531274456545656852) (lf 3219847) (lf 83417800140907063963435012)) (node (lf 99517145063557) (lf 106993846205060452603936802) (lf 123156577386536) (lf 99517145063557)) (node (lf 1499191) (lf 8389615675) (lf 15772467302) (lf 1499191)) (node (lf 1630403) (lf 3408183) (lf 1630403) (lf 1630403)))) (node (node (node (lf 873787397950718084) (lf 40136939708425) (lf 3260747) (lf 873787397950718084)) (node (lf 30238650343447) (lf 53332555817045) (lf 10201137176) (lf 30238650343447)) (node (lf 828759099802157192) (lf 991273) (lf 589891) (lf 828759099802157192)) (node (lf 4094124085) (lf 141304224751841) (lf 4094124085) (lf 4094124085))) (node (node (lf 11208302727) (lf 6376005711) (lf 3490139) (lf 11208302727)) (node (lf 7969822190145161576596) (lf 139103322218653) (lf 126454307012636) (lf 7969822190145161576596)) (node (lf 7449485359) (lf 1957999) (lf 1925192) (lf 7449485359)) (node (lf 139100905971869) (lf 3227925) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 29138736029715) (lf 6510223377) (lf 3359091) (lf 29138736029715)) (node (lf 10551960982613777399822) (lf 105784551419033653416149022) (lf 1335368) (lf 10551960982613777399822)) (node (lf 1482805) (lf 2039991) (lf 139652339056726) (lf 1482805)) (node (lf 96114251522628260181950494) (lf 3309863) (lf 96114251522628260181950494) (lf 96114251522628260181950494))) (node (node (lf 99516339626131) (lf 1540282755446358086) (lf 3441021) (lf 99516339626131)) (node (lf 125906229436549) (lf 15369535652) (lf 12080185396) (lf 125906229436549)) (node (lf 1396146124410372118) (lf 1711436586065690716) (lf 16643981419) (lf 1396146124410372118)) (node (lf 46734143692805) (lf 3277117) (lf 46734143692805) (lf 46734143692805)))) (node (node (node (lf 2483200005) (lf 1695939) (lf 3375445) (lf 2483200005)) (node (lf 47832447000599) (lf 53332555767885) (lf 126454038577176) (lf 47832447000599)) (node (lf 1433773) (lf 909419) (lf 15033983072) (lf 1433773)) (node (lf 4094074909) (lf 3195139) (lf 4094074909) (lf 4094074909))) (node (node (lf 40133852209157) (lf 5302181903) (lf 3318163) (lf 40133852209157)) (node (lf 1269787) (lf 53332690034775) (lf 12214255646) (lf 1269787)) (node (lf 12819243183) (lf 69826438291535) (lf 117661971955796) (lf 12819243183)) (node (lf 4228341791) (lf 3473689) (lf 4228341791) (lf 4228341791))) (node (node (lf 29139004497941) (lf 5704933395) (lf 3252619) (lf 29139004497941)) (node (lf 123705863905425) (lf 140202833862863) (lf 15435874339) (lf 123705863905425)) (node (lf 1387137825643986964) (lf 1892567) (lf 136354475212896) (lf 1387137825643986964)) (node (lf 175926021685296) (lf 3309867) (lf 175926021685296) (lf 175926021685296))) (node (node (lf 117108525703317) (lf 12617996332616565440534) (lf 3383707) (lf 117108525703317)) (node (lf 56628540137479) (lf 130857387475110) (lf 126455917625396) (lf 56628540137479)) (node (lf 101717107974297) (lf 141304224653501) (lf 139654620758136) (lf 101717107974297)) (node (lf 125908377247941) (lf 3408193) (lf 125908377247941) (lf 125908377247941))))) (node (node (node (node (lf 1335429) (lf 56630687899719) (lf 3178821) (lf 1335429)) (node (lf 117108525670533) (lf 136903762026649) (lf 9663922192) (lf 117108525670533)) (node (lf 127004935774343) (lf 843817) (lf 117659958689846) (lf 127004935774343)) (node (lf 136901614280857) (lf 1720444884832075838) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 1543577607) (lf 6241787981) (lf 3359063) (lf 1543577607)) (node (lf 100615582834823) (lf 68725718556749) (lf 10469228572) (lf 100615582834823)) (node (lf 4094009381) (lf 8389501029) (lf 16644595832) (lf 4094009381)) (node (lf 68723570810909) (lf 3350935) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 92919001391241) (lf 16040730831) (lf 3539297) (lf 92919001391241)) (node (lf 33537051025429) (lf 69825498701903) (lf 15301640222) (lf 33537051025429)) (node (lf 401425) (lf 1007699) (lf 138552693194836) (lf 401425)) (node (lf 4228243487) (lf 3359007) (lf 4228243487) (lf 4228243487))) (node (node (lf 29139004465157) (lf 1531274456545771588) (lf 3506553) (lf 29139004465157)) (node (lf 1368227) (lf 9445746397716005191888) (lf 13087604776) (lf 1368227)) (node (lf 101167217803412) (lf 140754200232120) (lf 136354743648356) (lf 101167217803412)) (node (lf 680003) (lf 3506485) (lf 680003) (lf 680003)))) (node (node (node (lf 1597575) (lf 98531217785703672605851654) (lf 3162443) (lf 1597575)) (node (lf 1237015) (lf 104576584825608357357961242) (lf 10200793112) (lf 1237015)) (node (lf 828759099802173604) (lf 991333) (lf 12214689846) (lf 828759099802173604)) (node (lf 12819341499) (lf 141304359002361) (lf 12819341499) (lf 12819341499))) (node (node (lf 2617434119) (lf 14832771277) (lf 3539287) (lf 2617434119)) (node (lf 153933305790472) (lf 139103322218715) (lf 117658213859356) (lf 153933305790472)) (node (lf 15906349229) (lf 139104127590573) (lf 15301640264) (lf 15906349229)) (node (lf 139100906021021) (lf 3547567) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 10403094675) (lf 6510223437) (lf 3285391) (lf 10403094675)) (node (lf 103914654638235) (lf 69825364418639) (lf 11275624488) (lf 103914654638235)) (node (lf 3557187603) (lf 2089209) (lf 14362173526) (lf 3557187603)) (node (lf 69823216705567) (lf 3309861) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 83418980732527781374738436) (lf 120960776315076) (lf 3375485) (lf 83418980732527781374738436)) (node (lf 125906229469349) (lf 1876069) (lf 126455112319016) (lf 125906229469349)) (node (lf 34638307680279) (lf 8523833435) (lf 136354877866086) (lf 34638307680279)) (node (lf 1613893) (lf 3424567) (lf 1613893) (lf 1613893)))) (node (node (node (lf 1409359877) (lf 12175328519692063703106) (lf 3293515) (lf 1409359877)) (node (lf 47830836387863) (lf 68725987057755) (lf 117657945423896) (lf 47830836387863)) (node (lf 385069) (lf 598057) (lf 1597512) (lf 385069)) (node (lf 4094124061) (lf 141304291852512) (lf 4094124061) (lf 4094124061))) (node (node (lf 13355786375) (lf 7449747535) (lf 3178845) (lf 13355786375)) (node (lf 7969822186296669536392) (lf 139103053717661) (lf 136349911810076) (lf 7969822186296669536392)) (node (lf 7449468967) (lf 8523735143) (lf 16643981384) (lf 7449468967)) (node (lf 139100905906333) (lf 3375385) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 46730922074131) (lf 114912791199888) (lf 3391859) (lf 46730922074131)) (node (lf 88521223381137) (lf 105785658228184424664121374) (lf 14362632278) (lf 88521223381137)) (node (lf 33538661834773) (lf 2089191) (lf 125359358771296) (lf 33538661834773)) (node (lf 175926021685296) (lf 3195179) (lf 175926021685296) (lf 175926021685296))) (node (node (lf 117108525670547) (lf 1540282755446358038) (lf 3506557) (lf 117108525670547)) (node (lf 1368103) (lf 129757741613220) (lf 117659824472116) (lf 1368103)) (node (lf 1396149973036613654) (lf 1711436586065690684) (lf 16644923512) (lf 1396149973036613654)) (node (lf 55531042086981) (lf 3277119) (lf 55531042086981) (lf 55531042086981)))) (node (node (node (lf 4630814725) (lf 1794255) (lf 3391829) (lf 4630814725)) (node (lf 47832446984211) (lf 68725987057749) (lf 10201423896) (lf 47832446984211)) (node (lf 1053944579064430754) (lf 876643) (lf 15302418532) (lf 1053944579064430754)) (node (lf 8389107765) (lf 3227907) (lf 8389107765) (lf 8389107765))) (node (node (lf 92918464454791) (lf 7449862223) (lf 3375457) (lf 92918464454791)) (node (lf 10404224882845128286226) (lf 69825498701915) (lf 589854) (lf 10404224882845128286226)) (node (lf 1450033) (lf 69826438291503) (lf 123159530176596) (lf 1450033)) (node (lf 8523341883) (lf 3490073) (lf 8523341883) (lf 8523341883))) (node (node (lf 46731190542357) (lf 6107619411) (lf 3375481) (lf 46731190542357)) (node (lf 303139) (lf 1843297) (lf 15436374118) (lf 303139)) (node (lf 1387141674136010772) (lf 1892535) (lf 138553498501216) (lf 1387141674136010772)) (node (lf 21475344432) (lf 3326251) (lf 21475344432) (lf 21475344432))) (node (node (lf 99516071190661) (lf 999917878962077846) (lf 3408255) (lf 99516071190661)) (node (lf 88859811084653856798556166) (lf 843877) (lf 136351522422836) (lf 88859811084653856798556166)) (node (lf 101717107875993) (lf 140754468831452) (lf 139654889193596) (lf 101717107875993)) (node (lf 125908377182341) (lf 3440961) (lf 125908377182341) (lf 125908377182341))))) (node (node (node (node (lf 1597573) (lf 47833655336967) (lf 3227973) (lf 1597573)) (node (lf 117110136348821) (lf 136904298930329) (lf 126453501706256) (lf 117110136348821)) (node (lf 8486322024707295297670) (lf 8121016393) (lf 123157516910646) (lf 8486322024707295297670)) (node (lf 136901614182553) (lf 1720444884831944766) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 2617319431) (lf 6241755205) (lf 3408215) (lf 2617319431)) (node (lf 1253401) (lf 68725718556701) (lf 100066027552796) (lf 1253401)) (node (lf 7315365933) (lf 8389501005) (lf 14227767368) (lf 7315365933)) (node (lf 95509714816837451367415836) (lf 3416479) (lf 95509714816837451367415836) (lf 95509714816837451367415836))) (node (node (lf 1543675923) (lf 53331750412361) (lf 3228003) (lf 1543675923)) (node (lf 51129237069845) (lf 69825498701855) (lf 15435874334) (lf 51129237069845)) (node (lf 97318524493969) (lf 1007667) (lf 139652204838996) (lf 97318524493969)) (node (lf 8523341871) (lf 3440927) (lf 8523341871) (lf 8523341871))) (node (node (lf 46732801187861) (lf 1531274456545771540) (lf 3539321) (lf 46732801187861)) (node (lf 1351717) (lf 9445746397716005191840) (lf 11274879016) (lf 1351717)) (node (lf 103366241058964) (lf 8523849851) (lf 139653278580836) (lf 103366241058964)) (node (lf 811075) (lf 3522869) (lf 811075) (lf 811075)))) (node (node (node (lf 1335443) (lf 1035941177349128326) (lf 3195211) (lf 1335443)) (node (lf 30238247673875) (lf 122060556427418) (lf 98966247473176) (lf 30238247673875)) (node (lf 792726454291169416) (lf 827465) (lf 136351656640566) (lf 792726454291169416)) (node (lf 12685107355) (lf 141304359002337) (lf 12685107355) (lf 12685107355))) (node (node (lf 4765048839) (lf 15906513101) (lf 3391835) (lf 4765048839)) (node (lf 153933305774088) (lf 139103322218709) (lf 123155772080156) (lf 153933305774088)) (node (lf 3288719399) (lf 1067481769849749676) (lf 15435874376) (lf 3288719399)) (node (lf 103915996946589) (lf 3383707) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 10403111059) (lf 6510223433) (lf 3457393) (lf 10403111059)) (node (lf 103914654638229) (lf 52232641437727) (lf 1597603) (lf 103914654638229)) (node (lf 3959873587) (lf 2040039) (lf 136353804124246) (lf 3959873587)) (node (lf 69823216672815) (lf 3211559) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 86321931657363) (lf 120960776315028) (lf 3391869) (lf 86321931657363)) (node (lf 125905424130181) (lf 130307497435301) (lf 136350717116456) (lf 125905424130181)) (node (lf 1396149973036711974) (lf 8523833403) (lf 138553901154406) (lf 1396149973036711974)) (node (lf 46734412161093) (lf 3506487) (lf 46734412161093) (lf 46734412161093)))) (node (node (node (lf 2483101701) (lf 1679555) (lf 3342667) (lf 2483101701)) (node (lf 30238247673863) (lf 53332555816989) (lf 123155503644696) (lf 30238247673863)) (node (lf 483373) (lf 8120770601) (lf 14227767363) (lf 483373)) (node (lf 8389107771) (lf 3162371) (lf 8389107771) (lf 8389107771))) (node (node (lf 1122313) (lf 6375989319) (lf 3277149) (lf 1122313)) (node (lf 7969822190145161576584) (lf 139103053652125) (lf 139648446742556) (lf 7969822190145161576584)) (node (lf 7449600047) (lf 8523735119) (lf 16912449608) (lf 7449600047)) (node (lf 851282596235411612) (lf 3408153) (lf 851282596235411612) (lf 851282596235411612))) (node (node (lf 29139004465171) (lf 5839167571) (lf 3506547) (lf 29139004465171)) (node (lf 123705863938201) (lf 123710025195735) (lf 15033720928) (lf 123705863938201)) (node (lf 1387141674136125476) (lf 2089175) (lf 126458870415456) (lf 1387141674136125476)) (node (lf 175926021685296) (lf 3244331) (lf 175926021685296) (lf 175926021685296))) (node (node (lf 117110136283283) (lf 1540278906820018198) (lf 3539325) (lf 117110136283283)) (node (lf 56628540153895) (lf 1892455) (lf 123157382692916) (lf 56628540153895)) (node (lf 855785096552431766) (lf 1711436586065559612) (lf 17046683755) (lf 855785096552431766)) (node (lf 55531042021381) (lf 3350935) (lf 55531042021381) (lf 55531042021381)))) (node (node (node (lf 11074084997) (lf 1794243) (lf 3424597) (lf 11074084997)) (node (lf 47830836371463) (lf 53332555767837) (lf 136349643374616) (lf 47830836371463)) (node (lf 3288703013) (lf 1007723) (lf 15435874371) (lf 3288703013)) (node (lf 4094009373) (lf 3252619) (lf 4094009373) (lf 4094009373))) (node (node (lf 92919001325703) (lf 7449731087) (lf 3408225) (lf 92919001325703)) (node (lf 10404369013426366930962) (lf 53332690001999) (lf 14227767326) (lf 10404369013426366930962)) (node (lf 401455) (lf 7449976881) (lf 126458065109076) (lf 401455)) (node (lf 4228309039) (lf 3522841) (lf 4228309039) (lf 4228309039))) (node (node (lf 29138736029701) (lf 5839151123) (lf 3408249) (lf 29138736029701)) (node (lf 319523) (lf 193520556818524) (lf 1925283) (lf 319523)) (node (lf 103916265447573) (lf 1761463) (lf 139653010145376) (lf 103916265447573)) (node (lf 21475328048) (lf 3375413) (lf 21475328048) (lf 21475328048))) (node (node (lf 117108257235077) (lf 123709622509781) (lf 3441023) (lf 117108257235077)) (node (lf 96218610196615) (lf 6913040457) (lf 139650057355316) (lf 96218610196615)) (node (lf 136901614297257) (lf 140754468700348) (lf 136901614297257) (lf 136901614297257)) (node (lf 954875284410613892) (lf 3506497) (lf 954875284410613892) (lf 954875284410613892))))) (node (node (node (node (lf 1204359) (lf 56630687948871) (lf 3260741) (lf 1204359)) (node (lf 117110136283269) (lf 6376104027) (lf 136349106503696) (lf 117110136283269)) (node (lf 1384489) (lf 8121016361) (lf 125356540198966) (lf 1384489)) (node (lf 4228358203) (lf 1720444884026638398) (lf 4228358203) (lf 4228358203))) (node (node (lf 4764803079) (lf 7315497029) (lf 3424599) (lf 4764803079)) (node (lf 153933305790484) (lf 105181121531399715726917660) (lf 10469572636) (lf 153933305790484)) (node (lf 12685025453) (lf 8389500973) (lf 14362001480) (lf 12685025453)) (node (lf 103916399665309) (lf 3449251) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 1812111379) (lf 5436465225) (lf 3309923) (lf 1812111379)) (node (lf 51131384569877) (lf 69825364451415) (lf 16643981342) (lf 51131384569877)) (node (lf 3691421747) (lf 679987) (lf 123159664394326) (lf 3691421747)) (node (lf 8523341855) (lf 3490079) (lf 8523341855) (lf 8523341855))) (node (node (lf 46732801122309) (lf 1531270608053633044) (lf 3187075) (lf 46732801122309)) (node (lf 88255274378863047984037892) (lf 9445746396616225063072) (lf 117659019165736) (lf 88255274378863047984037892)) (node (lf 846777897163456660) (lf 8389615707) (lf 15435915366) (lf 846777897163456660)) (node (lf 1614019) (lf 3359031) (lf 1614019) (lf 1614019)))) (node (node (node (lf 1597587) (lf 4899528773) (lf 3244363) (lf 1597587)) (node (lf 47830433718291) (lf 1810525) (lf 100065759117336) (lf 47830433718291)) (node (lf 828755251310133384) (lf 991305) (lf 139650191573046) (lf 828755251310133384)) (node (lf 1548349) (lf 141304358969569) (lf 1548349) (lf 1548349))) (node (node (lf 10134560903) (lf 15906480325) (lf 3440987) (lf 10134560903)) (node (lf 6789122479188201341064) (lf 123709890928797) (lf 125354795368476) (lf 6789122479188201341064)) (node (lf 4228259887) (lf 1135037413930401964) (lf 876616) (lf 4228259887)) (node (lf 139100905971885) (lf 3178773) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 1220629) (lf 5436416017) (lf 3482023) (lf 1220629)) (node (lf 10551960982613777399830) (lf 69825364418591) (lf 589859) (lf 10551960982613777399830)) (node (lf 3691405331) (lf 2040023) (lf 138552827412566) (lf 3691405331)) (node (lf 69823216672799) (lf 3227943) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 99516071190675) (lf 1761367) (lf 3416479) (lf 99516071190675)) (node (lf 125906229502117) (lf 15839568036) (lf 100067638165556) (lf 125906229502117)) (node (lf 1396149973036711958) (lf 2072701) (lf 139653412798566) (lf 1396149973036711958)) (node (lf 55531042054213) (lf 3522871) (lf 55531042054213) (lf 55531042054213)))) (node (node (node (lf 4630585349) (lf 1794253) (lf 3359055) (lf 4630585349)) (node (lf 47830433718279) (lf 68725718605909) (lf 125354526933016) (lf 47830433718279)) (node (lf 10994736881380318609442) (lf 893035) (lf 14362894422) (lf 10994736881380318609442)) (node (lf 4094074925) (lf 3187075) (lf 4094074925) (lf 4094074925))) (node (node (lf 40133852209159) (lf 7449731143) (lf 3211615) (lf 40133852209159)) (node (lf 7969822190145161560200) (lf 1826911) (lf 12080021534) (lf 7969822190145161560200)) (node (lf 11879702695) (lf 8523735087) (lf 17046683720) (lf 11879702695)) (node (lf 4228341815) (lf 3424537) (lf 4228341815) (lf 4228341815))) (node (node (lf 46732801122323) (lf 6107603027) (lf 3539315) (lf 46732801122323)) (node (lf 123705863938193) (lf 140202833862875) (lf 15302156388) (lf 123705863938193)) (node (lf 1387141674136125460) (lf 2089143) (lf 15033262176) (lf 1387141674136125460)) (node (lf 21475344444) (lf 3260715) (lf 21475344444) (lf 21475344444))) (node (node (lf 99516339658901) (lf 1540282755446259734) (lf 3359103) (lf 99516339658901)) (node (lf 56628540203047) (lf 61029808136231) (lf 125356405981236) (lf 56628540203047)) (node (lf 101717107974313) (lf 1711436585126035516) (lf 138555109113976) (lf 101717107974313)) (node (lf 97926681079912863791333380) (lf 3375425) (lf 97926681079912863791333380) (lf 97926681079912863791333380)))) (node (node (node (lf 13221568645) (lf 1053962173398220994) (lf 3490133) (lf 13221568645)) (node (lf 47832447049751) (lf 68725987057741) (lf 138548666662936) (lf 47832447049751)) (node (lf 4094042157) (lf 1941739) (lf 15436636262) (lf 4094042157)) (node (lf 8389107757) (lf 3293443) (lf 8389107757) (lf 8389107757))) (node (node (lf 92918464454789) (lf 100949364644900102929432590) (lf 3490145) (lf 92918464454789)) (node (lf 102265051635858) (lf 69825498701911) (lf 14362001438) (lf 102265051635858)) (node (lf 401453) (lf 663601) (lf 14227955796) (lf 401453)) (node (lf 4228309023) (lf 3293467) (lf 4228309023) (lf 4228309023))) (node (node (lf 46730922074117) (lf 1744981) (lf 3424633) (lf 46730922074117)) (node (lf 811043) (lf 193520556818512) (lf 16643981347) (lf 811043)) (node (lf 103366442524836) (lf 2039929) (lf 126459138850916) (lf 103366442524836)) (node (lf 565315) (lf 3391797) (lf 565315) (lf 565315))) (node (node (lf 117110136316053) (lf 136904298930389) (lf 3506559) (lf 117110136316053)) (node (lf 127005338443943) (lf 991335) (lf 12214403126) (lf 127005338443943)) (node (lf 101716973658265) (lf 2089087) (lf 101716973658265) (lf 101716973658265)) (node (lf 1630279) (lf 3522881) (lf 1630279) (lf 1630279))))))
set_option maxRecDepth 65536 in
private def p2715733 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c22bec1bf03ad 0xaf4138457f8406 0xbfc2844581840e 0x16161b283848b07) (w 0x9541394587839e 0x162e1a183848b13 0xecc1d6842304ed 0xb0413b458d8156)) (q (w 0x51c03081568b1f 0x164e23c84228b23 0xecc1f3c47907cd 0x1840a380a702de) (w 0x165e237846c8b2b 0x2640534599887a 0x167619983828b37 0x326064804b017d))) (q (q (w 0x5ba2cfc5930765 0xfb42d0c385068a 0x10a41d383a908fa 0xd1c13945a3884e) (w 0x169e0a3816e8b4b 0x11da2d4c25504c9 0x168c13945ab88f2 0x16b612a809f059e)) (q (w 0x14922c7c0930b1d 0x16be24885330506 0x124429982850a51 0x11dc23c845a8b63) (w 0x1fc13645b386c2 0x16de23783f88b6b 0x10ea2dcc4690819 0x16f623b85bb88f2)))) (q (q (q (w 0x11441a445bf85be 0x60c27643ad875a 0xe3c1b1445182fe 0x1706237841a871f) (w 0x16ec21145c3887a 0x16ee220843e8847 0x16dc1ef45c587fa 0x10720e9c1d30b8f)) (q (w 0xd0c1c045c988c2 0xe122e6c2710b97 0x11e41fb45cf8382 0x174e1c6837c8ba3) (w 0x118a2eac3e707ed 0x10fe21f83610752 0x84c1ec84390825 0x8f42e645d7822e))) (q (q (w 0x63c1be42398472 0x45c1d183da847b 0x17362c5827087b7 0x9b22ecc1b106f9) (w 0x17140ed45db8566 0xf7a2eec2df0b8b 0x148c00845df88de 0x11041f1452389c2)) (q (w 0x99c0ac841f0bc3 0x174423b45e3828e 0x1746220841e88ef 0x179607080e3021d) (w 0xfec22fc46108bd 0x99c2e0845c8bcf 0xe122f4c25506c2 0xf6408b45eb86d6))))) (q (q (q (q (w 0x17b615885d887b3 0x75a2f7c58b04e5 0x7040b645d58baa 0x17ce2be848a8be3) (w 0x17322dbc5b708d9 0xe9c1d4847d0852 0xafc0b683eb07da 0x118421345cd8382)) (q (w 0x9c42fac47d084f 0xd141a385cf0bef 0x76a2e6c2bf0b9a 0x11841f545f9838e) (w 0xfae1c2816d08fa 0xf5423ec4590735 0x6bc08d45fb8002 0x11f420741af8352))) (q (q (w 0xdd223ec2130002 0x51c0aa45fd8b32 0x180622c840e8bff 0x76a301c2bf04e1) (w 0xca417746058382 0x18260a3816c8c0f 0x6ae0d581b30235 0xb1416f85bd0709)) (q (w 0xe8c1d041b3838e 0xe8e22084288743 0x1c40b0442987da 0x18361b283708c17) (w 0xb82307c1c10c11 0xfb40b945998b32 0x184e0cd85908c23 0x9c230ac19b02ad)))) (q (q (q (w 0x171c0eb461784aa 0x93417045c782ae 0x17f62fe82dc8c33 0xdca30dc32706e5) (w 0xeac1de461d867a 0x94612882de877b 0x11c230fc1ef04c5 0xd0c13245c98b92)) (q (w 0xea4238841f06ea 0xea61f083e3074e 0xe6e1ce839b0001 0xd1c1d3841d04c9) (w 0xea41ba815708e2 0xe9e030819b073b 0xfba113c22706e1 0xeac1f243e18756))) (q (q (w 0xf962fd81168757 0xd141d4c3a902ad 0xe9c0cd806107df 0x10761868564874f) (w 0x84a1eac3d5022d 0x69c08d440f881e 0x16dc1bb41a7835a 0x98c1a18374883f)) (q (w 0x106e1d2841b08da 0xed2226c44f0899 0x99a227c3df08de 0xd141c2447183d6) (w 0x17ee2e083b48b6f 0xe561cb83950001 0xf721cbc29d04c9 0x167c13a46218b26)))))) (q (q (q (q (q (w 0x188e12a80990b36 0x29a312c29d05b9 0x98a313c2650bf6 0x11841db462983d6) (w 0x118605383fb076f 0x12ea315c1c7097d 0xe4056462d838e 0x7ec178462f80ba)) (q (w 0x18ce0cd83728c63 0x11b40ab834506e9 0x55a1d2c3a507be 0xf7e05383bb0bc2) (w 0x108e13b842305bd 0x16b2236c0930975 0x1941d445e1839e 0x6fc30443a98346))) (q (q (w 0x18de0e383848c6b 0x16e610985b9086d 0x188a214c42904e9 0xc4c294462380b6) (w 0x118623081dc8c73 0x18da1d4c2a50751 0xa942d44637859e 0x18ee19983808b53)) (q (w 0x175a31ec2a504c9 0x161a19cc3390676 0xc8c1b9433b859e 0x161e2c9845a86e7) (w 0x14b231fc5f50b11 0xcea320c315060e 0xcee04f82cf0c7e 0x58a1d0c3a10001)))) (q (q (q (w 0x11dc1c3463f81e2 0x71c19981d90c87 0x10041ff4645859e 0x76624081d907ff) (w 0xb3c31b85f504e5 0xd941ba440186ca 0x1926156826c8c8f 0x76a325c3650c6d)) (q (w 0x129a326c3610bce 0x1012327c5350342 0x10160fb82130c02 0x7f20f4c1e90419) (w 0x38c08241fd83ce 0x41618f832c81c7 0x3ea106c31f065d 0x77c0fb40dd81ba))) (q (q (w 0x7de0f0820a81f7 0x39a105c31b05d1 0xb2c11c40db81b6 0x8e618c833881cf) (w 0x2174c39f0001 0xf4c08b40018732 0x45e1eb8116863f 0x84a196c40b0425)) (q (w 0x1044109432f881a 0xe6620982128673 0x8fa109c4150425 0x10b4145423f882e) (w 0xf4e218828a873f 0x82a145c42f0515 0x112410543d7888a 0x82e223820a8817))))) (q (q (q (q (w 0xd22206c4530691 0x11541a4441188ae 0xf0e23c83c28693 0xe7a11fc479047d) (w 0x11bc206439f88de 0xeee22083ba881b 0xf4a1e3c441078d 0x119c19643d38882)) (q (w 0x62348000865b 0xcba18fc469063d 0x11641d8432f88d2 0xf3e22c83ce8763) (w 0x101a1ebc45907ad 0x112c08b44078896 0xce62258338822f 0xba21dfc439077d))) (q (q (w 0x10e41cc42e98872 0xf061fa83c08733 0x4210cc2190021 0x85400841e783ce) (w 0x87610e8010842b 0x421fac4e30021 0x144c00844138a36 0x105e28b8010882b)) (q (w 0x42216c51f0021 0x3c10f40118a32 0x10be266821e801f 0x87a002c005043d) (w 0x1374217400b8016 0x102e06f840a843f 0xf5a105c0df0415 0x132c1fa40df81be)))) (q (q (q (w 0xfd626b841287af 0x105a209c4d10829 0x136c216441589a6 0x4626a8010882f) (w 0x52e0a5814907c9 0xf960df809f02dd 0x1204216c3e102dd 0x414095837c885f)) (q (w 0x10c60758162820b 0x71c1b085e703ad 0xf92220c1990873 0xc3c2954445828e) (w 0x4141bd44478616 0x12ec0df84fe820b 0x112e2f383608893 0x11f2229c36d0b9d))) (q (q (w 0xe7222ac25904ae 0x2341cd439d87de 0x115e15d85ea87df 0x1166124824b0425) (w 0xaec22b85bd05b9 0x53c0b744678522 0xb72046c08d08d3 0x5ba237c2910576)) (q (w 0x71c2634479868e 0x69408b83f088fb 0xfc61a2816c834b 0xfba0e5c1cb0709) (w 0x16ac2d043ef812a 0x110c21d83e10997 0x134618e8370899b 0xe0a269c36906e9))))))) (q (q (q (q (q (q (w 0xe1a26ac12f0262 0x1352098c12f0262 0xfc6097812d07e2 0x1356097812d02e5) (w 0xdda18bc31709a1 0x65426944d1823e 0x135e1de846489a7 0x137618e83190701)) (q (w 0x6560ca81b903ad 0x14007800b07e9 0x48609084d08373 0xe0a1fac3bb014d) (w 0x16ac1c244d186da 0x7461f981d089c7 0x75a1f9c3ff03ad 0x76a1dbc3b707f6))) (q (q (w 0xf9c26543fb8c86 0x144e0e683d88997 0xaee16182bb081d 0x145e1fb83e702dd) (w 0x67c193841f03b9 0x107e0e084ca864f 0xe02265c5c304c9 0x71c1fd451986ca)) (q (w 0x10fc16e451b858a 0x6f407b816c887f 0xfbc07c817081ef 0x147e1ec83d505d2) (w 0x16862e0845d06c1 0xe1a2dec1c103ad 0xa141c745c388fe 0x17ae1a182728bcf)))) (q (q (q (w 0x1806058802f016d 0x100e1ca840301f5 0x175a2ccc59906ed 0xe1411b833706da) (w 0x164c2d58271070e 0xccc1d185c28c87 0xb0416f457f8afe 0xd0c2c982728b87)) (q (w 0x6ce16f81b30876 0xcd410080e7047d 0x9b2073c5ab0b26 0x4840ee423f84fa) (w 0x16cc1c14121833e 0xa24132427d86ca 0x26413a4287850e 0xd0e2c383608513))) (q (q (w 0xd84328c3e708b5 0x19560a3865382de 0x9b232bc14702ad 0x76a32cc26b0042) (w 0xa74134465b837e 0x7042d1465d80b6 0x18741c1465f857e 0xfe423d846b03aa)) (q (w 0x51c0cd840d075a 0x7041b281e503c6 0x187615f862487f3 0x16d2330c45b06c1) (w 0xc3c28845b58502 0x19960cd81d68cc7 0x10aa333c06502ad 0xeac0ab442d885a))))) (q (q (q (q (w 0xe44158837c8cd3 0x19b61c885ec8cd7 0x442337c27f0c91 0x145c0eb46718276) (w 0x51c0df819b0a2f 0x19d618085108ce7 0xe0a33bc34d0a3a 0x6fc2ea46798382)) (q (w 0x181c0fe82f08cf7 0x51c0e0816e8cfb 0x173607a85cc8cff 0x1a060a3819902ad) (w 0x176a329c3450ca5 0x32c1be468380f2 0xd942d985ce8d0b 0x1a1e23183608b9f))) (q (q (w 0xa32344c44b03b9 0x7040ea42d585aa 0x1a3616b828c8d17 0x90e12082430711) (w 0x186a114c22904d5 0x4ac1064389833e 0x198c33b85208c37 0xdde0cd83768cc7)) (q (w 0xe1a1a0c44d0681 0x394179444d8b7e 0x50419983fa85e7 0x19de156826a8b7f) (w 0x1a3e156838d06f5 0x1a46075806f02c5 0x5c2218c1770861 0x3ac0af46938b4a)))) (q (q (q (w 0x15c03383a08d2b 0x106e14d841a8d2f 0x5ba16ac2ab05a9 0x164c1f380990b4a) (w 0x52e0a581568d33 0x9460a185c504a1 0xd3426c8301099d 0x9cc2d9858a89b3)) (q (w 0xd0e16781c70686 0x2b21dbc3b7014d 0x1a1a26bc36109ae 0xd0a2e2c0a70776) (w 0x172c13943438126 0x137e18784de8b97 0x7f2343c32105dd 0xa141b1469b845e))) (q (q (w 0x1a7e159837c8d3b 0x75a120c24105cd 0x88c15446a1838e 0x133c26c84de8553) (w 0x82e0f2820a899f 0x102a06fc1e501bd 0x8ac11441e583ca 0x8ae0bf86908453)) (q (w 0x39a193c13f064d 0xafc0d940e78596 0x102e15f857e8367 0x1a7a073c24701cd) (w 0x8e406f42478362 0x49409a818707aa 0xc5c1b885850702 0x165c206839f08fe)))))) (q (q (q (q (q (w 0x11c2c484250746 0x954331814f0136 0x61c1ea4047899e 0x16141c08125026a) (w 0x165c23f831706e2 0x28413a84250746 0xebc1d88395040a 0x144a09ac4cf0cc6)) (q (w 0xdc42c28125030e 0xe8c2cb847f062e 0xf5211cc4cf084a 0x11ac26e8371024a) (w 0x73420683ad08f6 0xe7e267816b030e 0x84c03480c307a5 0x165c206831702a6))) (q (q (w 0xe7c1c2847b08fe 0x9c4100820303ca 0xe6c17483a10472 0x4d433180a10132) (w 0x30c05d4069899e 0x61c19a83990516 0xefc18b85850702 0x109c11c859708fe)) (q (w 0x1a42c484250746 0xcec12a8663008e 0x11e0f681f103de 0x5ac1d081e50759) (w 0x161410282030136 0x164c2d5827104e6 0x992034c4cf0cc6 0x11ac20c8375008e)))) (q (q (q (w 0x9540f781f100d2 0xf6c19181e4808f 0x61c0e681250692 0xdc41ba820302d6) (w 0x9c4139858509ba 0x17442c985ab08e6 0x95402382630832 0x133c2014047899e)) (q (w 0xf9c2c9869280d3 0x29c2cf85888187 0xdd42e4863c824b 0x5b209ac345068e) (w 0x6e20a9c1870312 0x23c139416b8ac2 0xcbc21b82d2811f 0x6261018274830f))) (q (q (w 0x1a4109829704c5 0x5c2034c4cf0742 0x98a0a7c09b029e 0x165c2e082a3044e) (w 0xb1416085508373 0x12fc15f84c883cb 0x73c2f741e583ca 0xb920f7c09f059e)) (q (w 0xb2413942278482 0x194c1c142398126 0x7de20481f68483 0x88e16f822305b9) (w 0x2169c4cf0729 0x133c22a4001899e 0xcbe26783a08647 0xba219ac4cf0735))))) (q (q (q (q (w 0x133c1ec42e9899e 0xdc626783da8693 0xc7a1c0c4cf07a9 0x133c08b431f899e) (w 0xe5626785d6822f 0xfba0d2c4cf0349 0x133c28f439b899e 0xe862678642873f)) (q (w 0x1a5a0a5c4cf0295 0x66c32343b1899e 0xd441a6850887a7 0x1264021848487ab) (w 0xb142db85c687b3 0xf4406e43db838e 0xce421a43d185d2 0xa419743ef8552))) (q (q (w 0x31402a80cf01a2 0xa4068405580c6 0x15c1d880bd019e 0xf0421980550552) (w 0x88c1198213065a 0xf0c18c82dd05be 0xa61fe85bb07ee 0xa202ac2e90691)) (q (w 0xdb41ed81d70cc6 0xe1c2c28457070a 0x1202014c2c5038e 0x71c01480bd87e6) (w 0x36c17483ca8053 0x3461a6856e818b 0x26409242a98696 0xec61978212870b)))) (q (q (q (w 0x5540ab80190189 0x4960498124818b 0x18fa1e0c17702bd 0x5ba0bcc07b02f2) (w 0x199a1e1c1bf0cf6 0x7b41d843cb8332 0x51c04c816e87b7 0xb3c049827287e7)) (q (w 0xd9415f80468807 0x2d402480b6808f 0x3d607a86088093 0x2da204c3650b39) (w 0x7fc17c407d80fa 0x10de04c80c2884b 0x7da22ac09904ed 0xd1c14441f7865e))) (q (q (w 0x197c13b417182e2 0x8c41d8446b857e 0x26423c82888463 0x116c2c9846507c2) (w 0x11e60cd868888e7 0x15a2267c5d507e5 0x1366298834d0602 0x197c2d2842f070d)) (q (w 0x137615f80990382 0x31226fc13f0729 0x3d40ab816f008a 0xe241b980f9028e) (w 0xf841b2819b0c1e 0x11ec2cb84810756 0x183a07ac1c10812 0xbdc1f540f981e6)))))))) (q (q (q (q (q (q (q (w 0xafc32f846b0b4a 0xe2604c81c109ba 0x18ea1f5c5a5085d 0x764204442f8bee) (w 0xe7e028839e83b3 0x116222ac2bf08a9 0x11ae16e82df0526 0x17a223dc3650c75)) (q (w 0x940b844dd83d6 0xf32013c099004e 0xd220b8c0dd063e 0x14c20ddc1c50376) (w 0x9540dc41c5861e 0xc7e07981728373 0x71626c81c50ae5 0xf92119c2330729))) (q (q (w 0x1366160809f0b4a 0x1462289c01f03f9 0x8de1658271046e 0xce619c8435054d) (w 0x8d400b82110809 0x162414382750152 0x9541328267044a 0x127c1c685ec8153)) (q (w 0x123424a84a10912 0x7c410083b08423 0xc7418d83ac850f 0x72e1b681ca875b) (w 0xcb4203820101f5 0x8941538433086a 0x8961cc820a81f7 0xa9e1518297081d)))) (q (q (q (w 0x7b60f68205050d 0x1932143c09b08d1 0x71408d432d8282 0x6ae0e281aa8237) (w 0x6ba0d3c1c5034d 0x71400241af838a 0x2e0e2800a800b 0xd22007c1c5001d)) (q (w 0x2c20b41c5837a 0x58a002c005001e 0x18424740e181c2 0xd140aa436d89de) (w 0x6440cb8348868b 0xd161a28374880b 0xdd6050820504e9 0x34e25180d30905))) (q (q (w 0xdf2203c0eb05e1 0x24c05341ab8356 0xf0607583c0881f 0x166a219c11d03b9) (w 0x37221ac465077a 0x7c41ed44698266 0x14c02f832e87b7 0x69e0d381648913)) (q (w 0x36a24fc343096d 0x36e0ac81570246 0x48e3048469070d 0x11a6259805b0939) (w 0x147e245805b0945 0x132a298c2cf098d 0x132e12a861d053a 0x13e21c5c38b06f9))))) (q (q (q (q (w 0x17ec2cd4561869a 0xce22b4c25504ce 0x197c2c4457383e6 0xe8c054457f857e) (w 0xfa41f685c10776 0x4dc0d786948153 0x11a2cdc10f0222 0x8bc10640478536)) (q (w 0xbba2cfc2ef0b3b 0x166a1bcc16706f2 0x5ba2cdc0eb0bca 0x2641fa45c987d2) (w 0x15a602d856887eb 0x12be02d866d095d 0xbc4177812b0b39 0x167607581670257))) (q (q (w 0xbc417780210d35 0x2322eac1630043 0x175e19783f507da 0x18422f2c5e1096d) (w 0x188c1fa85d7005a 0x7d413082130672 0x131a0f9c09903e6 0x14340fac1c10b5a)) (q (w 0xfd609e81da8673 0x7ca2d6c0eb0ba9 0x6042d641f3858e 0x17a619882f88baf) (w 0x55a2f6c33d0c65 0x4dc07145a58b4a 0x4de1f083f281c7 0x12822cac1bf0b29)))) (q (q (q (w 0x81c1d845f78696 0x7fc2f443b18412 0x17ee0fa85788bd3 0xf9c2d583cd0245) (w 0x5640f883dd0002 0x60e081470bc6 0x992091c29103d9 0x17041e582670ae6)) (q (w 0x6c07d41ed8bbe 0x564133826504ea 0x177c2e083a30796 0x9540b783e907da) (w 0x10b42c4401b828e 0x7040f685c881f7 0x51c12a82cb058e 0x9d61ad856a83db))) (q (q (w 0x6a0e2c1b70389 0x49200dc2c70382 0x1841c24125859e 0x6e0f6801a8523) (w 0xd2419b813d0a35 0x2740cb819105d2 0xf8433f409d8052 0xf8407c810e83db)) (q (w 0x99c2f1842101ca 0xd8c142855481f3 0x13fa19bc185069a 0x48c13343cb86a2) (w 0x164c2e8860304ca 0x48e12a83dd07c6 0xf6a133c09f04e5 0x73c07d41df83be)))))) (q (q (q (q (q (w 0xeac0ad43cd859e 0xf3604f83cc87b7 0xc342b143e3828e 0x146e18884e4885b) (w 0x16222b9c3e3098d 0x161e04c83610b0e 0x12ea21ac43506c1 0x11dc2db45c987ca)) (q (w 0x173610185cc8ba3 0x17c419880f305f1 0x180c2db838703fe 0x10641f085930b56) (w 0x7fe0e082bf0842 0x130a20cc2b10ba5 0xc0c2aa442187c6 0x16de181856e8987))) (q (q (w 0x71c0cb83a107ed 0xe8615f80290bf2 0xdea301c34b0a6d 0x14b215ac329056a) (w 0xd3427283298606 0x18761a6852c8c23 0x13aa2dfc1c10b7d 0x13ae189834d0602)) (q (w 0x6d2082c22d0209 0x4141bd422d8316 0x18ee09e8404820b 0x184204ec09d0365) (w 0xac40d544eb89d6 0x18f627585328c23 0x13b22e3c5d10b8d 0x13ac2e8c63d0626)))) (q (q (q (w 0x7040e981568c7b 0x78c19141d3828e 0x8e612d823883c7 0x16720fbc1e103ed) (w 0xa9409a43238302 0x7860f083b0826b 0x1a21d8c0910b29 0x9fc1b1406983c6)) (q (w 0x26431345958722 0x6c403b81608b3b 0xa742ec84a682c3 0x132c253428f851e) (w 0x17662f0848a8997 0x14122f0c34b09f9 0xc6c208464386a2 0xfcc00d83e1063a))) (q (q (w 0x70412a81470522 0x12dc04c857f0cc6 0xf3425d401b824a 0x13c430183cb028e) (w 0x189c11a81f2824b 0x129c2b48623070a 0x14a42eb852b0cda 0xdbc04c857f0a5e)) (q (w 0x704331825504be 0x6040b084ca83e7 0xe4429441618922 0x7cc0b085b106c6) (w 0x4940c083cb0c06 0xc04154412589d6 0xc041ea4161824a 0x6e1b7801b03e7))))) (q (q (q (q (w 0x122a148c3510a0d 0xc76246831b87c6 0x5840f9801b030a 0x13da1c2c4eb024a) (w 0x11c417843cd8842 0x36a0ffc25503fe 0x3e40f882d30792 0x7fc2b383d90246)) (q (w 0x28404d800101ca 0x9540a380fb04a2 0xafc0e08663020e 0x3e2000c3cd0ac2) (w 0x181c0f581fd003e 0x77a00fc25f05e2 0xa1c1ba8617058e 0xf741f3859301ce))) (q (q (w 0x3942f18159041e 0x155c27a8147003e 0xe1418080010aa6 0x7cc0e0801b04aa) (w 0x13ac0928161061a 0xb6c19b831c8003 0x61434e401f8722 0x4180801e81b7)) (q (w 0x4940b0801b03e6 0xd342af400189d6 0x175c18683010037 0x13ac092800104be) (w 0x7e1ab85788003 0x1434299830104e9 0x17ea073c00101cb 0x144a073c0e70002)))) (q (q (q (w 0x3ac203859b0c0e 0x3ee000853281f3 0x3ec18083530ad5 0x158a000c0e70002) (w 0x75a073c30d01f2 0xc2429940f98b8e 0x48e257849681f7 0xa240b9802d03ed)) (q (w 0xa1c12a805f0132 0xdb42f285e0824b 0x566000806106a2 0xd441b6831b0bee) (w 0x5660008159091a 0xd2c301830101a1 0xcfc12583a081a3 0x12ec0e3809d08ce))) (q (q (w 0x198c12a85290a5e 0x344000806700ae 0x77e1a884b882c3 0x190c04ec24d0139) (w 0x19c02b866303be 0x5860b080d10002 0x142a0efc30d0521 0x120a0b0c16106a2)) (q (w 0x22c06980af0086 0x61415f857f04a2 0xf8c03284c10382 0x584000804f0c7a) (w 0x1582057c15901a2 0x2be05784f10602 0x564057839101b5 0xbec30e40af8c7a))))))) (q (q (q (q (q (q (w 0x18f412f85d70a56 0x175c0ef40d3815e 0x18f405780d304be 0x175c186801a82b3) (w 0x18f405780d304be 0x5640e082550816 0x34c12f85d7083a 0x6e31e80af0696)) (q (w 0x175c00d830d0aa5 0x34c31e80af04be 0x126402d84b08037 0x56417e812282b3) (w 0x175c00080db0cda 0x6c1c8834d04be 0x6e069863d015e 0x2be09f813d06e1))) (q (q (w 0x131a069c01b0a65 0x14842b88579013a 0xd4c03380570ab2 0xc042b5800109f6) (w 0x59202bc01b01a6 0x3ac22884690362 0xc342b1805701ce 0x4027825f01a6)) (q (w 0x15e00d863d020e 0x6c27d857301c9 0x19c1a9857880cf 0x6c29983010ad6) (w 0x6c420c85fa80cf 0x11440bb84690a1a 0x6c31e81070002 0x14ca000c06700ae)))) (q (q (q (w 0x97c033800101ce 0x13a2000c01b0c7a 0xc3c28d401b8622 0x14da033c00100af) (w 0x14a204ec56f060a 0x7da069c555060a 0xa2405582bd004e 0x14c02f85870132)) (q (w 0x11941de83e104aa 0x9e1b0845b0b26 0x14b206dc4470001 0x13fa073c30f05fe) (w 0x6440624107861e 0xc3c27840c5822a 0x51c1f284c0822b 0x5661ad80e68247))) (q (q (w 0x51c2e441618002 0xd8423283e109fe 0x77e000830f02c2 0x13bc2f2835309f9) (w 0x4073816103be 0x426e840682c3 0x77e03380db02c2 0x584027843109fd)) (q (w 0x12420f8c0db00ce 0x7c417a8529004e 0x7c60ef8001061e 0x5fc1bc828f0a51) (w 0x1704131830f03e2 0x13c12a836108ba 0x7ac075800103be 0x36c0b08067080e))))) (q (q (q (q (w 0x1554013849883e3 0x19f2013c30f05fe 0x9c0bf859b0082 0x13c21881f10b06) (w 0x3ac000825f03be 0x9e03380db02c2 0x7c60278431020d 0x5940df81b10a3d)) (q (w 0x161c1448235024a 0x7c407582f504aa 0xf8422d8593061e 0x584027836108ca) (w 0x40ef806701b6 0x77c2ec81f0824b 0x36c092800102c2 0x31c2f941b180ce))) (q (q (w 0xb6c0a8836f0422 0x98c0f881250362 0x119422e83ff0b82 0x9c000825506c2) (w 0x5840ef840703d6 0x79a013c06701b6 0x166c0708041007a 0x13c013822b02fe)) (q (w 0x36c033840703be 0x600080e702c2 0x176a013c3130a65 0x18ec0ed406780e6) (w 0x17aa063c1bb03ae 0x74206dc637059e 0x4e408d40e1822e 0xd6c1a6850c822f)))) (q (q (q (w 0x3e60e380f88237 0x18c2092c13f0375 0x6741a440ed81da 0x4940ee41398326) (w 0xdac145412583ae 0x10120b0c2c704b6 0x31e06381250226 0x11941de840f0971)) (q (w 0x44e08d835b06c2 0x44c08dc30f0921 0x4941a8849c824b 0x1192089c113091e) (w 0x49604c836103da 0xd84198842508e5 0xc7c04c85ab0482 0x64e330809907ce))) (q (q (w 0xf420cec4350225 0x30c13981cd04ba 0x26433185930d32 0x6ee1a684c68363) (w 0xf940dd41cd881e 0x51c0e683b307ce 0x65c219815a8377 0x44c0ce81ba82b7)) (q (w 0x7360df84ce8377 0x6740dd834d09f5 0xf841f2848a833b 0x12741b0814708ca) (w 0x44e0ce848d0226 0x44a016c02d04ed 0x16ac06d4113869a 0xd0c260419d8b26)))))) (q (q (q (q (q (w 0x2c00781e68377 0x2e0fd81f9043e 0xb3c007c30f0975 0xd6c1a184b883a3) (w 0xdc102858c83b7 0x31c0ce83f683bf 0x131c04981df05d2 0x15c429085330a62)) (q (w 0x44c028805d03b6 0x67602b85d08227 0x13ea0edc09703bd 0x131a089c113093e) (w 0x12041f683a301b6 0x49404c867f07c2 0x4960e0819281b7 0x36e08980db09f6))) (q (q (w 0x264061802d0361 0xd3406d402d8b26 0xd4c18785788187 0x30c29b40db8186) (w 0x44c1ab84fe8227 0x112409b411381b6 0x5a4299836108ca 0x36e1a680db0226)) (q (w 0x44e06d811509f5 0x36c08980c30bc1 0x36e0c681b48187 0x2840a0813d07a1) (w 0xffc33f868b0c1e 0xebc03540a187c2 0x46a035c66305a6 0xd34061849d0186)))) (q (q (q (w 0xab4140826c8187 0x128c34084b88227 0x7bc22084a4826f 0x116c2c985ab026e) (w 0x4de1b084650756 0x4dc25a86810a1d 0x4de1b084650756 0x131a09ec1470cd1)) (q (w 0x4f4215848103de 0x15e428684b30332 0x19240278079026e 0x4de061828106b6) (w 0xb3c04f841f0cc1 0x13ec27e84b7027b 0x4de1ad813709de 0x66432b80630141))) (q (q (w 0xf8433f809b0756 0x55400c80a080c7 0x26c1d581470cae 0xacc11e83e10cfe) (w 0xbd41c98063095a 0xd84232855d0cc6 0x4dc27a85590a0a 0x6642de406386b6)) (q (w 0x18e1a680628137 0xd6c280813d0979 0x403185410a8a 0x113c32b40a1869a) (w 0x164c2d24137814e 0x29c1da83b30bbe 0xf9c2c984d8827b 0x11941f081228327))))) (q (q (q (q (w 0x4de04c81368363 0x36a0dac0930279 0x174c34685b50d06 0x8b206dc281055a) (w 0xb8c06a82430b6a 0x77e16c8281044e 0xdf2082c2ad0209 0xc4c19441ed855a)) (q (w 0x7c615082e083df 0x27c2d183eb0bdd 0x64c21d41f3839e 0x75c09f81c48327) (w 0x92c0f841f783ba 0xae414a82dc83e3 0x6f60de83f483f7 0x4e61cc81f70272))) (q (q (w 0xfbc12d82670975 0xb74111852f0492 0x198c000836f05be 0x4e60f8813883fb) (w 0x7c602e8051065d 0x4e633181fb0271 0x7f20fdc30f0a6d 0xc3c124852f0272)) (q (w 0x116c2c9846507fe 0xd8423185bb05be 0xb040074139820e 0xc3c253400f8272) (w 0x12e02580888273 0x48c007c159001d 0x25c10482768113 0x23e12e808e812f)))) (q (q (q (w 0x77c06d800b0ced 0xab42e9838d0502 0x1572005c68f0656 0x52406240db8376) (w 0x48e271845a818b 0x1aa0acc1b106c1 0x3c00d4045808a 0x2241ad85048037)) (q (w 0x13d41b0846507c2 0x42035c0e7001e 0x5fc115859b007a 0x12541a980da8023) (w 0x6c076806b0022 0x460738447001e 0x3c061800b00c5 0x12ea005c44701ce))) (q (q (w 0x42007c5370686 0x1fc324400b8016 0xd4c007401b8502 0x2c00d830f0922) (w 0x17aa005c0e70022 0xafc04c83890cbe 0x460c985c2801f 0x7ca00dc47d0af1)) (q (w 0xc3c2974063859e 0x1ae2b3834d0ae2 0x14ba043c0870c7d 0x1ae03580898602) (w 0xe0a06dc1c7070d 0xeac2d584750bda 0x51c0ab81d307ba 0x32c05f40ed86ca))))))))) (q (q (q (q (q (q (q (q (w 0x94a026c04d031a 0x7a2065c2170436 0x13405f827b000e 0xb52003c37d031a) (w 0x13615582e50d0a 0x405fc30f0a4d 0x1e1ac80068327 0x94c06b819305aa)) (q (w 0xb9417182170436 0x86c00341938556 0x13416a82ab05ca 0xd341808548800f) (w 0x15340d8c527009b 0x64c00080070377 0x86c06c82528327 0xaac17182e5042e))) (q (q (w 0xa340d480c883a7 0xaac005864909e6 0x77e18785248353 0xaac172837d0352) (w 0xa320d4c193000e 0x77c32486590096 0x32c06b81a902a2 0xaac17282e303a6)) (q (w 0x634064404b8326 0x3261558649051a 0x109c23f858b04f1 0x80c06783c5078e) (w 0x2e40e782cf013e 0xa342a285010a7a 0x15041a58351069a 0x32425e85390a4a)))) (q (q (q (w 0xb94003804b06fa 0x143a003c1930556 0x9a2025c4c90afa 0xef402f80ad002e) (w 0x2e621e85c10886 0x32628c85e904e1 0x4e0558013014d 0x32e09084d30701)) (q (w 0x994011801703c5 0x33e05380ad04d2 0x1352042c085047d 0x35e32683610ca2) (w 0x2ac0a6802500a9 0x35c0b781730026 0x11941f0808d077a 0x16cc1f8402586c2))) (q (q (w 0xa60cd802880ab 0x236000800b0a75 0xc00683010825 0xd3426d40d78012) (w 0x104a06bc4e101ae 0x340048003061e 0x262dc82d08007 0x148a001c00301ad)) (q (w 0xc0420b400d861e 0x4860e484d081af 0x35a0a6c6210511 0xabc04240d7869a) (w 0x7dc0cf81c4810b 0x636157826a82df 0xc4c0b5840707ad 0x8640f3821d061a))))) (q (q (q (q (w 0x5ae2098003042a 0x104c00680d70825 0x1e1c68006801b 0x35e01e80410829) (w 0x53612a814d0b21 0xd120c9c0610369 0x15ea0d4c5df0b2e 0x71600081b58536)) (q (w 0x108a0e9c29f05c1 0x12a0efc2bd048a 0xabc136404b82d2 0x7a6181856c83c7) (w 0xc3c180856109f5 0x113419f83fa83e7 0x7f60e081d883ef 0xcd20f9c1f309e1))) (q (q (w 0xe5201cc039006e 0x194c09141ff8b02 0x48e0e7809106c2 0xb7a06dc2c501b5) (w 0xb140914203858a 0x81608f80248247 0x13c425380770921 0x62c0938116841f)) (q (w 0x49e32584c0822f 0x62e178863103cd 0x3c60c580f10019 0x1c603880810019) (w 0x1961d480650269 0x2062a080010a99 0xffc0ea833d0705 0x18cc22d85ab08ca)))) (q (q (q (w 0x11742cb819b06ca 0x2642148172826b 0xb5c003418b84aa 0x7561c881ec800f) (w 0x3d20c6c27f0319 0x68c03240f587f2 0x68e10081de80cb 0xbca065c3170195)) (q (w 0x9841bb81a90642 0x6a60cd859703d6 0x14d2012c19f0049 0x18a4203419f861e) (w 0x19422e81150b82 0x111c1af819d06c2 0x1c40d34065854a 0x6740a3811501d6))) (q (q (w 0x39a038c44706be 0x2ec0b041a786a6 0x37c1df8399054e 0x5b420681c90416) (w 0x3fc0a78071075a 0xbac001825501e6 0x116c22e836505ea 0x11941f0813908be)) (q (w 0x41c19d866306c2 0x111c1af819d06b6 0x2ee000819f01ce 0x37e1d682250819) (w 0x46420380eb0b3d 0x37c0a38071022a 0x41c05d80c9058e 0x674001835b0cc6)))))) (q (q (q (q (q (w 0x39c17a844705d6 0x6e41af80650272 0x16ac11b836508ba 0x67c1b0845b0b26) (w 0x322032c2550002 0x16ac032810303a2 0x7ec1b0845b0b26 0x40ce80e7033e)) (q (w 0x1960d3825506be 0x1c632584770d41 0x60c17d85ad0a55 0x2ee278834d0a5a) (w 0xc8c064c2fb0a55 0xd3429680bb00fe 0x5aa05dc4f10722 0x59c30080b7003a))) (q (q (w 0x193c305820f01aa 0xa14052818f0342 0xe4429a84f10306 0x14b431681d8803b) (w 0x13940a0801d069a 0x14dc1c885350176 0xd8c27881830bce 0x7627882850306)) (q (w 0x2de0e080bd0cf1 0x2ee000800b0a79 0x19bc0c7804f01f1 0x1c1be856f098a) (w 0x89c1728005056e 0x91c27c827f0562 0x14f405d856b0722 0x752002c5490002)))) (q (q (q (w 0x8a4002866f019a 0x14f405d856b04fe 0x19aa002c5490002 0xe4400282e7019a) (w 0x2ec2b5827f0562 0x19bc2a480010a7a 0x405d853d0ad6 0x15aa002c34f0a92)) (q (w 0x14b40028007861e 0x2f61808534800b 0x14d41a683010ad9 0x3e617b85ca81bf) (w 0x45606f80650aed 0x46606f819f0aed 0x12fa09cc0910989 0x11640e9414f8afa))) (q (q (w 0x11ac15e82b90426 0x32c0b783f482c3 0x14c01b803905d2 0xef42cb80a70156) (w 0x1864221843d07fe 0xe6c0de8380806f 0xffc19380b9006e 0x10f42cb84d30886)) (q (w 0x4c0f040378c32 0xb042c78093011e 0x2e615f85ce8073 0x962be80910049) (w 0x88c16f811f0465 0x36c09884570396 0xffc2d585bb0d42 0x1934232845b08c6))))) (q (q (q (q (w 0xffc01240cb838e 0x150a012c36108ca 0x3206dc54f022a 0x8c2039c08300e6) (w 0x95c00b8221012a 0x29c17080ad04b2 0x16c1cb865d0c4a 0x170423283bd053a)) (q (w 0xd8423185bb08ba 0x15440328544802f 0x12ac03284a88107 0xc40178174815b) (w 0x1524032853c805f 0x4c6030853c8063 0x151a05dc0bb0a91 0x16ac093408d811a))) (q (q (w 0x5861978160824f 0x1852061c0c30a4d 0x1d40b2416b828e 0x5be192859882db) (w 0xb9a0bac001097d 0x42082c2ad020a 0xa6c01b4011849a 0x17c03440378cc6)) (q (w 0x6440b8405380a6 0x1a6266820280bf 0x60e04882c5039e 0x10220c0c18103e5) (w 0x6760e386a108ee 0x6f600085a90229 0x32a0e3c2c1087d 0x13ac27640cb858a)))) (q (q (q (w 0x21604281f28393 0x7fa012c1bf0049 0x7741a38149025e 0x55c0ad82930cca) (w 0x177c1d2859307fa 0x66c1da83b30776 0x1de03b81f28397 0xe920e7c19b0739)) (q (w 0x72e1da81cb053e 0x17f20b7c24b02dd 0x56a0e8c3670526 0x6b40f9415b80b2) (w 0x57e0af81f2835b 0x7ca0b1c16303e5 0x5940f9407f80fe 0x59e0b381f282cb))) (q (q (w 0x7ca037c06f03e5 0x1ec0f9407580ea 0x5760ae81f280f7 0x7ca0bfc17f03e5) (w 0x5dc0f940e981d2 0x3ae07581f282ef 0x7ca077c0ef03e5 0x8ac0f941af835e)) (q (w 0x5e60bc81f283a7 0x7ca0ecc3c103e5 0x54405041df8baa 0x3c607881f28143) (w 0x7ca043c08703e5 0x544061416d82da 0x15041a6853c8187 0x78604f867282a3))))))) (q (q (q (q (q (q (w 0x220f3c3390af1 0xd941c185850476 0x5d60ba84bc8013 0x7ae0a880010a91) (w 0x5ba0f1c28103c5 0xc04299416f853e 0x9425e41f38ad6 0x4520fdc5150a7e)) (q (w 0x2b425941158002 0x51c0cc8516815b 0x8061a681ee83ff 0x73c0cd81a90835) (w 0xc5427341a98536 0x80c075815e8407 0x1522101c18f0376 0xd82105c35b060e))) (q (q (w 0x80c293420f8196 0x80c34481ba8407 0x74c06b80eb0ce2 0x112c101814e81af) (w 0x82c281414f8376 0x6ec06b84e7029e 0x115407c802c81af 0x164c15f8099086e)) (q (w 0x8e401c402d8b56 0x16ec00981608073 0x3e61d180970776 0x722077c0ef02c9) (w 0x27c0ff405780ae 0x4742ff409f837e 0x182401585a6823b 0x9a411080ce8057)))) (q (q (q (w 0x95402d859c819f 0x131a0a7c115054a 0xac0b8416580c6 0x11e023811482e3) (w 0x12720e4c1d900ad 0x19428141d38236 0x1841ef41d98a02 0x446088805683ff)) (q (w 0x58a075c0eb00ad 0x11c283406f80de 0x11e2a985650a56 0x142201ec03d00ad) (w 0x1e40f142038602 0x43e087805683c7 0x75c0ad812f0295 0x119401183ff0756))) (q (q (w 0xd8426b85c50d12 0x112011c0590332 0xc0400340458032 0x52e18084ba800f) (w 0x4520adc0bb03d5 0xd3400d41b98372 0x3c600180f08037 0x15a076c19b01d9)) (q (w 0x5f402b4185830a 0x5160a2805682fb 0x15a021c04300ad 0xfc02b40418082) (w 0xee01d8056807f 0x15a074c0e900ad 0x5dc02b417b82f6 0x3f607e805682ef))))) (q (q (q (q (w 0x15a07fc0ff00ad 0x40402b41038206 0x5fe0bf80568203 0x15a0c0c18100ad) (w 0x42402b410b8216 0x15e08680568213 0x1a82086c19b0395 0x70404885f9040a)) (q (w 0x193410281d68397 0x81607582f083d7 0x135c232801507b5 0x1640cc83610046) (w 0x15e432284c6802b 0xbc08483570276 0x79c2a040238202 0x28c00640598a9a))) (q (q (w 0x1242024c049016a 0x2c29240a388da 0x79e18085548333 0x122105c34d0a52) (w 0x3a40b3404980fa 0xc04294407b80f6 0x444071810e80fb 0xd84093845a81c7)) (q (w 0x1564137808d0ab6 0x16840de408d8416 0x1fc03b853b095a 0x13e1058559009e) (w 0x1de10581590ab1 0x157403b83570a09 0x5fc0b14077811a 0x1dc027808d81d6)))) (q (q (q (w 0x82c2ac83110aa6 0x13e10585590616 0x118415181c309bd 0xb341648149076e) (w 0x64c0ff8061039e 0x32030c19b0126 0x151a03bc03d0082 0x2bc10940e9809e)) (q (w 0x6fc04881ea815f 0x49e26081118cc6 0x42a06bc17f01ad 0x47c02f40f381e6) (w 0x196c09681d70056 0x125202fc635037e 0xd64073412d81d2 0x8bc30d81668293))) (q (q (w 0x3ac17782f10042 0x3be0d680ee82b3 0x32012c0250975 0x2ba01dc03b007e) (w 0x49c282403f832a 0x13fc0128534815f 0x2be2ab80ae804b 0x2ba062c3730189)) (q (w 0x198c01240af87fe 0x2be0578464804b 0x96297836f0049 0x2760d383590139) (w 0x12ec18283590989 0x274331806b041e 0x49e1a684c4813b 0x64e2998359000d)))))) (q (q (q (q (q (w 0x13fa0cac3010989 0xd3c0c941ad8406 0xb1404880688327 0x1492034c1c1098e) (w 0x5460a881bd8602 0x6fe24c83010921 0x15e2048c0910785 0x641cf41c386aa)) (q (w 0x17fc0b581b7027e 0xeac33281dd01ee 0x51c0cd83ff07c2 0x2460a380908033) (w 0x1e625880790931 0xc0c002c0050aa9 0x5ae1a684c281ef 0x14ca0dbc34b0add))) (q (q (w 0xd642b541cf885a 0x6d42a241ff8666 0x6be00181ae836b 0x6aa101c0030c21) (w 0xc08b41ab8006 0x2c403680768007 0xc342af406d816a 0x24425d40b18602)) (q (w 0x326064852c816b 0x3d407681310931 0xb2c21740ed8382 0x17d423d4117840e) (w 0x4c612a82cf0806 0x68c10981f10279 0x434053413d83b6 0x164c0c38588814f)))) (q (q (q (w 0x184c0a683dd040e 0x131a086c1150336 0x5942a640118022 0x39607281930af2) (w 0x14cc003c353000d 0x46008850c829b 0x12c2072c14d01c9 0x12ea0a6c34d0602)) (q (w 0x64c0dd4187813e 0x142404f84c48347 0xd44072409f869a 0x394180809e83e3) (w 0x13fa04fc1930376 0x64c0dd809f030e 0x3640218048813f 0x15bc03884c48087))) (q (q (w 0x1c610080e48093 0x129a04fc1f1013d 0x27e04f80e5029a 0x31c047862f05d1) (w 0x10ec1ff83bd0b26 0xafc0ed82df0886 0x159c28e81b7049a 0x31e1a6852d069a)) (q (w 0x22c12681b30989 0x1dc2b780b30a5a 0x61414180670696 0x15b4063849900f2) (w 0x1de060834d0aaa 0xafc199862d03ed 0x1f603b807d0602 0x2ce0d5814500ad))))) (q (q (q (q (w 0x64c0d8830100ed 0x2d206cc0e5013e 0x14dc27f838b031e 0x27c03e82b301b2) (w 0xd440c980e50362 0x1f607280df01ca 0x4542d786830921 0x1f4072809f0362)) (q (w 0x6c403b83010326 0x2f40c980e5013e 0x3940d8809f00ee 0xc0c06340778326) (w 0x1dc07281930362 0x1f40b580e480fb 0xa0c136407d80ee 0x3941a6849900f2))) (q (q (w 0xc0c04f82b30182 0x1dc0f4807d00ee 0x56a03bc0e5069a 0x150c292834d0602) (w 0x64c07281b1022a 0x334082407780ee 0xec059407983da 0xad40c6825305da)) (q (w 0x3f41bd822705ce 0x1e40ea8203019a 0x9fc03383910562 0x3da033c66f00e6) (w 0x37c033834d05b6 0x19e072809f00ee 0xd3416d81bd0009 0x19c03b80df013e)))) (q (q (q (w 0x64c07281b1022a 0xb0409380e480cf 0xb040a540738346 0x1312039c1a300e6) (w 0x159c296813d0126 0x68c072834d0a3a 0x66c03981d102de 0x3d41e5407780ce)) (q (w 0x14404b816080f3 0x4dc215844300ba 0x31200cc19b0032 0x4bc09f80e106d2) (w 0x77404b8039011e 0xeac2cb85930cca 0x10f421d83ff077a 0x640cd816f0886))) (q (q (w 0xff401f81dc8033 0x28c053805101f2 0x6416f82490976 0x19d4180852f00f2) (w 0x5bc03981d100ee 0x66c05280e50346 0xd340f3801980ce 0x1c400c852901ca)) (q (w 0x49c01482a88033 0x1e430140298602 0x3941a680290a5a 0x64c00c812d00ce) (w 0x64c04884be8033 0x49a014c0670336 0x12ec0cd81cd0602 0x394014819b039a)))))))) (q (q (q (q (q (q (q (w 0xd44281402980ce 0x12201cc0e50326 0xd34284817d071e 0xe4180819b04fe) (w 0x39403380190052 0xa607280290796 0xd3401481e3037d 0xa600c809f01ca)) (q (w 0xa201cc19d097d 0xa6072834d03de 0x3b41d880990219 0xe9c14b82a3014a) (w 0x1260148150807f 0x14742b380610989 0x22401f4051869a 0x142c03084b8807f))) (q (q (w 0xb6c1a68663007e 0x394024805106a2 0x68c03380190052 0x95420084c48053) (w 0x61403681b70116 0xd3424c828501aa 0x3d418083ca807f 0x68c0148049007e)) (q (w 0x39404f80670032 0x124180803e80a3 0x19c00c81a30052 0x14430180e5013e) (w 0x13fa00cc07101ca 0xc3c00c400f801e 0xfe107848a8053 0x62024c0bb0ad9)))) (q (q (q (w 0x83c25c4015802a 0x1760d3850e80a3 0x15d2030c1a70991 0x4743454067834e) (w 0x14258406d832e 0x5c430740058ada 0x44403040718382 0x1406584c480e7)) (q (w 0xd840148511002a 0xd6c28040158032 0x1ac1ac801480ef 0xa400c81a70a6e) (w 0x12200ac0290a4e 0xa400a826f0186 0xc4400c40158032 0x1f60d3853680f3))) (q (q (w 0x22629381150a49 0x62045c20f02e9 0x149a00ac01505fe 0x69c2a2408f8332) (w 0x66c21c80188123 0x1f400a80290976 0x124200ac0190052 0xf4a00ac0150052)) (q (w 0x2fc00c40938536 0x39c00c409786b2 0x18ac09a4097812e 0x640a18478813f) (w 0xd6c08380188147 0xa40f084ba814f 0x2c0cf80a7012e 0x36a014c0970032))))) (q (q (q (q (w 0x7041b080a1026a 0xa403b81a70a8a 0x25c137801900ca 0x10c05184848053) (w 0xc4024828102f6 0xa400a804f04de 0x1312021c019012e 0xf840218509088a)) (q (w 0x64014836108ca 0x17c0304029812e 0xd8423283ff07c2 0x6405382f500ce) (w 0x55402281568087 0x79200ac015014a 0x1c4099838706b2 0xac03580150322))) (q (q (w 0x16ac04d806d0be2 0x116c1ff83e10756 0xa41b0865508ca 0x640a3825f05ea) (w 0x10c05381c106fe 0x6a430f8046802b 0x15140da853704aa 0x5a40d382db0172)) (q (w 0x641b0845d0b82 0x27c2a8402b86de 0xa41b081a70056 0xae00c801505ea) (w 0x54015830f0111 0xbd4014809d0032 0x24c280402b8032 0xac22e859706b6)))) (q (q (q (w 0xd8417a8029002a 0x1ac045402b8032 0x7140e384c88087 0xa40d385450aa2) (w 0x11600c801505ea 0x11400a802b01b5 0xa433180450086 0x27400c801505ea)) (q (w 0x39c00c82f50052 0xa5c00440158032 0x1e400a40098546 0x5403f808c802b) (w 0xa61ac86410033 0xd642b580fb0031 0x35a014c029069e 0x97c005808f062a))) (q (q (w 0x2e00a80290232 0xc042b5801b0bb9 0x642998141049a 0x14b200dc2bf06fe) (w 0x18c262402b8b7e 0xae15f802b0b9a 0xd3401583510359 0x4200dc0190036)) (q (w 0x6c299857906ae 0x6ec00d80d10376 0x4408980e88023 0xa4005801500fe) (w 0x97c047400b8232 0x46187819f0292 0x594286401b8326 0x6c2a681f306b6)))))) (q (q (q (q (q (w 0x1c2bc40298022 0x442998029000f 0x6fa014c0df0023 0x5740ea402b869a) (w 0x10e00a866f0b2a 0x2e008800b0055 0xd34296800f0a51 0xef4009802c801f)) (q (w 0x93416f84430876 0xafc18085090132 0xd341a8800f03ce 0x10c00d81b10016) (w 0x4410080290022 0x2c18086028017 0x4400582a90022 0x5406b84928017))) (q (q (w 0x2c1b7812a801f 0x62008c01501d6 0x74c00c80270622 0x6603a81628027) (w 0x2c18781690049 0x934034401b8026 0x4c00d85590a66 0x1e00d8533000e)) (q (w 0x6841b281ff016d 0x5404284b30016 0x6c2a680070386 0x6600a8018800f) (w 0xd02012c01b03e5 0xee412781430662 0xcc055848705f2 0x40c02b80350076)))) (q (q (q (w 0x8340b6812901e2 0x441028321045e 0x2c1b7802505de 0x4c04c853301d6) (w 0xc4c00a801b000e 0x41c003c01b0a66 0x43c001802e8023 0x5408081770216)) (q (w 0x64043800d0027 0x5407581770392 0x46008835b0c82 0x6404380130a45) (w 0x143407581770392 0xc2400a8011000e 0x14341ad856b0a66 0x186a003c011000e))) (q (q (w 0x57c17882ef03f2 0x2c1b780eb0302 0x1a005c015000e 0x1832003c00b0402) (w 0x104071400b8d0e 0xfc2504011801a 0x4e24e849b034e 0x6600a866302fe)) (q (w 0x43c07e81af02bd 0x6ba00dc015007a 0x10403d810f01fe 0x1bc00d800d0022) (w 0x3ac08c8011802a 0x56200dc0150032 0x6c00a800706de 0x4e33180130032))))) (q (q (q (q (w 0x66285805100b9 0xcb200dc3110025 0x6c01340258382 0x48c25e40138026) (w 0x6e00381a70a8a 0x372013c57500e5 0x54c15d83cf0666 0xa640d284530242)) (q (w 0xa600a811f0536 0xb0c067848908b1 0x254014843f05c2 0x7ac0eb801700aa) (w 0x704035860508de 0x11941de83e107fe 0x116c2d5845d0b82 0x9c1b084630b76))) (q (q (w 0xd8423283ff034e 0x198c00c83110036 0x60c0e140178026 0x14cc126850d098e) (w 0x150408a854d0026 0x14cc01b8017000e 0x5c2a085710a1a 0x59a009c0070026)) (q (w 0x5e00a80070042 0x1c075818103bd 0x4c10080150026 0x3ac0c080168027) (w 0xd340d64017802a 0x6e08a81b08033 0x1492013c0070379 0x540bc4029800e)))) (q (q (q (w 0xb600a81de8057 0x60200ec0150039 0x54075402f802a 0xd600a817e8067) (w 0x1ba01bc01502ed 0x540e4403b802a 0x10600a8158807f 0xb200ac01501dd)) (q (w 0xd4016c033000e 0xcc01a80108087 0x1c01a80408023 0x72c004800a806b) (w 0xffc2cb85ab0632 0x119422e845b04fa 0x198c00381fb06c2 0x14a004c1c10026))) (q (q (w 0xfa405485c10372 0x2640c581730412 0x1061bf80588017 0x4418980130a51) (w 0x11600984950232 0xd3c2ac832d0069 0x12540e0804506de 0x2bc1b040458026)) (q (w 0x1562022c013008a 0x1160098045069e 0x4b42a3812501a5 0xb2022c013008a) (w 0x1142ac802d805e 0x11600986390026 0x11e08c80110235 0x11c1a780110939))))))) (q (q (q (q (q (w 0xd40e940118232 0x461a7801106de 0x14f402d81390b89 0x4c00382ff000a) (w 0xcc13780090022 0xd641a781f30022 0x14ca004c025000b 0x15aa008c491003a)) (q (w 0x141818009069e 0x4c1a685328027 0x1600283130012 0x11941ff81cb097d) (w 0x1942a5800f06c2 0x2600286630052 0x202007c0450022 0x102008c0db0036))) (q (q (w 0x4e0048007000a 0x7f4005813b01e5 0x9540c781170382 0x149c29780170a5a) (w 0xd94009834d005e 0x24014800f0022 0x198c00382eb0066 0x2e1888009800a)) (q (w 0x24181861d0a65 0x2e18780098016 0x2c2a681f50a81 0x652005c005000e) (w 0x2c1a6804d00c6 0x1502002c009000a 0x1f429940098122 0x3e187800b800a)))) (q (q (q (w 0x1400781c30a99 0x3c0008034801f 0x4e00280070012 0xbc411780150419) (w 0x53c05682ef0042 0x127413780010066 0x1400480650026 0x1282000c00f000e)) (q (w 0x12a004c34b0086 0x6240c7842b07fe 0x26412a8537002e 0xd2c2a885450ade) (w 0x41a68009069e 0x2a000c005000e 0x20a004c0010626 0x142db400b834e))) (q (q (w 0xd2c0008009069a 0x143408380018012 0x1432002c001069e 0x1c00281d90032) (w 0xec00640018002 0x401b80330056 0x261ae8000800b 0xd6c00380270a79)) (q (w 0xbfc2a4400d8002 0xd6c00381150022 0x3e00680090002 0x19401880390015) (w 0xfc0c7835b000e 0x3c00680090002 0x8c0018108800f 0xcc002803d0202))))) (q (q (w 0x15ac01f818f006e 0x1c2a6800106b6 0x4c426340038012 0xd6c2b5800f001a) (w 0x1274004854d0002 0x1c00f80070006 0xd6c0f7802d0002 0x73c22380018002)) (w 0x406440038002 0xd340588003069a 0x10006 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2715733 : (runProg 5 (evenMask 217) (s2715733,get4 s2715733 0) p2715733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h52 h56 h58 h59 h64 h79 h100 h120 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2715733 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1770,Z3620,(R (R u1 Z18 1) u5 5)⟩,⟨Z502,Z2262,Z3886,Z502⟩,⟨Z970,(R u56 (R u52 Z2653 52) 56),Z4054,Z970⟩,⟨Z1435,(R (R Z3232 u59 59) u64 64),Z1435,Z1435⟩⟩,⟨⟨(R u65 Z70 65),(R u37 Z1906 37),Z3715,(R u65 Z70 65)⟩,⟨Z532,Z2344,Z3939,Z532⟩,⟨(R u21 Z1080 21),Z2753,Z4097,(R u21 Z1080 21)⟩,⟨(R u32 Z1516 32),Z3327,(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩,⟨⟨Z181,(R u101 Z1986 101),Z3763,Z181⟩,⟨Z671,Z2389,(R Z3972 u79 79),Z671⟩,⟨(R u56 (R u32 Z1200 32) 56),(R (R u56 Z2883 56) u64 64),Z4121,(R u56 (R u32 Z1200 32) 56)⟩,⟨(R u32 Z1560 32),Z3449,(R u32 Z1560 32),(R u32 Z1560 32)⟩⟩,⟨⟨Z475,Z2135,Z3861,Z475⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z4012,(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4143,(R (R Z1337 u89 89) u122 122)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3566,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1785,Z3651,(R u65 Z26 65)⟩,⟨Z506,(R u37 Z2287 37),Z3918,Z506⟩,⟨Z1036,(R u52 Z2657 52),Z4058,Z1036⟩,⟨(R u21 Z1452 21),(R Z3261 u125 125),(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩,⟨⟨(R u1 Z99 1),(R u101 Z1932 101),Z3722,(R u1 Z99 1)⟩,⟨(R (R Z589 u28 28) u44 44),Z2354,Z3950,(R (R Z589 u28 28) u44 44)⟩,⟨(R u85 Z1106 85),Z2796,(R Z4105 u100 100),(R u85 Z1106 85)⟩,⟨Z1533,Z3337,Z1533,Z1533⟩⟩,⟨⟨(R u65 Z434 65),(R u56 Z2019 56),Z3774,(R u65 Z434 65)⟩,⟨Z698,Z2395,(R Z3980 u79 79),Z698⟩,⟨(R u57 Z1242 57),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4126,(R u57 Z1242 57)⟩,⟨Z1566,Z3488,Z1566,Z1566⟩⟩,⟨⟨Z480,(R (R Z2143 u44 44) u58 58),Z3868,Z480⟩,⟨Z923,Z2511,Z4025,Z923⟩,⟨Z1341,(R u57 Z3112 57),Z4149,Z1341⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3574,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1822,Z3666,(R (R u65 Z34 65) u69 69)⟩,⟨Z518,Z2330,(R Z3928 u100 100),Z518⟩,⟨(R Z1041 u116 116),(R u56 (R u52 Z2665 52) 56),(R Z4079 u100 100),(R Z1041 u116 116)⟩,⟨(R u32 Z1501 32),Z3302,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩,⟨⟨(R u65 Z117 65),(R u37 Z1960 37),Z3739,(R u65 Z117 65)⟩,⟨Z614,Z2371,Z3954,Z614⟩,⟨(R u21 Z1133 21),Z2806,(R Z4109 u100 100),(R u21 Z1133 21)⟩,⟨Z1545,Z3415,Z1545,Z1545⟩⟩,⟨⟨Z462,(R u56 Z2031 56),Z3833,Z462⟩,⟨(R Z748 u16 16),Z2404,(R Z3994 u100 100),(R Z748 u16 16)⟩,⟨Z1288,(R u123 (R u121 Z3029 121) 123),Z4132,Z1288⟩,⟨Z1579,Z3505,Z1579,Z1579⟩⟩,⟨⟨Z491,(R (R Z2191 u44 44) u59 59),Z3876,Z491⟩,⟨Z929,(R (R (R Z2591 u113 113) u116 116) u122 122),(R Z4038 u100 100),Z929⟩,⟨(R (R Z1365 u28 28) u59 59),(R (R Z3179 u58 58) u64 64),Z4156,(R (R Z1365 u28 28) u59 59)⟩,⟨Z1727,Z3602,Z1727,Z1727⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u101 Z1894 101),Z3707,(R u1 Z43 1)⟩,⟨Z522,Z2340,Z3933,Z522⟩,⟨(R u85 Z1060 85),(R u37 (R u21 Z2716 21) 37),Z4086,(R u85 Z1060 85)⟩,⟨(R u32 Z1512 32),Z3319,(R u32 Z1512 32),(R u32 Z1512 32)⟩⟩,⟨⟨Z156,(R u37 Z1971 37),Z3756,Z156⟩,⟨Z618,Z2383,(R Z3965 u79 79),Z618⟩,⟨(R u85 Z1157 85),Z2823,Z4114,(R u85 Z1157 85)⟩,⟨(R u32 Z1556 32),Z3436,(R u32 Z1556 32),(R u32 Z1556 32)⟩⟩,⟨⟨Z471,(R u57 Z2074 57),Z3854,Z471⟩,⟨Z821,Z2416,Z4003,Z821⟩,⟨(R (R Z1312 u28 28) u58 58),(R u123 (R u121 Z3039 121) 123),Z4138,(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),Z3524,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩⟩,⟨⟨Z498,(R Z2196 u59 59),Z3881,Z498⟩,⟨Z956,(R (R Z2643 u113 113) u116 116),Z4043,Z956⟩,⟨Z1423,Z3199,Z4166,Z1423⟩,⟨Z1755,Z3615,Z1755,Z1755⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1773,Z3632,(R u65 Z22 65)⟩,⟨Z503,Z2265,(R Z3897 u79 79),Z503⟩,⟨Z972,(R u56 (R u52 Z2654 52) 56),Z4055,Z972⟩,⟨Z1436,(R (R Z3233 u59 59) u64 64),Z1436,Z1436⟩⟩,⟨⟨(R u1 Z90 1),(R u37 Z1907 37),Z3716,(R u1 Z90 1)⟩,⟨Z546,Z2346,(R Z3940 u79 79),Z546⟩,⟨(R u21 Z1081 21),(R u56 Z2764 56),Z4098,(R u21 Z1081 21)⟩,⟨Z1519,Z3328,Z1519,Z1519⟩⟩,⟨⟨Z184,(R u101 Z1987 101),Z3764,Z184⟩,⟨Z677,Z2390,(R Z3973 u79 79),Z677⟩,⟨(R u56 (R u32 Z1202 32) 56),(R u57 Z2924 57),Z4122,(R u56 (R u32 Z1202 32) 56)⟩,⟨(R u32 Z1561 32),Z3460,(R u32 Z1561 32),(R u32 Z1561 32)⟩⟩,⟨⟨Z476,(R (R Z2138 u44 44) u58 58),Z3863,Z476⟩,⟨(R u85 (R u65 Z868 65) 85),Z2482,Z4021,(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R Z1338 u89 89) u122 122),(R (R Z3104 u116 116) u122 122),Z4145,(R (R Z1338 u89 89) u122 122)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3569,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1788,Z3661,(R u65 Z27 65)⟩,⟨Z512,Z2299,(R Z3919 u79 79),Z512⟩,⟨(R Z1037 u116 116),(R u56 (R u52 Z2658 52) 56),Z4059,(R Z1037 u116 116)⟩,⟨(R u85 Z1475 85),Z3291,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u101 Z1933 101),Z3724,(R u1 Z102 1)⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z2358,Z3951,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1111 85),Z2797,(R Z4106 u100 100),(R u85 Z1111 85)⟩,⟨Z1536,Z3339,Z1536,Z1536⟩⟩,⟨⟨(R u65 Z437 65),(R u56 Z2025 56),Z3823,(R u65 Z437 65)⟩,⟨Z700,Z2399,Z3982,Z700⟩,⟨(R u57 Z1245 57),(R u123 (R u121 Z3026 121) 123),Z4127,(R u57 Z1245 57)⟩,⟨Z1569,Z3495,Z1569,Z1569⟩⟩,⟨⟨Z481,(R (R Z2164 u105 105) u122 122),Z3873,Z481⟩,⟨Z924,Z2541,Z4027,Z924⟩,⟨Z1353,(R u57 Z3117 57),Z4151,Z1353⟩,⟨Z1712,Z3575,Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u37 (R Z1888 u5 5) 37),Z3668,(R u1 Z37 1)⟩,⟨Z519,Z2332,Z3930,Z519⟩,⟨(R u21 Z1044 21),(R u56 (R u52 Z2666 52) 56),(R Z4080 u100 100),(R u21 Z1044 21)⟩,⟨(R u32 Z1503 32),(R (R Z3315 u96 96) u120 120),(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩,⟨⟨(R u65 Z118 65),(R u37 Z1961 37),Z3742,(R u65 Z118 65)⟩,⟨Z615,Z2374,Z3958,Z615⟩,⟨(R u21 Z1142 21),(R u56 Z2811 56),(R Z4111 u100 100),(R u21 Z1142 21)⟩,⟨Z1546,Z3432,Z1546,Z1546⟩⟩,⟨⟨Z463,(R (R Z2060 u100 100) u120 120),Z3835,Z463⟩,⟨Z814,Z2406,Z3998,Z814⟩,⟨Z1294,(R u123 (R u121 Z3036 121) 123),Z4133,Z1294⟩,⟨(R u32 (R (R Z1627 u16 16) u28 28) 32),Z3519,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u32 (R (R Z1627 u16 16) u28 28) 32)⟩⟩,⟨⟨Z492,(R (R Z2193 u44 44) u59 59),Z3878,Z492⟩,⟨Z936,(R (R Z2593 u116 116) u122 122),Z4040,Z936⟩,⟨(R (R Z1366 u28 28) u59 59),(R (R Z3180 u58 58) u64 64),Z4157,(R (R Z1366 u28 28) u59 59)⟩,⟨Z1729,Z3610,Z1729,Z1729⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u101 Z1895 101),Z3708,(R u1 Z45 1)⟩,⟨Z528,Z2341,Z3934,Z528⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 (R u21 Z2719 21) 37),Z4088,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u32 Z1513 32),Z3321,(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩,⟨⟨Z173,(R u37 Z1972 37),Z3758,Z173⟩,⟨(R Z639 u5 5),Z2385,(R (R Z3969 u79 79) u100 100),(R Z639 u5 5)⟩,⟨Z1182,Z2824,Z4115,Z1182⟩,⟨(R u32 Z1557 32),Z3437,(R u32 Z1557 32),(R u32 Z1557 32)⟩⟩,⟨⟨Z472,(R u57 Z2076 57),Z3858,Z472⟩,⟨(R u21 (R u1 Z836 1) 21),Z2435,Z4004,(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u123 (R u121 Z3040 121) 123),Z4139,(R (R Z1314 u28 28) u58 58)⟩,⟨(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z3525,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64)⟩⟩,⟨⟨Z499,(R Z2218 u105 105),Z3882,Z499⟩,⟨Z959,(R u56 (R u52 Z2648 52) 56),Z4047,Z959⟩,⟨Z1428,(R (R Z3205 u122 122) u125 125),Z4167,Z1428⟩,⟨Z1758,Z3616,Z1758,Z1758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1774,Z3635,(R u65 Z23 65)⟩,⟨Z504,Z2268,Z3911,Z504⟩,⟨Z988,(R u52 Z2655 52),Z4056,Z988⟩,⟨Z1440,(R (R Z3234 u59 59) u64 64),Z1440,Z1440⟩⟩,⟨⟨(R u1 Z91 1),(R u37 Z1910 37),Z3718,(R u1 Z91 1)⟩,⟨Z565,Z2348,Z3945,Z565⟩,⟨(R u21 Z1085 21),(R u56 Z2767 56),(R Z4103 u100 100),(R u21 Z1085 21)⟩,⟨Z1525,Z3331,Z1525,Z1525⟩⟩,⟨⟨(R u1 Z408 1),Z2016,Z3769,(R u1 Z408 1)⟩,⟨Z678,Z2392,(R Z3974 u79 79),Z678⟩,⟨Z1214,(R u57 Z2925 57),Z4123,Z1214⟩,⟨(R u32 Z1562 32),Z3463,(R u32 Z1562 32),(R u32 Z1562 32)⟩⟩,⟨⟨Z478,(R (R Z2140 u44 44) u58 58),Z3864,Z478⟩,⟨Z883,Z2484,(R Z4022 u100 100),Z883⟩,⟨(R (R Z1339 u89 89) u122 122),(R u57 Z3106 57),Z4147,(R (R Z1339 u89 89) u122 122)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3570,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1814 u100 100),Z3663,(R u65 Z31 65)⟩,⟨Z515,(R (R Z2325 u105 105) u125 125),Z3923,Z515⟩,⟨(R Z1038 u116 116),(R u56 (R u52 Z2659 52) 56),Z4062,(R Z1038 u116 116)⟩,⟨(R u85 Z1481 85),Z3293,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u101 Z1934 101),Z3735,(R u1 Z104 1)⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z2367,Z3952,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R u21 Z1130 21),(R Z2802 u120 120),(R Z4107 u100 100),(R u21 Z1130 21)⟩,⟨Z1543,Z3341,Z1543,Z1543⟩⟩,⟨⟨(R u65 Z443 65),(R u56 Z2028 56),Z3829,(R u65 Z443 65)⟩,⟨Z709,Z2400,Z3992,Z709⟩,⟨(R u57 Z1248 57),(R u123 (R u121 Z3027 121) 123),Z4130,(R u57 Z1248 57)⟩,⟨Z1571,Z3500,Z1571,Z1571⟩⟩,⟨⟨Z486,(R (R Z2166 u105 105) u122 122),Z3874,Z486⟩,⟨Z925,Z2586,Z4031,Z925⟩,⟨(R (R Z1363 u28 28) u59 59),(R u57 Z3118 57),Z4152,(R (R Z1363 u28 28) u59 59)⟩,⟨Z1723,Z3578,Z1723,Z1723⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u101 Z1890 101),Z3670,(R u1 Z38 1)⟩,⟨Z520,Z2333,Z3931,Z520⟩,⟨(R u21 Z1046 21),(R u52 Z2667 52),Z4081,(R u21 Z1046 21)⟩,⟨(R u32 Z1504 32),Z3317,(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩,⟨⟨Z141,(R u37 Z1969 37),Z3746,Z141⟩,⟨Z616,Z2375,Z3960,Z616⟩,⟨(R u21 Z1144 21),(R u56 Z2814 56),(R Z4112 u100 100),(R u21 Z1144 21)⟩,⟨(R Z1547 u96 96),Z3433,(R Z1547 u96 96),(R Z1547 u96 96)⟩⟩,⟨⟨Z465,(R u57 Z2067 57),Z3840,Z465⟩,⟨Z816,Z2409,Z4000,Z816⟩,⟨(R (R Z1310 u28 28) u58 58),(R u123 (R u121 Z3037 121) 123),Z4134,(R (R Z1310 u28 28) u58 58)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z3521,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩⟩,⟨⟨Z495,(R (R Z2194 u44 44) u59 59),Z3879,Z495⟩,⟨Z945,Z2594,Z4041,Z945⟩,⟨(R Z1388 u89 89),(R (R Z3181 u58 58) u64 64),Z4160,(R Z1388 u89 89)⟩,⟨Z1732,Z3613,Z1732,Z1732⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z1898 101),Z3710,(R u65 Z64 65)⟩,⟨Z530,Z2342,Z3937,Z530⟩,⟨(R u21 Z1077 21),(R u37 (R u21 Z2720 21) 37),Z4089,(R u21 Z1077 21)⟩,⟨(R u32 Z1514 32),Z3322,(R u32 Z1514 32),(R u32 Z1514 32)⟩⟩,⟨⟨Z175,(R u37 Z1974 37),Z3759,Z175⟩,⟨(R Z643 u5 5),Z2387,(R Z3970 u79 79),(R Z643 u5 5)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u56 Z2863 56),Z4117,(R u56 (R u32 Z1191 32) 56)⟩,⟨(R u32 Z1558 32),Z3439,(R u32 Z1558 32),(R u32 Z1558 32)⟩⟩,⟨⟨Z473,(R u57 Z2080 57),Z3859,Z473⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z2458 u16 16) u44 44) u64 64),Z4008,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1326,(R u123 (R u121 Z3041 121) 123),Z4140,Z1326⟩,⟨(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z3563,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64)⟩⟩,⟨⟨Z500,Z2250,Z3883,Z500⟩,⟨Z968,(R u52 Z2650 52),Z4049,Z968⟩,⟨Z1429,(R (R Z3207 u122 122) u125 125),Z1429,Z1429⟩,⟨(R Z1760 u100 100),Z3618,(R Z1760 u100 100),(R Z1760 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1782,Z3637,(R u65 Z25 65)⟩,⟨Z505,(R u37 Z2278 37),Z3915,Z505⟩,⟨Z989,(R u52 Z2656 52),Z4057,Z989⟩,⟨(R u21 Z1449 21),(R (R Z3236 u59 59) u64 64),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u37 Z1911 37),Z3719,(R u1 Z92 1)⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z2353,(R Z3949 u100 100),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1104 85),(R u56 Z2768 56),(R Z4104 u100 100),(R u85 Z1104 85)⟩,⟨Z1532,Z3333,Z1532,Z1532⟩⟩,⟨⟨(R u1 Z411 1),(R u56 Z2017 56),Z3773,(R u1 Z411 1)⟩,⟨Z690,Z2394,(R Z3978 u79 79),Z690⟩,⟨(R u57 Z1239 57),(R u57 Z2928 57),Z4124,(R u57 Z1239 57)⟩,⟨(R u32 Z1563 32),Z3465,(R u32 Z1563 32),(R u32 Z1563 32)⟩⟩,⟨⟨Z479,(R (R Z2141 u44 44) u58 58),Z3866,Z479⟩,⟨Z906,Z2487,Z4024,Z906⟩,⟨(R Z1340 u122 122),(R u57 Z3111 57),Z4148,(R Z1340 u122 122)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3572,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u52 Z1821 52),Z3665,(R u65 Z32 65)⟩,⟨Z516,Z2329,Z3924,Z516⟩,⟨(R Z1039 u116 116),(R u56 (R u52 Z2664 52) 56),Z4064,(R Z1039 u116 116)⟩,⟨Z1500,Z3296,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z116 65),(R u101 Z1937 101),Z3737,(R u65 Z116 65)⟩,⟨Z612,Z2368,Z3953,Z612⟩,⟨(R u21 Z1131 21),(R Z2803 u120 120),(R Z4108 u100 100),(R u21 Z1131 21)⟩,⟨Z1544,Z3412,Z1544,Z1544⟩⟩,⟨⟨Z459,(R u56 Z2030 56),Z3830,Z459⟩,⟨(R Z747 u16 16),Z2401,(R Z3993 u100 100),(R Z747 u16 16)⟩,⟨(R u57 Z1251 57),(R u123 (R u121 Z3028 121) 123),Z4131,(R u57 Z1251 57)⟩,⟨Z1572,Z3501,Z1572,Z1572⟩⟩,⟨⟨Z488,Z2170,Z3875,Z488⟩,⟨Z927,(R (R (R Z2589 u113 113) u116 116) u122 122),Z4034,Z927⟩,⟨(R (R Z1364 u28 28) u59 59),Z3158,Z4153,(R (R Z1364 u28 28) u59 59)⟩,⟨Z1726,Z3579,Z1726,Z1726⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u101 Z1891 101),Z3680,(R u1 Z39 1)⟩,⟨Z521,Z2335,Z3932,Z521⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 (R u21 Z2710 21) 37),Z4084,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u32 Z1511 32),Z3318,(R u32 Z1511 32),(R u32 Z1511 32)⟩⟩,⟨⟨Z150,(R u37 Z1970 37),Z3752,Z150⟩,⟨Z617,Z2382,(R Z3964 u79 79),Z617⟩,⟨(R u85 Z1156 85),(R u56 Z2815 56),(R Z4113 u100 100),(R u85 Z1156 85)⟩,⟨(R u32 Z1554 32),Z3434,(R u32 Z1554 32),(R u32 Z1554 32)⟩⟩,⟨⟨Z469,(R u57 Z2070 57),Z3841,Z469⟩,⟨Z818,Z2411,Z4002,Z818⟩,⟨(R (R Z1311 u28 28) u58 58),(R u123 (R u121 Z3038 121) 123),Z4135,(R (R Z1311 u28 28) u58 58)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z3522,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64)⟩⟩,⟨⟨Z497,(R (R Z2195 u44 44) u59 59),Z3880,Z497⟩,⟨Z954,Z2613,Z4042,Z954⟩,⟨Z1422,(R (R Z3184 u58 58) u64 64),Z4165,Z1422⟩,⟨Z1735,Z3614,Z1735,Z1735⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 (R Z1904 u69 69) 101),Z3713,(R u65 Z65 65)⟩,⟨Z531,Z2343,Z3938,Z531⟩,⟨(R u21 Z1078 21),(R u101 (R u85 Z2736 85) 101),Z4090,(R u21 Z1078 21)⟩,⟨(R u32 Z1515 32),Z3325,(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩,⟨⟨Z179,Z1983,Z3762,Z179⟩,⟨(R (R Z665 u69 69) u79 79),Z2388,(R Z3971 u79 79),(R (R Z665 u69 69) u79 79)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R u56 (R u52 Z2878 52) 56),Z4118,(R u56 (R u32 Z1197 32) 56)⟩,⟨(R u32 Z1559 32),Z3447,(R u32 Z1559 32),(R u32 Z1559 32)⟩⟩,⟨⟨Z474,Z2117,Z3860,Z474⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z2460 u16 16) u44 44) u64 64),Z4011,(R u21 (R u1 Z849 1) 21)⟩,⟨(R (R Z1336 u89 89) u122 122),Z3052,Z4141,(R (R Z1336 u89 89) u122 122)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3564,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z501,Z2261,Z3885,Z501⟩,⟨Z969,(R u56 (R u52 Z2652 52) 56),(R Z4053 u100 100),Z969⟩,⟨Z1434,Z3211,Z1434,Z1434⟩,⟨Z1765,Z3619,Z1765,Z1765⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2715733 ok2715733)
