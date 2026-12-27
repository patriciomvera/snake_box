import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s2712254 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14227955796) (lf 57349) (lf 57349)) (lf 12953460881) (lf 22817710148) (lf 3293455)) (node (lf 113811198828687) (lf 33538661785629) (lf 1826911) (lf 3490133)) (node (lf 1279055281669775386) (lf 117111747322053) (lf 66527500755045) (lf 100066027552796)) (node (lf 819750800968704134) (lf 5436448837) (lf 16712114405) (lf 125356405981236))) (node (node (node (lf 11074084997) (lf 15772418144) (lf 11074084997) (lf 11074084997)) (lf 169328817643570) (lf 122610110881991) (lf 3178789)) (node (lf 12013756563) (lf 1564735) (lf 122610245099679) (lf 3457381)) (node (lf 2214846493) (lf 56629748359175) (lf 16980484325) (lf 13087522846)) (node (lf 1532079) (lf 6375989319) (lf 25233924200) (lf 136351656640566))) (node (node (node (lf 13355786375) (lf 16913358972) (lf 13355786375) (lf 13355786375)) (lf 9076653868811560468630) (lf 136904298930389) (lf 3375413)) (node (lf 3691175943) (lf 106115691307167) (lf 106993846205060452603936802) (lf 3408249)) (node (lf 123705863954577) (lf 1646665) (lf 131407143362735) (lf 14362001443)) (node (lf 8707709976289488437388) (lf 123709085573321) (lf 8523833439) (lf 13422362691))) (node (node (lf 756683911430455428) (lf 4228358203) (lf 15101288605) (lf 3547567)) (node (lf 153933775552520) (lf 565315) (lf 9003074083391570215076) (lf 3244417)) (node (lf 125905424130181) (lf 972891882211819716) (lf 2056437) (lf 15033761888)) (node (lf 16040583343) (lf 6107603027) (lf 1729450434685042752) (lf 16913031292)))) (node (node (node (node (lf 1597573) (lf 14228111444) (lf 1597573) (lf 1597573)) (lf 3959857203) (lf 119311307415701) (lf 3408153)) (node (lf 88520417992845) (lf 106115557187741) (lf 69825498701903) (lf 3473751)) (node (lf 1302559) (lf 117111478853765) (lf 1621353597059760200) (lf 116558702215196)) (node (lf 11879653543) (lf 7315496973) (lf 16980549845) (lf 138550545711156))) (node (node (node (lf 13221666949) (lf 126459138850916) (lf 13221666949) (lf 13221666949)) (lf 12685058213) (lf 8191327264458147414166) (lf 3162407)) (node (lf 117110136348821) (lf 69823350956087) (lf 1004422578034032798) (lf 3178857)) (node (lf 6509830175) (lf 98531217785703672605851654) (lf 16980484269) (lf 123155906297886)) (node (lf 1417261) (lf 16040730831) (lf 8523849851) (lf 13087801408))) (node (node (node (lf 13355901063) (lf 16644030584) (lf 13355901063) (lf 13355901063)) (lf 12953510057) (lf 1117015867454570708) (lf 3522869)) (node (lf 47832446984199) (lf 864796144299262110) (lf 57731139264549) (lf 3539321)) (node (lf 123708011454609) (lf 57729259970569) (lf 15973843120) (lf 1925155)) (node (lf 7449485359) (lf 14027448465) (lf 69827243532351) (lf 14362001475))) (node (node (lf 42333143965709) (lf 12819341499) (lf 15101239501) (lf 3342663)) (node (lf 18790744072) (lf 1614019) (lf 57731273252903) (lf 105562780467216)) (node (lf 1026919682631049348) (lf 972891882211819656) (lf 2056439) (lf 1925288)) (node (lf 35737416622097) (lf 14430150867) (lf 3227907) (lf 117661166649416)))) (node (node (node (node (lf 106662426886276) (lf 14362173526) (lf 106662426886276) (lf 106662426886276)) (lf 12148170899) (lf 1761367) (lf 3244315)) (node (lf 7674638256168252850316) (lf 139101174472885) (lf 69825364418639) (lf 3318163)) (node (lf 88521357615247) (lf 8412670172896167502018) (lf 1007723) (lf 136349911810076)) (node (lf 11879653513) (lf 1679557) (lf 16443416757) (lf 13087719478))) (node (node (node (lf 1543577607) (lf 138553766936676) (lf 1543577607) (lf 1543577607)) (lf 34638307581975) (lf 9076798001593970114710) (lf 3326247)) (node (lf 954862087519248516) (lf 34638307647519) (lf 15101321433) (lf 3342703)) (node (lf 6509830173) (lf 127008023060679) (lf 1957999) (lf 10604232734)) (node (lf 7315234829) (lf 16040845519) (lf 16980598971) (lf 123158187999296))) (node (node (lf 4899020807) (lf 16711688373) (lf 12765696389844703002650) (lf 3506487)) (node (lf 118209782145171) (lf 11806208975238779502624) (lf 13134550210374361710628) (lf 3416479)) (node (lf 417827) (lf 12101532530700077023240) (lf 15839396016) (lf 12080971828)) (node (lf 4228243471) (lf 15101206733) (lf 8523849793) (lf 15301640259))) (node (node (lf 918828892453732493) (lf 9224227824150620029082) (lf 15101173917) (lf 3490121)) (node (lf 10404369013426501148690) (lf 1613893) (lf 13208364209916567142438) (lf 117657408552976)) (node (lf 10846928735012479320070) (lf 12175328519692063703106) (lf 2056419) (lf 100067638165556)) (node (lf 11879702673) (lf 14430134419) (lf 3326211) (lf 13422649416)))) (node (node (node (node (lf 4630585349) (lf 14362329174) (lf 4630585349) (lf 4630585349)) (lf 837769598330101906) (lf 1540278906820018198) (lf 3440925)) (node (lf 1812127763) (lf 139100905971885) (lf 123710025195679) (lf 3514795)) (node (lf 8191210140627843104910) (lf 1630279) (lf 2056427) (lf 98966650126366)) (node (lf 10994736881380318609442) (lf 15906480269) (lf 16577781975) (lf 123157516910646))) (node (node (node (lf 4764917767) (lf 15436071014) (lf 4764917767) (lf 4764917767)) (lf 1396149973036613654) (lf 123709622509769) (lf 3260715)) (node (lf 5838659603) (lf 96114251527134608856825886) (lf 15101206689) (lf 3506547)) (node (lf 88521357631633) (lf 127008023044231) (lf 13503584176538449985582) (lf 12885426211)) (node (lf 12684992677) (lf 53331750412305) (lf 1711436586065690684) (lf 15772155968))) (node (node (lf 92918464454791) (lf 136352328237236) (lf 14967070931) (lf 3350935)) (node (lf 118209782145159) (lf 12953559201) (lf 1099008066820260036) (lf 3383707)) (node (lf 55528894275589) (lf 114912455614601) (lf 811059) (lf 1597608)) (node (lf 16040468655) (lf 15101206673) (lf 8389599329) (lf 1925187))) (node (node (lf 87420906365063) (lf 68723570860085) (lf 16980287645) (lf 3375445)) (node (lf 981871590655615122) (lf 55530236715013) (lf 1108016365720846502) (lf 9664708624)) (node (lf 127005875314855) (lf 1794255) (lf 1859763) (lf 109963242962996)) (node (lf 11879686289) (lf 186922681647172) (lf 3547567) (lf 117661971955796))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15772319828) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7084346957107568115856) (lf 14564368595) (lf 3457297)) (node (lf 26939175837705) (lf 68723570810925) (lf 69825498701915) (lf 3539285)) (node (lf 10478020867438799962124) (lf 125907840344261) (lf 57731273498697) (lf 105563585773596)) (node (lf 1035923583082487942) (lf 7315529805) (lf 16712114389) (lf 126455917625396))) (node (node (node (lf 13221568645) (lf 136354475212896) (lf 13221568645) (lf 13221568645)) (lf 169328347856932) (lf 119311441649815) (lf 3195173)) (node (lf 7748434236364146507923) (lf 69823350956091) (lf 122609976598687) (lf 3539301)) (node (lf 53328528793629) (lf 56630687948871) (lf 15906676941) (lf 109961766567966)) (node (lf 1925295) (lf 7449862223) (lf 16712130777) (lf 138550679928886))) (node (node (node (lf 11208351879) (lf 1032299) (lf 11208351879) (lf 11208351879)) (lf 12953510069) (lf 136903762026697) (lf 3391797)) (node (lf 5838659591) (lf 105015911309471) (lf 15504023779) (lf 3449251)) (node (lf 123708011454623) (lf 40136939708425) (lf 1076488969238724782) (lf 15033172003)) (node (lf 1433647) (lf 14027448521) (lf 8523735135) (lf 13423370312))) (node (node (lf 1155085) (lf 4094124083) (lf 16980336853) (lf 3178821)) (node (lf 18790744086) (lf 581699) (lf 1099008066820014244) (lf 11275468816)) (node (lf 125906229436549) (lf 7969930299079227113608) (lf 2007267) (lf 15302197348)) (node (lf 16040452239) (lf 5704933395) (lf 3162371) (lf 1032259)))) (node (node (node (node (lf 1204359) (lf 123159664394326) (lf 1204359) (lf 1204359)) (lf 3557187603) (lf 16443416773) (lf 3473689)) (node (lf 97317584773261) (lf 139101174472891) (lf 69825498701855) (lf 3490135)) (node (lf 52231030448159) (lf 125907571875973) (lf 893035) (lf 117658213859356)) (node (lf 11342766217) (lf 14027432133) (lf 16980549813) (lf 12080627764))) (node (node (node (lf 13221798021) (lf 15301697636) (lf 13221798021) (lf 13221798021)) (lf 12148056213) (lf 9076798002144061571222) (lf 3211559)) (node (lf 117110136283269) (lf 69823350956079) (lf 1843297) (lf 3211625)) (node (lf 35736342749201) (lf 118211393167559) (lf 139104127590605) (lf 125354929586206)) (node (lf 4094009381) (lf 14966972615) (lf 8389615707) (lf 109964048269376))) (node (node (node (lf 13356032135) (lf 16912466044) (lf 13356032135) (lf 13356032135)) (lf 16711688375) (lf 1117015867454554312) (lf 3359031)) (node (lf 84023517546408279781031942) (lf 1581121) (lf 57731139018789) (lf 3187075)) (node (lf 864779649745649808) (lf 12101532530700077023300) (lf 130857723101360) (lf 16643981347)) (node (lf 4228243495) (lf 123709085556937) (lf 14093884496544365527102) (lf 14362894422))) (node (node (lf 9887797121270329483268) (lf 12685107355) (lf 16980386005) (lf 3375433)) (node (lf 1269787) (lf 1630403) (lf 13208364209916567371846) (lf 9664225296)) (node (lf 1368103) (lf 972891882211803272) (lf 2023651) (lf 16644374648)) (node (lf 106114751783081) (lf 14698586323) (lf 3252619) (lf 123158724870216)))) (node (node (node (node (lf 1089541) (lf 15772336214) (lf 1089541) (lf 1089541)) (lf 12550856883) (lf 52232641372183) (lf 3277083)) (node (lf 7674638256168252850312) (lf 106115557073053) (lf 69825364418591) (lf 3342687)) (node (lf 122606352326799) (lf 7822338331541218279556) (lf 1941739) (lf 138548935098396)) (node (lf 792726454291169416) (lf 15906480325) (lf 16712130791) (lf 109963377180726))) (node (node (node (lf 2617319431) (lf 15301853284) (lf 2617319431) (lf 2617319431)) (lf 1396149973036711974) (lf 123709622509781) (lf 3162411)) (node (lf 1237015) (lf 69823216672815) (lf 15101321377) (lf 3482023)) (node (lf 4362346513) (lf 118210990497927) (lf 69826438291535) (lf 1376291)) (node (lf 11879686309) (lf 16040714383) (lf 2072701) (lf 125357211287616))) (node (node (lf 1140924421) (lf 16711590057) (lf 1827035) (lf 3522871)) (node (lf 100615985488007) (lf 12953575613) (lf 13134568224772871192612) (lf 3441021)) (node (lf 811043) (lf 12101532530700077006856) (lf 1007699) (lf 12215189558)) (node (lf 7449600047) (lf 14027432081) (lf 8523817057) (lf 15302418532))) (node (node (lf 918828892453707908) (lf 1548349) (lf 16980385949) (lf 3244363)) (node (lf 102815008792731) (lf 46734412161093) (lf 127008828350631) (lf 123154966773776)) (node (lf 10847144907794593103878) (lf 1695949) (lf 2056403) (lf 105565196386356)) (node (lf 106114751766697) (lf 14698569875) (lf 3350935) (lf 136352864600136)))) (node (node (node (node (lf 4630814725) (lf 125359358771296) (lf 4630814725) (lf 4630814725)) (lf 1482805) (lf 1540282755446259734) (lf 3490077)) (node (lf 10134659219) (lf 139100905906333) (lf 123710025162959) (lf 3539297)) (node (lf 8191210140627843072142) (lf 56630151028807) (lf 1941613) (lf 100066161770526)) (node (lf 1433773) (lf 1695823) (lf 16577781943) (lf 125356540198966))) (node (node (node (lf 4765048839) (lf 16643981419) (lf 4765048839) (lf 4765048839)) (lf 12282388647) (lf 136904298930391) (lf 3309867)) (node (lf 2080563207) (lf 106115691405495) (lf 1013431976446263456) (lf 3539315)) (node (lf 106113677910173) (lf 7896134315035445444742) (lf 16040911055) (lf 1597475)) (node (lf 15906218149) (lf 53331750395977) (lf 16980598973) (lf 136352327729216))) (node (node (lf 110512261111943) (lf 136351657132200) (lf 14698569883) (lf 3408193)) (node (lf 819742003734659206) (lf 12953460897) (lf 1099008066820260004) (lf 3441023)) (node (lf 10773348923200854310916) (lf 119310502125705) (lf 679987) (lf 13423149128)) (node (lf 12819226791) (lf 8265082710607389065360) (lf 8389599297) (lf 16643981379))) (node (node (lf 113809185431687) (lf 35738221977645) (lf 16980222109) (lf 3391829)) (node (lf 981886983818403986) (lf 55531042086981) (lf 1071983720075411622) (lf 86871887822876)) (node (lf 127004935774343) (lf 1925327) (lf 1728691) (lf 116560312827956)) (node (lf 106114751733905) (lf 22817710162) (lf 3383707) (lf 123159530176596))))) (node (node (node (node (node (lf 1106053) (lf 136353669906516) (lf 1106053) (lf 1106053)) (lf 1466419) (lf 14564368581) (lf 3277079)) (node (lf 44531361882121) (lf 68723570810909) (lf 69825498701911) (lf 3359063)) (node (lf 1279055281468424204) (lf 112713432342661) (lf 66527500755017) (lf 10469531676)) (node (lf 11342766245) (lf 5436448781) (lf 16712114357) (lf 12080472116))) (node (node (node (lf 13221601413) (lf 138553498501216) (lf 13221601413) (lf 13221601413)) (lf 169328817643556) (lf 135804250415255) (lf 3227941)) (node (lf 117108525670547) (lf 35738356211759) (lf 1008928926708973774) (lf 3359079)) (node (lf 2214846481) (lf 56630687883271) (lf 15906676909) (lf 116558836432926)) (node (lf 1925307) (lf 14027448519) (lf 136905708437720) (lf 12214845494))) (node (node (node (lf 13355835527) (lf 1925246) (lf 13355835527) (lf 13355835527)) (lf 12282405033) (lf 136904298930377) (lf 3424565)) (node (lf 5838921751) (lf 105015642808479) (lf 1053968771944571074) (lf 3473785)) (node (lf 106113677893777) (lf 57729259986953) (lf 16040960209) (lf 15301640227)) (node (lf 3288719399) (lf 15101206735) (lf 8523735103) (lf 14227767363))) (node (node (lf 15944059559941) (lf 4228341787) (lf 14698586269) (lf 3211591)) (node (lf 18790662152) (lf 680003) (lf 1892455) (lf 98965710602256)) (node (lf 810742502202318980) (lf 936859236700815496) (lf 2007251) (lf 15436415078)) (node (lf 8781505959783715618958) (lf 6107619411) (lf 3187075) (lf 1597566)))) (node (node (node (node (lf 1597575) (lf 125358687682646) (lf 1597575) (lf 1597575)) (lf 3959873587) (lf 14295802005) (lf 3490073)) (node (lf 7674566190327676371080) (lf 139100906021045) (lf 69825364451415) (lf 3539287)) (node (lf 52231030431767) (lf 125908377247941) (lf 909419) (lf 123155772080156)) (node (lf 97318121808009) (lf 1712333) (lf 16443547861) (lf 105565330604086))) (node (node (node (lf 7231862348606289805445) (lf 15772450916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 9002857884217955877012) (lf 9076770979996205891734) (lf 3227943)) (node (lf 810733704834072708) (lf 34638576148511) (lf 6510338081) (lf 3244399)) (node (lf 2214830097) (lf 127007486189767) (lf 139104127590573) (lf 136350046027806)) (node (lf 3020201997) (lf 16040714439) (lf 8523833403) (lf 116561118134336))) (node (node (lf 7305658333200028598407) (lf 16711606441) (lf 6376087579) (lf 3408183)) (node (lf 100615985488019) (lf 35738356260897) (lf 13134568226422340206660) (lf 3219847)) (node (lf 303139) (lf 12101424440460528091144) (lf 130857723101360) (lf 16912449571)) (node (lf 3154436111) (lf 14027432137) (lf 8523849849) (lf 15033172035))) (node (node (lf 95118293082253) (lf 12819325107) (lf 15101239453) (lf 3408201)) (node (lf 32437673631771) (lf 1728707) (lf 13208364209916567371814) (lf 109960827043856)) (node (lf 56628540203047) (lf 745549) (lf 2023635) (lf 16912810108)) (node (lf 11879702697) (lf 14295916691) (lf 3260675) (lf 125357748158536)))) (node (node (node (node (lf 872488965) (lf 136353804124246) (lf 872488965) (lf 872488965)) (lf 12282388627) (lf 1540282755446358086) (lf 3375389)) (node (lf 7674638256168252833928) (lf 139101174472877) (lf 105785658223678075989245982) (lf 3408225)) (node (lf 8191075032088930599054) (lf 8412634141899923931268) (lf 1958123) (lf 10470015004)) (node (lf 483373) (lf 13758931085) (lf 16712130775) (lf 116560447045686))) (node (node (node (lf 4764803079) (lf 136354877866086) (lf 4764803079) (lf 4764803079)) (lf 1396149973036711958) (lf 119311441764553) (lf 3195179)) (node (lf 2080563219) (lf 69823216672799) (lf 15101272273) (lf 3359091)) (node (lf 6509830161) (lf 127007083520135) (lf 69826438291503) (lf 12080021539)) (node (lf 12685025453) (lf 8781650092566125265038) (lf 8389615677) (lf 126456722931776))) (node (node (lf 4899020805) (lf 16711688361) (lf 2056411) (lf 3277117)) (node (lf 118208171532423) (lf 12953575601) (lf 125909316706469) (lf 3539325)) (node (lf 1351717) (lf 119310502125765) (lf 1007667) (lf 12886278208)) (node (lf 91277957943850287122137102) (lf 15101206729) (lf 8523817025) (lf 15435874371))) (node (node (lf 1171471) (lf 35738222026805) (lf 16980287693) (lf 3293515)) (node (lf 102815008776339) (lf 55531042054213) (lf 131407143297191) (lf 136349106503696)) (node (lf 100617059377319) (lf 1679555) (lf 2056371) (lf 12080144436)) (node (lf 11879686313) (lf 1744981) (lf 3416479) (lf 138551887888456)))) (node (node (node (node (lf 9463472261) (lf 126458870415456) (lf 9463472261) (lf 9463472261)) (lf 1387141674136125476) (lf 12617996332616565440534) (lf 3522845)) (node (lf 12013707411) (lf 7084401006900703232156) (lf 123710025162911) (lf 3342691)) (node (lf 8191210140077751713934) (lf 56630687899719) (lf 68726792429645) (lf 105563719991326)) (node (lf 1532077) (lf 5436465223) (lf 16577650871) (lf 126456051843126))) (node (node (node (lf 10134560903) (lf 16644923512) (lf 10134560903) (lf 10134560903)) (lf 12819292327) (lf 136903762043081) (lf 3326251)) (node (lf 3691241495) (lf 106115691405471) (lf 1859683) (lf 3252619)) (node (lf 123705863954589) (lf 8486430125394151096454) (lf 16040911023) (lf 13422362659)) (node (lf 15906349229) (lf 53331750395921) (lf 16980484285) (lf 138551351017536))) (node (node (lf 110512261111941) (lf 136352328237224) (lf 15101288661) (lf 3506497)) (node (lf 963870385950048390) (lf 869299194305052832) (lf 1062975421309026468) (lf 3506559)) (node (lf 125905692598437) (lf 114912455598217) (lf 1666398938913718322) (lf 14228455508)) (node (lf 11745419407) (lf 1728595) (lf 8389402689) (lf 16644595832))) (node (node (lf 96217938927759) (lf 35738221977629) (lf 1008926177527169180) (lf 3424597)) (node (lf 1286173) (lf 55531042021381) (lf 1108012517094375590) (lf 11275567132)) (node (lf 127005875364007) (lf 1794243) (lf 9224480056518695862450) (lf 117659824472116)) (node (lf 12953460905) (lf 186922681647172) (lf 3178765) (lf 125358553464916))))) (node (node (node (node (node (lf 1204357) (lf 138552693194836) (lf 1204357) (lf 1204357)) (lf 3691421747) (lf 14564368533) (lf 3375385)) (node (lf 82209907356971112272592904) (lf 95509714830349899919622172) (lf 53332690001951) (lf 3408215)) (node (lf 1279055281669775372) (lf 125908377215173) (lf 66527500738633) (lf 109961632350236)) (node (lf 92919941079177) (lf 5167947789) (lf 16980549861) (lf 136351522422836))) (node (node (node (lf 11074183301) (lf 15033417824) (lf 11074183301) (lf 11074183301)) (lf 12148170917) (lf 9076798002144061571270) (lf 3309861)) (node (lf 117110136283283) (lf 35738356211743) (lf 1008928926708908190) (lf 3408231)) (node (lf 4362346527) (lf 98530627489893313900199942) (lf 16980484301) (lf 117658348077086)) (node (lf 128655344124076) (lf 14966989007) (lf 2056315) (lf 12885450816))) (node (node (node (lf 11208417415) (lf 138555109113976) (lf 11208417415) (lf 11208417415)) (lf 16711606453) (lf 1008925627905638600) (lf 3506485)) (node (lf 47832447049751) (lf 864796144299327662) (lf 1876069) (lf 3506553)) (node (lf 123708011454621) (lf 44535120437257) (lf 15973843152) (lf 15435874339)) (node (lf 4228259887) (lf 123709085573265) (lf 8523604031) (lf 14228676692))) (node (node (lf 24740957921293) (lf 8254873627) (lf 16980336797) (lf 3293511)) (node (lf 153933775552520) (lf 811075) (lf 57731273482279) (lf 100065222246416)) (node (lf 1026919682631073957) (lf 972888033719779464) (lf 2007219) (lf 1376363)) (node (lf 1450033) (lf 5839151123) (lf 3195139) (lf 116561655005256)))) (node (node (node (node (lf 1597587) (lf 126458199326806) (lf 1597587) (lf 1597587)) (lf 3691405331) (lf 9002984002601856041108) (lf 3522841)) (node (lf 7674638247921714299016) (lf 139100906021021) (lf 69825364451359) (lf 3391835)) (node (lf 86441664369572614550798358) (lf 125908377182341) (lf 876643) (lf 125354795368476)) (node (lf 11342749833) (lf 15906513101) (lf 16443547829) (lf 12214362166))) (node (node (node (lf 1105927) (lf 136354743648356) (lf 1105927) (lf 1105927)) (lf 1499191) (lf 9076798002144061472918) (lf 3309863)) (node (lf 954862087519248530) (lf 69823216705591) (lf 1585320401457250336) (lf 3285391)) (node (lf 4362346525) (lf 113812943986823) (lf 9298226494919463764140) (lf 138549069316126)) (node (lf 4094009357) (lf 13893165199) (lf 16980599003) (lf 117660629778496))) (node (node (lf 1122313) (lf 12953493673) (lf 8255135771) (lf 3424567)) (node (lf 118208171532435) (lf 4362575905) (lf 13134568226422340206628) (lf 3391869)) (node (lf 319523) (lf 12101532526851584983048) (lf 15973613744) (lf 1032227)) (node (lf 7449468967) (lf 114912724066449) (lf 8523849825) (lf 15033983072))) (node (node (lf 112710479126669) (lf 12819325083) (lf 16980385997) (lf 3457353)) (node (lf 50029859676187) (lf 1859779) (lf 13208337187768711561254) (lf 116557896908816)) (node (lf 56628540137479) (lf 745551) (lf 2023603) (lf 1376382)) (node (lf 12953460911) (lf 14698602707) (lf 3293443) (lf 126457259802696)))) (node (node (node (node (lf 2483101701) (lf 138552827412566) (lf 2483101701) (lf 2483101701)) (lf 12550824083) (lf 1540282755446358038) (lf 3391773)) (node (lf 1204243) (lf 139101174472861) (lf 123710025195735) (lf 3490145)) (node (lf 8191210140627843104918) (lf 8412670172895966150788) (lf 1925347) (lf 11275583518)) (node (lf 483375) (lf 1941709) (lf 16712130743) (lf 117659958689846))) (node (node (node (lf 2617434119) (lf 138553901154406) (lf 2617434119) (lf 2617434119)) (lf 1396146124410372118) (lf 136903762043093) (lf 3244331)) (node (lf 3691175955) (lf 69823216607263) (lf 15101272225) (lf 3391859)) (node (lf 6510092321) (lf 127008023109831) (lf 69826438094895) (lf 12214255651)) (node (lf 15906250925) (lf 1712209) (lf 8389500989) (lf 12885778496))) (node (node (lf 4899086345) (lf 105565331554472) (lf 1794203) (lf 3277119)) (node (lf 118209782210711) (lf 12953559217) (lf 130307497435301) (lf 3359103)) (node (lf 55528894341157) (lf 119311039013063) (lf 811091) (lf 1376323)) (node (lf 11879702695) (lf 14027399313) (lf 8523620417) (lf 15436636262))) (node (node (lf 9961593105864873598982) (lf 33539064504349) (lf 14295867549) (lf 3342667)) (node (lf 120409073901723) (lf 46734143692805) (lf 1108016365720846534) (lf 138548129792016)) (node (lf 127005338443943) (lf 1695939) (lf 1859795) (lf 13087703092)) (node (lf 12953460909) (lf 186922681647172) (lf 3514795) (lf 13422805064)))) (node (node (node (node (lf 10000343173) (lf 15033262176) (lf 10000343173) (lf 10000343173)) (lf 1387141674136125476) (lf 119311441748167) (lf 3490079)) (node (lf 12013723795) (lf 9298023808194401632412) (lf 123710025097375) (lf 3391845)) (node (lf 1318945) (lf 47833655336967) (lf 68726792429613) (lf 10603749406)) (node (lf 1925293) (lf 7449747535) (lf 2039929) (lf 12214689846))) (node (node (node (lf 11208302727) (lf 16912449643) (lf 11208302727) (lf 11208302727)) (lf 100617327796375) (lf 123709622493385) (lf 3457327)) (node (lf 5838725143) (lf 106115691372703) (lf 6913040483) (lf 3375481)) (node (lf 106113677910161) (lf 8486466157489704943750) (lf 16040714415) (lf 14227767331)) (node (lf 15906218125) (lf 53331750363153) (lf 1139548161054703804) (lf 12885934144))) (node (node (lf 110512261177481) (lf 1531963) (lf 16980386011) (lf 3522881)) (node (lf 2214780937) (lf 1597507) (lf 1099004218327990436) (lf 3539327)) (node (lf 125906229469349) (lf 119310502109321) (lf 2023669) (lf 14362673238)) (node (lf 16040452263) (lf 5839167571) (lf 8120967233) (lf 16912449603))) (node (node (lf 113810124972175) (lf 68723839311925) (lf 1135030266031079580) (lf 3473749)) (node (lf 1279039888305635340) (lf 97926681079912863791333380) (lf 1108016365720617126) (lf 98966515908636)) (node (lf 127005875298439) (lf 1053962173398220994) (lf 16980582645) (lf 123157382692916)) (node (lf 11879653521) (lf 186922681647172) (lf 3244301) (lf 126458065109076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x105a426c4790e21 0x1b4434f484f87be 0x17ec342841a90a3 0x215607388538c0e) (w 0x88242bc4870835 0x1b643424859840e 0x192a335c66b10b7 0x217e303885d8db2)) (q (w 0x81c0718861846a 0x1b3e36886ce90c7 0x137626e856309c5 0x178c2f2862102b5) (w 0x31407144e38006 0x1cc03d808e90cb 0x216c303407b86fe 0x105a434c41710cf))) (q (q (w 0x81c11a486b8ab6 0xfea437c0c710db 0x1b6436b487187be 0x21ce0c7822c8daf) (w 0x10a6214856d085d 0x103a217c49b0656 0x21de05588758612 0x156c43cc27d0441)) (q (w 0x215e05f885690f7 0x21f640385210ff9 0x211a43fc2910b7d 0x1cba440c5850b16) (w 0x220e41287bd0286 0x221615e82c1034d 0x1eb2443c4bf09d5 0x22263dd87ab0886)))) (q (q (q (w 0x19e230bc6d10c2d 0xfe4445c6850db2 0x1eea446c41507f3 0x223e411872d0286) (w 0x1862446c3df1119 0x41c448c6450d86 0x1b4432d421d843a 0x17ec35a855c8cb7)) (q (w 0x224e2c185a48d6b 0x191244ac5930b49 0x217432046458d86 0x2266368867a912f) (w 0x190a34bc6990d2d 0x3c232dc2d10cb6 0x10b2133c44f04ce 0x1b0c33e444f8662))) (q (q (w 0x41c1ff86190cfb 0x227624e842a9137 0x13244fc3330851 0x140440d404d82f6) (w 0x228e1ea83689143 0x69a452c44d095d 0x73411941f383e6 0x81c11141cd83a2)) (q (w 0x16142bf8788914f 0x186e2fb861a9153 0x22ae2bf85891009 0xdc431d86910ce9) (w 0x29c00848ad8332 0x6642f9863c915f 0x190c36886c08c7b 0x22ce2ac84d09163))))) (q (q (q (q (w 0x22d6232847706fd 0x22de1b3838b06d1 0x4245cc6d10c85 0x1a6432347dd8fba) (w 0x88c45ec6811177 0x1acc33f48bf87fa 0x230626883fd0d42 0x1a02461c55b07fd)) (q (w 0x226436048c58d32 0x1a9636c86a4918f 0xdfa36cc5210a8d 0x18ec0cc48c988ce) (w 0x232e1d685428c77 0xdfa466c3930a8d 0x12ec1d584530722 0x14a40fa8550919f))) (q (q (w 0x8d42fa864c91a3 0x234e45382070c86 0x862390c7210021 0x95412881810342) (w 0x235e154823891ab 0x22ba46cc6450da5 0x8411648af8156 0x11d41c6829f06d6)) (q (w 0xfb41bf80110602 0x15f214fc57b07d6 0x441bf821108aa 0xa7c20783090602) (w 0xaa4119429f915e 0x10742fc868c915f 0xc1c26f48db8ca6 0x68445a829e91bb)))) (q (q (q (w 0x94c12381810336 0xa7e2c1844304a2 0x169245ac55b0441 0x1b0c32748df8886) (w 0x1b0e35e85e88c9f 0xa661468299034d 0xdc400186c30ce5 0x87e103821e8d87)) (q (w 0x136a470c4850829 0x81c11948e38a56 0x232623d88c891cb 0x46c08a826f058d) (w 0xb1e2f985f084df 0x1332051c2110145 0x19ec34f83f70aae 0x84c2be45f18bea))) (q (q (w 0x1a2e34c868a8be7 0x8ec12b469f8ca2 0xaa447248e7844e 0x11642d7857c91d3) (w 0xedc2a74459894a 0x23ae1ab854e894b 0x23b63d982f50f55 0xb72477c5810b49)) (q (w 0x6dc2a348f184e6 0x10dc2d241b78a9e 0x1a7c20d48f38b06 0x151c0db852e91eb) (w 0x75c0c4818091ef 0x1a7e34f823691f3 0x23ee06282070836 0xe942a748fd890a)))))) (q (q (q (q (q (w 0x23ae475833b11ff 0x6040eb890185d6 0x1a6433849038096 0x173c2ee87be8ce3) (w 0x183e2fc860e920b 0xbd41fb490781d2 0x1b4e33e86d29213 0xa485c2551209)) (q (w 0x13622f4c5eb0bd2 0x182407445eb8b02 0x243e12587a4921b 0x2382485c90b0edd) (w 0x24461ef83fb1116 0x244e111855b07f5 0x24560ed81d705b9 0x45a485c5cf1215))) (q (q (w 0x173c3b740f381e6 0xac1c58312922f 0x194e2fc86529233 0x192248dc177034d) (w 0xbdc3f645f98bf2 0x18dc0cc464985fa 0x24762ac82328c6f 0x17ca339c67306e1)) (q (w 0x6240d381810b62 0x17ce2a781b703ae 0x1efc48fc27d10b1 0x94c12a87a50f16) (w 0x17dc323876f02f2 0x232438a84010d02 0xbac422883305ea 0xcc43fb884b066e)))) (q (q (q (w 0x1a0629084da8bef 0x1b4430449218b02 0x24642f546438c86 0x211449085f30a42) (w 0x160442585a5083e 0x12c2c982eb0bee 0xcc41fa84f309ea 0xac1c883128bef)) (q (w 0x61447349198bd6 0x149c1c6854691cf 0x15f42d7851906fe 0x15fc17582cb11ce) (w 0x59c0cd81809243 0x1d540c282510496 0x6141fa89191247 0x248e0c289229233))) (q (q (w 0x239c0b2800711a9 0x16bc2be823b044e 0x6ec491852b06fe 0xbac49089190a26) (w 0x107c2bf81850096 0x13cc27a85930b4a 0x89e2bf83370662 0x218a295c8c30445)) (q (w 0xb246ac0bd056a 0x2bc08e81170112 0x15f410b826d0022 0x69c38e85af01ee) (w 0x148446a831106fe 0x4c41c783db0a52 0x62c38185f30a92 0x1084211841f0312))))) (q (q (q (q (w 0x1ee43c685a51192 0xfd402584ab05d6 0x5dc11385d70afe 0xcdc48585f702f2) (w 0x164c27a84f30662 0x89e2eb87728113 0x94c48585f70112 0x1acc337408984aa)) (q (w 0x286050821884db 0x100210cc12911a9 0x1b8a337c5f50cf6 0x235438b48e780ae) (w 0x136a490c7531233 0x2f411c452d8a5a 0x12c1c685f29247 0x1464492c5af06fe))) (q (q (w 0x15fc175823b0afa 0xcdc27984f50b26 0x24a620f85a4924f 0x249e2c989270afe) (w 0x245408f89210ea1 0x944050811d0b7a 0x6040ed81dd0342 0x175c3aa40a18096)) (q (w 0x4dc098870283b7 0x15f405081da83bb 0x1524293837f0b5e 0x164c17584210846) (w 0x68c2bf833709ea 0x249c025818103ae 0x13cc48585f70112 0x28642f80e68113)))) (q (q (q (w 0x15fc2c980890b49 0x2262c9857f1252 0xa210c8990c11 0x17da2f1c5e50bc6) (w 0x9543b645e58bae 0x1794490c7bd0bef 0x248e15a89228bcb 0x22648580890bc9)) (q (w 0x17962fa867b07f5 0x9443de813701c5 0x106434285fb0c0e 0xf7c18c87a3018a) (w 0x17d60448817048e 0x212a33dc85b0c81 0x5e43d188fb090a 0x205c0b583190eda))) (q (q (w 0x17d62fa87890112 0x31443288670831 0x1a7c20c48fb87be 0x24a60628207124f) (w 0x24ae1fd842101c5 0x88a496c42107f5 0x17d2497c14d02a2 0x84c13845f59216)) (q (w 0x24ce1ef892a9263 0x12c49ac8f90a9d 0x1694223835709ea 0x2242c985f50afe) (w 0x238249bc4ab07ea 0x215c39848e187be 0x22c08b85d71032 0xfcc00880af005a))))))) (q (q (q (q (q (q (w 0x17cc1bf816708b6 0x144c29385211192 0x153c0db85470406 0x91c11e823b08b2) (w 0x2cc49b817902fa 0x13d4025831905d6 0xd541ad835709e6 0x15fc2d28447065a)) (q (w 0xfd404485930bea 0x22e34282cb0956 0x1e5a0b3c1790ebd 0xc64470816711ae) (w 0xf7c20c416782d6 0x1a1404581671032 0x22e04483190c96 0x2242eb88711031))) (q (q (w 0x22e04585fb0cf2 0x1efa0b3c22f1269 0xf7c494878b04a2 0x1e5a11ec16b1032) (w 0x1efa1adc7af0496 0x1c6a11ec23d121e 0x19e41fd43f3817e 0xd6a22cc6850bf6)) (q (w 0x8f618c823d1222 0x116e14b813b1229 0xd5c04581670479 0x17d42bf85a5088e) (w 0x12ac2c983f50112 0x240a044c4f50096 0xcea045c7ad086e 0xbac3fc81678886)))) (q (q (q (w 0xd5e2eb8808847b 0x12c47f823d11e6 0x15fc2d2808909ea 0x104447545f58b26) (w 0x5dc0be808b0bea 0x13d402582eb03ae 0x15fc2c985a50112 0x5f6201857c8117)) (q (w 0x10442fac9010b49 0x215e02a80e88d0b 0x1dba201c4030be5 0xe9420148c98bae) (w 0x111c19d837b0807 0x12c20884ab05d6 0xdec221835686f7 0x15fc2d2808909e6))) (q (q (w 0x5f21bdc59309ea 0xcec1d285f30ae6 0xdec3d687b90886 0x12c17581810476) (w 0x169404484f309ea 0x1044045857f0b26 0x6242bf868482fb 0x164c27a804b02fa)) (q (w 0xcc422187f882fb 0x17ce1ab87ac86f7 0x12c0c4890111e6 0x164c2d2808909ea) (w 0x24942be46858afe 0x200c2238337083e 0x13cc27a84ab05d6 0x8ee02581810476))))) (q (q (q (q (w 0x10dc11e88130805 0x5f41bd86850476 0x13cc27a804b0116 0x15fc2c985a50112) (w 0x5f62bf85f48117 0x5f211dc207046d 0x1d742bf85a5086e 0x22c12a824b11f2)) (q (w 0x22427a804b0b26 0x5f602780e68117 0x164c175832d053d 0x8da11ec4f30096) (w 0x23ca14fc4190ab6 0x13d447f437b8b26 0x75c02582eb0676 0x8f60d1823d06f6))) (q (q (w 0x94c11e82470301 0x242c403423d8096 0x22c044823d0807 0x17ec3258236847b) (w 0x22c0448402883f 0x205c47e87a28113 0x183445d82208807 0x13d6059811a89e7)) (q (w 0x17d63af84850edd 0x8561f682150af9 0x17ee3c681790ea9 0x100e0b584031095) (w 0x1e24201824d0ed9 0x22c18c83371216 0x23cc0b3408b847a 0x22c2c182eb0b4a)))) (q (q (q (w 0x12e02585930112 0x882044c3e90855 0x217c071408b912e 0x8f6236871482cf) (w 0x103a201c12f11f5 0x3d408e464b87d2 0x133a342c2c3019a 0xe3c2a448bb8ab2)) (q (w 0xcb422348d78a9e 0x124c20d48e1866e 0x155c27548eb863a 0x1f404948f98832) (w 0x3b407788ac91fb 0x164c26184fc81db 0x23fe24d842681df 0x24061f78497084d))) (q (q (w 0x167406883f10859 0xf7c22c884e9207 0xa2414981a688b3 0xa4e47683fc8513) (w 0xd3a485c3d506d5 0x222c20c466b8cd6 0x243e1ef831d10e2 0x12ea369c6d30b71)) (q (w 0x126c25d4911893a 0x22f41ff4915878a 0x1a8635986a0924b 0x24a60b5831909f9) (w 0x602044c4330111 0x14842df4935808e 0x24e62e68806926f 0x153a49dc04109f9)))))) (q (q (q (q (q (w 0xe64039493d87aa 0xb1e163800280e7 0x1e9249fc59909f9 0xf142a749418b9a) (w 0x251625f84ec9287 0x13ba32fc6610cbd 0xd0c1fe4947897e 0x148c18184d89293)) (q (w 0xa5414581a69297 0x253e26184f6929b 0x13824a8c1ef1299 0xbd441844e18ae2) (w 0x14542a149538fea 0xcfe175833e8a87 0x131219ec2eb0679 0xbac19d44c585de))) (q (q (w 0xc4617483108677 0xc4a18bc2e9062d 0xba418a431385d2 0x10be21c842e862b) (w 0x232a297c5130a5d 0x165447948cb8a2a 0x5c60a7817091e7 0xbfa0b9c14f02e5)) (q (w 0xb8c19342ff85c2 0xca61718328864f 0x1302286c50d0a71 0x5340ad44c18a1e) (w 0x14e62c388e282b7 0x14b246ec58d11b9 0x2fc475452d8b0e 0x233e17488ce91c7)))) (q (q (q (w 0x138a03dc00d00f5 0x17bc00144e3829a 0x179e2f380028bdf 0x662001c5ed0005) (w 0x18d40cc45ed8c66 0x66631c81988c67 0xdc20eac63f03a9 0x19dc1b846358cea)) (q (w 0x1146347845086e3 0x1572260c69d0981 0x1aec2ae46398d6e 0x157635c855c8c7f) (w 0x18e2228c6d108a1 0x1acc30146398da2 0x75635981d48c07 0x187a306c6990c19))) (q (q (w 0x198430e461f8d32 0x18a636586288c3b 0x188a2f6c6cb0bd9 0x1b342f346238d9a) (w 0x18ce36686328bcf 0x18b2312c6bd0c49 0x1abc001462d8d7a 0x66635781988007)) (q (w 0x199a300c6910c01 0x1a442f746618d22 0x18d634886348bdf 0x42318c6590c61) (w 0xbb4008437786ee 0xba6174801085db 0x4232cc73b0021 0xbac00842df85be))))) (q (q (q (q (w 0xbbe177801085d7 0x421bac3750021 0x1d64008437d86fa 0x19d63e980108ccf) (w 0x4233bc7c30021 0x1ea4008468f8f8e 0x1a663f080108d23 0x4234ec7e50021)) (q (w 0x1e4400846af8f96 0x1ade3eb80108d67 0x4235cc7cf0021 0x3c1bf40118eee) (w 0x26004837e801f 0x1302006c00d06fd 0x1403d415382a6 0x9f413f871280f7))) (q (q (w 0xf54183836a86ff 0x3400787dc8983 0x13f235dc83d0012 0x8d235ec1790b36) (w 0xad443746cb8ca6 0x1b4645882208d9b 0x1cee3bc831d0f05 0x1d6641982f50fed)) (q (w 0x1dde3fb85071065 0x1e463cd85070f25 0x1ea62ed85d51095 0x1f0e3bc85070f01) (w 0x1f1e41885070fe9 0x1f2e17e80651135 0xa9c103808b10dd 0xf8c1f086c28f9f)))) (q (q (q (w 0x1f4e2e788488d87 0x3a43ebc4210801 0x226446182208fc3 0x2dc2f447e59172) (w 0x23ae2b9842c9163 0x32e06580030c09 0x8d2302c0b701c5 0x10024aac0b7041e)) (q (w 0xafc39849578036 0x156c11a49598f4a 0x226442e83fb12b7 0x2f407186090c0e) (w 0x257e05e80e692bb 0x258625184a10d75 0x24006800f0d21 0x24006869c92c7))) (q (q (w 0x3044584965908a 0x259e06c869c9163 0x227a4b4c0bd0469 0x66432b489f81aa) (w 0xb7215cc2610572 0x164443b46578542 0x33c06a87dc90ef 0xb9417083f692d7)) (q (w 0x25be44282dc92db 0x25c62cc8331084d 0x10aa4b9c4790e29 0xa624bac3e9086a) (w 0x13ba4bbc51503be 0x1a8436240398072 0x12fc2d084cf12f3 0x100417d86c2899f)))))))) (q (q (q (q (q (q (q (w 0x13aa4bdc96d07f6 0xdc01c497d8746 0x168448386c88073 0x25fe36085a0920f) (w 0x260630686c70b41 0x174c4c1c5d91095 0x1cc409f896e930b 0x24fa4b7c8450df2)) (q (w 0x12fc266493f8662 0x26262948884930f 0xd924c5c33109ed 0xac174498d87ae) (w 0x26461df8352931f 0x19d24c9c5d31065 0x2656004800f001a 0x265e1f48435089d))) (q (q (w 0x69a4ccc60d01c5 0x2cc214499b83de 0x258e3dc8962933b 0xe061c083830be1) (w 0x13321c1c2010dcd 0x8da285c50b0a1e 0x177c3df45f1817a 0x3c4081499f8ba6)) (q (w 0x13fe2b584fe8207 0x1684364860f01c5 0x38a4d1c0bd1343 0xcdc1da49a5817a) (w 0x128c03f83c90a76 0x26a600782ea934f 0x1b603685290381 0x262616e89890aa1)))) (q (q (q (w 0x3c004800d0d5d 0x174c40c48139026 0x26b62eb88489357 0x258421449af8f76) (w 0x4fc4c4496b92d6 0x80409f82dc9313 0x8041eb89889363 0x10d41f489709313)) (q (w 0x26ce198836892e3 0x15544dac5310b95 0xf0c1e686ba936f 0x26ee2e788469373) (w 0xc524dec5d70fed 0x16fa4dfc40f0722 0x175c3d249c18b62 0x27162e787be9387))) (q (q (w 0x1e324c7c00d131d 0x120c33949c79386 0x3c4b244838912 0x15dc2184965908a) (w 0x272e23389629393 0x273625084a312c5 0x13f24cdc1f71335 0x26a24e7c4310aee)) (q (w 0xbaa4d4c32b0666 0xc141b549d1814e 0x22dc18b836693a7 0x13dc0ef818093ab) (w 0x145c262418189fa 0xda40118360898b 0x275e18b83608a2f 0x103a4ecc85d0471))))) (q (q (q (q (w 0x36421449db814e 0xfc417643338666 0x7c403e809093bb 0x27862eb881893bf) (w 0x25f24c8c0571321 0x25b43e2497d8636 0x2f4153823493c7 0xc524f3c55b13cb)) (q (w 0x5b411949e98726 0x5bc11b42a5854a 0x18dc2f788b113d7 0xe7427549ed8c76) (w 0x74048439d873e 0xbf4200401d8126 0x27be1e084ba873f 0xeac19f49f1893e))) (q (q (w 0x27d62c1840e93e7 0xd3a4fbc4810829 0xfc49d49f985ea 0x27ee29185509277) (w 0x27f63ad85050ec9 0xbfe2f1866305fd 0x198e27b804b09f1 0x17aa4ffc4c309b5)) (q (w 0xbd42004a018986 0x281618e841a9407 0x2302503c6250ce5 0x3ac0804a0985ea) (w 0x216c35288f89417 0x28361ea855091f3 0x10e4507c3d50975 0x284e06284189423)))) (q (q (q (w 0xf641a680570dd5 0xd3617082e3076e 0x884375c9990c8d 0x285609887e09333) (w 0x4c43ebc7d701c5 0x28662e887e2942f 0x1e9a1fbc89907ed 0x4c40714a1b8bae)) (q (w 0xb941718a12943b 0xfec45e8220943f 0x288e2e987e29443 0x1682512c5cd0fc5) (w 0x284c3e44a278d7e 0x1f4428384cc9453 0xb9c170851b0a42 0x28b61ea87c09457))) (q (q (w 0x46a517c32d09ed 0x16644c54a318102 0x3c00482de9317 0x1f641c683c505bf) (w 0x249649282209467 0x24da51ac46b0f89 0x28de3e889378b0e 0x25e62d0897909a1)) (q (w 0x113a51cc1bb02c9 0x288c3e6444f8b32 0x28ee183840e9447 0x1f7a518c49f1461) (w 0x145c4eb4a25944a 0xf5421c852713af 0xd345164a3d941a 0x28b62ea87e2869b)))))) (q (q (q (q (q (w 0x1e9a365c6cb0d19 0x1c40164a3f945a 0xb942d386b4805b 0x4bc3eb407185ce) (w 0x15c3f045a7818a 0x290e1e384ba9483 0x10b2351c5f90d45 0x10aa522c42b0756)) (q (w 0x882523c595086e 0x2272524c6b50c82 0x81c4b4489d8876 0x292e329886e92d3) (w 0x249617082e51249 0x22da201c4030e09 0x216c50f4a4d8662 0x25b63e2896d0cf2))) (q (q (w 0x1f7a527c5d10f4d 0x81c31c4a518ba2 0xb8c21d8a2894a7 0xad44b44a2985ca) (w 0x226422089e294ab 0x1692514ca290d0e 0x1242154a578876 0x9fc42c4a59884e)) (q (w 0x29762ca85a494b7 0xfbc0064a5f8afe 0x22dc2168429074e 0x11c2ca843d06d2) (w 0x165452b403f807e 0x160449d89d4808f 0xcd42d285630b06 0x1f2245bc593000a)))) (q (q (q (w 0x8a426d496d92da 0x100c3d34a618b7e 0x28d4171825108e6 0x28d602b80e68807) (w 0x1f8c50d82550ead 0x28ee2c68a3a9437 0x227a531c2850441 0x81c531489f893a)) (q (w 0x10e421f896c94cb 0x7f42a8496d8f1e 0xd343ab8a2b14cf 0x19fc13686a1069b) (w 0x9b41a64a2b8f82 0x284c343868910a2 0x28ac4f184330f92 0x1f043c782e505c6))) (q (q (w 0x289451687a712da 0x1a260068a32869b 0x25b63ab824f147d 0x270216fc00d05bd) (w 0x1f6434449c18a42 0x1f6416f4689878a 0x1f6626184de85bf 0x28da463c8c70b41)) (q (w 0x11bc18b49e38a0e 0x26cc198805d06c2 0xb941718a130f92 0x1f443ab85010faa) (w 0x278c3e083d5126e 0x216c36085a100e2 0xb941fe86791132 0x1f143ba820705c2))))) (q (q (q (q (w 0x1c63c7834d12da 0x81c03882731249 0x1f144b687750f1e 0x19e42da86b480e3) (w 0x1c43ef83fd124a 0x81c17382e105ca 0x1f144b687750f1e 0x125c24d82de80e3)) (q (w 0x1c42358a24869b 0x1c14142892480e3 0x1c1623784710fbe 0x1b3606388db0d99) (w 0x81c23487050f89 0x29743e447058f1e 0xffc33c885b143e 0x1dd42c284690f8a))) (q (q (w 0x1e3c17082e50e0a 0x8d2382c0710fb6 0x1b3438f47c18552 0xb8c24c86cd8fc6) (w 0x1b3238fc48105ca 0xb8c38f82df093e 0xd343e4848105ca 0x1dd4129875685bf)) (q (w 0x100c52842df85be 0x1e9c02387e30f92 0x2821a6c58504a2 0x28643ef4403817a) (w 0x9fc3ef46cd88d6 0x17e402382210afe 0xffc47d86830f92 0x9543d386cd0f8a)))) (q (q (q (w 0xb8417282e30eae 0x81c08f80710fb6 0x12ec1a6878f0eea 0x1c43ed870505be) (w 0x293c3ef42df8f1e 0xb7c344845f04aa 0x1c43ed87e30eae 0x1f6c51482df07a2)) (q (w 0x13f2038c78f00e2 0xcc42ca8181007e 0x1c450d87cc807f 0xf4c037809485bf) (w 0xd3621080e480df 0xb7c3ed80711445 0x15441d4854880e3 0xffe183836085bf))) (q (q (w 0x1522344c32b0786 0xfbc21546cd8a7e 0x1c7e2bb84d88e0b 0x15dc26f8a3909b1) (w 0x167412047758aca 0x1f260e7850c8f1f 0x1e323e8c0f504e1 0xe4c18b47d5818a)) (q (w 0x15223efc3610a2e 0x236e290893712a2 0x1a3a492c86b046d 0x200c0068009001e) (w 0x10ac19c89dc9007 0x1324a8c5990852 0x7ca026c33900f2 0x10419f41eb83d6))))))) (q (q (q (q (q (q (w 0x7ce1b0836b075a 0x22b24b6c599132d 0x224a4cbc2af0566 0xe4418948938882) (w 0x277626d802b1367 0x130c4f1c52109b2 0x286e01581649433 0x13ac27781cf02e1)) (q (w 0xfb405380a282e3 0xf041e5800c8147 0x3144358234943f 0x38a511c85b10ba) (w 0x175c3a74a258242 0x1944345884e9453 0x28b62e6874a9457 0x1d0a519c5d30e95))) (q (q (w 0x17343a74a378ba6 0x28fe46383fa9473 0x289a527c5d50e9d 0x3c32c4a2790ba) (w 0x1cfa32cc009001a 0x93c3994a5188d6 0x1cca527ca4f0e72 0x293e527874b04a6)) (q (w 0x105a534c0c5046d 0x10d451d469f8d3e 0x1640264a6b87d2 0x1661c98312809b) (w 0x29b60a8814f14d1 0x3a251cca390e95 0xeb419d4a6f825a 0x1af635e8a7189f2)))) (q (q (q (w 0x54452782230e69 0x29d645c8a73829a 0x1d0a51cc24b1471 0x1d2c2cb85dd1126) (w 0x1cfc51c87390bb6 0x28e453487369473 0x29d43268151029e 0x29a622285a49473)) (q (w 0x24bc32388c507f5 0x293c39a8a3907be 0x1a0c2fc8a729473 0x28e43a68a5110e2) (w 0x29b453a864c9473 0x2802528c24b0e6e 0x28a43a14a6d880a 0x28a652887391472))) (q (q (w 0x28da4bfc8b912fd 0x1d3c514874b1472 0x2174474874e9453 0x93449787370c82) (w 0x1ccc5278735029e 0x53c12a8738829f 0x1d2432c414f8e66 0x15441d485428cb3)) (q (w 0xac18947338a92 0x149c1e885508e6f 0x14a429f81a691d3 0x19641e285510a9e) (w 0x175439c899b11d2 0x16c40a7874b0e92 0x53c519492f8b5e 0xd241b5873c9467))))) (q (q (q (q (w 0x245408f80e9009e 0x191c3068a290e82 0x293c39a81510446 0x28de17883c5029a) (w 0x1d1c3a2853b11b5 0x10e439e85050a0e 0x1cfc32c8401146e 0x1ce4237846b08be)) (q (w 0x1d0c49785a10baa 0x28a43a087491466 0x22e43608647118a 0x5440a7874b0446) (w 0x1d3c0a68a4f0e6a 0x53c516414d8e9a 0x6e426d414d829a 0x5360a6874e829f))) (q (q (w 0x291a0a8c2e702a5 0x10e444f415387d2 0x130621f84c085cf 0x251232cc501128d) (w 0x164c33147358a02 0x1ce621e8a4c8cc7 0x270239ec5951139 0x354026473f8b0e)) (q (w 0x1a2621a8688809b 0x2c2267c501099d 0x13ea057c0af000e 0x3c4c740b189fe) (w 0x13fe36885a089f7 0xbfa368c1590445 0x7e42a842ff829a 0x22f411241f98a52)))) (q (q (q (w 0x1d062df827307f6 0x11623a1c4850f7d 0x1d0c3c68745818a 0x1d1e23987028e87) (w 0x148449b857109b5 0x1d2e12987548e93 0x1d3642e885b1249 0x1a8e11186a309a1)) (q (w 0x1d3e0718867109d 0x13b2433c0c5121d 0x71e0e481c7123a 0x206a0e4c0c501c9) (w 0x20b44ca489d9326 0x227e18e8418905b 0x2592055c0ab13a1 0x121c40c48db8b9a))) (q (q (w 0x121439844878916 0x212a243c4870e4e 0x1f4c423448b8ba6 0x24962e68826923b) (w 0x24be01e80410851 0x1c24e80cf12a1 0x16641988900928f 0x4560a081149203)) (q (w 0x22b2334c6690651 0x263e0a6848d0922 0x3b24c9c2090441 0x5342f140ed829a) (w 0xe0a680028bc7 0x1b0a2f3c14d0bcd 0x53416346c3829a 0x17a60a685e8858f)))))) (q (q (q (q (q (w 0x18ea2f7c14d0bdd 0x53431e463b829a 0x18de0a686368c7b 0x18ca2f6c14d0bd9) (w 0x5340cc4633829a 0x25ee0a6897a8333 0x22b2065c14d0195 0x53415c48ad829a)) (q (w 0x22c60a688b08573 0x265a4cac14d13d9 0x18bc0b9414d829a 0x14043ce49978bde) (w 0x114c25349c18f36 0x6ec0d9854a894f 0x274625f8a088a97 0x1d3a4f6c5931071))) (q (q (w 0x3435c4a09818a 0x28a6410800f0012 0x28b629383cd0a8d 0xb72519c2c706e1) (w 0x3442154145828a 0x154251bc3f10b3a 0x11f251cc3d50a42 0x1d3a523c5bf0b5e)) (q (w 0x293e0938a4d817e 0x29460cd81a10539 0x16640bd833909f9 0x28ce1798a3282f7) (w 0x29ce2b8857904e1 0x29d610380c50469 0x29de24980bf082d 0x28fa3b4c1fd0ed1)))) (q (q (q (w 0x22644894a3f87be 0x244e36486c10bf2 0x144c28c857f0b7d 0x29e609280e68a33) (w 0x39253dc0b301c9 0x18345124a7d8c1e 0x3143a64a7f8c8e 0x2a0e062841a9503)) (q (w 0xc4a334c2c70cd1 0x55426d40298052 0x136c50d84d8950b 0x124022826e9437) (w 0x3144ad8a12808b 0x1afc42d86c90ca6 0x18ac0d586328093 0x1ee42ea884484df))) (q (q (w 0x175c410495b8ed2 0x1464239829c950f 0x1744410884104a6 0x1ee40d2819f0bae) (w 0x21144ad883d0ed2 0x151c1ec8a86834b 0x67c10185130a2a 0x6943b487b90346)) (q (w 0x10fc451419f908a 0x144c28a85488347 0x554112419f833e 0xa764628870834b) (w 0x121454145138c8e 0x146617a87e48a2b 0x1da605c80c3058d 0x31401a8033053d))))) (q (q (q (q (w 0x18ce319862a853f 0xa8c31d47b982e6 0x74c27642a38556 0x11cc38a41d38396) (w 0x208644c887089db 0xd9c1b283d50891 0x118423889628893 0x21061218752907b)) (q (w 0x1ef2422c5cd0edd 0x51c394495b8b9a 0x17343b64a838276 0xa1c0cc8654950f) (w 0x1e242e6878a8333 0x195614b82dc850f 0x2a2613d81570449 0xd82545c5d50ee5))) (q (q (w 0x11cc3804a8d87aa 0x144428786b4951f 0x256e2ea895a9523 0x1c1a549c5cd0f11) (w 0x148426e470788e6 0x1d1e3a387b0952b 0x209a03bc1d100ed 0xeb42a341d18bbe)) (q (w 0x2a662b584d8952f 0x69a54dc4c309b1 0x67c03d41a7833e 0x233e0cf88ce80f7) (w 0xa22442c19f1109 0x67c47b4289833e 0x25360cf894c91ef 0x2214cc19f0531)))) (q (q (q (w 0x67c0064009833e 0x3e0cf800e801b 0x266a4c4c19f1311 0x67c4d4499b833e) (w 0xfe0cf803e9353 0x287a0f5c19f03d5 0x67c27d4a1f833e 0x67e0cf891a89f7)) (q (w 0x1aca48dc0090021 0x1a6254ec009001e 0xf044b24a9f801e 0x3435b4aa18796) (w 0x1e3235bc009001e 0x14c42a74aa3848a 0x222e445889e954b 0x2a0c38681430df5))) (q (q (w 0x3c006891a8df7 0x2400786669237 0x2a9e127876e9507 0x1062554c03902e1) (w 0x3454f4035806a 0x1f2432c4a9f8012 0xc7c20c4659910e 0x11cc37e40c98192)) (q (w 0x28a2555c7610f93 0x57c3ec4aad88ce 0x7d40d34aaf8b1e 0x2ace0c98ab183da) (w 0x1c72512c0bf1449 0x1c6a55ac13d028e 0x4844d04ab78286 0xb0c0d34ab9817e))))))))) (q (q (q (q (q (q (q (q (w 0x9243d242c3858a 0x1efa55dc76f058b 0x7f416e4abd8492 0x15440ec8298957f) (w 0x149c1e68a2d0b7e 0x16ac2284a2d8b16 0x16ae0068a8288a3 0x5ca541c00d1539)) (q (w 0x2adc3cc4ac18396 0x7f40f9893c956f 0x2b162e9877e9587 0x69a519c2f71465) (w 0x150a079c2c301e6 0x6ac0ad4ac78786 0x194c2e38a749593 0xfec14286d29597))) (q (q (w 0x34c06687dc8da7 0x29c653884fc959b 0x2b3e17d80691135 0x13e2296c15d0a59) (w 0x118435d44f98a7a 0x2b4e23883c515a3 0x284a1a6c34d07f9 0x10844324ad58d0e)) (q (w 0x2b5e1ef83fd0843 0x24aa56cc1fb0de9 0x4bc2104adb825e 0x108638883df07f6) (w 0x153256ec49f0d75 0x2b6c3884adf8a7e 0x2422571c47315c3 0x1932445c3df1116)))) (q (q (q (w 0x16426d48219042 0x29f653e868c80b3 0x3a572c1c3034d 0x19aa573c46108e2) (w 0xc4a335c0c9063e 0x3bc39d4ae982c2 0x8e4509816b0632 0x1a0c33c865310b6)) (q (w 0x17443dd4239818a 0x28fc12287a08e77 0xf7c5714aeb84a6 0x2b8e06288471046) (w 0x2b42576c3df15c1 0x17444244ad188e2 0x93c578c7bb15df 0x11cc2104af3947e))) (q (q (w 0x2bcc57144219046 0x28fc575824f0f76 0x2bae12787ba95c7 0x2b8e51f89ad15c5) (w 0x2baa23ec45308f9 0x2b8e1298a3f15c6 0x1dca575c12d1255 0x1e1c2e88af384aa)) (q (w 0x2b6c37f4af5947e 0x43e075810e95b7 0x2b8c3c48af50f15 0x3142398ada95eb) (w 0x1e1c57a824d0ee2 0x2b6e1ef8ae3147e 0x1dfc57ac5d70f15 0x1e1c5798ae315b6))))) (q (q (q (q (w 0x246a56dca3f15c6 0x392571c45f08de 0xe9419f4af780a2 0x137257cc36706d6) (w 0x216257dc1610616 0x15ac26f4afd8a26 0x17444134aff8abe 0x19ac01989269603)) (q (w 0x22f443c466b863e 0x81c582c3fb1607 0x2c260b58236960f 0x29d2152c6530549) (w 0x72c15c4b0b8ca6 0x2c3e2e88846961b 0x24aa588ca3f15dd 0x2c444234b13824e))) (q (q (w 0x2162588ca3f0f76 0x1f4c4114b1584e6 0x116456586828fa7 0x9243d080c507f6) (w 0x1e82565c3df1092 0xf342a84b178492 0x2c4451f8aca9633 0x42c5254acb95b6)) (q (w 0xfec22c892b0d06 0x1eaa525c0bf07be 0x9345654b118ba2 0x11418c89f69637) (w 0x104427c8a7109fa 0x8dc25e816b0b26 0x19e4329885b0d6a 0x219c1fd87b50d06)))) (q (q (q (w 0x17443c687d5040e 0x2b2c2d483df0682 0x1162022cb1b15b6 0xf5406284bb0902) (w 0x17443d5878d088a 0x11658d8acb008a 0x1e944fbc27f15f9 0x2b6c58d80450f7e)) (q (w 0x21bc2498a2a808b 0x1c74515c0c5056a 0x1f3a58ec5d10f1a 0x1efc3d2873104fe) (w 0x11458ecb1b163a 0x1114507404595b6 0x2c8609380e2963f 0x1c52591c5d10f49))) (q (q (w 0x2c6c5918b070ba2 0x11409e8adb07be 0x2c8e126878c960f 0xfec341860f10ca) (w 0x47c56583df160e 0x11656d8b1d008a 0x24aa3efc7df1419 0x2fc4954b07818a)) (q (w 0x2c964108a74963b 0x17943264b278552 0x24ac1ef82cd14ea 0x2ca606283df15fa) (w 0x1ef4595c24d0f46 0x1165658adb008a 0x216c11b89291425 0x1a0c1668b0a965b)))))) (q (q (q (q (q (w 0xbd457e83fd15ae 0xa9c4314ad787be 0x2bf43cc4127824e 0x11456d827f0bba) (w 0x12b422c42a79636 0x1e343d880c51256 0x1141ef8b1b054e 0x2c2e2eb884a854f)) (q (w 0x1e8a58dc24d0f45 0x1ef409b824d160e 0xf7c02282a7104a 0x164c53840459596) (w 0x29c61e28542854f 0x8dc0e581ab0571 0x2b2c12a8044960f 0x88c13d815a808b))) (q (q (w 0x1b2c4274acb8442 0x1a1c01a80e48d97 0x1c4201ac0c30c12 0x11bc35d4b2f88e6) (w 0x81c3e04b3188be 0x2cce23980448f83 0x46a59ac529034d 0x23442a382c30766)) (q (w 0x1c4259bc521078a 0x208a582c473160a 0x293a599ca3f1666 0x2fc5894a4f8926) (w 0xb4259cc72d1627 0x264c151863d03d2 0x183445c865d1512 0x7a6097827d0c12)))) (q (q (q (w 0x38c07480530ed1 0x2b3c1b8863503d2 0x1244097827d07be 0x282c08a41e9891a) (w 0x2cc341807f0c3a 0x11bc57083fb0d76 0x12040f486f508be 0x4bc13e87db07be)) (q (w 0x234416141158e22 0x187408080eb022e 0x1aec341849f078a 0xf7c22f846f07f6) (w 0x15c48643718e22 0x4bc13e82f50fca 0x20c15182d08c6b 0x18740748a89020e))) (q (q (w 0x17bc32f860f0bf2 0x9f41fd87cb0d06 0xdc40a086f5025e 0x1d3c05980b90186) (w 0xf7c4248083822a 0x9f441187db008a 0x2ccc388812f15b6 0x2fc57042a3947e)) (q (w 0x2ccc15182d18e5a 0x69a151ca3f07be 0x9042bc821309f2 0xa8a120c59b0586) (w 0x212451f87a10bae 0x17a430842a3947e 0x41c080801501e2 0x1a0c307861d01d2))))) (q (q (q (q (w 0x30c58283fb0412 0xf7c2468aed0172 0x4bc56d827d0fb6 0x21240848b330e22) (w 0x82651f8823008a 0x41c00b81ad09c5 0x17e430e80e9044a 0x30c1fd86830c1e)) (q (w 0xf7c104874f0172 0x2b6c13e82a30fb6 0x28fc5998711025e 0x28fc1ef8b3305a2) (w 0x8262428848835b 0x6b651f89ad0359 0xb3434685f910b1 0x81c504884f0d96))) (q (q (w 0x190c43242a3818a 0xb46103812f10f2 0x81c1ef8b051045 0x18f609b892a86e3) (w 0xf7c0d680c506e2 0x6b656d8a3f008a 0x28fc0d682490f75 0x197e15088f08cbb)) (q (w 0x1bd453a885903f6 0x1a0c09686530bf2 0x11cc49583fb0e22 0x31441183df0286) (w 0x1da4525872c8ed3 0x6660d581988ed3 0x11432e87690f41 0x28fc0d687bb15b6)))) (q (q (q (w 0x1f2e098892a8cbb 0x4d41508ad905b9 0x82450486cb023e 0x3143e58711052e) (w 0x197412487a1040e 0x28fc1ef81ad0f76 0xd4232ec04515b6 0x9343ce47cb877e)) (q (w 0x38c0978a8e91e3 0x14ec03c8a9c935b 0x153c04988e908be 0x15c373814103fe) (w 0xd2c1a783b7009e 0x26b405c84131466 0x1794304866d006a 0x93403887990e36))) (q (q (w 0x11432e83df11e2 0x26b624684910926 0x5c42ac84bf1595 0x1542f786270c5e) (w 0x17e4352826d069e 0xff434186790cfe 0x9340384a899466 0x2e40618a88951f)) (q (w 0xf7c4d6831d121e 0x124432e8a8f15b6 0x123656d8b27091a 0x2541a180631135) (w 0x1b9c0a081ff07b2 0x4bc074804f00ae 0x1054239870104fa 0x1c6c2f286090d0e))))))) (q (q (q (q (q (q (w 0xa8c1ef824d0f32 0x11456d848d149e 0x23a418b42a38cba 0xd840c781910d02) (w 0x12361ea88a30a2e 0x164c3cc8a690f25 0x1a02478c8f1049a 0x1a0c3cd85f9034a)) (q (w 0x1b9c13e83fb03d2 0x2c7c23981410e02 0x293c38d83df0902 0x15fc22285a50ad6) (w 0x7cc0c8854e834b 0x22641fe82f106d6 0xc640d284150d0e 0x11142d2856b091a))) (q (q (w 0x13943cc879307aa 0xf7c20883f511e2 0x6961268a8f0afe 0x197456d82a3164e) (w 0x2aa20f4c5d7008a 0x30c2f786a70c5e 0x222c0ac83f70172 0xf7c4e882f5097e)) (q (w 0x9343d242a3863a 0x197632e81e907ef 0x1692445c0bf1641 0xb4427648f1888e) (w 0x3141ef863c89db 0x18f427688268c7b 0x2b6c0f4865d135b 0x11ec4e54045808a)))) (q (q (q (w 0x1976242845883d3 0x1d0a4e5c5f91629 0x27c23a1c24d04aa 0x117c4958963023e) (w 0x1164249871d08de 0x1eaa4e8c3df088a 0x1ec43ea89d110ce 0x954126878d0e86)) (q (w 0xacc13781729513 0x29d411b88a7055e 0x19ac34186530bf2 0xf7c26382f50526) (w 0x9be3d58afd040e 0x14e415380050625 0x8dc0aa816b0fb2 0x144c41084c3114e))) (q (q (w 0x2a243da826f0f66 0x15fc20883f513a2 0x81c3ea87430f62 0x2b6c12a824d0f1a) (w 0x24da137c2550f7e 0x1d2c3b942a78ae2 0x1d4c24287448a73 0xb723a1c24b04de)) (q (w 0x9443a84a89910a 0x136c2378736953b 0x18ca39bc5211402 0xabc159817302ae) (w 0x17e453a8237114e 0xff433586830ca6 0x81c06283df05ea 0x148454288a68c67))))) (q (q (q (q (w 0x19ae3b185130986 0x1d4c222875b0c66 0x13942bf85a50ec2 0x2a1653e884e8c67) (w 0x18ca0a8c63102a1 0x29f444f46338496 0x2aa622f85aa94fb 0x50c4f88acb88de)) (q (w 0x11143a284930e2e 0x2b66433875a959f 0x1d943b08753159e 0xb8451946338c66) (w 0x2a7412586329467 0x1d3a319c26f0e86 0x2a7605f84930242 0x117c2d189f10b55))) (q (q (w 0x50c487875b08de 0x31422c84930e2e 0x9bc3b087530eca 0x1d0c31985970b26) (w 0x18ce4f88ae28b47 0x1b2e24982b50d95 0x1dba3a1c24b0ea5 0x9bc3aa826f0b46)) (q (w 0x1edc12a876684df 0x14ec058426f84de 0x9543a287528b47 0x9543b784850496) (w 0x1972576c755159f 0x2b3c576824d0faa 0x229c26583fc95db 0x1a3434385f91132)))) (q (q (q (w 0x2c161ef80c5109e 0x1efa590cb230ea9 0x1e4a567cacf15da 0x284a576c799088a) (w 0x183c42d80e5068a 0xff4591c6830cf2 0x1114062875b05ea 0x2cce1ef87610ea6)) (q (w 0x2ccc3b2866b0ea5 0x95412885a50ea2 0x9bc2bf8acf0496 0x1d4c2228ad88cd7) (w 0x9542d2866b0ec2 0x19ae2bf8acf0496 0xa4a56cc64301c9 0x9343c687d51646))) (q (q (w 0x1eac1ef84c70eaa 0x130c2bf87368527 0x111414987b307ea 0x9bc56785a50f62) (w 0x1e32149c66b0afe 0x1ed43aa824d10ce 0x1ec422287ab0526 0x15fc56785a50cd6)) (q (w 0x19ae29488848527 0x1cde2c982550ec9 0x2b52567c1430e2d 0x172427484e714a6) (w 0x11644108a75046e 0x1d4c3a880c5040e 0xf7c12882550ede 0xa4c13787370b2e)))))) (q (q (q (q (q (w 0x243c4e887aa84df 0x1ed43df865d0f62 0x9bc3c680c50b26 0x153a137c2930b2e) (w 0x14ec2a342938a76 0x172606386ca89cf 0x1b2e261858713c5 0x58e185816309bd)) (q (w 0x206c44285291419 0xf0c2a8430b8e56 0x16bc4cd830309f6 0x1d8226fc4db09b2) (w 0x253239bc54f07aa 0x161c340490f8a7a 0x14f42e9873693a3 0x15c426f47379336))) (q (q (w 0x14842c389370e7e 0x27f4365876289bf 0x5844d984d893c7 0x161c26186810a42) (w 0x26ce26f882e8d03 0x2b563ad84df0ec5 0x2c8e39184df0e55 0x1d6c3b18a390ec1)) (q (w 0x2cee24287689667 0x20ba3b4c2090ed1 0x1d1458b4b3d8b0e 0x2cec58b4b3f84de) (w 0x1e1a58bc26f167e 0x1dac58b8b3b849e 0x2cec3b48744967f 0x9bc3b582490f42)))) (q (q (q (w 0x1e4c26f879a8ed3 0x1fac26f881a9677 0xb8c170888c9683 0x2bae5758aaa85c7) (w 0xe6c42d86690829 0x11bc1fd85ab0cf2 0x5fc333801307be 0x9c407a80f70482)) (q (w 0x266c0fb85b10426 0x1c5c0a182bf05ba 0x2cc06180b9017e 0x2c143b2875308b2) (w 0x28fc56a87610a02 0x26dc49e40f785c6 0xa8426587990446 0x1b7416e83fd0492))) (q (q (w 0x1a2c08f85f91132 0x213c3a7868d0d0e 0x28fc58281fd07be 0xf54468888482ff) (w 0x2adc3cc871b05ba 0x2fc12481f783fa 0x5fe51f8b0502fe 0x2c140bf82490f21)) (q (w 0xb720bfca3f098e 0x28ac504830b023e 0x7f426f82491676 0x1fbc34087ec85c7) (w 0x5fe1fa817f05c6 0x3c004800d0ced 0x154422f83c50617 0xb8c47487ed0a42))))) (q (q (q (q (w 0x7f40bf85011682 0x2b8a07bca3f01ee 0x14043c1817f8a76 0x7f426f893d0f02) (w 0x3dc3a887790efe 0x210207bca3f0ba6 0x3dc12780f70e8a 0xb8e280883881ef)) (q (w 0x28fc3c58b050589 0x20cc26f87f68ccf 0x195e08f86568cd3 0x1dbc12786670cd1) (w 0x229c56488588ccf 0x3de07b86668cef 0x234c32684c90c71 0x3142e385c114ea))) (q (q (w 0x199e51f83df040e 0x1e0c3bf817f1279 0x96c0fe86670ef2 0x140407b8485045e) (w 0x7544c7417f947e 0x6bc03485c70b86 0x3fc0b580750202 0x187405883b501d6)) (q (w 0x19fc196853b04e2 0x97c2d882130d06 0x266c1fd812d0b56 0x11bc555845f03ce) (w 0x262415f86e305ba 0x1d4c38b83d50286 0x1d6c3ab87650ec2 0x124c24083df0ece)))) (q (q (q (w 0x7dc3c94069890a 0x14040bf80690492 0x3dc2428493147e 0x150c340882c80eb) (w 0x14a41e283d50a92 0x117c44282c111a2 0x7f4474814305ba 0x3ae56a8b411646)) (q (w 0x1c5c4c48aeb0dc5 0xf7c062824f0eb6 0x1a20bfc4850926 0x140403a817f049e) (w 0x124c51f83f501d6 0x19da034c0f7090a 0x294c3c240758c42 0x1da4034876e81d7))) (q (q (w 0x12b4495417f84de 0x2a220d7c0c507be 0x1cc41ea814311a2 0x292c0fe87f7104e) (w 0x1a407b81af0f16 0xb143b4817f04de 0x5fc137876900d2 0x229c5838a7481ef)) (q (w 0x314289882115fa 0x3da0bfc78b040e 0x9bc3b48069154e 0x1d6c39b876480d3) (w 0x14f449e40f78a02 0x1de43c1877f035f 0x140458285d303ef 0x6bc3ce425f947e)))))))) (q (q (q (q (q (q (q (w 0x174c15fc7910f32 0x131c124850104be 0x199c0fb425f947e 0x28fc28084c7057e) (w 0x7ac124825f090a 0x2cca07bca3f01ee 0x1dfa0fbc5d31336 0x1de43c0825f9472)) (q (w 0x174c34685f910b2 0x1e6a15fc0c5109e 0x28e43cc43b58492 0x174c256c2490f26) (w 0x1e0215fc2bf076a 0x97c3bc451395fa 0x97e242851315fa 0x121412f84ad0769))) (q (q (w 0x3dc0fb81eb057e 0xa441458273129a 0xa4457e878a81ef 0x1a407b8abb04e6) (w 0x2c5c3b540698ed2 0x223207bc26f0f0e 0x28fc5428349068a 0x171c59241eb818a)) (q (w 0x243c2a441eb83d6 0x1f0c340878283ef 0x1e6c340879c84bf 0x14141fa82bf8492) (w 0xd0451f850713c6 0x278c12f81eb07ea 0x3dc51f85070a0a 0x3de034834107ea)))) (q (q (q (w 0x2cfa0f5c73f1335 0x93c4f143b584de 0x28fc283834107ea 0x3de03480f7076a) (w 0x97c4218a4b02fd 0x28fc28389e30a0a 0x1a41a080f70ed2 0x278c28282bf07ea)) (q (w 0x28fc03483410a0e 0x278c12783f50ed2 0xd043b48a3f0a0e 0x2c12034c3f500d2) (w 0x168a07bca3f0cce 0x11bc4b1417f865a 0x1ec40bf825f88be 0x1ed407b85fb0ba6))) (q (q (w 0x1eec51f87730a02 0x3de03487ab04de 0x2ac42e98a390f61 0x1d5407b87b30e7e) (w 0x1a413787bb0f56 0x1ecc34087b4857f 0xed61a085070a0a 0x28fc3aa83f5057e)) (q (w 0xafe034826f0f76 0x17e43f284cb0449 0x1542256c68d0d0e 0x2cc08e451383fe) (w 0xec41d9871d1256 0x1c0c12f8a9d025a 0x1ba4147826904d6 0xf540ff8ab10a8e))))) (q (q (q (q (w 0x14842e987b11472 0x9bc03487bb07be 0x1d543d580f70f66 0x1d5207bc2bf00d2) (w 0x3dc3df4269876a 0x9bc3dd8a3f04d2 0xa4a07bc06907ea 0x149c2a842698786)) (q (w 0x9a44b183cd051f 0xa4e2d785b11562 0x255418b80130bcd 0xca42e384490cca) (w 0x116402783190742 0x3140e48a13006a 0x183c329841107ea 0x226433c885b0d06))) (q (q (w 0x1e9c55183df07f6 0x1ed41498a2d098e 0x1eac07b87550a02 0x9bc3dd8a3f0a0e) (w 0xd603487bf00d2 0x15444bb835d1565 0x14140f687ab0a92 0x24dc3da8299051a)) (q (w 0x2a5426d85710986 0x1ecc290875502be 0x1a43dd8a3f006a 0xd607b858b04de) (w 0x14ec4b240698bae 0x7c60f888fc81ef 0x2122137c53b145d 0x75c2a4429380d2)))) (q (q (q (w 0xafe29f854683af 0x286a0ebc1df03ad 0x15a42b58937029e 0x1c320a7c5210b0e) (w 0x6cc26d435d825e 0x232401a43b59436 0x16942cb825689b7 0x15fc01a82cb088a)) (q (w 0x168c26d87608b47 0x23c226dc76b0eb6 0xe942a345a38b2e 0x12d42738ae28b87) (w 0x17aa333c8950b7a 0x15fc49b857113ba 0x175c41c46818a42 0x241d9808c8dbb))) (q (q (w 0x137418980250046 0x1d040da820302aa 0x12dc52885470aa2 0x11bc22f8473096a) (w 0xb2c1ef84110b46 0x15fc2d28521006a 0xfd434085bb029e 0x12ac2d1408d84ae)) (q (w 0x15fc1a0841107ea 0xb0c03f84f4836b 0x4bc0db86e301c6 0x16ac37e853b0c6a) (w 0x11cc25a84b70962 0x222c38b846f08be 0xff401a86830c1e 0xa8a0dbc3df05ea)))))) (q (q (q (q (q (w 0x6dc44a42038a06 0x6d43b082030eca 0x6d63ab857f045e 0xd40da8ad70ea5) (w 0x2343b141b58ea2 0xd41658751036a 0x208a046c4db0682 0x2343b541b58526)) (q (w 0x6de2c98a68811b 0x2402101c1371411 0x160444a42938872 0x12c62c08a688547) (w 0x1b0a0b1c58f02c5 0xb8417f42e585ca 0xbfe2cc89ce85c3 0x28f2093c0bd024d))) (q (q (w 0x5b40e344b79472 0x136e2bf81b6838f 0x1f2227ac31906c1 0x148453045a3825e) (w 0x18d418c89d68c6b 0x15ac09788fb145a 0x11cc2d286fd0ad2 0x175c3b0844507aa)) (q (w 0x15fc1fa82470ea6 0x1dbc046875b006a 0x1a0411489fe8c6b 0xbc43f042298a42) (w 0x91e12387528d87 0x1d84101c4850405 0x1f2239bc035048e 0x169e01a82f50b4e)))) (q (q (q (w 0xfd42d382290ec5 0x1cdc12383410afe 0x91c10180348453 0x91c2d188fa8407) (w 0x8a43b2831d006a 0x1dbc31a82030ec2 0x8a61fb8203811a 0x8a401a89ad0f15)) (q (w 0xf0c29f854e8453 0x1e7c03481a4848f 0x80c01a824d0ee2 0x13a44ec41a58452) (w 0x47c43288fb0c0e 0x111456d87830c66 0x1dfc3bc871909b6 0x3142eb8a4f164e))) (q (q (w 0x8a40d280350552 0x69610182530406 0x284c1a2850b0089 0x19e433f885b0d42) (w 0xf7c17a8909069a 0x15c074434d818a 0x14ec541450b8266 0x7fc474854f08be)) (q (w 0x111c28586e707b2 0x9343ce85930b4a 0xd042bf841107ea 0x183c01a80450a06) (w 0x111e1ef89090d06 0x1b9c289c3d90a25 0x179429086090a16 0x9343cd80690f32))))) (q (q (q (q (w 0x1a6223803507be 0x1a6034824d0f3d 0xff2223c57f0ccd 0x3141ef8a7d0692) (w 0x1e0422386808b47 0x1dfc11c85a30f06 0xaa41138adb0f02 0xfd40348b27069a)) (q (w 0xd41a082cb07be 0x94c10181a50452 0x117c4b240698406 0x6d603481b4834b) (w 0x1e843ed83df0105 0x4bc255883b06e2 0x1cb4239871104fa 0x1e1c01a808d149e))) (q (q (w 0x9ac08e408380d2 0x2b341d983b10e7e 0x2bec2a38ab10d76 0x148451c845f08de) (w 0x1cb41618083105e 0x1e841ea88d1149e 0x6d4255803506e2 0x21240348787011a)) (q (w 0x126456e408380d2 0x1d3c05982408407 0x4541ec81f9025e 0x142c23986f50e22) (w 0x1a0c41a860f02f2 0x6b41ef89090a06 0x1a4424883b006a 0x50428586f4822b)))) (q (q (q (w 0x2cc3418b370c1e 0x2b8443882030d76 0x20bc239845f08de 0x1e1c1ef81b5022a) (w 0x20c3f98035011a 0x18f41b8408380d2 0x2ce2046c03500d2 0x1e8401a83df0106)) (q (w 0x20e0348787011a 0x20a046c0690ed5 0x1a43d0808d048a 0xd42eb84208107) (w 0x1a603488490106 0x20e1e583c10011 0x181a046c12f01c5 0x74401a4115883e))) (q (q (w 0xd42ea81ad80d2 0x141c3b141b580d2 0x1dba0fcc75b03a3 0x1a401a82038baa) (w 0x16bc1378964844f 0x117c35b42298ad2 0x183c16780e28473 0x692167c68d095a)) (q (w 0x106418c8449060a 0x34c34e805d059e 0x9040bf80b3019a 0xf7c1fa841102f2) (w 0xf5446880350b3e 0x3360348a3f044e 0x3340bfcb290f49 0xf7c58940cd806a))))))) (q (q (q (q (q (q (w 0x1ddc3c580cd0e62 0x1a401a8a3f1066 0xb8c41940cd835a 0x1e042808782834b) (w 0x906450881c835b 0x1a451f80cd0349 0x33603480350baa 0x139a167c5d50f15)) (q (w 0x11bc18984fb07aa 0x13640b081b508be 0x89c1fa84c313fe 0xb8e06685210b0e) (w 0x1a72182c5df0efd 0xec4342811d01a6 0x150c1d9873f04d6 0x151c0f68ab10586))) (q (q (w 0xf5457d8a3911a2 0x2c72069c5210fee 0x28e40ff86f90256 0xd41ef87310fee) (w 0x6d441c850501a6 0x28fc11380cd05c6 0x13b43d240cd80d2 0x17540da8035019a)) (q (w 0xd41678069006a 0x336113824500d2 0x34e28385010fdd 0x34c3f685051051) (w 0x24ac097871481a7 0xf7c3d280c508e6 0x175406681b5006a 0xbba01ac069006a)))) (q (q (q (w 0x336006800f0012 0x1fec095c4730e11 0x2e443480e2836b 0x214c07140b987ce) (w 0x201426d87fa844f 0x118c23a85aa85c7 0x117c2378802869b 0xece26188dc86e3)) (q (w 0x1fc08d83a70125 0x118c23a86ba883f 0x5e42cd86bc8843 0x4ae235812a888f) (w 0x126613b82810c75 0x56436882f91165 0xacc1f3899685f3 0x216c511874d082e))) (q (q (w 0x12b6062822f00e2 0x181c42e87c1104d 0xa2c4cd44e7818a 0x166e2c988de89db) (w 0x1c0a2d1c03b0835 0x3c17445a7956a 0xc3c1868633801a 0x14418f8854861b)) (q (w 0x12b401d8514861f 0x1214062885b0e9a 0x1d342d184ac8c6b 0x1b922d1c85b018a) (w 0x3141f9463d825a 0x199e2f7849887e7 0x28ea342c58713fd 0x162429083070e3e))))) (q (q (q (q (w 0x8dc1408b0c8d7b 0x22e442e885914ea 0x81c07186090c0e 0x289442646e5818a) (w 0x2162373ca230c0e 0x1cde071871f8c86 0x121439682b50dcd 0x4c44cc46e79092)) (q (w 0x1c443a0c207018a 0x21a3a2c273052e 0x14c03283bd00ee 0x12644ca88ad0c02) (w 0xacc0b7832307ca 0x1d34301841b082e 0x182c42e885b1446 0x9dc05c80e30c0e))) (q (q (w 0x1c4437a87410502 0x1f6c08f813b027e 0x42410384851076 0x181c50e4065818a) (w 0xa8423c8a230e22 0x7f4062806505ba 0x86c12d4065890a 0x1d14032822f00ef)) (q (w 0x19641a88490dce 0x22e442d886b0441 0x1daa043c6090c0e 0x21c071425b8492) (w 0xc8e12d87a0810f 0x1d043d0406580ca 0xacc3dc43bd8492 0x18d4511874d0002)))) (q (q (q (w 0xa0413b80e30c0e 0x121441d83bd0262 0x9243d080c509ca 0x19423c87110ed6) (w 0x2fc04340659092 0x9cc14b87150246 0xef63988411090e 0x180628085050cd1)) (q (w 0x25cc3008ab90e61 0xef62e98839077a 0x11d425780f70949 0x2894307869b08c6) (w 0x1dbc4b981fd0246 0x10442438731077a 0x1b9416241238ba6 0xb2c23c87150262))) (q (q (w 0x48c3b781091086 0x26ba032c0650ba6 0x1960328123933e 0xad406388f510dd) (w 0x194553878a818f 0x1fca162c1230ba6 0x1daa1dec6f500ae 0xb143c38123049e)) (q (w 0x1d0437e406580ca 0x72c4ca8634858b 0x21743a68a230da2 0x38c30486071172) (w 0xa0413b80c50172 0x1bf43b182c50262 0x10443b785f50ece 0x11e41178071040e)))))) (q (q (q (q (q (w 0xea400442c58e86 0xb5c0b285510a92 0x13742b88937052a 0x11d42d2840509b2) (w 0x1624290814f08c6 0xa560328751058a 0x1eca0edc1db0edd 0x121e41982c58bae)) (q (w 0x76a252c6dd0f69 0x2bd43b94295852a 0x1c5413e87408beb 0x271c300c7bf08f2) (w 0x19414a8255049a 0x1b4415989948c07 0x181c45c885d1446 0x2e414082770c12))) (q (q (w 0x1c0c0ee874101c6 0x3143db8485040e 0x121c30185d708f2 0x93412a89c7151e) (w 0x237a05cc065052a 0x38a31ac3071532 0x183c23c866983ba 0x31418e85150d1a)) (q (w 0x18d430085d70f56 0x9544e380b90a42 0x19414a8589049a 0x22542908a6c8173) (w 0x22e436845158b12 0xc3c3048607095a 0x121410381dd0cd2 0x175c3d587d508f2)))) (q (q (q (w 0x166c28a84870c06 0x9544e380b9094a 0x19414a8589049a 0x19414a82550bea) (w 0x77658484fc8173 0x1dbc2eb82510e95 0x2e214ac0b900ca 0x196032829504a6)) (q (w 0x2b7a05cc46b0ec2 0xa56145894d1336 0x209a187ca2711c9 0x12963d884878baa) (w 0x1e62256c6cd034d 0x9a43f545f58492 0x180640d85070482 0x1e6439a85c514e9))) (q (q (w 0x5ac0bb8175103a 0x14fc160808103ca 0x26820bac82703fa 0x194c0628a750cae) (w 0x25342fa85a10d92 0x1ca432986a502ea 0x168455c86c90d7e 0x11e4386881b0efe)) (q (w 0x11d42318a290c02 0x2e4127806503fa 0xda20bac0651046 0x31439b46018786) (w 0x208c0ba84a48c07 0x11d4514417580ca 0x2ac4256463588c6 0x14842b885b10a5a))))) (q (q (q (q (w 0x7f4366894c895b 0x12b449b84a50a5b 0x208c0ba85210c6a 0x28d205cc0b900ca) (w 0x124c0634175825a 0x2e623580b8818f 0x2b232bc20709fd 0x22c53a46698136)) (q (w 0x4bc27380e28d9b 0x9543b044e7818a 0x19405c87b10dcb 0x194273877e8dcf) (w 0x1c3405c876104a6 0x1d82273c06508f2 0x139c3a0c799049a 0x11ac03280b90dce))) (q (q (w 0x1942e9880880cb 0x1943ae40b9806a 0x201412a84e7806a 0x19401a87fb0172) (w 0xd403287fb0be6 0xf1424f84ba8173 0x1b9e2ea88088be7 0x171447c47438f5a)) (q (w 0x1afc062831d0092 0x171c17c85a28093 0x194c2fc885114ea 0x1b2436086bf0092) (w 0x1eb4127877b0b42 0xd403288090baa 0x93c3bd40498a0e 0x175412487ac85f3)))) (q (q (q (w 0x19402487951012 0x1f9c40284e7006a 0x12601a80650ffa 0x1eb413e808b0f81) (w 0x3144048255036a 0x12ac1268795040e 0x1dea045c03500ca 0x194045c08b04a6)) (q (w 0x2e402484e7006a 0x15441e283708093 0xd40dac52103fa 0x19427380b90092) (w 0x1d0e03280350e86 0x3ba3a2c87b0255 0xc644ff80ef830a 0x1d1444f84190ffe))) (q (w 0x193432888b90d16 0x1eb440487c110fa 0x1dec3ca80c504aa 0x1d0c4028253049a) (w 0x131c2c380b909ce 0xd42d987e70092 0x4980ca 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,810728206269186100),(14,7674638256168252850309),(20,954875284611965077),(22,4138096883630202113681146359382149),(26,16979255381),(28,13208337187768711176199),(31,75264155684704446714396840),(34,6235476935654773530689),(35,136905574064343),(36,16980181079),(37,1121523314164293729),(38,8523364128893101547655),(44,604183958513321706073128992900),(50,16980287575),(52,139096274690133),(54,76471494859125663271723153),(55,7563957791726800871560),(56,1491011),(57,1067447680156934276),(58,14316060564863114977284),(59,136351657033781),(61,4422080338314117699579800034803847),(65,1013429776953188485),(67,3468379732013882802198),(68,9076811516241478590614),(69,76473745582600478389887060),(70,153935990202390),(80,170976205783048),(81,959366236768223379),(85,959376134184804486),(87,116560313417877),(88,130857387475110),(92,16980377687),(99,4685864846376405737503),(100,12617964804669790674951),(101,212945636025492529259076435972),(102,124809201172684),(105,1035953272043544681),(117,126037158072189611890327607),(118,2150128559605231334346751075393563),(119,9187519006128649609381),(121,549700692219197856098387468438),(123,1076487319165960318),(129,47193313712720086357773816917282406412),(135,86443915016481287933517846),(138,1265541735216627734),(145,16644571233),(147,35737819324447),(149,139103321096220),(162,7121298999746992775313),(166,2576128490155799620174094440783916),(167,1139546510780170408),(168,162184811020387),(169,1121518367436087446),(173,1315106069726666756),(177,1031448572972146821),(179,20871118870),(184,886453928013460644046087569414),(185,1324114368627269638),(186,1261048029784490001),(189,1040455773166313607),(190,153940822065174),(191,6715182344217786064949),(192,74357461319984127709347974),(204,307041168638452088749129244700),(207,1040433780048076967),(209,1013427027637223560),(210,1035953267077488745),(211,12483674284),(214,8486529193585601749044),(215,1040455222471033007),(218,76473007712837531619106900),(219,1121530463137833161),(227,108210298305266000844955695),(228,153937466810376),(230,1396146124410445839),(232,1026913082138239049),(233,13208337187768711503919),(234,128452426897000134244352014),(235,15839125671),(237,12886278241),(238,767597181818255754556642574358),(244,1139523968308584512),(245,1139536612759666865),(248,7674633752569565028488),(249,72241804197143180798927044),(251,9335115477815639122096),(252,1026930677478531177),(257,11275280449),(260,1116958684795887703),(266,75566940623001156706558099),(268,572010482681421855),(270,18135842874291025558609932),(271,1387141674270367780),(275,423386198426517526),(276,76473819396606069923455102),(284,9335088452920212553830),(285,1396146124611698710),(286,123709353345052),(288,8486529217774857560160),(291,113812943798447),(301,136352395354232),(303,1139534414608859200),(307,1270082716897075218),(308,127007486189744),(310,3481929),(311,1108012517094449353),(323,138550545686580),(324,106115557081245),(327,139102181236912),(329,1040455223679312073),(330,9335115465172194959549),(332,139100905971886),(334,28790415445),(335,12618969110134265028615),(337,136904701681880),(338,15975344274331910160431),(339,139103590703292),(348,311992928795602618697247981598),(351,129756332417199),(353,105015642783903),(354,1026926276680384609),(355,1842008532686258180),(359,98964167204916),(360,391848905400557597),(367,15839387824),(368,30225949719762040749342724),(369,76473081441260979087999060),(370,32039670540121858879045636),(371,1013428127148531847),(372,108311694327940),(373,109411205955716),(374,116008275722372),(375,124804368744580),(380,954869235216711732),(383,8523395679381877997718),(386,1008905280698196020),(389,981897982156275784),(390,1031444175731146949),(391,4464580474287509905446),(392,1026937276964864197),(393,954875284611965060),(394,1026932878649892996),(395,1026937276964839556),(401,136352394838070),(403,12027664488512367419398),(404,12027736546106405347334),(409,8191327264457543311495),(413,963883583378350214),(414,1035941177416278150),(415,1035945575865442438),(422,139102516789416),(427,116554742792257),(429,1121513960731312182),(430,1008892084880941089),(440,1139534415011627092),(442,112709740839044),(443,113809252466820),(445,136904701567189),(446,120406322233476),(447,1134992872366907445),(448,15385052987366054699085),(449,869294795519344656),(462,13208337187768711651407),(463,186923755413509),(473,1040457422299799716),(474,73753182891143742128267432),(478,1117002668415320073),(505,100066162040855),(507,136900540088374),(508,188571949088836),(511,8449581680390435315910),(513,1400649722829725704),(527,512564606734553706001419346056),(528,1139547059462455416),(532,999917878962077846),(535,1013428127551529110),(547,69823804974946435258982534),(548,74961296977444191730172040),(551,8523368657784919367830),(552,15385147559110341443610),(556,51682885672982),(557,9334921792243591536797),(574,1008928926306238620),(577,119688342092277903713206338),(579,123153423269953),(581,138546787590241),(582,5132053812775654698786604252184745),(588,14905446626656480772125),(594,123158188204128),(595,123160269275294),(598,1139548709803647145),(600,1121531562515243209),(603,76472860093848946206097584),(608,1031448024021803144),(610,15436906723),(615,544994935452770340),(621,1139547610426384585),(622,129757741613220),(623,1139536613296578748),(624,9261364533069014925476),(625,30225580658762184805892100),(627,16979918935),(630,139101174472881),(633,154485410668594),(634,972891882211803207),(636,1108012517094187174),(637,981897982156251301),(639,544992733543440434),(645,153936527368209),(646,1648386740299874350),(649,129757472956561),(650,1139547610426417365),(651,972891882211819653),(652,15385039467770274086965),(661,12545173125541533229092),(662,9335115464621499588777),(663,1135037413527748780),(668,136902083084340),(673,131407076245678),(677,130855843766437),(686,1927607717301207090),(717,1121530463137734857),(721,124826276807624029391740932),(723,8301899612812734611484),(725,119860593524904),(737,130857723093191),(740,4685864854622742921247),(753,1751936540138848260),(754,27985092690),(755,1769950938648330244),(756,1787965337157812228),(757,1121526064957112516),(758,1751958533056086060),(759,1823994134176776196),(760,1396146124410372127),(761,1013428677307007135),(762,1008912430745255990),(763,138555176788092),(764,3547445),(765,1040437078246555702),(768,972891332456005768),(769,391846156621488160),(770,153935319138323),(774,3514649),(775,3547417),(779,3416349),(781,3514653),(782,3547421),(783,3514655),(785,3219749),(786,3252517),(788,3186983),(790,3252519),(792,3350823),(793,981897982156251268),(794,1139533865322922080),(795,1783483730447679532),(796,1878068121400131634),(797,1819512527466643500),(798,810727101253820445),(799,1945622115810689074),(801,2531609),(802,3449141),(804,1026930671908069381),(805,9002984003701568995476),(807,3449143),(809,3547447),(810,9334921800490532733085),(811,544992733543456821),(812,7424248318090267605799171332358214),(813,11400380605617169367072),(814,572010484829167638),(815,869291495843684413),(816,3318087),(817,1121527164602957921),(819,2150098844510337046311130433110020),(820,810733704968315012),(821,1139541010806202527),(823,27985092676),(824,3514697),(825,14610298737421724516418),(826,1026900988382969956),(827,11364509455475548790788),(829,2810165),(830,3449173),(832,9335174023512558469308),(834,1139540463600836772),(836,1031442526463713481),(837,3514711),(839,954843394345042004),(840,864771401797632064),(843,3514721),(844,1134987379439861884),(846,80273342496894),(847,28412966863738020437475350),(848,3481957),(849,31435797993673398306619428),(850,3383655),(855,963850593599782998),(857,819735405523927094),(858,1860053722890649650),(859,1035947774888738918),(860,1008886589873487968),(861,1117012568181407864),(862,9335083944373252595860),(865,108307599851528),(869,1139537714687410376),(870,3210012724991399206962),(871,3416445),(872,1387164214124494853),(873,37783433354946641343717405),(875,3383679),(876,139104194699472),(878,126450683093057),(882,136904231624800),(883,116556353404993),(885,20736901142),(893,869283245211238428),(898,9076798003793396162710),(899,1139534414205222940),(911,154485410684981),(912,711649014467035166),(921,129757808558254),(922,13208413752811003355174),(923,270246217769025558),(924,9187518998432538239112),(925,1116998269227999352),(926,9187491976835109216406),(927,139103590383803),(928,136904230830134),(931,1139516265283977244),(932,1139544861512794276),(934,15237433991081509568534),(940,1026930674659663941),(954,8449559153044570308740),(955,1026930674659958889),(967,7932955736241568268438),(980,16912425025),(988,32040297616812779986280454),(992,11437553318590417379350),(993,8412616116501197168692),(995,9298185943824139755625),(997,99135754568056224639754248),(999,3210026235790281318431),(1000,75564874335441879278280851),(1001,136354475253880),(1002,864791189852258327),(1003,46733807845398),(1004,1099005318040944804),(1006,1116972980930379896),(1007,564568667961435045571306504368),(1008,46733807845384),(1010,1878047778421571637),(1025,981901280825409620),(1033,981902380337037398),(1040,20871569493),(1046,1026940575633997924),(1054,1013423178742210624),(1058,11275313273),(1063,1540282755446382614),(1064,3416421),(1067,153936527097861),(1068,169328817659957),(1069,3383639),(1070,3383607),(1071,2547993),(1072,1265545583842967574),(1073,279253417023766550),(1074,153937466810400),(1075,463918596079820855),(1078,1396149973036736534),(1080,22817726549),(1081,73751411787513494880026761),(1082,73752444949314405024301189),(1083,7969952822025367494789),(1084,1387144422915194909),(1085,1387154319325175837),(1086,1067469668241670228),(1087,9335178535360133603509),(1088,134702322122872),(1089,9297884160865784561694),(1090,106115691282591),(1091,13208364209916567396422),(1092,8006751685094735937600),(1095,9150310206077084893214),(1096,2531613),(1097,136905708282069),(1098,136905574113496),(1099,2548021),(1100,3416405),(1101,25692699239116720486719500),(1102,125359358943332),(1103,12618036865013211799574),(1105,1013428676904665224),(1106,12986944727088527310875),(1107,169328482099236),(1108,136905640345652),(1109,139104663568468),(1110,262470492037476332793191841836),(1111,11437553318590417354790),(1112,1787965339640979460),(1114,169330361204789),(1115,1121523315305422983),(1116,3416373),(1117,13134568226422339821604),(1118,2793781),(1119,3136315825087020679204),(1120,31435797993682746101760036),(1121,186922681532467),(1122,3514709),(1123,22885113960),(1124,11275083841),(1125,131407076188334),(1126,130855844028613),(1127,8302007725051375820960),(1128,139102180974761),(1129,279253417023799318),(1130,571987392802848799),(1131,15973589168),(1132,3121461),(1133,981897982155661433),(1134,1031448573777617060),(1135,1121531563521777865),(1136,8523404687681584226503),(1137,12618144960200697258015),(1138,1396149973036736550),(1139,92368641007625),(1140,139103322087600),(1141,9261373529272213880982),(1142,8412616123095850721344),(1143,136905708314840),(1145,16711868629),(1147,1135037963283595468),(1148,124825649627337670324174870),(1149,391859901523484704),(1151,74357239914028594649227462),(1153,972895730301067411),(1154,12885925985),(1155,66527433064456),(1156,1531279404348096585),(1157,1013428676904648840),(1158,27917549576),(1160,8302007728900270194847),(1161,207263646523428),(1162,1013428677844263072),(1163,11275313249),(1164,6198817647330213666848),(1165,981897982156111924),(1166,138555109081185),(1167,1387144423049437213),(1168,138555176222784),(1169,1396185707164516383),(1170,123153691910240),(1171,26297162157928486757777430),(1172,1108012517093335079),(1173,46734747369494),(1174,18858287186),(1175,999917878961578119),(1176,9224227824150620070042),(1177,47834460323862),(1178,819750800968704151),(1179,139105000005820),(1180,1135023662853726292),(1181,1108012517093875847),(1182,130856984846512),(1183,1040455773166575782),(1184,100063947726902),(1185,130856984895664),(1186,13208364209916567396390),(1187,8523409190731656716435),(1188,12544168821175697858569),(1189,1099004218328064201),(1190,139101174472878),(1191,1108016365720871110),(1192,8523395679932774531204),(1193,9298185943824139460677),(1194,170428463505427),(1195,186922681278469),(1196,869299739899117598),(1197,138551351042169),(1198,382840056878202911),(1199,1261038134381240328),(1200,9150589481488032718968),(1201,981897982156210240),(1202,119860593524862),(1203,7932924193449842868350),(1204,1396149973036736543),(1205,614083549412826601206813065336),(1206,1040449725718405270),(1207,58337607564905673344139280),(1208,1040453574143418569),(1209,139102516133916),(1210,9076798001594171465878),(1212,4464580495730872451108),(1213,102762605831897403118108676),(1214,108202698242201286787850313),(1215,20737630312),(1216,18858582120),(1217,138546921807969),(1218,16912425057),(1219,13134568226422474448964),(1220,9334957830937624436881),(1221,1071983720075550921),(1222,905332389907144840),(1224,12101532540045925842961),(1225,169328817692725),(1226,421967749342159459622661963987299036446724),(1227,30830043577577798159613956),(1228,270245118056071190),(1229,12953534641),(1230,999917878962077719),(1232,66527433064470),(1233,544992733207724063),(1234,153935319138335),(1235,1040449725315408017),(1236,8043748802220925706372),(1237,117655865139286),(1240,869299194304913553),(1241,76473708581015495828766820),(1242,14094388902452215398462),(1244,1117012568382709880),(1245,1135043454063018081),(1246,109957672927297),(1247,604183655912936430039030988932),(1248,8486529194685113376822),(1249,100062068219958),(1250,105561505669184),(1251,105565330874422),(1252,9076820523440733208726),(1253,238056951439413),(1254,8228216242957416915008),(1256,139103590695076),(1257,7969930301278451204229),(1258,68916741666347340694356100),(1259,68916741666351189388239046),(1261,73752444949314404689027219),(1263,7674633752569565028492),(1264,117654254436417),(1265,76472380410924840721916004),(1266,1396151622304153631),(1267,1396161518579933215),(1268,1067478469435760772),(1269,11437445226701466550279),(1270,136905774579814),(1271,8302034751047723458720),(1272,8302007724501753921695),(1273,1035950524204638342),(1274,9187451443338951557268),(1275,4612077878328575844405),(1276,99135754586077220420763656),(1277,125908041703600),(1278,1035937876733272169),(1279,1099008066954502308),(1280,1121526065091354820),(1281,186923755413577),(1282,12618036868861838041110),(1283,10810269458237556883522),(1284,423386199433338912),(1285,1279107510351167517),(1286,129757473218736),(1287,1013431976446206112),(1288,1013431976379097248),(1289,1540278906820018231),(1290,436895897662758920),(1291,436895897662758934),(1292,9335151506615074193608),(1295,1013429776953188487),(1296,382851052330197042),(1299,20871848040),(1300,1008926177124515936),(1301,4685864854622742945823),(1304,68009715161149554038136982),(1305,262470492295739760873408970758),(1306,1261048029985816593),(1307,999917878961954963),(1308,1139536614907257008),(1309,8449581680390569533588),(1311,66527433515093),(1312,382846105064570897),(1313,8302034751047723122833),(1314,9076770979996205965462),(1315,626471413061271037147977580700),(1316,4501446951832616607794),(1318,423386199433150495),(1322,1396185707164639263),(1323,1121531563521876183),(1324,9076798002144061571207),(1325,1387177409069375541),(1326,136905573990615),(1327,139104932790487),(1329,1387177408264028189),(1330,1387177408398270493),(1331,129756332302505),(1333,1031442526463664276),(1335,153933574184968),(1336,1076486769879949486),(1337,1022421581635739802),(1338,1396163717401862197),(1339,1540300897388216351),(1340,1261024939570503688),(1341,18791718920),(1343,169876627103766),(1344,1860038328989442086),(1345,981897982156128310),(1347,138549740429433),(1349,864790093025452084),(1350,1013428676904665284),(1352,227056332455986),(1353,1135006070667681844),(1354,139103590449316),(1355,129756332417223),(1357,1099008066954502340),(1359,1135026966690889852),(1360,1013429776953188478),(1362,13960085615),(1364,1139534414608957608),(1366,9335061420876953264224),(1367,1040457421158785193),(1368,12483698857),(1369,837762450564874376),(1371,7121262956101197283358),(1373,12953042998),(1374,100616656371776),(1375,869299194304995488),(1376,1324114369768120326),(1377,4665511347147453021144332090482857),(1378,1008905281101307956),(1379,1076486768806142126),(1381,139103322095784),(1383,1013416030306050078),(1384,1117016416471720056),(1385,1117016416673046648),(1388,20736819208),(1393,1139534414608760884),(1394,12483657775),(1395,123708883837075),(1396,69218825511269061470003365),(1398,9187455929888497270838),(1399,136347831435329),(1400,136352327770232),(1401,1121495274603675700),(1402,98962556592180),(1403,153936527015943),(1404,69521204585161854402232454),(1405,1062975419631083653),(1406,391859900852396085),(1407,135805055565988),(1408,123153691705409),(1409,1535763210618421277),(1413,138546787393601),(1414,311992928795602618697113722910),(1415,1135043454063018049),(1416,900825487114215496),(1418,169337474703413),(1420,129756131041456),(1421,1135044006637436982),(1423,1121520017173192864),(1424,136902083084342),(1426,391859900986613813),(1428,391859901187940405),(1429,623997041667660660317367050293),(1430,68627683438509737089300482788046553110),(1431,1139547060267057180),(1432,1139547060267761784),(1434,139104127238318),(1438,1139547061609234532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2712254,get4 s2712254 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2712254 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13b626f84ed1471 0x5b42f782af0c75 0x1a3c3ca809714ea 0x112402d805d0492) (w 0x221c1788319064a 0x214435284cd0e6a 0x1afc0ab81590ca6 0x168426786c90d82)) (q (w 0x167c40087c50822 0x1ff428084bf0a36 0x24f42988a0d05f2 0x20242ea87ad03fa) (w 0x19402480b909ce 0x9a41b84097806a 0x1eb40fe80970ffe 0xd403288090baa))) (q (q (w 0x25e27380b90092 0xd404b808b1009 0x22e27380b900ca 0x1114465856b0919) (w 0x1b9c40282e30962 0x28e43d6854703da 0x12ac1ea81b50a42 0x2e4273808b0b0e)) (q (w 0x12601a80650092 0x882032caa51289 0x104c0ee408b8932 0x93c3c540978632) (w 0x6d6330862e8173 0x7920eec30706c9 0xe2c26c42e38102 0x13a420d42f9871e)))) (q (q (q (w 0x1362192c85b0e9a 0xc34004800d05de 0x118c1c683a9001e 0x16240fe8a670a92) (w 0x14143fb43718a42 0x14143bc438f9072 0x2b3c3aa44138f06 0x133606287c08893)) (q (w 0x133e1b5804106c1 0x139e1e183cd0011 0x1a9447c823109e1 0x18ac42b85e68463) (w 0xaee15d893089e3 0xbaa317c8570bdd 0x160c46f463b801e 0x15fc2ce8a568cc3))) (q (q (w 0x1cd612587b68dcf 0x1b9e373881f0bae 0x1b9c41f85d10e69 0x1edc12487668dcf) (w 0x1b9e373883b0baa 0x109a39ac53b129d 0x43407147438aca 0x1b9c421410d8216)) (q (w 0xfea373c79f1022 0xe240354745916a 0x88446c85b88713 0x296419e474b850a) (w 0x1d3602487f8867b 0x241a3a7c0490f5d 0xd43be4769825a 0x1a445547818ef6))))) (q (q (q (q (w 0x15c3f34069902a 0xcac21347838dde 0x924235875c8f23 0x1f2617a89868f8b) (w 0x1d7a2a6c3ad0a99 0x1fbe3e280350492 0x1e4624d84390f21 0xccc51b851705d9)) (q (w 0x10e41e0832b0f22 0x96a199c49b0b3a 0x231c501425b8496 0x7e43ad87631053) (w 0x210612d82490f8a 0x1d42426c8e70eb5 0x56a121c2490486 0x19cc27f86250502))) (q (q (w 0xbdc179855b07c2 0x244c44c840107f6 0x1d5c1cd85a10d82 0x117c2d586fd0eb6) (w 0x131c12d822f0dce 0x924420847308de 0x90e12187c5006a 0x210412186cb13f9)) (q (w 0x1f1412d824907ea 0x10e424d89ee8487 0xba44d48a8c84b7 0x10e4006800f0012) (w 0x16aa339c46f0c4b 0xccc33947c588de 0x90e3f7824308be 0x19ce40980351005)))) (q (q (q (w 0x290a3f7c577084d 0x157c3a148418936 0x12740a18a108e87 0x215621c8a8c90a7) (w 0x215e22f89a905d2 0x3424d892f06d1 0x117c4d48857143e 0x15a447548578872)) (q (w 0x215e237885690d3 0x36a435c00f0012 0x28452a486f800a 0x11ac3bd87950e4a) (w 0x222e02489ba910f 0x183c07480190801 0x223634a88990d36 0x36606c80d105d1))) (q (q (w 0xb0c06b81890f1d 0x3a4018897a8313 0x24a161c39f01c6 0xa2c3e848a18292) (w 0x6417247d18b62 0x3a420083fb0062 0x15ec21348ab81c6 0xbb421348b38ade)) (q (w 0x175434e48b585d6 0x1e5c01a8794918f 0x237e2eb87ac91b3 0x1b32475c5d10f59) (w 0x21ec44f46cd840e 0x182430388b910b6 0x1243be487b811a 0x1a1629086848efb)))))) (q (q (q (q (q (w 0xd2e1ce831b0695 0x1b421cec3e307f5 0x56445c88511176 0x19ee33d8a129177) (w 0x27d2478c1431221 0x12442348f5886e 0x23f62bb866291f3 0x226445c88c310f1)) (q (w 0xe0419082e49203 0xc8617a8353069e 0xe061ef867b10b1 0x212c33dc2851441) (w 0x1e2a487c03507be 0x212a498c84904a6 0x253e02489458bba 0x1cca39ac3370e69))) (q (q (w 0x6ce0cd81b30376 0x1dba4bbc5831129 0xc1c3ba49319262 0x267e32180e6931f) (w 0xdaa4c7c98f1475 0x45407344e789ce 0x1efa08ac05102de 0x26be09b89ad84aa)) (q (w 0x11b438a812f1359 0x20624d7c9af104e 0x93447987a510ca 0x9f411286470c1a) (w 0x26bc0aa82550f7e 0x253c2368826935f 0x1c544d688f31032 0xfa447a49ad935e)))) (q (q (q (w 0x33c06a869c91eb 0x1dbc4d68848935f 0x29fa498c8091262 0x36a4d6c8a7017a) (w 0x26bc04d859d007a 0x2a84217879106c6 0x11a422e89a912ca 0x1dba4dbc43507d2)) (q (w 0x273e1c784c302f6 0x126c24b846912c9 0x1dbc0b0869c93b3 0x1a244b249cf939e) (w 0x1764425846308ea 0xc1c01389b7104e 0x26de404893114d6 0xa143d2838f0cad))) (q (q (w 0x19a44258a3712a2 0x11b42358715015a 0x2776203878b13b2 0x15a44b286691489) (w 0x24dc231847508f2 0x277441385d91096 0x27be01383e9080e 0xdc62ec83711095)) (q (w 0x5944ee88270246 0x9c2cf89ef0372 0x26dc49888090456 0x25fe4bf88a68373) (w 0x10b422983ab0619 0x27762cc83e912a2 0x15f422a87350619 0x273c2cc89dd013e))))) (q (q (q (q (w 0xac2c683e9071e 0xec4213445589aa 0x151a4e7c59909ee 0x103c26b83a70762) (w 0x20241f4858d0372 0x212c43f816493df 0x48c2ec81b306e2 0x135c01589310b3e)) (q (w 0x16340dc83e9081e 0x57c3b7487f9012 0x1c544d68a118f16 0x21fa50dc15508da) (w 0x273c4f784270ad2 0x1e9450d882709aa 0xac4d7873101b2 0xfa40dc858d081e))) (q (q (w 0x176441344d59012 0x3643d28a1b10ff 0xac4d787311262 0x16340dc83e9081e) (w 0xeb42e149cf9012 0x212c231830d09aa 0xfa420784d7139e 0x1356404858d0372)) (q (w 0x16fc2a883a510d1 0x118c148830d03d6 0x6cc1b8884b02ca 0x16342cf81230bb2) (w 0x24c401589dd09ae 0x6e41f4840f09aa 0x28420d9c8090b1a 0x168436485f914ca)))) (q (q (q (w 0x1c54425859d0f4a 0x2764236846b0112 0x115426a81b3104e 0x20242c683e9081e) (w 0x6ce49889b70372 0x6ca0dcc1ff0edd 0x260a1b8c809080a 0xe3c54d84058a42)) (q (w 0x101441344558b1a 0x202449881b30866 0x25940c7841e880b 0x1efc23288850402) (w 0x4dc38a87310df2 0x47c0988129026a 0x48c1db8a6689ab 0xdc07345c3895e))) (q (q (w 0x229c0b8486980a2 0x1434358863110d2 0xc6427784eb039e 0x170c240897d0862) (w 0x17e4352869709aa 0x1b2435f86c70c1e 0x57c0ae878b0b42 0x1dbc1f4859f02aa)) (q (w 0x15ac25e8a9b1072 0xdc422a840509b2 0x6cc21988270b1a 0x26dc3fb88091262) (w 0x5c423a898282e3 0x24c40d98433104e 0x5843b741719012 0x3444b34371935e))))))) (q (q (q (q (q (q (w 0x1cc409489a0880b 0x26dc3fb850506e2 0x6cc21988271262 0xdc60b880b31012) (w 0x27c2be85b11305 0x5ec27e869d033e 0x16341f4816102ba 0x202421988271262)) (q (w 0x6cc0b88423084a 0x1dbc1b888390986 0x166419b88fe813f 0x11a422e800882c3) (w 0x11a422e896482e3 0x67e09889a082f7 0x26fa0d9c4bf12f1 0x209a1b8c02b0816))) (q (q (w 0x102e22e84631306 0x6ce41c81a50365 0x2c222ac83302aa 0xe9c1d88369030e) (w 0x26a427d845512e2 0xfa41b883010816 0x13f21b8c02b05e2 0x12fc2f8883902d6)) (q (w 0x21442688559097a 0x168436486c10ca6 0x109421187a50e62 0x102e17880d9135e) (w 0x209c39881291349 0x4fc05182588847 0x6e404780950222 0x1be418c834f009e)))) (q (q (q (w 0x44c04a40a39322 0x61c27e408f811e 0x28c21881ff011e 0x1664211804d0d3a) (w 0x12f425f86f91072 0x214433884d11322 0x1b2436086c70c1e 0x167c0aa822f0b42)) (q (w 0x209c01582f107d2 0x167c1248122809b 0x1e3c12482c8811f 0x13404787a48147) (w 0x209c1ca838b0816 0x10cc3fb8777062a 0x20cc0aa8371086a 0x5e4051404d8056))) (q (q (w 0x66c0ce89ad0f4a 0x2743c581690e2a 0xce434e80ab014a 0xfa40aa8599085a) (w 0x1cc402684090056 0xbc441981550366 0x2024498809f0ede 0x2ae0d988328147)) (q (w 0x25b418a838b14cd 0x209c09182f10156 0x25b44a889e9093a 0x167c0aa80a30156) (w 0x134204802b05e2 0x2024498809f0ede 0x140425f86a28147 0x217431685f102e6))))) (q (q (q (q (w 0xac432081a90c6e 0x229c1038169055a 0x2ae0aa821b11a6 0xbc055822b0f15) (w 0x26c3d287310d3a 0x28c05980d9135e 0x210c178802b009a 0x27c41989311012)) (q (w 0x114c4b2402f8ede 0x25c41b083c3079a 0x1ddc0d284350662 0x209c09a8906809b) (w 0x152a051c36107aa 0x276a055c19b1196 0x2ac0b480d98b22 0x1a74051833106b2))) (q (q (w 0x8402f805b0df2 0x28e02683e9009e 0x209c4b284631305 0xdac485832b079a) (w 0x1dbc01780a306ce 0x28e4048931013e 0x52437c8057120d 0x24540bd40ab823e)) (q (w 0x17643df88270156 0x13405187f70bb6 0x2024498809f005e 0x2ae45380b88147) (w 0x17e40aa82490f4a 0xbc02685a10d92 0x2024498809f0ede 0x212c23588270246)))) (q (q (q (w 0x2024498859f0146 0x4463d487be8147 0x28c219808f104d 0x23e40489310ede) (w 0x23c3d280ab0245 0x209c2d086c90bf2 0x167c0aa80a30866 0x27c3b7802f009a)) (q (w 0x21fa017c8091262 0x1dba026c71508da 0xfb406c408f8492 0x212c142804c813f) (w 0x5c4413404d8092 0x12442582690bb2 0x283441340a383fa 0x28c0b481bb0bb2))) (q (q (w 0x212c3bb81a503fa 0x13410f40a38092 0xa1411e404d8bf2 0x265c1f38a128157) (w 0x39414f8055068a 0x183453a82370396 0x87c320864710ba 0x1f8c3fb85050156)) (q (w 0x81c06280491096 0x2ac0c784c08157 0x13434685d9104e 0x28c024884b02aa) (w 0x93c3c5897f0f16 0xbc40c880902aa 0x1dbc498808f0f4a 0xbc40c80490222)))))) (q (q (q (q (q (w 0x2ba454d402f9262 0x1c12026c5870d0a 0x176c424408f892e 0x2ae2c087d88147) (w 0x1cc206cc3311519 0x156c36941138942 0x154c3a541718aaa 0x297a0b8c1710cf6)) (q (w 0x15fc59e417b887a 0xdcc1bc847e830f 0x26a41958008833b 0x2a04494841a8353) (w 0x246a0d9c0c510b6 0x17443c541b988ba 0x9662e88772843f 0x10b214fc46b0f01))) (q (q (w 0x11d44ba84a10352 0xa3a156c0d707d2 0x2bd4579428f87a6 0xb2600280ac8563) (w 0x1d4218ac669137d 0x245457142b18562 0xdc621d8a5e8673 0xa7c158877f0f12)) (q (w 0xa7e158877f0f12 0x2b8c37f88410c79 0x1dca158c11f08e6 0x257210fc29f043e) (w 0x9543a8438b856a 0x23ba10fc21f0813 0x275a205c43b0b2a 0x22220dc3610722)))) (q (q (q (w 0x6e2044c59d01ae 0x7bc2a141b988d2 0xa2416e44238a8e 0x10962c1859a8513) (w 0x1e1a211c4230aa1 0xf344fd44098812 0x7bc4a681ea885b 0xa4c180891a83d7)) (q (w 0x7be1f4816101b2 0x7bc0d686890371 0x5840dc41ef8866 0xfa421981ef0826) (w 0x7be2cc87348373 0x1dfa22ac5d30f15 0x10c20dcc4550372 0x17a2268c0d70b3a))) (q (q (w 0xce226ac05500a2 0x11543bf84b50972 0x1343a844b58efa 0x104e20987c30a42) (w 0xa1a25cc4550efd 0x102412c44b5896a 0x1e1c204c29f04b3 0x109a277c78b096a)) (q (w 0x13ee2ca843707d2 0x1e1a01cc03913d5 0x16cc14f82cf859e 0x7f425b8ac48a1b) (w 0x1d440dc850d0ee6 0x6b43c5877d0662 0x6b62d9829f0f0e 0x7ac0dcc4ef0aa1))))) (q (q (q (q (w 0xc12277c1ad0a42 0xa7c3c381ad1472 0xc1627787730b66 0x6b42908afb0ea1) (w 0x155622f877e8a1b 0x16cc14f85df0f0d 0x24bc06780108ab3 0xda41d8842f0296)) (q (w 0x10e41ea81a91236 0x11cc2a3833908de 0x15541ea80118872 0x7fc28684ef0efe) (w 0x1df40d685210ea2 0x13bc3b98559060a 0x1dfc3c88ae2835b 0x15dc2b5877d0ab2))) (q (q (w 0x1dcc2908587076a 0x1554008430583d6 0x1e1c25a877d0efe 0x7fc2ef85b3053e) (w 0x7ac3b9830515f6 0x16cc14f87870a42 0x1c62008c5210372 0x6b41e588f11346)) (q (w 0x90c3b884390562 0x16cc14f87870efa 0xa7c2e98786835b 0x6b454541b98b66) (w 0x1dfc2aa81a9035b 0xa7c3c3877d0372 0x1dfa0dcc78b0b66 0x16cc14f8787035a)))) (q (q (q (w 0x6b423589d6835b 0x10e41ea81b90022 0x463c5877d0efe 0x1e1a0a2c2010289) (w 0x442d9829f08aa 0x16c19781dc8023 0x1e242e68258835b 0x11ac54940118022)) (q (w 0x7762cf84088373 0x7760ee8ac50f0d 0x28d212cc00b0591 0x17e43a242b1826a) (w 0xb2634a88990d36 0x9601283950625 0x17a2182c84d01c9 0x1db205ac0b50176))) (q (q (w 0xaa436640bb84a6 0x1e8c479884b102e 0x248413e876d049a 0x11b438980bb0f12) (w 0xc4e2ab86a28177 0x1dba19cc5cd1011 0x173434e43958ba2 0x17442e787b0876b)) (q (w 0x115601a875e8813 0xc3426c44b58eba 0x14361ef867a89df 0x2052277c58d09dd) (w 0x9622aac805006a 0x15661f5840f08ca 0x2b022c8c4690b55 0x21020dac329036a)))))))) (q (q (q (q (q (q (q (w 0x183c43243298292 0x2b0411b459b8d92 0x11a435d45c3846a 0x15fc03445f188ba) (w 0x18b62bf889480d3 0xe22318c46b0c69 0x175c4a741b18362 0x22624e80888713)) (q (w 0x1f4231ac59309ed 0x110c1ff42bd857a 0x36621c80d887ff 0x6d231ec50713f1) (w 0x15c411441b58076 0x136290804c8453 0x20da08ac0c10229 0x20c2334c7f50a0a))) (q (q (w 0x1e72342c8370a02 0x1e7a358c7930a0a 0x3ae288850f01d6 0x284c42783a10369) (w 0x144606283df0d0e 0x208411b82350bca 0x1b4e06283df040e 0x93c37fc95b0221)) (q (w 0x1b4c3d24719806a 0xd454946d38f16 0x171c2888a808e6b 0x229c46986411172) (w 0x17343d14511818a 0xd439a85110ea3 0x9244ad477d89ca 0x28e0518abc8eff)))) (q (q (q (w 0x167c36980351096 0x1b4e38c84e50682 0x56c00088210b85 0x31457e82070356) (w 0xd439a877d0ea2 0x1aa431486ab0c46 0xd0451f84c70a12 0x1dfc369871909ca)) (q (w 0x1db4000c0350da6 0x1dba284c5cd006a 0x24ca000c5090002 0x173441c4509818a) (w 0xd412487bc8c47 0xd43b687a90d53 0x81c27482368d57 0x93c3c480c51426))) (q (q (w 0x19e4329885b12b6 0x1db41ef88710d06 0x1e8c51f8001106e 0xd442580350d56) (w 0x42c0b682b889d3 0x24ac22c8a75046e 0x81c57e82831042 0x1efc062824f0f16)) (q (w 0x176c3d288391086 0x1dbc274800107be 0x1ea2000c4e90b9a 0x43b78abd006a) (w 0x692000c4e90b9a 0x401a86850b9a 0x66c2a1410b947e 0x197c11a44e98a5e))))) (q (q (q (q (w 0x3141038afd1042 0x1a1646688f68bb7 0x118438a81710171 0x154428d884b01ee) (w 0x154449e839703fa 0x42c1ea803503fa 0x2e601a876f0222 0x19e42e084c90d69)) (q (w 0xfec22c8511040e 0x1e8c062824f0f12 0x1754418876d0d52 0xd405c85cd12b6) (w 0x41a08a3f07be 0xc2a000c10b09ca 0x16205cc6b70a0a 0x130c2c78aaf02be))) (q (q (w 0x212c05187a480b3 0xd43bf40a3806a 0x167c01a80a30ea2 0x220c0fe85da8147) (w 0x28ac2e687a912b6 0x42e05180350956 0x4440fe81470bb5 0x81c4878715006a)) (q (w 0x16414380a30216 0x14000803507ea 0x1dbc01a8a8700b3 0x17343bb405980b2) (w 0xd402c80a38f8e 0x28fa02cc001147e 0x28e00080350146 0x1a343d2860f0391)))) (q (q (q (w 0x1443b78419088e 0x10442e687f7063e 0x406184c307be 0x1572061c0a300b2) (w 0xa742da85c302a2 0x31457e82071042 0x111c12787a50f16 0x1ea42e687bf0ede)) (q (w 0x41ef80350822 0x130c263805909ca 0x176a061c0c30146 0x7f43c48a2b1106) (w 0x1e8c3d4895b049e 0x30c425876d088e 0x12ac02c80a30986 0x16600080350822))) (q (q (w 0x28e1c785cd0cd1 0x28fc01a800100b2 0x1660fe81f88003 0x7bc14983030c49) (w 0xd43fe40c381b2 0x1814163410b901a 0x446074805500a2 0x1eec3d680010f5d)) (q (w 0x98c130823482a3 0x148427089368393 0xe3448842618b0e 0xb1e024880e84c7) (w 0xea423a84630171 0x34c2908a670a92 0x1db205cc9fd03fa 0x127439743038092)))))) (q (q (q (q (q (w 0xc7e2668a55102e 0x23dc50683b109d1 0x22540d183ff0322 0x160c23483d50882) (w 0x154c4da86848347 0x10420e890b0982 0xf540d1831913e6 0x1b7c328868b0902)) (q (w 0x110444a84110ca6 0x28143fa441d8b06 0x110444a8837083a 0x213c40382a90b06) (w 0x19443458481018a 0xb2c4ad884704ae 0xc7e3c4831f045e 0x107624e81270e5d))) (q (q (w 0x2c7c09e8ae701b5 0x15942158a590f22 0x21641bf843b0b2a 0x2cc3e0864d1172) (w 0x107402385650856 0x212c21d8595045e 0x111e2388a9e86ff 0xfe61ef83f9113d)) (q (w 0x1ef219ec33d0e85 0xdfc3d144c984aa 0x93406e437f849a 0x194c43640dd800e) (w 0x23ec1c0868d059a 0xc6412687a31426 0x1ef4222858113aa 0x201c1ef88a904aa)))) (q (q (q (w 0x1406e42cd8b06 0x2c6a06ec817059a 0x22641fe84cb114e 0x13c07286091172) (w 0x205c1ef804501ba 0x201c2c08831107e 0x22a412a87bd0b06 0x22a412a87bd06fe)) (q (w 0xb36337864c81bb 0x22a42c188070f82 0x254c2648b1b1096 0x160c403858101ba) (w 0xdfe1ef890881bb 0x1ef206ec0dd0ed9 0x9343d18255083a 0x15942af843b0856))) (q (q (w 0x37606e876d1152 0x4f458f831f1095 0x140c39787130fea 0x1e8c022812705a2) (w 0x20fc12a824d0f7a 0x22a42cf88810eda 0x160c40385811062 0x1062022c0dd102e)) (q (w 0x2cb433c431f812e 0x1fd414e837f0ca2 0x160441885630abe 0x81c2c1880707be) (w 0x111a1bfc8171152 0x1cbc09e89f108c2 0x13241688713024e 0x9343d1837f088a))))) (q (q (q (q (w 0x37440b8045106e 0x1cba022c8a90eda 0x31405e88170e7a 0x15943b6824d0f46) (w 0x11c022c0450166 0x4f602b86f681bb 0x201a168c18f11b9 0x133442540bb8176)) (q (w 0x205c05d829d0ca2 0x1ef43c487a301ba 0x1db412a8253049a 0x37609787128177) (w 0x23da1bfc583008d 0x94414f43fd8762 0x1386467890a888f 0x13a605d8001108d))) (q (q (w 0x13a441285d3108d 0x1db459584e99096 0x13263b684e90992 0x1db42648253053d) (w 0xf8c519429f89d2 0x13a620083fb07c2 0x205a288c8c50801 0xe64297455f88e6)) (q (w 0x6445064399837e 0x18161d688f68bb7 0xe441cb85db1215 0xcf62b2833c8bb7) (w 0xc82312c05d13a5 0x8446e43218696 0x27fa1a5c5770eea 0x87c16746698b1a)))) (q (q (q (w 0x1dcc1218286859f 0x12e410f8787059e 0x1e2a143c21f0f0e 0x6fc03941dd83ba) (w 0x6fe3f7898a80e7 0x27ea008c0110f15 0x30457b42cf87a2 0x2264354c4e90973)) (q (w 0x168436486c10c1e 0x2b8c237839b0826 0xa1c3b881dd0f0a 0x1e1c3bd80110ef2) (w 0x1e1c3c58a93043e 0x1e1c3c581b9043e 0x16fa008c1dd043e 0x117c40941b9852a))) (q (q (w 0x266c29082cf0a5a 0x11ac3fc41dd8516 0x203c0d787e8843f 0x77440685010a0e) (w 0x1d7c145899b129a 0x216445c86c10b42 0x6be121879704e6 0x14042a7853b101d)) (q (w 0x21b4060897a83bb 0x244c329889902b2 0x7742d086c90d82 0x24da0eec39b1022) (w 0xf140ee880d095a 0x1fe422f846f0ce6 0xb7415082430f2e 0x11ac3af81af03fa))))))) (q (q (q (q (q (q (w 0x44127875e835f 0x1ebc4058817035e 0x20642ea85d30b9a 0x47c1c58818835f) (w 0x1e5c0d781430e4e 0x202a0d7c21f0486 0x420d7c1af1356 0xf5456141dd849e)) (q (w 0x205c2e68818843f 0x196c110424f835e 0x2062143c20704fa 0x93e12787af0baa) (w 0x1bda14ac2910021 0x10e40df42cf8402 0x20b20dfc5990662 0x1eca1c5c4a30942))) (q (q (w 0x1243f444138ba2 0x205c14f88068a5b 0x1aae12880108cb7 0xcc42b1824b0301) (w 0x111412a88b7036e 0x43458641b78b2a 0x197411b84171522 0x21640628a750506)) (q (w 0x183c32983df040e 0x19e442d86830bf2 0x173c181410d90e2 0x1d7c12a876f0cbb) (w 0x245c3b646b784aa 0x95435b817b0da7 0xb0429287328d6f 0x29ba38cc2d5110a)))) (q (q (q (w 0x1d6a399ca630c86 0x1ade35b873584aa 0x1cf63ae88f30ebd 0x242a3a8c3970845) (w 0xf5446789f30082 0x1dc612a876e8083 0x2a0c20a839109e9 0xfcc33c89f110b6)) (q (w 0x10561ef845907f6 0x96c0db87511505 0x13d658f845307aa 0x105623484150f29) (w 0x1e5444383ff11ed 0xe0c0278125149a 0x1c6c1f9854f06d2 0x2a0c4f883b10756))) (q (q (w 0x114c27a835b082a 0x2bb41ea8b1f0902 0x1dc410d82cb0f32 0xd6e35586b70496) (w 0xffc34283b10b55 0x1094235804106c2 0x2c7c22283d508a6 0x49408782708707)) (q (w 0x1bbc2b4856f0c3e 0xb5c4cd84b10ca2 0xad452a82d50402 0xec4392854f11ee) (w 0x120422c880313e2 0x2c7c22283d508a6 0x53c4eb410f818a 0x1a426d85a50082))))) (q (q (q (q (w 0x86c2cf8383021e 0x2c7c1ea844504aa 0x4b44cf8a6280d3 0x80422c86ef0e12) (w 0x2ec4858551009e 0x11a42388391072e 0x81c062806908de 0x11141ea8b1f0902)) (q (w 0x4b4505827080d3 0x1bc42b085670c36 0xb5c4cd88950c8e 0xa1453182d50402) (w 0x2ec38585510846 0xdcc2378471072e 0x29e2087c44507aa 0x13c32886f10c1a))) (q (q (w 0xda405e8a550402 0xec41d587270a9e 0x1a4087881313e2 0x11141ea8453040e) (w 0xe5c0d44069963e 0x6dc479841b0846 0x114c034825b0816 0x1d8422283d5163e)) (q (w 0x1aac35b825506b6 0x1522034c7350ee2 0x1bac531410f94e2 0x11520a7c0bd040e) (w 0x197439e41b782f6 0x1d343b7846b0ec2 0x1b320dbc17b036e 0x16a43b74271856a)))) (q (q (q (w 0x283437e851b0e96 0xb6c3698761028e 0x6dc3a982070eda 0x1a612580690e6a) (w 0x6de2a88ac70a91 0x1a6355825500d1 0x14d40b681c703a9 0x6620e3c2b3039a)) (q (w 0x8dc11a81c90396 0x72619783608333 0x1db20e6c4350559 0x7561248243108a) (w 0xab612780010671 0x196a16ac4530975 0x236c54f42ad855a 0x240c04781a885af))) (q (q (w 0x3462ce843901a2 0xb6e3fa85cd0fed 0x1484197c1eb0aa1 0x6be02481ae8673) (w 0xd6e3b085d30edd 0xdda1c1c24903aa 0x12440543f3803e 0x7362ce81cc87ff)) (q (w 0x286220ac0491019 0x17443c644258b02 0x10f421b842488ab 0x13d613a89928963) (w 0x1ef2025c04b0861 0x2ec41245358b9e 0x159e58087b08ac3 0x202230fc3950ea9)))))) (q (q (q (q (q (w 0xd4385465d8ba2 0x17442b046b78e12 0x13861ea84e08da7 0x11563a9825508a9) (w 0x1bae3d2824d0edd 0x1baa38dc2550ea5 0x224c46c80bb08aa 0x2ea393c7410b26)) (q (w 0x1c9c023857f08aa 0x2ea22ac7410dd6 0x12d4375c755072a 0x92c3a085931126) (w 0x297c3754727849a 0x92c3a087270876 0x174405d46eb849a 0x115637584548e4f))) (q (q (w 0x1bae22a871b138d 0x232422a4735849a 0x1bac12587350eaa 0x14b629687f488ab) (w 0x1bae29d83370161 0xa7c086c5dd0219 0x94c0084735806a 0x9544fb87be8ea3)) (q (w 0x4401a829f08aa 0x22523b9c2531032 0x1dcc3b747798b0a 0x1dee2b188948ee7) (w 0x1cc423389a712c9 0x1f5c02b80bd0df2 0x9f438a847b0fc2 0x191c4628a028efb)))) (q (q (q (w 0x20cc3ac877d10b2 0x4dc425857f1432 0x1efc3b983f50bba 0x11543fb876f04aa) (w 0x216428886468efb 0x18b402287bf04fe 0x10ec02382550eb2 0x1dbc3be88270816)) (q (w 0x1dbc3a8877308aa 0x1efc2bf8944808b 0x11421e8255112a 0x257c39845118ee6) (w 0x191c4a381330c1a 0x17c42c869d0df2 0xda413f804f00b6 0x2a843df884b0a2e))) (q (q (w 0x209c149825509b6 0x115412980110a22 0x1dcc0228331087a 0x136c3bd803e89b7) (w 0x11421e8455045e 0xd0403440458ee6 0x6f60de852e89b7 0x29e10880a70459)) (q (w 0x209a108c4371129 0x224c40c83898712 0x114404859311e6 0x1744022c7710f7e) (w 0x1dc62eb80448a23 0x13a23b9c5cf0089 0x17443d8477d9132 0x1de63bc80108eff))))) (q (q (q (q (w 0x1d7220ac4151061 0xdaa3c0c75b05ea 0x20c28b436b879e 0xf2c1e089628107) (w 0xcd449d83668797 0xf3e00482ec866b 0x1e163d680350f5d 0x4412985110ea9)) (q (w 0x1ec421d87ae8f0f 0x1d7c21d87608f13 0x94c3c385610092 0x15823bcc7790022) (w 0x9443bc47878092 0x1aac29c47798022 0x1e7600683ce8f17 0x1de402285d70f15))) (q (q (w 0x121624280448ef3 0x1e2e32d843d0fe9 0x1e2e3c584430fe9 0x16cc29684451015) (w 0x2724331452d8092 0x1a42eb87aa8cc7 0x10ec21e87eb008a 0x1ea62eb87ae8f3f)) (q (w 0x175c3e1c0690f5d 0x124022879f0a5a 0x1e7e12a875e8a5b 0x1ea63d487d18092) (w 0x13c40b947d98092 0xa1c48081c50c12 0x7161178071025e 0x3040e284730d6d)))) (q (q (q (w 0xaa43e088af12aa 0x12d417a82550f12 0x1f6440584410ff2 0x2034296820709ca) (w 0x13c622a87790092 0x202c2208a030ff1 0x2264024880d0a5a 0x124278864d0f52)) (q (w 0xd0421244f1808a 0x13c428a84f10a5a 0x13c610c871c884b 0x237a258c4b10849) (w 0x1fec024873d04aa 0x145621284370876 0x26c235bc2550eb9 0xa3c1398a470cd6))) (q (q (w 0x239c2fc820110b2 0x280c38b8a150d06 0x23543b180fd05ea 0x24d4218466b8262) (w 0x14ec47e838b08b6 0x119c41688e10dd6 0x164c387872b08f6 0x10dc21d8455045e)) (q (w 0xe2e12a84b1084a 0x239c37181350fc1 0x119c23d85ab134e 0xe2c17a87170dfa) (w 0x15fc22a866b0432 0x109421b843b0a5a 0x9543bc85150962 0x109421d82550ec2))))))))) (q (q (q (q (q (q (q (q (w 0x1bcc0998a408717 0x11ec514445b934e 0x22ba22dc46708b6 0x193405b80c1038a) (w 0x1c34097890110c6 0xaa4093872908b6 0x71610384e50f62 0x5541f7804b0325)) (q (w 0xa3c11189cd12c6 0x1ba42fc89a703fe 0x13c02b86830bae 0x285c50a84010166) (w 0x95c17a81c5040e 0x14541c5821b045e 0x1de429684250876 0x198a025c59308aa))) (q (q (w 0x27344b188e10a76 0x116e21b843b0b26 0x8dc328860d0561 0x269c059816b0dd2) (w 0x11ec4b1845b0dd6 0x14b4103870308ce 0x12c3bc8455084a 0xbd40e285d709e2)) (q (w 0x1454212843b0a5a 0x12e3bc84550716 0xe2c02582c51035 0x12e25884250876) (w 0x15407486430da1 0xac618988be838b 0x183407242c582b2 0x2ab438643138ca2)))) (q (q (q (w 0x12e02580448717 0x98a182c92d0609 0x12c31644258286 0x12c482865a8097) (w 0x95445b818088b7 0x12c62c98455045e 0xcd600283170669 0x604278c18b09f9)) (q (w 0xa8c44a8583066a 0x6062c98455045e 0x12c32d845b0efd 0x109c25080da8a2b) (w 0x240228515089e 0x12c40c089d5000e 0x8bc31a89d70752 0x160c19a856508aa))) (q (q (w 0x6062c982a3112a 0x196c19ac4090089 0xcc3dc444f8096 0x183c43680e50396) (w 0xa0c13c868d0ca6 0xf7c1c08419124e 0x202c40f87fb018a 0xb2c22d44b1840e)) (q (w 0x116c03487ac88b7 0x196c2588341021a 0x1de418c83310096 0x1f0a22dc4e508aa) (w 0x12c422d85158bba 0x60418c83310cb6 0x1de427288950b06 0x6061a0804b08aa))))) (q (q (q (q (w 0x60222dc5151015 0x62c39c41818ef6 0x158c2c1844f127e 0x8bc12b8181112a) (w 0x1a43bc821b08aa 0x17c1b541818682 0x12c28880ba84af 0x217404b81b286d7)) (q (w 0x81c1c088590c82 0x194c42d831e812f 0xfec22c86830cf2 0x1eb43d783df018a) (w 0x164c44a856306d6 0x1de40c08455040e 0x13c401f41b392ee 0x25dc4ea88950ac6))) (q (q (w 0xcc415182930106 0x115411785930366 0x1d7a01fc4db0302 0x22220c0c75d0702) (w 0x16d436641b380d2 0x12f411a864d0c72 0xc641d084fd036a 0x164c2728419082e)) (q (w 0x12c01f878b040e 0x3140b587790682 0x9e43dc41b588aa 0x72c111885902ae) (w 0x1a3432985f914ea 0x1e2c10384e5036a 0x1de41a0804b007e 0x1dcc258429388aa)))) (q (q (q (w 0x10f4221844509ca 0xd04025803f0f16 0x1a1a151c4550ef2 0xec0da829301d6) (w 0x86c22a822f0546 0x111422d403b8ef2 0x12c01f878b087a 0x12143fd40eb8682)) (q (w 0x8dc34f864d0bca 0x81c07580c50076 0x110c22284550ef2 0x17440d9403b807e) (w 0xec07583df008a 0x12c01f878b0b3e 0x1dcc3fd403b8682 0xfc3c58443088a))) (q (q (w 0x1ec20d9c3410096 0x130c04b827f04aa 0x6cc08687611036 0x1e2c22284550b26) (w 0x1de41a0804b007e 0x1eaa01dc0eb0076 0x17740d8805700d2 0x184c2fe82670b72)) (q (w 0x30400a80030bc6 0x41c08080bd016e 0x186c36a80e901c6 0xa1432385f90c1a) (w 0x81c117807114c6 0x4c43bc803b08aa 0x12bc2418044807f 0x1541a382f31162)))))) (q (q (q (q (q (w 0x1a5c07480e30802 0x8bc038860d118a 0x20fc01d87f508aa 0x12c2fb40978096) (w 0x25c32388790f7a 0x81c098803f100e 0x25e3bc804b08aa 0x23c13183291005)) (q (w 0x1fe439286ef0876 0x2392047c7ad0ff6 0x3c40cb826502e6 0x184431581b1020a) (w 0x192445885e70bfe 0xbc43a5851b1402 0x19ec200855307c2 0x30408f812f011e))) (q (q (w 0x3a405980bd016e 0x164c272873301ca 0xa1401d822f00e2 0x186c306864110ba) (w 0x15845318647118a 0x1de4103804b012e 0x265c472408f88aa 0x1844078819704ca)) (q (w 0x30406f88b10202 0xa141178071017a 0x191c30d864110ba 0x265a06fc20714c6) (w 0x8dc43680330396 0xf841f1801901be 0x1c4272867b0802 0x2314320885d045e)))) (q (q (q (w 0x1de41038a630c8e 0x14443d640df88aa 0x23c06f875d04aa 0x23e02580970ac2) (w 0x10dc405409792ee 0x25e04780970882 0x25c025803f102d 0xfe04785830422)) (q (w 0x95402587710f79 0x1dcc025808f8eda 0xca41ee8304812f 0x126c19b899d02c2) (w 0xec23084710b56 0x9543b086fd0876 0x37c1bd87fa81bf 0x584238880281d7))) (q (q (w 0x118423680470aca 0x25dc38441058876 0x37c075843b020a 0x3ae288870281bf) (w 0x15940b085d11079 0x1584075843b112a 0x3ae02280df0096 0x3ac02583350ac1)) (q (w 0xfe01f809701be 0x144440b40978f3e 0xfc04b87af0096 0x25e2368702807f) (w 0x1cda06fcad914c5 0x23c2b040eb8242 0x4162e7808f8096 0x231407289490831))))) (q (q (q (q (w 0x18e42ae860f0d0e 0x224c40083df0c7e 0x81c2c9850f103e 0xfc3bc8455018a) (w 0xcec07780aa82e7 0x14ec012839900f2 0x153c2a880950126 0x1d743c181ff07b2)) (q (w 0xfc208803b0096 0x12e02785931126 0xabc15982830f71 0x191c53a823710b2) (w 0x47c025829d0ca2 0x139407280e300a2 0x1de422a80c5040e 0x16a40828173007e))) (q (q (w 0x1eb2025c045011e 0x12443be40798d6e 0x1e41ef884f0192 0x181c42e885b099a) (w 0x1de4449804b0c12 0x4140b98455018a 0x164c04780450b52 0x1b94204404b807e)) (q (w 0x114082804b00f3 0x1a4588404b811e 0x23c01d804b012b 0x133438e403b808a) (w 0x81c14e85c90ca2 0x224c35b804b91d6 0x23c022803b0b26 0x2ae22a8779007e)))) (q (q (q (w 0x2ac2e482550e2d 0x81c2c988930096 0x1143bc8455007e 0x1e201dc03b011e) (w 0xec04780450b9e 0x1cc424e88188077 0x225c10389e51652 0x12cc020403f90b2)) (q (w 0x16942b5846b091a 0x111401d857f14be 0x93401f87a4808b 0x2ec129801104fe) (w 0x2ec32e85d1008a 0x28243d6403f808a 0x120401f878d0f5e 0x12e023824d00d2))) (q (q (w 0xec445181911279 0x176c31940798756 0x10416a83610a2e 0xec023804b023e) (w 0x12e222807907aa 0x176c20d81a90081 0x2832020c3d505aa 0x23e0ec819b0a5e)) (q (w 0xf544eb88f71196 0x169c2018a548157 0x3f401f878d0f7e 0x95c027849d0296) (w 0x5a41c98ab303e6 0x77c0cd81a1141a 0x4412688cb03b2 0x1894020811f04a6))))))) (q (q (q (q (q (q (w 0x11402585810156 0xf54222803b00d2 0x1a140c8890a807f 0x1f7a020c3d50a9e) (w 0x1042a181d9007e 0xec03c804b0b02 0xfe02283d5088a 0x1304020808f0a85)) (q (w 0x27cc1d5846900b6 0x11401f88f30346 0x158201fc03b088a 0x12ac2e8804188d6) (w 0x1a401f87ab0fee 0x297c2e8841c808b 0x1e4c0088b290fd2 0x1eac3fb824d04a6))) (q (q (w 0xfc02287e700d2 0x1fa401a87268097 0x1143f3804b0876 0x1a401f87f70f56) (w 0xd404a80ba807f 0x11043f3843b0fd2 0x2ca43d540458fee 0x94c12a87930022)) (q (w 0x1e63f3804b849a 0xcf41b983c50c09 0x16540238a5f0e86 0xfc01d80790fd2) (w 0x1fa2022c4c7008a 0x1143f6804b0816 0x95458840458fce 0x11425580410fee)))) (q (q (q (w 0x114222890a808b 0x1e62ed80aa8097 0x111401d817b0816 0x20645948750811f) (w 0x1efc404808f012b 0x2592064c04504aa 0x228c22e846b0c0a 0xc04183844507aa)) (q (w 0x12e022804b0192 0x1cc4070885f13c9 0x4405989af040e 0x165412983f10856) (w 0x13c222803f012a 0x4cc02e805b0d3a 0x1efc025805f0df2 0x206204ac04504aa))) (q (q (w 0x32605980c502a6 0x9f406484f301c1 0x44103846d0e2a 0x4cc04a880904a6) (w 0x12c027805f0df2 0x11412a87bf007e 0xec03c404b87ee 0x1c9c0254079888a)) (q (w 0x153c0f38286812b 0x19cc23983ad0e16 0xf54237848d023e 0x23642b5845f163e) (w 0x15fc12685a50b2a 0x165446c82a9088a 0x15fc01a824d0b4a 0x114222803f012a))))) (q (q (q (q (w 0x29743c240958096 0x14243d740c98afe 0x93408f840b0f1a 0x2540648b1f00f2) (w 0x1142228255007e 0x17443c340798ea2 0x25612a87ad0956 0x1e404a808f0ff1)) (q (w 0x228a03cc04b008a 0x16e4027851b152e 0x17e430686d501c2 0x81c1428a630c8e) (w 0x1e3438187d512c6 0x117400885d10f5e 0x94c234811f08da 0x9542d48b1f07aa))) (q (q (w 0xdfc222824d0096 0x10401f804500f2 0x1f2a01fc4ab00f2 0x1d2020c6e311ce) (w 0x1e0417b86470bda 0x249c1fc829d02da 0xf7c26482790506 0x1d9c3ae84b50302)) (q (w 0xc7406282070682 0x16b431b40458ebe 0x194c35286b5038e 0x1a0c33c867f1162) (w 0x2304484815702b2 0x1d5c25f85030f02 0x1d7410383410ece 0x9b419089088097)))) (q (q (q (w 0x181c30588990d4a 0x1d628184bf0c12 0xd4c18d83bb05c9 0x22645014079869e) (w 0x30403c866d011f 0x1d9c03a80e50096 0x12fc10386a302b2 0x140c3ae83410f02)) (q (w 0x18bc0e384988097 0x4405b820710b2 0x1a9412582510e36 0x19fc329860f0bf2) (w 0x285c02886830cf2 0x1d743c08a151406 0x1dbc1a087670eae 0x1a401d87650a06))) (q (q (w 0x26c402040518262 0x88427d82730632 0x36c45c826d0946 0x1415086090c16) (w 0xc5443180e3000e 0x81c1a68a450166 0x94422381310ea6 0xfa421b86fd0496)) (q (w 0x1243af859508f2 0x1db42bf87610682 0xec3b28503098e 0x1b4442404180d2) (w 0x1c5c0aa82011362 0x12c10c82b111ce 0x94438d8011040e 0x1d94281876f0496)))))) (q (q (q (q (q (w 0x1d741a087810076 0x14437e829700d2 0x1063b687610082 0x4c408c89190021) (w 0x78c37e82d90522 0x119c22b868103c2 0x16ac1a6854308a6 0x15243a9838d0752)) (q (w 0x92c29081eb0aa2 0xec3b680410ec6 0x1d843b780690682 0x1063b787610b9e) (w 0x112421289150b55 0x19bc3268a550e2e 0x102c22f876305ea 0x11ac3ae84b50876))) (q (q (w 0xb2c020876f00d2 0x944008824b0ea6 0xf6447383528097 0x295438b88f1076e) (w 0xbd4337864d0cda 0x10ec20587630a06 0xec3b283f5008a 0x1d4c020876f00d2)) (q (w 0x11612880110496 0x117423485f30b55 0x14616587170892 0x51c23089150b21) (w 0x298c47186fd0ebe 0x193432888b90d16 0x1d74220805114aa 0x81c025876d008a)))) (q (q (q (w 0x92c12887530022 0x1dbc034803b0eca 0xfa43c840418082 0x56435140458b2a) (w 0x154072404b85fa 0x1d7c2e6830280a3 0x1d6020876b0ede 0x1dac3b78acb150d)) (q (w 0x24bc03040798082 0x126c195851706d2 0x1d421c80790652 0x225c532407587aa) (w 0x7bc0fc407992d2 0x2a4008409593fa 0x326020861e8153 0x1db2077c9150f89))) (q (q (w 0x1db2064c3710192 0x1d543af8049072a 0x1daa064c0c90082 0x2a6a07ec0c90406) (w 0x278c2c68521061a 0x141c0e889fd012a 0x1b8c05e81751302 0x51c0a484490dfa)) (q (w 0x1d43a980ef0eb6 0x17343b6824308be 0x1dac07e87550ede 0x1d9c35440758192) (w 0x1b0430788990736 0x1d6c04a85a10d92 0x11bc55482430ea6 0x1d7421c85d50eaa))))) (q (q (q (q (w 0x3243b580750866 0x1db4024875f0ede 0x1d6064876b108a 0x1040ed409586b6) (w 0x2543b580750ec2 0x1d611680108083 0x4204ac21b0159 0x161400840ad8456)) (q (w 0x3be2c580108193 0x4207ec58f0021 0x914008410590e6 0x54e14680108267) (w 0x5920acc15f0021 0xa64008415f8436 0x5a643b801082cb 0x2ba0b9c21b0ee9))) (q (q (w 0x58c00840af8436 0x27e04f801082c7 0x9620c0c21b0ab1 0x86c1a541918436) (w 0x460538010832f 0x1b42053c21b131d 0x14aa0cdc2fd1186 0x20520d0c019002e)) (q (w 0x15c53741a3849e 0x6d618982368367 0x16e40aa827300e9 0x7464a087a28397) (w 0x13c0ecc99f14c9 0x47c2e688a30e2a 0x5f445141db8976 0x484328860d02fb)))) (q (q (q (w 0x1cbc425871314aa 0xad403c41db83b6 0x76e0ed81d083bf 0x212439681df108d) (w 0x76e0ed87a10e22 0x1b3c42881cb09a5 0x10bc05981668397 0x123c22841df8242)) (q (w 0x8340b680ed115a 0x77c11a89230ab6 0x1c40e5851f0a3a 0xbc40ed88b30736) (w 0xfa40598743081e 0x10e40d483c10936 0x12fc23687111076 0x16a404d8a6b105e))) (q (q (w 0x1cb415a846b108e 0x1e84424842f019e 0x34422e800f008a 0x18240be40ed88d2) (w 0x2cc0d4843901da 0x1cb423687110242 0x3c022842f019e 0x2832076c46908ba)) (q (w 0x52c25d417d83fa 0x17c08281bd02fa 0x1d0c0ed88b31146 0xf0424d80b3019e) (w 0x10e423681a9008a 0x3c217809b14d6 0x11ac23480d108ba 0x442e6802e8137)))))))) (q (q (q (q (q (q (w 0x9743b684bb05b2 0x1d0c0ed83f50136 0xf0424d80b3019e 0x11b406881a9008a) (w 0x3c21780ed0872 0x46235846908ba 0x4441b86231069 0x10e40b0804508d6)) (q (w 0xfa4234845d001e 0xd8c49783f28023 0xf44514045881a 0xcac217801101b6) (w 0xfa43c8859d0872 0x11443a8376807b 0xb9c195874307d2 0xf540088439007a))) (q (q (w 0xb5c2f840118936 0x1174234837f0022 0x1004392401188d6 0x117c23781a8807b) (w 0x26e0648046808b 0xe442ba802900e9 0xa5449b84df04c2 0x2243d1402981fa)) (q (w 0x201c412872f102e 0x1c74044874e80eb 0x1e52044c2430f5a 0x2e2044c08908d6) (w 0x15c2688907066e 0x18c437984a3025a 0x1fac23c89b10e1a 0x1e644a681cd07d2)))) (q (q (q (w 0x202c3d887290ff6 0x1db203ac0750112 0x75441240898492 0x1d402487a30f7a) (w 0x2e601a829e80eb 0x1ef4044c0890f45 0x1d8412187528193 0x2adc4a68abe81a3)) (q (w 0x32406885f50486 0x2ac4109818881a3 0x107c01640db83ea 0x11bc12f86910622) (w 0x1e3c02181850316 0x9ac07a80af126e 0x69c07985b10426 0x35c08b811b0266))) (q (q (w 0xb63c280db093a 0x1e3c2fd810f11a1 0x97a021c5290f1a 0x10c2bd8431075e) (w 0x46c2ce80db005a 0x1e343c280d7093a 0x1c741fa80c90f62 0x1ed402687b2805b)) (q (w 0x141428380db11d2 0x5043748057120e 0x1e143d8802d023e 0x1c743c683f50192) (w 0x60a016c7550f56 0xcc42bd878f0c4a 0x10ac17683cb079e 0x10bc51b87050852))))) (q (q (q (q (w 0x35c016843905ce 0x1e143d8849d0b3a 0x324068871d0f1a 0xadc159807507ea) (w 0xb615081c30556 0x10e0d4860112c5 0x1d1203ac88b1091 0x57a057c8b91132)) (q (w 0x17ac4fa80270376 0x9e2b5856d15fe 0x1c2a064c79f0f5d 0x34613e827f0abe) (w 0x35e127879f1029 0x11fc066852109dd 0x36e330891c819b 0x208c41280690acd))) (q (q (w 0x36e1ea834101b6 0x2614076c9251049 0xb442b580db01e7 0x118c51d801f00c2) (w 0xf5c1e180cd07d6 0xd9c1b0838d07aa 0x174c01740db860e 0x1240ce833f0766)) (q (w 0x12ac06d83f50822 0x11d423180cc81eb 0x176424580fd8d12 0x3d607a824f0956) (w 0x3b4082c46b07fd 0xeb42a740ed81ea 0x2540af800f031a 0x136451d80210376)))) (q (q (q (w 0x16342b5856d15fe 0x11a422e83d5060e 0x7c030410f8982 0x12ec0cb81491476) (w 0xf5418389f3043e 0x8431d41618982 0x8626183b304de 0x43c01081610dfd)) (q (w 0x117423480f5020a 0x8606d80ed0982 0x17400f81971475 0x4449240ed860e) (w 0x8400880fd104a 0x1f4c423402181ea 0x41600888f301eb 0x412087c5cf005d))) (q (q (w 0x3f6010801101fa 0x152c0af818d1279 0xd64076819d075a 0x36c1838af9067e) (w 0x43c411410581fa 0x211c082832d0be2 0x12401080db07ea 0x41607e8021102a)) (q (w 0x211c0ce816115e1 0x4141d98a95067e 0x3f401080db060e 0xfc01386608043) (w 0x672013c3070682 0xd641d680270db2 0x8401d8af9067e 0x8618380db01fa)))))) (q (q (q (q (w 0x16c4a584c108fd 0x28ec35e80a70aee 0x8400281910302 0x6b2002c3070b1a) (w 0x1e740b982ed0786 0x722010c30707da 0x182013c00d0786 0xd8446e83d7031e)) (q (w 0x29417582ef06ce 0x119401380211476 0x86183800508ee 0x119401080ed09cd) (w 0xdda002c307000a 0x15dc3ce802702c6 0x2a423b8a3b08ca 0x861838005013e))) (q (q (w 0xddc1b083d50199 0x1404f82eb06ea 0x133a010c021060e 0x5a2013c027079a) (w 0x8204fc1630aee 0x1404f8307004e 0x117407980f48043 0x15ac2d2802108c6)) (q (w 0x2b446e40278b1a 0x841f58a3b004e 0x10fc0794005800a 0x1241274021800a) (w 0x8600284350042 0x205421f80751045 0x1401084350886 0x8603a8814800b)))) (q (q (q (w 0x2052013c2bf02c9 0xa1430140758092 0x174405c409f8262 0xf841798a06814b) (w 0xfec200801b02b6 0x29e36088991226 0xde472803710d9 0x1b2409086530331)) (q (w 0x16844bf89a309fe 0x12da054c207017a 0x1dbc0d281fd0662 0x13b40bd88490022) (w 0x96c2378964815b 0x47c07140cd88be 0x1684364860f019a 0x212439880bd015a))) (w 0x1552056c85302f6 0x6bc26d80db88d6 0x12cc21340ad815a 0x3b62df85690ae6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123703179010133),(1,1805979735667294212),(2,15369674953),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,123709488275657),(14,7674638256168252850309),(16,136353804124257),(18,116561655931021),(19,9335115465172194926644),(20,9335083942172886859828),(22,4686031507602916499503),(23,11073994836),(26,16979255381),(27,1396149973036736519),(28,886458763716739102561779728391),(29,2040039),(30,1531340432142270494),(31,136904298537032),(32,168),(33,539807147055703786364347678784),(34,1139534415212912839),(35,136905574064343),(36,2072663),(37,31435797993682744155455493),(38,76473081517828225705246889),(40,153936527015941),(44,8412616123651780976745),(50,108206535493734690244567078),(52,16711688264),(54,76471494859125663271723153),(55,7563957791726800871560),(56,1491011),(57,130302598029444),(58,139104865665144),(59,136351657033781),(60,4611965271844411662365),(61,4422080338314117699579800034803847),(65,8302016736648811298949),(67,3468379732013882802198),(68,138551418126390),(69,122112871452837652644347933),(70,153935990202390),(71,229254953082953),(74,702643465285042229),(75,1013427027032145948),(77,136904298913844),(79,4612122915423690072093),(80,170976205783048),(81,1135033563357323369),(82,69824827531329),(83,7646730894091290038625559879524396),(84,307045703659995803883252654111),(85,623991301447188226015902662857),(86,9335065921727063113783),(87,229253879136309),(88,130857387475110),(90,1787965338030366724),(92,8322211925),(93,138555177050236),(97,1040457423105220809),(99,4685864846376405737503),(100,136903559659584),(101,212945636025492529259076435972),(102,9335065929424181657726),(104,8301998650772918083637),(105,1035953272043544681),(107,14362878038),(108,1040455223410761924),(109,1139547060267827320),(110,1134992876326363169),(111,4611924736697375571976),(117,2213857015963790319638),(118,5132053815797969247824826254983329),(119,16980549684),(121,16913268857),(122,138555109933176),(123,1076487319165960318),(129,47193313712720086357773816917282406412),(133,1139536064413335652),(134,4612122915425703354421),(136,15090697700326681010208),(137,1004423127856300062),(138,3800358072196891148295),(145,16644571233),(147,35737819324447),(149,139103321096220),(153,12282306612),(158,1134986279256662025),(162,869299194304897169),(166,2576128490155799620174094440783916),(167,4611933745546099154973),(168,9150598488138068787264),(169,139100906020916),(172,125905424130100),(179,20871118870),(184,563009332753899549),(186,1261048029784490001),(189,139104932782281),(191,6715182344217786064949),(195,139104663568484),(205,12545173134338767101957),(207,544992736026271766),(208,12545173125540526235653),(209,16644751446),(210,1035953267077488745),(211,12483674284),(212,981902929958609095),(215,139102583791737),(216,1207024624592855044),(217,153936527073297),(218,247725469846388744),(219,1062975969386954926),(220,76473782561670215486791873),(223,8781690634309627207881),(226,3726571094802541314053),(227,8620910540316525224013882622099503),(232,138550679904310),(233,13208337187768711503919),(234,123708011634809),(235,15839125671),(236,37780961243513644143263752),(238,12953395252),(244,1139523968308584512),(245,139103590424753),(247,127008962699471),(248,7674633752569565028488),(251,9335115477815639122096),(260,1116958684795887703),(266,75566940623001156706558099),(268,572010482681421855),(270,18135842874291025558609932),(275,423386198426517526),(276,9335183031810787975294),(280,1022571721747150195295640870967),(284,9335088452920212553830),(285,1396146124611698710),(286,123709353345052),(288,8486529217774857560160),(289,139103321989303),(291,113812943798447),(295,14362288214),(301,1013428127551529120),(304,1139536612960993444),(305,8302007728900068868255),(307,1270082716897075218),(308,127007486189744),(310,3481929),(311,1108012517094449353),(312,4685864840878847598623),(323,19647332212729983858376733),(324,7121298993149788815517),(327,139101979672721),(330,139101174472756),(334,28790415445),(338,15975344274331910160431),(339,139103590703292),(342,1135030815518523513),(344,31435797935126603150802980),(348,311992928795602618697247981598),(349,9224241334949502181530),(350,9334921798841399500947),(353,102769025321361848742297632),(354,31435797935126603150802949),(355,139103657705574),(356,194069507047477),(358,20871553092),(359,1135013220848730128),(362,1013430327178821792),(365,138551887863880),(367,15839387824),(368,30225949719762040749342724),(369,71938724074897649618436255),(370,32039670540121858879045636),(372,108311694327940),(380,1099004218328096973),(383,8523395679381877997718),(389,981897982156275784),(391,4464580474287509905446),(395,1026937276964839556),(401,136352394838070),(402,124825465155388385798840342),(403,12027664488512367419398),(404,8302007728900203356305),(407,1139540463466447041),(409,1013428127551529143),(412,139103590547649),(427,116554742792257),(430,1008892084880941089),(440,139104932864215),(442,112709740839044),(443,113809252466820),(446,120406322233476),(449,12953510009),(452,123153758740545),(453,9335061420876952764444),(455,1035937873914699881),(462,22817710099),(463,186923755413509),(474,657599221734547577),(478,1117002668415320073),(510,9298185956474161324236),(511,139103255052384),(514,968374535333118078),(516,123158188253309),(517,136904567431383),(521,1026926276680589412),(522,125358687879268),(525,8412688191693260398790),(528,1139547059462455416),(529,1062975969856962753),(532,999917878962077846),(534,125907840344240),(535,1013428127551529110),(556,51682885672982),(574,1008928926306238620),(577,119688342092277903713206338),(579,123153423269953),(588,14905446626656480772125),(594,123158188204128),(595,123160269275294),(598,1139548709803647145),(604,153936527286279),(610,15436906723),(614,11437553330685716389941),(618,1787969188669833225),(622,129757741613220),(623,1139536613296578748),(624,8302007721203084820616),(625,30225580658762184805892100),(628,12544263398417475641350),(630,1139536614907257025),(634,169329153237045),(636,1108012517094187174),(639,544992733543440434),(645,153936527368209),(646,4612077878327770497053),(649,129757472956561),(651,972891882211819653),(652,15385039467770274086965),(666,1135012667737251904),(668,136902083084340),(673,131407076245678),(678,1062963875161890992),(682,1139547059529613432),(688,138555176222816),(691,123158188236896),(717,207263780757536),(721,124826276807624029391740932),(723,8301899612812734611484),(737,93702598165046504173256710),(753,1751936540138848260),(755,1769950938648330244),(756,1787965337157812228),(759,1823994134176776196),(764,3547445),(768,972891332456005768),(769,391846156621488160),(774,3514649),(775,3547417),(779,3416349),(781,3514653),(782,3547421),(788,3186983),(792,139102516789344),(795,1783483730447679532),(798,99136381775375726545518600),(802,3449141),(805,9002984003701568995476),(807,3449143),(809,3547447),(810,9334921800490532733085),(811,544992733543456821),(812,7424248318090267605799171332358214),(813,138552828133500),(814,116556621840449),(815,869291495843684413),(819,2150098844510337046311130433110020),(820,1062976521022120100),(824,3514697),(825,9335034403677772824780),(826,1026900988382969956),(827,11364509455475548790788),(830,3449173),(832,9335174023512558469308),(837,3514711),(839,954843394345042004),(840,864771401797632064),(844,1134987379439861884),(846,80273342496894),(848,3481957),(849,31435797993673398306619428),(850,3383655),(852,102769025321353052179472439),(853,16711688244),(855,963850593599782998),(856,8486403093895547002934),(857,819735405523927094),(858,1860053722890649650),(860,1008886589873487968),(861,1117012568181407864),(865,108307599851528),(869,1139537714687410376),(870,391847256468676661),(872,1387164214124494853),(873,1135044003818635329),(875,3383679),(876,139104194699472),(878,126450683093057),(883,7181353014),(885,127008023109798),(893,869283245211238428),(895,16913006713),(899,1139534414205222940),(908,1035953821330170015),(911,154485410684981),(912,711649014467035166),(921,4611924736697375531016),(922,436896998315450421),(923,270246217769025558),(925,1116998269227999352),(927,139103590383803),(928,136904230830134),(929,1103503968993730758),(930,1531393203801391157),(931,1139516265283977244),(932,1139544861512794276),(933,4612235516959112183837),(934,139102583947348),(936,16711491636),(940,1026930674659663941),(948,544992731462770696),(955,1026930674659958889),(962,1139528367697559616),(964,9187455935386055524416),(968,9076811512392852299977),(995,9298185943824139755625),(996,107598382910852910686052425),(999,3210026235790281318431),(1000,139104932774081),(1002,864791189852258327),(1003,46733807845398),(1006,1116972980930379896),(1008,46733807845384),(1010,1878047778421571637),(1025,981901280825409620),(1044,544992736295166025),(1046,1026940575633997924),(1054,1013423178742210624),(1066,1013428127148851396),(1067,9335065929424181543044),(1068,169328817659957),(1070,3383607),(1072,1265545583842967574),(1073,279253417023766550),(1075,463918596079820855),(1077,76472860107361394691244233),(1078,1396149973036736534),(1079,819742003734659205),(1084,1387144422915194909),(1085,31133049917344037193621526),(1086,1067469668241670228),(1089,9297884160865784561694),(1090,106115691282591),(1093,1116962534630105175),(1094,194069506818053),(1095,9150310206077084893214),(1096,2531613),(1097,136905708282069),(1100,3416405),(1101,25692699239116720486719500),(1102,125359358943332),(1104,68009752068149049088393352),(1106,12986944727088527310875),(1107,169328482099236),(1109,102769025321353052179496992),(1112,1787965339640979460),(1114,74357129233564148096352388),(1116,3416373),(1117,15385071003414905135109),(1118,2793781),(1122,3514709),(1123,657599221734514753),(1125,131407076188334),(1130,571987392802848799),(1131,15973589168),(1138,1396149973036736550),(1140,139103322087600),(1142,8412616123095850721344),(1144,8302007728900270465183),(1145,16711868629),(1146,1121514519011033236),(1147,1135037963283595468),(1148,136347764326487),(1155,66527433064456),(1156,1531279404348096585),(1157,1013428676904648840),(1158,27917549576),(1162,1013428677844263072),(1166,138555109081185),(1167,1387144423049437213),(1168,138555176222784),(1173,46734747369494),(1179,139105000005820),(1180,1135023662853726292),(1185,130856984895664),(1190,139101174472878),(1194,170428463505427),(1195,186922681278469),(1196,869299739899117598),(1198,382840056878202911),(1200,9150589481488032718968),(1202,119860593524862),(1204,1396149973036736543),(1205,614083549412826601206813065336),(1207,58337607564905673344139280),(1208,1040453574143418569),(1209,139102516133916),(1213,102762605831897403118108676),(1215,544992733207896100),(1216,18858582120),(1219,13134568226422474448964),(1220,9334957830937624436881),(1221,1071983720075550921),(1222,905332389907144840),(1224,12101532540045925842961),(1225,169328817692725),(1226,421967749342159459622661963987299036446724),(1228,270245118056071190),(1229,12953534641),(1232,66527433064470),(1233,544992733207724063),(1239,968361341193584766),(1240,869299194304913553),(1241,76473708581015495828766820),(1244,1117012568382709880),(1245,1135043454063018081),(1246,109957672927297),(1247,604183655912936430039030988932),(1248,8486529194685113376822),(1249,100062068219958),(1250,105561505669184),(1253,238056951439413),(1256,139103590695076),(1259,68916741666351189388239046),(1263,7674633752569565028492),(1264,117654254436417),(1267,1396161518579933215),(1270,136905774579814),(1272,8302007724501753921695),(1274,9187451443338951557268),(1281,186923755413577),(1286,129757473218736),(1287,1013431976446206112),(1290,436895897662758920),(1291,436895897662758934),(1299,20871848040),(1300,1008926177124515936),(1301,4685864854622742945823),(1304,68009715161149554038136982),(1308,1139536614907257008),(1314,9076770979996205965462),(1315,626471413061271037147977580700),(1316,4501446951832616607794),(1322,1396185707164639263),(1325,1387177409069375541),(1327,139104932790487),(1329,1387177408264028189),(1330,1387177408398270493),(1335,153933574184968),(1337,1022421581635739802),(1338,1396163717401862197),(1339,1540300897388216351),(1341,18791718920),(1354,139103590449316),(1359,1135026966690889852),(1373,12953042998),(1384,1117016416471720056),(1385,1117016416673046648),(1394,12483657775),(1399,136347831435329),(1409,1535763210618421277),(1413,138546787393601),(1415,1135043454063018049),(1418,169337474703413),(1420,129756131041456),(1424,136902083084342),(1426,391859900986613813),(1431,1139547060267057180),(1432,1139547060267761784),(1434,139104127238318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2712254 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ba07ec45f10d5 0x295401e4105800e 0x1824303889910ba 0xda4178804f01c2) (w 0xda201ec1dd06c2 0x215c005803d00c2 0x23c4059811f020a 0xf04217825b0652)) (q (w 0x8bc29380fd0656 0x2e21c8011015a 0x1d0c07685bb0371 0xcac1e0849b04b6) (w 0x3f2005c00b0872 0x35a005c00b08de 0x1552005c00b0092 0x137201ec46b0fa2))) (q (q (w 0x940c7847300e6 0x7ec04888a1003a 0x2cba030c3c700fe 0x6e2039c8d50242) (w 0x1dc1e28521095a 0xf4117840b0123 0x954020403d830e 0xf601e882f015b)) (q (w 0x1baa06bc2f50599 0xb74150823302d6 0x223c06b8207129a 0x1040fe82cb0956) (w 0x155400587f3100a 0xb8a070c03d08d6 0x3842a081770582 0x386020872d03fa)))) (q (q (q (w 0x28c408c80cf01f5 0x1954145894d0102 0x7f424d837905ba 0x12ac44785550103) (w 0x11ac020872d0596 0x16cc25585e081db 0x21b445886e10596 0x140c02580ed0542)) (q (w 0x35c0708835097e 0x2014103822f00e2 0x2c3f9803d08d6 0xf40398848807b) (w 0x1b44333403d815a 0x11cc400870909fe 0x17e41178071016e 0x20240e384bf0072))) (q (q (w 0x1b14364865308d6 0x141c2d086bf0d4a 0x20201cc207007a 0x194c01c886d0542) (w 0xf428385a10d92 0xe601e81af0286 0xbfa039c1430101 0xc3c436816b0166)) (q (w 0x1d3419b80730542 0x1b2432980390ffe 0x127c01e85070b42 0x8bc03b846b0e4a) (w 0x141c054803d0b3e 0x200401e82cb0b66 0xf14197403988d6 0x1ce3fe85b310fa))))) (q (q (q (q (w 0x1860a1806100ed 0xe6235803900e5 0x8bc039c5870121 0x1b02040c03d0b3e) (w 0x20ac3544091811e 0x1b0430788990122 0xe6c04085a10d92 0x250a01cc03d0072)) (q (w 0x16606980590a76 0xf400580810072 0x20600587070073 0x25ec17d814d006d) (w 0x6c1f080610fda 0x4b420083fb0dda 0x167c1cd822f00e2 0x25fc10384ff0356))) (q (q (w 0x1b0444c86c90ca6 0x2a439187f70b42 0x1f9c2d982cb0fe2 0xe4005803d08d6) (w 0x25ec27140378102 0x268401881a1016e 0x17e444c8037120e 0x25fc36486c10356)) (q (w 0x8bc03885a109fe 0xf43f8839b040e 0x11ac00580390fce 0x1642cf8072806f) (w 0x2c117803d006e 0x23a422f830a806f 0x1fa41b8807703fa 0x1f9c01b822f006a)))) (q (q (q (w 0x20b201ac00b08d6 0xdc005804d08be 0x1040fe88e90a0e 0x7f44748239006a) (w 0xd40208505006e 0x11c417403588d6 0xd40568b308073 0xdc5984035806e)) (q (w 0x117c401403d815a 0xbd41308674809b 0x24007800d05e2 0x55422f84010616) (w 0x2c42c88a704e6 0x226436485f9006e 0xf401a85a10d82 0x11ac01b846f009a))) (q (q (w 0xd60ee80408017 0x1240d1400b8016 0x11ac3c240378ea2 0x1004581870a807b) (w 0x1243fc82f508e6 0x2c01e846b0216 0x7201bc037040e 0x192a00ec07f0792)) (q (w 0x4cc020401f803e 0x13628187c8807b 0x18605b80c10bc5 0x8ec07280330b85) (w 0x19dc310862900c2 0x142c28986f080e7 0x34442c86470c1a 0xfc01b85210ea2)))))) (q (q (q (q (q (w 0xde00587af0082 0x1e5c01fc24d0081 0x27844054037806e 0x1d440204037806e) (w 0xde01b80c880ef 0x1b02031c063020d 0x7f40204081815e 0x2a60ac80408123)) (q (w 0x1e62068c5d90d71 0x34e14a82730cae 0x115c52a81190e51 0x190442e82d908a6) (w 0x1fac21688591452 0x1e6406985050482 0x266c14a8273104e 0x14fc0f081e30516))) (q (q (w 0x28a2069c53d103a 0x6a206bc4a30942 0xd72070c47508c6 0x4bc38840e5826e) (w 0x3ee513896881db 0xf642a740fd8f4a 0x42e4638690820b 0x43e121800b0d65)) (q (w 0x1ae208cc0490d5d 0x1a7434c810f0ba6 0x56623c86988267 0x1aec17488f50231) (w 0xdd41bb837d0266 0x25435541198d32 0x4cc35d81590232 0x4661ba837d06ee)))) (q (q (q (w 0x1a62099c5df0fb9 0x23cc09941598092 0x464348846b0d72 0x4660ac86af0d32) (w 0x1a72094c1291345 0x43c08541338ba6 0x42e34c81330d72 0x11c35c85d70d39)) (q (w 0x19cc08586bb0afe 0xddc1ba869906fa 0x2b4348410f8232 0xdf408586bb021e) (w 0xda085c37706ea 0x85c15e410f8092 0x5662e9888a8233 0x1b206bc49d01ad))) (q (q (w 0x140432c406d8536 0x9e2de802682b7 0x1020afc1f50081 0x924020416183f6) (w 0x5960ff804082c7 0x1020b4c1ed0081 0x16c020405f80be 0x5ce0bb804080b7)) (q (w 0x1020bbc1790081 0x174020415d82ba 0x5e60c7804080bb 0x42a020c1930081) (w 0x1734085417d876a 0x2b42ee86908303 0xed43ee41838216 0x61e02f898c830b))))) (q (q (q (q (w 0x22d2099c1330d71 0x1acc0938721093a 0x10ec056803f0d22 0x60e2ca81830d72) (w 0x1f720adc32702b5 0x60634e81830302 0x16920c1c17d0fb9 0xba42c189f50ada)) (q (w 0x60e23680950306 0x42c0c184410309 0x1f72099c1330307 0x17743488133015a) (w 0x4ce0c186b90216 0x1abc36682a90d39 0x60e085827f0302 0x1a440c1803f0d65))) (q (q (w 0x40684183815a 0x1a3c0c086af0216 0x60c3ee40018266 0x1f7403b80018002) (w 0xb3c2a740d182fa 0x1c4c1e2853b02ea 0x11a422e846d153e 0x209423680dd0f7a)) (q (w 0x260406ec939106e 0x3142b088470172 0x2e406e410b902e 0x5dc02040dd902e) (w 0x5d60b186fe8267 0x10aa0bbc39d0bdd 0xb820bec43106aa 0xdbc452897b068e)))) (q (q (q (w 0xc4001861301e2 0xee403540038132 0xc2418195095e 0x10041fd838705ca) (w 0x21642fe8647118a 0xc406585e30bd2 0xb24057860901d2 0x224442c40038132)) (q (w 0xc400180cb020e 0x264057860901d2 0x8742ad889a8007 0x5600b8019002a) (w 0x186433e86450e89 0x3a400a80030202 0x172a001c0af0c12 0x19dc0e782c30912))) (q (q (w 0x1b5c33e864511ca 0xacc30a861910ba 0x2440b58040802b 0xacc327801791ca) (w 0x9f43dd85ef0932 0x14dc2e5401982aa 0x10041c388ab0906 0x1a0c32980168133)) (q (w 0x55400c86db0132 0xacc2f480e9009e 0x9f43dd85ef0932 0x1b5c4628098802f) (w 0x88a00cc6410c8e 0x12641598019002e 0x26200bc5e90bde 0x193432988990dbe))))))) (q (q (q (q (q (q (w 0xec05687b48033 0x23940b680170133 0x174c103827d0032 0x9dc14086370566) (w 0x23940e785ca802f 0x1a0c33c86530dae 0xdbc1b6844d1156 0x5400b80ff01e2)) (q (w 0xa0431b82b30c22 0x214257401584ee 0x5e2ff848300d6 0x5c1c285c1095d) (w 0x226430e869501fe 0x154c13383fb0d06 0x184414080e9002a 0x73c24185ca802b))) (q (q (w 0x239427182fb0aa6 0x1b5c111840107f6 0x181c45c889910ba 0x188415980150c12) (w 0x81c45880610c6e 0xa0413b80b70182 0x1ebc0bd87aa802b 0xe7a00bc0690f7a)) (q (w 0x6610386d1117a 0x2f409880150005 0x57c0b481a6802b 0x1bd40b2855080c3) (w 0x216048855080d7 0x1e62060c3d10a46 0xcc018823b02c6 0x28a40d486008067)))) (q (q (q (w 0x7e011801e8197 0x209413981550e91 0x81c52d82210446 0x6c45340238b02) (w 0x3c613c89928037 0x3ca07fc04901e5 0xb3411d41018a42 0x5ac229817d0166)) (q (w 0x275c1af8041006a 0x1e641f782f10ff6 0x60606b84a682fb 0x28a41c1817d12e2) (w 0x9042cc833104d2 0x1ec407f824f0202 0x602080c5510726 0xc5c120897104d2))) (q (q (w 0x3fc01584d7049e 0x121c2a883930202 0xae24387b10122 0x2f409288630069) (w 0x34408c8729056a 0xd94379805d00b6 0x14f419881a7030e 0x148429487990482)) (q (w 0x209c07983ff0706 0x2442a8854f0056 0x6da015c4870f62 0x148426f854901a6) (w 0x16e1c180910482 0x151429e894d0b7d 0x22144ae872880bb 0x115c3fd8a730542))))) (q (q (q (q (w 0x5cc0d3894d0c62 0x1742a480b10a52 0x158c233870d025a 0x8ea058c5af0122) (w 0x1c34059812d02ce 0x3bc22984670862 0x13f44c5816b00ba 0x16c2cc83310162)) (q (w 0xe0c2d783ef0f32 0x121c3d880f307fe 0x1bcc1e183cd1452 0x172015c02b07ae) (w 0xbe42a48a290b5e 0xce4290858703de 0x206c26180f307fe 0x14142838091103a))) (q (q (w 0x121c3d8802b0fd6 0x16e1d2854c8057 0x16c42138a291336 0x16fc2b485730b5e) (w 0xb40b5830e80bb 0x22c402786370082 0x1bec4d0890704ee 0x66c04882dd023e)) (q (w 0x1484294881b110a 0x22642d9881f0f9a 0x194c52a87290d82 0x55442c81ab04e6) (w 0x168436485f9114e 0xb418740b1806a 0x1042f7816b0932 0x1c343b4804f0066)))) (q (q (q (w 0xf341e18a2908ce 0x1fac4c485510de6 0x98440d82f50122 0x10041ce82f10036) (w 0x229c13981550162 0x16cc40f87cd10b2 0x1ca436088990bf2 0x1684364865314aa)) (q (w 0x4fc00e402d806a 0x35406786f30d72 0x16c3f584310366 0x35c02e899b086a) (w 0x11d431885690b62 0x1c342c483e90b7e 0x118c065401d88f2 0x29bc3f5804f086a))) (q (q (w 0x22144d886f30366 0x9cc00e85290a4e 0x1fec23c870d10b2 0x17e452a8729005a) (w 0x168436486530c1e 0xffc0158827006a 0x741c18798803b 0xae04085a0803b)) (q (w 0x76252801d01e5 0x1b2a016c38d0109 0x7ac29081f709be 0x17609889728067) (w 0x5ac11f823b0f49 0x38c303885d0082 0x101c00f8a450166 0x15bc1f4809d012a)))))) (q (q (q (q (q (w 0xc243bb89a0803f 0xfa4522864b0166 0x18dc15d8ae48103 0x268c05a80f90f4a) (w 0x9dc140896f0212 0x67c48384ff00ae 0x20421a87f70eee 0x210c3f180070026)) (q (w 0x2003c7150122 0x268c03d87a5042a 0x15c37c896f0792 0x1fdc3bb8907009e) (w 0x64b28091086a 0x1e9439881a51345 0x26fc20289af04de 0x7c0038001148a))) (q (q (w 0xfa42b782050af2 0x692000c9650122 0x56a003c77704d2 0x179c35681b30cca) (w 0x268c05b88b112de 0x16642ce88390f4a 0xe9c21840138fc6 0x131407b83370a9e)) (q (w 0x22ec35280130afa 0x1b2436086bf0c1e 0x26842d080310166 0xe6c0008007120e) (w 0x14a4293846312ca 0x24dc2df889d0a36 0x1741f485890092 0xd423c87150122)))) (q (q (q (w 0x3cc0d7802f1012 0x742e985df0f7e 0x13fc1038aba8003 0x5cc29081a4800f) (w 0x1c7c074401383ae 0x1040b1804f0f4a 0x9cc4a680070026 0xd4048805d0002)) (q (w 0x1efc079802f1012 0x600e85d30bbe 0x1ddc0d284750451 0x13da003c57113a2) (w 0x4e4b280f7066e 0xf24032401f88ea 0x15c02086f902d6 0x2443fb8907009e))) (q (q (w 0xc62d086bf0d4a 0xf0c1238b350aa1 0x20e423a89650062 0x1744e8889d003e) (w 0x16bc2b885690122 0x202400080070b62 0x177c3df81af005e 0x600e85d301e6)) (q (w 0x16fa003c17309f1 0x1efa00fc0ef052a 0x742e985df005a 0x1cc2016c0f30a4e) (w 0x1e9405980bd023a 0x2bc304838301c6 0x11f413984570262 0x78400f89370e2a))))) (q (q (q (q (w 0x150c2d7846703c6 0x15242a883a912ca 0x7e04883f50a42 0x5ac18781d30571) (w 0x4d4483804f0082 0x210c39889890df2 0x1afc35287bf0122 0x168436485f910b2)) (q (w 0x55c094897f02aa 0xe0c3d2897f162a 0x17e425f87bf0fee 0x226450185a10d92) (w 0x69401a85a10d82 0x3cc41c801f113a 0x177c3df802d0002 0x20a200fc01d0ba6))) (q (q (w 0x128421840318a0e 0x268c4d087310166 0xbc40c386f9026a 0x168436088990802) (w 0x44c218405d87de 0x1961f780b3017a 0x226445384cb0801 0x1ee07186091172)) (q (w 0x1ec09884670e29 0x1e944b2805d00ca 0x1fdc1c182690662 0xcc44e80350062) (w 0xb4048801f0b32 0x3cc0d7800107ea 0x742ef85d30f7e 0x3400780d08003)))) (q (q (q (w 0x11bc22f80098012 0x1b2c1c785a0801b 0x54c13980af0d82 0xf142a880610e7e) (w 0x17544048001001a 0x26bc0a5400f8a42 0x232c239842f0106 0x1b640b281690a86)) (q (w 0x30c51c80cd08be 0x4007843907aa 0x17541658049049e 0x1ddc4148832801f) (w 0x150a00ec5d50fee 0x7e58c854702d2 0x3421780b31341 0x74066811f034a))) (q (q (w 0x93c2ea8809001e 0x106a016c0010092 0x10e41ea802d0662 0x1754404800f003a) (w 0x3e024824f0002 0x1eb400582430f29 0x226450180a6803b 0x168401586c10502)) (q (w 0x2742016c5050057 0x2a4013805d854e 0x18441487b280c3 0x1ed43a38505005a) (w 0x12ac3d387b70f56 0xf141cd800f003a 0xd2016c001001a 0x1e4c35887010056)))))))) (q (q (q (q (q (q (q (w 0x2c12186e700e2 0x11cc006839b005a 0x4007801d0092 0x1eac01887b28057) (w 0x1e4c414879a805b 0xb4005824300b2 0x74015800d0d96 0x1b0a015c001001e)) (q (w 0x740218855009e 0x114237843908be 0xac006825b023e 0x40078049049e) (w 0x126c29d81be801f 0x13b44e089a0803b 0x74007800b0486 0x10bc12d80b3023e))) (q (q (w 0x93c000802b001a 0x3e000846b0092 0x76292815f0aa1 0xedc1ec813d06a1) (w 0xb600786fe8057 0xb7408f89a31105 0x1e8c10384ff04e6 0xb2c00780010956)) (q (w 0x20a44184031805a 0x3ec3974043900e 0x51c14440598f46 0x196234800880c3) (w 0x1e9438a85f914c9 0xc42d085cd0d92 0x20600780a280f7 0x1b243d289cb05b9)))) (q (q (q (w 0x1ec2d085cd028e 0x20401680010062 0x3c15680008063 0x3c49c880880f7) (w 0x25600782da8107 0xc601680910061 0x10e021871900b1 0x3c414189571329)) (q (w 0x2554453885902da 0x1e9441c8207061e 0x10c03885cd1086 0x1b0432985f91132) (w 0xb400785a10d92 0xa8404a80830102 0x245400440438062 0x10cc0a1826308ba))) (q (q (w 0x173407e8730813b 0x166040800f00b2 0x29d43d185cd12b1 0x164084809d049e) (w 0x42d086c90ca6 0x10c040802d001e 0x3c0e840438542 0xd4021803080b3)) (q (w 0x58c0164031805a 0x117403240318062 0x22021c433122a 0x20c2032c45d093e) (w 0xc64015863d003a 0x2cc02082ff009e 0x21b424e888502d6 0x2954150872f061e))))) (q (q (q (q (w 0x554329867105ba 0x25fc36486c704e6 0x25400085a109fe 0x3c041807b1096) (w 0x81c01680910062 0x45c1a48a7a8057 0x295439784570802 0x191c42e860d118a)) (q (w 0xb7413988590c82 0x3c4258095005a 0x48423087128103 0xb4c0e0409d91aa) (w 0x57429284dd004a 0x2743978025910a 0x7bc00484970102 0x401587c70182))) (q (q (w 0x1ec041800f1096 0x22401680910062 0x1e8a015c02d001e 0x47c44188d502ea) (w 0xb2c00084ab0056 0xae007884b005a 0x12ac2d0810b0b35 0x25401884e50002)) (q (w 0x206127800f1096 0x1cdc323860d01b9 0x12ac16e827310b2 0x212c04a803109ca) (w 0x10c12780c50122 0xb4000800f0056 0x14c408286f6813b 0x154c07385cb024a)))) (q (q (q (w 0x31c2498a77068a 0x1944345860d018a 0x28e53a86530dbe 0x22140ae85250cd1) (w 0x27415080a30e5e 0x10c12780810f8e 0x3c42580950002 0xb404880310056)) (q (w 0x47c46a88828057 0xb2c00084ab0056 0x224007884b005a 0x1ca015c00f005a) (w 0x226420082f505ee 0x1b04329860f0bf2 0xc427285a10d92 0xac2e687e3012a))) (q (q (w 0x1c52039c059040e 0xb74030827301d6 0x118438a4081817a 0x404082a100f2) (w 0x1e602c85cd005a 0x2140d983d90df1 0x5c4323851b0c1a 0x184139871510b2)) (q (w 0x173404a800105ba 0x9401680910056 0x4c00380790e62 0x1cc3bb80c10986) (w 0x403d80830b32 0x244018802b0b9a 0x8ea003c059005a 0x13c42e804102d6)))))) (q (q (q (q (q (w 0x81c53280df0c82 0xbc12780c5047a 0x400383f50086 0xb4048802b0b9a) (w 0x15c399400780b2 0x51c0a487150df2 0x402c8207000e 0xac2e68095005a)) (q (w 0xb401a802d02c6 0x4e21f8a0e800f 0x96c16a83970011 0x36421140258872) (w 0x9416a80090722 0xf5403d843904b6 0xae01680070002 0x1416a83fd0011))) (q (q (w 0xac21f84690026 0x1c007800107aa 0x212c46a872e800f 0x1cc40a787148057) (w 0x51c08f802b0b9a 0x75402c80070286 0xd40168001001e 0xec42544001805a)) (q (w 0x12ec16a88f700ca 0x1fc004400788d2 0x83c1f186b4801f 0xcc41c683608057) (w 0x24a016c301086a 0x3e09c806f001e 0x22017c2970289 0x594037800f0792)))) (q (q (q (w 0x5e403688848013 0x584233802f0012 0x3e17e82c48013 0x20bc17881551529) (w 0x22e428c87e5044a 0x4ec16082dc805f 0x46c1e989608063 0x1e82020c07d03e2)) (q (w 0x38a02cc00b0486 0x1a6c446860f002a 0x6c4ca406d8262 0xf8c14088b910ba) (w 0x25c401689608037 0x253403189de805b 0x1bd44d8813f04e6 0x1a6c25783b7077e))) (q (q (w 0x182430785c70c2e 0x1cb409880e310c6 0xb7c21040638432 0x22a037c0910a42) (w 0x22e442e86a5038e 0x81c30486070c16 0x4fc020894c80e7 0x3a437a804f1362)) (q (w 0x2dc2f780730366 0x1f6c41d80630166 0x4c408a82190e5a 0x15a42184041840e) (w 0x10842df896100b6 0x253429480b308ea 0xa84160888510c6 0x102039c58907d2))))) (q (q (q (q (w 0x81c3f981c50a06 0x1cb4039806f105e 0x24438881310432 0x26e428b896a8083) (w 0x10d423a846301c2 0x10610c872d0082 0x1be17b80551429 0x5443182a100c5)) (q (w 0x1f6c41d841100de 0xacc00d40638262 0x24ac3048607055e 0x285c07188631332) (w 0x26ca00dc2070262 0xc00a82730032 0x201403187f30036 0x20ec20882190082))) (q (q (w 0x212438881310fb6 0x208c41a8323123a 0x79403e83da8037 0x14f437588d70a9e) (w 0x2cc0da404182e6 0xcdc375843102d6 0x11d421083bd12c2 0x1cc020894d1362)) (q (w 0x1e84103859907d2 0x2012020c09102c6 0x4c43f9804100c6 0x21240b187a11046) (w 0x5341dc86f48083 0xa041f08187095e 0x24ac17882fb0b8e 0x5450b88631332)))) (q (q (q (w 0xcc036882f0032 0x104198802d100a 0x10440b187a1040e 0x208c09887db1076) (w 0x5600d88490e22 0x1cb40b182190f41 0x26ec4248823002a 0x6da00ac8231092)) (q (w 0x16c214844b04d2 0x4d443185290166 0x1aec37a82a1110a 0xc44b0800905ba) (w 0x208c23c813b08ce 0x5423d82970122 0x1cb410c88488013 0x3d419188230012))) (q (q (w 0x38a004c8230246 0x4c405780030c12 0x5616581228007 0x21200cc4791239) (w 0x146c0d986f507b2 0x183414285a90b72 0x298c2fc86d50c8e 0x1eec02c8847040e)) (q (w 0x18200dc8490012 0x153c56888850a7e 0x760488ad3003a 0x8cc0b586eb15a1) (w 0xb7402682a1106a 0x1a8442c82730b6e 0x1a0c33f86530bf2 0x7441782f50802))))))) (q (q (q (q (q (q (w 0x81c0488059108e 0x1c440a38043100a 0x243dd87f30036 0x189c17a8676803b) (w 0x226425c81770802 0x193443080511172 0x1cb452a80bd056a 0x81c3ed8849003a)) (q (w 0x1c440a38043100a 0x243dd87f30036 0x1d2a00dc7bb0646 0x1e8410388490b52) (w 0x1c4428d8059108e 0x2445068025028e 0x243dd801b07aa 0x201200dc7bb02c6))) (q (q (w 0x1aa00ec00908d6 0x2cc430483c50a16 0x14842358805005e 0xb63f9801b0012) (w 0xbe42485d10035 0xb4018caef108d 0xb600d871104fa 0x20d40d88503130d)) (q (w 0x55426a81330bfe 0x41c0b287a10416 0x15c48f8879044a 0x1a8402783bd00aa) (w 0x19fc3f085f90c3a 0x1f6c50182f50d06 0x211a019c27d0fe6 0xcc00e802f805e)))) (q (q (q (w 0x1c44076802d105e 0x11cc018401d8036 0x7600e801b0012 0x2cc2016c4730011) (w 0xc6004801d0666 0x79c3d082a9050d 0x3b43888a390062 0x2400e88490036)) (q (w 0xce022841a8063 0x10e400883d50062 0xb40178009003a 0x2600d8849161e) (w 0x17e44aa84f51329 0x1fea00dc2070ca6 0x3c44ca401d9406 0x16a4103802b038e))) (q (q (w 0x2bc486402b8d4a 0x7a2016c27d025e 0x12e446284e90736 0x88438186090c8e) (w 0x8641398003015e 0x297c21b87ad0d02 0x1eac3db87a70822 0x2b429a8207015a)) (q (w 0x1ec405687bf1642 0x7a2001c40b015a 0xa3c2a88a470792 0x9cc374851b02ca) (w 0x1a8442c8991009a 0x1a0c33f85f904da 0x140c3d688ed1406 0x15fc00b87b3086e))))) (q (q (q (q (w 0x10442d980ad14be 0xc04c89210956 0x2405689c4805f 0x2c82017c009005e) (w 0x240178031815a 0x2b43c48a5e805f 0x55c01540418822 0x1a0c33c867f0bf2)) (q (w 0x23c20082b10c9a 0x23cc3d688ed0096 0x1efc3d984bf0a06 0x2b43d587b50f6e) (w 0xec117820700e2 0xc402085610006 0x1b72001c009005e 0x49c24a402b8076))) (q (q (w 0x12bc27585d70746 0xd0c1a4855707c2 0x10041fd8693068e 0x1a9c462811101d2) (w 0x2bc32386090d2a 0x1c409b835710b2 0x9fc585402f845e 0xac01782730d02)) (q (w 0xac01f89c28057 0xae4de841111e6 0x1584016828f0715 0xc6c27585d10692) (w 0x155c0b2839b0a66 0x10041fd86f309d2 0x1834462850b0972 0x8c32086470d4a)))) (q (q (q (w 0xec205881d103e 0x209c3f587fb0e82 0x8e20588f30056 0x22c434182a50c6d) (w 0x9d40e28a030fae 0xbc103875904f6 0x1fdc3d288091066 0x1c42eb88391086)) (q (w 0x4dc01d8411007e 0x6a015c02311e6 0x194c35281c702ae 0x19e433f800f0d46) (w 0xbd410382a90d06 0x1e6400e84bf0a06 0x20743e6881f0ff6 0xfc40d88270fd6))) (q (q (w 0x8c01d8a5f0876 0x296a007c02b11e6 0xfc34187a50bf2 0x174440487590802) (w 0xac479800f0ac2 0xe00180090046 0x104400b80691389 0x3e00183410012)) (q (w 0x2f452a804f0141 0x1d2c08f85a71216 0x146c0128393040e 0x16a401f801f0f1a) (w 0xf543df8411002e 0x10f4205817b0156 0xd0403480110076 0x165402385650f22)))))) (q (q (q (q (q (w 0xd04034800f0f62 0x2c2a007c0090006 0x7a008c5dd02f6 0x159405583970f22) (w 0x159c1ea80470816 0xec008856111e6 0x1a421e817b0b2a 0x24001800f0682)) (q (w 0xc47c88148007 0xc11388148013 0x208c38881310412 0xc40a805908f2) (w 0x11b4388400f8f76 0x171c19282308023 0x298c36686410b8a 0x4400bc207050a))) (q (q (w 0x56441187f3063a 0x21241918003102a 0xc7400788470f76 0x1fcc0018815106a) (w 0x6e0018020801f 0x190402a85c70b45 0xa1453180df0d9a 0x13943f98011040e)) (q (w 0xc40a8049108e 0x208c0b188490f42 0x3e3dd800f0036 0x29d442c80910cbd) (w 0x4343288647111e 0x2e43dd87a1053a 0x20140b18003102a 0x3e08487bb001e)))) (q (q (q (w 0x205400780c50645 0x23e2007c0030f76 0xc40a87a1013e 0x4400c87108023) (w 0x20543d08735100a 0x10fc00340118006 0x2b42003c3d5000a 0x1c440488061048e)) (q (w 0x1c40282070a1a 0x1644238003102a 0x641508b248033 0x1e8440a8007100a) (w 0x208c44780590006 0x3c08487bb0022 0x2122003c7bb02c6 0x48414280870926))) (q (q (w 0x2054003872d017e 0x208c02c88470006 0x1162007c7bb0036 0x201442480bf0926) (w 0x2054007871108da 0x208c003872d0006 0x174400440078036 0x1eea003c849000e)) (q (w 0x205a004c0db161e 0x322007c5d1006e 0x1c00780070006 0xc40c400f8006) (w 0x43c3d1400f801e 0x1ef2008c0070006 0x2b40038003021e 0x2b40034019800e))))) (q (q (q (q (w 0x1c001810e8037 0x6400d8408803b 0x7c00d87be803f 0xc7400b8096803f) (w 0x18440338102802f 0x76402985e9132a 0x190442e8285025a 0x81c53186470c36)) (q (w 0x50427083688043 0x5bc01086e900be 0xf941f3885d046e 0x190438e82af0566) (w 0x298c13886cd1492 0x16a43db87a7050a 0x12fc04b83d5040e 0x5c3d580050f66))) (q (q (w 0x165c3df87d50f1a 0x1eb43da84411126 0xec00c801f0036 0x20f2002c007001e) (w 0x219c3d5844513e2 0xec3da871d0b4e 0x81c2868703000e 0x5e00780b90f1a)) (q (w 0x1e3400b8a2b0f7d 0x7c002801b001e 0x392002c007007e 0x1fec36980e308f2) (w 0x1334328860d0bae 0x3c0628005000e 0x141c4800e802f 0x17740088017802e)))) (q (q (q (w 0x4600280170f32 0xc163887b0255 0x31400280070076 0x21ec11e4017801e) (w 0x1c44985d113da 0x1974002800f018a 0x1c00280170ac2 0x2ea00bc0110956)) (q (w 0x440038003021e 0x1cc403280128007 0x11a430187cf023e 0x9fc00785d10fee) (w 0x19740024013800a 0x4400b80030026 0x12ac00e86d28007 0xc00387a5000a))) (q (q (w 0xe003803f0022 0xc00280a5001d 0xc002800f02fe 0xe0008007007e) (w 0xd2002c07f0019 0xc03b40078006 0x44798846801f 0x1c00781228023)) (q (w 0x4c23588228027 0x1d40088001001e 0x460078001108e 0x400880070e75) (w 0x1eea008c0011092 0x3c0084013800e 0x4405480288023 0x543dd891d0006))))))))) (q (q (q (q (w 0x5600180770002 0x14e200bc00301dd 0xc04d40198006 0x7600180268037) (w 0xf200fc0030151 0x441140038006 0x8e00088488043 0x54000800f1045)) (q (w 0x341e2801c802b 0x211a006c01f00ba 0x54205800d0002 0x5420580230ba2) (w 0x196c0878554801b 0x3400085d10022 0x340078848801b 0x4009400d8002))) (q (q (w 0x7600a840b001a 0x1c008800f02a1 0x3600a800d003a 0x82008c561108d) (w 0x5600780070246 0xca00ec00d0829 0x34235843907aa 0x5c0008038803f)) (q (w 0x20c40068015101a 0x104400e4017801a 0x2b42094017802e 0x3400b8001105e) (w 0x12ac2398010801b 0x21744f38908802f 0x23430486071132 0x11ac40280170e22)))) (q (q (q (w 0x3c00f87f3017a 0x24a00bc4ab0022 0xf640b28141000a 0x7c007804f077a) (w 0x3b440282f50fc2 0x5c396847308d6 0x44007801f0fe6 0x54000800d0956)) (q (w 0x1400c87ba800b 0x12ac00080110016 0xc3d04005802a 0xe0008005001e) (w 0x4400180371029 0x174400080150956 0x6c00080130007 0xc0644005802a))) (q (w 0xe0028001102a 0x104400a80070011 0x8c00780010006 0x1e) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  intro h10 h12 h20 h28 h44 h58 h59 h64 h81 h92 h110 h116 h120 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2712254 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4118,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u120 Z1228 120),(R (R (R (R Z2143 u10 10) u44 44) u46 46) u58 58),Z3388⟩,⟨Z346,Z1517,Z2382,Z3713⟩,⟨(R (R Z694 u10 10) u46 46),Z1749,Z2649,Z3945⟩,⟨(R Z983 u81 81),(R u37 Z1906 37),(R u121 Z2974 121),Z4042⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4136,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),Z2201,Z3488⟩,⟨(R u65 Z449 65),Z1553,Z2421,Z3780⟩,⟨(R u12 Z778 12),Z1775,(R u120 Z2790 120),Z3968⟩,⟨(R u85 Z1066 85),(R u37 Z1969 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4062⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4159,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1393,Z2261,Z3563⟩,⟨(R u12 Z520 12),Z1587,Z2511,Z3859⟩,⟨Z812,Z1818,Z2851,Z3997⟩,⟨Z1128,Z2042,(R u64 Z3214 64),Z4079⟩⟩,⟨⟨(R Z188 u76 76),(R u21 Z1449 21),(R u110 Z2359 110),Z3620⟩,⟨(R (R u12 (R Z586 u10 10) 12) u28 28),(R u37 (R u1 Z1666 1) 37),Z2592,Z3889⟩,⟨Z925,(R Z1865 u116 116),(R u121 Z2931 121),(R Z4025 u20 20)⟩,⟨(R u85 Z1170 85),(R u57 Z2070 57),(R u64 (R Z3290 u56 56) 64),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4123 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 Z1242 57),Z2158,Z3433⟩,⟨Z381,Z1529,Z2390,Z3721⟩,⟨Z724,Z1753,(R (R Z2670 u20 20) u56 56),Z3950⟩,⟨(R u92 Z1020 92),(R u37 Z1915 37),(R u121 Z2978 121),Z4048⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4141,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u92 Z1325 92),Z2218,Z3498⟩,⟨Z504,Z1560,(R Z2434 u127 127),Z3793⟩,⟨(R u12 Z784 12),Z1788,(R u120 Z2794 120),Z3972⟩,⟨Z1076,(R u101 Z1987 101),(R u57 Z3106 57),Z4066⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4166 u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u92 Z1425 92),(R Z2272 u76 76),Z3570⟩,⟨Z532,(R Z1603 u127 127),Z2545,Z3864⟩,⟨Z823,Z1834,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z4006⟩,⟨(R u21 Z1133 21),(R u120 Z2047 120),Z3227,Z4083⟩⟩,⟨⟨Z262,(R u85 Z1475 85),(R u110 Z2366 110),Z3651⟩,⟨(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),Z2604,Z3903⟩,⟨(R Z934 u81 81),(R Z1869 u116 116),(R u121 Z2935 121),(R Z4029 u20 20)⟩,⟨Z1190,(R u121 Z2093 121),Z3321,Z4104⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4127,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u121 Z1271 121),Z2170,Z3445⟩,⟨Z403,Z1539,Z2399,Z3756⟩,⟨Z752,Z1759,(R u37 (R u21 Z2720 21) 37),Z3958⟩,⟨(R u92 Z1032 92),(R u110 (R u101 Z1936 101) 110),(R u121 Z2982 121),Z4052⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4146,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1358,Z2222,Z3506⟩,⟨(R Z511 u76 76),Z1570,(R u110 Z2462 110),Z3825⟩,⟨(R u12 Z790 12),Z1799,Z2806,(R Z3980 u127 127)⟩,⟨(R u21 Z1086 21),(R u101 Z1998 101),(R u121 Z3138 121),Z4070⟩⟩,⟨⟨(R u12 Z150 12),(R u92 Z1433 92),(R Z2299 u46 46),Z3578⟩,⟨Z554,(R Z1627 u28 28),(R Z2565 u58 58),Z3875⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1843 u44 44),(R (R u120 (R Z2911 u116 116) 120) u128 128),(R Z4017 u20 20)⟩,⟨(R u21 Z1143 21),(R u120 Z2051 120),(R u64 Z3268 64),Z4087⟩⟩,⟨⟨(R Z297 u69 69),Z1496,(R u110 Z2370 110),Z3658⟩,⟨(R Z644 u5 5),Z1712,(R Z2619 u59 59),Z3908⟩,⟨(R Z957 u20 20),(R u37 (R Z1888 u5 5) 37),(R u121 Z2939 121),Z4034⟩,⟨(R u120 Z1218 120),(R u121 Z2106 121),Z3327,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4132 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1282 u81 81),(R (R Z2194 u44 44) u59 59),Z3454⟩,⟨(R u1 Z417 1),Z1544,Z2412,Z3763⟩,⟨Z774,Z1765,(R u101 (R u85 Z2746 85) 101),Z3964⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1941 101),(R u121 Z3039 121),Z4056⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4153 u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1366 u28 28) u59 59),Z2254,Z3522⟩,⟨(R u12 Z516 12),Z1577,(R u110 Z2476 110),Z3840⟩,⟨Z805,Z1811,(R Z2830 u56 56),Z3987⟩,⟨(R u85 Z1107 85),Z2020,(R (R Z3183 u46 46) u58 58),Z4074⟩⟩,⟨⟨Z173,(R u92 (R Z1443 u76 76) 92),(R u101 Z2313 101),Z3613⟩,⟨Z558,(R u92 Z1644 92),(R Z2588 u116 116),Z3881⟩,⟨Z903,Z1851,(R u57 Z2927 57),(R Z4021 u20 20)⟩,⟨(R u85 Z1159 85),(R u120 Z2057 120),(R u64 Z3276 64),Z4092⟩⟩,⟨⟨Z331,Z1507,(R u110 Z2374 110),Z3707⟩,⟨(R Z666 u69 69),Z1728,(R Z2642 u116 116),(R Z3917 u127 127)⟩,⟨Z971,(R u101 Z1895 101),(R u121 Z2943 121),Z4038⟩,⟨(R u120 Z1224 120),(R (R (R Z2139 u10 10) u44 44) u46 46),Z3339,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4119,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1229,(R u110 Z2144 110),Z3395⟩,⟨Z365,Z1518,Z2385,Z3715⟩,⟨(R Z695 u46 46),Z1750,Z2650,Z3946⟩,⟨(R Z985 u81 81),(R u37 Z1908 37),(R u121 Z2975 121),Z4043⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4138,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2205,Z3489⟩,⟨Z455,Z1557,Z2426,Z3783⟩,⟨Z781,Z1782,(R u120 Z2791 120),Z3969⟩,⟨(R u85 Z1068 85),(R u37 Z1972 37),(R u92 Z3088 92),Z4063⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4160 u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u92 Z1421 92),Z2263,Z3564⟩,⟨(R u12 Z521 12),Z1591,(R u121 Z2516 121),Z3861⟩,⟨Z813,Z1822,(R Z2858 u127 127),Z3999⟩,⟨Z1129,(R u120 Z2043 120),(R u64 Z3219 64),Z4080⟩⟩,⟨⟨Z247,(R u21 Z1452 21),(R u110 Z2361 110),Z3632⟩,⟨(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),(R Z2593 u116 116),(R Z3900 u20 20)⟩,⟨Z929,Z1866,(R u121 Z2932 121),(R Z4026 u20 20)⟩,⟨(R u85 Z1171 85),(R u57 Z2074 57),Z3317,(R Z4101 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4124,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 Z1245 57),(R u110 Z2160 110),Z3436⟩,⟨Z393,Z1530,Z2392,Z3722⟩,⟨Z734,Z1754,(R u37 (R u21 Z2710 21) 37),Z3951⟩,⟨(R u92 Z1023 92),(R u101 Z1932 101),(R u121 Z2979 121),(R Z4049 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4142,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 Z1328 92),Z2219,Z3500⟩,⟨Z505,Z1562,Z2435,Z3794⟩,⟨Z785,Z1796,Z2796,Z3973⟩,⟨(R u21 Z1081 21),(R u101 Z1995 101),(R u57 Z3111 57),Z4067⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4167 u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u92 Z1427 92),(R Z2275 u76 76),Z3572⟩,⟨Z538,Z1606,Z2557,Z3866⟩,⟨(R Z824 u76 76),(R Z1839 u44 44),(R u120 (R Z2908 u116 116) 120),Z4011⟩,⟨(R u21 Z1140 21),Z2048,(R Z3237 u59 59),Z4084⟩⟩,⟨⟨(R Z270 u5 5),(R u85 Z1481 85),(R u110 Z2367 110),Z3652⟩,⟨Z618,(R u101 (R u65 Z1698 65) 101),(R Z2615 u59 59),Z3904⟩,⟨Z936,(R Z1870 u116 116),(R u121 Z2936 121),(R Z4031 u20 20)⟩,⟨Z1213,(R u121 Z2096 121),Z3322,Z4105⟩⟩⟩,⟨⟨⟨⟨Z35,Z4128,Z35,Z35⟩,(R u121 Z1274 121),Z2188,Z3446⟩,⟨Z404,Z1540,Z2401,Z3757⟩,⟨Z759,Z1760,(R u101 (R u85 Z2736 85) 101),Z3959⟩,⟨(R Z1038 u116 116),(R u101 Z1937 101),(R u121 Z3027 121),Z4053⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4147 u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1363 u28 28) u59 59),Z2250,Z3517⟩,⟨Z512,Z1571,(R u110 Z2465 110),Z3830⟩,⟨(R u12 Z794 12),Z1800,Z2823,(R Z3981 u20 20)⟩,⟨(R u85 Z1103 85),(R u101 Z2000 101),Z3158,Z4071⟩⟩,⟨⟨(R u12 Z152 12),(R u92 Z1435 92),(R u110 (R u101 Z2304 101) 110),Z3579⟩,⟨Z555,(R u92 Z1633 92),(R Z2566 u58 58),Z3876⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1844 u44 44),(R u57 Z2924 57),(R Z4018 u20 20)⟩,⟨(R u21 Z1144 21),(R u120 Z2053 120),(R u64 Z3270 64),Z4088⟩⟩,⟨⟨(R Z298 u69 69),Z1500,(R u110 Z2371 110),Z3665⟩,⟨Z647,Z1723,Z2636,Z3909⟩,⟨(R Z959 u20 20),(R u101 Z1889 101),(R u121 Z2940 121),Z4035⟩,⟨Z1219,(R u121 Z2109 121),Z3328,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4133,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1288,(R (R Z2195 u44 44) u59 59),Z3456⟩,⟨(R u65 Z434 65),Z1546,Z2413,Z3764⟩,⟨Z775,Z1771,Z2753,Z3965⟩,⟨(R u85 Z1060 85),Z1958,(R u121 Z3040 121),Z4057⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4156,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u92 Z1369 92),Z2255,Z3524⟩,⟨(R u12 Z517 12),Z1580,(R Z2486 u128 128),Z3841⟩,⟨Z806,Z1813,(R u120 Z2838 120),Z3990⟩,⟨(R u85 Z1109 85),Z2022,(R u110 Z3194 110),Z4076⟩⟩,⟨⟨Z177,(R u92 (R Z1444 u76 76) 92),(R u101 Z2320 101),Z3615⟩,⟨(R Z559 u76 76),(R u92 Z1649 92),(R Z2589 u116 116),Z3883⟩,⟨(R Z906 u20 20),Z1853,(R u57 Z2928 57),(R Z4022 u20 20)⟩,⟨(R u85 Z1166 85),Z2059,(R u64 Z3277 64),Z4097⟩⟩,⟨⟨Z333,Z1511,(R u110 Z2375 110),Z3708⟩,⟨(R Z669 u69 69),Z1729,(R Z2643 u116 116),Z3940⟩,⟨Z972,(R u101 Z1896 101),(R u121 Z2944 121),Z4039⟩,⟨Z1225,(R (R (R (R Z2140 u10 10) u44 44) u46 46) u58 58),Z3341,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4121,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1235,(R u110 Z2154 110),Z3427⟩,⟨Z366,Z1519,Z2388,Z3716⟩,⟨(R (R Z696 u10 10) u46 46),Z1751,Z2655,Z3947⟩,⟨(R u92 Z1017 92),(R u37 Z1909 37),(R u121 Z2976 121),Z4044⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4139,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2206,Z3491⟩,⟨Z492,Z1558,(R Z2429 u127 127),Z3784⟩,⟨(R u12 Z782 12),Z1785,(R u120 Z2792 120),Z3970⟩,⟨(R u85 Z1073 85),(R u101 Z1985 101),(R (R Z3099 u116 116) u128 128),(R Z4064 u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4161 u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u92 Z1422 92),Z2266,Z3566⟩,⟨(R u12 Z522 12),Z1596,(R Z2537 u81 81),Z3862⟩,⟨Z817,Z1828,(R u120 Z2888 120),Z4001⟩,⟨(R u21 Z1130 21),(R u120 Z2045 120),(R u64 Z3220 64),Z4081⟩⟩,⟨⟨Z258,(R u21 Z1461 21),(R u110 Z2362 110),Z3644⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R u37 (R u1 Z1677 1) 37),Z2594,Z3901⟩,⟨(R Z930 u81 81),(R Z1867 u116 116),(R u121 Z2933 121),(R Z4027 u20 20)⟩,⟨Z1180,(R u57 Z2076 57),Z3318,(R Z4102 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4125,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u57 Z1248 57),(R u110 Z2161 110),Z3437⟩,⟨Z401,Z1533,Z2394,Z3724⟩,⟨Z743,Z1755,(R u37 (R u21 Z2716 21) 37),Z3952⟩,⟨Z1027,(R u110 (R u101 Z1933 101) 110),(R u121 Z2980 121),Z4050⟩⟩,⟨⟨⟨Z87,Z4143,Z87,Z87⟩,Z1339,Z2220,Z3501⟩,⟨(R Z506 u76 76),Z1565,(R u64 Z2445 64),Z3821⟩,⟨(R u12 Z788 12),Z1797,Z2797,Z3978⟩,⟨(R u21 Z1082 21),(R u101 Z1996 101),(R u57 Z3118 57),Z4068⟩⟩,⟨⟨Z139,(R u92 Z1429 92),(R u37 Z2291 37),Z3574⟩,⟨Z550,Z1609,(R Z2562 u58 58),Z3868⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1840 u44 44),(R (R u120 Z2909 120) u128 128),Z4013⟩,⟨(R u21 Z1141 21),(R u120 Z2049 120),(R u64 Z3265 64),Z4085⟩⟩,⟨⟨Z287,(R u85 Z1484 85),(R u110 Z2368 110),Z3653⟩,⟨Z621,(R u101 (R u65 Z1703 65) 101),(R Z2616 u59 59),Z3906⟩,⟨Z954,(R u37 Z1875 37),(R u121 Z2937 121),(R Z4032 u20 20)⟩,⟨(R u120 Z1215 120),(R u121 Z2100 121),Z3323,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4130,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u121 Z1277 121),(R (R Z2191 u44 44) u59 59),Z3451⟩,⟨Z405,Z1541,Z2408,Z3759⟩,⟨Z772,Z1761,(R u101 (R u85 Z2742 85) 101),(R Z3960 u127 127)⟩,⟨(R u21 Z1046 21),(R u101 Z1938 101),(R u121 Z3028 121),Z4054⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4151,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1364 u28 28) u59 59),Z2251,Z3519⟩,⟨(R u12 Z513 12),Z1572,(R u110 Z2472 110),Z3833⟩,⟨(R u12 Z795 12),Z1801,Z2824,Z3983⟩,⟨(R u85 Z1104 85),Z2009,(R u64 Z3162 64),Z4072⟩⟩,⟨⟨(R u12 Z156 12),(R u92 Z1438 92),(R u110 (R u101 Z2310 101) 110),Z3602⟩,⟨Z556,(R u92 Z1637 92),Z2577,Z3879⟩,⟨Z883,Z1846,(R u57 Z2925 57),(R Z4019 u20 20)⟩,⟨Z1154,(R u120 Z2054 120),(R u64 Z3271 64),Z4089⟩⟩,⟨⟨Z300,Z1501,(R u110 Z2372 110),Z3668⟩,⟨Z656,Z1726,Z2639,Z3915⟩,⟨Z967,(R u101 Z1890 101),(R u121 Z2941 121),Z4036⟩,⟨(R u120 Z1221 120),Z2117,Z3331,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4134,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1309 u10 10) u28 28),(R Z2196 u59 59),Z3458⟩,⟨(R u65 Z440 65),Z1547,Z2415,Z3774⟩,⟨Z776,Z1773,Z2770,Z3966⟩,⟨(R u85 Z1062 85),(R u37 Z1959 37),(R u121 Z3041 121),Z4058⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4157,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u92 Z1372 92),Z2257,Z3525⟩,⟨(R u12 Z518 12),Z1582,Z2488,Z3854⟩,⟨Z807,Z1814,(R u120 Z2839 120),Z3993⟩,⟨(R u85 Z1111 85),Z2026,(R u110 Z3204 110),Z4077⟩⟩,⟨⟨Z183,(R u92 (R Z1445 u76 76) 92),(R u110 Z2356 110),Z3618⟩,⟨(R Z562 u76 76),(R Z1656 u128 128),(R Z2590 u116 116),Z3885⟩,⟨Z922,Z1857,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4023 u20 20)⟩,⟨(R u85 Z1167 85),Z2064,(R u64 Z3280 64),Z4098⟩⟩,⟨⟨Z334,Z1512,(R u110 Z2377 110),Z3710⟩,⟨Z671,Z1732,(R Z2644 u116 116),(R Z3943 u20 20)⟩,⟨Z980,(R u101 Z1898 101),(R u121 Z2945 121),Z4040⟩,⟨(R u120 Z1226 120),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3372,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4122,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 Z1239 57),(R u110 Z2156 110),Z3432⟩,⟨Z375,Z1524,Z2389,Z3718⟩,⟨(R (R Z697 u10 10) u46 46),Z1752,Z2661,Z3949⟩,⟨Z1018,(R u37 Z1912 37),(R u121 Z2977 121),Z4047⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4140 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u92 Z1316 92),Z2217,Z3495⟩,⟨Z495,Z1559,(R Z2432 u127 127),Z3786⟩,⟨(R u12 Z783 12),Z1787,(R u120 Z2793 120),Z3971⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1986 101),Z3105,Z4065⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4165,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u92 Z1424 92),(R Z2271 u76 76),Z3569⟩,⟨Z531,(R Z1601 u127 127),Z2541,Z3863⟩,⟨Z819,Z1831,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z4003⟩,⟨(R u21 Z1131 21),Z2046,(R u64 Z3221 64),Z4082⟩⟩,⟨⟨Z261,(R u21 Z1467 21),(R u110 Z2365 110),Z3649⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R u37 (R u1 Z1678 1) 37),Z2598,Z3902⟩,⟨(R Z931 u81 81),(R Z1868 u116 116),(R u121 Z2934 121),(R Z4028 u20 20)⟩,⟨Z1182,(R u57 Z2080 57),Z3319,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4126,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1251 57),Z2167,Z3439⟩,⟨Z402,Z1536,Z2398,Z3735⟩,⟨Z747,Z1758,(R u37 (R u21 Z2719 21) 37),Z3953⟩,⟨(R u92 Z1029 92),(R u101 Z1934 101),(R u121 Z2981 121),Z4051⟩⟩,⟨⟨⟨Z88,Z4145,Z88,Z88⟩,Z1341,Z2221,Z3505⟩,⟨(R Z508 u76 76),Z1566,(R (R Z2457 u44 44) u46 46),Z3823⟩,⟨(R u12 Z789 12),Z1798,Z2804,Z3979⟩,⟨(R u21 Z1084 21),(R u101 Z1997 101),(R u121 Z3137 121),Z4069⟩⟩,⟨⟨Z141,(R u92 Z1431 92),(R u37 Z2296 37),Z3575⟩,⟨Z551,(R u64 Z1622 64),(R Z2563 u58 58),Z3874⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1842 u44 44),(R (R u120 (R Z2910 u116 116) 120) u128 128),(R Z4015 u127 127)⟩,⟨(R u21 Z1142 21),Z2050,(R u64 Z3267 64),Z4086⟩⟩,⟨⟨Z288,(R u85 Z1487 85),(R u110 Z2369 110),Z3656⟩,⟨Z622,(R u101 (R u65 Z1704 65) 101),(R Z2618 u59 59),Z3907⟩,⟨Z956,(R u37 Z1879 37),(R u121 Z2938 121),(R (R Z4033 u20 20) u127 127)⟩,⟨(R u120 Z1217 120),(R u121 Z2102 121),Z3325,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4131,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1280 121),(R (R Z2193 u44 44) u59 59),Z3452⟩,⟨Z406,Z1542,Z2409,Z3762⟩,⟨Z773,Z1763,(R u101 (R u85 Z2745 85) 101),(R Z3963 u20 20)⟩,⟨(R u21 Z1050 21),(R u110 (R u101 Z1939 101) 110),(R u121 Z3029 121),Z4055⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4152,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1365 u28 28) u59 59),Z2252,Z3521⟩,⟨(R u12 Z515 12),Z1573,(R u110 Z2474 110),Z3835⟩,⟨(R u12 Z796 12),Z1808,Z2826,Z3985⟩,⟨(R u85 Z1106 85),Z2011,(R u64 Z3173 64),Z4073⟩⟩,⟨⟨(R u12 Z159 12),(R u92 (R Z1441 u76 76) 92),(R u110 (R u101 Z2311 101) 110),Z3610⟩,⟨Z557,(R u92 Z1643 92),Z2586,Z3880⟩,⟨Z901,Z1849,(R u57 Z2926 57),(R Z4020 u20 20)⟩,⟨(R u85 Z1156 85),(R u120 Z2056 120),(R u64 Z3274 64),Z4090⟩⟩,⟨⟨(R Z326 u5 5),Z1506,(R u110 Z2373 110),Z3670⟩,⟨Z660,Z1727,(R Z2641 u116 116),Z3916⟩,⟨Z969,(R u101 Z1894 101),(R u121 Z2942 121),Z4037⟩,⟨(R u120 Z1223 120),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3337,(R Z4113 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4135,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1310 u28 28) u58 58),Z2198,Z3465⟩,⟨(R u65 Z446 65),Z1550,Z2417,Z3776⟩,⟨Z777,Z1774,Z2771,Z3967⟩,⟨(R u85 Z1064 85),(R u37 Z1961 37),Z3052,Z4059⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4158,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1381,Z2260,Z3540⟩,⟨(R u12 Z519 12),Z1585,(R u57 Z2490 57),Z3858⟩,⟨Z811,Z1817,(R u120 Z2842 120),Z3995⟩,⟨(R u85 Z1112 85),Z2029,(R Z3206 u128 128),(R Z4078 u127 127)⟩⟩,⟨⟨Z186,Z1447,(R u110 Z2358 110),Z3619⟩,⟨(R u12 Z570 12),Z1659,(R Z2591 u116 116),Z3886⟩,⟨Z924,Z1859,(R u121 Z2930 121),(R Z4024 u20 20)⟩,⟨(R u85 Z1168 85),(R u57 Z2067 57),(R u64 Z3283 64),Z4099⟩⟩,⟨⟨Z335,Z1513,(R u110 Z2379 110),Z3712⟩,⟨(R (R Z693 u10 10) u46 46),Z1735,(R Z2645 u116 116),Z3944⟩,⟨Z982,(R u101 (R Z1904 u69 69) 101),(R u121 Z2973 121),Z4041⟩,⟨(R u120 Z1227 120),(R (R (R Z2142 u10 10) u46 46) u58 58),Z3375,Z4117⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
