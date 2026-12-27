import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (lf 286725) (lf 12953460905) (lf 15504023779) (lf 3178881)) (node (lf 10134659219) (lf 139101174472861) (lf 13429720636300764741676) (lf 11275165736)) (node (lf 52231030431767) (lf 12027664488512367419398) (lf 2056411) (lf 138552693194836)) (node (lf 10920940888539839889416) (lf 696339) (lf 3408183) (lf 10920940888539839889416))) (node (node (lf 13221568645) (lf 170427993604118) (lf 1612349146718330950) (lf 100066027552796)) (node (lf 14295670933) (lf 12953575607) (lf 1958095) (lf 105565330604086)) (node (lf 88521357631633) (lf 12101532530700077006856) (lf 8389599329) (lf 136354743648356)) (node (lf 128655344124076) (lf 119311441649815) (lf 3457353) (lf 128655344124076))) (node (node (lf 7305658333200028598407) (lf 16711688373) (lf 66527500755017) (lf 116558836432926)) (node (lf 118209782145171) (lf 12953575585) (lf 2007219) (lf 123158187999296)) (node (lf 29140078370853) (lf 1925339) (lf 3547567) (lf 29140078370853)) (node (lf 3288719399) (lf 123709622493385) (lf 3514795) (lf 3288719399))) (node (node (lf 86321394720901) (lf 33539064504349) (lf 136904835899593) (lf 15033172003)) (node (lf 120409073901723) (lf 125907840344261) (lf 16443416757) (lf 16913031292)) (node (lf 56628003282983) (lf 14027448463) (lf 3162411) (lf 56628003282983)) (node (lf 35737416622121) (lf 53332555702301) (lf 3285391) (lf 35737416622121)))) (node (node (node (lf 1204357) (lf 1482805) (lf 1603340847951945764) (lf 92368640737296)) (node (lf 29139004465171) (lf 7084401006900703232156) (lf 15906676909) (lf 100067638165556)) (node (lf 7010483411371519295630) (lf 127007083520135) (lf 1711436585126035516) (lf 14362173526)) (node (lf 11879653543) (lf 1744981) (lf 3391803) (lf 11879653543))) (node (node (lf 13221798021) (lf 16577388711) (lf 1612349146650951718) (lf 117658213859356)) (node (lf 30238650327059) (lf 12819325111) (lf 16040911023) (lf 117659958689846)) (node (lf 15100813471) (lf 8560262142083443769480) (lf 211114555015232) (lf 136354877866086)) (node (lf 4094009381) (lf 1108004270018969750) (lf 3195211) (lf 4094009381))) (node (node (lf 40134925950983) (lf 2040001) (lf 66527500738601) (lf 126454441230366)) (node (lf 1319061) (lf 1630403) (lf 2056419) (lf 15772155968)) (node (lf 55528088969221) (lf 7315497029) (lf 3178773) (lf 55528088969221)) (node (lf 3154436111) (lf 14564368585) (lf 3457381) (lf 3154436111))) (node (node (lf 17043571204103) (lf 68723839311925) (lf 15638012073) (lf 16643981347)) (node (lf 85837127663781805736280084) (lf 125908377247941) (lf 2023655) (lf 125357748158536)) (node (lf 56628540203047) (lf 53331750395977) (lf 3309867) (lf 56628540203047)) (node (lf 35737416605713) (lf 53332690034719) (lf 3375481) (lf 35737416605713)))) (node (node (node (lf 1597587) (lf 1387141674136010772) (lf 9003074085041039229124) (lf 117657408552976)) (node (lf 46732801122309) (lf 35738356244511) (lf 139104127590573) (lf 116560312827956)) (node (lf 1318945) (lf 8486430125394151096454) (lf 139105000063164) (lf 125359358771296)) (node (lf 368675) (lf 134154915848388) (lf 3440961) (lf 368675))) (node (node (lf 2617434119) (lf 1499317) (lf 9076870068535266394278) (lf 136349911810076)) (node (lf 47832446984199) (lf 7084410014100092207262) (lf 130857723298000) (lf 12214689846)) (node (lf 15100813469) (lf 1695949) (lf 3195139) (lf 16912449643)) (node (lf 11879686309) (lf 136903762043093) (lf 3391821) (lf 11879686309))) (node (node (lf 9731907717) (lf 12819341499) (lf 128108608659657) (lf 11274616867)) (node (lf 17044376608787) (lf 55530505183301) (lf 16712114405) (lf 14228676692)) (node (lf 88255274378863047984037892) (lf 15906480325) (lf 3490079) (lf 88255274378863047984037892)) (node (lf 91277957943850287122137102) (lf 16711950553) (lf 3424615) (lf 91277957943850287122137102))) (node (node (lf 96217938927759) (lf 68723570810909) (lf 909419) (lf 105564391079976)) (node (lf 103914386186381) (lf 8412634141899923931268) (lf 16577650871) (lf 138551887888456)) (node (lf 127005338427527) (lf 15101206735) (lf 3211569) (lf 127005338427527)) (node (lf 11879702697) (lf 1843297) (lf 3473785) (lf 11879702697)))) (node (node (node (lf 2483200005) (lf 9002857884217955877012) (lf 9003074083391570215076) (lf 138548129792016)) (node (lf 10537312389) (lf 34638576148511) (lf 1648378493627121710) (lf 126455917625396)) (node (lf 53328528793617) (lf 40136939708425) (lf 16779231422) (lf 136354475212896)) (node (lf 1532077) (lf 134154714382484) (lf 3293509) (lf 1532077))) (node (node (lf 13355835527) (lf 16711606441) (lf 1908841) (lf 98966650126366)) (node (lf 10671546503) (lf 4362592305) (lf 129757943038128) (lf 13087801408)) (node (lf 15101075617) (lf 1695939) (lf 3293443) (lf 15101075617)) (node (lf 15906218149) (lf 15101272279) (lf 3359063) (lf 15906218149))) (node (node (lf 1155085) (lf 16845856923) (lf 136904835915945) (lf 1597475)) (node (lf 120407194837147) (lf 55531042021381) (lf 16980549845) (lf 15436636262)) (node (lf 1026915284316102788) (lf 7449731143) (lf 3408169) (lf 1026915284316102788)) (node (lf 16040452263) (lf 53332555817045) (lf 3178861) (lf 16040452263))) (node (node (lf 6493974569610265067656) (lf 139100906021021) (lf 2056427) (lf 117659019165736)) (node (lf 846764701413228684) (lf 47833655336967) (lf 1121531563521933528) (lf 126458065109076)) (node (lf 1384489) (lf 15101206729) (lf 3473717) (lf 1384489)) (node (lf 11879686313) (lf 15101264032) (lf 3219847) (lf 11879686313))))) (node (node (node (node (lf 286739) (lf 12953460881) (lf 1053968771944571074) (lf 3211649)) (node (lf 10403094675) (lf 139100905971885) (lf 13429788191944845393964) (lf 15771959336)) (node (lf 86441664369572614550798358) (lf 118211393167559) (lf 2056379) (lf 123159664394326)) (node (lf 10920940892388331929608) (lf 745559) (lf 3473719) (lf 10920940892388331929608))) (node (node (lf 13221601413) (lf 1396149973036613654) (lf 1612349146718330918) (lf 105563585773596)) (node (lf 117108525670533) (lf 106115691307167) (lf 1958063) (lf 13087719478)) (node (lf 106113677910173) (lf 114912455614661) (lf 8389599297) (lf 138553766936676)) (node (lf 3288703013) (lf 135254427492550) (lf 3490121) (lf 3288703013))) (node (node (lf 1122313) (lf 1482921) (lf 66527500754985) (lf 117658348077086)) (node (lf 118208171532423) (lf 12953559201) (lf 2056439) (lf 125357211287616)) (node (lf 55528357437477) (lf 1053962173398220994) (lf 3383707) (lf 55528357437477)) (node (lf 4228259887) (lf 136904298930389) (lf 3539297) (lf 4228259887))) (node (node (lf 95117487743109) (lf 68723570860085) (lf 136904835899561) (lf 15301640227)) (node (lf 837756402579759250) (lf 125908377215173) (lf 2040055) (lf 116561655005256)) (node (lf 30239321546759) (lf 16040714439) (lf 3195179) (lf 30239321546759)) (node (lf 35737416622097) (lf 68725987057693) (lf 3309935) (lf 35737416622097)))) (node (node (node (lf 1597573) (lf 169328817643556) (lf 1603338648727093284) (lf 98965710602256)) (node (lf 46732801122323) (lf 9298023808194401632412) (lf 16980484301) (lf 105565196386356)) (node (lf 855771900802187414) (lf 127008023109831) (lf 139105000128748) (lf 15772336214)) (node (lf 11879653541) (lf 6241820693) (lf 3277119) (lf 11879653541))) (node (node (lf 1105927) (lf 105015642742935) (lf 128108608413863) (lf 123155772080156)) (node (lf 47832446984211) (lf 12819325087) (lf 16040960209) (lf 123157516910646)) (node (lf 106113677910161) (lf 8560262142083443753096) (lf 211114554818624) (lf 138553901154406)) (node (lf 7315234853) (lf 135254360244374) (lf 3244363) (lf 7315234853))) (node (node (lf 40134926016521) (lf 2039977) (lf 57731139051561) (lf 15771877406)) (node (lf 1220745) (lf 1859779) (lf 2056371) (lf 136352327729216)) (node (lf 55528894341157) (lf 100344827939109294114897932) (lf 3277077) (lf 55528894341157)) (node (lf 7449468967) (lf 16711885013) (lf 3539301) (lf 7449468967))) (node (node (lf 25840603766799) (lf 68723839311901) (lf 136904835670185) (lf 16912449571)) (node (lf 85837127663781805736230924) (lf 117111747289221) (lf 2023639) (lf 126457259802696)) (node (lf 56628540137479) (lf 44535388905489) (lf 3391789) (lf 56628540137479)) (node (lf 35737416572945) (lf 53332690001951) (lf 3408249) (lf 35737416572945)))) (node (node (node (lf 106662426886276) (lf 1387141674136010772) (lf 9003074085041039229092) (lf 125353990062096)) (node (lf 10182981046450943836164) (lf 35738356211759) (lf 139104127393965) (lf 117659824472116)) (node (lf 18144022470673) (lf 8486466154191170060422) (lf 139104597409980) (lf 126458870415456)) (node (lf 385059) (lf 118761551593620) (lf 3178821) (lf 385059))) (node (node (lf 4764917767) (lf 12953510057) (lf 9076843046387410583718) (lf 138548935098396)) (node (lf 10256777031044682629126) (lf 1581121) (lf 130857723297968) (lf 15772074038)) (node (lf 123708011454621) (lf 1679555) (lf 3227907) (lf 16913358972)) (node (lf 12685025453) (lf 14564384981) (lf 3391829) (lf 12685025453))) (node (node (lf 13490004101) (lf 12685107355) (lf 16712016103) (lf 12080021539)) (node (lf 32437673631771) (lf 55531042054213) (lf 16712114389) (lf 14362894422)) (node (lf 125905692598437) (lf 13758931085) (lf 3227941) (lf 125905692598437)) (node (lf 11879702695) (lf 16711885001) (lf 3457383) (lf 11879702695))) (node (node (lf 113810124972175) (lf 106115557187741) (lf 1941739) (lf 13087604776)) (node (lf 103914654638229) (lf 1630279) (lf 2039929) (lf 117661971955796)) (node (lf 819750800968704134) (lf 14027432137) (lf 3260721) (lf 819750800968704134)) (node (lf 106114751783057) (lf 6510321745) (lf 3506553) (lf 106114751783057)))) (node (node (node (lf 4630683653) (lf 1499191) (lf 9003074085041038983332) (lf 86871887822876)) (node (lf 14295474325) (lf 34638307647519) (lf 1958119) (lf 15772057652)) (node (lf 35736342732817) (lf 12101532530700077023300) (lf 16779165886) (lf 138553498501216)) (node (lf 1925293) (lf 1761367) (lf 3211591) (lf 1925293))) (node (node (lf 11208417415) (lf 2039991) (lf 66527500755045) (lf 100066161770526)) (node (lf 14429708439) (lf 11806208975238779502624) (lf 2023669) (lf 109964048269376)) (node (lf 303139) (lf 1794255) (lf 3326211) (lf 303139)) (node (lf 15906349229) (lf 136903762043081) (lf 3490135) (lf 15906349229))) (node (node (lf 15944059559941) (lf 9224227824150620029082) (lf 16712016101) (lf 13422362659)) (node (lf 120407060603027) (lf 11953868503918762827780) (lf 16980549813) (lf 1597547)) (node (lf 1026919682631049348) (lf 5302181903) (lf 3424553) (lf 1026919682631049348)) (node (lf 12819226767) (lf 53332555767885) (lf 3244397) (lf 12819226767))) (node (node (lf 7674638256168252850316) (lf 139101174472885) (lf 1941613) (lf 123156577386536)) (node (lf 846764701413179532) (lf 56629748359175) (lf 2072827) (lf 14227955796)) (node (lf 22542605918217) (lf 15101206673) (lf 3506485) (lf 22542605918217)) (node (lf 106114751766673) (lf 15101198496) (lf 3375485) (lf 106114751766673))))) (node (node (node (node (lf 1161947396767268868) (lf 12282405043) (lf 1876069) (lf 3342721)) (node (lf 10403111059) (lf 139100905971869) (lf 16980484325) (lf 136350717116456)) (node (lf 86441664369572614550765582) (lf 127008023060679) (lf 2072701) (lf 125358687682646)) (node (lf 10920940892388331913224) (lf 712723) (lf 3506487) (lf 10920940892388331913224))) (node (node (lf 11074183301) (lf 12819292327) (lf 1612345848116068390) (lf 13087506460)) (node (lf 117110136348821) (lf 12953575599) (lf 16040714415) (lf 109963377180726)) (node (lf 10805829777) (lf 119311039013061) (lf 8389402689) (lf 15435915366)) (node (lf 4094042157) (lf 118761685827734) (lf 3539273) (lf 4094042157))) (node (node (lf 22541129293831) (lf 2039989) (lf 57731273269289) (lf 123155906297886)) (node (lf 118209782145159) (lf 869299194305052832) (lf 2023651) (lf 126456722931776)) (node (lf 29139809902597) (lf 1679437) (lf 3457287) (lf 29139809902597)) (node (lf 7449485359) (lf 15101272277) (lf 3375461) (lf 7449485359))) (node (node (lf 95118293082253) (lf 35738221977645) (lf 16712016073) (lf 15435874339)) (node (lf 981886983818403986) (lf 117111478853765) (lf 16712130791) (lf 117661166649416)) (node (lf 56628540153895) (lf 1071971074416623758) (lf 3244331) (lf 56628540153895)) (node (lf 35737416605737) (lf 68725718556701) (lf 3482023) (lf 35737416605737)))) (node (node (node (lf 1204359) (lf 169328817643540) (lf 13134568226422339960868) (lf 100065222246416)) (node (lf 29139004465157) (lf 1564735) (lf 16980484269) (lf 13087703092)) (node (lf 855771900802154638) (lf 127008023044231) (lf 1139548161054703804) (lf 136353804124246)) (node (lf 15637749925) (lf 51132995510293) (lf 3375425) (lf 15637749925))) (node (node (lf 4764803079) (lf 9076653868811560468630) (lf 131407143297191) (lf 125354795368476)) (node (lf 30238650327047) (lf 12819292335) (lf 16040960177) (lf 125356540198966)) (node (lf 10805813393) (lf 647245) (lf 3162371) (lf 16643981419)) (node (lf 7315365933) (lf 123709622509781) (lf 3293515) (lf 7315365933))) (node (node (lf 13490004103) (lf 4228358203) (lf 66527500509225) (lf 136350046027806)) (node (lf 1777813) (lf 1613893) (lf 1126035163149254834) (lf 138551351017536)) (node (lf 55528894275589) (lf 14027432133) (lf 3277079) (lf 55528894275589)) (node (lf 4228243471) (lf 136904298930377) (lf 3359079) (lf 4228243471))) (node (node (lf 43432789811215) (lf 33538661785629) (lf 9150634525732254580904) (lf 98967321215016)) (node (lf 88521223397525) (lf 125908377182341) (lf 2023607) (lf 15772221512)) (node (lf 127005338443943) (lf 53331750363153) (lf 3440943) (lf 127005338443943)) (node (lf 11215841098488869093392) (lf 52232909938719) (lf 3424633) (lf 11215841098488869093392)))) (node (node (node (lf 1409359877) (lf 12685058213) (lf 8707908163813707907236) (lf 15771762704)) (node (lf 10537312403) (lf 35738356211743) (lf 9298226494919463764140) (lf 123157382692916)) (node (lf 35736342749213) (lf 8486466157489704943750) (lf 16779231470) (lf 15033262176)) (node (lf 10994736881380318609442) (lf 134154915848340) (lf 3227973) (lf 10994736881380318609442))) (node (node (lf 79187223900077411688054791) (lf 1581239) (lf 9076870068535266164902) (lf 10603487262)) (node (lf 10671546515) (lf 35738356260913) (lf 130857723101360) (lf 136351656640566)) (node (lf 12953329809) (lf 1794253) (lf 3252619) (lf 138555109113976)) (node (lf 15906250925) (lf 123709622509769) (lf 3490133) (lf 15906250925))) (node (node (lf 11342585993) (lf 12819325107) (lf 15638257865) (lf 12214255651)) (node (lf 50029859676187) (lf 46734143692805) (lf 16712114357) (lf 15033983072)) (node (lf 125906229502117) (lf 5436465223) (lf 3309861) (lf 125906229502117)) (node (lf 12819243183) (lf 1794139) (lf 3506535) (lf 12819243183))) (node (node (lf 927837191354318991) (lf 139101174472891) (lf 1958123) (lf 109962437656616)) (node (lf 720662262378037388) (lf 56630151028807) (lf 25233924200) (lf 123159530176596)) (node (lf 1035927981531660455) (lf 15101206733) (lf 3375413) (lf 1035927981531660455)) (node (lf 12953460911) (lf 12986944728738600452128) (lf 3539321) (lf 12953460911)))) (node (node (node (lf 4630814725) (lf 170428463505446) (lf 1892455) (lf 10469269532)) (node (lf 12147925125) (lf 11732417495893935505438) (lf 16040911055) (lf 136351522422836)) (node (lf 53330676293661) (lf 12101532526851584983048) (lf 16510730430) (lf 126459138850916)) (node (lf 1532079) (lf 5839052823) (lf 3375433) (lf 1532079))) (node (node (lf 13355901063) (lf 12953493673) (lf 57731273498697) (lf 105563719991326)) (node (lf 14429642887) (lf 12953575613) (lf 2056437) (lf 116561118134336)) (node (lf 319523) (lf 1925327) (lf 3350935) (lf 319523)) (node (lf 15906218125) (lf 14564384969) (lf 3318163) (lf 15906218125))) (node (node (lf 24740957921293) (lf 1548349) (lf 15638241481) (lf 14227767331)) (node (lf 120409073885339) (lf 11953940561512800755716) (lf 16443547861) (lf 1925315)) (node (lf 1368103) (lf 14027448519) (lf 3457321) (lf 1368103)) (node (lf 16040583343) (lf 68725987057749) (lf 3162479) (lf 16040583343))) (node (node (lf 7674638256168252833928) (lf 106115557073053) (lf 68726792429645) (lf 125355600674856)) (node (lf 1302559) (lf 56630687948871) (lf 16980599003) (lf 15772319828)) (node (lf 26940786647049) (lf 712789) (lf 3522869) (lf 26940786647049)) (node (lf 12953460909) (lf 123709555343520) (lf 3416479) (lf 12953460909))))) (node (node (node (node (lf 1106053) (lf 12550840499) (lf 1603340847951945796) (lf 9663963152)) (node (lf 1220629) (lf 139100905906333) (lf 15906676941) (lf 138549740404776)) (node (lf 88521357615255) (lf 118210990497927) (lf 68726792364093) (lf 126458199326806)) (node (lf 97318121824421) (lf 745491) (lf 3522871) (lf 97318121824421))) (node (node (lf 13221666949) (lf 12819292311) (lf 13208364209916567142438) (lf 116558702215196)) (node (lf 1237015) (lf 12953575583) (lf 16040911055) (lf 116560447045686)) (node (lf 12953329823) (lf 8560262138234951729288) (lf 8120967233) (lf 15772467302)) (node (lf 3288702989) (lf 135254427492502) (lf 3162443) (lf 3288702989))) (node (node (lf 40133315338247) (lf 1581225) (lf 66527500738633) (lf 125354929586206)) (node (lf 1319063) (lf 1614019) (lf 2023603) (lf 12885778496)) (node (lf 55528894308389) (lf 5436448837) (lf 3293455) (lf 55528894308389)) (node (lf 4228243495) (lf 136903762026697) (lf 3391845) (lf 4228243495))) (node (node (lf 95118293049477) (lf 35738221977629) (lf 16712016041) (lf 1925155)) (node (lf 981886983952621714) (lf 125907571875973) (lf 16712130775) (lf 123158724870216)) (node (lf 56627600613383) (lf 1712209) (lf 3260715) (lf 56627600613383)) (node (lf 26941055115281) (lf 68725718491165) (lf 3252619) (lf 26941055115281)))) (node (node (node (lf 1597575) (lf 169328347742228) (lf 130307497435301) (lf 13087408144)) (node (lf 46732801187861) (lf 35738356244535) (lf 15906480301) (lf 109963242962996)) (node (lf 855771350710796430) (lf 7896134315035445444742) (lf 139105000128700) (lf 138552827412566)) (node (lf 8560081976655523119240) (lf 1531274456545656852) (lf 3408193) (lf 8560081976655523119240))) (node (node (lf 4764852231) (lf 12953510069) (lf 9076870068535266394310) (lf 126454307012636)) (node (lf 47832447049751) (lf 12819226783) (lf 16040927441) (lf 126456051843126)) (node (lf 12953329821) (lf 1486246157188972620) (lf 3187075) (lf 16644923512)) (node (lf 90673421238059478307602444) (lf 119311441764553) (lf 3342667) (lf 90673421238059478307602444))) (node (node (lf 110512261111943) (lf 1414164371881811994) (lf 15638257893) (lf 138549069316126)) (node (lf 972865490509791368) (lf 46734412161093) (lf 16980582645) (lf 13423370312)) (node (lf 88253503491431971867082756) (lf 15906513101) (lf 3490077) (lf 88253503491431971867082756)) (node (lf 7449600047) (lf 15101272265) (lf 3408231) (lf 7449600047))) (node (node (lf 9961593105863934074886) (lf 68723570810925) (lf 893035) (lf 100066832859176)) (node (lf 103914654638235) (lf 7822338331541218279556) (lf 16577781975) (lf 136352864600136)) (node (lf 127004935774343) (lf 14027448521) (lf 3178801) (lf 127004935774343)) (node (lf 11215908654132681342992) (lf 52232641437727) (lf 3449251) (lf 11215908654132681342992)))) (node (node (node (lf 4630585349) (lf 12685058197) (lf 9003056068993060733092) (lf 136349106503696)) (node (lf 14295408787) (lf 35738356146207) (lf 1957999) (lf 125356405981236)) (node (lf 53328528793629) (lf 1646665) (lf 137455464202430) (lf 15772418144)) (node (lf 1433773) (lf 1098997070629994644) (lf 3260741) (lf 1433773))) (node (node (lf 13355786375) (lf 1499305) (lf 9076870067985174806694) (lf 92369580261406)) (node (lf 14429642899) (lf 4362592317) (lf 130857454665904) (lf 138550679928886)) (node (lf 15100813457) (lf 1925325) (lf 3260675) (lf 15100813457)) (node (lf 12684992677) (lf 136904298930391) (lf 3539285) (lf 12684992677))) (node (node (lf 13490266249) (lf 12819325083) (lf 15638257833) (lf 12885426211)) (node (lf 102815008792731) (lf 55530236715013) (lf 16980549861) (lf 15302418532)) (node (lf 810742502202318980) (lf 7449747535) (lf 3375401) (lf 810742502202318980)) (node (lf 12819226791) (lf 16779010202) (lf 3539303) (lf 12819226791))) (node (node (lf 927837191354310790) (lf 139100906021045) (lf 1925347) (lf 116559507521576)) (node (lf 846764701413228692) (lf 56630687899719) (lf 16712114409) (lf 125358553464916)) (node (lf 1035927981531652230) (lf 14027432081) (lf 3391797) (lf 1035927981531652230)) (node (lf 11879702673) (lf 15101264080) (lf 3187075) (lf 11879702673)))) (node (node (node (lf 11074084997) (lf 170428463505430) (lf 57731273252903) (lf 92369446043676)) (node (lf 14295408773) (lf 12953575611) (lf 16040911023) (lf 138550545711156)) (node (lf 10805829789) (lf 12101532530700077023240) (lf 137455464202430) (lf 15772450916)) (node (lf 1925295) (lf 1540282755446259734) (lf 3408201) (lf 1925295))) (node (node (lf 13356032135) (lf 1581237) (lf 57731273498665) (lf 109961766567966)) (node (lf 14429905047) (lf 12953575601) (lf 2007267) (lf 117660629778496)) (node (lf 1351717) (lf 1794243) (lf 3514795) (lf 1351717)) (node (lf 1433647) (lf 16711885015) (lf 3490145) (lf 1433647))) (node (node (lf 42333143965709) (lf 35738222026805) (lf 15638241449) (lf 14362001443)) (node (lf 120407194820755) (lf 11953940565911115702276) (lf 16443547829) (lf 16644595832)) (node (lf 30239724216359) (lf 16040730831) (lf 3522857) (lf 30239724216359)) (node (lf 1450033) (lf 53332555767837) (lf 3211631) (lf 1450033))) (node (node (lf 1543675923) (lf 139101174472877) (lf 68726792429613) (lf 126455112319016)) (node (lf 34636696870935) (lf 56630687883271) (lf 16980598971) (lf 136353669906516)) (node (lf 10920940892388331929636) (lf 745557) (lf 3359031) (lf 10920940892388331929636)) (node (lf 11879686289) (lf 123709555343520) (lf 3383707) (lf 11879686289))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7e14f82a50341 0x14422e3c5fd0b8d 0xe8a288c513097a 0x17fc2dc451389d6) (w 0x1cde2ff857e8b73 0xab428b81d90459 0x144413c82870342 0x105425f841a845b)) (q (w 0x121401382f0882b 0x13f42858391072a 0x20c071441b89b2 0x94c073408381da) (w 0xe52076c0f501f6 0x2bc10f40f589b2 0x1cee27d850a8e73 0x13ac1d3473d89b2))) (q (q (w 0x5da3a0c0bb0e7f 0x19c2112c1d7044a 0x1cea3a1c6cb0496 0x121434b473b899e) (w 0x136c39a47458d3e 0x130c285474789aa 0xf2c1e986e28e93 0x1bbc1e486fe8e97)) (q (w 0xf24348474b8e96 0x13ec287474d8d1e 0x1d4605083948e9f 0x1d0a3a9c5fd0b1d) (w 0x17e42d447558492 0x1d5412386848eaf 0xde41fb47438e86 0x19dc1e2867a8eab)))) (q (q (q (w 0x1d6e26d874e8eb3 0x133c27c475d84f6 0x1d8626984f88ebf 0x1d8e12182450d09) (w 0x1d9627d82830a1d 0x1d9e37383c90de9 0x1d9c1e783c50dc5 0x1b9c1de87028ecf)) (q (w 0xee41e786e48ed3 0xc1c02047698ed2 0x1dae15385188083 0x16ca3b6c7370ae9) (w 0x121420845b38bfa 0x1aec1e486bc8edf 0x19c411b86a08ee3 0x16fe2e085be8ee7))) (q (q (w 0x1d4e15d87530aed 0x1a723bac3050751 0x1d8e3b1866d0496 0x1d423bbc4fb0a19) (w 0x10ec388475189c2 0x1dee39b858c8ef3 0x1cf23bec6fd053d 0x72410e477f8916)) (q (w 0x15fc10e41c9839a 0x15fe1bc83fe839b 0x135626a84cf0d3d 0x153a3c0c4850a21) (w 0x136437f453f8a7e 0x1364348454f899e 0x16f42d6478389b6 0x1e160ca832f0ad2))))) (q (q (q (q (w 0x12ca3c3c3070025 0x136428747898946 0x1e3612e850e8f17 0x1e3e2bb85fd0bd5) (w 0x1e4614284db0a1d 0x4a3c9c5fd0aed 0x122c28846df8dbe 0xef41e9870c8f2b)) (q (w 0x1bbc1df86e48f2f 0xaa40d047978f2e 0x1e66271875e8553 0x1a2a2dac5c10b69) (w 0x1e1a3cdc6950272 0x4e435f47878592 0x4bc360479d8e06 0x11ec288479f8262))) (q (q (w 0x17b62f785ec8f43 0x17323d1c12907f1 0x1e9e2e287a58bfe 0x13f41eb47a9884a) (w 0x15a62b481948f57 0xff23d6c4d90e9d 0xd4425847af8252 0x8b4260850a8f63)) (q (w 0x36e06d83d6845b 0x1a42260c3e301d5 0x91434447b3848a 0x8ec35347b58476) (w 0x15dc2fe85588f6f 0x156c2f785908aef 0x1eee17184168f73 0x177a3dec3c709f1)))) (q (q (q (w 0x13e23abc32f0eae 0x13ec28a47bf89ca 0x1f0e2f385328f83 0x6823e2c0050aca) (w 0x17bc2ad42838506 0xa0e13b82828ab7 0xcbc00287c30b55 0x1f1e06c83d68f87)) (q (w 0x1f2613c82870341 0x14ea3e5c1470815 0x17042dd453b8a7a 0x5fa2ddc5850a7b) (w 0x13f426647cd828e 0x51c225840a8f9f 0x1b0c16986ba8fa3 0xd7424783428fa7))) (q (q (w 0x1f5616484b70966 0x6d625b81b50961 0x1f5e26983b109f1 0x12522ddc5bb073d) (w 0x5ca3ecc4b1036a 0x6820c4c1d30312 0xd7425b47db8a06 0x168a3efc30f0fbb)) (q (w 0x14cc00247e18b82 0x150c0e645338a6a 0x14d62688410839b 0x12cc25b834f0929) (w 0x150e06b810a892b 0x161a2afc5410abd 0x5b40d045878a82 0x15062a0857c8fc7)))))) (q (q (q (q (q (w 0x6522bec7c50329 0x16ac19745658aca 0x1f162e3859e8b57 0x104a2d0c5e50b41) (w 0x14b400247e58922 0x17942ae452d8a5e 0x157615085168a5f 0x88a3edc4790fb5)) (q (w 0x13ec28b47e7852a 0x1fae04383948fd3 0x1fb60a3844b0301 0x1f723f7c0870731) (w 0xf4c11d830f0312 0xb2427284f9077e 0x1fc6216842b007e 0x5ca2ffc5ff0aad))) (q (q (w 0x65c24a47f38496 0xfc125818902e6 0x1ccc11d842d0856 0x6263f884cf09a2) (w 0x8723f8c0a70441 0x9c431147f5852a 0x1fce01f87f28fef 0x12523fcc3cb0ec1)) (q (w 0x1f7a3fdc4f909a2 0x1fec16483bf07a6 0x67c0e9803f0a0a 0x10b411d87f3032e) (w 0x6260c484e50856 0x5fa0cfc76d0419 0xd3c259442b8abe 0x3543c247df896e)))) (q (q (q (w 0x12a40d040d581a6 0x13c406083a88fe7 0x17562e085d48183 0x9ce139827d0341) (w 0x168a3fdc2cd0831 0x9c410845a38baa 0x11ec28645d5811e 0x174e2f285d28ffb)) (q (w 0x17323ffc37107f9 0x119437145cd8bfe 0x200603580d48bff 0x344034806b0af9) (w 0x44c081810501a6 0x17562bc85d480d7 0x17a22e4c5e50b91 0x1092401c39f0b72))) (q (q (w 0x35c12d480585e6 0x113422186ea84b7 0x202601d8172900f 0x1432115c1d70456) (w 0x132428b480b890a 0x1452406c4e9086e 0xde425b480f8936 0x14ec002481188ba)) (q (w 0x204e02583208a77 0x205625e84bb0ab9 0x1092154c2ad0551 0x1f6c28b481785ee) (w 0x17462f785d09033 0x17be13f82750341 0x17ba40dc401085d 0x128c3ed481d83ea))))) (q (q (q (q (w 0x1ada40fc51d0a32 0x1462410c64f015e 0x208e3ed81a10556 0x146e28d84c30a39) (w 0x147632480af0d5d 0x209637882d30e45 0xc4218ac2c90629 0xb2c20143118592)) (q (w 0xc3e164830e8807 0xbc2177c2c705dd 0xb2418942f1858e 0x1f5e27387d68627) (w 0x1202241c46f0905 0x4ec0a7448188de 0x12662388498829f 0x1d920a8c13b02a1))) (q (q (w 0x13743dd476589b6 0x1f9626b87e48f77 0x1f9a413c43d102d 0x66c3ea47e7815e) (w 0x106e19f841a8fab 0x12116c4fb0459 0x14c400245398a72 0x1629b80048a63)) (q (w 0x65201ac5450069 0x158c0ca45378ac2 0x6562b381948a8b 0x7420d7c56b035d) (w 0x162412741d18ada 0x15862d3832e849f 0xcba2b1c5a9065d 0x16bc19745678b5a)))) (q (q (q (w 0xd2e2d8834a865f 0x93a0d7c5fd035d 0x17f41a5424f8bfa 0xd62f280348697) (w 0x17722a8c5c10aa1 0x17dc29b456b8bee 0x15862fb85608a6f 0x1512298c5f90a61)) (q (w 0x17e42b145458bf2 0x154e2f385528ac7 0x165a2b6c5e70b29 0x17842b945898bc2) (w 0x162f080048ae7 0x151a0cac5e10329 0x16f42cc45478b7a 0x14e62de85388b2b))) (q (q (w 0x4a2b3c5bd0acd 0xce400945978dba 0xb1e16380128673 0x4a2ccc6590025) (w 0xb2400945a78db6 0xb2e16580128593 0x4a199c3330025 0x19cc009433f867e)) (q (w 0x16b636b80128b53 0x4a2d7c6cf0025 0x1ae400945b18da2 0x170637080128b7b) (w 0x4a2eec6d30025 0x1b6400945e18d46 0x179e36a80128bcb 0x4a2fbc68d0025))))))) (q (q (q (q (q (q (w 0x189400945f98c1e 0x4600883428027 0xd0a005c00b0685 0xcd420d400f801e) (w 0x8b6276822c866b 0xaea1a1c147041d 0x106e14a87390ef6 0x82a206c1470819)) (q (w 0x9a431945fd828e 0x1124374460f84ce 0x1e4c2fe4625889a 0x3c00886de8cb3) (w 0xcaa339c72f0016 0xb9e22e837905ce 0x12c2346c2950e71 0x143a351c48706ea))) (q (q (w 0xbdc34c46b98376 0x126c25946cf8d1e 0x77415846d188ae 0x1b4e27d87c10a32) (w 0xb4402f836b0695 0xfda02fc47d07ce 0x111c378434b86e2 0xb34203436b8e46)) (q (w 0x40c400810487cf 0x106a036c10500da 0x67c39c441b84ce 0x5b43ed419f852a) (w 0x1b4428b84310912 0x117c20084e90936 0x1b5e16683988dab 0x1f0a36cc59305b5)))) (q (q (q (w 0x83236dc38106fe 0x59c2be46dd8f26 0x13ec28c416182c2 0x7ec0f981a08dc3) (w 0x1dee0b2842283e7 0x1f0e09e813b02fd 0x17c23e3c4fd0f8d 0x13ac37048018a5e)) (q (w 0x20ae27f850e9053 0x144a416c1650849 0x442de43038606 0x882417c00b001e) (w 0xa9c162483182c6 0x1fbe16687ee9067 0x93414e81950b15 0xd4c01182f0832b))) (q (q (w 0xa7624687768047 0x123414f4353853e 0x20d609188328b17 0x11bc2b085d90905) (w 0x7bc29b856e8ac3 0x20de0e1821c8adf 0x20e609e813b0301 0x1092095c12b1065)) (q (w 0x70421140338066 0x17242f841c1838a 0x20ee27a8409038b 0x13d2018c0310065) (w 0x11cc2c540338bd6 0x20f624d84b68b17 0x13d22f6c5ed09e9 0x143a41fc52f0be2))))) (q (q (q (q (w 0x210626d82190996 0x10ba421c49b0a35 0x211624d8455060a 0xb1a237c46f0811) (w 0x640c048478052 0x4400785ac9093 0x126c28f484b8016 0x1dd61d787748a3f)) (q (w 0x682426c83f0309 0x1b24417484f83ea 0x149c29086cc905f 0x1dae3b5864e90a3) (w 0x1f02429c83f0305 0x174c2f848558942 0xb1242bc4f50be3 0xa9c091881f03fa))) (q (q (w 0x216e1f3839890b3 0x7860f081e50ad1 0x44005800f0bb9 0x149436541e58e16) (w 0xc1e183851290bb 0x13ec3b282a90a31 0x218614f881e90bf 0x2062431c5cd0305)) (q (w 0x20660fe81f5053e 0x1092432c48d0a21 0x59421f877b06b2 0x115424d87de86b3) (w 0x1432433c49b1032 0x774411486989fe 0x21ae3b288290f82 0x10d2436c5250de1)))) (q (q (q (w 0x1494391486f893e 0x21ce29286b690e3 0x10c2423c00f108d 0x114c24d85150992) (w 0x1454264842e90eb 0x114c43a849b0312 0x21d62c385d68313 0xeaa43bc2af103d)) (q (w 0x7342ab4805900a 0x1ee63dc82ba839b 0xec41c848798306 0x21f61d8839490f7) (w 0x10fc0b288630849 0x213e0fe884e90c7 0x21fe23a84790a29 0x5ca440c3dd0d6d))) (q (q (w 0x766219842f03b2 0x88a201c4770805 0x9743fe4433814e 0x220e25087d88ffb) (w 0x1c3a442c4a30a2d 0x1c403d48878a4a 0xabc28b407b83ee 0x138c27c48898946)) (q (w 0xb4423e84069117 0xa4c0b4821c85a3 0x223e0b58220911b 0xd561ab83550841) (w 0x21121abc5df0931 0xd8c18845df89d6 0x224604280e6908b 0x142a449c4ed0fd1)))))) (q (q (q (q (q (w 0x225e26b8895890a 0x2266274849b1031 0x226e1dc80bb074d 0xe9a038c0710211) (w 0x110433f410989ce 0x164c16e489d8cea 0x100420942dd8a5a 0x2286140874e913f)) (q (w 0xe420d5c1ab0ac1 0x138c37048a3859a 0x229e2ce831e914b 0xe3a454c0c50751) (w 0xed42bf48ab85a6 0x22be09e821c915b 0xe52458c7370bd1 0x134c013c391004e))) (q (q (w 0x22d609c83f89167 0xfe245bc13107f1 0x128c28d48b987a2 0x1d4245ec2a51177) (w 0x17a427a48bf878a 0xde41da83f69183 0x13d40e28406876b 0x23161bd83fa9187)) (q (w 0x147a173c05305cd 0x13a4407451f89d2 0x231e1d98740901f 0x202a464c4a10a35) (w 0x23c106480b89ae 0x233627783a89197 0x13bc182840103b1 0x23462e38032919f)))) (q (q (q (w 0xfe2469c1b902ad 0x235e09c88d5878a 0xe5a207c40f0731 0x9fc28648d985c6) (w 0x87a46dc4d709f6 0x124446d48dd851a 0x237e245850a91b7 0x172a444c4fb1111)) (q (w 0x119444548e18a82 0x2396185851291c7 0x96612c82570a31 0x239e272845309f1) (w 0x13e2474c4d310f9 0xf41d348eb88b6 0x139c27c403d8746 0xec1d448ed899e))) (q (q (w 0x626272818891df 0x1eba272c2150825 0x137446c48f186f2 0x136404d839491b3) (w 0x83247ac3b311e7 0x113427a48f784e2 0x21ae275886a91f3 0x22d247dc4c30079)) (q (w 0x13ec44a48fd879e 0x23fe22484f4912b 0x12d2434c48510d1 0x4c407b490183aa) (w 0x228626c88a09207 0xfda482c50107ad 0xd7c28d490786ea 0x13bc182843486bf))))) (q (q (q (q (w 0x242e134820a9213 0x21f6269809b10f9 0x2222486c36f096d 0x1294259490f89d6) (w 0x244e18883a29223 0x28448ac3b30729 0x246604b88d8922f 0x1dba48dc4890829)) (q (w 0x135c44a476f89ae 0x247626c8390912b 0x220a48fc4f1074d 0x12ca441c33106e2) (w 0x2076242880b103a 0x3c00580110b61 0x13bc1d349218dfa 0x2496274842e9247))) (q (q (w 0x10d23bac4ef0ee9 0xf0c3b0443589d2 0x249e01481568ec3 0x13242098535036e) (w 0x24a624287810a16 0x24ae04580910a75 0x682449c2a91125 0x143c28581bb04a2)) (q (w 0x2c44188150925b 0x15a42b285390aa6 0x242e09d890a8aa7 0x196a497c5250cc1) (w 0x4f440b493188ca 0x24d605f83a89267 0x102a49bc5230cad 0x24ee09d893985a6)))) (q (q (q (w 0x195a49ec5230cd1 0x13bc0ec493f8a4e 0x1994467866283b3 0x113422184490cb6) (w 0x20a2467c4390ca2 0x23024a0c8af051a 0x24cc49848c18e6e 0x22c411049318872)) (q (w 0x24ce09e88b189ea 0x2c00780110b31 0x4dc1bd83fe8b33 0x1f0c0f5860706f7) (w 0x21a40d04607907e 0x12c410a8155093e 0xde420084850826 0x112432d86650cc6))) (q (q (w 0x181c21c844d0886 0x8fc33486510cae 0x136c33382450486 0xee41be865e82ab) (w 0x5560aa83c50cba 0x126c10ac4e90fd1 0x198411f893e8c0f 0x556122866902aa)) (q (w 0x199241fc4970a35 0x1992498c4531262 0x10a624b849b0852 0x55433582451279) (w 0x55411f865682ab 0x21be0b6886e82ab 0x13d224ac49b0929 0x1d5c24c493f8886)))))))) (q (q (q (q (q (q (q (w 0x844138861c8eaf 0x194c09d80870136 0x11f416d421182aa 0x4ec000840b0812) (w 0x1124124866888fb 0x250c12386509287 0x24c2a5858908fa 0x9a41388657041e)) (q (w 0x194c09d80030002 0x82c3c985c702aa 0x196c1e488d90cc6 0x8440aa86530276) (w 0x7ba108c65d0f26 0x157c41c87c30096 0x194422684f50bea 0x64412482470cd2))) (q (q (w 0x152c2b986570326 0x83c10582710126 0xc00082111216 0x55432987930276) (w 0xe250890c8003 0x134c44584af0a35 0x198433483c50f5e 0x222a0c8c5250a46)) (q (w 0x64432b41939262 0x18d4457828d0cba 0x160432a8221015e 0x33a0c8c13d0002) (w 0x12240ab809f003e 0x137417187bb0822 0x199433183c90802 0x113422184490cb6)))) (q (q (q (w 0x194433484f50872 0x6441238249024e 0x88405780a70c6a 0x19740aa813d0caa) (w 0x600085eb0b02 0x8ec11a89370cd1 0x88432a40018002 0x6461e788f0803f)) (q (w 0x872000c37d0001 0x8dc32b8655056e 0x15fa0f7c13d048e 0x9743d04211879e) (w 0x1124405866288fb 0x12bc0f78650895f 0x4ec10584f504ba 0x198a0f7c1550ca6))) (q (q (w 0x82a257c65b1276 0x554329813b0f1a 0x15ce12486568a97 0xdf432e84e30ff1) (w 0x83c3f7840a8b13 0x175c2e785410b8e 0x196c3318665104e 0x4f4235846308b2)) (q (w 0x13640aa86530276 0x4335837d0cba 0x195a22cc5890872 0x21c31a80cf024e) (w 0x29c0578043056a 0x20e43e1820f0416 0x157c2a088af0442 0x194c09d813d0b0e))))) (q (q (q (q (w 0x8ec32a843902aa 0xf2c22c86510b12 0x64a22cc37d0cba 0xf2c000866b09b2) (w 0x11642eb837d0cba 0x19a43c980328327 0x9743a744598326 0x4ec22c820b08c7)) (q (w 0x19ac1be865d09b2 0x11660aa86530002 0x1984235c3c50f45 0x19a41be865d0a4e) (w 0x88405786350326 0x128c2f74589827a 0x13ec40e880b0f43 0x116421c87af8cce))) (q (q (w 0x433585890cae 0x77c4a187c288b3 0x97412382c50ca2 0x4ec2af85410416) (w 0x207609381550ca6 0x10ec478c6070cc9 0x198c40e85f509ea 0x19ac2c4865708b2)) (q (w 0xa340c986690002 0x8840578635115e 0xf141ca4459827a 0xa7c478458989b2) (w 0x1ddc331848d0876 0x13d432b84390f5e 0x9742c486610a4e 0x17a4107820b010e)))) (q (q (q (w 0x11642c087370f26 0x197426c813b0cce 0x19a4000866b06fa 0x64e0aa86530326) (w 0x187413388b50cad 0x55432985890136 0xaa43704459878a 0x13b43a7873d0376)) (q (w 0x433584d90cce 0x64c32a837d0cba 0xa3411186548003 0x1cfc28c80a7044e) (w 0x197c273813d076e 0x1cdc49784bd0002 0x554329890b0aea 0x24ea0c9c4cf0cd6))) (q (q (w 0xefc32f46358896 0x1194257481d8002 0x207427c843908b6 0x197c27385790b92) (w 0x1f0a257c1930002 0x161c2af821d056a 0x198c32d86350b96 0x10e422d84650caa)) (q (w 0x82c1df84f90476 0x139c09d813d095e 0x19440c980010cbe 0xad60aa86530496) (w 0x60420583190849 0x15e43d2852f0b92 0x12be09d813d0aea 0x199425787eb041d)))))) (q (q (q (q (q (w 0x119422986630cb6 0x4ec3eb843908b6 0xec40c981550ca6 0x432f82b50cba) (w 0x194423387d68327 0x197c15a865d0326 0x19820c9c5730002 0x64c3348527116e)) (q (w 0x4ec107808f0c3a 0x55432984d90cba 0x20e440088fe856b 0x10c01b8651119e) (w 0xea40678247046a 0x64c33480010cbe 0x24cc12388ce806f 0x29c05f80bd0caa))) (q (q (w 0x19a4000865f006e 0xad432b812f0326 0x83c043808f0c3a 0x12ec0aa86530276) (w 0x136432e84d70cc6 0xad63338598806f 0x64c33484471275 0x64c27a8668895f)) (q (w 0x10ec2ef866489f3 0x19a4000865f09f2 0x2fc00f44f98326 0x13e432d401f814e) (w 0x1e4c2e485eb095e 0x198c25f80370af2 0xde26c865d09ae 0x432f813d003d)))) (q (q (q (w 0x152c26183a6803f 0x197a25fc0010cbe 0xa3427cc0011052 0x16043c984be8ae7) (w 0x10a22ccc13d043a 0x15d417985150f4a 0x13c427d84bf074a 0x197c09e85990caa)) (q (w 0x10a62b980370002 0x149c32b835309f1 0xd4e0c986690cce 0x13f430e88911205) (w 0x19742a5808f09fe 0x9741a9866108b2 0x1e4c107820b010e 0x10a405d801f0b02))) (q (q (w 0x432f813b006e 0x7ba01bc1550ca6 0x171c2c385410bd6 0x13ec33184af0b96) (w 0x19a429386570f5e 0x19741dc86610326 0xdc1de865b0766 0xbba0f7c0010cbe)) (q (w 0x149c33443538052 0x7c1d344298326 0x432f85f50b0e 0x10e40c9866909ea) (w 0x13ac32f401f83de 0x213c16244598002 0x187426b8869025e 0xa34047825d0cc6))))) (q (q (q (q (w 0x22bc107820b095e 0x17ac2c385410b8e 0x10a427a86570bea 0x64c334813b0cce) (w 0x7bc21c81550ca6 0x196c1d9865d0cc2 0x432f8037077a 0x113c40286648853)) (q (w 0x171c3d284af0cc6 0x2fc27a85eb0bd2 0x19a409e84290caa 0x11640f784390326) (w 0xecc32e83bd0cb6 0xde01b80010cbe 0x432f83b9003d 0xee41fc401f806e))) (q (q (w 0x432f8037027b 0x1954278801e83df 0x197c2ba87371282 0x1874133820b0002) (w 0x7bc09c81310cae 0x554329813b006e 0x64c49e401f8cd6 0x13740114037803e)) (q (w 0x8e1ca80fb0726 0xf428a849b0621 0xdd415a85010a26 0xee445683fd0ffe) (w 0x19a429086610272 0xdc32b801f0326 0x6000865f09d6 0x246200fc4cf0eed)))) (q (q (q (w 0x138448b40378792 0x4ae101812a8277 0x22a20aac4d710d1 0xf3c173419389e2) (w 0xad622b886e83df 0x20ea08ac1150835 0xef418342e78876 0x106e19e8882860f)) (q (w 0x219a214c4ed10bd 0x1344494445989d2 0x12fe21f877a895f 0x12ba22cc33708b1) (w 0x112438e44af88b6 0xf6c19744e18886 0x103c42044f987b2 0x103e05282850a22))) (q (q (w 0x12942a5c011108d 0x6340c58325096e 0xa41a8815905e2 0x6e41ca83990342) (w 0x144423c84ff09fa 0x29414287911082 0x201c44e402989b2 0x10ec46887ca814b)) (q (w 0x196423e840c82b3 0x111c27a85eb0b8e 0x63636e85ea8317 0xc42be428589ea) (w 0x82c0e1824d00fe 0x874110817f041e 0x5942c3855f0a82 0x69410541c38002))))))) (q (q (q (q (q (q (w 0x157c2a081c302fe 0x7340bf41a582ca 0x59421f81c1039e 0x1fc29c41c3897e) (w 0x102c110801b0062 0x1e4c2e38737041e 0x10fc0a385590aae 0x83a03fc00102ca)) (q (w 0x6962a081a5002a 0xd2429c838105b5 0x102c20480170632 0x60401681a50b96) (w 0x10942b4859500fe 0x51c0e18165087e 0x1fe00084bf08e2 0x16ac2b686db05b5))) (q (q (w 0x1b620e1c0010692 0x70c1c3852d06fe 0x102c20483190692 0x11c41ac81a50b96) (w 0x10940c0802d097e 0x70e0008165087e 0xb720e6c14d041d 0xd44288424d8002)) (q (w 0xb7639b822085b7 0xc6610788e10815 0x212a1a4c2f70841 0xf041fb43878e3e) (w 0xee41bd43c186f2 0x209c43a822088fb 0x15b627583aa894b 0xe622b9c0ab0441)))) (q (q (q (w 0x11d43f9457d85e2 0x17e22cac4e9086e 0x1854007800b0022 0x16ae1ba83fa8b33) (w 0x1aa2fcc3ad1239 0x406a406b8002 0x586000816081ab 0x12296c0010a59)) (q (w 0x429840058002 0x185600086da8a63 0x14ca29dc0010a75 0x429c45338002) (w 0x15a600085688a73 0x1592036c00100d9 0x429b45658002 0x151600085448a6f))) (q (q (w 0x78230ec0010f09 0x42b741e18002 0x65600081948adf 0x154a31ac0011255) (w 0xecc38640018002 0x26436f45538796 0x14e42b44095812a 0x1c140a386788133)) (q (w 0x194e31a832e8ca3 0x5460a885390aa9 0x179a32ac4e30f81 0x1c5c008800b001e) (w 0x196e29d832e8caf 0x1fa232ec4850971 0xee41ff465f8f42 0x6ec07d46618272))))) (q (q (q (q (w 0x1f8c21a41bb837a 0x199605f891e8cc7 0x82c106801902a1 0x7cc03180788ccf) (w 0x674144407980a2 0x99c46541f3832e 0x196e167865a8cd3 0xb9404f83c90725)) (q (w 0x19ae100868285cb 0x1b662fa8541041d 0x11cc23a83790961 0x10441a984128db7) (w 0xd4e23b8473066e 0x1ce23bbc5210e65 0x113c218477b9182 0x1e460a381848f0b))) (q (q (w 0x17d23d0c8c10439 0x1e82215c8ff0856 0x8723d7c44302ca 0x110c33547c382ca) (w 0x104c12089268cd7 0x66c268845b0a6a 0x1dda0cdc47708e6 0x195c23984790a16)) (q (w 0x9061a08337067a 0x614190813f0ff5 0x17d42f9855f0fc2 0xdb423b847311f2) (w 0xb8c376872f0096 0xd4c36d82408eef 0x59411a86b28483 0x13d42fa855f0306)))) (q (q (q (w 0x90422e86ed0096 0xd0419e85990d06 0x12c4264241866e 0x106422e813f0dda) (w 0x11dc23981df0822 0xd0419e82030b32 0x165a1a9c72f066e 0x7941d681930182)) (q (w 0x59417982f70d66 0x157c3f08183063a 0xcdc27a85f50be6 0x1bb40258341067a) (w 0x1ddc17182ed0e2e 0x77c1208353059a 0xcf410185990d06 0x1cbc33583370682))) (q (q (w 0x11e428b40c18336 0xafc06084bb08ea 0x11d428d40c18e3e 0x66e27185168327) (w 0x10ac0a3823f0d35 0x13b4359816503be 0x1cbc341843f0a2e 0x11e423a82bf0336)) (q (w 0x145a060c2010182 0x11d423c819b89d2 0x3060608727057e 0x90620989270821) (w 0x102215fc5230e65 0x14520d4c1a9035a 0xcde23a847909d6 0x244a19ec4e310fd)))))) (q (q (q (q (q (w 0xb4c3e54341807a 0xbfe17f842486a7 0x872215c4e30a29 0xafa23bc5f50b0e) (w 0x30436484730e7a 0x3041be86fc8183 0x1cba060c3370e16 0x11d423c80c10856)) (q (w 0x10ae05d83a48183 0x205a2cbc03f11dd 0x11d425945998f4a 0xc6a060c0c108e6) (w 0x142a335c4070f8a 0x82a239c47308f2 0x1572341c1470eda 0x11e623a847909da))) (q (q (w 0x102a2aec53903c1 0x14ca34dc14905b2 0x11ca36dc56502c6 0xafc23a87c10976) (w 0xafe19e872f0d92 0xa3415387390c95 0x13d42fa85870326 0x1cbc15f84790d66)) (q (w 0xcdc3854193867a 0x10e406041938326 0x2c429940c18326 0xafe25d850c8327) (w 0x108a17fc16b05fd 0x6020e3c1c7039e 0x14ca0d2c147034a 0x13a43e043378122)))) (q (q (q (w 0x117432e433d8936 0x10a6060842888e7 0x207a23ac5210d0d 0x142a23cc85904fa) (w 0x1a7c26b84fb0e8a 0x148434f464b8d2e 0x1ace1e788b68cbb 0x1782364c04d0b81)) (q (w 0x149c34546ed846a 0x1c2e00a88488dfb 0x1aaa0c5c2d30315 0x8d435b4717846a) (w 0x126c20089248e3f 0x3044494727889e 0xaa606082a88e5f 0x83a399c2630415))) (q (q (w 0x1b0a3a2c091028a 0x1e123bbc6cd112a 0x1e1627484010936 0x1f1627682a10a31) (w 0x10423f9c165084d 0x113c20847fb8992 0x7400b81809003 0x55a402c5730a76)) (q (w 0x100440044918922 0xa7e060829e9003 0x8b20d0c0c10341 0x3043e4422d8182) (w 0x9ce06082728f93 0x17ba3ecc0c10fb1 0x30414145ef8182 0x205e06088228507))))) (q (q (q (q (w 0x3a005c0c10015 0x304008400f8182 0x2076060886a8023 0x218240cc0c11031) (w 0x30442748238182 0x20ee06088989073 0x152a420c0c11259 0x30424a454b8182)) (q (w 0x198e0608662892b 0x1f8a03cc0c100f1 0x30432f47e38182 0x197e15388428183) (w 0x211e09781390c55 0x15a22fbc00b0bed 0xf3c3aa48498526 0x213600885c09097))) (q (q (w 0x213e27484a70f81 0x2c008800f0bc9 0x108642b842090b3 0x17da42bc489053d) (w 0x246a2fbc011001e 0x207a42fc45f02a6 0x16a240fc4ed0552 0x22ea2d4c00b0022)) (q (w 0x219e1418861855e 0x81e26382070da5 0x2136005800f1099 0xa0a434c2ab0341) (w 0x1f24288486b8946 0xaa43e4886490df 0x1d6a43fc2ad0c56 0x148c360486790ce)))) (q (q (q (w 0x7c40fc81a09107 0x224e234818f1123 0x226609c81310c45 0x12ae25584a310dd) (w 0xc5601f842d0629 0x1fa2216c4fb11bd 0x143a437c4e90952 0x11a425b489d8506)) (q (w 0x52c10548a986f2 0x7e425948af84ca 0x16a2460c4570936 0xb5432d45a9801e) (w 0x233e1b883fa8cb7 0x117c24284d70ff5 0x54c3f247fb912e 0x2d405c86de8fcb))) (q (q (w 0x2e624f8430816b 0x2102468c1b50fb5 0x21dc40b48df83ba 0x21de246801e902f) (w 0x2042477c80f0e51 0x1d8a408c4a303e2 0xaac2a148f182f2 0x150e29287348557)) (q (w 0x15fa481c1790e85 0xa3c424457f879a 0x12a415787e89093 0x2254390490b89d2) (w 0x244e3e4850e921b 0x1f02157c2af1081 0x242c4894917892e 0x145446f85189233))))))))) (q (q (q (q (q (q (q (q (w 0x246e3d281c291bf 0x1a82409c36d1025 0x157c48d491f8476 0x51c20485cb0b8a) (w 0xaf615e80c09237 0x95426649278e9e 0x924122868a84ab 0xa1c251872e9253)) (q (w 0x92436342878f92 0x142c2c586069257 0x1234154492d89f6 0x127425b492f8c0e) (w 0x24ce19e87289263 0x85425485ef0e9d 0x85626b88db053e 0x105a254c6b30c61))) (q (q (w 0x124626b84110922 0x126c303858b0965 0xdbc25c458b9076 0x13f441c82e10a96) (w 0x1c42170c4130822 0xb822a5c67b0892 0x135c40581550992 0x20e43c442e1890a)) (q (w 0x121440582750bde 0x19fc27d843909c2 0x174c34d81c28d67 0x16042c185c70a5e) (w 0x11542c54789828e 0x9fc14f886e926f 0x1174170486f8bde 0x11761bc847285c3)))) (q (q (q (w 0x44005800f0b5d 0x13f424e882e88e7 0x6c416d880b0966 0x104c1208411036e) (w 0x1b1426b84850802 0x5e422484430d86 0x123446041b18872 0x6843f180b885b7)) (q (w 0xdbc49840b989d2 0x242c246886886df 0x1bba208c01f0c0e 0x12ca3f1c45308aa) (w 0x230624688698366 0x37625e80dd07ad 0x1f0a485c7890f85 0x10fc20449318eda))) (q (q (w 0x9040db84129277 0x135c26184c51016 0x19aa0dbc45b090a 0x9061b3847b05e6) (w 0x104e22983d10f7d 0xa22262c44f113d 0x124c288466b84a2 0x82a249c7c90342)) (q (w 0x1240c147bf8282 0x24f61d98664913f 0x103a3e5c43f0f95 0x112c1a9440f89be) (w 0x816102820686a7 0x246a103c2a708f1 0x51c0e14479887e 0x1b6089806c8387))))) (q (q (q (q (w 0xd22014c40f0051 0x4d403c4113887a 0xd2621f878880f3 0x103e3d2852f0385) (w 0x1cba26fc8750849 0x1e2626d874f10d6 0x185a06cc0d90215 0x1e12435c1eb06f6)) (q (w 0x188248dc60703ae 0x189433a4941811e 0x19f421d867e9287 0x111c33e494589c2) (w 0xaa2312c6251286 0x2e216dc60705b6 0x1a6205cc8910faa 0x1c4a4a1c6970876))) (q (q (w 0x61c36847798ef2 0x121426b84c50f0a 0xa0c41581a0830f 0x10ec37544c589b6) (w 0x110438e482b888e 0xb2a415c82b0dd2 0x251e00780110016 0x1a5a4a4c23b0dfd)) (q (w 0x1b9a4a5c66d0896 0x1e4c1a1494d8ec2 0x13ec35c873c929f 0x1cc08646b989b2) (w 0x100422887ba80e7 0x11460ea81a0821b 0x15a23ddc8410c0d 0xbc24a8c26104da)))) (q (q (q (w 0x9d441c42f1869a 0x1e3626c878c84eb 0x612489c4d91225 0x44163495383d6) (w 0xba617682e9001e 0x2462000c1410001 0x24a0a0c4fb099e 0x18aa48cc52d0a92)) (q (w 0x21c04d820d04ce 0x20c6058883092ab 0x255e34285fd0e41 0x2566044808d0a71) (w 0x25422bbc5770425 0x1a0c39c495192b2 0x67a4adc72112b3 0x1fae35a84d90fd6))) (q (q (w 0x2d40d082530215 0xb9435c850f1082 0x2d643084fb09b2 0x2d605a87eb0c99) (w 0x1364064c0c90729 0x13ec3c680b50217 0x1fae42086e0816b 0x257627684fb09b2)) (q (w 0x1fca4afc08d0399 0x59416e47f3907e 0xd0c04681c2907f 0x160c3c9852f0ba6) (w 0x14bc40249618b02 0x2340e683190af2 0x258441885730a62 0x24340b28147087e)))))) (q (q (q (q (q (w 0x8d435a89030d0a 0x228431882b30e52 0x1d3c15080c0839b 0x734302480589da) (w 0x141415985290c06 0x1bba0e6c4d9125a 0x14f41cf82f7016a 0xfac057868d0b0a)) (q (w 0xabc28d45298436 0x2d419a86730942 0x193410d84fb09b2 0x19ca05ac77f0a52) (w 0x13ec28d84a107ae 0x2d439445298efe 0x210205ac1cd0d96 0x2572302c4d909f6))) (q (q (w 0x1ad43a7828703e6 0x73410484d9016a 0x1ad41568604816b 0x2d619e80b4839b) (w 0x17ac1cf841f09e9 0x15d43c985b905ba 0x110c0b288b0883f 0x52c46c867c8c0b)) (q (w 0xbdc34085690cea 0x5940b482990a72 0xb7439c82ff073e 0x17a42c385b90f4a) (w 0x22c605784f50bea 0x22c405288d91289 0x82c0438089011a 0x107c1238463041a)))) (q (q (q (w 0x118e26c83eb015e 0x984405807f0c8d 0x17ba458c25d04da 0x191c40589039176) (w 0x1f0c14688b10bfa 0x17a42c385410f4a 0x18dc22184f50bea 0x118e27d8463048e)) (q (w 0x254440583430e39 0x2458c72504ba 0x17f4106820b011a 0xe140af82991162) (w 0x150416e87391062 0x13d42fa85e90b0e 0x1924123867f0d66 0x13ec23187250a3a))) (q (q (w 0x181430f40018436 0x18bc30d80af048e 0x1d3a000c8a10002 0x118e15384d91206) (w 0xf840d540018002 0x1b0c1fa84070816 0x45c16682e306ce 0x11a431183270652)) (q (w 0xe0c35d88f300ae 0xe7c17982fd05ee 0x17cc2e385b90b7e 0x141427a85eb0bd2) (w 0x83217ec0af07d6 0x236412e8383810e 0x110436186bb1016 0x20fc33843e18876))))) (q (q (q (q (w 0xf8427a82fd0bd2 0xbf61f580af083e 0x1ae428780e10511 0x1364464882f07ae) (w 0x13ec3bf88611226 0x18f4070c8611082 0x136400086c505fa 0xf9a000c4fb0412)) (q (w 0x1cf41c886ad08f6 0x13d42f585c7112a 0x91c337844309b2 0x201435742fd846a) (w 0xbf600084d905fa 0xf8627684fb0fd5 0x13641f3c6e1055a 0x417e86a109da))) (q (q (w 0x605a8527067a 0x20fa05ac2350d69 0xa7c45d42fd815e 0x13643a7827f0bde) (w 0x14760b28598883f 0x2bc2ccc80309e9 0x14142fe87768c0b 0x17d42a0867104ba)) (q (w 0x82433881b109ea 0xa1c0f983e08363 0x110430286a107c3 0x82426c86c505ee) (w 0x111c3bd461b8c7a 0xa3436186a10d67 0x186c303818705b6 0xdf40d887710c7a)))) (q (q (q (w 0x1364287863d07d6 0x136429380e109f6 0x107c27d80010412 0x2bc2dd868c81c3) (w 0x61c1f086b4830f 0x82426c872905ee 0x255a0d8c64d0d96 0x160448d82b50f26)) (q (w 0x61c39c82b105e6 0x13a432686cb0436 0x9440e68607051a 0x61e27d878d0c0e) (w 0xdf40c381b10e95 0x136432683eb0a1e 0x94c294418789f6 0x136435c88410342))) (q (q (w 0x61c3d6886109f6 0x6000841f01c2 0x38605782f70b31 0x1a2444a89430e9a) (w 0xa7c1f580c109da 0x9ec13f86390d32 0x1d3c26c892d06fa 0xb3446140c189b2)) (q (w 0xe444a1847b030f 0x9ec44a864b0e7a 0x1d3c26c892d0a0a 0x30600084d90182) (w 0x3840d8c7710ea1 0x38631e843b06fa 0x13d42fa8587043d 0x9ee16b8530839b))))))) (q (q (q (q (q (q (w 0x1a2c31e83eb01c1 0x732070c5050eee 0x111c0d841cd8892 0x16e42f4868b09ea) (w 0x115c33182f3073e 0xa3436181cd0ce2 0x38436286071236 0xdf413b82830946)) (q (w 0x2bc34583eb0eca 0x386345875b0c7a 0x1d9407087890d41 0x149c00080c10d16) (w 0x1a2a070c4630183 0x149c06080e110ce 0x151c0f040c18002 0x34c1ad802f00de))) (q (q (w 0x7ac0818105073e 0x161415d85510a7a 0x59417e87e70b1a 0x1a32017c295015e) (w 0xbc499406f8e6e 0x1cb412e8283037e 0xa4318811707d6 0x10a435a86cb0d0a)) (q (w 0x23c434e87ad0c9a 0x304000869d047e 0x304433869c8053 0x249a000c0290002) (w 0xa7a014c4e309b2 0xbe27182bd10ee 0x1b4a014c0290001 0x1b8427d84d904aa)))) (q (q (q (w 0x38625086548183 0x8ec22d84030181 0x13641e587f911ce 0xa6014800109c6) (w 0x3060cb81990561 0x13ec26c88411149 0xa400084e31112 0xa627d82ae8003)) (q (w 0x157c2a0870b0685 0x51c23c893b0b96 0x1ef2081c165087e 0x15042fe410588ca) (w 0x40c3fe85fc8363 0x1f0c15b85fc837f 0x1fb20f0c5870a82 0xba212ac8270b9a))) (q (q (w 0x9de44b87fb09fa 0x15f213fc4df0441 0xd441c942af800e 0x88c43a84be856b) (w 0x40c27686aa856f 0x19ec3888713057a 0x11ec16188d50d2a 0x24b426c873d0e9e)) (q (w 0xb0e000889509b2 0x1b82109c8e10425 0x19121adc4ed0552 0x181c39b80290d1a) (w 0x40c10587130aea 0x1cf423d835b0d56 0x51c36084d90d72 0x143c000825d0d2a))))) (q (q (q (q (w 0x13ec33d84d90e22 0xa343d0435b8002 0xb0c44a835a87c3 0x42e08588d48587) (w 0xf1419a435b878a 0xb0e1ad82c2883f 0x136405081870731 0x61e39e847b0e32)) (q (w 0x61a1adc165104d 0x438c87110a96 0x16220c3c8950586 0x61c16180a18142) (w 0x52416b840a830f 0xa9c46441498896 0x118e12381868587 0x15042e3895510b5))) (q (q (w 0x136427a85f50bd6 0x224a23cc73d08f6 0x2104128815b03ae 0x1b9c303805705ca) (w 0x1ae438884470ef2 0x11e426c84fb0a1e 0x90c36087110d2a 0x438c818708c6)) (q (w 0x224448881a082b7 0x121426484ff0fca 0x944448447988be 0x128425884b306be) (w 0x117c13b84791016 0x61c0ad8277890a 0x20ac27d87ba82b7 0x8343c985eb09ea)))) (q (q (q (w 0x9740f980f5010e 0xf1446a81310f5a 0x241207ac3c109b2 0x1ae42fb828904a6) (w 0x2354098877f0e9e 0x28605080f509b2 0xc4a07ac3c50695 0x19ac1b280f3055e)) (q (w 0x146c467884103b6 0x215425086b909d2 0xcc426c84fb0e9e 0x3d405040f386e2) (w 0x1dfc20f86728143 0xf04231815b0142 0xe6c07940a182b6 0x76e1e283f681e7))) (q (q (w 0x56c23180f30141 0x56c1e081870486 0xffa050c18704ee 0x249a079c3c50272) (w 0x924050415b89c6 0x7842eb835a830f 0x239c34a871304ef 0x28426c83cb048a)) (q (w 0x1b0438880010cf6 0x2840c3824b0002 0x1aaa0c3c0010dce 0x2840c382898476) (w 0x132427240018002 0x121444b8781095e 0x426c818788b6 0x6050824b0142)))))) (q (q (q (q (q (w 0x41e384d911c5 0xf0c08540018142 0x1a9a000c0a10002 0x14340df82bd09da) (w 0xb9c2fa847b0a82 0x19dc27d814711f2 0xd6c2f888fe8143 0x284348822f0d4e)) (q (w 0xdf433b892d0df2 0x181c37c40a18002 0x11ec24682e70efa 0x1a9c24b88148217) (w 0x1902157c35b0226 0xa3415386a70e72 0x1be424d8607102a 0x17a42c387a5055e))) (q (q (w 0x19dc05088f90bea 0x1af4123800106fa 0x286000837d0a4e 0xabe37c84570b15) (w 0x56e37f854f02b5 0x1bdc05082490dfd 0x1b8c37a800106fa 0x1eca189c37d0002)) (q (w 0x19dc1ad85d703c2 0x437b80a10dfe 0x252435341e186fa 0x1bdc05086f903c2) (w 0x1bd418986bd0dc6 0x19020f0c00106fa 0x19ac2ba814100de 0x114c12e88c10bfa)))) (q (q (q (w 0xdf435e86070936 0x1bc2e241418002 0x104423d86410812 0x1ecc0a38141003e) (w 0x78411d86a7048a 0x19dc22583130d7a 0x1bdc37a80a10dfe 0x7e1be80010dc6)) (q (w 0x284037c24b0dfd 0x437186f70dea 0x1be200fc01f06fa 0x19dc1ad80a1901e) (w 0x17a43d2800106fa 0x50627d844709ea 0x14420f0c4ed07cd 0x125c23d872f10d2))) (q (q (w 0x1be423681131276 0x17a43d285eb0b8e 0x1e0c0a3844709ea 0x1b8c0a086a703c2) (w 0x437b86770dfe 0x50627d880f06fa 0xd541c2827b0635 0x209c17f81cb0932)) (q (w 0x1f8415782f70226 0x15ac2f485f30f4a 0x14ac301860109ea 0xdf400085050566) (w 0x12ec01441e1888e 0x1902014c7c10a36 0x44c24b80290d1a 0x1e94050800106fa))))) (q (q (q (q (w 0x13d42fa85e90b0e 0xdf427d81e10d7a 0xa622383f10002 0x17a43d289170225) (w 0x13b416d86f909ea 0xdf401486a7088e 0x1b8c37f81410002 0x7c1be80010dee)) (q (w 0x9dc20986f88053 0xdf435e8677099e 0x28612487b30002 0x1b8a0a0c7650989) (w 0xdf401486f70142 0xa43db801f0002 0xa4125837d0002 0xa626b8186803f))) (q (q (w 0x7a050c23f0d21 0x5940d2401f912a 0x1e9405081878abe 0x1bec47f85f50bd2) (w 0x1be433b86f70892 0x41be801f126e 0x51c08585108143 0x13b411782bd0d22)) (q (w 0x1bdc33b80a10d4e 0x40ad837d0002 0x1e62050c89506fa 0xc5c37f85ff0e96) (w 0x1af437a8527003e 0x286000837d0142 0x149c037410b848e 0x1bd4050810b0d7a)))) (q (q (q (w 0x1172000c00106fa 0x2562037c2e104ea 0x24c40df40a1852a 0xc5c3b383f68217) (w 0x400f837907e2 0x6d4154400186fa 0x51c2378186803f 0x696025895282b7)) (q (w 0x6820f0c45506dd 0x49c16241f783ee 0xf241c84275854e 0x2ac0c9427b85c6) (w 0x11c408987248327 0x158c0e583568553 0xaa61548113104e 0xabe362843b0d85))) (q (q (w 0xb6e1a189510bf9 0x89e27882270a31 0x51c22582d30631 0x416269810485ff) (w 0xfe2189c49d1035 0x57c36d41338266 0x10bc01f817286af 0x131c12d43658862)) (q (w 0x3bc071425b8986 0x3be083808504a6 0xc421b7c3790669 0x3bc07183a5001a) (w 0x12ec1a040ef84a6 0x203c077850f078f 0x4c43d180ef8f56 0xf9e27e833b07f2)))))))) (q (q (q (q (q (q (q (w 0x99c14244118eaa 0x230c3824285811e 0x136c285847b112e 0x111c16982850d26) (w 0x1afc37286290e0a 0x22d409888970822 0x1d541be83f909fa 0x40c12286928823)) (q (w 0x1aa433c870708f6 0x8ec12588e70a16 0x225c3868705099e 0x1044098875501de) (w 0xfe427e833b06fa 0x437940ef8f46 0x3bc1fb836f0823 0x3be1fb837907ce))) (q (q (w 0x10421b7c8970e09 0xf9e07783c50772 0x1046348837d0d25 0x104e386837d0a9d) (w 0x13d220fc2d3080d 0x13c449a445d8db2 0x7941be892088c7 0x11be27587c088db)) (q (w 0x1d22238c3750bed 0x12ec1d144798976 0x12c626183a8895f 0x130e253830b1249) (w 0x1e12262c9290d39 0x1efa01fc727007e 0xb241d144c784de 0x12c3dc818489bf)))) (q (q (q (w 0x4349418583d6 0x105c469853489cb 0x872276c45b09a2 0x13c62c38165038e) (w 0x118626884611115 0x13f63e1887506b5 0xc6a27fc5230b79 0xcda1aac35505ea)) (q (w 0xbec21343378116 0xd74188442782d6 0xd643d383528a1b 0x15d420785788a53) (w 0x134c1e58390881f 0x151e1e283928723 0x140428180b91249 0x203c24d84570992))) (q (q (w 0x152e00087348173 0xf143b482d30de5 0x1e4c334456387e2 0x108c2e881d08afb) (w 0x16262e3893883a3 0x882189c30b0625 0xbdc13f458d82ca 0x98c1ab459982ca)) (q (w 0xb7e1a382de8b77 0x1ea21a3c1470631 0x171621f87cb02ca 0x17f42e282d7081d) (w 0x151e04d85468b8b 0xeee1dd846511d9 0x1e8a2e6c0b70751 0x116c44545d187a2))))) (q (q (q (q (w 0x180e1e885f189a2 0x1a3c02588630f69 0x114c23286990d9e 0x92c33686030d2e) (w 0x186e06383a688a7 0x1a6424b8165056d 0x222c25e880f0a2a 0x180c34b84e308a6)) (q (w 0xf441bd860b03d6 0x24a414a824b0cda 0x1ed42e88639015e 0x114e000869e856f) (w 0x155c1d287370865 0xe96431818305e6 0x10e434781650096 0x239c47683bb0d32))) (q (q (w 0x15fa219c69f09aa 0x15fe27383d10c36 0x203c01e841b0621 0x139c25e84f7095e) (w 0x1a640b283a489ef 0x252c02584f711ce 0x10cc282857f0d1e 0x7ac14a82b70d26)) (q (w 0x18e430589290f6a 0x92c2e8837b0cda 0xade301869707a2 0x143a1d2c45b0fad) (w 0x231c47a80c10cd6 0x1a7c27d84d50476 0x1a7c452869f005e 0x10cc22986928867)))) (q (q (q (w 0x13ec26a88408867 0xab436944538d3e 0x138c229819d121e 0xbc34f84330822) (w 0xbe34f88a50d3e 0x11c203dc37700f5 0x1344475419d86e2 0xa9444242ad89ce)) (q (w 0x114e15984c48867 0x3da238c8dd0589 0xe9a06bc0d704e6 0x13bc26e83950102) (w 0x3de27783128103 0xba617484871001 0xc4e1dc83c50821 0xc3a208c3bd0cc9))) (q (q (w 0x144a243c727007e 0xc444744c586ba 0x13562f782e08063 0x13ac41182bd10c9) (w 0x143e250846e89ef 0xfda07bc44f01ed 0x67618980ef033a 0xc4e28882bd0df9)) (q (w 0x1234189457f8916 0x13ac3d582590342 0x1a74272846f0946 0x17da189c505005e) (w 0x139427583130afe 0x1a54282802f0d3a 0x139432e4313833a 0x143c18944e58736)))))) (q (q (q (q (q (w 0x17de27588228aff 0x13ac2fb82bd0539 0x182e18688cc853b 0x237a30dc4eb040d) (w 0x192e26c863989f6 0x1a1a32ac5530729 0x6cc228465d8496 0x107415441b384a2)) (q (w 0x114628185948553 0x19dc2cac37d0cf1 0x1bfc1be870c8cc7 0x104e26784128cdb) (w 0x9ea03cc19900f1 0x14043e2427b89ba 0x158e1dc85628d13 0xd1a228c4c908a1))) (q (q (w 0x11142cc4347887e 0x56e21f815a8b33 0x1caa0c3c43f030d 0x1c8a347c6f10882) (w 0x20f234bc72b0876 0xb24393469986f2 0x1b3e008800f0016 0x1a1a36dc501101d)) (q (w 0x1f6237ec7230892 0x74c21847258f62 0x74e27484c90fb6 0x11cc3678447070d) (w 0x1b6c0da837106ea 0x14621c3c4390936 0x63c0bb82250452 0x1c00580210a02)))) (q (q (q (w 0x12e41b8837505de 0x7e4244885f02a6 0x65c1c380a51056 0x113434340218872) (w 0x118c2f040a58de2 0xdf435f41778592 0x20dc0bf42258d7a 0x8a6000870682ff)) (q (w 0xb7e18f82df0639 0x1c3a06cc11f01b1 0xba177c70106fa 0xdd4426431d848a) (w 0x4cc11380c0870f 0x2140ee80e30342 0x145428c810704b2 0x21341d38501120a))) (q (q (w 0xedc1fb84c509ce 0xfe41db83f706ea 0x112c3c84085876e 0x1964098860e820f) (w 0x16041e8831d07f2 0x174432741338cba 0x1c8a099c1330d1a 0x1adc36681330c06)) (q (w 0x214387823b0492 0x1b4442b86d4810b 0xb6420741338402 0x14e02986c883bb) (w 0x83a113c5010a31 0x1c3a18ec20b12a2 0x9446c44478bbe 0x14c19383090b82))))) (q (q (q (q (w 0xb8c08683c9006e 0x110c395837d0e02 0x10e437e80a50d0e 0x110c3958401088e) (w 0x9634386fd014a 0xde05e80b70b81 0x1cd2029c8bf0e35 0x29612286cd0a4e)) (q (w 0x8fc428410d847e 0x14e086805285c7 0xe3c1bf83810cb5 0xb8e171871a821b) (w 0xc261dc80b70e7d 0xff43ff86db070d 0xa5411181650e56 0x1c3c1dc86870d9a))) (q (q (w 0x17d42c3823f06fa 0x2fc32786b709ea 0x90c01280a70176 0x1c041be870f05c6) (w 0xb8c1dc873f00a6 0x14c380837d0e1e 0x941228734804b 0x1c3c1dc873f018e)) (q (w 0x1c04052871b06fa 0xe4a012c23f00a6 0x7fc0fb405385d6 0x7de25e8514814b) (w 0xadc34a8525005d 0xbe27984530d16 0x1a5401784e50d39 0x14842bf869e83ff)))) (q (q (q (w 0x1a4c34a802f0d3a 0x115c41e41ff83fe 0x23540ff42238402 0xdf409e8692856f) (w 0x4f60ff82b70d22 0x1a74291819d0d3d 0xbe34581ff005e 0xbc159879b0279)) (q (w 0xe4a017c1ff07e2 0x157c0bf413d869a 0x10320afc15f0b0e 0x135c23d870505a6) (w 0x1d744968511005e 0x19e427a85eb0b8e 0x1c1c43787ad0de6 0x10e422a84570dca))) (q (q (w 0x1c120bfc7070b16 0x171c1a9819d912a 0xbc379893f0bd6 0x91c11f88d50cf2) (w 0x12620ffc17f0dca 0x1e941ac84bf09e2 0x19e449f85f50bd2 0x7fc0378705048e)) (q (w 0x1be0bf82350d52 0x19e4372881109a9 0x10ec22184410e0a 0x18042b5817f00de) (w 0x14141f882b30a56 0x13ec21d836e80df 0x52c1bf856082ff 0x107c49c831306aa))))))) (q (q (q (q (q (q (w 0x142c37984db05a6 0x7941a2848b0efe 0x1c1437284fb0a0a 0x15f431441ff8b8e) (w 0x136c3e0802f0956 0x107c23d850b08f2 0x233c0ff83e707f6 0x171c10886e509f6)) (q (w 0x1f842f487a50bd6 0x5fc38284f50be6 0x14440d984b483ff 0x213c0f283750916) (w 0x1c1c30386db0936 0x1bc35f889503fe 0x7fe11f802e80df 0xba15bc2d3081a))) (q (q (w 0xe640438217129e 0x1b942e382b70de6 0x66c16284bd0066 0x11ec2478351053e) (w 0x88c25a86250cf2 0x1c1424d883b08b2 0x56c0ff403386ea 0xbc2b18158842f)) (q (w 0x1e9410b86a9045e 0x17d42f585e90b8e 0x1c1c3828679127e 0x1afc1ba83ff0066) (w 0x91c037870f0a46 0x1bc38785230d7e 0x1bcc0a686148067 0x158c1e2840b06aa)))) (q (q (q (w 0x1e943f082d10062 0x17a42f985870b8e 0xbc27a85f50bd6 0x1aa41fc8709047a) (w 0x1c3c29186bf0d12 0x1b6c383843b00de 0xfec1bc86e50e0a 0x56601988cf03ca)) (q (w 0x12fc1ac81c10ead 0x171c3d2818305a2 0x17d42f585e90abe 0x19e449f81650096) (w 0xde421d86e502b2 0xfec38386a90c22 0xf5436d8689118a 0x1c2401988cf03ca))) (q (q (w 0x1bc38785230d7e 0x23c47b40338e0a 0x3642d581e482b3 0x1d1429942178586) (w 0xa6c05480ad0aca 0x18a410b86430532 0x8840ac84c7014e 0x17d42c385410f86)) (q (w 0xbc384893f02ca 0x210c3834217847e 0x113c1b24217842e 0x8be274849b0802) (w 0xa9411787af0e0d 0x86c0bc8217051a 0x85c1238678842f 0xade11a86a8842f))))) (q (q (q (q (w 0x235c3794217842e 0x148c35f8033042e 0x2192019c06f0e1e 0x1be152829f0bde) (w 0x171c3d2815b0339 0x13d42fa85eb0bd2 0x1c1c221823f005e 0x1bc33c82b70c0e)) (q (w 0x1afc387815b848e 0xcc38185270a42 0x67604788aa8067 0x6ba10bc23d005d) (w 0x6a40a181e700ba 0x1e720a1c5c708fe 0xacc0ad870f0a42 0x12b423c415b8066))) (q (q (w 0x1f020d4c51b0dc2 0x210428884bb095a 0x6be0d981d509f6 0x23c13387530419) (w 0x1c3c0d781a883ab 0x6a60ad86bf0a46 0x97415d85ed0b21 0x1c1c0bf81110eb6)) (q (w 0x190c14a8033067a 0x1afc291870f10ce 0x71420f41af82b6 0x11ec45486e509ea) (w 0x13ec0a0850b0946 0x1c1c0bf88950e0a 0x6a42938703067a 0x1afc291870f09b6)))) (q (q (q (w 0x2a429c41a982b6 0x53c2aa821f0062 0x102420381a3003a 0x17a42c385c70f4a) (w 0x11ec27a85f50bd6 0x5e40d486f30e7a 0x1c1c0bf88950e0a 0x219c3218295067a)) (q (w 0x56c35f85230e1e 0x184200ec02f035e 0x7433c81eb026e 0x1c0c0178033035e) (w 0x760ad86bf0a4e 0x1aa439784a31139 0xbc26d8765003a 0x1afc291870f09f6))) (q (q (w 0x5fc142401d82b6 0x148c387833d0e0e 0x53e00e815b0d7e 0x1c0c0a781310c51) (w 0xcc0ad86bf0a4e 0x94c3d581e4829f 0x1ae442081a11192 0x1bcc26c87ad0efe)) (q (w 0x148c38784fb029e 0x7ca0bfc15b0d7e 0x53c37987ad0262 0x1c0c00e820902fe) (w 0x1afc29185270e1e 0xfe200ec03302b6 0xf7c3804033875a 0x3c40388272829f)))))) (q (q (q (q (q (w 0xa8c13940718242 0x48605e860a81e3 0x56e1a181dd068d 0x20ec24a81bb0965) (w 0x1be20bfc7e30936 0x20e20d4c70706fa 0x35e09181f501ae 0x48e1ee83e30c4d)) (q (w 0x1c6a0d7c0010e05 0x172449c4085810a 0x17243e841bb8af2 0x1ba20e2c1470baa) (w 0xc2c21a41dd820a 0x91401741e5893a 0x7ce269887a83cf 0x832029c0530015))) (q (q (w 0xbe41cf423d84d2 0x6429c423f8162 0x83445788490162 0x87411085730416) (w 0x20ba00cc5870a82 0x129c28d424586ea 0xa1644c83f884a7 0x15040af883105b5)) (q (w 0x16ea151c1470b0e 0x16242cf42b784de 0x24415b42c39026 0x14bc3e642b78116) (w 0xb6e179880c85a3 0x22e2171c5250d0d 0x53418c42eb8262 0x1e2a16cc2d9029b)))) (q (q (q (w 0x433c84eb057a 0x924342847509f6 0x92429086848627 0x251417984208633) (w 0x203c24b84af0cfe 0x92434287c1053a 0x13ac15e84fb1016 0xc9e2c58944853b)) (q (w 0x19e418c829d0d0d 0xa76189867706fa 0x1d9433e819d005d 0xf7c290868711b6) (w 0x165412486850bee 0x19d20cec5eb0b66 0x6762ca819d077a 0x148434388db064d))) (q (q (w 0x17dc0ce84f50872 0x67612486850b2a 0xa740ce83130ced 0x14442468822833b) (w 0x228433184eb0502 0x436329810c853b 0x1a1430f829d08e9 0x20d20cec19d0492)) (q (w 0x6743ac429d9072 0x67433d88b50712 0xf428685128627 0x1ffc1ba85a90db6) (w 0x13ac1dc81390cc2 0xc4c33b837d0cf2 0x19ec47e819d0cf6 0x1154484419d833a))))) (q (q (q (q (w 0xc6622a86988627 0xf44193c0c707f1 0xfb41f7832e868f 0x15440b5806d0a76) (w 0x161425281e900be 0x45404680890b02 0x67c3468295015e 0x19f431b86090c3e)) (q (w 0x19d409481370262 0x1d8408283f908b6 0x138c0c4867f0d02 0x1d8c124867104d2) (w 0x1b611d866f09e6 0x1a1c036837d0ced 0x1b61e886790002 0x67e1db83470e7d))) (q (q (w 0x241c2d4406d80da 0x148c34380ef0a1e 0x19c20f4c06d0d0a 0xee40f4819d833a) (w 0xcbe291819c83d3 0x1a1c00081e90cf1 0x1b60368685065e 0x1b433d85270339)) (q (w 0x128c4808516833b 0x133c273863883d3 0x67434280010cf2 0x1a14124867105c6) (w 0x1b6036867b033a 0xba20cec33b0681 0x2bc2cc42e389ba 0x86610c802e85d3)))) (q (q (q (w 0xba04ec09d005d 0x90c017432f89b6 0x8c6118802e8487 0xba0abc20902ad) (w 0xa0c01743418e8e 0xd1e214802e8507 0xba1a6c81d005d 0x4ec01743598eb6)) (q (w 0x816102802e8277 0x6da1b2c2090921 0x82433541b78412 0x5060a0802e86df) (w 0xba104c20909d9 0x94017437f917e 0xbe00e870c804b 0x15a21ccc3b90339))) (w 0x153405982990536 0x251a002c0050a72 0x14e2059c4310fbe 0x14dc357113e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2072663),(1,127557242003632),(2,2150148362716445149295238034014212),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(12,8782545832198088765692615363829798),(14,14362288214),(15,1071984268623208631),(16,8301989706253074374761),(17,65289853472988666008936596),(18,16912449588),(19,134154915848325),(20,139104932896936),(23,16644751446),(24,13209264929842041118727),(25,123709488275616),(26,128450951049373550557331463),(27,1135025313731870844),(30,135254427492487),(31,15504023687),(32,64987179143083960426365063),(41,8043753310768690528389),(47,126035128835749417312296977),(53,47522051017480196892684665266186100740),(54,1376296),(55,16980123839),(56,477902286114173899521553211533),(57,7637807818416556523665),(60,869289845570257029),(61,7563953288127307718796),(63,886396201694690895436865437737),(64,8523427205130166640787),(65,837758051981418645),(66,138555176222816),(74,1116979029250982008),(76,32038674249289996760563716),(78,10000310324),(80,250090184470570409514183761951),(82,12483698833),(89,609138438975003867262011965606),(90,136352394838070),(92,1892521),(96,864796144030818462),(100,134154915848353),(106,262466865186095392525568417819),(107,869292045533159572),(108,986392782670373014),(109,137453651599507),(110,134704872775837),(112,16980582607),(118,65892360838755939798630540),(119,139103322202328),(120,869299744127836317),(121,123709354016961),(122,15101239503),(123,127008962699471),(129,3984960646211910934569),(130,136905708183753),(131,89464237222577361335427080),(132,136903694934166),(133,5132068673491790788065318878486569),(134,56494339984085082871225853296320618502),(137,13208364209366677250121),(138,26296534901074886576562205),(144,127008090284167),(145,954848891298914397),(149,106115489849489),(153,127008962519209),(157,14430150708),(158,972894631527817364),(160,16979968052),(161,1032479775533247762063293653009),(164,1603336997580382213),(166,3837377668280903434245),(167,9298113844446847803421),(168,30224768984008543076139012),(170,139103590383803),(171,774711505958502453),(172,1387177410411536413),(173,31133566480215799031472148),(175,15975348772433442447396),(176,262474420308376188456381071364),(187,7969961794035753451574),(191,5111739217334263674430287539798088),(194,2109551357672841624852033526038545),(195,1072164276793168497290850508841),(196,2040039),(197,76469022657601429519638569),(198,207261968801812),(200,15101141151),(201,1787976884513071108),(202,32038895686789422668677150),(205,137454927274174),(206,9076834032590415126728),(207,16711950551),(208,12483674284),(210,89464347903048400192700433),(212,126458200227942),(213,4575283472122610548773),(215,139103255052384),(216,1950114168015593513),(217,12819341489),(218,130857454665901),(219,9335174033409303707701),(221,11400556267444791484452),(223,6247608631151459093943436681060393),(224,1612345848115896367),(225,886454532439467932373360123908),(226,309515538334565630801816657949),(227,1612345848116011055),(228,170427993677839),(230,4464566963488627695638),(232,272378244514402169588847788046),(233,9261337509272361509036),(234,25692072022792769380810781),(236,574474002033395896488501248134),(237,15101239504),(238,9187586559574310420552),(240,127007486189744),(242,1044962121573064870),(243,2039860),(244,1126035162612236463),(247,125909182521477),(249,136903627808964),(251,16510787822),(255,1581108),(258,1139516270854783028),(259,135252883529885),(260,75264081897717704300724277),(264,15101141152),(265,1607818055877165076),(266,139103724937409),(267,12953395252),(268,9002857882567748780084),(273,127007553233065),(274,117661972824128),(275,16510574782),(276,139103657705574),(277,105014636109975),(278,1139540460379021462),(279,1040457420219203752),(280,1499188),(286,1387177409069359124),(287,12617996332615961337863),(288,71636566447463096423882820),(289,1384500),(290,8302016732800856096832),(294,30225949719762040749342724),(295,1878035133500973082),(297,15503843518),(298,255046176679795866753950859272),(300,16510312603),(301,9113547359708362563741),(313,106115557081245),(314,106115489988767),(315,255046176679795873351960272937),(317,15369674953),(319,3837386676579804168214),(321,139100905914420),(322,123709554163740),(323,139100905988253),(324,136904230830134),(333,4516303814639266072807415864854003821848969220),(334,869298094659068061),(335,12953575596),(337,8782545833105299738314094001070109),(340,886396201694835028218805321801),(341,842261101920100502),(342,136904567357655),(343,8486529200182671515712),(346,1067471873238474900),(347,2535563669436711720926666868187157),(350,139104731275453),(351,1139548161256030396),(353,2109620691987296771853490812387345),(355,108311694327940),(356,109411205955716),(357,124804368744580),(360,128452205711714384043384870),(364,3837377677626752270341),(365,1071983717659230279),(366,227052842434582),(367,6653432566578965862610439078215684),(368,1139536613296578748),(369,8523427206229543993549),(370,14295834757),(371,544994935452770340),(372,3800421132487614603295),(373,16711950493),(375,138552828133500),(376,1026935627428962436),(382,15237474523478155927583),(383,3726625148993387438100),(385,118761685901513),(387,14430052487),(388,15101255827),(391,963883583378350214),(392,1035941177416278150),(393,1071983719337238694),(394,1076477972511776935),(396,127008694149296),(398,93091199058786144311549958),(403,15101264023),(407,16980549684),(409,112709740839044),(410,1139531116745236680),(411,1787975784867209222),(412,113809252466820),(414,2072807),(415,120406322233476),(416,134698496884788),(417,1387164214124421140),(419,16980041780),(420,93997782959226897801060393),(421,15101264079),(422,139102650622004),(425,13134536690777708732457),(426,108210962388052655999623236),(427,262460819782225059435908317188),(428,16980082740),(429,108202661339699891323461673),(431,14027448510),(434,626467786025566774629265080373),(437,9298185943824139755625),(439,7084410015748688412725),(445,15101264017),(447,15101239348),(449,169334790389813),(451,9298172442926567243900),(456,16711852228),(460,9076834035889151336648),(466,136904567349461),(474,15101255881),(477,139104932782281),(480,15101239497),(483,9039940542793661399240),(496,860254056261017638),(513,15436906723),(518,107598382910851808959569961),(519,93393320049403090404974596),(520,14430052535),(521,139104664338552),(522,1062977070777794724),(525,1135034664748851407),(527,13134568226422340100169),(531,108202919607636518232317959),(533,118761685827743),(534,16980541645),(537,137455463833775),(538,1071984270166769830),(552,1130530513351966886),(556,127007351972033),(558,544992733073539092),(560,136904567357641),(565,15101239455),(566,981902380739707084),(567,16980492503),(568,93698872310119710633418774),(569,981897982156275784),(571,207262103035942),(574,15101255825),(576,1639370194458083372),(577,1639378441399271468),(579,1040457422366949576),(585,1139523418150256797),(588,201218077605934),(596,1117016416135872540),(600,1130522268155822230),(608,703187724824897537175839735820),(609,1044962122311327951),(611,1387177408263987241),(623,9076770979991910400132),(624,1035953266741813289),(635,16980304065),(636,15053020599040051159118),(638,31133566489232894494957609),(639,7084207323526202368121),(647,16980304079),(648,16980476092),(649,14497276102),(653,1949886),(654,124825428261896389149515817),(655,16779108542),(660,255046176606035923052932800553),(662,213856219611140),(663,3481897),(664,216055242866692),(665,218254266122244),(666,9187541525778134745284),(667,1751958533056086060),(669,224851335888900),(670,3514711),(671,3514653),(672,3547445),(673,1135043453593067585),(674,1769972931565568044),(675,123709353918621),(677,136347764326487),(679,139104663568468),(680,3514655),(681,119311306784854),(685,3449129),(686,262462935513112367475948830724),(687,3547433),(690,1783483730447679532),(691,1824016129241759820),(692,1819512527466643500),(694,14430027926),(695,32038895664264827462058000),(699,1337602078234935316),(702,1878047778220187677),(707,3547447),(708,15385052987366054633508),(710,1396172513025007638),(715,1108004270018715783),(716,3800421132487614603286),(720,3481929),(721,2941257),(723,80273342496875),(725,15101173920),(726,1026900988382969956),(727,900800198816596040),(728,954843394345042004),(729,3416405),(730,3514709),(732,3383639),(734,864771401797632064),(735,3514721),(736,1134987379439861884),(738,255046176163273525740431646761),(739,3416421),(740,3481957),(742,1108004270018969747),(745,3481959),(750,963850593599782998),(752,819735405523927094),(754,1035908187637710950),(755,1008886589873487968),(760,16711983320),(763,14429986988),(764,1139534415213011140),(766,1387164214594281513),(767,1121524414547656776),(769,16711983329),(770,36573843389496062548303903),(775,1134992872366907445),(778,3911092592480805240836),(781,118210453299357),(782,32039854985043497118449708),(794,1842018980395655174),(796,16980558068),(805,16980558037),(808,8412679160296561352741),(810,1098995416999854166),(811,1008926177124515936),(812,1878056573977665577),(814,138555176222760),(815,15503728799),(818,14497276087),(819,762601289559132618884565319686),(820,1387155418836803613),(822,136353804877944),(825,1117012568181407864),(833,1400675013476393001),(838,1396163717603188767),(839,9298194951023394496617),(843,9298194966416557285481),(845,13134550210373489074181),(849,1071984270032773325),(857,36573732677498725781135391),(872,129757875667113),(873,9335160492370966266014),(875,134154713989189),(876,207261498900500),(877,1892571),(878,229252201357332),(879,1116972980930379896),(880,16980558014),(886,869275001425002550),(901,10920940888539839766533),(907,123158255108150),(911,138551418126390),(914,9298230997419579539653),(915,15504023750),(921,1387177408666705956),(923,3383607),(924,1396163717401862175),(925,16980582636),(926,16980476117),(927,14497276054),(928,14497276063),(929,8053588008),(933,119305065365576),(943,1139547611433074904),(949,9298285048309339881502),(950,2548021),(951,1139538264443338948),(953,105557411676200),(954,1040449725718405270),(956,8486529217774857560160),(957,4464580488031875031071),(959,16980287693),(960,16980418748),(962,15504023718),(963,968384434159108228),(967,3088693),(969,3416373),(970,16980222140),(971,119305065381960),(972,139104932921560),(975,88521222914112),(976,544992733677674534),(978,3383655),(982,16980287676),(985,136903425425460),(987,136903425425462),(993,1396172513494884393),(995,139102919057565),(996,139100905914525),(997,13134545706772720951337),(998,89464348029142593159110694),(999,9335160520960953245874),(1001,8412616123095850721344),(1002,8781695134059420057773),(1003,136904768676053),(1005,16845750444),(1006,1071984268556165296),(1007,130857454641328),(1008,3514697),(1009,128108607766600),(1012,139104731644094),(1014,89464237222577360865640456),(1015,134154713341973),(1016,170434436194342),(1017,108205871086688311559249961),(1018,1396151622304055327),(1019,7084252354570109820981),(1027,1035937873579024425),(1028,819750800968704151),(1031,2048231),(1033,99135754568056224505733137),(1035,16510189727),(1036,135255903707313),(1039,1499308),(1040,9297978755151536250903),(1041,16510361772),(1042,9298185943824139460677),(1044,16980304062),(1046,13208337187766832390185),(1047,981897982156210240),(1048,1396163716931985415),(1049,869298093987987615),(1050,869298093987979421),(1053,15503728817),(1054,127558852673712),(1057,1892542),(1058,1076486768202145926),(1059,106113677393948),(1061,1843401),(1062,1135026966690889852),(1064,138551350992993),(1065,4464580466589988864008),(1066,16980558031),(1068,1035947774888738918),(1070,1116998269093740641),(1072,1433759),(1077,74961702823783672702181417),(1078,1135017063770292289),(1080,1135032457134612545),(1081,1135007168165584950),(1082,2941239),(1084,2109531549725444853037173026586632),(1086,136903627808925),(1087,9335061412629206269980),(1088,9297978721614351212598),(1089,1008911878036856928),(1091,1135024760351801409),(1092,139104731127967),(1093,136905574121688),(1094,1396172513696210991),(1098,2072805),(1101,135255031472287),(1105,134154915848261),(1107,15200585535083281694728),(1109,12544240884268099248148),(1110,123709488177312),(1111,1387164214929825837),(1113,136903694917765),(1114,15101264065),(1115,15101264029),(1118,1581231),(1123,14430150815),(1124,1695934),(1125,1387155418501259293),(1127,15101190304),(1128,1130534363924660398),(1130,15101239456),(1131,15101239489),(1137,136905573990601),(1138,127008090284239),(1140,136903627808916),(1142,1139547610493419735),(1143,137455597453414),(1146,139102651064477),(1148,206716306792489),(1149,138003206561927),(1151,206716307021865),(1154,1794202),(1155,15101264077),(1157,257522661737839316826474324009),(1158,139104864895076),(1162,134154848739476),(1164,3099179116718851145732),(1166,139102718173380),(1167,136902083084342),(1169,127008090284182),(1173,16710983744),(1175,139104127606967),(1182,14430150839),(1183,206716307038249),(1184,6715317451105015078933),(1190,75264709114047156185727048),(1191,1878056573507805204),(1197,41210692555853930493609074360077066271),(1199,1387164214124322821),(1200,93997782959210404992327709)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x150a181c3af0605 0x116c3af43ad8002 0x11ec39d41b7836e 0xf440db86f70206) (w 0x79c37f824b0cee 0x140428a41b78dfe 0x241c41743af89d6 0x132421b83a10616)) (q (w 0x2e4407851b0456 0x1205cc49b0db6 0xe04110821d0062 0xe860b284768457) (w 0xe843d2828d0fe5 0x112c2c443a18bd2 0x3ee13e80fa876f 0x88207fc0ff0439))) (q (q (w 0x8820b1c163015a 0x92435f40ff81fe 0x71616981c484fb 0x97413485110e1d) (w 0xf5611d86a88793 0x5e0c080170f95 0x15e4207852f0b92 0x40c23d83c90bfa)) (q (w 0x19441ea843f02ca 0x1c140c487070cf2 0x1c340f3870d0496 0x1c321e4c70d04fa) (w 0x180c1e443e78492 0x92c38643c98e1a 0x1b943cb88e287e3 0x6cc25943fb8e1a)))) (q (q (q (w 0x6c0e141b38fd2 0xa200dc3430f96 0x15e2014c70d07e2 0x42c0df82b905a2) (w 0xa438283d502ca 0x624383841309f6 0xa61f886790e1a 0x1e9410e828f00fd)) (q (w 0x17f423f85750e6e 0x221a0dfc1650206 0xa61e487030052 0x10fc38284d107f5) (w 0x6243838029088a 0xa61f886790e1a 0x1c3413e870d03ce 0x1e8213ec01d043b))) (q (q (w 0xf9a0e5c1cb039e 0x720e7c6bf003a 0xb429d42b98002 0xb462718638805b) (w 0x122c3ca81e90f91 0xcbc31c43d586e6 0x91c03643e789d6 0x19cc0c4885887e3)) (q (w 0xff646a866c87f7 0x15a210bc21700d9 0x41e4429b8536 0xa4c147829a8793) (w 0xa4e15c83c8851f 0xb214dc43d083d 0x56190831b002a 0x18ca016c8810d4d))))) (q (q (q (q (w 0x1aa2091c123029e 0x82a0a7c6a706fa 0x13cc10e42b9881e 0x806100806c8643) (w 0x1b7a1e4c8751059 0xb0a1ffc0b7017a 0x179a161c44b05a6 0x119c03644018a42)) (q (w 0x107e125806c8813 0x108629f80ff01d1 0x1da161c1470585 0x7ec03c807d06c2) (w 0x1460288135032e 0x1de1df80b70211 0x18b203cc7a5030d 0x16b2084c6210b8a))) (q (q (w 0x41a0fdc5e10b8a 0x10821b0c1470aee 0x10862ba857b0e6e 0xbcc17b87270e25) (w 0x64a214c1470e22 0x64e0b285990e16 0x126c243883b0fb9 0x1912218c44f0e4e)) (q (w 0xb1441a828d0ef6 0x1e7c0c987131076 0xc7412e85650c56 0x57c10587330d82) (w 0x113438a8523041e 0x131c2c388310abe 0x64e47c85f50a82 0x1e8414784310d81)))) (q (q (q (w 0xb7c389817b02fa 0x14b42148593105a 0x5140a38711070a 0x1f8441884c70326) (w 0x161c2af85410f4a 0x23e42fa85e90be6 0xc5c38a839b06fa 0x1f7c32b417b889a)) (q (w 0x11c20bec0f7089e 0x24c32288470152 0x14dc3158549106a 0x1c54399858904e2) (w 0x17f412e8343028e 0x13ac03787e88127 0x131c049406f8936 0x15042e3814902be))) (q (q (w 0x23e42fa85eb0b0e 0x51c0c48719089a 0x123c09e84b48127 0x83e264880e8327) (w 0xd3c32b828f8986 0x20ec368822308ae 0x10da111c49b075e 0xa8426483ab1012)) (q (w 0xc2c421880f054a 0x7fa16fc4e90936 0x8d403686ab0126 0x5f4388806f0e36) (w 0x195c22c86e71076 0x126c1d7822305be 0x624359871880df 0x1c0c1538645051a)))))) (q (q (q (q (q (w 0x24e15086ab00de 0x20ec0f086db0cad 0x24e04986e708b2 0x24c3888133045d) (w 0x195a049c2a50542 0x20ec3ef883d06be 0x13a404985170a02 0x5ec0ff40938936)) (q (w 0x1c6c03682350d56 0x24c22a86e7035e 0x62438c806f0e06 0x1b2049c09308ae) (w 0xa7c16241338316 0x62e22f876e82fb 0x16ba0ecc45503b1 0x42ee83bd0266))) (q (q (w 0x97415f42238b5a 0x29c15c83a90962 0x56c110847b0122 0x21640b283490206) (w 0x86c099847303b2 0x1774165822302ee 0xcfc19c82c90002 0x1b42d681470666)) (q (w 0xe5c043845c8267 0x4cc2d884d90766 0xb1c00085dd028e 0x91c03685ad0892) (w 0x92436f85c10267 0x10e422e41d983fe 0x121420c8365027e 0xe5c04381d90316)))) (q (q (q (w 0x1b7c00085dd0766 0xb1c16581ff0492 0x1b7a0c5c5c109b2 0x42e041d98a4e) (w 0x7641d8891c8443 0x62c2de85f90bce 0x8842ee85c1058e 0x766234806c8317)) (q (w 0x13ac15e87810265 0x62c23685270b7a 0xce419985c1067e 0x13ac1dc84de8267) (w 0xccc19f822188da 0x4cc2f3818b0672 0x16b41a487f08267 0x8240bb83a902ca))) (q (q (w 0xb2c12583bf00da 0xfec2d882c9058e 0x11b4099867309ce 0xce4199833f0316) (w 0x82600083208267 0xb8a029c0a300a5 0x13ac0ce40a38662 0x88e26782d0833b)) (q (w 0xe62117c3b91169 0x13ac40b424789d6 0x14600380508497 0x1c215cc4450a39) (w 0x24416c407181e2 0x7e60fc806c81e3 0x1b215fc45f00d9 0x8e403642c988ae))))) (q (q (q (q (w 0x8ce119806c8473 0x1b20f8c1f100d9 0x15c036405580aa 0x13e027806c80af) (w 0x1b211bc23700d9 0x5bc036416d82da 0x54e0a9806c82df 0x1b2121c24300d9)) (q (w 0x5e40ba406d831e 0x5ce0bc817282eb 0xf9a0abc17902ad 0xce419f846d0266) (w 0x4ce0c585c10666 0x6e40ab41798a42 0x55e2688535082e 0x16f20c5c1ff09fd))) (q (q (w 0x63e099852307e2 0x4cc200822f0bb9 0x16b413d85ae8373 0x13fa168c449089a) (w 0x4ca0dcc1330372 0x9c41c142d989fe 0x151c1e28013072e 0x17d42a081790bce)) (q (w 0x4cc16384dd09ea 0x1bb216fc18f05a2 0x169c27a85f50546 0x16b40dc818f05a2) (w 0x151c00982d905be 0x75c0b94013858e 0x4cc0098400831f 0x126024855c8027)))) (q (q (q (w 0x4e09980130315 0xce40bc82210bcd 0x4e0098333067e 0x5e6009841f0dbd) (w 0xf2c2ee837d0b61 0x62e00986df077e 0x55c13481bf0b59 0x4cc11d81e70bc2)) (q (w 0x6242f282cb058e 0x4c36f82490b7a 0x79c36f415782f2 0x8ec0fd41b98026) (w 0x16bc0c485e505ee 0x16f4099826908ca 0x116c0bc81b90492 0x6fe00986df02ae))) (q (q (w 0x17f42d880f1081d 0x6fc01481770722 0x116c2d681b904d2 0x5e40c581570872) (w 0x62412485e50b7a 0x4cc16380130dbe 0x7e40a9806c8027 0x10dc0b982c88053)) (q (w 0x203c24d84c9085e 0x1afc1dd86ba8267 0x1b120abc2490d9a 0x6820bbc1890492) (w 0x14420bcc1f903e2 0x1243e6418b925e 0x62a024c44b0fda 0x1ad4134873504ba))))))) (q (q (q (q (q (q (w 0x1240b0872906ae 0x22c12f82650ab2 0x12617f80910e5a 0x82c2bc85c906a5) (w 0xca2024c049028e 0x1b02048c05703b2 0x3ea0c5c5230126 0x242c37a406780ce)) (q (w 0x62438987d7083e 0x14bc2e9801a8343 0x16042c187930b8e 0x68420487c30373) (w 0x1b040c48713052a 0x17c438c41a18492 0x7e63a08644837f 0x8ec0f381a10d55))) (q (q (w 0x1c440c48713087e 0x6860fc8719037e 0xe5a0dfc5f10e21 0xf243e141f985da) (w 0x51c109835283f7 0x97e1e985f08443 0x172c269869b0de9 0x17f400c88e3081e)) (q (w 0x10fc0b2871504d2 0x238a132c1890e26 0x1c44132871b0826 0x8ec0f386ab04be) (w 0x1b04279839b07a6 0xa2212fc41f0492 0x1b9c12486c104ee 0x624389841f04be)))) (q (q (q (w 0xf2c2f8425f83ce 0x1bd212fc25f0e22 0x14212fc25f06fa 0x5ec373405180c6) (w 0x1aac00d871104f6 0x157c1be86f5046a 0x17ac2e385f50a82 0x7fc49f85e90f4a)) (q (w 0x6bc38d80930e26 0xfc412f87190736 0x1c640d7871b1106 0x1c4a00dc39b04be) (w 0x1442031c6c100de 0x1c6a037c48b0366 0xe8a0bdc18b067a 0x105425c8323064a))) (q (q (w 0x8042fb81530912 0x225438d85230d82 0x110c3bc843909d6 0x5ec38984410dce) (w 0x6e00d870282f7 0x136448a417b82f6 0x604022856e8317 0xc7404483570f9a)) (q (w 0xd0c0af826d04c2 0x257c2af85fd028e 0x70c1f840458a82 0x17d42f4855f0f4a) (w 0x8d435584f501e2 0x1e043d687110dea 0x6bc159817b00c6 0x13ac15e406383fe))))) (q (q (q (q (w 0x21c0c586f48387 0x17d42a0820d1196 0x9740ff81af09ea 0x5ec03182810c56) (w 0x62e2c683f080c7 0x140a2870b08b9 0x161c0b287c3098e 0x13d42fa85410abe)) (q (w 0x19141f880a9015a 0x1c4c38a861b015b 0x2b212fc39b0126 0x18ac0ac86f5118e) (w 0x24c389871504be 0x13d42fa85410736 0x13d42fa85870316 0x1c5c0ff80930e26))) (q (q (w 0x18c0bd801b0e36 0x24e197842c80c7 0x2b612881550805 0x81436987cf1052) (w 0x8c40498657101e 0x143c27d834d065e 0x55638d81af09d6 0x17d42a085fd0e21)) (q (w 0x22541338713127e 0x161c3e186ab10fe 0xa34389893f0bea 0x13ec0d78829101e) (w 0x55638d86c102aa 0x18e20c5c87f1051 0x13ac3e386d301ba 0x120c14d86e681bb)))) (q (q (q (w 0x7a419b85db06e6 0x1bd412e87c9041a 0xd143bf848b0f2a 0xc445780dd0cae) (w 0x13ec315818b0d56 0x15042c384eb0a1e 0x1e942f585c70bea 0x1c4c36084f50bd2)) (q (w 0x62e38d81af067a 0x62a128c4eb0c95 0x94437a87110afa 0x1c6c0d784f50bd6) (w 0x128c3e4418b8d82 0x19a415f81b30c56 0x15040c584850f02 0x13ac36084f50bea))) (q (q (w 0x6bc12886f502aa 0x2b426641558e36 0x20a41a382050da6 0xcf40aa834d065e) (w 0x1c6c0d784fb09d6 0x5ec03186c10a46 0x20bc25183ae80c7 0x70c28780930506)) (q (w 0x5560c6893e815b 0x5ee18880b70ad9 0x173418880570655 0x63618883aa8317) (w 0x13ac05b818b077a 0x1bc417418b883a 0x13ac24d82c9075e 0x1504106406f8a1e)))))) (q (q (q (q (q (w 0xb341c785b7035f 0x23c12e80130316 0x62e35e862307be 0x2de18880b70755) (w 0x128c3e4818b06e6 0x1b14009850f0366 0x1dfc27580930916 0x62c0ec80b68317)) (q (w 0x143c275848b0a22 0xac205bc06f0026 0x5ec12c80df0822 0xebc41483d70946) (w 0x13ec03780b7105e 0x2de009850f09d6 0x51c06fc08f08b9 0x192c0a086230d7a))) (q (q (w 0x13ec1d784a301b6 0x2254361844909d6 0x51c22480de81b7 0x17f43c788fe81bf) (w 0x24c3ca814184ba 0x1b0c05b80db105e 0x13dc00988950a1e 0x13841f882ae816f)) (q (w 0x87c39b85e909ea 0x149c0538829051a 0x144206dc001003a 0x13ac0c6417b8386) (w 0xe9a0c6c50f0317 0x13ac0c6825f877a 0x102c1aa81aa831b 0x36c0c641ab8536)))) (q (q (q (w 0x18c000801d112a 0x36c27b86a081b7 0x18c2938001003a 0x104405f818a81b7) (w 0x400e80db0a1e 0x1e540a0806e817f 0x122c0bd80930d86 0x126c1d7800b00df)) (q (w 0x225428780b7017e 0x18c2938001003a 0xebc037800e816f 0x72037c50f0936) (w 0x17a205fc00109ee 0x13d403cc5f500f2 0x8b431140db8d8e 0x11ec39e86bd01be))) (q (q (w 0x36c35080c505ce 0x1f4c20340c5828e 0x7a41a283730906 0x176c06e87c9001e) (w 0x232c0a583370c46 0x15042e3820b041a 0x86c27a85f50bd6 0x13ec288825d0ee6)) (q (w 0xabc062802b09d6 0x143c361806f0d8a 0x1b4c12b83d680df 0x92c0078829103e) (w 0x13ec037848d0916 0x742037c50f09d6 0x72c0e08169038e 0x98429985650392))))) (q (q (q (q (w 0x161c36e87a50702 0x17d42f585e90296 0x23c27a845d01e2 0x1be44a806e818b) (w 0x1af403780ad06b1 0x7405b80bf04a2 0x18c29085270002 0x5d4026804080df)) (q (w 0xb140b283e08083 0x8d409783f10d6e 0x136290872b10a2 0x12e425a84390936) (w 0x2de347804c815b 0x17cc47f40bf8a42 0x209416488130fc2 0xfc259872306d6))) (q (q (w 0x1bc430c80bf0936 0x1484056837306ee 0xd7405e83aa815b 0x13ac1d784b5001e) (w 0x36c24d80b681b7 0x1bc1c482ef015a 0xf41de80630a42 0x1bc1c482ef09d6)) (q (w 0x3a056c0630a42 0x2de24d8459075e 0x1cac026844307e1 0xe241778851016e) (w 0x1f6c0cd404d8a42 0xebc007848f053e 0x214402680bf0936 0x36e290838905de)))) (q (q (q (w 0x6f407382c101f1 0x145428d85f70a06 0x13ac006833b0942 0xc3422840e78c36) (w 0x2fc0cb843302e2 0x2b4073804d01b6 0x21441c482ef09d6 0x136031852100de)) (q (w 0x8d442981650d6d 0x2b639584430096 0x1bc411a80bd0081 0x128430c8075015a) (w 0x7d441d88190406 0x13ac02681df0402 0x21441c482ef0c36 0x10603780630a42))) (q (q (w 0x214402088bd04e5 0x542020c06300de 0xe3c1c0826d05aa 0x11742f585b30dba) (w 0x85c04780c509ea 0xac398872b0d1e 0x1adc37886330246 0x2ca026c3890466)) (q (w 0xb240b783af03ca 0x13ac100804d0936 0x92026c38905de 0x8aa03ac72301be) (w 0x8d41c086b706ae 0x9842c387a5028a 0x17d42f486d904da 0x7fc04788f902aa)))))))) (q (q (q (q (q (q (q (w 0x113403a803f0e56 0xdf439886f1009a 0xcb4180404d8c66 0x584126859b084a) (w 0x5141c783810a62 0x17a436c85b30f4a 0x24fc13682610bd6 0x94221808f02aa)) (q (w 0x1d4202803f0e56 0xc5c1be802b0e62 0x1d601d856c8057 0x1e1c22e813f00da) (w 0x341c482ef000e 0x2b604781d9009e 0x15b42fb803b0051 0x2dc10b80ad0d2e))) (q (q (w 0x8040ec804f0006 0x18cc02687870056 0xe2417780410246 0x18c03788510a42) (w 0x2142003c007001a 0xe4087402987e2 0x30c281856d01ca 0x1dac153861b044e)) (q (w 0x36275800d0c9e 0xa8435b88210399 0x73c421802b851a 0xe607e803f0e46) (w 0x10da01dc3b30b2d 0xe4186803b041e 0x17f201cc4e90936 0xee0ff827504ba)))) (q (q (q (w 0x193c47f85f50a82 0xfc41d87230072 0x1e401240398e02 0x10638f873111fe) (w 0x8d435b83a109e9 0x1c8c13d86f105ee 0x340e7804d8082 0x148438088510a4e)) (q (w 0x1c7a006c0290886 0xbdc1f584430c0a 0xecc01e404f839e 0x9ec378804f09d6) (w 0xe439587010e46 0x1adc03c893e809f 0x13a03cc1ff046a 0xe4395800d0082))) (q (q (w 0x148429380070052 0x1e031806f10a2 0x2132006c4430099 0x20ec0f084590db6) (w 0x4bc01582c48053 0xec2fe863304ba 0x15040ff87310546 0x23e439185f50e3e)) (q (w 0xa43788431089a 0x1c04006872b1076 0x1bc4288527039e 0x2132006c0630a42) (w 0xa624d8459075e 0x1c8c01480790e55 0x1cc4378827b0606 0x29c2c640298e02))))) (q (q (q (q (w 0x17d435b83a70b0e 0x1cac47c893d0766 0x114391402b89d6 0x2c02980a30c66) (w 0xecc01b85f511ca 0x113439881ff09ea 0xdc1d983a6806f 0x126c1d782350d6e)) (q (w 0x13ac38080290056 0x21442908527001a 0x17aa006c06300de 0x1bc40a388ff076e) (w 0x5cc3c283130e46 0x7fc24d8843054a 0xa61c482ef046a 0xa3428d84970845))) (q (q (w 0x5942f487a10f4a 0xa43958443127e 0x148400682350d6e 0x1c031806f10a2) (w 0x18c037885107e2 0x18e41dc83c6800f 0x13ac287880f076a 0x400e800709f6)) (q (w 0x12cc12084b6801b 0x5b424f81f1086a 0xee41fb40298592 0x48404b80128057) (w 0xfdc1a58386806f 0x1c29183b9048e 0xd2c1224039801a 0xe41dc824707ee)))) (q (q (q (w 0xc1c0094039800e 0xed401c403b83de 0x148c1124039800e 0x106006803905de) (w 0xfdc1b388a30635 0xbdc00383c5008b 0x13d42f987e10e56 0x3401c8523003a)) (q (w 0x7da026c04109ba 0xf14022804f8976 0x1f8417b8041000e 0x1c8c08984970be6) (w 0x13d42f487a5009a 0x1bc401c801d0d1e 0x13600685230e56 0xe542d28087035d))) (q (q (w 0xe4a022c007008a 0x38c041800905e2 0x11425d84dd04b2 0xdfc28083d704e2) (w 0x4c40948375105e 0xd2c1fc83f7050a 0x1b3435d8007078a 0x7417b8041001a)) (q (w 0x1aec36284410072 0xf040204009809a 0x2132004c0070012 0xe622780f70d46) (w 0x5e421787d50fb5 0x13a424d82c90052 0x16aa020c5030992 0xd2c319884d0262)))))) (q (q (q (q (q (w 0xbbc380808f0772 0x104012870105fe 0x1c8c407882506d6 0x1c04177849b0072) (w 0x148c00486db0de2 0x2342020c00d000e 0xe4187835d03ae 0x113c01f87270f0a)) (q (w 0x126c28d880f0db6 0x1161ba81da8073 0x148c02086db109a 0x13600680070012) (w 0x11ec20687ef129d 0x69430c80a5096a 0x140c24d804f028e 0x157c1b88723101e))) (q (q (w 0x13d42f585c70bea 0x13401c841b0592 0x1bc400380090082 0x148c0128523001a) (w 0x1c01c836b001a 0x362918009001a 0x145201cc3c506f5 0x115418c81b503a6)) (q (w 0x126c003800d06f2 0x1a8a006c00909d2 0xac1124041889e 0x20bc0038375001a) (w 0xae004800d0db6 0xac18580b90755 0x242748007044a 0x114417402b801a)))) (q (q (q (w 0x1c004802b0db6 0x6d40e94009801a 0x22006c49b107a 0x26015800701ea) (w 0x3c009402b87e2 0x1902005c00b0022 0x740a7837d0ef6 0x241178006801f)) (q (w 0x1b8c17b83a08023 0x6a40a7837d09ea 0xac4038011003a 0x4446b80088023) (w 0x764218011800e 0x13a40998075086d 0xae40784c90936 0x1161ba848f0969))) (q (q (w 0x3c015830b0016 0xa9c152802103fa 0x2400e828d053e 0x4424d80070db6) (w 0x2c1ba80f2801f 0x233a00ec6db04a6 0x7f4022800b0582 0x126c007801d053e)) (q (w 0x2400380110db6 0x1c1088009046a 0x1e00480070272 0x26045838d0029) (w 0x146c47d88450745 0x2a007c4eb0a32 0x122c0054011920e 0xee445b401581ba))))) (q (q (q (q (w 0x862758638803b 0x143c06e83d50015 0x1d02015c4eb09f6 0x123440f4045877a) (w 0x2a026c2870a22 0x14e09280d900e6 0x126c1d7828f0015 0x24c1d7800a80c7)) (q (w 0xfa4086406f8a1e 0x1634053873e80e7 0x1e1401f818e80eb 0x21540778010807f) (w 0xc2401d401189d6 0x1bc25182828077 0x104005406f8f02 0x7e2020c49b0db6))) (q (q (w 0x1dfc005407989ba 0x12f40f482728147 0xe4c1ca802306a2 0x26c09e809b025e) (w 0x1c6c47a862a814b 0x1fda056c26904ce 0x51c2c440b384d2 0x143c00a873a816f)) (q (w 0x10241df88ec802b 0x173c2e481aa8173 0x83436e85790b3e 0x168c21340bf85a6) (w 0x178c24c86350012 0xf6c1ec84f90ace 0x1ca41c580be8013 0x1e5412e87c90052)))) (q (q (q (w 0x1c8433986ef05a6 0x2254287802b01ba 0x141415980b9009a 0x1ca2014c3db07b2) (w 0x10f43e481b3093e 0x19cc377848b0f2a 0x143c01580dd0e42 0x10e4275804d112a)) (q (w 0x2e401482b3017f 0x2e612886fe8053 0x8e400a40298052 0x2e200ac0290566) (w 0x107c00a863107be 0xa620488ec802b 0x1972061c0150a85 0x5600a80c30a4a))) (q (q (w 0x30e0a382130f95 0x31629282510e69 0x1cd2015c04d0055 0x11ba05cc5250172) (w 0x1cd439480d98936 0x223400440db8a4a 0x1bbc294834902b6 0x225401586b50e42)) (q (w 0x36c1f980bf009a 0x1cd405c83df0c62 0x149400a82b30e5a 0x1494111872a8013) (w 0x2fe00480b98312 0x2443e82230e01 0xe9439140db8a4a 0x30a06fc2230e02))))))) (q (q (q (q (q (q (w 0x7cc47482cd010e 0x37c11187010c1e 0x24292801501b6 0x6c42e540db817e) (w 0x38e1df82ac81bf 0x5941a487f50c9d 0x1c8c11d802d0e82 0xe241df822301c6)) (q (w 0x149400480bf01b6 0xefc0d04009802a 0x561758009083e 0x1c4c06183a50e21) (w 0x107c16680ad0312 0x1bd40f988e9010e 0xbfc388402d833e 0xeec47686e708b6))) (q (q (w 0xa4042808f077e 0xefc31583e5010a 0x2400a802d033e 0xa611b86b4802b) (w 0xdd400586db0339 0xee41fb834b06f2 0x54056c719005b 0xf7436640098012)) (q (w 0x1f7a00ac6bd0d82 0x18e24d80631076 0x2436584f70e69 0x30e0048742817f) (w 0x40c3e5850701bd 0xb941ff877481b7 0x8c219827281bf 0x30c06d872901be)))) (q (q (q (w 0x12f426e82cd0e42 0x19541c986b50976 0x154c04d812f046a 0xf741f186ff0c62) (w 0x1b2c1cd8719017e 0x24365822f0012 0x25c01e80128047 0xf7c35e88e91166)) (q (w 0x1b041df84e70c46 0xf601182490012 0xf443e82230029 0x67c00480230492) (w 0x19407d40098046 0x8e0408012802b 0x9e1ca8027006d 0x185201bc09f00f1))) (q (q (w 0xb3c018842505ea 0x15ec2da838f05aa 0x1b7446585810b9e 0x10841064031811e) (w 0x2426e8395010e 0x1cd4138839b0aa6 0x231c326811704a2 0xea201ec6310e32)) (q (w 0x2584179858d014e 0x59401e87210b8a 0x94439a82710e86 0x1bbc318839b0aa6) (w 0xf627586b50e52 0x97413887810e69 0x59422287210062 0x1bfc047874302b6))))) (q (q (q (q (w 0x1cb40048729007a 0xf635a86ef0c62 0x153c1cd8553004d 0xbfc39040278dfe) (w 0x18c4013808f042a 0x8a013c6cb0dde 0xe6c2a98121006e 0x17402d83568047)) (q (w 0x12d406582b4806f 0x17609a837700fa 0xde02580370fd9 0x34c01b805d0c2d) (w 0x1304074805901a2 0x14fc2bc852f0e5a 0x45c13885fd0af6 0x147c0c9829e806f))) (q (q (w 0xdc0438395097a 0x23941d7864d0016 0x1c8424d883b118e 0x241cd85530046) (w 0x8e39a87190c62 0x714390844f00c5 0x9c39a80230dfe 0x18c435a803d0e86)) (q (w 0x1b2c11a86cb0dde 0x20a2011c6cb045e 0x121420a815306de 0xe3c16682b30f02) (w 0x16d44558721057e 0x2437786690af6 0x8c06286ff011e 0x111401840278c62)))) (q (q (q (w 0x1bfc2a1802702ca 0x1bbc3968009018a 0x2b4011863104ce 0x31401140278e52) (w 0x9c01440318e32 0x9c110890c804f 0x23c01182670dde 0x150c31880310dfe)) (q (w 0x150c06c80230e32 0x8e01687190046 0x196414c85cf00fd 0x2584138847f0f86) (w 0x1c8432687350206 0x18c413d88c704a2 0x70c17040278046 0x15d439b8074805b))) (q (q (w 0x1c84016873502b2 0x9c37f808f02b6 0x1b2c3a182350d6a 0x1ca401183bd0c62) (w 0x14cc02d81ec804f 0x69c2a285650ae2 0x34c068816b0576 0x223413380ff052a)) (q (w 0x14fc2c780e901d6 0x15d42bd87930e6e 0x31437f808f0cd2 0x474133872d0012) (w 0x11432680290c62 0x1c6401387290046 0x1fd43a0864c8053 0x1bfc33485750e6e)))))) (q (q (q (q (q (w 0xef43188165018a 0x199435a402d8046 0x1ca40138029005a 0x9e38c8023077a) (w 0xef401383050a25 0x8e01183b50046 0x13ac09780151045 0xbd40394015819a)) (q (w 0xc7c1fa82cf05f6 0x16cc2d085bf1026 0x11142c085830b0a 0x9e08c836d0096) (w 0x60426381450009 0xfd42e1855f0a82 0x16340b181010152 0xdb408c80270f86))) (q (q (w 0x9e0b284450096 0x1bfc01380150c2d 0x1cb4004839b0766 0x8d435a861b0c9a) (w 0xa601184f70e6a 0xffc016c0671045 0x13ac097809b074e 0xffc02888228063)) (q (w 0x1bfc0138617074e 0x13dc39a80290062 0x186c32682350d6a 0xe6c365874309d6) (w 0x1ca4011872d0012 0x124c33940098dde 0x13ac28787c71112 0x47c05d82ab0a86)))) (q (q (q (w 0x1e5413c86d2804f 0x143c02680dd0ce6 0xa629284eb0e6a 0x8c01480270045) (w 0x2638c80090566 0x9e00484eb04bd 0x2f41ff80950059 0x1b2c09784eb004e)) (q (w 0xac2a140278046 0x2415987190046 0x740114009804e 0x8c00e8008804f) (w 0x1d0c06c85428013 0x8a014c0090e32 0x2dc024402b8c36 0xb637780290896))) (q (q (w 0x8c47a86ff121a 0x1b2c2a1802b0d96 0x19ca015c7190056 0x126c47280a5075e) (w 0x8c00483b309de 0xffc06740318d96 0x5f43f680510086 0x185c12e82b7002a)) (q (w 0x6ec1058559010e 0x51c05b82ff0586 0x18c21c844f0e42 0xc437f80b51076) (w 0x8c09780090e5a 0xac36584f70e6a 0x5637787190052 0x1c6401188f50a85))))) (q (q (q (q (w 0x225439a4023802a 0xb439080298a4a 0x5438c80230dfe 0xef42894015804e) (w 0x260048015060a 0x28a00ac2d70299 0x5420740238a1e 0x9e292872a802b)) (q (w 0x134c1df80c90065 0x21c00a820a8057 0x51c43e83950166 0x1b1436186a10d9a) (w 0x6241df82490d76 0x1fd200ac23b09a6 0x59432787230372 0x9c439802d8a4a))) (q (q (w 0x10e42048015004f 0x231c11d87d70046 0x6241df819d0be2 0x173c0c3891e802b) (w 0x10f41a980b70b96 0x1b1436386bd0d86 0xc612481890d76 0x107c2f880150172)) (q (w 0xa340fd4033877e 0xb4215800f05e6 0x6241118871087e 0x107c2f880150062) (w 0x3b2016c033077e 0x2ec05e801300c2 0x2504306812d074e 0x1ab417f82c3010e)))) (q (q (q (w 0x67403b84e70d4a 0xefc20f85f10312 0x4e00a802d0f6e 0xa5413486830f85) (w 0x1c4c0df86c10d56 0x8c0158645010a 0x6240ce8249118e 0x5611d83bf083e)) (q (w 0x1b0c350834900e9 0x18ba011c6c50d7a 0x4400e8085038a 0x1bac38986f90e3a) (w 0x107c0c485f1002a 0xa340ea4011877e 0x3c316811b03d6 0x1c4423e801d0c26))) (q (q (w 0x8ec00a80230dee 0xefc12485f1083e 0x524371402b8312 0x15e420785c901e2) (w 0x1882016c43f0bfa 0x1aac35281c5003a 0x9a4015802d0f6e 0x8c0088223010a)) (q (w 0x107c11d8013002a 0x9241df81890be2 0x163404580048023 0x58c48580f108fe) (w 0x10fc081834902b6 0x1b0c35e86a10c7a 0x6240ab86c50d8e 0x22b4063873e800b))))))))) (q (q (q (q (q (q (q (w 0x5941a487f48027 0x6fc37a86450d56 0x1401380130e26 0x107c3eb823b0e82) (w 0xc5c1dd84650be2 0x6241df82490022 0x1c32002c39b0012 0x9fa004c0050a96)) (q (w 0x197c394401182ca 0x1bbc11a86b50b32 0xb6a009c0050e1a 0x1ce41cf815d051a) (w 0x15d439b85b905ba 0x10c424d87210bfa 0x1438685990e52 0x4c32683eb0dde))) (q (q (w 0x1438682350d6a 0x111400880b48027 0x1438686ef05ee 0x561be86fe8023) (w 0x17f4011c72104f6 0x16342c08793004f 0x1438682350d6a 0xbf42ba80268057)) (q (w 0x4a013c0050e1a 0xae32f87290056 0x147c146803f12b5 0x116400186730a02) (w 0x9c39487e31076 0x1438682350d6a 0x4c015864d062e 0x229a001c6cb0e86)))) (q (q (q (w 0x12c17b84450572 0x2184139401386da 0x18c404d80d71066 0x49c1ee83e30dfe) (w 0xae2408508804f 0xac1b486d70635 0x1ea015c72109ba 0x18c4139805300e2)) (q (w 0x176401586ff011e 0x4ac043870b0a5a 0x167430b820d098e 0x17142fd85570aea) (w 0x11140b282b90026 0x9c32f872905ee 0x1d0c05386ef054e 0x193409380b10156))) (q (q (w 0xc11a86b5015e 0x2436580050e1a 0x1e941ce882c804f 0x8c2fe843f0aea) (w 0x1934013865f0e52 0x1c3411a86b5015e 0x1d0c00186cb000a 0xa7412d82068007)) (q (w 0x8e1f5864d054e 0x20ec30b80130e51 0x2462009c8330256 0xd0c1c2823f0292) (w 0x16143c985c70a7a 0xa3410f837d0b02 0x20ec21882c50e42 0x193405780110e52))))) (q (q (q (q (w 0x8d435a80230026 0x9c4318812f07e2 0x1438686ef0012 0x46001825d0d96) (w 0x4e03f88750b19 0x1ca2011c0d71065 0x1934057801302fe 0x9ec04d87210046)) (q (w 0x1ad41f883170e1a 0x54002812f046a 0x9c4131826f0c62 0x97400880090a0a) (w 0x1438686cb0006 0xe002870d075a 0x26001846b0e31 0x1a4023815d0069))) (q (q (w 0xafc333806d05f2 0x3541274011880a 0x44390805f0c3a 0x1ac0f183ed07de) (w 0x1cb406781370c2e 0x2bc14a80030e32 0x16142a881df0b06 0x8f40468089010e)) (q (w 0x1e4c10581a3027e 0x439a868d0b02 0x1ad43a1811504ce 0x23ba008c0050e1a) (w 0xe5402f84bd0552 0xe52009c6ef0e42 0xfb41f7801309ba 0x1cb402a861700d6)))) (q (q (q (w 0xa540018719078a 0x15442c185d3015e 0x8f404680870b0a 0x16043c9820b0346) (w 0x99c00087350d1a 0x1d0c004864d022a 0x4e002870d0d6a 0x193400983270021)) (q (w 0x1c641e286ef0012 0x22dc31840098006 0x1c641e280090023 0x1438680150006) (w 0xc38c81910013 0x1b41b183148027 0x40ef813f0e4a 0x1e4c13381150416))) (q (q (w 0x9ec254868d0b02 0x15c1bc832b0122 0x1c6400483cf03b2 0x1d0c009864d0006) (w 0x54002870d0d6a 0x2611b80050e1a 0x14386886b0229 0x11ac32683c50012)) (q (w 0xc38c88d70d96 0xc38c83c50022 0x1438680150d6a 0x52009c2350023) (w 0x1c64002870d078a 0x19642ac40238006 0x20c1fc4027820e 0x6643398905072a)))))) (q (q (q (q (q (w 0x13741fb881f06ea 0x4423580270e42 0x1bbc025863104ce 0x4c365800903d6) (w 0x5400187190696 0x26002870d0046 0x2430b80390029 0x1400187190e1a)) (q (w 0x4c400283fc8013 0x212c00187190012 0x1b0a001c0030e32 0x92435e40098492) (w 0xba4124863c8023 0xf3423086f68027 0x14114872a802b 0x1ada011c0030312))) (q (q (w 0xa3437040278412 0xb61e183f88057 0x1baa011c5250045 0x116c4a64031820a) (w 0x7a019c1dd04f6 0x1be200fc8c90942 0xbba018c1890062 0x107c00140358a4a)) (q (w 0x175c0af8194806f 0x40c1ad84fd035a 0x2417481470b8a 0xf2c11d85f10d42) (w 0x5dc22282f70492 0x1410e80111256 0x8c004c0370006 0xcd4070800a8047)))) (q (q (q (w 0x17c418b88710efe 0xe600180090796 0xe413b8525004d 0xc002821d0476) (w 0x8e01180370012 0x2401182090069 0x42a004c0050006 0x21b435284fb0056)) (q (w 0xc435d86e90476 0x134c27185f111c6 0x243a580030492 0x14bc00b4023806e) (w 0x642bc840f0b96 0x51c21f82690416 0x17c43cc86f705de 0x1bec2ff87b702ca))) (q (q (w 0xdc01186bd0df2 0x62400482490e96 0x26002821d0006 0x4c00bc1290059) (w 0xc002821d02ee 0x663b6868c8027 0x62438e80a10c91 0x8e002821d0006)) (q (w 0x8c17482770c8d 0x4c0428269002e 0x6c10e80030526 0x2a009c037000a) (w 0x8e3bf885501de 0x22404681430131 0x156414b829102ce 0x6940c2825506c2))))) (q (q (q (q (w 0x424306804b03d6 0x9a40888131026e 0x1410e82f70d62 0x62435786ad028e) (w 0x5c31d83f90006 0x247c01180850476 0x222c21c80130492 0x134c01b84e30be2)) (q (w 0x14004801b0786 0x6431f40138006 0x51c13480170416 0xcc20486bb010a) (w 0x138c44588e30046 0x6c1e184d3043a 0x4c12480050012 0x238c35240178006))) (q (q (w 0xf0c00980170476 0x14004801b09a6 0x17c437b40138006 0x1be43db801104ee) (w 0xf44002821d0312 0x190200bc003083e 0x540c885fd0032 0x21413480170dc6)) (q (w 0x443db841f036e 0x2400d80130df2 0x1410e80030312 0x26292801a8007) (w 0x1410e837d0005 0x7c01f4003800e 0x121c227837104a6 0xdc4006880e800b)))) (q (q (q (w 0xc0f3400d8082 0xc12880248023 0x94000827c8027 0x1b2a000c0030026) (w 0xf1445b4013800e 0x5e0018242802b 0x66001813b0439 0x21e2004c39b0011)) (q (w 0x12c0f58165088a 0x185c088872904d6 0xdec1fc80050c62 0xa5400483c5002a) (w 0x1b2c13d86ef0002 0x16001839b03fe 0x400181ff10b9 0x1934235839b0036))) (q (q (w 0x5c0038019000a 0x1411886b4800b 0xc0f38003000e 0x26001806e800b) (w 0x5600381ff0d95 0xc00a80070051 0x6600187b2802b 0x7e00180050f65)) (q (w 0x1bfa00ac0110029 0x1400f8023800e 0x7e0018218800b 0xcba013c0030139) (w 0xc1a040298006 0xb6001834c8057 0x812018c0030461 0xc01240338006))))))) (q (q (q (q (w 0xd6001837e804b 0x24a01bc00303fd 0x1c38c40038006 0xdf4004827c8073) (w 0x1c62004c005004a 0x5400d800701c6 0x12c13588788037 0x18c414681eb0236)) (q (w 0x11f400e800f0c2e 0x1c36586ef088a 0x107400883b90076 0x872007c03702ca) (w 0x6c007800706fa 0x160028009002e 0x5438981890071 0x113c0064009800a))) (q (q (w 0x2400880050e52 0x4435a4005800e 0x160188005000e 0x1f3a004c3ff1245) (w 0x143c001800b0066 0xe01684eb0052 0x8a005c5250071 0x2c009400d8032)) (q (w 0x4401b800d0002 0x100a000c00d006a 0x94001846f0936 0x1c64365870d0a4a) (w 0x1b2c1d68005000e 0xed4001c0070e32 0x1cd401580208017 0xa2c00f400d800e)))) (q (q (q (w 0x132c28180270182 0x203c004851b009e 0x60c0b287290936 0x6142c8813f0ab6) (w 0x112c07e82950576 0xee435a85050e42 0x7ac00586ef0096 0x9ac23e86170236)) (q (w 0x1c365801d0c62 0x1400b8003001a 0x1444d864c800b 0xc400184eb000e) (w 0x41be802e8007 0x1b80110006 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h41 h44 h58 h59 h64 h76 h81 h92 h110 h111 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z1226 120),(R u121 Z2516 121),Z3887⟩,⟨(R u65 Z434 65),Z1542,(R Z2776 u56 56),Z4028⟩,⟨Z743,(R Z1787 u33 33),(R u127 (R u121 Z3143 121) 127),Z4122⟩,⟨(R Z1013 u28 28),(R u57 (R u41 Z2074 41) 57),Z3574,(R Z1013 u28 28)⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z2615 u49 49) u59 59),Z3945⟩,⟨(R u76 Z501 76),(R u127 Z1586 127),(R u127 (R u120 Z2840 120) 127),Z4050⟩,⟨Z805,(R Z1844 u44 44),(R u64 Z3276 64),Z4145⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2205,Z3656,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z139,(R u92 Z1433 92),Z2655,Z3970⟩,⟨Z554,(R u92 Z1638 92),(R u121 Z2934 121),Z4070⟩,⟨Z894,(R u101 Z1901 101),Z3339,Z894⟩,⟨(R u21 Z1130 21),Z2260,Z3763,(R u21 Z1130 21)⟩⟩,⟨⟨Z284,Z1506,Z2687,Z3999⟩,⟨Z660,Z1750,(R u121 Z2982 121),Z4100⟩,⟨Z943,(R u101 Z1988 101),Z3517,Z943⟩,⟨Z1187,Z2344,Z3823,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1288,(R (R Z2563 u49 49) u58 58),Z3900⟩,⟨Z465,Z1547,(R u120 Z2792 120),Z4034⟩,⟨Z771,Z1801,(R (R Z3183 u58 58) u61 61),Z4127⟩,⟨(R u92 Z1020 92),Z2117,Z3591,(R u92 Z1020 92)⟩⟩,⟨⟨(R u65 Z71 65),(R u92 Z1376 92),(R (R Z2620 u49 49) u59 59),Z3951⟩,⟨Z524,(R u127 Z1592 127),(R u127 Z2850 127),Z4055⟩,⟨(R u76 Z810 76),Z1869,(R u64 (R (R Z3286 u56 56) u63 63) 64),Z4151⟩,⟨(R u21 Z1081 21),(R Z2220 u105 105),Z3663,(R u21 Z1081 21)⟩⟩,⟨⟨Z151,(R u92 (R u76 Z1439 76) 92),Z2662,Z3974⟩,⟨(R u92 (R u76 Z603 76) 92),(R u101 (R u65 Z1698 65) 101),(R u121 Z2939 121),Z4074⟩,⟨Z899,(R u37 Z1911 37),Z3412,Z899⟩,⟨(R u21 Z1141 21),(R u76 Z2264 76),Z3780,(R u21 Z1141 21)⟩⟩,⟨⟨Z305,Z1513,(R u120 Z2692 120),Z4011⟩,⟨Z694,Z1755,(R u127 (R u121 Z3036 121) 127),Z4106⟩,⟨Z954,Z2022,Z3524,Z954⟩,⟨Z1196,Z2386,Z3858,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1313 u25 25) u58 58),Z2588,Z3908⟩,⟨Z479,Z1556,Z2797,Z4039⟩,⟨Z777,Z1814,(R (R Z3208 u110 110) u128 128),Z4133⟩,⟨(R u21 Z1045 21),(R (R Z2164 u105 105) u110 110),Z3616,(R u21 Z1045 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u92 (R u76 Z1423 76) 92),Z2642,Z3958⟩,⟨Z532,Z1600,(R (R u120 Z2906 120) u128 128),Z4059⟩,⟨(R u76 Z816 76),(R u101 Z1889 101),Z3319,Z4158⟩,⟨(R u85 Z1103 85),Z2252,Z3672,(R u85 Z1103 85)⟩⟩,⟨⟨(R u76 Z178 76),(R u85 Z1475 85),Z2676,Z3981⟩,⟨Z619,Z1724,(R u121 Z2974 121),Z4082⟩,⟨Z906,(R u101 Z1937 101),Z3465,Z906⟩,⟨Z1154,(R u76 Z2268 76),Z3787,Z1154⟩⟩,⟨⟨Z334,Z1519,(R u37 (R u21 Z2716 21) 37),Z4019⟩,⟨Z705,Z1761,(R u121 Z3041 121),Z4112⟩,⟨Z981,(R u120 Z2045 120),Z3546,Z981⟩,⟨(R u120 Z1215 120),Z2435,Z3862,(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1339,Z2592,Z3916⟩,⟨(R u76 Z496 76),Z1565,(R (R Z2830 u56 56) u63 63),Z4043⟩,⟨Z786,Z1822,(R (R u127 (R Z3260 u111 111) 127) u128 128),Z4138⟩,⟨(R u85 Z1062 85),(R (R Z2168 u105 105) u110 110),Z3639,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u92 Z1429 92),Z2647,Z3964⟩,⟨(R u76 Z543 76),(R u64 Z1615 64),(R (R u120 Z2911 120) u128 128),Z4066⟩,⟨(R u76 Z822 76),(R u101 Z1894 101),Z3325,(R u76 Z822 76)⟩,⟨(R u85 Z1109 85),(R u76 Z2256 76),Z3716,(R u85 Z1109 85)⟩⟩,⟨⟨Z247,(R u85 Z1493 85),Z2682,Z3990⟩,⟨Z648,Z1732,(R u121 Z2978 121),Z4090⟩,⟨(R Z932 u81 81),(R u37 Z1970 37),Z3509,(R Z932 u81 81)⟩,⟨(R u85 Z1168 85),Z2330,Z3810,(R u85 Z1168 85)⟩⟩,⟨⟨Z400,Z1536,(R u101 (R u85 Z2746 85) 101),Z4024⟩,⟨(R Z721 u110 110),Z1774,(R Z3099 u128 128),Z4117⟩,⟨Z989,(R u120 Z2054 120),Z3568,Z989⟩,⟨(R u120 Z1221 120),(R (R (R Z2484 u110 110) u111 111) u128 128),Z3868,(R u120 Z1221 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z1228 120),(R Z2537 u81 81),Z3888⟩,⟨(R u65 Z437 65),Z1544,(R Z2777 u56 56),Z4029⟩,⟨Z747,Z1796,(R u127 (R u121 Z3144 121) 127),Z4124⟩,⟨(R Z1014 u28 28),(R u57 (R u41 Z2076 41) 57),Z3577,(R Z1014 u28 28)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1366 u28 28) u59 59),(R (R Z2616 u49 49) u59 59),Z3946⟩,⟨Z503,Z1587,(R u127 (R u120 Z2841 120) 127),Z4052⟩,⟨Z806,Z1845,(R u64 Z3277 64),Z4146⟩,⟨(R u21 Z1077 21),(R (R Z2217 u105 105) u111 111),Z3658,(R u21 Z1077 21)⟩⟩,⟨⟨Z141,(R u92 (R u76 Z1434 76) 92),Z2656,Z3971⟩,⟨Z556,(R u92 Z1644 92),(R u121 Z2935 121),Z4071⟩,⟨Z896,(R u101 (R Z1904 u69 69) 101),Z3341,Z896⟩,⟨(R u21 Z1131 21),Z2261,Z3764,(R u21 Z1131 21)⟩⟩,⟨⟨Z285,Z1507,Z2688,Z4001⟩,⟨(R Z665 u69 69),Z1752,(R u127 (R u121 Z3026 121) 127),Z4103⟩,⟨Z944,(R u101 Z1996 101),Z3519,Z944⟩,⟨Z1190,Z2345,Z3824,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R Z2565 u49 49) u58 58),Z3901⟩,⟨Z469,Z1550,(R u120 Z2793 120),Z4035⟩,⟨(R Z773 u111 111),Z1808,(R (R Z3205 u110 110) u128 128),Z4128⟩,⟨(R u92 Z1026 92),(R u41 Z2124 41),Z3610,(R u92 Z1026 92)⟩⟩,⟨⟨Z88,Z1384,Z2630,Z3952⟩,⟨Z528,(R u127 Z1595 127),(R u120 Z2888 120),Z4056⟩,⟨Z811,Z1870,(R u64 (R (R Z3288 u56 56) u63 63) 64),Z4152⟩,⟨(R u21 Z1083 21),(R (R Z2222 u105 105) u111 111),Z3665,(R u21 Z1083 21)⟩⟩,⟨⟨Z160,(R u92 (R u76 Z1440 76) 92),Z2663,Z3976⟩,⟨(R u92 (R u76 Z605 76) 92),(R u101 (R u65 Z1704 65) 101),(R u121 Z2941 121),Z4076⟩,⟨Z901,Z1931,Z3417,Z901⟩,⟨(R u21 Z1142 21),(R u76 Z2265 76),Z3783,(R u21 Z1142 21)⟩⟩,⟨⟨Z308,Z1516,Z2693,Z4013⟩,⟨Z697,Z1756,(R u127 (R u121 Z3037 121) 127),Z4107⟩,⟨Z956,Z2024,Z3528,Z956⟩,⟨Z1199,Z2389,Z3859,Z1199⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R (R Z1314 u28 28) u58 58),Z2589,Z3910⟩,⟨(R Z481 u12 12),Z1558,Z2799,Z4040⟩,⟨Z779,Z1815,(R (R Z3210 u110 110) u128 128),Z4134⟩,⟨(R u21 Z1049 21),(R (R Z2165 u105 105) u110 110),Z3632,(R u21 Z1049 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u92 Z1425 92),Z2644,Z3959⟩,⟨(R Z534 u12 12),Z1606,(R (R u120 Z2907 120) u128 128),Z4060⟩,⟨Z819,(R u101 Z1890 101),Z3321,Z4159⟩,⟨(R u85 Z1104 85),(R u76 Z2253 76),Z3708,(R u85 Z1104 85)⟩⟩,⟨⟨(R u76 Z182 76),(R u85 Z1481 85),(R u120 Z2678 120),Z3983⟩,⟨Z621,Z1726,(R u121 Z2975 121),Z4084⟩,⟨Z922,(R u101 Z1938 101),Z3491,Z922⟩,⟨(R u85 Z1156 85),(R u76 Z2269 76),Z3789,(R u85 Z1156 85)⟩⟩,⟨⟨Z335,Z1529,(R u101 (R u85 Z2736 85) 101),Z4021⟩,⟨Z709,Z1765,Z3052,Z4114⟩,⟨(R Z983 u81 81),(R u120 Z2049 120),Z3548,(R Z983 u81 81)⟩,⟨Z1216,(R u64 Z2449 64),Z3863,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1341,Z2593,Z3940⟩,⟨(R u76 Z498 76),Z1570,(R u127 (R u120 Z2837 120) 127),Z4045⟩,⟨Z791,(R Z1839 u44 44),(R (R u127 (R Z3261 u111 111) 127) u128 128),Z4139⟩,⟨(R u85 Z1064 85),Z2170,Z3644,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u92 (R u76 Z1430 76) 92),Z2649,Z3965⟩,⟨(R u76 Z545 76),(R Z1627 u28 28),(R u121 Z2930 121),Z4067⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1895 101),Z3327,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1111 85),Z2257,Z3722,(R u85 Z1111 85)⟩⟩,⟨⟨Z258,Z1496,(R u120 Z2684 120),Z3993⟩,⟨Z651,(R Z1734 u33 33),(R u121 Z2979 121),Z4093⟩,⟨(R Z934 u81 81),(R u37 Z1971 37),Z3510,(R Z934 u81 81)⟩,⟨(R u85 Z1169 85),Z2340,Z3813,(R u85 Z1169 85)⟩⟩,⟨⟨Z403,Z1539,Z2753,Z4025⟩,⟨(R Z723 u110 110),Z1775,(R u127 (R u121 Z3132 121) 127),Z4118⟩,⟨Z992,(R u120 Z2057 120),Z3569,Z992⟩,⟨Z1222,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3873,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u121 Z1265 121),Z2541,Z3892⟩,⟨(R u65 Z443 65),Z1545,(R u120 Z2790 120),Z4031⟩,⟨Z749,Z1799,Z3158,Z4125⟩,⟨(R Z1015 u28 28),(R u57 (R u41 Z2080 41) 57),Z3578,(R Z1015 u28 28)⟩⟩,⟨⟨(R u65 Z69 65),(R u92 Z1372 92),(R (R Z2618 u49 49) u59 59),Z3948⟩,⟨Z504,(R u127 Z1588 127),(R u120 Z2842 120),Z4053⟩,⟨(R u76 Z808 76),Z1855,(R u64 Z3280 64),Z4148⟩,⟨(R u21 Z1078 21),(R (R Z2218 u105 105) u111 111),Z3660,(R u21 Z1078 21)⟩⟩,⟨⟨Z147,(R u92 (R u76 Z1436 76) 92),Z2657,Z3972⟩,⟨Z558,(R Z1656 u128 128),(R u121 Z2936 121),Z4072⟩,⟨Z897,Z1905,Z3345,Z897⟩,⟨(R u21 Z1133 21),(R u76 Z2262 76),Z3775,(R u21 Z1133 21)⟩⟩,⟨⟨Z287,Z1511,(R u120 Z2690 120),Z4003⟩,⟨(R Z669 u69 69),Z1753,(R u121 Z3027 121),Z4104⟩,⟨Z945,(R Z2009 u111 111),Z3521,Z945⟩,⟨Z1193,Z2348,Z3830,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1311 u25 25) u28 28) u58 58),(R Z2567 u58 58),Z3902⟩,⟨Z476,Z1553,(R u120 Z2794 120),Z4037⟩,⟨(R Z775 u111 111),Z1811,(R Z3206 u128 128),Z4130⟩,⟨(R u92 Z1030 92),Z2135,Z3614,(R u92 Z1030 92)⟩⟩,⟨⟨(R u1 Z92 1),Z1393,Z2639,Z3953⟩,⟨Z529,(R u127 Z1597 127),(R u120 Z2889 120),Z4057⟩,⟨(R u76 Z814 76),(R u37 Z1873 37),Z3317,Z4156⟩,⟨(R u21 Z1085 21),Z2250,Z3668,(R u21 Z1085 21)⟩⟩,⟨⟨(R u76 Z176 76),(R u21 Z1449 21),Z2667,Z3978⟩,⟨(R u92 (R u76 Z607 76) 92),Z1712,(R u121 (R Z2945 u105 105) 121),Z4077⟩,⟨Z903,(R u101 Z1932 101),Z3427,Z903⟩,⟨(R u21 Z1143 21),Z2266,Z3784,(R u21 Z1143 21)⟩⟩,⟨⟨Z309,Z1517,Z2697,Z4017⟩,⟨Z698,Z1758,(R u127 (R u121 Z3038 121) 127),Z4109⟩,⟨Z969,Z2029,Z3539,Z969⟩,⟨(R Z1205 u56 56),Z2395,Z3860,(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u92 Z1325 92),Z2590,Z3913⟩,⟨(R u76 Z486 76),Z1559,Z2804,Z4041⟩,⟨Z780,Z1817,(R (R u127 (R Z3258 u111 111) 127) u128 128),Z4135⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2166 u105 105) u110 110),Z3635,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z113,(R u92 (R u76 Z1426 76) 92),Z2645,Z3961⟩,⟨(R u76 Z539 76),Z1608,(R (R u120 Z2909 120) u128 128),Z4062⟩,⟨(R u76 Z820 76),(R u101 Z1891 101),Z3322,Z4165⟩,⟨(R u85 Z1106 85),Z2254,Z3713,(R u85 Z1106 85)⟩⟩,⟨⟨(R u76 Z184 76),(R u85 Z1484 85),(R u120 Z2679 120),Z3985⟩,⟨Z622,Z1727,(R u121 Z2976 121),Z4086⟩,⟨Z927,(R u37 Z1959 37),Z3495,Z927⟩,⟨(R u85 Z1157 85),Z2276,Z3791,(R u85 Z1157 85)⟩⟩,⟨⟨(R Z350 u69 69),Z1530,(R u101 (R u85 Z2742 85) 101),Z4022⟩,⟨(R Z719 u110 110),Z1771,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4115⟩,⟨(R Z984 u81 81),(R u120 Z2051 120),Z3563,(R Z984 u81 81)⟩,⟨(R u120 Z1217 120),(R Z2457 u44 44),Z3864,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2594,Z3941⟩,⟨(R u76 Z499 76),(R Z1577 u63 63),(R u120 Z2838 120),Z4047⟩,⟨Z793,(R Z1842 u44 44),(R (R u127 (R Z3262 u111 111) 127) u128 128),Z4141⟩,⟨(R u85 Z1066 85),(R u41 Z2185 41),Z3652,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u92 Z1431 92),Z2650,Z3966⟩,⟨(R u76 Z547 76),(R u92 Z1633 92),(R u121 Z2931 121),Z4068⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1896 101),Z3328,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1112 85),(R u76 Z2258 76),Z3756,(R u85 Z1112 85)⟩⟩,⟨⟨Z261,Z1500,(R u120 Z2685 120),Z3995⟩,⟨Z654,(R Z1735 u33 33),(R u121 Z2980 121),Z4094⟩,⟨Z936,(R u101 Z1985 101),Z3512,Z936⟩,⟨(R u85 Z1170 85),Z2341,Z3818,(R u85 Z1170 85)⟩⟩,⟨⟨Z405,Z1540,Z2770,Z4026⟩,⟨Z724,Z1782,(R u121 Z3137 121),Z4119⟩,⟨Z1001,(R u57 (R u41 Z2067 41) 57),Z3570,Z1001⟩,⟨(R u120 Z1223 120),(R (R Z2486 u111 111) u128 128),Z3875,(R u120 Z1223 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1268 121),(R (R Z2562 u49 49) u58 58),Z3898⟩,⟨Z459,Z1546,(R u120 Z2791 120),Z4032⟩,⟨Z751,Z1800,Z3178,Z4126⟩,⟨Z1016,(R u57 (R u41 Z2083 41) 57),Z3579,Z1016⟩⟩,⟨⟨(R u65 Z70 65),(R u92 Z1373 92),(R Z2619 u59 59),Z3950⟩,⟨Z512,(R u127 Z1589 127),(R u127 Z2849 127),Z4054⟩,⟨(R u76 Z809 76),Z1868,(R u64 Z3283 64),Z4149⟩,⟨(R u21 Z1079 21),(R (R Z2219 u105 105) u111 111),Z3661,(R u21 Z1079 21)⟩⟩,⟨⟨Z148,(R u92 (R u76 Z1437 76) 92),Z2661,Z3973⟩,⟨(R u92 (R u76 Z597 76) 92),(R u101 (R u65 Z1692 65) 101),(R u121 Z2938 121),Z4073⟩,⟨Z898,(R u37 Z1906 37),Z3388,Z898⟩,⟨(R u21 Z1140 21),Z2263,Z3776,(R u21 Z1140 21)⟩⟩,⟨⟨Z290,Z1512,(R u120 Z2691 120),Z4006⟩,⟨(R Z670 u69 69),Z1754,(R u121 Z3028 121),Z4105⟩,⟨Z946,Z2011,Z3522,Z946⟩,⟨Z1194,Z2349,Z3854,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1312 u25 25) u28 28) u58 58),Z2586,Z3905⟩,⟨Z478,Z1554,(R u120 Z2795 120),Z4038⟩,⟨(R Z776 u111 111),Z1813,(R (R Z3207 u110 110) u128 128),Z4131⟩,⟨Z1038,(R (R Z2143 u44 44) u58 58),Z3615,Z1038⟩⟩,⟨⟨(R u1 Z101 1),(R u92 Z1421 92),Z2641,Z3954⟩,⟨Z531,(R u127 Z1599 127),(R u120 Z2891 120),Z4058⟩,⟨(R u76 Z815 76),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3318,Z4157⟩,⟨Z1102,Z2251,Z3670,Z1102⟩⟩,⟨⟨Z177,(R (R Z1470 u25 25) u61 61),(R u120 Z2674 120),Z3979⟩,⟨(R u76 Z613 76),Z1723,(R u121 Z2973 121),Z4080⟩,⟨Z904,(R u101 Z1934 101),Z3456,Z904⟩,⟨(R u21 Z1144 21),(R u76 Z2267 76),Z3786,(R u21 Z1144 21)⟩⟩,⟨⟨(R Z323 u5 5),Z1518,(R u37 (R u21 Z2710 21) 37),Z4018⟩,⟨Z700,Z1760,(R u121 Z3039 121),Z4111⟩,⟨Z972,(R u120 Z2043 120),Z3545,Z972⟩,⟨(R Z1206 u56 56),Z2400,Z3861,(R Z1206 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u92 Z1326 92),Z2591,Z3915⟩,⟨(R u76 Z489 76),Z1561,Z2806,Z4042⟩,⟨Z781,Z1818,(R (R u127 Z3259 127) u128 128),Z4136⟩,⟨(R u85 Z1060 85),(R Z2167 u105 105),Z3637,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u92 (R u76 Z1428 76) 92),Z2646,Z3963⟩,⟨(R u76 Z542 76),(R u64 Z1610 64),(R (R u120 Z2910 120) u128 128),Z4063⟩,⟨(R u76 Z821 76),(R u101 Z1892 101),Z3323,(R u76 Z821 76)⟩,⟨(R u85 Z1107 85),Z2255,Z3715,(R u85 Z1107 85)⟩⟩,⟨⟨(R u76 Z187 76),(R u85 Z1487 85),(R u120 Z2680 120),Z3987⟩,⟨Z647,Z1728,(R u121 Z2977 121),Z4088⟩,⟨(R Z930 u81 81),(R u37 Z1961 37),Z3508,(R Z930 u81 81)⟩,⟨(R u85 Z1166 85),(R (R (R Z2325 u105 105) u110 110) u111 111),Z3792,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z352 u69 69),Z1533,(R u101 (R u85 Z2745 85) 101),Z4023⟩,⟨(R Z720 u110 110),Z1773,(R u92 Z3093 92),Z4116⟩,⟨(R Z988 u81 81),(R u120 Z2053 120),Z3564,(R Z988 u81 81)⟩,⟨(R u120 Z1218 120),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3866,(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2604,Z3943⟩,⟨(R u76 Z500 76),(R u127 Z1583 127),(R u120 Z2839 120),Z4048⟩,⟨(R u76 Z804 76),(R Z1843 u44 44),(R u127 (R Z3263 u111 111) 127),Z4143⟩,⟨(R u85 Z1068 85),(R (R Z2195 u44 44) u59 59),Z3653,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u92 (R u76 Z1432 76) 92),Z2651,Z3969⟩,⟨(R u76 Z548 76),(R u92 Z1637 92),(R u121 Z2932 121),Z4069⟩,⟨Z883,(R u101 Z1898 101),Z3337,Z883⟩,⟨Z1129,(R u76 Z2259 76),Z3762,Z1129⟩⟩,⟨⟨Z262,Z1501,(R u120 Z2686 120),Z3997⟩,⟨Z657,(R Z1737 u33 33),(R u121 Z2981 121),Z4098⟩,⟨Z941,(R u101 Z1987 101),Z3515,Z941⟩,⟨Z1182,Z2342,Z3820,Z1182⟩⟩,⟨⟨(R u1 Z408 1),Z1541,Z2771,Z4027⟩,⟨Z736,Z1785,(R u121 Z3138 121),Z4121⟩,⟨(R Z1011 u28 28),(R u57 (R u41 Z2070 41) 57),Z3572,(R Z1011 u28 28)⟩,⟨(R u120 Z1224 120),(R (R Z2487 u110 110) u128 128),Z3881,(R u120 Z1224 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
