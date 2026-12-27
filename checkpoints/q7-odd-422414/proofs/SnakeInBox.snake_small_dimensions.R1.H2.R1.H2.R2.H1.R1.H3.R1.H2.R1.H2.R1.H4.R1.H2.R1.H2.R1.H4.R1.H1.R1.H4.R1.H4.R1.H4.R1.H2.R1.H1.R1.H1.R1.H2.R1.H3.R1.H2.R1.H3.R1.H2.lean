import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit344456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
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
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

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
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981347) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123705863938193) (lf 7315497035) (lf 139104933028021)) (node (node (lf 17043571204103) (lf 14630600794) (lf 17043571204103) (lf 17043571204103)) (lf 15906218155) (lf 53332287348809) (lf 3277077)) (node (lf 30238650327047) (lf 1396146124410372118) (lf 139103053766861) (lf 3440987)) (node (lf 120407194820747) (lf 103916399665309) (lf 136904835670185) (lf 13087473688))) (node (node (node (lf 2617368583) (lf 136351656640566) (lf 2617368583) (lf 2617368583)) (lf 1384611) (lf 13557612686) (lf 136905641107641)) (node (node (lf 1171591) (lf 16107044965) (lf 1171591) (lf 1171591)) (lf 1974417) (lf 136903761928345) (lf 3309861)) (node (lf 819742003734659206) (lf 3825639449) (lf 1827035) (lf 3457387)) (node (lf 121506572181645) (lf 614467) (lf 68726792478765) (lf 10469687324))) (node (node (node (lf 84122371432583) (lf 1597526) (lf 84122371432583) (lf 84122371432583)) (lf 15503646887) (lf 102158438020455122562727954) (lf 1711436585663037532)) (node (node (lf 5570256915) (lf 16912449642) (lf 5570256915) (lf 5570256915)) (lf 102816619585683) (lf 138003542139083) (lf 3473723)) (node (lf 7969822190145161576596) (lf 1116994424494424216) (lf 1089996469384528034) (lf 3506553)) (node (lf 8191075032088930599054) (lf 1876181) (lf 925805) (lf 10603905054))) (node (node (node (lf 13624254603) (lf 16912449603) (lf 13624254603) (lf 13624254603)) (lf 58827831877675) (lf 14832804051) (lf 3162371)) (node (lf 99516071190675) (lf 12685058227) (lf 68725718605901) (lf 3162439)) (node (lf 50029859659787) (lf 1126003273486450858) (lf 128108608643239) (lf 9664380944)) (node (lf 2214830105) (lf 15638012103) (lf 1099011914909499570) (lf 1597603)))) (node (node (node (node (lf 1597575) (lf 102266795671606) (lf 1597575) (lf 1597575)) (lf 1008894837821472912) (lf 7315628109) (lf 9298276040563618513076)) (node (node (lf 9731956875) (lf 138553095848026) (lf 9731956875) (lf 9731956875)) (lf 12684992653) (lf 48934106505241) (lf 3490073)) (node (lf 84022336846697872777953286) (lf 100617327796375) (lf 123709890928797) (lf 3342685)) (node (lf 6862900449933387776138) (lf 139100906021021) (lf 9150666052578913616040) (lf 10201374744))) (node (node (node (lf 4765048839) (lf 12482953274) (lf 4765048839) (lf 4765048839)) (lf 1482921) (lf 7584096333) (lf 136905573990584)) (node (node (lf 88520417992841) (lf 16643981413) (lf 88520417992841) (lf 88520417992841)) (lf 32439284441139) (lf 1117012018828214424) (lf 3326251)) (node (lf 84628054252200188107210760) (lf 8120639513) (lf 6510321753) (lf 3482023)) (node (lf 8117414157133615939724) (lf 1663171) (lf 139104396091597) (lf 126454307012636))) (node (node (node (lf 900812294652502150) (lf 15033983072) (lf 900812294652502150) (lf 900812294652502150)) (lf 1384489) (lf 1089990970819895490) (lf 139105067180253)) (node (node (lf 12013707411) (lf 136355683172466) (lf 12013707411) (lf 12013707411)) (lf 6863008549520194945170) (lf 138003407790235) (lf 3375425)) (node (lf 1269787) (lf 32439015923739) (lf 958565) (lf 3375485)) (node (lf 999886538786652302) (lf 15503794375) (lf 1990771) (lf 15369224222))) (node (node (node (lf 11476885643) (lf 827478) (lf 11476885643) (lf 11476885643)) (lf 11611234443) (lf 16443449557) (lf 3260675)) (node (lf 99516339658901) (lf 12416622741) (lf 53332555767837) (lf 3342667)) (node (lf 87421711769747) (lf 1548349) (lf 127558852821158) (lf 9664544784)) (node (lf 2214797329) (lf 1044953874296258696) (lf 66528306159701) (lf 14631067738)))) (node (node (node (node (lf 1335443) (lf 119858981978166) (lf 1335443) (lf 1335443)) (lf 417827) (lf 15906611405) (lf 2039929)) (node (node (lf 10671497359) (lf 15033253984) (lf 10671497359) (lf 10671497359)) (lf 1400975) (lf 66526963769369) (lf 3490077)) (node (lf 100615985504407) (lf 101167352037526) (lf 139103053717661) (lf 3440993)) (node (lf 8043618171440365453450) (lf 1135011022429913260) (lf 59930565173323) (lf 131951596797976))) (node (node (node (lf 10134610055) (lf 15369453626) (lf 10134610055) (lf 10134610055)) (lf 1026919682631073954) (lf 1513271053890715720) (lf 16980599003)) (node (node (lf 720655664502898824) (lf 15435907174) (lf 720655664502898824) (lf 720655664502898824)) (lf 92487031301390908245950482) (lf 51133398278171) (lf 3359031)) (node (lf 119307817394327) (lf 136901614297257) (lf 1013431976714764448) (lf 3539315)) (node (lf 1288047087694594070) (lf 11953940565911115726914) (lf 1135039063399366860) (lf 136349911810076))) (node (node (node (lf 5033271307) (lf 868419) (lf 5033271307) (lf 5033271307)) (lf 12416524455) (lf 5973385299) (lf 139104127525053)) (node (lf 14161207443) (lf 8929061901273685835922) (lf 9224371956933029609626) (lf 3522881)) (node (lf 50029859676187) (lf 1414162721943142426) (lf 2007269) (lf 3383707)) (node (lf 2214846493) (lf 1646665) (lf 1666395641519685682) (lf 133051511095326))) (node (node (node (lf 42333143965709) (lf 16107044950) (lf 42333143965709) (lf 42333143965709)) (lf 1417261) (lf 9003002018649834406036) (lf 3350935)) (node (lf 17044108140563) (lf 9002857885867424759956) (lf 105181121517887267174711324) (lf 3359063)) (node (lf 102814874558611) (lf 8389107771) (lf 1908841) (lf 138548129792016)) (node (lf 88521357631641) (lf 12175328511995280900106) (lf 112434676557187076642734132) (lf 15435874339)))) (node (node (node (node (lf 1006706695) (lf 126456051843126) (lf 1006706695) (lf 1006706695)) (lf 1466531) (lf 13624729743) (lf 1693419987324829752)) (node (node (lf 10671480971) (lf 138553498501216) (lf 10671480971) (lf 10671480971)) (lf 1417361) (lf 136903762026649) (lf 3490079)) (node (lf 711652314142883974) (lf 3825655849) (lf 9298167940976811278492) (lf 3162467)) (node (lf 85837127663781805736280076) (lf 21475328032) (lf 7181262891) (lf 86871887822876))) (node (node (node (lf 13355901063) (lf 133053390143546) (lf 13355901063) (lf 13355901063)) (lf 15503532199) (lf 63228026216531) (lf 16846119099)) (node (node (lf 3422724115) (lf 138553901154406) (lf 3422724115) (lf 3422724115)) (lf 133602945179827) (lf 1558295504352788506) (lf 3522871)) (node (lf 101715631349897) (lf 833265998702641304) (lf 1859683) (lf 3252619)) (node (lf 88521357582479) (lf 1745097) (lf 925799) (lf 100066161770526))) (node (node (node (lf 2885902347) (lf 16241279043) (lf 2885902347) (lf 2885902347)) (lf 1908905) (lf 7852499029) (lf 1139548160517701820)) (node (lf 7748434236364146507923) (lf 7852204085) (lf 53332555817037) (lf 3227973)) (node (lf 50031738724379) (lf 138001394393259) (lf 7047274535) (lf 10939924496)) (node (lf 53328528793625) (lf 598025) (lf 133605898215603) (lf 12215148598))) (node (node (node (lf 918828891648401546) (lf 123159932829786) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315365933) (lf 1540278906820018198) (lf 3383707)) (node (lf 47832447000599) (lf 31339772698647) (lf 139103322218715) (lf 3539287)) (node (lf 120409073885339) (lf 8389107765) (lf 136904835915977) (lf 10939990040)) (node (lf 123705863954585) (lf 981896882577490058) (lf 139104664576213) (lf 16107044899))))) (node (node (node (node (node (lf 1138823) (lf 16644333688) (lf 1138823) (lf 1138823)) (lf 123705863905425) (lf 761933) (lf 136905641074869)) (node (node (lf 1215980696489771014) (lf 131956025983066) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 1548461) (lf 66526963769431) (lf 3277079)) (node (lf 47830836371463) (lf 101717107957927) (lf 121510733389981) (lf 3490139)) (node (lf 120409073901723) (lf 139100906021045) (lf 9150666052579048063144) (lf 10201251864))) (node (node (node (lf 4764852231) (lf 138550679928886) (lf 4764852231) (lf 4764852231)) (lf 1417379) (lf 14899822734) (lf 136904835801273)) (node (node (lf 1302671) (lf 16108003440) (lf 1302671) (lf 1302671)) (lf 16174620817) (lf 1117015867454554312) (lf 3326245)) (node (lf 1253401) (lf 8120639541) (lf 14967070879) (lf 3309933)) (node (lf 6936696433977169445004) (lf 680003) (lf 68727060930637) (lf 119857237147676))) (node (node (node (lf 110511187435657) (lf 14630469699) (lf 110511187435657) (lf 110511187435657)) (lf 15503515783) (lf 133605361361107) (lf 1711436585663037500)) (node (node (lf 5570453523) (lf 133057014022256) (lf 5570453523) (lf 5570453523)) (lf 133603213631667) (lf 121510733373595) (lf 3506491)) (node (lf 7969822186296669536392) (lf 1531963) (lf 827491) (lf 3539321)) (node (lf 999887088878043286) (lf 1026937276964864194) (lf 925801) (lf 119857371365406))) (node (node (node (lf 10403045515) (lf 16913031292) (lf 10403045515) (lf 10403045515)) (lf 58827831861259) (lf 16443416787) (lf 3187075)) (node (lf 117108257235091) (lf 12148170901) (lf 51133398229021) (lf 3211591)) (node (lf 50031738740763) (lf 1126003273486450842) (lf 128108608413863) (lf 119856431841296)) (node (lf 53328528777241) (lf 13490512009) (lf 1126033512673722546) (lf 704547)))) (node (node (node (node (lf 1204363) (lf 12214362166) (lf 1204363) (lf 1204363)) (lf 1008894837687255184) (lf 14832738507) (lf 9150688575524852891828)) (node (node (lf 87420906365063) (lf 15033213024) (lf 87420906365063) (lf 87420906365063)) (lf 15906349229) (lf 66526426882073) (lf 3522841)) (node (lf 87421443301523) (lf 828762948696850582) (lf 139103322218701) (lf 3318163)) (node (lf 8043492070650799079562) (lf 139100905971869) (lf 7315742819) (lf 15369175064))) (node (node (node (lf 9597689991) (lf 119859250413626) (lf 9597689991) (lf 9597689991)) (lf 1876137) (lf 6510190609) (lf 136904768684216)) (node (node (lf 9731956873) (lf 16644874360) (lf 9731956873) (lf 9731956873)) (lf 63225878470707) (lf 1117015867454455960) (lf 3162419)) (node (lf 84628054252200188107194376) (lf 101717107974297) (lf 1585320401323098144) (lf 3359091)) (node (lf 8117414155484147122316) (lf 1728707) (lf 139104396091565) (lf 10469851164))) (node (node (node (lf 1138699) (lf 1876163) (lf 1138699) (lf 1138699)) (lf 7046766631) (lf 981901281160872082) (lf 139105067180221)) (node (node (lf 14161191059) (lf 138554706460786) (lf 14161191059) (lf 14161191059)) (lf 8929061901273753084066) (lf 9224371956933029675210) (lf 3408193)) (node (lf 17044376608787) (lf 1414163272303001642) (lf 1876195) (lf 3391869)) (node (lf 1318945) (lf 13490512007) (lf 64329148424243) (lf 126454441230366))) (node (node (node (lf 13624369291) (lf 1876054) (lf 13624369291) (lf 13624369291)) (lf 102815948431499) (lf 14564368533) (lf 3285391)) (node (lf 117108525703317) (lf 16443187381) (lf 68725987057741) (lf 3211601)) (node (lf 87421711769739) (lf 4094124085) (lf 1044962122311188646) (lf 131951059927056)) (node (lf 53328528744465) (lf 1663051) (lf 68727329415253) (lf 15033172003)))) (node (node (node (node (lf 1597587) (lf 123157516910646) (lf 1597587) (lf 1597587)) (lf 811043) (lf 14832738445) (lf 1693419988130267224)) (node (node (lf 10671497359) (lf 131956428636256) (lf 10671497359) (lf 10671497359)) (lf 1368207) (lf 103972048106303450790821912) (lf 3359007)) (node (lf 100615582834823) (lf 100617260679318) (lf 139103053652125) (lf 3490145)) (node (lf 8043618172539877081226) (lf 175925887434784) (lf 59930564976683) (lf 133051108442136))) (node (node (node (lf 11208351879) (lf 126456320278586) (lf 11208351879) (lf 11208351879)) (lf 1368103) (lf 1728595) (lf 16980598971)) (node (node (lf 1204243) (lf 131956831289446) (lf 1204243) (lf 1204243)) (lf 92487031319405306755432466) (lf 1558296054712647754) (lf 3408183)) (node (lf 119307280507017) (lf 136901614297241) (lf 123709958095008) (lf 3178869)) (node (lf 1288047087694594062) (lf 1646787) (lf 1080994217999302828) (lf 138548935098396))) (node (node (node (lf 1812062219) (lf 1597546) (lf 1812062219) (lf 1812062219)) (lf 15637749927) (lf 6241820755) (lf 1139548161054703836)) (node (lf 12013756563) (lf 1482805) (lf 9224371956382669815962) (lf 3547567)) (node (lf 50029725442067) (lf 103916399648939) (lf 1892455) (lf 83572547584016)) (node (lf 53328528793629) (lf 598087) (lf 1666395090623021106) (lf 136350046027806))) (node (node (node (lf 86321394720907) (lf 16241279062) (lf 86321394720907) (lf 86321394720907)) (lf 4094009387) (lf 1540279456911474758) (lf 3449251)) (node (lf 17044108140551) (lf 1499191) (lf 105181121531399715324264476) (lf 3408215)) (node (lf 120407060603027) (lf 68723570860085) (lf 136905372803303) (lf 85772107743256)) (node (lf 88521357631633) (lf 14698520779) (lf 139104933028083) (lf 15436374118)))) (node (node (node (node (lf 2617319431) (lf 12214681654) (lf 2617319431) (lf 2617319431)) (lf 1859747) (lf 14966939791) (lf 13872496542763149099064)) (node (node (lf 1171595) (lf 15436914790) (lf 1171595) (lf 1171595)) (lf 1974445) (lf 136904298930377) (lf 3522847)) (node (lf 819742003801809042) (lf 3825655833) (lf 15101321435) (lf 3260771)) (node (lf 86322065875085) (lf 21475295264) (lf 13355929156955920744490) (lf 100066027552796))) (node (node (node (lf 13356032135) (lf 136351925076026) (lf 13356032135) (lf 13356032135)) (lf 100616656707719) (lf 50033618214931) (lf 1135045111048782010)) (node (node (lf 1812127763) (lf 16107044970) (lf 1812127763) (lf 1812127763)) (lf 102816485367955) (lf 122610379350227) (lf 3359035)) (node (lf 119309428072601) (lf 1116994424628740264) (lf 63229100089443) (lf 3375481)) (node (lf 87421577519247) (lf 1876169) (lf 876647) (lf 102265185058846))) (node (node (node (lf 5033385995) (lf 16241942642) (lf 5033385995) (lf 5033385995)) (lf 15637881001) (lf 6241820693) (lf 1139544861982818492)) (node (lf 1220629) (lf 7852236853) (lf 68725987057755) (lf 3260741)) (node (lf 32437673615379) (lf 102816351084699) (lf 6913024071) (lf 100065222246416)) (node (lf 2214846481) (lf 7047159881) (lf 1126034063570518226) (lf 12482723875))) (node (node (node (lf 918828892453732493) (lf 14630559834) (lf 918828892453732493) (lf 918828892453732493)) (lf 1417387) (lf 1777753) (lf 3211535)) (node (lf 30238650327059) (lf 1396146674501828646) (lf 123709890977949) (lf 3293529)) (node (lf 102815008776339) (lf 4094009373) (lf 136904835915945) (lf 100065759117336)) (node (lf 123705863954577) (lf 1679437) (lf 139104664576181) (lf 16107462768))))) (node (node (node (node (node (lf 1204359) (lf 16912449571) (lf 1204359) (lf 1204359)) (lf 725166411895472272) (lf 893005) (lf 139104664330421)) (node (node (lf 87420906365067) (lf 133055537627226) (lf 87420906365067) (lf 87420906365067)) (lf 1417357) (lf 53332287348761) (lf 3375385)) (node (lf 47832447049751) (lf 101717107957911) (lf 139103053766813) (lf 3539291)) (node (lf 120409073868947) (lf 103916399599773) (lf 8855486620552901755048) (lf 119856968712216))) (node (node (node (lf 2617434119) (lf 12482797626) (lf 2617434119) (lf 2617434119)) (lf 1482915) (lf 14899789966) (lf 136905574121688)) (node (node (lf 1187857) (lf 16241279077) (lf 1187857) (lf 1187857)) (lf 131952939434128) (lf 1008925627771322520) (lf 3162407)) (node (lf 48932092846103) (lf 3825541145) (lf 1826975) (lf 3342701)) (node (lf 8117288054694580748428) (lf 811075) (lf 68727060930605) (lf 123155772080156))) (node (node (node (lf 756688309946753158) (lf 14631329882) (lf 756688309946753158) (lf 756688309946753158)) (lf 127005875298439) (lf 120410819158163) (lf 1711436585662906428)) (node (node (lf 10134659219) (lf 136355548954736) (lf 10134659219) (lf 10134659219)) (lf 133602945163411) (lf 122610245066907) (lf 3522875)) (node (lf 7969822190145161576584) (lf 33539064487963) (lf 860261) (lf 3187075)) (node (lf 999887088878043278) (lf 1630279) (lf 16175177961) (lf 123155906297886))) (node (node (node (lf 11476787339) (lf 14630469718) (lf 11476787339) (lf 11476787339)) (lf 10994736873683535806474) (lf 14295916693) (lf 3195139)) (node (lf 99516339626131) (lf 16443154611) (lf 68725718605853) (lf 3342663)) (node (lf 85231410240267290920763402) (lf 1126003273486385306) (lf 127008828350631) (lf 123154966773776)) (node (lf 2214830097) (lf 15638143177) (lf 2007157) (lf 1335382)))) (node (node (node (node (lf 1335435) (lf 13087719478) (lf 1335435) (lf 1335435)) (lf 319523) (lf 15906480331) (lf 9298262528114529304756)) (node (node (lf 9731956871) (lf 15369764960) (lf 9731956871) (lf 9731956871)) (lf 15906218125) (lf 66526963769429) (lf 3244315)) (node (lf 100615582834835) (lf 101167352135846) (lf 123709890863261) (lf 3375457)) (node (lf 8043618172539944263826) (lf 139100905906333) (lf 7315742795) (lf 126454038577176))) (node (node (node (lf 11208302727) (lf 123157785346106) (lf 11208302727) (lf 11208302727)) (lf 1482925) (lf 6510157841) (lf 1121530463204868280)) (node (node (lf 10805715087) (lf 16912449637) (lf 10805715087) (lf 10805715087)) (lf 63225610002451) (lf 1794139) (lf 3277107)) (node (lf 101715094462613) (lf 136901614297269) (lf 123710025212121) (lf 3391859)) (node (lf 8117414157133615890572) (lf 1859779) (lf 132507057627309) (lf 131951865233436))) (node (node (node (lf 1006739467) (lf 15435874371) (lf 1006739467) (lf 1006739467)) (lf 7046766601) (lf 1089987672217763986) (lf 139104664527069)) (node (node (lf 10403111059) (lf 138555109113976) (lf 10403111059) (lf 10403111059)) (lf 8929043885775664726162) (lf 8191345281055680184474) (lf 3440961)) (node (lf 17044376608779) (lf 1414163272303001626) (lf 1908965) (lf 3416479)) (node (lf 18144022470681) (lf 15503777927) (lf 1666395641519816786) (lf 10604068894))) (node (node (node (lf 13624500363) (lf 15435874390) (lf 13624500363) (lf 13624500363)) (lf 12550758539) (lf 16443482325) (lf 3293443)) (node (lf 954862087519248530) (lf 12685058197) (lf 53332555702301) (lf 3162451)) (node (lf 102815008792731) (lf 4094124077) (lf 127558852591782) (lf 133050571571216)) (node (lf 6509830169) (lf 58829979623499) (lf 112434528969722038816768052) (lf 15033720928)))) (node (node (node (node (lf 873787397950750854) (lf 12214640694) (lf 873787397950750854) (lf 873787397950750854)) (lf 1368227) (lf 15906480269) (lf 1693419988130267192)) (node (node (lf 1187983) (lf 133055940280416) (lf 1187983) (lf 1187983)) (lf 11476983951) (lf 136904298930389) (lf 3408159)) (node (lf 100615985488019) (lf 1515577) (lf 9298167940976811344076) (lf 3514795)) (node (lf 1286173) (lf 21475328056) (lf 7181459531) (lf 136349643374616))) (node (node (node (lf 13355835527) (lf 12483117114) (lf 13355835527) (lf 13355835527)) (lf 10847144904496058220550) (lf 50033618231379) (lf 16846315739)) (node (node (lf 1543675923) (lf 133056342933606) (lf 1543675923) (lf 1543675923)) (lf 102816619602099) (lf 1558296054712647706) (lf 3424567)) (node (lf 119307817394325) (lf 136901614280857) (lf 123709958062240) (lf 3309941)) (node (lf 1288047087694561294) (lf 1679555) (lf 1135037413527748780) (lf 10603487262))) (node (node (node (lf 2885804043) (lf 16107044931) (lf 2885804043) (lf 2885804043)) (lf 1515689) (lf 7852433491) (lf 1139548161054703804)) (node (lf 14161240211) (lf 4094074931) (lf 1810525) (lf 3178821)) (node (lf 32437539397643) (lf 103916399648923) (lf 7047274595) (lf 85771570872336)) (node (lf 18144022437905) (lf 729161) (lf 134706483716275) (lf 138549069316126))) (node (node (node (lf 112709673787531) (lf 16643981398) (lf 112709673787531) (lf 112709673787531)) (lf 3020251149) (lf 1540279456911474710) (lf 3514795)) (node (lf 30238650343447) (lf 31339772796967) (lf 123709890978005) (lf 3424599)) (node (lf 102814874558603) (lf 68723570860077) (lf 132506789404873) (lf 86871619387416)) (node (lf 123705863954589) (lf 13758980235) (lf 136905641320661) (lf 868387)))) (node (node (node (node (lf 4764803079) (lf 131953610063926) (lf 4764803079) (lf 4764803079)) (lf 434221) (lf 14966907023) (lf 136905641238745)) (node (node (lf 10671480967) (lf 868453) (lf 10671480967) (lf 10671480967)) (lf 1384593) (lf 123709622395033) (lf 3178789)) (node (lf 819738705199775878) (lf 8120639543) (lf 1843423) (lf 3309923)) (node (lf 121506572230797) (lf 1597507) (lf 1941613) (lf 102265050841116))) (node (node (node (lf 7305658333200028598407) (lf 138550948364346) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127005875314855) (lf 102157552558725185994768402) (lf 2072701)) (node (node (lf 5570224147) (lf 16241279082) (lf 5570224147) (lf 5570224147)) (lf 133603213615283) (lf 121510733439179) (lf 3391803)) (node (lf 6789122479188201341064) (lf 1116994424628740248) (lf 106993846205060452603936802) (lf 3424633)) (node (lf 122606218076311) (lf 1745101) (lf 1974385) (lf 10603749406))) (node (node (node (lf 5033517067) (lf 16643981379) (lf 5033517067) (lf 5033517067)) (lf 15637749897) (lf 7852433429) (lf 2056415)) (node (lf 10182981059645553156114) (lf 7852171285) (lf 53332555816989) (lf 3293509)) (node (lf 50029859659795) (lf 138001260044443) (lf 6913024039) (lf 102264245534736)) (node (lf 6509830175) (lf 7047028745) (lf 1126034063570518194) (lf 12483584058))) (node (node (node (lf 1171471) (lf 15369715802) (lf 1171471) (lf 1171471)) (lf 12684992683) (lf 53332287348821) (lf 3244303)) (node (lf 47830836371475) (lf 1396146674501828630) (lf 139103053766869) (lf 3359067)) (node (lf 120407194820755) (lf 8389107757) (lf 136905372803273) (lf 102264782405656)) (node (lf 88521223381137) (lf 630859) (lf 134706483601589) (lf 16241279011))))) (node (node (node (node (node (lf 1335431) (lf 16912769148) (lf 1335431) (lf 1335431)) (lf 1008894837821505680) (lf 630797) (lf 9298276040563618513108)) (node (node (lf 9731956875) (lf 136354072559706) (lf 9731956875) (lf 9731956875)) (lf 1941677) (lf 66526426882121) (lf 3424537)) (node (lf 47832446984199) (lf 101717107859607) (lf 139103322218709) (lf 3244381)) (node (lf 120409073868939) (lf 139100906021037) (lf 9150634525732254580904) (lf 123155503644696))) (node (node (node (lf 4764917767) (lf 13087752250) (lf 4764917767) (lf 4764917767)) (lf 1417385) (lf 122059348295822) (lf 136905574121656)) (node (node (lf 1140973581) (lf 16242221170) (lf 1140973581) (lf 1140973581)) (lf 1466419) (lf 1117015867454554264) (lf 3309863)) (node (lf 84628054252200188107210772) (lf 8120639529) (lf 1843297) (lf 3285391)) (node (lf 8117414157133615939732) (lf 1630403) (lf 110016382146554406048989228) (lf 15369207836))) (node (node (node (lf 900812294115631238) (lf 15033172035) (lf 900812294115631238) (lf 900812294115631238)) (lf 8486322021408760414342) (lf 133605361344659) (lf 1711436585126035516)) (node (node (lf 10403094675) (lf 138554572243056) (lf 10403094675) (lf 10403094675)) (lf 133603213598867) (lf 138003407855819) (lf 3350935)) (node (lf 7969822190145161560200) (lf 33539064422427) (lf 893029) (lf 3219847)) (node (lf 999887088878010510) (lf 12027736542807803314182) (lf 16175169768) (lf 10604027934))) (node (node (node (lf 13624270987) (lf 15033172054) (lf 13624270987) (lf 13624270987)) (lf 12550774955) (lf 14832836821) (lf 3227907)) (node (lf 117108525670547) (lf 12685090997) (lf 68725987057749) (lf 3162443)) (node (lf 85232590957988797898440714) (lf 1126002723126591642) (lf 127558852821190) (lf 15369109520)) (node (lf 6509830173) (lf 15638012041) (lf 68727597867123) (lf 14630469667)))) (node (node (node (node (lf 1597579) (lf 12214517814) (lf 1597579) (lf 1597579)) (lf 352291) (lf 13758980237) (lf 9298276040562678857908)) (node (node (lf 9731956871) (lf 126458870415456) (lf 9731956871) (lf 9731956871)) (lf 1400999) (lf 66526963769417) (lf 3391773)) (node (lf 87421443301511) (lf 101167352135830) (lf 139103322218653) (lf 3408225)) (node (lf 8043618172539944263818) (lf 851282596235411612) (lf 7315742763) (lf 10201415704))) (node (node (node (lf 13355786375) (lf 12483076154) (lf 13355786375) (lf 13355786375)) (lf 1876149) (lf 7584096273) (lf 16980599027)) (node (node (lf 10805715081) (lf 16913309820) (lf 10805715081) (lf 10805715081)) (lf 92484965266054652776169490) (lf 51133398278219) (lf 3309875)) (node (lf 101715631349911) (lf 101717107875993) (lf 123709958095064) (lf 3506547)) (node (lf 1302559) (lf 630857) (lf 139104127393965) (lf 133051376877596))) (node (node (node (lf 2885787659) (lf 15436636262) (lf 2885787659) (lf 2885787659)) (lf 1384615) (lf 1089990970752647314) (lf 139104664395965)) (node (lf 12013723795) (lf 8929061900174174208146) (lf 9224371956933029675162) (lf 3506497)) (node (lf 32437673631771) (lf 1414163272302936090) (lf 1941733) (lf 3539325)) (node (lf 18144022470673) (lf 1035937878814244998) (lf 1666395641519816754) (lf 131951999451166))) (node (node (node (lf 7453250302387237781643) (lf 868438) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 837764100167843978) (lf 16443416725) (lf 3326211)) (node (lf 1237015) (lf 16443220149) (lf 68725987057693) (lf 3342675)) (node (lf 120407194837147) (lf 4094124061) (lf 127008761233574) (lf 136349106503696)) (node (lf 6509830161) (lf 58829979607051) (lf 112434676543674628493180980) (lf 1876131)))) (node (node (node (node (lf 1105927) (lf 15369420854) (lf 1105927) (lf 1105927)) (lf 1400995) (lf 14966939847) (lf 1693419988130136120)) (node (node (lf 10671480971) (lf 136354475212896) (lf 10671480971) (lf 10671480971)) (lf 11409866894) (lf 123709622493337) (lf 3440927)) (node (lf 100615985488007) (lf 3825655861) (lf 9298167940976811344028) (lf 3539297)) (node (lf 85837127663781805736280084) (lf 175925887434784) (lf 7181459499) (lf 138548666662936))) (node (node (node (lf 11208417415) (lf 131953878499386) (lf 11208417415) (lf 11208417415)) (lf 12282306727) (lf 63228026200147) (lf 16846315707)) (node (node (lf 1812111379) (lf 136354877866086) (lf 1812111379) (lf 1812111379)) (lf 100617462112403) (lf 1558296054712582170) (lf 3506487)) (node (lf 119309428007061) (lf 136901614182553) (lf 123709823844512) (lf 3342709)) (node (lf 1288046537603203086) (lf 1679561) (lf 925803) (lf 10940039198))) (node (node (node (lf 5033287691) (lf 16107724912) (lf 5033287691) (lf 5033287691)) (lf 1384585) (lf 7852466261) (lf 1139548161054572732)) (node (lf 14161436819) (lf 7852171315) (lf 53332555817045) (lf 3195205)) (node (lf 50029725442059) (lf 138001394393267) (lf 7047274567) (lf 86871082516496)) (node (lf 2214846489) (lf 860233) (lf 134706483585203) (lf 12214255651))) (node (node (node (lf 112710479126669) (lf 16912449622) (lf 112710479126669) (lf 112710479126669)) (lf 7315234859) (lf 1540279456911376406) (lf 3547567)) (node (lf 47830836387863) (lf 31339772796951) (lf 123709890977997) (lf 3490135)) (node (lf 120407060603019) (lf 68723570860061) (lf 132506789404841) (lf 10200834072)) (node (lf 88521357598865) (lf 14698504331) (lf 136905641320629) (lf 1335402)))) (node (node (node (node (lf 1543626759) (lf 133053121708086) (lf 1543626759) (lf 1543626759)) (lf 10773348927599370633250) (lf 14899822790) (lf 136905641238713)) (node (node (lf 10671480967) (lf 1876074) (lf 10671480967) (lf 10671480967)) (lf 1974441) (lf 136904298930329) (lf 3260709)) (node (lf 819742003801809030) (lf 66524279136281) (lf 15101321375) (lf 3342691)) (node (lf 121508719763613) (lf 581699) (lf 68727060930667) (lf 10469531676))) (node (node (node (lf 1122313) (lf 704579) (lf 1122313) (lf 1122313)) (lf 12282290311) (lf 102158438002440724053245970) (lf 68727329235005)) (node (node (lf 3422773267) (lf 16643981418) (lf 3422773267) (lf 3422773267)) (lf 133602810945683) (lf 121510733439131) (lf 3440955)) (node (lf 7969714099905612644488) (lf 1116994424628641944) (lf 1035953273856082082) (lf 3449251)) (node (lf 720663361889681550) (lf 1876173) (lf 7584194665) (lf 13087522846))) (node (node (node (lf 10403029131) (lf 16644595832) (lf 10403029131) (lf 10403029131)) (lf 1400875) (lf 14564368595) (lf 2048222)) (node (lf 86321931657363) (lf 12416622771) (lf 68725718605909) (lf 3342661)) (node (lf 32437673615371) (lf 846779546229620890) (lf 128108608643271) (lf 13087408144)) (node (lf 18143888220177) (lf 14564270279) (lf 1126034063570387122) (lf 1335363))) (node (node (node (lf 17043571204107) (lf 126458467762266) (lf 17043571204107) (lf 17043571204107)) (lf 11611234445) (lf 48934106603545) (lf 3178773)) (node (lf 47832446984211) (lf 1396146674501730326) (lf 121510733455517) (lf 3391835)) (node (lf 102815008776331) (lf 8389107741) (lf 136905372803241) (lf 10201096216)) (node (lf 123705863938201) (lf 6241755211) (lf 139104933028053) (lf 16241680498))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b24467c7510d25 0x108a469c1b111a3 0x1d44364406580ca 0x235e468839891ab) (w 0x58c0d848d98362 0x1f4c41d81dd11b7 0x25421148dd910e 0x1b4633b86d091bf)) (q (w 0x19d436748e18736 0xd8a471c6990736 0x1cfc39e48e58292 0x1854474c6cd11cf) (w 0x58c41648eb8736 0x23be39f871091db 0x58c419473d8e7a 0x233c38648f190fe))) (q (q (w 0x23d63a8873a91e7 0x1d5a35dc7510d75 0x1a8247bc7cf085e 0xec410f86dd0e16) (w 0x23d647a86b091f3 0x162247dc315061d 0x19d43a048fd84a6 0x2406031842291ff)) (q (w 0xc4234dc6770d35 0x1eb2481c113047e 0x236a482c88309ba 0x24260ee8907820a) (w 0x1092485c36f0f59 0xdbc3d1490d878a 0x24c212490f872e 0x244e03e890c9223)))) (q (q (q (w 0x22ca48ac0ef061d 0x6ca48bc5b70b76 0x76c3b2491982c6 0xb1c00a491b83ba) (w 0x7ec0e3491d8432 0x1aae3a286aa923f 0x248610f82b10d3a 0x161a491c31d05f5)) (q (w 0xe52492c3e10ac6 0xbac307492786e2 0x23961b488e49253 0x24ae0ec80f50369) (w 0x6d2496c6bb0d91 0x146c299492f8d2e 0x1c1c39c86d89263 0x9042b449338762))) (q (q (w 0x24de2f985de926b 0x24e61cc88d10369 0x1c3a49dc49d0a69 0xd8a49ec74b0e9a) (w 0x203a49fc3890c66 0x7124a0c1c30222 0x1f9400a49438146 0x251e04b89459082)) (q (w 0x1c4a4a4c6790e91 0x252e36787138e2a 0x1a4a339c6730d69 0x1d3436546939292) (w 0x25361cc89498e96 0x1c344a7c7510df9 0x254e33a86c292a3 0x1a5435ec74d0d79))))) (q (q (q (q (w 0x254e4a9870292ab 0x1fa642287e90029 0x524abc94f0e91 0x524acc80710c6) (w 0x523f6c7ed1092 0x5ac3eec8270fba 0x142c299495b82d2 0x14d424e84970786)) (q (w 0x141c1e1495d8a3a 0xfcc26845078a16 0x6324afc6310a02 0x6220c6c18f0016) (w 0x520c4c00f0026 0x132a0c7c3c30fde 0x1ac23f7c3a90756 0x23fc30b49618ea2))) (q (q (w 0x258e474861691ff 0xbfc4b2c9610d91 0x25a6153834c92cf 0xbfc4b5c6750d6d) (w 0x1544329496d8d32 0x13e4299496f8a9e 0x25ce39f86f492e3 0x25de23b89758d2e)) (q (w 0x1cec4bcc7510de1 0x25f6339869692f7 0x524bfc0cd0241 0x1bda3ecc80d0fb2) (w 0xc7443a48ff91fe 0x9041894981901e 0x261628083c29307 0x204c40784831041)))) (q (q (q (w 0x26264bc870c930f 0x1a623a5c74d0e95 0x235437846758cea 0x225a378c3990d33) (w 0x7124c5c813063a 0x19ac356498d8132 0x8c2335c69f0566 0xec234fc86b0fca)) (q (w 0x154432a47e58daa 0x201c118498f8a9e 0x147c32f4807915e 0x87c33886a29323) (w 0x9b404d82968ce3 0x264e03182968d47 0xd840698303002a 0x70a4cac26706ca))) (q (q (w 0x26660bd89978216 0x197a4cdc5f30c51 0x15442ee499d8c66 0xd8c0348360933f) (w 0x268e4a583989343 0x7224d2c1830391 0x26a60bf89a7812e 0x26ae05185250391)) (q (w 0xc041a686bd0d65 0x26be2f985dc935b 0x197a4d8c6310cbd 0x1d3437f49b38a3a) (w 0x12d44dbc6f3136b 0x22e42b988c69373 0x26f621c84b49377 0x21b24dfc5f30c49)))))) (q (q (q (q (q (w 0x15b24e0c8710ae6 0x24ba4e1c2390aee 0xf3a35ac6b50e7e 0x25dc0da492f874e) (w 0x1f3c2db87cc938b 0x2726120856c938f 0x1b44e5c241052d 0x26c2128423079e)) (q (w 0x273e21c887e939b 0x27461b8836f0f65 0x274e419836f0f51 0x27563d7836f1071) (w 0x524ebc26d052d 0x27663df87bb0d46 0x276e3d5837f1181 0x27761d383ad0add))) (q (q (w 0xd924efc8e30369 0x19744c9c26d1326 0x14ee29d889093c3 0x278e3d2815110f1) (w 0x27962a585510bb5 0x279e2dd85b91175 0x20cc3e5814f0f51 0x15342a8862693d3)) (q (w 0x27b6160830e93d7 0x139443c49ef821a 0xfa24f8c7a51132 0xf3421249f38aea) (w 0xcfc114833c93eb 0xcfe3a8872a867b 0x1cae113822d0675 0x1d461d383a9083d)))) (q (q (q (w 0x19144fbc949072d 0x1cb43a686b293f3 0x27f6217887093f7 0x10924ffc54f0b69) (w 0xb9c1b14a018072 0x24b41a64a0385be 0x1982503c397140b 0x434e8a098e8a)) (q (w 0x17a430b4a0b843e 0x283e2488616941b 0x1cb2508c5e70fa5 0x16742e3472d8e9a) (w 0x285623580ec9427 0x22fa50bc6c90731 0x28443ea4a19863a 0x198c33080009423))) (q (q (w 0x198e1fb84228cc3 0x19e633c86b105f9 0x1742358c03b0849 0x23d430c4a1b8bce) (w 0x9ec13748f585fe 0x287e3588296943b 0xa5a510ca1d052d 0x28865108215042e)) (q (w 0x288e18d831d0f29 0x133a512c92d069d 0x19dc3624a278306 0x1b162f386448cef) (w 0x108a507c31f141d 0x1aec3a44a298146 0x28b604f81c69457 0xa5a517c31d0735))))) (q (q (q (q (w 0x195a518c23304be 0x1f3a519c5e506d2 0x27f43b04a35885e 0x28e618e885e946f) (w 0xbf24c2c4fd1309 0x28f61cb8a3b92ca 0x28fe26a85e50cad 0x1c82520c185099d)) (q (w 0x1a414b47218e52 0xaac1a647299442 0x2916231844c9487 0x171a523c3c90849) (w 0x11b432c4a498aea 0xea41d584d29497 0x1bb63a286ec949b 0x1d143734a4f8daa))) (q (q (w 0x294611982fe8dcf 0x196a529c3c90acd 0x13dc1e14a5585d6 0x296623383c294af) (w 0xa9252dc3f30785 0x9642c34a5d845a 0xa0c1c74a5f8b8e 0x298e0fa853294c3)) (q (w 0x1832532c49b0785 0x299e312862b05d6 0x197a534c4f514ad 0x122c30b4a6b8c72) (w 0x18aa537c5e714db 0x28c2134a7184b2 0x1e043bc801494e7 0x450486d48ef3)))) (q (q (q (w 0x88400a46d58762 0x282604281c48443 0xedc1de84a90a69 0x29de161836694eb) (w 0xd3253cc4690ca5 0x5643d04a7b8cee 0x7ec0e24a7d90ca 0x152c29f4a7f810a)) (q (w 0x268e4d1852a8a7f 0x145e28b83bd0a31 0x176a28cc2c30625 0x7e44cc4a8188da) (w 0x13e432b49998a3e 0x189412d86289507 0x19ae335821e950b 0x6c4543c8f30a55))) (q (q (w 0x2a2e07b81b09513 0x2a3631b82c30bc5 0x1a52547c2b7061d 0x25540d94a918e9a) (w 0x2a4e1b881db069a 0x2a2c54ac955069d 0x1ad417e4a97829e 0x2a661bf83968d6b)) (q (w 0x16d24b1c963072d 0x60c1b145b58822 0x2a7628e841e9537 0xbe01783e30091) (w 0x236c024ca910dfd 0xf0a37fc163096e 0xe6a24bc49d092e 0x12545324a918652))))))) (q (q (q (q (q (q (w 0x171c14385b494cb 0xb941778360953f 0x2a8e0a781b09543 0x2a2c07b848512ed) (w 0x2a9e31b865e954b 0x12da554c62f0ca5 0x93c14b4aab89b6 0x24060358900955b)) (q (w 0x12d4557c9510a55 0x173438a872e9563 0x1b1c3744ab38e06 0x2ad600083f10cde) (w 0x71255bc2c30bb9 0x7dc0df4ab982de 0x25ac37b4abb810a 0xbf255ec2fd12d7))) (q (q (w 0x25f417e4abf854e 0x14aa561c1b11583 0x108237ac6f511de 0x25d40da48ef8112) (w 0x1082563c475158b 0x25dc0d84ac9879e 0x15a2565c10512ef 0xc42566c23d0aee)) (q (w 0xec2567c23b065e 0x252432346df8dbe 0x2b4e044842295a3 0x1bda56ac07d0369) (w 0x80c29a46f78e2a 0x1c5c3688a9895af 0x1ae636986b895b3 0x2b6e2118035083d)))) (q (q (q (w 0x109a56ec3330c51 0x72c2994adf8072 0x2b8e23d852e95c3 0xf3a572c6b90601) (w 0x14aa1e7c41f15b6 0x4140d84ae788f6 0x2bae208852e95d3 0x17bc36e870b0e69)) (q (w 0x95418845ef8762 0x2bbe068830e95db 0x15ec2b482510c55 0x2bce11e856895e3) (w 0x15ba36cc6d90761 0x23f42b74af5879a 0xbbc1b148fd8ace 0x2be62b9862495ef))) (q (q (w 0x1612554c5f31551 0xae42ef4afb84a6 0x58c25b4afd8bee 0x1b7636e83b095ff) (w 0x176c2f182e50c1d 0x2c0e290865e9603 0x18a2527ca4f0761 0x15c42e34b058932)) (q (w 0x1c0e38a8702960f 0x1bf2584c18709a5 0x41417e46fd91aa 0x3ae075847091ab) (w 0xe5a56ccad90a55 0x119c29a4b0b91d2 0x146c2974b0d8a66 0x2c4628e852e961f))))) (q (q (q (q (w 0xc32589c5730b8d 0x197a58ac30f006e 0x86c29f4b178a4a 0xb3e10c82ce8a7f) (w 0x112a303c5510c0d 0x1544305444b8756 0x18362a8860c8c17 0xb322a0c21b0a81)) (q (w 0x85c13742cd8432 0x11261d5844884df 0x113a226c3ab0899 0x854123444f8756) (w 0xb4610c82d0848f 0x1822492c54d1249 0x86416546098aa2 0xb2610c82c88597))) (q (q (w 0x183a494c5511251 0xea41fc460f8aa2 0x16ce2a785b287f3 0x16122c1c54d0b05) (w 0x15342c445858a9a 0x16c62a785b08b13 0x257a2c3c54d0b0d 0x1494514495f8a42)) (q (w 0x29161d58a449633 0x29ca50ec2171439 0x83c1324a738a4a 0x9961d083f0841f) (w 0x17b21f8c5490be1 0x84415945ed8a92 0xac610882b08567 0x169a157c211055d)))) (q (q (q (w 0xe8c22045a78a8e 0x10f61d1843c8883 0x8d221fc3a3087d 0xe7c1e34235841a) (w 0x14f6109853c878f 0x29fa2f8c3c913e5 0x18c454149f38a3e 0x2a0e28e8ada94ff)) (q (w 0x14d2567c113159d 0x8444904b1b8a3a 0x2ad61d08ab49243 0x27324ecc7b713b1) (w 0x147c29949cd801e 0x26561118994963b 0x2336c66d0001 0x1994000466f8cde))) (q (q (w 0x199e33380008ccb 0x87a000c6690001 0x1a8410f46698d3a 0x1a7636b83b0843f) (w 0x1a3a1d8c6db0761 0x1cfc343468f8e9a 0x1a2638a86888d0f 0x1a2a348c7150d21)) (q (w 0x1d1438c468b8da6 0x1b4e3a286e08d43 0x1992352c7450d49 0x1d1c34e46658e8e) (w 0x199e39c86668d3b 0x1c6a36bc7390db1 0x1c9c00046d98e4e 0xec639383b08003)))))) (q (q (q (q (q (w 0x19b236dc70b0df5 0x1c2c36e466d8e16 0x1aa636386a88dbb 0x52337c6c70cdd) (w 0x89400a4215842a 0x86e10d8014844b 0x5210bc2170029 0x88c00a42198432)) (q (w 0x1b1e3ef80148447 0x52370c7b70029 0x1ffc00a46fb8fe6 0x1c563fd80148e17) (w 0x5238cc8030029 0x1d6400a471b8fee 0x1e0038230802b 0x8c2006c00d0461))) (q (q (w 0x1f8411840118022 0x150c1d2853c8463 0x14fe1d6853e8a7b 0x24922a0c54b0a81) (w 0xeb410d472784a6 0x1b1e1ce86c68437 0x1b82118c84b0461 0x213c37d46e18f7e)) (q (w 0x1c2e42d870a8df7 0x1c6238ac8570e29 0x214c38d471990be 0x563af80148e37) (w 0x2a5a39cc0031399 0x764552473f839a 0x1d1e35e834c8e8b 0x297c3a6c28713fd)))) (q (q (q (w 0x1ede317865e8eb3 0x1f7e00680070431 0xe623f0c36f072d 0x1240d947f38da2) (w 0x1abe33686ae8fef 0x1fee30b897b08e9 0x1a523ffc3f3079d 0x239c30c47478e8e)) (q (w 0x212e0a88ae89007 0x178a492c4611501 0xfe24e6c5dd08c6 0x2a06212841f00ce) (w 0x16ca54bc74d0b8d 0xd8a552c6570516 0xdf43384b1f82da 0xdc419483969643))) (q (q (w 0x2c9656883989647 0x112a593c0d10895 0x8042994b2981ae 0x1a4c0d94b2b8a1a) (w 0x23a430c46938c8e 0x171c2b88b2d8736 0x2cc61308920965f 0x15b2599c4330bbd)) (q (w 0x2cd61e285710466 0xd3a59bc0050321 0x16342cc86471456 0x12dc3f987049457) (w 0xb1408a830e9673 0x2cf62b98a9e9677 0x2c9247dc2a711f5 0x2c962b985c70b3a))))) (q (q (q (q (w 0x197a59fc3251241 0x255c25a4b418c6a 0x1fee07c87fa9687 0x19125a2c0490969) (w 0x2d0e1bb81591686 0x12cc2e685910c81 0x24bc21245918e96 0xe5a5a3c0670006)) (q (w 0x1a641cd4b4991a2 0x2d2e23186568d33 0x19125a6c2ab1585 0x179c272837f129a) (w 0x2d3e1c48656929b 0x11d25a8c1e51299 0xa9c48a4b5381f2 0x1fee18f87fa922b))) (q (q (w 0x11d25aac51d0a65 0x28cc30b4b5781ee 0x25e4368873b072e 0x1b743914a338df2) (w 0x22c0e34b598b4e 0xbf42e5861696b7 0x7560ea8a8a96bb 0x233c5afc6c91521)) (q (w 0x2d0e2728b4296c3 0x168e2d285a311f1 0x194a2d2c1490361 0x2d8e2ff8aa5954a) (w 0x2d9618a85e50c51 0x2d9e0a884e50969 0x12ca5b4c2ef0c15 0x2da432c4ab39566)))) (q (q (q (w 0x79c4d14b698ca6 0x2db6527843e96d7 0x2dbe28885130785 0x29e25b8c3eb0965) (w 0x2dce5b48a7988ce 0x169a5bac1ed072d 0x2dde320864504f2 0x284a5bcc5750acd)) (q (w 0x284e30986410ae2 0x12d25bdc2e506c5 0x14f42e74b7d8866 0x2e061f085c696ff) (w 0xc425c1c5fb0bb9 0x2f42204b85847a 0x13c25c3c47308ee 0x10f25c4c6d70e0e))) (q (q (w 0x30e2e785cd0186 0x19145c5c93d0a55 0xe5c4a5852a971b 0x1b743918b76971f) (w 0x30e52780c296ef 0x15a2527c6a70469 0x2daa5c8c56f07c2 0xb841664b6b86de)) (q (w 0xd925c9c36706ca 0x3542264b9582ea 0x34c1874b9789a2 0x2e6e07b84769733) (w 0x2e761db8575152d 0x284a5cfc4330ba1 0xc32509c74b11ce 0x13fc1e14ba18586)))))))) (q (q (q (q (q (q (q (w 0xb7c16745038a06 0x159a5d1c3130622 0x12641e14ba58af2 0x11b45334ba78942) (w 0x299a5d4c57315f2 0x132a533c3b90afa 0xdc41cb4b97972e 0x2eb60b984ce9757)) (q (w 0x189a5d7c3710731 0x195a5d8c601065a 0xb325d9c6010706 0x2ed61b0836501a6) (w 0x18a25dbc2c10625 0x2eee3018bb9865a 0x2ef61c082b506c5 0x18aa5dfc2ef0c19))) (q (q (w 0xdc44d14bc18662 0x2ee62fb8bb89787 0x195a5e2c3711649 0x3d40d84bc78516) (w 0x2f2e16183629793 0x2f362fb82bd0bbd 0x17725e7c5ab0ca9 0x712594c5db1652)) (q (w 0x7125e8c09303e6 0xf7c1e74bd38126 0xfcc5cb4bd5883e 0x1b941d783c697af) (w 0x16c05d866f156a 0x11cc25984b5004e 0x1b9c13240bb88ea 0xfdc20f43af8fca)))) (q (q (q (w 0x2d4e2428b528dcf 0x2f5a5b1cb630785 0x33c1b14bd9877a 0x2f761728af697b7) (w 0xf1a5efc50309a1 0x2f8623a8473004e 0x1c4205dc4390175 0x14ac509c70f1426)) (q (w 0x19042028b7697c7 0x1cf639e852a96ef 0x6d25f2c5cb05f9 0x1cd42f64be7820a) (w 0x244c0da4be98dba 0x102c52c4beb88ee 0x2fb62b8856c94b3 0x2fbe2ef80d3099d))) (q (q (w 0xb6e16d845717d1 0x176a22bc3e1083d 0xb6c3204bf18bea 0x10342e342db8c8e) (w 0xf0c2be8a9697e7 0x2fde470871697eb 0x2fe61db83bd0945 0x109c5fdc06b0389)) (q (w 0x1d36206874c97fb 0x297a5f9cbf3152d 0x15d4529474d8e9a 0x2ffe163836694a7) (w 0x18d454083e1152d 0x253c05d4c01876e 0x2ee295870d12f2 0xaba3fbc7f70969))))) (q (q (q (q (w 0xa9c2e94c038d5a 0x301e34d8ad4980b 0x2faa604c4190999 0x28f25f5c69b12f2) (w 0x2bd2605c3710556 0x111c5d64c0d848a 0xf342b64bad8c6a 0x15b2608c245181f)) (q (w 0x1bdc3974c13849e 0xef42d48b68982b 0x15ec19b862a982f 0x2e961e48ba49833) (w 0x16ca60dc6311605 0xf2c2124c1d877a 0x308621c8474983f 0x2a02611c43908e5))) (q (q (w 0x179c4b14c2587be 0x30a648e8362984f 0x30ae07b8439158d 0x70a616c3b71849) (w 0x26dc23c4c2f822a 0x254c1a74c318966 0x30d607b81b49867 0x18a25cbc4f7172d)) (q (w 0x180432b4c378c02 0x30ee07a86b49873 0x171a61ec5fb0cad 0x159a61fc3c30822) (w 0x13e45884c418ae6 0x194c30e85c69887 0xa1c32a4c458b52 0x3126234860c988f)))) (q (q (q (w 0x71a625c4ef1719 0x103c03c4c4d8222 0x31460ac84b4989f 0x314e01b80d10429) (w 0x72c0e881c50f71 0x315e217881298ab 0xd9262cc4db1785 0x5a43ec4c5b84da)) (q (w 0x2b662778ad898bb 0x317e1bf84ef1345 0x2082630c1f50385 0xdfc4114c638652) (w 0x31760b58c5c98cb 0x108a633cad1175d 0xca45c74c698136 0x57c3374c6b8922))) (q (q (w 0xb643224c6d82b6 0x2eba16cc379072e 0x19b2637c371144a 0xf0a0aec15d02c2) (w 0x14bc284c50d0a12 0x2dae26e8b6a98e3 0x31ce1b58321072d 0xd9463ac2e106cd)) (q (w 0x31e61b78a1698ef 0x205c008800d0fb1 0x3196632879a98f7 0x173263ec50d0a16) (w 0x2a5c40e4c7f8bce 0xedc31e881b0b6e 0x112c2ef4c8187ca 0xfe432b800b05c2)))))) (q (q (q (q (q (w 0x197c21085fb0a42 0x90c149862f18f6 0x20342b3856d0a82 0x206414f85c7050e) (w 0xee41db881b0b76 0x206a641c3df07ca 0x320c642c81d0b6e 0x320626a8c811046)) (q (w 0xd944a78aff1011 0xfe4295806b0e1a 0x194421081dd07d6 0x20446418293051e) (w 0x148454b85c70f72 0xedc23d865d0a4a 0x207464083df07ca 0x1092640c81b0b6e))) (q (q (w 0x15b46408c878526 0x320640c83df07ca 0x3204644c5bb1035 0x2e7427c8c829903) (w 0x16dc2dd881d1032 0x204c28e881b1502 0x32061db83df1902 0x16ec40c82930ad9)) (q (w 0x322e2128c839036 0x206421282930add 0x20342a0881b0b76 0x2a0431a8bee991b) (w 0xef4233846908be 0xc9c5988c6e97df 0x58c54981db165e 0x18bc31b88231012)))) (q (q (q (w 0xa6c63d865f05a6 0xf0c1f9840d1022 0x208464685c917de 0x2cc64585730aee) (w 0x2543dc87d90eb6 0x19c03e80a30142 0x205c406841f084a 0x2074640847b102a)) (q (w 0x206c2dd88190b6e 0x171c206842080cf 0x20745fc85731906 0x14742dd88190b6e) (w 0x2a5a549c81b00ce 0x342b082e10cae 0x1b455682970536 0x148432e841b07f2))) (q (q (w 0xafc14d8c7a8837 0x26c64187d90aee 0x176c20d84210142 0x16dc40e88170bbe) (w 0x197440d85bb1032 0x179c26d8be28837 0x2f8e26e8ab09663 0x2dcc48d8b311045)) (q (w 0x15cc41082a10b8a 0x106c40f85410ace 0xf0c233846908be 0x1ee440988111526) (w 0x1974292851d0a42 0x16ec40e881900ce 0x205c406881b0b6e 0x31ea033cc8108f6))))) (q (q (q (q (w 0x14943dc441b800e 0x176a549cb3103ba 0x204a5b9c46908be 0x7225f7c77b092e) (w 0x109a641c17d0216 0x14842114c8b8136 0x112a647c09b191b 0x91c14b4c9188be)) (q (w 0xda43784c93955a 0x2a5c40f86571846 0xef4233846916e6 0x325603383c508f6) (w 0x136c5508bc51011 0x16a419a88230c4e 0x32541e184a3094a 0x15942b18c7b0b8e))) (q (q (w 0x203455682970536 0x203c0338c81102e 0x31bc4114c959026 0x128c2b985c70b52) (w 0x320440b880d0786 0x157c5b9881e992f 0x11ec4118a971526 0x2a4e1de865d00ce)) (q (w 0x12bc5b985390b35 0x11cc611852b103e 0x1b0c39086f70e26 0x16741b4834f0d82) (w 0x20845498a790cae 0x325c23384690932 0x20240b187450ef6 0x325412f826d1036)))) (q (q (q (w 0x20441e2847b03ba 0x3204564865d191e 0x203c04d880d0006 0x204c29287b900ce) (w 0x12be6428c690a3a 0x1bc22cdc2e10cad 0x1e6c6118c5506de 0x18bc0d58809103e)) (q (w 0x171c54b864b0c66 0x203c32f82970ac6 0x16dc2dd881d1032 0xf0c40d846708d6) (w 0x1ac03680611022 0x12bc20b83f707ea 0x11ec40b880d0136 0x105e03383c51902))) (q (q (w 0x1dea257c5331025 0x26e2325c8211646 0x1dea360cc230872 0x203424b880f1736) (w 0x19c1e2847b102e 0x1c865cb83c28de3 0x1ee437889751515 0x133c0e5814902fa)) (q (w 0x119c22f877b0a66 0x205c40683c3092e 0xf343ec880f1902 0x105c03385bb1032) (w 0x132a549c81b0a42 0xfcc27b8721088e 0x205c4068a93077a 0x20641e687d91902))))))) (q (q (q (q (q (q (w 0x105c033881b0b76 0x7fc3bd47218a42 0x6d40a780f70f36 0x190a549c1cb0366) (w 0x2c8e1a78ac98b1e 0x1e6c41083770bce 0x1dec0a48173093e 0x11dc21980f7099a)) (q (w 0x1af43a5897308e6 0x14cc54986950d2e 0x1f6440783c508f6 0x19c2dd8819079a) (w 0x208c31a881f082e 0x1c8431c88090c62 0x108c03e8b190f72 0x295a549c5211036))) (q (q (w 0x158c5104a5788ce 0x10641f98b97952e 0x18c431c8a571526 0x320440b880d0e42) (w 0x16dc40e841700ce 0x1c8640d85bb1032 0x207a52bc631172d 0x14ac2f08a130bce)) (q (w 0x208c54b84ef0abe 0x11c173813c9427 0xa7c1508c7b040e 0x284c53c86570b56) (w 0x74c3bd8ba71042 0x25fc3dc879b0e8a 0x5240be817301a6 0xf1423d8a57099e)))) (q (q (q (w 0x1f6440785b7103a 0x206c2dd8819079a 0x1c844098521082e 0x11a423580670832) (w 0x32041f983c308be 0x2902509c80d102e 0x117c5098a418c72 0x205c40683f30786)) (q (w 0x20641e687d91902 0x105c033881b0b76 0x3542654a138a42 0xa4c2b444cb89a2) (w 0x128c2b9842314af 0x1c842db881d1902 0x284c26586350a82 0x20641e687d90a42))) (q (q (w 0x105c033881b0b76 0x1d2c3624a79901a 0x14ac5d3870f1042 0x74c27783770ef6) (w 0x5cc3dc879b0e8a 0x117c266814902fa 0x208c4048a79077a 0x18d43188639103e)) (q (w 0x205c4068a130996 0x1f6440783c508f6 0x206c2dd8819079a 0x204c290841700ce) (w 0x2cf425144cb8e42 0x1c842658467130a 0x20746408817101a 0x206c2dd88190b6e))))) (q (q (q (q (w 0x233c63e8a168997 0x1d6c0a881cf0366 0x108c46f879b00fa 0x2c4c251851d0a1a) (w 0x10442058b190f72 0x205c40684670786 0x20642db881d1902 0x132c408881b0b76)) (q (w 0x179415f85e08e43 0x11cc309881f0866 0x1b344bc88e71846 0x18cc32c4a138d92) (w 0xdbc411880914f3 0x284c1cc836906fe 0x15dc2af829b18f6 0x284e1e285c70ae2))) (q (q (w 0x1f41bf84e50d25 0x10342d484231046 0x1e6c0a88a130b3a 0x7e40e581ff0f72) (w 0x2fe4254851d0a66 0x2074640847b077a 0xf343ec880f0b6e 0x19c40d85bb1032)) (q (w 0x1c842658811082e 0x1b4454846939042 0x1bc424b86f90ef6 0x2c643dc8817101a) (w 0x1bc6265841707f2 0xa9c163834d1011 0x136c411862f0bbe 0x11cc295881f0962)))) (q (q (q (w 0x1aec4bc87131846 0x204c1cc86c90d9e 0x203c1e2847b0de2 0x16ec40c83cd0fb2) (w 0x204420b80671036 0xf0c22f84690996 0x284e40688171902 0x18bc211854114ad)) (q (w 0x17144ff86570cba 0x132c1fc87210536 0x205c64083c308d2 0x20742dd8819101a) (w 0x295e20b881b0b6e 0xbc459882bf103d 0xa6c18a882318f6 0x171c597865b0aee))) (q (q (w 0x284c409836914ae 0xf343ec847b0de2 0x11ac39084cb1022 0x205c64083c308d2) (w 0x20742dd8819101a 0x19c20b881b0b6e 0x75c0ee8bee8de3 0xfe458c87b90de2)) (q (w 0x105c40b880d0d26 0x295a349c8210996 0x16a4300862705ce 0xf3414f8c7b1626) (w 0x20642b9829b00ce 0x16dc40e86930b76 0x5c40d546f19036 0xdfc07088090f36)))))) (q (q (q (q (q (w 0x2c942528bc506d2 0x1f64640852709b6 0x1c842658811082e 0x19c1e6829f18f6) (w 0x10541de88230536 0x103458c87b903b6 0x1d6c58986f1152e 0x16ec40c85730542)) (q (w 0x206c2db881d0d26 0x105e07b89c481c3 0x127c211877b00fa 0x76c07088130a3a) (w 0x2a5c2068b190f72 0x2c4c150875b0de2 0x206440786930ae6 0x206c2db85bb103a))) (q (q (w 0x19e03383c508f6 0x712070c2390ad1 0x28c21244cb83ea 0x1bc626a852a8d27) (w 0x12ca390c45f164d 0x11ca4a8c52b12a2 0x12aa4e2c4b9136e 0x106a253c4a70772)) (q (w 0xb1c1b1441b902e 0x284e03385348957 0xba52bcb2b092d 0x6b2017c0b104ae) (w 0x91a0d4c1a9018e 0x17dc2ee425784a6 0x34c1b04a93857a 0xa2403c4b2786ca)))) (q (q (q (w 0x6ca144c1a5034e 0xf241e14b3182a2 0xe624afc95f172f 0x26142674b9b86d2) (w 0x18d42f14bef8c62 0x1d5c51a87c498ab 0x31ee17282cc946b 0x15bc2b8823311e9)) (q (w 0x18e458448f58ace 0x289651283989613 0x8624b3c9670735 0x89c1374c7d819e) (w 0x32065108c93048e 0x178c2ed82e50591 0x324c0348c808593 0x32561368b929903))) (q (q (w 0xa5a64bc2410621 0x29ca64cc217042a 0x259a539c3a70752 0x2645fe49678636) (w 0xdbc0f2839897fb 0x32761f2856c9937 0x5f42648adf1289 0x13260e281c70302)) (q (w 0xbea56fc9eb1155 0x150c50542fb8556 0x171c4514a0b874a 0x2d965b28644993f) (w 0x32860be80d10391 0x2c24226846109a1 0xc005811c9613 0xc3408b8c7c9947))))) (q (q (q (q (w 0x177c44a4ca58622 0x2a5c1f08424994f 0x13f45a58bee9953 0x15a227eca4d0772) (w 0xdcc1a54b4b8ae6 0x27c4fa42a98552 0x2fbe1e48c9c86e7 0x10c634e86eb0861)) (q (w 0x1962375c47b1621 0xf242834c9d8b5e 0x32b620583f89957 0x24ba657c3e1125d) (w 0x5ac0e24cb187be 0x32d62be85c69967 0x2d4a65bc10508e9 0x53c3d64abd957a))) (q (q (w 0x277a65cc8370f9e 0x41435a4cbb81ea 0x34003870a8d6b 0x1c3ee4cbd914e) (w 0xd9a65fc831001a 0x28b2660c1830c72 0x120c5584cc3821e 0x32fe0088cbe998b)) (q (w 0xd941af86370599 0x28b62928a2c998f 0x1f24003800d0dc1 0xc4a664c7c90022) (w 0x24a2665c23f0226 0x722666c5dd139a 0x2d0a667c10b02f6 0x1cf430b4b438bce)))) (q (q (q (w 0xd9c13e83628e7b 0xb7c181833a99a3 0xb9c1b04cd384a2 0x2d6e0fb8b5a99ab) (w 0x331266bc3c50add 0xe1c5da4cc58872 0x336e230844a99b3 0xd92525ca4b0c15)) (q (w 0x335266ec2670506 0x292c3044cd585be 0x136c26e87b29497 0x147c0fc81c699bf) (w 0x338e217875c99c3 0x339641684dd0f39 0x52673c4dd0f35 0x33a604e8091012e))) (q (q (w 0x1892675c09d0391 0x18dc2554ced8ac6 0x1e8c27788888957 0x17cc32a4cdf99be) (w 0xd7c0678cc699df 0x1bd637a8c2099e3 0x28560a28a150279 0x33ce32f835d052d)) (q (w 0x195467ac4110b65 0x17945994cf78cae 0x27c666f89f09667 0x12ac31b80d50bbd) (w 0x33d667a865699bf 0x15a267cc4bf19b5 0x332267dc6370a82 0x1f2a67ec29f0536))))))))) (q (q (q (q (q (q (q (q (w 0x14d267fc5bb0482 0x1a41b14d018396 0x197417282ef1542 0x3416021813e9a07) (w 0x18cc30083830ca9 0x34262dd87ca9a0f 0x7b4685cbf70a55 0x11ec5d383150eea)) (q (w 0x1f243df86250c4e 0x1892686c4d50c02 0x34343e285070936 0x2ecc68384110b8a) (w 0x18cc3e487bf0c02 0x189c32685c69a1f 0x1f32326c57f04aa 0x189a688c7cb0b76))) (q (q (w 0x18aa689c57f04aa 0x343c67e4d1584aa 0x9442b48d089a1f 0x1efc31587cd0a82) (w 0x3442684c5f30afe 0x34266848d1795f2 0x342466486011a2d 0x345e2b98d109a13)) (q (w 0x16a45328d0d0f89 0x34362e387bf0f92 0x3424686864d1991 0xb9c313464d9a2e) (w 0x3466300865b1a1b 0x10e407c82ab1579 0x1f443e187b9062a 0x18bc3188bb10c4e)))) (q (q (q (w 0x195a55ec6010f76 0x1dd43e28abd1a1a 0x16a45d38a650f82 0x193467e86011a32) (w 0x1efc6878d091a2e 0x18e4267464d8f92 0xe2c32b4abd82f2 0x96c1f285889a13)) (q (w 0x136c3e14d0d8c46 0x345e2bd85689a1f 0x19623fdc48b0ff5 0x147446f4d1989aa) (w 0x24bc2058a809a37 0x26ba68ec65d079e 0x10e461849af8c5e 0x20ec245877c9a3f))) (q (q (w 0x2084245877a9a43 0x349628f85349a47 0x349e241848b0f0d 0x349c3ca8485112d) (w 0x219c24887829a53 0x175c06b82ce9a57 0x60410a45d785ca 0x34ac43a4d2d82fa)) (q (w 0xb941864d299a52 0x2244242878e9a5f 0x1e4c24288949a63 0xc3406782ce9a67) (w 0x105403c4d358622 0x34e624b85349a6f 0x10e46108c150ba5 0x34ee6578424982b))))) (q (q (q (q (w 0x1a4a654c3b71951 0xfe421146938a4a 0x7345e44d3d876e 0x33be3178cee9793) (w 0x34a24f6c11513d9 0x189269fc47b0c56 0x15441e0854d094a 0x29cc10a4d418776)) (q (w 0xd941368c7c9a87 0x1aa43744d4586c6 0x1d5c0f787c48dd3 0x13ec498491b9236) (w 0x34e62868d389a8f 0x1f62302c6050785 0x14ca6a4c10b021e 0xef42524d4b83f6))) (q (q (w 0xeb42a04d4d876e 0x314e1d58c528a83 0x16d2627c061189d 0x153457d45b58a9e) (w 0x2ece3198bb295f7 0x34aa1b9c52506e5 0xea452c4d279a4e 0x34ae0888d4894b3)) (q (w 0x2f42641c5231905 0x148c55c4bd18a4a 0x2ffe31b8bfe9573 0x2a4a3efc0110fbd) (w 0x148c6504a938c6e 0x2d6e0878b5a9943 0x30021ddc3bb14cd 0x14945fe4a678cba)))) (q (q (q (w 0x84e1098a0a97fb 0x2db24f2c9e51601 0x15245f44a0b8746 0xebe1d083ae9603) (w 0x257a264c65d0991 0xf0427e495f874e 0x13f60f38c5e8783 0x168a3ffc3b70ffd)) (q (w 0x149421245a38a8e 0x46c002811e96db 0x47e11887de8237 0x3252163c2c719bd) (w 0x18c41e047df8016 0x1ffe29087fe8783 0x1b9a5f4c1ed18d5 0xa042d946e78a42))) (q (q (w 0x199c33e80829803 0x1ac26183f88cfb 0x20c64188cbe8987 0x317e4e6860f0bb9) (w 0x23fa635c37f13f1 0x71a47fcc230bce 0x13542674c95806e 0x2cde0018b36997f)) (q (w 0x95e01d856304ad 0x337e2f284330bc1 0xc4a6a4c0310621 0x24ba6a7c115058a) (w 0x16226a8c6931a7a 0x14ca6a9c5691722 0x148c5a04d5594b2 0x356629084249aaf)))))) (q (q (q (q (q (w 0x307a6adc1110385 0x8fc10a409f813e 0x45c64c4c1f994a 0xbbc3134ca5822a) (w 0x247e048891e9abb 0x357e050809b0dc1 0xc3a500c0a11401 0x32626b0c62705ca)) (q (w 0x4438c4d638022 0x35964558007001a 0x32944d581151731 0x2e6653980a3183e) (w 0x1ea6b3c3f71919 0xfdc03784cd0826 0x21e4610886680f7 0x35a62f388768827))) (q (q (w 0x18bc5c14d6b90e6 0x171c20a8a969707 0xee41de8758882b 0x35b62fe85e08eb3) (w 0x19126b7c0cd0315 0x13424abcb6712ae 0x18dc1b04d718a36 0x33361618ccc9ae7)) (q (w 0x2f3a6bac5ab0cb1 0x22ba6bbc5ab1496 0x35e645588a70bce 0x1c00680110435) (w 0x9046a9454b8a96 0x35f615a811e9af7 0x230a6bfc0110429 0x221a6c0c8c70bce)))) (q (q (q (w 0x20826c1c7b109ca 0x1ac0c54d858bce 0x30826c3cb2706ca 0x348c4074d8981ee) (w 0x115e22b85849b17 0x2f565ea83a7083d 0xa442114d8d8a3a 0x36460508a1e9b1f)) (q (w 0x5360a6814b0cdd 0x35f2587c47b161d 0x364e1b38365070a 0x36561c082b506bd) (w 0xd7a6b9c2c31ae5 0xe41884d9782e2 0x2e8401b830e9b33 0x35f41874d9b8586))) (q (q (w 0x19526cec0370476 0x18c3704d9f8c66 0x292e5258d9e9b43 0x30826d1c52f0f89) (w 0x33d46cf4da58916 0x30743054cf58c66 0x182e67a86331496 0x1082019c0331a91)) (q (w 0xad43064c1d8796 0x8fc14b4cf58586 0x369e0ba8d949a93 0xc3a6d4c28306c1) (w 0x36ae160835f019a 0x354a6d0c0311b41 0x9041864dad84b2 0x36c62198cbe9b5f))))) (q (q (q (q (w 0x19126d9c9791841 0x1b12599c4b51666 0x18aa49ec52b127a 0x2c626dac6271892) (w 0x272c5108db780da 0x36ee1208db98146 0x152a6dec2ab05f9 0x152a6dfccd504aa)) (q (w 0xd8a6e0c32d0662 0x2ada6e1c6330706 0x2c6257bc63715ee 0x25243624dc587d6) (w 0x443bc49498732 0x1e2c003878b001a 0x371e31886568f17 0x4400680070e35))) (q (q (w 0x8dc1884dc9913e 0x99c5934dcb865e 0x4400382169b9b 0x374615b830c9b9f) (w 0x20ca6e9c14f0f45 0x171a6eac8350b76 0x346ebc54d0a9e 0x376e2f986269bb3)) (q (w 0x1bea6e9c1631ba5 0x377600988530b76 0x1e0a6efc009001e 0x1fb26f0c10501ea) (w 0x378e0068011000e 0x6b40d3805f00f1 0x5640b1879880f3 0x379e0a8879c9bcb)))) (q (q (q (w 0x1df43dd80f71051 0x1dec07b880e9bd3 0x22346f14deb9bc2 0x4400386fa9bc7) (w 0x32f26f6c89b001a 0x41417f4cbd8022 0x37c60a78bc89bdf 0x37ce18d81d7072d)) (q (w 0x22446fac5b71125 0x37e60248b669bef 0x69c0d180770a29 0x37ee29287c48a2b) (w 0x34960fc849f1a49 0x37f62a8854d0c49 0x125a568cad1124d 0x21ac3d0850d1082))) (q (q (w 0xdfc27289569bff 0x380616185de92af 0x24ea701c4690951 0x30cc25b493b83f2) (w 0x1c2420184f09867 0x13c60a7816318da 0x4a40da88cf0d09 0x114c278801d0046)) (q (w 0x2224519847508ee 0x3dc68584d50cba 0x75c0b188430fce 0x110463686ee803b) (w 0x6d423a84770046 0xe5c36488cf12f2 0x742738371184e 0x210c0ad81d71a16))))))) (q (q (q (q (q (q (w 0x21e407b81630fce 0x48c693816310ca 0x3bc4b48312803b 0x94446786bb0362) (w 0xdac63983410d92 0x48c19e81d705a6 0xf6406e812a89e3 0x19bc33086df0cfe)) (q (w 0x1a1c0d9834f00aa 0x136426b88cf0d76 0x2fa436486cd09ba 0x3cc07881d7072e) (w 0xf5c12488f881e7 0x1794175861b0682 0x135426c84d70cae 0x1b3c47387130a56))) (q (q (w 0x184418a865d0d9a 0xdc41b688770736 0x75c091831506d2 0x4ae3f18869107e) (w 0x234a30dc8cf0361 0x2194095839701e6 0x20fc43487e310ce 0x13c40918d2703ae)) (q (w 0x3ce3088315003a 0x2a2a095c6c90735 0xc5400e80f311c6 0x37ac5a6401d83ae) (w 0x16dc43840f3901e 0x1b72384c86f09e3 0xca45ba48f989ce 0xde61bc8b2096eb)))) (q (q (q (w 0x330c590c16b1289 0x381e59081c49c0b 0x382627584e70dbd 0xc4247cc4eb11f1) (w 0x34d2705c2450226 0x90c57a4e0d8b92 0x24d41208dac9c1f 0x384e15d83629c23)) (q (w 0x36a26d6cdad0ad1 0x5c44a24e1584da 0x38661f58afe9c2f 0xd424cbc169132d) (w 0x3bc1894e1b84be 0x2b4e1fb8ad29c3b 0x19a4352c6a50469 0x2eb43d04025804a))) (q (q (w 0x135426d84ef10ca 0x388656d89449c3f 0x2512711c4ef0f41 0x5dc7104e259202) (w 0x2845104e2189a2 0x38a604d89449c4f 0x30a715c16b1411 0x123c26d84eb067e)) (q (w 0x309c4fc86c9091a 0x5ec4a240c3872e 0x38b60af8660891b 0x58c717c52110c9) (w 0x38ce35d834f1c63 0x219a71ac5730c4d 0x127c3144e379366 0xbfc01081b49c73))))) (q (q (q (q (w 0x1aec1a78c6d0202 0x1b2470488cf12c2 0x258c1cb89f9091e 0x21a441f88751302) (w 0x7741b8880f0fc6 0x345e11c8d169c77 0x1a7a71ec5bb10d9 0x390614f8e3f8536)) (q (w 0x2704721c28f0ad1 0x387c7104e4590da 0x387e26d886509aa 0xdc42c78e330cbd) (w 0x2e7452d8e1e9c43 0x21943d085210886 0x388432384db09de 0x210443585e50bbe))) (q (q (w 0x16dc43883710c7a 0x38ea52dc5bb10da 0x296c1b886430b1e 0x7741cb86cb0e96) (w 0x346a70fce3706e2 0x2e7428e8b1b1aaa 0x7740ed88670ec2 0x2c4a6aac86b0396)) (q (w 0x296c3214e218b3a 0x16ec43683711c42 0x1d2c71b85b710e2 0xe5c36486cb1c3e) (w 0x16ec4368d5506e2 0x296e31e85b710e2 0x2c4c2d6829f0d3d 0x38d42fb85f517ea)))) (q (q (q (w 0x21b452d83151302 0x21ac2db85bb10e2 0x2c6a2d6c63d1082 0x37fc3c14a5794ae) (w 0x295c3d04a5b8a6a 0x16b43e04e1f8ec2 0x17ac21e45ad90de 0x31b42e785d30dde)) (q (w 0x3ec080859702c6 0xcfc6de834b069a 0xe5c36489610d76 0x219221ec2ab06e2) (w 0x2c9426d85eb9606 0x1e0c315849f10ce 0xc544c0831b1382 0x16dc4388d55087a))) (q (q (w 0xdc431e87e3107e 0x38ce2a9880f10e6 0x38ee23d84d51621 0x21bc2d68e331c79) (w 0x10fa2d6c7c11052 0x12dc25c86ef09be 0x40402a85990cde 0x236c48c834f01f6)) (q (w 0x58c46786bb129e 0x21c44368d55142e 0x1f8c41f85b70b76 0x17241b8863d101e) (w 0x387c433443f90de 0x72c0ee81db03a2 0x219226fc84110d6 0x10fe3e08635087e)))))) (q (q (q (q (q (w 0x137e0eb84df0f05 0x1f8c41f843d10dd 0x197426f880f10e6 0xa4c211443d8f82) (w 0x18ac2b48ba707e6 0x38f42db85bb1382 0x21ac437863b0a82 0xc5432e863d1082)) (q (w 0x10f418d87831302 0x10f64078829087e 0x132c53e443f8b5a 0x5244d544cb8292) (w 0x36f41a685ad81de 0x355615589610d76 0x52453e81f11285 0x1c0c6e28aaa9c3f))) (q (q (w 0x219470f834d0d86 0x265c3d04dc58a4a 0x25140f481e50f06 0x24404e80970ec2) (w 0x330c3c149978396 0x42c0b481be9c67 0x178c4e6844a9c8f 0x392e11983009c93)) (q (w 0x21ba726cb17087d 0x387c1a74e4f9c7a 0x191c5928d290b1e 0xdc443384db0a56) (w 0x1aec2db887110ca 0x1c4c365874b0d92 0x159466f4e1f8d9e 0x163c14b84b90c86)))) (q (q (q (w 0xd3c212825f0b32 0x253c3a58e1f0996 0xdc436486cb0d76 0xdc41cc80a310ca) (w 0x164c25b44cb90de 0x197426545658c8e 0x1e82265ce4f0c6a 0x7a40f287831c0a)) (q (w 0x72c0e381c5019a 0x14cc4334593932e 0xdc456884d509b6 0xa842784ad18b3e) (w 0x21bc26585930ec2 0x393432e843f1052 0xe5c6aa86c88997 0x21cc6aac37119bf))) (q (q (w 0x387e1b88dc49c0b 0x7c414d8d2d00f5 0x320c52283cd1a86 0x38d462085690992) (w 0x270443680a30542 0x16dc2dd8e4510e2 0x197470f886f0a82 0x1e0c4208d2510ce)) (q (w 0x381418a89810636 0x1ee40788730556 0x1a418d8e331289 0x8cc33982971b7a) (w 0x3341a689ad0d7e 0x71c0e280ef0292 0xaac03d81cb132e 0x393432e84cb10e6))))) (q (q (q (q (w 0x20a44078371087e 0x11441ea8a0a80f7 0x2aac25a852b07fa 0x233c05989b50e1a) (w 0x28448c89450d2a 0x58c434807d0136 0x26d4599443f89b6 0x163455a44c98e96)) (q (w 0x3ec080805707fa 0x236c48c8aab0c8e 0x1aec33a87030e92 0x136c0b1834d0d86) (w 0x282e2db886e8997 0x146c1de84f717ad 0x2f5e27d85329667 0x26b611980ef1359))) (q (q (w 0x219a620c5bb1381 0xc6c17e4e058a3e 0x137c28e88669c67 0x132c2f54e4583ba) (w 0x1ec153880f0fc6 0x132e71b882906e2 0x37ac18d8a3b1be5 0x248a2f5c80f0f06)) (q (w 0x39142654a3b8466 0x198221ec7c1087a 0x355c70f44cb8202 0x21d45928e4e9c3f) (w 0x136c70f878317d2 0x2194505887106e2 0x34c7124e1f9aae 0x147c0fc8cc31286)))) (q (q (q (w 0x5246308a7c9c6f 0x1aec17e834d01de 0xc6c1cb86c912c2 0x219c28f8e370f06) (w 0xdc4153880f1c3e 0xa843b04c619aae 0x282c43881ef1c3f 0x1ec21e8c611c6f)) (q (w 0x164c70f4e4d9052 0x318472688670a3e 0x1ec4148a0b10e2 0x34c4d54c61887a) (w 0x1ec63082d1019e 0xf5436a407b887a 0x13422e80b5003e 0x6c42958645080e))) (q (q (w 0x1d240cc81970366 0x1aec34886750e26 0x53c277834d0d86 0xb7c34f404d86ee) (w 0x101e14f8708816b 0x10f61c5838d0d3d 0x21dc21e829f13f9 0x253c5be85de93fb)) (q (w 0x21941cd81630d92 0xbc426a8505062a 0x1a7c2fd80e90cae 0x101c21e862f0536) (w 0x1ec43b88290e12 0x10bc4ae886698c3 0xa743b0884110d6 0x19642fd82870d3e)))))))) (q (q (q (q (q (q (q (w 0x14da726c62f0cae 0x31843e04e51892e 0x394e4d9820698c3 0x394a72ac0a50105) (w 0x199433d8083014a 0xd3c07d810100aa 0x233c35d8aa30366 0x1f8c41f83990d92)) (q (w 0x53c1b7862f101e 0x1ec43b87c10f42 0x662041c82918c2 0xe64365868f014e) (w 0x10b436f40a586de 0x219c05284ed09d2 0x19ec72a876112ba 0x40402a866f0cca))) (q (q (w 0x2a8c0d9834f01f6 0xe6436488cf0d76 0x1f8c4358869107e 0x20c0a7836f1082) (w 0x1e8403d8877101e 0x20e41487c118c2 0x10f414e89fd0ec1 0x21d2052c86710ee)) (q (w 0x195c2f285f3141e 0x219428280a5814a 0x1b3446788e711b6 0x18bc433839b0d92) (w 0x10f2332c31b10ee 0x2c3c432467b880e 0x233c47388db0c2e 0x21d41cd86c90d9a)))) (q (q (q (w 0x19ec32b85e50be6 0x21dc31786650a1e 0x2f22332c80f0636 0x53c1c986c9119e) (w 0x1f0433287a106de 0x37ac1c9c80f0636 0x1ec04187830f82 0x7fc29940839052)) (q (w 0x30f434f46658a1e 0x314221ec62f087a 0x165c2e7467b89ba 0x58c60d886493fb) (w 0xe6436486bb069a 0x1f0440788730556 0xfc622a83f0961f 0x173c2e987331246))) (q (q (w 0x1542cb86610466 0x3ec08085c50ad2 0x2464438886d06a2 0x16dc2dd816311b6) (w 0x18c4437854110ca 0x1f8c41f86570cb6 0xda443982ab10ee 0x1aec4b088cf06d6)) (q (w 0x92c0124455867e 0x18544918dbd0ab2 0x1f8c43488751302 0xdb440788730556) (w 0x282c4e0402586d6 0x8cc2ae886d0ad2 0x1540d9424b8a72 0x404109815f06a2))))) (q (q (q (q (w 0xbec180831901f6 0x17942e780250496 0x1aec19f88e708aa 0x1b2436688cf12c2) (w 0xdb440788730556 0x1714278402586d6 0x84e32d862710de 0x219c14f829d146d)) (q (w 0x115614d87088497 0x180422a824b0d3d 0xe6c18a89810426 0x961b48877004a) (w 0x21ac01281ff12b9 0x2c3c3e088771082 0x1ec414824b90ee 0x1aec50b44f18106))) (q (q (w 0x21cc29cc2ab069a 0x1e841b7814f101e 0x20c3e084f11052 0x1154203843c89e3) (w 0xd340a787a10496 0x21dc1cc86c90d76 0xa9c03d88290f82 0x7f469b424b89e2)) (q (w 0xb940d381ab0cb6 0x2c06980c9045a 0x34da168c2d10596 0x69c0d581fd051a) (w 0xb2400580d30192 0x195c32c85d50bae 0xdbc3d082d10c5e 0x20a4278824b06d2)))) (q (q (q (w 0x21ca125c07b10ee 0x20a415382ab0106 0x17ac3e04083901e 0x133c2f28b9e851b) (w 0x2194318851b14fe 0x1acc0a481630e5a 0x21cc0128dbd01e6 0x1f046f588770726)) (q (w 0xda440787830636 0x146c2674025851a 0x20a4125802481e7 0x1b52012c08300f6) (w 0x15c125c45107fa 0x12d429580fb0202 0x1c4c46d891915fe 0xd3436186750e06))) (q (q (w 0x21941e8886702c6 0x20fc2828b6f0a1e 0x21043f1886b10d2 0x2812146c4d50f82) (w 0xa343d08399029e 0x92a146c7c1101e 0x14ac07d810100aa 0x6cc1a88aff096a)) (q (w 0x1aec4a787130362 0x58c36486cf119e 0xd444a98afe8497 0x404330805500ae) (w 0x58c0d881b301f6 0x14ac21b849280ab 0x233c4da870d096a 0x266c43980550d2a)))))) (q (q (q (q (q (w 0x1284334821f0db6 0xc544c0831d0632 0x203c3f18869107e 0xe6c0b183d10246) (w 0x21941e888670496 0x1e842828b6f0a1e 0xa341b6836f06d6 0x1f8c4358869107e)) (q (w 0x13543e0880f1082 0x219c125839a80ab 0x2dbc287886507a2 0x21ac434883f0a0a) (w 0xc6c26a88410fc6 0x53c3a38df080af 0x1e0c02b87a106de 0x20a4041802500aa))) (q (q (w 0x1f0403d8877101e 0x1a7a012c7c11c8a 0x19642fd8287080e 0x29443340558cae) (w 0x298a02bc8770c5e 0x239c02b80838a3e 0x14944a140578d9a 0x7140858946814b)) (q (w 0x337c439424b8386 0x7bc7028592851b 0xe4e0878a2c85a3 0x101e7238cc31c0d) (w 0x7b421bcb1d10cd 0x28c203443d8f06 0x11560f88525080f 0x92203c1f1080d)))) (q (q (q (w 0x15c1cd449388aa 0x386a02bc7830636 0x28c4d582970292 0x36f417d80ef0466) (w 0x1aec02b88730556 0xc6c1cd86c912c2 0x124c414807b0f06 0x10f202bc80f004a)) (q (w 0x9402b81cb08aa 0x10f63db887280af 0x21b471a898119be 0xa94437880f0b76) (w 0xe3c11482ef05ce 0x9403d88770506 0x20a402b87a106de 0x1563178054871f))) (q (q (w 0x18c4267810b1489 0x52453e82131356 0x337c1a683151302 0x203c02a88730556) (w 0x326c36486bb06de 0xe3c3d081f70ec2 0x940fb807b10ee 0x9429280571052)) (q (w 0xe3c15087088427 0x1a7c14f8870871f 0x19642fd82871c9a 0x21cc317838f0cae) (w 0x330c12581491486 0x9403d8877101e 0xe6436486bb0426 0x20a402b87a106de))))) (q (q (q (q (w 0x10da109c0250a4a 0x9410981cb03ce 0xe3a109c0570f42 0x1e84109878303c2) (w 0x154146424b80ae 0x9403d88770496 0x1e0c0f0880f0636 0x15c3d0836f0426)) (q (w 0x15601285251052 0x15e31785f30cad 0x33449d8ca30321 0x13e40fd891f038a) (w 0x21dc420886b0a0e 0x94048805500f6 0x21bc57c8e3c8323 0xa6c14f869f0c02))) (q (q (w 0x2f440ce802e8427 0x1d84051842503e6 0x34a41098871085e 0x1b3c389852b08f6) (w 0x219c0f684d50736 0xc6c20387830a1e 0x15440784070f06 0xbe03d8877004a)) (q (w 0x26c44328a7d096d 0x28c21183eb1052 0x1354012807b10ee 0xe64364894f00aa) (w 0x1e841b7886703ce 0x10f2109c829005e 0x326c36486bb1486 0x13e40c88a7d0ec2)))) (q (q (q (w 0x1ec43b880f0426 0xbc3d0836f00aa 0x9601285251052 0x190a017c6bd1485) (w 0x21c471a85e51c42 0x5a4590405590da 0x1e0c3b08bd116b6 0x79c0f681ef0f42)) (q (w 0x56c716407b8a4a 0x3ee07d84ca8323 0x2aaa109c4db0c89 0x299429a424b929e) (w 0xe3e299828d8a1a 0x1a8429e44378f42 0x173c1f885d2887b 0x19c435087370a7a))) (q (q (w 0x17e432b43f18cd2 0x124e6f587c088ab 0x136c0b1856518dd 0x197c31a886f10ca) (w 0x1b2c3a586c9129e 0x20a41b881dd072e 0x58c26444cb90ce 0x20a471784f189b6)) (q (w 0x38c41a6455d8cba 0x1aec365855d054e 0x7741cb84cb0d92 0x132e414886706e2) (w 0x21ba2aec25f18dd 0x1d2c1a786470b1e 0x2a6436486cb0d76 0x101c3d08a7d03ce))))))) (q (q (q (q (q (q (w 0x219426d8be90f06 0x355c414837110ce 0x72c4cb8c4c8b27 0x164c43a45978f06) (w 0x1f0429284cb0f82 0x14f2265c8770996 0x185438e858b0aaa 0x1d2c47388f90c86)) (q (w 0x30c36586cd091e 0x7741cb89f9184e 0x2fa42cb89f88187 0x94414837110ce) (w 0x34a40f68c26891f 0x155643a88670f06 0x219c24784071c45 0x21cc06187c10a4a))) (q (q (w 0x21a4414886706e2 0x21cc6b58555107e 0x20a443b83710996 0x15744e540c390ea) (w 0x21b40b1843f091f 0x21bc31a85bb10ca 0x7742e488290cbe 0x21b2265c867004a)) (q (w 0x10fc43785bb091e 0x1724414886502c6 0x9443387c103ba 0x21dc3e084cb0a42) (w 0x7240c08dc4887f 0x210460f8525012e 0xa9c414837110ce 0x6060128111061e)))) (q (q (q (w 0x1e840b781f11281 0x5be26d84ef10ca 0x9421f8b3b0301 0xca43c1831510ee) (w 0x25220c0c8750186 0x10fe0ee837109b6 0x31f42a08b910e71 0x90464b830d0226)) (q (w 0x123e01288411c9e 0x219c247843f1c5d 0x10fe43a88731052 0x149403d816f1291) (w 0x20a41b8886705e6 0x21cc21f87c1004a 0xc5419487830302 0x1ee43b88750186))) (q (q (w 0x30e0b1896909e1 0x1a7a0b7c565069d 0x307a0c0c32d0662 0x16ec02a443f82d6) (w 0xe640c086cb0e96 0x20a443b83710536 0x21bc2de802500f6 0x60607788da80ab)) (q (w 0x6fa02ac0550e11 0x4440488e47087e 0x1e843c187610666 0x79c0f681ef0f82) (w 0x1ec02a81cb03ba 0x15643380251082 0x743c1832b1c7d 0x18bc32f82550a42))))) (q (q (q (q (w 0x7643a80251052 0x2c3a18c071441 0x34a407781190c32 0x1a7c16f832b0626) (w 0x15bc2b883cd0536 0x16ec4368241126a 0x74437854104aa 0x1f0443a8025062a)) (q (w 0x236c48a834c803b 0xe6436488cf0d76 0x197439c407b82c6 0x17141e6865518fa) (w 0x15045c889350ade 0x1a7c15c82e505c2 0x325c186829b053e 0x21bc2dd886d0482))) (q (q (w 0x760128841003a 0x10fe17582e70ca9 0x21b200ec01d10e1 0x94247c5bb1b76) (w 0x7602a801d10de 0x21c47208c411761 0x15400e886f004a 0xf945b7401d9416)) (q (w 0x1564cd8ddb00ae 0x1082265c25b15e5 0x38dc43344f187d6 0xc3200ec01d0aab) (w 0x38722aec2e105ce 0x25147208939056e 0x1f405180a10f82 0x2e7428e87391442)))) (q (q (q (w 0xdc400e85b710e2 0x94120882910ee 0x21bc2dd886d10de 0x95413d80b48acb) (w 0x90464b89cb0626 0x236c03e80ef1c7a 0x9441488cf1232 0xb9432d40b590de)) (q (w 0xc3469a8e110b8a 0xe641cd8369062a 0x2e4428389350482 0x1edc71e85410482) (w 0x21ac43780b50d92 0x159400e80251082 0x123c3e040b590ca 0x26c4012886f016a))) (q (q (w 0x270449a40b58aca 0x15042db85bb10da 0x2d443785650f6e 0x147400e40b5804a) (w 0x8dc69a40b5816a 0x20e2878082891f 0x387a2b2c2030a65 0x147426f87c105a2)) (q (w 0x1e0a168c0b5003a 0x1e841e181e11276 0x13d627d84f509ee 0x13de00e8ae10169) (w 0x740f481e514b5 0x33822c5c0b50396 0x1f0400e81110126 0x164e01280b509be)))))) (q (q (q (q (q (w 0x1e0c1948ad110dd 0x72c2c587610b26 0x2d441482d110e2 0x78421b42d190ca) (w 0x21044358d250f06 0x10de26f87c10396 0x1f04420886b09e9 0x10dc43a82d109be)) (q (w 0x21dc05a801d09ee 0x4ce09980b085a3 0xb4600e851d05a1 0x10de00e851d09ed) (w 0x1e0c27ac51f1275 0x1e840e881e10f82 0xb4421b850f0a0e 0x2d400e884110d6))) (q (q (w 0x245c4f388b0803b 0xb4618e8396816b 0x286a21bc31d0f35 0x1abc15944f78872) (w 0x233426d88868b17 0xe5c31f86168b27 0x16ec45b45978e76 0xe041c2841a8baf)) (q (w 0x174621c85d08bd7 0x1bec2fcc5bb0e35 0x1abe1368b948d43 0x1f449c46db8cba) (w 0x1c760ba8d928e13 0xc4a399c97d1bdd 0x44003800d042a 0xa5a39bcd7d0462)))) (q (q (q (w 0x16dc3d647478142 0x1a340b347e38f56 0x16e43d641678cce 0xa041b248698f52) (w 0x24562dd88be91f3 0x23440d9493b916e 0xe7c1d184789283 0x84405f858a928f)) (q (w 0x162e18c839a8423 0x25260828ac115d1 0x19e636481050cf1 0x2ab24b4c47b1345) (w 0x1a6c574497d8136 0x27062db88c0932f 0x392a502c979196d 0x16dc4484a378ce6))) (q (q (w 0x29f62db888294b7 0x14aa53fc54115e9 0x15cc40e4ac18906 0xf9c0234ad19032) (w 0x2bce681800c95c3 0xbc2544c1511511 0x19744d04135826a 0x2c3e2bd856c95eb)) (q (w 0x129258ec5690169 0x18a4313846707ca 0x2cee26d86f49643 0x2e565118c630ef5) (w 0x2e7e6f580f90ee9 0x373a576c23715d9 0x367a603c231001a 0x18a261ec5510a9e))))) (q (q (q (q (w 0x31363008c41866a 0x14fa628c5f31651 0x13745434c618af6 0x340c54a879096) (w 0x16a432c4c638022 0x378a66fcb6f0786 0x308a681c3870706 0xc745974d37878a)) (q (w 0x2fb61e28bec9b27 0xc3c197832b0e6d 0x2a2626e8a889b8b 0x23e265ec8a71979) (w 0x1d6a47cc65d070e 0x2cba6e7c76f063a 0x8541864e058906 0x386e003800d1c0f))) (q (q (w 0x47c16188f91495 0x23e632e8c3d06c6 0x231a525cd0f0fa9 0x220a61ec7ad06fe) (w 0x2dea687c7ad02a2 0xd9a5bdc65d0702 0x318e32e8c0718c6 0x13a627684e90dbd)) (q (w 0x2e3a6e2cd7d1b89 0x35d270ec483063a 0x8f469a4d75871a 0x15242a286129c3f) (w 0x2b9e26d8ae68a8b 0x2042710c5730c55 0x159a711c865020a 0x37ba716c3ad074e)))) (q (q (q (w 0x2b9437c4e2f92ca 0x38c65bd862895cb 0x2ef271bc26b06c9 0x5d470b4bbd8cba) (w 0x1cc04480b09c2f 0x346be8dc29c7b 0x318e08f8c629c7f 0x38de32e83851c6d)) (q (w 0x1eba722c3791c11 0xb9408f4e4b89de 0x394e03b81a49c9b 0x327272ac57f0c55) (w 0x144e1c6865d0a26 0x381a64ec11f1c35 0x2c1c30a4e078432 0x2e12583cd9f0bca))) (q (q (w 0x5c43f64b85865e 0x33d43144d9f82ea 0x148429287c299eb 0x199c34681649c37) (w 0x79c0f7875482cb 0x1a3608686e08ccf 0x395e29f82450435 0x18a272ac3371ca9)) (q (w 0x186272cc3350bee 0x1bea72dc31d0906 0x332272ec00f0026 0x1a7a72fc3850702) (w 0x10dc3d84e618702 0x106c18e8d64886f 0x2e3e2418b8e9cc7 0x1c5255dc16b1575)))))))))) (q (q (q (q (q (w 0x399600680070022 0x399e46084db1101 0x2c4a734c5f71c69 0x8cc66b4e6b8b52) (w 0x39be23d8d369cdb 0xfbe0b083ef0971 0x6ca738c27b180d 0x47c7244e73829e)) (q (w 0xb8417785dc9ceb 0x4464e45dd8cba 0x74c5514c9d8462 0x2a1e0e98a869cef) (w 0x197411685fb19ed 0xd8c57a818a9cf3 0x39f659086569cf7 0x1dd273fc1ed0f21))) (q (q (w 0x39d2740c1dd03da 0x1fa273ac0110a96 0x3a0e008800d000e 0x8f42bd8ddb1a69) (w 0x7640e987729a6b 0x1dd40f187989d0b 0x228c7324e859d0a 0x3a0e43e8e829ccb)) (q (w 0x174261bc32d186d 0x12444664e878bca 0x13bc3d84e898f2e 0x231c27787ac9d17) (w 0xedc1fc8c1c9d1b 0x1e5c2428876983b 0x3a2e74588cc9d1f 0x1eb2748c4850f19)))) (q (q (q (w 0x1c620f1c79103c6 0x243423b4e939202 0x3a5e01889f49d2b 0x12924d7c11f135d) (w 0x376c4cd8b730b02 0x1c5c5f5870c8b03 0x3a664ba88da97d7 0x18bc2c04e9b9842)) (q (w 0x392e72588ca8b03 0x231274ec5b7117d 0x3a8645f8e9f8b6e 0x35fa70fc2291c3d) (w 0x35fe0068231000e 0x20aa751cc4719ed 0x4345474ce599ca 0x2a8c46d87a2951f))) (q (q (w 0x3a9e0b887789d4b 0x8f4754c2590ad1 0xea41fb8e069d57 0x1e4424288709d5b) (w 0x3ac6698886e9d5f 0x20a2759c16b1319 0x1e8275ac77d090a 0x129275bc773090a)) (q (w 0x2145fd4eb98af2 0x130e20584c297f7 0x357a533c62f14cd 0x149404f4d5f8146) (w 0x380631b8e00813f 0x2e7a6d0c1bb1b41 0x5d471b4b9f85e6 0x2ade31b8ab69c6f))))) (w 0x352a5e6c6371799 0xd4b8a3e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(14,1523798),(18,12483739734),(23,15385102504420222361626),(25,101167351849095),(36,2842911),(38,20771215915279992755492794126762762269),(42,626472924476817976968210743453),(43,1139547611231649980),(50,122059348074635),(51,14564114486),(60,544755279439118145865691332752),(61,55617339620464475131609119),(65,139103321710749),(79,13490184327),(82,10738720922),(90,1966310),(93,156547503123621811077211596800598703620128),(97,69292378575947752997978706248991203359),(112,127558852821161),(117,73752592536779443454320793),(121,9224385467731911786650),(125,117570471175457090184601610),(141,100066162573463),(143,1026919683100868776),(149,27649310752),(153,65590129361330985631858828),(154,604180330333784201347477020825),(166,123615100178952994481725446),(174,122407096840658888262115334),(178,1338782645162543749576811622776838),(179,1825580289944514897476308764278790),(183,63145348290970494991996903881989120026),(192,10552217703737335218207),(196,878304192523108507),(198,981886983952629915),(199,64080595611984007657504902),(200,117570471193471488694116358),(212,8117414157133615882380),(234,10551929440373620023313),(241,8855139800492855271457),(263,1342130966025822218),(264,282270278373146871828672757766),(265,14020088509750865256508),(266,873790146729820294),(267,873792345753075846),(268,873796743799586950),(269,124804368777350),(271,14905419600110310195234),(272,873791246241448070),(273,873793445264703622),(274,873797843311214726),(280,107214464712872),(282,1324114368224616454),(291,1035927981128999046),(293,15237573608169932406810),(299,128106460790951),(306,1486246156249423882),(311,102266125508746),(324,544755278406032920444406988938),(326,616563056637872164558351892637),(340,11585118260682304167978),(343,11289668611578937106450),(344,11289920813158069854226),(345,11289920815357093109778),(355,1099011912359174291),(356,75566829861463123251609746),(357,1089973376620331187),(358,1089971177462849682),(359,1089973376486105234),(360,1441218405239021600),(364,14020966716625668972576),(365,517249969341432039186687935647780430217282),(381,11437499272096421175334),(414,136351858475160),(415,3383667),(441,15503450247),(444,15089999657227509891106),(455,75264044999740252650471581),(457,87971601784967),(471,32040223946946570214768650),(472,14794739153262386675778),(477,9298280542513911234761),(480,9335052420825128337562),(483,1468229558448218118),(487,1035949973643526338),(503,12765628834200420605963),(504,4125806661722910743014263376384913609589063714),(508,119860459298954),(515,999886538988003414),(521,103371422700243763445039126),(522,138554640236685),(523,26599578080260235488075790),(525,819754099772031030),(536,33853612730416107618893890),(539,1116992773615460380),(542,213862125977699),(543,1139548160517415093),(544,12470512453668838203410),(548,133055538430163),(549,119860996235410),(550,133055135768722),(551,133055538421906),(554,9335178534809304211644),(555,8855486620552499118248),(582,6899798441129537486934),(583,8929061902373466046633),(585,819742003801276439),(587,8412728726838417309849),(595,136354476007576),(597,1094478076094660755),(599,8191345260711358758966),(609,14832722075),(612,8458383848191200402402953375744026),(613,1040455771153162409),(623,122051562315807),(628,123314123386407213708361757),(632,13288718411),(634,123708548309145),(635,111830250545370408986271794),(638,68725987016733),(641,8412710713539151020189),(643,9335079445721964413122),(644,8412728729037172129949),(649,1139533315029967005),(650,41875225666782005104206695762565955729),(651,1135030266232520860),(652,1094477526070509718),(668,4243021385370123370522),(669,1008869545362612320),(670,194620672491619),(671,1884387),(672,1982691),(674,206716307021912),(677,124806650757288),(682,15033090081),(686,103916131229862),(690,1013431976714248337),(704,626472924476808986261361860760),(705,1117024664621465768),(706,1080992019110232232),(707,1117020816129196200),(708,1117024664621220008),(709,175925551767584),(712,69293514628534381390676508779802746962),(713,9298276025712023183453),(715,1020159311048953521966351319072),(717,9335178535359059763379),(721,2535581007851665260734022372622370),(722,1288114707726852118),(723,13429734148749316948012),(726,10670530583),(728,138554573168844),(729,131957301805228),(730,138554371711148),(744,13651113095329869389874),(747,136354877866091),(750,1094498969231794357),(757,6973711533059362496566),(758,13724918087124272185396),(759,2515308503280075497729613917339700),(760,1085494518286459016),(764,80273610948711),(770,76473598022154291630325941),(771,1135043461982863572),(772,1135043461982863540),(773,626472622208523625060424384684),(774,1135041812513849524),(775,1135043461982617780),(781,1860004240370647062),(805,792356585258758941641344991264),(806,9335174030106943537182),(816,14351864145614343323654),(817,122060488687755),(818,1139534415682314393),(819,85771571437601),(820,14315123789751604543522),(821,2312442300355490579888528234397714),(822,14942159955973048975366),(823,15089733908562725388294),(824,15089887040847405711394),(825,3449143),(826,3514655),(827,3547451),(828,11843201539279130345503),(829,12765583798204147130397),(830,19948530483311984024567814),(835,3449113),(836,3514649),(837,3547417),(838,55314186107630342338822174),(839,3416349),(840,3514653),(841,1622175),(844,23018799136),(845,3547423),(846,14499591248083033849922),(847,98967590600790),(848,126453636219014),(849,12550717579),(850,1751956332824813574),(852,3350827),(853,3186995),(855,1126003273486278795),(856,122056999026823),(858,26296202859679909463449614),(860,3547447),(861,3383611),(862,3416379),(864,34760011924706101771681818),(866,14020088512500852293692),(867,80273610948675),(872,3547457),(873,3187015),(874,2028448957264014187361744988487686),(875,14647165200672710262850),(876,3285347),(877,1004406083547275403),(878,14942313105852063088706),(879,15052993570294320398402),(880,711649014735487006),(883,14698463371),(884,2711851),(885,15101296729),(886,3187027),(888,1585388571379564576),(890,284755528881373903497283764246),(891,3514711),(893,1035908187906162790),(894,2842945),(895,27808651491856696322809878),(897,3514715),(900,644047734210551830),(901,1089951383434608754),(905,3514721),(906,1080944184179867760),(908,1116972981198831736),(909,80273610948714),(910,619038935314314707081465405579),(912,119861331779735),(915,136355079839911),(916,102265722724494),(917,136351858475181),(918,3416435),(921,10588822942266880737311),(923,68915671624575129729958038),(924,122059213955211),(926,36574286124867380446691360),(927,26296350451642499535708185),(930,3579060201952221806617),(931,11409866887),(933,3416445),(934,76171477306276167280058568),(936,1818819),(940,9298276038363789951189),(956,684627416971264024),(965,810742502202212376),(987,16980533470),(1004,819735405792378934),(1006,837749804301860922),(1007,9224462010781151740043),(1008,1441184320109936669),(1009,16107405340),(1010,14315123807345938333762),(1012,981864992377716826),(1014,1008886590141939808),(1015,1126021967399051459),(1017,29058629664),(1019,27808651527870649867649038),(1021,4464634531228745654297),(1023,126458535715010),(1025,1896081970556502072),(1027,1135006073687965820),(1048,837768498281513018),(1061,86441553801710807428620317),(1076,131956831649820),(1127,3383583),(1128,2629919),(1129,1445673074652561430),(1130,11437373169657520209951),(1131,19260735520),(1132,270233571908861974),(1133,10551947470165694996502),(1134,708176663915671796788658708502),(1135,14899822737),(1136,29058596896),(1137,19260702752),(1138,1126002723125698587),(1139,3449209),(1140,3088705),(1141,544999333566021664),(1142,8264979067335235330075),(1143,111063963148427),(1144,8486484160886587252763),(1145,2892063),(1146,571996609764109550677930729494),(1147,1080950781651984414),(1148,5132063715387909427436043535450266),(1149,100615380738099),(1150,74962256293719262832951494),(1151,309521584070549424160954171448),(1152,14899437707),(1153,101167351931015),(1154,8855419025868775497821),(1155,86441553801713007995387935),(1156,86441775180671684450902047),(1157,1080949679992578107),(1158,14899331143),(1159,96722109052197495193927712),(1160,122059079540881),(1161,14898749455),(1162,16643981415),(1163,16108011627),(1164,10551947470165694996494),(1165,123155906691105),(1166,8965991420966902775942),(1167,1013431972620583057),(1168,282280554095039643588122443794),(1169,1396182408629731366),(1170,1126033512673812693),(1171,175930249535544),(1172,1135043461982617785),(1173,10551974489564368805902),(1174,2629947),(1175,126457260597382),(1176,123709823869088),(1177,12876277769596593307714),(1178,127558852821175),(1179,9335178538109382574258),(1180,270233571908829198),(1181,16644882552),(1182,309521584070576447957808676896),(1183,1139513522008596634),(1184,1445673074652561422),(1185,122056529404058),(1186,80273610948694),(1187,188022327369750),(1188,26296202859679909463449626),(1189,2892097),(1190,4612231017210325499933),(1191,3383643),(1192,29319845736440270149992480),(1193,2842939),(1194,2580767),(1195,4612208486017445126173),(1196,1134987379708313724),(1197,6862904954082770862138),(1198,9335079445720152146073),(1199,76473081513328474905436314),(1200,3383607),(1201,4464634531777025081376),(1202,2629943),(1203,247718872373993494),(1204,977334451627851808),(1205,2810167),(1206,1292563883072208918),(1207,139105000005852),(1208,1139534415682822304),(1209,3449175),(1210,2810143),(1211,26599578080260235488083990),(1212,3383639),(1213,3088727),(1214,11409891467),(1215,819742004003135622),(1216,136351656362041),(1217,127005875388566),(1218,9335079443522806939842),(1219,1117015865104736310),(1220,2892119),(1221,1117015865104793657),(1222,999887088878043275),(1223,139105000005820),(1224,16779059359),(1225,1126003273486352523),(1226,619028659481759493526752960646),(1227,15975272211238770434074),(1228,1013412731167121555),(1229,1139547611231617208),(1230,16980361403),(1231,1126033512875180210),(1232,1126003273486450827),(1233,436899747295887392),(1234,8191340759860443791502),(1235,999886538786652299),(1236,999901932284985483),(1237,10671571094),(1238,50478224155869445255217178),(1239,626472924476817994559859818664),(1240,16980361435),(1241,2048225),(1242,3416411),(1243,2842967),(1244,1544785255830536218),(1245,9298280537558256320614),(1246,12765664863547799822362),(1247,1139547611231748312),(1248,16912449649),(1249,132506654916777),(1250,27506309415048039130251290),(1251,16107421726),(1252,127558852591799),(1253,127005875323022),(1254,1126033512673747122),(1255,8486484121853924925523),(1256,138548934582331),(1257,1035930179346415677),(1258,1089973374874959933),(1259,102815478431883),(1260,6125030681486037565470),(1261,138548934950973),(1262,15503745190),(1263,252219173399347214),(1264,1004406083547349131),(1265,8265123215508995563547),(1266,76171551124784806201295058),(1267,1966183),(1268,8486340030308973068315),(1269,16711983288),(1270,842274297670262931),(1271,842274297670213779),(1272,1135030266030686301),(1273,1013397337668722827),(1274,127008492339335),(1275,209460992081952),(1276,4612208486565724749856),(1277,3039543),(1278,13651113095330942828587),(1279,138554371571884),(1280,14899404935),(1281,1126002723596443802),(1282,15237406969485557424159),(1283,2213875032012842336282),(1284,8191075032088930558091),(1285,925782),(1286,13872496542212319518776),(1287,13872496542762679066649),(1288,9298275992726473170974),(1289,1013431974164168758),(1290,455616342022563348727372857480),(1291,27649343520),(1292,136346555850807),(1293,13651153631026661179442),(1294,12483649674),(1295,122057200353415),(1296,102265722617994),(1297,136349642858551),(1298,270248416054083610),(1299,75566055071195379099197599),(1300,14899822751),(1301,37782879880561336984756250),(1302,87971601760391),(1303,175929981067296),(1304,9529810983),(1305,849303340732224389175256219680),(1306,1080987066475610142),(1307,1896107256035295254),(1308,136352528539703),(1309,1396207701826396210),(1310,2213861520664204410902),(1311,1139548157295632477),(1312,8191345281055680061587),(1313,11585073225236054728730),(1314,134706416476306),(1315,127008492822670),(1316,132506990731465),(1317,9298140884736309698590),(1318,1126021967331745946),(1319,1819510327235371014),(1320,1396207697464320022),(1321,132506655146185),(1322,9335115471767989592245),(1323,564568668182714883271296229521),(1324,1026942225639629000),(1325,15033311328),(1326,131953543413904),(1327,9150670557827942875336),(1328,103916332548252),(1329,1013431976714297501),(1330,9187505493132019597506),(1331,138005018714313),(1332,8412728729038447247554),(1333,14899962043),(1334,13872496542762007986201),(1335,113643639274792352479641625),(1336,136903694680233),(1337,1597599),(1338,9150598492535645274264),(1339,9224466514380846350490),(1340,1139540462862303419),(1341,1950091627960090650),(1342,131956025942106),(1343,133056410468487),(1344,122060422086854),(1345,15101149319),(1346,136905573990569),(1347,29319808829440772280672285),(1348,29319808829410534100279318),(1349,10551929440923711389721),(1350,1094498968359362743),(1351,828762948898070675),(1352,175929980878873),(1353,1121529913046163637),(1354,1292566082363932698),(1355,138554640236748),(1356,1441220603993653277),(1357,9224358428539813773471),(1358,15101149382),(1359,1135039612819636445),(1360,1126034609567867050),(1361,10551803340134145040406),(1362,9335178535360402260172),(1363,16309272763),(1364,1139547611231781084),(1365,12765709902292852490266),(1366,11409891470),(1367,1562802403186245664),(1368,29319845736440270149648410),(1369,35063091961364546388115530),(1370,32039338462675541940060166),(1371,1099011914909311159),(1372,986376289995956366),(1373,5866771764703841624203),(1374,8191345281055680061597),(1375,1396214294534086678),(1376,12987052816778924843040),(1377,16926990841650492131721238),(1378,1544752266454679566),(1379,26599578134303431016497166),(1380,14020088509751536091179),(1381,26599578080272879938953242),(1382,1085494518957400233),(1383,100616656593031),(1384,9187527987483609186358),(1385,122060488712331),(1386,1288108110657085462),(1387,1013431976445812881),(1388,4612122915973512822813),(1389,14899822727),(1390,1121530462130856089),(1391,15369437304),(1392,1049431081818857606),(1393,123709958094937),(1394,1544764912113598486),(1395,12987485177736650776608),(1396,10551929453568162258970),(1397,1067476821644869837),(1398,12282306710),(1399,950360688727310483),(1400,1121523315976634537),(1401,74055119171099181291208843),(1402,1004406083547447435),(1403,73450582312183786861117594),(1404,1121530463808970968),(1405,1080992019110232231),(1406,9224493566766748197045),(1407,12765561280205473407007),(1408,297140974714950986839901093940),(1409,2048219),(1410,1121530461929537689),(1411,931007382993090188426148257848),(1412,5071201630995395302386007379427467),(1413,207261968826400),(1414,123709958037664),(1415,1121523314097201318),(1416,15101296856),(1417,136905372827879),(1418,101167352135815),(1419,2048159),(1420,1654943),(1421,15101264032),(1422,131956966441126),(1423,9224218816401005338781),(1424,9187577550176569983128),(1425,940929335145937252125610827802),(1426,75264524642054433703165984),(1427,1126003273486385299),(1428,9224471048769685373140),(1429,1013431975707648145),(1430,544992735422513184),(1431,8892393559566422835232),(1432,10551947455322220896270),(1433,1126032962850873549),(1434,127000640020519),(1435,981886983818403975),(1436,3394610777814605234202),(1437,309519770017737215563647942678),(1438,9298280541963484430557),(1439,2312442300053332916468613965357074),(1440,16309272795),(1441,37783396492986989851140125),(1442,1292583676697788442),(1443,1035949973710635147),(1444,157783945576480),(1445,1121528813870399654),(1446,284744042757759830836367278102),(1447,9335178535359059812509),(1448,4612231017210325475345),(1449,12618009843415447429145),(1450,15101296800),(1451,12617969311018800898073),(1452,2271899778577775247328590166507564),(1453,999886538719502471),(1454,7626953570371634206016490371997718),(1455,226507515756569),(1456,157788039020569),(1457,5132068675008003042503825859084482),(1458,114857140314784724117061689),(1459,12765709898993713274909),(1460,76473782579687914410311892),(1461,436899197540065309),(1462,13288857742),(1463,9335079443521531822237),(1464,1558357077675171922),(1465,1126033512673779925),(1466,1441218407722090521),(1467,63140865388219903370051416335550316610),(1468,1085494518957547718),(1469,9039909001651069100186),(1470,1558361475721682970),(1471,111838699131638170830815282),(1472,132506990485703),(1473,1139544311555596466),(1474,1040432130579177622),(1475,846853145309220565352855535686),(1476,2515266406971510306941989988876316),(1477,1715924790516842528),(1478,37783211944482009621430304),(1479,36573585126071830688759840),(1480,127008761258150),(1481,75566792792319196128297106),(1482,136351656902713),(1483,8523422699330777702594),(1484,101167351980170),(1485,21476384800),(1486,138554640228553),(1487,711652309847171095),(1488,1094477526137757862),(1489,8929061901822569136274),(1490,136904701657289),(1491,9187505488733100589209),(1492,623997044361412295409798979800),(1493,1441220604195176480),(1494,8966117539901095518355),(1495,175930249535520),(1496,1139547610493149365),(1497,1139547609687875765),(1498,75566792796825545340256426),(1499,842273746773524627),(1500,1121529912375042229),(1501,1121515068766740661),(1502,8228090130622240235674),(1503,1135041812513849533),(1504,1121523865061089449),(1505,4612122918174683783200),(1506,75264524642054433703157792),(1507,9335178535360200933549),(1508,10551785325185745502233),(1509,9224466514930870706330),(1510,1121529911972421813),(1511,9335178535360469106861),(1512,87421711761553),(1513,999887088878043281),(1514,126458737139914),(1515,1013431976647196829),(1516,9224462030025155895501),(1517,9224218816399394660499),(1518,1126034609567867034),(1519,5071166968674295311745459713974426),(1520,103375185313602399407587400),(1521,29319808829438021958082586),(1522,93696068076206599713513494),(1523,10551929453568162258958),(1524,544988887400284185),(1525,106695894331724349820887062),(1526,127004733939783),(1527,127008157278374),(1528,9224493566767822184658),(1529,138554640236747),(1530,76171514199763214113800386),(1531,23689887776),(1532,136354476007629),(1533,8191268687422998847627),(1534,108862389870731),(1535,1094477525197996179),(1536,131957301805227),(1537,14757656497436332810258),(1538,1666430276136091730),(1539,1026919682631098536),(1540,67103500542408131869884559),(1541,37783174879837282938126358),(1542,127008761110663),(1543,127558852329607),(1544,127558852468871),(1545,127558852591785),(1546,34760233285634986286137366),(1547,76473782579687914745856205),(1548,1121523315305160857),(1549,2072795),(1550,981895229215948935),(1551,7158165463546727645322),(1552,12618090910408166268950),(1553,12618090910408166268998),(1554,999918978607972553),(1555,37783396492985339107278880),(1556,619043469044415206315850285190),(1557,284753715345052483775252078606),(1558,122060422193353),(1559,8191178615430451511443),(1560,27808651550416138681237526),(1561,27808651491857247890653210),(1562,10551929440923711381518),(1563,1139547609419407541),(1564,9335178538107838890165),(1565,16926990841650492131713038),(1566,1135039057962598461),(1567,72846340947973834312057026),(1568,1121530462130839705),(1569,139103322202328),(1570,76473782584190963208102093),(1571,1139548161054310573),(1572,1135041812513890484),(1573,37783211944479808718897181),(1574,1139547609419391129),(1575,111611974123661),(1576,76473782584192063122391252),(1577,116009685147786),(1578,1094498968963530930),(1579,1008906379672862737),(1580,4612122917624927969312),(1581,1126003273486254219),(1582,6715331001493094449206),(1583,76171551124784806201032882),(1584,136904835883177),(1585,4624941576783459198285937898668188),(1586,1135007172124975158),(1587,4612172457768705810464),(1588,14899822731),(1589,4612208486565456117789),(1590,123615100291544634567647238),(1591,562982391833165850),(1592,68917073752784910211891357),(1593,1441184319908610073),(1594,9224223320000834125978),(1595,1126002723327918234),(1596,226503355007005),(1597,1103514961828012178),(1598,873796744135131270),(1599,13651153631026661310546),(1600,8486340043503045820550),(1601,986375739837407374),(1602,16107618358),(1603,14899789991),(1604,12214657078),(1605,122059348295819),(1606,14698496142),(1607,14698496139),(1608,119861331779730),(1609,1035927981263011974),(1610,8191106557836413485191),(1611,127005942538390),(1612,873778601589293190),(1613,175925820104721),(1614,8412544060560386654376),(1615,129757943210096),(1616,986404327542382734),(1617,100065759912075),(1618,7158160946752423837834),(1619,75566866745944070878543968),(1620,1135039612148326542),(1621,76473081513331774044299458),(1622,121510666264714),(1623,128108541304966),(1624,126458401448070),(1625,8191075032089131860107),(1626,136905372827849),(1627,12617969311018801094687),(1628,8855274911783164182555),(1629,2066283051829241782286),(1630,1089970077414260850),(1631,9224371956382669422685),(1632,986391134678106271),(1633,999887088878035079),(1634,299616249703458678613349761050),(1635,56826413423925238221193362),(1636,810742502202261534),(1637,100617260572807),(1638,623997346814237132399331188919),(1639,8191196629278802469006),(1640,1126002723126616218),(1641,136351858450599),(1642,1126002723596443818),(1643,127008760971335),(1644,626473226671194738295756398762),(1645,121510666330258),(1646,137451504246938),(1647,5132068672589708609348208655040669),(1648,1013397337601654926),(1649,837748703112208442),(1650,8265123232005697019962),(1651,6715317457704702402614),(1652,87420973473808),(1653,999886538786652295),(1654,9187577554024525258919),(1655,1139547611231781052),(1656,56826413423925238221193367),(1657,999901932754788494),(1658,623997043402050974995499638963),(1659,9335178535360401997996),(1660,121510196109458),(1661,9261310487122358526118),(1662,132503232036894),(1663,824250551633797150),(1664,123709958062113),(1665,9335061411529963667552),(1666,65289410570967669760229521),(1667,1139547610761617589),(1668,9335178535359059763357),(1669,436899747295854624),(1670,131957033476281),(1671,8855419025868774957083),(1672,15436333086),(1673,136905574195369),(1674,136904768684201),(1675,136904701657257),(1676,1139548160517439581),(1677,15101149329),(1678,75868581678507264946225286),(1679,34760011924705551143452694),(1680,9150422813659485626426),(1681,9150404799260976144438),(1682,136904298455193),(1683,123155503849561),(1684,136354475475033),(1685,716156463526002742),(1686,8080547694432385982598),(1687,1103483076057931942),(1688,1008889886528970839),(1689,8929233021562488823895),(1690,626472924033906962516938227881),(1691,12618469225971206258775),(1692,564568668182836499153134264473),(1693,1049465171913851014),(1694,999918977533722762),(1695,1044958271201542233),(1696,136904567423128),(1697,752188558744305798),(1698,75565021909394467344015494),(1699,123709756276893),(1700,100616723611783),(1701,123709823377553),(1702,123159866613912),(1703,1094475325906346131),(1704,69521425964082044058288262),(1705,9150666051479267508390),(1706,48059413533646333581647904),(1707,16309248159),(1708,14698463374),(1709,8191178615430451511449),(1710,1121523863249158325),(1711,9799065630),(1712,9187523484988258820246),(1713,564559297457987292908827525254),(1714,1116991675178483832),(1715,14698004619),(1716,1134973634403524694),(1717,1135040155125456982),(1718,8966135550450710519986),(1719,8043492070650799120522),(1720,9224385467731911721114),(1721,1094478076094898346),(1722,9335178533709792256157),(1723,626473226892803397595906343085),(1724,1135043461781430389),(1725,9150666051479267631272),(1726,8412557571359201657000),(1727,1026919682631073959),(1728,9298249016208954138736),(1729,9150566931049000927325),(1730,9150404784419448447030),(1731,619035913590084008211354206364),(1732,103367400738063698075312153),(1733,1116992773347287094),(1734,126458938466506),(1735,14899822763),(1736,14899560583),(1737,8892393559566422827040),(1738,6899906541816393212058),(1739,6936818042713054355603),(1740,896317493198766215),(1741,1094477526137757831),(1742,68915671629080378624761991),(1743,8264983604474263158880),(1744,698140965169389598),(1745,8191345279402922213406),(1746,103367622207080622914215958),(1747,6899906541816393212043),(1748,1126002723126616234),(1749,6936818046012461760659),(1750,1117024664487215270),(1751,127005942538418),(1752,9224371956378910826579),(1753,15237528568874922598422),(1754,9298280542513306992820),(1755,11476918411),(1756,1040433780786249887),(1757,127006076756127),(1758,11437499272096421175318),(1759,9224394456786942656682),(1760,1121521114201645228),(1761,1139513522210095258),(1762,68915671624570731414888598),(1763,1139544860909068476),(1764,98967590600810),(1765,100616656593046),(1766,1126003273486409875),(1767,1116992772810154000),(1768,828762948898177171),(1769,981870484633411611),(1770,15436562490),(1771,1974501),(1772,1085466477786890379),(1773,1139547611231748280),(1774,126456924553350),(1775,1884355),(1776,83566574952471),(1777,1008905284121591904),(1778,711654509138894875),(1779,6862891406993494630427),(1780,837756402310529047),(1781,100065758928919),(1782,1035926881885814886),(1783,11437373169657520111647),(1784,10551803352778528759833),(1785,1441184869798633497),(1786,131956428595296),(1787,16107962464),(1788,10588994098295986184221),(1789,123160268374046),(1790,16711983320),(1791,8302030247994227081244),(1792,1099011913835569335),(1793,1117027412326547608),(1794,72846488039973085749116960),(1795,7158165463545855164550),(1796,123315045737123898500644930),(1797,1040432681274515591),(1798,6863017558368784269427),(1799,15503999111),(1800,1117024664487215287),(1801,9224218816401206624403),(1802,1126002723126616203),(1803,842259452384034902),(1804,12766061180315008196639),(1805,14966013982),(1806,36573585126071830688751648),(1807,8929264565456276480169),(1808,1121528813870317752),(1809,981884780364947479),(1810,999884339226394710),(1811,102265722585223),(1812,80273946493014),(1813,8191075032089131884683),(1814,15571148995),(1815,11843201539279130247199),(1816,616561545148398606616316059802),(1817,1396146124410265622),(1818,1121530463808970936),(1819,1004405532851937419),(1820,1121530462734844057),(1821,15100256345),(1822,720662261773983880),(1823,626466575550026989830371754123),(1824,16174710870),(1825,127558852821163),(1826,2535548817784198423396314847182882),(1827,5903674262249740066958),(1828,9224466535823671967890),(1829,9298248970028995846237),(1830,1103507265045233832),(1831,1884246),(1832,68917073743771113484451993),(1833,66498483964537087903039633),(1834,1121528812863299737),(1835,1022417731935420554),(1836,1121529912375025817),(1837,13872496536165609562167),(1838,126456924520550),(1839,6973711525362110013470),(1840,6973711527561804357718),(1841,9150404814659709632569),(1842,1080962878159519856),(1843,1135026959979126877),(1844,9187573055923462537397),(1845,1139547611097522381),(1846,127008760193063),(1847,12618550336945597931607),(1848,125356406562984),(1849,10551803340134145040398),(1850,75566829870474720150126760),(1851,10551974491763392094230),(1852,9335147007962846298293),(1853,5071154588063832872629420101435538),(1854,626473226929705883596731383960),(1855,1080947480969617441),(1856,86871619936289),(1857,981883686357368922),(1858,711654513232846881),(1859,13651694059681800183858),(1860,9298275989428407902297),(1861,9298275991627162722397),(1862,9298239962829606887517),(1863,1134990677303369817),(1864,8486186877131357364311),(1865,9150584944899163996280),(1866,12618572823605841420310),(1867,127008492413063),(1868,12654876294568583880726),(1869,284753715345052498618726211606),(1870,16643981425),(1871,136355548954731),(1872,16644964472),(1873,1139548161054736572),(1874,86446239585456102966550550),(1875,56523075042764573104979992),(1876,127008760996006),(1877,127008761110697),(1878,8080588236176491692166),(1879,1080947480969617497),(1880,123155503726681),(1881,999887088878067851),(1882,837753100084912186),(1883,702645111263797276),(1884,75264229494203688565768344)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bca723c1f11c8d 0x7cc7154af38aa2 0xed61da87fe83e7 0x2bda3ffc32d1ac1) (w 0x18dc6664af7856a 0x35861168d76999b 0x295a2a3c54716b1 0xcc469a4a5783fa)) (q (w 0x2f7e5268bde96b3 0xa32026c1d30099 0x14946a8428d8a3a 0x35460668da09a6b) (w 0x2d6248fc51f123d 0x74c5444b598452 0x2b660f38ad89513 0x85a6bbc42f0029))) (q (q (w 0x20fa6d0c117022a 0x38ae1cf88591846 0x3aee43f85b91105 0x1c125f1c15917c5) (w 0x16e44474a7b94f6 0x26d439685909d7b 0x3afe07b8aa28b23 0x12a2760c3ab0bb5)) (q (w 0x28b2586c535161a 0x34844144a2d822e 0x1f3c0e687ac9a43 0x14d46128b0c9d87) (w 0x251c41f4c2594ea 0x21bc245878e9d8b 0x1ea40ac887e9d8f 0x3b2e2dc88b69d93)))) (q (q (q (w 0xb0410c4ecd918a 0x3af675e88929d9f 0x20a641484831059 0x462601c0011805) (w 0x3afc3d64ed1819e 0x22e275fc7910f9e 0x1f32769c8c10b76 0x16ec45a4cff99fe)) (q (w 0x26c38c48b5917a 0x21c475f88369dab 0x226424188769d7f 0x3b6626d852a9daf) (w 0x3b6e3d485bb0f55 0x3b7643f85bb1101 0x1e92761cec30f21 0x8a42474edf839a))) (q (q (w 0x3b8604d8c7c891f 0xddc771c14f0699 0x35942418de29dcb 0x120c4494ee78d3e) (w 0x20ea774c8c510e2 0x13744434eeb9052 0x37946e987c29ddb 0x4c0668d449ddf)) (q (w 0x3bce1878ef18232 0x200a77ac267180d 0x33a22abc6970aae 0x7b43bc480383de) (w 0x3bde0f6877c99d3 0x18dc29f8af718bd 0x136c5f44af78586 0x44440181c69df3))))) (q (q (q (q (w 0x21442d14efb8396 0x2e2c10945a38fea 0x35c5d1421389b6 0x16ec45d4b8b8626) (w 0x5dc5ef4efd9166 0x392432784d097bf 0xd9c29f806d156e 0xe1c71f464f86c6)) (q (w 0x1bd277fc63306ca 0x29cc64c4f0189ba 0x193e161864e9e07 0x38fa782c0930391) (w 0x193a135ceff04d6 0x85a327c00b0c66 0x38fe1b283630582 0x268a346c1110d19))) (q (q (w 0x1a340e14eff93a6 0x72783c7790dc2 0x4443b94f098906 0x7f40d14f0b82d6) (w 0x243648689c49e1b 0x2cb24e2c42307d6 0x7743cc45c38b86 0x14142674b2d83ce)) (q (w 0x3c460ee87ca9e1f 0x38fa783c1ed1e0d 0x1b82789c6330712 0x2cb40b88f1583ba) (w 0x33a677d8ce89e2f 0x2c277dc1151355 0x23843a14f198086 0x29de31b8a769e37)))) (q (q (q (w 0x111e162844718a9 0x1c62327c64f15ed 0x1e0a57bc17b02fe 0x25e41e284771522) (w 0x1c5c38684250da2 0x3bc0888d290a56 0x315629380990392 0x3b7478ec4dd1db5)) (q (w 0x7c46ad4c5598aa 0x376614d8dd89ab7 0x9b404b8da7155a 0x315668880b518aa) (w 0x13740a88cc51c9d 0x331632788b51db6 0x12cc1e283eb1915 0x1c344bc894f1846))) (q (q (w 0x1aba645c4390a56 0x136c76986330712 0x22d472784831916 0x3b7462a8cc50c9e) (w 0x3156103813e8c9f 0x37b2032c06d00c9 0x120c4394cc58536 0x17342ad88b09b4f)) (q (w 0x25e419f85911846 0x10e4295870d0e1e 0x3b4c45a84db0bce 0x120c727455b9c9e) (w 0x22adc55b1163 0xc5434189ed0f6a 0xda45ba83970212 0x9c35080131c7e)))))) (q (q (q (q (q (w 0x308c0ab815102a6 0x1b444bc8ab11c56 0x1c5c38686f50872 0x14ac72788b51db6) (w 0x156c3198f1d05e6 0x377478940018c9e 0x22c4327855b0002 0x1e3a000cedd154e)) (q (w 0x1e32013c7cd1ab6 0x9c2dd87cb1ab6 0x1b4434d88db1522 0x9e2418c210df2) (w 0x58c04d8ab51219 0x1fd43e6810301fa 0x2712025c04b0b76 0x12c3e581630136))) (q (q (w 0x3b6c01380ef134e 0x322c21c84dd09b2 0x742418dd5116a 0x12e193839a804f) (w 0x9a084cb6111b5 0x316476940278002 0x16ec3c741538906 0x37540a9801c82af)) (q (w 0x9c0a9c0010f6e 0xefc2068a5e804f 0xefe540841f076e 0x1a5c4b98c23078a) (w 0x58c4e2807d1232 0x16ec77d87cd0c9f 0x1a846ea8483016a 0x400e8439004e)))) (q (q (q (w 0x3bec32787ca8d07 0x22d435084390d06 0x120c05a80271baa 0x123a000c001003a) (w 0xa6c65e402784aa 0x60a980008c9f 0xb3c17282e10cb5 0x60008edc82a7)) (q (w 0x3292167cc5b1c7d 0xfdc58446838372 0xc2a486c6390016 0x309c1b38315051e) (w 0x1a8445a82c101a2 0x29341678369099e 0x22d25bac0010c72 0x2dd426a8b8d0bce))) (q (q (w 0x18e452682cf06d2 0x44868ed30002 0x22d449e8ed2859f 0x26c445882ce921b) (w 0x35c57742cf8002 0x24f46348e06927b 0x3722577c4cd0756 0x3ab45478b758536)) (q (w 0x4262dc5bb0f1e 0x1e347568a8f0536 0x123c5778c5b1136 0x309c26a83150652) (w 0x375445a8371121a 0x3b4c05a8001059e 0x166a167c2cf1e12 0x26c4167459b85ca))))) (q (q (q (q (w 0x60008b410002 0x3b6a167c55b1db9 0x61c350455b929a 0x13f476d490d830a) (w 0x312a577c1771da6 0x375476d85e713a2 0x1a840b988b51da6 0x2434784890d15de)) (q (w 0x2674167c001059e 0x2bbe18a830a921b 0x3b746ea8b6b1db5 0x5ac3504c4b921a) (w 0x64a625c0011896 0x24340008c4b1202 0x312c2418e249897 0x2bbc1cd4c4b8002))) (q (q (w 0x11cc37c82930da2 0x10e44e283bf078a 0x52400e8edd116a 0x34c066890d1e12) (w 0x243605a80011896 0xb3a03cc20900f1 0x1a82167c90d1362 0x1d64494490d9202)) (q (w 0x3542f0830f0aa2 0x1edc48680d3019a 0x14fc1678001016a 0x34c06a85e28003) (w 0x7bc0f68752859f 0x72c0888a090eb3 0x6bc61781c31e0e 0x7b478541118396)))) (q (q (q (w 0x72c03181c703ce 0x2cb40ba8f16921b 0x2bbe3188f0e9413 0x3442625c45f0785) (w 0x40888c5b83ba 0x71c04886668223 0x243467480cd02d2 0xa8448d490d8396)) (q (w 0x149c088890d18d3 0x24ec000c0b50002 0xe5c47d834c8223 0x299247dc6cf0d86) (w 0x8fc713490d87e6 0xa5c12a8ef49917 0x356e3188c1699d3 0xd9a6eec0a31e05))) (q (q (w 0xae46b64e2584da 0x2c0c38b089adb 0x198e04c86629613 0x1d363a6854d17e5) (w 0x387a486c3a91219 0x27dc32144cb8996 0x2c261fb8b0893ef 0x168a249cb9f0925)) (q (w 0x7a43c8459f8b3e 0xc1fc45a38ed6 0x8541108d529c3f 0x3ab62458b2e9c7f) (w 0x8bc115833913d5 0x2fd66eb8bf48457 0x3bd60bd817f0e29 0xb22781c26d1925))))))) (q (q (q (q (q (q (w 0xb261d683ab0026 0x3b24f9c17f13e5 0x3b609f814505d2 0x1d5253eca7d1101) (w 0x12d23aac1db03a2 0x236c0248f0782c6 0x3c3e0ee88909e17 0x1f3278bc1ef0ed1)) (q (w 0x1b445d74f1d9e1e 0x1f0c0e887a29e3f 0x3c8e0eb87729e43 0x3c960ac83771865) (w 0x234a793c1ed0f1d 0x2242794cdf301ea 0x17dc57c4f179e2e 0x1e1c0f487649e57))) (q (q (w 0x15fc5e047598eb2 0x30e35e80c29e5b 0x2242791c1d11e45 0x7443e24f279e4e) (w 0x6c2596cb2d0f4a 0x2d24551496d92da 0x2e541cd4b4986de 0x20d42db88369e5f)) (q (w 0x1dd40f087989e63 0x5445e44f339e46 0xaf4133811e9e6b 0x30a63578c289e6f) (w 0x3cde1b28f3706c5 0x85a79ccdd71679 0x35cc5e5806902e2 0x3cf60b8821a9e77)))) (q (q (q (w 0x2c3a79fc6af1852 0x85c1b04b0f8472 0x1abc614891d02e2 0x3cf60ba8f3c9853) (w 0x85a71bce370019 0x7ec29a4f4184da 0x1e640f287569e87 0x1eb40f388929e8b)) (q (w 0x225c0ee87d29e8f 0x204c0ee87b89e93 0x26be2a589ae9e97 0x3d365e580691ae5) (w 0x3d127a7c721061d 0xa9c50347558eaa 0x90464b8313062a 0x35f466a830e940f))) (q (q (w 0xa5a7a2c65d0e6e 0xb0418482190062 0x35260188d489ea3 0x3b024f0c28313c1) (w 0x16a41e18ec1875a 0x18bc4b78aa90be6 0x37ac24987b89ea7 0x2f546eb890c8927)) (q (w 0x3d3c2f04f558a36 0x3c962728f248bc3 0x32b26ccc03b1b31 0x3d3e68e83cf0006) (w 0x11e2619c1591865 0x624526497592ea 0x2936534852e8313 0x379e0d888db1bcd))))) (q (q (q (q (w 0x33627abca570f5d 0x1cc0d24cd98c66 0x3d661758338834b 0x3d6e48c88d11755) (w 0x18a27aec3250ce1 0x3d0a7afc32d1a5e 0x15042b74f618a3e 0x9161228a7e9ec7)) (q (w 0x25060a789411935 0x108c4fa83f70e15 0xb046cb4a7f8a42 0xcb46978e349b2f) (w 0xc00581189a5f 0x114c06086d49ecb 0x3d9e53f88848183 0x116e22d80b70da9))) (q (q (w 0x2c4a36ac5ff15f1 0x14844424f69850e 0x49c05b81b09ed7 0x5a438540b781e2) (w 0x2aec5ad80f18386 0x239c2b88e5a9577 0x7bc55d876c9cb7 0x7b43c981e70f5e)) (q (w 0x2aee0e581dd0fa2 0x42c08781f30e15 0x1e4c3d7876d1576 0x7b40f381ef0fa2) (w 0x42c38541f383ba 0x14cc44a4abb821e 0x22f27b6c1cb03e6 0x34e42994f6f8b6e)))) (q (q (q (w 0x76c27a87d09a73 0x229c0f287af0a12 0x1db40f9889510b6 0x17c0998b1a9ee3) (w 0x24c0e281c71576 0x3dc40f988950396 0x1f440e88f568267 0x225442d88a70266)) (q (w 0x4ce7b68f7103e6 0x14247a183df1221 0x7cc44a885b114e 0x7a43b681d70fa2) (w 0x4cc3c981e10f5e 0x22540eb87d11a96 0x1e4c0f4876d03e6 0xcac65e41338266))) (q (q (w 0x24461018e5083e7 0x12ca56acad50845 0xbac6744d4b89b6 0x3d5e2198e009e87) (w 0x3db63a3809b0431 0x3dc616080cd06cd 0xc3c11f82c10429 0xe146cb4f738622)) (q (w 0x179c4bd8a6c9b2f 0x2ab40064da59b4a 0x12ca7bac26d19ba 0x11da7bbc6f3136a) (w 0x17947ab4f799312 0x3dee120856e9eaf 0xc3a7beccf30391 0x25d40db4f7f8656)))))) (q (q (q (q (q (w 0xc047368478836f 0x329a736c67312e6 0x329e32e84330872 0x25227c0c5bb111d) (w 0x25227c1c2ab029e 0x1bdc6114f858556 0x3e2621c84b89f0f 0x1974300843f0c51)) (q (w 0x3e2e32687d2887f 0x3e3600e8bb30d3d 0x358a024c0490971 0x363a6b1c00d000e) (w 0x9ba7c7c06507f2 0x32ac5404f9180ca 0xcd46034cab8ea2 0x3d3c32d4f93866e))) (q (q (w 0x15cc2e2861f0caa 0x13ca7a7c7510afa 0x2f52499c4891266 0x387e5408cb11c3e) (w 0xd3a7cac5731c59 0x305a13cc27904ee 0x18bc6284c178a16 0x3e5e155830098a3)) (q (w 0x15fc4df854115e1 0x58c024891895e3 0x16a45d2818e9f33 0x152c008800d000e) (w 0x15443008f691626 0x1b542b98e2d15e2 0x1c35046d595f2 0x18047cdc011001a)))) (q (q (q (w 0x18ac31285ab04aa 0x3e6a7cecdd70b8e 0xa6c7ce857f1bae 0x26164c28dc69f37) (w 0x180431482e71e9e 0x375c7ce857d1f36 0x371c2e2843e9b8f 0x377c36a8f9d1f36)) (q (w 0x1f843d2443f8daa 0x379c41546d5905a 0x278c7944dc79d4a 0x2242752c8130f0e) (w 0x75c4b34f4f8b76 0x75c7944f9b81ea 0x160e12c85829e53 0x25225abc48b16ad))) (q (q (w 0x1ba41074f9d854e 0x1741ff826584ca 0xd3478384b904e6 0x1cbc33b870306a2) (w 0x9ce0b185d30e62 0x2a2a374c4e50991 0xe5c4728f9f83ae 0x75c32e86d10d36)) (q (w 0x334632e8cd091cb 0x197417782e10bbd 0x2f2e31b8bca9f43 0x13bc23d8b1110cd) (w 0x31ae635896309aa 0x3e8e4a28e171c25 0x26645ad89f31289 0x1e0c43387c10a3e))))) (q (q (q (q (w 0x740f081e703a2 0x26645e887a09333 0x2d6e2868e5293e7 0x27cc3e0851d09bd) (w 0x23604680b089bf 0x21ac420891100ee 0x75c3c180410396 0x137c70b816d0f82)) (q (w 0x244600e89990f42 0x67409f80310161 0x1040e589111bfe 0x5b43e081d70f06) (w 0x26643d084df1c2e 0x66c046419d803a 0x75c3c18041033a 0x137c70b816d0f82))) (q (q (w 0x26643d0801d0396 0x35141c08f74811b 0x6fc723810f128a 0x5b420380910cba) (w 0x7b40ee87830f82 0x26643d0808d10ce 0x72c4358841003a 0x1f0428f8d38811b)) (q (w 0x7940ed87830f42 0x2343b0855503d2 0x23643588410396 0x6ca0cec8d30735) (w 0xe1473041bf91c6 0x137e78c83c2880f 0x32422aac2e71ab9 0x3d643154911898a)))) (q (q (q (w 0x131422549998c4a 0xd8c2f189cd01aa 0x131631b82bd0bba 0x25722eec2391d51) (w 0xfcc5cb45e383f2 0x2b5a4f9c423084a 0x15942838ad7893a 0x35760a48a02972f)) (q (w 0x1d1a5ecc52117b1 0x180467b4dff8486 0x391e2e2856899ef 0xe0c3198b27051e) (w 0xa9c4d04e539c82 0x8cc1218923128a 0xa5c3a38e289343 0x39862e2856a9c53))) (q (q (w 0x38a41368945079a 0x39041c18e531342 0xe0c58349a18c66 0x268436688e71c82) (w 0xc741cd86c912c2 0x945058871011a 0x18b24d0ce4f101e 0x119c252462d974e)) (q (w 0x2be419a852d07be 0x3e3434f86010c4e 0x15cc14d865f0ace 0x268443a8e4f1a2e) (w 0x282c43880250c66 0x1f040bf848c9343 0xb7c1478f9b06be 0xcd43c182330aaa)))))))) (q (q (q (q (q (q (q (w 0x159c01d86271c82 0x123643a85730ad2 0xd82583c2eb1c81 0xa3c14984230cba) (w 0x312417782e517e6 0x942468b071c42 0x15cc2b489a1101e 0x1236505887110ea)) (q (w 0x2c1e20386af1f45 0x2c1c3d0837f18d5 0xa7c4c08dff160f 0x282c438808d1c82) (w 0x312643b8611004a 0xd7c67d82a71475 0x37fc30a8e170ae2 0x1b34203896111ce))) (q (q (w 0x2d441cd87a10d92 0xa8414f87611302 0x2104624863910ca 0x282c438880f011a) (w 0x1d8643b8611004a 0x33ec2b583cd160d 0x1b3447386150ae2 0xa7c14789810736)) (q (w 0x23442080251c82 0x203e3088a0b10e2 0x34e251dc4db0e79 0x203c3b04b0783fe) (w 0x21dc439848d1ad6 0x12362a08e4f1342 0x1d862e3857111d5 0x341c20885c50c59)))) (q (q (q (w 0x15aa316cbb30c02 0x24c5b6456b990e 0x3cdc67c85de901f 0xb1c31b8229057a) (w 0x21ac32b8e4111d7 0x17ec72049a18c6e 0x21c4012848d1342 0x4040a649a19416)) (q (w 0x39025a8c1b3036a 0x21c401289a10706 0x35422549a19416 0x1ab225fc461097e) (w 0x15dc72746ad8db2 0x12da36cca0b10e2 0x5445b6c6470b1a 0x149443289f10f82))) (q (q (w 0x1d2c32f89b31606 0x21dc36486cb129e 0x31ae1cc8c498f42 0x18dc04686d9080e) (w 0x941b489a1091a 0x14fc549440790de 0x9424685731c82 0x12d236cca0b10e2)) (q (w 0x1484433886509b6 0x177c219865f1366 0x1d8436485e5129e 0xaf40a489810736) (w 0x1b6443a8e411e6e 0x23420382590b8a 0x21dc246863710d6 0x9450588711342))))) (q (q (q (q (w 0x1e841bf8c48880f 0x26041cd83cd1e7e 0x9431b808d1082 0x268443b848d10de) (w 0x2f3416389108db3 0x15b436c8f2b0bee 0x21ac79b8361051e 0x131415e829f080e)) (q (w 0x197c50588711c82 0x101e012848d0c6e 0x101c1b4838118d5 0x123431b808d10de) (w 0x21c472080251342 0x107a012ce4f1416 0x120436f44078816 0x16ec40c448d88fa))) (q (q (w 0x10b43f246d99036 0xf7c52c486b8856 0x260621184251223 0x109429989110a69) (w 0x4e402249118846 0x109412880a90056 0x14d431583e90ada 0x147424d85790792)) (q (w 0x1160ee88928057 0x2d2054c65d14ad 0x5d438a41398482 0xa0c73243e982e2) (w 0x1a8a4d0c2e704aa 0x325c05a46a38272 0x228c0508ce89417 0x1a8c1608715056a)))) (q (q (q (w 0x3992351c1391416 0x2d2505c32b065e 0x1a8e3518c499306 0x45c38a8ef51c49) (w 0x3992635c6a3022a 0x2fb405a4c8784aa 0x25e447384770c32 0x122c1cd86c90d9a)) (q (w 0x75c46280ef10e2 0xa925f6c7910f9e 0x33e61368297010e 0xc5442b8ca517d9) (w 0x2fb269cc6a3060e 0x34e40188715022a 0x1a8c183831519f2 0x45664382291416))) (q (q (w 0x45419683311cc9 0x234e4698396822b 0x6ec1f480631add 0x33a44d08d4906be) (w 0xc1418388a30c72 0x454133822d0d46 0x6ec4d083608377 0x1a8c182811504ce)) (q (w 0x35240318714822b 0x23620ddc6a3052e 0x5243e7836903a2 0x6ec11f83e90f5a) (w 0x3dc40778c6b06ce 0x76c49c41bb8d46 0x21c04b876b0f9e 0xc2414b8f5100fa)))))) (q (q (q (q (q (w 0x3bc42b83690376 0x18c7a840878d46 0xd940ddc309052e 0x1a8c42b808706c2) (w 0x26c4e580b4810f 0x352408a8dab0e2a 0x4e418648d98d46 0x21c46c83571343)) (q (w 0x14fc5464087822a 0x9b45d0824118a6 0x35f475580b491b3 0x150413388a3061a) (w 0x21c351811511b2 0x260458d40878272 0x4e628e8095022b 0x1a8e61184391eed))) (q (q (w 0x4e628e81390a65 0x308c23b8e230f85 0x236618e883a9147 0x243a4c0c1510f55) (w 0x2f9a487c82b1e42 0x282e40f87d10266 0x2fb64418163106d 0xd2a635cf811121)) (q (w 0x2b2635e874b1592 0x3b92643cdf91e69 0xaac6f88cf992aa 0x35ae4b58dbc9a73) (w 0x37e607c8df188ee 0x34ea712c5251201 0x14941968b990006 0x32bc3494b998146)))) (q (q (q (w 0x95c7be826e995f 0x149405186931402 0x1a4a657cdb7195e 0x2e64657829704ae) (w 0x2e6611680a30ae6 0x11dc23c84510881 0x32be4ba81b088a3 0x1e4c4648ba71c41)) (q (w 0x229c18a831b063a 0x4144394db790b6 0x390673588c89c53 0x2f6a729c14f0f5d) (w 0x7f46824bdb819a 0x32ee18d8cba9a0b 0x2d4a58fc389163d 0x25d45f34ea992f2))) (q (q (w 0xf9467a4f19820a 0xb0c6da85850772 0xa6c08f43e5856a 0x33d615a8585853e) (w 0xc242fc89dd1cb9 0x2d22fcc2c10432 0x39c47558e5d853e 0xad41618d490a82)) (q (w 0x17e618289eb0bf2 0x3a043c381d70f89 0x14ee29d888e9e6b 0xef479fc3f90841) (w 0x219c60a88789ea3 0x27ac67a4c15912a 0x148c5134f59860a 0x225429d8c14944f))))) (q (q (q (q (w 0x305604c89d68a77 0xf927bbceaf1125 0x36d404d89cb04b2 0x3d6418282b50586) (w 0xe627acc5f904da 0x292c3e24f7d987a 0xc244c985f89f03 0x25f413549938c66)) (q (w 0x264c1a9835513d6 0x9ae7ac83050bf2 0x272c14b830307c9 0xd56136809b12fa) (w 0xa6c18189eb1ac5 0x9b404d829f052e 0xc0e1aa800f056a 0xd564f583331a81))) (q (q (w 0x24942ed84bb1651 0x1bd444143e58cba 0x17e60d887d28977 0x386c4328c350f09) (w 0x136c78549258a42 0x14741c749938872 0x9445018c0693d7 0x27ae10089ea986b)) (q (w 0x2ee26a0c32d1cd1 0xcb415c85f70bc2 0x39a67ca88568bc3 0x12147acc0f908ed) (w 0x250c06681c69f1b 0x85a4a1c0a30a4a 0x272c122898301a6 0x3e8e4d580a314e6)))) (q (q (q (w 0x109a7d2c28306bd 0x3a8a213c3a70752 0x2a8a7d3c62f0be6 0xedc1fc4cf999f2) (w 0x115e57d84571f53 0x25c42998c2d0a0d 0xc424b8cdd71636 0x9f45ed4c2d84d6)) (q (w 0x152c4cf4f719ee2 0x29dc13e8c35133f 0xb9c12882c30c6e 0x86c1d58a8c986b) (w 0x35cc5ed8fab842e 0x30d45e54d738c6e 0x30d6161830f0626 0x33625ecc50117b1))) (q (q (w 0x30042d98cd9845a 0x3eb61c38cbc9803 0x722616cc2d0619 0x3ebe0c1809d022e) (w 0x8ee11d83311859 0x28124cfc99f180d 0x44c3464a058866 0x2b4e2908ad28d1b)) (q (w 0x289a7a6c6371e99 0x18cc58f4a278c72 0x2a6e31c8a9a963f 0x356a547c32b151d) (w 0x14944d345018a02 0x198e29086629ab7 0x35ca5adc20116b5 0x18c45ec4d739e9a))))))) (q (q (q (q (q (q (w 0x33ae2928cea97b3 0x30a2584c5211611 0x18dc79d4c298c6e 0x3cde31b8f369e77) (w 0x32ea09cc2030271 0x14744b8420383ae 0x2a7e6eb8a9e92e3 0xf3a52fcdd714bd)) (q (w 0x2d1e5a383cf8ea2 0x358a65dcec31d7d 0x7444a04d638462 0x6ee1ad81ba9283) (w 0x34d21adcc010b61 0xe8c06045b18146 0x30060bf8f748183 0x24e04985250845))) (q (q (w 0x269ac0391961 0x18e458440018c22 0x300604b8c009613 0x14ca316c3350c59) (w 0x28cc23a4ebf83f2 0x3dd6241873c9e9b 0x3ec61c383830a95 0x1f127d9c31d0f71)) (q (w 0x3ec432b4b8f971e 0x14c01082109f6b 0x3ee60ac87a49f6f 0x1f4a7ddc0f70f09) (w 0x20b27dec7c309ee 0x3b7c3c34ef79dee 0x166c08f4e859d0a 0x1e5c50788229dbf)))) (q (q (q (w 0x6b27dfc899119a 0x17e0c9818d00be 0x194a0c6c3891851 0x9a414b4193978e) (w 0x1143e741ad9442 0x2f1e7d987d2808b 0x231246cc8d91011 0x39ea7e0c81d063a)) (q (w 0x11a43074e7b8cba 0x15c1458aa89f87 0x2aa618e8baa8517 0x28527e2c3711e51) (w 0x5245be4a15840e 0xb9c1638e7a96fb 0x20f27e3c2bd05d6 0x3f264e8879d06fe))) (q (q (w 0x69a684c5fb1a11 0x2d7c3cb405f80be 0x3db67b682969f97 0x6da633c37118cd) (w 0x2a741e2842300fa 0x2f7e1fb8bde9f9b 0x3f3e180896b08f1 0xcac54789031c0d)) (q (w 0x26ac09880a49fa3 0x206408287ca9fa7 0x3f5e11982969fab 0x1d9261fc467187d) (w 0x199e33387a503ca 0x3f6606a80d3126d 0x166c7608c4b0bbd 0x27340c74c4b8bf6))))) (q (q (q (q (w 0x1c2a580110462 0x63e625800d023e 0x8c614c829d1991 0x29624e6c2a1138d) (w 0x346c58d856515ae 0x90c14b4c4b8a3a 0x5be1bb816e9fb7 0x31c426a87991bca)) (q (w 0x19743df87c90a5e 0x29367aa8a4c9fbb 0x2a7a7eecfdd0f75 0x2a627efc5c70c92) (w 0x33227f0c7991e66 0x15cc7b48c3f1782 0x1efc3e489c71a82 0x15cc61f8ba89fc7))) (q (q (w 0x141c7f189c71753 0xaba7f1c7c90f7e 0x2fc2ca853d0d5a 0x2d0c25a84b30b9a) (w 0x1f4c3e184391f7a 0xbcc2a983230f82 0x1b143a4833f129e 0x1b441ca837f0fa6)) (q (w 0xdfc50886c50e9e 0x2fe3e987d50f32 0xabe6d782b919f9 0x2fc3e889c7062a) (w 0x29a428385091fc6 0x14f626a87c90f7e 0x271c157832b19f9 0x14247f180bf0fa2)))) (q (q (q (w 0x1f243df8a690a0e 0x30cc3dd42af89aa 0x16342c7851d154e 0x3f84365874b0c8e) (w 0x1f443e6853d055e 0x13541bf8fe3017e 0x141c3ea8a690f86 0x1f243df85090f32)) (q (w 0x253c3a58fdc817f 0x18dc23d82af8d76 0x26cc59786c90d96 0x102c46f8755072a) (w 0x147453487c30822 0x1f543cc837f138e 0x1f243df85090a0e 0x1b2415786ca8a7b))) (q (q (w 0x34042ed8a990c6e 0x119c230846d0abe 0x2f1c29e83c31502 0x147459e8a9f0fa6) (w 0x1f5428487990f86 0x2fc3e689c70a0e 0xabe3e487bf14d2 0xe5229ec9531485)) (q (w 0x1f44362874f0da2 0xabc5d487d309aa 0x1efc28387d5138e 0x10e43fd46ad8f92) (w 0x2f1c1bf86ac92a7 0x2fc15789c71752 0x14243cc85070faa 0x2fe68887c90f7e)))))) (q (q (q (q (q (w 0x11e2157c3331c71 0xe6c21c8c23024a 0x1b441e287b7116a 0x147438089730e0a) (w 0xe9c76e89710396 0x55c3c646ad89f2 0x26ac6a28dd48e03 0xa8425b820502b2)) (q (w 0x3b7476d84c30d5a 0xf2c5c086510c92 0x13544b88dd70a0e 0xfac1d384f90a1e) (w 0x3752356c0b50246 0x1b441cc836f06ca 0x130c0a884b70e0a 0x34447c78edd1db6))) (q (q (w 0x141c5c086510c92 0x25c46eb81cb03f2 0x1ab438080b50a3a 0x13e4285850f09aa) (w 0x130e72783eb074e 0x2c9c4678c791ba9 0x26c68886a11662 0x3e3c76e8edb1632)) (q (w 0x141c5c086510c92 0x108c6eb81cb00fa 0x143c28e89711506 0x130c1d384f90a16) (w 0x147454044c3816a 0x130e26184f90a16 0x194640d8a2f117d 0x39e2356c31d0ec1)))) (q (q (q (w 0xba409f4b3d8706 0x2f6c73d4145828a 0x30ce0e8839a85d3 0x1f82174c65d05d1) (w 0x37943ce4c798d92 0x34066e9882b02a2 0x2a125a2cb450361 0x127c7104dd38be6)) (q (w 0x379618d87849baf 0x1d8a71cc1db0eb5 0x8f46164fdd83b6 0x1f3c0e887ac847b) (w 0x3f8e31989b29fc3 0x3f963e9848b0ee9 0x19f27f3c36f11ad 0x14405380bd003e))) (q (q (w 0x1c0c0cc84b515fe 0x2cc407788fb0d22 0x5642568fe71b8e 0x19744d9405186de) (w 0x225c26e8050814f 0x200442e8887014e 0x14629087b11076 0x1444108ae90039)) (q (w 0x1463d8883b029e 0x29e44b81ef0edd 0xeea05ecdcb1b89 0x2f9423a43bb8b92) (w 0x26ba5f2c97912c2 0x266c6e98dfd05ce 0x3344c14dc580ae 0x144422a4dcb858a))))) (q (q (q (q (w 0x79c3c344558c5e 0x25243e245118ee6 0x1ac46494dfd9026 0x149405182971fd3) (w 0x3fb61ec845a9fd7 0x356a531c50914c5 0x2b5c5344d5b9202 0x37161458dc495af)) (q (w 0x1f3a12ec25d15c1 0x1ee2570c76b03b6 0x1d9c5834e399c72 0x75c0ed87530ebe) (w 0x7027f7c7551236 0x12e27f8c08b021e 0xcac7384ff382c6 0x15741de80789feb))) (q (q (w 0x112c23084651f8e 0x332c4d9852519d2 0x366c16186371c02 0x1d1c13380a1154e) (w 0x2846cd8f43047e 0x3e7c3804f43847e 0xe6c68886c9119e 0xcac0a481790eaa)) (q (w 0x18e418a8ce91406 0xad4500830a82f3 0x39746b1430b847e 0x2843a382670616) (w 0x8fc5538541181a 0x28411f8faf02f2 0x14845538541181a 0x226c2dd889e82f3)))) (q (q (q (w 0x14845538541181a 0xc2c0bc8e4e8617 0x14845538541181a 0xc2e15a834082f3) (w 0x1e3a7fbc45f027d 0x3fe643787cd1f3e 0x15047fdcc0d0169 0x1d363a684229ffb)) (q (w 0x3ff24b7c96f1dbd 0xa842908ffd954e 0x2a9c122417982f2 0xf2c1fc841e848b) (w 0x1a1e5c003076e 0xf2c2c3832d0536 0x91412d854d02f2 0x30b2003c245016a))) (q (q (w 0x160c001823b08ae 0x115e0018c1c8797 0xce61680330d61 0x161a2c1c48308e5) (w 0x9140198d3d04b2 0x1ac60bc80070006 0xcc3588035077d 0x5e400382450796)) (q (w 0x1dbc27b8770800f 0x136c7ba40338ec6 0x22bc4558d7903de 0xd63b3887d111a) (w 0x9160e58a2d1235 0xfe21e5cfdd0f85 0xc56d85c7081a 0x1e7fe800702f2))))))))) (q (q (q (q (q (q (q (q (w 0x8ec189829b1af9 0x8fc003851d06aa 0x30b41968ce889ef 0xd5427b8031006e) (w 0xa921aac0070a3a 0xd5411f874704ce 0x23e445743558476 0xa7c2c286f509b6)) (q (w 0x2d445a8edd1c9e 0xad40dd83530a76 0x246cd8b15054e 0x1b220ddc0ef1a52) (w 0x22d476e8e4f1b66 0xc54182839b1c92 0x197400280ef0376 0xc4a0ddcd290a7e))) (q (q (w 0x6ec5768f730616 0x6ee11f80090006 0xc5434f898f0069 0x2b3c28c80bd06a6) (w 0x44c7e88ccb1206 0x197400480030376 0x150201ac267047e 0x3044606854d1e86)) (q (w 0xd5411f8747006a 0x14741228179000a 0x96c6be4007800e 0xd62a683110626) (w 0x221c3ca8d890fa5 0x1f4a0ddc8751192 0x2d7a122c79503ae 0xfe456d425b92f2)))) (q (q (q (w 0xc2e22b8588860b 0xa841858c110169 0x1c0478179053a 0x30b46e08ffa811f) (w 0x23c11f82990542 0x8fc7138007800e 0x102c56d408f8006 0x2fb47cf879082f3)) (q (w 0x148474b423f8f9e 0xd562908b408617 0x115e5d588d111b5 0x322a27bc47b1d35) (w 0x1ec43f453b8006 0x1d9e2328ff68d63 0x392406a80d11869 0x3c0a3b8c2c3151a))) (q (q (w 0x1e9a43ec0030136 0x1d523e4c7c903a2 0x3ccc596888d8272 0x19403747c98f92) (w 0x22448083f500ea 0x1d628e8b9680df 0x2cb479187a71119 0x2ba43cc47a78f32)) (q (w 0x22be1148a5c911b 0x165a1f3c3e70ad9 0x165e37c89790da2 0x31d247cc94b1755) (w 0x240e6a28c0104da 0x252e6bf854b1695 0x236a4c7c57f1a29 0x19ec3d54a2d81ea))))) (q (q (q (q (w 0x2a36748888e94bb 0x6e4567c26d1395 0x1a0e12089dd0d06 0x2b6e0fa851f0389) (w 0x3922576c1fb17a5 0x7e46904b158572 0xe644b283009683 0x26ac11981cb01de)) (q (w 0x22da4b2c297014a 0x25942dd88211396 0x97c3e988bf0146 0x20ec1a383490292) (w 0x6c40408190868f 0x295c3b74191836a 0x2d521a4cf49048a 0x16dc46149658a1e))) (q (q (w 0x3006714881e972f 0x70a608c17b0e15 0xf343854c1d8a4a 0x322e0d0814698eb) (w 0x27d2078cabb01e1 0x3acc0784ccb8142 0x3de2078c1f11986 0x22143498ed9078a)) (q (w 0x29040cf8a9a9987 0x27c2814a41819e 0x229c5208a270e16 0x328453f409f90b6) (w 0x2c7a04fc1b9013e 0x330c1e688cb18fa 0x216c45a809f0d26 0x5b405280ef0266)))) (q (q (q (w 0x230c150820a813f 0x34cc45e809f0b6e 0x2942938abb10e6 0x27e500870b02f6) (w 0x4c40dcce211191 0xbfc6518315063a 0x1a0c46186b9103e 0x3b6445a85b70e2e)) (q (w 0x18e445e88cb110a 0x305448182330c66 0xc077885b114e 0x4bc0dc490382fe) (w 0x230c4398ca30906 0x11ec45a85b70d06 0x25c0e28903117a 0x27e099809f02fe))) (q (q (w 0x6e645a89cb0241 0x9b400580030136 0xc745fb4683813e 0x434439881f1582) (w 0x2c944648be90f26 0xda4465888509b6 0xd9c1af86330c72 0x230c3858c7d019a)) (q (w 0x216c45a85b71bfe 0x369c56c4903917a 0x1ebc464881f063a 0xbbc71a8daf1196) (w 0x31f45018dc30702 0x1a0c38580cd10b6 0x289e1338cbd06b2 0x29062418beb1581)))))) (q (q (q (q (q (w 0x2904464828f1695 0x18e444284db10e6 0x370c51388cb1a8a 0x16dc461829f197a) (w 0x22f42a080ef116a 0x27c3e8890304ce 0x33442d8c7d0266 0x27e50086830e16)) (q (w 0x18c136800b0371 0x7e4651468382fe 0x26c0dc89cb038a 0x2c04f8895116a) (w 0x2fca0dcc68304da 0x2c6414b86838ac6 0x108a481c0a30d26 0xa5c341c4250d06))) (q (q (w 0x230c48187d10e12 0x18cc1b488b50b6e 0x3bc099836706be 0x33442d8c7d117a) (w 0x12a2481c1b90e16 0x15cc299852f0262 0xfe45f983bd0816 0x230c5ce82910846)) (q (w 0x27c44a88b50b6e 0x18cc48181b9117a 0x3edc0d8409f8c72 0x197a0dcc859036a) (w 0xbfa04fca01013e 0xa7c3274903863e 0x193e45e85b71186 0x233c4e58c011545)))) (q (q (q (w 0xe6463786c904be 0x230a513c14f06ee 0x289c45a4a419ede 0x1ebc3e888cb0396) (w 0x72c1cc4a279072 0x232c3d7837714ff 0x169c35487249577 0x1b2455d420f841e)) (q (w 0x289c03e8e73119e 0x20e43d781cb0fa2 0x28c34188b48d53 0x230c35486838a4a) (w 0x289e0328a208e4b 0x28c3928abb852e 0x992354c6a90a4a 0x12dc13a804f00e2))) (q (q (w 0x1af44da8199069e 0x3dbc354404f8d1e 0x6662458f5880e3 0x3eb2132c33505e1) (w 0x147408a42758706 0x1a3e71481b0822b 0x207a354c0f910e5 0xb946d788c90d5a)) (q (w 0x22d42f282eb0c02 0x292445a42e58cb6 0x216c45382e516de 0x1ab614f829b197a) (w 0x22541e28f8d0f25 0x1494041869301e2 0x233c4bc868f0fa2 0x21cc6db839b0d92))))) (q (q (q (q (w 0x150445a8935103e 0x275435685c50b52 0x232c1a18a2506d2 0x2dbc32d408398de) (w 0x20e0418a408d1f 0xbf2356c333061d 0xcbc0f941b98372 0x1c9632e8c3883e7)) (q (w 0xe0c1c58e531071 0x20e40b18f6a9493 0x197413d828306ca 0x7cc64b4b1f8292) (w 0x3dc0828793103e 0x150472141f381de 0x15ba592c65d06ca 0xa3c15d854118ea))) (q (q (w 0x2ef41b283630fbe 0x58c3d788390702 0x3dac0a4865d02a2 0x290458f829f197a) (w 0xcd47104b1f916a 0x11ec69984831192 0x34644654beb8a4e 0x3b6429585c506d2)) (q (w 0x1b2438685670732 0x6c44bb88cf078a 0x221443981f317d6 0x150428e8521112a) (w 0xa7c3b68cbd03b6 0x2c7c32e829b0542 0x260a520ca41116a 0x14943e84b1f85be)))) (q (q (q (w 0x1b469e4a419482 0x2eda600c92f0846 0x26c44424c398482 0x21cc5f58b6b0d06) (w 0x28c32788c3052e 0x290445e88b50b6e 0x207c35489668d07 0x28c14b89cb0466)) (q (w 0x1aa65208133116a 0x1bf65d786fd1555 0x3c4354c6a90f25 0x20c12f86830f5e) (w 0x1092041ca410266 0x26ac0bd868398ea 0x27c4d488b50146 0x36ec6514c759482))) (q (q (w 0x29040ac87af01e2 0x20e404181491356 0x1c2c7b388b518ea 0x26ac50088b50146) (w 0x31d441c80830292 0x287435440f19482 0x26ac078800b0216 0x31d441c80830292)) (q (w 0xe0472589a28107 0x2904099836904ea 0x1a0a078c64f0452 0xa4407883630576) (w 0x1f7c4398beb18ee 0x22d43278a03192e 0x27c45e85b71186 0x2040ae40f19482))))))) (q (q (q (q (q (q (w 0x162c439821f1416 0xe6c18a8c97103e 0x1c5c1be86d10d36 0x21643fe8ed91346) (w 0x1f445208133114a 0x22d432782d30106 0x16dc46182a10eda 0x21ca13ac4db117a)) (q (w 0x230c45a864f17d6 0x11da1bec8bd0b6e 0x6d434b897319ae 0xdf4099807d0526) (w 0x1504520887303e6 0x20c3e8864f045a 0x25cc74a4683916a 0x9d446546a98d2e))) (q (q (w 0x3c431c8633110a 0x1a0c35481b10292 0x27c1be887303e6 0x20c3e88a410266) (w 0x3c645a864f045a 0xdc44d184e710d5 0xf044af842484eb 0x221413a88cb1492)) (q (w 0x6c446d81910292 0x229442c87fd0d52 0x1db45208133114e 0x2fac07888390542) (w 0x7cc45e85b71186 0x20c3e8864f045a 0x3984172437d916a 0x11dc29583c509aa)))) (q (q (q (w 0xdc44b9870d1196 0x24e434b88cf06d2 0xdf403e8293036a 0x29040998beb03e6) (w 0x8b42a080830fa2 0x16dc46188b50c9e 0x21cc0788839117a 0x3c612c8c128107)) (q (w 0x83a172c2831b7d 0x12dc13b805d0802 0x2ebc364894f18ce 0x2a8c58387ae841f) (w 0x4cc42d88a7119e 0x9de04188951482 0xdf618e8e411b6d 0x27c4d48c110391))) (q (q (w 0x28c488409f9482 0x20c44a8a41114e 0x356c7d1881e8783 0x11ec23b80ef01f2) (w 0x141c3648b1112f2 0x27c41c80711936 0x1a4c1b983c50792 0x290442d88a70146)) (q (w 0x1db40fa87af10e6 0xf040fc879303f6 0x361a038c083112a 0x1f462184231f1e) (w 0xdf460b89df092e 0xdfc465862d0c66 0x4cc42d88a706d2 0x22f42db88c31482))))) (q (q (q (q (w 0x8b40f98083112a 0x1c43e888730c9e 0x1bbc228409f8f5e 0x212c1e2814b029a) (w 0x233c4bc84250362 0x24e4364807d0102 0x1ebc102809f0732 0x290409988590ffa)) (q (w 0x21cc327822d03e6 0xa843b680710fa2 0x27e45e85b71186 0x1b2446789610371) (w 0x1e4c7cd831b0736 0x4cc1a1809f03fe 0xb4c04188951482 0x21cc327822d03e6))) (q (q (w 0x2aea04fc0710fa2 0x80c7cd807d0466 0x1b244ea83988297 0x52c3c9827703fe) (w 0x2904099809f1072 0x8b40f98083112a 0x1c43e888730c9e 0xc54756879280e3)) (q (w 0x1ce43858dd1151e 0x34bc5c885c51192 0x207c1208935181a 0x16dc32788c300e2) (w 0x15044398a410266 0x2d2c5864071917a 0x20c44a8a41172e 0x9045c88071117a)))) (q (q (q (w 0x1ce4385409f8a82 0x303404f864f151e 0x150452082411722 0x16d46c988c8813f) (w 0x14cc23d8b9d1752 0x230c1168b1b12e2 0x216c45385b70c9e 0x20c44a8a410266)) (q (w 0x27c40f8071117a 0x16a452f4071916a 0xb941b04083876e 0xae42c2409f9b5e) (w 0x56459c41339b5e 0x3cba0a5c37109ca 0x2c6410241b98da2 0x80e1538dae83e7))) (q (q (w 0x1e4413bc5b70f1d 0xb96287853085a7 0xdf61b88b651755 0x30b21dbce190845) (w 0xe440743c18482 0x2440e380cd0ef2 0x10062928eb317a6 0x16d632e838117b5)) (q (w 0x193e26b84d90fc9 0x1e1c74084010a21 0x1c2200c1cb0eb2 0x3e440e40c38186) (w 0x18cc58b45118f22 0x13e428e8caa8d07 0x1e1424588868e17 0x122e23b84790872)))))) (q (q (q (q (q (w 0x224c28889050975 0x1db631b80708977 0x39323bccaa700e1 0x16a432d45518aa2) (w 0x13e407947938a16 0xe9c1d48a9c81e7 0x161c1f083be8f5f 0x161e3db807087c3)) (q (w 0x1ede28e84f90fdd 0x213a3e8cfa700e1 0x10e47e747fd9c5a 0x207e49b8070901f) (w 0x20e623d8c210049 0x1dba42cc5b71b91 0x73c3ca88971896 0x22ac0e581cd03a6))) (q (q (w 0x235c57441cd8f62 0x245445b89831042 0x73406980cd0292 0xda443a817b0fa6) (w 0x216e0b8865d164e 0xfac26e8fcd112d 0x1de421c8f89168a 0x4145748695136a)) (q (w 0x22dc4c188751042 0x221c0e6885b122a 0x5c40c287d30f62 0x52406680d302f6) (w 0x21ce6ff8e9290b7 0x2404442cd910e31 0xa9c5cd8360912b 0x233c33986c90602)))) (q (q (q (w 0x149450f48a58d2e 0x229e3e98d5f15ee 0x22d60a4885b0362 0x191c2e5858d0965) (w 0x360c4a7874b0c8a 0xe641c086c90d96 0x221c1b482831cc6 0x22fc31c863700e2)) (q (w 0xc0417f88b506ce 0x1b2446688cf12c2 0x35941cc838305c2 0xda414b82830466) (w 0x24e43e946379042 0x18dc45ac07d0146 0x272c49d463786d2 0xda431b88b5117b))) (q (q (w 0x216c160835e8c6f 0x22f404d80a10e32 0xa6c46248b58c6e 0x22fc15d8d650b6e) (w 0x12ca461c63706be 0x17442e9863f0b2a 0x1b2443a83990872 0x1acc4b087030e5a)) (q (w 0x3db411983010d6e 0x22d4410885f1186 0x22ac79b8071117e 0x18cc466835f054e) (w 0x18dc1b28639110e 0x149445285f88ba3 0x21cc7f445f98cba 0x208411982930bf2))))) (q (q (q (q (w 0x174442d8149116a 0x1d1c76a82968bf3 0x17462e8885b0bf2 0xda45938cfb0169) (w 0xa7c03e885f1272 0x28438c81db04b2 0x1dbc05187d312fa 0x3b322fccaad012a)) (q (w 0x41443a4637853e 0x325c439c8210e8f 0x9542fc80ef0c6e 0x17e655680a30fa6) (w 0x17e62fc82391275 0x21d40e681050ba1 0x17e41418d650702 0x1d1e3a385d08c6f))) (q (q (w 0xd5c6d786371041 0x7321abc915116e 0x4142e881db0692 0xd5c6d5882110ea) (w 0x19742fc885f1156 0xaec19d4349835e 0xa0c6b242c18582 0xb041af82e706af)) (q (w 0xb0642d85f90692 0x7240e580ef0ba1 0xb043e980a3014a 0xb0642d85f90cba) (w 0xb045938c7706ad 0xd92160c5f910b6 0xd262fc8c7706ae 0x22540778f4510e5)))) (q (q (q (w 0x35941c081cd0ba2 0xb042fc88ab0506 0x17462fc874686af 0xdc016813d0489) (w 0x72c0e686af0e32 0xb7c17188210ba2 0x17e44558d651afa 0xd5c1b08f6d035e)) (q (w 0x736160885f0692 0x76c2e888bd1041 0xa4c0e682990ede 0xd241ab83611eda) (w 0xd24453885f0582 0x2fcc74f41cd8582 0x90421282570846 0x221404d82970bae))) (q (q (w 0x73432e8633117e 0x2ffc03841cd8582 0xb0614881cc848b 0x252a1a4c50b0e15) (w 0x2db21abcf691e56 0x311a2e8c9b50e96 0x175e32e854b1f62 0x3cd22fcc5b70e29)) (q (w 0xae411846378a4a 0xa646b142319b5e 0x249c3dd4747853a 0x75c3a9485b8faa) (w 0x76c3ba47538eae 0x3d6a3a9c75303d2 0x3d5c536475780fa 0x239437c874316ae)))))))) (q (q (q (q (q (q (q (w 0x255a439c0710586 0x1dc401248858872 0xdc41a64895803a 0xe042a548a582c6) (w 0x18d631a8070914f 0x1c215cc2b900e1 0xafc03842bd857a 0x17de2fb8070857f)) (q (w 0x1c22fec5fd00e1 0x176c03845fb8bf6 0x177e2ef80708bb7 0x1832303c5c90c0d) (w 0x2474038460d8b92 0x15062e485409157 0x1c22eac5d500e1 0x172416645d98bb2))) (q (q (w 0x18be3178070859b 0x1c22f9c5f300e1 0x172422444438886 0x11362e4844c8893) (w 0x18ea227c5c9089d 0xb0c038463b8b92 0x18262e486088587 0x1c2165c5c90595)) (q (w 0xb1403845f58bea 0x22d62e48a44858b 0x1c245ec9e500e1 0x2bf403845198a32) (w 0x23262e48b689187 0x1c2465cb2900e1 0x2dcc03848d79772 0x245653380709223)))) (q (q (q (w 0x2e8a48ecbad00e1 0x2a4c03849378b92 0x1f7e2e487de93ab 0x1c24f2c5c9177d) (w 0xb1c03844ab8956 0x282e6668070858f 0x1c250ecc5f00e1 0x17246b04a1f9aae)) (q (w 0x29162e48d809483 0x1c2524cab700e1 0x33bc0384a5f9742 0x2a4e5c1807094cf) (w 0x1c2305c5c90c15 0x376c0384aa79c02 0x2aee5e68070956f 0x1c202bc05700e1))) (q (q (w 0x154038499b9336 0x2bf6724807080ab 0x2cca264c4c900e1 0x39e40384b0d8b92) (w 0x2cce2e48e2a9653 0x123a2c0c58100e1 0x111c038448f8b92 0x14062e48500888f)) (q (w 0x54a59cc5c91715 0x172426541538b92 0x2d5e6b680708997 0x1c2584c5c91611) (w 0x30a403842cf859e 0x2da679d807096cb 0x1c25b6cf3700e1 0xb240384b739e56))))) (q (q (q (q (w 0x29de53b80708593 0x1c2013c5c9004d 0x17245da4b839cea 0x2e5e62880709717) (w 0x1c25d0cec100e1 0x3d4c03849bf937e 0x2ea62e48c7a9747 0x1c2262c4c500e1)) (q (w 0x2f2c03848eb91d6 0x2ed67d08070975b 0x1c21adc5c906b5 0xf940384bb99a82) (w 0x2efe2e48db487cb 0x1c2374c6e900e1 0x3eac038499f933e 0x2f3661a80709797))) (q (q (w 0x2f625e9cd7300e1 0x17245c94bd98b92 0x17862f080709727 0x1c25f5c5c919b1) (w 0xa2c0384bf197e2 0x2ffe7ec80708517 0x1c259ecb3d00e1 0x26bc038418d831a)) (q (w 0x30466848070935f 0x1c2609cfc700e1 0x63c0384c179ba6 0x115622a8070831f) (w 0x6ea58acb1500e1 0x371403841bb8b92 0x30d66e580709853 0x1c23b8c77100e1)))) (q (q (q (w 0x17245924c479a9e 0x4ce0998070964b 0x3d8a1aac35500e1 0xd5c03845c98b92) (w 0x312e72c807086af 0x1c2118c23100e1 0x2b5c2b24071912a 0xbac2a8830c912b)) (q (w 0x20da2a8c22d0452 0x3bb444b4ad79216 0x317e744889898a3 0x1db42558f4106c9) (w 0x38d42db87908957 0x31d64b38f2f0f1e 0x5be0ac84e502dd 0x3614e82990019))) (q (q (w 0x36f24d3c16b134d 0x32863648c7b92c2 0x9bc319859b06c5 0x16a4302459b845a) (w 0x8be11786590cae 0x181643c8483110d 0x178232cc0e50355 0x388a2f0cbb90a7e)) (q (w 0x363a655c0ef1306 0xa0432e89ff081a 0x2b044c48c2293ff 0x3e424c4c4dd0906) (w 0xa0432e89ff0c66 0x237c2ee82a48503 0x16bc32e8541016a 0x29f22d7c62f081a)))))) (q (q (q (q (q (w 0xa1c2d949ff8c62 0x1ce463e42878b5e 0x1974188830d1b32 0x15042b78b9113ba) (w 0x2c6477743118c5e 0x13545b78a59096a 0xa5c05189c68b5f 0xd2c521825f02c6)) (q (w 0x3cc431782ab13fe 0xa1c32d45b38c66 0x19c2d785b306d2 0x27fc31886331e62) (w 0x1bcc33b89b50622 0x18741e28c230df2 0x27742b4856f1722 0x7421c847b0a82))) (q (q (w 0x2b7c31789ff0c66 0x2c72143c0b50c22 0x18bc2a082871a1a 0xc460f68400850f) (w 0x99c5f545af9bc6 0x7e45ca45b38836 0x29660338f608c3b 0x70405880731a55)) (q (w 0x1ee428f8a128383 0x79c40981cb03a2 0x322c29b4a138f36 0x34ac7a54adf892e) (w 0x3d2a58ec1cb027a 0x2b7c58e819b0382 0x205c058807700e6 0x70650981cb101a)))) (q (q (q (w 0x216042808b0fb1 0x51a045cb5b092d 0x3d2a0a3c1cb00ce 0x203440b8adf94ae) (w 0x51c06f80851426 0x106a0a3ca130382 0x1f620e0c25505ce 0x4fc06f819b1fe2)) (q (w 0x1cc03381cb1a56 0x68429b419b9426 0x205c0cd8ade8343 0x7020cdca13101a) (w 0x3341c78f0d0e56 0x205c69587d91e96 0x4b450981cb101a 0xc404481470336))) (q (q (w 0x4b60cd81cb0162 0x2c60e5819b0161 0x3d2c1c782550675 0x203440b80b1010a) (w 0x4fc06f8145028e 0x284c03381cb025a 0x295a055c0ab010b 0x2c640b8a13101a)) (q (w 0x10c28480771ca1 0x3d2c62e81c4825b 0x2140208a130396 0x12ba020c0b10156) (w 0x1043ad81cb03de 0x204c27a8508810b 0x203440b8e3903de 0x214020875b1426))))) (q (q (q (q (w 0x149428e8f4a8083 0x68409f40418082 0x312a042c077092e 0x296440940ab893e) (w 0x7a40f687b90eb6 0x106020877b03ae 0xc145b240b18c96 0x124c6d2876d0d5e)) (q (w 0x20443bd880d004a 0x1f44a783b6827f 0x20240588f5b0d92 0x7d40cf87b9027e) (w 0x13ec41188110a6a 0x10426a850f0a1a 0x2e54033851d1042 0x2c40338b108163))) (q (q (w 0x20642dc881c8163 0x7fc01580b0827f 0x203440b853518e2 0x2c628e86d900ce) (w 0x51e3ce81e71059 0x1eea0cdcb8116f1 0x20ac4168829150e 0x67e17980250f3a)) (q (w 0x21e20d0cc510f61 0x56444341c19f72 0xb9e585861483d3 0x7a43d84305863a) (w 0x250c75986fa83d3 0x79c78887a90a4a 0x213c0e58971111e 0x7b41c9878c8677)))) (q (q (q (w 0xcec4b8888f1e22 0x1c9219dc84f0396 0x3e401243b78716 0xa9c54944af85e6) (w 0x14fc25782fd1b7a 0xda435844af9066 0x196c3e584f58c62 0xcb42e28b990ca6)) (q (w 0x20cc25788191762 0x1c4c29584d51766 0xe6c36486cf12c2 0x180419d843f08f6) (w 0x12be14d829f1bda 0x13d632984f50cb5 0x130c5b78eff111d 0x1f2c41984f509aa))) (q (q (w 0x17142be8b991a0e 0xc5418d88191762 0x10fc23d884f1136 0xa7c6f686010676) (w 0x3e2227ac0b50536 0xfac419838b1d92 0x1e4c43f886d1746 0x125424d8d8d1766)) (q (w 0x253c2618a651eaa 0xe6c25786c9111e 0x10fc427889b09ea 0xa7c6f686010676) (w 0x1a3a19dc0b50536 0x21fc5b587a90716 0x223c2d483b51066 0x127c2508ba70c5a))))))) (q (q (q (q (q (q (w 0x37b4300833b0f1a 0x10fc23d829f0536 0xcee05a884f1136 0x33f46e8855d14a9) (w 0x15046af82411c8e 0x368a24ac0a30c5e 0x3ecc597847b0906 0x18cc32e80a3003a)) (q (w 0x126e051829b1f16 0x18bc2a082931c8d 0x72c4b8891a8943 0x125400984a10936) (w 0x12566af80a3012a 0x399224dc579137d 0x26e461044a190b2 0x9646b144af8872))) (q (q (w 0x143622f844889eb 0x25c04e88030fd9 0xb8617082ca812f 0x1122316c5e70ff5) (w 0x16243fe464b88c2 0xd142e943b38766 0x1654368833f072e 0x2ec4a887170e1a)) (q (w 0x120c21c8ac11562 0x1a3e2a085668ca7 0x1abe41b8be30f59 0x3f6a358c29f1061) (w 0x14f433d409d813a 0x20dc3d6881d15ae 0x1bd426a8f4c8e57 0x2be4175894a8f27)))) (q (q (q (w 0x1fee14f829b1c42 0x225a3fecaf11331 0xdcc57b48038b26 0x333c0dc86f8902f) (w 0xf3421c8f4108f2 0x109c3498887078a 0x149440b81c901de 0x1be436882d08373)) (q (w 0x205e34983c50916 0x3ac4414c5b71eed 0x1b244bc847710b3 0x16dc61e489b8732) (w 0x7ec5e8889b13b6 0x6e20fdc1cb054a 0x7ec2b9865f0c72 0x250c0e481cb01de))) (q (q (w 0x9641e2817b199e 0xa5c2b4856f1932 0x28c5398525182a 0x2a6a0dcc5411c1e) (w 0x1b24245839706d2 0xbfc35b89610dee 0x333c07781cb172a 0x3d040e481c50576)) (q (w 0x20840e68af71aca 0xb4a0fdc0a314e6 0x8ac6bf489b8636 0x31f4147835f0aaa) (w 0x2c0bd8ccf0392 0x383c0518a730a4a 0x8ae2b182390a82 0x26347e9812f0c55))))) (q (q (q (q (w 0x37744d4817f1946 0xf142b181fb0456 0x8cc2a08e0f0a4a 0x6e634981b90472) (w 0x30546d08c391e81 0x29cc12080071396 0xef430341fb8146 0x18e41ac83f905e2)) (q (w 0x153427a8b190cbe 0x150405185250ad2 0x1844667833d051e 0x29cc005800518fa) (w 0x14940bd81c9018a 0x362c47f422b8146 0xf1440b88111046 0xd7c660842506d2))) (q (q (w 0x72c0778c7d0456 0x333c4a181c9172a 0x1494002800b02f6 0x6e430880a314e6) (w 0x383a0dcc1fb004a 0x158c54b41c98a82 0xa94211842507ea 0x2ab4651898d03ee)) (q (w 0x3d0460a89a902fe 0x14940dc81c91bba 0x1a0c0fd80a314e6 0x7de27289bc8373) (w 0x153464f85b7113d 0x13ec55e41fb8a9e 0x11ec309422b8a36 0x148e29189a489eb)))) (q (q (q (w 0x170a2a6c53b0001 0x1fb22a7c31d0906 0x3446af46839e2a 0x1de4584844e902f) (w 0x3440478118913f 0x26366348ed891ff 0x2e0c67f832b0619 0x26343ea81931dbe)) (q (w 0x25e438689c7053e 0x1f043e9848308ea 0x23fc56e81fb0f8a 0x336c225844f08c6) (w 0x14742908e1b1922 0x34421980ef0cba 0xee439c868c931b 0x26664c680d10896))) (q (q (w 0x108a4bdc97b0c31 0x26641fb898d102e 0x12240bc8ff0d1a 0x1a82024c8db02c6) (w 0x44e06888ff0226 0x280247fcf510895 0xc2c47f498d8a42 0x44c2b7821b0062)) (q (w 0x2bf2089cc5301a2 0x1082184c3090a7e 0xa5a185c1130136 0xc2c03689cb0612) (w 0x113c089865d0136 0xee439c430981a2 0x344184844b0617 0x44e08986e70226)))))) (q (q (w 0x323423c807d1589 0x741fb83c50866 0xf8c71e891a8613 0x72c3e48bdf09f6) (w 0x7ec31a85210612 0x5dc3e48cae8613 0x18d418484d10292 0xfdc29083c50866)) (w 0x177803a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8486502173637977514081),(3,12550856839),(6,125356406349963),(8,1026919682631073939),(10,657604719695413264),(14,1523798),(18,1491030),(19,102266863689843),(21,136904701649097),(23,15385102504420222361626),(25,7505115550092362133623752429551632),(26,8597025012095827361942),(32,12214255649),(34,1080987066475348001),(36,27506087995559712257204246),(37,175929980952608),(38,2535548817783202240660741470543901),(39,69288159443515199456957103638206169105),(40,708176664100139236426242064415),(42,626472923923262529070790058098),(43,1139547609687883890),(47,4462669911486872350414054800654482),(50,14899568779),(51,14564114486),(55,122059549188235),(56,1126024166287229014),(58,9335079445720152088721),(60,37222846517226809697148522232261279888),(61,55617339620464475131609119),(65,1139547061341700301),(66,37887561902400022072082793538268536968),(67,131953946189936),(69,4624946528241643035727724094324881),(70,704545),(71,1499271),(73,13557293201),(75,1008893737504464929),(78,127005002817671),(79,75566387144096309264662698),(82,10738720922),(83,1117015862554853409),(84,75868507909532171591950481),(85,1121520014421336178),(88,123707273224246),(90,1966310),(91,708186330525489717430808944659),(93,156547503123621811077211596800598703620128),(94,8412557571358731739286),(95,1013431425616298014),(96,2028471242300489109506482273075206),(97,8458383812525527414428616496734239),(112,127558852821161),(117,73752592536779443454320793),(118,534854175943384603354314457224),(120,15503769769),(121,9335178524913632428186),(125,117570471175457090184601610),(132,36573363616493919954739222),(136,9150621010532305518689),(137,950368385308541079),(138,1026944424930967694),(141,100066162573463),(143,1026919683100868776),(149,27649310752),(150,4624946521289065194346043797512329),(153,8892371100398601560178),(154,604180330333784201347477020825),(156,125359426314385),(159,131956831862838),(162,7969808679346279465096),(163,1008908581581832225),(165,4612095886679368531997),(166,123615100178952994481725446),(169,76473265944722270825103475),(171,10201391128),(174,122407096840658888262115334),(178,1338782645162543749576811622776838),(179,1825580289944514897476308764278790),(183,940939013525403961419945697309),(187,4442370174047216679588841690226710),(188,122060623421575),(192,10552217703737335218207),(196,75566055066678583721443484),(198,9334926302439617380466),(199,42041906533666034239206867329432748146),(200,7890565457472423925014783756255249),(201,1139548161054572717),(204,12618117929805699014681),(205,1085497268072366281),(206,252219173399379990),(207,554663030919919810375934492727),(208,9150593986733705986141),(210,66496823744058005491163275),(212,8117414157133615882380),(214,102266192576654),(219,26297162157915291007500302),(220,1040434329803808883),(221,846825948315508283489259511896),(223,252219173399379982),(224,8265123215508995792923),(228,15503253619),(230,136351992594552),(234,10551929440373620023313),(241,8855139800492855271457),(244,9150566931048664883227),(249,909815645885104272),(251,104576695600647841765367834),(253,229),(257,127005942538291),(263,2535578531065187558732224071467034),(264,282270278373146871828672757766),(265,37783211944481459865616416),(266,873790146729820294),(267,873792345753075846),(268,873796743799586950),(269,124804368777350),(271,14905419600110310195234),(272,873791246241448070),(273,873793445264703622),(274,873797843311214726),(277,1013430326775996573),(279,626473226634449878832584818869),(280,69822255308809562913390622),(282,1324114368224616454),(285,1121499123834757255),(286,9187518983037966016681),(287,708174246064032567532456902743),(290,842266599142613106),(291,1035927981128999046),(293,15237573608169932406810),(299,128106460790951),(301,188574364598297),(302,128102769434758),(306,75264635128894884081246356),(309,1121499123834839191),(311,102266125508746),(313,284758249185828961997027688479),(314,7869884441453394024629342352703505),(315,10201473048),(316,1414190210337841178),(320,16846266539),(323,9335183041708808675494),(324,544755278406032920444406988938),(325,1139547609687761010),(326,75264044999739702894657693),(340,11585118260682304167978),(343,1121530462734835865),(344,11289920813158069854226),(345,11289920815357093109778),(348,100617462112370),(350,102816485367922),(351,99517816004722),(352,136351992373368),(353,102816619585650),(354,100617327632498),(355,1098981675721973874),(356,1126007121710071922),(357,837769598330101875),(358,819754100241612915),(359,1126024162059640946),(360,1441218405239021600),(361,16107372568),(364,14020966716625668972576),(365,517249969341432039186687935647780430217282),(368,851282596369686643),(370,9335065933273478987933),(371,4464634540573118103584),(372,552187150915266642607279931543),(381,11437499272096421175334),(385,9298280512273448853643),(386,4464634540573118095392),(389,122060086370443),(392,123155503652897),(413,139104932905062),(414,136351858475160),(415,3383667),(419,9150422796064212107291),(420,1139537714620408029),(426,1794162),(427,75264524642111066874380402),(429,8855504620655008465011),(441,15503450247),(444,15089999657227509891106),(446,940931153109909574209830871072),(455,75264044999740252650471581),(457,87971601784967),(471,32040223946946570214768650),(472,14794739153262386675778),(473,1117024662070820966),(474,15436832973),(475,9335174020214560301213),(477,9298280541962477576307),(479,9150670554528871039174),(480,1121523313359126711),(483,1468229558448218118),(485,981871589849776161),(487,126458737017032),(496,74962293196215708750135464),(498,1099002568859426930),(499,1040442028130091145),(500,8855279414832968810608),(503,12765628834200420605963),(504,4125806661722910743014263376384913609589063714),(508,119860459298954),(512,123155503128600),(515,122060623421638),(521,103371422700243763445039126),(522,138554640236685),(523,26599578080260235488075790),(525,819754099772031030),(531,14899765390),(536,33853612730416107618893890),(539,1116992773615460380),(542,213862125977699),(543,139104932995288),(544,12470512453668838203410),(545,120410819158130),(547,1017933924591100018),(548,119860996235379),(549,119860996235410),(550,116562393710707),(551,119860928594035),(552,846853145309220564801958363154),(554,1139527816330846322),(555,37782289436121743336136726),(557,16617236399593237087901235419493253126),(581,846825948315481241548315213846),(582,123314123386405015691821122),(583,837770698042974323),(585,100066162573335),(586,76473819441644816049496094),(587,8412728726838417309849),(589,9335174024612338540658),(592,131953476337832),(595,136354476007576),(597,7158183480143924740210),(599,34760011924706101771321366),(605,326708295049998853493360253717230616502304),(607,14832787611),(609,139103657795805),(610,1017936123883069554),(612,8458383828544200429253820173221914),(613,8523413677836462268531),(623,4624914337871612715603280488677516),(628,123314123386407213708361757),(632,13288718411),(634,1693472765024043112),(635,537300737024868226915453100054),(638,68725987016733),(640,9335169526510470668403),(641,8412710713539151020189),(643,9335079445721964413122),(644,8412728729037172129949),(646,119861331779699),(648,8855256894083166822423),(649,1139533315029967005),(650,41875225666782005104206695762565955729),(651,1135030266232520860),(652,842273746773524594),(657,986391133402873998),(668,4243021385370123370522),(669,12483747975),(670,12802558334100885135386),(671,1884387),(672,1859699),(674,206716307021912),(675,277331515939597768003812868140),(677,124806650757288),(678,8486502175290533290081),(679,4464621025927757226016),(680,134702456807590),(682,136904768463029),(683,10588976090494949449784),(685,69518990575008656518766624),(686,103916131229862),(690,1013431976714248337),(693,1044962122311385286),(704,626472923849610658564743037042),(705,12618117935304398225478),(706,132506453442739),(707,16980361330),(708,1117024664621220008),(709,175925551767584),(712,1032479775976032704315389599826),(713,9298276025712023183453),(715,103670001262959567227519008),(717,76472675504793974727721098),(719,37783101318056363772248104),(721,1080947483117223969),(722,1288114707726852118),(723,13429734148749316948012),(726,10670530583),(727,8264952087524081336353),(728,1035947771734081670),(729,76471457992662962175631414),(730,8228090129521117946003),(737,544997683224838176),(740,127006881923187),(744,126035128862779262621941786),(746,134705409581170),(747,76473561124172989071786152),(748,124808731189362),(749,1126034062429536370),(750,15503999145),(751,1126034061355532402),(752,9187564036076602826866),(753,9335079445720152137881),(757,6973711533059362496566),(758,13724918087124272185396),(759,2515308503280075497729613917339700),(760,1085494518286459016),(761,139104933027954),(762,136905641074802),(763,136905640812658),(764,1080944184179867755),(765,139104664068210),(766,134704470073458),(770,9150593986729276547159),(771,1135043461982617715),(772,1135043461982355571),(773,626472622134502461034737270899),(774,1135041810500321395),(775,1135043461982617780),(781,1860004240370647062),(782,9150598470542459920441),(790,37783396492984790827851801),(791,16980598898),(794,16846119026),(795,123160268832801),(797,1135045109437907059),(805,121510666330227),(806,9335174030106943537182),(807,117269494288334069109948482),(808,1441288232415084576),(809,1349351631349510899553809200306249621821472800),(812,66497856869814173953056908),(816,14351864145614343323654),(817,14698143883),(818,1139534415682314393),(819,123155772473377),(820,14315123789751604543522),(821,2312442300355490579888528234397714),(822,14942159955973048975366),(823,15089733908562725388294),(824,15089887040847405711394),(825,3449143),(826,3514655),(827,3547451),(828,11843201539279130345503),(829,12765583798204147130397),(830,19948530483311984024567814),(833,8264852994036614610977),(835,3449113),(836,3514649),(837,3547417),(838,824242854582894622),(839,127558852591731),(840,3514653),(841,1622175),(844,23018799136),(845,3547423),(846,14499591248083033849922),(847,98967590600790),(848,126453636219014),(849,34760011924706101771714630),(850,1751956332824813574),(852,10589430975497790742550),(853,3186995),(854,1121496924475826326),(855,4868238865723254535751849076211744),(856,1085469776858677306),(858,26296202859679909463449614),(860,3547447),(861,3383611),(862,3416379),(864,34760011924706101771681818),(866,14020088512500852293692),(867,80273610948675),(872,3547457),(873,3187015),(874,96722330548270654896406560),(875,14647165200672710262850),(876,15436529718),(877,1004406083547275403),(878,14942313105852063088706),(879,15052993570294320398402),(880,711649014735487006),(884,8458383828544200429253268336779290),(885,15101296729),(886,3187027),(888,1585388571379564576),(890,284755528881373903497283764246),(891,3514711),(893,1035908187906162790),(894,37782510941175713343209498),(895,27808651491856696322809878),(896,15436283928),(897,3514715),(900,644047734210551830),(901,9335092958170382573772),(905,3514721),(906,1080944184179867760),(908,1116972981198831736),(909,80273610948714),(910,619038935314314707081465405579),(912,119861331779735),(914,9335174020214560358581),(915,136355079839911),(916,102265722724494),(917,39880612852391082047912050042128187418),(918,3416435),(921,10588822942266880737311),(923,68915671624575129729958038),(924,122059213955211),(926,36574286124867380446691360),(927,26296350451642499535708185),(930,3579060201952221806617),(931,125356406349966),(933,3416445),(934,76171477306276166877380750),(936,1818819),(937,86871620321313),(938,86871888756769),(939,43223710147101425825742879),(940,123155504037921),(944,8892393559568301883424),(947,7859263322892843270280),(950,16845856882),(952,9224389970229879824498),(956,14899699826),(965,810742502202212376),(969,2821384570087950919406878186645106587708162070),(979,86871887847452),(983,1843395),(987,1139548159779496131),(996,10604478497),(1000,1139547611030061170),(1004,819735405792378934),(1006,837749804301860922),(1007,9224214310050988122227),(1008,1441184320109936669),(1009,16107405340),(1010,14315123807345938333762),(1012,981864992377716826),(1014,1008886590141939808),(1015,1126021967399051459),(1017,29058629664),(1019,27808651527870649867649038),(1021,1121528813870416088),(1022,626472924403049035414726164632),(1023,1121523862846480534),(1025,9298276029017134923869),(1027,1135006073687965820),(1031,284753715308082447079826571286),(1035,950360137293553694),(1039,9335178538107167719538),(1044,1080987066072653913),(1048,837768498281513018),(1052,12618550327599749095446),(1061,86441553801710807428620317),(1068,131956428963929),(1069,11807051216545395441694),(1076,131956831649820),(1077,14315123814493300736017),(1081,4523440386501836109656361797935129),(1086,126456388042891),(1090,37783212025546253090938909),(1094,708149460796888289498378764314),(1098,68917073752786559076343953),(1101,131951596347447),(1103,999915128303534219),(1105,846816880043695580120248672326),(1106,11585118278274758623263),(1107,8375673092609590755485),(1109,7158178972145177116786),(1111,16107610256),(1112,126451958161497),(1114,134704335569011),(1118,76171551124775459412918386),(1121,9224493548622994382962),(1124,76473782579684614801621107),(1125,9224471039423299616882),(1127,3383583),(1128,2629919),(1129,2213861508018545573910),(1130,11437373169657520209951),(1131,1121515066753458290),(1132,1116994974383554617),(1133,10551947470165694996502),(1134,708176663915671796788658708502),(1135,14899822737),(1136,29058596896),(1137,19260702752),(1138,1072123478535466805772689858585),(1139,3449209),(1140,3088705),(1141,73752887707188875505344626),(1142,8264979067335235330075),(1143,111063963148427),(1144,8486484160886587252763),(1145,2892063),(1146,571996609764109550677930729494),(1147,1080950781651984414),(1148,1589839391898402848),(1149,129361814882669232803545114),(1150,74962256293719262832951494),(1152,14899437707),(1153,11437526291493953937430),(1154,8855419025868775497821),(1155,86441553801713007995387935),(1156,86441775180671684450902047),(1157,1080949679992578107),(1158,9187505493132153921739),(1159,96722109187342873920225336),(1160,1126024166220931186),(1161,14898749455),(1162,138004884168818),(1163,16108011627),(1164,10551947470165694996494),(1165,123155906691105),(1166,8191345281052122964082),(1167,123705729663121),(1168,282280554095039643588122443794),(1169,1396182408629731366),(1170,10552541996447690915854),(1171,175930249535544),(1172,1135043461982617785),(1173,10551974489564368805902),(1174,2629947),(1175,126457260597382),(1176,123709823869088),(1177,168796671290074395025922142542957067337753),(1178,127558852821175),(1179,6863013045421294633075),(1180,270233571908829198),(1181,16644882552),(1182,116010826260627),(1183,1139513522008596634),(1184,265729422391386126),(1185,10738720915),(1186,80273610948694),(1187,188022327369750),(1188,26296202859679909463449626),(1189,75264524642111064458494120),(1190,4612231017210325499933),(1191,3383643),(1192,29319845736440270149992480),(1193,36574286205931623916429337),(1194,2580767),(1195,4612208486017445126173),(1196,1134987379708313724),(1197,6862904954082770862138),(1198,9335079445720152146073),(1199,76473081513328474905436314),(1200,3383607),(1201,4464634531777025081376),(1202,139103321718941),(1203,247718872373993494),(1204,977334451627851808),(1205,2810167),(1206,16926990787607296603275286),(1207,9335178522162168692904),(1208,1139543211976966304),(1209,3449175),(1210,1292580927314640918),(1211,26599578080260235488083990),(1212,3383639),(1213,1544801199621603384),(1214,11409891467),(1215,819742004003135622),(1216,702619822093230107),(1217,127005875388566),(1218,76473561128674390548431036),(1219,1117015865104736310),(1220,299616249703454172813558284317),(1221,1117015865104793657),(1222,14698078343),(1223,136905372663977),(1224,16779059359),(1225,2535585955985303265378411156332566),(1226,619028659481759493526752960646),(1227,15975272211238770434074),(1229,1139547609419415666),(1230,16980361403),(1231,75564505355516162006646898),(1232,131953744863410),(1233,436899747295887392),(1235,999886538987978891),(1237,10671571094),(1238,50478224155869445255217178),(1239,76473745596093685287944306),(1240,16980361435),(1241,2048225),(1242,3416411),(1243,2842967),(1245,9298280537558256320614),(1246,12765664863547799822362),(1248,16912449649),(1249,132506654916777),(1250,67100622273804803150331930),(1251,16107421726),(1252,127558852591799),(1253,127005875323022),(1254,10604388382),(1255,8486484121853924925523),(1256,138548934582331),(1257,1035930179346415677),(1258,1121520564580032626),(1259,102815478431883),(1260,6125030681486037565470),(1262,15503745190),(1263,252219173399347214),(1264,1004405532852011147),(1265,8265123215508995563547),(1266,1135041810500395123),(1267,1966183),(1268,8486340030308973068315),(1269,9187505493130475708561),(1270,842274297670262931),(1271,842274297670213779),(1272,1135030266030686301),(1273,69823878797961974422978702),(1274,127008492339335),(1275,4612208495361817772064),(1276,4612208486565724749856),(1277,3039543),(1278,13651113095330942828587),(1279,139105067204698),(1280,14899404935),(1281,1126002723596443802),(1282,15237960912789815353375),(1283,69822218266648745949265946),(1284,6899793937529641377825),(1285,76171477238698530483658866),(1286,13872496542212319518776),(1287,13872496542762679066649),(1288,9298275992726473170974),(1290,37222116291050888817349565011710836872),(1291,27649343520),(1292,136346555850807),(1293,13651153631026661179442),(1294,76171551124775457265172594),(1295,14698143858),(1296,102265722617994),(1297,136349642858551),(1298,270248416054083610),(1299,999901383334609038),(1300,14899822751),(1301,37782879880561336984756250),(1302,86441553675610017862246425),(1303,175929981067296),(1304,9529810983),(1305,849303340732224389175256219680),(1306,1080987066475610142),(1307,1896107256035295254),(1308,136352528539703),(1309,309521584107469935555471933472),(1310,2213861520664204410902),(1311,1139548157295632477),(1312,76473782579687361432887411),(1313,11585073225236054728730),(1314,9298239943588489093232),(1315,127008492822670),(1316,1099002566443196530),(1317,9298140884736309698590),(1318,5050916747929848845426132696760514),(1319,1819510327235371014),(1320,1396207697464320022),(1321,132506655146185),(1323,68917073752772812697968785),(1325,15033311328),(1326,104577839258251313914986555),(1327,842274297670320242),(1328,103916332548252),(1329,68917073752776113715929245),(1330,9187505493132019597506),(1331,1139547610761625714),(1332,8412728729038447247554),(1333,14899962043),(1334,13872496542762007986201),(1335,113643639274792352479641625),(1336,136903694680233),(1337,1597599),(1338,9150598492535645274264),(1339,842273747041992818),(1340,1139540462862303419),(1341,1562782060006227994),(1342,16107913306),(1343,21476155452),(1344,122060422086854),(1345,15101149319),(1346,136905573990569),(1347,29319808829440772280672285),(1348,3579078226246335963158),(1349,10551929440923711389721),(1350,8486511163792654278743),(1351,100617461899411),(1352,175929980878873),(1354,1292566082363932698),(1355,138554640236748),(1356,1441220603993653277),(1358,15101149382),(1359,138554640236765),(1360,1126034609567867050),(1361,10551803340134145040406),(1362,9335178535360402260172),(1363,1098993770350174322),(1364,11806479223651947700256),(1365,12765709902292852490266),(1366,11409891470),(1367,1562802403186245664),(1368,29319845736440270149648410),(1369,35063091961364546388115530),(1370,32039338462675541940060166),(1371,1139547610493157490),(1372,986376289995956366),(1373,1121511768487010418),(1375,1396214294534086678),(1376,12987052816778924843040),(1377,16926990841650492131721238),(1379,26599578134303431016497166),(1380,126035128903319903525101618),(1381,26599578080272879938953242),(1382,1085494518957400233),(1383,1040434330541867147),(1384,9187527987483609186358),(1385,14698029195),(1386,10552537520331961917462),(1387,1080966175620202557),(1388,563003285641297949),(1389,1013397337870123150),(1390,1121530462130856089),(1392,1080950781652107297),(1393,123709958094937),(1394,1544764912113598486),(1395,12987485177736650776608),(1396,10551929453568162258970),(1397,1067476821644869837),(1398,1013431972620615825),(1399,9335052420824926757018),(1401,9039909001650465210507),(1402,1004406083547447435),(1404,1121530463808970968),(1405,1080992019110232231),(1407,12765561280205473407007),(1408,297140974714950986839901093940),(1409,2048219),(1410,1121530461929537689),(1411,8412728729586524987545),(1414,1126023616599269491),(1415,136904701427881),(1416,15101296856),(1417,136905372827879),(1418,75566202636120976365076594),(1419,2048159),(1420,1654943),(1421,15101264032),(1423,1040433231030558870),(1424,9187577550176569983128),(1425,940929335145937252125610827802),(1426,70126220937816629493055603),(1427,1126003273486385299),(1428,9335133487815766483058),(1429,1013431975707648145),(1430,123155906789409),(1431,8892393559566422835232),(1432,10551947455322220896270),(1433,1540294300586934339),(1434,127000640020519),(1435,981886983818403975),(1436,7785363769252576936051),(1437,309519770017737215563647942678),(1438,9335133487815699374194),(1439,2312442300053332916468613965357074),(1440,74961702688698230177996858),(1441,37783396492986989851140125),(1442,27808651527870649867649046),(1443,126458737000587),(1444,2176968019871126495254),(1445,1121528813870399654),(1446,284744042757759830836367278102),(1447,9335178535359059812509),(1448,8296213649545309759541139105619982),(1449,12618009843415447429145),(1450,15101296800),(1451,8338887703498350567538),(1452,9335174024610325127337),(1454,7626953570371634206016490371997718),(1455,226507515756569),(1456,157788039020569),(1457,5132068675008003042503825859084482),(1458,7158183480144126066802),(1459,12765709898993713274909),(1460,58639839069354975934070898),(1462,8412562077157113938034),(1463,9335079443521531822237),(1464,1558357077675171922),(1465,9187564043225642999922),(1466,132503232118890),(1467,63140865388219903370051416335550316610),(1469,9039909001651069100186),(1470,1558361479949549659),(1471,111838699131638170830815282),(1473,75566276423095621332041842),(1474,1040432130579177622),(1475,846853145309220565352855535686),(1476,2515266406971510306941989988876316),(1477,75564800543959236167942259),(1478,37783211944482009621430304),(1479,4543650976843788991229304192106526),(1480,127008761258150),(1481,75564763627946491797192819),(1482,136351656902713),(1483,9335174021863693779058),(1484,1121528814004248735),(1485,21476384800),(1486,138554640228553),(1487,711652309847171095),(1488,137455329632370),(1490,136904701657289),(1491,9187505488733100589209),(1492,1103481976277581939),(1493,1441220604195176480),(1494,846779546565034098),(1495,175930249535520),(1496,1139547610493149365),(1497,1139547609687875765),(1498,1004418178309595250),(1499,842273746773524627),(1500,9187564043223428407410),(1501,1121515068766740661),(1502,8228090130622240235674),(1503,9298280537012527595635),(1504,1121523865061089449),(1505,4612122918174683783200),(1506,75264524642054433703157792),(1507,1116992773749678110),(1508,10551785325185745502233),(1509,56524034345510701504708722),(1510,842273745968218226),(1511,9335178535360469106861),(1512,87421711761553),(1513,6936818045460558168178),(1514,126458737139914),(1515,1013431976647196829),(1516,139102919434355),(1517,1126003273486229651),(1518,1126034609567867034),(1520,103375185313602399407587400),(1521,29319808829438023770046493),(1522,1022573837773095336522956595222),(1523,10551929453568162258958),(1524,544988887400284185),(1525,9334894774494520754291),(1526,8855419042361449373723),(1527,127008157278374),(1528,9224493557421100908658),(1529,138554640236747),(1530,9298280541962209165506),(1531,23689887776),(1532,136354476007629),(1533,8191268687422998847627),(1534,108862389870731),(1535,9335178538103476478066),(1536,69521425964104036237033606),(1537,1338782651207984607975840436797446),(1538,1666430276136091730),(1539,1026919682631098536),(1540,67103500542408131869884559),(1541,37783174879837282938126358),(1542,127008761110663),(1543,127558852329607),(1544,9335178522162302787698),(1545,552187150878364148909873528946),(1546,102815478571147),(1547,1139547609419292786),(1548,1121523315305160857),(1549,2072795),(1550,87971601793174),(1551,7158165463546727645322),(1552,12618090910408166268950),(1553,12618090910408166268998),(1554,9150598492536517689496),(1555,37783396492985339107278880),(1556,1139547609688113266),(1557,284753715345052483775252078606),(1558,1121499123901980838),(1559,8191178615430451511443),(1560,27808651550416138681237526),(1561,175925618794525),(1562,1040432129639604338),(1563,1139547609419407541),(1564,1040434330541932691),(1565,16926990841650492131713038),(1566,1135039057962598461),(1567,72846340947973834647601346),(1568,1121530462130839705),(1569,139103322202328),(1570,76473782584190963208102093),(1571,824250001945419890),(1572,131953677713558),(1573,1121515066619011186),(1574,1139547609419391129),(1575,111611974123661),(1576,9150593986731289845789),(1578,4543794589073271407305006783791240),(1579,1008906379672862737),(1580,4612122917624927969312),(1581,126454441189409),(1582,6715331001493094449206),(1583,9298276029012705771609),(1584,136904835883177),(1585,4624941576783459198285937898668188),(1586,1135007172124975158),(1587,563009333223710752),(1588,132506184826913),(1589,15436873824),(1590,123615100291544634567647238),(1591,562982391833165850),(1592,68917073752784910211891357),(1593,1441184319908610073),(1594,53174069311323841376583105698716712982),(1595,1126002723327918234),(1596,1855515485828022301),(1597,15237528551280588808214),(1598,873796744135131270),(1599,13651153631026661310546),(1600,8486340043503045820550),(1601,986375739837407374),(1602,16107618358),(1603,37782289539703984942719001),(1604,12214657078),(1607,14698496139),(1608,119861331779730),(1609,1035927981263011974),(1610,8191106557836413485191),(1611,127005942538390),(1612,873778601589293190),(1613,175925820104721),(1614,8412544060560386654376),(1616,11843327641718031310870),(1617,100065759912075),(1618,7158160946752423837834),(1619,604182447245213543775353888851),(1620,1135039612148326542),(1621,8523377644635154538519),(1622,121510666264714),(1624,126458401448070),(1625,8191075032089131860107),(1626,136905372827849),(1627,12617969311018801094687),(1628,8855274911783164182555),(1629,86447051377357769156001904),(1631,9224371956382669422685),(1632,986391134678106271),(1634,1085493966114455654),(1635,56826413423925238221193362),(1636,810742502202261534),(1637,15503966343),(1640,1004405533187612826),(1641,136351858450599),(1642,1126002723596443818),(1645,121510666330258),(1646,137451504246938),(1647,5132068672589708609348208655040669),(1648,1013397337601654926),(1649,837748703112208442),(1650,8265123232005697019962),(1651,6715317457704702402614),(1653,87421510402183),(1654,9187577554024525258919),(1656,56826413423925238221193367),(1657,999901932754788494),(1658,1085492867072712883),(1659,76473782584190411304509612),(1660,37781108803955435071840278),(1661,9261310487122358526118),(1662,132503232036894),(1663,100616522416158),(1664,8043618172539943247899),(1665,9335061411529963667552),(1666,65289410557456870878118033),(1669,436899747295854624),(1671,8855419025868774957083),(1672,15436333086),(1673,136905574195369),(1675,136904701657257),(1677,15101149329),(1678,75868581678507264946225286),(1679,34760011924705551143452694),(1680,1116994972370542650),(1681,9150404799260976144438),(1682,136904298455193),(1683,123155503849561),(1684,136354475475033),(1686,8080547694432385982598),(1687,9187564043223428407462),(1688,1008889886528970839),(1690,126458401448087),(1691,12618469225971206258775),(1692,37783174879836731571675161),(1693,1049465171913851014),(1694,999918977533722762),(1695,1044958271201542233),(1697,752188558744305798),(1699,123709756276893),(1700,100616723685511),(1701,12765709902292852555850),(1702,123159866613912),(1704,85222285762590),(1705,9150666051479267508390),(1706,48059413533646333581647904),(1708,14698463374),(1709,122056462221451),(1710,1126002723596443675),(1711,9799065630),(1713,1026919682631073934),(1714,1116991675178483832),(1715,14698004619),(1716,1134973634403524694),(1717,12654984380961251581974),(1719,8043492070650799120522),(1720,9224385467731911721114),(1722,9335178533709792256157),(1723,5387097863744826253409),(1725,9150666051479267631272),(1726,8412557571359201657000),(1727,1026919682631073959),(1729,9150566931049000927325),(1730,9150404784419448447030),(1738,6899906541816393212058),(1739,6899906537418346700947),(1742,68915671629080378624761991),(1743,8264983604474263158880),(1744,7158160953350030549130),(1746,309521584070549423609117614102),(1748,1126002723126616234),(1750,1117024664487215270),(1751,127005942538418),(1752,9224371956378910826579),(1756,1040433780786249887),(1758,11437499272096421175318),(1759,9224394456786942656682),(1760,1121521114201645228),(1761,1139513522210095258),(1763,86446239720617418101612566),(1764,98967590600810),(1766,1126003273486409875),(1767,1116992772810154000),(1768,828762948898177171),(1770,15436562490),(1771,9187564043226247004313),(1772,132503232118923),(1774,87420973432966),(1775,1884355),(1776,83566574952471),(1777,1008905284121591904),(1778,981868287690743863),(1779,86445058993852977741291542),(1780,837756402310529047),(1781,100065758928919),(1782,1035926881885814886),(1783,11437373169657520111647),(1784,284752808613717738307371589654),(1785,1441184869798633497),(1786,131956428595296),(1787,16107962464),(1788,284752808613717738307371589657),(1789,123160268374046),(1790,4543710409148386094868209466605594),(1791,15503540359),(1793,1117027412326547608),(1794,72846488039973085749116960),(1795,7158165463545855164550),(1796,123315045737123898500644930),(1797,1040432681274515591),(1798,6863017558368784269427),(1799,15503999111),(1800,1117024664487215287),(1801,9224218816401206624403),(1802,1126002723126616203),(1803,842259452384034902),(1805,14966013982),(1806,36573585126071830688751648),(1807,1035949974717407436),(1808,1121528813870317752),(1809,981884780364947479),(1810,10671579275),(1811,102265722585223),(1815,11843201539279130247199),(1816,616561545148398606616316059802),(1817,1396146124410265622),(1818,1121530463808970936),(1819,68916999808162835058630795),(1821,15100256345),(1823,614090803558139176332473483398),(1826,2535548817784198423396314847182882),(1827,1085497817828180134),(1831,1884246),(1834,1121528812863299737),(1835,1022417731935420554),(1837,15533207915303583539255),(1838,1884329),(1839,6973711525362110013470),(1842,1080962878159519856),(1843,1135026959979126877),(1844,136904701403248),(1845,1139547611097522381),(1846,1042415336882693115867868577814),(1847,12618550336945597931607),(1848,125356406562984),(1849,10551803340134145040398),(1851,10551974491763392094230),(1853,552187150915266642607279931538),(1854,626473226929705883596731383960),(1855,1080947480969617441),(1857,981883686357368922),(1858,8264852999535111446559),(1859,13651694059681800183858),(1861,9298275991627162722397),(1862,9298239962829606887517),(1863,1134990677303369817),(1868,12654876294568583880726),(1869,284753715345052498618726211606),(1870,16643981425),(1872,16644964472),(1873,1139548161054736572),(1874,4543799548086983461980589080707103),(1875,56523075042764573104979992),(1876,15237447501882203758617),(1877,127008761110697),(1879,1080947480969617497),(1880,123155503726681),(1881,999887088878067851),(1882,837753100084912186),(1883,702645111263797276),(1884,75264229494203688565768344),(1885,131956832157786),(1886,131956832206944),(1887,1013431976714297497),(1889,8855148809893817745441),(1890,22951780374),(1891,83571004751961),(1893,136354877866097),(1895,7158178974346951868550),(1896,806231204919697542),(1897,16913318012),(1899,1135030259722166361),(1900,12987070831177367224352),(1901,15436316700),(1902,15436824666),(1904,873796744135172230),(1905,11584825526706189361181),(1906,11585118260681968443421),(1907,9150593965844059193433),(1908,1117024664016519257),(1909,1117015865373171770),(1911,981871590654828571),(1912,75564800543946040149205126),(1913,5071067922891760202029812872839302),(1914,8855279415932480438384),(1915,1008908581313396769),(1916,4612231007314721079321),(1917,100615985512595),(1918,16108011632),(1920,284755528844466903997535723542),(1922,999886538786652305),(1923,12765561280206010277919),(1924,102262702350425),(1925,27808651527885493341773846),(1926,56825306493165181198278796),(1927,123152416120863),(1928,1035914782559707169),(1929,626456299680560257235109888134),(1931,123154966855713),(1932,26297162157928485549760526),(1933,25300500512),(1934,123155906379809),(1935,238052656504864),(1936,981871590655082529),(1938,4612095886679368613917),(1939,123155503726625),(1940,270246216292581401),(1942,1121528812863414441),(1943,1441288232415461408),(1944,16107651130),(1945,86871888822305),(1946,123155906756641),(1948,1135044011470151901),(1950,1022419930287661190),(1951,981896882241519754),(1952,873801143523885190),(1955,1080987066341130273),(1958,42041906513829067936818363806534336534),(1959,15033229408),(1962,9187564042676491477209),(1965,37782289436121743336136718),(1966,123616354661144344039538713),(1967,1121515066753458342),(1970,86871620378763),(1972,136905372786861),(1974,873796745410429074),(1976,9224214310602019102867),(1978,36574286124867380379582496),(1979,1080987066072694873),(1981,127008761233591),(1982,11807051246232075632672),(1983,824258249557745814),(1984,9298167939323516395550),(1985,284752505349182113926925770781),(1986,284752505349182113926925770778),(1987,15827824379233628250182),(1988,12765664862997775466522),(1990,12618009843414642122777),(1992,122058274341035),(1993,9187505471138766872729),(1994,136905372786883),(1995,11437499272096353927190),(1996,27506087995559712257204238),(1997,30239120154649),(1998,54102640413455298880331802),(1999,1288077324264357913),(2002,842270998464381082),(2004,119860392173706),(2007,8191340759862054477959),(2009,819742001720664094),(2010,76473782561665268489609384),(2013,8043465012764586795031),(2014,7505105637502890508614596360028190),(2015,931007081019835655304376189044),(2016,1117024661197946937),(2017,1135043461982658740),(2018,4611951761044053114905),(2020,138550948626493),(2021,15201252107413974097952),(2024,873798945171775626),(2025,119307683184793),(2026,8486322015906839584791),(2027,11409670183),(2031,138004884422877),(2032,1080950782457413665),(2033,16980385979),(2034,9150296712869919252510),(2035,157783878271005),(2037,126456052400287),(2038,16617236399591422518548664261655207942),(2039,999885988358791199),(2041,12765556771658043711519),(2042,8412548564159410012313),(2044,1288116365047971866)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfdc29080ef15a9 0x72c298891a8613 0x1a6c56985210612 0x117c23084790df2) (w 0x227c00e8177089a 0x205c21980ef0a42 0x5de08980d1078a 0x29da0d2c1fd0349)) (q (w 0x5240d28dc71e82 0x2b3c00e43098362 0x69403489ca87c7 0x1be434d83090f92) (w 0xf14232808908f2 0x24bc04483e30866 0x336c227844b0772 0x9546d741a58756))) (q (q (w 0x9a46d682a50bb2 0x1ce420e89cb0482 0x3fd409943098772 0xc2404d89cb053e) (w 0x24bc0d28add03f6 0x112c22783b908c6 0x205c07781771922 0x44c06880390232)) (q (w 0x1f243548dc682ef 0x6dc02f8ee700fa 0x381c1c8812f1622 0x1974317816315ba) (w 0x118c5248b830fba 0x112c22787e908ca 0x10cc0778c9119b6 0x88408c83c5102e)))) (q (q (q (w 0x89411189450436 0x44c01c83ab02ee 0x272a02fc1fb01a2 0x3b9c0008ac700fa) (w 0x251411082170e32 0x77429082250446 0xccc70340018fda 0x621983ab0002)) (q (w 0x29a458881310a65 0x1a840fd85210792 0x4640bb805f0002 0x3bc40b81130072) (w 0x482000c0d10756 0x17e00080d1131a 0x3cfa089ced71199 0x48401880390006))) (q (q (w 0x17c22583bd0002 0xc6c605400181a2 0xfd403084de8007 0xc60fd808911de) (w 0x336c02fc44d143d 0x1494068852f08c2 0x117c02f40618002 0x406880611922)) (q (w 0xc2c6b3844a80bf 0x3441d580a31932 0x18600081170a4a 0x14940688a010239) (w 0x112a044c0610002 0x29f208bc3bd07e6 0xf1412b8c31152e 0x10cc2c389f1084a))))) (q (q (q (q (w 0x26414b83eb0a4a 0x7140f883f900da 0x9402f852501de 0x1ac04c844f00c2) (w 0x4044811707f2 0xfdc6ee405f81a2 0x344044810f00be 0x7c4759405f8002)) (q (w 0x17c58c800080c3 0x17e0fd8c708003 0x185430c85e70225 0x2260fd83c280d7) (w 0x141a04cc1fb12b9 0x7ec47e413183f6 0x6960fd8a6482ef 0x42110c1fb092d))) (q (q (w 0x7ec5b1401183f6 0xc2e0fd85028613 0x2dba1d5c1fb174d 0x7ec08f43c383f6) (w 0xf8e0fd895e823f 0x3672225c1fb1af9 0x7ec02a444d83f6 0xa360fd828c80ab)) (q (w 0x295a1c7c1fb071d 0x7ec39b446183f6 0x11960fd8c6288c7 0x327224bc1fb180d) (w 0x7ec48644df83f6 0x141e0fd8b6c8a07 0x29a2298c1fb1c6d 0x7ec28445d983f6)))) (q (q (q (w 0x18560fd8f928a13 0x358a354c1fb1309 0x7ec5c146e783f6 0x205e0fd8b068e6f) (w 0x4e2054c1fb0151 0x7ec2f1413983f6 0x1d60fd80748bc7 0x23aa44fc1fb1ce1)) (q (w 0x7ec38e48eb83f6 0x23be0fd89ea8e3b 0x33d247ec1fb1afd 0x7ec05e48ff83f6) (w 0x24360fd89ae817b 0x337a4a2c1fb1499 0x7ec61f495d83f6 0x16160fd858492bf))) (q (q (w 0x63a4c2c1fb13e5 0x7ec08a418f83f6 0x252e0fd894a822b 0x22524c6c1fb14c5) (w 0x7ec3a3489583f6 0x4ce0fd81328e8f 0xd221abc1fb06ad 0x7ec385434983f6)) (q (w 0x360fd800c8e17 0x4b2045c1fb0115 0x7ec042412d83f6 0x7ee0fd87fa810b) (w 0x240a3fdc0e90345 0xa7c4cf490381f2 0xd9c1b182670702 0x4aa4ccc8d5054e)))))) (q (q (q (q (q (w 0x26664cc899f92c2 0x26960e881051691 0x204a4d4c62f162d 0x370411980f712da) (w 0x219c5d28bef0f0e 0x257c1d58163062a 0x38d42b98bcf18d2 0x26a4449843f0f8a)) (q (w 0x15c53384110b6e 0x21e42f9862f1092 0x4a2208c82d1122 0x26a620181271fda) (w 0x4a44e3803f0be1 0x272424987170d16 0x239c3ba86190ae2 0xfe68883c90e22))) (q (q (w 0x15d44e4831f0f71 0x271c68883c9007e 0xddc027403f8eea 0x17c6272816f1dde) (w 0x3e023aac9cd0ea9 0x30b24d7c4d51766 0x1136116832d089a 0x26e61d183a518fd)) (q (w 0x205c31f8df30efd 0x1cb43cf88470b9a 0x1bcc27284db0da2 0x4144a38c310df2) (w 0xe941ce83a1073e 0xa6c0dc463f8746 0x21843bc863f0f7a 0x197c31c88430c66)))) (q (q (q (w 0xdbc3cf463f907e 0x71c0a481f11486 0x1ef43bf80a31356 0x251c077810501f2) (w 0x1cc439786770dee 0xe8c1d282ab0ba6 0x11ec1ab885c8cef 0x211c4218be30906)) (q (w 0x90c11c8d2d0f3e 0x1ca40e581f103f2 0x3e44d581c70efe 0x19dc1d1839d01de) (w 0x26fe31f80a3104a 0x12e41218d2d1085 0xe741d081490e52 0x1f843cf49c98746))) (q (q (w 0x388442e81f1063a 0x26ac4128fd3025e 0x2942097c0a50396 0x328c3bf8a210636) (w 0x26d44e489ab025e 0x1be437986d10d72 0xbcc05189bf128e 0xd1446a412f8c7e)) (q (w 0x26fe18d8df31f3e 0x7745748345072d 0x23543cf8817108e 0x26fc3bf839d134a) (w 0x21840ee8bae9393 0x15cc6eb8ab7108e 0x272418a831d10ba 0x1a6c35c89bf0efe))))) (q (q (q (q (w 0x4144a386f90da2 0x209433b812f0f7a 0x141a097c83f0c7e 0x17940a485cd053e) (w 0x1cb41c48b4f15d2 0x2094430879f0d36 0x136c26e86f90de6 0x7744a3804909aa)) (q (w 0x211c41f81051862 0x148428e87bd1086 0xe7c097865d0a4a 0x4be1d183a50742) (w 0x69e1858173034d 0x18fe1d183a11fe5 0x352a33bc47b1665 0x11ca4a3c3a30742))) (q (q (w 0xe8c1cf84830d32 0x276e12d81989393 0x21344f5c5bb10a1 0x160a097c12f13e7) (w 0x21422c1c3a3073e 0x2b6c3cf4a138b6e 0x12e43de814902b2 0x29261d183a10c7e)) (q (w 0x2152526c62f1365 0x4be0978a139426 0x1b1a52ac6350cbd 0x16dc42a46c7986a) (w 0x202c796835694af 0x52c3cf4a59825e 0x14d45ce85090396 0x21841ce83a10a5e)))) (q (q (q (w 0x251c4db858294c7 0x298c3bc8824936f 0x21844db88470a3a 0x296442e83551086) (w 0xd2429749b7907e 0x7743de4a638a3a 0x197c18a85251392 0x18bc53188470266)) (q (w 0x20fc097880b136e 0x232a4dbca5910ba 0x26dc48883550c1e 0x296615c89828c1f) (w 0x244445e87210c1e 0x26dc1aa812f1016 0x11a449481328c1f 0xae452c87210bbe))) (q (q (w 0x4dc36381a2917b 0x9fc13e82690276 0x3c942a583410f3e 0xe84412853b04aa) (w 0x202c12f83551086 0x1c845534137825e 0x90409981370a32 0x202c30788bd1f86)) (q (w 0x21844db8355025e 0x9f66df8a0a826f 0x18fc42389910f79 0x249c364894f128e) (w 0xc5414d827d104a 0x210c097880b0266 0x4de09b886106aa 0x2ee47b4829f1295))))))) (q (q (q (q (q (q (w 0x1ef213ec12f1016 0x18fc423879f131a 0x253c3a5894702de 0xe5436486cb0d76) (w 0x20941b88133062a 0x4dc32e876d173a 0x4bc405839d04fa 0x21441aa884310c2)) (q (w 0x243412a8ab6826f 0x9f62b98bb91ed2 0x260a13fc3550e6d 0xae42fd85df0e42) (w 0x26dc1aa825504fe 0x16ac097880b0c5e 0x202c09981370b8e 0x64c0c7427f825e))) (q (q (w 0x128c5fc846908ce 0x9fc2ba8577149a 0x26dc09b862f04fa 0x232a09bc12f1016) (w 0x4dc4f9418f9222 0x64e573837c826f 0x3aca09bc1371425 0x194652427d8a4a)) (q (w 0x149405189831396 0x2134097880b073a 0xccc64b427f93d6 0x3bc242885d0efe) (w 0x20fc76284730b06 0x4bc40583a3073e 0x1cbc37b89f306fb 0xe9413f82a70ba6)))) (q (q (q (w 0x9fe42381370746 0x36ba1cac36f1dc5 0x1bcc18a872d180a 0x217441f837d1392) (w 0x24d42db88550ae6 0x4dc1d183a50a82 0x211c13f87bd03ba 0x9fe097880b13e6)) (q (w 0x21421bec07d13bd 0x1764588427f84fe 0x1bdc33b8b10873f 0x26e4559872f09aa) (w 0x267442188610bce 0xe8c1d283a114d6 0x147409b885d04fe 0x147413f43a184fe))) (q (q (w 0x15c427a8b1088d3 0x191426a8541126a 0xdc419f873b0e92 0x4dc13f85e71372) (w 0x292227ac12f1016 0x1cbc381863f092a 0x2e4409886311086 0x202c12081370a82)) (q (w 0x152e13f839d025e 0x15741a0881714c1 0x1794153865b1b5e 0x391c2a585cd0ba6) (w 0x2e4426581311af6 0x197c27a88610a82 0x9041d0882508d2 0xe941ce885d13e6))))) (q (q (q (q (w 0x202c13f81370746 0x2d2c52b427f825e 0x90409b88510a82 0x27cc13f812f1016) (w 0x113411d8496825f 0x8ee1e48088826f 0x1db213fc3811c25 0x229c283439d8a82)) (q (w 0x15ec1988bbe8743 0xe9604388368747 0x29f2234ca950361 0xa7c44144f58b7a) (w 0x147431b44f589ea 0x1efc0eb87808a97 0x152c19b8a708aef 0xa7614e891a8b07))) (q (q (w 0x152c2c1849f0a4a 0x1b445cd84aa8a97 0x5240b186f91e62 0x19c0828acb08ee) (w 0x36bc012847b138e 0x27742ea83c5079a 0x189c05a8d17161e 0x93c14f82590c56)) (q (w 0x149419b854b09ea 0x16046308ab6849f 0x119c6898308866f 0x305c6a68bef094a) (w 0x94432e85f31742 0x946127851d066e 0xcde32e8911172d 0x305c19b82510a7d)))) (q (q (q (w 0x63e32e818e84a3 0x2d2233ced91045 0x32d41ef8581961e 0x17d432084a50b3a) (w 0x318431345838bca 0x1c3c3a58583031e 0x95423d84db1db2 0x13d42a5824f0a3a)) (q (w 0x16e414f88928b07 0xf7c58745ab911e 0x15ec31385f5094a 0x9542c185ab0af7) (w 0x15ea2c1c24f0a3a 0x15ee127851d04aa 0x22e42dc829f118d 0x15ee12885830af6))) (q (q (w 0x160e2bd833114e1 0x263c2d5c9c1118d 0x1602128c2510af6 0x25e46428f8d078a) (w 0x942428ed90e1a 0x15ec2c1898f05a6 0x13d4128854b049e 0x93c4c78df6849f)) (q (w 0x170a127c51d0af6 0x94618e88c70226 0x11dc1e282590ad9 0x41411c870d12f2) (w 0x13d476c825089eb 0x120c6428525138e 0x17ba128c24f004a 0x135e09784d909ae)))))) (q (q (q (q (q (w 0x186409383d705ba 0x226462f8fbf0a56 0x48e3088123115a 0x2dda0f0c1e10fc1) (w 0x3b641ea847d0bda 0x1a54467874b0e1a 0x231a27ac12f09b6 0x9fc08f405580aa)) (q (w 0xd8c1b28cdd1e82 0x15ee29f83e48a97 0x13322c0c5f30516 0xe1439b45839672) (w 0x173632e8b690702 0xdfc3d5816d1ff1 0x52455584c90b1a 0x1a6c38784db0cba))) (q (q (w 0x5b6386894f0e2e 0x3cc4099831511c1 0x2eb45be8aa68993 0xda41b885e50992) (w 0x253c38b86470c82 0x17b6387874b0e1a 0x17be2f28001154d 0x2eb45e683690c8a)) (q (w 0x1c3c3a582c302da 0x136c29383110bda 0x5b45d784c882db 0x1c5c36885270622) (w 0x93c1ab882882db 0x14ac23d8eb11a52 0x149c256831102da 0x16ec546416d89b6)))) (q (q (q (w 0x197429f8eb100e2 0x2a3443640718a4e 0x1c625680708623 0xcc45e082531859) (w 0x13266e88e0c84a7 0x2b840ee80a91125 0x3b3a054c7cf10ae 0x2b5c79443038606)) (q (w 0x183e60d88c68bdb 0x20dc3d687cf1a72 0x73c57488708c7f 0x146c33a88950ed6) (w 0x13477288930d86 0x1fe40098c1b118e 0xaac3d687cf1142 0x5cc31f8791106e))) (q (q (w 0x4bc0a4817d030a 0x146c44a404d903a 0x74c0e788930ed6 0x74e3d687cf1d86) (w 0x26c446383771645 0x2ba434a86bd0e96 0x260c43885e5103a 0x52431a88bb0bbe)) (q (w 0x1f3c06a80d3019a 0x1eb40c2883702fa 0x13206ac0b502e6 0x2d406980cd1306) (w 0x13429080d4809b 0x4c0be817303a6 0x4bc0c8886a809b 0x1de03b8f0c81ab))))) (q (q (q (q (w 0x72c0fe8cf90f59 0x1eb40e98cf886ef 0x4f402181a70a37 0x31f406482a706ee) (w 0x1f3c002800b0026 0x4f628d87ce8087 0x41405a8a071039 0x31f465c81d3027a)) (q (w 0xdc4002800b0026 0x4f63e782a7106e 0xdde510830b1811 0x9047bd8d7b0af2) (w 0x2c00984cb126a 0x148428dc0b50a82 0x31f44d5813d06aa 0x231c002800b0026))) (q (q (w 0x21c42568b0313fe 0x22ba09ec0d7009a 0x10c3c8463f812a 0x288411982a51f36) (w 0x8a411682df0c7e 0x207417082cb020a 0xd544d587cf027a 0x14005801318fa)) (q (w 0x231c438804d106e 0x10e2568b0313fe 0x2c0a09ec3c50b91 0x14bc77442cb8c72) (w 0x32dc044847b174a 0x4c2198445097a 0xb861f988710a42 0x3dec12084191441)))) (q (q (q (w 0x2c04380b50833 0x1342a0852109a6 0x131c58144bd86aa 0x16ec52388b2898f) (w 0x111429083f30112 0x108c009807d1176 0x108a269c52100fa 0x3bf2263c521098e)) (q (w 0x35e06880d71306 0xf144b982e1083d 0x2b845f38f190d2e 0x35c40e80b50a82) (w 0x1f3c26984c7012a 0x14841aa804d1356 0x34643880d10866 0x2b5c5778371118d))) (q (q (w 0xc044b086c914fe 0x28c0778a210466 0x148400580a51356 0x20dc155804d01a2) (w 0xddc2b740d786aa 0x2d41198fc1174a 0x19cc170c3011b7a 0x148400580130d7e)) (q (w 0xbcc02680d10a82 0x3bc1aa88370556 0x4c35982e086ef 0x3442a085210016) (w 0x20dc15582f3009a 0x18a2170c0ef06aa 0xc2c26683f30756 0x2d45648ba50bca)))))))) (q (q (q (q (q (q (q (w 0x22ec18a8fc10a42 0x2bbc463837105e6 0x191a263c8370a42 0x302c2c780a9197e) (w 0xdc41558541098e 0x22ec2908aef118e 0xa054c74b106e 0xb84054879103ae)) (q (w 0x4c07783770696 0x35c3e783550556 0x34457788c706e2 0xe41b8521009a) (w 0xc6c07a81d71815 0xc06c80df0f22 0x35c3e7883706aa 0x34457788c70086))) (q (q (w 0x183a001c521009a 0xaac438810519f2 0xc0e987ad106e 0xd5400980d70f9e) (w 0xc3418a88d28007 0x281c12080ef019e 0x4c0e98cb9016a 0xdc40268efb0f9e)) (q (w 0x34425e89ff118e 0x20dc001881d095a 0x1484001881d0a36 0xb2c1aa804d01a2) (w 0x10e09680848007 0xe52026c38f1189 0x1f82042ce7712aa 0x42c4d540a99942)))) (q (q (q (w 0x14d424e850881a3 0x1c4c47d40d78a66 0x79c784812d8a56 0x2b5c3d68837120a) (w 0x7e44a141d3918a 0x1ab40e9889305c3 0x52477a816901a6 0x42c002800301a2)) (q (w 0x241475f889281a7 0x3440b4800309aa 0xdde21c872a83a7 0x1bf225ec62f17fd) (w 0x12f44638b1907d6 0x2b5c70e88c506ee 0x3bd441b81491106 0x21c440e8003000a))) (q (q (w 0xb8444981691e8e 0x34606880d303a6 0x342069c241188d 0x161c46340d18a4a) (w 0x3e344bc870d1db2 0x72c1e288711d5e 0x220c29289430d26 0x207406887910006)) (q (w 0x122423b41d381a6 0x10d4364843112f2 0x139418d8c311532 0x21c43d683fb0a22) (w 0x72c0fa83eb07f2 0x1a4c4a18b19078a 0x74c4498a4d118e 0x228400580d3103a))))) (q (q (q (q (w 0x3443c880031106 0x1daa069c0b5025e 0x74e3c881eb17a2 0x1be40f5c31b11c1) (w 0x3bc40e8c2105c3 0xc44189ab1df6 0x3abc0b480d10f22 0x34c0b481d310e2)) (q (w 0x143c14441d381a2 0x18443168a75118e 0x314026879110e2 0x207400580130386) (w 0x5a428f81f5185e 0x220c21c81d31126 0x34406988710006 0x2bb2026c16917a2))) (q (q (w 0x33448f40c58a3e 0x5ec78240c5818a 0x149437a86af01de 0x224c7bb890503c6) (w 0x21c421c80d1018a 0x134001888301a6 0x5ec1058c2e818b 0x3ddc29286af0976)) (q (w 0x220c43884391126 0x1e443b581df0006 0x2a20e1c7ad01a2 0x1dac0ef81d38636) (w 0x99c7d241e3903a 0x26ac06785b10372 0x3bec28881e3106e 0x3443c8800b000a)))) (q (q (q (w 0x3143d6800310e2 0x28a20f1c0d3009a 0x1fcc38284b907d6 0x78c0a48ef515ae) (w 0x1dac0ef81c30a3e 0x10e402687ad018a 0xc441800510e2 0x13606980d10f22)) (q (w 0x2f9a062c31b03c1 0x14ca068c2d111a2 0x3dc46940d3822a 0x231443883710652) (w 0x14cc287828d118e 0x2fb441b81d70026 0xc02687cf0ef2 0x4c06b41158f22))) (q (q (w 0x3dc43840d7822a 0x1343e7837111a6 0x231c287828a822b 0x399441b8bed022a) (w 0xc19683310ef2 0x1e440e5804d0f9e 0x70e18a80d703fe 0x2fb40efc3691e51)) (q (w 0x143c2f98b4f0cae 0x78e0ff87910c5e 0x82e41b8bed1f89 0x82c1bbc76d1365) (w 0x70c40e81e3118e 0x1e4402687cf0006 0x231a0e1c0d703fe 0x20dc5f68115149a)))))) (q (q (q (q (q (w 0xc540e1833d010e 0x72c02687cf0006 0x45606b81ff0f22 0x1561b4837100a9) (w 0x70e16281151341 0x1a9c17f89e70469 0x25840da808102ba 0x39943648249119e)) (q (w 0xda41c28f291be6 0x5c43b684ab04fe 0x220c3fc8013000a 0x1e4418d81cb0006) (w 0x20746f082010ed6 0x1f3c06b81ff0386 0x185a0aec12f009a 0x231432b85e515c6))) (q (q (w 0x154317850f11ce 0x3ca4463869706d2 0x20dc5f6820b145a 0x70c40e831b02ba) (w 0x72c0ff8791022a 0xc441801301ae 0x15628e804d0f9e 0xc02a863b1365)) (q (w 0x3c4a06bc0870c7a 0x2c009800502e2 0x11d423f8932822b 0x3c2c024897307fe) (w 0x10e411f80f70d2e 0x20dc3e788831142 0xc438812f0f22 0x1540ca8527009a)))) (q (q (q (w 0x199406b88c7022a 0x35e06b88c70a3a 0x1e44570801308c1 0x1343e780d703ae) (w 0x14dc6828508822b 0xfa4141839082bb 0x574296808b0352 0x1d40218115151e)) (q (w 0x75c3c880df021a 0x1406b81cb15c2 0x1602687cf0026 0x25945228fc10c2d) (w 0x10e465b89790e76 0x11ec24f8871118a 0x1343e780031106 0x7fc02a8005103a))) (q (q (w 0x2312021c1ff1636 0x143c463862d051a 0x1e44002881d0026 0x15443884390086) (w 0xa22045c0031106 0x22c5aa40d781ce 0x29e4575835a8117 0x2d3206fc50f0712)) (q (w 0x3082073c83717da 0xfb468f41158d32 0x19841e287e509c2 0x22ec03e8081084a) (w 0x2cc0ea8be702c2 0xc44188a10ff2 0x576097804d0f9e 0x11e405a82330279))))) (q (q (q (q (w 0x1a5c33989731bde 0x4f428e815c827b 0x454244847f0872 0x72c100876b0636) (w 0x1440e8de10116 0x220c02687cf00aa 0x21c402187910006 0x231c28e80de827b)) (q (w 0x21c408a813d08f6 0x22c0e5831b01ce 0x207402187911bc2 0xc4418055000a) (w 0x3082002c04d0f9e 0x26d444189bd1c76 0x6c434b89730d2a 0x1f3c00180051a1e))) (q (q (w 0x21c2021c871009a 0x139458d847b095e 0x73c3b58075118e 0x4c02181cb1d86) (w 0x1468787ad1106 0x10e001804d0f9e 0x1f3c021810510e1 0x18ec32f4043809a)) (q (w 0x1e4415788c480ab 0x255c07b85e5148a 0x13944388439168a 0x343c3d68883118e) (w 0x20747f080030f9e 0x22e02680050086 0x1d43b58c9b0749 0x1c1407b86d10f22)))) (q (q (q (w 0x1eb43e789bd168a 0x2d206fc4391fc2 0x3f8441b8ad7140e 0x146878043103a) (w 0x1343e780ef0006 0x3082073c08b1fc6 0x6c434b897315c6 0x4c06f84d501ce)) (q (w 0xc3e78d0f1106 0x14021881d1fc2 0x21c4045851d009a 0x1b242c5866a8117) (w 0x234c46782d506f6 0x41442589a51586 0x22843fc881d1f82 0x43462440df839e))) (q (q (w 0x15943b580df058a 0x2c4424f88710a3a 0x343c3d688830166 0xc02687cf000a) (w 0x174434a40df8116 0x17443658f7c81cf 0x220c61e88c71176 0x4563e487cf1a1e)) (q (w 0x454285870b0985 0x13406f800309aa 0x41446940df800a 0x20741bb85ec822b) (w 0x24841ca413d9a1e 0x98435e83250642 0x3dc39f869511a6 0x20dc56b88711976))))))) (q (q (q (q (q (q (w 0x22ec09e82f30ef2 0x37c3c88ec30a3a 0x343c3d688a10166 0xc02687cf000a) (w 0x3f0408a40058116 0x18bc40f408b903a 0xd3465b82a70866 0x2d3c1b4847b106e)) (q (w 0x18bc2f980571852 0x135448284db118e 0x25cc34a86bd1106 0xc541cd40578d2e) (w 0x2ba446786c91336 0x169c10e84f481bf 0x1b742c687230e6a 0x231c55583fd05b6))) (q (q (w 0x11ec240847d01be 0x1d2c38680570a56 0x2ba434a88cf136a 0x21c444988831142) (w 0x135a02bc12f0c22 0x185c2958ed905ae 0x233c1e988e70e1a 0x2ba456589490d2e)) (q (w 0x22847e081dd01bf 0x135a08ac8c5103a 0x14ac76c82d707ae 0x239c38686170c32) (w 0x6c45618697119e 0x576097866c827b 0x2e220d4c12f0cdd 0x4bc36b41c3825e)))) (q (q (q (w 0x75609783b0839f 0x1b7a0f1c12f0fc9 0x4bc34e41ff825e 0x87609786608403) (w 0x2c0211ac12f05b5 0x4bc05d423f825e 0xabe0978c6c8177 0x151a0a6c12f0299)) (q (w 0x4bc70442d5825e 0x3ee09780fa85b7 0x59a190c12f09d1 0x4bc1084167825e) (w 0x59609781648423 0x2d4219ec12f08b5 0x4bc2464377825e 0xe46097867c86f7))) (q (q (w 0x6421d8c12f1805 0x4bc13a4191825e 0xfb60978e4484eb 0x194a1fdc12f0c9d) (w 0x4bc4d44431825e 0x116e0f287ac825f 0x72246c09b0e29 0x18c43db44ab8686)) (q (w 0x12e670b801c895f 0x340225dc1af1d09 0x18c407944bd835e 0x131e1ce8dbe81e7) (w 0x2d3a269c62f1821 0x6bc3e444e98c66 0x142e3b6877089eb 0x356a28dc6331f69))))) (q (q (q (q (w 0x12ec752451f8a4a 0x14b629089448977 0x323a297c2f318e9 0x89c12343f787ee) (w 0x4144ba8ae8848f 0x2f1c5c787d28a67 0x271c0828c848a6b 0x159618f812e8a8f)) (q (w 0x2834156821d03c5 0x142429b42ad85fa 0xcb449e8c908a6f 0x34ba2d3c8d71186) (w 0xc745ae45c98482 0x34e28e80d28bdb 0x1661a580590699 0x75c44984610f21))) (q (q (w 0x215c7f08ae103ba 0x16641a8460f8f9e 0x18b634a80490d7a 0x940828ae90872) (w 0x18fe15582f31176 0x2fb4320c9490039 0x3ea322c8370556 0x9e432340fb80fe)) (q (w 0x36c4295427986ea 0x1b3c4bc871308ea 0x640b343758d92 0x2de0298129016e) (w 0xf6400c84d90679 0x1c4c09481270a56 0x2b0c02986b70d12 0x3d40ec8c3b05fa)))) (q (q (q (w 0x640b0812e80a7 0x4a40d8892b0a56 0x76434486750e26 0x172c558401981ea) (w 0x754159816109b2 0x19fc34086ab043a 0x6c05c845d01ba 0x764094812707ba)) (q (w 0xab410840b985ae 0x58401084d907ae 0x1c5c0d8892b0a56 0x2e4342868b119e) (w 0x283c30c82ff05ae 0x14c00c87410d6e 0x2e624881d901ea 0x1f3c256808717d9))) (q (q (w 0x21e3e781d9033a 0x377207acc951bb9 0x4be13e83931286 0x72c200891b0cce) (w 0x1f3a0b0c1ed0a4e 0x7743dd416783ba 0x7b60ee87d483b3 0x86c2b782950841)) (q (w 0x84610b83a9074e 0x50210bc5f90e35 0x84435042ad85c6 0x9bc1238a208423) (w 0x1fbc2828188848f 0xace32e8cdc8313 0xd4216bcb1f192d 0x6fa19ec9231462)))))) (q (q (q (q (q (w 0xc544e583dd80fa 0x9040138e0d113e 0x290c49682d0804f 0xe2c1e1822e88bb) (w 0x2d64198823c8923 0x17dc2ef423d8746 0xb7c2ef42bf857e 0x16dc38d42eb85d6)) (q (w 0x86c10c8a1c8747 0x17e6788888e89b3 0x227a0ecc1d91059 0x3c72327c29704aa) (w 0x7b444c46538b6e 0x196e021871483db 0x5637081db0029 0x19863e681db0ed1))) (q (q (w 0x17e62fc85bb1e39 0x3a607483810345 0x68e6e781db178d 0x1c6a26cc22509b1) (w 0xe4c5e8816b02d2 0x3c9c78b81e70f56 0x5ae0e585271e3a 0x14a421283c51be1)) (q (w 0x11dc1e28d5883cf 0x149e03e869712e6 0x25845f380210601 0x389a294c105119e) (w 0x2afc2ef46658486 0x3dd438b85e50d72 0x1564352466b8a56 0xf6400d824d07f6)))) (q (q (q (w 0x4a44818ac10c32 0x1a2c35c870d0e76 0x3e40cc86f912f2 0xda4168401b863e) (w 0x1b24328424d8cae 0xbcc6de89610ab3 0x21e2328c16b0c22 0x19b63d1888909fa)) (q (w 0x19be07782d70925 0x34a233bc5b71d61 0x19dc7bb847b087e 0x2aea33ec7871d1e) (w 0x19742eb8a03097e 0x3bc47d44bf87ca 0x3c1c1b88f0b0e06 0x2384382467f82c6))) (q (q (w 0x1e2c6688149096a 0x18a45428315065a 0x23c18184010f0a 0xcb477944b58f02) (w 0x3342177c65d05de 0x1a163c585311d4e 0x2f041988afb1859 0xee4342823d1e5a)) (q (w 0x255c3b982ef0c1a 0x3ad418184b50bca 0x11ec04784010cfe 0x136c31e87811a52) (w 0x1e0c21c867d0f0e 0x12d629287750f0a 0x18a45428a030671 0x1a16694847b0cba))))) (q (q (q (q (w 0x1a145bd82b30f15 0x1dcc7858eb50292 0x1e0c21c8b4502a2 0x124c33e878709b6) (w 0x14943ba8785096a 0xda418a89f88d13 0xa8c2bf80791a7e 0x179442c82271a52)) (q (w 0x1834236846f077a 0x5443b9868516f6 0x3ad431e8b450292 0x19f426d84931e16) (w 0x1dd43c287830872 0x1a2425a87870a4a 0x280c71840798802 0x5b403842278cba))) (q (q (w 0x19f43c3878500e3 0x170416a42a380f2 0x1d2c11a82790b1a 0x1bfc34a83fd0d7a) (w 0x1dd42498163120e 0x1e0c240847d0f12 0xa8c292877b09b6 0x19f43c287871a4e)) (q (w 0x35745a2423580f2 0x2aec2fb84330c52 0xa6c42c42798cba 0x124c13c82a38e6e) (w 0x8d475a877500e2 0x1e1433e878709b6 0x34a4127865d08f6 0x1c6200852500f2)))) (q (q (q (w 0x113415a82ef0c51 0x14840384079865a 0x279457a8c1e80e3 0xad403c89ed0c52) (w 0x941968c371776 0xf0203cc841003a 0x74012865d132a 0x14c478942359082)) (q (w 0x210400e80250972 0x266c2f984be85ab 0x235c34f828b05df 0x1136012801d04a6) (w 0x1a541cb81250361 0x3adc1bf86e90d96 0x19743e0808f0b9a 0x33440a48841011a))) (q (q (w 0xb0c12988d70d3e 0x1134747801d004a 0x1214432847b1a52 0x395c28c412580e2) (w 0x4940bd81bd02fe 0x235c34f8cd10a16 0x7401282c304a6 0x11ec6948071090a)) (q (w 0x5fe208853e824b 0x23920dec2ef1851 0xaf429287c50636 0xf92177c81310ce) (w 0x30a42f9838d02fe 0xe1c11a8e4e82ff 0x8d6012808f003a 0x62c6b78c391c9d))))))))) (q (q (q (q (q (q (q (q (w 0x1494012865d1c2a 0x12e400e869f19a2 0x23c11a830319a2 0x210403c82530d3e) (w 0x11ec2428025003a 0x31aa03cc0711a52 0x34a423d8f5f0482 0x2eac0f084f2871b)) (q (w 0x31cc3388707064a 0xffc36481ff039e 0x12446d8f0b119e 0xdb450b41cf81ee) (w 0x3cd446d81cf119e 0x1f1407b888b0fd6 0x10e423f8489039f 0x219c038852510f2))) (q (q (w 0x3bc464b41e180f2 0x224c2dc8311132a 0x212432e8d03087e 0xc9623d8d2904a6) (w 0x5246cf89f11689 0x378c192830319a2 0x94c1c6808f1e6a 0x10e44248d2908f6)) (q (w 0x14943e280f710f2 0x784416886700e2 0x10fc67b425380f2 0x8b4114865d1a06) (w 0x1b4c7a783c6864b 0x14cc00b84e103c6 0x89c0a48d9f168a 0xc9444c8c870f4a)))) (q (q (q (w 0x12244458d2908f6 0x3dc43c843908fe 0x219c03885250f8a 0x94c40981e1105a) (w 0xe1425d422780f2 0x19741338b8b06d2 0x224a192c5250f8a 0x34a423d898f0cee)) (q (w 0x20b412983251bc6 0x3cd4113807903c2 0xb7c65340798a4a 0x219c2fb81cf0c52) (w 0x5fc18a86d483c3 0x2cfc452417f9336 0x10ec0bf88991756 0x222c17981cf18e6))) (q (q (w 0x19740f0873704e2 0x1b2434a86bd049e 0x219c07b88db119e 0x73e3e2882d10f2) (w 0x58c0bf8fc51131 0x3dc46d88cf0d92 0x204c416887910ce 0x78439b87c5039e)) (q (w 0x219c244847f105a 0x1c4292812510f2 0x34a4127865d08f6 0x149479a852100f2) (w 0x5c2dd83c682ff 0x78c6cf86d31a62 0x27c427084791406 0x9e421986290df2))))) (q (q (q (q (w 0x2aec46b85f705de 0x122443c888b0cba 0x14943e280f708fe 0x6f444c886700e2) (w 0x11ec694824f02fe 0xa8c2908079024a 0x1e4694824f0cba 0x5e2928f350a42)) (q (w 0x19745018bdd0c51 0x5e28e801680e3 0x70a03cc14900e1 0x308444341258806) (w 0x15045668e4e82ff 0x7425c8bbd05aa 0x21dc6b48a3a839f 0x1e8426e8d0a83c3))) (q (q (w 0x21940f08007039e 0xca42e18871003a 0x73e43a852110ce 0x24fc27482a71d0d) (w 0x52426a88030f62 0x1cb437a8f0111ba 0x1bcc07b869b1516 0x14940dd87d30df2)) (q (w 0x5c0e78897110e 0x197421c879283c3 0x15041e28f7a844f 0x94e5af897908ee) (w 0x94c19482271db9 0x36944bc8fca84a7 0x9c619480171842 0x222413cc371184d)))) (q (q (q (w 0x5c19482711056 0x94e00b82530547 0xf142a08cff0add 0x10c426a8a3308e6) (w 0x10e43da865d0aa6 0x1f5216acd110f86 0x37a419482d504f2 0x73c0f0825301ee)) (q (w 0x122a129c525002e 0x3dec47083c50df2 0xca41138edd0a82 0x78400b81cf002e) (w 0x249405b8a8a85ab 0x2b643a1869b0d16 0x1f9c3e1888914de 0x9c600b832904e2))) (q (q (w 0x78400b81cf05aa 0x276216ac2530686 0x1c1a18cff176e 0xb5407780f705df) (w 0x14941298017039e 0xb5634c847484a7 0x1f1421c80f70652 0x78412988790a4a)) (q (w 0x73e2908017039e 0x24fc1538b9500a5 0x2ba446d81491076 0x1bd434d87b11006) (w 0x1f4c07c86f9150e 0x200441085250376 0x9400b88871152 0x96c4514053839e)))))) (q (q (q (q (q (w 0x150476e88f5078a 0x6ee01282271022 0x6ec151834304e1 0x124c0128017172a) (w 0x7866b58c208377 0x94e40288ad0171 0x2de57480b717cd 0x149402981cf0375)) (q (w 0xc7c5f2812a80a7 0x225c40989530926 0x5c02988790a4a 0x18dc29081cf004a) (w 0x6ee1c48b6880a7 0x49a0e7c8f91db1 0xd3406e836d1eba 0x7540ff82b10d02))) (q (q (w 0x10d421d84030d56 0x11d4639852b07f6 0x25cc364870d07a6 0x233c3a286bd0d0e) (w 0x23740b186950d2e 0x200445482f31076 0x1f4c44380f71512 0xda42f78b8c81bb)) (q (w 0x2da44668593179a 0x142c00381bb1e7a 0x3dc54487b101ba 0x221c42f88750fa6) (w 0x417540dd8a4a 0x4cc12a834105ae 0x3dc04341d58cba 0x170c00e81d50f9e)))) (q (q (q (w 0x220a043c329002e 0x5c2e1808703aa 0x3dc08440878652 0x3b7400e8d111baa) (w 0x5c02980dd010e 0x17942198aa6810f 0x13740a8873d1562 0x21dc1b48ef883ff)) (q (w 0x7fc3d081bb16d2 0xeb443287c10652 0xca443941ff8a16 0x2fa41b48bd284e3) (w 0x6ec3cc84dd05de 0x1e620ddc271000e 0x2fa456c836916d2 0x1f0c0dd8f810faa))) (q (q (w 0x142c1d6832904e2 0x374043800703fe 0x21e292801700a6 0xae409982550681) (w 0x21e290808681bb 0x58c46d855712ed 0x223c29287c501ee 0x75444941bb90ce)) (q (w 0x20b40dd88910b6e 0x225c1948053002e 0x37ea0ddc08710f2 0x219c02981bb04e2) (w 0x18dc2908087112e 0x643678f2e810f 0x208429281bb8fa6 0x5c44388a91002))))) (q (q (q (q (w 0x2e20ffc087172a 0x20bc0cf87bb032a 0x45205cc8090fb6 0x1bc2138c7cf17da) (w 0x19742488c11007e 0xdbc5f4403f802e 0x1cdc01f879909ba 0xa6c00d83c51386)) (q (w 0x1ee43e387d51a22 0x2e413881cf0212 0x170c32e82c9094e 0x2e5400b802503fe) (w 0x6e043849300a6 0xd14343856517d1 0xbf47c686cd0052 0x25e40af89bf05fe))) (q (q (w 0x2d845af8ae912c2 0x21ec3e188111056 0x5c249801b0fce 0x7fc0438b95004a) (w 0x1c342198ea88037 0xfe32e852b0cd6 0x151200dc5250035 0x58c34b813d11ce)) (q (w 0xf6426b40b991b6 0x3b642a28a6d05ba 0x1cec09381290a56 0x1be44bc868b0e1a) (w 0x48a093c0f91f1a 0x239c34387131db2 0x2082091c6cd0d9e 0x221c45488010376)))) (q (q (q (w 0x2572094cb95002e 0x90c1e6803d07ce 0xe240c684550142 0x48c797403d8cba) (w 0x16ec3cd8819007a 0x1ee440d8c851512 0x2e5400b880d1022 0x4a408d849300a6)) (q (w 0x2232091c0870036 0x271a0ddcb61007a 0x3d3425881bb022a 0x137426a85c30cba) (w 0x49c1e288f5075a 0x94c3ea4127804a 0x7fe5b08ae88377 0x3d3409384b11a22))) (q (q (w 0x197426d84dd0376 0x9401f84d50686 0xddc011814c824f 0x2d841e98bc90642) (w 0x28cc01e8f8d0f46 0x21ec3f384d50cba 0x5240ff4023908a 0x8c4f8814d9332)) (q (w 0x49c3e18a7d1dba 0x46c0948123007e 0x14c00b865d0926 0x21c5ca801b004a) (w 0x4243e2401b8a4a 0x3e443c882d0a4a 0x212a011c0251026 0x1f1443c87a516c2))))))) (q (q (q (q (q (q (w 0x224c3e2814d0a4a 0x8c44885b70a4a 0x6c44b8813063e 0x21c01280530cba) (w 0x8e1c285068037 0x148400d403f8742 0x4b200dc51d0c6e 0x11d2029c4dd06de)) (q (w 0x239c33989730bda 0x36bc6ba896e810f 0x16ec3c8878d053e 0x2e543b984d50b6e) (w 0x89c54486f5062a 0x1e0c3ca80170cba 0x1e1c29287750f1e 0x14843c2851d0802))) (q (q (w 0xd0464b41098036 0x1e443c6829f0cde 0x3bc24985b70b76 0x6c292878f0212) (w 0x3b642c8870e8213 0x1e1421c812389b6 0x1e3c3c180170a42 0x100400d87950bce)) (q (w 0x4243cb851d0f0e 0xf43be41098036 0x1dec5ca811b0172 0x5c544877303aa) (w 0x1e1c08487950f02 0x14843c2851d0802 0x16dc3c885250eea 0x6c3c785bb0f1a)))) (q (q (q (w 0x124c06e8982807b 0x1e443c6803d01de 0x1e3c29285b70b76 0x3cba01ec1090036) (w 0x16ec368878d02da 0x14843c28ed90e2e 0x1e5c084878f002e 0x1e1a01ec01b007a)) (q (w 0xf600d803d0a3a 0x6c01e851d0801 0xf61b488d28037 0x12e418a8ad90f41) (w 0x219c1818cd1061e 0x6c00b851d011e 0x21dc420801d004a 0x42632e85a681bb))) (q (q (w 0x58c01e41278036 0x21e4447882d0822 0xc5447087170a56 0x17cc14584d51642) (w 0x6a01ec01b002e 0x9ec6a441299ed2 0x325c6d780cf0232 0x5362218bf0825b)) (q (w 0x19742f983871cf9 0x46449b416d8036 0x20f20ddc8fd0022 0x36ba0eac82b1676) (w 0x3b720ffc2d71da2 0xe2c2b98edb1e02 0x2c8473e8d4d154a 0x19743008c371762))))) (q (q (q (q (w 0x94e00d832d002e 0x7fc76e89931da5 0x6ec196825303aa 0x23c00e80f7002e) (w 0x123a0ddc01b035e 0x3a6441642538662 0x5c0dd841310f2 0x6c129801d01ee)) (q (w 0x6bc09641bb8a3a 0x3b7474d8dd484a7 0x3dc00b825304f7 0x193a129c1bb003a) (w 0xc54116824106fa 0x9ec00e80f70547 0x7407b801704a6 0x187c2ef41bb8376))) (q (q (w 0x88c2b68433058a 0x1f404d841d158e 0x4b412089dd0c9e 0x23c0d780170cba) (w 0x42439b801d0036 0x94e00d824f0cba 0x14ac26a828b1da5 0x23cc00d80171db2)) (q (w 0x31ac76e80f711b6 0x197408487371baa 0x3dc129801b049e 0x6ee0dd851d003a) (w 0x3a6c37c81eb1011 0x36f20f5c0f71842 0x2044415831b133e 0xe6a0f5c0f703d6)))) (q (q (q (w 0x20bc18d80190d9e 0x5c404882d0fb6 0xd4412f8f6c8033 0x177c31382a70ac2) (w 0x10cc17582bf0bb6 0x1a5c35e897308ea 0x640b188db0d2a 0xb2400e80f7002e)) (q (w 0x6600d85f70cba 0x38d4175843305a9 0x644088a7d0636 0x7ac2fb80f70cba) (w 0x6c00b801d0376 0xa9c71980668033 0x10cc17585df0c52 0x1974339897308ea))) (q (q (w 0x94e00d85f7002e 0x7407b88db1ba9 0x20446f2839a84f7 0x94c366869704f6) (w 0x6ec0f580f70032 0x6628e8017003a 0x224401e8ed91181 0x233c38680570b6e)) (q (w 0x29f464288db02c6 0x3da4798801b002e 0x93c32e87370aa6 0x3b64769403d8036) (w 0x236c467870d18d6 0x16046ea80171dba 0x197439b80f7007a 0x6ec0f5824f0032)))))) (q (q (q (q (q (w 0x147400d8017003a 0x23c19681fe8033 0x118a02bc01b007b 0x8f40ddc0110232) (w 0x7fe00d808f00ae 0x197413dcf710231 0x6c11a80dc8563 0x6bc151812c81bb)) (q (w 0x7fc15880dd01ee 0x31aa06ec1af011e 0x16d476d8edd1e02 0xcb415a830f0232) (w 0x46600d808f002e 0x4b6616823709bd 0x46409683310375 0x3dc00d8e4f011e))) (q (q (w 0x46606e81af1c9e 0x4640ddc29b0169 0x37628e801901ba 0x129423582bb01b1) (w 0x1c43ef82110a1a 0x46600d865d18ee 0x25cc2b98c2114f9 0x2a2c1e286970d1e)) (q (w 0x2e9408c814912ee 0x9400d80170a82 0x72406e811b1bd6 0x30aa08cc1af0032) (w 0x345c74186e700fa 0x6c00b81190a82 0x3b4a08cc0dd004a 0x1bd426a84db1766)))) (q (q (q (w 0x6c00b8edd18d6 0x3746f580250032 0x7fe14f86e68393 0x3b7405a8c2b00fa) (w 0x37401280170392 0xa0c5c541198232 0x464116865d04ce 0x37628e80dd0032)) (q (w 0x23c4c1827b0e6d 0x93c32e82c30212 0x3ae431341098036 0x5240388a0308be) (w 0x11d437c869b1516 0x19742fb8abb0866 0x37ac012801b002e 0x27844558da88233))) (q (q (w 0x77a0e4c2670cba 0x175466883610292 0xeb40e485610c4e 0x15ba0efc2670cba) (w 0x2a2c1e28697146e 0xd840a482a712ee 0x268a11ac65d0a0e 0xda41c284bb13e2)) (q (w 0x32146ff81df046a 0xce414d826702da 0x946f581190e6e 0x6400b865d0212) (w 0x6bc00d80dd049e 0x46629f850a8213 0x3e720b6c53f13a9 0x32140a483610636))))) (q (q (q (q (w 0x99c14d82b30506 0x464012816d0e6e 0x37412780190cba 0x6628e81090036) (w 0x6206ec1291295 0x36f43dd40198a42 0x1bd437c86b9135e 0x1ee4249831b16a6)) (q (w 0x1f0421c87c5007a 0x33247b489c6807b 0x426292801b047a 0x1ee418d869916a5) (w 0x1f1421c803d0212 0x1f0428e85211c36 0x6400d80170a4a 0xf42928d10807b))) (q (q (w 0x1bb40f1403d8032 0x94c3884109970e 0x49c3ea84931db2 0x5c32e87370c9a) (w 0x1f0400d824f0f8a 0x14744e38f69138e 0x6c01e85211c36 0x149468880190a4a)) (q (w 0x6628e86370032 0x1bd201ec1d51059 0x1e5a08cc7c51496 0x1bd426a84db0e4a) (w 0x6c2aa80570926 0x643c287830a4a 0xedc3b94057802e 0x135426d84dd0f2e)))) (q (q (q (w 0x15cc3c885b70176 0x154c3bb801b00ae 0x5c00c87850f06 0xa7c7b4878a80af) (w 0x15c16980190036 0x15e00c84010f0e 0x6c07787ff0925 0x1c0429080568177)) (q (w 0x37400d40578032 0xfe41e4842081bb 0x2b1c00584a500fa 0xbac2198c9108be) (w 0x2dcc05d8e351a9a 0x19743ba80dd0bee 0x642008783002e 0x6c2b98057049e))) (q (q (w 0x1c0400c82d30a4a 0x5e28e85210032 0x1c400cccdd0dcd 0x23b443c401b8cba) (w 0x74775803c80af 0x157407789d70caa 0x227c16b8fd10aa2 0x10746a989cb0b8a)) (q (w 0x150449a8f7b04b2 0x5c32e824113ba 0x89c01e40bb8a42 0x20ec46c8809020a) (w 0xf6012882b1dd6 0x5240b881a11689 0x164c0a88b4481bb 0x37413f8dc30f62)))))))) (q (q (q (q (q (w 0x99c7a08d650576 0x41421c885f039a 0x19744c386050906 0x152a06ec0250a42) (w 0x1be421b869b0b4a 0x197461082271512 0x339c5584127804a 0xaec6e1814902e2)) (q (w 0x335410382ac8253 0x3d041508af50db6 0x49c07781290fb2 0x374292865d0706) (w 0x1504707803d053e 0x20340338821002e 0x9429088110872 0x361409141278176))) (q (q (w 0x208c09385b28247 0x204440d84390246 0xf414f80dd004a 0x2ec2a08e0f0a42) (w 0x25cc043817e824f 0x1f7c2cd8c768253 0x6c4295814909aa 0xe0c32e86970e22)) (q (w 0x31dc13f821082db 0x1c44295816d13e2 0x1a5c0d881490fbe 0x6600c817f8cba) (w 0x6c45f3814900fa 0x49c08281290d2e 0x9432e829f01ba 0x2ec01e85411c1e)))) (q (q (q (w 0x120c74e40dd8a42 0x337447e41279dd2 0x6c46d681490472 0x49c094869702fe) (w 0xf406e8c850a8e 0x2ec01285411c1e 0xf629085250cba 0x97c32a8c6f0225)) (q (w 0x9c4e585510aba 0x24d47bd85c5083a 0xd0c120865d0a82 0x1484255860502c6) (w 0x37603e864e8177 0x2ee25580bb024d 0x11dc4448f1f0df1 0x157407786551d36))) (q (q (w 0xa6c37382d70aa2 0x132c2e283c5083a 0x19742a089351ef6 0xd0c12084ab0a42) (w 0x7562658d7a8343 0x2ec0d081df8a82 0xfec5a240bb8686 0x41421c81631152)) (q (w 0x261c30284830902 0x39b434b41a18956 0x89e1558439120e 0x12ac4c38605020a) (w 0x1e6c2488822846b 0x206c21c8be30246 0x2222091c811101a 0xc74554890f0922))))) (q (q (q (q (w 0x4a444388450d9a 0x197409181051d36 0x106a091c4ab0686 0xa6c741423d8536) (w 0x48c11e81051d36 0x150414f823514a6 0x2ec25585210a4a 0x153c4414123807a)) (q (w 0x151c74d8a7c847b 0x12ac05d8123024e 0xf62908525007a 0x20b402b8c6f1131) (w 0x15442ae826d0caa 0x171412f889f1fa2 0x107475588931396 0x224449a8f7b0b6e))) (q (q (w 0x5c32e82410a82 0x2d1202bc8490a42 0x124411789e309aa 0x2ee42488791a06) (w 0x367c3ef827f0449 0x22642f389570f4a 0x10e4424865d0176 0x219c409810510f2)) (q (w 0x2ec14d8de28177 0x20b411a8e9a8177 0x224c14f8a530176 0x15044488e0f0b6e) (w 0x21e402b8813020a 0x148401e8867112e 0x29f427b8f30807b 0x3bc00e85c91ebe)))) (q (w 0x90464b8c2d1c1a 0x15e29080170666 0x2ee03381fb1909 0x31340a48e671689) (w 0x91c01700e2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1728663),(1,131956093378672),(2,131956496031856),(3,12550856839),(6,12080783499),(8,98967590600851),(10,5829828732011913723937),(11,1826968),(12,172790534095480300729624922071130882588475220312838636680312512534),(13,75263860491747875710255246),(14,1523798),(17,6899861498672421486706),(18,1491030),(19,571984519952776809394708144154),(21,136904701649097),(23,15385102504420222361626),(24,64080374224014834150809739),(25,7505115550092362133623752429551632),(26,8597025012095827361942),(30,74961924220797982439899167),(31,8375664074963968802930),(32,12214255649),(33,8855450546118566215735),(34,1080987066475348001),(36,27506087995559712257204246),(37,175929980952608),(38,131952066846832),(39,69288159443515199456957103638206169105),(40,708176664100139236426242064415),(41,3712052368799850131090194296971290),(42,1135029166519304307),(43,75264155671176049873649695),(44,1414163272303001611),(47,8302034751047253639325),(48,999886538988003467),(50,14899568779),(51,14564114486),(53,931007081019835621766788350008),(55,122059549188235),(56,9187482970184066965658),(58,1139534413803233425),(59,61964384938171274156474513),(60,9187482970184066965531),(61,55617339620464475131609119),(65,1139547061341700301),(66,3578934090167539179542),(67,127243907144467899847467030),(68,116561924391106),(69,5030631847934728502655163365056538),(70,704545),(71,1499271),(73,13557293201),(75,1008893737504464929),(76,1139534413803290777),(78,127005002817671),(79,75566387144096309264662698),(82,10738720922),(83,1117015862554853409),(84,34758794281953104350126102),(85,1121520014421336178),(88,123707273224246),(90,1966310),(91,214036185039945394703035726201010019436605648744423446),(92,164715609056293214607369159134857245483030),(93,136904701296694),(94,842273747176202390),(95,1013431425616298014),(96,2028471242300489109506482273075206),(97,8458383812525527414428616496734239),(98,1441184320042803225),(104,36573216047057574356574222),(105,15100805262),(106,47521929330456864863798118352574136337),(107,4462657536921223530864991035064458),(110,101716906524687),(111,1349350269887736214376939605601358411091664922),(112,127558852821161),(115,86745039725303814443991066),(116,56523960509000859153277068),(117,73752592536779443454320793),(118,534854175943384603354314457224),(120,15503769769),(121,1139534415481421978),(122,67101544921795899539177610),(125,117570065252510226595323919),(132,56826809262115181792102282274938617926),(136,9150621010532305518689),(137,1135043460572610649),(138,337599988517125335278917836081066196328474),(139,116012235710610),(140,343041848662144466223976261182881133740054),(141,100066162573463),(143,98968060395688),(145,22747106060813929733228421527562590205103288082454),(146,37480390175752495332655132),(147,9150666047622319120471),(148,1042420474522404676952757035030),(149,27649310752),(150,9187320823005027139756),(151,87971601817753),(152,1139534415615557826),(153,1085494516138827890),(154,604180330333784201347477020825),(155,9187320822454533054599),(156,15100747921),(158,1349350269887736214376938461898709597021224982),(159,131956831862838),(162,7969808679346279465096),(163,1008908581581832225),(165,4612095886679368531997),(166,9224493557421503586418),(169,76473265944722270825103475),(171,10201391128),(174,1823976541990764550),(176,9664471073),(178,143611321533501596293037899782),(179,1080950779504500769),(181,7114334241),(182,4683500894502778493212821028325793338138812438),(183,940939013525403961419945697309),(187,9150666051479267770566),(188,122060623421575),(191,314301775601389843105891024831410791163492249228271638),(192,10552217703737335218207),(196,76473782462581676963217566),(198,9334926302439617380466),(199,9003029044096224927858),(200,963203790936997240536834424849),(201,63145470000320874737957369572219117600),(204,12618117929805699014681),(205,1085497268072366281),(206,252219173399379990),(207,554663030919919810375934492727),(208,528159444072965375772687990017689989152799),(209,9150404802563201769505),(210,1121520016837673154),(211,542278190656160757165270925459),(212,1841990940500246534),(214,102266192576654),(219,26297162157915291007500302),(220,1040434329803808883),(221,1884333),(222,76473745573595479367024754),(223,252219173399379982),(224,8265123215508995792923),(225,307039356319764441765379637276),(228,67404772622484425011150962),(230,136351992594552),(231,37782510941183409924800544),(233,34758794277436860137676822),(234,74962256293718160636829811),(236,1008908581716049953),(239,9150666051476583276659),(240,284753715345052498620337020950),(241,1747451636638908488),(243,36888957269950662928530207733656772630),(244,9150566931048664883227),(245,4422025862301046253849942012715033),(246,1135030262003892257),(249,909815645885104272),(251,104576695600647841765367834),(253,136905372786904),(255,132503232151694),(256,1769969634775760968),(257,127005942538291),(261,594277112176903336191318024217),(263,2535578531065187558732224071467034),(264,94018043199622),(265,37783211944481459865616416),(266,873790146729820294),(267,131951194357894),(268,873796743799586950),(269,124804368777350),(270,1751918947952836614),(271,14905419600110310195234),(272,1013429226861772953),(273,873793445264703622),(274,873797843311214726),(275,38386042487613586415646148427103068182),(277,1013430326775996573),(280,69822255308809562913390622),(285,1040448075846967490),(286,594277109778700493727029714976),(287,36272091640008665385730100),(290,842266599142613106),(291,69520097636385747455000710),(293,15237573608169932406810),(294,792358098925205037348993556512),(295,1121518917392867442),(296,23021327191843674578831276769884886528471249674272),(299,128106460790951),(301,188574364598297),(302,128102769434758),(306,75264635128894884081246356),(309,1121499123834839191),(311,102266125508746),(312,2765619111915277234458521728874431117750108247),(313,284758249185828961997027688479),(314,960679253107103762771666534417),(315,10201473048),(316,37783396492985339040170016),(318,87971601817739),(319,9224214309501433757843),(320,16846266539),(323,9335183041708808675494),(324,544755278406032920444406988938),(325,1139547609687761010),(326,9187491980132570366109),(334,123156645003297),(340,11585118260682304167978),(343,15089702383366206349318),(348,100617462112370),(350,102816485367922),(352,136351992373368),(353,102816619585650),(354,100617327632498),(355,1098981675721973874),(356,1126007121710071922),(357,1794235),(358,819754100241612915),(359,1126024162059640946),(360,1441218405239021600),(363,127005875413142),(364,14020966716625668972576),(365,15053106169082507141192),(368,188569935413273),(370,9335065933273478987933),(371,4464634540573118103584),(372,552187150915266642607279931543),(375,842273746236653598),(381,11437499272096421175334),(386,4464634540573118095392),(388,626473226929687867000272519362),(389,995415927595483293),(392,1035951069798907993),(411,76473745587110128620609650),(413,139104932905062),(414,777520041661659231325398646810),(415,3383667),(419,9150422796064212107291),(420,139103724904669),(426,1794162),(427,9187564043225642893426),(429,8855504620655008465011),(441,15503450247),(442,53340344482982234131238060359843840022),(444,15089999657227509891106),(445,15052993577442018517068),(446,644045535187296278),(455,9187491980682326179997),(456,1254459670602641915910),(457,87971601784967),(458,1414162721943052317),(462,16846184635),(463,1013430327178756290),(465,80273610948721),(466,131953677172794),(469,1121515617918664857),(471,32040223946946570214768650),(472,143617366974359995321851920390),(473,1117024662070820966),(474,15436832973),(477,9298280541962477576307),(479,9150670554528871039174),(480,1121523313359126711),(481,1139532215182966941),(483,1468229558448218118),(485,981871589849776161),(487,126458737017032),(494,644045535187296282),(496,74962293196215708750135464),(497,9335092953221707653274),(500,8855279414832968810608),(502,309515236545922659105659748386),(503,12765628834200420605963),(504,4125806661722910743014263376384913609589063714),(507,1794187),(508,119860459298954),(515,122060623421638),(522,138554640236685),(523,26599578080260235488075790),(524,8523413687182512545930),(525,819754099772031030),(531,14899765390),(539,1116992773615460380),(542,213862125977699),(543,139104932995288),(544,12470512453668838203410),(545,120410819158130),(547,1017933924591100018),(548,119860996235379),(549,842273747646120104),(551,119860928594035),(552,846853145309220564801958363154),(555,37782289436121743336136726),(557,1080949679992348689),(558,36574249064727902658232346),(560,8302034738949739716753),(562,552187150878341625964605456540),(563,871585956698595177194806755360),(564,18136064199188913963876374),(581,846825948315481241548315213846),(582,1080944184515412080),(583,837770698042974323),(584,76473782548139624455643293),(585,100066162573335),(586,76473819441644816049496094),(587,98967590625448),(589,9335174024612338540658),(592,131953476337832),(599,139103322202307),(605,554663030772336848386302378015),(606,981886983817388059),(609,139103657795805),(610,1017936123883069554),(611,1022419932166848682),(612,6863017558367844589683),(617,1139531664151781490),(620,623997346814016412033836171378),(632,13288718411),(634,10469253151),(638,68725987016733),(640,9335169526510470668403),(641,1121520016971997387),(643,846779545558401138),(644,1013431425616593053),(645,1017933375104016498),(648,8855256894083166822423),(649,1139533315029967005),(650,41875225666782005104206695762565955729),(651,1135030266232520860),(652,842273746773524594),(653,9335151504415446753448),(655,10671538315),(657,986391133402873998),(659,10589417435012027039759),(660,124824800856404757194203143),(662,75264524637605818181157058),(663,6490975257729960970378613618901014),(664,8228090128972100378763),(665,26297162157928485549760538),(666,5030592233855168493473991294713886),(667,8302007720652993462429),(668,4243021385370123370522),(669,12483747975),(670,12802558334100885135386),(671,1884387),(672,1859699),(675,1080963976730959895),(678,8486502175290533290081),(679,4464621025927757226016),(682,136904768463029),(684,1855619398133170208),(685,69518990575008656518766624),(686,103916131229862),(693,1044962122311385286),(699,107212988153889),(701,1099004767882682482),(704,9335174024063052259442),(705,36890539555423013664474058918764658803),(706,16174710963),(707,16980361330),(708,1117024664621220008),(709,175925551767584),(715,103670001262959567227519008),(719,37783101318056363772248104),(721,1080947483117223969),(725,16913399932),(726,10670530583),(727,8264952087524081336353),(728,1035947771734081670),(737,544997683224838176),(744,126035128862779262621941786),(746,134705409581170),(747,76473561124172989071786152),(748,1013431426891710658),(750,15503999145),(751,1126034061355532402),(752,9187564036076602826866),(753,1139534413803282585),(757,6973711533059362496566),(760,38094624035527350563450348921659253937490022866961),(761,139104933027954),(762,136905641074802),(763,136905640812658),(764,126458870874145),(765,139104664068210),(766,134704470073458),(770,9150593986729276547159),(771,1135043461982617715),(772,1135043461982355571),(773,626472622134502461034737270899),(774,1135041810500321395),(775,1080985966963720225),(778,1121498023584948377),(781,1860004240370647062),(782,9150598470542459920441),(790,47688224791941319975341748846529298454),(791,16980598898),(794,16846119026),(797,1135045109437907059),(799,4868063064938717061584215869743130),(800,56217116895141981537427482),(802,4868318102952823195198354429837343),(805,121510666330227),(806,9335174030106943537182),(807,101716906524814),(808,299616250035522572343992311830),(809,123155906437153),(812,66497856869814173953056908),(813,72543850833281343355224119),(816,86871083139105),(817,14698143883),(818,127006076387463),(819,123155772473377),(820,14315123789751604543522),(821,2787879007111427352131119049083410378859479062),(822,9298167939323382153304),(824,15089887040847405711394),(826,3514655),(828,11843201539279130345503),(829,12765583798204147130397),(831,453123836704922919987373670431),(833,8264852994036614610977),(837,3547417),(838,824242854582894622),(840,3514653),(841,1622175),(845,3547423),(848,126453636219014),(849,34760011924706101771714630),(852,9335151500016058122428),(855,4868238865723254535751849076211744),(856,1085469776858677306),(858,26296202859679909463449614),(861,3383611),(862,3416379),(864,34760011924706101771681818),(866,14020088512500852293692),(872,3547457),(873,3187015),(876,15436529718),(877,1004406083547275403),(880,711649014735487006),(883,98967590600846),(885,15101296729),(886,3187027),(890,284755528881373903497283764246),(891,3514711),(893,1035908187906162790),(895,27808651491856696322809878),(896,15436283928),(900,644047734210551830),(905,3514721),(906,1080944184179867760),(908,1116972981198831736),(909,80273610948714),(910,75564763632450092364177547),(915,136355079839911),(916,102265722724494),(918,3416435),(921,10588822942266880737311),(923,9224353920541133176946),(924,122059213955211),(926,36574286124867380446691360),(931,12080783502),(933,3416445),(934,76171477306276166877380750),(936,1818819),(937,86871620321313),(938,86871887847454),(939,43223710147101425825742879),(940,123155504037921),(944,8892393559568301883424),(947,7859263322892843270280),(956,14899699826),(979,86871887847452),(983,1843395),(996,10604478497),(1000,1139547611030061170),(1004,819735405792378934),(1006,837749804301860922),(1007,9224214310050988122227),(1008,1441184320109936669),(1009,16107405340),(1012,981864992377716826),(1014,1008886590141939808),(1019,27808651527870649867649038),(1021,56826191963904516446953612),(1022,626472924403049035414726164632),(1025,9298276029017134923869),(1027,1135006073687965820),(1031,284753715308082447079826571286),(1035,1013431974969450649),(1048,837768498281513018),(1052,12618550327599749095446),(1061,86441553801710807428620317),(1069,11807051216545395441694),(1076,131956831649820),(1086,126456388042891),(1090,37783212025546253090938909),(1101,131951596347447),(1103,12080996520),(1105,846816880043695580120248672326),(1106,11585118278274758623263),(1111,16107610256),(1112,126451958161497),(1114,134704335569011),(1124,76473782579684614801621107),(1127,3383583),(1129,2213861508018545573910),(1130,11437373169657520209951),(1132,1116994974383554617),(1133,10551947470165694996502),(1135,14899822737),(1136,29058596896),(1137,19260702752),(1139,3449209),(1140,3088705),(1141,9003006506854553919602),(1143,1121520015293784209),(1144,8486484160886587252763),(1147,1080950781651984414),(1149,129361814882669232803545114),(1150,98967590600871),(1151,132503702003891),(1152,14899437707),(1153,11437526309087280939033),(1154,8855419025868775497821),(1155,86441553801713007995387935),(1156,86441775180671684450902047),(1157,1080949679992578107),(1161,14898749455),(1162,138004884168818),(1163,16108011627),(1164,10551947470165694996494),(1165,123155906691105),(1166,8191345281052122964082),(1175,126457260597382),(1176,123709823869088),(1178,127558852821175),(1180,270233571908829198),(1181,16644882552),(1183,1139513522008596634),(1184,265729422391386126),(1185,10738720915),(1189,9187564043223227007144),(1190,4612231017210325499933),(1191,3383643),(1192,29319845736440270149992480),(1194,2580767),(1195,4612208486017445126173),(1196,1134987379708313724),(1197,6862904954082770862138),(1199,8892375600152152965314),(1200,3383607),(1201,4464634531777025081376),(1203,247718872373993494),(1204,977334451627851808),(1205,2810167),(1206,16926990787607296603275286),(1207,9335178522162168692904),(1208,1139543211976966304),(1209,3449175),(1211,26599578080260235488083990),(1212,3383639),(1213,1544801199621603384),(1214,11409891467),(1215,819742004003135622),(1216,702619822093230107),(1217,127005875388566),(1218,8523395681581841006734),(1219,1117015865104736310),(1220,299616249703454172813558284317),(1221,1117015865104793657),(1223,136905372663977),(1225,2535585955985303265378411156332566),(1227,15975272211238770434074),(1230,16980361403),(1231,20871315488),(1233,436899747295887392),(1234,3209999211993493659677),(1235,999886538987978891),(1237,10671571094),(1238,50478224155869445255217178),(1240,16980361435),(1241,2048225),(1242,3416411),(1245,9298280537558256320614),(1246,12765664863547799822362),(1250,67100622273804803150331930),(1251,16107421726),(1253,127005875323022),(1254,10604388382),(1255,8486484121853924925523),(1256,138548934582331),(1257,1035930179346415677),(1260,6125030681486037565470),(1261,4464503917491890946073),(1262,15503745190),(1263,252219173399347214),(1267,1966183),(1268,8486340030308973068315),(1271,842274297670213779),(1272,1135030266030686301),(1274,127008492339335),(1275,4612208495361817772064),(1276,4612208486565724749856),(1277,3039543),(1278,13651113095330942828587),(1279,139105067204698),(1280,14899404935),(1282,15237960912789815353375),(1283,69822218266648745949265946),(1284,6899793937529641377825),(1288,9298275992726473170974),(1290,37222116291050888817349565011710836872),(1292,136346555850807),(1293,13651153631026661179442),(1295,14698143858),(1296,102265722617994),(1297,136349642858551),(1298,270248416054083610),(1299,999901383334609038),(1301,37782879880561336984756250),(1303,175929981067296),(1304,9529810983),(1306,1080987066475610142),(1308,136352528539703),(1310,2213861520664204410902),(1311,1139548157295632477),(1312,76473782579687361432887411),(1313,11585073225236054728730),(1318,16980385906),(1319,1819510327235371014),(1320,1396207697464320022),(1321,132506655146185),(1322,14899961970),(1325,15033311328),(1326,104577839258251313914986555),(1327,842274297670320242),(1329,139103724904664),(1337,1597599),(1341,1562782060006227994),(1342,16107913306),(1344,122060422086854),(1345,15101149319),(1347,29319808829440772280672285),(1348,3579078226246335963158),(1349,10551929440923711389721),(1351,100617461899411),(1352,175929980878873),(1355,138554640236748),(1356,1441220603993653277),(1358,15101149382),(1359,138554640236765),(1360,1126034609567867050),(1361,10551803340134145040406),(1364,11806479223651947700256),(1365,12765709902292852490266),(1366,11409891470),(1367,1562802403186245664),(1368,29319845736440270149648410),(1370,32039338462675541940060166),(1372,986376289995956366),(1373,1121511768487010418),(1376,12987052816778924843040),(1377,16926990841650492131721238),(1379,26599578134303431016497166),(1380,126035128903319903525101618),(1381,26599578080272879938953242),(1382,1085494518957400233),(1384,9187527987483609186358),(1387,1080966175620202557),(1388,563003285641297949),(1390,1121530462130856089),(1393,123709958094937),(1394,1544764912113598486),(1396,10551929453568162258970),(1399,9335052420824926757018),(1401,9039909001650465210507),(1404,1121530463808970968),(1407,12765561280205473407007),(1410,1121530461929537689),(1414,1126023616599269491),(1416,15101296856),(1417,136905372827879),(1418,75566202636120976365076594),(1420,1654943),(1421,15101264032),(1426,70126220937816629493055603),(1427,1126003273486385299),(1428,9335133487815766483058),(1429,1013431975707648145),(1430,123155906789409),(1431,8892393559566422835232),(1432,10551947455322220896270),(1434,127000640020519),(1435,981886983818403975),(1437,309519770017737215563647942678),(1438,9335133487815699374194),(1440,74961702688698230177996858),(1441,37783396492986989851140125),(1442,27808651527870649867649046),(1443,126458737000587),(1445,1121528813870399654),(1450,15101296800),(1451,8338887703498350567538),(1455,226507515756569),(1456,157788039020569),(1458,7158183480144126066802),(1459,12765709898993713274909),(1464,1558357077675171922),(1466,132503232118890),(1471,111838699131638170830815282),(1474,1040432130579177622),(1477,75564800543959236167942259),(1480,127008761258150),(1481,75564763627946491797192819),(1482,136351656902713),(1484,1121528814004248735),(1486,138554640228553),(1487,711652309847171095),(1490,136904701657289),(1492,1103481976277581939),(1493,1441220604195176480),(1495,175930249535520),(1496,1139547610493149365),(1498,1004418178309595250),(1503,9298280537012527595635),(1505,4612122918174683783200),(1506,75264524642054433703157792),(1507,1116992773749678110),(1509,56524034345510701504708722),(1512,87421711761553),(1514,126458737139914),(1515,1013431976647196829),(1516,139102919434355),(1517,1126003273486229651),(1520,103375185313602399407587400),(1521,29319808829438023770046493),(1523,10551929453568162258958),(1525,9334894774494520754291),(1526,8855419042361449373723),(1527,127008157278374),(1528,9224493557421100908658),(1529,138554640236747),(1530,9298280541962209165506),(1531,23689887776),(1532,136354476007629),(1533,8191268687422998847627),(1534,108862389870731),(1536,69521425964104036237033606),(1541,37783174879837282938126358),(1542,127008761110663),(1543,127558852329607),(1545,552187150878364148909873528946),(1546,102815478571147),(1548,1121523315305160857),(1549,2072795),(1550,87971601793174),(1552,12618090910408166268950),(1553,12618090910408166268998),(1554,9150598492536517689496),(1555,37783396492985339107278880),(1558,1121499123901980838),(1561,175925618794525),(1563,1139547609419407541),(1564,1040434330541932691),(1568,1121530462130839705),(1569,139103322202328),(1570,76473782584190963208102093),(1573,1121515066619011186),(1575,111611974123661),(1576,9150593986731289845789),(1578,4543794589073271407305006783791240),(1579,1008906379672862737),(1580,4612122917624927969312),(1581,126454441189409),(1582,6715331001493094449206),(1586,1135007172124975158),(1587,563009333223710752),(1588,132506184826913),(1589,15436873824),(1591,562982391833165850),(1595,1126002723327918234),(1596,1855515485828022301),(1597,15237528551280588808214),(1598,873796744135131270),(1600,8486340043503045820550),(1601,986375739837407374),(1602,16107618358),(1604,12214657078),(1608,119861331779730),(1609,1035927981263011974),(1611,127005942538390),(1612,873778601589293190),(1617,100065759912075),(1618,7158160946752423837834),(1620,1135039612148326542),(1621,8523377644635154538519),(1622,121510666264714),(1624,126458401448070),(1625,8191075032089131860107),(1626,136905372827849),(1627,12617969311018801094687),(1632,986391134678106271),(1634,1085493966114455654),(1635,56826413423925238221193362),(1636,810742502202261534),(1637,15503966343),(1640,1004405533187612826),(1641,136351858450599),(1646,137451504246938),(1648,1013397337601654926),(1649,837748703112208442),(1650,8265123232005697019962),(1653,87421510402183),(1654,9187577554024525258919),(1656,56826413423925238221193367),(1657,999901932754788494),(1661,9261310487122358526118),(1662,132503232036894),(1663,100616522416158),(1669,436899747295854624),(1672,15436333086),(1675,136904701657257),(1677,15101149329),(1678,75868581678507264946225286),(1679,34760011924705551143452694),(1680,1116994972370542650),(1681,9150404799260976144438),(1682,136904298455193),(1684,136354475475033),(1686,8080547694432385982598),(1690,126458401448087),(1691,12618469225971206258775),(1693,1049465171913851014),(1694,999918977533722762),(1697,752188558744305798),(1699,123709756276893),(1702,123159866613912),(1704,85222285762590),(1705,9150666051479267508390),(1706,48059413533646333581647904),(1711,9799065630),(1720,9224385467731911721114),(1723,5387097863744826253409),(1729,9150566931049000927325),(1730,9150404784419448447030),(1738,6899906541816393212058),(1739,6899906537418346700947),(1743,8264983604474263158880),(1744,7158160953350030549130),(1746,309521584070549423609117614102),(1748,1126002723126616234),(1751,127005942538418),(1756,1040433780786249887),(1758,11437499272096421175318),(1760,1121521114201645228),(1761,1139513522210095258),(1763,86446239720617418101612566),(1764,98967590600810),(1766,1126003273486409875),(1767,1116992772810154000),(1768,828762948898177171),(1770,15436562490),(1772,132503232118923),(1774,87420973432966),(1775,1884355),(1776,83566574952471),(1777,1008905284121591904),(1779,86445058993852977741291542),(1780,837756402310529047),(1782,1035926881885814886),(1783,11437373169657520111647),(1784,284752808613717738307371589654),(1785,1441184869798633497),(1786,131956428595296),(1787,16107962464),(1788,284752808613717738307371589657),(1790,4543710409148386094868209466605594),(1791,15503540359),(1793,1117027412326547608),(1794,72846488039973085749116960),(1795,7158165463545855164550),(1797,1040432681274515591),(1798,6863017558368784269427),(1799,15503999111),(1800,1117024664487215287),(1805,14966013982),(1806,36573585126071830688751648),(1807,1035949974717407436),(1808,1121528813870317752),(1809,981884780364947479),(1810,10671579275),(1815,11843201539279130247199),(1818,1121530463808970936),(1823,614090803558139176332473483398),(1827,1085497817828180134),(1831,1884246),(1834,1121528812863299737),(1837,15533207915303583539255),(1838,1884329),(1839,6973711525362110013470),(1842,1080962878159519856),(1843,1135026959979126877),(1844,136904701403248),(1845,1139547611097522381),(1847,12618550336945597931607),(1849,10551803340134145040398),(1851,10551974491763392094230),(1853,552187150915266642607279931538),(1855,1080947480969617441),(1861,9298275991627162722397),(1862,9298239962829606887517),(1869,284753715345052498618726211606),(1870,16643981425),(1872,16644964472),(1873,1139548161054736572),(1877,127008761110697),(1880,123155503726681),(1885,131956832157786),(1886,131956832206944),(1891,83571004751961),(1893,136354877866097),(1895,7158178974346951868550),(1897,16913318012),(1899,1135030259722166361),(1900,12987070831177367224352),(1901,15436316700),(1902,15436824666),(1904,873796744135172230),(1908,1117024664016519257),(1909,1117015865373171770),(1915,1008908581313396769),(1917,100615985512595),(1920,284755528844466903997535723542),(1924,102262702350425),(1927,123152416120863),(1932,26297162157928485549760526),(1933,25300500512),(1934,123155906379809),(1935,238052656504864),(1936,981871590655082529),(1940,270246216292581401),(1944,16107651130),(1945,86871888822305),(1946,123155906756641),(1948,1135044011470151901),(1952,873801143523885190),(1955,1080987066341130273),(1958,42041906513829067936818363806534336534),(1962,9187564042676491477209),(1965,37782289436121743336136718),(1970,86871620378763),(1972,136905372786861),(1974,873796745410429074),(1978,36574286124867380379582496),(1979,1080987066072694873),(1981,127008761233591),(1983,824258249557745814),(1984,9298167939323516395550),(1985,284752505349182113926925770781),(1986,284752505349182113926925770778),(1987,15827824379233628250182),(1988,12765664862997775466522),(1990,12618009843414642122777),(1992,122058274341035),(1994,136905372786883),(1995,11437499272096353927190),(1996,27506087995559712257204238),(2004,119860392173706),(2007,8191340759862054477959),(2009,819742001720664094),(2013,8043465012764586795031),(2014,7505105637502890508614596360028190),(2016,1117024661197946937),(2020,138550948626493),(2021,15201252107413974097952),(2026,8486322015906839584791),(2027,11409670183),(2031,138004884422877),(2033,16980385979),(2034,9150296712869919252510),(2035,157783878271005),(2037,126456052400287),(2039,999885988358791199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x399c1c289811689 0x37241338beb1716 0x9421c865d0246 0xfa44828b448247) (w 0x32462a422f8292 0x33440238385019e 0x1c5473280951b9a 0x8bc3ef80710036)) (q (w 0x7ec79881230b6e 0x2e9429085250cba 0x4142a08d171c1e 0x15c01284390176) (w 0x20f200dc017007a 0xeac4a585a902fe 0x345c7ca8f691626 0x1c623d80170a82))) (q (q (w 0x52403880191e61 0x136c03e869b0362 0x1bd456386f912e6 0x10e400d847b1842) (w 0x345c70785210cba 0x9405d81050a82 0x228a00cc03d00ae 0x11ec0bf83c512e6)) (q (w 0x15cc0fd894b0ace 0x644158a7d0536 0x345c70785210a4a 0x9405d81050a82) (w 0x2c9200cc03d00ae 0xf142aa8acb0292 0xa6c2b3847b1bc6 0x16dc449857303f6)))) (q (q (q (w 0x2ec00c882d1122 0x150468b8057004a 0x89c53e4019807a 0x942928c850a8e) (w 0x2b94451401b8a82 0x19c1e281050556 0x7ec2b3823308f6 0x6400d85731696)) (q (w 0xf402b80250a82 0x276200cc5210a4a 0x5c12082ef021a 0x396c388401b8f76) (w 0x13741e28ac10ace 0x5c413f403d9312 0x1b6c664822500af 0xf43cc8e5f0536))) (q (q (w 0x19743dd801b0f72 0x383c70d87c10f7e 0x150429289c7053e 0x316424887d48037) (w 0x2f8c3cc87bf19fa 0x15044e38a530036 0x1f1432e87d30906 0x643e08e1b0872)) (q (w 0xccc1e0401b8a4a 0x41c02d8164807b 0x1a8c27e8bc501fe 0x3e043ea81190d82) (w 0x257c2b38c45078a 0x33fc23d80670756 0x2e945a581fb0ae6 0x386c00d8541138e))))) (q (q (q (q (w 0x1efc3da87c50f82 0x5c32e85210032 0xa8402240198a4a 0x6448d8f1d0b6e) (w 0x4147cb40198a4a 0x11600187148037 0x120c2f383710425 0x5c197848e80b7)) (q (w 0x120c7658ee880e3 0x2f1c2e187ce8177 0x10bc1c840cf8fa6 0x4660828e9a81ff) (w 0x22e20b2c96f1efd 0x135426d8f7f12de 0x197474d8ab101de 0x5fe0b18ded002e))) (q (q (w 0x30dc4dd84db0cfd 0x11ec24188b70c56 0x20cc6f6832b02fe 0x5c3e5887f139e) (w 0x3bc0b2417f803a 0x2ac474d8ed309aa 0x5c32e848300b6 0x16e0b184391b92)) (q (w 0x3b747698e670cfd 0x12445f187aa82cb 0x2ec421f857d08f6 0x10e402d88bf02ca) (w 0x375476e88531b92 0x19740bf85bb1a22 0x1c400e85bd0032 0x31ac14d85250a42)))) (q (q (q (w 0x9b40e6405b8032 0x84455040718e32 0x395456e812d15e6 0x11ec24180710666) (w 0x5c05e810d0cba 0x25f438e8eda80e3 0x3b743508f0104da 0x2f4077810d00e2)) (q (w 0x393c04785210cba 0x16c635829b002e 0x414644405b8032 0x24ea038cd111faa) (w 0x11ec2418ed3087e 0x34440388e9b1326 0x375429085251dba 0x31ac02d8019004a))) (q (q (w 0x1e45a240bd8032 0x3b4c2dd84db1bda 0x24ec72a843f0246 0x5c14d847b0906) (w 0x1c46888c6b017a 0x148476e84390a4a 0x1e602d80250032 0x1f4769816d03fd)) (q (w 0x308456384db12e6 0x1c421c80790dea 0x14842928edd1a22 0x9405e829b18d6) (w 0x20d202dc01900b6 0x1e6440881b1212 0x16e00c805b0169 0x16c00c852518b5)))))) (q (q (q (q (q (w 0x20f200cc01918d6 0x16e4448823120e 0x2d0c22e80b10f35 0x147400c40bd86e2) (w 0xcac15c830c8033 0x48e00c80170482 0x20ec543847b1895 0x20ac404819f0f3a)) (q (w 0x7400c8017105a 0xdbc26e89a2825b 0x2e20b2c79b130e 0x41421b87b10906) (w 0x5b61b783988173 0x2ba446786c90172 0x12f400e801902ca 0xcd42fb8e348173))) (q (q (w 0x26920b2c019002e 0x20443d18887063a 0x262c4d287a482ff 0x740bf80b91026) (w 0xda43e88fc88173 0x2ba446786c90732 0x2e4625816500ce 0x7400b8123025a)) (q (w 0x2cc20bfc019097a 0x3bc34d8c9701ba 0x3bac5608a890e2e 0x20b4120801d1076) (w 0xccc0998f3081bb 0x20ac672879d01ba 0x1cda06ec0170032 0x4cc19781b18536)))) (q (q (q (w 0x7fe00c80170cba 0x10a4108c8a9075d 0x1204774805d0b32 0x11a437f848308fa) (w 0x137450380ef1512 0x12f400e87e306de 0x84e0bf81ff01ba 0x281c36480ef0c35)) (q (w 0x89e3d2836f0732 0x7fc113821314f9 0x37625e817f01ba 0x36bc44f82c51ed9) (w 0x277406e8333049e 0x5fc00c80170482 0x20240cf883a81bb 0x84e06e819f8172))) (q (q (w 0x1f8a113cf691e61 0x2ba446786c902da 0x1cdc1138f69190a 0x5fc06e8213049e) (w 0x12f400c801d0cba 0x2a3c29f8b1481bb 0x5b600c80170cba 0x6432e829f0361)) (q (w 0x120c02e821082ff 0x11a41ea83fd086a 0x13745a28a890dfe 0x19d4241805080bb) (w 0x17407788fb00a6 0x245c75d836f003a 0x5fc75e84bd10d2 0x6ec39b40519baa))))) (q (q (q (q (w 0x14402ec24f00a7 0x14600c865d02da 0x312c2fb853f031d 0x5c09680b90423) (w 0x2e600c80dd00a2 0x17406e8051033d 0x6432e80dd0172 0x31f40068ce280a3)) (q (w 0xc547058daf192e 0x20ec77583a50b86 0x9044ee8123105a 0x193c64b405d802e) (w 0xb1408689828173 0x14ec0d6809b0446 0x48c00c865d0e6e 0x37600b824113ba))) (q (q (w 0xda40938ea31131 0xf140b1897718de 0x29f412f807b0baa 0x36bc7b68eab01e2) (w 0x2e1419780ef021a 0x6432e805d01ba 0x7fc12089dd003a 0x6b202ec0170246)) (q (w 0x36bc64b87371dc2 0x174199808f049e 0x1974120812313ba 0x2d202ec0170032) (w 0x17602e816d02fe 0x134c26a8bf71581 0x2814386407b8032 0x20f426d8ed90cd6)))) (q (q (q (w 0x20ec00c865d00f6 0x3b62096c01d020a 0xa6c358416d97ee 0x3bac2a78271025a) (w 0x20b4404883b11b2 0x64028805d003a 0xfac1498420825b 0xf242ba8aff0ada)) (q (w 0x1974269849109aa 0xdc4061419f8032 0x26d40cf8113035b 0x19744c389090d2a) (w 0x135455742138032 0x89e00c84d3033e 0x8be46688031785 0x1c3c34d81ad00b5))) (q (q (w 0x7400c865d0e2e 0x41418e813c846b 0x3b6441188ad027b 0x89c117823504a7) (w 0x197400c82c90426 0x2ca2109c163003a 0x119a113c0190716 0x45411782350a9e)) (q (w 0x58c00c801d024e 0x89a109c213044e 0x1a5444c89b5033e 0x262c082890708ae) (w 0xb2400e82131026 0x1a520cfc65d0032 0x44c48483710186 0x30e00c865d130e))))))) (q (q (q (q (q (q (w 0x8d40618253045d 0x30e0b1801d0032 0x4542db854f117d 0x740bf8c85024e) (w 0x84e0cf81630032 0x67c109817f1bed 0x4b6028805d025a 0xbfc1e980290181)) (q (w 0x57c4b08477196e 0x234c364859709d6 0xc741b88aa91c3a 0x222403d817e8053) (w 0x153c18e88830052 0x388c41588870c0a 0x1f9c43d88791022 0x17400e8051025a))) (q (q (w 0x134c2fd857a80f7 0x12c4560412d8032 0x238437c8717196e 0x20ec46c8eeb01be) (w 0x644168809105e 0x153c45b40df803a 0x2ec08a813f0b72 0x144061812d02fe)) (q (w 0x58c03d801d0032 0x1ec635805d01be 0xf4c229812480f7 0x1c5c23b8cb71582) (w 0xc7401488e10df2 0x388c41588870c0a 0x1f9c43d88791022 0x1440ca801d00f6)))) (q (q (q (w 0x3da4358407b80ba 0x5a05dcf3102ca 0x3752061c0190422 0x3da439b40bb8176) (w 0x64127865d02ca 0x2540188a2081bf 0x157c2b088af03fa 0xcd424c818f0c4e)) (q (w 0x6406f8c4b0bee 0xeac24d4031802e 0x5c14585130786 0x6b42d541258032) (w 0x197464289070d2a 0x37dc53e812d8032 0x37c0188737024a 0x93c32e82c9003a))) (q (q (w 0x14402e807b0176 0x642c040318032 0x3af40968edc80a3 0x30c39b829b00a2) (w 0x1ec12780bb0062 0x6400e865d00ba 0x37d42db81668063 0xc448d82a11e1e)) (q (w 0xdbc26e85348063 0x135468540518f8a 0x1f54028879909a6 0x640918bc7039e) (w 0x1463e287d30906 0x7fc197823111ed 0x643e2801701ba 0x1740bf80ce80bb))))) (q (q (q (q (w 0x120c3dd87c300a2 0xc43e2801d0fa6 0x246a028c0311a22 0x1460188051139a) (w 0x14401880df138d 0x30c0dd8cc880bb 0x144127803100ba 0x3b5c54340318032)) (q (w 0x14641187b3119a 0x1f8c0938a8714f9 0x1494018405d990a 0x43404d8bca8063) (w 0x297c28c864f013e 0x48c28582c3000e 0x6400b865d0482 0x17ec475851a800f))) (q (q (w 0x1ee00c84c50706 0x1ec04fc29b08c9 0x39c42540bb853e 0x1ec445f837f02a2) (w 0x261c24181130fa6 0x30e4f880250c0a 0x10cc0288b67086d 0xda45da8535072e)) (q (w 0x14600c87c9004a 0x5040a180af040d 0xb1c2fe8b9d0946 0x141c73d82e9018e) (w 0x2ec60982bd053e 0x2be00b80190062 0x14d42198cb71021 0x2bc1b48bb500a2)))) (q (q (q (w 0x1c343688979129e 0x94061852b0e2e 0x2ec4f887c9000e 0xa7c04f80310032) (w 0x1744e340518062 0x1760188007004a 0x17204fc0950e8d 0x265c382405180a2)) (q (w 0x261c24184b70fa6 0x221a02ec0250c0a 0x253c47384b70c26 0x174295870d0e22) (w 0x2044125882280bb 0x2cbc309831d0e76 0x179402e88030906 0xfac1fc81170bbe))) (q (q (w 0x17142b8891b0842 0x284121856d0542 0x1b6c5b28149079a 0x1ec1c083ad007e) (w 0x197426282bd00ae 0x1440188007004a 0xa7c0d88019053e 0x108202ec0190cba)) (q (w 0x90c2b685891f52 0x1b6c5b283cd0142 0x154c11483810766 0x37fc5b2407b8032) (w 0xecc39b8267070a 0x1ec2a980190cba 0x2ee1e680f0815f 0x3a84128823d1021)))))) (q (q (q (q (q (w 0x27c48d80bb031a 0x1ec057823913ba 0x1c012805100ba 0x1312028c0310032) (w 0xfe00c8229007e 0x268a028c52500a1 0x32444f882c706d2 0x312c2fb8b3d08f6)) (q (w 0x37c3e480311576 0x17600b80510032 0x6f42f985d7066d 0x36a203dc019049e) (w 0x1974312809f8baa 0x189a05dc2670032 0x1b441cd8315013e 0x2ec23d852b0e2e))) (q (q (w 0x1f241d681c90ac2 0x197439b82671bfe 0x1ec4f88019049e 0x1ee018805100ba) (w 0x484076876717e1 0x27e00c80170cba 0x6432e82cf0489 0x2854310818e8177)) (q (w 0x4841038047013e 0x197439b82670176 0xc400b8019049e 0x37fc03d8ba50532) (w 0x197402e873704ce 0x93c00b8031007a 0xf6292801900a2 0x2aec02b8c911895)))) (q (q (q (w 0x5e00c80170cba 0x37c6ff83a307d1 0x373428382670a62 0xf400b8737070a) (w 0x144127865d0062 0x14fc262403d8032 0x197402940518032 0x64018803d00a2)) (q (w 0x14e2178dce80a3 0xf601e8e5d00a1 0x6432e80230e6d 0x262c06f8df68033) (w 0xf401880070736 0x1f2442588cf0d92 0x1f1443c88670f4a 0xf401880071026))) (q (q (w 0xa8448d819c8047 0x5c0a4898b015e 0x1c4098105007e 0xf43e288670062) (w 0x99c6ff40078046 0x1c00c8de31b3e 0x1e011803d0062 0xf4003829f1bed)) (q (w 0x1e292803d18d6 0x2f9a00bc4830051 0x148400340198e66 0xb5c05c40078a3a) (w 0xdbc22e40238482 0xc600385868053 0x208446683711485 0xfe0778a06807b))))) (q (q (q (q (w 0x80a028c4bd1b8e 0x1af422b88a5062a 0x117202bc8db0d2a 0x37440a9405d86e2) (w 0x1ee1208daf1c1a 0x58c1b8803f00ad 0x1ec18a8618807f 0x1e744bc83c30e76)) (q (w 0x7477589891846 0x2e441e28e470ae2 0x20b41208f7b126a 0x15e2a088271076) (w 0x1c1208a271395 0x3bc16b8026813f 0xf1404f807d036e 0x107a057c5411ef6))) (q (q (w 0x1a5c1f589731a6e 0x1c21c89191f32 0x7421c80ae8173 0x1e5202bc05702c6) (w 0xc5409d8417165e 0x27c00e807b00fa 0x9047bd8e47078a 0x298c23d83490a82)) (q (w 0x15e02b87af12e2 0xe6a03dc8171bcd 0x20ec77580870d9a 0x1df2057c01d020a) (w 0x21c0f5869700f6 0x4140578a6308f6 0x20ec40488d9003a 0x1ee0038057104e)))) (q (q (q (w 0x242415581050c59 0x58c44b8821117e 0xc746fe40af8872 0x2ee4c384830556) (w 0x1f4061c0071389 0x58c0d780bb0172 0x120c08c40b98872 0x2be05c80ae81bb)) (q (w 0x298c23d811900cd 0x15c03d801d015e 0x7202bc00700aa 0xf43618675120e) (w 0x2a0201ec1631042 0x1d4203dc007080e 0x120c56540af800e 0x2e645f881b1122))) (q (q (w 0x37e00380570b0d 0x3b64168eeb1db1 0x1c39c837d1441 0x20c41958de901e3) (w 0xc5412a8b9d0536 0x37c0d782410266 0x3bc16b411780ae 0xa6c07888070243)) (q (w 0xc5412a803f173a 0x37c08b82410266 0x2fdc076411780ae 0x103423d8b2e81db) (w 0x1ec54e8a811622 0x3f24469407b800e 0x276c3be4123897a 0x1ec1e28123102e)))))))) (q (q (q (q (q (q (q (w 0x202446c810501da 0x7406f883b107a 0x208a076c007022e 0x22b40898899027a) (w 0x3d6c555898a8227 0x26d457f88030226 0x1f41f589190d2a 0x1c0b18425083e)) (q (w 0x44e08988cc824b 0x208440180e7120d 0x1744387412782c6 0x261c40984db1db2) (w 0x41422b412d82c6 0xdc4093812d063a 0x4941e280b90226 0x205c3cb40b982c6))) (q (q (w 0xc740828b5f0246 0x233402d8823119e 0x28ac0a5405b800e 0x206c058879b09ca) (w 0x205c6c1411386e2 0x286418e8b950ba2 0x241c082869508ae 0x58c02d83710226)) (q (w 0x7406f80b9000e 0x15e02b80ed022e 0x20344318a390ead 0x45c02b8827084e) (w 0x3c202bc00701be 0x4418a82b71956 0x26c3f4829b0992 0x15045668b91013e)))) (q (q (q (w 0xc402b8241011e 0x156003805480b7 0x15c45d788e90c25 0x1d3a05cc5e70b8e) (w 0x167432180df9e3e 0x2e62f383710172 0x1bb407e844117c1 0x139c0f180d50da6)) (q (w 0x1814560842b085a 0x221c43d87e710f2 0x205c7dd80f081ab 0x14400e80d5173a) (w 0x1be438b86c9119e 0x1d8c18a88e1072e 0x154c15082410266 0x20ac4448371108a))) (q (q (w 0x15c02d800700aa 0x744cf88d480a3 0x20441558887063a 0x15602b882b00a2) (w 0x114202dc0070b0e 0xabc03d86ef078a 0x5c0ad802110f2 0x388c0688ae91bde)) (q (w 0x233c4b08979003a 0x22241b88aa90d92 0x204418e805500b6 0x21ec415888700a2) (w 0x3fba00bc0570fce 0x1c00b81af0542 0x8a010cf31002f 0x1b2403e88cf0302))))) (q (q (q (q (w 0x1460b1839b037e 0x77a02acf090b85 0x1c32f4057802e 0x20747e0864480b7) (w 0x170a06ac057002e 0x3b6775883b11b2 0x1a6c48c80fb11b5 0xaac33483f10e62)) (q (w 0x3ec18c864081f7 0x154c29c836d06d6 0x68207dc2ab02c6 0x10e408c8273087a) (w 0x20841558897003a 0x35407685b70aa6 0x14c4c5411380ae 0x45e2a7801c80a7))) (q (q (w 0x315a091c75b0eca 0x233c46d801d020a 0x14c091839b0d92 0x10e4061405381da) (w 0x58c18e801d130e 0x7405d85c28247 0x44c02980950246 0x6bc06a80ed02c6)) (q (w 0x45c408405380ae 0x14c443888310f2 0x3ea029c057002e 0x20ec40088a90b6e) (w 0x378456140bb9042 0x2ec3b78075172a 0xf40b182ab0c7a 0xf642f883b1042)))) (q (q (q (w 0xf405dc31d1909 0x3e242718ab481db 0x1b2c07e894f009e 0x234c040807f0d92) (w 0x1e6c1b789411866 0x58c3eb80b10eb6 0x16dc076801d1f0a 0x1d4411407f82c6)) (q (w 0x30c29980bd1a46 0x109400e83c50872 0x58c03f8751012a 0x5c06a803d0042) (w 0x29f4003805300ae 0x6bc307403d802e 0xf2c230878480a7 0x194a03ac8451e42))) (q (q (w 0x1fe0ee8893035e 0x1df205ec03d002e 0x1c413875d08c2 0x36f44fd803281ab) (w 0x1d4c0d1875f0132 0x104155808d0396 0x11ec1e485368067 0x2543a880c3084a)) (q (w 0x1e9c06a81630066 0x10e402b8041020a 0x76c04681cb035e 0x2f401e81d703a2) (w 0x75c05e8075000e 0xce00381af007a 0xfc00385870b55 0x29f401980171e62)))))) (q (q (q (q (q (w 0x19c41bd403d802e 0x1d64c385c280af 0x224c00e8ee90229 0x58c01e8033002e) (w 0x153c52d40998042 0x7405d8075017b 0xf400b80991d3a 0x266050848c80eb)) (q (w 0x205c32b8bef1c05 0x8cc317850f14c6 0x242c1b8896d118e 0x74045810506d2) (w 0x5c42b881d1f82 0x840b1803d0066 0x241a019c00700ea 0x7405d8c8511c6))) (q (q (w 0x5c01080331d3a 0x8600b8a7d007a 0x1fea019c00700a5 0x1a40398f650aba) (w 0x28844e58023001a 0x1e3a006c0950482 0xcc2db86610272 0x8400b81d700fe)) (q (w 0x6a416d4017835e 0xce0828c0a8043 0x414043403d9132 0x10dc01987b280a7) (w 0x2b0441640338f36 0x3bc55140699076 0xdc40a78a071fce 0x22743fa802080eb)))) (q (q (q (w 0x1b4402583ec8043 0x309c7ba8743085a 0x13242f383150c26 0x26c43ae8571107a) (w 0x1f7415089350482 0x1f6c41d882d1dd6 0x150460683f7105e 0x42c1404b800e)) (q (w 0x1ec40b9830b099a 0x10641e488cd00ea 0x1c647bd82411362 0x740258c0d07ee) (w 0x12e0038541015e 0x90403ac4c91c0d 0x30341fb831500ff 0x1aa045c541015e))) (q (q (w 0x24d44d885711e36 0x12c04580070a82 0x15aa025c54103aa 0x111404483e30aea) (w 0x22e003817315de 0x9bc0458dff0e31 0xfdc2a085010536 0x293c00d40bb90be)) (q (w 0x57c4b0852902ba 0xaac1cc85390d92 0x10142d080568187 0x30a02bc74f0c8e) (w 0x200418c853902b6 0x302c46683711042 0x2143d880bb119a 0x2084155801d020a))))) (q (q (q (q (w 0x12c2a9883b112e 0xda451f40bb802e 0x1d0c16880690c2e 0x14c47086cd0e22) (w 0x1a67758631003a 0x179c06acf1b0c2d 0x202446c8069107a 0x2ec00b804b1dd6)) (q (w 0x22c6ff87d880d3 0xdbc520879b04de 0x18c41fb854106d2 0x7c73940ed8a02) (w 0x233c10f815d1cee 0x2894364826104c6 0x22c3cd814f0732 0xc9c1fb87d90166))) (q (q (w 0xc743eb88150646 0xc7440d80ed0cca 0x12c03483f71316 0x18c40c485410176) (w 0x1c00b8501035e 0x206c0828650803f 0x172c5f041139122 0x70c10083950dc6)) (q (w 0x186456083d70806 0x1aec4bc88e70e26 0x1b2436686cf0bd2 0x2054076839712c6) (w 0x62431e84ad0aa6 0x7424181af0c62 0x79c56040ed800e 0x14c35a871100fa)))) (q (q (q (w 0x3b408ac2ab020a 0x3b6003801d0906 0x2bbc36488b50499 0x5244b085050116) (w 0x3e0c6fe88d50f4a 0x18c40d788130556 0x140400f80ed000e 0x740d786310312)) (q (w 0x2ec00b804b00d2 0x2e200fc0070a82 0x262c18e88230906 0x5c0258069003a) (w 0x208a076c01f0176 0x1c2418279022a 0x45401e8812822b 0x1a400e801f01da))) (q (q (w 0x7e00b804b0176 0xc7408985b70089 0x3cc400e86651d42 0xfdc025801f190a) (w 0x72c006401f802e 0x31a2006cb2d1236 0x7746fa801f035e 0x7e0d7801f1e3a)) (q (w 0x27d201ec5010115 0xf1c2284045800e 0x7c1aa80168097 0x1a66a387c8803f) (w 0x72c00f8017035e 0x7c31889b28117 0x48407840bb802e 0x1fc18a813b0682))))))) (q (q (q (q (q (q (w 0x2b3460683f70482 0x17644988b110a82 0x5c05780bb173a 0x2ee2a081d5003e) (w 0x1c0e58bd709e9 0x295400b801f0176 0x2a4205dc007002e 0x20ec3be80530d9a)) (q (w 0x37c448986b481db 0x2e546f080ed0556 0x19c23d8221003a 0x5c25785011886) (w 0x3b600380bb003e 0x19c53140f19e62 0x25842db8558822b 0xc743328dbd0cb6))) (q (q (w 0x3c408a81051d42 0x5c1fb80ed003a 0x2612076c01f0176 0x161a078c007012a) (w 0x2da076c00701da 0x1d0c34b877d0d16 0x185c0298105102e 0x179c00e8fc906fe)) (q (w 0x20ec46c883d184e 0x19c23d84ad0fb6 0x3b45ce85d91622 0x2ec00f87af002e) (w 0x378451e4053800e 0x53c56540b7972a 0x7420f8033078a 0x3f2405b822107e6)))) (q (q (q (w 0x19c02982ab08f6 0x3b45ce85d91622 0x2ec00f87af002e 0x3f2c4664033800e) (w 0x378417e8c0b12c2 0xaac0198817172a 0x1764588806700a6 0x7c00b87af173a)) (q (w 0x7e00380bb01da 0xce00f80bb1909 0x3a72029c01f1e61 0x16aa05bcfc1063a) (w 0x41402980b71816 0x2ec00f801d0066 0x5e00b835501da 0x234c798814f0fc5))) (q (q (w 0x22c00b401f9f92 0xce0e58b54802f 0x14e4408a5d1121 0x24ea045c0171ba9) (w 0x5c2a680bb802e 0x5c63586d9000e 0x45618e83dc81db 0x2ec76e80dd0039)) (q (w 0x31ac04580ed002e 0x1c2a640dd802e 0xc74089801c81db 0x27f41a841138db2) (w 0xe6a08bc6bd0e5a 0x195c2f281170d96 0x11741b489d30a0a 0x16ec18e82ab0c62))))) (q (q (q (q (w 0x4142418f4c822f 0x2bbc00e85050866 0x16ec08b814913d2 0x3b436c831d0226) (w 0x2ec3188017035e 0x31ac003808b01ba 0x1aec19e40dd802e 0x1c212411392c2)) (q (w 0x5c06e8ed2822f 0x404564802081bb 0x1b2c0af815b07b6 0xc1413c8c0b13f2) (w 0xaac18e8aa900ba 0x2ec2f380ed0db2 0x5c6ea80dd06e2 0x1e32010c01718d6))) (q (q (w 0x17600387a9102e 0x55c02e40dd909e 0x10cc079405d8f5e 0x5240b184751dba) (w 0x2d8454580f712f2 0x130c588847b16be 0x20c110801d0e02 0x37542618b110f5e)) (q (w 0x3b4c05d8021002e 0x40600b80b5002e 0x2e60038ae30171 0x2e426a80df0d89) (w 0x5c05d8dd506e2 0x5c05a81010042 0x2ee003874c8043 0x2ea06fc3eb1a35)))) (q (q (q (w 0x7205dc0071952 0x84018410181a2 0x2eba090c0171da6 0x49646781238d92) (w 0x3b7405d807d1232 0x5c04581210c7a 0x1b62093c017016a 0x28435084470202)) (q (w 0x24ec05d83f700fa 0x18f401080170a7e 0x49c045812106e2 0x3af2010c017016a) (w 0x5c0d7891b0542 0x372045c02103ba 0x1e42050c1d703a2 0x3fba06ec7530542))) (q (q (w 0x37400381af0272 0x6bc04580a10b72 0x8601081d7002e 0x189a045c98f06ad) (w 0x222050c5f7066a 0x19c0fd40dd8bfe 0x4862db87f48203 0x222093c40f0355)) (q (w 0x10cc2218be107a2 0x134426786e507e6 0x1c31a8149055e 0x4e62fa8b04825b) (w 0x5bc37f80df0ed1 0x6bc3f185f109ca 0x1d2c4da86bd14fa 0x4f60b5889081bf)))))) (q (q (q (q (q (w 0x348418f897b0331 0x4fe00e883b0efa 0x28c4a180f50e51 0x240407ac007014a) (w 0x1c520a0c007014a 0x1c20f414f8cca 0x55e003842282a7 0x7120aec007038d)) (q (w 0x1c39c4165800e 0x5fe00388de82d7 0x24020c0c0070ef1 0x1c1e74189800e) (w 0x63e0038b2a831b 0x2d1a0cec0071339 0x1c5ea419f800e 0x68e0038a808343))) (q (q (w 0x247202fc00700bd 0x1c67941a9800e 0x6be0038ca8835b 0x34ea0d8c0071a79) (w 0x1c1c741b7800e 0x6f60038c248377 0xefa0e1c00717f5 0x1c08841c5800e)) (q (w 0x19600380648223 0x3e420e3c0071965 0x1c70f41c9800e 0x76e003881683af) (w 0x26120efc0071f5d 0x1c0bc41eb800e 0x7ee0038cca82f3 0x2802037c00700dd)))) (q (q (q (w 0x1c1f041fd800e 0x8060038c0083ff 0x269a030c00700c1 0x1c7f74203800e) (w 0x79e00381e68423 0xb92109c00706e9 0x6643c74007800e 0x15f454f421f917e)) (q (w 0x89e7aa852d1622 0x3072114c21b1c7d 0x72c0a0422f8216 0x15e406e8628846b) (w 0x8e62b1811681bb 0x664122cb351205 0x29f41e2880e8497 0x4ba126c0ef0466))) (q (q (w 0x16b4089412f83e2 0x5a411741139b7a 0x2a42d6845c82d3 0x8be18e87b313a2) (w 0x1b2422c89790211 0xc741688e1d12c6 0x93e0b486668213 0x1e0e580070f91)) (q (w 0x1c52128c0a301a5 0x72c12842538726 0x15242a185ce84ab 0x1d4c0c78f3284b3) (w 0x63e003849f034a 0x63c003849f0aed 0x63e2e08c66800f 0xe4c3ae895b17a1))))) (q (q (q (q (w 0x20b477b814703de 0xa3401941478396 0x7d40dd40338396 0x1e4418d81ce8377) (w 0xcc3e441ef9eee 0x9861e284f08067 0x6d423c84b300fa 0x1c3434d8979129e)) (q (w 0x255445242638e2e 0x1d240c9426d920e 0x1b0c35d87130d92 0x7f459b8cea8327) (w 0xe4c0b486fa83fb 0x19e41cb426f83e2 0x84e0a4821284e3 0x33a139c1db0ee9))) (q (q (w 0x33e3e987c50906 0x80a11ec23d110d 0x8f443c42039946 0x7a41b78538847b) (w 0x1ec213dcf090f62 0x9ec3578be30a9e 0xbcc012823d0872 0x1e940e08028847b)) (q (w 0x1d4a014c23d112e 0x5a44ac41c18542 0x5a60f880610726 0xfc20f8c96b05fd) (w 0x374315423d8b16 0x5f44d540dd8756 0x51e0a381d882fb 0x3c620ecc3ab1881)))) (q (q (q (w 0x136c5e2427b8872 0x306419a894a84ff 0xa2e7ca83ab1c42 0x4c1d48d1b0029) (w 0x260198009001e 0x5244d580390401 0x1e3c06287aa8027 0x8060108a10802b)) (q (w 0xc220bfc3eb02fd 0x39bc531428d97b2 0xa8e0518025022e 0xa4156c12f0405) (w 0x2f4026814f07ee 0x5c4e38ea11e62 0xa617980b5004a 0x1f8c53e81f51571))) (q (q (w 0x3b1c07c81d303c2 0xbcc012831d0f1e 0x74c10187e28563 0x10c3c88511029e) (w 0xa42f182b10b6e 0x271c01280a314e6 0x2d417980171d42 0x1b2411e40179e62)) (q (w 0x25841b5836d0e5a 0xaac46a82710d66 0x1240bf87688053 0x2f6453e843901f6) (w 0x151c4e386110c7a 0x2d47988017004a 0x16dc3fa889d05e6 0xc6c06e878e8087))))))))) (q (q (q (q (q (q (q (q (w 0x214c01483150086 0x154c2db889d0fea 0x5c01286110c7a 0x271c17980b51e62) (w 0x10e318828c8053 0x10c53e8bed0c7d 0x224c04287e30786 0x271c2a380291cd2)) (q (w 0x5c0128541174a 0xbcc05a8f310556 0x1260ac853c8087 0x14e3f1805306de) (w 0x3ac418d80f903c1 0x10e4029812f0f1e 0x19ea029c2f3004a 0x3cc43f18ad70092))) (q (q (w 0x1340a782ad0093 0x10e402985b71126 0x10c02d89ff0c62 0xbcc05a8f31004a) (w 0x29f437581188087 0x39a432d813107ee 0x383c5d289c70052 0x3cc400b80250a82)) (q (w 0xa602182f3016a 0x290c36186f70545 0x27fc3f1836f02b2 0xa4539805b0376) (w 0xbcc79880170086 0x93c3ac4017816a 0xa604881cb012e 0x840ee80071bed)))) (q (q (q (w 0x9345fe4007938e 0x3d40ae872907ee 0xaac00380a3014a 0x5c0e5808d1e62) (w 0x1c6c05980c2800f 0x9c418c81210b6e 0x53a00bc2ab06e2 0x5c021c3f70006)) (q (w 0x941368a7d07ee 0x150417989c71c1e 0x1c2d580b50aa6 0x63a00bcf310556) (w 0x4bc3f1805389de 0xc6c2db88910f1e 0x10e402440859aaa 0x1e44021812f14fa))) (q (q (w 0x9418d80851126 0x1c2d580171aaa 0x12617980b51e62 0x18ec69282770085) (w 0x2dc18d804900b6 0x16ac79880171aaa 0x5e00380b505e6 0x3d1c73f812f02cd)) (q (w 0x12609e85b71126 0x1244e380090041 0x5244d68728810b 0x21405180a502ba) (w 0x16ac79883710556 0x1e00380170396 0x5e0778a510e51 0xc2046c27d04a5))))) (q (q (q (q (w 0x16dc09e4091800e 0x136026808c812f 0x23674e805514b5 0x3c2431a81cf14f9) (w 0x231c44988c500b6 0x1c17980b7011a 0x592046c0911e62 0xa40ae8017802e)) (q (w 0x12404640c38396 0x126422180ea811b 0x37607885f509fe 0x3fa075c0910b55) (w 0x233c3b48be70102 0x1b240ad815f01ba 0xdc45d588d3003e 0x41442980910242))) (q (q (w 0x2d407585b7004a 0xbcc0038f31011a 0x25409c81ea81bb 0x233c1578ae881f7) (w 0x319c364808105b6 0x3ec3b48baf1272 0x37418a83190b3e 0x4841b8848108fa)) (q (w 0x940828853113a 0x23405a80eb0b6e 0x3fe17980071e62 0xdc45d5821311a5) (w 0x9d429381908273 0xc5407d87691272 0x214c44e83710272 0xc5c06e40fb8c6a)))) (q (q (q (w 0x41409080fb01fe 0x2d407585b7004a 0xbcc0038f31011a 0xbcc0928078811b) (w 0xc6c09c40798b6e 0x18d40468eb10f1e 0x16dc012810500f2 0xbcc0038f3101d6)) (q (w 0x236119896680f3 0x1e3c06eca2101f2 0x14c3f1812f055a 0x9403c87cd0146) (w 0x3ac79882f30b6e 0x264022871480a7 0x39a022c00307ee 0x29f45f6890709b6))) (q (q (w 0x2d41798025008a 0x22ec79880eb06e2 0x1b2c5d7404580a6 0x1eb474681590ba2) (w 0x4bc0f7407986e2 0x1f3c0218a7d00f2 0x3ac02988bb008a 0x37dc05a80911e62)) (q (w 0x140c58840458092 0x7d413e80f480a7 0x7e400b8ce080f3 0x91430c40178146) (w 0x94763878f043e 0x10c53e40e785e6 0x5c07385b702de 0x1d2c47380790fc6)))))) (q (q (q (q (q (w 0x258435d8979129e 0x2aa436486cb0d9a 0x2dc4e385ab1d42 0x3cc41798021016a) (w 0x37a00bc091008a 0x1f8c5518695073e 0xac2d5849f03b6 0x12a05bc7af016a)) (q (w 0x4b437286ef0912 0x20453e8979055e 0x24e422b86c902b6 0x1da418d8df31e52) (w 0x279c2db81210f1e 0x35c2025c5ab06e2 0x3ca431a814900a6 0x142402587910416))) (q (q (w 0x16ac1b8802b11de 0x942a380b70f5e 0x5c4e382f3016a 0x1c79880450122) (w 0x12c44d801e8097 0x271c0128547016e 0x2440228f3105e6 0xfac049401f802e)) (q (w 0x253c02784b70ed2 0x56400a86c90d96 0x1e4436580c4802b 0x349400a85b70ba2) (w 0x29f43f1815909ca 0x16ac50f807906e2 0x1c0488f31003e 0x1eaa003c045002e)))) (q (q (q (w 0x1a00ac76903ca 0x70c68d4017810a 0x1e407a8015003f 0x1c0e580450b6e) (w 0x13422d4015802e 0x12e0e585a30ed6 0x54025801f01e9 0x5c00381cb008a)) (q (w 0x28c39489aa800f 0x320c3328ddc802b 0x254200bc0a307ee 0x339421c898904c2) (w 0x1e7401280171056 0x51c41682f3025e 0x234510401f8146 0xab41fb8ce4808b))) (q (q (w 0x21c38880450a56 0x7c3be802501f2 0x51c6ea8eeb0146 0x1eec41d82f3105a) (w 0xf144ed404b8042 0x72c349877d004a 0x1eec02589710bc6 0x8417988271076)) (q (w 0xf5c0f1404b800e 0x554473821d0c32 0x1b3408384ed08b2 0x2a470e845d12c6) (w 0xf43cc836f0fc2 0xfdc33286e10166 0x1ed43df8bc7000e 0x15040128f090f8e))))) (q (q (q (q (w 0xbcc02580210fa6 0xf142d481a2807b 0x1b244bc88a31c0a 0xa8448d803d0736) (w 0x1f4c6888f09004a 0x8417987c5178e 0x2584089403d800e 0x136051831d0556)) (q (w 0x24ec027c31d0256 0x12a029c03d0096 0x26f2040c03d009e 0x221c0f4836f14f6) (w 0x4bc00b87b118a2 0x11415687b0810f 0x2e543ca80f90152 0x2040518025010e))) (q (q (w 0x12c15582f300a6 0xa843334045807a 0x350c08e806100a7 0x5940668729006e) (w 0x1140e5802902ba 0xde00382f3007a 0x1dd42498c7b16bd 0x11ec59785a90442)) (q (w 0x12c0038d1114c6 0x1f4c1798bc7006e 0x25c201ec0210f7e 0x843df803d0396) (w 0x3b6a01ec037000e 0xc7403c804d18f2 0x13c01e40459276 0x11ec6fc404f8096)))) (q (q (q (w 0x298c3ca8025078a 0x25c42f1861d0d26 0xbcc3d78045009e 0xf401b804b000e) (w 0xc401b803d04aa 0xf6030826e806f 0x180417d83151c69 0x345c2b4894b0466)) (q (w 0x1162b9829b0a82 0xaac17988d50049 0x12e0188dd5133e 0x36f411980ef0029) (w 0x12c326899f05f6 0xdc0188dd50536 0x2e64326404b800e 0x171c4408dc90232))) (q (q (w 0x942d48bd9053e 0x12c18d878f0756 0x10fc429847b0062 0xbcc19d8dd50b76) (w 0x12e01b80070536 0x1df407c81f11f19 0x3e1c3c2404f905a 0x13c0228df90d6e)) (q (w 0xc5419a86a9004a 0x2be471a847b07be 0xf144a586010aaa 0x15a42b380e10466) (w 0x39a414d82f30a82 0x1c01b85730b7a 0x13e0258031008b 0x39ac0d2828b0ff9))))))) (q (q (q (q (q (q (w 0x13c0258e690ae6 0x1c14d85bd05e6 0x16ec19d404b806e 0x13e0258037027a) (w 0x72c02784c316a9 0x25c4022404f8096 0x16f4734804b0396 0xc40038037009e)) (q (w 0x344418e8d54806f 0xdc76980211276 0x1c401240459baa 0x3b4c1798c0b1aaa) (w 0x92025cdd5006e 0x2ebc36489610036 0x1f4518401b85e6 0x233c35d81b50696))) (q (q (w 0x2ebc00d86c905f2 0x3b7200dc2ab06e2 0x95c0a58a210cc6 0x2c6434983eb17e6) (w 0xc6c3c7812f1db6 0x12c00d8d110146 0x3b4c6ea800705e6 0xa6c0e4404f806e)) (q (w 0x1860518007052e 0x50c34880db032d 0x290c016847b0d86 0x26ac0a48c811346) (w 0xb603080a305e6 0x2c64649806d0df5 0x13bc016810f0216 0x16ec3c6803d1db6)))) (q (q (q (w 0x6c68880a3009e 0xdc402583150636 0xbcc7698c6b1baa 0xa840b0401b806e) (w 0x6e003801b18d6 0xb6179826d0049 0x3fac0fe806d048d 0x344403c80a31632)) (q (w 0x1141138edd005a 0x1ebc01b8ed305e6 0x1c00d8dd50556 0x9441088d10805b) (w 0x6c150802d0396 0x18d40a6401b800e 0xf61da8bf4805b 0x30c18e82a1014d))) (q (q (w 0x1c05180ba808b 0x12e01b80211a22 0xf2027c3c50d25 0x14fc01b8007005a) (w 0xd3a016c04b0036 0x399c0c98163041e 0x16f4429802d1dba 0x375401b8ed306e2)) (q (w 0x236a030c0070096 0x1a544528bab05ee 0x136c2e881930d96 0x213c0168edd11e2) (w 0x3b4c1b880610b76 0xb60258dd5006e 0xa7c3c780ab16e9 0x1e340558cc480c3))))) (q (q (q (q (w 0x58c79480610b76 0x1ebc113829f1dba 0x3b4c1b8802d18d6 0x12c0038dd5006e) (w 0x4c1a7402d8036 0x375401b8ed306e2 0xbcc7f5811704be 0x4e00d8a1f0146)) (q (w 0x344400986bb0245 0x375401b8ed3005a 0x1ebc12880328027 0x4c0e5816118d6) (w 0x4e003804b0542 0x66200dc045000d 0x943be8597009e 0x3bac00f85e70e7a))) (q (q (w 0x20ec46c882d0f76 0x4c01b82f3107a 0x3e40f3401f8042 0x4bc3868ac10f2e) (w 0x28c18e804d004a 0x226446687d5045e 0x121c060402d85e6 0x9e450d89f70812)) (q (w 0x8341a385e70d8a 0x290c1a5805904b2 0x1aec19f874b05f6 0x1b24365810712c2) (w 0xaac0108bab1816 0x21c511403386e2 0x940198bc7063a 0x4c01b82f3005a)))) (q (q (q (w 0x7e00f82ab0042 0x72c01b814103d9 0x1acc0a4802e805b 0x31a400d802902ca) (w 0x72c0a3802d06e2 0x37200dc007003e 0x4bc3be8025055a 0x3bac0518ad90f3a)) (q (w 0x20f446c882d0f76 0x7e010803705e6 0x3f2470e801713e1 0xdc44c801302d2) (w 0xbe07c8966805b 0x11600a8ca31441 0xb43cb802f0466 0x23343ea80a3004a))) (q (q (w 0xb6010803705e6 0x6a41e28d5f022d 0x100c1eb84d50212 0x1e6430c852b004a) (w 0x2b6447387130f86 0x3c2436686cf039e 0x1f4c3e387c51756 0x6c01082f3178e)) (q (w 0xbe00f802d06e2 0x10ac11f858f0551 0x1dbc74589f90c8e 0x120c23e8481117e) (w 0x1d2c36486bb06e2 0x1e8a025cbab0d96 0x12c0e78ad9143e 0xdc478f80568097)))))) (q (q (q (q (q (w 0x22a44008e8b09fa 0xc5c18c8a19086e 0x4bc150804b063a 0x34b44d5404b85e6) (w 0x3e340778785002a 0x1a4c1b983c508ee 0x2eac0e786c912f2 0x940258b951a52)) (q (w 0x4c00d801f005a 0x29cc1798007006e 0x7ec26c4015805e 0x21e431a83f71906) (w 0x28c09787a502de 0x1862025c89114e6 0x12c69487870496 0x25e44a7874b11ce))) (q (q (w 0x1b2c36689610d76 0x262c44b8bab0d92 0xb40178025002a 0xdc009801b003e) (w 0x71c029401585e6 0x1ca406682431a86 0x31a4014816502ba 0x1c00980150396)) (q (w 0x3f245a08962802b 0x1eec03c85e704a2 0xbcc41e883b11b2 0x6e00a8021006e) (w 0x23343ea8079045d 0x6c00a8021006e 0x1f4c05f80b8803f 0xcc30e8250805b)))) (q (q (q (w 0x6c00f802d004a 0x545ce802105e6 0x6e00380370026 0x7e45f98571027d) (w 0x45c1288157078a 0x8401b87bb0146 0x9ca00fc007002a 0x5bc01287990332)) (q (w 0x25e44a7874b078a 0x1b2c3e1807b0d76 0x1f545d583550d92 0xbcc5e387d30f9a) (w 0x1ebc0108007006e 0x6e00f801b002a 0x7e45f987270089 0x28c1288157022e))) (q (q (w 0x1c00a803705e6 0x1f2200dc01b003f 0x1ebc016c1c103b6 0x6c00a8007003e) (w 0x6e1218c0e802b 0x15cc5f9829302ad 0xdc2a08b4b003f 0xbe0098007002a)) (q (w 0x6a410d82151695 0x39a41fb8b9d0616 0x6e2b9801b0b7a 0x2a5c4a580a11a99) (w 0x15cc7b4808b053e 0x1c00a8037005e 0x2b2c42d402f8026 0x1be40a483150da2))))) (q (q (q (q (w 0x155423b86591c6a 0x252c5cf821b0bee 0xa7c0f98b190136 0x72c20a80251ed2) (w 0x2c4424f847b1506 0x3ce45aa8157015a 0x15cc5f98a9d078a 0xbc00f8b4b0a82)) (q (w 0x4c00382f3006e 0x3b43e24007802a 0x8400387b90fa6 0x15040ea8c848027) (w 0x8c200ac0b5000e 0x1f1402a88f7062a 0x543dc87cf0fa6 0x560038021016a))) (q (q (w 0x2882017c0071909 0x27c017403380ca 0x54022c0a3006f 0x5f464c4015816a) (w 0x29cc05183f7194a 0x2646bb87ec8097 0x9a026c09b012a 0x30dc79889c702c6)) (q (w 0x5402d89ff050e 0x9e05a802f0482 0xdc43c780f71271 0x18ec02185ab0b6e) (w 0x3cc403f833300b6 0x1f404a809b146a 0x2774013801d013e 0x2d4017808f0482)))) (q (q (q (w 0x5605a8045002a 0x16aa013c0370169 0x6d446786c91756 0x36bc4c1831501de) (w 0x25451a804d058a 0x23c798802700fa 0x2d401780150062 0x28c0198296802b)) (q (w 0xbc1208015004f 0x340204015816a 0x1ca4052400d800e 0x90400680290067) (w 0x540e58041016a 0x6c44974015800e 0x844e34029822e 0x17c1028b1a806f))) (q (q (w 0x26c03f83330c46 0x150404f8935012a 0xbc29d824113ba 0x2d400a80370056) (w 0x127c60c86e68057 0x28847b282690156 0x10e12080231396 0xb1402883151b5d)) (q (w 0x24e2022c88912b2 0xdc43f482c51956 0x26c4e38045007e 0x2934798804300fa) (w 0x5401b802b06aa 0x9c017853b016a 0x5605a802f0482 0x28c0194027810a)))))))) (q (q (q (q (q (w 0x10412080270057 0x1c05a80150396 0x9e00386d8802b 0xf14077825b08f1) (w 0x31743bd86931356 0x10e45f1879b025e 0x2e5413c402f9022 0xbc60d80171046)) (q (w 0x208400e8813130e 0x40401087b91c1e 0x9c00380151012 0x130431d40178a82) (w 0x5c0ab8b1114c6 0x843dc80a300b6 0x1c00a80670202 0xbe0188017804e))) (q (q (w 0x2044277801b0f35 0xbc411827f178a 0x5c0138809002a 0x6e00387b90042) (w 0x2fcc5aa849f03e5 0x2c40188f390116 0x2b44150801b1026 0x542de87b90042)) (q (w 0x5c0138553000e 0x204c7848c588037 0x1c41088231012 0x1e6c1f5814a805f) (w 0xba019c0b102ae 0x208c019881304fe 0x28c50f80311022 0x202401380170036)))) (q (q (q (w 0x50a00bc015000e 0x2efc306825d01c6 0xeac56e8a8f021a 0x84688401b8666) (w 0x14ec6588116804f 0x10fc60d81d6805f 0x1d2019c027002a 0x16a42e382930c46)) (q (w 0x14ec017809b0066 0x9c00a843f002e 0x24bc08b40339bbe 0x14ec00a8033035e) (w 0x14ec3504037802e 0x16c019863b07ee 0xc2c06b403f802e 0x39ca021c3b902e6))) (q (q (w 0x37546888edb1fce 0x2fd400d82090086 0xef401e401b87ee 0x1f404a803f0036) (w 0xcc31d853b006e 0x5c00a802700b6 0x1ebc113401b815e 0x16c019863b0036)) (q (w 0x31aa00dc015004e 0xde29d80338222 0x171c02d86491621 0xa7c28f81ff1a6a) (w 0x55c349808307f2 0x5429d804b006e 0x2ec00d80a3002e 0xde00d80a3002a))))) (q (q (q (w 0x12c31d802f087d 0x28c01b808f00b6 0x6e00b80150036 0xbe00a829f1bb1) (w 0x178414d829f0021 0x1a8401bc05b0c6a 0x16c31a85e1005e 0x5400d8027011e)) (q (w 0x2d5c0444027802e 0x26ac1fa89150002 0xbc0c48157162a 0x14fc02580290016) (w 0x29cc05180150a76 0x600b801b004e 0x11ec26a8b111f01 0x1f541b8827913f2))) (q (w 0xdc418a82e68037 0xfdc3ea820100fe 0x15c429d89dd1836 0x5c1208541126a) (w 0x843dd87d30002 0x4f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15436562464),(1,131956093378672),(2,131956496031856),(3,1523767),(4,136904298446881),(6,1040454671708438561),(8,98967590600851),(9,1117019166458986654),(10,1966266),(11,12483739680),(12,26296202859673312393682958),(13,41875103823744072761008423797384282142),(14,1523798),(15,1135044011470151847),(16,16644522015),(17,127005875159182),(18,1491030),(19,9150571451143517265952),(20,1035947770593230982),(21,102265722765471),(22,1085491218274828321),(23,12483723403),(24,2072690),(25,1117019166458962054),(26,8597025012095827361942),(27,1121528810648526962),(32,12214255649),(36,16107962401),(45,250),(46,1035951619554115608),(50,1400971),(51,14564114486),(52,1013430323420315681),(53,931007081019835621766788350008),(55,13758505099),(59,61964384938171274156474513),(61,72846082648508155612823584),(63,571986937915114554884334076019),(68,116561924391106),(71,1499271),(75,15033311265),(78,127005002817671),(88,123707273224246),(90,1966310),(93,1135043461714329742),(94,8264686342705036845088),(95,1013431425616298014),(103,614090803299686581121765867550),(104,36573216047057574356574222),(105,15100805262),(106,544999332492279840),(116,56523960509000859153277068),(120,1040451924674494609),(121,1139534415481421978),(122,102265320104074),(138,5276313770874561093658),(139,1622158),(141,100066162573463),(143,98968060395688),(147,66498484158208914511577236),(148,1042420474522404676952757035030),(152,1139534415615557826),(153,1085494516138827890),(154,604180330333784201347477020825),(155,9187320822454533054599),(162,7969808679346279465096),(169,1654982),(171,1654926),(181,13423272075),(182,4612122917624927944736),(187,9150666051479267770566),(188,14832738439),(192,1532018),(196,1269899),(198,15436693704),(205,1085497268072366281),(206,2072763),(207,15436677259),(208,15436816586),(210,1121520016837673154),(211,542278190656160757165270925459),(214,102815478538382),(215,138554639982734),(219,128108540838022),(220,1040434329803808883),(222,1117016417277051032),(223,252219173399379982),(226,1117025214175854790),(230,136351992594552),(236,9187577539179641741465),(237,123708078530713),(239,986391135013560455),(251,104576695600647841765367834),(253,1892487),(255,9150670556178675351720),(256,9298276008122387439731),(267,131951194357894),(268,873796743799586950),(273,873793445264703622),(274,873797843311214726),(276,74962256293700565766062214),(277,1013430326775996573),(282,12483551265),(284,128108608151694),(285,1040448075846967490),(305,874013476387028890214644047894),(306,75264635128894884081246356),(309,1121499123834839191),(312,26296350438138848754270239),(317,284753715308082447078618554382),(320,16846266539),(324,544755278406032920444406988938),(334,123156645003297),(352,136351992373368),(354,100617327632498),(357,1794235),(358,819754100241612915),(360,1441218405239021600),(364,14020966716625668972576),(368,188569935413273),(386,4464634540573118095392),(392,1035951069798907993),(415,3383667),(426,1794162),(429,8855504620655008465011),(444,15089999657227509891106),(462,16846184635),(465,80273610948721),(472,143617366974359995321851920390),(477,9298280541962477576307),(500,8855279414832968810608),(503,12765628834200420605963),(508,119860459298954),(525,819754099772031030),(543,139104932995288),(548,119860996235379),(549,842273747646120104),(551,119860928594035),(581,846825948315481241548315213846),(585,100066162573335),(586,76473819441644816049496094),(587,98967590625448),(592,131953476337832),(605,554663030772336848386302378015),(611,1022419932166848682),(644,1013431425616593053),(645,1017933375104016498),(650,41875225666782005104206695762565955729),(651,1135030266232520860),(655,10671538315),(657,986391133402873998),(662,75264524637605818181157058),(663,6490975257729960970378613618901014),(669,12483747975),(671,1884387),(672,1859699),(675,1080963976730959895),(682,136904768463029),(685,69518990575008656518766624),(686,103916131229862),(706,16174710963),(725,16913399932),(727,8264952087524081336353),(728,1035947771734081670),(750,15503999145),(752,9187564036076602826866),(757,6973711533059362496566),(764,126458870874145),(770,9150593986729276547159),(771,1135043461982617715),(772,1135043461982355571),(773,626472622134502461034737270899),(778,1121498023584948377),(794,16846119026),(805,121510666330227),(807,101716906524814),(812,66497856869814173953056908),(822,9298167939323382153304),(826,3514655),(833,8264852994036614610977),(838,824242854582894622),(841,1622175),(848,126453636219014),(872,3547457),(876,15436529718),(880,711649014735487006),(883,98967590600846),(890,284755528881373903497283764246),(900,644047734210551830),(905,3514721),(909,80273610948714),(933,3416445),(937,86871620321313),(938,86871887847454),(944,8892393559568301883424),(996,10604478497),(1009,16107405340),(1019,27808651527870649867649038),(1031,284753715308082447079826571286),(1052,12618550327599749095446),(1061,86441553801710807428620317),(1086,126456388042891),(1090,37783212025546253090938909),(1111,16107610256),(1112,126451958161497),(1124,76473782579684614801621107),(1127,3383583),(1129,2213861508018545573910),(1130,11437373169657520209951),(1136,29058596896),(1139,3449209),(1143,1121520015293784209),(1150,98967590600871),(1151,132503702003891),(1165,123155906691105),(1180,270233571908829198),(1181,16644882552),(1183,1139513522008596634),(1189,9187564043223227007144),(1190,4612231017210325499933),(1191,3383643),(1195,4612208486017445126173),(1200,3383607),(1204,977334451627851808),(1212,3383639),(1215,819742004003135622),(1217,127005875388566),(1219,1117015865104736310),(1231,20871315488),(1237,10671571094),(1241,2048225),(1242,3416411),(1246,12765664863547799822362),(1251,16107421726),(1253,127005875323022),(1262,15503745190),(1263,252219173399347214),(1271,842274297670213779),(1272,1135030266030686301),(1275,4612208495361817772064),(1276,4612208486565724749856),(1284,6899793937529641377825),(1288,9298275992726473170974),(1296,102265722617994),(1303,175929981067296),(1306,1080987066475610142),(1342,16107913306),(1347,29319808829440772280672285),(1351,100617461899411),(1356,1441220603993653277),(1359,138554640236765),(1366,11409891470),(1382,1085494518957400233),(1396,10551929453568162258970),(1414,1126023616599269491),(1416,15101296856),(1421,15101264032),(1427,1126003273486385299),(1430,123155906789409),(1431,8892393559566422835232),(1437,309519770017737215563647942678),(1442,27808651527870649867649046),(1445,1121528813870399654),(1450,15101296800),(1464,1558357077675171922),(1471,111838699131638170830815282),(1480,127008761258150),(1481,75564763627946491797192819),(1482,136351656902713),(1486,138554640228553),(1490,136904701657289),(1492,1103481976277581939),(1493,1441220604195176480),(1503,9298280537012527595635),(1507,1116992773749678110),(1517,1126003273486229651),(1525,9334894774494520754291),(1529,138554640236747),(1532,136354476007629),(1546,102815478571147),(1558,1121499123901980838),(1564,1040434330541932691),(1575,111611974123661),(1586,1135007172124975158),(1588,132506184826913),(1589,15436873824),(1595,1126002723327918234),(1602,16107618358),(1618,7158160946752423837834),(1622,121510666264714),(1626,136905372827849),(1632,986391134678106271),(1635,56826413423925238221193362),(1641,136351858450599),(1646,137451504246938),(1654,9187577554024525258919),(1656,56826413423925238221193367),(1661,9261310487122358526118),(1662,132503232036894),(1672,15436333086),(1675,136904701657257),(1678,75868581678507264946225286),(1679,34760011924705551143452694),(1684,136354475475033),(1690,126458401448087),(1704,85222285762590),(1705,9150666051479267508390),(1711,9799065630),(1730,9150404784419448447030),(1738,6899906541816393212058),(1739,6899906537418346700947),(1743,8264983604474263158880),(1744,7158160953350030549130),(1746,309521584070549423609117614102),(1751,127005942538418),(1756,1040433780786249887),(1760,1121521114201645228),(1761,1139513522210095258),(1764,98967590600810),(1783,11437373169657520111647),(1791,15503540359),(1795,7158165463545855164550),(1799,15503999111),(1800,1117024664487215287),(1810,10671579275),(1815,11843201539279130247199),(1827,1085497817828180134),(1831,1884246),(1839,6973711525362110013470),(1843,1135026959979126877),(1872,16644964472),(1895,7158178974346951868550),(1897,16913318012),(1900,12987070831177367224352),(1901,15436316700),(1902,15436824666),(1908,1117024664016519257),(1917,100615985512595),(1945,86871888822305),(1946,123155906756641),(1952,873801143523885190),(1962,9187564042676491477209),(1970,86871620378763),(1972,136905372786861),(1974,873796745410429074),(1981,127008761233591),(2009,819742001720664094),(2014,7505105637502890508614596360028190),(2027,11409670183),(2031,138004884422877),(2033,16980385979),(2034,9150296712869919252510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577496 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2cbc0988a8f1a51 0x16c723849519fa 0x9045c889dd002a 0x400b80210fa6) (w 0xf4100801a807b 0x288403f86e1062a 0x9042a0853b13ba 0x1eec3e98001002e)) (q (w 0x288405180270042 0x9042a08b9102d6 0x2d2a00dc0170002 0x5400d80278a82) (w 0x6e00b80010482 0x11dc3e283c500f5 0x3bc3468fe51db2 0xc5437082c51306))) (q (q (w 0x1f543e187d30266 0xcac7b2403d8062 0xf404d802f0046 0x1b2436789790e26) (w 0xc543dd87d51756 0xd5400e853b0266 0x5400d80210062 0x9046dc8001002e)) (q (w 0x370200ec0170002 0x4cc00e8b4b1ed2 0x5c00082410036 0x127405f4001802a) (w 0xa8458d8b550ea6 0x72c00a82350026 0x2d52009c0210002 0x3d40068017817e)))) (q (q (q (w 0x9042a08b9102d6 0x1040e580210026 0x17e200dc0070002 0x400d82350012) (w 0x741208026803b 0x402080150036 0x2e7400b401b800e 0x8401881cb001a)) (q (w 0x5400080130036 0x72c00982410056 0x3600380010082 0x3d400480370d05) (w 0x16c31a85e1005e 0x10400d800d011e 0x1c00a80010396 0x45c037823a8003))) (q (q (w 0x2fcc0ab4007801e 0x14b421f83ba801b 0xd0c000400f9eaa 0x560ce80008027) (w 0x200bc2bb0001 0xe04000401b8706 0x860c38000803b 0x2011c1850001)) (q (w 0x5d400040278306 0xbe1ae80008057 0x2018c17b0001 0xd84000403782e2) (w 0xfe1b28000807b 0x2020c3630001 0xd9c00040438c66 0x12e1af8000808b))))) (q (q (q (q (w 0x2026c6390001 0x99c000404f86b2 0x14e1a9800080a3 0x202ac3850001) (w 0x604000405793de 0x17e593800080b3 0x2030c1ad0001 0x331c000406d99e2)) (q (w 0x1c666e800080df 0x203accfb0001 0x365400040798896 0x1fe305800080f7) (w 0x2040cdc30001 0x367c0004083898e 0x21e72f8000810b 0x2045ca090001))) (q (q (w 0x365c000408d8596 0x24e2f580008123 0x204cc3e90001 0xd6c000409f97b6) (w 0x2960ef80008143 0x2053cc150001 0x9ac00040a9985a 0x2b647f80008157)) (q (w 0x2057cb930001 0x3f8c00040b397d6 0xd601a8000816f 0xec205cc87d0001) (w 0x142c00040138026 0x30661c8000817f 0x2061cc770001 0x73400040c58582)))) (q (q (q (w 0x35e6608000819b 0x206dcf410001 0x6e400040dd8456 0x386767800081bf) (w 0x2071c1370001 0x148c00040e7873a 0x3b649f800081d7 0x1b9a000c0e90001)) (q (w 0x30c03880e9955a 0xcc411b80a880e3 0x33f408a841a81eb 0xca07bc29f01d2) (w 0x22c449d4033811e 0xc740b68edc81f3 0x23449d8ed301f2 0x393a07cc6d9002a))) (q (q (w 0x55c1f584b30872 0x3ee76e84db0522 0x393c21c8b710319 0x164323859d196a) (w 0xa9c02540ff89b6 0x9457488d50292 0x1d2c07d80ff06d2 0x1b2c4678961129e)) (q (w 0x1b6402c839b0d92 0x98a07dcedd1da6 0x16401281050872 0x40676e84db0db2) (w 0xfac01281051a3d 0xa4408b8157078a 0x41e76e84db0db2 0x1b2c4a7874b01fd)))))) (q (q (q (q (q (w 0x161207fc3990d92 0x52402581ab05c6 0xfe46278b450816 0x940c681050872) (w 0xdfc3158edb0afa 0xc5408380ff06d2 0xa8405c847b01f6 0x136c14d86d900b2)) (q (w 0x3b6207dcedd1da6 0x3b7476980fb0202 0x5405a80f91a22 0xa8448d8c6b011a) (w 0x3ee01980f9816a 0x3fe01580370449 0x62402581b70aa9 0x1b9c014807900ca))) (q (q (w 0x23c07a80950532 0x6bc0cf41019236 0x5405a808f0052 0x2a2083c08d01f2) (w 0x14414a8497065a 0x1ec6e4410981ea 0x54476d81090122 0x26c3fb871b0292)) (q (w 0x21bc21c810700fa 0x3d43e688811cce 0x3ec0808015011e 0x174a03dc08d01f2) (w 0xfbc25980130b2a 0x1d2c07e810305b2 0x98c368894f067e 0x10e438b870d0e1e)))) (q (q (q (w 0x5ac02b8e068027 0x11ec18883bb0666 0x136c3f880131db2 0x3b7476985bb1c9e) (w 0x23c179807b1a22 0x3ec08080b5002a 0x15e635808d01f2 0x1ee02880e301b5)) (q (w 0x26aa02bc05700b1 0xa401d803900c2 0x23405180b90d26 0xcc030c0570077) (w 0x4246d080ea8067 0x147c070409180ca 0x29404880d70156 0xc1c2aa8bbe8123))) (q (q (w 0x2ac05381b70096 0x26ac00a8ca500f6 0x2fc051808f1df6 0x18401980910a7e) (w 0x23c2d8407b80ae 0x24403d8e25014b 0xce02b803300c2 0x1fa02bc04d1366)) (q (w 0x684588405380a6 0xa7c0ff8a9f17e6 0x15c01980b5002a 0x208c1bf839880c3) (w 0x16a03dc0b10f36 0x2a643cc402f805e 0x1fe3e98fb30faa 0x2460e581db0379))))) (q (q (q (q (w 0x34740c6817907f1 0x20e2053c3bb1622 0x41476e805d05c2 0x654688849f004a) (w 0x6842058b55040a 0x29c033849f034a 0x2e400a80571366 0x2d401980610542)) (q (w 0xb4019405780b2 0xee01d80b500ae 0x13e407984451191 0x1541524057809a) (w 0x194148802880bb 0xc4a030c03b011e 0x2ec58882931a6a 0x1e402280431fbe))) (q (q (w 0x18414f81ff0536 0xcc01d808d038a 0xa4c31180a880c3 0xa405381a117e6) (w 0x3c00a805b011e 0x3e01d80590066 0x3c04d81af02d5 0xec05a8061002a)) (q (w 0xdc2ad8edc8053 0x2ec03186a10046 0x2dc49d8ed3011e 0x2d402c802d0052) (w 0x3a019c03b0066 0x2d401980290312 0x389401380a4801f 0x3e01d800f0052)))) (q (q (q (w 0x9464280bd1d41 0x16aa001c003012e 0x1bd43f184db01da 0x2f44498ee9150e) (w 0x3214750854714fa 0xc0248025019e 0x27dc2df83048007 0x3a842d5831d0bce)) (q (w 0xda40508057190a 0x140268041161a 0x212c1688886804f 0x212c4444029990a) (w 0x1fc014837f1046 0x54446940298fc6 0x3b402087e306d2 0x76c3c740338086))) (q (q (w 0x179c4ab8da50fc6 0xc7421c80330b56 0x271c2a38a7d0b6e 0x940138c851d42) (w 0x1a2013c003000a 0x3c414440338396 0x13ec06e84450196 0x13458687c9001e)) (q (w 0x2443e4403b8396 0xc013803b0083 0x7ec06d400380ca 0x1640078003004f) (w 0x25846f789c68007 0xb4418e80250d92 0x17746a98233019a 0x15400e88fc8077))))))) (q (q (q (q (q (q (w 0x1f8c0e8875480af 0x32146a9803b00ae 0x12c07383690bba 0xe0078003008a) (w 0x3212013c027001d 0x14a01dca7d04f6 0x1440018027002e 0x179c77480d480a7)) (q (w 0x3a842d580bd063a 0x2dfa030c025190a 0x23841bc87310e3e 0x179c3fa889d04e2) (w 0x271c2d585b7063a 0x1840028c851d42 0x5c24b824900a6 0x3c2a98027004a))) (q (q (w 0x160018051054e 0xa74019c0330081 0x1440138017092e 0x1602c8003000a) (w 0x151c2d58b3b14f9 0x253440840278906 0x34464240419046 0x1c41b4807d138e)) (q (w 0x29f201fc0cd007e 0xf146428547101e 0x22bc00383b902ee 0xa9c11482cd0136) (w 0x14e2a0800f004a 0x18644980bd1025 0x1b2401481db0a5d 0xc0435b89610cea)))) (q (q (q (w 0x271c0138061020a 0x1043cd4029804a 0x9c03080290162 0x334c02980170c12) (w 0x1342ee8d530466 0x334012803f0086 0xc153800f1bfe 0x47a001c541000a)) (q (w 0x1602180b30186 0x16400180330091 0x9e71783968007 0x124a014c6050cd9) (w 0xa468f80ef028a 0x945fc820713e2 0x12a409d81348053 0x196401480d31622))) (q (q (w 0x103c1de840b0c0e 0xf140ab83eb07f2 0x66c0238291022e 0x16c0268281009e) (w 0x125c15080650102 0x7ec06d8051053e 0x5c00780030a82 0xa7c24b81fb01b6)) (q (w 0xa60288003001e 0x1602180050089 0x21c0828709052d 0xfe1b4809300ae) (w 0x344013807d1fad 0x36144424027863a 0x9c41188110f36 0x13944fc4027809a))))) (q (q (q (q (w 0x1f0c3ea8a110f32 0x9c0664041978e 0xda4012803f0082 0x14022804b009a) (w 0x1160148003053e 0x134061829b023d 0x136c0094049853e 0x4e4c388131db2)) (q (w 0xc044b086c9145d 0x4c0124053820a 0x204405880138fae 0x8cc029881b1046) (w 0xa9c2c280171eda 0x1cc2029c0cd004a 0x2f1c3ea8fbd11c2 0x14e01282a700a6))) (q (q (w 0x41418e899f05f9 0x102013c02718ca 0x9c3ea879906fe 0x9415380cd00a6) (w 0x14022804900b6 0x160148003053e 0xc002802d18d1 0x26d40fb400380b2)) (q (w 0x1a542d58a7d000b 0x271c642802995d2 0x11600a80418fc6 0x4a44da89bd0c09) (w 0x2ba408286950d2e 0x208c00988108093 0x944f880491036 0x12601780028027)))) (q (q (q (w 0x84029cdff042d 0x124001800f0046 0xdc015805280af 0x5240078025008a) (w 0x11602b80490006 0x84112822301ed 0x3c6ff81490046 0x17c0c482188043)) (q (w 0x2cc07b801b007a 0x3c6ff81490086 0x2044002879a8037 0x6cc00c86951046) (w 0xc74364807a800b 0x6cc0028013119e 0x32002c025019a 0x3614b81170ac6))) (q (q (w 0x2e5417a80670285 0x9c00281bf062a 0x1e62002c025019a 0x143e187d5129a) (w 0x62c063800d00fa 0x16c5ce80470312 0xa6c07b897f01fe 0x33415080210036)) (q (w 0xa7c00181491bfe 0x160078049008a 0x1f2404580330109 0x124001800f1bfe) (w 0xb448d4003800a 0xe0018058800b 0xc70880e700b5 0x1ac43a400d801e)))))) (q (q (q (q (q (w 0x102c24584a91622 0xfe44bc88e7077a 0xe6c0ab86c90d9a 0xa8402680050522) (w 0x3bc04f810d062a 0xe42ae82251b5e 0x1e42b88035078a 0x15a47bd8b91092e)) (q (w 0x1440328541159a 0xc00680150482 0x17143b04013801e 0x20c4ef85691422) (w 0x36bc00280ef062a 0x314150829b1306 0x4c4e580ad00fa 0xc00680150482))) (q (q (w 0x1122001c059001e 0x5c17880d90c06 0x22403b88ae800b 0x14178811b0c06) (w 0xfe2002c0e5002e 0x3640ab864b024e 0x39400286150236 0x16027804d002e)) (q (w 0x1f8c006c1510051 0x946428a7d0027 0x664e3805b009a 0x29f43f1800d138d) (w 0x1400c400d990a 0x5c040806500b6 0x14468b849701b6 0xc2a0828f1722)))) (q (q (q (w 0x3a002c00f0522 0x99200cc5411c1e 0x740d385150c06 0x2cb479a891b01ca) (w 0xc00a8009174a 0x6e0e58017001e 0x125c00c80db000a 0x3c00185411a2e)) (q (w 0x1282002c02f00a2 0x39c2ee806f0506 0x660078005015e 0x2ea416f82390c4d) (w 0x39c2ee803f0096 0x8604d8297015e 0xbb425d896908e1 0x4c336402386d2))) (q (q (w 0xb8c238847b00ce 0x27c44e380230096 0x4e30180250a2e 0x4c08b81a519d9) (w 0x1c1de860303b2 0x26c14b8021054a 0x113c00c822d044a 0x2bc07385dd004a)) (q (w 0x140078003002a 0xf1401d4007811a 0x55c03e82930ade 0x28d414281ab195a) (w 0x15042ee803f0532 0xa140d54013804a 0x12c06480130a12 0x17745d28011007e))))) (q (q (q (q (w 0x3c00180250a82 0x1c005808d000a 0x3600680248017 0x2e046800b002a) (w 0x5c025801d0019 0x1400a80070016 0xe8c04c4007811a 0x2e00380370056)) (q (w 0x23400580410049 0x1e0038149002a 0x2e14c809501d1 0xc00580091235) (w 0x3c0028dff000e 0x246c03980008017 0x243e486831e6a 0x2c00181cb0036))) (q (q (w 0x3c0028dff000e 0x127c58d40018a82 0x407f8b2d1e66 0x37fc00381cb0016) (w 0x1640078003000a 0x16c00f80748003 0xc00a80010ae6 0x3db41894001801e)) (q (w 0x193c08480058182 0xc12080a9065a 0x24e2003c001001e 0x17404388ef0b5e) (w 0x2ac025836900aa 0x1f4199800701de 0xcb4327810901ea 0x3c00182410152)))) (q (q (q (w 0x3bc00240078002 0x1c79989c713be 0x42403e8333062a 0xc054832d0c9e) (w 0x16000800f0482 0x1e03e81bf1abd 0x1c79a88ef0ea5 0x5241998315006e)) (q (w 0x2a4196864f000a 0x3c00082410006 0x304046818a800f 0x1c79981bf1aa2) (w 0xc54002814900c6 0xcb4327807d0666 0x412080030152 0xa6c4a54005801e))) (q (q (w 0x3d4054832d000a 0x3c00180010482 0x26ac141806c8003 0x14404e82228007) (w 0x40188e25001e 0x37c11680510006 0xe02c800f0002 0x37c02880a31395)) (w 0x16400780030002 0x2001c3a70003 0x181530752 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h40 h55 h59 h61 h87 h88 h95 h103 h107 h117 h123 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u24 := (R u88 Z1182 88)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4013,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z818,(R u34 Z1911 34),Z3004⟩,⟨⟨Z305,(R Z4128 u117 117),Z305,Z305⟩,(R u82 Z1109 82),Z2228,Z3417⟩,⟨Z529,(R (R Z1367 u31 31) u59 59),Z2363,Z3737⟩,⟨Z659,Z1532,Z2693,Z3927⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4048,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z901 82),(R (R (R u103 Z2007 103) u104 104) u119 119),Z3113⟩,⟨⟨(R u103 (R u87 Z345 87) 103),Z4145,(R u103 (R u87 Z345 87) 103),(R u103 (R u87 Z345 87) 103)⟩,(R u88 (R u87 Z1218 87) 88),Z2269,Z3495⟩,⟨(R Z564 u107 107),(R u32 Z1406 32),(R u127 (R u103 Z2422 103) 127),Z3806⟩,⟨Z715,(R u34 (R u1 Z1666 1) 34),Z2762,(R Z3950 u107 107)⟩⟩,⟨⟨⟨Z172,(R Z4082 u107 107),Z172,Z172⟩,(R u87 Z961 87),Z2089,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u1 Z424 1),(R Z4161 u117 117),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1273,Z2310,Z3594⟩,⟨Z614,(R Z1446 u96 96),(R Z2539 u117 117),Z3863⟩,⟨Z772,(R u98 Z1742 98),(R u55 (R u40 Z2862 40) 55),(R Z3970 u107 107)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4101,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1032,(R u98 Z2148 98),Z3317⟩,⟨Z488,(R u82 Z1319 82),Z2337,Z3642⟩,⟨Z633,(R Z1495 u95 95),Z2624,(R Z3907 u107 107)⟩,⟨(R u32 Z789 32),(R u98 Z1828 98),(R Z2962 u123 123),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4034,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z828 u96 96),(R u34 Z1922 34),Z3013⟩,⟨⟨(R u103 Z330 103),Z4132,(R u103 Z330 103),(R u103 Z330 103)⟩,(R u82 Z1119 82),Z2232,Z3437⟩,⟨Z533,Z1381,Z2368,Z3749⟩,⟨Z665,Z1536,Z2699,Z3932⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4054 u107 107),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z907 82),(R u40 Z2025 40),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z384,Z4149,Z384,Z384⟩,Z1236,(R Z2273 u107 107),Z3525⟩,⟨Z590,(R u32 Z1413 32),(R u40 Z2446 40),Z3830⟩,⟨Z721,(R u98 (R u65 Z1692 65) 98),Z2793,Z3955⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4086,(R Z191 u66 66),(R Z191 u66 66)⟩,Z970,(R Z2111 u107 107),Z3211⟩,⟨⟨(R u65 Z440 65),Z4165,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1282,Z2322,Z3614⟩,⟨Z618,Z1464,(R u34 (R u18 Z2561 18) 34),Z3873⟩,⟨(R Z776 u95 95),(R u103 Z1778 103),Z2912,Z3974⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4116 u107 107),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u87 Z1052 87),(R u98 Z2157 98),Z3323⟩,⟨Z497,(R u82 Z1328 82),Z2342,Z3670⟩,⟨Z645,Z1500,(R (R Z2642 u119 119) u123 123),(R Z3913 u117 117)⟩,⟨(R u32 Z794 32),(R Z1850 u104 104),Z2968,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4040,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1948 98),Z3071⟩,⟨⟨(R u87 Z334 87),(R Z4136 u117 117),(R u87 Z334 87),(R u87 Z334 87)⟩,(R u88 (R u87 Z1158 87) 88),Z2242,Z3456⟩,⟨Z544,(R (R Z1392 u95 95) u123 123),Z2374,Z3760⟩,⟨Z669,(R Z1548 u96 96),Z2706,Z3936⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4058,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 (R Z916 u66 66) 82),(R u40 (R Z2032 u39 39) 40),(R u127 Z3153 127)⟩,⟨⟨(R Z401 u104 104),(R Z4153 u117 117),(R Z401 u104 104),(R Z401 u104 104)⟩,Z1259,Z2283,Z3572⟩,⟨Z598,Z1429,(R Z2484 u128 128),Z3841⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),(R Z2800 u117 117),Z3959⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4093 u117 117),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z998 82),(R u34 Z2119 34),Z3223⟩,⟨(R u65 Z447 65),Z1287,Z2326,Z3619⟩,⟨Z622,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3881⟩,⟨(R u32 Z780 32),Z1799,(R (R Z2935 u59 59) u61 61),Z3978⟩⟩,⟨⟨⟨Z262,(R Z4120 u107 107),Z262,Z262⟩,Z1076,Z2166,Z3328⟩,⟨Z513,Z1337,Z2354,Z3716⟩,⟨Z650,(R u32 Z1504 32),Z2647,Z3917⟩,⟨Z804,(R Z1875 u39 39),Z2991,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4044,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 (R u65 Z864 65) 82),(R u103 Z1997 103),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u103 Z341 103),Z4140,(R u103 Z341 103),(R u103 Z341 103)⟩,(R u88 (R u87 Z1211 87) 88),Z2265,Z3465⟩,⟨(R Z560 u107 107),(R u32 Z1399 32),Z2379,Z3765⟩,⟨Z695,(R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64),(R u55 Z2716 55),Z3940⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4062,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u87 Z950 87),Z2076,(R u127 Z3166 127)⟩,⟨⟨(R u1 Z414 1),Z4157,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1265,(R (R Z2302 u47 47) u61 61),Z3579⟩,⟨Z608,(R Z1441 u96 96),Z2488,Z3854⟩,⟨Z755,(R u98 Z1736 98),(R u63 (R u55 Z2811 55) 63),Z3964⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4097,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u88 (R u82 Z1009 82) 88),(R u34 Z2134 34),(R Z3227 u128 128)⟩,⟨Z455,(R u18 Z1303 18),Z2331,Z3635⟩,⟨Z628,Z1482,(R u55 Z2601 55),Z3899⟩,⟨Z784,(R u40 (R u34 Z1812 34) 40),Z2958,Z3984⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4124,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1094 18),(R (R Z2196 u47 47) u59 59),Z3341⟩,⟨Z522,Z1349,Z2358,Z3724⟩,⟨Z654,(R u32 Z1513 32),Z2681,Z3921⟩,⟨Z810,(R Z1903 u117 117),Z2997,Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4014,(R u65 Z24 65),(R u65 Z24 65)⟩,Z821,(R u40 (R u34 Z1916 34) 40),Z3007⟩,⟨⟨(R (R Z323 u23 23) u39 39),Z4129,(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,(R u88 (R u82 Z1113 82) 88),Z2229,Z3427⟩,⟨Z530,Z1369,Z2364,Z3739⟩,⟨Z660,Z1533,Z2695,(R Z3929 u107 107)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4049,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z902 82),(R (R (R u103 Z2008 103) u104 104) u119 119),Z3117⟩,⟨⟨(R u103 (R u87 Z346 87) 103),Z4146,(R u103 (R u87 Z346 87) 103),(R u103 (R u87 Z346 87) 103)⟩,(R u88 Z1227 88),(R Z2270 u107 107),Z3496⟩,⟨Z565,(R u32 Z1407 32),(R u127 Z2424 127),Z3816⟩,⟨Z718,(R u34 (R u1 Z1668 1) 34),Z2767,Z3951⟩⟩,⟨⟨⟨Z185,Z4083,Z185,Z185⟩,(R u87 Z962 87),Z2096,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4162,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1274,Z2311,Z3595⟩,⟨Z615,Z1447,(R u34 (R u18 Z2551 18) 34),Z3864⟩,⟨(R Z773 u95 95),(R u98 (R Z1745 u66 66) 98),(R u55 (R u40 Z2865 40) 55),Z3971⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4102,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1043,(R u98 Z2151 98),Z3318⟩,⟨Z489,(R u82 Z1322 82),Z2338,Z3644⟩,⟨Z634,(R Z1496 u95 95),Z2630,Z3908⟩,⟨Z790,(R u98 Z1829 98),(R Z2964 u123 123),(R Z3995 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4036,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z829 u96 96),(R u98 Z1936 98),Z3015⟩,⟨⟨Z331,Z4133,Z331,Z331⟩,(R u82 Z1120 82),Z2233,Z3439⟩,⟨Z539,(R Z1388 u95 95),Z2369,Z3756⟩,⟨Z666,Z1545,(R u55 Z2701 55),Z3933⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4055,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z909 82),(R u40 Z2026 40),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u88 Z385 88),Z4150,(R u88 Z385 88),(R u88 Z385 88)⟩,Z1248,(R Z2274 u107 107),Z3553⟩,⟨Z591,Z1423,(R (R Z2458 u47 47) u64 64),Z3833⟩,⟨Z722,(R u98 (R u65 Z1694 65) 98),Z2794,(R Z3956 u117 117)⟩⟩,⟨⟨⟨Z194,Z4090,Z194,Z194⟩,(R u18 Z974 18),(R Z2112 u107 107),Z3212⟩,⟨⟨(R u65 Z441 65),Z4166,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1283,Z2323,Z3615⟩,⟨Z619,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3874⟩,⟨Z777,(R u103 Z1779 103),Z2922,Z3975⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4117 u107 107),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1057,(R u98 Z2158 98),Z3324⟩,⟨Z498,(R u82 Z1329 82),Z2343,Z3690⟩,⟨Z646,(R u32 Z1501 32),(R Z2643 u119 119),Z3914⟩,⟨Z795,Z1852,Z2971,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4041,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1949 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u103 Z335 103),Z4137,(R u103 Z335 103),(R u103 Z335 103)⟩,(R u88 (R u87 Z1161 87) 88),Z2247,Z3460⟩,⟨Z546,(R (R Z1393 u95 95) u123 123),Z2375,Z3762⟩,⟨Z670,(R u32 (R (R Z1627 u24 24) u31 31) 32),Z2710,Z3937⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4059,(R u65 Z126 65),(R u65 Z126 65)⟩,Z917,Z2064,(R u127 Z3154 127)⟩,⟨⟨Z406,Z4154,Z406,Z406⟩,Z1260,(R (R Z2297 u47 47) u61 61),Z3574⟩,⟨Z600,Z1430,(R (R Z2485 u104 104) u128 128),Z3842⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1730 98),(R Z2802 u117 117),Z3960⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4094 u117 117),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1000 82),(R u34 Z2122 34),(R Z3224 u128 128)⟩,⟨(R u65 Z449 65),Z1288,Z2328,Z3620⟩,⟨Z625,Z1478,Z2594,Z3895⟩,⟨Z781,(R u40 (R u34 Z1800 34) 40),(R (R Z2938 u59 59) u61 61),Z3979⟩⟩,⟨⟨⟨Z275,(R Z4121 u107 107),Z275,Z275⟩,(R u18 Z1081 18),(R (R Z2191 u47 47) u59 59),Z3333⟩,⟨Z517,Z1341,Z2355,Z3718⟩,⟨Z651,Z1507,Z2678,Z3918⟩,⟨Z805,(R u103 Z1880 103),Z2992,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4045 u117 117),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 (R u65 Z866 65) 82),(R u103 Z1999 103),(R Z3097 u64 64)⟩,⟨⟨(R u103 (R u87 Z342 87) 103),Z4142,(R u103 (R u87 Z342 87) 103),(R u103 (R u87 Z342 87) 103)⟩,(R u88 (R u87 Z1212 87) 88),Z2266,Z3467⟩,⟨(R Z561 u107 107),(R u32 Z1400 32),(R u127 Z2411 127),Z3771⟩,⟨Z702,(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),(R Z2725 u61 61),Z3944⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4063,(R u65 Z130 65),(R u65 Z130 65)⟩,Z951,Z2077,(R Z3175 u117 117)⟩,⟨⟨(R u1 Z417 1),(R Z4158 u117 117),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1267,Z2303,Z3589⟩,⟨Z610,(R Z1442 u96 96),Z2499,Z3858⟩,⟨Z761,(R u98 Z1737 98),(R u63 (R u55 Z2817 55) 63),Z3965⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4098,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1011 82),(R u34 Z2135 34),(R Z3229 u128 128)⟩,⟨Z459,(R u18 Z1306 18),Z2332,Z3637⟩,⟨Z630,Z1490,(R u55 Z2606 55),Z3901⟩,⟨(R u32 Z785 32),(R u34 Z1813 34),(R Z2959 u123 123),Z3985⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4125,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u88 (R u82 Z1103 82) 88),Z2223,Z3384⟩,⟨Z524,(R (R Z1363 u31 31) u59 59),Z2359,Z3730⟩,⟨Z656,(R u32 Z1514 32),Z2682,Z3923⟩,⟨Z812,Z1905,Z2998,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4015,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z824 u96 96),(R u40 (R u34 Z1917 34) 40),Z3010⟩,⟨⟨Z328,Z4130,Z328,Z328⟩,(R u88 (R u82 Z1114 82) 88),Z2230,Z3432⟩,⟨Z531,Z1370,Z2365,Z3741⟩,⟨Z663,Z1534,Z2696,Z3930⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4051,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z903 82),(R (R (R u103 Z2009 103) u104 104) u119 119),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z353,Z4147,Z353,Z353⟩,(R (R u88 Z1234 88) u96 96),(R Z2271 u107 107),Z3498⟩,⟨Z575,(R u32 Z1411 32),(R u127 (R u103 Z2428 103) 127),Z3817⟩,⟨Z719,(R u34 (R u1 Z1669 1) 34),Z2768,Z3952⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4084,(R Z188 u66 66),(R Z188 u66 66)⟩,Z963,Z2097,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4163,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1277,Z2315,Z3596⟩,⟨Z616,Z1453,(R u34 (R u18 Z2557 18) 34),Z3866⟩,⟨(R Z774 u95 95),Z1746,(R u88 Z2898 88),Z3972⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4114 u107 107),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1046 u23 23),(R u98 Z2152 98),Z3319⟩,⟨Z491,(R u82 Z1323 82),Z2339,Z3651⟩,⟨Z639,(R Z1497 u95 95),Z2636,Z3909⟩,⟨(R u32 Z791 32),(R u98 Z1839 98),Z2965,(R Z3996 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4037,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1937 98),Z3016⟩,⟨⟨(R u87 Z332 87),Z4134,(R u87 Z332 87),(R u87 Z332 87)⟩,(R u82 Z1121 82),Z2235,Z3445⟩,⟨Z541,(R (R Z1389 u95 95) u123 123),Z2370,Z3758⟩,⟨Z667,Z1546,(R u55 Z2703 55),Z3934⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4056,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z910 82),(R u40 Z2029 40),(R Z3123 u128 128)⟩,⟨⟨(R u88 Z387 88),Z4151,(R u88 Z387 88),(R u88 Z387 88)⟩,Z1251,Z2276,Z3559⟩,⟨Z594,Z1424,Z2462,Z3835⟩,⟨Z723,(R u98 (R u65 Z1695 65) 98),Z2795,Z3957⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4091,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z986 18),(R Z2114 u107 107),Z3220⟩,⟨⟨(R u65 Z443 65),Z4167,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1285,Z2324,Z3616⟩,⟨Z620,(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3875⟩,⟨Z778,(R u103 Z1791 103),(R (R Z2933 u59 59) u61 61),(R Z3976 u117 117)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4118 u107 107),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u87 Z1063 87),(R u98 Z2160 98),Z3325⟩,⟨(R Z510 u66 66),(R u82 Z1331 82),Z2344,Z3697⟩,⟨Z647,(R u32 Z1502 32),(R (R Z2645 u119 119) u123 123),Z3915⟩,⟨(R u32 Z796 32),Z1860,Z2989,Z4000⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4042,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1950 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u103 (R u87 Z336 87) 103),Z4138,(R u103 (R u87 Z336 87) 103),(R u103 (R u87 Z336 87) 103)⟩,(R u87 Z1167 87),Z2261,Z3462⟩,⟨Z550,Z1394,Z2376,Z3763⟩,⟨Z671,(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),(R u55 Z2712 55),Z3938⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4060 u117 117),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z940 u23 23),Z2065,(R u127 Z3162 127)⟩,⟨⟨(R u1 Z408 1),Z4155,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1262,(R (R Z2299 u47 47) u61 61),Z3575⟩,⟨Z604,Z1436,(R (R Z2486 u104 104) u128 128),Z3848⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1731 98),(R Z2804 u117 117),Z3961⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4095,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u88 (R u82 Z1007 82) 88),(R u34 Z2125 34),(R Z3225 u128 128)⟩,⟨(R u65 Z450 65),(R u18 Z1293 18),Z2329,Z3632⟩,⟨Z626,Z1479,(R u55 Z2595 55),Z3896⟩,⟨Z782,(R u40 (R u34 Z1810 34) 40),Z2947,Z3980⟩⟩,⟨⟨⟨Z277,(R Z4122 u107 107),Z277,Z277⟩,(R u18 Z1082 18),(R (R Z2193 u47 47) u59 59),Z3337⟩,⟨Z518,Z1343,Z2356,Z3719⟩,⟨Z652,Z1509,Z2679,Z3919⟩,⟨Z807,(R u103 Z1882 103),Z2994,(R Z4007 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4046,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z894 18),(R u103 Z2002 103),Z3111⟩,⟨⟨(R u87 Z343 87),(R Z4143 u117 117),(R u87 Z343 87),(R u87 Z343 87)⟩,(R u88 (R u87 Z1214 87) 88),Z2267,Z3488⟩,⟨(R Z562 u107 107),(R u32 Z1401 32),(R u127 (R u103 Z2416 103) 127),Z3773⟩,⟨Z706,Z1659,Z2753,Z3945⟩⟩,⟨⟨⟨Z139,Z4064,Z139,Z139⟩,Z952,Z2086,Z3177⟩,⟨⟨(R u1 Z421 1),(R Z4159 u117 117),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1268,Z2307,Z3591⟩,⟨Z612,(R Z1443 u96 96),Z2511,Z3860⟩,⟨Z763,(R u98 Z1739 98),Z2859,Z3967⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4099,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1012 82),(R u34 Z2137 34),(R u127 Z3255 127)⟩,⟨(R Z484 u2 2),(R u18 Z1308 18),Z2333,Z3639⟩,⟨Z631,Z1493,(R u55 Z2607 55),Z3902⟩,⟨(R u32 Z787 32),(R u34 Z1815 34),(R Z2960 u123 123),Z3986⟩⟩,⟨⟨⟨Z300,Z4126,Z300,Z300⟩,(R u82 Z1107 82),Z2224,Z3385⟩,⟨Z525,(R (R Z1364 u31 31) u59 59),Z2361,Z3733⟩,⟨Z657,(R u32 Z1515 32),Z2690,Z3924⟩,⟨Z814,(R u40 (R u34 Z1906 34) 40),Z3001,Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4016,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z827 u96 96),(R u40 (R u34 Z1918 34) 40),Z3012⟩,⟨⟨(R u87 Z329 87),Z4131,(R u87 Z329 87),(R u87 Z329 87)⟩,(R u88 (R u82 Z1115 82) 88),Z2231,Z3434⟩,⟨Z532,Z1375,Z2367,Z3745⟩,⟨Z664,Z1535,Z2697,Z3931⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4052,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z906 82),(R (R u103 Z2010 103) u119 119),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u40 Z357 40),Z4148,(R u40 Z357 40),(R u40 Z357 40)⟩,Z1235,(R Z2272 u107 107),Z3505⟩,⟨Z588,(R u32 Z1412 32),Z2435,Z3823⟩,⟨Z720,(R u98 (R u65 Z1689 65) 98),Z2776,Z3954⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4085,(R Z190 u66 66),(R Z190 u66 66)⟩,Z967,Z2109,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4164,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1280,Z2319,Z3613⟩,⟨Z617,Z1455,(R u34 (R u18 Z2560 18) 34),Z3868⟩,⟨(R Z775 u95 95),(R Z1769 u39 39),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3973⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4115 u107 107),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u87 Z1051 87),(R u98 Z2154 98),Z3321⟩,⟨Z492,(R u82 Z1325 82),Z2341,Z3661⟩,⟨Z643,(R Z1499 u95 95),(R (R Z2641 u119 119) u123 123),Z3911⟩,⟨(R u32 Z793 32),(R u98 Z1841 98),Z2966,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4039 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1938 98),Z3017⟩,⟨⟨(R u103 Z333 103),Z4135,(R u103 Z333 103),(R u103 Z333 103)⟩,(R u88 (R u87 Z1156 87) 88),Z2240,Z3452⟩,⟨Z543,(R (R Z1390 u95 95) u123 123),Z2371,Z3759⟩,⟨Z668,(R Z1547 u96 96),(R u55 Z2704 55),(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4057,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z914 82),(R u40 Z2031 40),(R u127 Z3151 127)⟩,⟨⟨(R u88 Z396 88),Z4152,(R u88 Z396 88),(R u88 Z396 88)⟩,Z1256,Z2281,Z3560⟩,⟨Z597,Z1428,(R (R Z2482 u104 104) u128 128),Z3840⟩,⟨Z724,(R u34 Z1719 34),Z2799,Z3958⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4092,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u88 (R u82 Z997 82) 88),(R Z2116 u107 107),Z3222⟩,⟨(R u65 Z446 65),Z1286,Z2325,Z3618⟩,⟨Z621,(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3879⟩,⟨Z779,(R Z1796 u107 107),(R (R Z2934 u59 59) u61 61),Z3977⟩⟩,⟨⟨⟨Z244,(R (R Z4119 u107 107) u117 117),Z244,Z244⟩,(R Z1074 u117 117),(R u98 Z2163 98),Z3327⟩,⟨Z512,(R u82 Z1332 82),Z2345,Z3706⟩,⟨Z648,(R u32 Z1503 32),(R (R Z2646 u119 119) u123 123),Z3916⟩,⟨(R u32 Z797 32),Z1872,Z2990,Z4004⟩⟩⟩,⟨⟨⟨⟨Z88,Z4043,Z88,Z88⟩,(R u82 (R u65 Z862 65) 82),(R u103 Z1995 103),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u87 Z340 87),Z4139,(R u87 Z340 87),(R u87 Z340 87)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),Z2262,Z3463⟩,⟨Z555,(R u32 Z1395 32),Z2378,Z3764⟩,⟨Z694,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u55 Z2713 55),Z3939⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4061,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u87 Z948 87),Z2070,(R u127 Z3163 127)⟩,⟨⟨(R u1 Z411 1),Z4156,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1264,(R (R Z2300 u47 47) u61 61),Z3578⟩,⟨Z607,Z1440,(R (R Z2487 u104 104) u128 128),Z3849⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1735 98),(R u63 (R u55 Z2808 55) 63),Z3962⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4096,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u88 (R u82 Z1008 82) 88),(R u34 Z2131 34),(R Z3226 u128 128)⟩,⟨(R u65 Z452 65),(R u18 Z1297 18),Z2330,Z3633⟩,⟨Z627,Z1480,(R u55 Z2600 55),Z3897⟩,⟨(R u32 Z783 32),(R u40 (R u34 Z1811 34) 40),Z2948,Z3983⟩⟩,⟨⟨⟨Z288,(R Z4123 u107 107),Z288,Z288⟩,(R u18 Z1083 18),(R (R Z2195 u47 47) u59 59),Z3339⟩,⟨Z519,Z1344,Z2357,Z3722⟩,⟨Z653,Z1510,Z2680,Z3920⟩,⟨Z808,(R u103 Z1893 103),Z2995,(R Z4008 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4047,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 (R Z900 u2 2) 18),(R (R (R u103 Z2005 103) u104 104) u119 119),Z3112⟩,⟨⟨(R u103 Z344 103),(R Z4144 u117 117),(R u103 Z344 103),(R u103 Z344 103)⟩,(R u88 (R u87 Z1215 87) 88),Z2268,Z3493⟩,⟨(R Z563 u107 107),Z1404,(R u127 Z2418 127),Z3774⟩,⟨Z713,(R u34 (R u1 Z1663 1) 34),Z2755,Z3947⟩⟩,⟨⟨⟨Z141,(R Z4081 u107 107),Z141,Z141⟩,(R u87 Z960 87),Z2088,Z3196⟩,⟨⟨(R u1 Z423 1),(R Z4160 u117 117),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1271,Z2309,Z3593⟩,⟨Z613,(R Z1445 u96 96),(R Z2537 u117 117),Z3861⟩,⟨(R Z771 u95 95),(R u98 Z1740 98),(R u55 Z2860 55),Z3968⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4100,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1023,(R u98 Z2145 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨Z486,(R u82 Z1316 82),Z2335,Z3641⟩,⟨Z632,(R Z1494 u95 95),Z2623,Z3905⟩,⟨Z788,(R u98 Z1827 98),(R Z2961 u123 123),Z3991⟩⟩,⟨⟨⟨Z302,Z4127,Z302,Z302⟩,(R u82 Z1108 82),Z2227,Z3412⟩,⟨Z528,(R (R Z1366 u31 31) u59 59),Z2362,Z3735⟩,⟨Z658,(R u32 Z1516 32),Z2691,Z3926⟩,⟨Z816,(R u34 Z1910 34),Z3003,Z4012⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
