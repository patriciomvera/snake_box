import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2563694 : Store4 := (node (node (node (node (node (lf 155655) (lf 92487031319405306755432466) (lf 136903762043033) (lf 3359067)) (node (lf 17044108140551) (lf 1531963) (lf 133606435250403) (lf 10200834072)) (node (lf 18144022437905) (lf 56630151012359) (lf 1666395641519816786) (lf 123156980039726)) (node (lf 58827831877675) (lf 63227623530515) (lf 3244303) (lf 16107962464))) (node (node (lf 1400975) (lf 12416622771) (lf 120410617757850) (lf 3539303)) (node (lf 101715094446217) (lf 102816283967642) (lf 1612345848116068390) (lf 10469228572)) (node (lf 319523) (lf 14564270279) (lf 136905641320629) (lf 119859250413626)) (node (lf 7315234859) (lf 5973385299) (lf 3211559) (lf 128658296356966))) (node (node (lf 25840603750407) (lf 11437260579666835947558) (lf 139103053766813) (lf 3309941)) (node (lf 12550643867) (lf 1135011022429847708) (lf 136904835915977) (lf 286750)) (node (lf 56628540153895) (lf 129207314800843) (lf 16980549869) (lf 2064451)) (node (lf 26941189316623) (lf 48934106587207) (lf 3359035) (lf 26941189316623))) (node (node (lf 792721505079378060) (lf 3825655833) (lf 6376087639) (lf 83572547584016)) (node (lf 8117414157133615939724) (lf 1441185969377509408) (lf 1941613) (lf 2064414)) (node (lf 3825541159) (lf 5302214671) (lf 138555110064352) (lf 133055269191766)) (node (lf 3288670225) (lf 66526426882133) (lf 3293509) (lf 3288670225)))) (node (node (node (lf 4764852231) (lf 133603213631667) (lf 51133398278171) (lf 3244381)) (node (lf 30238650327059) (lf 32439015923739) (lf 827491) (lf 113259898847256)) (node (lf 6509830175) (lf 98531217821732469624815622) (lf 134706483716275) (lf 113261912113206)) (node (lf 10994736881380184383522) (lf 63228026183699) (lf 3359007) (lf 15435874405))) (node (node (lf 1663147) (lf 12685090997) (lf 53332555816989) (lf 3359083)) (node (lf 7969822190145161576596) (lf 4094124061) (lf 127008828350631) (lf 113260167282716)) (node (lf 434217) (lf 14564270217) (lf 9298276040562678857908) (lf 128655343566906)) (node (lf 7315365933) (lf 5973385237) (lf 3457327) (lf 16913317990))) (node (node (lf 9961593105863934074886) (lf 101717107957927) (lf 139103053717661) (lf 3449251)) (node (lf 119859250954395) (lf 516143) (lf 9150666052578913616040) (lf 548894)) (node (lf 56628540137479) (lf 1053962173398221003) (lf 16980353213) (lf 13825253454)) (node (lf 11142112669538808283150) (lf 12617996333166656798742) (lf 3277117) (lf 11142112669538808283150))) (node (node (lf 1812127763) (lf 3825639449) (lf 6376054815) (lf 102264245534736)) (node (lf 18144022454287) (lf 811075) (lf 132507057873069) (lf 14362001443)) (node (lf 11879653543) (lf 113813078204559) (lf 3227907) (lf 14630559834)) (node (lf 97318524493969) (lf 66526426882121) (lf 3342663) (lf 97318524493969)))) (node (node (node (lf 110511187435657) (lf 1482805) (lf 12765570287955624935450) (lf 3490145)) (node (lf 47832447049751) (lf 11584834533905444192282) (lf 1876195) (lf 10201374744)) (node (lf 53328528777233) (lf 127008023109831) (lf 134156727894194) (lf 12214640694)) (node (lf 15772000427) (lf 133605092925651) (lf 3490079) (lf 1966181))) (node (node (lf 13758603405) (lf 16443220149) (lf 123709890978005) (lf 3244397)) (node (lf 1269787) (lf 139100906021045) (lf 127008761233574) (lf 10469810204)) (node (lf 1876137) (lf 58829174317131) (lf 1693419988130267224) (lf 16912957498)) (node (lf 12685025453) (lf 16443416787) (lf 3277107) (lf 16913350762))) (node (node (lf 13892968591) (lf 101167352135830) (lf 9298167940976811344028) (lf 3416479)) (node (lf 121506840682651) (lf 4228309023) (lf 1630362445917470762) (lf 15033171998)) (node (lf 127005338443943) (lf 761933) (lf 778303) (lf 16107814990)) (node (lf 96768768688270) (lf 119311441649815) (lf 3473729) (lf 96768768688270))) (node (node (lf 5570256915) (lf 101717107974297) (lf 12986944728738600517664) (lf 9664503824)) (node (lf 86441664369572614550798350) (lf 1745097) (lf 9298240007368016167084) (lf 15704342563)) (node (lf 12416589993) (lf 113813011087502) (lf 3326211) (lf 16107913306)) (node (lf 1080961229026328744) (lf 66526963769369) (lf 3490127) (lf 1080961229026328744)))) (node (node (node (lf 1269901) (lf 4094107701) (lf 120960977617098) (lf 3309923)) (node (lf 14362787991) (lf 846779546229620890) (lf 1892455) (lf 16107372568)) (node (lf 6509830161) (lf 598087) (lf 66528306159701) (lf 136351656640566)) (node (lf 15772115115) (lf 133055269994707) (lf 3260709) (lf 16643981413))) (node (node (lf 1171471) (lf 31339772796967) (lf 139103053766869) (lf 3359091)) (node (lf 32437673615379) (lf 139100905971869) (lf 13282128667113555558440) (lf 16107405340)) (node (lf 125356406571176) (lf 13893214411) (lf 16712114361) (lf 15704342595)) (node (lf 8707709976289488486540) (lf 16443482325) (lf 3424567) (lf 16913416306))) (node (node (lf 88520417992841) (lf 1515577) (lf 6510338139) (lf 3441023)) (node (lf 121508719730829) (lf 3825606689) (lf 129758144512202) (lf 15704342558)) (node (lf 126455515512999) (lf 15906611405) (lf 2072801) (lf 123159664394326)) (node (lf 3288719405) (lf 118761685827734) (lf 3178821) (lf 3288719405))) (node (node (lf 116560313385109) (lf 136901614297241) (lf 1859683) (lf 136349106503696)) (node (lf 18144022470681) (lf 125358554317000) (lf 16175177905) (lf 2064419)) (node (lf 15637881001) (lf 6510157841) (lf 3514795) (lf 15033213024)) (node (lf 63225475784723) (lf 123709622509769) (lf 3359063) (lf 63225475784723))))) (node (node (node (node (lf 1161964990027153414) (lf 102816619602099) (lf 123709622493337) (lf 3391835)) (node (lf 30238650343447) (lf 33539064487979) (lf 128658297356515) (lf 100065759117336)) (node (lf 2214846489) (lf 56630687883271) (lf 1666395641519816754) (lf 16107552814)) (node (lf 58827831894059) (lf 63228026216531) (lf 3244315) (lf 133055940280416))) (node (node (lf 1663119) (lf 12685058227) (lf 1810525) (lf 3211625)) (node (lf 119307280490633) (lf 1548349) (lf 1612345298024710182) (lf 10469269532)) (node (lf 352291) (lf 15638012103) (lf 139104664576213) (lf 123157785346106)) (node (lf 4094042157) (lf 6241820755) (lf 3309863) (lf 16108011622))) (node (node (lf 43432789794823) (lf 11437260579666835947542) (lf 123709890928797) (lf 3252619)) (node (lf 14698127515) (lf 1135011022027194524) (lf 136904835915945) (lf 11677319198)) (node (lf 30239724199943) (lf 14698537163) (lf 16980549853) (lf 117661569302606)) (node (lf 11142112670088899674150) (lf 47834326425623) (lf 3391803) (lf 11142112670088899674150))) (node (node (lf 792721505079378056) (lf 8120639543) (lf 6376087631) (lf 85771570872336)) (node (lf 8117414155484147122316) (lf 581699) (lf 1639370194458083372) (lf 12214255651)) (node (lf 3825606697) (lf 5302181903) (lf 3162371) (lf 136353804124246)) (node (lf 11215841098488869093392) (lf 53332287348809) (lf 3342661) (lf 11215841098488869093392)))) (node (node (node (lf 2617434119) (lf 102266796671155) (lf 51133398212635) (lf 3318163)) (node (lf 47830836371475) (lf 11584834534455804051498) (lf 860261) (lf 117657945423896)) (node (lf 18143888220177) (lf 118211393167559) (lf 134706483585203) (lf 117659958689846)) (node (lf 102816082665643) (lf 102157552558725185994768402) (lf 3408159) (lf 15436914790))) (node (node (lf 909820593553129612) (lf 12416622741) (lf 53332555767837) (lf 3391851)) (node (lf 7969822186296669536392) (lf 4094074909) (lf 127558852821190) (lf 117658213859356)) (node (lf 10773348927599370633250) (lf 1044953874296258696) (lf 2039929) (lf 16107651130)) (node (lf 11879686315) (lf 7852499029) (lf 3522863) (lf 16108044394))) (node (node (lf 11745239183) (lf 101717107957911) (lf 139103053652125) (lf 3539321)) (node (lf 1286173) (lf 516127) (lf 1925227) (lf 13825064990)) (node (lf 88859811084653856798556166) (lf 1679437) (lf 139104664527037) (lf 15369617486)) (node (lf 792729753094504590) (lf 12617996332616565440534) (lf 3350935) (lf 792729753094504590))) (node (node (lf 3422740499) (lf 8120639541) (lf 6375989279) (lf 113259361976336)) (node (lf 18144022421519) (lf 827477) (lf 139104127639757) (lf 14630469667)) (node (lf 12416524455) (lf 13893189830) (lf 3260675) (lf 15369715802)) (node (lf 132503030849705) (lf 66526426882073) (lf 3293515) (lf 132503030849705)))) (node (node (node (lf 110512261243017) (lf 3825639475) (lf 12765570287405265141786) (lf 3514795)) (node (lf 118209782161559) (lf 103916399648939) (lf 1908965) (lf 15369175064)) (node (lf 6509830173) (lf 117661570236615) (lf 134156727763122) (lf 126456051843126)) (node (lf 12550791339) (lf 133605361361107) (lf 3522847) (lf 1966309))) (node (node (lf 13758734477) (lf 16443154581) (lf 123709890977997) (lf 3342701)) (node (lf 32437673631771) (lf 103916399599773) (lf 1908841) (lf 15369207836)) (node (lf 1482925) (lf 58829979639883) (lf 1693419988130267192) (lf 14362001475)) (node (lf 15906250925) (lf 14295916693) (lf 3309875) (lf 16242311282))) (node (node (lf 113261375783055) (lf 828762948696850582) (lf 9298167940976811278492) (lf 3359103)) (node (lf 121508719730843) (lf 4228243487) (lf 1630362445917274154) (lf 827422)) (node (lf 127005875314855) (lf 630797) (lf 25636356158) (lf 136353267253326)) (node (lf 96768768655502) (lf 118211661586583) (lf 3506497) (lf 96768768655502))) (node (node (lf 5570453523) (lf 136901614297269) (lf 15101305049) (lf 126453501706256)) (node (lf 86441664369572614550765582) (lf 1745101) (lf 9298226494919463764140) (lf 1966115)) (node (lf 11879653513) (lf 6510207053) (lf 3350935) (lf 133055537627226)) (node (lf 1080961228892078224) (lf 123709622509781) (lf 3162451) (lf 1080961228892078224)))) (node (node (node (lf 1400973) (lf 3825639445) (lf 990912328639266970) (lf 3408231)) (node (lf 84122774184073) (lf 103366643826858) (lf 56631493189671) (lf 133051108442136)) (node (lf 88521223381137) (lf 5973286983) (lf 66528306159669) (lf 16912924726)) (node (lf 1053944579064430763) (lf 133055538430163) (lf 3309861) (lf 16644874360))) (node (node (lf 25840603766799) (lf 31339772796951) (lf 121510733455517) (lf 3391859)) (node (lf 50029859659795) (lf 139100905906333) (lf 13282196222757233557544) (lf 133051376877596)) (node (lf 1368103) (lf 129207314784459) (lf 136905641107641) (lf 1966147)) (node (lf 1433647) (lf 14832803989) (lf 3473719) (lf 16913465464))) (node (node (lf 6493974569610265067656) (lf 3825655861) (lf 6510338135) (lf 3473791)) (node (lf 6936696433977169445004) (lf 1441185969646010416) (lf 129758144512170) (lf 1966110)) (node (lf 126456052383911) (lf 14832738445) (lf 2040049) (lf 14362124374)) (node (lf 3288719401) (lf 118211594469526) (lf 3195205) (lf 3288719401))) (node (node (lf 116560313417877) (lf 136901614182553) (lf 63229100089443) (lf 16912613392)) (node (lf 18144022470673) (lf 1630279) (lf 16175145137) (lf 100067235512366)) (node (lf 15637749897) (lf 1728595) (lf 3547567) (lf 15369764960)) (node (lf 63225878470707) (lf 123709622509721) (lf 3424599) (lf 63225878470707))))) (node (node (node (node (lf 1543626759) (lf 133602945179827) (lf 123709622395033) (lf 3490139)) (node (lf 47830836387863) (lf 33539064487963) (lf 133056343867619) (lf 102264782405656)) (node (lf 2214846481) (lf 98530627489893313900199942) (lf 1666395641519685682) (lf 16912859182)) (node (lf 10994520702001000833058) (lf 50033618214931) (lf 3391773) (lf 136354475212896))) (node (node (lf 1400987) (lf 12148170901) (lf 53332555817045) (lf 3309929)) (node (lf 6789122479188201341064) (lf 4094124085) (lf 128108608643271) (lf 100066027552796)) (node (lf 417827) (lf 13490512009) (lf 139104664576181) (lf 12483076154)) (node (lf 3288702989) (lf 7852433491) (lf 3309867) (lf 133056342933606))) (node (node (lf 43433863536647) (lf 11437260579666835849238) (lf 123709890863261) (lf 3375481)) (node (lf 120409073885339) (lf 516155) (lf 8855486620552901755048) (lf 12214255646)) (node (lf 56628540203047) (lf 15772278987) (lf 16980484317) (lf 119860592590926)) (node (lf 11142112670088899674126) (lf 12617996333166656897094) (lf 3473723) (lf 11142112670088899674126))) (node (node (lf 792721505079361672) (lf 66524279136297) (lf 6376087583) (lf 9663922192)) (node (lf 8117414157133615890572) (lf 614467) (lf 139104396091627) (lf 12482723875)) (node (lf 7046832169) (lf 43435743043599) (lf 3187075) (lf 16913186902)) (node (lf 97318524526737) (lf 66526963769431) (lf 3162439) (lf 97318524526737)))) (node (node (node (lf 4764917767) (lf 133053122248883) (lf 12765570287955625001034) (lf 3375457)) (node (lf 30238650327047) (lf 11584834534455804051482) (lf 893029) (lf 119856968712216)) (node (lf 2214830105) (lf 127007486189767) (lf 133605898215603) (lf 119858981978166)) (node (lf 12550774955) (lf 102158438002440724053245970) (lf 3440927) (lf 15704342629))) (node (node (lf 10537279629) (lf 16443187381) (lf 53332555702301) (lf 3457387)) (node (lf 7969822190145161576584) (lf 11658617006051033448476) (lf 127558852821158) (lf 119857237147676)) (node (lf 1417385) (lf 1663051) (lf 66528306077785) (lf 133053390143546)) (node (lf 12684992683) (lf 14564368595) (lf 3211569) (lf 133056611369066))) (node (node (lf 13892722831) (lf 100617327796375) (lf 9298167940976811344076) (lf 3187075)) (node (lf 85837127663781805736280084) (lf 4228341791) (lf 58830516477995) (lf 14362001438)) (node (lf 88859811120682653817520134) (lf 630859) (lf 139104664395965) (lf 126457662455886)) (node (lf 96768768688294) (lf 119311441748167) (lf 3375425) (lf 96768768688294))) (node (node (lf 5570224147) (lf 8120639529) (lf 1843297) (lf 119856431841296)) (node (lf 17044242358287) (lf 11953940565911115726914) (lf 139104127639725) (lf 15033172003)) (node (lf 11342766217) (lf 13893189774) (lf 3285391) (lf 126458467762266)) (node (lf 132503030849681) (lf 66526963769429) (lf 3359055) (lf 132503030849681)))) (node (node (node (lf 109962438246537) (lf 4094074931) (lf 121510733439179) (lf 3539297)) (node (lf 12215058583) (lf 103916399583387) (lf 1941733) (lf 126454038577176)) (node (lf 2214797329) (lf 126457663258823) (lf 133605831098546) (lf 128655075131446)) (node (lf 129205167055019) (lf 133605361377491) (lf 3178789) (lf 16241279077))) (node (node (lf 95118293082253) (lf 9002857885867424759956) (lf 139103322218715) (lf 3285391)) (node (lf 50029859676187) (lf 139100906021037) (lf 66527500755017) (lf 126454307012636)) (node (lf 1876141) (lf 12175328519691929477186) (lf 1693419988130136120) (lf 15033172035)) (node (lf 15906349229) (lf 14832836821) (lf 3359031) (lf 16644964472))) (node (node (lf 1187857) (lf 101167352037526) (lf 9298154428528259072156) (lf 3383707)) (node (lf 121508719763613) (lf 4094107681) (lf 1630361895557480490) (lf 1875998)) (node (lf 127005875364007) (lf 14832738507) (lf 2072825) (lf 16913121358)) (node (lf 96218677297294) (lf 118761685926086) (lf 3522881) (lf 96218677297294))) (node (node (lf 99516339658901) (lf 101717107875993) (lf 15101304993) (lf 16107307024)) (node (lf 86441664369572064459407374) (lf 1876173) (lf 9298240007367613317292) (lf 16241279011)) (node (lf 15637815465) (lf 6510207049) (lf 3449251) (lf 136354072559706)) (node (lf 1466419) (lf 136903762043093) (lf 3277139) (lf 1466419)))) (node (node (node (lf 1663117) (lf 7852204085) (lf 120960977617050) (lf 3424615)) (node (lf 101715094462601) (lf 103366643826842) (lf 1612345848116297798) (lf 136349643374616)) (node (lf 123705863905425) (lf 7047028807) (lf 13724904574675183108148) (lf 113262180548666)) (node (lf 3288703019) (lf 133055538446547) (lf 3326245) (lf 2064485))) (node (node (lf 43432789811215) (lf 31339772698647) (lf 139103053766861) (lf 3424627)) (node (lf 50031738740763) (lf 1135011022429913260) (lf 132506789404873) (lf 136349911810076)) (node (lf 30239724216359) (lf 14698520779) (lf 16712016089) (lf 16241279043)) (node (lf 26941189349415) (lf 9003002018649834406036) (lf 3506487) (lf 26941189349415))) (node (node (lf 720655664502898824) (lf 66524279136309) (lf 6510338127) (lf 3506559)) (node (lf 8117288054694580748428) (lf 1441185969646010400) (lf 129758144315562) (lf 16241279006)) (node (lf 1384489) (lf 1062970472097464460) (lf 2040033) (lf 15369683030)) (node (lf 3288719377) (lf 1777753) (lf 3227973) (lf 3288719377))) (node (node (lf 1237015) (lf 1116994424628740264) (lf 106993846205060452603936802) (lf 85772107743256)) (node (lf 2214846493) (lf 56630687899719) (lf 132506990739632) (lf 102266258800686)) (node (lf 1400875) (lf 50033618231379) (lf 3383707) (lf 126458870415456)) (node (lf 63225610002451) (lf 136903762043081) (lf 3490135) (lf 63225610002451))))) (node (node (node (node (lf 2617368583) (lf 133603213615283) (lf 1794139) (lf 3539291)) (node (lf 47832447000599) (lf 33539064422427) (lf 133056612303075) (lf 10201096216)) (node (lf 53328528793617) (lf 98531217785703672605851654) (lf 1666395090623021106) (lf 102266795671606)) (node (lf 10994736874783114616866) (lf 63227757748243) (lf 3490077) (lf 16913268832))) (node (node (lf 1663131) (lf 16443154611) (lf 53332555817037) (lf 3342697)) (node (lf 7969714099905612644488) (lf 4094124077) (lf 128108608413863) (lf 102265050841116)) (node (lf 811043) (lf 15638143177) (lf 134706483601589) (lf 126456320278586)) (node (lf 7315267629) (lf 7852466261) (lf 3359023) (lf 136354877866086))) (node (node (lf 43433863667727) (lf 11437260579116744491030) (lf 139103322218653) (lf 3424633)) (node (lf 14698373275) (lf 516151) (lf 9150634525732254580904) (lf 12482723870)) (node (lf 56628003266567) (lf 15772377291) (lf 16980484285) (lf 123159127523406)) (node (lf 11142112670088899641358) (lf 12617996333166656897046) (lf 3522875) (lf 11142112670088899641358))) (node (node (lf 5570207763) (lf 66524279136281) (lf 6376054863) (lf 100065222246416)) (node (lf 18144022454295) (lf 680003) (lf 132507057873101) (lf 13825064995)) (node (lf 7046897705) (lf 12322848423038629232654) (lf 3195139) (lf 123159932829786)) (node (lf 132503030849709) (lf 53332287348761) (lf 3211591) (lf 132503030849709)))) (node (node (node (lf 92919001391241) (lf 133053390684339) (lf 12765570287955625000986) (lf 3440993)) (node (lf 47830836371463) (lf 11584834534455803985946) (lf 958565) (lf 123155503644696)) (node (lf 2214830097) (lf 127008023060679) (lf 134156727894226) (lf 123157516910646)) (node (lf 129205167038635) (lf 120410953392339) (lf 3473695) (lf 15705350250))) (node (node (lf 13758505101) (lf 12685058197) (lf 12839352759550854397980) (lf 3178861)) (node (lf 7969822190145161560200) (lf 103916399665309) (lf 127558852591782) (lf 123155772080156)) (node (lf 1482921) (lf 50033081294923) (lf 66527500640313) (lf 136351925076026)) (node (lf 15906218155) (lf 14832804051) (lf 3162419) (lf 136355146301546))) (node (node (lf 113811198713999) (lf 101167352135846) (lf 8265136760400524181660) (lf 3219847)) (node (lf 85837127663781805736280076) (lf 4228309039) (lf 1630362445917470794) (lf 14630469662)) (node (lf 100617059377319) (lf 7315497035) (lf 139104127525053) (lf 128656685744206)) (node (lf 792729753094504590) (lf 119311441748119) (lf 3440961) (lf 792729753094504590))) (node (node (lf 3422773267) (lf 8120639513) (lf 6510288929) (lf 123154966773776)) (node (lf 86441664369572614550798358) (lf 1679561) (lf 132507057627309) (lf 15435874339)) (node (lf 15637749927) (lf 13893157006) (lf 3293443) (lf 128657491050586)) (node (lf 132503030800529) (lf 66526963769417) (lf 3457359) (lf 132503030800529)))) (node (node (node (lf 109962438312073) (lf 7852171315) (lf 121510733439131) (lf 3162467)) (node (lf 14362542231) (lf 102816351084699) (lf 2007269) (lf 128653061865496)) (node (lf 6509830169) (lf 126458200129735) (lf 2007157) (lf 16107618358)) (node (lf 15772016811) (lf 119861130461395) (lf 3195173) (lf 16242221170))) (node (node (lf 112710479126669) (lf 1499191) (lf 123709890977949) (lf 3482023)) (node (lf 50031738724379) (lf 139100906021021) (lf 66527500754985) (lf 128653330300956)) (node (lf 1876149) (lf 120410416455883) (lf 1693419987324829752) (lf 15435874371)) (node (lf 15906218125) (lf 16443449557) (lf 3408183) (lf 2064624))) (node (node (lf 3288473615) (lf 100617260679318) (lf 9298167940976408625308) (lf 3408255)) (node (lf 121508719730837) (lf 4094042145) (lf 130307900137643) (lf 15435874334)) (node (lf 100067236446375) (lf 15906480331) (lf 2072817) (lf 119861129461846)) (node (lf 1450033) (lf 118761685926038) (lf 3547567) (lf 1450033))) (node (node (lf 117108525703317) (lf 136901614297257) (lf 123709823844512) (lf 133050571571216)) (node (lf 1318945) (lf 1876181) (lf 16175177961) (lf 16643981347)) (node (lf 12416524425) (lf 6510206993) (lf 3482023) (lf 16913219674)) (node (lf 63225610018867) (lf 119311441764505) (lf 3342675) (lf 63225610018867)))) (node (node (node (lf 1269903) (lf 7852236853) (lf 120960977551514) (lf 3457383)) (node (lf 119307280507017) (lf 103366643761306) (lf 1612345848116297766) (lf 16912678936)) (node (lf 123156108116112) (lf 729161) (lf 13724918087123332661300) (lf 117660227125306)) (node (lf 4094009387) (lf 1744981) (lf 3162407) (lf 2064613))) (node (node (lf 43433863553039) (lf 30239992635415) (lf 121510733389981) (lf 3277173)) (node (lf 10404369013426366930962) (lf 1135011022429913244) (lf 132506789404841) (lf 16912711708)) (node (lf 56628003282983) (lf 15772262603) (lf 1121530463204868280) (lf 16643981379)) (node (lf 26941189349391) (lf 1761367) (lf 3522871) (lf 26941189349391))) (node (node (lf 792713258540826760) (lf 3825655849) (lf 6510338079) (lf 3539327)) (node (lf 8117414157133615939732) (lf 1441185969645944864) (lf 129207784521898) (lf 16643981342)) (node (lf 3288670247) (lf 1695823) (lf 1974497) (lf 16107880534)) (node (lf 3288702993) (lf 53332287348821) (lf 3260741) (lf 3288702993))) (node (node (lf 17044108140563) (lf 1116994424494424216) (lf 106994141370980030466244642) (lf 10200793112)) (node (lf 53328528793629) (lf 56630687948871) (lf 1990771) (lf 119858445107246)) (node (lf 58827026571307) (lf 63227757764691) (lf 3162383) (lf 128657893703776)) (node (lf 92487031301390908245950482) (lf 119311441666201) (lf 3539287) (lf 92487031301390908245950482))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf5a3dec39507a9 0x16223dfc2510a16 0x1f062e685898caa 0x13743e1c02106d9) (w 0x1f1e1f886948f8b 0x1a623e4c6550b99 0x1f2e3da878107e2 0x1f3616580bd01dd)) (q (w 0x17523e7c04f06d9 0x19242c645d58af6 0x1f1c3be47d18c3a 0x15e42e947c78f4e) (w 0xa723e9c59105c2 0x192432347d58162 0x1c8a3ebc5cf0c8f 0x120425547d9817a))) (q (q (w 0x1f761ff82f88fb7 0x1bea3efc6550b4d 0x183237dc2c9058e 0x19742a947e18b12) (w 0x16443f2c5790fc7 0x154a3f4c0f30fcf 0x1fb62be87eb8ca6 0x195432947ef8c8a)) (q (w 0x17023f8c5530c1a 0x182c2cd45c18caa 0xbb43f9c12b0bc2 0x1fbe3f785348feb) (w 0x128c30fc5770c3d 0x169e3e485a68fef 0xdaa3fcc25904a1 0x5bc26447fb8622)))) (q (q (q (w 0x1ffe1ca84188ffb 0x20061b5802306dd 0xd7417c48038622 0x15f416287ea900b) (w 0x1fae00f836c8afb 0x20261a18807883e 0x164a3e2c3450f89 0x6540ea45938af6)) (q (w 0x20360a281c29017 0x1ae2407c2090535 0x163a408c7710852 0x1ae2409c5a90c6e) (w 0xbec1b748158552 0xb7415486ac902f 0x206e05e80f09033 0x54c38b481d8212))) (q (q (w 0x117c367481f8f46 0x1194368482188b2 0x712410c8210ece 0x1b0c36388238306) (w 0x424082866e904b 0xb2416286fc904f 0x165432685ae8dfb 0x9022d7c12b03fe)) (q (w 0x8b4294482984c6 0x1f5615187d49057 0x1732416c2210415 0x554256482f8b82) (w 0xb7c3e080f29063 0xb1416f48338596 0x18463098610906b 0x17c22f7c6370bdd))))) (q (q (q (q (w 0x15d42dc45f18c26 0x16e632a86008aeb 0x19442e146018c1a 0x154a41cc58b106f) (w 0xcdc20f46598cb2 0xfdc3ee4337887a 0x15de2bb85a88fbb 0x1d0a2e8c5d1038e)) (q (w 0x1b323a1c6cb08d2 0x119e3a1846b08ce 0x17342dac6550b69 0x16f62bc85bc8e87) (w 0x17ea41dc591048a 0x20f62c685fb8c92 0x19542fc483f8792 0x21062ba858c8bf3))) (q (q (w 0x210e2c885bd048d 0x154c2d486370cb5 0x16aa422c1c70b53 0x55412b45ab8af6) (w 0x212621e82f8908f 0x1c3c38583e50e31 0x15e62bc85909097 0x164638782630f09)) (q (w 0x1664100856d0b61 0x16c62ec82ec8adb 0x16723cfc79f0271 0x1fca2b9c12b0ae6) (w 0x7522cec2ed0436 0x7c0ea47f380a2 0x213e1a1841e909b 0x1b42428c2c70d89)))) (q (q (q (w 0x144222dc46908b6 0x9414d4853892e 0x6540e64855853a 0x21660ca84dc90af) (w 0xb7a42dc48109b5 0x19542f645d18ba2 0x217632886028bdb 0x163a42fc31106dd)) (q (w 0x1441b748618bde 0xeec06b807a90c7 0x20fc0794865845e 0x21a60aa81d490cf) (w 0xdb418b886b8052 0x1afa436c05106de 0x1f24329486f8552 0x1b0a329c55305be))) (q (q (w 0x3ca3e4c2cb0592 0x1b323e9c2cb0fa6 0x116e22d875908be 0x21c63be845f0dad) (w 0x1b74439c47b0db1 0x21de23d877e90eb 0x21d643a845f0f06 0x1dea43cc22500f5)) (q (w 0x143a3bdc6d508be 0x74243dc491092e 0x3ca43ec0510326 0x21fe16981c71026) (w 0x1972440c4ef09f9 0x1374243465d8c26 0x6d426e4883804e 0x19543144885835a)))))) (q (q (q (q (q (w 0x221e0ee82e08c53 0x16a31ec6490c79 0x18e2444c01b0042 0x19442db46398caa) (w 0x191429b46558c76 0x223624a84f29117 0x223e11082290539 0x1654448c64d0ac5)) (q (w 0x5fc449c12b0006 0x18ee328863a912b 0x5244bc1830391 0x98c3d743298652) (w 0x7142d382de9133 0x15942b180028b4f 0x15961a1836c8ac7 0x1a7244dc3af08ad))) (q (q (w 0x171a44ec26104c6 0x514251457b8af6 0x121624884848b8f 0x137a44fc2a10e45) (w 0xdb2450c025004e 0x8c26f48a38682 0x98c17048a58042 0x22a627284da914f)) (q (w 0x117622e845f0d95 0x11743a3846b0da1 0x22ae0ca81d088bb 0x22b6387845f0d89) (w 0x1064424c4391091 0x22c6185836a915f 0x1c06380845f0d85 0x22ce3bf845f0db1)))) (q (q (q (w 0x1714316c6370c59 0x6b40d881d08b8b 0x22d60b481d08c6f 0x134a45bc1fb0519) (w 0x171414748b98306 0x194431544d389a6 0x18ae23d84d48b8b 0x17ca45dc57b0515)) (q (w 0x19d22f9c5d90c9a 0x22fe38188bd83ba 0xfe4460c30b07b1 0x23161ca84209187) (w 0x94230ec6490c39 0xbe2324c15902d6 0xed417c48c78866 0x232e19083d69193))) (q (q (w 0xbe20f9c13303e5 0x95a466c3f307f2 0x4b413f48cf83ea 0x234e1d782f891a3) (w 0x95a46ac431118d 0x22442ec48d78c92 0x14a22ecc2ed0006 0x1442448c54d0462)) (q (w 0x82412b48d988f2 0x237610482a091b7 0xc4a241c4910905 0xbcc22948df8642) (w 0xe541eb445188a2 0x10f419d841e88a7 0x238e1dc850e91c3 0x4aa465c8cb07b5))))) (q (q (q (q (w 0xd6c02f456d8ada 0x3bc3f0847091cb 0x10841aa841c91cf 0x23ae104851491d3) (w 0x162a254c4a90909 0x1fc423848ed8ca2 0x103442e86568fe3 0xcbc2ec48ef8aa6)) (q (w 0x10740138418865f 0x13ce1ac84f291e3 0x23ce26a82890a0d 0xef61e983d10779) (w 0x1762301c8ed0c05 0xbe21bec38506fa 0x1042201c4050806 0xa6a202c333016a))) (q (q (w 0x3ba476c2270462 0x19f247ac2cd0166 0xf6a47bc66101f6 0x22d40ea48f98622) (w 0x1fae01387ea916b 0x144247dc4eb09b1 0x16f42fe48fd8412 0x23fe42082428b7b)) (q (w 0x24441fc83f01dd 0xb4015490185a2 0x24160cc88dc9207 0x241e0a984bf0959) (w 0x562484c02d00b9 0x19742fe490b82d2 0x24361e4865d8aa6 0x154a3f3c7e70f99)))) (q (q (q (w 0x178c17646578cae 0x1f963f286048bc7 0xdb232dc65b0aa5 0x184c2fe490f809a) (w 0x244168890c8bfb 0xa442bd865e921b 0x175c2df49118aa6 0x154c121865f0b7f)) (q (w 0x244e08b87f08baf 0x93a48ac31507a9 0x244077491782b2 0x246e18a83d89233) (w 0x14742f0860b0c81 0x5c412a491d85da 0x24860a984ac923f 0x81428849238986))) (q (q (w 0x177417649258a42 0x12ac3fe84b08bbb 0x170c32886568ffb 0xa72493c28f0b87) (w 0x1f0c26f49298462 0x1204495c3450f87 0x14ee29d8250925b 0x1312497c0bd0521)) (q (w 0x2f4208493182de 0x17862f082ec9267 0x143c28a82270a51 0x1c0c2ab8704926b) (w 0x17ce2f982ec926f 0x1082302c6130c09 0x2441214939818e 0x24f601484d89277))))))) (q (q (q (q (q (q (w 0x170c146493f89b6 0x1f5e3eb82dc8b87 0x24f642d84811279 0x20aa4a0c03d01e1) (w 0x125c294482b892e 0x131624984c48a53 0x13d2264c4930991 0x125427844f5892a)) (q (w 0x131e24984c689e3 0x61a448c3b91121 0x122c25c41878246 0x1476247851c8973) (w 0xcd2184c2e30611 0x48c0c4433585ca 0x12ee24584ba8313 0x80228fc48f0a3d))) (q (q (w 0x4940ff4201824a 0x138e24684e283ff 0xe321c5c2e70715 0x48c0c2438d85ce) (w 0x536090814c830b 0xc1a0a5c1210295 0xb8c182430785c6 0x11f6093847c860b)) (q (w 0x1f3223fc12708fd 0xb1c41447cd88ca 0x246616889189053 0x16ba40ec45f1039) (w 0x1bf441245af824a 0x22560918894904b 0xdf2172c2e5065d 0x15bc001432f85ce)))) (q (q (q (w 0x15be2b8800286fb 0xa2b3c5670005 0x15ac00145698ad2 0x15ae2ca812a8007) (w 0x4aa2b8c5970255 0x166c09545958b32 0x165e2ed82ec8257 0x154a176c5df05d9)) (q (w 0x19442c245538cbe 0x161e30985868b0b 0x17922ccc64d0c2d 0x19342bf459b8c9a) (w 0x167e326859e8aff 0x15c22b3c64f0acd 0x193c2cb45718c9e 0x15a632185688b2f))) (q (q (w 0xa2edc6430bb9 0x18d42ca40038c6a 0xbb631a82ec8b2b 0xdf22eec60b0bd5) (w 0x182c2f0437d8c16 0x15be2e5856e8bbf 0x11fa23ec2e908f9 0x122423e42e985d2)) (q (w 0xba624482e888fb 0x224223fc491090d 0x11a448c4487892e 0x1786166881c8b97) (w 0x24322f2c0251105 0x92c41645eb88d2 0x182e15482dc8497 0x184e25a84b70fe9))))) (q (q (q (q (w 0x16ca30bc7ed0b99 0x4ec12a463586fa 0x193619e841e8c87 0x1452327c3af11c5) (w 0xdb21d8c5110762 0x185c1704651865a 0x38411780788cbf 0x207613685ae845f)) (q (w 0x1fe2416c1f511b1 0x15e407747f983ea 0x175416e48838fc6 0x236630b82dc9123) (w 0x137c471c1af09e9 0x188e31184b8921b 0x17a418349198ae2 0xdec1eb45e98ade))) (q (q (w 0xe362f9838c9287 0x23ba2f9c3330819 0x112c17c48ef8666 0x15cc31949458892) (w 0x251e08b82dc8c67 0xf524a4c37b07a9 0x12f4255494b8736 0x253e240894d861e)) (q (w 0x13624a8c4811269 0x87428e49538902 0xe44287421d8a6e 0x87429845238a46) (w 0x255604983d8843b 0x14424abc30f095d 0xd1c20f49598a4a 0x10ba4aec0c312b7)))) (q (q (q (w 0xe2a217c5db0c12 0x1ce281850100e6 0x1826273833b09b1 0xf524afc5730c4d) (w 0x30c4624961861e 0x2596063895a92c7 0x259e25883230959 0x8324b4c2310a51)) (q (w 0x25ae150829f0446 0xa7a4b6c1f50485 0x25c60cc896f8182 0x20d24b9c5cd05c1) (w 0xbfc1e249758c2e 0x25e61bd83c492ef 0x252a4bdc3fb08ed 0x21524bec2f1061e))) (q (q (w 0xcb420f497f8412 0x260e1cc88f09303 0xbe24c2c209049d 0x238a4c3c43f0876) (w 0x238e26c84df06b2 0x83a4c4c1570959 0x262e12b82550442 0xe1e1c3808b0795)) (q (w 0xfd61fe83f505f1 0xa6a1fec33b11f5 0x18f4280420d841a 0x3c05648fb8cb2) (w 0x25de1c18976931b 0x14ec288465d8cba 0x263e104829c8a77 0x264629082070a25)))))) (q (q (q (q (q (w 0x15aa4c9c209122d 0xc4425545998b32 0x78c2b885ac932b 0x16b6026837083c7) (w 0x107a4cbc34306d5 0x341834999930e 0xdaa4cdc3c7078a 0xd0c3fd499d861a)) (q (w 0x2686178844e933f 0x12de25b8141093d 0x12724d1c09101e5 0xd141b649a585f6) (w 0x26a601c836e934f 0x12ba4d5c3551191 0x1342b249ad8966 0x26c602689a6935f))) (q (q (w 0x20024d9c0910f99 0x88c10549b58616 0x234e1aa88d2936f 0x1ff24dcc3ad0735) (w 0xdba4ddc4ab064e 0x9ac2b949bd809a 0x27061c183c6937f 0x1ef24e1c3830789)) (q (w 0x2dc20749c58616 0x272624087fc938f 0x1504294813309e9 0x272e21187f08a83) (w 0x10a438d82b70d49 0x273e2ab8716939b 0x13e40e849d18e36 0x64c14f49d389ba)))) (q (q (q (w 0xd4c1d4859c93ab 0x33c0668163034a 0x69608486c4819f 0x25d21a9c55f0e2d) (w 0x9bc38c43a98552 0x25d62ad87168b3b 0x137a4ebc1950541 0x1441b649d98902)) (q (w 0x277605c856e93b7 0x277e0ec81db0ad5 0xbe24f0c0bb06f9 0xb724f1c4450886) (w 0x4aa134c2a504d2 0xa824f2c1d903b6 0xa7a4f3c29f0446 0xeb428749e9818a))) (q (q (w 0xe5a4f5c481076e 0x56c0ea49ed875a 0x13fc25449ef916a 0x231e1da88c68953) (w 0x222a433c08510cd 0x180420645f98bf2 0xb2c3f1460188e2 0x27ce0b7815a93e3)) (q (w 0x24364a984811219 0x27d610385210a21 0x3c24fbc1510399 0xbe24fcc0b508ca) (w 0x10824fdc337061a 0x116c41083d3003e 0x1b724fec45d06d2 0x18e4283878308be))))) (q (q (q (q (w 0x156c45f82db0b9a 0x4b400a80a704fe 0xa7c151811f0586 0x8840fa8879041e) (w 0x21d412a825704b2 0xf340a284df115a 0xebc424898706f6 0x107c2108701090a)) (q (w 0x13400f8051118a 0x20843bd85510042 0x21c41b4830b0276 0x27f422d845d0622) (w 0xda62ab86da802b 0x2082088c1110d41 0x212420e46398842 0x27f609d81c6915b))) (q (q (w 0xd0c22e87eb0c71 0x27f231cc45d1042 0x24ac22e49fd8b56 0x208422d8395090a) (w 0x28061b486e093ff 0x1172501c5570f0d 0x11741a18821100e 0x7d444f48079042)) (q (w 0x724283817d0306 0x188430d85ab0c76 0x1e0c1bd8551093e 0x21d44598807082e) (w 0xe54500845f13fe 0x21c422d88210c72 0x75c27e8780882f 0x105c2d584b3038e)))) (q (q (q (w 0x128c38083590c42 0xe400a805105f2 0xdac1b682fb0616 0x1fec43889ff10ea) (w 0x117c22e877b0aa2 0x116c1c783951402 0x208431c8807082a 0x88e11182c2802b)) (q (w 0x155c3c044178362 0x143c113820a88b7 0xc8418a445d8a2a 0x14522a8c3db07ae) (w 0x186e1ca850f044e 0x1452310c19f1125 0x186e1ca861b0416 0x95231cc19312d5))) (q (q (w 0xa44f7470182aa 0x1dee1b7836d0622 0x12ac258816f02ad 0xaa40878834900f) (w 0x21c61ac84f49043 0x12c243ac327095d 0xc3c17c489f8622 0x27fe18888069167)) (q (w 0x942502c37b0a0d 0x564097816b041e 0x4fc4494a079316 0x18ec282413f828e) (w 0x282e2d581c29413 0x1e2a506c1fb0481 0x26562488493132a 0x283e193832307b1)))))))) (q (q (q (q (q (q (q (w 0x14fa508c30f100d 0x6d427a44c5898a 0x285618783d89427 0x107a50bc441083d) (w 0x286649c8399075e 0x22b21ccc3af0731 0x21d250dc2f90726 0x4ec4674a1d861a)) (q (w 0x287e1908316919f 0x288626d835709bd 0x288e01f80470cc9 0x288c365803b0cd5) (w 0x289602387e89447 0x192513c091078d 0x2cc3544a29806e 0x1ae2515c71d0d96))) (q (q (w 0x28b639586db0166 0xa7a274c4e909b5 0x284e51084db1426 0x169245dc8bb0aa5) (w 0x7420c2c18506fa 0xddc3344a2f803e 0x28bc14f4a318e3a 0x1b5409c818b1467)) (q (w 0x21461658850946b 0x28ba51bc6d50271 0xec44154a3983ce 0x259c189482b8a22) (w 0x28f624084b09477 0xa6a51fc4810959 0x5ac0e64a418452 0xad41064a4382e2)))) (q (q (q (w 0x29161d78396841b 0x19a439183770e39 0x29261bb8750948f 0x292e0c58637053d) (w 0x72a520c2211481 0x1afa0e5c17102d6 0xfc433e4a4d8852 0xfc43464a4f8d7a)) (q (w 0x29343bb4a518eea 0x1be430987a8949b 0x1c22529c48b0a36 0x11ec3894a5585fe) (w 0x296601188c494af 0x19d252dc4b30959 0x29763c08a499492 0x115617782f108a9))) (q (q (w 0xf5a52fca4d0f0d 0x12c0e84a61812a 0x29960f48a638326 0x299e0f581e7146d) (w 0x5ac521802103a5 0xadc4f44a6982e2 0x29ae1bb866493d3 0x1072536c3330821)) (q (w 0xc544a54a6f818a 0x29ce0c184d094e3 0xc9e19383210fb5 0x12b253ac1530415) (w 0x29d42564a778986 0x6bc0cc8a37097e 0x12044a984df121a 0x29ee264898894f3))))) (q (q (q (q (w 0xe5a53ec17904a9 0xa7c1054a7f868e 0x152c51b8153004e 0x145449a822709da) (w 0xc3c4b38a7f0a1e 0xa426d86d505e2 0x148c370454b8902 0x28842a582f90626)) (q (w 0x24b424086d50052 0x143c2938a788a97 0xbcc1d883910a46 0x20ac3df4a798902) (w 0x13244c482050a22 0x29f425647bf825e 0x28dc288820b02a6 0xf4c1e687bf0a52))) (q (q (w 0xbe427384eb126a 0x65c0cc831314f2 0x254c0d7892d0daa 0xf36240854b09be) (w 0x70c51181d700bd 0x1b0c37e85a90392 0x22940cb81990036 0xc942a584df02fa)) (q (w 0x4ec187892d08ce 0x70e24083cd12ce 0x1b6a1e6c2550415 0xbe20e1c1c30ab6) (w 0x2432233c4e7097a 0x149423384c905de 0x81428883b10a42 0x6444a98807146e)))) (q (q (q (w 0x5bc36a8029032e 0x70c3ed84810962 0x1b0e0dd88068a97 0x70c3ed84f70db5) (w 0x70e240854b09b6 0xafe15f81330581 0xb0623d87f70cb5 0x13de1f283eb0d1d)) (q (w 0x13dc34e83e70f09 0x1d641f8868a89ef 0x1ec227bc4f70ec6 0x840e6454b8666) (w 0x1d8e107824e8eb3 0x1dea3dfc0930d99 0x1d640e9477b80a2 0x70e0e186dc8eb3))) (q (q (w 0x209c33281190da1 0x1fde02387088233 0x27b2413c3f9118d 0x125427948c7879e) (w 0x24b6249893089e7 0x289a498c4651265 0x11844e0493388d2 0x179624885e49383)) (q (w 0x2502202c4630809 0x119440d494188d6 0x25de23189769037 0x9a21c3c469070d) (w 0x11a44d14269858a 0x27b622f89f09347 0x24d2233c49508cd 0xb9c1c6493590f6)))))) (q (q (q (q (q (w 0x1976231865c871b 0x169a0c2c1230309 0x48409f45a78592 0x184e2458612827f) (w 0x294a433c46910cd 0xb3440d49f18a32 0x118623089c2859b 0x23ba40dc2d11345)) (q (w 0x160402448ef88c6 0x14a428849a38ad2 0x108c20e49c38762 0x294e18987da944f) (w 0x27ca53cc47b093d 0xddc33d4a7d894e 0xafc11a4a7f8eaa 0xafe24a893e846b))) (q (q (w 0x1d54540c2ff0f51 0x2a16014836c9507 0x1322543c025145d 0x1932544c4ad12ce) (w 0x1212326ca1b1092 0xbf41974a1b8a1a 0x392181c3031517 0x288427a4a8d80ea)) (q (w 0x1e6c09c4a8f89b6 0x28ee51d84b09523 0x2232549c33309a9 0x24c128488d86ae) (w 0x1efe3df867e952b 0x120a54bc2091055 0x8244c289c302a6 0x14061c185009533)))) (q (q (q (w 0x261254dc4451199 0x4e254ec99302d2 0x80c09c4a9f8922 0x17262ca85c89543) (w 0x28ca551c027053d 0xe542874aa5832a 0x2aa6062841e954f 0x742555c3471271)) (q (w 0x80c14c4aad83da 0x64c3634299855e 0x1f22557c7c9058a 0xc844644ab194ce) (w 0xa82464c3d707b6 0x62c16286c7003e 0x92416286c70f92 0x62c0d88637039a))) (q (q (w 0xb143638229146e 0x2ac436d42498f92 0xb143638133146a 0xa6a31bc2490f92) (w 0x1f2416286c70326 0x2ace00f8868946b 0x92431b8aa11469 0x92616286c70daa)) (q (w 0x73231bc2b5146d 0x1f240b8816b155e 0x732124c8510492 0x30414c4a3594ce) (w 0x53c51a86da8533 0x1b841588636946b 0x1b1c12787c9029e 0x9264288249058a))))) (q (q (q (q (w 0x2a8231bc8a51015 0x80c36a82b5146a 0xb14363824910a2 0x136a124c7c90dc2) (w 0x2a2236aca8f0366 0x28bc3e44a3582ea 0xa7c10186db1562 0xb1436382490536)) (q (w 0x554127424990a2 0x926557824894cf 0x2a12513c37b144d 0xbfc3654a858042) (w 0x2ac60fd8242955f 0x2ad65208a43153d 0x9ce1398277153d 0x23f255bc2b10539))) (q (q (w 0x157c00a49299252 0x1f8c2f883669573 0x9401488c49577 0x2afe2af8698957b) (w 0x10561ea841506d5 0x10c417c830b119a 0x1e3c09c4ac18866 0x2b1605986ac9587)) (q (w 0x134a563c0f1059a 0x1d9a269c2c50306 0x2b12564c7470666 0x20c3454ac5817a) (w 0xb14506468b8122 0x2dc05e86a0941b 0x2b3605a86a69597 0x1a2c34180850e15)))) (q (q (q (w 0x1a2e5058552810b 0x1c2e38c81450f4d 0xe5447488c90839 0x2b3e1a885d89417) (w 0x2b4617f804706cd 0x170a569c0910489 0x286c15045c3858a 0x24e4063819909be)) (q (w 0x127c28b882c9437 0x15d430e85331052 0x14e447e482d8c8e 0xcec26e4539952e) (w 0x136c27c86d495ab 0x1b56023874689f3 0x92256bc04710fd 0xb4c1244ad98596))) (q (q (w 0x1c540a287a095b7 0x7c23d0c1c71046 0x5cc0f84add82e2 0x1b5a56fc06100ba) (w 0x197a570c6950206 0x4cc468465f84c6 0x6dc0d9806091a3 0x2b8e21180e0836f)) (q (w 0x2b9605e803b01e1 0x251a573c5bf1051 0x6d4519494784de 0x65426d8a8f09f2) (w 0x2bae1a384de95d3 0x8244e1819911d9 0x5543ac4aed91fa 0x20c40aa8a3495df))))))) (q (q (q (q (q (q (w 0x2c0a54a3595de 0x2bce0138a1295e3 0x234646881931569 0x742268c62d09a1) (w 0xd1c50d4af580a2 0x2bde2ab87649437 0xd0c4ed4af98ebe 0x2bf60c982a095f7)) (q (w 0x236253bc15114ed 0x2b5257fc45f0212 0xec41cb4ad589ce 0x2342b14b018a2a) (w 0x73e0be81ce9607 0x271a582c38d081d 0xe9428f4b078852 0x22de16288b68a3f))) (q (q (w 0x12ea1a0c3410f85 0x1f0e24f84a3063a 0x2c0a584c0b90ac5 0x60c45d4b038112) (w 0x173416d48bb858a 0x140c28f850685b7 0x11f428d85028a3f 0xdf223ec6190256)) (q (w 0x21436646198082 0x2c3641582509617 0x141a51dc4811475 0x5e44904b0f88f6) (w 0x256610289589243 0x14cc29b83a70a39 0x147631984e2874f 0xb32319c6270f85)))) (q (q (q (w 0xccc45c4b11808e 0x2c4e13186a49173 0x25ba100c6350401 0xa8c32946358326) (w 0x15a42c180be962b 0x3cc40981c8817f 0x2c5e1be89e48b07 0x4ec0e081d3126d)) (q (w 0x80258cc1d70072 0xb82037c12500de 0x23fc2e5420183c2 0x172415648ff8122) (w 0x172602888b4855b 0x15aa58dc01b01c5 0x10c05f4b1d84b6 0x2c7e10182c2817f))) (q (q (w 0x1b12473c0b511cd 0x167434147f78fee 0x21c33f459d913a 0x3ca341c3bf010a) (w 0x514422489d808e 0xd3402085d8908b 0x10444fc83890742 0x217418f8593081e)) (q (w 0x10a432b85530fe2 0x1ce43788b21816a 0x1ce63d686b70f1a 0xf1a3d6c42911cd) (w 0x1fc444185fd0812 0xfc2d344098fc6 0x98c333403f83ba 0x10ac2f146678cf2))))) (q (q (q (q (w 0x27f412a442d885a 0x27f62c989f891cf 0x1fa42a9807d11cd 0x1d8e0a9876291cf) (w 0x14c6247848b0a61 0x9ac13682a70255 0x26fc16e4b238bbe 0x1fc41ba85cd085a)) (q (w 0x96412a442d8fda 0x26fe0e382e10276 0x1b7c362826311b1 0x1d5c048870c91b3) (w 0x2c9e0a98984964b 0x10424fcc57913f1 0x195c42e834d869a 0xd40704b29884e))) (q (q (w 0xb4026805c806b 0x2cb6007805c9657 0x1d5c3558b210ec1 0x1aae399875b0dd2) (w 0x1ba609c8aa1156d 0x4e23abc02100b9 0xa8c0dc4227844e 0x1d8605e87068373)) (q (w 0xd255bc03701b9 0x75c03240358576 0x2cc6013835c965f 0x2cce21d807701b9) (w 0x102608482cb0811 0x2c5e3c8873b162d 0x2a524c6c2751319 0x220a54ac271040a)))) (q (q (q (w 0x10430c89e10116 0x2cde0b584ac966b 0x170a598cb3101c1 0x11e42514b3983f6) (w 0x2cf617f84a29677 0x28de15982af146d 0x1d4a589cb130d79 0x174259fc70904c6)) (q (w 0x18c427145d18592 0x2d0e08983a89683 0x1bcc3c8873b0fe9 0x2d1600889088feb) (w 0x17620acc16d02b1 0xcc41ba814706fe 0x2b441c382c1078a 0x196c2f782ff07ca))) (q (q (w 0x178a0a3c6590bf6 0x104076856f1652 0xf1c54583c88663 0x178c25a821c86ff) (w 0x2cd42b784250c82 0xdfc075808b0fe2 0x1fb432283e50082 0xd3210ec6590bf6)) (q (w 0x87421387f101d2 0x8761f2865710ba 0x10121a6c183125d 0x6ac09c437f8852) (w 0x19060a28a78870f 0xdfc07f89fd0c0d 0x3fc08386628c0f 0x55e0ab8a88820f)))))) (q (q (q (q (q (w 0x24be39581830f55 0x27f639882cd0dc1 0x41e08381110cc9 0x1aba088c0ff11e9) (w 0x45c34c40fb81f6 0x42408b867e9517 0x1d7c2048770822f 0x2b463c981388813)) (q (w 0x1d4a59ac2ff0f45 0x1dc25a3c68907e2 0x1cba5a4c72b1622 0x6bc4a94b4b87e2) (w 0xfc43dd4b4d93b2 0x2d2c3424b4f8d3e 0x11b43e584708d0b 0x3841dd80789697))) (q (q (w 0x1204576407981b6 0x3bc0238a2a95db 0xd540154b5181e6 0x27f64fe877696a7) (w 0x2d5639880bd0eed 0x293e3428111149d 0x1825abc9bb07b1 0x2b6c5a84b59805a)) (q (w 0x2d46061841a95b7 0x2d5e188899516ad 0x2d6e39881830f61 0x25f25aeca250ea1) (w 0x26544dd87fd133e 0x2d5a3fec4990622 0x4bc3b149958932 0x2d5e51287548ec7)))) (q (q (q (w 0x137a5afc4930955 0x1fb44454b618332 0xf461e888de9117 0x2d8e35380b50e41) (w 0x1ab209fc13f0d15 0x1dc25b2c8f50f9a 0x1e443d986b91642 0x12b25b3c73b0de6)) (q (w 0x10825b4c15302ea 0x13c244dc41f1136 0x8dc3414b6b836e 0xa36162828c8d07) (w 0xa42147c2c5051d 0xb141454291858a 0x208e16288228517 0x442583c459160d))) (q (q (w 0x11ac56b411188be 0x24a6101892888bf 0x2b1a443c2c9110d 0xb4c5724ac7858a) (w 0x23fe16888fe95af 0x2112480c4691201 0x123428e4845859e 0x244616289108a3b)) (q (w 0x197a3d0c2c50f41 0x11643d642c7858e 0x1eb62358a248cbf 0xea2493c2c5124d) (w 0x4bc54c43a9858a 0x2a662318aba944b 0x2c8246cc24911b1 0x1204287445988b2))))) (q (q (q (q (w 0x2b4e1688ad29577 0x24ea558c2c51561 0x118c536493b85a2 0x29b62328ad688c7) (w 0x2bfa1a6c2c50699 0x3fc32f4ad78596 0x1eb616987ac8cbf 0x1cca07fc0ff08b1)) (q (w 0xb8e171873d08c2 0x1b5a0d7c1af0271 0x4043314459955e 0x1cce47b867e8203) (w 0x3e639980f90201 0x215a080c1b5151d 0x554544473d829e 0x1c7c1f2872290af))) (q (q (w 0x19bc07d86d08e3f 0x1444d340fb820e 0x23de1f28764820f 0xec4734a8f8f0e) (w 0xa36059828c91cf 0xbe2557c5ab1045 0xf744a1496192c2 0x1684000814c9287)) (q (w 0x609285710b5e 0x4244848d14e5 0x7240d1821502be 0x60c411834d051e) (w 0x163c41b85c50aee 0x1b62246c0bd0b16 0x42c3324571904a 0x3e607c87330d42)))) (q (q (q (w 0x1ed43af83e50f01 0x16be38f872e8217 0xbec28388cf0945 0x128e1eb83d906f6) (w 0xa40e8471f88f6 0x53c3ac473386da 0x7445178a58904b 0x24a44e148cf957a)) (q (w 0x82448284831253 0x82432488da94b3 0x2b9608486da8c93 0x296257fc0930e3d) (w 0xf2457c4b218182 0x26625b6c07d0126 0x12c5ac4b6f8186 0x2dc6236856096b3))) (q (q (w 0x23f4580854d083d 0xa7415084830052 0xad4374454d920a 0x72c4c24b73853e) (w 0xad400f8139029e 0x64c40782a10562 0x8242a641cb8412 0xa44e5841e8a9b)) (q (w 0x1f7443280aa96eb 0x2dde1a18337083e 0x1ba65b9818d0dd1 0x19f434680ff0d35) (w 0x1a4434086870cfe 0x1db407f87a48d03 0x1cdc3c486d70d6a 0xcdc17c40ff8dde))))))))) (q (q (q (q (q (q (q (q (w 0xa8c2d343378616 0x1a1e150829d02fa 0xa7c0be86430d15 0x1a4635586cc8c87) (w 0x1ecc2e2840b0c55 0x82432b89131106 0xa7c14e87ab02fa 0x197c35c82b712e2)) (q (w 0x12d42f146ab8ee2 0x222c2b78427084a 0x1aac03f80811226 0x1e4439d86f30ee2) (w 0x108c489407f84de 0x2b5a040c029083e 0x1fc040829f0546 0x1f2c34c826f0db6))) (q (q (w 0x1e8c5b88ad908da 0x28641a18b5c80ff 0x42c2a686db0812 0x24dc236807d0126) (w 0x3c08d805a8103 0x6c01081d7117a 0x2d9c15b829f0c86 0x10263c986e904ea)) (q (w 0xd0c3d581470ea1 0x1bcc3af8a19068e 0x51e3d987910e76 0x11c2e881d90859) (w 0xa8c35c8b770ea2 0x1bcc5ba829f13d2 0x4ec0ae87910e76 0x19240a3825502b2)))) (q (q (q (w 0x1ba413a89370f46 0x25c43d5442d8f26 0xbec43c82c1056e 0xf5c1ec80ab071e) (w 0x56421688d707ba 0x10240a382550276 0x20432487b30db6 0x24dc374807f04ea)) (q (w 0x1e8c3c98b7115b2 0x1f2c049810a80ff 0x2d9c324807d0cbe 0x31c36d86b90ee2) (w 0x1fc49b846d0182 0x1db203fcae515b2 0x20639386d70fce 0xf741f283d715f1))) (q (q (w 0x242c0ac805e828f 0xa9c58b813e8813 0xd34147821500d6 0x1cec37987ab125e) (w 0x2f42a9857b0f22 0x10433a89b10e56 0x178409fca6d0ea2 0x24dc3b88b490fce)) (q (w 0x10b63f185790e56 0x11c0e4849b06cd 0x1eac497875109aa 0x126e19683470686) (w 0xaa45a181bf124d 0x28b42e8c6b901e2 0x10b424d841f0882 0x17c42d585c50db6))))) (q (q (q (q (w 0x1f8c2a986570af2 0x2b645b8872b126e 0x4fa216c7a300fe 0x1b6c44180f11692) (w 0x2c439589370ee2 0x4fe3d187e30af2 0x4fc06185d10db5 0x1cac49b87e30af2)) (q (w 0x1fc56c842d0162 0x1fc41bd814680ff 0x4fe35c8811160e 0x19fa03fcae500fd) (w 0x10b603e8093149e 0x19fc34287cd14a1 0x23ca24dc07d0126 0xe5434b869b08f6))) (q (q (w 0x1074196834706f6 0x1a142208883083e 0x1f4049842d0cfe 0x18ec2e287e30af2) (w 0x65c57545d18cae 0x1f444187be8c87 0x1a163f5874c8cbf 0x1a82355c26f0fdd)) (q (w 0x18d2366c1130212 0x42436547bf856e 0x21e6220841c8f97 0x292479c1090dad) (w 0x1fc2052c0a90652 0x1d62194c46d0216 0x53c3298a4f83ae 0x64c14f86e90546)))) (q (q (q (w 0xeac355869894a3 0xd441b1842f16da 0x17f43c8873b0fe2 0x42a355c3750fc6) (w 0x1d4435583f10ba2 0x1dc4220841f0686 0x23d407987cd145a 0x1b6c236807d01de)) (q (w 0x174639587e30af2 0x1cac3f18605027d 0xde4024413f8ee2 0x15a42f1858106ea) (w 0x15a6002808b0ade 0x9a444582a70c25 0x1fb42e6826f128e 0x194c59182e084d3))) (q (q (w 0x1fb42e6805706f2 0x1d40f48ad080af 0x46c06e803500c2 0x1a6402b8675005a) (w 0x1fc4211842504d2 0xe43c8873b0de6 0x184c266849c8b03 0xa4415382a5030e)) (q (w 0x104c03582fb0b86 0xdec2d2856f07b2 0x42c0a385df0bc6 0x12761ee83ed07de) (w 0x2ca4002813f0b02 0x1dc43f380bd0bc2 0x1cec37981bb08da 0x1f8c30285790f22)))))) (q (q (q (q (q (w 0x196430e85530af6 0x4fe3c98a510e56 0x16c4002806b0ac5 0x44421580f10b86) (w 0x1bcc35c8a2d0552 0x15e436d87910e76 0x172215c72b0fc6 0x160608d84cd8022)) (q (w 0xbe43f7826f0d32 0x32c217839f0756 0x1d4452483750856 0x8c1a1801d067a) (w 0x1fc42118351083e 0x101c3c987910e76 0x11ec32187aa873f 0x282c24287b30946))) (q (q (w 0x4fc1cf83dd0216 0x18ec30e8a510ba2 0x1e4c23686570cb2 0x2b645b886db0f46) (w 0xf7438f413f80fe 0x1eac31d861d00fa 0x195c32c88830fe2 0x12143d9832909be)) (q (w 0x30406381cb1022 0x1e4c03f8ad916e2 0x9c05886db0f46 0x2a32194c13f004a) (w 0x79432981390546 0x174030800f03ae 0x15c34c86750236 0x1fc4211842504d2)))) (q (q (q (w 0x1e4c3c8873b0de6 0x1f42f08005093a 0x15e4302857b0c3a 0x154c32c88831652) (w 0x1bcc0dd846d0fc6 0x32439587910e76 0x6405886db0ee2 0x674449439f803e)) (q (w 0x249c135826d00d6 0xaa45a18ad70b86 0x141cf80c30d72 0x1f8c441857901e2) (w 0x1fc56c83290e56 0x1e8c3c8873b0de6 0x2b9409f80b10db6 0x4fe11280e280ff))) (q (q (w 0x103a03fc07f0f69 0x1f8c30287f11286 0xe7e2a68a588653 0xca6441807d0651) (w 0x2b5c2e1807d0ff1 0x2932215c2c51106 0x155c53f449d8aae 0xb2430b88868a9b)) (q (w 0x17862ab86e08ba3 0xeb448d461780fe 0xeb62a8839b05e2 0xa8414f84e9163d) (w 0x2942355c1991152 0x1ace2148a4d0d66 0x1c7e09281270a0d 0x22c17e85e30ade))))) (q (q (q (q (w 0xe0c4e08461011e 0x1fe62ab87b885fb 0x14c431e85fd05fa 0x109c21286590c8e) (w 0x221e3f1861108e2 0x23c04583190bb1 0x1bbc3d289c108c2 0x191c29885fd110e)) (q (w 0x11c421384250cb2 0xb8c57b87e30c22 0x2be2443c7e30bfa 0x1f24443889387ca) (w 0x1ee43cb8a50910f 0x1e2c52849438596 0x1d92524c2cb0f52 0x292417e875d14a2))) (q (q (w 0x14c421284271286 0x1f8c2fe87f105c6 0xb2c32c863d0c8e 0xe7c03f88871126) (w 0x155c3bb439f8c2e 0xe7c443c07f0ebb 0x224e5288776873f 0x29b60cc88a90eed)) (q (w 0x2d43408aff0d75 0x1fc419483dd07e2 0x1ce430e863d093a 0x1f2449b865901fe) (w 0x1aec57f86b681ff 0xfc405a867d0d6a 0x1acc3f8832907ba 0xb2c32c861d0c7a)))) (q (q (q (w 0x1aac07f84850d56 0x12141cf861700fe 0x6f458a829e893b 0xbec19682c109aa) (w 0x195c2e2836f06da 0x964473468188f6 0x1a022e8c1dd0ba2 0x1aae542867b009a)) (q (w 0x13542ed817f1681 0x1d541998375099e 0x11ec2ab87410d56 0x1ec2355c6570b8a) (w 0x155c3d446b38aae 0x1acc3fc86ab0e73 0x14c421284270ba2 0x24dc32c86470fe2))) (q (q (w 0x2a1434046ab8f92 0x1eb401c8b470d03 0x128c03e80930fd2 0x196431e861d08f6) (w 0x1ace2ab87b107ba 0xecc15983af01c5 0xf5c4c68aa10736 0xb4049811b11ae)) (q (w 0x1e5c33b869b11cf 0x1f1c47386728cef 0x174433b86b30f16 0x24dc35583dd07e2) (w 0x185c03f846d0f92 0x2ab233bc49d073e 0xb04561469b8096 0xdbc0f3813b05f6))))))) (q (q (q (q (q (q (w 0x14443e85c903aa 0xa644a18a490a9a 0x4e2355c1930d36 0x7440a786b383ce) (w 0x1fa4349803903aa 0x1aaa349c07d0126 0x19dc30b807f0596 0x3c34f4677893a)) (q (w 0x17342a6894700be 0x744b882a30fda 0x13a409c84df068a 0x127414c84db092a) (w 0x22a427c81d10f92 0x19dc24288a50332 0x155c52c429980fe 0x154214cc07f0532))) (q (q (w 0x1eb403e84a31372 0x12763b687730e8a 0x11ec24e804d0d01 0x18f430e87730ede) (w 0xb2c2e8866d0cb2 0x185c1cf82990eda 0xa64242807f14da 0x229427c81d0893b)) (q (w 0xb2c3b588928ba3 0xa6430b849d0dfe 0x9bc049868c893b 0xa8c5288ad70c92) (w 0x12741048a59053a 0xe7c14c876b0596 0x68c16e42998c2e 0x1ee43a089f105c2)))) (q (q (q (w 0x222c3f785cd084e 0x24a21cfc7ed0fe2 0xa840ca84830aae 0x155c398449d8412) (w 0x25dc17e86ca8c93 0x6a420589268cdb 0x11ec53984d50a3a 0x1be43d4826b04da)) (q (w 0x2d6c3dc839f0f62 0x109c32b85c50e62 0x1f404041a98fe2 0x102e24d8a06873f) (w 0xf241e386f50605 0xc0e4e087a51382 0x1cc403e87e70dc1 0x2b6403f8557140e))) (q (q (w 0xbec43146778532 0x1b6436e82c10cda 0x15a62b482cc8d03 0x15e417e872d0dea) (w 0x196431e87e30bfa 0xbf63f88427084a 0x4ec0288a8503a9 0xbf436e86810cda)) (q (w 0x18f43f185fd0376 0x1fc421384250cb2 0x1bbc2b4872685fb 0x14c418182fd0dae) (w 0x191c212842705c6 0x19643f885790bfa 0x2be41f281bb0fc6 0x1b24134867e85c7))))) (q (q (q (q (w 0x192217ec6c70d82 0x24c1cf82fd0fce 0x1fc4213842500fa 0x1aec16086b485fb) (w 0x83c11280e30d6e 0xb84151825904a2 0x7417d81d70ca6 0x4ec1b6836f03a2)) (q (w 0xeb44c58051150a 0x1fc4211842905fa 0x38e3f685cd05c6 0x14bc17081d70e65) (w 0x173432c861d0942 0x802107c0510fda 0x15cc024820184da 0x178c15382a50afe))) (q (q (w 0x2ca421580050b62 0x1b5c04080bd059a 0x1bbc39b87890e4e 0xbec1af813b041e) (w 0x126c1ec83ad1316 0xf741f883ed07de 0x1fb42bc85cd01c6 0x2b6417181bb0fc6)) (q (w 0x12633b807f0532 0x15a040c10714fd 0x19ec4fe8425084e 0x1e7439886f90e82) (w 0x15e3f187f10af2 0x65c454869b0101 0x1fc24286770092 0x49448886e48093)))) (q (q (q (w 0x8744fe40818246 0x1be4071c7410dc2 0x14c42bc84ff0aae 0x1bf43f186590c8e) (w 0x1ce449b8af907ca 0x1ec41a686e0841f 0x896324807e843b 0x24c46b81f50439)) (q (w 0x1be43a082690d3e 0x8942ab8427084a 0x154c2bd807f0fe2 0xb8e14c86fd126e) (w 0xbf62a9857b0439 0xc0e36588ef0db1 0x7d4324855705f9 0x83c1f8849b11ae))) (q (q (w 0x1f8c2bc807f0092 0xbf614c86fd126e 0x83c17e82e30e71 0x83e14c807f0092) (w 0x27f43f3806b0661 0x1be43a0821d0dc2 0x15ec3f185790f3a 0x46c34f421d8aa6)) (q (w 0x7b4016826900c2 0x10942138a5f0096 0x1be43a087f100ae 0xb8e162846d0f52) (w 0x184c2b9826d074d 0x178c15382a50c7e 0x191c594842b05da 0x1d043708659017a)))))) (q (q (q (q (q (w 0xfbc3d4879d0df2 0x192416282e307da 0x1fc107855709fe 0x1d52107c0490532) (w 0x1b844d882e39622 0xbb63f1857900ae 0x1434370892b05c5 0x2a3c24d814711ae)) (q (w 0x1f8c2bc82ed07e2 0x89437e893708da 0x155c14c8049041e 0x1a6c518404980fe) (w 0xb8e0f588248533 0x2d3a17ec1970ba1 0x1a6c53f4331952a 0x1242ab8107032e))) (q (q (w 0x2be2024c07f041e 0x41e1f283f10816 0x1fa107c2c50e61 0x53c0e6439f8aae) (w 0x12444343a783d6 0x1ee458787b08093 0xa415081f50f52 0x18f420e841f06f6)) (q (w 0x1243f886590846 0x102e0248a1b15b2 0x1ee43d88aff169d 0x18f447b842b8f52) (w 0xf743e486590c3a 0x18f425144a18816 0x1964349847b0c3a 0x1ea43dc87b10406)))) (q (q (q (w 0x2a3c0c986e10542 0x1fc23684a115b2 0x286c20583f107ba 0x102e03f85570092) (w 0x281c03e8b570dc1 0x1bf449b80490686 0x1fc4211841f0816 0x1286024840b0dfa)) (q (w 0x2692251c9cb12b5 0x24c47d83d90a5a 0x1ee43d8869f08f6 0xf74210837b0f52) (w 0x1ec2296c6590c3a 0x1ea43dc8b5b0c56 0x195c2e2852d065a 0x14b61f28af907e2))) (q (q (w 0x29fa297c3470841 0xdb417c869f0b02 0x229400d849508ae 0x11b426f84d9083e) (w 0xe3c1a3860907e2 0xf9457c852d0a5e 0x1bf449b84850942 0x128603f80490816)) (q (w 0x60416e826d0a39 0x1354267851b0506 0xdec19688fb0a0e 0x108c1a8841d083e) (w 0x11ec2e6863d0b8a 0x1fb432c86570fe2 0x1be43dc87310f62 0x128a0c0cad90f52))))) (q (q (q (q (w 0x1242058181041e 0x187431e842a8303 0x2be43218ad90cb2 0x12840c083dd07ca) (w 0x1fc2ab8049090a 0x83e5408af88303 0xf14136c3431505 0x2be41f287e30bfa)) (q (w 0xd0c14c440b8dfa 0x2be214cc2c50052 0x1f8c2fe83c504da 0x1fc52c8af90532) (w 0x296457c83e50816 0x107420f837b072a 0x24d2136c0490302 0x14bc21684830876))) (q (q (w 0x15e457c839507ae 0x1f8c1ee83e507e2 0x1240c08a590fe2 0x155c56c826d0846) (w 0x197c1eb404980fe 0xf741f283f10d22 0x1f2452689370fe2 0x1dda0c0c0b10182)) (q (w 0x6041ce861701fe 0x3fe024807f0182 0xfc40a3849b15f1 0x6a43bb414787ca) (w 0x24dc3f18579020e 0x29fa07fc0ff0dfa 0x7c012869b06da 0x3fc0248107804e)))) (q (q (q (w 0x1fac53f40ff80fe 0x21bc5ad89268303 0x1a6c0c041a98e62 0x9406181a9126e) (w 0x3fc06381818162 0x12207fc04900fe 0x155c07f84851142 0x155c4e140ff80fe)) (q (w 0x82447e802511da 0x120c07f804900fe 0x38e07187a884db 0x2c404084ff0aae) (w 0x14c43ae85530b26 0x1bf449b86590c8e 0x41a14ccaf907ca 0x12403f82990aae))) (q (q (w 0x94a083c26d01fe 0x102402e80e50142 0x197c15181f50236 0xa3c48880570d3e) (w 0x2d6c211842504d2 0x7c39887a90e82 0x1fc40d4857b0032 0x2c404085531652)) (q (w 0x221c1cf89370dfa 0x41c024826d077e 0x155c10e87308103 0x24dc44386fd00fe) (w 0x2041f783ed04da 0x15e02b87768103 0x2b6402b83310f3d 0x94171869b1472)))))))) (q (q (q (q (q (q (q (w 0x2042ab81070092 0x15e136807f01fe 0x15c13685570301 0x264a02bc07f0092) (w 0x2214161812f1482 0x9c01280c110aa 0x38a040c2090aae 0x1be43ce85530b26)) (q (w 0x9426e84e5110e 0x1bf449b8af9004e 0x1fc27f80490102 0x235a050c0ff00ae) (w 0x164c0a3849b0a1a 0xbb41f888a10aa6 0x13742728887044a 0x1bf449b8027004a))) (q (q (w 0x15c03f80a10102 0x274a050c04901fe 0x38e013801f004a 0x15c03f80490142) (w 0x106410789788143 0x1fc42fd84230eaa 0x269c57c83e50cb2 0xed44518914820f)) (q (w 0xe5420c845705e2 0x137427284e7020e 0x9c00f80250186 0x12423680810dfa) (w 0x28407f805700fe 0x1fc024805701c6 0x15e08486e08093 0x12603f85570092)))) (q (q (q (w 0x1132040c47b1525 0x7b45ac40a18c9e 0x41e2ab87ba81ff 0x51e36d846b0ea1) (w 0x60657c84690db5 0x6a63b884650db5 0x2862107c3d31001 0x1e4c17c421d818e)) (q (w 0x83e10783d4844b 0x94e19e80c7083d 0x60600a855f0301 0x1d8a134cb5f1375) (w 0x157c0a3426d9242 0xa664048147802a 0x6a210ec3430439 0xa6614c81a99572))) (q (q (w 0x892171c6831615 0x157c23984150616 0x51c00a84310866 0x560d481810532) (w 0x193c49a88d311c5 0xc2c10788c2828f 0x6a624882be8303 0x1c5c41481450f45)) (q (w 0x1ef214cc703044b 0x64c4f742bf9166 0x2b4115807a85db 0x118c3bb4331814e) (w 0xd221cec7b10eaa 0x5446c434986aa 0x41407e8662873f 0xc0e18186ce87e3))))) (q (q (q (q (w 0x102600a80bd081d 0xca2205ca7f0f0d 0x1f2c3a34329817a 0x1066084877e882b) (w 0x1b62215c1090d9d 0x2ec1c6442d8832 0x1b3c07e86ac8867 0x1196081867c88af)) (q (w 0x11a617782f10899 0x722235c37b11dd 0x126e00a81450b52 0x282215c42b0ecd) (w 0x28649e848106b2 0x21744fe83611261 0xb142a986570b26 0x5437087770502))) (q (q (w 0x157c3c384230212 0x2582250c6e10eaa 0x84429444a390f6 0x139619987aa8423) (w 0x270a296c4090605 0x271a297c1370922 0x12843db45698fca 0x119607e84648943)) (q (w 0x1e042bfc9130d31 0x17cc36c4581802a 0x120c23589348ba3 0x271c35b45f38f62) (w 0x217400a82c511de 0x184e00a82c50cae 0x1b641eb807d16c9 0x2b2c309846306f6)))) (q (q (q (w 0x1f8c2bc865710ba 0x1282309c015058a 0x124c4c446178ab2 0x1282249c4910262) (w 0x23bc3d5462b8aae 0x1abc20286d08cbf 0x195c366885d0efe 0x184e00a82c50c26)) (q (w 0x1b3435780fd0da1 0x1dc430987508cdb 0x184e30b84230c56 0x1dfc56489310da1) (w 0xf5c049845c8cef 0xb14296468186f6 0x24c241845c8a5b 0x14b41bd83d70946))) (q (q (w 0x217430886771696 0xa0416286570fc6 0x10242e84683802a 0x108c3414409802a) (w 0x174625084490896 0x128c1bd87e50811 0x112422582c50846 0x1a0408b4409802a)) (q (w 0x195c42e86770a5a 0x120c00a8281058a 0x108c2e884150812 0x18ac30986170942) (w 0x74a204c62b0ee2 0x151449e444983da 0x19c131881c8a5b 0x3344e382dd0436)))))) (q (q (q (q (q (w 0x161442e85d5033a 0x154c2e189270ca6 0x1abc05b82a90cae 0x108c30b87790f0a) (w 0x19e00a82c509fe 0x128405bc44708b5 0x148c227406780ce 0x33649e848106b2)) (q (w 0x19c10dc5590ecd 0xbbc4d040678942 0x184e2ab87708ba3 0x1b6c00a82c50651) (w 0x9ac2b543298aae 0x108c19486128c2f 0x1aba033c0670942 0x156400a82c50ad2))) (q (q (w 0xca6211891506f6 0x14b419485590ba1 0x128405b84090942 0x2b9205bc4a10436) (w 0x19c05b821b8aae 0x19e25085550942 0x1e3a05bc4811421 0xca63a5887b08d6)) (q (w 0x543f881130d71 0xb1421187810813 0x19c239862b07ba 0x111c315878088d7) (w 0x2a2a296c4a108d6 0xf7419487f10fba 0xf742bf4569802a 0x1e4c3ee457f802a)))) (q (q (q (w 0xb14211852d0afe 0x11ac225862b00ce 0x157c22840678942 0x19fc08686a088a3) (w 0x11443db410d88ca 0x1ae407e86da88a3 0x11ae033873088cb 0x16a2250c19909b9)) (q (w 0x20c3d6452d802a 0xddc33d811b0d3e 0x263c38d86350e0a 0x1d5439886e10f0e) (w 0x3dc06a80d10abe 0x1b1a068c45100ce 0x234454b457f8212 0x55412b89850126))) (q (q (w 0x157c20545a98412 0xb7415186348817 0x542c887ed0b9a 0x23bc1f684328c27) (w 0x1ec437087bb073a 0xdcc1ba885d0f3a 0x184c27f87f10cae 0x10ce00a842310a2)) (q (w 0xabc3cf81510eb1 0x102c0f686350566 0xe32205c45108d6 0xe8403683ef06e6) (w 0x1eec47787f10f5a 0x1d543d886e10f0e 0x13fc21183bf0f3a 0x102c3e489370abe))))) (q (q (q (q (w 0xe363bb855b002a 0x8421d0c57f0e45 0xf54289806f076a 0x91417d81f50286) (w 0x11c07383670bae 0x17bc1bd84630da2 0x196c477885d0aea 0x164419986570cb2)) (q (w 0x1cd43a3877f0e1e 0x24dc2af84ff0846 0x19c02b80150df6 0x2222073c40b071a) (w 0x28940b8811902ee 0xabc15982a10272 0x824297897f01a6 0xe3406883a101ce))) (q (q (w 0x10ac03384510abe 0x3461c6855f0ab6 0x1ca4073cad911dd 0x10ca0a1c4230e3a) (w 0x11440a18755077e 0x24d41bd80670abe 0x84606884830c9e 0x8441c6c0c10939)) (q (w 0x24d41bd84510286 0x344241864f00ce 0xc0c47784188287 0xe841c6841510a2) (w 0x19c211855f0286 0x193c49a837b08a2 0x1d520a1c0d10906 0x108c0a187c90be6)))) (q (q (q (w 0x34606884830c9e 0x3420a1c8c70a75 0x128a068c7770ab6 0x84622184451536) (w 0x108c181c65f0ea1 0x2144251838d86f6 0x111422185a908e6 0xe3637d838c8817)) (q (w 0x288c0e287df05b5 0x2b740bb8889117a 0x4e40be8a2504b2 0xacc06a89370542) (w 0x1f2406082a3055e 0x844286838d12fe 0x278a0bbc40b0922 0x1e4c0bb840b1422))) (q (q (w 0x23f4243897e8423 0x1cac2b081770422 0x5de033845101a2 0x8461bb8a650ce9) (w 0xe3613d800f015d 0xacc54f82110f01 0x8462ae89910c6a 0x18d4205c0d315f9)) (q (w 0x8443a844198a1a 0x4e2108c72b0832 0xbd431a82b314ee 0x84432789f5089a) (w 0x157406880670e56 0x25ba108c45102ee 0x9ec5304419831a 0x2a7c42a85090a7e))))))) (q (q (q (q (q (q (w 0x25fc4b7818d1322 0x114439583d5094a 0x10ce0bb806701a2 0x18343148a930f55) (w 0x5f407b878108e2 0x11e4060829f00f2 0xd9a03cc01507ba 0x1d4224ec01509ca)) (q (w 0x26442ae842300f2 0x12441fa835b0802 0x11440bb872b0866 0xa7203cc06701a2) (w 0x1cac03c850d0182 0x1e603380d108a2 0x2b7c45e8a230b4d 0x1434150817d0042))) (q (q (w 0x24dc033872b14c2 0x1a1a1fac781022e 0x3c45e81191446 0x9ec29f80af0a12) (w 0x1cac261893707ea 0x54c12743f580ce 0xfd4127c20904e6 0x1ec2139c0670e56)) (q (w 0x18a4150817d1526 0xfd600a84710c1a 0xf6c01c82fb0939 0xfd414980950056) (w 0x54238860d0bda 0xdec27286008527 0x5423c81170526 0xf7420087510f02)))) (q (q (q (w 0x34c151834904e6 0x93c06a80d701b2 0x1e415982af153e 0x344228855d0e56) (w 0x8440bb842300ce 0x142c59b853e80f3 0x29aa06cc4c314c2 0x1f445e811908be)) (q (w 0x5a40b683d711ca 0x14fc256850b0276 0x4e426180d904f6 0xa7414f8021031a) (w 0x27d417a855d0182 0x157439587510f02 0x93e395897f126e 0x8401f8adf0ce9))) (q (q (w 0xe34029403f82fa 0x14e150802b01b2 0x2b7c01fc119007d 0x27d409c80530042) (w 0x14e15982a3126e 0x27d402989230271 0x34c06b80d50566 0xd6c17a8751049e)) (q (w 0x2272029c55d0e56 0x1c5c36d86990106 0x11c430a8593002a 0x1bec49b8781022e) (w 0x543a8840107ba 0x8240a188ea81b3 0x1134395805301b2 0x157410880790c9e))))) (q (q (q (q (w 0x1144033842302ee 0x3443b880d10692 0x34431a872a80a7 0xc0a03cc06708a2) (w 0x108c24388fd10a2 0x120c327893506f6 0x1e43e4830281b3 0xdec39580d90846)) (q (w 0x14c241864f126a 0x3443b8806701a2 0x160206cc55d00f3 0x50e20083dd10a2) (w 0xdec3d5885111dd 0x1d442348143122a 0x344029807901b2 0x102c4bf40798846))) (q (q (w 0xfc3a841438412 0xa8c06a80650542 0x25fc0ac812d0182 0x14e44c28a9d1326) (w 0x120c0a189370412 0x1144068872b00f2 0x364226835b00ce 0xfe02984830c9e)) (q (w 0xfe01f80d10ee1 0x2452024c0150091 0x28ca029c3af076a 0x1e616e81d70546) (w 0x14345308013015d 0xa8454f8ab50286 0xabc06b82b31426 0xbe423a863501a6)))) (q (q (q (w 0x11142af81a9119a 0xfc0ca84510886 0xd641aa88588027 0x2bc029844c815f) (w 0xfc00984690142 0x2dc0a3401388d6 0xa6a05bc4810926 0x7240be82a101a6)) (q (w 0x8940a2804703ea 0x1d443d187170db6 0x19642ba893708d6 0x157c05b865b0aee) (w 0x54228803f0026 0x4c37d855f0f6a 0x2de131882c8027 0x11440098aed1641))) (q (q (w 0x1282009c46b007e 0x14c226835906aa 0x28423480d188d6 0x712009c03f0026) (w 0x157400940d39446 0x1e8c0a287168027 0xfc05080d081ab 0x1564009c01308d2)) (q (w 0x2862ab872a807f 0x113a033c0670026 0xca43b540d180a6 0x5441d889c81af) (w 0x16fc03e896c81b3 0xdec2a988c90a2a 0x50e00a842311de 0xfb442e80891609)))))) (q (q (q (q (q (w 0x195c4418b29063e 0x4a0a3c0150fe2 0x2d40a341778aae 0x1d143a986a90d96) (w 0x1ae20a3c7470e92 0x195c42e86db080a 0x51c3b887ab002a 0x108c1df81770cda)) (q (w 0x4c4e7803f09fe 0x1ac1f685d8828f 0x91425a8471008a 0x2dc30881c71052) (w 0x173c2e987df0b6a 0x98c0a282e10b9a 0x21440a34177802a 0x4c2ac80cc828f))) (q (q (w 0x1a840878664819b 0xaac1f687f4821f 0x183c16e847106ea 0x10220d4c0150b9e) (w 0x91403e891b07ba 0x76c0ec81a90aea 0x1e04131814502ee 0x1bcc39d86b90f46)) (q (w 0xd2c21187b50f22 0x5de38b85d10ea2 0x1e0203cc07905c1 0x155c0bb86b90226) (w 0x14c22780af126e 0x4c066803f0ba2 0x3420bbc067028e 0x17440bb86fb015e)))) (q (q (q (w 0x19c0a380cd007e 0x23bc2b48948807f 0x1eaa057c7710f56 0x120c13187710286) (w 0x42436f40cd8f6a 0x69438740d18f0a 0x1e0405787508287 0x108c06b8945061e)) (q (w 0x151449e84470896 0x2be01f80130aae 0x35c2ab80cd0ea1 0xfc009844b015e) (w 0x23bc38a40cd8846 0xdec3a880cd0e1a 0x155c21184830a1e 0x25c405780130a86))) (q (q (w 0x4c01f8067056e 0x2bc31a86fa815f 0x19c009803f056e 0x215201fc0130aaa) (w 0x4c03382090a92 0xfc40874013807e 0x4c0298a70807f 0x278c54d897c80cf)) (q (w 0x33600a80ee815f 0xf1206bc01501e5 0x5423840ef802a 0x3c600a80f081e7) (w 0x104207ac01501e9 0x54207410f802a 0x5de00a840c828f 0xf2a0d2c0150791))))) (q (q (q (q (w 0x541e341a9802a 0x89600a84128423 0x20ca127c01506cd 0x543f44273802a) (w 0xa4e00a887e84f7 0x1fc2155c0150fa5 0x5447a42f5802a 0xca600a85d68607)) (q (w 0x1fba1a4c0150fd9 0x542a9435b802a 0xe3600a865886cf 0x1f8a1dac0150cad) (w 0x5432d43c5802a 0xf2600a8910878f 0x15f21e5c0151105 0x544cd43f1802a))) (q (q (w 0xb0600a82c087eb 0x2b1a1d4c0150751 0x542e14405802a 0xb1e00a82c68813) (w 0x194a205c0151175 0x54345440d802a 0x104600a8844881f 0x249a209c0151651)) (q (w 0x5459c4433802a 0x112e00a8582888f 0x222a227c01516c9 0x5456d4451802a) (w 0x1fe00a807e88d7 0x1f9a238c015107d 0x5444e4487802a 0x12464fc83c4802b)))) (q (q (q (w 0x19a249c6050789 0x17f40d244a191aa 0x21417186c48947 0xb8e41e81a8810b) (w 0x2b32252c9f30399 0x35a25ac0cd0f9a 0xb406e403d807a 0x2be21b80ae89cb)) (q (w 0x3c2284c55f0f65 0x142e05988210f82 0x1762297c0b301e1 0x1882038c3a300e2) (w 0x714034800b02c2 0x16ac06b80f1038e 0xb8416f82190b26 0x16ac4df42198baa))) (q (q (w 0x42436e453b8baa 0x150e2bc83c48a7f 0x14243c1454981ea 0x8c02e45098a7e) (w 0xd7401180608a7f 0x37405180648aa7 0xd2416d4569806e 0x15f609784c885b7)) (q (w 0xf222bfc1d70819 0x15d456945818306 0x217411245838b1a 0x12c60aa84b08b53) (w 0x11822e1c41703a1 0xe0c11245cf8bfa 0x174e23d87ae8ba3 0xaa2ebc1fb0e55)))))))))) (q (q (q (w 0xd0c3f58a8500a2 0x17b61a489728bb3 0x1e8439384110e0d 0xa3e41c828e8be7) (w 0x1aba300c3830351 0x1c82307c7230c16 0x24ea227c44f096a 0x65403c44b583ea)) (q (w 0x184e2fe81a88c23 0x17c407a83c3049d 0xe0c50483b48787 0x3d41b281a88c43) (w 0x22441b340f5844a 0x11162228ab686cb 0xbe2314c7c10199 0x4cc0f8462b899a))) (q (q (w 0x18b41e341f1825e 0x194e0ad81cc8c9f 0x24622b6c2150ad9 0x8e43e1465782ca) (w 0x196619982248473 0x1c2438a865b8706 0x196c36e465f8e1a 0x196e36586cf0db2)) (q (w 0xf7e1ef83e30bc5 0xbfc251c4a30789 0x167404282aa8cef 0x77c0f086168d03) (w 0xf0c2df05ba 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,1805979736741134342),(9,1094496220117393614),(10,86441110967258649668608022),(26,76472675437228434505547921),(30,86441110967250403264217105),(31,10470162465),(36,1117019163706990689),(41,8486497687635838484680),(43,16912228385),(51,69521389070625237620080840),(55,34456821090472030252523526),(56,2028471242300489109524074929020934),(57,916177787583101432530488442964),(60,96720965439677298788204576),(63,1117024664419754081),(64,109412029908202684592807978),(66,117659959230487),(80,16980066362),(82,55616786528941771532173456),(87,73148535509391543813988509),(91,127248408177052279909048358),(95,14955417426364607916704153666395979791),(102,10551816850933027127318),(103,25942769225122153478127861994331950864809295323162),(104,136354475212833),(105,91281500088015305449005098),(106,1080990366620311591),(107,10551816850933027094542),(108,1602463880180344178788912194641942),(113,132506923163803),(115,481935743771099215),(119,1540279456911474758),(120,10551816850933027127310),(121,1585320401323098144),(122,471007626116393116615566973361070117437462),(124,85772108693537),(125,123155772473377),(127,1085463728202424465),(128,76171182140359338062487722),(131,16644972664),(133,1117024664017354841),(134,10470228001),(135,1558296054712582170),(136,10551974491763392094230),(139,10201341985),(140,15033565217),(149,14905419600110310195234),(159,66497856869826268782346380),(161,123157516566561),(163,1558296054712647706),(165,10847144907794660253702),(166,10847144912192706764806),(171,74962256293718160368320680),(172,126455515504777),(187,1558296054712647754),(192,1013428677844263113),(194,19949416053143706691321862),(195,1342130966160048171),(196,1342130966965354539),(210,1540279456911376406),(212,1540278906820018198),(215,1067478468093370536),(219,1067448230181216398),(220,8707655931444491026493),(225,129208119345182),(229,9335147001363360571567),(231,792729752825872427),(240,7870367244415686439280907911430161),(241,247603725700719154157431570448),(248,131953543487662),(249,1080963428250878096),(255,11289920813158069854226),(256,11806461176816637050897),(262,76473487157030168680571050),(263,972895730905170071),(264,1540279456911474710),(268,71946493676245762094934293854143373326),(269,16979337249),(270,1089991520709894331),(273,1135011021960085660),(274,1558295504352788506),(275,1103507265045233832),(279,544757696257672149703024877708),(282,623995531137845708197954027668),(284,7302553858654304744000000899833896),(292,516126),(293,102266997989527),(295,1504245711217672206),(297,120960977576123),(308,9150666051479267909830),(310,8929264587446643253417),(313,2213825479221526577166),(317,279240771163570190),(325,1414163272303001642),(326,11584825526706189361181),(327,1292566082363932698),(328,1414162721943142426),(329,14508844000472858901004302),(332,93700606493217123155779634),(341,2066251526631850164238),(342,247606446115881701997610811420),(351,601708682971479263127449272524),(352,4243233078742872473638),(355,66524144861216),(358,10551947470165694996494),(365,34088887451696),(369,1292580927314640918),(370,2028466290842674116885172300431366),(372,194621209395299),(374,1035930730847658126),(378,436899747295903776),(382,138554237534383),(385,10551803340134145040406),(386,12027664488512367419398),(387,12027736546106405347334),(388,12027736550504451858438),(403,1094503917571219657),(404,279253966913945622),(407,247615514129579597174357114886),(408,65289816399338940839149704),(410,1486246157188956235),(411,626466576730762747728709083290),(416,129207784661199),(420,3383358),(422,94904624852840169098043423),(425,15100985398),(429,544999332492329016),(434,34088887451680),(435,3539006),(436,2072606),(446,1823994135250616326),(447,104576031436796394391986205),(451,1026919682966642856),(453,12470404365078758055954),(454,3440702),(460,133055739773139),(462,104581381609640746623402010),(463,1116992767172804638),(464,123157785034785),(467,1085468127255675049),(468,32438814507037),(470,8929260079450915717270),(472,133605831123122),(474,3407934),(478,73752592532275843088703636),(481,71285652258539413023539938014699667470),(482,3506238),(483,3473470),(484,32438948806682),(485,279240771163602966),(486,6863017556719449718934),(488,119310837670039),(495,123314123386405015691821122),(504,3383355),(506,846849518089030855946956030024),(510,1139539913509396685),(513,1026944424662892697),(514,86446239585456102966550542),(516,32989308665882),(517,481918149437308975),(518,34088887386144),(519,279249568330498086),(520,463901001410535438),(521,436899196801892378),(522,123159127375905),(523,1135011021960126620),(524,103366643785885),(533,123159932780577),(534,128657893703713),(535,247616118703174372530829410332),(537,32989308600346),(546,68009641239055374371422353),(547,517946946456313882),(548,1085463728604979342),(549,153518771299465282552003215374),(551,708167595791297905581151739926),(552,544992735422562360),(553,1094495120471548054),(554,1135028616763613340),(555,119857237147681),(556,1035941169831927838),(557,16980377696),(558,1094498968359354550),(559,23878056036510077672480790),(560,12618090910408166268998),(561,12765628834750780792858),(562,16107405345),(563,8892398125847945208020),(564,1135030266232520905),(565,708163969013839053447290413078),(568,217903743633626957657296551958),(574,549957784193497929607120731413282958934050),(575,16242262243),(577,15705358563),(578,16242229475),(579,3357586677029776121878),(582,390663100894647685971235939760735902752782),(584,3357586662186302021646),(585,2842686),(589,3800308532600788828174),(590,100954161428869262558674958),(592,569521335145023207765188395208),(593,396364600662540310),(594,8597218666330316988586),(596,124807925784691),(600,1040455772025577647),(602,11437787517865735675935),(603,13208413748962376736809),(604,1621353597059530792),(605,1621361843598065704),(610,616567892894588971334980010152),(611,1117020816129196200),(612,1117024664621220008),(614,7416311777693990502540),(616,1914089222441812010),(617,32644945066126123295170586),(625,200118431744044),(626,8117288054694580748433),(628,1085496717980573866),(632,1135039063399415980),(633,1135037413930541228),(634,1135039063399170220),(635,1117015867252736089),(636,1135036313881682090),(640,13651113095330339184727),(644,16241279009),(645,153522398298258033176387657742),(654,4021732510230617849890),(655,112443752355270242096021554),(657,1139544311555875029),(660,1135043461982617780),(662,2482238),(663,86440483764441098257408014),(664,206716307021912),(668,9298253512116429856951),(669,1072111387911689159028580286478),(671,914318695018365064),(672,9150688574425945243852),(673,2351166),(676,279240221072211982),(677,1135035755065368651),(678,132504976752737),(680,1035946125889749142),(681,71334740847990244883177612),(689,1751936541212688390),(690,14698537102),(691,1769950939722170374),(692,4462667440744359578133654846775441),(693,14315123789751604543522),(694,2312442301262406305528384630046738),(695,1842008533760098310),(696,91282533294896190184472590),(697,15089887040847405711394),(698,3449143),(699,3481903),(700,3514655),(701,3547451),(702,1117024664621220021),(703,97310940299296),(704,481917599077490714),(705,10588822942266880737311),(706,3416349),(707,3514653),(708,3383583),(712,1117015865104793657),(713,3547423),(714,14794739135668052885538),(715,14499591248083033849922),(716,13097638680886774136866),(717,3187015),(718,136351656902713),(719,3186983),(723,2213825487468602064910),(724,1878051077896093722),(725,3547439),(726,113813011087505),(727,9150593984536695742522),(728,14315123807345938333762),(730,3383607),(732,3383643),(734,2810167),(735,3547447),(736,3383611),(737,76169300311222052193534094),(738,3416427),(739,13208332681418425950255),(740,113811198918825),(741,10551929453568162258970),(743,15827824379233628250182),(744,12765664862997775466522),(745,9150638968851158327395),(746,3547457),(747,1080966172868272179),(748,120410416210060),(749,14647165200672710262850),(750,3318091),(751,14942313105852063088706),(752,1974302),(753,15052993570294320398402),(754,133056746512539),(756,252563344724350999822212415494),(757,396364600662482975),(758,34088618950688),(759,3481935),(760,3514703),(761,747786514375157185341655736334),(764,1544801199621603384),(765,3449175),(766,3514711),(768,12618090910408099020822),(769,2842911),(770,3514715),(771,264948488215860273458540945422),(772,1085496717980950733),(773,11806195462790361382941),(775,792349331851433204911765389344),(776,96722736381154319212675104),(777,1932092074401251350),(779,117270269065076169429549090),(780,122406174417886809864421391),(781,8966135553749580988598),(782,3449191),(783,3481959),(784,4280162589091381624882),(785,1765468785135386664),(788,11843088936092695740438),(789,564564738509565222836507885708),(790,3481963),(793,123323642009937538569273382),(794,103366643802269),(795,1058470169796796582),(796,1089973926376104090),(797,3416435),(798,3449203),(800,108203104088588605979025455),(801,129207784661167),(803,3449209),(804,16174759994),(806,9335147001365508194458),(807,2973758),(808,13892698187),(809,8486322025807343861928),(810,3039543),(811,259998239548003133278443110434),(812,12765628834200420999194),(813,856727655831627959765636988954),(814,34760417753075723381891134),(815,7018293144695921571928420030791706),(819,1116992772810154000),(822,15033663521),(827,3800425643785434152982),(832,614082943732197415374876303374),(834,126454239903822),(845,132502896590993),(857,8892357563210970554536),(865,1040455772025569327),(874,8265069139324829949967),(884,9335079424828693086362),(896,1040432681274695830),(901,9150620988537844391975),(911,203417369329699),(926,8670811988390934077609),(929,2629943),(939,770203506942509192),(940,11812593830),(942,16175022170),(944,6863008500583537827867),(957,118211393011887),(975,138550546104488),(982,355810211233259542),(991,139100771704989),(993,108816532174561988472799270),(994,15839617231),(999,113813010899089),(1000,2941215),(1002,102816283074587),(1003,1697891148406128672),(1004,8264979067335235330075),(1005,1094503917638443206),(1006,1026940026482163865),(1008,2892063),(1013,1695899),(1017,113811198918822),(1019,927841582420713487),(1020,16242319474),(1021,127008023109834),(1022,74962330121229603585056975),(1023,1094495670428688586),(1024,1695942),(1025,15503909071),(1026,71335036063469212674883724),(1027,1040455772025569454),(1028,14765744335),(1029,1058448728514674830),(1030,91277699689437103546294314),(1031,1094478076094898346),(1032,1080983767806124125),(1033,2482463),(1034,131951864815675),(1035,13892698183),(1036,792347517355601882278124781600),(1037,10551929453568162258958),(1039,1080956830509482038),(1041,11142315338119512449038),(1043,8412728729038447386839),(1044,1396182408629731366),(1045,9298276039463032791218),(1047,2629947),(1048,1044962122311065775),(1050,1441184870067208224),(1051,3416379),(1056,2547999),(1057,10588710351726105116694),(1059,1040432131183337622),(1060,1139536064883155144),(1061,9150593984536427307062),(1062,96218677297307),(1063,120960977592474),(1065,133606032556210),(1066,12617998514),(1067,74962256293718160435437736),(1068,1062978718233223343),(1069,1094504467595583658),(1070,3416411),(1071,127008023109774),(1072,2744607),(1073,13893157039),(1074,14832607381),(1075,217903743633626957657296543758),(1076,1040432130981970062),(1077,1040443126635159694),(1078,963884133134033071),(1079,138548934582331),(1080,1135039063399309484),(1081,1053905541636317214),(1082,1040450824424702118),(1083,8634085096041432768608),(1084,1139531116342124698),(1086,113812004274351),(1088,1085495067303870637),(1090,129206173802669),(1092,792727553399988360),(1094,1135037413930393772),(1095,102816753819802),(1098,2170465435547780508135207559380998),(1099,91277847263391892178780174),(1100,1117021357562339383),(1101,76170591763467142023053466),(1103,1040455773166624934),(1104,15772434587),(1105,129207314800782),(1106,15772434575),(1107,11806461176817576706080),(1109,1058448728581857422),(1110,9335079442422691332250),(1111,9335079442422691348680),(1112,118211393175753),(1114,96218677321870),(1115,11585073225236054728730),(1116,109411771653779054783848495),(1118,131951059410991),(1119,131953073455153),(1120,972895730905194646),(1122,1094495120404332698),(1124,8412710711340798935190),(1125,118211594494102),(1126,1026944424662982860),(1127,1094495120404119727),(1129,1026942225236975816),(1130,1026944424931451080),(1133,1094477526070509718),(1134,1094477526070542490),(1135,119311374598343),(1136,1139539913039519898),(1137,9298240006267967611082),(1140,120410617782426),(1144,14765744338),(1145,126450683093025),(1148,1040449725517127830),(1150,1099011914909311159),(1151,26296202859679909463449626),(1152,26599578080272879938953242),(1153,7453250304037310570638),(1154,1094503914618151066),(1155,1085494518957400233),(1156,720662261774008456),(1157,126455716888743),(1158,76171292834334579537576138),(1159,13893189777),(1162,8486475169637500305608),(1163,8486331036855090659496),(1166,289712427268365160154757873716),(1167,824256049930616982),(1169,1121523315976364201),(1170,1121529913046130869),(1173,15772434639),(1174,1080992019110232231),(1175,1080992565912002603),(1176,12765561280205473407007),(1177,12617969311018801094687),(1178,9298276039463033012434),(1179,1425454),(1180,120410617757883),(1181,11437373169657520209951),(1183,15839617250),(1184,86441110967250403264249873),(1186,1139536064882999453),(1189,8929206035155875692742),(1190,1085494518957662409),(1191,8966203116541158547657),(1192,623996742166823858302160109778),(1193,1094504467595583690),(1194,972895730301067417),(1195,1044962121573015718),(1196,1139544311555612853),(1198,129207382007965),(1199,13318999609771288756258),(1201,1094495120404332701),(1202,129207382007995),(1203,127008761258150),(1204,1135043461982617789),(1205,1089973926376063130),(1208,129205234262173),(1210,16711598134),(1213,1013430876867133593),(1214,8929264583050610270409),(1215,133603280773303),(1216,120960977158219),(1217,1089992070801309908),(1218,1094477526137757862),(1219,1026942225773822109),(1220,8560329705972183711912),(1221,1089973376687325334),(1222,65288746528717261354746001),(1223,1094478076094898330),(1226,74962256293718162583183510),(1227,14698537158),(1228,8412701696994047139994),(1230,127007486197961),(1231,127008291610831),(1233,193138595101796551330933891078),(1235,15772278926),(1236,13893156879),(1237,1026942225639629000),(1238,127006881923177),(1239,14698537105),(1240,15772278929),(1241,86441553801713007995387935),(1242,14430101705),(1243,103916332564659),(1246,13893157009),(1248,12618090910408166268950),(1249,9298276039463032750258),(1250,8966104026902922125513),(1252,614091710584585833374241325254),(1254,57128644878783260614418486),(1255,16980033590),(1256,1490998),(1258,103366643802266),(1259,1058448728716075162),(1260,1094503917571096746),(1261,13893189807),(1262,123615100291544634567647238),(1263,14315123789751940145186),(1264,122407096840658888262115334),(1265,1026944424931295389),(1266,14905419600110645796898),(1267,102816485294234),(1268,1139531114798727325),(1269,1094503917571219669),(1270,28723388447),(1271,1035927981598785678),(1275,1040428282691272873),(1277,626467483757186866425871523994),(1278,10552672637127210827790),(1279,8523413693780991590574),(1280,30),(1281,16175071328),(1282,1666447868322136114),(1283,8929260061856581927062),(1285,8966144560948835467414),(1286,11437499272096421175334),(1287,128107534688406),(1290,1040450275608436886),(1291,1139531115805253786),(1293,129208053096635),(1294,1040450824827379878),(1295,126458401571015),(1296,129207784546474),(1297,113259361722383),(1298,623996742166819330510323900585),(1299,120406858768467),(1300,7563957791726800871560),(1301,927843788289327131),(1302,131953878859803),(1303,96768768688283),(1305,846779546095444138),(1306,9150666051479267631279),(1307,851283145185796126),(1309,8966176092743230144678),(1310,1094503917571063974),(1311,1094503917638443174),(1313,101716571013289),(1314,121510666354899),(1315,1008919578712080442),(1317,842269349196808334),(1319,11745411121),(1321,73450914556265487358607560),(1322,7600878270131204579382),(1323,8486321992267675230262),(1325,127008760971369),(1326,131956429406352),(1327,1135030266030686301),(1329,102816149790865),(1331,1040432681274720431),(1332,12416573609),(1335,990912328639144093),(1338,8523233530552564129959),(1340,13208386729564038815782),(1341,614090803558139179633424580776),(1342,128106460790951),(1346,1695915),(1347,11812593819),(1348,9150666051479267508390),(1351,1135030265761964121),(1352,1116991675178483832),(1353,13355924648408021327914),(1356,3357663246472329019406),(1357,8412728729038313152669),(1359,124806650757288),(1360,8412557571359201657000),(1361,111613048217770),(1362,1058449279075877039),(1363,1099011914909573335),(1364,990912328102273181),(1365,129207314825403),(1367,15975362285431414972430),(1368,11437499272096421175318),(1369,1040432130981970075),(1370,8375664084311025746090),(1373,1099011915513651410),(1374,133605361377451),(1375,15100739608),(1376,8412728729038447370447),(1378,981870484633411611),(1380,8265123242997524987979),(1383,247616118481759394950677676038),(1384,131953476337832),(1385,11437373169657520111647),(1386,1085496717511073962),(1387,53330340937759),(1388,63),(1391,72541969418522507976229004),(1392,126454038577185),(1393,6936696433977169379421),(1394,16106922017),(1395,1950125162796302374),(1396,9298240006267967332527),(1399,127005875372207),(1400,10847144907794660253719),(1401,76171182131347189461901482),(1402,113811266068650),(1404,1753174),(1405,14698537135),(1406,102816284008602),(1408,1094498968896454834),(1409,14351864157160289329175),(1412,117570471193471488694116358),(1414,76171477315281164491440278),(1417,1116992773615460380),(1420,3288653839),(1421,8117414163180929892500),(1422,117269494108169190139822114),(1426,8043744286519219970071),(1427,8966158054153451397289),(1429,932333094333194376),(1430,6235720156976579199116),(1431,720655664368648241),(1432,71334740847996841953042572),(1433,66196547657538609962229900),(1434,1080990360245231687),(1437,1612413468081176614),(1438,13208332681419566997542),(1439,1117005969499996217),(1442,7416311779893550653582),(1443,9150512885652569923662),(1446,1094503917571096749),(1447,1135043455740551257),(1448,990912328639266973),(1449,8154384211972057055372),(1450,1135026965347295259),(1456,129207784521915),(1457,8043618171433854951451),(1460,1040455771018895529),(1461,76171182140358783877128334),(1463,1026941125121343645)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563694,get4 s2563694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdb41b783211355 0x2b6407e860a8d07 0x1a1e03f87808c17 0x5542aa868b8ab2) (w 0x1a4e12a86918f6e 0x73452181b115a1 0x1a4c0c986910452 0x75400f89d48d27)) (q (w 0x1a4634881930d26 0x2b6407e862905bd 0x1b6c1518a2f03ae 0xa8406086b90162) (w 0x9ca314c69100fa 0x75c33a86db020a 0x7540e680390096 0x1f41518629049a))) (q (q (w 0x93442642738d22 0x1a44139829b053e 0x2b641da42738326 0x278c0088b2a8c53) (w 0x1d4222840308ee 0xd0c22a44458272 0x8d615082348d23 0x8d4126877b0131)) (q (w 0x124c0bb42358152 0x2be428484570706 0x9c4110877b0a26 0x4e401481d5046a) (w 0x234c17c83b90776 0xd54341869111aa 0x1f3c19685590846 0x11162228ad9009e)))) (q (q (q (w 0x100a249c5fd0789 0x111423b85098672 0x193c26a44458f9e 0x193e201847689ab) (w 0x11840d28b250d9d 0x1a46131872e8d07 0x1f3a222c7eb0889 0x2b642f645098a12)) (q (w 0xeec11a82590d27 0x444f182f90772 0x2a1400e81d500ba 0xd543f584450ab2) (w 0x142409c87cf08ee 0x7a402781e503ae 0x1ab449886a6846b 0x115c40c43558d42))) (q (q (w 0x43a222cad90e42 0x11141aa8509816a 0xd9c1da85d510ba 0x111636d825915b2) (w 0x113c1aa850908ad 0xd9c1da859310ba 0x1b6c22280a900fa 0x2b6456f81b11546)) (q (w 0x278c17c84230776 0x100c008855f08ee 0xa400e833900ba 0xd0c19682350046) (w 0x3f435e4235921e 0x1dc405e872a86ab 0x6d42a784f28777 0xf260fd83c88807))))) (q (q (q (q (w 0x892222c1eb13ed 0xb14285444f86f6 0x13ce152812a88af 0x58c120828305b9) (w 0xb44124450982be 0x7440b4880a8493 0x164054450b832a 0x11c12740598156)) (q (w 0x9c410182508157 0x244171881a8a9f 0xe9c35981cc85c7 0x22f406942038406) (w 0x40c36840d395b2 0x1df208bc1170d1e 0x289c10843a790ee 0x1a3e1c685fb05ea))) (q (q (w 0xf12300c2ff0c01 0x218405546a78592 0x30427246ab802a 0x1ab607b866d0232) (w 0x46235ac7ad0ea9 0x2be202dc0f700b6 0x30452f46b78622 0x15543db46bb818e)) (q (w 0x3ca366c55b0d93 0x14bc37046cf8fc2 0xb3236ec7310d7e 0x9dc59346f58a86) (w 0x5ac447813884ef 0x152612485488df7 0x237237ec0870349 0x129c49646ff950a)))) (q (q (q (w 0x1c0e2ab8754894f 0x1c0c37fc7eb0dfd 0x2a7c42947058ea2 0x82446e81ad0df6) (w 0x1c120b5c22902d6 0x5ac4c746fb8dfe 0x5ae104825104ae 0x83214ac295145d)) (q (w 0xf9407941338266 0xbc41c788ac841b 0x6be24a81ae8dff 0x5224ac18f09d1) (w 0xb3c406401585a6 0x14be162852e8e0b 0x1bfa08ec11d0469 0xb4c225423585ee))) (q (q (w 0xbde162848685a7 0x115a029c2f100a5 0x122c32b444b81fa 0x36616880d888af) (w 0x15a2038c2e700e1 0xefc34142d18236 0x3fe08d80fe85cf 0x862243c2c50919)) (q (w 0xb2429d42198596 0x12629580488597 0x2be2167c2cf0935 0xac454f448d8b96) (w 0x31c57e42b5856a 0x14ae13186c48937 0x2b4a29dc7431051 0x2c457145699632)))))) (q (q (q (q (q (w 0x129a32bc22502ee 0x180c07843238646 0x13d449f4147828e 0x32400c80e4894f) (w 0x1d1405e871c8033 0x2f432c40c98d96 0x2b1414784048c07 0x10145b180f0851f)) (q (w 0x19660b4891e880b 0x1dda195c32b1009 0x84c037454b8a96 0x3dc070866c8d07) (w 0x1bfe29586de8d97 0x1ed2348c6910e0d 0x2972393c71704c6 0xedc294472980be))) (q (q (w 0x1cf40b88984876f 0x1b543684529829e 0x1cb602387508dab 0x21bc39847338db6) (w 0x6600c80de8e6b 0x108206fc1eb0d65 0x137a1ccc41f0732 0x2dba0d7c4d9035e)) (q (w 0x7ec3dc44df8686 0x2cd43a842918522 0x1c4c04886d68d67 0x1cde1a389628e27) (w 0x1ffa39cc039049d 0x244181473d868e 0x24cc52a87128607 0x3bc22c821101de)))) (q (q (q (w 0x1c4e45f840c88b3 0x45a067c31f019d 0x16fc1b3431f8ab2 0x1d162af86da8e87) (w 0x1d2e53181ed0db5 0x1d8e38a88a70f5d 0x29e056822b014d 0xb82115c01f053d)) (q (w 0x2b145b1476b81fa 0x1dbe15486a88edb 0x10ca1e1c5790785 0x1d8438641838306) (w 0x19d408282188867 0x1bcc3c8873b117a 0x1a9c1e185a88ec3 0x11c56c83330c52))) (q (q (w 0x1b7c1f5867e8787 0xb7406780f28b53 0x16142e6860d106a 0xaa4162858b0b12) (w 0x16164628012858b 0x5860b38161093d 0xf5a3b9c55f0231 0x1c523bdc39107ee)) (q (w 0x17c4127478394ae 0x1e262d28188849f 0x1b6a3c5c54301e1 0x20023c7c675020a) (w 0x14f41344797861a 0xc9c17c42698956 0xb4117432793d6 0x77401d8218845f))))) (q (q (q (q (w 0x14f61c187768957 0x1da43ca85010eb5 0x1b6a280c48f0912 0x1b7a01dc6750076) (w 0xd9a34ec69d0206 0x75c0dc44ab8956 0xbb20dcc2e105ba 0xd6427e42ed80a2)) (q (w 0xbc542802a8eb7 0xbe02687eb0672 0x2a8a0f9c12f03e5 0x1e5642d89d90a8e) (w 0x1e8635c85570d7d 0x12b23d2cad906c9 0x5e454444fb89f6 0x15a440d4179895a))) (q (q (w 0x17542c985bf05c2 0x12b42ff8932895b 0x15a635b836e895b 0x4fa080c10109b5) (w 0x2c0209fc20b136e 0xddc3c244db840a 0xf2c03682248d6f 0x1ee61e286050176)) (q (w 0xf2a3d9c7f90f65 0x99c12247bd95b2 0xfae1f586fc8f83 0x3d237ec55914b9) (w 0x211a07ac3850116 0x1c0402443858442 0x1f260aa80488f8f 0x1f2e0e98a7d06dd)))) (q (q (q (w 0x1f360ba8169095d 0xca23e7c1b11569 0xa161e58365050a 0x73453387cf0535) (w 0x81406f47cf82aa 0x1a9a3e9ca6715de 0xe0428347df8af2 0x18c42b185db03f2)) (q (w 0x594271851d0c5e 0x103c18e8009034e 0xd9c2d58a790392 0xed431d83c70c3e) (w 0x69e23d84d5069e 0x16c20fcca3d0f65 0x71a1a7c425084e 0x15d409e8ad302c6))) (q (q (w 0x4f62c785770b1a 0x89a0b1c083157d 0x10d420e4227892e 0xed628a87b28703) (w 0xa7c54881b115e9 0x103e3f585c913ce 0x1ed224bc4450f69 0x1e6c4f381cd01be)) (q (w 0xd940ef8b1c89c7 0x1e6439f8b03081a 0x576082815d0dee 0x4140ae88430079) (w 0xa8c15081f50ea6 0x1c6412486df053e 0x5a453186790276 0x103c27188dd02b6))))))) (q (q (q (q (q (q (w 0xd540218490807b 0x6841c481850dbe 0xccc5498507099e 0x53c31b87af08f6) (w 0x1eec15b86e90d7a 0xe341e3863d0c5a 0xa043cd873f0eea 0xa7c24287530376)) (q (w 0x1ecc0fa8ad90c72 0x57601e87a7081e 0x1e14089857f0eb1 0x1ba41c086bd029e) (w 0xa7c151879b13d2 0x18f4283837b0f76 0x190c3d7847b071a 0x7d456c863902ba))) (q (q (w 0xf424287b30f4e 0x292c548403d8542 0x44e0ca89e70a16 0xa7c54880231109) (w 0x44e089819513ce 0x65408984970079 0x1ed42af86b68227 0x12c33c414f8ea6)) (q (w 0x19b20a7c051029e 0xd84087415d8aba 0x77e2af8464821f 0x11c3c542498cda) (w 0x19821c4c75506ab 0x19fa248c6650206 0x4562488115020a 0x2aea07ac0bb01e9)))) (q (q (q (w 0x240a248c9510a4e 0x261c5a844978096 0x2b0440444e38686 0x147642d87b28a2b) (w 0x1eca1cac3950f65 0x81c3d94205840a 0x148629087b2840f 0x1eca292c5250f65)) (q (w 0x143c3d945118a22 0x144e28987b28a1f 0x11fa240c4810f65 0x14343d9447f89fe) (w 0xe6e27f839a8a1b 0x1eca1c8c3910f65 0x8243d943938726 0x149e27f85e48413))) (q (q (w 0x12122bfc8c50f65 0x24d43d9448589fe 0x172648287b28b1f 0x1eca2edc8db0f65) (w 0x13fc4a545e592a2 0x148e29187b28c5f 0x1eca318c94f0f65 0xec43d946378fb6)) (q (w 0x190e4a987b28763 0x260a330c4ff12f9 0x27243d946b789fe 0x1d664e287b28e7f) (w 0x281a30dc61b0f65 0x13fc4c5478b89fe 0x1f6e48687b28f37 0x1eca31cc4ff0c71))))) (q (q (q (q (w 0x270c3d947e19056 0x1f9652987b28fc7 0x1eca3f3caa70f65 0x23f43d9464d8c9a) (w 0x1fb640787b28fd3 0x1eca3f7c9850f65 0x11743d947f1944a 0x1fd655e87b288bb)) (q (w 0x1eca229c4530f65 0x14e43d947f99416 0x201649287b28a73 0x1eca404c9590f65) (w 0x27643d9480d9602 0x206658687b2901f 0x1ff240ecb4d0f65 0x2aec3d947fd89fe))) (q (q (w 0xeb627f83ac9043 0x1eca0e5c1cb0f65 0x13fc1364825919e 0x87627f821c84db) (w 0x1eca009c0130f65 0x25fc3d947ff8ffe 0xafe15f87b29057 0x1eca05bc0b70f65)) (q (w 0x28fc3d9482d91ba 0x196e27f865a9067 0x1eca37dc6fb0f65 0x5ac3d9427784ee) (w 0x20d627f896a82d7 0xe62099c4ff0265 0x1cf43d9439989fe 0x16162c287b28e7b)))) (q (q (q (w 0x1eca148c4ff0521 0x14a43d947378e6e 0x1e563ca87b28a53 0x1eca26dc4db0f65) (w 0x13fc2804327864e 0x1dee3bd87b28a03 0x1eca057c4ff015d 0x28ec3d944ff8fa6)) (q (w 0x124624887b28fa7 0x4e23d9c8150e55 0x2c6a41cc1e903ca 0x11ec268483b804a) (w 0xf943ba44d1878e 0x18fc28f483d8ece 0x210e0fd8328907f 0x2702422c3111379))) (q (q (w 0x158c1a744938926 0x22c04782f50632 0x28c02e484d8926 0x50e1a981428147) (w 0x9f215ec1b10579 0xdc327427d8452 0x144a327c01113c6 0xcec3ff485183ea)) (q (w 0x214e56c83c48fff 0x2aa242dcae91311 0x223427e433b8676 0x1f2e027836d0f96) (w 0x147a430c0390821 0x15cc31f86270472 0x8e612d825f0b2a 0x62e096818b0ca5)))))) (q (q (q (q (q (w 0x14ca12fc5910c1d 0xd5228fc2630fae 0x902299c0fd016a 0x21d2307c24315e2) (w 0x145c42843218642 0xfd61c183f48a2f 0xb72165c07d0595 0x184c1e242dd84c6)) (q (w 0x18fe21b8a6e8c27 0x1d0a329c43708ed 0x4c43cf474395b2 0x1e4c2ab8137026a) (w 0x4d602681188263 0x9ea09bc5f90421 0x3722fccad91352 0x13923c9c01d004e))) (q (q (w 0x2b6430944e58236 0x1f457c837b0faf 0x214640083d305f6 0x1442437ca8f0f75) (w 0x1e4c33645418a82 0x74315479381ee 0x4c402685ad0672 0xce62ad859c803b)) (q (w 0x4a1d4c1dd0751 0x2d4c070462b8736 0x21bc29b40318062 0xbe609882f890eb) (w 0x21223eec1310fb9 0x4c446648498262 0x179609885e490ef 0x261a09cc1310271)))) (q (q (q (w 0x4c439f487b8262 0x21fe09889448e7f 0x27ea441c131115d 0x4c455048858262) (w 0x1936098864c910f 0x1fe2445c1311191 0x4c44cc47f98262 0x1ba609886e8911b)) (q (w 0xafa19bc131066d 0x4c446a42bf8262 0x224e0988a9a9123 0x128244ec13113c5) (w 0x4c408e44a18262 0xe1e0988386823b 0xcaa101c1310405 0x4c426f432b8262))) (q (q (w 0x37e09880de89bf 0x2ba193c131064d 0x4c424840af8262 0x72e09881ca8923) (w 0x138a27fc13109fd 0x4c428a44e38262 0x20e609888388a2b 0x209a327c1310c9d)) (q (w 0x21c3e041318262 0xb5425a829c810f 0x164449d42d58546 0x1f062ad86de896b) (w 0x1d02413c23d0bd9 0xee439e47418aae 0x18c430487e705f2 0x1d0439d46318902))))) (q (q (q (q (w 0x1cf62fe88528e77 0xa323a0c4811469 0x2b641b3428d8552 0x201c2ac82fc8fcf) (w 0xbc42f248078902 0x13a4276855d0e7e 0x120428783b5044e 0x14740fc863702de)) (q (w 0x1574274873e844f 0xbc41c884db0272 0x7e431b816f0902 0x1502276c807044e) (w 0x119c1ec84c1049a 0x89c276839705f2 0x120428e8a21064e 0x89e403863703f2))) (q (q (w 0x119c26482ef0fb5 0x81440288090762 0x89c0148643035e 0x7e431b816f0902) (w 0x15742f2416f900e 0xbe418783970ab2 0x7e60b784811442 0x4b426483450fc9)) (q (w 0xe442af822789ea 0xbc4510880f0a3a 0xe5e2ae848103f2 0x1324126885b08b9) (w 0x89c09683d71512 0x203c28e855f09ea 0xec41788a21064e 0xe5c2ae848103f2)))) (q (q (q (w 0xa432141f98ab2 0x157c3ed422783f2 0x135c2ac82f3049b 0x26221cbc1f9044e) (w 0x119e240812f040a 0x20cc2338a75035d 0x4bc1e644678902 0x119c19184c902f2)) (q (w 0x4bc53d41798902 0x6640bc87e31032 0x179418983d305fa 0x120417c84e70aba) (w 0x89c26b855902de 0x9320b7c39703f2 0x89c26b855905de 0x1204495417983f2))) (q (q (w 0x5be0bc816f03f3 0x14dc29a851b08ad 0x89e1c782f882f3 0x142c52589e70271) (w 0xebc4454195832a 0x89c445424d889a 0x1c60388210844f 0x172c123868315a5)) (q (w 0xbf639d85930b7e 0x692191c4c31065 0x109448e436386c6 0x2be21cbc73b084e) (w 0xebe17d83110bd6 0x28521e6c1030dc1 0x1dc2226c2f9064e 0x190a260c2f50852)))))))) (q (q (q (q (q (q (q (w 0x148c22684eb067e 0x15f423344c38902 0x4bc0ab420b8416 0xd5c0cb820b0fc6) (w 0xe4422682ef1442 0xf5a0abc48108ba 0x82e193844d0722 0x139c1ab8b6102ad)) (q (w 0x1ca20abc20b0902 0x4e42338b6902f6 0x1204452816f0fc6 0x724409840482f7) (w 0x1b2c41d8751008e 0x144409d89690466 0x5ec09782051512 0x2b6427381570386))) (q (q (w 0x24ac00d8585126e 0x65c0c881990c86 0x5f417980250052 0x5bc240820b1442) (w 0x248c40281388053 0x5b439441578902 0x5bc09c832302d2 0x1c820b4c481114a)) (q (w 0x1db4399828f028e 0x70c52f815d0e6a 0x5a42908511027e 0x139c0ab845d06f6) (w 0x161426c893715b2 0x65c0c8819910be 0x2284452801b067e 0x12041058a2102fa)))) (q (q (q (w 0x1fd4261802902de 0x6e240820b1442 0xa6164872706c9 0x11639d80450ac5) (w 0x1caa09fc73b1605 0x51e0be82830536 0x8544ef80450392 0x90416381f500d6)) (q (w 0x3543da8727048a 0x1d443c886f30e2e 0xf1c2bb838d0aea 0x51a022c0290546) (w 0x158a0a3c1f50546 0x1e8c0a382cf000a 0x354393824500d6 0x15d414c821513be))) (q (q (w 0xb1c3c88029071a 0x1bcc3da87170376 0x211457c41478e76 0xf142bc87171036) (w 0x2c0c10a856a82af 0x55c0e082450482 0x15d40ec88bd03b6 0x1e441c68029058e)) (q (w 0x1c9c3da87170de6 0xbf2014c73b028e 0xd9c2f680410382 0x55e04882c904f6) (w 0x57610a821f0c41 0xf8c05d80090bd1 0x124c13d83cb0c26 0x20820b4c73b0706))))) (q (q (q (q (w 0x5da0bdc4910a4a 0xfa41f082e5159e 0x1bba0bbc73b0706 0x49e0908127167a) (w 0xd3a0c8cad90a85 0xbd41ba820b9606 0x652119cad90e76 0x206c2e580390162)) (q (w 0x90c42080cc8507 0x424256424395b2 0x283c4ab428f95b2 0x424119827a8533) (w 0x1e4437986db0e66 0x2b641af871707ba 0xb2649b87810ee2 0x664407848115e5))) (q (q (w 0xc8e2ac878085cb 0xd5e56c87b306c9 0xf2c1ab823b0811 0xd5e56c87b30e56) (w 0x1194084863f0f01 0x184449b43658db6 0x2b641a480450b9a 0x1eac296882286cf)) (q (w 0x1e021e2cad9126e 0x11ec3d543cb8aba 0xf8e2ac87b687c3 0xbd21a4cad90691) (w 0x51404342f595b2 0x193c030440595b2 0xd6a08ec11d00c6 0x7ec121435b95b2)))) (q (q (q (w 0xe5a226c72b0776 0x183429a80f3042e 0x16342c483190c8e 0x11962e5890111fe) (w 0x1c5c3c887270212 0x82a233c10b0f6a 0x2b640e3420b8e76 0x71656c81c4838f)) (q (w 0xb820e4cad90391 0x2b6416f42e195b2 0x33656c80cc85bf 0x3c206bcad901ad) (w 0x2b6412240f195b2 0x90656c8240848b 0x9ea123cad9048d 0x1cec44a427b95b2))) (q (q (w 0xca656c83288923 0xf1a1c6cad90719 0x1cec00143c795b2 0xdf639d837c8007) (w 0x10ba256c73b0add 0x1cec2ef442f8e76 0x135e39d85b08987 0x165a26cc73b0bc5)) (q (w 0x1cec2b144ed8e76 0x144639d85668a1f 0x197228dcad91281 0x1cec4f0452195b2) (w 0x14b639d89dc8a4b 0x219a0c2c73b0309 0x2b64160454195b2 0x150e56c8a988583)))))) (q (q (q (q (q (w 0x1862206cad90819 0x1cec58445638e76 0x104e56c84128acf 0x2fa037c73b00dd) (w 0x2b6430340bf8e76 0x114656c84508adf 0x1e2238cad908e1 0x1cec10c407995b2)) (q (w 0x80656c82008433 0x19da0f0cad903c1 0x2b64284457d95b2 0xf7e39d83de8a13) (w 0x184226acad909a9 0x2b64347458595b2 0x128e56c84a28b1b 0x1b722cbc73b1345))) (q (q (w 0x2b6435545b195b2 0x178e56c876a8bbf 0x33a2f2cad90e25 0x2b6437a40cf8e76) (w 0xb1639d82c48bd3 0x12aa2f6cad90ec5 0x6e2255cad90e76 0x2b643dc41b995b2)) (q (w 0xe2656c83888c0f 0x69e39d8ad9034d 0xd3a1aacad906a9 0x2b64142434f8e76) (w 0x3d656c80f4850b 0x147a09ecad90279 0x2b6416e451f95b2 0x184656c884285bb)))) (q (q (q (w 0x1342249cad90925 0x2b6444b44d195b2 0xb6e56c82da8c27 0x2132307cad90c1d) (w 0x14ca30cc73b15b2 0x2b64043453395b2 0x188656c8826810f 0xbf212fcad904bd)) (q (w 0x2b6426042fd95b2 0x11656c80448983 0xa20a3cad9028d 0x2b640ae402995b2) (w 0x5a656c816882bb 0x3543f385bf0489 0x20b231bc717126e 0x1f43d646438182))) (q (q (w 0x193e06387f88c8f 0x24dc4f388391049 0x19d41ea82fb0bbe 0xd9404a83770fba) (w 0xd0c41687510db6 0x23a403e87f5065a 0x1e04063864f0842 0x170c4ea4365872a)) (q (w 0x1fd401189370936 0x1d6417d87510bbe 0xcb4098889107aa 0x3f4210841d0702) (w 0xe541b2863f0d72 0x170c05887bc8b87 0xd9431f86b901fa 0x193c36d807d072a))))) (q (q (q (q (w 0x170e08186da86cb 0x1e022efc89d0491 0x1b240a3464f95ca 0x200c37d82ed126e) (w 0x24da32ec64f06be 0x1edc24e87bf0e66 0x214c07385f11022 0x1dc418a801b0f56)) (q (w 0x1d4417d878106ca 0xf8c1ec837b0cba 0x2044073467787ae 0x24dc15187ab0c6a) (w 0x1142ea82dd06ce 0x1fc3f387170e4e 0x1b243a887710f6a 0x193c3c08677061e))) (q (q (w 0xf641eb837b0cba 0xb22073c36507c6 0x1edc06087bf02d6 0x1e041b284c10d72) (w 0x39c1ee83e30c9e 0xa449b40e78ea2 0xb2642f80510db6 0x51c1b3c2ed126d)) (q (w 0x39c1af86fb0592 0x39e1f1864f0d92 0xb261af86fb05d9 0xf541da82fb1675) (w 0x1a64123840103ea 0x98439385750c3a 0x24dc31b80d5071a 0x214403e87a30592)))) (q (q (q (w 0xd7c37d871701ce 0x145c19442c99006 0x1f41ee83cf06b6 0x3dc23b864e85db) (w 0xd961b282c90026 0xd9406687d50f49 0x214c194857903ea 0x1f43da872705da)) (q (w 0x1b2436d871701ce 0x1ccc081827a85db 0x24c49b86990db6 0x1f416482ed04e6) (w 0x18ac52240e781ce 0xbb60cc87948593 0x19ba1b2c01f0ac9 0x77407787bb07ca))) (q (q (w 0x2be41c6840d0bf6 0x22441248735126e 0x22142ad830d09be 0x15fc20f835f0df6) (w 0xdac17d89af06f6 0xdb402884210726 0x64429743cf8686 0x1ac435184aa8983)) (q (w 0x1b9425545178cc6 0x13042fdc6690e4a 0xea435044c18a2e 0x92426086650d8e) (w 0xa1c0e243a9926e 0x12433c428785be 0x13060ee855b0cde 0x17542d5828701e1))))))) (q (q (q (q (q (q (w 0x145e35387e70af2 0x1bec37084c10bf6 0x110409a893706be 0x1441e783a9086e) (w 0x1bec4d7836d0072 0xf3e1a1841f06be 0x46408b81351689 0x3dc12484df086e)) (q (w 0x17c0d5819a8983 0xb4192802b0bb2 0xd0c02689b10b5a 0x1f9c3b086da80bf) (w 0x159401c8051126e 0xf3c1af86fb00be 0xe402883a880bf 0x1594026835f0df6))) (q (q (w 0x24bc2d3405f80be 0x24dc01c804d117e 0x1cd41ac87c506da 0x193426f82f910da) (w 0x15fc1af86fb00be 0x10841c984c1079e 0x17e1b28343083e 0x1b1a0cdc1050d8d)) (q (w 0x1b9439289370956 0x276c4d786690336 0x227c1cc419b8686 0xe400f86130276) (w 0x16ac49b805f0aca 0x1ec41a189db0fce 0x8740cd805f08fe 0xe620cdc05f133e)))) (q (q (q (w 0x7742b841ab8fd6 0x1e2a1acc9370cca 0xd643b980d700fa 0x214c3f385790b56) (w 0x26bc02f803900a2 0x22021acc5650336 0x88c20b812d098e 0x84113829f0542)) (q (w 0x22c41b6885110f6 0x31c49c855b083e 0xd0c0cd8359043a 0x267c0d5419b80be) (w 0xd0c0cd892b090a 0x112c33a419b80be 0x22f436d872b0d72 0xe40268051126e))) (q (q (w 0x138a0d5c5650336 0x1e2a111c3431162 0xe6402f822310a2 0x88e061805f0686) (w 0x30c02f83430731 0x2bec11187fb0356 0x17920d5c3430356 0x8409a829f0546)) (q (w 0x66c1b68515009a 0x31c1a1805f043a 0x66e1a189db0356 0xe6411a833706d5) (w 0x1fac0cd805f0686 0x66e09a856480bf 0x3e607b833101f1 0xc9407c86530335))))) (q (q (q (q (w 0x13418b8a1f05e2 0x159402f809901ee 0x1e5c44840f9932e 0x137a0cdc343083e) (w 0x3e40cd80fb133a 0x3e62b2804d0686 0x3ec20f89b510f5 0xd0c07c8565009a)) (q (w 0x1a0207cc0f90a2a 0x1b6c45e83250662 0x157423984751002 0x24dc02f80990abe) (w 0x3e4026803915f6 0x213c2188891086e 0x213c44888b10aca 0x15e42d840fb8686))) (q (q (w 0xc2c26f883510a6 0xe402f8997066e 0x15fc07c85650042 0xd0c210838f0686) (w 0xbd44ba884a8337 0xdac17d82e30e1e 0x3ec07c85650072 0xdec0cd805f15f2)) (q (w 0xd0c210841f0846 0xf943e086da80bf 0x3e402f86d105ea 0x108c0cd8af901f6) (w 0x17e1b28343083e 0xdd410f81a308ad 0xd6c2288ad70d26 0x98c37c80f98212)))) (q (q (q (w 0xe5420e40fb8e36 0x133c0d081848337 0xf1a0c2c3331526 0xd520d0ca790c3e) (w 0x1bec323816b0162 0x8643f341ab8e62 0x1e7c2ae87f08433 0x20ac0cc82b3055e)) (q (w 0x6b4415421d8c86 0x87413882750f3e 0x92434f87870c86 0x24da0d6c1030212) (w 0xa8c3d241ab8356 0x87639882591056 0xed20d5c2810355 0x22ac241854b089e))) (q (q (w 0x21742e682df03ae 0x7c2c585890eee 0x20b405880cd0936 0x299c03e81930546) (w 0x6ac10482511056 0x1b8437d8281043a 0x6ac0d686e08357 0x6b607b840c8357)) (q (w 0x13e0aa804f0891 0xa942b5813f0db5 0x87637987910e56 0x87e204823b0f79) (w 0x6ba111c48108b9 0x69c26841af953e 0xbfc1f38540834f 0x8d604c80ac844f)))))) (q (q (q (q (q (w 0x214a11dc37307bd 0xfaa127c2ff049e 0x1c5a138c6990d66 0xe1438042e38bae) (w 0x22dc41782dc862f 0x1e741ba820a8663 0x161c067420b8df2 0x27b417a8ad7081a)) (q (w 0xcde5778936819f 0x135a1a1c49d0ee1 0xd6609f823307da 0xa94153815f03c5) (w 0xd9616e82c71052 0x88611682210a25 0xbe2116c5110bcd 0xcf4446436b861e))) (q (q (w 0xe4e43d87fe870b 0x1dfc3918aaf0fcd 0xea6479877c8733 0x74c0ea8171070d) (w 0x15e02b878683a7 0xe1e33680c3142e 0xaf21e7c4cd05f1 0xb427280e100ea)) (q (w 0xcf459983ce87cf 0x45c07b802d0046 0xe1c06181190cda 0x3dc4bd43878cda) (w 0x23c21e7c387086e 0xb406e822f0766 0x10dc06183cf022a 0xe1e124838701ee)))) (q (q (q (w 0x1f9c2d58b2f038d 0x1840b980168767 0xae409c401780ba 0xe441ea42b98576) (w 0x11dc0c0889c8577 0x46401f83fb0723 0x177a1e7c0f7022a 0x102607b84770302)) (q (w 0x1e0420bc55700ad 0x86c02b44318212 0x86e20484310da2 0xffc1fb802f05f1) (w 0xe4210dc21b079e 0x45c086802f10ee 0x86e07b83cf0436 0x5c00f822f01b9))) (q (q (w 0x15641e64017806e 0x6da117c117157e 0x24fc47184a70046 0x12c49b41b788ee) (w 0xb403281d70be6 0x16ac0db89090072 0xeb4049878f0fce 0xbbc22a862f064a)) (q (w 0x157c2ac84a100a6 0xe1c07b83fb08ee 0x14e242822f0436 0x14c32741b780ae) (w 0x1582029c1b70aae 0xcfc1ae84eb09ce 0x1bfc0eb82da836f 0xa8c058804905a2))))) (q (q (q (q (w 0x180c32b82250da2 0x1f740db842d0666 0x344429860501ee 0xf9a0dbc119005a) (w 0x5c400f8139006a 0x2b4032805d014e 0x6dc1ec8315064a 0x4c07b855106f6)) (q (w 0x10541c3842b0742 0x92410d822f005a 0x24da01ac11900a6 0x75c41c80390822) (w 0x1d404d806500ba 0xd842a440a7805a 0x10ac1bd82250dc2 0x24520dbc8530c0a))) (q (q (w 0x4415c81b7013e 0x2c400f805d001e 0x50c05380dd01ca 0xb401a807d0126) (w 0x3dc08c84150752 0x14c1c380130492 0x4c4bd821b045e 0x3dc10d822f00a6)) (q (w 0x7c0304035870e 0xb400c84e5057a 0x24c053814280a7 0x7c1f3409f81ee) (w 0x29e016806500ba 0xc5406e809f07b1 0x10041d48135003e 0x15540538011005a)))) (q (q (q (w 0x157408c81170cda 0x14a04fc0f7006a 0x56c04d81d503e2 0x9418a895507b2) (w 0x27c03083e70fd6 0xe1c053800f0022 0x15542ad81170802 0x157408c866d005a)) (q (w 0x131204fc0f7006a 0x93400783b9013a 0x19c0178b2b05f2 0x19b41c3809f08d2) (w 0x157408b84010232 0xd42aa855b01ee 0x4c05781de805f 0x200c1c380f708ee))) (q (q (w 0x1a6c49b4035805e 0x27e43f805680cf 0xe1c40180130cc2 0x56e01a866d005e) (w 0x6411482b900a5 0xf5c1cd80770152 0xe1c07b8093131a 0x56c01a81190cda)) (q (w 0x2c4151844680a7 0x3820dbc0dd0032 0x8c00f835d0a8e 0xf5c04d805d014e) (w 0x3dc03b839b05f2 0xd408c866d005a 0xbc1c3866102b6 0x3dc0298143036e))))))))) (q (q (q (q (q (q (q (q (w 0x19b401683a1070e 0x14e0ad80350232 0x24da0dbc3bd0575 0x2dac26981df83da) (w 0x6dc17c835d09c2 0xccc11882290152 0x6c421682b90272 0x184407800f0022)) (q (w 0x7c01282a300ba 0x3743c980190162 0xe1c21583a101ee 0xb40178803082a) (w 0x56c01a81190cda 0x7bc1e2401980a6 0x8c01082b9101e 0x29c0eb88390072))) (q (q (w 0x3dc04d806500ba 0x464016802f0742 0x6403a805302b6 0x2b2029c0350cda) (w 0x26e007806502e2 0x4e415e81b50aa5 0xc3c17c809b0572 0xbc07b805307b2)) (q (w 0x1d40ad8119005a 0xd4336801900ee 0xbe40d98b30805f 0x18400780110272) (w 0xbc365801f00ba 0x56c00c807500ee 0xd43368119005a 0x7c051401981ee)))) (q (q (q (w 0x19b407b86cb01ca 0xb41ff809f0232 0x641fd81190cda 0x14e04f866c805f) (w 0x138427588b90859 0x14c1ae82d107ce 0xe8407b86290b8a 0x24dc08c866d005a)) (q (w 0x8c025801f082a 0xbe41c3842b026a 0xfec08c83f707fe 0xae402b404b8032) (w 0xbc025805d001e 0xfec3368119005a 0x5a00cc0f70032 0x21dc1f983f91126))) (q (q (w 0x45c0868115006a 0x242200bc0f70032 0x15fc43d80110046 0x45c07b80c50336) (w 0x6600b81190cda 0x26c4016801301c1 0xbe00b80f70182 0xe41d481450765)) (q (w 0x125c015880f126e 0x464336802d01ee 0xabc09c800f0a7e 0x45c07b802f0566) (w 0x66408c802d0032 0x19b406085c90286 0xc3c1d4402f802e 0x1f7417c84110656))))) (q (q (q (q (w 0x1941ae81d702ea 0x24dc321814301ee 0x1ab403b8039092e 0xacc1578139001e) (w 0xac09a80130d96 0x19b401680c10032 0x13c408c8117002e 0x1b2c15b82b3005e)) (q (w 0x6401581350026 0x5c08c802d0182 0x7bc032402f8cda 0xabc09c800f005e) (w 0x4d400986cb0566 0x6408b80f70056 0x19b401680170182 0xabc06d402f8232))) (q (q (w 0x2cb409c403580ea 0xb401a818d0042 0x45c33680c10232 0xbe2025c0f7002e) (w 0x4c03b801d0616 0xacc07080db0062 0xbc0118b2d0272 0x30401680350096)) (q (w 0x45c00b80f70032 0x106200cc1190cda 0x7633680170566 0x1f7432781ef1451) (w 0x7409c800f01ee 0xbe3368119022e 0x19b406088350031 0x24c4c64019802e)))) (q (q (q (w 0x46400e81390032 0xd401780f7022e 0x5c08b866d0182 0x4e4007875701ee) (w 0x5c07b80c1006a 0x7408c866d022e 0x3e3368119005a 0x10dc22181810591)) (q (w 0x20d200cc477113a 0x60402e80130042 0x24c23b889d0022 0xb400c863f07ae) (w 0xfec00b80f70182 0x34c49b4019801e 0x1bfa00ec17d0326 0xa82010c667020a))) (q (q (w 0xca42d581f5003a 0x24c0a180210fce 0x4c05783ad00fa 0x4541fd865308ee) (w 0x15742af821b01ee 0x4e00b80c1001e 0x4c00c85c3157d 0x3e124800f0abe)) (q (w 0x4e17b837306b1 0xb0200bc0bb0f79 0x24da003c0070012 0x31c374401983ce) (w 0xbe5258936803b 0x24da018c50b126d 0x1e449b40358506 0x9ec2fe83628097)))))) (q (q (q (q (q (w 0x65449b405390a6 0x27b430c85ce80bb 0x241a8807080cb 0x9ec17a85fd0632) (w 0x1d9c42984a30f7a 0x2624986eb0ed2 0xd3a038c585126d 0x118418c83f50b36)) (q (w 0x1d642982f50bfa 0x52c03bc37d0b45 0x26e3ec876680f3 0x2ac4123826500f1) (w 0x1e63f385bf03f6 0x19204fc26d10ad 0x12b2051c3e50df2 0x104c1ef808b011e))) (q (q (w 0x62a045c07502d2 0x26cc39840a783ce 0x722054c7770e36 0x22a056c1230242) (w 0x18ec38f870f0866 0x26a057c3830c52 0x2bc04885cb02d2 0x15e431d85010e3e)) (q (w 0x2be41c188530c52 0x2be2e5865e8137 0x119205dc1d30e01 0x47c05240d384c6) (w 0x36e04887bc814b 0x206a06ec09113a1 0x74449b40e18b06 0x43616c8ad281cb)))) (q (q (q (w 0x2ea08fc5310f31 0x1e9205dc155062e 0xe405d41218e6a 0x15e43de80f100fa) (w 0x2f4324413590a6 0xd920a5c75d026a 0x82c38d415b83f6 0x15e407887bd021e)) (q (w 0x155c5aa878710a6 0x43e0a5862910ba 0x5320a5c00d0a85 0x12e428c82a50a3e) (w 0x189c26c89df0b42 0x2c256850f0a22 0x34055417183b6 0x11f42ee837d066a))) (q (q (w 0x1f820bac1c90512 0xc4c240801b0496 0x55427f84b112ce 0x11c4fe41818902) (w 0x214c2bc810f126e 0x157c3ae84170aae 0x62e0f68aee821f 0x217c57c86510ba1)) (q (w 0x18a42f4885d0072 0xe2449b4195817a 0x43c06481b3826a 0x6de4018af88193) (w 0x1c9439787230146 0x157c2ab80c9032a 0x200c2af809a8147 0x12642ab80a30eaa))))) (q (q (q (q (w 0xa9c279409b821e 0x143c1be81e10402 0x3262af87868147 0x6560ff85630b65) (w 0x1ac0ca41d1842a 0x1d520cac2f7042a 0x6ba087c557021e 0x12041a284db103a)) (q (w 0x6be24089071006 0xb820f0c803021d 0x79e0aa85d5149e 0xe5c27681290c45) (w 0x3cc212842706f2 0x21bc3c385350a6e 0x192c2af879d0f76 0x9640f3867b0c2a))) (q (q (w 0x13e24c804f09fe 0x60a094c4870599 0x1be42c0860703a2 0xe41b6832d017a) (w 0x1ec424c82370252 0x19240f0804f126e 0x26c2ab810f035e 0x1e1c069871a809f)) (q (w 0x2f43dd879d10de 0x13c57c85570abe 0x13e04d81e10c92 0x1d7204dc31110c5) (w 0x157c20a404f809e 0x155c2af805681a7 0x211a027c04f021f 0x65c43441af80fa)))) (q (q (q (w 0x78605e813483a3 0x2f40f08355126d 0x4d449b41e18ea2 0x7843b841e786aa) (w 0x15aa0f0c04f0e56 0xfbc11941ed827e 0x1c9c22680138026 0x1ed438b86f30f22)) (q (w 0x7843958751009e 0x1dc40278781009e 0x13c39541e1809e 0x7c62ac875483df) (w 0x78602783e303c1 0xe442f808b15f1 0x2f41af84990bd2 0x13c3c086f30f22))) (q (q (w 0x1dc20f0c1ef03c2 0x13c1f181e1009e 0x7fe1f1878083c3 0x784100c109009e) (w 0x82e131861083c3 0x15a2026c04d0239 0x17a417b80390122 0x1c5c00982f6842b)) (q (w 0x1cac3a8878103ce 0x1ed43b887910de6 0x13c1f1804f0776 0x11c403e80ba8437) (w 0x2be408582fb00a2 0x1461dd809b10c6 0x16040c181950251 0x7e43d58051126e))))))) (q (q (q (q (q (q (w 0x126439586f30776 0x86c0f0804f046e 0x13c3b8804f07c6 0x200c2338af880a3) (w 0x86c0f0804f0f02 0x26e0f780bd00a2 0x7bc04d821506a5 0x13c3b880510436)) (q (w 0x14608481fe809f 0x1e6a027c201009d 0xe40e8409b82aa 0x26e04d807d04f6) (w 0x17c405c817102e9 0x16ac056827b10a6 0xd540ec81db0fce 0x19c405dc37506e6))) (q (q (w 0x774337866b0cf2 0x26c49b8a230a2e 0x1264314863b148e 0x26e02784cb080e) (w 0xa1c3aa879d0175 0x2ee3f385ab0baa 0x1e1a094c0470ea9 0x6cc05dc1290176)) (q (w 0x41c0c589370aae 0x26c314863b0c92 0x132c02784070932 0x5d6163871a8137) (w 0x61c0cac37d0b49 0x11f432a860e830f 0x18ec05d41b38b46 0x1e1a05dc3550c52)))) (q (q (q (w 0x25720e8c5570a9a 0x2be435f829910f6 0x24ec146813b00fa 0x16d42e088291562) (w 0x98c0fd82e10b9a 0x57c3a18a0c83c3 0x15415382a503c6 0x7be3ce86f904c6)) (q (w 0x57c0ce837d0365 0x20a4558828b0016 0xb742e685b50b82 0x132c24c80b903de) (w 0x1e7437c826303f6 0x20dc0c382908367 0x78c0af8a0d0b6e 0xa9c1528089011a))) (q (q (w 0x7840d983310486 0x15426586f90f3a 0x2ec38d826303f6 0x155c3dd84cb080e) (w 0x13c04d81d10c92 0x1562ab87550932 0x11044ae409b8e56 0x13c0d9ca2d030f)) (q (w 0x61c40a41d180aa 0x16242e682df030f 0x5543cd807d019a 0x26c0e88355126e) (w 0xcda0e8c055009e 0x7440eb81b306aa 0xcc20e8c055009e 0x13c38b81b3030e))))) (q (q (q (q (w 0x26c02a81d10f6a 0x158204dc0550ea2 0x1caa02ac09b00aa 0x2c40f3409b8c92) (w 0x3e42b38616830f 0x19142d5811f015a 0x1f9c04781db03b2 0x14c1aa85170692)) (q (w 0x24dc0d9c3e5008e 0x26c24c81070302 0x13c2ab863115f2 0x14b411d418180aa) (w 0x9ec02987bd0086 0x7863cc86f703a3 0x3740f083e500a5 0x13c3188af90302))) (q (q (w 0xafa029c09b00aa 0x6cc57c41818a46 0x12641fe83270302 0x1d0449b804f0902) (w 0x26c02a87b50ac2 0xdec147418180a6 0xf9438b87270446 0x13c240861b15f2)) (q (w 0x15402981810f6a 0x14c3c08a0300a7 0x14c381875080a7 0x1cc2029c04f00be) (w 0x61c20f4055886a 0x14a02ac71d00aa 0x2cc0f341818abe 0x13c21b87510f42)))) (q (q (q (w 0x960128ab2830f 0x9449b83550ea1 0x1540c3841f0162 0xd1c02780530302) (w 0x6043954025809e 0x2cc03e87bc80ab 0x4c418787a107b2 0x4c60278891086e)) (q (w 0x1cd405983310e2d 0x1564027895d0f42 0x1ed402980550262 0x2fa02ac0250302) (w 0x9ec19480cb03fa 0x2442ac81210f7a 0x1b9438e87070d22 0x24410540bf880e))) (q (q (w 0x15457c80bf06a6 0x13c01281810f6a 0x98c142405580a6 0x1cac3da8353017f) (w 0x186c57c80dd0abe 0x13c02a80250902 0x96027805f00a6 0x14e05c804300f1)) (q (w 0x4243c084170049 0x2443084055804a 0x257203cc1430b22 0x3f402a87a1086e) (w 0x16ba012c04f004a 0x1cc417a8849129a 0x156211847f0e46 0x24dc3aa80470b61)))))) (q (q (q (q (q (w 0x10342bc81d715de 0x32e2ab873510a6 0x33a06eca2d03cd 0x1d1c3548a2b0ede) (w 0x1cac06e87490dce 0x1af2065c4230196 0xbd4106884b0606 0x1734306857904be)) (q (w 0x37657c83f110a6 0x2c4c05988b70e35 0x1cd43f387a50af6 0x3744a681219092) (w 0x108c012847f00aa 0x1a9202ac0cb009e 0x1c7c35e86a900a6 0x4443de827b08d6))) (q (q (w 0xf641ea807d06f6 0xe3431e88530af2 0x14c187812080a7 0x183412f80f307ba) (w 0x1cac1f880dd0b9a 0x13c24c80cb00aa 0x83439140538846 0x11c30940558e5e)) (q (w 0x184a065c7530f5e 0x32c106877f0daa 0x1f9c30685ab00aa 0x20c409d89370692) (w 0x253425e896715f2 0x2440e8405588fe 0x1e6437b87190f0a 0x32c10687868197)))) (q (q (q (w 0x1cc41a4860d0eaa 0x11fc4a6805515f2 0x110443d87b7004a 0x14e211804f00a6) (w 0x19b408484410f0d 0x1ada029c04f00a6 0x1e6a02ac2f1129a 0x2c420e80cb87a6)) (q (w 0x11fc09a84b10f92 0x2c03b814c81bb 0x2e441180ad02be 0x79c02387ad0c26) (w 0x16ac11b84990176 0x21aa03bc7550fce 0x1d1c20d832d0e72 0x37405882fb0196))) (q (q (w 0x24dc09a84b102aa 0x155c20387bb00ee 0x17c4027805308fe 0x12c205dc02510a6) (w 0x1eec03b89370626 0x11fc2ab84070176 0x15402780250c92 0x14c012847f009e)) (q (w 0x1be43ce815a80a7 0xbac03940558e36 0x5c42fa848f0912 0xdcc00580b90006) (w 0x1eb43098355015a 0xdd41bb8055008e 0x18f42ba83490b9a 0xefc3f385ab071a))))) (q (q (q (q (w 0x1eec398878702ea 0x12642ab87550f62 0x94029804f080e 0x6cc1bb80548007) (w 0xe342ba83490b9a 0x1d543dd87310f0e 0x14c0018af90aae 0x5c430940038932)) (q (w 0xdcc05c87910f56 0x1eb41ba8517015a 0x16ac24c804703ce 0x1cac3c087510fce) (w 0x11fc04f89370f6a 0x183a005c003004a 0x15ac2cf856706aa 0xa9c152808d02be))) (q (q (w 0xb1c16e8285141a 0x1e4438b872705c6 0xd242e687510de6 0x1ed4395838d0aea) (w 0xe24c80030016 0xb6409d8a5b10e9 0x24dc02383990c26 0x42423f818b0aae)) (q (w 0x1f9c2d583490c8a 0x1e457c400b801e 0x1e02029c00f0742 0x105408480530016) (w 0xe840688119085a 0x13c02f80250006 0x2e08387b48007 0x2cc154821f0c15)))) (q (q (q (w 0x1fe2029c3490b9a 0x88413f80930186 0x1561ca84ff14d2 0x1f41ee86cf0029) (w 0x10ec21f88cb057e 0xe54478842310f6 0x1fe4049867c80e7 0x1e9405880b304de)) (q (w 0x13c2ab873503ce 0x1de04d800b0006 0x1dbc09a8183126d 0x9403b874f1456) (w 0x2d1c07940778136 0x66c30680930846 0x1cc06183490ff2 0x13c03b8055126e))) (q (q (w 0x153202aca030006 0x6cc3aa40738316 0x126403989370aae 0x2c02a8af90136) (w 0xc8415f40559406 0x23c421e88490872 0x14340d74073872a 0x108c058841d0b1a)) (q (w 0x2be41f282f5026a 0x1ce0aa8a3500e6 0x23c429784230589 0x1bcc3c886b9145a) (w 0x23c203bc751008e 0x1dc03cc3950882 0x6cc3a84077872a 0x1cc49b807715f2)))))))) (q (q (q (q (q (q (q (w 0xc2b0804f0932 0x1e0402a809b0016 0x155c437405580aa 0x102c000821706b6) (w 0xb5c16c81db03b2 0x24dc36a83990c26 0x1de411b84990316 0x1e0400787e70b56)) (q (w 0xe8408c842d0212 0x2c001802500aa 0xf7422b84508003 0x114c3aa86f906ea) (w 0x2b5c0d1807d054a 0x27441318175050a 0x15604680d6804b 0x1ce24c85570049))) (q (q (w 0x1d5203bc091017d 0xf94000849901f6 0x155c049c00b15f2 0xc027864900e6) (w 0x2be2039c0010016 0x94049409f8ff2 0x1ce0398a02804b 0x1e41ab40938e56)) (q (w 0xa1403e87f90162 0x1c5a03cc9d104c6 0x24c03c8af900ee 0x40058003009e) (w 0x94395407780e6 0xc027849900ee 0x1e0403980010016 0x13c02f843100e6)))) (q (q (q (w 0x277a001c55f0003 0x3c414380ad0ace 0x1edc2ac8000804b 0x157c1f140018006) (w 0x144c09783b68007 0x24cc257837b0992 0x2b4c09d8a1d075e 0xca42fe857503ea)) (q (w 0xf740488853071a 0x1ce0eb840c809f 0xf2401c81cf126d 0x7ec05e85e9069a) (w 0x87203bc7e70af6 0xa1450682a70282 0x12438b872705ba 0x15d41f885cd0f46))) (q (q (w 0x155c3da8001071a 0x3b412740798142 0x107c1bd832d0fae 0x2cc357844110f2) (w 0x116a049c2ff0162 0x1243dd407980f2 0x2e603c87308143 0x146a05dc13f13bd)) (q (w 0x5140f1856b0ace 0xa94153814902be 0x1be40fd82dd1052 0x5d43d4871b0f3a) (w 0x2e405087550f76 0x214c2bc83490b9a 0x403c838d0aea 0x7b2050c0790f0e))))) (q (q (q (q (w 0xa4415282a70a12 0x1240ba871b05ba 0x2d543ce86f905ee 0x15d41a485cd0eee) (w 0xd043f3857b071a 0x424287bb0e62 0x28605080790f0e 0x15cc03b85f70715)) (q (w 0xa9c09d8089074a 0x24ec2838503054a 0x283425b81d70652 0x5d40fd826305ba) (w 0x187431e80490e36 0x11ec1c685d50b7e 0x1e7437c87b10fce 0x28439887a90f76))) (q (q (w 0x1e43c3800100f2 0x1da03cc55f00ef 0x1de03c87b70ab2 0x1e65aa85570775) (w 0x1aba050c36f0ea5 0x1df205cc38110f2 0x1cdc24140bd8abe 0xe540cd843b0b1e)) (q (w 0x244024871a817f 0x2fc57c886f0b1a 0x1afc06480b108da 0x26c00580b30aae) (w 0x2fe000807700f2 0x32e1ca88790d71 0x9449b87c70e4d 0xeac1ad825904d6)))) (q (q (q (w 0xdec0778319085e 0x1f4076808f083a 0x47c2c6842306a2 0x32c57c83e5041a) (w 0x18342e680b3080e 0x17f42bc83490c8a 0x2c3f385ab10a6 0x1dc03c80b10136)) (q (w 0x17c3a34025817e 0x42ac877d0126 0x2e403b839515f2 0x26c01280b10166) (w 0x9605f87b700f2 0x1e603e8091013d 0x24e3e387c903a5 0x1f24049820504ad))) (q (q (w 0x24dc2ac87810127 0xe43de807d0e5a 0x1dc429857901e2 0x27e012800b0aae) (w 0x1e443b880130e2d 0xc8c3de87510de6 0x26c0058557013e 0x1240054013804a)) (q (w 0x27e2ab83230002 0xa404480a30b2d 0xd7c37987910e2e 0x26c0058557000a) (w 0xd242e687bd0026 0x27c429857901e2 0x172c38b4013804a 0x1243c3409f95f2)))))) (q (q (q (q (q (w 0x400987b70abe 0x4417c40b38016 0x46c0308063006e 0x28c34f867b0ef6) (w 0x20c0eb8af90d7e 0x5d405480530112 0x15e403e80b30e36 0x1ef401c80050b9a)) (q (w 0x1ddc2f4834910a6 0x2c009879d0df2 0x1604d802500ee 0x1fe446580271105) (w 0x155c345400b872a 0x4e04980c88023 0x24dc023805f0ea9 0x3c401c87bb0026))) (q (q (w 0x1ef42bc807d0f6e 0x1dc000801110a6 0x27a008c005004a 0x1dc00285570016) (w 0x1ef4429857900fa 0x1f72005c0250022 0x114c46584830726 0x2be434f83950c36)) (q (w 0x14c04880830d7e 0x1f400587310e36 0x1dc00080110f7a 0x269a000c005004a) (w 0x230417c40058072 0x23c0bb400b8fba 0x15e429080f50c02 0x4642986050bfa)))) (q (q (q (w 0x10c2be83e9065d 0x2be4112824f01d6 0x118c1998351001e 0xc21880008027) (w 0x8441ee86528003 0x9602180548007 0xe12013c0910e2d 0x209449b40378186)) (q (w 0x2ac424898080a7 0xdaa02ac2fb061e 0x1861eb83d9071e 0x6da031c3af0bf1) (w 0x26b422840778122 0x1dc13d40938276 0x1863ee806080ef 0xc1204dc3a305e9))) (q (q (w 0x2440468089045a 0x7f40fb8490813f 0x15d413d82470082 0x84c03740a3871a) (w 0x5140208247048a 0x6741be878880df 0x23407682cf0822 0x83c00540a98112)) (q (w 0x2e17c830b0fba 0x16fc066806f01ad 0x101434c406f8b26 0x2e60cb89368167) (w 0x24da05fc1cd126d 0x75449b40c383d6 0x3360c989368197 0x24da068c155126d))))) (q (q (q (q (w 0x7a449b40dd82a2 0x3be0f2893681d7 0x24da079c87d126d 0x216449b40f5916a) (w 0x4464f7893681f7 0x27fa08dc639126d 0x27dc49b411f8376 0x4c651989368243)) (q (w 0x24da09aca2f126d 0x202c49b41419486 0x5460dd89168293 0x24da0aacab5126d) (w 0x275449b415b946a 0x38e071893682bf 0x242a07fc0ff126d 0x6ec0ac41718376))) (q (q (w 0x5d6252893682b3 0x24da0bbca87126d 0x9cc49b418193ae 0x61e55289368307) (w 0x24da0c5c445126d 0xa5449b41938936 0x66e5338936832f 0x24da0d1c203126d)) (q (w 0x1fcc49b41af8e96 0x37e06f89368367 0x24da0dbc529126d 0x1f3c49b41138226) (w 0xf601e8936839b 0x24da0a7c14f126d 0x103c49b41cb8396 0x7463df8936839f)))) (q (q (q (w 0x24da0e9c7c9126d 0x1f2c49b40a7814e 0x6ee0dd863683ab 0x24a0f0c00f15f1) (w 0x436d409385f6 0x600086e10aae 0x1e8c05985bd04e1 0x78e151840c8167)) (q (w 0x32a005c77b0015 0x155400041e58276 0x123c244850283cf 0x156c0f387b683d3) (w 0x79412340018002 0x79e17d87d683cb 0x20fa0f5c3e10f45 0x7be248859503fa))) (q (q (w 0x12ea049c09307d5 0x24c04341f992be 0x17f43f385bf04ce 0x3b40b4408790a6) (w 0x5c402d408b8116 0xe41d9405b82b2 0x3dc09d815900b6 0x24e140800080b7)) (q (w 0x20acc3670001 0x33400041719436 0x19b4393804a819b 0xd242e680cd13d2) (w 0x20fdc5610002 0x81c000411b8236 0x80e15880008403 0x20c7c18f0001))))))) (q (q (q (q (q (w 0x31c00041998332 0x3160628000818f 0x2102c2970001 0xa6c00040c18182) (w 0x82e14f8000840f 0x2106c29d0001 0xa84000420f856e 0x62604981888423)) (q (w 0x2104c2090001 0xacc000418d831a 0x3ce07980008427 0x210ac8550001) (w 0x259400042178bb6 0x8764b880008437 0x207dc0fb0001 0x4c4000421f939a))) (q (q (w 0x5260a480008263 0x2017c02f0001 0x221c0004221911e 0x89655580008447) (w 0x2114c7e90001 0x1fbc000422f8fda 0x8ee3f880008467 0x2121c5390001)) (q (w 0x24c156415582aa 0x93651b80008497 0x20afc15f0001 0x20ac000425384a6) (w 0x12e025800084bf 0x2132cb610001 0x6040004267905a 0x60e0c180008303)))) (q (q (q (w 0x20c3c1870001 0x1c400040318062 0x9b637d800080e3 0x20c9c1930001) (w 0x9dc0004271856a 0x65e0cb800084e7 0x20d1c1a30001 0x20d4000416b82d6)) (q (w 0x9fe35d800084ef 0x2140c4950001 0x4cc00042838a9e 0x6be0d780008267) (w 0x2115c22b0001 0xbb400041b7836e 0x44e0898000850b 0x20e6c1cd0001))) (q (q (w 0x279c000403d807a 0x72e0e58000850f 0x20e7c1cf0001 0x29c00041d183a2) (w 0xa2631f8000814f 0x2145c33b0001 0x190c000428d85aa 0x17602e8000851f)) (q (w 0x55a148c09305f9 0xd400041578126 0xa561728000806b 0x20d5c1ab0001) (w 0x24c0c240e781ce 0x600e8000830b 0x15b200ec0930151 0x24c03740a98126))))) (q (q (q (q (w 0x24e07a813880df 0x1ac03687830a0d 0xbc049406b8112 0x1b240fd402f850e) (w 0x3d606287a080db 0x1b20fdc2630651 0x174c3d3406d8306 0x3340638276852f)) (q (w 0xa8c039819684ef 0x13f2039c2070422 0x5d4011841f0806 0x37c09a813101ca) (w 0x5c413b80730402 0x462039c06d019a 0x3fe08b866d01fe 0x5d60ef855703a9))) (q (q (w 0x1ce03680ff00e5 0xf405f81d30f0d 0x65e2ad8557019a 0x30c11181e30419) (w 0x3fc0cb81d70032 0x1b6063807300da 0x832039c2dd0e2d 0x2d406740c383ea)) (q (w 0x1c34352821f016b 0xb741cf86e30e22 0x1f9c2ea82a3041e 0x2d207fc15f019f) (w 0xa8c10786bd0852 0x1dd40af86f70f32 0x19b205ac0ff0dbe 0x2d43c040ff83a2)))) (q (q (q (w 0x2d62b080ff00da 0x1b6c38b80e70919 0x1dc4040875081ff 0x5f405c87ab0f46) (w 0x56403683c70c5a 0x2be403e83ac82bf 0x1f9c2c980af0f7a 0x1b12057c8530c0a)) (q (w 0x75c0578197858e 0x2c43da80cf0262 0x56424288a102be 0x2be3db806d016a) (w 0x2bc3f3859301fd 0x1dc2057c0b50162 0x2b9405740b58706 0x9c13d40af8f02))) (w 0x1edc2aa80ae804f 0x98c2ea8070815f 0x155c38d87bb0fce 0x1c6057855b015e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139102919254184),(1,846818997028947997464743002134),(2,15772278799),(3,517972787932028935),(4,554663028300166861996138160150),(5,7933032308978427805810),(7,1761313),(8,2454456319384417372527687511588895),(9,470970902562487953751212804056548032897050),(10,10551893420373096783894),(11,409845160357314579),(12,132503030833198),(13,1058472920454709362),(14,262474420197709230964178378775),(16,1116992772810154017),(18,10551893424771143294983),(19,8855256858343669751822),(20,74962256185607570994757663),(23,93468824289326),(24,129203958825006),(26,86446866464004036719018015),(27,120410282197149),(29,131951059394575),(30,9150620981943056924718),(31,10470162465),(34,74962256289203565623631904),(36,126456119107681),(37,1441245343005392928),(38,8301967166263631487121),(39,343045836792525602329555549342773268635679),(40,16106397727),(41,986406527706218542),(42,55500400845644456337817044060641550367),(43,16913268769),(44,65288783350142316842197135),(45,69521499521367061184241697),(46,129202952192046),(47,1794255),(48,8523382168583398432918),(49,69823103431138356519755798),(50,2332724721747608004249684594130975),(51,132502560841774),(53,916146359717950851494646571027),(54,126458871373870),(55,1072090532207275337998464704534),(56,8671005665715300974624),(57,11806997171148360744992),(58,2332729674414680884921992781348896),(59,8523328037415396040718),(60,8080367521303252688919),(63,1117024664419754081),(64,109412029908202684592807978),(66,117659959230487),(67,8522940745993075220505),(69,156546838469059099109592730127791477219343),(73,810742502336348206),(77,436897548071493664),(79,23576710133417695477227543),(80,1117001568769474638),(81,156547669236452464418905822690118446866454),(82,554652754386361290527830343824),(83,1085493966248714286),(84,282280554353289553171869614098),(85,12322780866295170981919),(86,166029410197518),(87,1080990369439989806),(89,594280739692353545167113216047),(90,1080983765054578771),(91,127243907139973097386860582),(92,15771983918),(93,247604632505777842019316785175),(94,132506587021408),(95,96768433111086),(96,1286299),(97,12617728051),(98,14698127515),(99,1794203),(100,16913408096),(101,93469629595694),(102,1400878),(104,127005875298350),(105,132504976212001),(106,1080990366620311591),(107,1288047087694561294),(108,195611453197918226425913270294),(109,391843406298734618),(110,127004935774254),(111,132503232192558),(112,26296202859673312393682958),(113,132506922999854),(114,96768432914478),(115,16107888754),(117,97318121644078),(119,97318390079534),(120,1288047087694594062),(121,13892976686),(122,14698111004),(124,299612320694526910070872358943),(125,129758144315438),(128,9298240006267967348906),(131,16644972664),(133,1117024664017354841),(134,93694961001327506592374815),(135,1974305),(136,1035927981263011886),(137,1117021910539894830),(138,10201727009),(139,15033630753),(140,15033565217),(141,100065893834798),(142,68009715026031669142495374),(143,8523413693780991590447),(144,1040428282355720238),(147,1612415116274950179),(148,1135020358949396495),(149,14905419600110310195234),(152,103365905563694),(153,1139510772894089331),(154,96768433020974),(155,36573843362474465589395478),(156,12081004712),(158,86743637538542289527496718),(159,1751930493898842135),(160,101716235460654),(161,12214255649),(163,9150666050926557913120),(164,129203757498414),(165,3357663246469174509575),(166,10847144912192706764806),(167,136349039394862),(168,8486331036855090610223),(170,1022418831782789166),(171,34457595844717575797997599),(172,126457730220078),(173,9150666051479267631150),(174,517963990765641781),(176,1612345298024603689),(177,1013393482733314071),(180,19109721485375612037220243545558081558),(181,100615649935474),(183,1058472921126355058),(184,15772467419),(186,72846414640353093813936174),(187,11812429870),(188,62476170258210127769589112657001414690),(189,9150643533480057020530),(192,129204562903086),(193,16107626542),(194,896300930824261719804348612614),(195,129205234171950),(196,163834346438699),(197,1085494515199189038),(198,1417387),(199,15772000427),(200,287),(201,14698299438),(202,164379270201350),(203,819721655856398366),(204,1925291),(205,1040432681274720302),(208,517972787999858726),(209,8892154900677513232430),(210,1540279456911376406),(211,2332742054721878693805620354924578),(212,1540278906820018198),(213,16912932978),(214,10805018672),(215,9731162142),(217,113810863341614),(219,1058446529088340014),(220,96722773211589328304013344),(221,8855473083354196598806),(225,129208119345182),(226,1360113478899417102),(227,1360113478899384334),(228,1360112928808026126),(229,139100502769710),(230,8523418179786486661166),(231,1117006518450847790),(240,704545),(241,12683968544),(242,93698023552660209299472406),(243,109407246106646),(244,203417369485362),(245,1080992568865349731),(246,247604632505755320172889235479),(247,276877832720684736982283334288412518613609320615788550),(248,15101182030),(249,131953543487632),(252,297137347420929252496962289698),(253,66524144877590),(255,1966176),(256,12148170866),(257,16980091061),(258,12013887643),(259,12617924778),(260,12282388594),(261,12617859226),(263,16980091037),(264,11946770586),(265,12684992669),(266,1540274),(267,100616455241842),(268,30224916589484681816432654),(269,15772385499),(270,15772123293),(272,12416622746),(273,100617327837352),(274,15772377298),(275,255044967754003262176997089294),(276,134155586691186),(277,12617859215),(278,179772432990214),(279,103366375325810),(281,101167352037490),(282,65289890294415920855195784),(284,503677388429974210691872597977407865323554),(285,76171477274725678100848754),(288,1396146674501828646),(289,1135031363327942770),(290,1396146674501730326),(291,1396146124410372118),(292,1277985),(293,30225396227354094496661532),(294,103915124400158),(295,463918595677175822),(297,14765744333),(303,12617965682),(306,15772434634),(307,100616723710066),(308,1080990919330308294),(310,12281856078),(312,139103456174248),(313,1121523313090568306),(317,17594266599438),(318,1116996623853338792),(319,138553498755165),(320,132506923581613),(321,100617461899414),(322,139103993389170),(323,12148097178),(324,123709756686493),(325,1058466873409642653),(326,93697433009155169958764575),(327,100616723734642),(328,8782565635006296249892509514383366),(329,14508844000472858901004302),(330,1135039063265173618),(331,9150639029324633497699),(341,2066251526631850164238),(352,517972787932479526),(355,66524144861216),(357,130872971697813208642543630),(359,463901001343385614),(361,14206428078128464511811598),(365,4026990640),(366,1441218405239021600),(367,175925887369248),(371,103371201177185291808202822),(372,194621209395299),(378,53332488683552),(387,12027736546106405347334),(388,12027736550504451858438),(399,16979787809),(401,16980508768),(403,1058472920589369458),(404,30790016974870),(412,132503366205497),(417,100954161428939081547038734),(420,413),(425,15100985398),(426,355810211233259546),(428,1349331213576606419231832020547063060069867543),(436,2072606),(446,222653386473478),(447,104576031436796394391986205),(452,9298086780513523327002),(454,420),(458,120410953375858),(461,119860996235379),(462,104581381609640746623402010),(463,1116992767172804638),(467,8634112177563386011744),(468,126458870415393),(472,124259109585010),(474,124258908258418),(481,32342123373969347006685210),(483,424),(485,16712073312),(488,119310837670039),(497,1966305),(514,93696215596118192817561625),(518,4026925088),(520,463901001410535438),(522,123159127375905),(533,123159932780577),(534,128657893703713),(552,66527433523256),(556,103371644007166285533864018),(559,23878056036510077672480790),(574,549957784193497929607120731413282958934050),(575,15705333875),(576,129208120270962),(577,15705358563),(578,15436898419),(584,264949393471234821048244518918),(596,124807925784691),(598,224852409729030),(602,6288161063098064325695458599387167),(603,13208413748962376736809),(609,1824012830304206920),(618,58830449360938),(619,1747451636638908488),(628,1085496717980573866),(634,1135039063399170220),(635,1117015867252736089),(636,1135036313881682090),(637,1085494518957351078),(640,1666451723256750181),(654,1062978720179241074),(658,14942272545964605792262),(659,129757607059571),(661,100063678767134),(665,409870999954382877),(669,1445722004530806822),(670,1135026960583024723),(673,409871001766641678),(676,247715023680618510),(677,1135035763588194379),(689,14942074387581001416719),(692,127007485706326),(695,32342344752912628957028366),(698,3449143),(699,3481903),(700,3514655),(712,1117015865104793657),(713,3547423),(716,13097638680886774136866),(718,136351656902713),(719,3186983),(724,1116976276444995614),(725,3547439),(732,3383643),(735,3547447),(738,3416427),(739,13208332681418425950255),(741,10551929453568162258970),(746,3547457),(752,1974302),(753,1441182670305615901),(757,396364600662482975),(758,96723216208173269390852128),(759,3481935),(760,3514703),(766,3514711),(770,3514715),(771,409868250168680467),(772,1085496717980950733),(782,3449191),(783,3481959),(784,247724370401951767),(788,416),(790,3481963),(791,8043753311868605218931),(793,123323642009937538569273382),(797,3416435),(798,3449203),(800,108203104088588605979025455),(807,16107962401),(812,100617193595030),(813,856725237389638826925274415130),(834,126454239903822),(835,1117024664420090039),(841,3758489632),(846,136349643374625),(857,1080990368231252039),(858,9298086780513523326998),(865,1040455772025569327),(870,249),(894,139104328728720),(895,136351656124446),(898,11142297321521979711530),(901,9150620988537844391975),(911,203417369329699),(915,136355549462585),(918,1080977163420950543),(921,131955220144143),(926,343),(929,311),(930,1843230),(941,1085495068377850032),(967,16107307041),(976,1277980),(978,4026990624),(982,355810211233259542),(990,17594266632214),(993,108816532174561988472799270),(994,15839617231),(998,127006882013353),(1000,2941215),(1001,8671010163818981802098),(1003,47834259308566),(1007,2351151),(1011,432),(1013,1695899),(1019,927841582420713487),(1022,74962256293718162583183475),(1024,1695942),(1025,15503909071),(1030,1017933376915914866),(1035,13892698183),(1037,10551929453568162258958),(1039,1080956830509482038),(1044,1396182408629731366),(1049,1058473471284396146),(1054,9150593986729276547159),(1061,9150593984536427307062),(1065,428),(1071,127008023109774),(1072,644071375254192175),(1074,14832607381),(1079,1135043460573347929),(1080,1135039063399309484),(1081,1053905541636317214),(1092,792727553399988360),(1100,1117021357562339383),(1101,76170591763467142023053466),(1102,123709890822301),(1104,15772434587),(1105,129207314800782),(1106,15772434575),(1118,131951059410991),(1135,119311374598343),(1136,1139539913039519898),(1140,120410617782426),(1145,126450683093025),(1148,1040449725517127830),(1155,1085494518957400233),(1173,15772434639),(1181,11437373169657520209951),(1190,1085494518957662409),(1204,1135043461982617789),(1226,74962256293718162583183510),(1236,13893156879),(1240,15772278929),(1255,16980033590),(1256,1490998),(1263,14315123789751940145186),(1266,14905419600110645796898),(1280,30),(1281,16175071328),(1282,1666447868322136114),(1351,1135030265761964121),(1353,13355924648408021327914),(1359,124806650757288),(1380,8265123242997524987979),(1385,11437373169657520111647),(1386,1085496717511073962),(1392,126454038577185),(1395,1950125162796302374),(1404,1753174),(1439,1117005969499996217),(1447,1135043455740551257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563694 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2e403880670231 0x155c0574071815e 0x334131804a819f 0x3fe3dd87e70baa) (w 0x156c067871b019e 0x5d408c80cf815e 0x29e03880af014e 0x1e1207fc0ff0e35)) (q (w 0x49c2ad87790026 0x181430f846f01d2 0x214c1e385eb049e 0x10540d782ff0666) (w 0x10b41d4842b0232 0x29c06781e10286 0x4e03680af00e2 0x172038c049039d))) (q (q (w 0x17624288a1114a 0x228413880e30ac1 0x17413381b7045e 0x1c202ec0130172) (w 0x280c0c14071819a 0x192038c01300e2 0x30401e406587ca 0x2041bf817d0d7a)) (q (w 0x1e9c3ba87530f5e 0x18b442986050dbe 0x4c0368049078e 0x150a040c07100ba) (w 0x181c0c280430602 0x2b243a3801103c2 0x1d9c3bf8785074e 0x1b443be87790dda)))) (q (q (q (w 0x1c41e3862d0102 0x25a2008c06d00ba 0x8a41d8825f0396 0x17424180110412) (w 0x156c0c140118026 0x1b6a008c0130022 0xa8c1054013804e 0xd242e6803d00e6)) (q (w 0x9e008855f019a 0x1b7a009c0390025 0x9459f4043832e 0x2442df8ad30522) (w 0x15e407886da804b 0x157c088803910a6 0x33401380b10022 0x5cc0b680be804f))) (q (q (w 0x1ef4048835280bb 0x7d40fd814280db 0x1c404886da80e3 0x4408981810abe) (w 0x1c6013814303c2 0x9c039c0c10491 0x3f40d7407180e2 0xfe06287a1007e)) (q (w 0x2d404886b30fad 0x2c42af803f0cb6 0x4442986050236 0x564013814303c2) (w 0x1cf422c403f80e2 0xa241bd847707ba 0x78407b8011086e 0x20601381590492))))) (q (q (q (q (w 0x24ec06682630079 0x16fc36d880d03ea 0x442af80810fce 0x9c0a181e1001e) (w 0xf601f80710906 0x20340fa820503c9 0x1b6c04885490072 0x157c06287e70b7e)) (q (w 0xfc01e80b10492 0x7840a180710906 0x15740088027001e 0x3bc11140278022) (w 0x60c013403d81d6 0x32a008c0110abe 0x214c2bc80f10072 0xfe0668210804f))) (q (q (w 0x212c1c180910fad 0x17f457c82e7107a 0x20640b807190a6 0x1c5a053c4b50e1d) (w 0xfc0fa87e715ce 0x2fc017813b029e 0x2be066820b0362 0x3740d980eb0df9)) (q (w 0x80405781390242 0x334008811b007e 0x15841638352816b 0x4e409081d7016a) (w 0x53c01f8201015e 0x44066811b005e 0x45446f8234815f 0x1740d980eb0f9a)))) (q (q (q (w 0x4e406e81210282 0x3dc00782490426 0x46c100820b015e 0xfe008803f019a) (w 0x1763bb80650f0d 0x167404284f7026d 0x21943ad80a50966 0x226c57c809906f6)) (q (w 0x9f40298421083e 0x26629d82dc80a7 0x1c24386856f0e1d 0x14c1cf80990e2a) (w 0x4ec03380f30046 0x2fc28e82490f42 0xe40a781b50426 0xa8c09c80df03ea))) (q (q (w 0x82c1438211005e 0x157c2ab80cd0316 0xbe008803f0236 0x1c34387884b00e9) (w 0x156457c80db0e22 0x11fc3fe835f0932 0x2a4c23c880c807f 0x19e063802e80a7)) (q (w 0xf6a018c01f0061 0x18a403e863b140a 0xd438b40758f7a 0x15e4021807515f2) (w 0x7d40a484a910a6 0x61c103822b03ae 0x228423c80b104e2 0xc601780cd0062)))))) (q (q (q (q (q (w 0x18bc1ed83fb0129 0x149c27a82f30736 0x9c25481350362 0x228437080b10ac2) (w 0xc4033802f019a 0x2be40368560804f 0xbc05886e1004e 0x1d457c40278062)) (q (w 0x12a42b0804300da 0x8ac0eb81f50292 0xc40138187040e 0x228423c80cd0162) (w 0x4c0494027805e 0x1ff457c81330406 0x36c370401388fe 0x2be400980318e2e))) (q (q (w 0x65a009c47f0ffa 0x73c098803f03ae 0x33401380670026 0xc4008802f0162) (w 0x2c400887fd15f2 0x4e013847f005e 0x2cfc2c8837f0ee1 0x1e8402588530c0a)) (q (w 0x15640eb85ed0182 0x2c4078803901ca 0x1f9c2ea88530af2 0xc437f804a8063) (w 0x175403380cd005e 0x4e01380130fce 0x1e842f182630f75 0x3940eb80c10e36)))) (q (q (q (w 0xbc05880f10072 0x17544298579019a 0x4c37080130fce 0x9e0bb802e8027) (w 0x4a018c7eb005d 0xb1c3dd40138aae 0x4c07f40358e36 0x4c039802e8027)) (q (w 0x8040f182068027 0x75c07580ef0272 0x1bf400980cd004e 0x9c0eb80350062) (w 0x4d201ac02f00e6 0xfe008848109f2 0xb7c2e685b90739 0x81c151819304fe))) (q (q (w 0x75c00c81390402 0x157c0c580b1004e 0x4401a8557007e 0xc401780cd0026) (w 0x11da009c02f00e6 0x151c2b08871035a 0x1f341e8802301f6 0xa8c0d88a9f0cb2)) (q (w 0xf40f981d70416 0x2e40e681b3017e 0x3440ad847f0292 0x52400f80110026) (w 0x4c0ad80d108fe 0x3340e6401f8022 0x4c0ad801f0412 0x55427d401f8022))))) (q (q (q (q (w 0x2fc0d180190336 0x4c00f80d1019a 0x2b4a008c6cd0022 0x4e36d80d50e4e) (w 0x50a00cc0290089 0x15d40a381e10026 0x3c2009c011071a 0x4a00ec27b003a)) (q (w 0x96c12040138aaa 0x4c3db401f83ee 0x20a40fe85628027 0x1bc43d7878d13ca) (w 0x69c1b886e68047 0x135417d848b065a 0x8c23d82c10342 0xb3c3828039008e))) (q (q (w 0x15d400f83c70aee 0x122c2484023871a 0x1ac04681db0342 0x15e413d8411003a) (w 0x15d400f863d10a6 0x8e2013c123071a 0xb1c0cf8799052e 0x9c0df8693081a)) (q (w 0xf1c30f80230246 0x4a011c38d0c7a 0x2ec12240278aae 0x98c017c2c7003e) (w 0x15d43dd86f90f3a 0x72018c145071a 0x15dc4298579015a 0x1b9c017401d878e)))) (q (q (q (w 0xe342ba8b3f0e92 0xc4008402f808e 0xc601387a9004e 0xa8c2ba80c31051) (w 0x14ac0a287a5071a 0x4401886d70dbe 0x902013c0270e36 0x28a018c1f704ba)) (q (w 0x12dc0d3817f03da 0x1e743d8847b0582 0xc41e3861f0df2 0xc61c68575028a) (w 0x2340b284ad0c65 0x18f413d841100d6 0x187c0a2849f071a 0x11c0504035878e))) (q (q (w 0x171c01a82fb0072 0x187c01886f7052e 0x5fc0fc4031878e 0xd620882cf02ca) (w 0x9e009855b004d 0x20201ec2d90821 0x11c069855f1146 0x914007803d0072)) (q (w 0x784048838d0aea 0x156c0a18011028a 0x2f201fc013004e 0x4c01f804391e6) (w 0x5843e1403f804e 0x156c44c847b04c6 0x7f401e85630c4a 0x5141228247024a))))))) (q (q (q (q (q (q (w 0x187c0f081430122 0x441c68575078e 0x9c009803f0086 0x42009c0130bc2) (w 0x663db85550032 0x712013c31d013d 0x62201ec3c70aee 0x15d4086403f832a)) (q (w 0x4c24288a08087 0x171c013849e8097 0xf1c30f86f303d6 0x156c0184027828a) (w 0x9c008804b0f52 0x2c41aa87bd0f52 0x1b84008804b0026 0xc60d382c0804f))) (q (q (w 0x1a140a285550045 0x8e00880b106aa 0xb1c349816703dd 0x190431e8007037e) (w 0xc40bf838d0c3a 0x1f9c2df8145003e 0x7f4006837c800f 0xd41318829048a)) (q (w 0x7c00381c713ca 0xc743f385bf0b56 0xb041c6861d0c82 0x1b4c36c8873028a) (w 0x9c01186d70d82 0x1e02580110026 0x1e003871b139e 0x172c57c885f0ea1)))) (q (q (q (w 0x1f9c2c980470072 0x442aa8028801b 0x15a2009c0110e5a 0x8e3f385930b96) (w 0x1d4c01781c1058d 0x7041224027808e 0x4e2ab8012805f 0x2792018c11f0021)) (q (w 0x71c1be801f0f22 0x9ec04680890b7e 0x443f385ab015a 0xbec02a8342803f) (w 0x11443da40358022 0xf6425983dd0802 0x1d4434c8035095e 0x17c400f813b047a))) (q (q (w 0x2c4041807d10a6 0xc43f3859301e2 0x11fc13d809115f2 0x18840e3401f8aae) (w 0x1c009801e8097 0x4e4e785570db6 0x7e1a3819909b9 0xd643b888e100c1)) (q (w 0x1a64191837306ea 0x2be405887910f6a 0x20c0488355015a 0x9ec3a885ab00fa) (w 0x1c00980110fce 0xda4013855706d2 0xa2009c5550022 0x4c1b480110aae))))) (q (q (q (q (w 0x24413d40138aaa 0x16fc017405595f2 0x4e00989ce80cf 0x67401f406b8f6e) (w 0x141a01fc1c70392 0x5f41bd81c9047e 0x182456a88e908f2 0xe3431e87e70b56)) (q (w 0x1b4030869e80db 0x11f2036c07d0022 0x149416e824b03ee 0x1e743bb87bb0a66) (w 0x7640ed806d0eaa 0x3c402580ad0162 0x15e42ea85ab0c7a 0x1f9c1c68083011a))) (q (q (w 0x1264008827b10a6 0x1c2ad80550996 0x4c370806b0026 0x442ad87328097) (w 0x12c00880270096 0x135a025c0130dc2 0xdd40bc83ed027e 0xd2c064879d0932)) (q (w 0x20c34f807d00c2 0xc64116830880db 0x1b2039c54b0156 0x4413182c703b2) (w 0x1eec03983490c8a 0x2b440d85f10932 0x2243f385ab0022 0x214c2bc827b011a)))) (q (q (q (w 0x1d624881c880db 0x206c57c855b00d9 0x9c3aa88530af2 0x4c003806b0ab6) (w 0x1b82013c04b0022 0x9e013804b8026 0xdec283823f007d 0x2be401888f908f2)) (q (w 0x224048808d0de6 0x9ec2d5863d00fa 0x132c00887e7071a 0x11fc0188054807f) (w 0x217c013403f807e 0xf2a02ac039000e 0x2be43b8802902d2 0x3b437988a300aa))) (q (q (w 0xd7c24c8011001a 0x1c013803f0072 0x1b0c1c181e68053 0x2be4076805f0ee2) (w 0xa423f8031001a 0x1c0138011007e 0xc1c38f822c801b 0x20f418d83c1002e)) (q (w 0xe3431e800900e2 0x1dc013400995f2 0x14f40d44017800e 0x228c02a82fb15f2) (w 0x8c2fe80ed1352 0x1c009802710a6 0x18a00bc0170072 0x8e57c809110de)))))) (q (q (q (q (q (w 0x2be4048835f0011 0x9ec02f855f0082 0x244006855b0932 0x5c23f811f15f2) (w 0x12c0088007004e 0x7a003c0130e36 0x872004c21b0a8a 0x1dc429986b9041e)) (q (w 0x2600480110ea2 0x1e043da80650ee1 0x2600487b6801b 0x11c3f382cb0f59) (w 0x54c0c781388027 0x94412b82110442 0x2600486da802f 0x11fc01a826907b1))) (q (q (w 0x2c413d807d0be2 0x1d44008885306aa 0x95440f8000803f 0x19407c877104b2) (w 0x126400f875f0216 0x1e043798791046e 0x1d4413d807d0f6a 0x1ccc3c0855500fe)) (q (w 0x1edc0048011000e 0x1d2000c6db07c6 0x76c4ef859f029a 0x7e2ad80008013) (w 0x14641f6809b0a09 0xdcc1ba847d0986 0x18f40f487870f76 0x2b400b81f5071a)))) (q (q (q (w 0x1f405881d903b6 0x1eb41aa80130b56 0x132c02384990fce 0x1ca013c0110aae) (w 0x11c2a587770296 0x1a7c13781788053 0x162018c7bb169e 0xac12c82f507ba)) (q (w 0x63403d81b90846 0xcc1298037067a 0x18409c82f309de 0xdd401480310506) (w 0x155c24c87870cf6 0x175442985f1120e 0x2c403e83490c8a 0x2b43d6835500d2))) (q (q (w 0x76402387e70b56 0xefc008801303ba 0xa6013847f129a 0x3e4047826b0011) (w 0x1eec3d88765151e 0x16ac056879d0f0e 0x4c01480470fce 0x9c3d6835500d2)) (q (w 0x155c24c801f046e 0x157c00880070002 0x42ab87550002 0x1e1c02481068013) (w 0x1c009c55f0aae 0x26004801f0002 0x2437085570001 0x1e0404587708003))))) (q (q (q (q (w 0x11e40fa8a048013 0x5e4ca801711f2 0x14041f186f30019 0x2c400b8af900be) (w 0x15e431e807d01e2 0x1b34429838d04f6 0x40028001000e 0x9ac0ae87a4800b)) (q (w 0x76c04785250256 0x1ed43af877103b2 0x3c402f85010432 0x18f4429857904f6) (w 0x3600886f3071a 0xd7c57c85590011 0xe3431e85010de6 0x11fc3fe800d00be))) (q (q (w 0x400287b70932 0x1fc0ff40058d9a 0x1600386cd000a 0x14043dd86f900b9) (w 0x18f44018af900be 0x1b342af8557071a 0x12000c001000a 0x1c36680010026)) (q (w 0x42f086db0003 0x160fa82148003 0xa003c0510001 0x17f4144837b01ee) (w 0x1a001c1e110a6 0x1b6c000c001021e 0xf2000c0010bc2 0x25400d4007917a)))) (q (q (q (w 0x155400880450013 0x35a006c001022e 0x17fc2c980250fee 0x1b0c09d82fb034a) (w 0x4424081c30fa6 0x382009caf90002 0x1b6c399871701aa 0x13dc00981170b3a)) (q (w 0x440068af9010a 0x15642ab81170aaa 0x5e0008284801b 0x1a643af82270f45) (w 0x39c36d87330f02 0x41368011022e 0x1f4058816a803f 0x9b4008801501e2))) (q (q (w 0x9b400880470002 0x156400f40158002 0x360068557002e 0x1c2200fc1910029) (w 0x1eda012c68904c2 0xa62ad8027801a 0x45c01484f70025 0x4e0008009010a)) (q (w 0x1d44014c7ad0021 0x11da015c0010386 0x92421b828b064e 0xc6000816f01ee) (w 0x4c018855f0055 0x260008009010a 0x1b12009c00101cd 0x1ea2018c67f04c2)))))))) (q (q (q (q (q (q (w 0xce38d80d9028a 0x44041801d0d29 0x44019804713a2 0x1bc3f3401d8996) (w 0x1c243a68083006b 0x44000801d0d12 0x45c00983390dc2 0x1c2200ec00d0012)) (q (w 0x44000803302ae 0xa401840338dc2 0x2be40428033004a 0x240068117003a) (w 0x3642af80d4803b 0x58c1a9403186a6 0x740f880110062 0xc600686e10012))) (q (q (w 0x74018855d0b39 0x1a742af80b28063 0xc40f081430aba 0x260088009003a) (w 0x8c408084e90271 0x8cc12f819902a6 0x424082290486 0x156c02486de803b)) (q (w 0x7c368801d0db6 0x260068009022e 0x9a006c01f0e89 0x4a004c0090abe) (w 0x155c3a8401f8aae 0x45c00f80850052 0x1c6c041869e804f 0x1d5400887ad0053)))) (q (q (q (w 0x55a013c027022e 0x43d68709004a 0x9657c80850022 0x39a013c0271401) (w 0x9c018c0010abe 0x40c34f4025804a 0x1d1401380250ab2 0x541b44025804e)) (q (w 0x9408b88530af2 0x214c2bc80150dc2 0x52013c117004a 0xc401340158fbe) (w 0x404b816a8067 0x9b41aa8010806f 0xf0c34640398002 0x40c07e80f50d2e))) (q (q (w 0x9b4008803903c2 0xcc01b80b10002 0x9c3a28009004a 0x961ca82248013) (w 0x992013c0010529 0xce0008481068e 0x2be438b81570db5 0x7c2aa859d0022)) (q (w 0x4004835f04da 0x2200fc31f0aae 0x9840ab40379006 0x1c5c34c80110002) (w 0x9b401b8af90db6 0x156c000800906be 0x1a6413081ba806f 0x39c00880850e2e))))) (q (q (q (q (w 0x4004835f04da 0x9ea01bc55b006e 0x443f3869300ce 0x167400f871b0073) (w 0x241af826d006e 0x9b400f80290002 0x1b84000800906be 0xc3444e4029803e)) (q (w 0x157c02784771002 0x9240f080f7003e 0x45c2ae859d0286 0x4004835f04da) (w 0x1d0c569401f8052 0x4400f8ae1028a 0x15742ce814303c2 0xd7c1368029022e))) (q (q (w 0x101200fc0010012 0x16a40438ae10e86 0x157434e801f0cfe 0xa40f081170286) (w 0x241af826d0022 0x1bc3a640098002 0x4400087e70f5a 0x401a8010803f)) (q (w 0x9600080248053 0x1e8c40d87d10b8d 0xd636d87330d66 0xba40ce825b0b31) (w 0x4f4169845f01b2 0x1e4401a80911036 0x1ccc379875101aa 0xd600880010db6)))) (q (q (q (w 0x5c2013c555004d 0x9c00c40338066 0x24401540198db6 0x1c9c0ab8af8804f) (w 0x1b6c07387170057 0x6600c80110002 0x642aa80170d0d 0x4b414782c2802f)) (q (w 0x97c0a88199025e 0x824004801104f2 0x5c2b0801d0002 0x662ab80178032) (w 0x1d5200ec55b002d 0x91c2dd85ef0156 0x7d425f88330276 0x5ec1da832d0272))) (q (q (w 0x1b0c17d83d304ca 0xa04008801b00fa 0x1ad200dc0010902 0x4400d8af90122) (w 0x1c6c00e8019002e 0x4240892b0032 0x122c09280a88037 0xde0a280b71052)) (q (w 0x2240ec81db0f52 0x7c16387a50aea 0x443dd8263071a 0x6c00c871b0002) (w 0x139c3e2401f803a 0x98c01c807d0016 0x1c6c00080090f76 0x7c00e8019002e)))))) (q (q (q (q (q (w 0x24401487a88017 0x6c0058af90e36 0x2e00c86e10032 0x2c00cc5570355) (w 0x1574005c001002e 0x6e2ac800a802f 0x157c02f80270e2d 0x76005802515f2)) (q (w 0x17c1a9855f0069 0x132c00e802515f2 0x157c022401d8016 0x400e816f0022) (w 0x1c2a00fc0170016 0x96155829304c6 0x92013c0310015 0x444d888bd0076))) (q (q (w 0x7400f800102de 0x2be4048800b002e 0xd4c005855f004e 0x6c37040178016) (w 0x2e005800d002e 0x3600585570c9d 0x15a00bc55b0c9d 0xa3a006c00b001a)) (q (w 0x3200dc0010332 0x5bc3d1401d8aba 0x4006855f0066 0xe340218410803f) (w 0x1d440a281e1008e 0x342af8011003e 0x2c124801b0286 0x5bc4d88672803f)))) (q (q (q (w 0x472012c1050002 0x2b4c01082d910c2 0x940a2838d0aea 0x50c0088033003e) (w 0x3dc00d800d03c2 0x74004800b0492 0x2e006855f0db6 0x400880130055)) (q (w 0x155c38b86cd001b 0x2cfc01782c68027 0x15d43d6827b0ea6 0x2c41c4401b871a) (w 0x1b34000801b00f2 0x7640180130022 0x24402f801b0021 0x1c6c366801d15f2))) (q (q (w 0x17bc039401d8026 0x15dc056808d0112 0xefc0948755078e 0x126436680110036) (w 0x200c0058013003a 0x244011801a803b 0x1b34008801d15f2 0x6e009871b0026)) (q (w 0x4200ec02f04f5 0x1ea42ba8001006e 0x7640ed801d0112 0x1eec13182c705ba) (w 0xe342ba83490b9a 0x1b3400d80110026 0x4e50080130e36 0x1b6a00dc011002a))))) (q (q (q (q (w 0x4c00d80010032 0x29a00bc0170027 0x9241078109000a 0x7841c68575002e) (w 0xda400980570026 0x97a002c01300ae 0x4c1248005041e 0x27444440178002)) (q (w 0x4ec0eb82170466 0x400881c9007a 0xf1c2bb817d0012 0x9cc13a823a8033) (w 0x97a00dc0090002 0x16c119401d8002 0xb400482750036 0x9240058011000a))) (q (q (w 0x5c00981190002 0x11c126801c802f 0x9b414780170032 0x3dc1248119000a) (w 0x1600080110026 0x157c00640138ab2 0x141a986cd000a 0x922006c0130dc2)) (q (w 0xe002800d0006 0xb6c0fa81bd00a5 0x1eac3a8832915a6 0x18a42e2800f0e4e) (w 0x442af838d0aea 0x24436680030016 0x1400681e10286 0x2c414687710002)))) (q (q (w 0xc1c685750a92 0x157c0a181e10122 0x157c3998005001a 0x9240268011000a) (w 0x14004800d01ee 0x34002855f0f1e 0xe002855f0db6 0x1a004c011002a)) (q (w 0x5f400880030032 0x2407b8249051e 0x4402380050abe 0x2804000800304da) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h40 h55 h56 h59 h61 h62 h67 h69 h79 h95 h96 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563694 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1260,Z2259,Z3733⟩,⟨Z517,Z1447,Z2525,Z3920⟩,⟨Z782,Z1765,(R (R Z2933 u59 59) u61 61),Z4025⟩,⟨Z1032,Z2074,Z3385,(R Z4137 u56 56)⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),(R u82 Z1316 82),(R (R Z2328 u111 111) u125 125),Z3792⟩,⟨Z605,(R (R Z1499 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),(R Z3940 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1827 98),Z2995,Z4055⟩,⟨(R u18 Z1083 18),(R u34 Z2119 34),Z3500,Z4153⟩⟩,⟨⟨Z317,(R Z1363 u59 59),Z2365,Z3848⟩,⟨(R u69 Z652 69),(R Z1550 u96 96),Z2681,(R Z3961 u79 79)⟩,⟨Z926,Z1892,(R u128 Z3214 128),(R Z4101 u62 62)⟩,⟨Z1135,Z2172,Z3589,Z1135⟩⟩,⟨⟨(R Z403 u104 104),(R u32 Z1400 32),(R u63 Z2394 63),Z3895⟩,⟨Z721,(R (R u32 Z1631 32) u64 64),Z2753,(R (R Z3980 u62 62) u79 79)⟩,⟨(R u18 Z972 18),(R u40 Z1962 40),(R u128 (R Z3316 u96 96) 128),Z4121⟩,⟨(R u32 Z1199 32),Z2226,Z3639,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1274,Z2283,Z3745⟩,⟨Z524,Z1464,(R u34 (R u18 Z2551 18) 34),Z3928⟩,⟨(R u32 Z787 32),Z1770,Z2947,Z4038⟩,⟨(R Z1048 u5 5),Z2083,Z3460,Z4141⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u82 Z1325 82),Z2333,Z3801⟩,⟨Z614,(R u32 Z1503 32),Z2636,Z3949⟩,⟨(R u18 Z891 18),(R u98 Z1840 98),Z3017,Z4060⟩,⟨(R u18 Z1094 18),(R u34 Z2132 34),Z3540,(R Z4157 u62 62)⟩⟩,⟨⟨(R Z323 u5 5),Z1369,Z2374,Z3861⟩,⟨(R (R Z667 u73 73) u79 79),(R u63 (R u32 Z1562 32) 63),Z2699,(R Z3967 u79 79)⟩,⟨Z937,(R Z1899 u97 97),(R u128 Z3219 128),Z4106⟩,⟨(R Z1155 u55 55),(R Z2195 u59 59),Z3602,(R Z1155 u55 55)⟩⟩,⟨⟨(R u1 Z417 1),(R u32 Z1406 32),(R u63 Z2401 63),Z3902⟩,⟨Z726,(R u34 (R u1 Z1669 1) 34),Z2783,Z3995⟩,⟨(R u82 Z997 82),Z1997,Z3321,Z4125⟩,⟨Z1214,Z2231,Z3651,Z1214⟩⟩⟩,⟨⟨⟨Z185,Z1288,(R Z2300 u61 61),Z3762⟩,⟨Z531,(R Z1473 u61 61),(R u98 (R u82 Z2577 82) 98),Z3932⟩,⟨Z792,Z1789,(R (R Z2960 u123 123) u125 125),Z4042⟩,⟨(R u69 Z1059 69),Z2093,Z3465,(R Z4145 u56 56)⟩⟩,⟨⟨(R u69 Z282 69),(R u82 Z1332 82),Z2356,Z3813⟩,⟨Z618,Z1533,(R (R Z2646 u119 119) u123 123),Z3953⟩,⟨(R u82 Z909 82),Z1855,(R (R Z3092 u59 59) u64 64),(R Z4064 u62 62)⟩,⟨(R u82 Z1113 82),(R u98 Z2151 98),Z3559,(R Z4161 u62 62)⟩⟩,⟨⟨(R u69 Z342 69),(R (R Z1390 u95 95) u123 123),Z2378,Z3875⟩,⟨Z701,(R u63 Z1572 63),(R (R Z2722 u55 55) u61 61),(R Z3972 u79 79)⟩,⟨Z950,(R u40 (R u34 Z1916 34) 40),(R u63 Z3246 63),(R Z4110 u56 56)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2205,Z3617,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z424 1),Z1423,(R Z2458 u64 64),Z3910⟩,⟨Z748,(R u98 Z1736 98),Z2801,Z4007⟩,⟨(R u82 Z1007 82),(R (R Z2010 u111 111) u119 119),Z3327,(R Z4129 u56 56)⟩,⟨(R Z1230 u96 96),Z2242,Z3686,(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u18 Z1299 18),(R (R Z2323 u111 111) u125 125),Z3773⟩,⟨(R (R (R Z564 u67 67) u73 73) u79 79),(R Z1494 u95 95),Z2594,(R Z3936 u56 56)⟩,⟨(R u32 Z797 32),(R u40 (R u34 Z1800 34) 40),Z2968,Z4048⟩,⟨(R u69 Z1069 69),(R (R Z2114 u73 73) u97 97),Z3493,Z4149⟩⟩,⟨⟨Z300,Z1343,Z2361,Z3833⟩,⟨Z630,Z1545,(R Z2670 u56 56),(R Z3957 u56 56)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u69 Z1882 69),(R u128 Z3110 128),Z4093⟩,⟨Z1126,(R u98 Z2160 98),Z3575,(R Z4166 u62 62)⟩⟩,⟨⟨Z384,Z1394,(R u63 Z2385 63),Z3883⟩,⟨Z717,(R u32 Z1623 32),(R (R Z2747 u119 119) u125 125),(R Z3976 u79 79)⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z1948 98),(R u128 (R u127 Z3293 127) 128),Z4115⟩,⟨(R u32 Z1184 32),(R (R Z2221 u111 111) u123 123),Z3632,(R u32 Z1184 32)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1430,Z2488,Z3916⟩,⟨Z778,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u128 Z2900 128),(R Z4015 u62 62)⟩,⟨(R u82 Z1011 82),(R u40 Z2029 40),Z3337,Z4133⟩,⟨Z1245,Z2254,Z3716,Z1245⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1262,Z2262,Z3735⟩,⟨Z518,Z1452,(R (R Z2537 u81 81) u97 97),Z3923⟩,⟨(R u32 Z783 32),Z1766,(R (R Z2934 u59 59) u61 61),(R Z4030 u56 56)⟩,⟨Z1038,Z2076,Z3445,Z4138⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R u82 Z1319 82),Z2329,Z3794⟩,⟨Z606,Z1500,(R (R Z2620 u55 55) u59 59),Z3941⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1828 98),Z2997,Z4056⟩,⟨(R u18 Z1087 18),(R u34 Z2122 34),Z3505,(R Z4154 u56 56)⟩⟩,⟨⟨Z318,(R Z1364 u59 59),Z2368,Z3854⟩,⟨(R u69 Z653 69),(R Z1552 u96 96),Z2682,(R Z3963 u79 79)⟩,⟨Z934,(R u69 Z1893 69),(R u128 Z3215 128),Z4103⟩,⟨(R Z1151 u55 55),Z2185,Z3591,(R Z1151 u55 55)⟩⟩,⟨⟨(R Z404 u104 104),(R u32 Z1401 32),(R u63 Z2396 63),Z3896⟩,⟨Z722,(R u34 (R u1 Z1663 1) 34),(R (R Z2779 u56 56) u62 62),Z3983⟩,⟨(R u18 Z981 18),(R u40 Z1965 40),Z3317,Z4122⟩,⟨(R Z1205 u56 56),Z2228,Z3641,(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1282 u73 73) u81 81),Z2285,Z3756⟩,⟨Z525,(R Z1469 u61 61),(R u34 (R u18 Z2557 18) 34),Z3929⟩,⟨Z788,Z1777,Z2948,Z4039⟩,⟨Z1051,Z2086,Z3462,Z4142⟩⟩,⟨⟨(R u69 Z244 69),(R u82 Z1328 82),Z2342,Z3803⟩,⟨Z615,(R u32 Z1512 32),(R (R Z2641 u119 119) u123 123),Z3950⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1850 u104 104),Z3071,(R Z4061 u56 56)⟩,⟨(R u82 Z1103 82),(R u34 Z2134 34),Z3543,(R Z4158 u56 56)⟩⟩,⟨⟨(R u69 Z329 69),Z1370,Z2375,Z3864⟩,⟨Z671,(R u63 (R u32 Z1563 32) 63),Z2700,(R Z3969 u79 79)⟩,⟨Z940,Z1905,Z3221,Z4107⟩,⟨(R Z1176 u95 95),(R Z2196 u59 59),Z3613,(R Z1176 u95 95)⟩⟩,⟨⟨(R u1 Z420 1),(R u32 Z1407 32),(R u63 Z2402 63),Z3906⟩,⟨Z729,(R u34 Z1726 34),Z2787,Z3997⟩,⟨(R u82 Z998 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3323,Z4126⟩,⟨Z1215,Z2233,Z3668,Z1215⟩⟩⟩,⟨⟨⟨Z187,(R u18 Z1290 18),(R Z2302 u61 61),Z3763⟩,⟨Z548,Z1478,(R u98 (R u82 Z2583 82) 98),Z3933⟩,⟨(R u32 Z793 32),(R (R Z1794 u67 67) u97 97),(R (R Z2961 u123 123) u125 125),Z4044⟩,⟨(R u69 Z1063 69),Z2096,Z3467,(R Z4146 u56 56)⟩⟩,⟨⟨(R u69 Z283 69),(R u82 Z1334 82),Z2357,Z3817⟩,⟨Z621,Z1534,Z2647,Z3954⟩,⟨(R u82 Z910 82),Z1866,(R (R Z3093 u59 59) u64 64),Z4081⟩,⟨(R u82 Z1115 82),(R u98 Z2152 98),Z3560,(R Z4162 u56 56)⟩⟩,⟨⟨(R (R Z351 u67 67) u79 79),(R Z1391 u123 123),Z2379,Z3880⟩,⟨Z707,(R u63 Z1573 63),(R (R Z2724 u55 55) u61 61),(R Z3973 u79 79)⟩,⟨Z952,(R u40 (R u34 Z1918 34) 40),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4112⟩,⟨(R (R Z1180 u95 95) u119 119),Z2211,Z3618,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z426 1),Z1424,(R u128 Z2473 128),Z3912⟩,⟨Z749,(R u98 Z1739 98),Z2804,(R Z4009 u56 56)⟩,⟨(R u82 Z1008 82),(R u40 Z2013 40),Z3328,Z4130⟩,⟨(R Z1234 u96 96),Z2250,Z3697,(R Z1234 u96 96)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u18 Z1302 18),(R Z2324 u111 111),Z3786⟩,⟨Z593,(R (R Z1495 u95 95) u125 125),Z2610,Z3937⟩,⟨Z814,(R u34 Z1801 34),Z2969,(R Z4049 u62 62)⟩,⟨(R Z1071 u81 81),(R (R Z2115 u73 73) u97 97),Z3495,Z4150⟩⟩,⟨⟨Z308,Z1344,Z2362,Z3835⟩,⟨Z631,Z1546,(R Z2673 u56 56),Z3958⟩,⟨Z917,Z1886,Z3113,(R Z4095 u56 56)⟩,⟨Z1129,(R u98 Z2161 98),Z3577,(R Z4167 u62 62)⟩⟩,⟨⟨Z400,(R u32 Z1395 32),(R u63 Z2388 63),Z3884⟩,⟨Z718,(R (R u32 Z1628 32) u64 64),(R (R Z2748 u119 119) u125 125),(R (R Z3977 u56 56) u79 79)⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z1949 98),(R u128 (R u127 Z3295 127) 128),Z4116⟩,⟨(R u32 Z1187 32),(R (R Z2222 u111 111) u123 123),Z3633,(R u32 Z1187 32)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1440,Z2499,(R Z3917 u62 62)⟩,⟨Z779,Z1746,(R u128 Z2903 128),Z4017⟩,⟨(R u82 Z1012 82),Z2064,Z3339,Z4134⟩,⟨Z1248,Z2256,Z3719,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1265,Z2267,Z3739⟩,⟨Z519,Z1453,(R (R Z2538 u81 81) u97 97),Z3924⟩,⟨(R u32 Z785 32),Z1768,(R (R Z2935 u59 59) u61 61),(R Z4033 u62 62)⟩,⟨(R Z1044 u5 5),Z2077,Z3452,Z4139⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R u82 Z1322 82),Z2330,Z3799⟩,⟨Z612,(R u32 Z1501 32),Z2623,Z3944⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1829 98),Z2998,Z4057⟩,⟨(R u18 Z1088 18),(R u34 Z2125 34),Z3524,Z4155⟩⟩,⟨⟨Z319,(R Z1366 u59 59),Z2370,Z3858⟩,⟨Z654,(R u63 (R u32 Z1557 32) 63),Z2696,(R Z3964 u79 79)⟩,⟨Z935,(R u69 Z1894 69),(R u128 Z3217 128),Z4104⟩,⟨(R Z1153 u55 55),(R Z2191 u59 59),Z3594,(R Z1153 u55 55)⟩⟩,⟨⟨(R Z405 u104 104),Z1403,(R u63 Z2398 63),(R Z3897 u79 79)⟩,⟨Z723,(R u34 (R u1 Z1666 1) 34),Z2781,Z3985⟩,⟨(R u18 Z983 18),Z1971,Z3318,(R Z4123 u62 62)⟩,⟨Z1211,Z2229,Z3642,Z1211⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1285 u73 73) u81 81),(R Z2297 u61 61),Z3758⟩,⟨Z529,(R Z1470 u61 61),(R u34 (R u18 Z2560 18) 34),Z3930⟩,⟨(R u32 Z789 32),Z1778,Z2958,Z4040⟩,⟨(R u69 Z1057 69),Z2088,Z3463,Z4143⟩⟩,⟨⟨(R u69 Z275 69),(R u82 Z1329 82),Z2344,Z3806⟩,⟨Z616,(R Z1525 u62 62),(R (R Z2642 u119 119) u123 123),Z3951⟩,⟨(R u82 Z906 82),Z1852,Z3085,Z4062⟩,⟨(R u82 Z1107 82),(R u98 Z2145 98),Z3546,Z4159⟩⟩,⟨⟨(R u69 Z330 69),Z1381,Z2376,Z3866⟩,⟨Z694,(R u63 Z1569 63),Z2719,(R Z3970 u79 79)⟩,⟨Z941,(R u40 (R u34 Z1906 34) 40),Z3222,Z4108⟩,⟨(R (R Z1177 u95 95) u119 119),Z2198,Z3614,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z421 1),(R u32 Z1412 32),Z2435,Z3908⟩,⟨Z735,(R u34 (R Z1729 u2 2) 34),Z2788,Z3999⟩,⟨(R u82 Z999 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3324,Z4127⟩,⟨Z1218,Z2235,Z3680,Z1218⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u18 Z1293 18),Z2307,Z3764⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z1481,(R u98 (R u82 Z2586 82) 98),Z3934⟩,⟨(R u32 Z794 32),(R (R Z1795 u67 67) u97 97),(R (R Z2964 u123 123) u125 125),Z4045⟩,⟨Z1064,Z2102,Z3488,Z4147⟩⟩,⟨⟨Z287,Z1337,Z2358,Z3823⟩,⟨Z622,Z1535,Z2655,Z3955⟩,⟨(R u82 Z912 82),(R Z1877 u5 5),(R (R Z3094 u59 59) u64 64),Z4085⟩,⟨(R u82 Z1120 82),(R u98 Z2154 98),Z3572,(R Z4163 u56 56)⟩⟩,⟨⟨Z353,(R (R Z1392 u95 95) u123 123),Z2380,Z3881⟩,⟨Z713,(R u32 Z1618 32),(R (R Z2726 u55 55) u61 61),(R Z3974 u79 79)⟩,⟨Z961,(R u98 Z1936 98),(R u128 (R u127 Z3291 127) 128),(R Z4113 u62 62)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3619,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z497,Z1428,(R u128 Z2477 128),(R Z3914 u56 56)⟩,⟨Z750,(R u98 Z1740 98),Z2805,Z4011⟩,⟨(R u82 Z1009 82),(R u40 Z2016 40),Z3333,Z4131⟩,⟨Z1235,Z2252,Z3703,Z1235⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R u18 Z1303 18),(R (R Z2325 u111 111) u125 125),Z3787⟩,⟨Z599,(R (R Z1496 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3938⟩,⟨Z821,(R u34 Z1802 34),(R Z2990 u62 62),Z4053⟩,⟨(R u18 Z1077 18),(R (R Z2116 u73 73) u97 97),Z3496,(R Z4151 u62 62)⟩⟩,⟨⟨Z309,Z1349,Z2363,Z3837⟩,⟨Z634,(R Z1548 u96 96),Z2679,Z3959⟩,⟨Z922,(R u69 Z1887 69),(R u128 Z3114 128),Z4097⟩,⟨Z1130,Z2166,Z3578,Z1130⟩⟩,⟨⟨(R Z401 u104 104),Z1398,(R u63 Z2390 63),Z3885⟩,⟨Z719,(R (R u32 Z1629 32) u64 64),(R (R Z2750 u119 119) u125 125),(R Z3978 u79 79)⟩,⟨Z970,(R Z1955 u104 104),(R u128 (R u127 Z3296 127) 128),Z4117⟩,⟨(R u32 Z1190 32),Z2223,Z3635,(R u32 Z1190 32)⟩⟩,⟨⟨Z512,(R Z1442 u96 96),Z2511,Z3918⟩,⟨(R u32 Z780 32),Z1754,(R (R Z2908 u104 104) u119 119),Z4018⟩,⟨Z1023,Z2065,Z3341,Z4135⟩,⟨Z1251,Z2257,Z3722,Z1251⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1268,Z2276,Z3741⟩,⟨Z522,Z1455,(R (R Z2539 u81 81) u97 97),Z3926⟩,⟨Z786,Z1769,(R (R Z2938 u59 59) u61 61),Z4034⟩,⟨(R Z1046 u5 5),Z2080,Z3456,(R Z4140 u62 62)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R u82 Z1323 82),Z2331,Z3800⟩,⟨Z613,(R u32 Z1502 32),Z2630,Z3945⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1839 98),Z3001,Z4059⟩,⟨(R u18 Z1089 18),(R u34 Z2131 34),Z3536,Z4156⟩⟩,⟨⟨Z320,(R Z1367 u59 59),Z2371,Z3860⟩,⟨(R u69 Z664 69),(R u63 (R u32 Z1560 32) 63),Z2697,(R Z3965 u79 79)⟩,⟨Z936,(R u69 Z1898 69),(R u128 Z3218 128),Z4105⟩,⟨(R Z1154 u55 55),(R Z2193 u59 59),Z3596,(R Z1154 u55 55)⟩⟩,⟨⟨(R u1 Z415 1),Z1404,(R u63 Z2399 63),Z3901⟩,⟨Z725,(R u34 (R u1 Z1668 1) 34),Z2782,Z3993⟩,⟨(R u18 Z985 18),(R Z1984 u55 55),Z3319,Z4124⟩,⟨Z1212,Z2230,Z3644,Z1212⟩⟩⟩,⟨⟨⟨Z184,(R (R Z1286 u73 73) u81 81),(R Z2299 u61 61),Z3760⟩,⟨Z530,(R Z1471 u61 61),(R u34 (R u18 Z2561 18) 34),Z3931⟩,⟨(R u32 Z791 32),Z1780,(R (R Z2959 u123 123) u125 125),Z4041⟩,⟨Z1058,Z2091,Z3464,Z4144⟩⟩,⟨⟨(R u69 Z277 69),(R u82 Z1331 82),(R Z2354 u62 62),Z3810⟩,⟨Z617,Z1532,(R (R Z2645 u119 119) u123 123),Z3952⟩,⟨(R u82 Z907 82),Z1854,Z3091,Z4063⟩,⟨(R u82 Z1109 82),(R u98 Z2148 98),Z3553,Z4160⟩⟩,⟨⟨Z336,(R (R Z1389 u95 95) u123 123),Z2377,Z3868⟩,⟨Z695,(R u63 Z1571 63),(R (R Z2721 u55 55) u61 61),(R Z3971 u79 79)⟩,⟨Z948,(R u34 Z1911 34),Z3223,Z4109⟩,⟨(R Z1178 u119 119),Z2200,Z3616,(R Z1178 u119 119)⟩⟩,⟨⟨(R u1 Z423 1),(R u32 Z1413 32),(R u40 Z2453 40),Z3909⟩,⟨Z747,(R u98 Z1735 98),Z2795,Z4005⟩,⟨(R u82 Z1000 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3325,Z4128⟩,⟨Z1227,Z2240,Z3684,Z1227⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u18 Z1297 18),Z2309,Z3765⟩,⟨(R (R (R Z560 u67 67) u73 73) u79 79),Z1490,(R u98 (R u82 Z2587 82) 98),Z3935⟩,⟨(R u32 Z796 32),(R (R Z1796 u67 67) u97 97),Z2965,(R Z4046 u56 56)⟩,⟨(R u69 Z1065 69),(R (R Z2112 u73 73) u97 97),Z3489,Z4148⟩⟩,⟨⟨Z288,Z1341,Z2359,Z3830⟩,⟨Z628,Z1536,Z2656,Z3956⟩,⟨(R u82 Z914 82),Z1880,(R (R Z3096 u59 59) u64 64),Z4091⟩,⟨(R u82 Z1121 82),(R u98 Z2157 98),Z3574,(R (R Z4164 u56 56) u62 62)⟩⟩,⟨⟨(R u40 Z363 40),(R (R Z1393 u95 95) u123 123),Z2381,Z3882⟩,⟨Z716,(R u32 Z1620 32),Z2736,(R Z3975 u79 79)⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z1937 98),(R u128 (R u127 Z3292 127) 128),Z4114⟩,⟨Z1182,(R (R Z2219 u111 111) u123 123),Z3620,Z1182⟩⟩,⟨⟨Z498,Z1429,(R (R Z2483 u104 104) u111 111),Z3915⟩,⟨Z777,(R u98 Z1742 98),(R u128 Z2896 128),Z4013⟩,⟨(R u82 Z1010 82),(R u40 Z2020 40),Z3335,(R Z4132 u62 62)⟩,⟨Z1239,Z2253,Z3706,Z1239⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R u18 Z1306 18),(R (R Z2326 u111 111) u125 125),Z3789⟩,⟨Z600,(R (R Z1497 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),(R Z3939 u62 62)⟩,⟨(R (R Z827 u79 79) u96 96),(R u40 (R u34 Z1810 34) 40),(R Z2991 u62 62),Z4054⟩,⟨(R u18 Z1081 18),Z2117,Z3498,(R Z4152 u62 62)⟩⟩,⟨⟨Z310,Z1355,Z2364,Z3847⟩,⟨(R Z643 u5 5),(R Z1549 u96 96),Z2680,(R Z3960 u62 62)⟩,⟨Z924,(R u69 Z1888 69),(R Z3121 u123 123),Z4099⟩,⟨Z1132,Z2170,Z3579,Z1132⟩⟩,⟨⟨(R Z402 u104 104),(R u32 Z1399 32),(R u63 Z2392 63),Z3886⟩,⟨Z720,(R (R u32 Z1630 32) u64 64),(R (R Z2752 u119 119) u125 125),(R Z3979 u79 79)⟩,⟨(R u18 Z971 18),Z1958,(R u128 (R u127 Z3298 127) 128),(R Z4120 u56 56)⟩,⟨(R u32 Z1196 32),Z2224,Z3637,(R u32 Z1196 32)⟩⟩,⟨⟨Z513,(R Z1446 u96 96),Z2513,(R Z3919 u79 79)⟩,⟨Z781,Z1763,Z2912,Z4024⟩,⟨Z1027,Z2067,Z3382,Z4136⟩,⟨Z1259,Z2258,Z3724,Z1259⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
