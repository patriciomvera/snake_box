import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2537134 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16241279077) (lf 155655) (lf 155655)) (lf 11879686315) (lf 1089990970819895442) (lf 3244331)) (node (lf 113810124972175) (lf 12685058197) (lf 6510338079) (lf 3514795)) (node (lf 102815008792731) (lf 12685107357) (lf 130307900334283) (lf 119856431841296)) (node (lf 1335331) (lf 129206509478091) (lf 13872528070710125199448) (lf 1335397))) (node (node (lf 4765048839) (lf 401453) (lf 14497235142) (lf 3522871)) (node (lf 5570453523) (lf 12282388631) (lf 128658297348258) (lf 3441003)) (node (lf 720662262378037388) (lf 614467) (lf 130307900154029) (lf 14630469656)) (node (lf 98967590600866) (lf 7315628109) (lf 1999036) (lf 12214640694))) (node (node (lf 5033385995) (lf 131953275011216) (lf 15101272265) (lf 3547567)) (node (lf 30238247673875) (lf 101717040857256) (lf 127008828350631) (lf 3359091)) (node (lf 87421577519247) (lf 13893181639) (lf 63228563054643) (lf 10469810204)) (node (lf 7046832169) (lf 16174932173) (lf 3260675) (lf 13825065027))) (node (node (lf 1171471) (lf 133602945163411) (lf 14698561738) (lf 3277139)) (node (lf 84628054252200188107210772) (lf 12685107355) (lf 136905372803303) (lf 3359103)) (node (lf 18143888220177) (lf 1777865) (lf 66528306159669) (lf 128653464518686)) (node (lf 3959775243) (lf 1008919579920498832) (lf 3359007) (lf 123159932829786)))) (node (node (node (node (lf 1204359) (lf 133056342933606) (lf 1204359) (lf 1204359)) (lf 11879686285) (lf 7852466261) (lf 3440943)) (node (lf 927820697673220230) (lf 31339772796967) (lf 1843297) (lf 3342691)) (node (lf 120409073885339) (lf 1532087) (lf 129758144512170) (lf 128652524994576)) (node (lf 811043) (lf 129206375243915) (lf 136905641238745) (lf 15704809578))) (node (node (lf 11208351879) (lf 401425) (lf 14497136790) (lf 3473723)) (node (lf 10403111059) (lf 3825655861) (lf 860261) (lf 3178861)) (node (lf 846764701413179532) (lf 827469) (lf 1080994218401956012) (lf 15704342552)) (node (lf 56628540153895) (lf 1941709) (lf 1056863) (lf 133053121708086))) (node (node (lf 10403045515) (lf 63225610018867) (lf 136904298930377) (lf 3293509)) (node (lf 30238650327059) (lf 1531963) (lf 1044962122311188646) (lf 3539315)) (node (lf 720663361889681550) (lf 15503843527) (lf 1666395090623021106) (lf 133051376877596)) (node (lf 12416524455) (lf 13893181585) (lf 3350935) (lf 15704342595))) (node (node (lf 2080497675) (lf 8929061900174174208146) (lf 120410617757850) (lf 3359067)) (node (lf 50029859676187) (lf 12550824091) (lf 136904835915945) (lf 3473791)) (node (lf 6509830173) (lf 15638012041) (lf 136905641320661) (lf 12214255651)) (node (lf 90068884532266470469812234) (lf 63228026200147) (lf 3490079) (lf 131956025983066)))) (node (node (node (node (lf 1335443) (lf 136355146301546) (lf 1335443) (lf 1335443)) (lf 3288686607) (lf 16443449557) (lf 3162419)) (node (lf 9731956877) (lf 1396146674501828630) (lf 12987084341976450662432) (lf 3457383)) (node (lf 120409073868947) (lf 4094107697) (lf 62129722712109) (lf 10469212184)) (node (lf 1859747) (lf 129207314768011) (lf 136905574121688) (lf 16241680498))) (node (node (lf 13356032135) (lf 62125695672337) (lf 53332287332377) (lf 3326269)) (node (lf 14161240211) (lf 66524279136281) (lf 57731273482279) (lf 3285391)) (node (lf 10551960966121102983190) (lf 1745097) (lf 13577380161132188991536) (lf 86871887822876)) (node (lf 88859811120682653817520134) (lf 1504253957890457614) (lf 1056889) (lf 119859250413626))) (node (node (lf 13624369291) (lf 63225878470707) (lf 51133398278171) (lf 3342663)) (node (lf 10671546515) (lf 32439015923739) (lf 66528037642343) (lf 3252619)) (node (lf 2214846493) (lf 1035941177416278150) (lf 133605898215603) (lf 100066161770526)) (node (lf 12416524425) (lf 16175079629) (lf 3547567) (lf 119860592590926))) (node (node (lf 43432789794823) (lf 7852171315) (lf 53332555816989) (lf 3244381)) (node (lf 50029859659795) (lf 4094124085) (lf 1080992019110232232) (lf 85771570872336)) (node (lf 6509830161) (lf 58829979623499) (lf 16712114389) (lf 548899)) (node (lf 1053944578930204834) (lf 14698586323) (lf 3227941) (lf 126458870415456)))) (node (node (node (lf 2617368583) (lf 166029477363726) (lf 14564352199) (lf 3408183)) (node (lf 3422740499) (lf 101717107957911) (lf 63229100089443) (lf 3211625)) (node (lf 1286173) (lf 1441222253529727008) (lf 132507057873101) (lf 12214255640)) (node (lf 1417379) (lf 1053962173263995018) (lf 136904768684216) (lf 12214362166))) (node (node (lf 1812062219) (lf 132503030833297) (lf 66526963769369) (lf 3440961)) (node (lf 98966516703378) (lf 8120639529) (lf 1612345848116297766) (lf 3457393)) (node (lf 88521357615255) (lf 56630151028807) (lf 16175177905) (lf 102265050841116)) (node (lf 1384489) (lf 13893165199) (lf 3162371) (lf 128655343566906))) (node (node (lf 95117487743115) (lf 92487031301390908245950482) (lf 12765570287955625000986) (lf 3359055)) (node (lf 12282159239) (lf 1414163272302936090) (lf 66528037642281) (lf 3539321)) (node (lf 53328528793625) (lf 7047159881) (lf 1099011914909499570) (lf 119857371365406)) (node (lf 1400875) (lf 15101141137) (lf 3490065) (lf 128656685744206))) (node (node (lf 87420906365067) (lf 12685058227) (lf 53332555702301) (lf 3375457)) (node (lf 50031738707987) (lf 4094074909) (lf 1630362445917470794) (lf 100065222246416)) (node (lf 123705863938193) (lf 99739700883462732043010058) (lf 2039929) (lf 14630469667)) (node (lf 7315234859) (lf 16309248211) (lf 3162407) (lf 136354475212896))))) (node (node (node (node (node (lf 286727) (lf 16643981413) (lf 286727) (lf 286727)) (lf 12684992683) (lf 1744981) (lf 3309867)) (node (lf 113810124955787) (lf 16443220149) (lf 6376087631) (lf 3539297)) (node (lf 120407194837147) (lf 12685058205) (lf 130307900334251) (lf 123154966773776)) (node (lf 319523) (lf 113813212455051) (lf 13872528070710125199416) (lf 15435874339))) (node (node (lf 10134560903) (lf 7583703085) (lf 118761350283414) (lf 3359035)) (node (lf 10403094675) (lf 12282290327) (lf 133056343859362) (lf 3457387)) (node (lf 846764701413228692) (lf 680003) (lf 16175177933) (lf 15033171992)) (node (lf 1368103) (lf 6241755149) (lf 1933500) (lf 126456051843126))) (node (node (lf 9597722763) (lf 131953274978448) (lf 16711950553) (lf 3178821)) (node (lf 17044108140551) (lf 136351858475188) (lf 127558852821190) (lf 3391859)) (node (lf 10671579287) (lf 127007486189767) (lf 1666395641519816786) (lf 126454307012636)) (node (lf 7046897705) (lf 13893214353) (lf 3285391) (lf 14630469699))) (node (node (lf 2080514063) (lf 6863008549520194945170) (lf 120410617757850) (lf 3293523)) (node (lf 1269787) (lf 103916399648939) (lf 132506789404873) (lf 3383707)) (node (lf 2214830105) (lf 1908937) (lf 13724904574675183108148) (lf 131951999451166)) (node (lf 7181131819) (lf 1080977173958426768) (lf 3408159) (lf 14630559834)))) (node (node (node (node (lf 1335431) (lf 136354877866086) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 14564368595) (lf 3457327)) (node (lf 1187857) (lf 31339772796951) (lf 12987084341976450695256) (lf 3359079)) (node (lf 120407194820755) (lf 1532063) (lf 129758144315562) (lf 131951059927056)) (node (lf 1368227) (lf 129207314800843) (lf 136905641238713) (lf 16107044899))) (node (node (lf 13355835527) (lf 925745) (lf 14094483606) (lf 3506491)) (node (lf 12013723795) (lf 3825655849) (lf 893029) (lf 3244397)) (node (lf 1302559) (lf 827477) (lf 1974385) (lf 16107044888)) (node (lf 3691307015) (lf 1679501) (lf 25636634718) (lf 136351656640566))) (node (node (lf 11476787339) (lf 63225878454323) (lf 1117015867454554312) (lf 3342661)) (node (lf 30238650327047) (lf 33539064487979) (lf 127558852591782) (lf 3277173)) (node (lf 1318945) (lf 13893165191) (lf 134706483716307) (lf 136349911810076)) (node (lf 15637749927) (lf 16175079631) (lf 3449251) (lf 16107044931))) (node (node (lf 43432789794827) (lf 1482805) (lf 120410617757850) (lf 3391835)) (node (lf 32437539397643) (lf 12550758555) (lf 136905372803273) (lf 3506559)) (node (lf 2214797329) (lf 1663051) (lf 136905641320629) (lf 12215148598)) (node (lf 129205167038635) (lf 63227623530515) (lf 3522847) (lf 133055537627226)))) (node (node (node (node (lf 89070240874630) (lf 133057014022256) (lf 89070240874630) (lf 89070240874630)) (lf 3288653839) (lf 14564368533) (lf 3277107)) (node (lf 6493974569610265067656) (lf 1396146674501730326) (lf 15101272225) (lf 3506535)) (node (lf 120409073868939) (lf 4094042145) (lf 13429720636300764741676) (lf 10603446296)) (node (lf 434211) (lf 1053962173398221003) (lf 136905574121656) (lf 16643981347))) (node (node (lf 22541666230281) (lf 3288670225) (lf 66526426865689) (lf 3350935)) (node (lf 14161436819) (lf 3825639449) (lf 57731273252903) (lf 3375473)) (node (lf 10551960966121102983182) (lf 1745101) (lf 1657395039200706608) (lf 10469269532)) (node (lf 127005875314855) (lf 1504253957890424846) (lf 8657969249) (lf 123157785346106))) (node (node (lf 13624500363) (lf 63225610002451) (lf 51133398212635) (lf 3162443)) (node (lf 12282159251) (lf 11584825526706189451290) (lf 62129454243913) (lf 3375481)) (node (lf 53328528793629) (lf 1646665) (lf 134156727894226) (lf 102265185058846)) (node (lf 15637881001) (lf 15101173905) (lf 3383707) (lf 123159127523406))) (node (node (lf 5301723143) (lf 4094107701) (lf 51133398294557) (lf 3293533)) (node (lf 32437673615371) (lf 4094124077) (lf 1117020816129196200) (lf 86871082516496)) (node (lf 88521357631633) (lf 58829979639883) (lf 16712114357) (lf 1335363)) (node (lf 1417261) (lf 16309199059) (lf 3260709) (lf 128657893703776)))) (node (node (node (lf 4764852231) (lf 166029477330958) (lf 14564352151) (lf 3424567)) (node (lf 5570224147) (lf 12416639143) (lf 106993846205060452603936802) (lf 3342697)) (node (lf 51131384569877) (lf 1441222253529661472) (lf 132507057873069) (lf 12482723864)) (node (lf 1417385) (lf 1679437) (lf 1121530463204868280) (lf 113261912113206))) (node (node (lf 2885804043) (lf 132503030800529) (lf 12691900403601361141784) (lf 3473729)) (node (lf 116560313360530) (lf 8120639513) (lf 1612345848116068390) (lf 3482023)) (node (lf 10805829787) (lf 56630151012359) (lf 16175145137) (lf 113260167282716)) (node (lf 3288670247) (lf 113813078204559) (lf 3187075) (lf 131953878499386))) (node (node (lf 95118293049483) (lf 92487031319405306755432466) (lf 12765570287955624935450) (lf 3457359)) (node (lf 819742003734659206) (lf 1414162721943142426) (lf 108807456308923179341512744) (lf 3187075)) (node (lf 2214846481) (lf 1646791) (lf 133605831098546) (lf 123155906297886)) (node (lf 3959791659) (lf 16174882961) (lf 3162391) (lf 131955220676686))) (node (node (lf 113809185431691) (lf 16443154611) (lf 12839352759550854397980) (lf 3440993)) (node (lf 50031738707979) (lf 11658617006051033448476) (lf 1630362445917470762) (lf 102264245534736)) (node (lf 88521290514576) (lf 99740291179273090748661770) (lf 66528306077785) (lf 14631067738)) (node (lf 4094042157) (lf 14698569875) (lf 3211559) (lf 15435874405))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128658296356966) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906218155) (lf 7852433491) (lf 3359023)) (node (lf 113810124955783) (lf 16443154581) (lf 6376087583) (lf 3162467)) (node (lf 120407060603027) (lf 12684992669) (lf 130307900137643) (lf 9664503824)) (node (lf 352291) (lf 129207314784459) (lf 13872528070710125068344) (lf 15436374118))) (node (node (lf 13355786375) (lf 401449) (lf 14497235094) (lf 3391803)) (node (lf 12013707411) (lf 828762948696850582) (lf 133056612294818) (lf 3506539)) (node (lf 846764701413228684) (lf 811075) (lf 16175177901) (lf 827416)) (node (lf 3691323431) (lf 1679563) (lf 16376496316) (lf 128655075131446))) (node (node (lf 10403029131) (lf 1466419) (lf 16711885001) (lf 3195205)) (node (lf 30238650343447) (lf 136351858475176) (lf 127558852821158) (lf 3424627)) (node (lf 10671579279) (lf 15503794375) (lf 1666395641519816754) (lf 128653330300956)) (node (lf 89464347826477860678582280) (lf 15101190345) (lf 3293443) (lf 15033172035))) (node (node (lf 43432789811215) (lf 8929061901273753084066) (lf 14698561690) (lf 3342675)) (node (lf 17044376608787) (lf 103916399648923) (lf 132506789404841) (lf 3408255)) (node (lf 53328528777241) (lf 1646729) (lf 13724918087123332661300) (lf 133051511095326)) (node (lf 7181000715) (lf 1080987069563076752) (lf 3440927) (lf 126458467762266)))) (node (node (node (node (lf 1204363) (lf 131957099724906) (lf 1204363) (lf 1204363)) (lf 15906349229) (lf 16443416787) (lf 3506479)) (node (lf 26940249612303) (lf 31339772698647) (lf 106390194929471084095537184) (lf 3408231)) (node (lf 120407194820747) (lf 1499295) (lf 129207784521898) (lf 133050571571216)) (node (lf 1400995) (lf 120410416439435) (lf 136905641107641) (lf 16107462768))) (node (node (lf 11208417415) (lf 7583703057) (lf 1777753) (lf 3522875)) (node (lf 14161207443) (lf 3825655833) (lf 958565) (lf 3309933)) (node (lf 18144022421519) (lf 11953940565911115726914) (lf 62129722695729) (lf 16241279000)) (node (lf 6912663591) (lf 1695823) (lf 8658034801) (lf 12482797626))) (node (node (lf 13624270987) (lf 63225475784723) (lf 1794139) (lf 3162439)) (node (lf 10256524826167014998022) (lf 33539064487963) (lf 127008761233574) (lf 3309941)) (node (lf 18144022470681) (lf 127007486173319) (lf 134706483716275) (lf 10603487262)) (node (lf 12416589993) (lf 15101190289) (lf 3482023) (lf 16241279043))) (node (node (lf 5301723147) (lf 3825639475) (lf 53332555817045) (lf 3440987)) (node (lf 50031738724379) (lf 846779546229620890) (lf 136905372803241) (lf 3539327)) (node (lf 53328528744465) (lf 50033081294923) (lf 16443662549) (lf 12482723875)) (node (lf 129204227498123) (lf 63228026183699) (lf 3178789) (lf 136354072559706)))) (node (node (node (node (lf 1105927) (lf 136355548954736) (lf 1105927) (lf 1105927)) (lf 2886000655) (lf 16443416725) (lf 3309875)) (node (lf 1204243) (lf 1396146124410372118) (lf 15101264032) (lf 3539303)) (node (lf 6862900449933387776138) (lf 3825606689) (lf 13429734148748914294828) (lf 286744)) (node (lf 10773348927599370633250) (lf 981897982156300426) (lf 136905573990584) (lf 16644333688))) (node (node (lf 109962438189190) (lf 7583703081) (lf 66526963769417) (lf 3375425)) (node (lf 7748434236364146507923) (lf 8120639541) (lf 56631493189671) (lf 3408241)) (node (lf 10551960966121102950414) (lf 14228750536) (lf 1657395039200673840) (lf 10940022812)) (node (lf 127005875298439) (lf 12322848423038629232654) (lf 1056881) (lf 12483076154))) (node (node (lf 7453250302387237781643) (lf 63225878437907) (lf 50033349713947) (lf 3244363)) (node (lf 10671546503) (lf 1414163272303001642) (lf 62129454243881) (lf 3424633)) (node (lf 18144022437905) (lf 5973286983) (lf 134156727894194) (lf 10603749406)) (node (lf 15637749897) (lf 16174915729) (lf 3162383) (lf 13825253454))) (node (node (lf 5301854223) (lf 7852236853) (lf 51133398229021) (lf 3342685)) (node (lf 50029859659787) (lf 4094124061) (lf 1117024664621220008) (lf 9663963152)) (node (lf 123705863954589) (lf 50033081278475) (lf 16443416757) (lf 13825064995)) (node (lf 3288703019) (lf 14295916691) (lf 3309861) (lf 131956428636256)))) (node (node (node (lf 2617434119) (lf 166029074677774) (lf 14564253847) (lf 3473719)) (node (lf 3422773267) (lf 12416639127) (lf 106994141370980030466244642) (lf 3359083)) (node (lf 103914654638235) (lf 1441222253261226016) (lf 15906726093) (lf 548888)) (node (lf 1482921) (lf 6241755211) (lf 1999084) (lf 119858981978166))) (node (node (lf 5033287691) (lf 97318323159184) (lf 15101272277) (lf 3506497)) (node (lf 1237015) (lf 136901614297269) (lf 1612345298024710182) (lf 3506545)) (node (lf 10805829783) (lf 12027628456416746422278) (lf 132506990739632) (lf 119857237147676)) (node (lf 3825541159) (lf 113813011087502) (lf 3195139) (lf 133053390143546))) (node (node (lf 95118293082253) (lf 133602945179827) (lf 12765570287405265141786) (lf 3490127)) (node (lf 48932092846103) (lf 12685107379) (lf 108807751456828358694338600) (lf 3219847)) (node (lf 53328528793617) (lf 14564270279) (lf 2007157) (lf 10604027934)) (node (lf 7181017131) (lf 16175079569) (lf 3211543) (lf 133054732320846))) (node (node (lf 87420906365063) (lf 12685090997) (lf 6510338139) (lf 3473761)) (node (lf 87421711769747) (lf 12685107381) (lf 1630362445917274154) (lf 9664225296)) (node (lf 123156108132508) (lf 99740291233316286277107722) (lf 66528306077753) (lf 15033172003)) (node (lf 7315267629) (lf 16309182611) (lf 3457321) (lf 15704342629))))) (node (node (node (node (node (lf 1138823) (lf 131956831289446) (lf 1138823) (lf 1138823)) (lf 12685025453) (lf 6241853525) (lf 3408175)) (node (lf 711647915559436422) (lf 1499191) (lf 6375989279) (lf 3309923)) (node (lf 120407060603019) (lf 851282596235411612) (lf 129758144512202) (lf 126453501706256)) (node (lf 417827) (lf 120410282221707) (lf 13872528070709319761976) (lf 15704342563))) (node (node (lf 10134610055) (lf 7583703081) (lf 118761350283414) (lf 3440955)) (node (lf 14161191059) (lf 1515577) (lf 827491) (lf 3539307)) (node (lf 846763051944411276) (lf 598083) (lf 15906480301) (lf 15435874328)) (node (lf 6912548903) (lf 15906480331) (lf 16376496316) (lf 131953610063926))) (node (node (lf 13624254603) (lf 32439284441139) (lf 136904298930389) (lf 3227973)) (node (lf 30238247673863) (lf 136351858458792) (lf 1044962122311188646) (lf 3473779)) (node (lf 10671546511) (lf 13490512007) (lf 1666395641519685682) (lf 131951865233436)) (node (lf 11879653543) (lf 16174932169) (lf 3326211) (lf 15435874371))) (node (node (lf 5301739535) (lf 8929043885775664726162) (lf 14698496154) (lf 3211609)) (node (lf 32437673631771) (lf 12550824107) (lf 136904835915977) (lf 3441023)) (node (lf 2214830097) (lf 15638143177) (lf 16712114419) (lf 136350046027806)) (node (lf 58827831861259) (lf 1728595) (lf 3473695) (lf 128657491050586)))) (node (node (node (node (lf 1335435) (lf 133056611369066) (lf 1335435) (lf 1335435)) (lf 3288686631) (lf 14295916693) (lf 3522863)) (node (lf 10035244966473436856328) (lf 1396146674501828646) (lf 12987084341976450695200) (lf 3424615)) (node (lf 120409073901723) (lf 12483739806) (lf 1941613) (lf 136349106503696)) (node (lf 1466531) (lf 129206509461643) (lf 136904835801273) (lf 16241279011))) (node (node (lf 13355901063) (lf 7583703085) (lf 66526963769429) (lf 3277117)) (node (lf 12013756563) (lf 8120639543) (lf 1892455) (lf 3342701)) (node (lf 17044242358287) (lf 1679561) (lf 1657395039200706664) (lf 16643981336)) (node (lf 6912532487) (lf 1504253957890457670) (lf 8658034785) (lf 113262180548666))) (node (node (lf 11476885643) (lf 32439284424723) (lf 51133398278219) (lf 3211591)) (node (lf 10256632912558071889926) (lf 33539064422427) (lf 1908841) (lf 3342709)) (node (lf 18144022470673) (lf 15503777927) (lf 134706483585203) (lf 10940039198)) (node (lf 15637815465) (lf 16174932113) (lf 3514795) (lf 16643981379))) (node (node (lf 2080497671) (lf 4094074931) (lf 53332555817037) (lf 3490139)) (node (lf 32437673615379) (lf 1548349) (lf 136904835670185) (lf 9663873040)) (node (lf 6509830169) (lf 58829174317131) (lf 16443662517) (lf 12483584058)) (node (lf 837764100167843978) (lf 12470404363979179180050) (lf 3195173) (lf 15033213024)))) (node (node (node (node (lf 1543626759) (lf 136355683172466) (lf 1543626759) (lf 1543626759)) (lf 166029477363750) (lf 1098997070630109332) (lf 3359031)) (node (lf 1812127763) (lf 12416639155) (lf 1859683) (lf 3178857)) (node (lf 8043618172539877081226) (lf 1441222253529727024) (lf 16175177963) (lf 1335320)) (node (lf 1384611) (lf 1053955576194228362) (lf 1121530463204868280) (lf 102266795671606))) (node (node (lf 1138699) (lf 7583703057) (lf 53332287234073) (lf 3408193)) (node (lf 117108525670547) (lf 3825541145) (lf 1612345848116297798) (lf 3441009)) (node (lf 10551960965571011592206) (lf 1630279) (lf 16175177961) (lf 100066027552796)) (node (lf 819747502366670982) (lf 13893198023) (lf 1056865) (lf 126456320278586))) (node (node (lf 86321394720907) (lf 92484965266054652776169490) (lf 12765570287955625001034) (lf 3293515)) (node (lf 12282224791) (lf 1414163272303001626) (lf 66527500754985) (lf 3449251)) (node (lf 2214846489) (lf 7047028807) (lf 134156727763122) (lf 113260301500446)) (node (lf 8560118009301034123400) (lf 16175079625) (lf 3211535) (lf 126457662455886))) (node (node (lf 81605370651179753903570950) (lf 12416622771) (lf 53332555767837) (lf 3318163)) (node (lf 50031738740763) (lf 33539064504349) (lf 1925227) (lf 10939924496)) (node (lf 123705863954577) (lf 58829979607051) (lf 1117027414004367540) (lf 13825761358)) (node (lf 4094009387) (lf 133605361361107) (lf 3326245) (lf 133055940280416)))) (node (node (node (lf 4764917767) (lf 1450033) (lf 14161600663) (lf 3506487)) (node (lf 5570256915) (lf 101717107859607) (lf 133606435250403) (lf 3391851)) (node (lf 103914386186389) (lf 581699) (lf 15906726061) (lf 13825064984)) (node (lf 1482925) (lf 7315497035) (lf 16376496316) (lf 123157516910646))) (node (node (lf 2885902347) (lf 131953275011240) (lf 16711885013) (lf 3522881)) (node (lf 17044108140563) (lf 136901614297257) (lf 128108608643271) (lf 3539313)) (node (lf 10805829775) (lf 12027736542807803314182) (lf 1990771) (lf 123155772080156)) (node (lf 3825606697) (lf 15101190349) (lf 3227907) (lf 136351925076026))) (node (node (lf 112710479126669) (lf 133603213615283) (lf 120410684874907) (lf 3539279)) (node (lf 48932092846089) (lf 12685107371) (lf 108807751488355205353373736) (lf 3416479)) (node (lf 6509830175) (lf 15638012103) (lf 66528306159701) (lf 126454441230366)) (node (lf 58827831877675) (lf 1080987069697327304) (lf 3424537) (lf 136353267253326))) (node (node (lf 113809185431687) (lf 16443187381) (lf 6510338127) (lf 3490145)) (node (lf 87421711769739) (lf 12685107373) (lf 1630361895557480490) (lf 113259361976336)) (node (lf 123156108132496) (lf 120410416455883) (lf 66527500640313) (lf 15033720928)) (node (lf 7315365933) (lf 133605361344659) (lf 3162411) (lf 16107044965))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c0a40cc3f90841 0x12ac289481b845a 0x207e23f83ae903b 0x208618f8325096d) (w 0x208e0c181890971 0xef2412c3610669 0xcdc210482786b6 0x20ae11585349053)) (q (w 0x1782416c6e30d15 0x20be31a85e18dc6 0x1b5c30448318262 0x1fc426887f88c13) (w 0x20d621c87269067 0x1caa41bc6e30c69 0x20e640a87f50872 0x57c41dc0f70261))) (q (q (w 0x1fb43b387bf08fa 0x20fe0258086907b 0x1fc231fc5d10c7d 0x18f241ac80b106a) (w 0x21062f4831d0b9e 0x18e4421c6d70da9 0x211e11b831c908b 0x130a424c0f70f65)) (q (w 0x1b8c302484b893e 0x1b5436b867a909b 0x124236ac4910cf7 0x19e2427c15f0902) (w 0x1b842d548518bc2 0x1b8c36948538ba6 0x215e37186e090ab 0x124442cc5ab0cf2)))) (q (q (q (w 0x188e371862290b7 0x12f442ec5cd0d21 0x215e42b86d290bf 0x20dc30248618b56) (w 0x215642a86168c0b 0x13d2431c38b08c1 0xe9441248658396 0x21a637186b290cf)) (q (w 0x21ae1e183c90669 0x1422436c5d10bd5 0x1b44355486f83b2 0x65428985f110e3) (w 0x144c438864690e7 0x1a042ec4513865a 0x21c60d682168bb3 0xc7243ac84d0d65))) (q (q (w 0x1bac2d548778456 0x16ac2e886ec8dd7 0x1aec2f345eb8bd6 0xbd43a348798c16) (w 0x21f607b813290f7 0x119a43fc8670779 0x134441548818092 0x11f424087589057)) (q (w 0x1f84242875a9107 0x78c10c48839106 0x1c0a443c753110b 0x14d2444c15f02b6) (w 0xc74248888b8afe 0x223631a86790d66 0x9642f686db0c21 0xabc1474611832a))))) (q (q (q (q (w 0x89c26c8530911f 0xd6c1b0842889b3 0x1a2e434868a9123 0xd6c1a883c10669) (w 0x225643c81329127 0x225e0ac80c50269 0x167a44cc27704c5 0x18d244dc203040a)) (q (w 0x102c433489d8c46 0x119c2328495113f 0x228e2b385569143 0x19fa452c5170a0d) (w 0x22a631e88a78d02 0x1d6a32dc6bb0cb5 0x16dc39148ab8b6e 0x1976340865c915b))) (q (q (w 0x172c30d460d8c1a 0x22be428848e8b97 0x19a633c86e30cd1 0x1eca458c6df0c49) (w 0x16dc3f048b38b6e 0x1dee3bd8012916b 0x4a45bc77f0025 0x1724325476f8ede)) (q (w 0x16aa45cc5f7065a 0xdfc23346e78dce 0x1dec04187d09177 0x22fe2e6860a917b) (w 0x1f4a460c63b0436 0xa4a461c8b70106 0xefc19a48c5854e 0x23263718616918f)))) (q (q (q (w 0x1612465c8550525 0x232431a48cd908a 0x1182468c293119f 0x172c2f248d390ce) (w 0x14d42e886be91ab 0x1dae3b5801291af 0x16ac30586bb0dd1 0x183a46cc21b0c17)) (q (w 0x237610d88db8ba2 0x1fe22e7c5cf0bd1 0x237e3cf85e9855e 0x17cc12d85c30c25) (w 0x2386321832c8b87 0x17260ca85c90bed 0x11922fbc38d08cd 0x159c2ca48e3815a))) (q (q (w 0x239e1fd842491cb 0x1552474c8b10c31 0x127c28448eb8ace 0x1966371865891db) (w 0x1b7c33548ef8cf2 0x23ce2d8876691e3 0x15c427583d10669 0x23de2b3859091eb)) (q (w 0xecc47cc65b0bcd 0x16dc2d887f891f7 0x1826304861a91fb 0x1b8230dc38d08c1) (w 0x1b862d5831b106e 0x20de3db82f50e85 0x23fe3b384850fd9 0x24063b384870fbd)))))) (q (q (q (q (q (w 0x14d2420c8410269 0x1ddc009468b8d16 0x1fc4240875e8eef 0x241624c87609207) (w 0x12643f949078eca 0x241c24087f71213 0x1dfc240874e9217 0x1cfc07487e08eff)) (q (w 0x86c43c8134921b 0x14f41b184f2921f 0x24462f5813489e7 0xef41b083a507c9) (w 0x24562e686b89227 0x142c25249178a6a 0x834285491980a2 0xccc1f2491b8406))) (q (q (w 0x1b8c34e43e58662 0x247e0f182d8923b 0xb0e162819d0585 0xc72162c2290639) (w 0x24862d482291182 0x189c491c6d70d89 0xef41d28398924b 0x1a76434869c924f)) (q (w 0x8f2360c6e30d81 0x6b43f2423d839a 0x6b449046e38f3a 0x24a61f8833490d3) (w 0x24ae36186df0c31 0xb5a496c6d30b0d 0x1f82497c319113a 0x16e2498c7d30906)))) (q (q (q (w 0x142f689338db6 0x7740f28935832a 0x24e621c8584926f 0x87249dc6df0d85) (w 0x1b7c346493d83c6 0xabc40846c38d86 0x864302831a927f 0x16ec2dc80049283)) (q (w 0x174c30b82908b73 0x22da2ddc6d3048a 0x21542c345d38216 0x1b7c30346178526) (w 0xabc39746258c4a 0x78c3df4943855a 0x1fdc23f87dc928b 0x1e7c23f879a928f))) (q (q (w 0x252e08784649293 0x24c423e847f0fa1 0x108e19b84229263 0xcd24a6c2b10e25) (w 0x1744316494f878e 0x18b615889388ba3 0x128a49cc1ad0979 0x173430e44a38322)) (q (w 0x13c028850c92a3 0x25561c583bc92a7 0x14324abc92b0a8d 0xc724acc04b009a) (w 0x1344496495b855e 0x25761168534925b 0x13442c3495f8b52 0x258e28b850892c3))))) (q (q (q (q (w 0x1d5a2e6c5cd0c75 0x1d6a4b2c47f0902 0x25964b287d3090e 0x16724b3c8830716) (w 0xbd449749698aba 0x173435c492f8b52 0x25ae17785a08b9b 0x23a4147496d8aba)) (q (w 0x25be28b859c91d3 0x1c8a497c251125d 0x1d424b8c7130902 0x15224b9c79f0902) (w 0xab4391497584a2 0x25e62bd854292ef 0x15da3bfc77f0025 0x233c148497b8822))) (q (q (w 0x143c4b4497d8632 0x15742d0497f8a86 0x260e08884649303 0x26163f984810ec1) (w 0x18a4351c6bb0d45 0x168c141859c8c53 0xa3c4a88690930f 0x94416b4691897a)) (q (w 0x26260f184fc92a3 0x13f44c5c62905b1 0x1a7e36f869e931b 0x1dda4c7c4ff0c32) (w 0x13ea4c8c8b708fe 0x168a314c2d90c52 0x265617789938a1e 0x1b1636286d70d41)))) (q (q (q (w 0xb524cbc54309f2 0x21d410c49998ba2 0x257e116895f10eb 0x214461847d1179) (w 0xa3a45ec931075a 0x11f43d948c3835a 0x11f43f2499b8f62 0x11fc3eb499d8fe2)) (q (w 0x1b6c329499f8fe2 0x26861c5846a8ca7 0x211a4d1c4cf0b0d 0x15c42d048478b52) (w 0x8ac114870a934b 0xd0421e8334934f 0xd424d4c42b084a 0x10ac21289ab86ba))) (q (q (w 0x26be1a08428935b 0xedc21449b18882 0x26c44d483350816 0x26d61fc846a9367) (w 0xef2347c6d70d1d 0xc421549b78692 0x2a421249b9805a 0x26f61ae84249377)) (q (w 0xcd244fc89f0851 0x110419a49bf8822 0xd2c21549c1887a 0x27161ad83349387) (w 0x85a4e3c429074a 0x272614986098c12 0xcd2224c4490669 0x66c16349cb86ba))))))) (q (q (q (q (q (q (w 0x90c0cd8240858f 0x90e09d84948483 0x13e24e6c3b70841 0x4f424a49cf92fe) (w 0x274e2ae859093a3 0xa9c4eac4cf0b31 0x276613b82c093af 0x16442ca81d309e1)) (q (w 0x27760e7859893b7 0x27424efc6a309f9 0xf1446349e18816 0x21d643a853293c7) (w 0x4a307c8d70c1d 0x24cc32147178e2e 0x24d2321c32d000a 0x12e246bc247049e))) (q (q (w 0x1a2e26881ad0d16 0x24ce3ef84830fd9 0x4a345c5a90d15 0xf5c19a4197832e) (w 0x1e74241879a93cb 0x1c7c241872093cf 0x27ae24b855493d3 0x125245cc8b90329)) (q (w 0xbbc2d149ed86c2 0x27c6208859c93df 0x8ac0d686090529 0x1fca304c7f50f3e) (w 0xef24f9c7d908fe 0x27d6041814900a2 0x109235ec6810d79 0xe1423349f787f2)))) (q (q (q (w 0x27ee1fb846493f3 0x27f62c881d30b29 0xc724dec9bd0855 0x1be2467c291119e) (w 0x170c0ca49ff80c6 0x28061fc84608b87 0x280e05782e50229 0x178a502c4c10945)) (q (w 0x215c2c246df8dbe 0x216424648578b56 0x115c47886e4940f 0xdd43214a098b56) (w 0xd6c265437586da 0x127c2a9464386c6 0x283622184249417 0x283e2d0820d0b39))) (q (q (w 0x11942308051072d 0xa4446a81349423 0x16c446683189427 0x12540bc83e2919b) (w 0x152250ac3330662 0x19aa50bc4ff05a2 0x1ba42d5466b8dbe 0x1122374c6bb0dbf)) (q (w 0xf444f24449888e 0xdcc074845a93cb 0x19bc34086ea9433 0x214642884909437) (w 0x134421c86d50b0d 0xcd41f883948dab 0x1bbc0a78710943b 0x287e1a4842a829f))))) (q (q (q (q (w 0xe04510c51d0a0d 0x19fe35e867e9447 0x1af624888ef075d 0x1312428c8510261) (w 0x20ea477c1b309ca 0x1b942d54a258bd6 0x192e325832c8dcb 0x4c2513c2a10849)) (q (w 0x14dc2c84a298bd6 0x1ae637486b89457 0xb6c374c5d10dd9 0x19043104a2d8b56) (w 0x16ac14886ed0c43 0x108401784248c83 0x28be0b78a06805f 0xd2c518c0270779))) (q (q (w 0x188414a4a339386 0xbc1a88420946b 0x28e615f8598946f 0xcd251dc44313b5) (w 0x134425b4a3d8a3a 0x13140e48598947f 0x6cc2624a4189d2 0x9742aa4a4389d2)) (q (w 0x191c1964a458ad6 0x291e1a684cc8c8f 0x219626188650999 0x1672524c4e10b21) (w 0xdac2854a4b8ace 0xe142304a4d83b2 0x294607b82da949f 0xcb2529c44b0841)))) (q (q (q (w 0x21842c346498c92 0x160633d858090c3 0x19ba33dc443146d 0x1ba42d5466f8d02) (w 0x1ba60a184648d03 0xe52340c68105ad 0x2956284850700a6 0x7ba52bc56d0b39)) (q (w 0x1082171c2e30406 0x1940994a598692 0x2976156831c94b7 0x23ee03288fb0265) (w 0x9a2250c1910941 0x62c0db4269831e 0x12960c884a4836f 0x7ba133c18f04cd))) (q (q (w 0x6340f841ef831a 0x9960c7826483e3 0x2262131c18f04c5 0x22f44414899831e) (w 0xb8e0c782e2917b 0x158a26dc4a909b5 0x16dc4274563895a 0xcfe18f833e909f)) (q (w 0xdea1bec32106f9 0xc841bc437b8642 0x7a60c281e886f3 0x137a26ec4a909b9) (w 0x12b42b244df8952 0x96e0c3825a8acb 0x95a12cc18704b1 0x12ac28a4257830e)))))) (q (q (q (q (q (w 0xfbe19183ee8a2b 0xcf20d8c1830361 0x62424d433d863e 0x12760c4849c8937) (w 0x18b244bc481112d 0x121441d462d8b5e 0x13662d684d89077 0x2462308c1870c21)) (q (w 0x61449b49198322 0xdd61908374926f 0x214235ec47f0d79 0x121c47d48518902) (w 0x1b562d786d491f7 0x12446c5b11119 0x171c00245c58b8a 0x16f62de80048b8f))) (q (q (w 0x122dfc5bf0009 0x17b40ca40058b82 0x17b62f781948b83 0x6522f7c5f10329) (w 0x17d40ca45f18be6 0x7162fe81c4832b 0x16aa196c6450659 0x1b5c2ef45ab8dda)) (q (w 0x71635d81c48bbf 0x19322f9c6db0d09 0x1b6c2ea45f58db6 0x176e36d85da8bab) (w 0x17fa2fcc6db0bf1 0x1b742de45fd8db6 0x17b636e85ec8b7b 0x16fa196c6dd0659)))) (q (q (q (w 0x1b442f745bf8da2 0x17fe36886468bdf 0x17c2002c6b10009 0x19dc32b45f18d62) (w 0x191e33b86628c8b 0x1712326c6770ce5 0x19dc32445c58cee 0x18c631986308c93)) (q (w 0x4a2e3c6330b8d 0x644009418b8316 0x6060c080128323 0x4a0c6c18d0025) (w 0x664009418f831e 0x18ce3b980128333 0x4a32bc7810025 0x1e1400946638e9e))) (q (q (w 0x19de3c880128ce7 0x4a342c78d0025 0x1e5400946b18e6a 0x1b463c480128d77) (w 0x682009c6f70025 0x3c0d0400b8016 0x4600881a0801f 0x12720d0c3250935)) (q (w 0x129c0d0449b864a 0x126e253849a8343 0x246224ec5ad1055 0xa6444c46d7809e) (w 0x1b6e18885828533 0x63a36eca2b0b39 0xc62376c00f0016 0xbd418c46f792d6))))) (q (q (q (q (w 0x1d3e291859c8e6b 0x14ca3b9c8530c69 0x18523c0c31b0b9a 0xe1c23347858b8a) (w 0x1e3631082908f13 0x1e462aa840d0ab5 0x1e561da88f90265 0x14a2415c2370a65)) (q (w 0x24662ce85a1041a 0x14ca52fc13b08c9 0x15a45244a618456 0x29963b9831c94c7) (w 0x522533c5c70d11 0x9144f54a69817a 0x29ae34f84f893d7 0x29b62ae82ef1199))) (q (q (w 0x29be07183e708c9 0x10aa538c3a508c1 0x18fc18c4a73869e 0x29de3b9831894eb) (w 0x150a53cc0bd0851 0x24ec2a14a7b8aba 0x29fe28b8a5494fb 0x2a062f6869909b5)) (q (w 0x5ea541ca670341 0xa742ca4a85823a 0x2a262b88918950f 0x1672545c0e308cd) (w 0xdac2304a8d8ae2 0x2a461f38424951f 0x173618e85cd0a69 0x15da549c2830b45)))) (q (q (q (w 0x248c3364a958506 0x49405180ba8cdb 0xac21540a38252 0x167454a85a2952f) (w 0x13e40fc8514952b 0x28261b98a089533 0x152254dc49909f1 0xccc2254a9d892e)) (q (w 0x2a862e486ae953f 0x2a8e2ce84111529 0x1002552c16f0631 0x2a9e2148421015a) (w 0x2aa61a284e30985 0x2aae1988345154d 0x14f2556c3450985 0x6d42664aaf86c6))) (q (q (w 0x127c2834ab1869e 0x2ad61f985529567 0x2ad20d9c1b30995 0x15bc2aa4ab58ada) (w 0x148c5084ab784ba 0xe741d74ab98a2e 0x2af61d383969577 0x41c55fc39108cd)) (q (w 0x2b0e14582569583 0x19c62ff867108f5 0xfba562c4970985 0x2b1e2a285430142) (w 0x2b2628c83850a0d 0x112a539c0d914e5 0x10ac208844b86ba 0x13e2565c0d30aae)))))))) (q (q (q (q (q (q (q (w 0x1a6a566c3a1073a 0x80c0f74acf8b92 0x2b4e0898abe95a3 0x2b56233804f0a19) (w 0xd7c2624ad78722 0xb842d14ad9899a 0x2b6e1a7842885c3 0x2a7a56ec3470669)) (q (w 0xd6c2104a9f865e 0x1552570c36115bf 0xc72571c56f04be 0x10f424a4ae58c6a) (w 0xd6c5534ae793ca 0x2f45484ae98662 0x2bb61f3854695d7 0x2a52577c36b08cd))) (q (q (w 0x2a52578c3a90666 0x25b418c4af38a46 0x2b6a57bc85715eb 0x3542144af981aa) (w 0x216642c848e95f7 0x6da57ec2550a8d 0xdac4e74aff8062 0x273e232846707ce)) (q (w 0x2bfe2628aff0985 0x2c061a284450851 0x29042cc829b15fd 0xe1419a429b898a) (w 0x2c1628c85069607 0x2c1e222843f0669 0x1434290804f03dd 0x139c26145218a0e)))) (q (q (q (w 0x2ab62738aac9613 0x168a585c0d915b5 0x119248dc51f1236 0x10345084b0d820a) (w 0x2c46270829a961f 0xb40e4829f036d 0x164a264c4290992 0x1662589c573057a)) (q (w 0xe1451044c98992 0x2c5e17f85a2962b 0x2c662b982fd0b41 0xb8258dc02d01b5) (w 0x150a58ec9f90a3a 0x210258fc6e71246 0xaf42ca4b2180ca 0x147c18285a29647))) (q (q (w 0x2c9e2748a38964b 0x13b429e81cd0b31 0x1b92595c5171653 0x14742ce4b2d9276) (w 0x2cc62c48b07165f 0x156a591c56b1645 0x143c2cf4b3387fe 0x2cde0628130966b)) (q (w 0x2c1c59cc3a708c1 0x292a59dca4b07f2 0xfdc59ec3350a46 0x2d0600380da967f) (w 0x218a5a1c3490985 0xb7c0f74b458816 0x2d261c08334968f 0x276a5a5c20503dd))))) (q (q (q (q (w 0x2d3e19a8b4d8ae2 0xef25a6c3311699 0x9c42b24b5180f6 0xcd25a9c5430a92) (w 0x10344314b558ae2 0x2a26544833496af 0x2a52546ca8d0669 0x2a9a5acc3350a3a)) (q (w 0x2c125adc3310682 0xedc2304b058702 0x135c0d484b896bb 0x2d7e13686108353) (w 0x2d861fe80d30849 0x10925b1c3c1129d 0x27c419a4b6587fa 0xef25b3c51706c2))) (q (q (w 0x184c12b4b6986d6 0x2db633f849096d7 0xef25b7c4e11685 0x6d45234b71869a) (w 0x2dce0da84ca948f 0x132a1ffc3ff1619 0x1002586c1b5069a 0x2b452c4b758816)) (q (w 0x29625bbc3490852 0x287a5bcc40d0822 0x16525bdc0b10152 0xd9c432429f853e) (w 0x16042484b7d8986 0x2dfe177831a8b03 0x2bca5c0c55d0a8d 0xd0c5844af38666)))) (q (q (q (w 0x2c26152830e8687 0x164a5c1c3a90669 0x168a5c2c4e9057e 0x7dc2e44b7f96fe) (w 0x2e261998528970f 0x14d25c5c8a70921 0x3f40a4467f8cfe 0x24b6429892c971b)) (q (w 0x16825c7c5730b29 0x3145094b918ae6 0x15c429b859c9727 0x19743524b9593ca) (w 0x15c45ca8590972f 0x2e662e882d8972b 0x11225cdc6210525 0x3b422c4b9d877e))) (q (q (w 0x219624f8864973f 0x2e8601680ad0315 0x7a25d1c34b0851 0x1c625d2c5c10bfa) (w 0x1c625d3c7ab0872 0xeec2354ba982d6 0x1eaa5d5c3fb0856 0x59438c4bad8576)) (q (w 0x2ec624f850c975f 0x270c1a5845f0779 0x10a4205887e9767 0x2ede4e1834b176b) (w 0x8625dcc3730f39 0x3cc2e34bbb8c0a 0x8942e04bbd81de 0x3d42e24bbf8442)))))) (q (q (q (q (q (w 0xacc18c4bc181e2 0x8940ca4bc385e2 0x3c3b54bc58442 0x154a5e3c00b0022) (w 0x168a5e4c4110816 0x127c5e44bcb8602 0x2da60308b68979b 0x16825e7c3a90a15)) (q (w 0x14fc5024bd184f2 0x119c0588460940b 0x2f5618185a097a7 0xe525ebc44713c9) (w 0x1baa5ecc509074e 0x82c2d14bdb8b6e 0xd9c19a420b840e 0x3a4242813297bb))) (q (q (w 0x2f8643184a097bf 0x2f8e0718165125d 0x21fc5f2c50f13e1 0xa4430e86a309f2) (w 0xd2c4e180bd004e 0x2f8c39881050efe 0x117c1c6836b04a2 0x25c458387670562)) (q (w 0x1204441896506fe 0x2f8e4b389850932 0x18845f3c1ad0525 0x2a8c28784f90d4e) (w 0x260c3bf89c3017a 0x14fc24c8be30ea6 0x261422f838d06d6 0x2c1c3b382b112ce)))) (q (q (q (w 0x220c4b2837f12e2 0x2f43c64be38902 0x1dfc31689c30db2 0x154c12280af0aba) (w 0x12845f187650ab6 0x117c1c68967095e 0x25c458387670562 0x1204441896506fe)) (q (w 0x161c2dd85568c5b 0x21fc25284cf0822 0x26e401384cd0996 0x2dec1a480bd0efe) (w 0xac4316875f143e 0x117c583876712e2 0x16a44b3837f071a 0x10b4240888312ca))) (q (q (w 0x1d8c0ec895e8b77 0x133c1e083a90a16 0x132c3798335094a 0xfe41f88891099a) (w 0x28cc013802900fe 0xef403080490efe 0x220c4b28b7b0692 0x22445c1462d8902)) (q (w 0xc244b946d98a0e 0x8b4443821b035a 0xcd437983c10ec6 0xef4448806100fe) (w 0x128c36c89851206 0x270c1f8862d07f2 0x259444184810696 0x257e4b485428f1b))))) (q (q (q (q (w 0x1b644858be38d92 0x1e3448184a311b6 0xcd423383a90c5a 0xfe41f887651122) (w 0x220c4b289c307ce 0xbbc16c478d8eb6 0x2f8e5f185a30ba2 0x11825aecb5d0855)) (q (w 0x2fae19a8be987e2 0x3644b94bed9106 0x2fbe05485bb0efe 0xe341db842108ca) (w 0x1d6c4b28b5d17da 0xf24441833507e2 0x1dfa5aec9650786 0x2fc62318bed8152))) (q (q (w 0x2fce06980d90efd 0x2fd634f893b139d 0xe342108bef0855 0x13fa5f7c9651106) (w 0x12dc346869f03c6 0x128455a890b09a2 0x2fc2346c985095e 0x28ce44189651466)) (q (w 0xe341de804908c5 0x1b0e361854288c7 0x1e325f8c55d0b2d 0xd045c1478d804e) (w 0x2fde4b389650a0e 0xef4013804b0efd 0x128c2868bf70db2 0x218c1fd83f907e2)))) (q (q (q (w 0x2fe6441896512ce 0x1e34440c8810efd 0x220c1fd8965077a 0x19562f7865497f7) (w 0xa4a5fec50f0a65 0x157415385431256 0x2f8a495c5910b32 0x78c07183e70752)) (q (w 0x261423381130ea6 0x2fe41fc890b0eca 0xfec1a5877f095e 0x25945fd8341066a) (w 0x14d25f1c88307e2 0x2dfa34ec4ff0d3a 0x16a411685330a1e 0x2dfc1e3876296ff))) (q (q (w 0x5b45fa86370d6a 0xdfc22f833512e2 0xfc43b2890b17c6 0x1bcc3ad896507f2) (w 0x2fe44c2888316ba 0x2fb42124637895e 0x11945f785bb0696 0x220c4b2861b08c2)) (q (w 0x143c17a86288b77 0x4144f881e30e62 0x1dfc48584250ea6 0xd2c55a8bf30612) (w 0x38c5f7833512e6 0x11941bf838d0b76 0x1d6c4b283c708c2 0x2fe425089851106))))))) (q (q (q (q (q (q (w 0x1d4a314c637095e 0xcd408887670d1a 0xd2c1a0877f1512 0xdac1bf8bef066e) (w 0x259430d846108ca 0x12bc5fc88830eb6 0x18a631487630c6e 0x118c5f985bb12e5)) (q (w 0x1d7c1a4875b143e 0x16ee44189650c52 0x2c1c19a8aa916f9 0xd244b3837f094a) (w 0xfe44b286290ebe 0x119a31bc88307e2 0x1d7c3ad86370c5a 0x18de2dd88830c52))) (q (q (w 0x213428586b317f9 0x2d0c116821b094a 0xf1c1b181a30ec6 0x1dfc19a804b0c86) (w 0x18b43c680611176 0x1bcc3ad85a9077a 0x18a43af834916ba 0xfc41fc83fb12ca)) (q (w 0x2b62025c8830b76 0xe3425283351742 0x10a4025896706fe 0x16ec1fc83f10c6e) (w 0x18a43af83491106 0x2e84214404b92ca 0x68c30b45bb8842 0x185e26184cd099e)))) (q (q (q (w 0x232426586d31345 0x2ac0c782911372 0x185c2528557048a 0x10fc4b887f90562) (w 0x2f443185a90822 0x118c5f98973085a 0x12c240834914b2 0x185e4b28a1f1106)) (q (w 0xac42c281a31195 0x2c1c1b387f90996 0x155c1bf855d066a 0x10b405e85a9136a) (w 0x2ac5bd8bf312e6 0x21fc013877f12e2 0xd2452c84630c2e 0x287c441804b0902))) (q (q (w 0xdfc519462992ca 0x12942618367066a 0x218c23186170c52 0x25941a48a1f14b2) (w 0x28cc21546179106 0x18a64b2888308c6 0x2f430b8be71205 0x25cc58387f90562)) (q (w 0x25c4215846317e6 0x220c4b2862906fe 0x18b6210804b0902 0x18743518be509f1) (w 0x18a41b589850c5a 0x220c431890b0842 0x219c30b890312ca 0x63a314c4210c52))))) (q (q (q (q (w 0x156c43f80ab004e 0x128423186291792 0x259443184210856 0x1182231c6171106) (w 0x220c4b2862986fe 0x18de30b8bf88c5b 0x1094055861b0efd 0x18dc2508bc90f22)) (q (w 0x185c441862d066a 0x259423183410696 0xbd44c584fe8c5b 0x38c082873f03c6) (w 0x260c232836b0f66 0x12c240888308c2 0x240c316890b130a 0x118c1a5877f0c2e))) (q (q (w 0x2594441861b12ca 0x10940278bec8c6f 0x259c5a2850d08d6 0x118c1a588830c6e) (w 0x185c31684a312ca 0x185c31483348c2f 0x259444184630682 0x181c49d895e88c7)) (q (w 0x118c1fc87f707ce 0x185e02584811106 0x78c4b983090f65 0x185c10d8219035a) (w 0x242c02584811036 0x12bc25186d9130a 0xea4030841b07f2 0x1fc22f8361066a)))) (q (q (q (w 0x21fc1fd80490efe 0x118c20c888307e2 0x236c10c461792ca 0x142c35f81d90c53) (w 0x133426784a50a6a 0x206c30b87f10996 0xcd4014807f0752 0x18402483610efe)) (q (w 0x25942d4845f10fe 0xfe41fd804b0902 0x118c20c888307e2 0x183e307821a8c2f) (w 0x118c1f8886708cd 0x1fd230bc6171106 0x12044b2861716c6 0x220c23183f10096))) (q (q (w 0xef401388808c2f 0x118c1fd862d8852 0x18de4b286171106 0x150c36485d1123d) (w 0x16742d1855d05de 0x118c1fc87f707ce 0x1ecc02584811106 0x242c23380e30226)) (q (w 0x128c3bf8bf7130a 0x18dc1a4834b1206 0xfe41fd89650752 0x220c23183f1066a) (w 0x18b231bc04b0902 0xfec4b286370682 0x18b630b888308c6 0x25cc03182ad10d1)))))) (q (q (q (q (q (w 0x190c481842917e6 0x1c0c0aa86170b76 0xd041c689710792 0x120423183f1066a) (w 0x220c4b2862d06fe 0xe941f0404b8096 0x16a4156897c88c7 0x233a316c2f50c2f)) (q (w 0x234418e4637855a 0x1b665ba84288d1b 0x63a3bfc0d5116d 0x9ec131478d8156) (w 0x22062ad85531037 0x156a441c3fb1359 0x9443fb88cb87f2 0x9ec2ad48cf848a))) (q (q (w 0x24d2468c3f90aa6 0x98c2ad490383ee 0x1c7a468c3f911a2 0x16a431b490b855a) (w 0x43408589908c6f 0x1a324afc9310096 0x3443bd468d855a 0x72c0db496581aa)) (q (w 0x24d24b3c4c3099a 0xaac17981e10356 0xc6c10c821b04e6 0x1b2431f88db063a) (w 0x9444b384970a92 0x1c043f581710452 0x204042809507fa 0x102c43f8061117a)))) (q (q (q (w 0x16a450f842907ce 0x1de43f187e10096 0x1e7449883490f86 0x93c0d585c492e3) (w 0x2f0c1488293178a 0x1a9c31f8621063a 0xe3c3f381e309fe 0x125c0b782ad06d6)) (q (w 0x259c3908037077a 0x2f406a8965028e 0xc2c3ce87b112e2 0x12c2d48349061a) (w 0x1de43f187e11262 0xf3c38049658f86 0x8ac11487e912e3 0x25f65da842a92e7))) (q (q (w 0x18d44648293017a 0x1c840b782ad063a 0xab4390498592e6 0x1c040b888691317) (w 0x16a44c280610102 0x2616186879d035a 0x2641288a670935 0x12f40f181e1002e)) (q (w 0x85c10d8293051e 0x18d442688c9105a 0x268e0d685a9063a 0xcdc3e1877912e6) (w 0xc344c5879c92e7 0x5bc390498b8096 0x26e44c589729373 0xc2c3ce87b1130a))))) (q (q (q (q (w 0x1f84498804b061a 0xb624b2c965133a 0xc6a312c2170c4a 0x1e7a4b9c2f502ce) (w 0x5ac391497792ee 0x18418689771242 0x12c49880810e06 0x1b1a4c5c96508fa)) (q (w 0xf042a487f5122e 0xd9c3fb833504a2 0x125c1f383fd099e 0x259c50f84cb0816) (w 0x6b43f8834916ee 0x1c0c114898b0346 0x1e7c49885a90102 0x11f418587b3061a))) (q (q (w 0x12c068800912ca 0x262e0b18722922f 0x1df43e289f19346 0xf3c3814a33866e) (w 0x8ac11487f514cf 0x10ac4bb8a3316bb 0x3f4058899d0e7e 0x34448b814916f6)) (q (w 0x1ecc186879f1262 0x259423e804b0616 0x270c2058428922f 0x25dc4f84a338696) (w 0x27d407f83370e7e 0xc2c3d9877d0f8a 0x245c45e814916ba 0x12c186879f1262)))) (q (q (q (w 0x1fc24f8c96508fa 0x22dc4fa89f10692 0x11f4498804b176e 0x27c648b88bd12ca) (w 0x1c0c4fac16b108d 0xcd444983c30fea 0x1fd45a6883296f7 0x8a40b589a296ff)) (q (w 0x2dfc5338bb5855a 0x217431a84bb16f6 0x6b4149861d1192 0xd241a0841d133a) (w 0x1df43e28931066e 0x35405e830b0f66 0x1e7c4f88723055a 0x259423e804b061a))) (q (q (w 0x1fd40b58a66883b 0x1ad431f8535063a 0x133c27f86a70d3e 0x1fc44b384cb092e) (w 0x2d744e481a3035a 0xdac1c787f303c6 0x1c8c156841d077a 0x27c405e80d5116e)) (q (w 0x1e7c3d98917117a 0x259423e830d0616 0x107602585a91262 0xef43fa836b0d39) (w 0x12c2d48081079e 0x8645b484fe8d3b 0xc7431a884d123a 0x133c34e870302d6))))))))) (q (q (q (q (q (q (q (q (w 0x16a426684cb092e 0x5041de469d96ba 0x1a743f9838b08ce 0x50620e804b0692) (w 0x42c45b808516e1 0x12c1c58467021a 0x174e08685d28d6b 0x1a741a683b90292)) (q (w 0x1ad43f9804b0282 0x1fc439182ad083a 0x12a0a0c1a3035a 0xc2c3d943b9861a) (w 0x50435a87f303c6 0x6b43f8841d0096 0x119a0a0c3b90f3e 0xbbc091469d8716))) (q (q (w 0xcdc4d187f0917b 0x6541de849f0556 0x17143fb838b0a1a 0x93c12382510fe6) (w 0x7640f181db03c2 0x2134311821705ae 0x1f142d4831b0c6a 0x1fe248bc77d0fde)) (q (w 0x125c3f889db0d16 0x143435a8b4516ae 0x7640f187f30716 0xf2419a86250fea) (w 0x59c38183cf0786 0x21417a8b5d122e 0x174c3d9873f002a 0x12c071810f0206)))) (q (q (q (w 0x5041dc879f083a 0x18961dc89768793 0x86c149806114d1 0x2ea345c84d1192) (w 0x1684053840f050a 0xbd439f84650246 0x1a2c31a831705de 0x12c2d48b5d0c4a)) (q (w 0x5041dc879f083a 0x12c18587b30792 0xee61fd84648283 0x12c03e8079116e) (w 0xf9c24b89748793 0x26d4235850d128e 0x132c1b38a1c8d17 0x2240158adb0856))) (q (q (w 0x1fcc345804d070a 0x1b0410c81d903c6 0x68c31a87f1109a 0x5ac490831d10d2) (w 0xc344a485a9055a 0x51c030830b0f66 0xf2438182290096 0xf260a0841d0e46)) (q (w 0x1a2c0ec85170c11 0x12643f983910a0e 0x152424b8967133e 0x94414886191276) (w 0xf9c1fc841f128e 0x264405e830b0f66 0x1c8c15680d501a2 0x1194025830d1292))))) (q (q (q (q (w 0x50420e83c90292 0x7842e243c98096 0x174418b82d9178a 0x1a5412782470c7e) (w 0x6b42d484bd0d22 0x233c47482d6849f 0x267c0d6824f092e 0x10ac19b834f12ee)) (q (w 0x25243be87ef0f8a 0xd3c2664609802a 0x1a2e0d181ad0fe2 0x125c3458977051d) (w 0x189c2e589230a92 0xfe44a3825105ae 0x1cfc17a860907ce 0x38c081895f0286))) (q (q (w 0xc2c4a487b30792 0x50420e804b061a 0x14345a585068283 0x18260a2804a8793) (w 0x267a313c3670995 0xd9c4a184cb10d2 0x119c1c28a1d160e 0x151a348c1e313e6)) (q (w 0x181c177893b1302 0x94434882191282 0x8a41f383f9128e 0x1bfc215842902e2) (w 0x1c03e80290056 0x2524030841d0b52 0x182418587af061a 0x1a460a0847f0096)))) (q (q (q (w 0x1ddc026c04d08cd 0x11fc304841d07f6 0x107423286910282 0x8a431b46098c12) (w 0x12c0a386088c6f 0x1a4606887168c13 0x19cc34ac3490999 0x644009818b10d2)) (q (w 0x214040808300c2 0x51c02546b58096 0x2140418716919f 0x2eaa474c04b0c12) (w 0x107447489178216 0x23a6467804b0c12 0x12c30489170839 0xab435a48cf919e))) (q (q (w 0x214041830d0ed6 0x233c009816d0096 0x20c040808511d2 0x18260a0804b0c12) (w 0x24ba35ac2ad0e2d 0x234433b86b502d2 0x1dac3b786b10322 0xd3c127899e8d6b)) (q (w 0x23442158497066e 0x54497894707f2 0x5a448582f51292 0x1dd44a487af0e76) (w 0x1ad45d987d50f82 0xc2c186814108fe 0x524086810301c6 0x93e0258609083a)))))) (q (q (q (q (q (w 0x1ad61c6810d08cd 0x19dc1498499131d 0x1dbc46882ad03c6 0x1dac0d681910616) (w 0xdac1c586730da2 0x62c0c883bd099a 0x107c37448cf8d6a 0x35c34880bd119e)) (q (w 0xa5235ac0d50d6a 0x15c09246e98b96 0x1cec17786ff119f 0x185e31686170c6e) (w 0x119231bc3450669 0x9444a388e987f2 0xc2c3d7816f0c2e 0x1ddc4af89490e3e))) (q (q (w 0x2f406b80d50d6a 0x11fc20e804b049e 0x5220a0c6090282 0x18240a0810b11c6) (w 0x259a0a0c41d0096 0xe2c286424f8692 0x6bc0d38934883b 0x185e24c85428c13)) (q (w 0x1bea35ac9250a8d 0x4ec02548e3845a 0x4f402549178282 0xcdc4d1491d8282) (w 0x2edc2fb87169243 0x257e390846507f6 0x1a322fec5fd0b81 0x4f40a049658456)))) (q (q (q (w 0xfec1c6876a931f 0xc342328bb708ce 0x1e7c23e879d027a 0x12c48b830d0282) (w 0x26d649d85469347 0x1c824e4c8db042d 0x1dba4f8c72308fa 0x299e5db846507f6)) (q (w 0x2edc23283f90ced 0x232414782510772 0x52c156831d0c6a 0x9441474a6794ce) (w 0x257c2fb8a6694d3 0x26124afc30b089a 0x1f843e187b11242 0x213410b81850616))) (q (q (w 0x52c2d4831d0c6a 0x24860d6804b0282 0x1dc26a80330389 0x76c12385d70b82) (w 0x1fbc3d985bd0b72 0xec490847d0f8a 0x85c10d828f030a 0x18d431d884d1192)) (q (w 0x259418e80c1018e 0x52c09585a9055a 0x6b418583ad0282 0x257c4f8804b0456) (w 0x5042d481ad0456 0x12c48b891d1346 0x19cc0c58ad88067 0xdfc1c684a5066a))))) (q (q (q (q (w 0xfe41f883fb0716 0x4f45db846508ce 0xcc02589170282 0x175e1158a5c838b) (w 0x24863cf847d0f39 0x247444fc89f143d 0x7144ce8349136e 0x227c4db40338066)) (q (w 0x106443f41c58692 0x11f43f4489f8816 0x181410b495f8fea 0xcc449895e8c0b) (w 0x227c21581c5176e 0x1fdc23e87ea930b 0x94424b85591347 0x20b414784bd048a))) (q (q (w 0x1bda2acc1ad1192 0x10444a185590c6a 0x10ac19b8985087e 0x5040a585a9113e) (w 0xc2c4cd830d1242 0x156602581c5133a 0x16a418c82ad13e1 0x1fb237bc1410296)) (q (w 0x17a615785e908fa 0x17a414782511345 0x20b425d84cf0b22 0x25ac37b86351192) (w 0xc2c4cd83f3081a 0xcdc44981ad0096 0x26742ac84250852 0xc344908bb7038a)))) (q (q (q (w 0xce019895f0096 0x156619284a71269 0x12c0a0813d0065 0x227c4d783348067) (w 0x247445d846507e2 0x10a2019c9170066 0x267a2f4c36706be 0x68c0d68497098a)) (q (w 0x119c49846f78a92 0x12c01981410276 0x1b0437b828e913f 0x189418e86351192) (w 0x9440a0814b0b52 0xc344a4830b0f66 0x25b42a346258096 0x181c458893b05aa))) (q (q (w 0x27cc34581e3042e 0xe1c1c28991094a 0xf9c31285e9066a 0xc2c3d9825107e2) (w 0x4ec23283f9128e 0xc344a489310282 0x83c16a46078096 0x2324311828f0c4b)) (q (w 0xab417a83190c6a 0x5cc391873f0d17 0x94430382290e06 0xc2c0a585a90f66) (w 0xfe44a3830d1292 0x12c0a0813b08ca 0x1a2c39d46079262 0x8a437f81730e3e))))))) (q (q (q (q (q (q (w 0xe1c3bb468b8296 0x1334554834f066a 0x24c40d181ad133e 0x1bdc485828e8def) (w 0x23243608549092e 0x18d4485831c8def 0x1f6c128868b0dee 0x227c303847f0f5e)) (q (w 0x2524185814b0b52 0x251c1f883e7061a 0x50409d846507f2 0x1a2e01989310096) (w 0x1bde0a585d70e3d 0xd3c19a87890eed 0x6b44cf84cd15b2 0x1c7c156828f0346))) (q (q (w 0x23243608549092e 0x1ebc12886f70c6a 0x252418585a908fe 0x251c1f883e7061a) (w 0x50409d846507f2 0xcc025868b1262 0x1a2c30384668d17 0x24c40a0804b0276)) (q (w 0x42c1dc46078066 0x24c402586070d17 0xce025898f0066 0x16544fe827d0581) (w 0x109401589aa8c0f 0xac26646f78856 0xd14214489f8052 0xeee1dd83c8922f)))) (q (q (q (w 0xca48ec93b0a91 0xce0a0804b027e 0x1e7a025c10308cd 0x6b43f84141861a) (w 0x24c64fd83349243 0x12524a3c4e10989 0x9443164949973a 0x257e24c87e68c5b)) (q (w 0x211a4b6c5710b29 0xf2c01948478c7e 0x263e24c8544930b 0xb9c284851f0dd9) (w 0x16544fe889904ee 0x266e16e85a09323 0x164a4cec5670aaa 0x26444ce889917ba))) (q (q (w 0x159c2aa85530166 0x147c17f859e9323 0x27f444c82770dda 0x2f244c8499d8b2a) (w 0x154c0598b2f133a 0x14324c8c5670aaa 0x1bca4cec509074e 0x1bfa4cfc06700ea)) (q (w 0x267e4cf875700c6 0x24424d1c4430065 0x24843cf49ab80ea 0x1d5c073873a9243) (w 0x39c3a349af8f5e 0x14224f8c7bb0ec6 0x16cc29749f38a36 0xd841b1859693f7))))) (q (q (q (q (w 0x26664cc85aa8b2f 0x2976007800b0ced 0x44005800f0cc5 0x2d2e24f84cc94cf) (w 0x13ca5b4c51f0a11 0x10e43884b718a36 0x10e43904b7b8e96 0x5b436a4b7f8fda)) (q (w 0x2e7628b853c82db 0xec25d5c373075d 0xeac0944bb386e6 0x2f8e1fe89ac97bb) (w 0x27025f2c3f50669 0x159c2cf43a7874e 0x2fb624c87a297cf 0x2fbe212802f01b5))) (q (q (w 0x2fce1e983d90669 0xf825fac4390e25 0x13442984bf78666 0x2b0a5fdc22b17f3) (w 0x1702561c26d0132 0x2de45b14bfd8bea 0x145c549896e96f3 0x2ffe270853c9527)) (q (w 0x2aba600c5250b45 0x300e2928c01040e 0x25040f1891b0ec1 0xbbc3ad84630b6e) (w 0x1cc40b382ff0ea6 0x1bcc114899f060a 0x30162928c030b46 0x2dc429e84bf0841)))) (q (q (q (w 0x25040f1876113e6 0x1044206857111e6 0x8a460289e50b3a 0x80c177819b133e) (w 0x59c17f8753040e 0x168c18287310de6 0x19741d849f38a4a 0x2dc624183730dd6)) (q (w 0x2a342ce8b7909e5 0x81c0cd89f30782 0x27ce2928c030b46 0x16025bcc0510229) (w 0x1d9c29e84cf17ea 0x16dc546859d0aba 0xf54019875b02d2 0x81c39889f307ba))) (q (q (w 0x149460185a3060a 0x27ce49185488b03 0x122401985b7145d 0x300e0b78712945f) (w 0x18f2602c30102f5 0x5bc42d4b8b9716 0x1224019842d0e26 0xcc5c54c078b6e)) (q (w 0x2cb42a24b8b8912 0x301c5eb875a965b 0x2c7c1f3842097af 0x1d7c19a890706b6) (w 0x16dc29e84c50a46 0x12944f280330eb6 0x15c40e481cd0eca 0x27f42cc855d0ace)))))) (q (q (q (q (q (w 0x299c2768bd71656 0x2cb2603cb1917af 0x1d443af8251120e 0x12940e482bf098a) (w 0x15742768b2b0b32 0x301c3a985670eca 0x27f424480330b6e 0x2cb62b889fc920f)) (q (w 0x241e483875b13ca 0x301e2b9827d0b41 0x299c604c5730b2a 0x1d3c2244907920e) (w 0x58c2db885a9817 0x1c4c2d083030e62 0x302c3ad8033085a 0x241c2768a670b12))) (q (q (w 0x302e2b9859c920f 0x15cc2d0827d0b25 0x116a483c90717ae 0xf6c19a445b86e6) (w 0x3036084846497af 0xd42361c6c3096d 0x303e2008aa70012 0x163c0e9836709e9)) (q (w 0x163e0f184fa83a7 0x304639881650e25 0x304e1b3835d1095 0x168a60ac05303dd) (w 0x141460a8c178406 0xff43314c1985ce 0x14c60c855b069e 0x2ad419a4c19893e)))) (q (q (q (w 0x127c60c899d06b6 0x28f424f8ab49833 0x28f61ad8c191566 0x299c28f889b11d9) (w 0x26442aa825d1486 0x299a44dc49f0ace 0x1c0f68967156e 0x212c24f84cd0396)) (q (w 0x97c0f741ed947a 0x299c12fc56f0aaa 0x127c26681cb040a 0x30660f68a3d1096) (w 0x7b424f819f04bd 0x80c60c85a283db 0x13340e581ed14ce 0x7b651e884b093e))) (q (q (w 0x172421986cf0ac5 0x13642c385830446 0x232448a86d30a62 0x1c4c158828f0c3a) (w 0x13340d1875d0e9a 0x91412e87510b5a 0x299c135856f0aaa 0x145c28f87670ec6)) (q (w 0x72c267853f1136 0x143c51e884b099a 0x7b624f81ed0a12 0x1d9a12ec2a30851) (w 0xab4532425f8b32 0x1b7a151c16f0b6e 0x13d2219c49910be 0x2cc13444d986c6))))) (q (q (q (q (w 0xf8a42fc27b0a9e 0x28da44dc3310666 0x169a1afc42106be 0x206a51ec3330a52) (w 0x10942a980ab0542 0x206e3c88bc907e6 0x2cda0f6c1ed0ec9 0xc343a94b37829a)) (q (w 0x5c43ad4c198612 0x14ca444c8890de6 0x14742d14c1b9326 0x307e0ec850a983b) (w 0xcd2610c0750f35 0xea44df45758aea 0x308e1b085a30b42 0x2862376c0110dd9))) (q (q (w 0x121c52d4a198906 0x2ba61b08ae894b7 0x2aaa43ec48510f9 0x12045ed4c25888a) (w 0x15660c4855897b7 0x2fea613c5b3091d 0x16dc5524bfb8b5a 0x18b60b1862c954b)) (q (w 0x2d6a304c1830c11 0x11fc1d84445888a 0x309e23f8c269853 0x28222ebc5b50bad) (w 0x16d44b24a098906 0x30ae17a86e092cb 0x45254bc027152d 0x12e2616c0070012)))) (q (q (q (w 0xe941ca4c2f8932 0xd461a884289863 0x30ce2628ad909e9 0x30562848c150a0d) (w 0x205a61acacf09b9 0x204261bc80909a2 0x168261cc80509a2 0x4435d4c3b860e)) (q (w 0x13fa61ec00b001e 0x10342124c3f86e6 0xda61b480349883 0x2c00780110321) (w 0x3116008818a9887 0x160a317c5f10c5d 0xfe42a94c4789a2 0x312e1fc802e9893))) (q (q (w 0x119a626c0c30b8d 0x2e242bb4c4f8212 0x16625c4c5a10b46 0x1bca628c36306c2) (w 0xdac2354c53845a 0x3156128829088d7 0x315e15e82bf1885 0x1a4246ec1ad11b9)) (q (w 0x4438b4c5981aa 0xb6a62dc00b001e 0x118407183e70d6a 0x2c0c646b588ce) (w 0x2c3bb4c5d8022 0x1e6a62fc011001e 0x1cf2630c7d7035a 0x4cc43e8c6381ce)))))))) (q (q (q (q (q (q (q (w 0x163c362854498cb 0x2bfa362c2510932 0x78c4c64aff89c2 0x1f4c1b987e0931b) (w 0x318e07b8c6298cf 0x1e92634c0670fb9 0x1092635c79703c6 0x16bc42c4c6d817a)) (q (w 0x4400588b698df 0x16bc42d4c71801e 0x3b407b873098e7 0x120c242875698eb) (w 0x31e6062872698ef 0x2ecc3cd4c7b835a 0x21e443e4bb38f4a 0x2c3394c7d8432))) (q (q (w 0x297263fc00f0022 0x6b44874a5d8022 0x1edc3a980c500c6 0xec2640c71b0df6) (w 0x31f2306c2190c1a 0x27242d54c8380c6 0x1eac0d6880a9393 0xd6c1b08818990b)) (q (w 0x1e562438794990f 0x86c10b803b1205 0x322e40e85309913 0x223c25c855d13d5) (w 0x210c2e5868f0b06 0x7ae0f58b6893d7 0x1c8a5b4c22b0635 0x55c18c4c8d82ae)))) (q (q (q (w 0x15cc47e4c8f855a 0x324e03a87d29923 0x325611480631081 0x22143d281ad1009) (w 0x73411f4c978436 0x16d42d888149933 0x1c9c0ab875e9937 0x29961578a64993b)) (q (w 0xb1a64fc0ab0849 0x18c09942c7833e 0x78c6414ca181ee 0x2a9615d8aa49907) (w 0x85c10d803b03d1 0x329621a84909947 0x85c10c80190361 0x144a2fcc5c10bf2))) (q (q (w 0x1a8c27d45138742 0x32a61c58bd2994f 0x164a655c0f30b71 0x2e642d54cad89c2) (w 0x12040af8a769733 0x32be1c0850a8903 0x16e21f7c3ef0a91 0x13945ce4cb18196)) (q (w 0x2e7e2388b9e9967 0x159265acc230929 0x15745764405880a 0x2794223849495db) (w 0x4a62098128996f 0x311a65cc5670b41 0x17ac52d4cbb8b5a 0x32f623888588bd7))))) (q (q (q (q (w 0x12e425e835709bd 0x8740978294997f 0x32ae0778caa9983 0x3246584cc38b82) (w 0x26660f189989963 0x33162e085f30341 0x2d8a663c5230669 0x10142a44cc98ae2)) (q (w 0x1b3c0d084058a8a 0x332e2e085c90be6 0x1512666c49f1321 0x1a1c0ca81a10ac2) (w 0xcc41998a888d0f 0x1bc03485c4999f 0x334e0ed821699a3 0x168266ac0b304c5))) (q (q (w 0x7fc2994cd78ada 0x52c24a4cd983f6 0x33764b784a099b7 0xf2266fc8790431) (w 0x10ea670c38b15aa 0x2f5a21dc32d0cce 0x78c16a466787aa 0xb5404e8b5e97af)) (q (w 0x9f42cf4b5f85b2 0x2b245464ce384fe 0x21ce15c887299cb 0x1652673c8531119) (w 0x2c4c2b984f106ce 0x33a621689d486cf 0xc62675c2031801 0x10242b14b5f96be)))) (q (q (q (w 0x1452204c5830b0e 0xe7c28a45639542 0x33b611586e09543 0x1452677c3d51519) (w 0x13fc2e4839f0d5e 0x269419a4cf18b1e 0x1b3c2024cf389ce 0x746554cf584aa)) (q (w 0x1d410e81331222 0x1b7c45f86eb0b9e 0x172434d8cbe99ef 0x33ee03a887c99f3) (w 0x2cca67eccd11789 0x15c44f24b3384c2 0x1b6c5fc4cff8b3a 0x262236dc5b109a2))) (q (q (w 0x2d344f1498986e6 0x34061df844917f3 0x862681c4490929 0xabc39b4d0580ce) (w 0x96e3c2825a9a0f 0x96a3c2c22912b5 0x16aa12dc187013a 0x8cc18e4d098c52)) (q (w 0x18be31782fa8467 0xaa42e04d0b84de 0x343e2a889909a1b 0x13be19a84ef0b31) (w 0x3446106820717fd 0x1d425e0c06f1781 0x2eb438c4c219842 0x1d409a4bad9286)))))) (q (q (q (q (q (w 0x31760078c5c9a27 0x141a657c51d195d 0x1ae429a4b499692 0x23660d688d88d73) (w 0x345640a85171021 0x345e11480671281 0x8a438782af0df1 0x2af268cc31b0632)) (q (w 0x32ca55ec0530a0a 0x3a43f44d1b8476 0x16e43544d1d8e8e 0x34863f186709a3f) (w 0x192a691c23d0b31 0x1cea23bc47908ee 0x2f6a23cc7d101da 0xb3c6844d258b9e))) (q (q (w 0x118a684cd250266 0xb3c10c4d25955e 0xc6c10882d89a4f 0x29da315c63d0c56) (w 0x34a63b38751055e 0x2f7a695c4e10b31 0x11bc42c4d2d8b9e 0x1c00481169a5f)) (q (w 0x34c607b8796822f 0x2042699c2291905 0x16dc6844d35928a 0x17740674d0982be) (w 0x147c1828be69a6f 0x4cc1678cf69a73 0x2f6c68485cf177e 0xbc403a815f0b6e)))) (q (q (q (w 0xc7c1908794859f 0x16c41158a6499ef 0x33b62da8cec9a13 0x1d2a69dc2510d01) (w 0xabc3ef4d079a0e 0x443424d3d8f36 0x30aa69fc00f0016 0x1712615c5b702d2)) (q (w 0x2d2207dc0f901f6 0x13ba5a4c3350a3a 0xf9c23444ef969a 0x171c697864a88d3) (w 0x3506034806f025a 0x2862528c1e314a1 0x28663dc873908e2 0x1c226a1c1ad185d))) (q (q (w 0x35163dc87611942 0x1edc3dd8c470f7d 0x11c44578bde9a8f 0x314e6298762915f) (w 0x35263dd81e31019 0x352e3d780750ea5 0x21d2471c8e30f75 0x65a43ac1d90a1e)) (q (w 0x35143f34d4d8722 0x353e24c858e9a8b 0x300a6a8c16f0e55 0x33ec3894c0382be) (w 0x1c7c390871b1aa7 0x3c005877a9aab 0x54c38840118022 0x28a2608cc1102b2))))) (q (q (q (q (w 0x10e43ef49af935e 0x10e43df4d578e3e 0x2e3e15e8b8e9ab3 0x23aa6accd590e35) (w 0x26ac4d74d5b8dda 0x357628b8c14935f 0x1332260c4c10855 0x16c0934d5f883e)) (q (w 0x1c0407b86fa80b7 0x358609a813100c6 0x358e06980d90321 0x35963dd887d0fd1) (w 0x2d0a5a8c38f16a1 0x10345534d6789b2 0x10a26b4c34914b2 0x2c6224d6b8692))) (q (q (w 0x3dc3e84c45801e 0x4d409880751a96 0x239420d85529adb 0x112c2154d6f8ace) (w 0xd2443f444b884a 0x15dc2938b0e9ae3 0x15da587c5a10b46 0x1ec22bbc97b1882)) (q (w 0x25724bdc73901d2 0x134435c495d89a2 0x1edc4cc88048d73 0x1efc4cc88109883) (w 0x273e24c89ce9ae7 0x8626bac18d0a19 0x262439d4895912a 0x23a26bbc73d0e8a)))) (q (q (q (w 0x62c6194d79821a 0x24c1b280349867 0xd96634870c806b 0x2eaa1b4c1d506d1) (w 0x11f45cf4bab8906 0x21de2da8876973f 0x257223fc47f1949 0x12a461a495d8b5a)) (q (w 0x144e2558512986b 0x3252634c7c31a41 0x12ac2b14c9582b6 0x12062db84808ac7) (w 0x26aa46bc18711ad 0x11f445749ab890e 0x17ae24385ea915f 0x11fa23ec47d1979))) (q (q (w 0x120c22d447f8b5e 0x32962b6891888b7 0x2982650c4851941 0x16c43c24cbd8b6a) (w 0x29962d88a648f0b 0x3002457c153115d 0x54c23e4d21860a 0x2fde1988bf682a7)) (q (w 0x1b6654b802b0db1 0x15d2102c20518b9 0x353a6bdc5a115e6 0x150427f4d4f8a1e) (w 0x4a609484948a83 0x1c4a6bec1550de1 0x5343a3414f829e 0x5346be4d7f8ec6))))))) (q (q (q (q (q (q (w 0x3b43f2414d829e 0x145b54d7d8e86 0x35fe6bf872a96d7 0xcf253cc33714f1) (w 0x134c45c4d818ca2 0x270451b48b989aa 0x359a6c1c3f9149e 0x359e5a186950396)) (q (w 0x12526c2c0e705ad 0x36261e98d879382 0x6c2548c42d1521 0x17b430885fb0002) (w 0x12ac2c74001830e 0x9bc0dd8001094e 0x294416c821d03f6 0x1a7c45f81e3110a))) (q (q (w 0x3dc2f185e71162 0x17b644387608003 0x53c39881610de5 0x11c43f6414d829a) (w 0x31d46318758829f 0x1d40008cfa82c3 0x2d841308aca8c23 0x34c473488787fa)) (q (w 0x2b2e115821691cf 0x300a6c5c16f0e35 0x181418d4d8d861a 0x1d7c51287e48c0b) (w 0x2db429a4d8f8f6e 0x36341158ce696db 0x3646216842499cf 0x213a6c9c0a90e2d)))) (q (q (q (w 0x214c33c84891072 0x339e673830d0ec6 0x2dfa6cac30d0ec5 0x2f43898d591076) (w 0x2f451487129b2f 0x366e1f985569b33 0x36760b4816f0e21 0x32226cfc15f0cc5)) (q (w 0x1cbc05f82b70c12 0x1d9c41e887d00de 0x8ac40187cf0f26 0xbc41798037102a) (w 0x173c18687ed0f7e 0x33b42d588db0dd6 0x2054429863510ee 0x13fc25a89c89b43))) (q (q (w 0x1f7c4088d35103e 0x119c1b5838d0722 0x1b9432e869f1b42 0x202c40a822b0dd6) (w 0x322a25acce70612 0x65410b84d5128a 0x1a466886090d5a 0xc343b3887d1a5e)) (q (w 0x25440187cf0f26 0x1bac2e788530d66 0xbc417985ab11b6 0x1ab611587bf19da) (w 0x1aec35683b90fd9 0x202c40a8309096a 0xbc445c43b999ce 0x245418d853505e6))))) (q (q (q (q (w 0x1a0c33e863f096b 0x12d42f346ad8922 0x116225ac5e10c6a 0x1bac3378a071522) (w 0x22e651480bd08b3 0x22e422c80d70ecd 0x339c1dc80e30fda 0xbc404c860888b3)) (q (w 0x33b452889c905e6 0x200c3e78d350456 0x1efc2d585d1144a 0x128c28688b99022) (w 0x13c02880371016 0x3fc3b388150612 0x1fb422c84710e96 0x202a4a2cce70772))) (q (q (w 0x205418480371172 0x11c43a580ff0ece 0x339c3f684590772 0x20f42168c6c9173) (w 0xcd425a86ad07e6 0x1e4c28588270a3a 0x12402888030f9e 0x33ea027c7bf009e)) (q (w 0x8ac02787df096a 0x1efc40187cf0f26 0x251445c87670fda 0x11c4237874b01fe) (w 0x202c3f6845908da 0x339c40a83b90612 0xbd46768814809f 0x1efc02781070e96)))) (q (q (q (w 0x13e1dc8ce70612 0x216a22ccd4110f9 0x2a40588425085a 0xee4673804f0d76) (w 0x57c1868766809f 0xb12027cce7009e 0x102c1a843b98ee6 0x15221a8c4010662)) (q (w 0x1c8225ac1870312 0x35c6cb46ad8576 0x182407881328ee7 0x12dc25d84a70426) (w 0x88415a857f1042 0xdc38986e10632 0x1b9c34786eb0b9e 0x10a419b88530c6a))) (q (q (w 0x95422c457f885a 0x1edc4048d8f0ebe 0x31043c187c70ff6 0xc342d082ef0afe) (w 0x1dcc6c88401081a 0x31cc21c842f086a 0xc2400686eb0b9e 0xd461a889ac88b3)) (q (w 0x10042bfc40d12dd 0x31cc21c87731b22 0x3402786eb0b9e 0x8ca22cc30908b2) (w 0xfcc44942338572 0x10e43b98d910852 0x1bac63985cf085a 0x11661848459009e)))))) (q (q (q (q (q (w 0x167245ccd5910b5 0x103436886771a9e 0x1a7c579833507ea 0x2d6c6aa46778dca) (w 0x19cc5798be4928b 0x364418689450cee 0x31cc21684390ee6 0x13c37585cf1172)) (q (w 0x1dda33bc30908b2 0x1dbc5b1866319f6 0x10b41868b611036 0x13c37585cf10b6) (w 0x19dc18484a108b2 0x1dce67589628cef 0xc2425188b99aba 0x258a4a2c04f0cee))) (q (q (w 0x221c548c191031a 0x13c2448677128a 0x18d457b445988b2 0x2dfc356867790a6) (w 0x80c6ae445988b2 0x273c39446ad92c6 0x2f424a2c7270e5a 0xaec4a249cf84f6)) (q (w 0x1b9c49184590cee 0x128c45c86e50d3e 0x251257bc309009e 0x248c34f8af70872) (w 0x13c45c86e70dca 0x23a422c83090946 0xa9c240494588b2 0x2d6e13e830695ef)))) (q (q (q (w 0x109421483f11125 0x10b421c830d1b32 0x13c4a280e310b6 0x2bc058855a928b) (w 0x11664a2845897a3 0x25160b8816f0ddd 0x1ac222ccd8d08b1 0x22e469a4c4182d2)) (q (w 0x1f7a645c2290432 0x33ae67d870f079e 0x173c18487bf1942 0x57c02787ed0dd6) (w 0x328622c830d0ece 0x1822645c0631915 0x35cc10e8d418496 0x236c40187cf1a6a))) (q (q (w 0x88445c87bf0b56 0xb3c09986e101de 0x1c3c1e787df00ea 0x236c18487bf1916) (w 0x13c37585ab0b9e 0x57c40187cf0f26 0x1aec01b830d0ece 0x116440b84a31016)) (q (w 0xb3c4748ca0859f 0x1efc6458cea859f 0x16ac2e788db0612 0x57c02787ed0dd6) (w 0x1164251830d0ece 0x26ac05e88829943 0x322c38783cf0fbe 0x13c2d588db0612))))) (q (q (q (q (w 0xb3c186876702be 0x220e65084590946 0xb3c4418489110d 0x220e5078c3a859f) (w 0x168a443cbf90065 0x30b25fcc3350752 0x2fe408e8309061a 0x10a41f88347092a)) (q (w 0xcc06c8443084a 0xc2418681169877 0x22ec54441179876 0xcd41d284669177) (w 0x109421483f1068e 0x45c01980d90886 0x1d6424387d0822f 0x31de1868c3b98ee))) (q (q (w 0x36422184290696 0x278a08bc033022e 0x234a645c3bf194a 0xcc1fc8c4b087a) (w 0x36451989e291a7 0x2fcc1f14ca18066 0x284421483f1068e 0x2a52675c0331382)) (q (w 0x2bc46754d4f8752 0x234c06c81171942 0x33ae4e080329943 0xbc21483f115b9) (w 0x1f5a56ec0331382 0x1c7a6aac75f090e 0x121c3ed4d5982ae 0x121c38f4d738ec6)))) (q (q (q (w 0x234c5794d8d8e26 0x328406c8add022e 0xfe45278adc91a7 0x27e41c285209943) (w 0x234c65084a315ba 0x9a2290c30901b2 0x74c0ce82a50612 0xfc422089e509ea)) (q (w 0x29cc585834f0996 0x234c6508521036a 0x45c004803301b2 0x1f94242875e822f) (w 0xcc4d888c689eb 0x36408b8c3b1466 0x1f9424187d6822f 0x28cc20089c28a43))) (q (q (w 0x2436c48c78012 0x45e18681168db3 0x234e3f484830fb5 0xa924fcc4830e01) (w 0x1a542a884cb03a6 0x45c30d818e8aa3 0x28ce1fc855b1666 0x328633184870eed)) (q (w 0x156c51982a11359 0x1182519c3f9022e 0x2d840c88d8f8722 0x28cc2508a4f1382) (w 0x28ce08b803307f2 0x2d8633184850ef5 0x36463f484850ec5 0x278c6cbc56d1b35)))))))))) (q (q (q (q (w 0x35c0198c3b0542 0x12143894d999466 0xaec2e64d9b8e42 0x28ea6d0c5a909a2) (w 0xfcc4d44da38ad2 0x36646d2c3bf13c6 0x28ce5198c770066 0x1c5c0ab822b1b41)) (q (w 0x45c35d86850ce6 0x328468081170cc6 0x26a235dc033022e 0xfec5e989ad06fe) (w 0xcc08b86bb01a6 0x26c45f289a88d77 0x30ec5b080d3077e 0x1aee08b80330d76))) (q (q (w 0xfc44d8c9cd08c1 0x1f9c2428760939b 0x2f961f889e296c3 0x2c3a63bc0330c36) (w 0x2a54294819f041a 0x2bc4294ca1107e2 0x41c182805a95e3 0x28e40bd80bb001e)) (q (w 0x5ea02dc00d1626 0x2a241c38467020e 0x12545f9805b06c6 0xcc57889a3169a) (w 0x268e51986bb18ee 0x1182294cd4f0a51 0x121c3ee4af1870e 0x1d8424387d8961f)))) (q (q (w 0x2c3e587876498ef 0x28da6a7c3e70c2d 0x128c56a4d9987e2 0x1aec4d183911466) (w 0x268e21e89e28d77 0x28ce35d80331876 0x52c1158da11b35 0x364427a8a33092a)) (w 0x28ce35d88ff0066 0x1d926cdc2bb1b35 0x6d3c7eb090a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5821333838919515698717910599196686),(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,981883686357368922),(9,657604719695413264),(23,14497235079),(25,1835103),(26,53198934889708114599313542),(37,120410080534685),(38,120406859178123),(39,614090803521052000414520320094),(45,41376927430116580755168835400723726475),(81,7822266262949580742796),(125,122407096840672632358789126),(139,12282028127),(148,8301994203254759858316),(160,123155973406774),(166,86871888756769),(167,9150566911255912357917),(169,576514084724531229),(176,981871590654828571),(182,299615645461932319828600889361),(192,80273610948643),(197,91819019944070),(198,94018043199622),(199,98416089710726),(200,124804368777350),(202,14905419600110310195234),(203,92918531571846),(204,95117554827398),(208,194620672491619),(212,13208413748962376736809),(216,10847144912192706764806),(217,1044962120432017577),(219,100066833784966),(226,127007485771918),(233,131957033476281),(244,10994736881380184383498),(245,129207784399021),(246,1058472916629209118),(247,102266125508746),(248,128655344107691),(258,130304208887976),(261,1450157),(281,11806492734449621663761),(286,101716705247376),(288,16107577488),(289,123709554942107),(295,1040455772629549190),(299,11289668611578937106450),(300,11289920813158069854226),(301,282270278373146871828672757766),(302,118760544854183),(303,8560262128886417915934),(305,837769598330101906),(306,1089973376620331187),(307,1089971177462849682),(308,1089973376486105234),(332,837771247530205330),(333,1121523866068074712),(335,9187577545775973195927),(337,436900844592824345),(353,16644513974),(354,1441222253261094929),(355,16644513965),(359,614087779472378416523691958366),(368,15839223963),(369,103915862712458),(406,14499591248083033849922),(414,1468216364308684806),(415,1468229558448218118),(417,1121523315976560841),(424,73148498570856949995421830),(431,1049465171511754958),(434,1089984369185931279),(435,75264487744095128357609640),(436,15637487750),(442,2028466290842674116885172300431366),(444,12175256455500821782538),(445,12175328513094859710474),(446,12175328519691929477130),(467,130307229163723),(476,576512433108287505),(477,71032730763035317487394954),(484,1058470170803519626),(498,131956429463696),(503,916177787546131378790954582034),(511,133605360902291),(514,112443752355270242096021554),(516,931043344366741608341088698420),(526,1058470171944542378),(529,118761349890119),(537,38689869460746878073749542),(541,297135835857880420980431011864),(546,1121529362753642697),(548,136904298930380),(549,1117015867118993558),(556,614087779472288341232139903070),(557,12765628834750780792858),(561,1008919579853389968),(564,120410080493651),(565,120410617364555),(571,123314123386407213708361757),(572,8043708243427744768027),(574,576514084724539421),(575,12987052816778052313120),(576,53330340937759),(589,194621209395299),(590,202318260609127),(592,15705358563),(593,16242229475),(594,16242262243),(602,203417369329699),(608,1040456322586566806),(612,9187523510829668040902),(620,136355549880488),(621,13282160193960348811304),(622,13282196222757367775272),(623,13282196226605859799080),(631,75264487744112721952964777),(633,9150670557827942449320),(634,1035947771666677855),(649,32947139713123221101887532),(650,1639371844329504812),(656,1035947774887903327),(660,74962330121231252382712014),(672,109412029908191688335450154),(680,40380168722265586201373020524677218454),(684,29922832695026112912244742),(689,33853944681719847509622818),(690,1675405039931916340),(698,134703866249397),(699,1117027414004105366),(703,132506923475155),(704,132502762274846),(711,1630362445917470779),(715,136905573867704),(725,28992077918),(732,14351864145614343323654),(733,118760544723082),(734,14499438098204019736582),(735,14647012050793696149510),(736,14315123789751604543522),(737,2312442300355490579888528234397714),(738,14942159955973048975366),(739,15089733908562725388294),(740,15089887040847405711394),(741,3449143),(742,4722875446805901213728),(743,3514655),(744,3547451),(745,8265127720761850642528),(746,3186959),(747,1441214006856777753),(748,3514641),(749,3186967),(751,3449113),(752,3383583),(756,15638012054),(757,4722722284834474115089),(758,91282533294887394091450382),(759,14647165183078376472610),(760,14794739135668052885538),(761,3187043),(762,3187015),(763,120410416038027),(764,50180425894264476946820392258879422498),(766,11031603344631304355874),(767,14647165200672710262850),(770,4722636725238385393696),(771,1121530462130905270),(772,255045873673483131460744527882),(773,20335034462),(774,3468343710913109770254),(775,4722875446805364260878),(776,2312459644815663563120083932020767),(779,13651113095330943262802),(781,120410617798795),(784,3547447),(785,3383611),(786,11584825526706189508647),(787,1040450824424702118),(788,238047488983054),(789,129359785335496606721720335),(790,34760122461037210118594582),(791,247606446115881701997610811420),(792,3350845),(793,80273610948675),(795,127007821758663),(799,3547457),(800,4722789852024635015190),(801,15503794342),(802,3318091),(803,3318099),(804,14942313105852063088706),(805,15052993570294320398402),(806,3318109),(809,3187019),(810,12212194965348715659298),(811,80273610948709),(812,3383631),(813,3481935),(814,3514703),(817,711649014735487006),(819,16174973073),(820,2892123),(821,2842911),(822,3039579),(823,3514715),(824,247616118703174372530829410332),(825,1035908187906162790),(827,4722911470107509588000),(829,9187514500330804592840),(831,1589841044790116400),(832,4722789854223926706202),(834,1080944184179867760),(835,549957784193497929607120731413282958934050),(837,14698143891),(838,38687655585709916623675414),(839,3449191),(840,716155363141926936),(842,127008761307302),(846,129207314800794),(847,3416427),(849,3481963),(854,1085496717980704954),(856,702641815480746012),(858,66196141630987508627423274),(860,4722911480553876996144),(861,8855473103703685447775),(862,38689205292378636128141344),(864,3383667),(865,35063091988392191936053318),(866,35063092006408789804146743),(872,1053922586415644778),(874,299615645461932319828600946713),(875,1090000867430719627),(876,1089990966658588807),(877,931042135182645058132356423741),(878,136905574195416),(879,28455207006),(880,576512433376854048),(881,1035947773277192231),(882,27918336094),(883,28186771550),(884,1896045683048497174),(885,28723642462),(886,98968060395688),(891,1035943376841785487),(907,80273610948632),(922,11806492700365767835677),(935,16376537293),(949,819735405792378934),(951,837749804301860922),(953,132506923581613),(955,927821796849270862),(957,981864992377716826),(959,8264857500385557954656),(960,4722875449005192904736),(962,1441218404903288849),(964,120410281820299),(966,98416425255046),(968,133605831123122),(970,23879015370781403396653070),(1036,133605361385670),(1037,133605831123130),(1038,1639370194860736556),(1039,1504255607157899334),(1040,196819561537603),(1041,196819561537571),(1042,14564360396),(1043,113813011112078),(1044,14497235015),(1045,1657395039200706577),(1046,3383655),(1047,2629919),(1048,11843233051280771596310),(1049,9150621011627119288416),(1050,1117019166458298457),(1051,1035930179346415677),(1052,1117024664016519257),(1053,10551947470165694996502),(1054,708176663915671796788658708502),(1055,770202407363797126),(1056,316941061880069820791631560718),(1057,3449209),(1058,3088705),(1059,15975389326820925243409),(1060,8264979067335235330075),(1061,1094503917638443206),(1062,3383599),(1063,193520556769311),(1064,38689205292352794718846998),(1065,27717009502),(1066,3088695),(1067,4722911482202540408888),(1068,576514084926357536),(1069,576514084926324768),(1070,3481959),(1071,134704335896755),(1072,4722911475605470642232),(1073,129207314825423),(1074,74962367014719950362837190),(1075,14564360395),(1076,31133344988682523913625614),(1077,14228775057),(1078,3547423),(1079,129758144512043),(1080,1360143716006101034),(1081,2454441465010640245104871706296354),(1082,8744526876850935693326),(1083,175929444204576),(1084,2482463),(1085,1080949679992578107),(1086,10551947470165694996494),(1087,977397681265098894),(1088,8966135548799832473746),(1089,134152902312092),(1090,1360145915297792014),(1091,9187559539076260028511),(1092,123155906691105),(1093,111225898316026437010137136),(1094,124523824041332733221666848),(1095,1396182408629731366),(1096,1646742),(1097,1085493968262193286),(1098,28411527837543640338743310),(1099,10551974489564368805902),(1100,837771247731761298),(1101,131955691208848),(1102,2629947),(1103,127008760782983),(1104,123709756276890),(1105,136905506832562),(1106,132506923581642),(1107,3514721),(1108,2892097),(1109,123155906568222),(1110,15033442328),(1111,4722803382063359827982),(1112,3416379),(1113,123157785616442),(1114,123159933100122),(1115,1008886590141939808),(1116,132506923581626),(1117,75264487762128769931346074),(1118,720662262378037309),(1119,3481903),(1120,176474837794830),(1121,1396172513092231218),(1122,1396217593001721878),(1123,1089990970483851399),(1124,3383607),(1125,133605831172274),(1126,4464634531777025081376),(1127,6936696433977169420427),(1128,8966135553747634798738),(1129,1080983771161690207),(1130,2547999),(1131,2028404386284037923462673126735878),(1132,4722830405312002261006),(1133,3547439),(1134,1950115267191635982),(1135,1117015865104793657),(1136,14315123807345938333762),(1137,1080966174814453809),(1138,136905506881720),(1139,120411020255379),(1140,16309248154),(1141,136905506963634),(1142,1094504467595583658),(1143,1085494518957400233),(1144,3416411),(1145,136350046101534),(1146,1121531013564801249),(1147,136905507012824),(1148,2744607),(1149,2914900833214291722257),(1150,16644833409),(1151,1117012564959494239),(1152,1117005967889727583),(1153,16616688737389691836617105506075492358),(1154,8633787858466026315806),(1155,1121528809910419486),(1156,8634085096041432768608),(1157,113254932619319),(1158,8265123215508995563547),(1159,28411527819529241829228558),(1160,4722789838828884639758),(1161,72543814295617704243101838),(1162,3481969),(1163,127008090169494),(1164,134156526633164),(1165,15772237997),(1166,1878064273109434418),(1167,1414189110893436954),(1168,1035951071812124711),(1169,3449203),(1170,3039547),(1171,8634058125027579117706),(1172,120410684883144),(1173,5050894460773731803735194545209366),(1174,38690090848697360352739384),(1175,284754923200821343185275166746),(1176,1094495119666118810),(1177,1117012568180719711),(1178,2028404384168011861222355525255174),(1179,264949393987766173110248816646),(1180,1612345298024710199),(1181,3416435),(1182,1360145915297710094),(1183,1117021357562339383),(1184,4722636725238385344526),(1185,16643465271),(1186,9664471073),(1187,1121528813870399654),(1188,136904298848416),(1189,120410617634975),(1190,711635265403674654),(1191,132505379922124),(1192,11585073225236054728730),(1193,129207784136843),(1194,1058466322848465038),(1195,1400683263504826418),(1196,129207784038539),(1197,11806492734450561318944),(1198,1657391190909968401),(1199,8634058074443668545626),(1200,113643749955255696299327544),(1201,132506923581610),(1202,4169211879530732658710),(1203,1040455772025569414),(1204,1933429),(1205,1998909),(1206,136903694917816),(1207,16376537323),(1208,1085487370855989264),(1209,11806492700365230940177),(1210,13651108582383788974135),(1211,123157516910649),(1212,111830102944390724457275474),(1213,8043618171433854951451),(1214,113812742258830),(1215,1666395091361349714),(1216,1540213),(1217,120410617634963),(1218,16174932063),(1219,1933493),(1220,13355929156955451023419),(1221,123151745032221),(1222,3984978645767349035034),(1223,13651113095330943262770),(1224,1121529913650462902),(1225,1540205),(1226,892989),(1227,35063092006408789468790858),(1228,4722848419710847377458),(1229,16376094899),(1230,129207784546474),(1231,113260302041103),(1232,1058466323049865370),(1233,15101272271),(1234,16711852220),(1235,16107307057),(1236,1013425378772484246),(1237,576504185160458262),(1238,1035943376841785478),(1239,4178636939805184104236677517795350),(1240,120411020476623),(1241,1013423729303707798),(1242,1878064824006098994),(1243,127007486197902),(1244,119853277724705),(1245,118761349931155),(1246,14094508182),(1247,134704738697416),(1248,15101272268),(1249,115462613680263),(1250,14228750535),(1251,118761484542102),(1252,576512432571498534),(1253,119311240364231),(1254,120411020501199),(1255,1482931),(1256,123709554942103),(1257,136904768684149),(1258,136903694680169),(1259,136903694032953),(1260,101717040849064),(1261,9187577558973267247304),(1262,1121515066820534441),(1263,1914089222441615402),(1264,1013427028307992727),(1265,15101231311),(1266,16175079636),(1267,981897980679020598),(1268,119860592631832),(1269,8539496120686536751460354921783334),(1270,15101141152),(1271,1933373),(1272,8855274911783164182555),(1273,1896078671618916402),(1274,11806425166162566520849),(1275,133605361385622),(1276,981863889979957264),(1277,1657386792527921249),(1278,136905573990569),(1279,819734300642762767),(1280,16309248202),(1281,6973675491067398676618),(1282,124807925784691),(1283,4722803383716721393696),(1284,4722848418613416312911),(1285,1099011915513651410),(1286,136904298872982),(1287,1999021),(1288,1053962723422486732),(1289,232749654376493142173167042574),(1290,8855450584058294812829),(1291,7505387856700126030729720984199195),(1292,7018293135022669957784852675117087),(1293,23287824478),(1294,7785453852792479875210),(1295,127007687565462),(1296,129207784546506),(1297,129207784562893),(1298,38689094625413994817773590),(1299,118761350160563),(1300,4722789838828884672534),(1301,1121530463809020120),(1302,4722789853673566847002),(1303,53332488683545),(1304,932356186828890247),(1305,9150666050926625931359),(1306,1950088878576943126),(1307,1035946675645563080),(1308,1121523865061089449),(1309,9187577558973267321032),(1310,9003092100537986285740),(1311,13208413754460270772294),(1312,1121523315976634537),(1313,1121523315976364201),(1314,1121529913046130869),(1315,1040455772629557383),(1316,1121530463808970968),(1317,16712098028),(1318,129758143275051),(1319,129207314825421),(1320,11585037213481465954335),(1321,9150593983438795636934),(1322,8707921672962785788108),(1323,16309387477),(1324,127008090243279),(1325,10551893412126692425745),(1326,1089970077414260850),(1327,120410617421983),(1328,202318730371180),(1329,9187573055923462799573),(1330,544987235649716256),(1331,810742502202261534),(1332,11437499272096421175334),(1333,1878060425422848074),(1334,9039755842973612834848),(1335,14697521179),(1336,14698561741),(1337,127007687368839),(1338,1950129011422593056),(1339,576512433376919584),(1340,14496096279),(1341,1666466560019808338),(1342,1878064824006230098),(1343,8892389113699881304268),(1344,2271889873848535090615370251567138),(1345,262474119589653374185372729350),(1346,851268850863530128),(1347,1121530462130856087),(1348,1121528264315732168),(1349,14698496027),(1350,136905037021384),(1351,14698561611),(1352,1085496712611577990),(1353,16175161525),(1354,136355684122836),(1355,14094033031),(1356,901329760518984575619112189995),(1357,13355960682703672369226),(1358,1666456664415027250),(1359,136354476007629),(1360,1639371844329496620),(1361,136355684122841),(1362,1441218407722090521),(1363,1089990971088339142),(1364,132506655146185),(1365,1089998118048170185),(1366,136904701657289),(1367,132506990485680),(1368,127008761110663),(1369,1094504467595583690),(1370,16309305557),(1371,133605830877365),(1372,1085497817022742734),(1373,12322848430735546228806),(1374,130305953980587),(1375,129207314366603),(1376,129207314391179),(1377,1378133375638200343),(1378,127558852591715),(1379,111838108835827811588194388),(1380,1085496717980950733),(1381,166033839439910),(1382,1630361895557636173),(1383,13318999609771288756258),(1384,103916332474506),(1385,129207314636939),(1386,1058470171944501387),(1387,129207784661131),(1388,127008761258150),(1389,127008089751687),(1390,986400478647607391),(1391,14497235145),(1392,1720521),(1393,133605830910133),(1394,1855553418979311648),(1395,16175079584),(1396,16242131145),(1397,14496194583),(1398,1666466566462398514),(1399,14698102859),(1400,120410617782411),(1401,136355684163789),(1402,1441222257354932256),(1403,101711335620639),(1404,127008089825415),(1405,118760544657543),(1406,13651113095329265180691),(1407,9187564043226314096808),(1408,136904701452438),(1409,1058466323184050376),(1410,1085496717980852429),(1411,16711885004),(1412,6863017555619065610390),(1413,127008090022023),(1414,1044962121035997319),(1415,1089984370125455455),(1416,1121528813870399704),(1417,136904768413877),(1418,129207784661197),(1419,15839223981),(1420,16711639221),(1421,819746952006787218),(1422,129207314784443),(1423,4722888963654916227154),(1424,2596381185873150654672487250575377),(1425,1121529912375042229),(1426,15772000413),(1427,1121523315305275561),(1428,1121528814205862057),(1429,1121528814138753193),(1430,136903694917801),(1431,16376488141),(1432,136904970150105),(1433,1094498968963309715),(1434,16376103021),(1435,86441664338046867269173273),(1436,130306826453197),(1437,136905506906329),(1438,1121529914053001416),(1439,9187573055922657452232),(1440,819742003734659211),(1441,127558852821199),(1442,1058466323519676623),(1443,103915392950410),(1444,1058470171474780360),(1445,1094503917571063974),(1446,1121528264047395029),(1447,9187559539076260004040),(1448,1058459725174284427),(1449,112443752355270242096283730),(1450,136905641001160),(1451,1103511116020621519),(1452,1117025764267163848),(1453,851282596570955932),(1454,123159194632241),(1455,3568546647687712776215439100349208780087820320),(1456,1053962170176192607),(1457,16174973135),(1458,133605159518355),(1459,132506923507916),(1460,1441222257086529568),(1461,1338782651207984607975840436797446),(1462,316946806048821131826755403808),(1463,1121528813870399695),(1464,576519582283063310),(1465,1044962120432017543),(1466,1089990971155439762),(1467,127008090218643),(1468,7490215850328657715346),(1469,1116978476005138460),(1470,9150666051479267909830),(1471,1117012560865607769),(1472,1666466560019677234),(1473,15906537672),(1474,1121530463137489065),(1475,123616354679158742481960994),(1476,74962330121231250302075052),(1477,1445725855640387616),(1478,5903674262249538740366),(1479,136903694672053),(1480,16711647413),(1481,232749654376493142173167067150),(1482,1121528813467664597),(1483,2974031),(1484,4722789854223926640666),(1485,1950089428668301334),(1486,132506923630768),(1487,12765583798204147130397),(1488,116009685147786),(1489,118761148563591),(1490,2150183023526277184971203076702218),(1491,1116992769656299574),(1492,100059182276625),(1493,1504261105521385542),(1494,16644489273),(1495,819708462119526429),(1496,1094503917571096746),(1497,827014676003959744623005843470),(1498,2089323418942223355135154800762897),(1499,113809520967815),(1500,8043600130098720235574),(1501,176474837827598),(1502,123615100291544634567647238),(1503,1747451634491203618),(1504,122407096840658888262115343),(1505,11806492700365566509081),(1506,1819509228529131554),(1507,819754099772031030),(1508,133605831155925),(1509,15839223965),(1510,1094503917571219669),(1511,129206375235754),(1512,133605830647955),(1513,14698496147),(1514,16376045725),(1515,1414189110893436978),(1516,71032730812578762820239498),(1517,28723388447),(1518,923341288442667156),(1519,10551947455322220896270),(1520,1035952723563528399),(1521,8966153560996902494342),(1522,123709756694735),(1523,136905507045564),(1524,14698586314),(1525,120410215104712),(1526,8486321992267675230262),(1527,972892980448051346),(1528,1121523865061097589),(1529,15101231249),(1530,711635268088307742),(1531,123159598186640),(1532,14228717756),(1533,1657391190910009447),(1534,12064621012759039246370),(1535,1121528814205984944),(1536,16174776493),(1537,10603995169),(1538,851283144716042384),(1539,16711622837),(1540,16711876789),(1541,16712040629),(1542,120410617634973),(1543,599232500292505204447992463560),(1544,86871888371745),(1545,1094503917571219657),(1546,1062978719843827884),(1547,15839109291),(1548,12281397278),(1549,1657428025556213808),(1550,15772262588),(1551,129758144315435),(1552,927841589400092687),(1553,1777852),(1554,1121529363626148041),(1555,12987016787981905813536),(1556,1504255607157899278),(1557,436900844861259805),(1558,837756402579759239),(1559,13208386729564038815782),(1560,119860593516682),(1561,614090803558139162038822322310),(1562,297137347494716228791800496162),(1563,9150675058121249792105),(1564,9150639029324163661929),(1565,119860593147999),(1566,1116991675178483832),(1567,13355924648408021327914),(1568,5756041752418271895585),(1569,124806650757288),(1570,98967590600871),(1571,113643749955257346237980728),(1572,134156727894235),(1573,133605361385607),(1574,1012654900665982928595003260938),(1575,120410080764061),(1576,16711753912),(1577,1080950781651591198),(1578,11437499272096421175318),(1579,1121521114201645228),(1580,87421308977176),(1581,98967590600728),(1582,98967590625448),(1583,927840490828922958),(1584,1035941176207327271),(1585,981870484633411611),(1586,708167594684214036332414230542),(1587,8265123242997524987979),(1588,65889888668765151050661916),(1589,1053944579600334891),(1590,14497234967),(1591,544988887534764064),(1592,1008905284121591904),(1593,544988887534731296),(1594,711654509138894875),(1595,1053955573106425951),(1596,1035883993079472151),(1597,1035858153482477591),(1598,27505239328229385457360910),(1599,1035926881885814886),(1600,4665414770292381319411465523167264),(1601,32342123247851514003447825),(1602,1117019163639873575),(1603,16309248201),(1604,411077715929231053555777610326019267510278),(1605,1094506666551681231),(1606,123151745032223),(1607,11806492700915456532505),(1608,134705208270977),(1609,1008919572671356943),(1610,4722789852023024173073),(1611,91282533493058972573630478),(1612,131953811923116),(1613,16644964481),(1614,126454441230369),(1615,118761350127763),(1616,7600770207383070752863),(1617,91284894117785883143143462),(1618,1094506666551582924),(1619,1914089222441812010),(1620,129207314800787),(1621,117570471193471488694116358),(1622,1121530463808970936),(1623,129206509478058),(1624,117570471175457090184601610),(1625,1085496718316142761),(1626,15101034656),(1627,136905372737696),(1628,16712097980),(1629,13872496542763753201720),(1630,24696987756),(1631,891425031574052344718489354278),(1632,767614100285683726121861111835),(1633,16616688732437931716369072554770653190),(1634,262474119626695491017844785186),(1635,132507057684680),(1636,136905641304271),(1637,503637843795665278203456558679590902759458),(1638,1121529913650503862),(1639,136905305702613),(1640,14942159955973921456143),(1641,1360119526280503334),(1642,950361788171845811),(1643,16309199036),(1644,1657395039200321581),(1645,15101263905),(1646,134156593709283),(1647,157783140155406),(1648,1058470171944542394),(1649,15839207605),(1650,75264524664632913973436616),(1651,74962256077491498090504286),(1652,136901546549337),(1653,14564294751),(1654,62128715694112),(1655,1121528814205730961),(1656,492747478663925329136632426847865212829730),(1657,1121524415823708348),(1658,1010270902122921203043815292947),(1659,2914887322415409610766),(1660,487304290122605574901487157182466651111458),(1661,10551947481162623221791),(1662,247607957051781775102520213519),(1663,136905372827873),(1664,1121528264047468751),(1665,136904298823840),(1666,1360130521396756497),(1667,1116992773615460380),(1668,544997683627483168),(1669,247606446115877198397983440924),(1670,117269494108169190139822114),(1671,9187573052623585460403),(1672,1121528813870096557),(1673,10551960991959693385750),(1674,1117023007769755754),(1675,4722722300228375150609),(1676,96723215973965199523151904),(1677,1085496718316085393),(1678,8855419025868774957083),(1679,13466420430076284846086),(1680,16174653597),(1681,9187523502580042137744),(1682,72846488503903778537603216),(1683,11142108172536653242382),(1684,614073271440088721703009779742),(1685,1121528813870317752),(1686,15827716260403152658446),(1687,4722803383716654194720),(1688,6863008500583537827867),(1689,3948013091777675517969),(1690,1117021362931564587),(1691,14462490561363849658374),(1692,1121529913650028701),(1693,38689869402176441069002778),(1694,1117005969499996217),(1695,1080962878159519856),(1696,19109741775205299105091097890216099850),(1697,13208386729564038815799),(1698,5801348568476083368658189708673056),(1699,7626800101776549144912080545464376),(1700,1080992565912535083),(1701,927843788423381007),(1702,8670956114573656211590),(1703,13651540937845836177511),(1704,131948912320545),(1705,86444025683444278969499672),(1706,1035941174596911199),(1707,1117005963795832910),(1708,113254932422687),(1709,9187573047673702678696),(1710,1085496717980680364),(1711,1040455772897853591),(1712,708167595791243879977809338390),(1713,124806851911818),(1714,708174246064032542235635736590),(1715,1117024664487215311),(1716,9039994594235728462031),(1717,127008090218646),(1718,5801308950768048777618012655312918),(1719,1121529913046139031),(1720,1040450825162973326),(1721,1080977170870698079),(1722,8670987639219748421766),(1723,896339318646771018263444283420),(1724,133605360918667),(1725,9150675064174335721653),(1726,8486484144393913065499),(1727,1080950782457413665),(1728,1837511533753065478),(1729,73450914547254989904527560),(1730,11584825526706189361181),(1731,15101165728),(1732,15100805265),(1733,102261091418145),(1734,113260301639704),(1735,129207314825355),(1736,1080983767940464735),(1737,698140964632444952),(1738,131953677172766),(1739,16309199026),(1740,8486488680986339557576),(1741,981871588306313273),(1742,10469777441),(1743,5829828728713110102049),(1744,36574175471426182536495129),(1745,75264598469620858474897608),(1746,133605763965078),(1747,1089990967195222111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2537134,get4 s2537134 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2537134 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30ec5198443110d 0x1aee18686bb0066 0x4343c44985930a 0x1ebc24187b09467) (w 0x27944e08d989b53 0xf441eb89851876 0x1aee18680330d76 0x230643b822b1181)) (q (w 0x2ddc2dd81910d29 0x121c3a949858692 0x2bc45084dab8f5e 0x19240ee819495e3) (w 0x1bfa6d6c7c10fb2 0x120c39e49f993f2 0x9742654daf8e76 0x36ce27183451b63))) (q (q (w 0x36d637f84870de5 0x32846c7cd8f1421 0xcd44e083f111ce 0xf2c1eb83d11876) (w 0x2a8a1ebc1170066 0x36de22189c10752 0x1acc60d4db9892a 0x25044268c1b85de)) (q (w 0xfc45f9899f110a 0x16a463b8af103c6 0x36ee1158c3b0066 0xfc40838bf302f5) (w 0x36ec1c8846108ce 0x52c24988e71942 0x35cc08b8c3b0066 0x36e41848dab07ae)))) (q (q (q (w 0x27044734dbb8066 0x118402883a51942 0xcc6dd83f908ca 0x36c208bc1171876) (w 0x29626ddc34506c6 0xefc4f189c107e2 0x36f608b86bb0066 0x8ac28782ef0f01)) (q (w 0x35a40a5859d0b42 0x36f46c889c1092a 0xefc1eb86bb0b52 0x29621ebc033022e) (w 0x36f64f189c107e6 0xcc08b83bf0d76 0x1e6a08bc30d07ae 0xf5e08b8751090e))) (q (q (w 0x2542243ca711421 0x15741778547124a 0x119c2ce85a301c6 0x2ab419a83a50752) (w 0x38c4a846bb84a2 0xe945fc846705de 0xa9c62a4925865e 0xcd44488c51017a)) (q (w 0x1b2431085d1124a 0x1aec6aa84990a92 0xf5c58782510a52 0x27941f384a518ee) (w 0x1aee019848707e2 0xe941d482e108cd 0x2fe2492caad066a 0x12545f9832f180a))))) (q (q (q (q (w 0x1b22538c0331b6e 0xa9c2ae8617108e 0xcd41b18c510b22 0x52c4928d5514e2) (w 0x36ac6db84950a52 0x129463b8b0f0d76 0x36d44f28d7307ce 0xcc24383f117e6)) (q (w 0x363c0548ca08d77 0xbc212884788ca 0xcc1e889e507e2 0x10945278846924b) (w 0x307c35a4847805e 0x363235ac3a50752 0x1b22538c3d70562 0x6246624bf98c52))) (q (q (w 0x8c425484d10ac2 0x14bc2a385490382 0x186448a893b0a66 0x224405e8c550c3a) (w 0x2a545ac8a710a1e 0x36d427b85a91202 0xf5c128803317e6 0x25a435a4231961e)) (q (w 0x15744ab461d8752 0x2f42c882a718aa 0xcd4448836318a2 0x2c3c12882310c3a) (w 0xf9c4928d7307ae 0xcc6db884707e2 0x6b434642318d76 0x132c6c68d55045a)))) (q (q (q (w 0xd8c1ad80bd1742 0x2c74650833515ba 0x36d41188dab15a6 0x35cc1fd83f117e6) (w 0x125449288470296 0xcc2d486bb1b6e 0x2794294423187ae 0x210c57a858287af)) (q (w 0x16a435f86b70c7e 0x18761bf89c08a53 0xcc1df8ceb1361 0x8c40198be50462) (w 0x1ad611b85cc8463 0x2ddc08b802701b5 0x26dc61d83490852 0x1c0424286f28d77))) (q (q (w 0x1a5458d8428890b 0x30ec08b834916ee 0x1732480c0330886 0x164415384cf134e) (w 0x110c2d48d690b2a 0x30ec6c8814b0066 0x20b44148a3e924b 0x157420685830da6)) (q (w 0x366c4f185a91232 0x2d8424c83bf1382 0x359c27a84d11b4e 0xf2c6c888ff094a) (w 0x20a61188c3b0066 0x27044148901110d 0x30ec25283cb077e 0x1aea414c2310066)))))) (q (q (q (q (q (w 0x359c6b4859d0a02 0xcc4148db70796 0x14ba35dc2311876 0x16a4283850f0a52) (w 0x36dc24a8d9b0296 0x1aec27a84d10946 0x20a41e58d9111fe 0x14a61188c3b0066)) (q (w 0xbbc2978a750d7d 0x10342ce85a10a1e 0xedc0a585a90842 0x1aec27a84d10a52) (w 0x36444f188ff1b36 0xcc6db84950796 0x221a294c2311876 0x36dc24a8529124a))) (q (q (w 0x8c461d83cb079a 0xfe424342318066 0x18744d845298462 0x8c41fc84610a52) (w 0xf2c64545298066 0x293c4e088468c3b 0x8c401983f910c6 0x366c47f45298a52)) (q (w 0x33ac1f98a591b46 0xf2c1e289e3077e 0x14a401982311876 0xcc1e684848d77) (w 0x1ad2242c5291876 0xcc2d484950296 0x23fc26886bb090a 0xfcc52c84f51b46)))) (q (q (q (w 0xefc4f18d9119d6 0x14a461d83cb078a 0xb02118c0330462 0x16642c8827f03a2) (w 0x1d0c49787b683a3 0x8c40ba814b1012 0x6b444744858066 0x14a60b386ee89eb)) (q (w 0x2d644e083f9149d 0x120c3f346b5887a 0x92444746bb8fb2 0x109409c84649053) (w 0x5ac378482d8462 0x3445b2484782c6 0x14a62948710910f 0x1f043ba8bb50f5d))) (q (q (w 0x10a4434833700ce 0x45c4f3830b027a 0x8c40bb89f90296 0x120c3f548698066) (w 0x11e416c44838fba 0x11e617a81e31a2e 0x2afa47fc2371b41 0xc2c1184901821a)) (q (w 0x206631b8818924b 0x255e118834b15f5 0x16544fe89d90aa9 0x27664e884249363) (w 0x188c23c830b1b51 0x36bc3c284798c6a 0x2b9c4fc814b02ea 0x8c401985a907ba))))) (q (q (q (q (w 0x29c6499811713ce 0x27d253acaf90461 0x5dc6d789f908f2 0x234c2d4814b02ea) (w 0x45c4f382b10066 0x5ac53644798462 0xea44fc85a30b3a 0x10b421e89c117e6)) (q (w 0xcc5388479092a 0x24cc08b89e70562 0xfba23cc9e90d76 0x171c31a86650d82) (w 0x3ac18c87c30ef2 0xbd406080c701da 0x16a4128862d125e 0x159c3038cb887df))) (q (q (w 0x181c51585a68ccb 0xcc08b89e50ae2 0x19942528a4094db 0xf8c1d48c0b0582) (w 0x8dc2e684cf0b32 0xab40a5817713f2 0x29b446989e713d2 0x11e422184950b52)) (q (w 0x29c608b80330462 0x29c42908d4f0cf5 0x133c36085910aba 0x8dc4fa85cd0c6a) (w 0x19942418a6d11a6 0x52c0bb89f9055a 0x11e4221849513d2 0x1aec11880330b52)))) (q (q (q (w 0x2ba233dc11713ce 0x19ec1b084790cca 0xefc6de4479822e 0x27446d2467b8066) (w 0x187401946bb9382 0xfbe24c83ee93eb 0x203440387470f76 0xf2c08b88130f4e)) (q (w 0x8c40ba814b08f2 0x3b42424a718066 0x5d43f287430f6e 0x1efa242c0330462) (w 0x1344408874b07de 0x8c40ba814b186e 0x2afe2428a710066 0x1c3437883ef0df5))) (q (q (w 0x2afc2e682370e12 0x11e41e685a9090a 0xcc11881750296 0x23fc37c43ef94e2) (w 0x29c41f787ab0f46 0xcc23c83cd022e 0x3b449743ef8296 0x1c8438c872d0e22)) (q (w 0x100c49283ef0e36 0xf2c4fa84a51ace 0x52c08b8bad08f2 0x278c019823102ea) (w 0xefc6c3803308f2 0x93a1f7c03308f2 0x255c08b867b094a 0xfbc019844308f2))))))) (q (q (q (q (q (q (w 0x10344ec82308cf7 0xf2c1e2867b13b6 0xfbc019844313c6 0xe941cb43ef88f2) (w 0xfe41f883d688f3 0xf5e1f78033090e 0xefc19a89c11399 0xfbc33dc033078a)) (q (w 0x274411843d787ae 0x24961eb80330886 0xb0453a84f10b31 0xa0c183819b0332) (w 0x28cc08785a30b3a 0x271c54484670752 0x226c1fd89251122 0x5d40bb8a6d090e))) (q (q (w 0xf5c221867b092a 0xfbc11881170066 0xa0e18587ba8333 0x2acc0b588ff0a41) (w 0x219c5f983a913f2 0x664019843d1382 0x110c416849487af 0x12121f7c03307f2)) (q (w 0x7643024485835a 0xcd44e38a20890f 0x10940cc849f07e6 0xc9454146059122) (w 0x30406380eb0306 0x9444978a690a92 0x1b0430284830c5a 0xb141f386351192)))) (q (q (q (w 0x21a46d484250a42 0x27e4156830b027a 0x5d40bb84931b5e 0x13dc11885a90296) (w 0x45c4f381990066 0x36e401940eb93d2 0x110c1eb89328907 0xcc573849511a6)) (q (w 0x3ac24180eb13d2 0x3ac6438d8281d7 0x27921ebc0330332 0x1812290c96f0ada) (w 0xf5c23286b50286 0x8c464383f907de 0x50e019819901d6 0x20b423383f1138d))) (q (q (w 0x120c6db813b027a 0x50c07580330462 0xefc35d823081d7 0x1c6209dc03301d6) (w 0x1be43d387a311fe 0xf341e581170f56 0x121a0a1c03301d6 0x14345d6848505de)) (q (w 0x128c5a681430b42 0x26cc4d481c5081a 0x269c4e8814b027e 0xc2c6db8d8713c6) (w 0x66411881170b52 0x3ac1e683cb077e 0x90a08bc13b0066 0xe2c23389e3168a))))) (q (q (q (q (w 0x8c40cc80eb022e 0x211c29440338066 0x45e50d845a81d7 0x2c8209dc0331a51) (w 0x1bec11b80c5055a 0xcc0a581790e36 0x1f4c0b886fe827f 0x6660af87588287)) (q (w 0x1c420acc1590e55 0x5bc394423182ae 0xefe0198a068487 0xcc64780c51061) (w 0xfbe12187f287af 0x2514391816b0e05 0x116e335845a8907 0xcc0d6860b0439))) (q (q (w 0x6660cc87e0890b 0x1fca243c15f1919 0x45e01987d3022e 0x2eb2294c4ed1471) (w 0x55c37745a9861a 0xa62305c15b0c0b 0x54411842998156 0x1f8467d875a8463)) (q (w 0x19ee2d887de8c5b 0x214a35dc5b10fd9 0x5443ad46c18066 0x156a416cc110e7e) (w 0x20c621288810156 0x214e6018c8d0eb5 0xc72434c517155d 0xcc37048d3975a)))) (q (q (q (w 0x23fe0198a768dc3 0x8c438981630e61 0x1eac0748b368463 0xcc397874b0ece) (w 0x1c1c0d686f8924b 0x24ce64f8bee925f 0x116e019845b0265 0x1eca211c3e70845)) (q (w 0xcc1d949459b16 0x1cac0628d128767 0x255e01987a70ec6 0x26a637c80c50ddd) (w 0x27aa4d9c0c50e55 0x31ec3af49cd855e 0x6b43d349e7835a 0xcc53249e9900e))) (q (q (w 0x36744c5873e93d7 0x1fe40af87669317 0x27e628b85a293eb 0x4c2503cc431ab5) (w 0xcc09a41318066 0x12460198490826b 0x4ca246c0330919 0xcc09b41338066)) (q (w 0x115e0198456826f 0x122a247c033091d 0xcc22e448b8066 0x2236019888c88bb) (w 0xeba1d8c0330761 0xcc1da43af8066 0x24460198910876b 0x2102487c033121d)))))) (q (q (q (q (q (w 0xcc50948418066 0x1b5601986d49427 0x215a320c0330c81 0xcc2d548578066) (w 0x1b9e01986e68b57 0x1baa372c0330dc9 0xcc36f46eb8066 0x286e0198a2c8dbf)) (q (w 0x2aea510c0331451 0xcc42d4a298066 0x10ce019843290b7 0x5b2516c033163d) (w 0xcc151416d8066 0x216601988588547 0x2eca51cc033166d 0xcc3064a658066))) (q (q (w 0x29b60198c648c1b 0x1a02538c0331901 0xcc63946818066 0x29de0198c6e94eb) (w 0x27224ccc0331331 0xcc46c49c98066 0x2a0e0198d2e91b3 0x325255dc0331731)) (q (w 0xcc6154abf8066 0x2b760198d0895a7 0x33b2574c0331725 0xcc69d4af58066) (w 0x2c6e0198d44961f 0x24b244ac0331129 0xcc6b0492d8066 0x21860198860963f)))) (q (q (q (w 0x35b24d7c033135d 0xcc5b64b218066 0x11660198458966f 0x13a1dcc0330771) (w 0xcc673404f8066 0x1ae601986b896c3 0x344a512c0331449 0xcc33b4b658066)) (q (w 0xce01982ce8cef 0x2972167cd2d0dd5 0x9f452e4b6d839a 0x15c44fe85950b42) (w 0x16742918525066a 0x15c436e4a5d8ae2 0x27942238b9496ef 0xcc42238a5c9727))) (q (q (w 0x29765388796888f 0x29c61e8853714a9 0x178a5cac0650269 0x2c1c4c24a7d94fa) (w 0x2e664db83c300f6 0x2e5236cc0270db1 0x29e41d94bb390da 0x10c421b864a94f3)) (q (w 0x2f9613f82c0976b 0x18361b981e30c19 0x30462d183a907c5 0x25cc615c82f0265) (w 0xf744094c3781ce 0xe842994c3b8456 0x319633c86b3091e 0x1cb25d1c0d91745))))) (q (q (q (q (w 0x1d41d94c6f8872 0xa94184885e98e7 0x11bc247485f8b2a 0x320647c83b298ef) (w 0x4ca2f4c5e909e1 0x2fc2e34c8b81ce 0x2db61008b6c991b 0x1cb2647ccdf0269)) (q (w 0x19e42484c9582de 0x6f410b4c9f8bc2 0x740de89029943 0x86c10c8097007e) (w 0x21b446d81350266 0xfec50f490384e6 0x337e2b88a48998b 0x20725c5cb8b0589))) (q (q (w 0x70c61a4ce783c6 0x33ae65085f8986b 0x18fc18e89030635 0xaa417883169207) (w 0x76c0f085c5032a 0x86c10c81a50356 0x16aa676c63f11b6 0x30ec3fb4d0990da)) (q (w 0x1cb40b5870d192a 0x14cc1778b349a27 0xaec31a86b3062e 0x11242da88170d82) (w 0x12544098bf30822 0x1fdc1e9814b07ba 0x1cb40b5870d192a 0x3fc0904c959a26)))) (q (q (q (w 0x78c50d4d1380ae 0x19de2d886769a53 0x16dc396816f10b5 0xf045b34d2d8fee) (w 0x34ee1778af49a5f 0x1172087c10f08cd 0x33ba336c5490cda 0x241c3b34cef87b6)) (q (w 0x353e24c88109a8b 0x1452335c66b08b9 0x21b40994d1f9a3e 0x32045ca4d558cbe) (w 0x16dc6384c8180ca 0x1fcc641875a9ab7 0x23f2641c5b70e06 0x22246414d618796))) (q (q (w 0x16dc2da87f49907 0x35ce5b189e31adb 0x165414e86070b41 0x326c5a685711ad6) (w 0x362e292859c8c0f 0x27f41e5827d1ab6 0x181c6b085710b2a 0x35842b885a11ae6)) (q (w 0x2c1a303cd730c0e 0x2d8c6b64d618e9e 0x181e3038443087e 0x181c47e83cb1935) (w 0x35ce2d887be8c0f 0x204440b8a9b1015 0x36362d888169537 0x1fc26c8c5710b21)))))))) (q (q (q (q (q (q (q (w 0x16d44094d9b8b6e 0x3686156872a9b3b 0x16426d1c5b70fe5 0x16dc3fb4da79922) (w 0x36ae2db879e9b53 0x1eea69fc5b51a7d 0x16c44084daf84a2 0x222409988aa9b6b)) (q (w 0x36fe2d8872e9b7b 0x23cc0ba85b10e95 0x26346e0c0ed01ee 0x16d43dd498d9ae6) (w 0x37162da87469b87 0x1d8a6e3c5b50fd1 0x16dc3e94dc98b6a 0x9543364dcb8c0e))) (q (q (w 0x1aa428a43ed87da 0x79c0ef8d1e8cdb 0x37362db87ee9a3f 0x226207cc0f907d9) (w 0x9dc0598d5b057e 0x9de47e88eb0aa6 0x19c1f6c5b70e05 0xc2445948999b96)) (q (w 0x374616e85a29b9f 0xc34171850b1905 0x22d430384630b46 0x3405780b308ca) (w 0x3744459826904ca 0x14e46058a4b043e 0x2ce1b088fd1ada 0x7640f1850b1b45)))) (q (q (q (w 0x71c15280bd191e 0x163445588891ab6 0x168c2ce830d040e 0x35b429c8c0b043e) (w 0x2cc303836108c6 0x197a059cdcf11fa 0x13141d88d9b11ba 0x142c6d184a506e6)) (q (w 0x71c23382df116a 0x168c1038d5b05c2 0x302c525821f1b96 0x23f46b6853b0a72) (w 0x36ac303836108c6 0x2fe42a242e18166 0x3574285849703b2 0x12c45a860d1b46))) (q (q (w 0x81c2ae8307061e 0x22cc12885a30b3a 0x118c0598dab05c2 0x87c1b08dcb0c0e) (w 0x14e45258da91816 0x356a059c8fd1ada 0x302c059823b0472 0x2ce6b688fd0a72)) (q (w 0x35b447e843f0ccd 0x43c48f88b28473 0x1b2443685d11b7a 0xbbc2ae84990a86) (w 0x16746d183e701c6 0x2b2423084670b46 0x36a41f083a908c6 0x35b43038bf7167a))))) (q (q (q (q (w 0x78c6d142e191fa 0x35b417786ad05b2 0x162429e42e39166 0x8e41f083a90b3a) (w 0x35b447e86070166 0x8e444c40b386c2 0x2e4c6c640b38166 0xf8621e80b28473)) (q (w 0xf861f089e50165 0x14e60ff81f905b1 0x35ca29dc5b10f55 0xc343d345898616) (w 0xf842218c9a8b1b 0x16d43ed40b38166 0x5e424a43e18c0e 0x16841288b808c1b))) (q (q (w 0x1254627811d1b86 0x11841f38d6d0166 0x247e1868dc891bb 0xeca0bbc1770929) (w 0x25442c64b8180ce 0xc2c6e182f501da 0x2e046e2865f0ba2 0x2cc6b6849502ea)) (q (w 0x370a5c0c5b51b8e 0x23ec09380f70602 0x2c45c08dc902f6 0x292c6ce8401014e) (w 0x10941f183a90756 0x12540a58c9b1122 0x226c2da870b1b8e 0x2e060598d6d0c0e)))) (q (q (q (w 0x2f464089d11b91 0x12540a5870b1702 0x2e062da8d6d0166 0x2c642d082ff1a7d) (w 0x147c69f4bf99936 0x16842ce8a8904fa 0x15c42ca89fd1936 0x326c1ec83d317e6)) (q (w 0x34fa1eccd6d0166 0x199459182bf041a 0x2a9c4728a4b1972 0xf6444d8b81066e) (w 0xafe0598c9b0c0e 0x1a14507858b00b5 0x35c15e80d91a7e 0x2cc24a8bf31936))) (q (q (w 0x23ec48f405b9ada 0x271c19b846701c6 0x52c473805b0852 0x2cc5f9870b092a) (w 0xb0415f8d6d0b6a 0x1a1202dcc9b180e 0xc140bd8a3315f2 0xea41d285a317a6)) (q (w 0x15cc1f184f11a7e 0x16c2ca859918a2 0xafc24a8c9b0c0e 0x16d46b680b317e6) (w 0xc1c4488c1080b7 0x181c233810f0272 0x4e66b680b3092a 0x5ec09c89d1138d)))))) (q (q (q (q (q (w 0x2fcc0cd819d092a 0x197a09ccd6d0166 0x271c1d880bd1766 0x1e9a160c06506d6) (w 0x10a449d80d911ba 0x296c0cb83370bc6 0x2f4c071810711f6 0x5d46e482c108ce)) (q (w 0xafc24a814b0272 0x16d46b68bf30e16 0x16c4fe85671b3a 0x2d6a02dcc9b0166) (w 0x283c2ca89fd17f2 0x16c50a85710b42 0x35b464d80b30c0e 0x4e60ba849480b7))) (q (q (w 0x368a15fc0b313b1 0xb6c17781e313f2 0x315430c88b112a2 0x1c8c6d582ad04a2) (w 0x2f406b82bf1166 0xf9c05984250616 0x164215fc5b700b6 0xf6652482c186be)) (q (w 0x23f424a8dc10b11 0x199c11e44f18166 0x28dc6958bff1a22 0xf642b885a315c2) (w 0x331a2c4c0b30c0e 0xf642b8858915c2 0x2cc30382bf09e2 0x337215fc3e700b6)))) (q (q (q (w 0x23dc2b3855309c2 0x13c60598b931b52 0x155c05289cf0171 0x4e44f2856d082e) (w 0x13c405988fd1b1a 0x2e602d83e7057e 0x23f435d8a5f0929 0x2ddc4f242bf8166)) (q (w 0x2e415f80b30c33 0x3492332c05b07ce 0x15c418382070cce 0x181c2ce89870b46) (w 0x11944a581031572 0x166a44dc60708c2 0x23760598c9119c6 0xafc332889b1169))) (q (q (w 0x2e602d83e70172 0x199647e889b00b5 0x366c2ae8499132d 0x368c2878aa90b22) (w 0x2cc47b84a51b52 0x226e28b836b11fa 0x148c44d8d910669 0x166a47dc8fd0166)) (q (w 0x15c408785a116b6 0x12c47e80b3066a 0x23f40598590923f 0x366c3628daa93a3) (w 0x43c55485291166 0x27442ae85731ab6 0x36a425288fb123e 0x143c47e80b311ee))))) (q (q (q (q (w 0x145c6d185230a4a 0x43c2758928821f 0x23f405c805b0a46 0x1046a0410f8cca) (w 0xb5425c84ff013a 0x174442e86a305c6 0x78c18f86c90d8e 0x7cc45986c30a86)) (q (w 0x356c17782ff0932 0x168c6d4855d1b46 0x366c3a78ac9130e 0x13845468b3f0946) (w 0x23f426784eb09da 0x81c29e42e39b9a 0x22641d846c38b46 0x1b1c1b5865b0cce))) (q (q (w 0x15c418385470096 0x9442ce85a30aba 0x1b0c6ad85291b56 0x23dc6d488dd1166) (w 0x2e4332810f05c6 0xc2c47e80b300b6 0x81c3338d22821f 0x2cc2ce85a30ae2)) (q (w 0xb8e47e805b0a7a 0x19962ce8571181d 0x43c05986071496 0x16c17184e109d6) (w 0x9dc47242e391fa 0x3ea13bc8fd0166 0x208c410845d0676 0x1a3c33786cd096e)))) (q (q (q (w 0x265c35086a50aca 0x9dc6d4849909f2 0x15c41358b191166 0x356c6cd84a10806) (w 0x13ac27684e1066a 0x23f42bc805b099e 0x265a2b2cda306e6 0x36a41b9849913a6)) (q (w 0x1a8647e80b311ee 0x366c66f86370985 0x159447b84a50d42 0x149429185171b46) (w 0x16c05982e30a1e 0x43c45a88fd0172 0x145c2528b1085c7 0x1a8610385a28acb))) (q (q (w 0x15945ff81cd1ab6 0x292427085730b32 0xb8c278853f0166 0x16220e6c05b11fa) (w 0x162602d88fd05c6 0x12644cb855d07b1 0x143c28b8da306e6 0x13c40e68d9b0b12)) (q (w 0x23f408788b505c6 0x2e402d80b30c0e 0x2e44f2805a8173 0x16c29b810f9b22) (w 0x2cc08741cd8166 0x43c47a859c821f 0x43e02d80b9039a 0x43c24a830b1319))))))) (q (q (q (q (q (q (w 0xbbc1b980b30172 0x16742d08db50a1e 0x43c35d805b12de 0x279420689d8839b) (w 0x73405c805b0166 0xb8e1f889e4839b 0x43c0e6844d057e 0x1aea05cc0b900b6)) (q (w 0x1a7c5088a9b06e6 0x10342878537098e 0x16842d183370bc6 0x1c3c1808c81172a) (w 0x181c4f283dd02f6 0x12540a580b911e6 0x16c47e8af30166 0xa4c0d184a51b6a))) (q (q (w 0x16c11c8c551ae6 0x36fc0628bad11fa 0x43e05c88f30a76 0x145c2d183dd1809) (w 0x8e462a8d73021e 0x31405988fd092a 0x2eb405c88f31b7e 0x2792087c05b0a76)) (q (w 0x16c408741cd9b2e 0x23f41488245039a 0x36fc0628bad00b6 0x43e05c88f30a76) (w 0x52c5ca83dd0e1d 0x2cc02d88fd092a 0x23cc29d8dbf018a 0x187c2e785b10172)))) (q (q (q (w 0x15fc210410f821e 0xecc1b983371b6a 0x21f42f3865b0762 0x35cc4f2814b11e6) (w 0x2cc24a80b90612 0x43e02d88fd021e 0x168a0e6c5b10e1d 0xfc42328ab9023a)) (q (w 0x734032810f0d76 0x181c4f283dd02f6 0x23f424a80b911e6 0xec2087c0b300b6) (w 0xdac071811d9aaa 0x43a0e6c46108ca 0x22aa11cc05b1726 0x8e605c823900ea))) (q (q (w 0x2e5215fc5711455 0x108405e83e714fa 0x368c6cd84990852 0x2e4455886917fe) (w 0x15741ad88f71b52 0x13ac1ed83ed0b22 0xf66059810f00b6 0x2c4c6ad85250d85)) (q (w 0x16c059810f0a52 0xdac071879487db 0x3392263c46108ca 0xf5417044f18a2e) (w 0xfc459f83350946 0xfb4270835f1b36 0x16c05982390c0e 0x81c1ec42e1821e))))) (q (q (q (q (w 0x2c4c6ad85250b46 0x2cc29482e109d6 0xed2170c10f00b6 0x10a4233833706d6) (w 0x4d409980bd01c6 0x1b24363886d0cb6 0x283c4fe8d5a87b3 0x22946d143ed8166)) (q (w 0x125c5888d9b0932 0x43c02d80b30a86 0x165413e83ec8a6f 0x368a1f6c0b30b42) (w 0x356c6cd8b2b0932 0x16c05982ff1622 0x151a29dc497021e 0x1626509857f95d6))) (q (q (w 0x150c1f3898317dd 0x162412888b30a76 0xf641708dab054e 0x2cc11c80b91156) (w 0x159c6d485730aba 0x368a170c10f07da 0x128c27883e70c2e 0x34ac275835f1b36)) (q (w 0xf6402d86070b32 0x2cc11c80b91156 0xfb42b38da90aba 0x226c29b44f1821e) (w 0x148c55c833507ce 0x13c42c582e10b46 0x15742b885671b52 0x2cc30383d907da)))) (q (q (q (w 0x22ac11c810f00b6 0x55c45642e18172 0x2e417083d99156 0x43c02d80b30c32) (w 0x290459584a485c3 0xed21f6c4ed11ee 0x3141b9813511f2 0xcdc45a8dab1b46)) (q (w 0x15c455389e5115a 0xb8411c8b2b13fa 0x2e40cd89070a52 0x2cc02d84ed11ee) (w 0x2e41ec44f1821e 0x13c40a5849509e2 0x2cc24a44f18166 0x34846ad45378296))) (q (q (w 0x2e429b83d88a77 0x178c24c8a6a87b3 0xdcc43e8da90a1e 0x368c4598cb90b4e) (w 0x32445498b190606 0x13846908d9b1ab6 0x13c411c810f00b6 0x22d405c88ab07b2)) (q (w 0x2cc6d3453785c2 0x43c02d85370a76 0x208c68f453789e2 0x3e427c84ff159a) (w 0x126434f868f0676 0x179467b845b0f2a 0x29b407b8da90bc6 0x1284459837304ee)))))) (q (q (q (q (q (w 0x32445498b191b46 0xf6411c852b033e 0xb8445a80b91156 0x13846cd84cf0a6e) (w 0x28da07cc10f00b6 0x356c2928a4b0cca 0x181c27584e101f2 0x13c4087805b0166)) (q (w 0x16dc48640f985c2 0x1e5419b8aa684ef 0x43c05980f911ee 0x8e4170853704ee) (w 0x9de05c88ab07b2 0xdac1b9891b1b45 0x2cc2c8857104ee 0x3e417088b5021e))) (q (q (w 0xa9c1288ae884ef 0x166c4568dab1166 0x356c6488b131632 0x3e447b8da904ee) (w 0x13c411c810f0166 0x2e605c88ab07b2 0x3e607b866b10f9 0x16c0878b930171)) (q (w 0x2e61b9811c80b7 0x181c33d8cff1b95 0x15c4515805b07c2 0x372c303867b13ca) (w 0x16e059805b07c2 0x317c2928d110b45 0x2d8c524857307da 0x1b0457240b399be)))) (q (q (q (w 0x8e60318132821f 0x325c3db88d90f2d 0xb8602d88fe84ef 0xf3c1e582ef1112) (w 0xa9c4b68b6287b3 0x1cd439f43d987b2 0x2d8a1f0c05b0f66 0xafe1ec85a3057e)) (q (w 0x29521ecccc90db9 0x317a22dc507074a 0x13c62948b8f1b16 0x158c11281a71391) (w 0x78c2c784ff073e 0x1cd229bc6e50d3e 0x199c690873b108e 0x1eba29dc6c10c6a))) (q (q (w 0x13c42b8853b0612 0x14ee2948b8f18be 0x14a45c78c0118bd 0x14dc3d7458987b2) (w 0x1f6424c858905fe 0x14ac29d82b30ee6 0x1f740f987d70eea 0x16c27885670946)) (q (w 0xf642948b8f18be 0x13c61ec871f0166 0x190419b80bd084d 0x165426782a7096e) (w 0xf9c373868f0b22 0x9442a285490aba 0x1e6c37389230fae 0x16c1ec80b309e2))))) (q (q (q (q (w 0xbfc5948c5e884f 0x1ebc55c85298b46 0x28b41f38573084e 0xf643ee805b0aba) (w 0x6e41a98dac8a6f 0x13ec62f833506e2 0x143c292852309f2 0x14dc3e883e90a52)) (q (w 0x1b9434f87750faa 0x15cc21387af09ee 0x15141248a2d0ae2 0x16c37389230aba) (w 0xf64278879b0fba 0x133c63084b886a7 0x1a3c3eb83530b22 0xf6405984f10dce))) (q (q (w 0x159c4d8435380b6 0x12641a9437189e2 0x13dc25083710fba 0xd4e05983d90fae) (w 0xf641a9896f0fb1 0x87c0a186e086e3 0x13b45ce89e50cce 0x168c177820318be)) (q (w 0x258c1b885730ae2 0xd4c3ec851700b6 0x292c251414387b2 0xd4c3ec85170286) (w 0x1a32059c0b307b2 0xf5a0a1c0c502ae 0x8ac2e6435382ae 0xf5e48a86de86e3)))) (q (q (q (w 0x1b7c08789151115 0xfa64da86e487b3 0x482213c9df0dbd 0x67c11f40918122) (w 0x2f942cc44ed833a 0x1a8c36f45298b22 0x14ee10982928a6f 0x8ac43b80751775)) (q (w 0x50e11581428b13 0x43a2c5c2ad021d 0x2d142ca45cd8456 0xccc19885711512) (w 0x170e13785c28bc7 0x181e2ae850f0db5 0x32fa30bc1c11501 0x197437546198512))) (q (q (w 0x19964fc84a48c3f 0x109a33dc311051d 0xbfc600442786e6 0x153c17484648d1b) (w 0x153e1b9845c85d3 0x24d2352c8bf0dbd 0xb6401d801703be 0x1bac2e78a210266)) (q (w 0x1e8a35dc6e51162 0x1b0e3d585ad12c2 0xbd4362c05b0dc1 0x1ad20b3c1670d8f) (w 0x2de423246b58882 0x54439a46c988c2 0x1b760ab872a8db7 0x13fa423c05b0dc9))))))))) (q (q (q (q (q (q (q (q (w 0xabc3df45378a6e 0x226602d810e9117 0x226e3f480f70f75 0x13ca452ca350b55) (w 0x286a279c19b0a4a 0x4d462948ab84a2 0x22b646d886d0432 0x2722459cb670165)) (q (w 0x2b7440948b580b6 0x237618687a9192a 0x15741778c6f1199 0xabc64a896f0b46) (w 0x237428b830d0f52 0x109c1b7847a919b 0x1f7427e848f0806 0x14f41e7850f0cce))) (q (q (w 0x19343658409099e 0xc641788bc50be2 0x210c38686790e6a 0x894360863f0d3e) (w 0x1b9c1dc821f0442 0x27ac0f185ab0dca 0x1e3c40088cd101e 0x16c18587bd192a)) (q (w 0x237418687a9055e 0x8a40b3874886df 0xf7424a870d02ea 0x1fdc46e830b0f7a) (w 0x29d43fb436f86de 0x27ac114870d1876 0x10b418687a9192a 0x111c4f2436f86de)))) (q (q (q (w 0x10b4696836f102e 0x235c33d8998888f 0x884112806d00e6 0x16ac4e484850c42) (w 0x20043e6880f03c6 0x202445c81ad0f7a 0xc343d4830b0946 0x205c22380b300b6)) (q (w 0x19641d8464d86de 0x142c1b2863506d6 0x87c5b68667063a 0x14f4153827f094a) (w 0x34ac5888a490aca 0xeb43268cdf09c2 0x16c64a84470166 0x1cb213fc36f102e))) (q (q (w 0xc343d48c950b16 0x9fc409822b00b6 0x168c101850884ff 0x1b0460d86e086cb) (w 0x1faa1b7c05b192a 0x1d9407180f70d3a 0x8ac1b7444784fe 0x1596684887c86df)) (q (w 0x32ac5df82f116bd 0x4cc1108225003a 0x78c4428911043a 0x21b446d86c10c6a) (w 0x162e02d85ab0ba2 0xdbe1b783cf1025 0xc3c03182870b15 0xbcc66181328b17))))) (q (q (q (q (w 0x21b406582a90556 0x16ac488810f0dc2 0xbc42e0464d80b6 0x19ee0978cb105ae) (w 0x28843208cab1a19 0x16ac2e888d70cf6 0x162c407467b80b6 0x32543c788010f9a)) (q (w 0x1c343de827f0eca 0x18c3b2458b86de 0x3424099474984fe 0x325422387491013) (w 0x162c02d827f0eca 0xdbe3de836f0e1a 0xec2223c2ef13f1 0x162e071846706d6))) (q (q (w 0x197467d81330fd6 0x1d42d586eb10da 0x16c13f8765192a 0x1c433d47498fba) (w 0x193417982ab00d6 0x1b0431a831b063a 0xdbc3a4464d80b6 0x2d5c4b7436f8f7a)) (q (w 0x30ac18d474996c6 0x1fae1c58ad48f7b 0xf7a407c0c51449 0x5d44f64817942a) (w 0xab40628840919b 0x23ce10f8cb291bb 0x164c2b889cb0b31 0x23d603a83b48b27)))) (q (q (q (w 0xa4a47dc063121d 0x14d43b148fd855a 0x242648487f0921b 0x243e1e981791a05) (w 0x1f9a48fc3a5179d 0x16c3754935931e 0x25b6206840092c3 0x16524c1c22b0fb5)) (q (w 0x16524c6cb7512da 0x23e447a498f8886 0x269c37048f996ca 0x8c24d8c07b132f) (w 0xe3c25249b58602 0xd24e5c695136e 0x1fca02cc00700b2 0x409949d18172))) (q (q (w 0x15ac656400181ee 0xe941de456b857a 0xff4069842a93a7 0xfc423249d98692) (w 0xfe426084a093bf 0x8ac6a444c19196 0x28ae19989e49427 0x3292519c5670aa5)) (q (w 0x16d45b44a358666 0x29560b98d129493 0x116252dc5b30921 0x186c57844598b5e) (w 0x29ae30d8d8e94bf 0x237253ec5b318c9 0x16c411948dd82ae 0x1660cd80588467)))))) (q (q (q (q (q (w 0x2cda540c12b1641 0x54461b4a9b8b66 0x185e25486169573 0x1ae20a1c5b50285) (w 0x148c2d146b98b5a 0x205e198881695ab 0x216a572c5b316c1 0x154450f4ae98b6e)) (q (w 0x2bae0c28d1e8aa3 0xdc2578c1f919cd 0x16c44e643718b6a 0x16d602d89b08b63) (w 0x11624d8c05b0635 0x16b449644598af2 0xaf615e8366925b 0x1ad21b3c5b310b5))) (q (q (w 0xf2c53845b38886 0x205e19988168d6b 0x15424e6c57915c9 0x16bc0a945518692) (w 0x18c11487bc82a7 0xbfc17e8c428b5f 0x25364a687508f7b 0x12e230bc2210c2d)) (q (w 0xd3c5be4a718952 0x35c42dd4ae595f2 0x1a5444f8349000e 0x209c5c14b21849e) (w 0x2a8c1d38466904f 0x102c5b38a10874f 0x1922551c9e507a2 0x1c2a239c47508e6)))) (q (q (q (w 0xe941c94b2380ce 0x136024804c9653 0x116a14cc2990aad 0x3143ce45198a32) (w 0xaec3df4b2b8e42 0x3dc3d74b378e36 0x153a59fc7570fa2 0x203c3d9454f81ee)) (q (w 0x1d6c3f0879f0e46 0x29b44bd813296af 0x29b64a6876692f7 0x2052445c88b0f2d) (w 0x1d9a5afc7a7055e 0x29fa5b0c75f188e 0xaec36a4b698a32 0x1bcc158816c8dab))) (q (q (w 0x1d443b387130ec6 0x1f4a0b6c75b0ebe 0x27463ad87e113a2 0x1d6c3e985890fe9) (w 0x267c4d388948b13 0x32e41068a4a96db 0x13e45cb83b0841b 0x2de664f813296ef)) (q (w 0x1f6a5becc930eb5 0x2f525c0c76300ea 0x15b44cd456f8ade 0x266e210835b066a) (w 0x12f25c1c2290e01 0x2e4e24b86e70d1e 0x81628382050a19 0x156a568cad10a15))))) (q (q (q (q (w 0x11943c680a90322 0xfe40178391084a 0xaec3b34b979402 0x35c3894bb38e26) (w 0x2f3e56a83349777 0x27045f983dd102d 0x27b44df481787a6 0xf3440b49bf8c1a)) (q (w 0x2764250855a902f 0x13624ecc26107fa 0x27b60cd836316aa 0x256e3d2895b1021) (w 0x1ce25aac3730761 0x318c3d880e918ea 0x27f62b389fc97cb 0x2aea5f7c2f50e75))) (q (q (w 0x13443834bf983c6 0x2940904c058e1e 0x1e72603c269015e 0x27f45034c0f9a62) (w 0x1c2c0ad89029823 0x1ffc3e5805b134e 0xbd455d4c1b8f16 0x245f14c2b81da)) (q (w 0x2efc66985c097c7 0x121261bc2a90556 0x12e261dc1e100da 0xd92623c1c3037a) (w 0xea45ff43658a3e 0x1d6c55c87b298c7 0x9f45034ab98e7e 0x9f665c88e513fa)))) (q (q (q (w 0xd1460985bb15b1 0x2b2428c45bb893e 0x1c440b487228a33 0x1ee424c87b693fb) (w 0x2b265f687a4940f 0x2d9a5f6c1e310e1 0x2d144124c6595e6 0x2d1602d85aa904b)) (q (w 0xa4a637c05b0c3d 0x180c0f44c75975a 0x2a5e1fc8a968c07 0x4dc640c5cf12c1) (w 0x2e4e02d8b92826f 0x2bfa13ec20d04f9 0x320e4a38bff038e 0x32461e683cb134d))) (q (q (w 0x21d628388750a19 0xcd2649c15b0ddd 0x11825e6cbcd1826 0x304e64383f908c6) (w 0x15c05d82810249 0x3dc22e40bb801a 0xf5e1eb85348503 0xe7c0ff865506f1)) (q (w 0x18c48143798956 0x1f343b2870d0cab 0x195611486548f9b 0x325e38580630ec5) (w 0x1d9a64dc9a7021d 0x16aa64fc72f02ae 0x13845864ca58caa 0x155c14b85e2995b))))))) (q (q (q (q (q (q (w 0x274c19a83f70ad2 0x32b41a68b0d09ce 0x67c6034297952e 0x247c1d582a503de) (w 0x110c19a81d302fe 0x30b443183f115b6 0xc2403f8085004e 0xa5c25289550d3a)) (q (w 0x291c1a681b5000e 0x74e5868cad09ce 0x358c56d8551118d 0xa5e52381b5000e) (w 0xa5a1a6c30d10a5 0x34020e9ccad03a6 0x74e0e982978796 0x2e8a2a8c14b1291))) (q (q (w 0x1c0a2f1c3c1160e 0x10b45744a978772 0x2eda603cba3161b 0x32b603f8c2d81b2) (w 0x2e8c1a585e31225 0x1d6a2f1ccad03a6 0x1c0c2f18085194a 0x1fbc3e2805b195a)) (q (w 0xd340e98c070efa 0x8ac54d408583a6 0x178e06c89c283a7 0x1a72163c2c70549) (w 0x2a6e1c589b70092 0x301e210840d16c5 0x32b611583d914e9 0x22a643b88a914b5)))) (q (q (q (w 0x32ce07f80790291 0x334e4b3841f1101 0x33766228c43128d 0x1cba671c9d30669) (w 0xa642ca4ce5818a 0xa661f98569084a 0x32ca56fcadf146d 0xd246714cb382e6)) (q (w 0x115e334845699c7 0x338a334cb9f0e89 0x1e1a5cfca5907e6 0x6260c28189187e) (w 0x28f233fc67f091d 0x2fcc4df812900ba 0x2f0c661405d87a6 0x26fe06289aa8253))) (q (q (w 0x2d9251ec05b0b99 0x16c42c4cc3818a 0x26fc1e787dc99cf 0x9fc18487650f52) (w 0x1cb40b7805b06de 0x1ea4184836e8ecb 0x204c11582a306df 0x216a3b2c72d0eca)) (q (w 0x1bac4538c77176a 0x89415b810e8f53 0x2ed41d1808e821f 0x176442c885b01be) (w 0x9fc3e6408f8dd6 0x16c400878f0b56 0x37e386822902de 0x5bc15d84391715))))) (q (q (q (q (w 0x1d9406f872c84ff 0xe8e02d83b881bf 0x1c3439683b982d6 0xdbe156836e8bb3) (w 0x204a2ecc72d0bb2 0x16c36045cd8b9a 0x1fda3b2c6350e1b 0x17342ec80df07ba)) (q (w 0x1cb41b78c9500b6 0x288404d845c81bf 0xdbe375866f01e2 0x168a2e6c43915d1) (w 0x113c1d745d9957a 0x11f60b4847c8e5b 0x19023c7cc8d1769 0x16c51088ff059a))) (q (q (w 0x119c1b58a168f9b 0x15223eec46507ce 0x16e42ff824d07d6 0x14542b186a90d56) (w 0x7f40e0852d049b 0x27241ab803d0036 0x16ac46d8c2f043a 0x1b9449d86df10ba)) (q (w 0xfae24c8537073e 0x1c7a28ac53f16b1 0x2fea296c43d13c6 0x16b428786c10d66) (w 0x1adc24e45ff8e5e 0x134438c81ad0b62 0x324c389449d8e5e 0x27bc18d830d17e6)))) (q (q (q (w 0x8ac24e85ab0c7e 0x1cbc2d6843d0bfe 0x11045ac87270886 0x1caa18dc443087a) (w 0xc6e21e831b13ca 0x23b41b28389168d 0x14742d1849f0a0e 0x110c18d843d16b2)) (q (w 0x19da18dc4411382 0x215c2ae85a1136a 0x16c1848bad0713 0x10b4221872f0616) (w 0x110c47483a68883 0x1cac41586ee874f 0x1c442878523102e 0x2fe417782f50b46))) (q (q (w 0x1ca44e086c10d66 0x38c18d84410e36 0x354a1d3c05b074e 0x1cbc33b8bad061a) (w 0x127602d85ab10da 0x23418b85a90e25 0xec437782ef00ca 0x196c24e8bf31846)) (q (w 0x10b42d586df0c7e 0x110438d843d0886 0x14b41d3872106e6 0x23602d831b0e52) (w 0x168a18dcbad11fd 0x8a437742e585ca 0x5d46528712874f 0x1c9438e87150296)))))) (q (q (q (q (q (w 0x27941f98ade8883 0x114c1d8449d8796 0x16a628387288a5b 0x98a2d6c61f1755) (w 0x10944cd80ab0542 0xf446cb83f3139e 0x98e04680ab93ca 0x143c3888bcb0e35)) (q (w 0x2e45bb80e901ee 0x29fc394849906e6 0x37c24a814b0e42 0x1c9c19982630946) (w 0xf74377871300ca 0x2344f283cb0e3e 0xa861f881cc8173 0x52c38980650172))) (q (q (w 0x1bbc1e5871f092a 0x2e604689e507ba 0x27941e583311b31 0xcc451b45ff811a) (w 0x187e04689e50796 0x8cc27c81f90499 0xce419d84750076 0x2dc431f89230d46)) (q (w 0x1b9c36f85ad1412 0xdcc24c85370b56 0x11cc3668b5283f3 0x28240fc89230672) (w 0x187c1f386e70b5a 0x1c8453f87290932 0x4e4388805b0bfe 0x1c7c1ee86ef0172)))) (q (q (q (w 0x279419984030796 0x1c7438a87270946 0x12540a5852b0e4a 0x2e613180df011a) (w 0x35c0d18c750e31 0x188421484cd017a 0x16b425285ab066e 0x15da06bc05b09ee)) (q (w 0x1ca4549896f027a 0x11040bd40d781ae 0x12544f28cdf01ae 0x2e41e5871f04c6) (w 0x22e045805b011a 0x29ac212802f1b25 0x27941e883f113be 0x22c39040b9811a))) (q (q (w 0x22e05c83dd0dde 0x5dc38881670ddd 0x1cac046822b0272 0x2e6185871b0116) (w 0x35e0458af50e55 0x1c4440b86550ddd 0x1c7438a80d705ea 0x16ac05c87130e4a)) (q (w 0x1c6c0468cdb00b6 0x4f602d831a81af 0x59e16782a10e41 0x59a0fcc40d1231) (w 0x2fcc38f871100ea 0x1c4c02d83cd0c1a 0x59e05c808d19b6 0x8dc29986550d7d))))) (q (q (q (q (w 0x8cc18089928467 0x336c24a86ef02f6 0x1c9438e871502ce 0x35c05c871300b6) (w 0x22e046808b0e56 0x2360328a791729 0x211a05cc50f1311 0x2d2c06f40d791e2)) (q (w 0x2aec18989c882cf 0x11b423788e08467 0xcdc396848a849b 0x98e1f380d50856) (w 0xa5461b80a10b71 0x2f40d68c3b0526 0xc344d689450e32 0x1c9438e87150616))) (q (q (w 0x236c25783ad07ce 0x16dc60185ab0c42 0x229c32e82630e46 0x1c8c2db8c0312c2) (w 0x1cc19d83b28143 0x2864b0865d0142 0x12bc050842d15bd 0x235a050c3ad07ce)) (q (w 0x2aec50d81a505e6 0x1cc02a81d90466 0xebc1d9836b08aa 0x98e01b89610cba) (w 0x98a150c0bb14a9 0x16dc392871d066e 0xc3438c830b128a 0x1c8c601807901fe)))) (q (q (q (w 0x98e4fe848300ae 0x3fc52a84130175 0xf9c13184210177 0x300c0a5848313fa) (w 0x115434042638e46 0x197467683b50626 0xb3e12889610b56 0xdcc394849f0791)) (q (w 0x258432e83b506d6 0x52403082cf01be 0xd3c38b809501fa 0x98c62c842b066e) (w 0xc2c18689450e32 0x16dc392871d0e2a 0x52c3918c0313fa 0x286050872707ce))) (q (q (w 0x1cac4fc8b550e51 0x1c542d58ced0456 0x98e2db87250e3a 0x98a167ccb901bd) (w 0x52403086eb0cba 0x52c38b80950d22 0x522131cc030b6e 0x1c64131807d18b2)) (q (w 0x233c601814b061a 0x32f439542638296 0x1ca42d1850f0a2e 0x1acc337845d06e6) (w 0x38c2db86c10dd6 0x9441f4426384c6 0x292c2ce80df0aba 0x32f418b850f175a)))))))) (q (q (q (q (q (q (q (w 0x1acc2d5863f0456 0x2b7a18dc5b70d82 0xcd42728411081a 0xce6557859d0a7a) (w 0x143c28b89890e51 0x1cac11d83d50672 0x1a8c1d687190636 0x316c17785b70dbe)) (q (w 0x300c18683050606 0x284185894504c6 0x120c3918c0313fa 0xd2449c87268143) (w 0x2ec62c423b866e 0x125c11d842b0842 0xc3438c83f31036 0x12642d442638616))) (q (q (w 0x8ec1db87270946 0x1ca211dc0df0692 0x1c9c5f6887110de 0x31640e2431b9686) (w 0xc6c25284a3071e 0x133c287823b077a 0x1cac11583d714c2 0x1c644358263079e)) (q (w 0x1b0435985ab11b6 0x20418686df10ba 0x98e4c880de8477 0x1c7c185823b1289) (w 0x120c60189fd0142 0x28639185b70296 0x8ee128862514d1 0x1c5a18dc3ff01bd)))) (q (q (q (w 0x11940a483fb00fa 0x277c150433998b2 0x28439081030672 0x52c2418c0313fa) (w 0x232c06f43398e46 0x22ac53783e8876b 0x1943ef43ff84a2 0x2de43e944418e1e)) (q (w 0x2a8c24a44738eae 0x31404544758796 0x156e2ad80de8917 0x29722d4c9231995) (w 0x92c16b45ab91c6 0x228c06f42f785ee 0x13be58384ee8b6f 0x1eaa2ffcbe301bd))) (q (q (w 0x314c44c461f99ca 0x21ec6bf86e08c4b 0x2022348c05b0f76 0x4a35bc05b00ea) (w 0x16c1eb46c182e2 0x82410380a287af 0x181630286f28413 0x18140b5815b0e25)) (q (w 0x1b8661c880c8c0b 0x1b963dd8a3f0f6d 0x22ac12882151149 0x19c63046eb80b6) (w 0x2c8c3ed46ef925e 0x1cb647680de8e2b 0x37a3fbcbf50ecd 0x14fc13443f987f2))))) (q (q (q (q (w 0x15562aa80de84d3 0x37a2a9c55301bd 0x127c06f45578aae 0x129629f84a4893f) (w 0x37a2a6c54d01bd 0x16c18e454b8a96 0xc5e02d8316863b 0x1002133c53f04cd)) (q (w 0x16c24844018a7e 0x123602d848c8923 0x37a2b3c56701bd 0x16c2c2456d8ada) (w 0x161e02d85868b0b 0x37a2c1c05b0b05 0xfdc06f43f387e6 0xff61fe80de87ef))) (q (q (w 0x14ba299c05b0a65 0x16c298452f80b6 0x123e02d848e8a63 0x37a132c53f04c9) (w 0x98406f45698ad2 0xc6602d831884c3 0x244229ac05b0a69 0x16c420480180b6)) (q (w 0x1b5e29f86d69013 0xefa251c53f0945 0x16c35e43bf80b6 0x190602d86408d7b) (w 0x2142409ca4b01bd 0x295c06f484180b6 0x216651a80de90a3 0x2a9a42dc53f1529)))) (q (q (q (w 0x298c06f486f8a7e 0x229655a80de9147 0x215a425c84b01bd 0x16c373485780b6) (w 0x1b7e02d86de8dcf 0x37a465c05b1435 0x16c51047918f22 0x238e55980de919f)) (q (w 0x37a476c53f1555 0x14fc61248ff9676 0x262629f8af29223 0x37a432c86501bd) (w 0x14fc22249919792 0x266e02d8bc2888b 0x37a4a0c05b1281 0x24c406f48d191a2))) (q (q (w 0x25ce02d89729263 0x28b2219c05b0865 0x23ac06f49ad80b6 0x26d662580de91d7) (w 0x37a4dfcc4901bd 0x206c06f49c997ce 0x27f629f8b889037 0x1a02440c88101bd)) (q (w 0x23a406f468180b6 0x282664380de91d3 0x266250bcae301bd 0x239406f499980b6) (w 0x286e55b80de91cb 0x37a510ca4501bd 0x16c2044a2d999a 0x28d602d8cd88813)))))) (q (q (q (q (q (w 0x17aa522cbb101bd 0x16c09d45eb80b6 0x18ae02d862a8277 0x2362162c05b0589) (w 0x16c4d548d980b6 0x292e02d8a829357 0x345a52bc05b1575 0x16c55f4a5d80b6)) (q (w 0x298e02d8d4694c3 0x2c3a457c05b115d 0x14fc2bb4a6f80b6 0x282e50580de8aef) (w 0x37a53cc53f1af5 0x14fc6b44a7f9b06 0x218602d88609507 0x37a4d7c05b135d))) (q (q (w 0x16c0274a959af2 0x2a8e59980de809f 0x2892553cd9701bd 0x14fc36c4a2580b6) (w 0x231e29f88c68db3 0xd42555cda501bd 0x14fc6db43518a7e 0xce02d80329567)) (q (w 0xd4a55acbd101bd 0x16c242435380b6 0x234e02d88d2890b 0x37a418c83101bd) (w 0x34e406f4a019402 0x206640c80de956f 0x37a2d8c5b101bd 0x343c06f4887910e)))) (q (q (q (w 0x183e02d860e9577 0x31da09fc05b027d 0x16c4814abd80b6 0x2afe02d8cec9207) (w 0x37a13bc05b04ed 0x23dc06f4a339466 0x2b8e6b780de91ef 0x1b6a579cb3d01bd)) (q (w 0x16c35246db80b6 0x22ae02d88aa8d4b 0x203a35dc05b0d75 0x16c46e480f80b6) (w 0x1cd602d873491bb 0xf62587c05b1a31 0x16c29b43d980b6 0xba617480de8a6f))) (q (q (w 0x1992213c05b084d 0x15ac06f46658a7e 0x263629f898c8ad7 0x2dd2486c05b1219) (w 0x14fc6dc4b238a7e 0x130626080de9667 0x272a1f4c05b07d1 0x16c2d749cb8a7e)) (q (w 0x25b629f896c8b5f 0x37a59dc05b16f1 0x304406f420d841a 0x2d1e5cb80de967b) (w 0x37a290c52101bd 0x16c4cb456f8ade 0x2d2e02d8c2a932f 0x20aa3c0c05b0f01))))) (q (q (q (q (w 0x16c694482b80b6 0x2d6602d8b6096a7 0x2ae22b2c05b0ac9 0x16c5ab4ab980b6) (w 0x27664ec80de96af 0x37a4adc05b12b5 0x16c0874b6199ae 0x2dc602d8ca4821f)) (q (w 0x2fe22ddc5bb01bd 0x2f3406f4b7580b6 0x9fe02d827e96ef 0x45a54bc05b152d) (w 0x16c64d411780b6 0x19fe02d867e96f3 0x1ea25c4c05b1959 0x334c06f47a980b6))) (q (q (w 0x2e565cf80de9717 0x37a13ec27d01bd 0x27dc06f42998532 0x21d602d887493ef) (w 0x37a32ac05b0ca9 0x16c0944b979826 0x187630e80de8253 0x3192047c05b011d)) (q (w 0x16c1b7453f8a7e 0x11f602d847c86df 0xe221f5c05b07d5 0x127406f438980b6) (w 0x16b602d85ac893b 0x8ca055c0ab01bd 0x16c1ff40df80b6 0x16e02d84728467)))) (q (q (q (w 0x26c21ffc22b0435 0x170417982d303ea 0x18fc15582a90516 0x21ec3dd42d38ba2) (w 0x53e0a787f888e7 0xb8243dc499187d 0xab438d4b9f855a 0x2ec65d688989757)) (q (w 0x168c2d085230ae9 0x1b7c24c8ca68aeb 0x1ee421987b69787 0x1d84482858e9793) (w 0x9d41f44bcb8ebe 0x2d142e8824b17ae 0x2f462688c2e979b 0x1e5a0cec19d0579))) (q (q (w 0xaf63dc87b71a86 0x10125f1c16f0141 0x9443204be78d96 0x2d4a5fcc2ad17eb) (w 0x2c343cf4c0384a2 0x110c3cf81650886 0x2c320b2c7370e32 0x19da5d7c737175e)) (q (w 0x22c0b18c11975a 0x1cdc2168baf0f3e 0x30420b2c1650f56 0x55422187ab085a) (w 0x1d440b288170df2 0x247c63541558e32 0x29760b58a5d03b2 0x1be446683350e32))))))) (q (q (q (q (q (w 0x10f44f1879b17e6 0x4060aa81650202 0x2f7405182850b4d 0xeac1d4810105de) (w 0x5d4466843d066a 0x2972080c15502ca 0x404092830b05de 0x278c1d586f90f36)) (q (w 0x233421e833517e6 0x1c640b2815502ea 0x10f45b383de8203 0xe945088335168e) (w 0x5565008a0907f2 0x59638c81630e6d 0x5bc3cf81010c19 0x1be20b2c1650e32))) (q (q (w 0x155a0b2c1651752 0x1844004285848a 0x282607188ce919b 0xe8a52ec0bd1ad5) (w 0x1be40b28ba9975a 0x2ebe09c8443102e 0x1acc15389d50a69 0x8dc3868bb11132)) (q (w 0x5943d3860d0df2 0x197404649d58202 0xf2c3cd89610b9e 0x2ebc37c875102ca) (w 0x2364ea88170202 0x13ca4eacd3505a9 0xbbc5874baf840e 0xa1c4f286670906)))) (q (q (q (w 0x18fc29288510b46 0x15125eec20d168a 0x281c61782e10512 0x248c34787b70f72) (w 0x38c2344c118dce 0x11a61288a6f0a8e 0xe9423484831821 0x1b9c491855d0cce)) (q (w 0x27942758a8d099e 0x344410184a312c6 0x1a3429285a305de 0x14f4507857117ba) (w 0x11a629285a3040e 0x52c0b484750f65 0x5a639c888b05c2 0x13ae2348baf1801))) (q (q (w 0x34d4157823b062d 0x174416a86210c7e 0xbfc1778b4504a2 0x5a45ee84691802) (w 0xc1417f82ef050e 0x10820b4c4691802 0x12fc4b78335081a 0x14f40b485090a7e)) (q (w 0x81c10184eb155e 0x2f7423489891802 0x21444f241698a4a 0x262a25fc52508d3) (w 0x30040a58ae7060a 0x2abe0b7833889d7 0x202a5d7c19b15fd 0x23625eec7bf17da))))) (q (q (q (q (w 0x217436f4c1180c6 0x309617a82e09827 0x1012615c73b0f5e 0x1724365869b0c32) (w 0x186615482ab0be2 0x1db430c89ef05c1 0x14940f9852b0f6a 0x1b9c491868f09d6)) (q (w 0x30e61128cf88d97 0x22640d68a71035a 0x1b9c34781f30a56 0x18641448a709877) (w 0x15140c382491876 0x1b2c17f859f0aba 0x13ac29281f30a56 0xbfe37389230d1e))) (q (q (w 0x149417f8b17140d 0xbfe25187730af2 0x2c5c44582ef05c1 0x1c9a365c5251802) (w 0x1a343db4a71855a 0x13ac14386cb05fe 0x1a3617a8a6e85ff 0x1862365cd7d0e86)) (q (w 0x7643f1896312be 0xb5415780ed030a 0x14ac17a873512a2 0x94425184eb03e6) (w 0x1a3c5a285d10c7e 0xbfc36586e71246 0x1d12076c1691a42 0x258c15786190932)))) (q (w 0x3004177820305c2 0x1b2c07687330e82 0xbfc373868f1246 0x13ac0f9852b0946) (w 0x76c1691a42 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459644815663473045341129138190),(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,981883686357368922),(9,657604719695413264),(23,14497235079),(25,9150620989089882620001),(26,53198934889708114599313542),(37,120410080534685),(38,14698012811),(39,9150666050926625734753),(44,6494033124651959435403),(45,554659403109128003499833114638),(46,72544183266517527542603921),(66,136903090692231),(69,1843224),(70,123707273224246),(71,8275470735616624961629514683850769),(72,5903665253400882323599),(80,123151409487896),(81,7822266262949580742796),(85,132506252410994),(89,136905372663886),(92,13356510121307381817403),(93,8006607591352036368523),(107,347),(111,265735470309449754),(117,10470162465),(118,1085493965644259383),(124,27506087995559712257204238),(125,122407096840672632358789126),(128,123709622239286),(135,2751725593),(139,70730425516595134570651674),(142,2914918847612801204238),(148,3568255355678995814374085643310471410817900550),(152,1288047087694594070),(153,1288047087694594062),(154,1288047087694561294),(155,17044175241230),(156,123709554942109),(157,9150404802557564420126),(158,136351656149024),(159,4564002723181297032928555589623839),(160,123155973406774),(161,508936997013020697),(166,86871888756769),(167,9150593986731289845789),(169,544988887332937757),(170,14698528882),(172,1080925489729904671),(176,981871590654828571),(178,12214255649),(179,1058472919313989746),(180,132505849405495),(182,614090803521236674389535227934),(187,123709554942097),(192,80273610948643),(196,1630431714076123171),(197,91819019944070),(198,94018043199622),(199,98416089710726),(200,124804368777350),(202,14905419600110310195234),(203,92918531571846),(204,1008926173902356513),(206,1121528264047124661),(208,194620672491619),(212,13208413748962376736809),(216,10847144912192706764806),(217,1044962120432017577),(219,100066833784966),(226,127007485771918),(230,8080619703639388446734),(232,1121523865061081225),(233,508963939007791136),(244,10994736881380184383498),(245,129207784399021),(246,1058472916629209118),(247,102266125508746),(248,128655344107691),(252,1080992567725285580),(258,1058470170803470504),(260,7822230232504166776989),(261,1450157),(262,16711524466),(280,10604478497),(281,8080196385067437056042),(284,1288047087694594065),(285,777520040665260331767880409137),(286,101716705247376),(288,16107577488),(289,128649974784033),(294,117269494288334069109948482),(295,1040455772629549190),(299,11289668611578937106450),(300,11289920813158069854226),(301,282270278373146871828672757766),(302,118760544854183),(303,8560262128886417915934),(304,100617327632498),(305,1121525514999611506),(306,837769598330101875),(307,819754100241612915),(308,837768498751094899),(315,91282533493061179851276302),(318,16711876722),(319,66526963245073),(320,12765556771658043711519),(321,131952066560058),(322,134154512384051),(331,136904634540239),(332,1121515068766765170),(333,1121523866068074712),(335,9187577545775973195927),(336,64078972113837596066586763),(337,53330005327897),(350,886435798775119776134854410298),(351,1121528812863611038),(352,9187577553474769535182),(353,16644513974),(354,175925618802705),(355,9150409317159892467862),(359,16711647346),(361,71952335094390630085134960507564015639),(368,4026990624),(369,132506252435667),(370,129754922901659),(372,1103502317779837042),(379,11585073224685896048666),(395,175925887434800),(396,175925887434784),(397,120407060537458),(398,175925618933792),(406,14499591248083033849922),(412,15032655896),(414,1468216364308684806),(415,1468229558448218118),(417,1121523315976560841),(422,15033884705),(424,69521278336081311319507059),(425,270246216292581401),(431,1049465171511754958),(434,15772434605),(435,62128917250080),(436,15637487750),(439,409868250168680467),(440,62129386749984),(442,2028466290842674116885172300431366),(444,2211005499581924213504224828604426),(445,12175328513094859710474),(446,12175328519691929477130),(452,842259999857770552),(465,3758358545),(467,9664077848),(471,183623744045126),(472,183623744045070),(473,183623744012302),(474,124259512238194),(476,3758301201),(477,71032730763035317487394954),(479,53332488683552),(484,1058470170803519626),(491,7584153648),(492,544997683291881504),(496,96722330548270654896406560),(498,131956429463696),(500,63779392602162),(501,19109863487005265641663498873737625634),(502,1121528813870317737),(503,128657893703713),(505,14295916658),(507,120410819158130),(508,14698569842),(510,14161174642),(511,166033839407118),(512,981901281160478835),(514,112443752355270242096021554),(516,113652751966364216383176756),(526,1058470171944542378),(529,118757322809415),(531,486447589735653418),(537,517972787932479526),(541,297135835857880420980431011864),(544,9150512881256066441231),(546,1121516167875862643),(547,16175161405),(548,136904298930380),(549,1117015867118993558),(555,1589821252104241226),(556,1035928528602734689),(557,1062978719844090062),(558,1558295504352788506),(561,1008919579853389968),(564,132506990682226),(565,120410617364555),(569,1080966175620202557),(570,132506252435616),(571,123314123386407213708361757),(572,128656686538890),(574,6510305309),(575,12987052816778052313120),(576,53330340937759),(577,15033565217),(578,56628540162062),(579,15032655903),(581,123698749366295),(582,1585320401323098144),(583,193520556802080),(584,193520556769312),(589,194621209395299),(590,1085493969134747762),(591,129208120270962),(592,15705358563),(593,15436898419),(594,15705333875),(602,203417369329699),(607,132506252058738),(608,8634062612682207576178),(611,66196436612234760943820814),(612,9187523510829668040902),(620,136355549880488),(621,13282160193960348811304),(622,13282196222757367775272),(623,13282196226605859799080),(629,16174653473),(630,16107610289),(631,9187559539075454533801),(632,1121528812863414350),(633,1117025214175510701),(634,1396182411850997810),(649,32947139713123221101887532),(650,1117021914432864371),(652,1085496717980844237),(656,132506923573362),(660,1121523865061081256),(662,12322843926036406820878),(663,202317723697256),(664,1657386792527921200),(665,202317723697200),(666,202317723664432),(667,58830449360938),(668,1414190210337841178),(669,11437233557518913028111),(671,1117025214511390835),(672,109412029908191688335450154),(677,134705409843314),(678,134705409581170),(679,104576031409769848825667615),(680,136904298848289),(681,134155586912370),(682,134155586650226),(683,134154512908402),(684,29922832695026112912244742),(685,124258908258418),(689,33853944681719847509622818),(690,409860003831472142),(691,16712114290),(692,136905641074802),(693,9187564043223428407410),(694,16443416690),(695,12147990642),(698,132504574460085),(699,1117027409843110003),(703,13651563455843972562967),(704,132502762274846),(705,1693419988130267192),(706,1693419988130136120),(707,1693419987324829752),(708,594278926303651131075139551264),(709,1504322677366808590),(710,131952066560054),(711,1630362445917470779),(713,1121523864255914168),(715,136905573867704),(724,573055446647536724749984978595671617896482),(725,594280738954618910552342609952),(726,58829979639878),(727,270233571908861969),(728,127243907139973097386860582),(729,129207717552345),(730,8855369479127860477984),(731,136903291977842),(732,14351864145614343323654),(733,1058472919515086962),(734,14499438098204019736582),(735,14647012050793696149510),(736,14315123789751604543522),(737,2312442301262406305528384630046738),(738,14942159955973048975366),(739,15089733908562725388294),(740,15089887040847405711394),(741,3449143),(742,66526963302425),(743,3514655),(744,3547451),(745,8265127720761850642528),(746,3186959),(747,1441214006856777753),(748,113263322300587),(749,3186967),(751,3449113),(752,3383583),(753,115462613950599),(756,1080992019109970070),(757,355801964828901393),(758,91282533294887394091450382),(759,14647165183078376472610),(760,14794739135668052885538),(761,3187043),(762,3187015),(763,120410416038027),(764,50180425894264476946820392258879422498),(766,11031603344631304355874),(767,1035941174060408946),(769,14905446625006609326090),(770,10604380193),(771,931042139757982528365619109949),(772,255045873673483131460744527882),(773,9663946783),(774,123709554925713),(775,508963935719047182),(776,2312459644815663563120083932020767),(779,33853797224871843798065186),(780,4126125166018348756271647798104106132606124066),(781,120410617798795),(782,128657961640050),(783,1116992771199328279),(784,3547447),(785,3383611),(786,8855148803290304872478),(787,1040450824424702118),(788,238047488983054),(789,15790683175510759129103),(790,708169410360627974136431861792),(791,247606446115881701997610811420),(792,3350845),(793,80273610948675),(795,127007821758663),(799,3547457),(800,30790016974870),(801,15503794342),(802,3318091),(803,3318099),(804,14942313105852063088706),(805,15052993570294320398402),(806,2028436574840827119644608366379039),(809,3187019),(810,130869909619354619324129297),(811,80273610948709),(812,3383631),(813,3481935),(814,3514703),(817,711649014735487006),(818,132506386399347),(819,16174973073),(820,856725235101792191927217176635),(821,1292583126337929242),(822,1747458235386396716),(823,3514715),(824,247616118703174372530829410332),(825,1035908187906162790),(827,66526359519264),(829,1115127104275570395223909618900013957127421958),(831,4169432588352093552672),(832,32989308665882),(834,1080944184179867760),(835,549957784193497929607120731413282958934050),(837,14698143891),(838,517946396431851546),(839,3449191),(840,8855274911783164182576),(842,127008761307302),(846,129207314800794),(847,3416427),(848,15839142061),(849,3481963),(850,303),(854,1085496717980704954),(856,702641815480746012),(858,8892389117548709028058),(859,43432857034778),(860,66528037625904),(861,1193225992035504769351963476334033625973735442),(862,3579064710502537543712),(864,5387097863744826122273),(865,931005871429744064899861381174),(866,4026925088),(867,32438814507037),(868,8080619762471717273746),(872,1053922586415644778),(874,4464621029226963009561),(875,1062974317032202355),(876,119856365101171),(877,1441184320109928477),(878,131948911796255),(879,424),(880,9150666053128802877545),(881,1035947773277192231),(882,886437612163849164542370693178),(883,420),(884,1896045683048497174),(885,4243016879569526505487),(886,98968060395688),(887,8486430115494854189071),(891,1035943376841785487),(902,413),(906,1080977169931173903),(907,80273610948632),(918,1062978720179241074),(922,1441184320109936669),(932,132506923524303),(935,16376537293),(946,321),(949,819735405792378934),(951,837749804301860922),(953,132506923581613),(955,927821796849270862),(957,981864992377716826),(959,8264857500385557954656),(960,508966135547691040),(962,1441218404903288849),(964,120410281820299),(966,98416425255046),(967,136129065463146919049809389030130734678022),(968,124259109585010),(970,23879015370781403396653070),(980,123314123386406113793802265),(990,124807254859944),(998,2176968032515577339926),(1006,7505387888133931411227947395670043),(1013,1058470171944542347),(1019,1116979575516766238),(1024,17594266599438),(1028,2066251526631850164238),(1031,3357573164031870754841),(1033,16712040562),(1035,15100780689),(1036,8523382169133691535474),(1037,124259109650546),(1038,1639370194860736556),(1039,1504255607157899334),(1040,196819561537603),(1041,196819561537571),(1042,1058466323519627468),(1043,1067469673812541582),(1044,11437526324480443850790),(1045,202317723697169),(1046,123155906789409),(1047,2629919),(1048,8338901214297434013810),(1049,9150621011627119288416),(1050,1117019166458298457),(1051,1035930179346415677),(1052,1117024664016519257),(1053,10551947470165694996502),(1054,708176663915671796788658708502),(1055,770202407363797126),(1056,3579064684661128249366),(1057,3449209),(1058,3088705),(1059,416),(1060,8264979067335235330075),(1061,1058473471284658290),(1062,3383599),(1063,193520556769311),(1064,15839436914),(1065,15033679905),(1066,3088695),(1067,66528238829624),(1068,131957100552306),(1069,136355281272947),(1070,3481959),(1071,75263602214811197378969750),(1072,66527433523256),(1073,129207314825423),(1074,74962256311735308865028210),(1075,14564360395),(1076,132506923376816),(1077,14228775057),(1078,3547423),(1079,981903480251269235),(1080,1360143716006101034),(1081,2454441465010640245104871706296354),(1082,8670987639217533091854),(1083,175929444204576),(1084,2482463),(1085,109412029908202684592807978),(1086,10551947470165694996494),(1087,977397681265098894),(1088,8338874179505261527154),(1089,134152902312092),(1090,1360145915297792014),(1091,118757927313522),(1092,123155906691105),(1093,1116994974383554617),(1094,15200662114420499284000),(1095,1396182408629731366),(1096,1646742),(1097,1085493968262193286),(1098,1771076599854733148174),(1099,10551974489564368805902),(1100,3758489632),(1101,8855419042361449373723),(1102,2629947),(1103,127008760782983),(1104,123709756276890),(1105,9187564043225643262066),(1106,15168348274),(1107,3514721),(1108,508960090112852000),(1109,517946396431958042),(1110,1072128615400135864543575457806),(1111,436899193714614286),(1112,3416379),(1113,1121528814138654798),(1114,3221569574),(1115,1008886590141939808),(1116,132506923581626),(1117,75264487762128769931346074),(1118,720662262378037309),(1119,3481903),(1120,508937546768842766),(1121,1396172513092231218),(1122,1396217593001721878),(1123,981898528287678579),(1124,3383607),(1125,32438948806682),(1126,78617229123606),(1127,17594266632214),(1128,8338914711901907861618),(1129,1441288232414609440),(1130,2547999),(1131,2028404386284037923462673126735878),(1132,56628540211214),(1133,3547439),(1134,247724369865023502),(1135,1117015865104793657),(1136,14315123807345938333762),(1137,1062978720179503218),(1138,136903694680178),(1139,120411020255379),(1140,14698102898),(1141,136904365719666),(1142,1040451375187173491),(1143,1085494518957400233),(1144,3416411),(1145,1085496718316085297),(1146,1504245711217672223),(1147,136904768684146),(1148,2914918868503589281814),(1149,1771058585456223633425),(1150,1396146123604959254),(1151,136903896277106),(1152,129207314407563),(1153,1072086299601816092997629239310),(1154,8633787858466026315806),(1155,1121528809910419486),(1156,8634112177563386011744),(1157,113254932619319),(1158,13577884589029197217822),(1159,136904298438801),(1160,1121523315439640691),(1161,72543814295617704243101838),(1162,3481969),(1163,127008090169494),(1164,134156526633164),(1165,15772237997),(1166,1878064273109434418),(1167,15772262570),(1168,1035951071812124711),(1169,3449203),(1170,86447346507248549999083611),(1171,8634058125027579117706),(1172,120410684883144),(1173,5050894460773731803735194545209366),(1174,544997684231733304),(1175,1035927979517337616),(1176,986400482003206258),(1177,972892980448223390),(1178,916146359274931756155043266610),(1179,264949393987766173110248816646),(1180,1612345298024710199),(1181,3416435),(1182,1360145915297710094),(1183,1117021357562339383),(1184,270242368740130830),(1185,16643465271),(1186,123157785034785),(1187,1121528813870399654),(1188,136904298848416),(1189,120410617634975),(1190,819742001720664094),(1191,132505379922124),(1192,11585073225236054728730),(1193,129207784136843),(1194,1058466322848465038),(1195,86447051359343367693131808),(1196,129207784038539),(1197,96723216208173269390852128),(1198,1657391190909968401),(1200,428),(1201,132506923581610),(1202,4169211879530732658710),(1203,1040455772025569414),(1204,1933429),(1205,1998909),(1206,1103501769634365555),(1207,16376537323),(1208,1085487370855989264),(1209,1441184319573041169),(1210,13651108582383788974135),(1211,123157516910649),(1212,111830102944390724457275474),(1213,86446239720617418101612558),(1214,113812742258830),(1215,1666395091361349714),(1216,1540213),(1217,131955220398129),(1218,1040450275071049862),(1219,1933493),(1220,136355616759923),(1221,15033663521),(1222,9187460449436949430387),(1223,136905574064312),(1224,124259378307186),(1225,1540205),(1226,892989),(1227,131951059501088),(1228,58827899101234),(1229,1441184319908610073),(1230,129207784546474),(1231,113260302041103),(1232,1058466323049865370),(1233,15101272271),(1234,16711852220),(1235,16107307057),(1236,819734299099193360),(1237,43432857034774),(1238,63779392733266),(1239,62266542610603327629811734),(1240,175925887369248),(1241,1080925486911315991),(1242,120411019862130),(1243,127007486197902),(1244,119853277724705),(1245,118761349931155),(1246,14094508182),(1247,134155586986098),(1248,15101272268),(1249,115462613680263),(1250,14228750535),(1251,118761484542102),(1252,136905036890226),(1253,8523328098445674242163),(1254,1080964524003958881),(1255,1482931),(1256,4746638510286148668743989795700750),(1257,113813212414094),(1258,777501306705948881646967545906),(1259,136903694032953),(1260,1053956124540297330),(1261,9187577558973267247304),(1262,1121515066820534441),(1263,14698586266),(1264,1013427028307992727),(1265,15101231311),(1266,16175079636),(1267,1035914779405115415),(1268,1080990366620844071),(1269,66524144861216),(1270,1103513865739141293),(1271,1933373),(1272,8855274911783164182555),(1273,1896078671618916402),(1274,1117015863494377505),(1275,120411019985010),(1276,16175161532),(1277,1657386792527921249),(1278,74962256307208068395270259),(1279,819734300642762767),(1280,14698496114),(1281,6973675491067398676618),(1282,124807925784691),(1283,8634112156672665083962),(1284,85214298890262),(1285,1099007517198532722),(1286,136904298872982),(1287,1999021),(1288,1053962723422486732),(1289,1080992565912018987),(1290,8855450584058294812829),(1291,124257364779122),(1292,7018293135022669957784852675117087),(1293,124257096343666),(1294,7785453852792479875210),(1295,127007687565462),(1296,1121520564311597170),(1297,129207784562893),(1298,409860003831472150),(1299,118761350160563),(1300,1504253408134668358),(1301,16175079629),(1302,1121525515335155826),(1303,53332488683545),(1304,932356186828890247),(1305,136904365981810),(1306,202317723312173),(1307,1035946675645563080),(1308,10551785325185745502233),(1309,9187577558973267321032),(1310,7583760416),(1311,13208413754460270772294),(1312,1121523315976634537),(1313,1121523315976364201),(1314,1058472919582457970),(1315,1040455772629557383),(1316,175929444237344),(1317,53332421484576),(1318,129758143275051),(1319,129207314825421),(1320,11585037213481465954335),(1321,9150593983438795636934),(1322,716158662347989131),(1323,32989308600346),(1324,127008090243279),(1325,1585329197751664672),(1326,127008090218519),(1327,128657559011467),(1328,30788406132753),(1329,931005871798895159290219675704),(1330,100953939941889617061920782),(1331,810742502202261534),(1332,11437499272096421175334),(1333,120410617774219),(1334,1116992773749678110),(1336,126450682765367),(1337,127007687368839),(1338,66526963761184),(1339,66526963793952),(1340,9150670538033914617971),(1341,1666466560019808338),(1342,15200626076826045120544),(1343,71032878418063696915398770),(1344,86446239810705903323439126),(1345,9039945047492867514483),(1346,851268850863530128),(1347,1121530462130856087),(1348,1121528264315732168),(1349,14698496027),(1350,136905037021384),(1351,14698561611),(1352,1085496712611577990),(1353,16175161525),(1354,120407194689650),(1355,1008885487811100704),(1356,901329760518984575619112189995),(1357,1058472920723611787),(1358,1666456664415027250),(1359,136354476007629),(1360,1639371844329496620),(1361,1017933924591100018),(1362,1441218407722090521),(1363,14295646322),(1364,132506655146185),(1365,123708950888562),(1366,136904701657289),(1367,15033180193),(1368,127008761110663),(1369,15101272179),(1370,124255217016946),(1371,1121525511442636914),(1372,554653358480336185025299095566),(1373,9187537010630480781426),(1374,1585320401255899168),(1375,8782530966338483356790588807725070),(1376,129207314391179),(1377,1378133375638200343),(1378,127558852591715),(1379,111838108835827811588194388),(1380,8634112154473641828406),(1381,166033839439910),(1382,1630361895557636173),(1383,13318999609771288756258),(1384,8707921659766699933834),(1385,53330273763357),(1386,16174915772),(1387,129207784661131),(1388,127008761258150),(1389,127008089751687),(1390,66528037232672),(1391,126458334429390),(1392,1720521),(1393,1121520564378460274),(1394,9150666051479267434631),(1395,16175079584),(1396,6510280736),(1397,2271899778879121177442568313651206),(1398,1666466566462398514),(1399,14698102859),(1400,1639370192847331371),(1401,1121528812595118194),(1402,7583793184),(1403,101711335620639),(1404,127008089825415),(1405,118760544657543),(1406,13651113095329265180691),(1407,9187564043226314096808),(1408,136904701452438),(1409,1058466323184050376),(1410,1085496717980852429),(1411,16711885004),(1412,6863017555619065610390),(1413,127008090022023),(1414,14563418144),(1415,11807033199946923212832),(1416,1121528813870399704),(1417,136904768413877),(1418,129207784661197),(1419,15839223981),(1420,16711639221),(1421,708172432675303145588157923360),(1422,129207314784443),(1423,86446239720610821031845910),(1424,1040455772965298358),(1425,981904029939548275),(1426,15772000413),(1427,1121523315305275561),(1428,128657491869899),(1429,981884780364947479),(1430,136903694917801),(1431,16376488141),(1432,136904970150105),(1433,15100805235),(1434,16376103021),(1435,136351924568121),(1436,130306826453197),(1437,3579064684661128249358),(1438,1121515066552057970),(1439,8043708259925788049435),(1440,819742003734659211),(1441,127558852821199),(1442,432),(1443,129207314874482),(1444,1058470171474780360),(1445,50031738830877),(1446,1121528264047395029),(1447,9187559539076260004040),(1448,1058459725174284427),(1449,58827831918618),(1450,1504261105521385486),(1451,67707889516604968001077280),(1452,931005871429635980159749652510),(1453,851282596570955932),(1454,123159194632241),(1455,1117024661197946937),(1456,14295728242),(1457,16174973135),(1458,1288072926284996630),(1459,132506923507916),(1460,1085496717980942542),(1461,1338782651207984607975840436797446),(1462,594273484366512354084528578586),(1463,1121528813870399695),(1464,3689646071011162185745),(1465,1044962120432017543),(1466,58827899101210),(1467,1058472920589369458),(1468,131951059468320),(1469,1116978476005138460),(1470,1008919576832638991),(1471,1117012560865607769),(1472,1080977170870697999),(1473,119856431841329),(1474,1121530463137489065),(1475,123616354679158742481960994),(1476,66528037576736),(1477,571996609321662447126827810930),(1478,5903674262249538740366),(1479,136903694672053),(1480,16711647413),(1481,124801482539046),(1482,8523368653386201284722),(1483,1008926726879838322),(1484,9187518994034289942662),(1485,1950089428668301334),(1486,132506923630768),(1487,32989040082969),(1488,116009685147786),(1489,118761148833927),(1490,2150183023526277184971203076702218),(1491,1116992769656299574),(1492,136351655919633),(1493,102258474164279),(1494,16644489273),(1495,9187564043226314096813),(1496,136351656050720),(1497,136350045511710),(1498,123314123386405014953541657),(1499,113809520967815),(1500,8043600130098720235574),(1501,100615447625752),(1502,123615100291544634567647238),(1503,1747451634491203618),(1504,122407096840658888262115343),(1505,517973337956999210),(1506,1819509228529131554),(1507,819754099772031030),(1508,70730646787462470421659686),(1509,896339319089276680710371368990),(1510,517972786523103285),(1511,132505379864764),(1512,108203325485551235583762470),(1513,14698496147),(1514,16376045725),(1515,1414189110893436978),(1516,71032730812578762820239498),(1517,28723388447),(1518,747790745615525802462866235440),(1519,10551947455322220896270),(1520,1035952723563528399),(1521,123151812616225),(1522,8043618172539943247899),(1523,120906233092572646318964786),(1524,14698586314),(1525,120410215104712),(1526,11142315362309506523184),(1527,927827290380279867),(1528,1121523865061097589),(1529,15101231249),(1530,517946396499173398),(1531,123159598186640),(1532,517946396431818774),(1533,1657391190910009447),(1534,12064621012759039246370),(1535,1121528814205984944),(1536,16174776493),(1537,517972784979566618),(1538,9150620967646654177296),(1539,1103514414354129094),(1540,16711876789),(1541,16712040629),(1542,120410617634973),(1543,8043618185727237677083),(1544,463901001410404369),(1545,359),(1546,1062978719843827884),(1547,15839109291),(1548,12281397278),(1549,15975961310915394265102),(1550,15772262588),(1551,129758144315435),(1552,927841589400092687),(1553,1777852),(1554,32439351377949),(1555,12987016787981905813536),(1556,1504255607157899278),(1557,7600896313666168094752),(1558,113811735560327),(1559,13208386729564038815782),(1560,119860593516682),(1561,614090803558139162038822322310),(1562,297137347494716231541116469282),(1563,960732748074450556284108587042),(1564,487304290122605574901487157185215698616354),(1566,1116991675178483832),(1567,13355924648408021327914),(1568,5756041752418271895585),(1569,124806650757288),(1570,98967590600871),(1571,1612345298024603689),(1574,1012654900665982928595003260938),(1575,120410080764061),(1576,16711753912),(1577,1080950781651591198),(1578,11437499272096421175318),(1579,1121521114201645228),(1580,87421308977176),(1581,98967590600728),(1582,98967590625448),(1583,927840490828922958),(1584,1035941176207327271),(1585,1121528813870227632),(1587,8265123242997524987979),(1588,65889888668765151050661916),(1589,1053944579600334891),(1590,14497234967),(1591,335),(1592,1008905284121591904),(1593,183623744012319),(1596,1035883993079472151),(1597,1035858153482477591),(1598,27505239328229385457360910),(1599,1035926881885814886),(1600,287),(1601,9187564045975429071030),(1602,1117019163639873575),(1604,411077715929231053555777610326019267510278),(1605,10551803340134145040398),(1607,1771076599854733115406),(1608,15101190193),(1611,1080950781652107279),(1612,131953811923116),(1614,126454441230369),(1615,136350046027809),(1616,1360118426768850985),(1617,91284894117785883143143462),(1620,129207314800787),(1621,117570471193471488694116358),(1623,129206509478058),(1624,117570471175457090184601610),(1625,716158662482206859),(1626,15101034656),(1627,136905372737696),(1629,13872496542763753201720),(1630,24696987756),(1631,891425031574052344718489354278),(1632,767614100285683726121861111835),(1633,10551893424771143295001),(1634,1040451924338589843),(1635,132507057684680),(1636,136905641304271),(1637,503637843795665278203456558679590902759458),(1639,136905305702613),(1640,14942159955973921456143),(1642,950361788171845811),(1645,15101263905),(1646,9187564043223227007144),(1647,1121528813870317781),(1648,1058470171944542394),(1649,1040448076048302222),(1651,6510313504),(1652,136901546549337),(1653,50180425894265383714990096123265630242),(1655,136905372827793),(1656,492747478663925329136632426847865212829730),(1657,1121524415823708348),(1658,1010270902122921203043815292947),(1661,10551947481162623221791),(1662,247607957051781775102520213519),(1666,1360130521396756497),(1667,1116992773615460380),(1669,247606446115877198397983440924),(1672,1121528813870096557),(1674,1117023007769755754),(1677,1085496718316085393),(1678,8855419025868774957083),(1680,16174653597),(1683,11142108172536653242382),(1685,1121528813870317752),(1687,132506923507919),(1689,3948013091777675517969),(1690,1117021362931564587),(1691,14462490561363849658374),(1693,12684501024),(1694,1117005969499996217),(1697,13208386729564038815799),(1698,1085462078800461854),(1700,1080992565912535083),(1701,927843788423381007),(1702,8670956114573656211590),(1703,9150638968851158327395),(1704,131948912320545),(1707,1117005963795832910),(1708,113254932422687),(1711,1040455772897853591),(1712,136905574195417),(1713,124806851911818),(1714,708174246064032542235635736590),(1715,1117024664487215311),(1717,127008090218646),(1722,8670987639219748421766),(1723,896339318646771018263444283420),(1727,1080950782457413665),(1728,1837511533753065478),(1730,11584825526706189361181),(1731,15101165728),(1732,15100805265),(1733,16376537261),(1738,131953677172766),(1743,5829828728713110102049),(1744,131948911992887),(1751,8855274888140710928435),(1752,1044962121640100023),(1753,1085494518286459063),(1757,127008090169527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2537134 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b14683821f17fd 0x237c1f042ff85c2 0x257e4b485448d97 0x29be3738923092e) (w 0x258c69a82af05c1 0x344410182d514de 0xb241288c0105de 0x174407684eb0a4a)) (q (w 0x344433242d5968a 0x25a42c14a6f975e 0x222c18c86391086 0x25a629e84cf0f7e) (w 0x21162c188450631 0xbbc10382d512d1 0x3b45378c01162e 0x3b62758525050e))) (q (q (w 0xbfa16ac2af1089 0xa1c67382d5029e 0x133c69084eb02d2 0x53e29284f30a7a) (w 0x133c0a782d50ff1 0x83427585250a7a 0x53e29286a101da 0x12fc0a7855d1b15)) (q (w 0x3b629289ef01da 0x3a60a880e90d6d 0x1e5c3ce85650ea1 0x5a61ae8626829f) (w 0x2d1217fc6eb026d 0xc340b2435d8c42 0x13ae068877e897f 0x86a11dc3130475)))) (q (q (q (w 0x32c42e081a5044e 0x245429841a5825a 0x89e524822b0c76 0x13ce4688ab511d1) (w 0x270459c82e508c9 0x26fa172c3b507f2 0xba627983b505d2 0x128453f86bd0f3d)) (q (w 0xcdc1a3834f0f36 0xfe40b2842b1386 0x10b4500836b05d2 0x233c3a842e9936a) (w 0xba405e816501aa 0xba61fc846501c6 0x27dc2ab841110cd 0xba43b580a9015e))) (q (q (w 0xfe4500846500a2 0xa162ae828485d3 0x204a313caa90669 0x59457446a18a2e) (w 0x406080879f085a 0x7fc0e182730c5d 0x32f443b8a4903a6 0x19f448a86830c7e)) (q (w 0x9e413246bd94b6 0x1bae49186e684cb 0xe8a3bfc2f31995 0x1c8c3cf8703055a) (w 0xfb429448458906 0x2346157831890cf 0x25a6085810d0edd 0x304206cc0d9118d))))) (q (q (q (q (w 0x2e1c45648c7845a 0x16d408782b3011e 0xfc45b183b9168a 0x1d343aa875d00c2) (w 0x23e37981710452 0x1bcc1dc82a71319 0x106c5dd808f04fa 0x11643b38663017a)) (q (w 0x1652047c027015a 0x1d9c54d829d1506 0x198c3798bbb04fe 0x2b404780270836) (w 0x1d8c267860e8b6b 0x1a545b78b430346 0x22b42da84a4915b 0x23c5dd827f0ece))) (q (q (w 0x23e03086f30452 0x1d9c047829d11c9 0x1bcc20d8bbb04fe 0xa9c4c78bb2811f) (w 0x9fc51e876284ff 0x10341e583cd0c0a 0xa7c4e5427f93c6 0xa7e03d829d93b6)) (q (w 0xa722dac5cd0ecd 0x2eec2da829f011e 0xfcc20688530eb6 0x2e8c331827f0662) (w 0x123a14ec41b015a 0x484398847108ae 0xef41b5804700a2 0x107c1f3808f02fe)))) (q (q (q (w 0x2b420d8ba30cc6 0x103c13f88530eb6 0xa741e783f10eb2 0x23dc5c48766853b) (w 0xe3419a840106c6 0x9fc429875b0706 0x198c14e8b630ec6 0xa7e056841b1746)) (q (w 0x9fc3ad808f0779 0xa74435841f053e 0x1c5c0ab8800811f 0x2f41de806100f6) (w 0x1ee20d8ba3015a 0x2f44f188531199 0x2f4400427f811e 0x53214ec061011e))) (q (q (w 0x10c14e814b0242 0x103c047807b0092 0x106c5d1808704fe 0x10e1de808f00f6) (w 0x2c7c03dc0f70cd5 0xe3418487010df6 0x2002043c36b0026 0xf9c043814d80c6)) (q (w 0x272c3218b94810f 0x10c302808684ff 0x2b4047841b1746 0x1ec41d4087817a) (w 0xa7651e87ba80f7 0x21c43583cf03f1 0x7e6021838f0706 0x1ec3bd83f110d5)))))) (q (q (q (q (q (w 0x1c5c0ab83090ede 0x10c1b5808703f2 0xf9c05e841b1746 0x28f2021c08f015a) (w 0xf343024087854e 0x11c0288120811f 0x10e20f804283f3 0x1be43838d430e11)) (q (w 0x8b611688fa853f 0x8b21c1c3f310d5 0x1c043f486e302ba 0x16ac5ab8a250eb2) (w 0x2a116c16d1112 0x90416181d703d6 0x7ae131822d142e 0xb0c0eb87bd0b3d))) (q (q (w 0x8b42a585010482 0xe0c05e88f703d6 0xef401681670046 0x274c19a836316c6) (w 0x36c1f9841f004e 0x8e20d80ad0086 0xf920ebc5010b39 0x21bc056896d12de)) (q (w 0x7ae20d841f0046 0x75e5a681d70d29 0x20e4116cbad1479 0xac451e424195d2) (w 0x1e7c3fa87230ff2 0xf3c1de81d70482 0x25b402180db004e 0x107c011886f015a)))) (q (q (q (w 0x8e5d081eb0836 0x25840ebc66f08b9 0x2d4442980228483 0x2552011c41f03d6) (w 0x644286404d809a 0xe2c013804d031a 0x107c056802312aa 0x22dc6cf81348047)) (q (w 0x2f403080270cc6 0x25842e783bd015a 0x133c495404d883e 0xf5c24c81ad0ece) (w 0x1d8c629875f12ba 0x7ae3a887610de6 0x133c4d68bf10e1d 0x1c2414f849917a2))) (q (q (w 0x6b4373868f118e 0x325c0ae8134853f 0xa7a161c70b0fea 0x2d1431081ad118a) (w 0x1fc40ae814c853f 0x27fc400414d8e0e 0xb0c0a6829f02ca 0x1acc2e781eb029b)) (q (w 0x21ac127870d12c2 0x2f45b1804d000e 0xfc420d804307ce 0x13601183f9094a) (w 0x106c1f380bd0299 0x2e8434a89610b9e 0x8c252804d071a 0xfc45b183f90086))))) (q (q (q (q (w 0x24620a6c3f110d6 0x24141e389ad0aba 0x2e8434a814d0ebe 0x1341bf838d066a) (w 0xf9c1fc83f1094a 0x9c493404d8046 0x13420f80ad0cc6 0x2b40218b410046)) (q (w 0x10c0568b40829b 0xe6451880da82bb 0x107c4378333015a 0x10c011804d0836) (w 0x36e02180ad1682 0x249a0f5c56713b5 0x2f4444880100c2 0x534011804d083e))) (q (q (w 0x36c1f9886b02ba 0x1d8c530870a8047 0xa9c648804d87ae 0x13206dc3cb079a) (w 0xf2c1e68c91175a 0x132c26780db0b2a 0x324430288d2809b 0x28ec3868635079a)) (q (w 0x278c1e5840d009a 0x10c05e8ba1078a 0x8e011841f0836 0x1363b18a6d1479) (w 0x2b40218b410045 0x10e4f189e10047 0x2a5a06dc30d0045 0xab451e87f5079e)))) (q (q (q (w 0x36c021879f0e46 0x11c40938b7a829b 0x124424782ef16fe 0x1c3431a86790632) (w 0xfc41cc8051008e 0x11e5b183c1081e 0x11c1d6841b0165 0x301c2ca4047829a)) (q (w 0xa9c5d6841b083e 0x2a42023c0db008e 0x2b4023838f01aa 0x6b44b240478046) (w 0x261462c876b0ce6 0x36c05680bd0d0a 0x49e20d802301aa 0x2eb4056898d15c5))) (q (q (w 0x2f4149814d854e 0x27a42eb872682bb 0x28f20aec15d035a 0x172c0ae87a7029a) (w 0x128438686350dce 0x165c469414d81b6 0x269c38681c90c6a 0xfcc5ca886b036e)) (q (w 0x9fc12784a50a96 0x106c06a80db029a 0xe3c01181270106 0x11e0238127071a) (w 0x1212093c2ad1131 0x51c1de414d83c6 0x11e0118047083e 0x1dbc37382510dd1))))))) (q (q (q (q (q (q (w 0x5940d680bd0616 0x8c05680db008e 0x1e4443586c0828f 0x22dc0c8878d008e) (w 0x51e0a38043015a 0x36c0a3824f0ce5 0x8c06a80ad0322 0x21ac20781f8815b)) (q (w 0x107c1de84831316 0x20c023814b0086 0x1462011c023015a 0x1bbc3144043960a) (w 0x9f2023c8b5168a 0xa3444c4083885a 0x51e1848798815b 0x1c720aec801015a))) (q (q (w 0x57410d41b791ba 0x8ac35288850f5a 0x7e663788f482bb 0x8a437e83cf0f82) (w 0x6dc3e58321063e 0x78c29b415d82ba 0x9fe1928321036f 0x8c6b5429f8f5a)) (q (w 0xc2c3aa42c394b2 0xa7c32e88f506c7 0x1f04190831f12c2 0x2224031815c8707) (w 0x1d541e783cb0dfa 0xf1658382c282bb 0xa7c185815d0705 0xe0e22388d082bb)))) (q (q (q (w 0xf96191832512e9 0xa0619183210501 0x7e21f2c6eb07c9 0xb0a0fcc321063e) (w 0x5743e484019a5e 0x107e0fc87c08837 0xd8e1b1841b8836 0xd8c24f80ed1829)) (q (w 0x1f2428b815d0f92 0x1eb20aec3e502ba 0x106c3aa815d0616 0xd8e1fc886282bb) (w 0x12f21f2c3e50f59 0xc9418f81ad1826 0x5760ae841b8f8e 0x115e192831f1271))) (q (q (w 0x1f1222ec1570e39 0x56c0af86fd121e 0x1c72286c7550462 0x5743e5845d0bae) (w 0xc2c3aa870d0c6a 0x165e0fb8ba48a33 0xc7c36f865b075d 0x14641f245ab8642)) (q (w 0x115c51687c687cb 0xf9414386e70d1e 0x16d628c829f0f92 0x106c24f8ae5049d) (w 0xa7c1f287c90b6a 0x1f0428c815d050e 0x2644590415d8b56 0x1f0a20dc49f0586))))) (q (q (q (q (w 0x1a4c337828106c6 0x1f2420d87c708ae 0x5743aa829f07ca 0x14643d685ab0f82) (w 0x35c140415d850e 0x1eb41b187c301af 0x2b642b6833487cb 0x293c5358633036a)) (q (w 0x1e6424f8aa31416 0xe141e4445782ba 0x6d456c8309066a 0x1e6424f8aa30c66) (w 0x115c1fb8ad702ba 0xc243d643f7893e 0x1f240ae879904fe 0x51a1fbc3f704ff))) (q (q (w 0xc343aa414782ba 0xc7c6098a3e88af 0xb3a28cc7c7064a 0x173657a85b585de) (w 0x14643e7830d0a1a 0xfde0ae879907ee 0x52c05e88f90f81 0x270457389f707ca)) (q (w 0xc343aa83f9149e 0xc7c1fb87cb0612 0x9fc0ae87990642 0xfde1fb87ca87cb) (w 0x1e52286c3f90c35 0xc8418f80e300ea 0xf943e2875502be 0x2a5428687c111d2)))) (q (q (q (w 0x2d1c1c28b6687cb 0x11e21fbca0107ee 0xf940ae87990bc6 0x14361fb83f91402) (w 0x143431989d908f1 0x5743cc8a0107ee 0xc343cc43e587ca 0x358413e43f782ba)) (q (w 0x35c3aa44798ace 0x1eb40ae8799061a 0x35e1f287c3028e 0xc940a3c91d108d) (w 0x36121f2c0d70646 0x33843e1450d85ea 0x7e414087c90f82 0x23c418487ad053e))) (q (q (w 0x1d5406b84a3108e 0x7e60ae879907ee 0xa0605e80610389 0xc8c190807b01f2) (w 0x1f141fb875502be 0x21c152407b83f2 0x1bf41e78a050f96 0x35c030806312aa)) (q (w 0x1f141fb875502be 0x4ca043c15d0f32 0x173c12280871516 0x1d540af8bdb07ca) (w 0x1f0c1c587c507ee 0x28244d0408780f6 0x57c04380bd01b6 0x5743cc83f70eaa)))))) (q (q (q (q (q (w 0x338403d87c30f8a 0x107c3d6807b0f86 0x1e6418483f70eaa 0x21fa03dc27f02ba) (w 0x21e1a482c3087a 0x28f443082710c2d 0xaec1f289ad1132 0x10b422187cf0e3a)) (q (w 0xc942d587c10586 0x35c19383230ee2 0x115a06dc4af00f6 0x36c0ae879908ba) (w 0x3e61e5807a81b7 0x28fc3e784430b21 0x208426780f90f96 0x26b4373855d0d1e))) (q (q (w 0x1ec1918325063e 0x1ee06d87c701ae 0x1ee03d85ab0f81 0xe544f1856909b1) (w 0x814396899d0a36 0x220413d82e70dda 0x212c0e585530ab6 0x6d424f8009000e)) (q (w 0x1ad443240d782ce 0x127c19887911576 0xf4443240db9096 0x35c06d85bb066a) (w 0x98c0b381b5000e 0x35e0b381b5093e 0x36e06b849f12cd 0x127c4ce8b7704b9)))) (q (q (q (w 0x81207cc0db02ce 0x127c07c80531436 0x36c0b3884b0396 0x7bc2828c1681f3) (w 0x36c24f83090792 0x9840c5415d81f2 0x278c1ca41cb8f22 0x72c0ae8a45133a)) (q (w 0x59c06b80db01f2 0x26744e240d7893e 0xc1a06dc0d7093e 0x273c16e83b7142a) (w 0x258c28f856d0b42 0x26745bb80db0f22 0x35c24f872d148a 0x18342b6888281b7))) (q (q (w 0x273c1ad83e3066a 0x145c06d82e70692 0x36e06b851d16ee 0x147406d87911389) (w 0x116a06bc0d7093e 0x127c06b885113c6 0x1ac07a813281af 0x1ec05f8c4c81b7)) (q (w 0x57620885a481f3 0x56e11b815b1131 0x72e25b84230a91 0x7e6099882f0639) (w 0x119a11bc9ef1361 0x5a41f8825d9606 0x5a65858a73036a 0x9c62338bd30229))))) (q (q (q (q (w 0x3436483f117e5 0x9fe1fe818c84f7 0x1e9c385817113d5 0xc4c6734171902a) (w 0x8bc11a862f08e2 0xc4e0698cc4853f 0x7f411582250ac5 0x88413785c8863f)) (q (w 0x1ea432082e1021e 0x1ec0b782ad0546 0x2d1c52789c08643 0x58c39a432387f2) (w 0xc9e0b582c4864b 0x127c4fb8b1516ed 0xcd45bb891687c7 0x109456d827e87cb))) (q (q (w 0x204c4ce8053153e 0xf8c06b851d11c6 0x14e24f88a507ca 0x145c2d182df0d59) (w 0x26740da826310ca 0xd3c2dd8b7702ce 0x6d624f800715b6 0xb82131c87912f5)) (q (w 0x1c3431a8a4916be 0x1f6c69e8a3c84ff 0x2b43d0890287c7 0x26ac03a821b0306) (w 0x1ec36f88bf168a 0x1cc03685b887cb 0xfc658406d80f6 0x1d8a039c07b0d6e)))) (q (q (q (w 0x1eec03983f78616 0x2efc036821d0596 0xa3c4f5809904de 0x27a440a8b5f0526) (w 0x8b43ff878b0f4e 0x22fc37385cb07c6 0x2002039c27f0dbe 0x170220fc7a71366)) (q (w 0xa4c1478cb104de 0x89420f821300d2 0x9fc4f585cb0442 0x1e9c3c587ff0dce) (w 0x107e03d8b5f102a 0x2e32211c0bd0389 0x43c2e4445782e6 0x4c222dc07b0f52))) (q (q (w 0x117603d81351782 0x1ec12683550b59 0xa4446a813089b3 0xb41a781668a0b) (w 0x3141fb402d836a 0x1cac158886082cf 0x10b43d38443102a 0x1cac0628320836b)) (q (w 0x1d8c3d387ff0f16 0xc863fa87e90616 0x1a1228ccc6f18e5 0xb8228dc1110226) (w 0x844645455388e6 0x25843488a570b9e 0x11cc3a387bb0ec6 0x44407185699afe)))))))) (q (q (q (q (q (q (q (w 0x17fa082c1050216 0x2bc05483b517c2 0x87c4a040a98162 0x4160828464815f) (w 0x42e40686a51109 0x22fc49e8cfd1169 0x4122d2c07b0dbe 0x1264406410587f6)) (q (w 0x2afc18a823a8b57 0x1ec0a5814900c2 0x49e4d381268477 0x201c24f83bb12cd) (w 0x2044d3810b11b2 0x1eec3d3800d0012 0x2d54406410b80c2 0x34402943bb8fb6))) (q (q (w 0xc9e15683268b77 0x287c12783e71539 0x27a41568a688bff 0x94439580090bfe) (w 0x211c49d8b450c42 0x1d1a2ffc30d0f4e 0xc9c192870b08ae 0x1c3431a82ad0216)) (q (w 0x1cac2ff830d0f4e 0xab4192410b8592 0x1c3431a872b0e8e 0x42a193c30d0f4e) (w 0x52c093410b81a2 0x3f4068814908ae 0x49e18687a70e56 0x354422dc99b08b5)))) (q (q (q (w 0x2afc11088170fea 0x2243868b450c6a 0x1e9c193812700c2 0x2540068009061a) (w 0x1fa439587ff0f16 0xa0c03d810b020a 0x2261778352801b 0x2dc2085c6dd0ec5)) (q (w 0x1ffc3c5812780f6 0x205c385800d0ec6 0xa0e00687630dba 0x1eec44d82510a09) (w 0x1e9c24588ce864f 0xdcc54c8c3e8bff 0x347418485688c2f 0x3414181050ec6))) (q (q (w 0x1d8c68e8d7f0bfe 0xa0e0068283020a 0x17fe1fe82610b6d 0x34c2ff8aa70895) (w 0x986141826107fa 0xa0c3fa89b31081 0x9843d3800d0ec6 0x1fd4006876302b2)) (q (w 0x56614188390506 0x5643958089059d 0x343b182610f4e 0x56603d89368113) (w 0x12130c07b0b7d 0x1ec2e2400580f6 0x112e03d85c68507 0x19222dfc07b0ce1))))) (q (q (q (q (w 0x1ec47045c580f6 0x17fe03d864a8b8f 0x16e2196c07b0659 0x1ec2de45b980f6) (w 0x186e03d8bbc8b7b 0x3222304c07b0c11 0x1ec668462980f6 0x192603d8cb08c67)) (q (w 0x32aa325c07b11ad 0x1ec289466380f6 0x11de03d84768a27 0x3ea12dc07b04b5) (w 0x1ec48140fb80f6 0x19c603d8bb48cd7 0x2afa348c07b15d5 0x1ec35d469380f6))) (q (q (w 0x19ee03d867a8d4b 0x10ea326c07b0c99 0x1ec3d4443b80f6 0x195603d86548d6b) (w 0x2daa094c07b0251 0x1ec1f546bb80f6 0x93603d824c87d7 0x692360c07b0f1d)) (q (w 0x2e6c5a2407b80f6 0x1b763d389e9034b 0x1e9c0b387a7055a 0x146c47441678612) (w 0x38408d848c8a37 0x17942f085df0cf2 0xab406283531472 0x4243a3872b02be)))) (q (q (q (w 0x10b43fa88e901c6 0xfdc18487a7136a 0x282447440e18a36 0xfe4606874702a2) (w 0x252c3b14109817a 0x1282084c3f90212 0x10ac172834f0646 0x384084851b13ee)) (q (w 0xc2c1c440e187f2 0x110c40a82bb085a 0xc2c4ab41098e56 0xc243ed89610b9e) (w 0x42439581670586 0xc82084c10919b6 0x38608480e10612 0x42642b82850c81))) (q (q (w 0x2f8a08dc12b17c9 0x67c10441518912 0x59e29589cc82bf 0x2db2104c12b135d) (w 0x9545a942858256 0xc8669389b085cb 0x173c31f88db0266 0x1c221c4c961168a)) (q (w 0x17b21fbc7610b5e 0x1d8a246c6f30452 0x1c2a28dc10d15ea 0x146c07185af15ea) (w 0x177e0738a568a37 0x21ac2d182ef0a35 0xfc4118882716c6 0x41c186838d08c2)))))) (q (q (q (q (q (w 0x280228dc5f70092 0x17961c687eb0946 0x1b8e1c68be916c5 0x44c2f284a109e5) (w 0xb62374c51b0bee 0x31ac3cb858f132a 0x17440718ac90f4a 0x44c423869f168a)) (q (w 0x1bae2f2851b0bee 0x112c2698d810865 0x1edc3b682bd035a 0x1ca4377cc030f76) (w 0x5c37580c9018a 0x233c2e7868f0266 0xeb437489610dce 0x179437180e3006e))) (q (q (w 0x1bae28d85f70226 0x1d843a98c0309e5 0xa5237ec4a10ea2 0x6b4377871d84a6) (w 0x4dc3db87b900de 0x1a3c5a2862105fe 0xbdc03d41378dce 0x1ff43dc87450446)) (q (w 0x4b437782770f0e 0x1a3c09b80c90196 0x2d1437388db0ba2 0x1bac0b28d7f0dd2) (w 0xeb42f286e30dfa 0x41c071851b006e 0x26dc2fb810d0226 0xde1c685f70092)))) (q (q (q (w 0x64401b8ca91ae9 0x171a03dcbd3006e 0xd3c5b941138b72 0x4de1148d04825b) (w 0x15a2111cc13185d 0xa2c46742f793e2 0x31419342ff8d02 0x1702193c72b055a)) (q (w 0xe2c03d438d8b72 0x146e621820480f7 0x33a1f5c3eb1785 0x2a7c41240cf8d6a) (w 0x36bc3d345698586 0x10b4267825e8bcb 0xd9c1eb888d054e 0x30d212fc70d1132))) (q (q (w 0xc7452d827306b2 0x17de31a86791362 0xac615880c50a09 0x1f7c3cd82510e3e) (w 0xac612882b08dc7 0x1ba64a8889d11a1 0x11c623888a7091d 0x112a2bac3030ae9)) (q (w 0x2004467807101e2 0x1da43d086b501f2 0x1ad64b085cf01b6 0x19741d8839d19cd) (w 0x64c17d439d92c2 0x11bc33886c10c62 0x17d42e341938186 0xecc1d8833f06da))))) (q (q (q (q (w 0x64c24786790cb2 0x37418e8319045e 0x36c43e81350186 0x10dc218863f10da) (w 0x144c4fd4193915e 0xbee11a822f09ba 0x14d429981ff0bed 0x18d417d89b106db)) (q (w 0x4cc19f85e10006 0xcb422985f50d32 0x2d5455e848f0b8e 0x1a0c35f83b30762) (w 0x10dc21881930cbe 0xacc13783188007 0x2fc141419384ae 0x10c421b851284af))) (q (q (w 0x1afc52d848f197a 0x1d4115866b0d06 0xcb62968a7685f7 0x6c1aa85b90499) (w 0x3c422983af0762 0x16f469b424d81b6 0x2ba421785c6867f 0x25842e780db0c92)) (q (w 0xebe06289aa86ab 0x192a14cc43f0531 0xb5c52b81db03c2 0x65216bcb450ba2) (w 0x16f432744dd8c66 0x17d649088b48a5b 0x18c62148b230855 0x262a325c3ab0125)))) (q (q (q (w 0x52c0a481031566 0x21840b5870e8c9f 0x22c22184cf175a 0x1f401484830996) (w 0x18c457c842d0c9e 0xc3400480d5069e 0xea42a5859c8c9f 0x110c4e08ae715ca)) (q (w 0xd3c2158af90296 0x90232cc0d50c9e 0xfbc0b787e118ce 0x2edc32c816f8672) (w 0x14c1f380e3028a 0x3541a7842b07f2 0xf5c0da41458c9e 0x132c57384cf134e))) (q (q (w 0xc3403e80290906 0x3540a581450292 0x247a0a2c34f15f2 0x2b9c4d3821903b2) (w 0x1840a58b4511b6 0x9da0dac4831382 0x269c1858061061a 0x6d45a288db15ce)) (q (w 0x120c0a5802b15f6 0x120a015c14500fa 0xfba0dac14b1666 0x6d2120c9451806) (w 0xc340b282411b12 0xac0a480e30616 0x30c20dac14b01aa 0x9de00382418206))))))) (q (q (q (q (q (q (w 0xf245db814901d6 0x5142518007036a 0x52c06a802b0616 0x3624120898a81d7) (w 0x2edc0da83c901d6 0x128c01581490616 0x51406a80070296 0x362413b898a8057)) (q (w 0x35403e8bb70292 0x67c05140eb8296 0x5bc28581ef0406 0x22441ef805f0752) (w 0x10ac1f3840b0cce 0x40c07180070852 0x5241858d891316 0x35403e814b176e))) (q (q (w 0x2dd41f7416f81d6 0x7bc051850b05de 0xea4325815f09da 0x52c1ef833300be) (w 0x1a4a0afc9451316 0x85410787fb0182 0xa3c4618641030a 0x10442ab82451196)) (q (w 0xfcc14c802f175a 0x57a017cb450c42 0x941a3802f0cce 0xce44a280eb02de) (w 0x5945db8d8901c6 0x1f4186830b0292 0x51406a80070296 0xb2c37d40258056)))) (q (q (q (w 0x5ac1568317051e 0x5ac497402f842a 0x594023802f0436 0x188446d870d0c6a) (w 0xc2c0a2830d168a 0x2aac57389a70116 0x52c241802b01aa 0x205c3024025804a)) (q (w 0xbe429802b8462 0x58c0454025804a 0x119408681030d62 0x592023c68b004a) (w 0xc344b486b10d1a 0x94071810d0206 0x228402383f90d16 0x2abc45b40478296))) (q (q (w 0xbc023868b004a 0x32cc05e8bf881d7 0x59447483390906 0x11c0758945061a) (w 0xbc023898b005e 0x40c62085d281d7 0x1a2c02380eb021a 0x22da023c025005e)) (q (w 0x37a075c4eb08ae 0x1544db81d91242 0x3ac07f8057071e 0x1ecc18680250102) (w 0x127c51b40df9316 0x2fd440d83f30176 0x32cc05e80a1055a 0x1ecc198830d02ca))))) (q (q (q (q (w 0x16ea086c14b0fc2 0x1bdc09180b504ca 0x3ac07e83f5016e 0x9408684eb116e) (w 0x17d2086c14b061a 0x1544db8b5d03b2 0x3ac0718057071e 0x94086808101be)) (q (w 0x37e4c5830d008e 0x424086c42d0585 0xa6440d87f90942 0x8c05082ad17ea) (w 0x2040758cb3017a 0x1ecc1868165004a 0x262c06f80470fc2 0x7c410080588103))) (q (q (w 0x3fc03c805700aa 0xbbc122899880ab 0xfd405b8123016a 0x15427588b701fa) (w 0x37c3f980810726 0x11c012814b0f66 0x26e202cc3331316 0x164040c04702a2)) (q (w 0x28607f82a080b3 0x2d1431085d10475 0x26643c387fd016b 0x125c4f940df84a2) (w 0xbbc06f83c90dce 0xff405382510246 0x3f419a89bd07ce 0xc340b2814b012a)))) (q (q (q (w 0x11e6598047072a 0x1eca06fc9bd0669 0x22dc02c886b008e 0x262c04080251966) (w 0x2a7c05285b6808f 0x2d444383fd0242 0x25407e804700be 0x5940128cb3116e)) (q (w 0x1ecc3f7877d061a 0x960a5898b0102 0x20401280a109d5 0x120c4c5814b00b2) (w 0xc5c1778cb4804b 0x269c023c70d0c6a 0x12542218bad1456 0x16618680250296))) (q (q (w 0x9402c814b1b0d 0xf4c4e0817680b3 0x8c2012c02500b2 0x943028025102e) (w 0xc14181800e80b3 0x20611a85c080bf 0x9402cc05910a5 0x2d613382ec814b)) (q (w 0x296052830b005d 0x3ae386863508b5 0x195c05282210e2e 0xa8c38b41218302) (w 0x40c3bd8121028b 0x5143b5415f8ed6 0x11941f88666828b 0x484342877b02c7)))))) (q (q (q (q (q (w 0x1dbc0af81450456 0x48618588b7061a 0xbbc167866700e5 0x91455384af05c2) (w 0xc340528a69051e 0xe520a2c35d035a 0x145c0f7850b07aa 0xd9c395415f81da)) (q (w 0x2942cc842d12ee 0x73c325416b854e 0x5ac2f481d509de 0x5be15380a500e6) (w 0xc4423c8bdd0935 0x30dc16b86310be6 0x12ec41184a7066e 0xabc0d684af0972))) (q (q (w 0x1a3c5a288db0556 0x2fb439441b58dce 0x6d425482d70622 0x38c00a816f02be) (w 0x236c15582ad095e 0xc345db8145168a 0x3540a481030616 0x516090807d02e6)) (q (w 0x76c075c0eb0e31 0x2943d0876914ae 0x57c17980ea82bf 0x1e743cf87690f42) (w 0x38c18680a5028a 0x5cc06a81490206 0x308a075c12100fa 0x1fca0a2cb7505de)))) (q (q (q (w 0x2940a2815f95d2 0x52457c842d01c6 0x51606a807d02e6 0x78c213899516e9) (w 0x5143eb87e5100a 0x5cc0a480e30206 0x51606a807d176e 0x168c167851700e5)) (q (w 0x2c0dc82d705de 0x54052856f164a 0x7645ec83c88017 0x1fec00588ab0946) (w 0xd3c31880528017 0x3ac18681450016 0x5cc0a480e30206 0x48406a807d176e))) (q (q (w 0x40457c400b8616 0x3ac186800b0f46 0x1474409400b8242 0x25841b981d681d7) (w 0x10ac01683e70f72 0x1ec406a834f0c62 0x1af433387ba828b 0x10a4215842d0816)) (q (w 0x1ed43b68119014a 0xf540f5807282df 0x29420c83f3066a 0xc3406a807d176e) (w 0x2e4c44041b5868e 0x6b40b78337036a 0x2edc3d781450f6e 0x3540a480e30206))))) (q (q (q (q (w 0xc343cb807d02e6 0x2f2461883c882df 0x5bc31884a3066e 0x1ebc0a287b7035a) (w 0x40c00587970f66 0x3545db814901c6 0xc340b9812100fa 0x22f457a400b8616)) (q (w 0x3f40b980a5001a 0x2c1fa8667014e 0x24405b866680fb 0x34407e845702e6) (w 0x28f41b389768123 0x10942168091001a 0x34418680a500fa 0x5cc05d400b8016))) (q (q (w 0x1f61b481d0801b 0x5cc52a840f0141 0x2ca402a40918016 0x2954232841512de) (w 0x5cc0488667079e 0x15600580ff0616 0x494048c2ef04fd 0x5cc07f8057014a)) (q (w 0x32644ee40a1861a 0x1f4049820700be 0x3402a81250142 0x1c03c80ff00ae) (w 0x2e0b9830d0016 0x2d12006cb7d13a1 0xd5202ac22b0cd6 0x1c3433c8a25157a)))) (q (q (q (w 0x9341aa88ce80af 0x29dc2e7865d08de 0x1f641b38961086a 0x203412187fd0f0e) (w 0x1e617788d080bf 0x2b1c53484b10341 0x1a2423b846f0c5e 0x6542e486470b8a)) (q (w 0x9242bf829080fb 0x26042c181c100fa 0x1c3436987fd0f0e 0x2d1431088471276) (w 0xbbc2178435085a 0x256c1708ce703f6 0x15e43868635050e 0x24e07888ce80fb))) (q (q (w 0x6600c801b0865 0x6e01f80410a6d 0x33aa050c1bf1941 0xbcc4d840a785e6) (w 0x2ee24f8b68816f 0x29a2068c8490fc1 0x356267858710aa 0x1a5a07ec1050d09)) (q (w 0x49c37f40ff8b72 0x6140c1821c8207 0x874509821a8243 0x4ac41686b6824b) (w 0x23cc61e41458236 0xbbc18183051362 0x1c4089414993f2 0xd545748801085e))))))))) (q (q (q (q (q (q (q (q (w 0x1ed43b687bf08fe 0x3dc0788c0f157a 0x173c06d88a701a2 0x261c621411392c2) (w 0x11fc1aa416f9a42 0x2af43da87bf0f2e 0x13620b9c961114e 0x1eac4088ae90c92)) (q (w 0x25842e780db1006 0x129c30b87fc836b 0xcb43df41bf8d52 0x173c35b887d01a2) (w 0x29403a89610cba 0xbc416a81b0839f 0x2efc2fd84db0abe 0x16e42de869b0bfe))) (q (q (w 0x6c6112801d0896 0xa0c1be801f11e9 0x87416886870c8a 0x8840d8893d03a3) (w 0xc8407980ef044a 0x11fc1ce86b71502 0x1f840cc87b10fda 0x1d409081cf0fc6)) (q (w 0x1974453863f11b6 0x25845a2893b0b9e 0x14ac257812b108e 0x5cc3d941d5875a) (w 0xdcc1b785b882e7 0x36c3d087a50b8e 0x6fa0ebc9610b9e 0x11fc0eb80570c92)))) (q (q (q (w 0x2af467381b508da 0x233c06d8189114e 0x25842e7813300e2 0x7ae5b08bce837f) (w 0x168c29e82ef015d 0xbbc5528720815f 0xcd43538b610c7e 0x2bc28785230b1e)) (q (w 0x1d40d98497068a 0x440f184e511de 0x2ec2b78d210fce 0xd145e740af875a) (w 0x2f42168b610852 0x23443e68ae905de 0x2d1431f879d055e 0x6643f687b1015e))) (q (q (w 0x7540e787e10256 0xf7437d40af828a 0x1db43da8127028b 0x3dc35b4199815e) (w 0x182a0ccc199039f 0x2bc0cc81d587ba 0x2ae24980aa8333 0xf7438041ef95ce)) (q (w 0x55e0ab872083e3 0x1f8c3bc812703e1 0x2bc0cc815703e3 0x55e05e8052815f) (w 0x1cec2ba857712dd 0x233c05e87df02a6 0x54c1ee87d282a7 0x2cfc2b2899f07b6))))) (q (q (q (q (w 0x1bea0a9c12b0f5e 0x1db40938199879e 0xa042b242018f6a 0x54c1008203944a) (w 0xae444c4153815e 0x18cc0ca8bc5040f 0x2dd412a824b05e6 0x2d142b285d114a2)) (q (w 0x1ebc59f87df0fb2 0x2bc09587d50eea 0x80c0a982010477 0x1e6a0a9c1530476) (w 0x19ea11dc7df0706 0x32c17981bb03ce 0x1ba44f588ab14d2 0x1e6c69e8a250aca))) (q (q (w 0x1ebc59f87df0fb2 0x188409587d50eea 0x229c3154241968a 0x16842ba85768487) (w 0x2a9a133caa904cb 0x199c13bc3f3144e 0x124417782428523 0x16e3e98c2300b6)) (q (w 0xa440f7812b167e 0x2ec3ec8d330dfe 0x10b405781530f5e 0x1ebc69986ff0522) (w 0x2bc0a980bb0fb2 0x96431986148177 0x2d844488bce83df 0xb843e682ef017a)))) (q (q (q (w 0x54c05d879b1a7a 0x6ca05dc0af0f5e 0x80405d424389ca 0xa4624f88b884b3) (w 0x16841778b7507ed 0x3dc1e78b630ada 0x2ec148812b04b2 0x2640f740bb82a6)) (q (w 0xc3a0a9ca2504de 0x49c4b842598256 0x2ec3e887e30ef2 0x68c06a40bb815e) (w 0xb0c34a8b43085a 0x35641e5885281ab 0x2be05d812b015e 0x2ee3d98b890f75))) (q (q (w 0xdec1b742918f7e 0x33ac19f865303c6 0xae417988db0b82 0x1a403782bb056a) (w 0x2bd45128b451496 0xa661158055147a 0x1f6c3ea87750fbe 0xa8614384af039e)) (q (w 0xa8416ac6b70fa5 0x2dfc1b342a181ee 0x1fa4181c7e105af 0x2bc14882a1060b) (w 0x1904124829e8543 0x1eec4f5817305c2 0x1efc3cb888b0f66 0xcb63da876d0f5e)))))) (q (q (q (q (q (w 0xec11a86490b81 0x159451282f305e2 0x94434088cb0c9a 0x200c3c987ab102a) (w 0x10d4574433181ee 0xc9c3d3405780ae 0xdd219cc0af064f 0x27ec254857b15fa)) (q (w 0x16b440f84b50a26 0x10a4212833707ce 0x24ec03880bd045e 0x10bc1ec865d0d66) (w 0x2894673842d086a 0x258438688470aca 0x2bc198833906ce 0xa8419680f70dc6))) (q (q (w 0x8d433d4331815e 0x32c2b289eb00d6 0x944374850505e6 0x1df43f787f90fea) (w 0xcc43e9879f11be 0xa84057832d01ee 0x32d2150c0af060a 0x4bc02a430582f2)) (q (w 0x1eec196c6b71356 0xcc63da876d0f5e 0x205c4cf4339815e 0x18fc5248bef068f) (w 0x1f6c0958b450aca 0xce60578339039e 0x205c380434f8542 0x46c2d1850f1056)))) (q (q (q (w 0x1fa452486b705de 0x1c343598b450c7e 0xa841a783558fa2 0x2cdc51e42a1815e) (w 0xd7605787bb069f 0x1fe448980611675 0xa045124369885a 0xd7410182a08503)) (q (w 0xb5e16b87e88543 0xdd615087e1015e 0x4ac2b283cd192d 0x1c3c182874a86f7) (w 0x1c0415d83b886fb 0xbd439e83050e42 0x2d1431f8a4905de 0xa84182c7e90fda))) (q (q (w 0xa86057835d06ea 0x4341aecae90f65 0xe4e0868ae886eb 0x21a1d4c9a30585) (w 0x4ac64f408780c2 0xa8605282a08773 0x2bc44d86b70fb5 0xf662fb85348793)) (q (w 0xf7e3ef81cf0f7d 0x339c436865d0499 0x1adc5a2896106ce 0x73c3da876d0f66) (w 0x1ebc14c87d287eb 0xf7c1fa87d50eea 0xa661818287095e 0xb84320826f053d))))) (q (q (q (q (w 0x1db43da817313d6 0x222c3d987970f7e 0x1e4c0ab81b48607 0x75c2a7805e82af) (w 0x14c212818907ce 0x10b4203815708fe 0x1c41b38a4b184e 0x19e451280bd0aca)) (q (w 0x17e4b0866f0e1a 0x192417982f10101 0x237c3cf82e11132 0x1a7c02f877d0fde) (w 0x1594512884700d6 0xa841e482990606 0xf2414c83e3015e 0xcdc514405f815e))) (q (q (w 0x2f417a842918d2 0x19742168435085e 0xd9c67387cd05c2 0x1e7415787b112c2) (w 0x17c3e887ed0fc2 0xce402fc3c90532 0x17e02f80af06aa 0x14cc0ec850f0e59)) (q (w 0x21dc17982f119d6 0x245445f86351492 0xa1c25785e70bc2 0x25644db406b8456) (w 0x127c5238685071e 0x54c00040818112 0x2044068b5316ea 0x12bc3dd878b1136)))) (q (q (q (w 0xa041c44001850e 0x2bc00083750456 0x1eea000c05f0542 0x41a7808186f6) (w 0x14c2044c0af00be 0xe220a9c4a90956 0x204044822b010e 0x602f80af0002)) (q (w 0x8ac02fc1e319d5 0x292417982f1147a 0x2065a2863f11b6 0x416b40878fce) (w 0xc143f04089815e 0x2bc00087b10112 0x22656e87ba8003 0x8b400080af083d))) (q (q (w 0x309439b40018002 0x29400040af811a 0x1adc032858a8003 0x258432e87af0df6) (w 0x3bc0d881d080cb 0x20044b0865d01e6 0x8945a288db0242 0x11fc1ce86b70442)) (q (w 0x1c0c37f870f0e0a 0x1944cf83890452 0x1c3442386791276 0x13dc22684af0256) (w 0x1192032c52b0002 0x21a419a896f081a 0x352c335821f1312 0x1db43d786b701c6))))))) (q (q (q (q (q (q (w 0x55e5a2812b0f6a 0x38c099821114ad 0x103417784650d8a 0xf6c19a896f0b46) (w 0x2d1443689890a2e 0x196000806502ae 0xa420abc6b70fbd 0x1acc1ec418980ca)) (q (w 0x12bc179870d036b 0x14e20e8c8150f26 0xe8428985bf01ce 0x309c52d8359080e) (w 0x188c48a88a70a6a 0x1e0431a863b0c7a 0x13dc22681d11492 0x205411588151006))) (q (q (w 0x2b040b4868483a3 0x41409580e313e2 0x2e2435b80650002 0x624032800103a2) (w 0x2054115864c82d3 0x74640187930f56 0x186c34481a1028d 0x2b041f38685002a)) (q (w 0x4ac07189f108ca 0x416082878b09ee 0x1e9c08282b10e55 0x12bc0e880010bca) (w 0x1940b481d11712 0x355c57441058312 0x1df41964105820a 0x51e3e987f50fde)))) (q (q (q (w 0x30a2032c065020a 0x21d4335836b0cbe 0x1ed40958d4b0456 0x229440c41058eda) (w 0x424f8b1516ee 0x6d2032c06502d3 0x19205bc635016e 0x216a032c0010ad2)) (q (w 0x2fa44f241898a2e 0x287463689aa836b 0x239c5858db30eee 0x6d41c283911382) (w 0x16cc6dd8514836b 0x4032846107e2 0x35340c88c3283af 0xe444e088e71616))) (q (q (w 0x1940da81d7070a 0x8ac39541b58002 0xf74542846483af 0x6244b785a3081a) (w 0x403284750a2e 0x7443df41898256 0x2e8432141d18fbe 0x11944e385150722)) (q (w 0xa062d989df08ce 0x4ac13d85eb0df5 0x117c4dd427b81c6 0xa0413d8271022a) (w 0x4ac2d98495027e 0x1943d787bb0f2e 0x4560da81890002 0x4f639b82f50279))))) (q (q (q (q (w 0x4f409fc2b10115 0x4f409f808c827b 0x19408a828101c6 0x6d40c481d10002) (w 0x29403283a902d2 0x189c1f8800080cb 0x129400089891422 0x1e24494411580ca)) (q (w 0x1432083c10708ca 0x1efc3d5874b04a2 0x2dc4268218827b 0x205469a80750456) (w 0x1e4c3ef87bf0ff2 0x20340d8893c827f 0x3cc077822b0ffe 0x11fc1c48121073a))) (q (q (w 0x12bc03a86b71356 0x1c3433c8b4511b6 0x6265c487da82d3 0x2df402a416982d2) (w 0x1df43f787f50363 0x4ac09f80bb02d2 0x214c08a8065095e 0xf3c38740bb8256)) (q (w 0x1e4c4018655027f 0xc4c0c54169968a 0x62e52380370d2a 0x403284a50176) (w 0x40415780d4836b 0x5a40da83750586 0x359c05d8065094a 0x214c05d8065094a)))) (q (q (q (w 0x15045a940bb8256 0x119423080e306d6 0x287a06ac3e703c6 0xdc1fc818b1ac6) (w 0xbd417f86da82d3 0x62e386863501ce 0x6d605d81550001 0x10b423280e31081)) (q (w 0xfe450f80bd0586 0x4ac4fa87f9036a 0x2dd20e8c0010176 0x1d40e6427197de) (w 0x63c0c883b484f7 0xa061fc831b14be 0x1fbc3be812b0361 0xf5407189308363))) (q (q (w 0x125c2aa429987b6 0x6d40b480008543 0x2b2c3c541698176 0x2f408442b18306) (w 0xfe421682af143e 0x405d82c305d2 0x2ee0b481b503a2 0x1e4c3ef832d1029)) (q (w 0xd1c10441099006 0x25842e7812b026a 0x2fcc3ea810282d3 0xf9c1f88519096a) (w 0x248c2148425066e 0xaec04541038dce 0x2f4081842d0cee 0x198c5df410382d2)))))) (q (q (q (q (q (w 0x6d609983210242 0x2ec08a81030211 0x130416341038002 0x1b24501830701a6) (w 0x2ce414089870b46 0x23a45088a7314be 0x4081806507f2 0xf2c069c0a50256)) (q (w 0x143c65e41038176 0x2bd417781158b46 0x40c07e870d0d66 0x12945238001006e) (w 0x2cca000c0d300ca 0x605d80010296 0x34c05d80650c39 0x6095830f0002))) (q (q (w 0x1ec43d78a190f65 0x34e08b87e08177 0x40e3f386690fe5 0x1d1208bc6b704e1) (w 0x45c3f387f308e2 0x258433780bb0236 0x542dc86a8822f 0x36c22c861706de)) (q (w 0x1e5c5038abd06e6 0x1ebc3df87b30f72 0x1c3433c87b10eda 0x1f620e8c9610b9e) (w 0x25842e787e719f6 0xcc05883508413 0xbbc57b82a48067 0x25b45ea85a104d2)))) (q (q (q (w 0x109401980090062 0x153c3e940098852 0x10941f380090fc2 0x1a42004c9610cde) (w 0x30fc1b784f900e2 0x1f4c0698acd0aca 0x24243f080d118ce 0x2a0405e8009161a)) (q (w 0x25842e7852b0412 0x211c34f84a316d2 0x303c0df40098002 0x243ce879f0f36) (w 0x211c34f811703a2 0x14ac00084a316d2 0xc617a85de8013 0x4019c4a31171))) (q (q (w 0xe5c54586b680e3 0x1ecc3cb8459000e 0x2efa058c7af0f7e 0x16e44018811179a) (w 0x23d4003801f08b2 0xe24233836b072e 0x1d407180f301de 0x258432e89ab0d6e)) (q (w 0x34e3738923096a 0x78c24c897f1785 0x248c06987d90fae 0x34e50883e70dce) (w 0x2f3449e81af0369 0x1fcc3f787f116fa 0x4ac50883e701a6 0x25842e7870d0c6a))))) (q (q (q (q (w 0x1c40588b4511b6 0x34e00080091312 0x2f0c15c82d10d49 0x1674177850f0902) (w 0x954125855d0b42 0x28441f385490a86 0x1eac3b487a51592 0x34c3d1879f0f42)) (q (w 0x1c437389230162 0x2600080091312 0x1efc058c7650705 0x8ca08bc00901a7) (w 0x45c4b781d18aba 0x128c4b18b6903b2 0x15a08bc0090002 0x2fbc0c2873d0e82))) (q (q (w 0x4f44a888ab0316 0xa1c08d80bb0d96 0x2584337870d0c6a 0x342a02bcb450ba2) (w 0x21ec0d4864103ea 0x281c0b989eb11a2 0x1efc3dc888b0f6e 0x1ec43da876d0f5e)) (q (w 0x1a3c3868635050e 0x4423869f0dce 0x6fa02bc0570232 0x9043e840bb81ee) (w 0x1f9c03a814c8237 0x18b414380bb0fca 0x173c14380570236 0x4ac423869f12c2)))) (q (q (q (w 0x11dc24740578002 0x151205dc2f90b92 0x2ec317856104de 0x234423f81a903f6) (w 0x1ecc3db8a0713d6 0x1ed43b687af0f7e 0x1a3c38686790c6a 0x202a08dc6e71246)) (q (w 0xb84468893f0932 0x151c2ae85a105de 0x18d450883e70a92 0x94437389230e1a) (w 0x45c02b89890236 0x2629580010012 0xf1c5f540578402 0x13e41b78690822f))) (q (q (w 0x28942b280170a6e 0x1b041ac843a8237 0xcdc5748403096e 0xdac1bb83bd16c6) (w 0x5c347869f0236 0x1b9c4238a4b00c2 0x20442b28a250932 0x200c3c987ed1016)) (q (w 0xef209ec52b0002 0x1c1e083990696 0x21f45c18388829b 0x173c0a6806100fe) (w 0x409e845912c2 0x53602b80710012 0x1fcc1e78d330e05 0x113c4bc41738fc2)))))))) (q (q (q (q (q (q (w 0xcdc53b8a75096e 0x1a7c08d836b077a 0x211c525868f1246 0x2b240a780610dce) (w 0x5343d1879d0f4a 0x40958173027a 0x15c03880090a56 0x17441288a508237)) (q (w 0x15ec0e5414d968a 0x5343f289350932 0x2f4574842d00fa 0x1b9c3e6868f1246) (w 0x409e82af04a2 0x15c08d80710012 0x34460187f2827b 0x15c038811b027a))) (q (q (w 0x204469a85368237 0x5ce1b58116827b 0x202c4088499027a 0x1c2209ec9890002) (w 0x1ff43c38127079e 0x38c4ef8b628317 0x8266168458837f 0x15da119c255067d)) (q (w 0x13e4287859d130e 0x2f403082091592 0x173c0df88cf0266 0x26240b9818b12c2) (w 0x13f40f3855882e7 0x143c08b836b09f2 0x6ec2d1807d0192 0xbcc33b87cd003a)))) (q (q (q (w 0xabc44782ef05e2 0x5cc12889eb11a2 0x211c31a85cb0d3e 0x2624000870d0dce) (w 0x1c402b811b027a 0xdac0db413d8012 0x38c3ee4117822e 0x242408b87f282e7)) (q (w 0x15c08d8989027a 0x26000800900e2 0x23445318561053d 0x15e3cb888b13d6) (w 0x1c3431a86d302ce 0x1efc3d987bb0f62 0x2400087b50eda 0x46e5c4889a822f))) (q (q (w 0x42408d86b70311 0xa1c039411b8012 0x46c31687d2827b 0x59e4b085cf0256) (w 0x21da0c4cc2d009d 0x32401d85b905a6 0x1840c487ab1156 0x20f407b8565002e)) (q (w 0x200c3c987ed102a 0x1c3431a8b450256 0x11620c4c9610b9e 0xbcc439418b81b2) (w 0x9fc51e8bfb05e2 0x1da43ce87a71496 0x1c3435987a30f42 0x1f8c2e041b78002))))) (q (q (q (q (w 0x4ca0dfc0f70cc6 0x740dd81bf0426 0x1f3417882f30306 0x27ac15788d1111e) (w 0x6240c581b704a2 0x25842e7870d0c6a 0x62600086e70b96 0x1acc57a899517f5)) (q (w 0x1fc43fa818b8e1a 0x40b381890ff2 0x45e08b84f70012 0x4220b3c46f0bfd) (w 0x1c6a0c4c4a319c2 0x6243dd87b70daa 0x6de0008009022e 0x3cc077899b067d))) (q (q (w 0x26ac5c086b7036a 0x4ac1438459002a 0x25842e7870d0c6a 0x1e2c3ed8b4511b6) (w 0x403981bf8ffe 0x2408b81891712 0x128c6708001036e 0x51a0dbc001022e)) (q (w 0x14ba0a3c1b70012 0x51c1c585070a1e 0x1fd438684d10d66 0x128c0c481b70fe2) (w 0x45e08b80090002 0x400480d9009d 0x15c3d840d98236 0x1ed43b687bf0f76)))) (q (q (q (w 0x15e38686d30c6a 0x1fb4408814d0f55 0x1a415d82328237 0x289400c8a3d14a2) (w 0x1e8c3b4879d029e 0x2d142e8812b0f4a 0x36402b811b064e 0x2b740048001022e)) (q (w 0x36402b811b064e 0x3660008009022e 0x144417882550c11 0x2fec57a8a5100d2) (w 0x1fc43fa856517a2 0x1fcc3d987ef0ff2 0x1c3435980d90fc2 0x2d142e886e70d1e))) (q (q (w 0x3660008009022e 0x2e2408481bf0521 0x46e00480010212 0x10b403e84990395) (w 0x1ca0a3cae9017a 0x46e00080090236 0x1a410a83790a6d 0x2f4457a82b50572)) (q (w 0x281c14e805517f6 0x1efc3dc87bb0f6e 0x1c3435987b50eda 0x53600086e70d1e) (w 0x1a41788c4706f1 0x2bd451e853709f6 0x205469a80550932 0x200c3c9880b1022)))))) (q (q (q (w 0x158a0a7c6e70d1e 0x2f3429c831f040e 0x118423383e701c6 0x14dc27d836b073e) (w 0x201c4068d490932 0x1a7c5a285d10f16 0x1e0c02f4189908e 0x232a02fc8050ff6)) (q (w 0x198c2dc8af104aa 0x12ac2e485c10d5e 0x17c2688bfb1046 0xe2453e82b900d2) (w 0x8ac51e82f105e6 0x5340a7818915ea 0x1acc143804f002a 0x236c373868f0e1a))) (w 0x4423869f168a 0xa6c3ad089a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354945515551),(1,1338198536491371080083545055883648822577143822),(2,1805962143481282566),(4,74962293155659115665817631),(5,123155973906577),(6,579423646275164632415037816858),(7,98967590600843),(8,981883686357368922),(9,657604719695413264),(12,517972787932028935),(13,58830448975883),(17,14161666199),(18,12483551265),(21,15100788769),(22,129208119517298),(23,1294369),(24,32438411845661),(25,1085496718249115763),(26,53198934889708114599313542),(27,14698537099),(33,132506923581645),(35,123705796001840),(37,120410080534685),(38,9150666024536668110878),(39,9150666050926625734753),(41,129208119640178),(42,4169414539314941124622),(43,41210936217155579852372203733181218848),(44,12483543073),(45,4543797079460533307643837345431578),(46,72544183266517527542603921),(47,50183103494211076549645555246727299116),(50,1117021915707818015),(53,47690821287024325795433372722959499296),(54,1751943688038268943),(56,9150670557275233345567),(57,9150666050928169631776),(60,1441255792728006688),(61,129207314800774),(62,4746383463504526401792493467656224),(64,279806791407756816896328220704),(65,16711041113),(66,136903090692231),(67,38884340721807665523239063332728356896),(68,8855274891435621933088),(69,1843224),(70,123707273224246),(71,123708950954017),(72,1117024661668282400),(73,409845160357314579),(80,166030081343529),(81,7822266262949580742796),(82,33),(83,411078048925831928424854919469011013287970),(84,1035948321221533810),(85,132506251960434),(86,247724370401951767),(87,8301854520740831215648),(88,1085496710933176352),(89,136905372663886),(90,465521978768795551508016021619),(91,8356649896469834682718156923093024),(92,13356510121307381817403),(93,58488060295678794111627699401722691613),(103,67796266542517852348224360536212652038),(104,8265123232001669980187),(105,74962293205198707741876256),(106,13356429060913209434171),(107,1058472921126355058),(108,74961665939339011776839711),(109,10551947481160811274251),(111,116562327077014),(112,131953945624688),(116,50033080918045),(117,136904969920626),(118,16174653495),(124,15089589791725851959306),(125,14942272559708702466054),(126,1080984316354281584),(127,1625818158386462726),(128,14564114486),(129,856725237611053821546581344315),(130,39050656710839844449654951246404255775),(131,120409946300555),(132,9150666037728257507359),(133,131951999451169),(134,15503843417),(135,2751725593),(137,41210611668881688928255576994845286427),(138,24697602161),(139,74962071794730231151198239),(141,614085966932343326711203758111),(142,2914918847612801204238),(144,20267163662),(146,11142914413086481104910),(147,450378656582459409),(148,435578046205519662110949182453532078579718),(150,127558852468871),(152,1288047087694594070),(153,1288047087694594062),(154,1288047087694561294),(155,166031557738513),(156,123709554942109),(157,9150404802557564420126),(158,9150666050928168591392),(159,1117025212631547920),(160,123155973406774),(161,508936997013020697),(162,1085491217737138192),(163,33801217515192069309171822385963385034107672330263),(164,792356587435848599388837314592),(166,337599989572070630792326778622625074905119),(168,6510305313),(169,202317723639856),(170,14698528882),(171,9150512868056021327898),(172,32342455257716895141478406),(173,62126165319697),(174,129756936446140),(175,1053965465221267488),(176,981871590654828571),(177,132505849249937),(178,12214255649),(179,123314123386407214983577672),(180,8301962676949265670166),(181,75264487753124317776781336),(182,614090803521236674389535227934),(183,1085497267803455645),(184,74962256072996693952176176),(185,916185044938048404438043287579),(187,123709554942097),(192,80273610948643),(197,66528037625888),(198,94018043199622),(199,98416089710726),(200,124804368777350),(201,792374110107909430037184716818),(202,14905419600110310195234),(203,92918531571846),(204,1085481322132488208),(206,1121528264047124661),(208,194620672491619),(210,30790016876566),(212,13208413748962376736809),(216,8265069148673967128607),(217,1044962120432017577),(218,53175245827228865514298202925385760774),(226,127007485771918),(230,8080619703639388446734),(231,409871000759697439),(232,9039890947661952901162),(233,508963939007791136),(234,132506250911775),(235,16106528792),(244,10994736881380184383498),(245,132504574460018),(246,1058472916629209118),(247,282266651374322586111426314255),(248,8892344073296969728031),(252,2066251526631850197006),(256,8892262990909343531039),(257,8523328057208417288223),(258,1058470170803470504),(260,8486434619644103827553),(261,1450157),(262,16711524466),(273,517972787999858726),(275,508966138500579360),(278,136351656583200),(280,10604478497),(283,175937698529312),(284,1288047087694594065),(285,792356587435848585646619344928),(286,101716705247376),(289,1085494517078352041),(294,3724613747799689189566023328765101580881223707),(295,1040455772629549190),(299,122404993754203550075928582),(300,12483739679),(301,34456525915544701768908806),(302,1058466323184025754),(303,5829680087379646611486),(304,1787947744971800582),(305,91584174453979592094113806),(306,74962293047573826940092531),(307,614091105789594076691970572403),(315,118761551487090),(317,986403772416917535),(318,16711876722),(319,1117024661197520928),(321,1823976541990764550),(322,72543149883977557050908698),(331,136904634540239),(332,1085487916451250203),(333,1121523866068074712),(334,1080966169043075104),(335,2292159902540304541788658442051618),(336,134152364900451),(337,53330005327897),(344,166042362265635),(350,886435798775119776134854410298),(351,1121528812863611038),(352,9187577553474769535182),(353,15503917263),(354,175925618802705),(359,16711647346),(362,8265069139323823317018),(368,4026990624),(369,132506252435667),(370,517972784979329043),(372,120408737988662),(379,1080966175754780784),(381,18777495623497251004816663595966521369),(395,175925887434800),(396,175925887434784),(398,175925618933792),(399,490934144315301922),(401,129207717552242),(402,1441184320109912089),(406,4169414564054086975519),(408,8855364999162297057311),(414,1468216364308684806),(415,16321753051493542756696070),(417,1121523315976560841),(422,15033884705),(425,270246216292581401),(430,1008908577018429472),(431,1049465171511754958),(433,129207314800754),(434,15772434605),(435,62128917250080),(436,337599989369241582996095479082180944322586),(438,68462706006797076615730129181815881760),(439,409868250168680467),(440,62129386749984),(444,2211005499581924213504224828604426),(446,9150598473838242267152),(449,11807001703885046210592),(452,265738768441663502),(454,247603725516224686323537100806),(457,127007485337632),(462,436892599731879950),(465,3758358545),(467,9664077848),(471,355814609279770649),(472,183623744045070),(473,183623744012302),(474,124259512238194),(476,136347495178271),(477,100954161428932486692036622),(479,53332488683552),(482,136904701501644),(491,7584153648),(496,96722330548270654896406560),(497,9150666037732418633760),(498,819698566112215071),(500,63779392602162),(501,284758551601791832739608313890),(502,1121528813870317737),(503,128657893703713),(505,14295916658),(508,14698569842),(511,166033839407118),(512,132506923622607),(514,112443752355270242096021554),(516,113652751966364216383176756),(525,1058472919918100594),(526,1058470171944542378),(527,9150666024533581103135),(529,127007485706263),(537,517972787932479526),(544,9150512881256066441231),(546,1121516167875862643),(547,16175161405),(548,136904298930380),(549,1841990940500246534),(556,1035928528602734689),(558,122414291183437625738649622),(561,1008919579853389968),(564,132506990682226),(565,120410617364555),(569,1080966175620202557),(572,16712081522),(574,6510305309),(575,12987052816778052313120),(578,56628540162062),(579,15032655903),(581,123698749366295),(582,91282533294887400533901326),(590,1085493969134747762),(591,129208120270962),(592,15705358563),(593,15436898419),(594,15705333875),(607,10670751777),(611,66196436612234760943820814),(612,9187523510829668040902),(622,247603725516224686324409581583),(623,13282196226605859799080),(632,1121528812863414350),(633,1017933924792713330),(634,1396182411850997810),(652,5302173727),(653,1058456975187476648),(656,132506923573362),(660,1121523865061081256),(662,1472695771055865862),(663,202317723697256),(664,1657386792527921200),(665,202317723697200),(666,202317723664432),(667,58830449360938),(669,11437233557518913028111),(671,1117025214511390835),(677,134705409843314),(678,134705409581170),(680,136904298848289),(681,8855274910680699306016),(682,134155586650226),(683,134154512908402),(684,29922832695026112912244742),(685,124258908258418),(689,33853944681719847509622818),(690,409860003831472142),(691,16712114290),(693,9187564043223428407410),(694,16443416690),(704,132502762274846),(706,1693419988130136120),(708,594278926303651131075139551264),(710,131952066560054),(711,1630362445917470779),(713,1121523864255914168),(715,2150183024433192946639856491315210),(722,2170465433432160301288859185176594),(724,573055446647536724749984978595671617896482),(725,8855491060922825105507),(727,270233571908861969),(728,127243907139973097386860582),(730,16711041085),(732,1751918947952836614),(733,1058472916696588402),(734,1769933346462318598),(735,30226576990133590396829724),(736,14315123789751604543522),(737,2312442301262406305528384630046738),(740,15089887040847405711394),(741,3449143),(742,136896848994336),(743,3514655),(744,3547451),(746,3186959),(747,1441214006856777753),(748,113263322300587),(749,3186967),(752,3383583),(753,115462613950599),(758,91282533294887394091450382),(759,14647165183078376472610),(760,14794739135668052885538),(764,50180425894264476946820392258879422498),(766,11031603344631304355874),(769,14905446625006609326090),(770,10604380193),(771,931042139757982528365619109949),(772,31133529438102815655477258),(774,123709554925713),(775,508963935719047182),(776,2312459644815663563120083932020767),(779,901329760518984575620118863948),(780,4126125166018348756271647798104106132606124066),(783,1116992771199328279),(784,3547447),(786,8855148803290304872478),(788,50180385232885341968700090921890496518),(791,247606446115881701997610811420),(793,1823976542863245327),(795,127007821758663),(799,3547457),(800,30790016974870),(804,14351814606019314769930),(810,15975330746489054158865),(811,80273610948709),(813,3481935),(814,3514703),(818,132506386399347),(819,16174973073),(821,130869909538289826031460366),(822,1747458235386396716),(823,3514715),(825,1035908187906162790),(827,66526359519264),(831,4169432588352093552672),(832,32989308665882),(834,1080944184179867760),(839,3449191),(846,129207314800794),(847,3416427),(848,136905372819570),(849,3481963),(850,145657469609199642671983077534381105168402),(854,1085496717980704954),(858,450639494108667310295430193177),(859,43432857034778),(860,66528037625904),(861,143617366974359995321851920390),(862,279804675603051006811550515228),(864,16617317561419300461217300369379508230),(865,931005871429744064899861381174),(866,4026925088),(867,32438814507037),(872,1053922586415644778),(875,1062974317032202355),(876,119856365101171),(878,8855473083357954768918),(879,424),(880,9150666053128802877545),(882,886437612163849164542370693178),(883,420),(886,98968060395688),(902,413),(906,1080977169931173903),(910,11437499269896189689875),(922,1441184320109936669),(932,132506923524303),(935,16376537293),(951,837749804301860922),(953,132506923581613),(955,927821796849270862),(959,4125801216374089959042716460785138797541392418),(962,1441218404903288849),(998,2176968032515577339926),(1019,1116979575516766238),(1024,17594266599438),(1028,2066251526631850164238),(1031,3357573164031870754841),(1033,16712040562),(1035,15100780689),(1038,1639370194860736556),(1041,196819561537571),(1044,11437526324480443850790),(1045,202317723697169),(1048,8338901214297434013810),(1049,9150621011627119288416),(1050,1117019166458298457),(1051,1035930179346415677),(1055,770202407363797126),(1057,3449209),(1058,123157517303904),(1059,416),(1063,193520556769311),(1064,15839436914),(1065,15033679905),(1068,131957100552306),(1070,3481959),(1071,75263602214811197378969750),(1075,9187564043776405733558),(1076,132506923376816),(1077,14228775057),(1078,3547423),(1079,981903480251269235),(1080,1360143716006101034),(1083,175929444204576),(1090,1360145915297792014),(1093,1116994974383554617),(1095,1396182408629731366),(1096,1646742),(1097,1085493968262193286),(1098,1771076599854733148174),(1099,10551974489564368805902),(1100,3758489632),(1101,8855419042361449373723),(1103,127008760782983),(1105,9187564043225643262066),(1106,15168348274),(1107,3514721),(1108,508960090112852000),(1109,517946396431958042),(1111,436899193714614286),(1112,3416379),(1113,1121528814138654798),(1114,3221569574),(1115,1008886590141939808),(1116,132506923581626),(1117,75264487762128769931346074),(1119,3481903),(1120,508937546768842766),(1124,3383607),(1125,32438948806682),(1127,17594266632214),(1128,1441218405239021600),(1129,1441288232414609440),(1132,56628540211214),(1133,3547439),(1134,247724369865023502),(1135,1117015865104793657),(1139,120411020255379),(1140,14698102898),(1141,136904365719666),(1142,1040451375187173491),(1146,1504245711217672223),(1147,136904768684146),(1150,1396146123604959254),(1151,136903896277106),(1152,129207314407563),(1154,8633787858466026315806),(1155,1121528809910419486),(1156,8634112177563386011744),(1157,113254932619319),(1158,13577884589029197217822),(1159,136904298438801),(1160,1121523315439640691),(1162,3481969),(1163,127008090169494),(1164,134156526633164),(1165,15772237997),(1167,15772262570),(1168,1035951071812124711),(1169,3449203),(1170,86447346507248549999083611),(1173,5050894460773731803735194545209366),(1174,544997684231733304),(1175,1035927979517337616),(1177,972892980448223390),(1180,1612345298024710199),(1181,3416435),(1182,1360145915297710094),(1183,1117021357562339383),(1184,270242368740130830),(1185,16643465271),(1187,1121528813870399654),(1188,136904298848416),(1190,819742001720664094),(1191,132505379922124),(1193,129207784136843),(1197,96723216208173269390852128),(1199,1666461612217483314),(1200,428),(1201,132506923581610),(1203,1040455772025569414),(1205,1998909),(1207,16376537323),(1209,1441184319573041169),(1213,86446239720617418101612558),(1214,113812742258830),(1217,131955220398129),(1219,1933493),(1220,136355616759923),(1224,124259378307186),(1225,1540205),(1227,131951059501088),(1228,58827899101234),(1229,1441184319908610073),(1231,113260302041103),(1234,16711852220),(1235,16107307057),(1236,819734299099193360),(1237,43432857034774),(1240,175925887369248),(1248,15101272268),(1252,136905036890226),(1257,113813212414094),(1258,777501306705948881646967545906),(1259,136903694032953),(1263,14698586266),(1265,15101231311),(1266,16175079636),(1267,1035914779405115415),(1268,1080990366620844071),(1269,66524144861216),(1270,1103513865739141293),(1272,8855274911783164182555),(1275,120411019985010),(1276,16175161532),(1277,1657386792527921249),(1278,74962256307208068395270259),(1279,819734300642762767),(1283,8634112156672665083962),(1286,136904298872982),(1287,1999021),(1288,1053962723422486732),(1290,8855450584058294812829),(1291,124257364779122),(1294,7785453852792479875210),(1296,1121520564311597170),(1297,129207784562893),(1298,409860003831472150),(1302,1121525515335155826),(1303,53332488683545),(1305,136904365981810),(1306,202317723312173),(1310,7583760416),(1312,1121523315976634537),(1313,1121523315976364201),(1316,175929444237344),(1318,129758143275051),(1321,9150593983438795636934),(1323,32989308600346),(1325,1585329197751664672),(1326,127008090218519),(1328,30788406132753),(1329,931005871798895159290219675704),(1330,100953939941889617061920782),(1331,810742502202261534),(1332,11437499272096421175334),(1334,1116992773749678110),(1336,126450682765367),(1338,66526963761184),(1339,66526963793952),(1340,9150670538033914617971),(1341,1666466560019808338),(1342,15200626076826045120544),(1344,86446239810705903323439126),(1347,1121530462130856087),(1348,1121528264315732168),(1349,14698496027),(1350,136905037021384),(1351,14698561611),(1353,16175161525),(1360,1639371844329496620),(1361,1017933924591100018),(1363,14295646322),(1365,123708950888562),(1366,136904701657289),(1367,15033180193),(1368,127008761110663),(1369,15101272179),(1371,1121525511442636914),(1372,554653358480336185025299095566),(1374,1585320401255899168),(1376,129207314391179),(1377,1378133375638200343),(1378,127558852591715),(1379,111838108835827811588194388),(1380,8634112154473641828406),(1381,166033839439910),(1383,13318999609771288756258),(1384,8707921659766699933834),(1385,53330273763357),(1386,16174915772),(1390,66528037232672),(1391,126458334429390),(1392,1720521),(1395,16175079584),(1396,6510280736),(1398,1666466566462398514),(1399,14698102859),(1400,1639370192847331371),(1401,1121528812595118194),(1402,7583793184),(1407,9187564043226314096808),(1408,136904701452438),(1411,16711885004),(1412,6863017555619065610390),(1413,127008090022023),(1414,14563418144),(1415,11807033199946923212832),(1416,1121528813870399704),(1417,136904768413877),(1418,129207784661197),(1420,16711639221),(1421,708172432675303145588157923360),(1422,129207314784443),(1427,1121523315305275561),(1429,981884780364947479),(1430,136903694917801),(1431,16376488141),(1432,136904970150105),(1434,16376103021),(1435,136351924568121),(1437,3579064684661128249358),(1438,1121515066552057970),(1439,8043708259925788049435),(1442,432),(1444,1058470171474780360),(1445,50031738830877),(1447,9187559539076260004040),(1449,58827831918618),(1452,931005871429635980159749652510),(1453,851282596570955932),(1455,1117024661197946937),(1456,14295728242),(1457,16174973135),(1458,1288072926284996630),(1459,132506923507916),(1460,1085496717980942542),(1466,58827899101210),(1467,1058472920589369458),(1468,131951059468320),(1470,1008919576832638991),(1471,1117012560865607769),(1472,1080977170870697999),(1474,1121530463137489065),(1476,66528037576736),(1477,571996609321662447126827810930),(1479,136903694672053),(1480,16711647413),(1483,1008926726879838322),(1484,9187518994034289942662),(1486,132506923630768),(1487,32989040082969),(1489,118761148833927),(1491,1116992769656299574),(1492,136351655919633),(1493,102258474164279),(1494,16644489273),(1496,136351656050720),(1497,136350045511710),(1499,113809520967815),(1500,8043600130098720235574),(1503,1747451634491203618),(1505,517973337956999210),(1506,1819509228529131554),(1507,819754099772031030),(1509,896339319089276680710371368990),(1510,517972786523103285),(1511,132505379864764),(1512,108203325485551235583762470),(1513,14698496147),(1515,1414189110893436978),(1518,747790745615525802462866235440),(1519,10551947455322220896270),(1523,120906233092572646318964786),(1526,11142315362309506523184),(1527,927827290380279867),(1529,15101231249),(1531,123159598186640),(1533,1657391190910009447),(1534,12064621012759039246370),(1535,1121528814205984944),(1537,517972784979566618),(1538,9150620967646654177296),(1540,16711876789),(1541,16712040629),(1546,1062978719843827884),(1548,12281397278),(1549,15975961310915394265102),(1550,15772262588),(1551,129758144315435),(1552,927841589400092687),(1553,1777852),(1555,12987016787981905813536),(1557,7600896313666168094752),(1563,960732748074450556284108587042),(1564,487304290122605574901487157185215698616354),(1566,1116991675178483832),(1569,124806650757288),(1570,98967590600871),(1571,1612345298024603689),(1575,120410080764061),(1576,16711753912),(1577,1080950781651591198),(1578,11437499272096421175318),(1579,1121521114201645228),(1581,98967590600728),(1582,98967590625448),(1583,927840490828922958),(1584,1035941176207327271),(1585,1121528813870227632),(1589,1053944579600334891),(1592,1008905284121591904),(1593,183623744012319),(1596,1035883993079472151),(1597,1035858153482477591),(1598,27505239328229385457360910),(1599,1035926881885814886),(1600,287),(1601,9187564045975429071030),(1602,1117019163639873575),(1607,1771076599854733115406),(1614,126454441230369),(1617,91284894117785883143143462),(1623,129206509478058),(1625,716158662482206859),(1627,136905372737696),(1629,13872496542763753201720),(1630,24696987756),(1631,891425031574052344718489354278),(1632,767614100285683726121861111835),(1633,10551893424771143295001),(1635,132507057684680),(1636,136905641304271),(1637,503637843795665278203456558679590902759458),(1639,136905305702613),(1642,950361788171845811),(1645,15101263905),(1646,9187564043223227007144),(1647,1121528813870317781),(1648,1058470171944542394),(1649,1040448076048302222),(1652,136901546549337),(1653,50180425894265383714990096123265630242),(1655,136905372827793),(1656,492747478663925329136632426847865212829730),(1657,1121524415823708348),(1658,1010270902122921203043815292947),(1661,10551947481162623221791),(1672,1121528813870096557),(1674,1117023007769755754),(1677,1085496718316085393),(1685,1121528813870317752),(1690,1117021362931564587),(1693,12684501024),(1694,1117005969499996217),(1697,13208386729564038815799),(1698,1085462078800461854),(1700,1080992565912535083),(1701,927843788423381007),(1703,9150638968851158327395),(1707,1117005963795832910),(1711,1040455772897853591),(1714,708174246064032542235635736590),(1715,1117024664487215311),(1723,896339318646771018263444283420),(1738,131953677172766),(1744,131948911992887),(1752,1044962121640100023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2537134 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8bc13a8bfd0679 0x234453184350042 0x1b945e881a913d6 0x281c3cb888b06ba) (w 0x1efc3dc87bb0f6e 0x1b4c31a87b50eda 0x86373868f0e1a 0xf9c230837f1231)) (q (w 0x9442a285490aba 0x202c40887ab0932 0x1e8a0a7c6e71246 0xde20c4c80715ba) (w 0x69c29b82f100d2 0x9fc02a8bfb0353 0x1e845648bd118d6 0x1c341d686b30f4a))) (q (q (w 0x1a3c0c484d11046 0x1f320dbc0010dce 0x6dc12882af028e 0x53c0c4841f09a2) (w 0x46c1d6814d0042 0x45c37389230d1e 0x36422680010012 0x78c0d48af48043)) (q (w 0xeb438686b317f6 0x5cc5e881330362 0x1df43fc87f10fea 0x8448487f30f66) (w 0x248c34f80d9089a 0x1b9c42385cf0d1e 0x4004811712c2 0x8630485a48013)))) (q (q (q (w 0x266407980ef0496 0x1e4c4018d3516ea 0xec43ef40d99022 0x1d2c30683cb0882) (w 0xdac4b080310cba 0x262428381d916ce 0xc6251851712c6 0xb2c27d8aa10a6d)) (q (w 0x172435786cf080a 0x1b9c49182f105e6 0x77c0fe84fa822f 0x45c36280d90237) (w 0x14ac3c98803188e 0x1a3c40588110932 0x3663df80310dce 0x45c0e081bb0445))) (q (q (w 0x51e24c82e11132 0x2044423869f01b2 0x200c004852b0062 0x1efc000880b0f26) (w 0x168c28785328063 0x1acc57a82ef0622 0xbbc1be40d98e1a 0x364170815b0e6a)) (q (w 0x36638686350f7e 0x5c01ec03d0505 0xb2c46781330a6e 0x1b3c2028255059a) (w 0xbc417985c9032a 0x1b9c49189610b9e 0xc406c8814829b 0xb8c50840318012))))) (q (q (q (q (w 0x4ac6a5897b1312 0x49c37d83cb102e 0x1db43da89610b9e 0x53e59b82e081b3) (w 0x36603880d90011 0xe2403a83cb0e3d 0x56e00482bb0622 0x1c1424c81e319e1)) (q (w 0xf7438487070dea 0x56c44c8229044a 0xc400482f105e6 0x211c34f80710a56) (w 0xe9a038c0d90002 0xb8436282bb07ba 0x1c6018800900e2 0x36626883110a69))) (q (q (w 0x56e15d872b0e4e 0x269a0d4c87708e5 0x6a433b842d0c1a 0x56c44c870d0c6a) (w 0x75a0adc70d0d66 0x56c17086c50576 0x2400080710062 0xc60bc805c8013)) (q (w 0x1a0404c824b0d49 0x1774067405d919e 0x542de844b1502 0x25842e7828708b2) (w 0x1db43da87af0226 0x1ec407880f50f7e 0x5610084890002 0x1162038c24d184d)))) (q (q (q (w 0x9d414f40cf9746 0x222c4f588d114c6 0x1c43d780cf0f2e 0x5444d8a75085a) (w 0x1ec43df876d0f6a 0x1c3436986790c6a 0x44b0865d0b9e 0x19dc216849c802b)) (q (w 0x1682038c7bf166e 0x53c17785a30c0e 0x1ecc038889b019f 0x1c3435986d3002a) (w 0x2400087bf0f6e 0x1fb45bf8a74802b 0x62c3f4407181ee 0x1f9403880d103e2))) (q (q (w 0x400a80f70fda 0x1c600488e8802b 0x1282078c6670e1d 0x3d617484f30706) (w 0x5600a80e300e1 0x25bc2d1854b0d59 0x6646a540718a2e 0x173c099812b0472)) (q (w 0x33c3db411392c2 0x1eec38686d30d66 0x400a87bf0226 0x17243678408819f) (w 0xbbc2d780f08227 0x145c4b785a30ada 0x12844528b6281e3 0x3c60ab80f1029f)))))) (q (q (q (q (q (w 0xfcc1a5886b06d1 0x122402785e31746 0x49c1e6870e809f 0x13c3fc87931006) (w 0x1cba027c0f10212 0x1fb402787ab101e 0x33c00a80090002 0x2b440038892809f)) (q (w 0xcd44f283a514a6 0x25bc2d18ae10ada 0x82003c51700e2 0x1a417882f30132) (w 0x4cc0f18b7516a6 0x1f5c3ec87d50eea 0x258446786b70b9e 0x9dc4a74007800e))) (q (q (w 0x1c0a783c116ce 0x1e000800904b2 0x292443b80d90fad 0x18d40958b810d6e) (w 0x4cc038c70d0d66 0x10b433b40f19902 0x1c00080f082af 0x3c600a80cf009e)) (q (w 0x173c09980610411 0x402780f112c2 0x2aac3fa415b802a 0x2aac0c587f082f3) (w 0x56c46780bd02f2 0x13c00380090002 0x13e0788015019e 0x107a057cbad015d)))) (q (q (q (w 0x54003804f045a 0x63c1da4007819e 0x2a8c01b83f90bc6 0x5543a484a1009f) (w 0x4cc0388108819f 0x13a038c9610b9e 0x14403885e30322 0xfe447480a908c2)) (q (w 0x540048001019e 0x57406f404f800e 0x118417783850a02 0x13cc4fb88d10942) (w 0x1c30f83f905d2 0x2f438686350012 0x54000804f119e 0x3272004c487000f))) (q (q (w 0x600080070256 0x14d200ac3b9000d 0x1254216892d062a 0x42c027c4d10296) (w 0x75438686b30256 0x1c0048001002a 0x87c22386c48003 0x42708007973a)) (q (w 0x5628b8cee8013 0x1465838cdf0669 0x267c05182630435 0x302c6228d1102fe) (w 0x148c1d5821f038e 0x2ab4028833318c6 0x44a381a30256 0x337a004c009094a))))) (q (q (q (q (w 0x24028c667087e 0xd8466340098002 0x159c47b8bf70b3a 0x1534584407189c2) (w 0x400480708147 0x199c21f88a280e3 0x26000800900e2 0x19aa038c2a716f1)) (q (w 0x1af2054c8db0242 0x1db43dd871b0006 0x2a1a001c0750f6a 0xcdc43784290ae2) (w 0x33ec2f3865b0766 0x12bc2bc88af0006 0x78c647400380ea 0xdc411582fb01ba))) (q (q (w 0x1c843f481f303a6 0x1ec43bc87e30022 0x2e3c59380750006 0x19fc2e481668007) (w 0x10dc21882b70566 0x74c1b8822b03e6 0x1f6c3ba871f18be 0x2c9c00187d10faa)) (q (w 0x21dc6b24003971e 0x31cc32f863f10da 0x1b04427401180ea 0x1bc2f088a71502) (w 0x7e431a863d00d2 0x2cfc38f822b10ee 0xe6c00887db0eea 0x15c44378335066e)))) (q (q (q (w 0x133c2cc8591054e 0x23b409580030952 0xdac60f8c7c8007 0x3408e822b0a3e) (w 0x1f8406887f518e2 0xc5be87b30fa6 0xe0958b27171e 0x4ac44d8b811675)) (q (w 0x33ac3578af08023 0x1a43ba871f01f2 0x7fc0548d4b00ea 0x292465e84a904e6) (w 0x4411581d310ee 0x24545408b070736 0x19f431f88db10da 0x10b4095884f0d06))) (q (q (w 0x31f428e8a4c8023 0x2c1c006811d0456 0x1f8406887f516fa 0xc00887b30fa6) (w 0x96414384af0256 0xc72001c0010012 0x1ac3f9400d846a 0x1f843fa8cfb0c22)) (q (w 0x1ecc3be87ef0fa6 0x9f2035c287095e 0x12bc143806b0022 0xbbc1a987228023) (w 0x1ae068879f059e 0x440358b0d04f9 0x36155800c8023 0x400480030021))))))) (q (q (q (q (q (q (w 0x16e419d88f48007 0x2af406d86170d52 0x19e42e7865d0d3e 0x25841b9884706de) (w 0x1ebc50387b90e1a 0x172004c76d0f6e 0x1a7c0a38c47022e 0x1b9c42384990d1e)) (q (w 0x1f5c3ea87750fb2 0x3dc35b80010af2 0x128c2958b690012 0x26000800308f2) (w 0x163c125839d0ac5 0x2d142e8807517ae 0x311c08b86c50236 0x2da43f38499028e))) (q (q (w 0x1de43d8852b0af2 0x1a3c25187d10fc6 0x211c34f87e50dce 0xe00480030002) (w 0x2607980ef0c11 0xe000800308f1 0x1372008c1cf0661 0x266c05f810f05e6)) (q (w 0x159431a871f1492 0x1f6c3ba870d144a 0xc19880110faa 0x1f4419687e88023) (w 0xc00887790fc6 0x3ac583827c8007 0xc06882d48023 0x17604183668007)))) (q (q (q (w 0xcdc48d82430a35 0x197c1d88c7306d6 0x2e74589821f0cd6 0x1ae270876d0f6a) (w 0x2041c385160d 0x1ebc0958d4b00d6 0x131c20c8b1080d7 0x33e25284c3066e)) (q (w 0x1ebc0958d4b09c2 0x3372035c06b0002 0x15ac2b3820d170a 0x1ae000806b01b7) (w 0x213c29a8c5719d1 0xbec34186bf03e6 0x414115871b0cd6 0x1db43da812b1a96))) (q (q (w 0x427b87bb0f5e 0x132206ec00300d6 0x14d419b842d099e 0x1a0c35f8c73109e) (w 0x352c115866b0cbe 0x1ebc3b687b50256 0x1eec00080dd094a 0x2a206ec00300d6)) (q (w 0x296c3418d4b0456 0x1ed4095827d085a 0x403587bb01ba 0x10b46d8406b8006) (w 0x1a0c639884f066e 0x18fc11b40dd8cbe 0x145c5ce821f01ba 0xc2708075019e))))) (q (q (q (q (w 0x2a2c02d40df8002 0x2cc2168b07074a 0x4001812b01be 0x82c11f405b80d6) (w 0x310c1c8891a80d7 0x2c2c4738b8f0322 0x97206fc4e91662 0x4cc05e80e31602)) (q (w 0x3741f8886d16ca 0x40018075039a 0x3c50e81cc81bb 0x2e3c58a8365040a) (w 0x139c2748b3101be 0x4001807501ba 0x11401a828481bb 0x119c4f8817d0092))) (q (q (w 0x35243428387020e 0x357c42f40358256 0x183c21682a70346 0xd411581d306e2) (w 0x2a245218ab100d6 0x73400183fb0002 0xc03a84cf09ce 0x402d80dd094a)) (q (w 0x130c20c829a806b 0x3742528035039a 0xd6000800300ea 0x2cc41b28b8f18bd) (w 0x6ca022c4e901be 0x317c62b851d0b26 0xe44233891b0dae 0x20c5e940499626)))) (q (q (q (w 0x290c102406b91ce 0x1ac3bb83910092 0x116022812d1626 0x2e442d1852718bd) (w 0x290c3ed8a891a76 0x1142528aad094a 0xc000805b006a 0x1161fc827a806b)) (q (w 0x8141c28b7704f9 0x12624f8a431442 0x11600180350089 0x143c58984cf044d) (w 0xb3c4098c5f05de 0x1f6c2b38b85041a 0x401a804501b6 0x38c0b186fa806b))) (q (q (w 0x1db43da86b7024e 0xbbc4d28bce808b 0x28bc195847a80b7 0xcfc21686750252) (w 0xcdc00f84290896 0x484233836b11ea 0x3bc05e82250442 0x236c07180e701e6)) (q (w 0xe241ce86350cba 0x25845a286b71356 0x114143844d0e1a 0x4a2022c00300ea) (w 0x8843ff872b0186 0x4841c4822b044a 0x236c03a86b71356 0xcc43868b450c6a)))))) (q (q (q (q (q (w 0x35453d4045808a 0x2c1c3ec874f0932 0x128c3d780b31172 0x1a7c37389230fae) (w 0x20e0018001108e 0x4a40ca8257119d 0x1a415b82f105e6 0x28f457a871f00de)) (q (w 0x18d43ba87d500aa 0x20c3ed87af0e1a 0xb02022c035008a 0x20e1fc856711fe) (w 0xd400180450002 0x1ac5608196806b 0x87c3818ab902de 0x2e7400a8517025a))) (q (q (w 0x2df406784e11172 0x427087d30256 0x22da022c0350006 0x119439f83fb1582) (w 0x2072035c0e301ce 0x14cc58386af0736 0xacc15b85990b92 0x22540fc81db054e)) (q (w 0x1afc3be812d00d6 0x13dc3f7822b0152 0x2c542878a8c80d7 0x133c27380df0a62) (w 0x8ac05486bf00d6 0x30c1c6406b8fde 0xadc17980f301de 0x250444a8c8f0566)))) (q (q (q (w 0x1ac3f981e30b12 0x4ac5be822b0e46 0x1143fa87ef0efa 0xd43d980030002) (w 0x1ae19687f4808b 0x1adc3f9890902e5 0x248c25187b31172 0xc03587d30dce)) (q (w 0x1a7c3e987ef0efa 0x11601a8045108e 0x8ac0f1896b1281 0x1243f9856716fa) (w 0x1ecc09580db0fea 0x401a80450106 0xd612c80038006 0x1c34359836d0d89))) (q (q (w 0x68c1f3892a808b 0x2c042658421017a 0x2d6a024c4e7068a 0x105c28f8595023e) (w 0x15c44d289df07e2 0x2ab4035c335151a 0x20e58a8b07162a 0x23d2061ccfb1655)) (q (w 0x18da067c33715de 0x356212842907e2 0x376161843f19c5 0x4ca06fc55d07d1) (w 0x173c04c826f03de 0x25845a98b75119e 0x324296833c81cf 0x9240ac40eb8196))))) (q (q (q (q (w 0x200414a806f04a6 0x96a078c6e70b96 0x1bc14a829304da 0x180a079c039035a) (w 0x236401f81f50506 0x324065812f090a 0x4c40798134807f 0x2cd2079c86d0c42)) (q (w 0x114c1f484fd0aba 0x3de423869f08a2 0x92c5e6845505b5 0xb9207ccb450ba2) (w 0x3e40ca860901f6 0x2f0c27f851106ee 0x1a7c3b487a11592 0x1e8c0d781a7108e))) (q (q (w 0x125c547853681f3 0x4160f184f307f2 0x41e21682c31069 0x28ca06ec44501b9) (w 0x14da084c8eb19aa 0x248c2a483e708d6 0xf445b3410b8dce 0x314c4cf85ec8237)) (q (w 0x1d8c3fb892c823b 0x1d9c3af828714da 0xe0a08fc0010eb6 0x47c386863510a6) (w 0x338208fc0010ece 0x15c3d941298946 0x62431084f480af 0x15c1288287168a)))) (q (q (q (w 0x15e09480a5050e 0x142403b850f1055 0x5c01d81d90baa 0x23644388295186e) (w 0xeb41158877035a 0x1c34359863504a2 0x5445a2862111b6 0x200c3f688151016)) (q (w 0x15c3df87f90f26 0x15e25180010252 0x22e402b80a50279 0x16c431c40578946) (w 0x1344143888b10ee 0x1eec05281ad0f7e 0x44a02bc0570f6e 0x1b4c11a822f05e2))) (q (q (w 0xabc38689eb05c2 0x4a600585528227 0xabc56e812d96f2 0x47e052811f02a3) (w 0x5c578882b00ed 0x17bc14a85d50d56 0xbcc16581e1186e 0x1acc53e88db0c42)) (q (w 0x236445a82ab0552 0x28f43868b4504fe 0xeb4000822b050e 0x2abc40a88030f26) (w 0x47c3fc880b190a 0x4f202bc28700ae 0x15c08f87f9155e 0x21443338b9680af)))))))) (q (q (q (q (q (q (q (w 0x2c402b40778a2e 0x12e42678006823f 0x202c64286e70d1e 0x22e424b8287023e) (w 0x1cc2003c0a500ae 0x189417a842d0c1a 0x2c43b182e1125a 0x1c1438a6d0ebe)) (q (w 0x1d8a02bc0010ea6 0x336c216892d0236 0x15c1438a6d0ebe 0x4e202bc001000e) (w 0x47e157811b82ae 0x47c1578add0aa5 0x1c38686350706 0x11a202bc0a500ae))) (q (q (w 0x234a08fc8b90946 0x2054143822b014a 0x4f602b870d0c6a 0x14ac27b8d15023d) (w 0x1e003813d00ae 0x16642ca8aed06bd 0x47e037862880af 0x2d3a09ec287061d)) (q (w 0x165a0aac445160e 0x1edc46c88710076 0x288c0aa41578eda 0x1c2518ce102b7) (w 0x12b4253854482bb 0x5ac26783d682c7 0x175c51e822b050e 0x29a20b3c70d0c6a)))) (q (q (q (w 0x1eec0b5c9e91b42 0x2d14310828702ce 0x59e05280070022 0x336c22483d30c09) (w 0x2cbc224827c82df 0xaa40ab41798ace 0xa741158af5001a 0x1c3431a87b50f76)) (q (w 0x15a0abcb4511b6 0x248c51e82a70886 0x55c128816b0dce 0x59c27b828702ba) (w 0x2940038b450c42 0x15e003816702f2 0x8c20abc1751291 0x288c459415d921e))) (q (q (w 0xf044594167875a 0xcc02b416b875a 0x1e02b80070d42 0x25343b180a51479) (w 0x1efa019c2870ece 0x269c0b840578112 0xcc14381290fea 0x2b74157800700ca)) (q (w 0xaa417985a88113 0x28f457a86e70556 0x1e4c40188150253 0x12bc27b808902e3) (w 0x22602b8251000e 0x2b742a98ab30271 0x1c0328033055e 0x15c12881710112))))) (q (q (q (q (w 0x29400384af09ee 0xaa41108cca8067 0x1d2c39a8ad30556 0x18d425784f70292) (w 0x1b9c49181630e1a 0x2c43fc879304a2 0x15e019800701a6 0x2263df80b10065)) (q (w 0x2d9c17a8177161d 0x1d9c0a489890e96 0x22438686350706 0x1c032828700ae) (w 0x2e2a019c0a50066 0x127c01680530b76 0xa1c003806503da 0x12403540338066))) (q (q (w 0x1260038033160e 0xcd2029cb071811 0x2b4202bcb07165a 0x14741c285a31202) (w 0x20c24b804880cb 0x1c6a024c0070066 0x122035c7bb0bae 0x1c2a024c13d00ca)) (q (w 0xa9c09640658016 0x15c4267859513f6 0x147458383350536 0x22638686b30a1e) (w 0x244404483651829 0x130c0e485928113 0x4f2069c4e9098a 0x12401980070112)))) (q (q (q (w 0x15cc59780528113 0x2c1c476805680a7 0x1ac128895e80af 0x310c02b851d00d7) (w 0x1b9c31a892300a6 0x125c00380330e1a 0x248c28f806a80a7 0x1c3437380530c6a)) (q (w 0x14e0248089092e 0x1fbc3fa82510251 0x13dc02987b30efa 0xcc0038579095e) (w 0x10b4574884480a7 0x2e7400a823d1a56 0xa1c02984e101da 0x5605280070066))) (q (q (w 0x81426683b70729 0x34c604800f188a 0x147460a400f8892 0x3e1b28083001e) (w 0x30244c3851d0891 0x12402b40539886 0xb82024c0070066 0x13a42218599054e)) (q (w 0x14c0248c1d05de 0x1c0198015001e 0x27b4294400f814a 0x1124076819b141e) (w 0xa1c0198015001e 0x541d2891a802b 0x2eac51e400f801e 0xaa43bf40158f76)))))) (q (q (q (q (q (w 0x12651e8af5001a 0xa1c0038a2d0065 0x16ac4034007801e 0x18d446889d4801f) (w 0x1c5a285d10e1a 0x94c5f3403384a2 0x64029c1590be2 0xaa40928acb03ee)) (q (w 0x6b426884d51492 0xaf43dc87bb053a 0x1db43da87b7140e 0x236c3868635050e) (w 0x1b9c491868f168a 0x1c3944057800e 0x1c3431a880d0bae 0xc44534406b800e))) (q (q (w 0x9444cc81ad17da 0x20c08a88068107 0x944035899905de 0x236c38686b300ae) (w 0x15e0528b450c42 0x1682035c1850561 0x8ac4ad408983a2 0xa1c11640d3901a)) (q (w 0x27ac00589a6822b 0xbd408a8747102a 0x2032092c28704fe 0x58c38686350092) (w 0x1ac373892304a2 0x167a024cb4511b6 0x143c2dc809f01be 0x170429981ab0072)))) (q (q (q (w 0x8ac0068acb110a 0x58c38686b30c6a 0x236c03586e71246 0xbbc60181e3168a) (w 0x9444cc82f305e2 0x3dc08683be8073 0x12941a188bb0fd2 0x4dc032409f81c6)) (q (w 0x1fd43a3809f0fb6 0x266417782f50072 0x15e402481e31806 0x2d1446d84af024a) (w 0x269c4f5406584a2 0xe43a388150062 0x9fc06982ef05ea 0x27e3868635050e))) (q (q (w 0xc43f487150775 0xbd43a3808902ae 0x78c4cc803905de 0x19404f85790092) (w 0x258432e8057095e 0x54128813d000e 0x9e45c84031814a 0xa1c01cc8eb0212)) (q (w 0x274c1e240498062 0x29400a40578692 0x1b840898810802b 0x2f72032c7fd0f0e) (w 0xc456e80650456 0x1c5a288db002a 0x1940a8881480cb 0x2940008287009a))))) (q (q (q (q (w 0x2b7405b87f880cb 0x2d1446d806b0456 0x19425780150e1a 0x2d7c096876280cb) (w 0x294000828700ca 0x1b14154831e80cb 0xe7c4e482ef05c2 0x35242c784ff0a1e)) (q (w 0x1a7c03585cd101a 0x545a2884711b6 0x22602484970062 0x1d8a04fc00700ca) (w 0x22d205bc75b00ba 0x91c18f83170512 0x27241778bd7030e 0x1a7c2c7850f073e))) (q (q (w 0x211c29b86350ba2 0xfbc0f1870d168a 0x1940248497013e 0x5600a8031000e) (w 0x18d44698bf3134d 0xc414388590e1a 0x1c0448007002a 0x176c0664015814a)) (q (w 0x401982f30b82 0x2d14310888f003a 0x19da00ec2510c82 0x1263b380318fee) (w 0x1d9c1438a6d0061 0x43ad88530002 0x4dc1ee86f28063 0x236c01883cb0eae)))) (q (q (q (w 0x1d4c3b081e3168a 0xc600a8001000e 0x1edc31781ad1051 0x24ba032c76d0f6a) (w 0xa1c0328a690016 0xabc17083a30062 0x8941108b450c42 0x1bea032c11913d6)) (q (w 0x2f413340898016 0xc4032808918aa 0xbbc5a286210746 0x1294157801505c2) (w 0x2ec39c4065800e 0x7204fc76d0f6a 0x300c3a08733012e 0x27c17a82f118aa))) (q (q (w 0x2ba403e8439086a 0xb84003806507c2 0x18d44b088a7055e 0x8845a286210e1a) (w 0x5200ec9eb044a 0x74032c007029e 0x1c0405c85a280fb 0x2c27987090dfe)) (q (w 0x1f40188007050e 0x211c34f80070942 0xe8c00e808905de 0x1f615782e10062) (w 0x1c241ad8ac50b1d 0x2f3c28784e307b6 0x2d84044807d0b46 0x1a7c1d18031000e))))))) (q (q (q (q (q (q (w 0x5417082ef108e 0x24f203ec01d055e 0x61c1378bbf00da 0x12a404f81030132) (w 0x30ac1f38293111e 0x3d441881ad0b62 0x1c250883700ca 0x229c33782e10dce)) (q (w 0x2d1431088db12c2 0x10b44f582250442 0x1f41f08677086a 0x54157870d0c6a) (w 0x35da032c01d050e 0x27c17a8745020a 0x19408685a30a1e 0x1f41f08677086a))) (q (q (w 0x88411282ef003a 0xb8445386350d3e 0x2584386884713d6 0x761578007050e) (w 0xa1c0058ba90e1d 0x7aa032c01d0062 0xb8438782ef07b6 0xa643f6406d8746)) (q (w 0x2d2c0198b0f16ea 0x18d4032874b05ea 0x1efc4088d350e1a 0x540038287003a) (w 0x163c12282a0803b 0x1674177850f1332 0x29400e40658b42 0x46c1ee86f0803b)))) (q (q (q (w 0xe8c31a81450e6a 0x5400e80310e1a 0x104c091407d855e 0x1d2c0ba813913ca) (w 0x300c17782f501c6 0x5400e80310066 0x1c03e88110f7e 0x744a1806c803b)) (q (w 0x76052801500fa 0x137a018c2490c5d 0x8940184033959e 0xb8444c828f03f6) (w 0x21c2018cb450c42 0x30e2036c1dd0442 0xb8444c803105f2 0x542958a070c32))) (q (q (w 0x6b43da876d0af2 0x1b437389230d1e 0x1edc00e8b4511b6 0xe403ec0070f72) (w 0x7400382870942 0x148c58383ec8113 0x23da04fcc8315fe 0x138404f84a5161a)) (q (w 0x1c14387b30112 0xe5a044c01d002a 0x16c02583cf065e 0x3ec48387e51966) (w 0x84c5e288ab036a 0x1c1c3a182f1041e 0x60c0d681ab017a 0xe8c39a82e11132))))) (q (q (q (q (w 0x18d40768a6918aa 0x188443688db0e1a 0x248c1288163168a 0x7404480150dce) (w 0x20c394405b800e 0xab45a2862111b6 0x16c041c2ad0e4e 0x128401c8089000e)) (q (w 0x16e00e8007050e 0x10b457480650fe5 0x27c252856711ee 0x211c34f805b09c2) (w 0x5400382870112 0xf74383405b803a 0x5453482c5035a 0x1884386863500b6))) (q (q (w 0x1f4041807d168a 0xa1c2508039000e 0x219a003c01d000e 0x1c27083d10892) (w 0x7400a828700b6 0x1cd439b4007814a 0x1acc06c4015975a 0x1e8c386827f147a)) (q (w 0x1d7c027834c803b 0x1e9a01cc7630ece 0x13e0038165045a 0x43b18bb31479) (w 0xe202dc04f061a 0x16c186870d0d66 0x1d9a01cc001009e 0x1d6c00387510412)))) (q (q (q (w 0x13e00080390796 0xbbc25180a30b3d 0xa9c36288b90a2e 0xa437983a30452) (w 0x1164027802700fe 0x1d9c01c83cb0eb6 0x9e00080070ea2 0x13c030807f0919)) (q (w 0xf2c3ad8459004e 0x1d443b38b4511b6 0x9e01c8001000e 0xa63d58ba714e9) (w 0xa43cf808d0029 0x1c38686350f2e 0xd3200ac027061a 0x540b280390796))) (q (q (w 0x15f41eb4015800e 0xb2c34481a10a8a 0x236c49185f90b92 0x1b9c17882f30572) (w 0x8ac57a8a3d168a 0x9c2008762804f 0x1d343ae84f703da 0x1d9c3a98007095e)) (q (w 0x29a013c001002a 0x2bd451e88db05e2 0x1d8c014c22b168a 0x78c3ae874d095e) (w 0xe4c00a40398ec2 0x13c1e5875a809f 0x1c00a80270072 0x214c00ac0010ea6)))))) (q (q (q (q (q (w 0x1e7a00ac015011e 0x541868007009e 0x1c0578796804f 0x5418680270073) (w 0x560038015097e 0x49c37d83c302a9 0x543b687b50ea6 0x33840ad8014804f)) (q (w 0x173400a404f8946 0x2adc5868b3c80fb 0x13c03e87f505ee 0x1fe00a830f033a) (w 0xe046578b99107d 0x20e03d83c501ba 0x22600a830f010a 0xe041e2408f80fe))) (q (q (w 0x127c5218a21040a 0x54187807f011e 0x23e17a8af480ff 0x28e00a829700fd) (w 0x21403d40898112 0x35a03dc015061e 0x1fc051807b0112 0x1ec2a8885300f7)) (q (w 0x1b34202407b802a 0x1bc03486330d76 0x15449d827300ff 0x1dbc04a884715ea) (w 0x1db43da8a07053a 0x3f403d8579000e 0xdc1878015010a 0x78c04a80208113)))) (q (q (q (w 0x21ac38480130e0a 0x18c034806b00be 0xe2446d82f105e6 0x1c5a28af5147a) (w 0xdc04280fd0456 0x5403d8ccf061e 0x264c5e540138112 0x4c34f82ef0ea6)) (q (w 0x3f403d884715ea 0xdc1878015010a 0x65426a83d68027 0x1c3435981530c66) (w 0x233c05f87288043 0x22612a80ef16a6 0x9cc179802100bd 0x8ac57a8a3d0712))) (q (q (w 0x865a288db000e 0x51c050814d05b1 0x3524406800f1136 0x22401087ff100e) (w 0x22c434f88db00d6 0x542bc8847168a 0x86009802700f6 0xddc2e48cf50c11)) (q (w 0x9cc17981a71276 0x1b1445a88470a6e 0x1d8411581e31132 0x1d8c3af89050eb2) (w 0x9c010874d0eba 0x4c03d80150af2 0xbc417980088027 0x2bd40f180e7116a))))) (q (q (q (q (w 0x19cc0c086570456 0x2a8c07e86d10ede 0x540428007006e 0x17343dd40098942) (w 0x226c4654021802a 0x23ac12285cd1a92 0x5400480210942 0x26009807b061e)) (q (w 0x4c00485cd0ec5 0x18402b4009802a 0x1ed43dd80550027 0x545a288db00d6) (w 0x8ac00983888043 0x54042803701fa 0x54c10180868027 0x1acc25780070456))) (q (q (w 0x80c3f440278e1a 0x1ac0108013004e 0x1ec0048b4511b6 0x2043b04013861e) (w 0x1d4c3a6875d0ec6 0x1c00484af0026 0x2840a6400980f6 0x2d1446d81e30932)) (q (w 0x154442980088027 0x59c004c009002a 0xd72010c0150946 0x5400482bf085a) (w 0xde216815e804f 0x540048b0d057d 0x5cc0098a5680bf 0x1df43f88909028e)))) (q (q (q (w 0xdc0f1805f0fde 0x15e4423869f1276 0x2415f80210a56 0x2c6a01bc027002a) (w 0x173c0048037079e 0x2dd2010c02112c2 0x1fc406881470026 0x8402f87ef0efa)) (q (w 0x14ac2bc88470d3e 0xdc01380150012 0x344466485a68027 0x251c5218c450a4a) (w 0x1384589816b094a 0x2418780150026 0x540b580088027 0x12844c88af28043))) (q (q (w 0x5415f83610042 0xc3a010c0130012 0x54004802101b6 0x17c3ad40138026) (w 0x2600483cb0026 0x54004855110a6 0x1c60c87968013 0x1e72009c0090256)) (q (w 0x1cdc07c836b0096 0x8ac36388b50a6e 0x1e9c5648c6b0f4a 0x22010c009000e) (w 0x4c0278021061a 0x1c03e858c8027 0x1662009c0130012 0xa9c1778caf19e6))))))))) (q (q (q (q (q (q (q (q (w 0xa451e8af503b2 0x1e5c00a84af0202 0x1c3d387a10ed2 0x86004830d0026) (w 0x1e843d38c6b0051 0x12bc00387970ed2 0x2418680210026 0xeb408080b28027)) (q (w 0xc340098007002a 0x23c39b40138012 0x563cb87a7011a 0x1c00484bf0025) (w 0x1c01a87508013 0x101c2df40138012 0x1d6c115825e8043 0x4c00480030ec6))) (q (q (w 0x28f44eb83d68007 0x2e243d581010456 0x112009c0070f4e 0x9e1158b890f26) (w 0x504001830d0025 0x52001c003000e 0x1d8a009c003000e 0x43b3875f0316)) (q (w 0xcd40388c50802b 0x2458a8449142a 0x1d4a01bc003121e 0x472022c0090662) (w 0x267c0228389006e 0x128c001890f134e 0x2400a86df117e 0xbd41968730806f)))) (q (q (q (w 0x8ac57a815317de 0xbdc03580450097 0x1b7c48a88bf006e 0x16d44cb40378012) (w 0xbda027c003121e 0x1ac022804f0096 0x5436f8915117e 0xe2201bc0370012)) (q (w 0x11400489a7133e 0x1adc5f78af48097 0x12c487816105ee 0x5400480450006) (w 0x12cc1d94037806e 0x243c4cf890d07fe 0x8ac57a82f50e62 0xdc3af87570ec6))) (q (q (w 0x245445f865b008a 0x2400180150dbe 0x1c4200ac013061a 0x6f410d899f121e) (w 0x1b7c45f8009021e 0x272201bca3d0456 0x14cc28780371996 0xbd417981e30596)) (q (w 0x54c01482ef05e2 0x8ac022806b15ea 0x542578003000e 0x1b7c45f89150af2) (w 0xc3402d86e71246 0x243c60d40158026 0x2d143b18b8105ee 0x16c00a830d0012))))) (q (q (q (q (w 0x214c001c0030026 0x52c5d980468027 0x4c00080030456 0x1c0018165061a) (w 0x5940008d94802b 0x5600a80070006 0xc00a815d0025 0x4c30280028027)) (q (w 0x2ba2001c003004a 0xc1ee875b0fee 0x2ecc1d140138002 0x16400080130de6) (w 0x4e00480348003 0x5622184f10005 0x1e6a014c2e30005 0x2400387970186))) (q (q (w 0xd428c8014806b 0x10a419b89610b9e 0x110c0048169017a 0x283401480010026) (w 0x240008169017a 0x160448340138026 0x4e00980010006 0x241c47b8d111845)) (q (w 0x32dc429401589c2 0xc00080130296 0x4e15a831e8003 0x1cdc5d683250e31) (w 0x1e5c38686350016 0x41868001000e 0x29dc23f80208053 0x19e41ce897314ea)))) (q (q (q (w 0x1c3403382290c6a 0x1e7c3cd87ab0df2 0x2400387970f42 0x42268029061a) (w 0xbbc4fc8a648043 0x2c37c8b0f00ce 0x11f431a865b0e6e 0x1e6c3ce870d0dbe)) (q (w 0x400480070f3e 0x418680210006 0x418680388013 0x400384bf0012) (w 0xe7c18f86c48013 0x31ac2c7811709fe 0x266c45c8ac90f4a 0x18d43518719021e))) (q (q (w 0x14ac251870d0dbe 0x1da43cb80250af2 0xc00480010f42 0x1384433400b800e) (w 0x40400180090016 0x2e000830d000e 0xc00586a10011 0x1a8c2b380648007)) (q (w 0x2400187a50dbe 0xc3400387970016 0xe16480018002 0x2003c2fd0001) (w 0xbb400040098222 0x8618080008017 0x2012c00303d1 0xc2c00040298612)))))) (q (q (q (q (q (w 0xde1738000806b 0x201cc2eb0001 0xb7c000404585ba 0x12e58e8000808f) (w 0x2b0a027cb190001 0xc65140598006 0x17e50b800080b7 0x2032cc4f0001)) (q (w 0x2d4000406781c2 0x1c600181928003 0x170a01fc003007d 0xc079407b8006) (w 0xc6001803080fb 0x192001c00300fd 0x1522032c0210bb2 0x32404c809b1592))) (q (q (w 0x2066a7880a80ff 0x1e6a042c9eb0ea1 0x1d9a043c0c50d6a 0x5c4674085810a) (w 0x2264b085cf0266 0x1902047c9250fd9 0x1b9c2e5828f13ce 0x3214157801c8133)) (q (w 0x1b7c45f8acb147a 0x13420f81d9003b 0xfc09940a1814a 0x7600e841e807f) (w 0xfc40040a3809a 0x9cc10a811e807f 0x58c51e822b00aa 0x1bb404a81b9083e)))) (q (q (q (w 0x2c0008365048a 0x28c0c2827f05de 0x1b7c026893b117e 0x28e05084a3108e) (w 0x143c0ca81c30a5d 0xa0c4fe85a303e6 0x40378069012a 0xbbc139815300aa)) (q (w 0x9fc51e822b00d6 0x1b7c45f870d0d66 0x284051804d083e 0x914005404d814a) (w 0x8ac43887268143 0x404a86288147 0x28c0ec8215014f 0xbbc31a85d7001a))) (q (q (w 0x1bc57a8a3d04e6 0x22fc0358b450cd6 0x1acc11581530dbe 0x1a740aa40a38e1a) (w 0x28c3cd80af9446 0x8ac02684a307ca 0x7dc2fe805a816b 0x6b4438800d00b7)) (q (w 0x13dc05a875f0ea2 0x1b7c45f806b0c6a 0x54c57a8a3d04e6 0x2d638686b30456) (w 0x1e740ec809d0215 0x1fc0498001119e 0x2b243d28003012a 0x1342bc866b0146))))) (q (q (q (q (w 0x1ac423893b168a 0x9cc17786df117e 0x8ac0a98af5147a 0xe05a870d0d66) (w 0x340ec8019014d 0x1d840d6887111b2 0x2d4001875f0ea2 0x1ac177827302a6)) (q (w 0x22fc57a8a3d0456 0x1c3436f86350d66 0x24e2eb87128007 0x173c01f80af1701) (w 0x1e2c02684a312c2 0xc40387a70ec6 0xbe40ac40a389ee 0xb84112807f0196))) (q (q (w 0x186401888990dba 0x22fc42e83eb00da 0x211c36f84331276 0x27a4051800f101a) (w 0x1ffc3b187a7100e 0x1342bc80030f16 0x924154828e8007 0xc0b788528063)) (q (w 0x11c2d14003809a 0xc25189630a2e 0x28e63c8800809b 0x32140d689eb0426) (w 0x223c1298632814f 0x1e1c40887fd178a 0xfac1de8774815f 0x14dc19b84a906d6)))) (q (q (q (w 0x2bc24c84330446 0x1214438806100ea 0x172c01886df117e 0x12a40ac40af8dce) (w 0x1fc06582250446 0x173c40088d9007e 0x172c018892312c2 0x186205ac1850dce)) (q (w 0x27ac0fb88030102 0x2d410888990d8a 0x217429580af030a 0x20637389230dbe) (w 0x32c0ac86330439 0x6e41498253178a 0x31fc157888f13d6 0x1e0c3fd880b100a))) (q (q (w 0x3b405380310102 0x1b9c2e586df117e 0x1b140098318814f 0x143c1cf85a305de) (w 0x1c3431a8bc30a6e 0x85410780a88027 0x184c03885448153 0x564002833f0ac2)) (q (w 0x844400807f003e 0x1b9c491870d0c6a 0x12f43d281e50ed2 0x1e8405484b909ae) (w 0x1b7c42e8ac9168a 0xf3c3cd40718f46 0x1be4009807107ca 0x2b243d587a50caa))))))) (q (q (q (q (q (q (w 0x29c3b487a10f46 0x7640504071968a 0x6b4009828f05de 0x1d844a6813b120a) (w 0x1d343af87510ece 0x13437385cb00e2 0x87c43440138006 0x241c4598a8d07ca)) (q (w 0x10e3b980430a2e 0x13638483cf0fb1 0xfac3ba83cf0de9 0x1346a184330952) (w 0x6b4242807500c6 0x1b4254861880e3 0x13444c84991a86 0x2d403a80630422))) (q (q (w 0x14ac0d68071030a 0x1b7c42e88bf0af2 0x1c9a026c6e71246 0x1c1c1e787d7075e) (w 0x1343c187fb0caa 0x16e4336404d968a 0x2f0c29b81af073e 0x1b636f88bf043a)) (q (w 0x10cc65f833b01fd 0x894110806d041e 0x1d41f280970036 0x1e9405986b71356) (w 0x1da43d181011592 0x21742bc852b009a 0x3b46a2404d8dbe 0x15e4021804d0ea2)))) (q (q (q (w 0xe00184a30026 0x25842e78121007d 0x2a009c6df117e 0xfe62e86ed00f2) (w 0x27ac5df86490525 0x34f43ea87750062 0x1a403a86e70b96 0x12e41ab833c8087)) (q (w 0xca036c1ad1272 0x236424281c103ba 0xe05280028067 0x4c5d882110039) (w 0x200c314401389ee 0x2b74405401d80d6 0xc0278013100e 0xaac02d8aca8027))) (q (q (w 0x16e1158af510ee 0x1d743af8763035a 0xc13580130e9a 0x1b7c45f870d0c6a) (w 0x133c298401389ee 0x302c2b9850f0b36 0x21dc15380d90f56 0x4043d3822b15ea)) (q (w 0x18d400180130f46 0x3aa009c70d0d66 0x10cc0f2807186ae 0xeb40a980f11a86) (w 0xaac0698acb0622 0x1cc20f887700d6 0x18d40038b9104fe 0x217445f870d0d66))))) (q (q (q (q (w 0x202a03cc1ad0dbe 0x21dc15782ef1722 0x18d403c880715ea 0x26c2a440798e1a) (w 0x640ac8253052a 0x13541158acb11b2 0x1d8448281ad1a86 0x1e43ae875f0ec6)) (q (w 0x1b7c42e88bf04d6 0x1e637389230b96 0xbbc35c8b910f55 0x1e8c3d38af50456) (w 0x4e001801300f2 0x86203cc1ad1169 0xa04bc6df117e 0x1c7204dc0131526))) (q (q (w 0x29c444c40a18192 0x84c0508632814f 0x9ac0538bc50146 0x1e0c37385cb0006) (w 0x26c2051c75f0ff6 0x1b424c802503ee 0x98422586010ca2 0x6b4050806f00ea)) (q (w 0x67c483803b030a 0x940408a6c804b 0x7640058245051e 0x1c3431a807911b2) (w 0x1b9c2e586df10ba 0x562012c007035a 0xa4c1f58253003e 0x35145368433111e)))) (q (q (q (w 0x2043a6875d0ec2 0x6b4012804f044a 0xc135819f0146 0x26c37385cb0026) (w 0x77403f8608804b 0x25c10d880103ca 0x1b9c49186df117e 0x13e1e789fe8077)) (q (w 0x1e84135803b1842 0xee3d287510f46 0xa0c304801f0979 0x2004099807f0036) (w 0x1b7c42e89610b9e 0x12f200dc6e71246 0x6c109821107d6 0x1e9401d8221178a))) (q (q (w 0x1e843d187511592 0x1b7c42e80250ed2 0xc13580130136 0xe44b14003814a) (w 0xa3431440138946 0x8ac00dc00d0552 0x1fec40388771492 0x2edc0c640258f06)) (q (w 0x288c0aa8009083a 0x72004c4a312a6 0xc456e822b001a 0x6b4004841f04fe) (w 0x1c3431a8089004a 0x1b9c2e586df117e 0x18446780c9017a 0x4c4b085cf0266)))))) (q (q (q (q (q (w 0x31438f800301c6 0xc07186b7119e 0x1dcc1c18d44803b 0x172c018805b0ec6) (w 0x1b7c3738635117e 0x1d743a684f70e1a 0x128c00e875f035a 0x36400487aa803b)) (q (w 0x4cc0308a3d15ea 0x1e6c2e786b3017a 0x1adc4b0870d119e 0x1e9c3d1875101c6) (w 0x2600e80030026 0x350c21984d301d5 0x24e403884b88027 0x1b7c42e878b001e))) (q (q (w 0xfac219400f835a 0x6b40268080803b 0x4e0d68012804b 0x4c3fe803100b5) (w 0x6b4012800f00d6 0x4cc06280690e4e 0x18d407188cf0d6e 0x188443688db0e1a)) (q (w 0x3e373868f168a 0x27ac44c81c300a5 0x350c49180190422 0x740ee86e70d1e) (w 0x2d1431081ad0062 0x94c00f82828027 0xcc157888f0526 0x4c10d822b178a)))) (q (q (q (w 0x2d1431088db0062 0x350c1ab801d03ca 0x6b421986e70d1e 0x1d343ae8761120a) (w 0x24001800f0ebe 0x9cc35c8404801f 0x21dc57a822b00b2 0x1b9c491870d0c6a)) (q (w 0x4c1e787a68027 0x8e437c87a31592 0x1b3430a86b70f36 0x248c467807f0c66) (w 0xc07181330dce 0x1da40048b4510da 0x2bd2001c00f0ea2 0x1f6c4c188770036))) (q (q (w 0x2f406481c50faa 0x1d40378061119e 0x236c035870d0c6a 0x15c6b34009968a) (w 0x4e51a8194801f 0x1f4400080650e75 0x18cc22e809501ca 0xaa41778b910026)) (q (w 0xf8c43b8af5001a 0x18d403a87d50fb6 0x1ac436870d0d66 0x4bc0718b4511b6) (w 0x12940018009001e 0x2f1410b400180c2 0xabc155880302b2 0x4fa004c2930062))))) (q (q (q (q (w 0x18cc004821313d6 0x188446d806300de 0x4bc252809f168a 0x2744a186408013) (w 0x129404f812f0012 0x3621188ce8013 0x6140c381831981 0x236c030800d0012)) (q (w 0x27aa004cb450c42 0x1d43ef80430426 0x256c49f853a801f 0x3c0068009025e) (w 0x18d43108001013e 0x1294001870d168a 0x227c127400180c2 0xc43ff8bc48013))) (q (q (w 0x86c0f282830456 0x32c0648621043a 0x2d1446d81211002 0xa3443b872a801b) (w 0x3143868635001a 0x1ff402a400d9002 0x236c090800d101a 0x2b410d400d968a)) (q (w 0x9ac01f8c3c801f 0x13ec27e80410ab2 0x139417785a30a1e 0xa3410784c50632) (w 0x88407180ed0346 0x185c5634013844a 0xcac3ea86a90cc2 0x142ac84ad0652)))) (q (q (q (w 0xc40f281590c92 0x8841128013043a 0x3404f852b001e 0x18843868635094a) (w 0x211c34f86e71246 0x236c09080cb0192 0x20045a2886d0266 0x1400481c4800b)) (q (w 0x200405e80c50e52 0x60018001094a 0x1d8c38686350125 0x299a004c001000b) (w 0x68c26284e514f2 0x31c389400d894a 0x874147825302b2 0x99439882f9001a))) (q (q (w 0x2d1431088db0eba 0xbbc11280ed0ec2 0xf6c09d8a6d017a 0x1bcc252809f010a) (w 0x18d40768d450f0a 0x2400180010e1a 0x4c00682928027 0xbbc5368b450c42)) (q (w 0x129404f83db0276 0x3b46a287850de6 0xc000870d0c6a 0xf427e40098012) (w 0x143c00b8bc504a6 0x168c1498031051e 0x21417782130422 0xc04f8a6d0276)))))))) (q (q (q (q (w 0x18843ae874d094a 0x1d84423869f168a 0x400280090002 0x33c5dc88f48003) (w 0x2f40808429066e 0x29743cd40099002 0x197409980e30012 0xc4b088010b9e)) (q (w 0x43d287510202 0x308402787508013 0x168a006c0010012 0x15c45e383350a4e) (w 0xd0c52085951722 0x2bd415382ef045a 0x308400687a7147a 0x129400081010012))) (q (q (w 0x2c46a240018006 0x16002800101da 0x26ac2f086350475 0x14fc06a4009826a) (w 0x111c170400d9312 0x1cec01089f88027 0x1f4431a85e117be 0x200c66540178476)) (q (w 0xaa414589230f26 0x1b9c1108225055e 0x5c27b83e50026 0x2405e800d095e) (w 0x2600080050006 0x27e40038d1b18bd 0xc0048075133e 0x1e00080ed000a)))) (q (q (w 0x314419a8047123d 0x167411e85710cca 0x1c04f8bff00a2 0xc00080ed0a2e) (w 0x3140eb800e800f 0x145a2880111b6 0x242c51e4009800e 0x1c0048b8100ea)) (q (w 0x12c36c4007800a 0x402b83c50106 0x107a004c0070006 0xc0008401022a) (w 0x60048007000a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,819742001317994528),(1,1035927980457484320),(5,103366039781530),(8,16712032370),(10,9187564043221750136862),(16,1548445),(17,14161666199),(19,1116954836840751136),(20,183),(21,15100788769),(22,129208119517298),(23,1294369),(26,159),(27,1466539),(34,1548467),(35,1548459),(36,9150296682631134445598),(46,1121458986962133024),(47,15168086130),(51,16107061360),(57,9150666050928169631776),(59,8892389112600436785266),(61,282280554353289553171869614098),(62,130870426294833414276374550),(67,510086305889447334345898663959),(69,1843224),(70,123707273224246),(71,86447346669391330858467448),(72,1117024661668282400),(76,1035914779472355378),(82,33),(85,132506251960434),(91,75264487717059232310493214),(107,1058472921126355058),(116,50033080918045),(118,16174653495),(128,14564114486),(131,1117015866782564441),(135,2751725593),(152,1288047087694594070),(161,508936997013020697),(167,1085496168493473906),(172,32342455257716895141478406),(182,614090803521236674389535227934),(210,30790016876566),(278,136351656583200),(284,1288047087694594065),(337,53330005327897),(353,15503917263),(368,4026990624),(372,120408737988662),(401,129207717552242),(433,129207314800754),(505,14295916658),(525,1058472919918100594),(561,1008919579853389968),(572,16712081522),(578,56628540162062),(581,123698749366295),(591,129208120270962),(592,15705358563),(652,5302173727),(656,132506923573362),(663,202317723697256),(677,134705409843314),(678,134705409581170),(682,134155586650226),(683,134154512908402),(685,124258908258418),(694,16443416690),(706,1693419988130136120),(728,127243907139973097386860582),(742,136896848994336),(752,3383583),(819,16174973073),(827,66526359519264),(865,931005871429744064899861381174),(1019,1116979575516766238),(1024,17594266599438),(1028,2066251526631850164238),(1045,202317723697169),(1049,9150621011627119288416),(1057,3449209),(1065,15033679905),(1077,14228775057),(1083,175929444204576),(1096,1646742),(1099,10551974489564368805902),(1106,15168348274),(1108,508960090112852000),(1120,508937546768842766),(1124,3383607),(1129,1441288232414609440),(1134,247724369865023502),(1135,1117015865104793657),(1150,1396146123604959254),(1162,3481969),(1163,127008090169494),(1168,1035951071812124711),(1177,972892980448223390),(1203,1040455772025569414),(1207,16376537323),(1214,113812742258830),(1236,819734299099193360),(1237,43432857034774),(1248,15101272268),(1265,15101231311),(1276,16175161532),(1310,7583760416),(1328,30788406132753),(1363,14295646322),(1386,16174915772),(1391,126458334429390),(1392,1720521),(1395,16175079584),(1431,16376488141),(1442,432),(1444,1058470171474780360),(1452,931005871429635980159749652510),(1457,16174973135),(1460,1085496717980942542),(1487,32989040082969),(1494,16644489273),(1529,15101231249),(1538,9150620967646654177296),(1552,927841589400092687),(1553,1777852),(1581,98967590600728),(1584,1035941176207327271),(1597,1035858153482477591),(1623,129206509478058),(1629,13872496542763753201720),(1630,24696987756),(1633,10551893424771143295001),(1707,1117005963795832910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2537134 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x2f421483370a31 0x1d44080879b1356 0x40400182c30002 0xd405280290002) (w 0x28f401388de8003 0x1c7a001c073095e 0x42002cc6111fa 0xd144b340078002)) (q (w 0xcd40398001093e 0x16842d1856d0a3a 0x214c00380910002 0x2401680728013) (w 0x260008853000e 0x2b84285866708c5 0x168c2b6854b008e 0x145c03b8b6912de))) (q (q (w 0x35a004c0090002 0x50a006c0010646 0x15745ac8cc318c2 0x10b44e086c3165e) (w 0x210c31a85e1001a 0x3e05288770c72 0x2fcc2d1802102f5 0x2b7c65e83f30a1e)) (q (w 0x18ec48a800f092a 0x294045800110ee 0x1c5d68009001a 0x342908066801b) (w 0x12004c0090002 0x20244648c2100ea 0x1643b822b0c6a 0x363ad87f71151)))) (q (q (q (w 0x1e6a004c0290011 0x2d12007c71f055a 0x1e6c3eb80c500fa 0x3a43ce40118e3e) (w 0x4e04682e90e6e 0x17439188dd0f3d 0x423c80670456 0xc033401780ea)) (q (w 0x245c19a40038002 0x2b542d0856d1846 0xb844d582ef017a 0x400b8bad0006) (w 0x355c33b87de8007 0x3c51e87db08f2 0x214c00080030fa6 0x1463d88c08007))) (q (q (w 0x2641378158800b 0x316c0dc82e1090a 0x32c39287270e52 0x3b44d580c9018a) (w 0x128402f800500ce 0x1d400080090006 0x164298017175a 0xba43ce80871001)) (q (w 0x1d400287190f3e 0x400888530002 0x122001c00310a6 0x1d441568001002a) (w 0x3403340058e26 0x214c0008005016e 0x1c4c3a882ad0eb6 0xab40d240058006))))) (q (q (q (q (w 0x88403d40098e26 0x43c5cf82a30132 0x1d7c0d680090182 0x1d344298001000a) (w 0x1d44156875b0eba 0x26aa001c0030e26 0x1600080130916 0x28f437f83dd00cd)) (q (w 0x1e6c007848b14c2 0xac0018001000a 0x405540058006 0xab451e876315ce) (w 0x1405287510e26 0xe01a80290006 0x1fc43fc88330b61 0x16000879f1242))) (q (q (w 0x262c28cbb020d 0x11c65788910669 0x15742ab85a10046 0xa41b1808f0012) (w 0x168a006c001154e 0x34010800b0a06 0x1cbc44b87aa8017 0x25f45ac800900c2)) (q (w 0x156c1a0855d0046 0xa420d8b490aaa 0x4c2004c001154e 0x21ac0b682391352) (w 0x2a9c004800b01c6 0x4014841b00ce 0x15342d04009800e 0x3014297400b8002)))) (q (q (q (w 0x1424287886b1056 0x11401b800b114a 0x210c31a85e10012 0x245420d8639000a) (w 0xa400388d30c76 0x2eb400080670456 0x160018029000e 0xfcc553843d1265)) (q (w 0xc014800513c6 0x11455340058002 0x45b189f9000f 0x19a002c003000a) (w 0x19c11680010b9a 0x308a004c0010052 0xb0c0008b63000e 0x240a780090006))) (w 0xbc00280030002 0x6a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h32 h55 h59 h61 h76 h95 h96 h97 h104 h107 h110 h114 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u43 := (R u107 Z2170 107)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2537134 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4147,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1103 82),(R Z2115 u97 97),Z3521⟩,⟨Z335,(R u82 Z1331 82),(R u63 Z2392 63),Z3763⟩,⟨Z647,(R u126 Z1536 126),Z2732,Z3908⟩,⟨Z830,Z1881,(R Z3092 u59 59),Z4003⟩⟩,⟨⟨(R u1 Z104 1),(R u32 (R u23 Z1184 23) 32),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3579⟩,⟨(R u1 Z426 1),(R u95 Z1379 95),(R (R Z2537 u97 97) u114 114),Z3805⟩,⟨(R Z719 u110 110),(R u34 (R u1 Z1666 1) 34),Z2789,(R Z3930 u76 76)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1922 34),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),Z4042⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1232 u87 87) u96 96),(R u107 Z2254 107),Z3620⟩,⟨Z515,(R (R Z1441 u76 76) u96 96),Z2636,Z3833⟩,⟨Z761,(R u107 Z1777 107),Z2932,Z3953⟩,⟨(R u18 Z983 18),(R u104 Z2040 104),Z3323,Z4079⟩⟩,⟨⟨Z300,Z1277,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3703⟩,⟨Z588,(R u95 Z1476 95),Z2678,Z3880⟩,⟨Z788,(R u104 (R u98 Z1836 98) 104),Z2969,Z3976⟩,⟨(R u23 Z1037 23),(R u104 Z2059 104),Z3460,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4155,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1114 82),(R u34 Z2131 34),Z3539⟩,⟨(R Z349 u87 87),Z1343,Z2435,Z3774⟩,⟨Z654,(R u127 (R u95 Z1592 95) 127),(R (R Z2748 u119 119) u125 125),Z3913⟩,⟨(R u18 (R u1 Z840 1) 18),Z1888,Z3111,Z4008⟩⟩,⟨⟨(R u65 Z126 65),(R u32 (R u23 Z1190 23) 32),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3594⟩,⟨(R u65 Z443 65),(R u32 Z1395 32),(R u34 (R u18 Z2557 18) 34),Z3810⟩,⟨(R Z723 u110 110),(R u34 Z1724 34),(R Z2802 u114 114),(R Z3935 u76 76)⟩,⟨Z926,(R u104 (R u98 Z1943 98) 104),(R u63 Z3235 63),Z4047⟩⟩,⟨⟨(R u65 Z231 65),Z1239,Z2266,Z3639⟩,⟨Z524,Z1447,(R Z2644 u123 123),Z3841⟩,⟨(R Z772 u111 111),(R u107 Z1789 107),(R (R Z2938 u59 59) u61 61),Z3958⟩,⟨(R u82 Z998 82),(R u104 Z2044 104),Z3328,Z4093⟩⟩,⟨⟨(R u23 Z314 23),Z1286,(R (R Z2327 u110 110) u125 125),Z3733⟩,⟨Z622,(R u95 Z1485 95),Z2682,Z3884⟩,⟨(R u32 Z793 32),(R u98 Z1841 98),Z2994,Z3983⟩,⟨Z1048,Z2070,Z3465,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4160,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u23 Z1132 23),(R u98 Z2157 98),Z3553⟩,⟨(R u104 Z383 104),(R (R Z1364 u31 31) u59 59),(R Z2460 u40 40),Z3789⟩,⟨Z663,(R u32 Z1617 32),Z2757,(R Z3918 u76 76)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1898,(R (R Z3118 u123 123) u128 128),Z4012⟩⟩,⟨⟨(R u65 Z130 65),Z1198,Z2236,Z3604⟩,⟨(R u65 Z450 65),Z1404,Z2598,Z3823⟩,⟨(R Z747 u31 31),(R u98 Z1736 98),(R Z2881 u55 55),Z3940⟩,⟨Z941,(R (R Z1982 u40 40) u55 55),(R u63 (R u32 Z3271 32) 63),Z4055⟩⟩,⟨⟨(R u65 Z238 65),Z1248,Z2283,Z3651⟩,⟨(R u107 Z551 107),Z1464,Z2652,Z3854⟩,⟨(R u32 Z780 32),(R Z1795 u97 97),Z2958,Z3964⟩,⟨(R u82 Z1010 82),(R u104 Z2051 104),Z3339,Z4104⟩⟩,⟨⟨Z318,(R u18 Z1297 18),Z2333,Z3745⟩,⟨Z631,(R u32 Z1501 32),(R Z2696 u114 114),Z3896⟩,⟨(R u32 Z797 32),Z1860,(R u126 Z3003 126),Z3989⟩,⟨(R Z1071 u87 87),(R u107 Z2091 107),Z3491,Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R u23 Z1153 23) u31 31) u55 55),(R u107 Z2198 107),Z3574⟩,⟨(R u1 Z420 1),Z1370,Z2499,Z3794⟩,⟨Z671,(R u32 (R Z1629 u31 31) 32),Z2782,(R Z3923 u76 76)⟩,⟨(R u82 Z902 82),(R Z1903 u97 97),(R (R Z3122 u123 123) u128 128),Z4036⟩⟩,⟨⟨(R u1 Z205 1),Z1224,Z2242,Z3616⟩,⟨(R (R Z506 u66 66) u76 76),(R u32 Z1412 32),(R (R Z2616 u55 55) u59 59),Z3829⟩,⟨Z751,Z1752,(R u104 Z2901 104),Z3945⟩,⟨Z970,(R u104 Z1991 104),Z3317,Z4060⟩⟩,⟨⟨Z276,Z1259,(R Z2299 u61 61),Z3680⟩,⟨(R u107 Z558 107),(R (R Z1471 u31 31) u61 61),Z2665,Z3864⟩,⟨Z784,(R u34 Z1813 34),(R Z2963 u125 125),Z3971⟩,⟨Z1023,(R u104 Z2055 104),Z3397,Z4109⟩⟩,⟨⟨Z328,(R u82 Z1319 82),Z2344,Z3758⟩,⟨Z637,(R u32 Z1512 32),(R (R Z2721 u55 55) u61 61),Z3901⟩,⟨Z818,Z1874,Z3071,Z3997⟩,⟨(R u18 Z1083 18),(R u107 Z2102 107),Z3498,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4149,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z1107 82),Z2117,Z3524⟩,⟨Z341,(R u82 Z1332 82),(R u63 Z2396 63),Z3764⟩,⟨Z648,(R u126 Z1545 126),Z2733,Z3909⟩,⟨(R u18 (R u1 Z833 1) 18),Z1882,(R Z3093 u59 59),Z4005⟩⟩,⟨⟨(R u65 Z116 65),(R u23 Z1186 23),(R (R u107 Z2218 107) u111 111),Z3589⟩,⟨(R u65 Z437 65),(R u95 Z1384 95),(R (R Z2538 u97 97) u114 114),Z3806⟩,⟨(R Z720 u110 110),(R u34 (R u1 Z1668 1) 34),(R u126 Z2793 126),(R Z3931 u76 76)⟩,⟨Z917,(R u34 Z1923 34),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),Z4044⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1233 u87 87) u96 96),(R u107 Z2255 107),Z3632⟩,⟨Z517,(R (R Z1443 u76 76) u96 96),(R (R Z2641 u119 119) u123 123),Z3835⟩,⟨(R u95 Z762 95),Z1778,(R (R Z2933 u59 59) u61 61),Z3955⟩,⟨(R u18 Z985 18),(R u104 Z2041 104),Z3324,Z4083⟩⟩,⟨⟨(R u23 Z308 23),Z1282,(R (R Z2324 u110 110) u111 111),Z3704⟩,⟨Z618,Z1478,Z2679,Z3881⟩,⟨(R u32 Z789 32),(R u104 (R u98 Z1837 98) 104),(R Z2990 u62 62),Z3977⟩,⟨(R u23 Z1038 23),(R u104 Z2060 104),Z3462,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4156,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1115 82),(R u98 Z2145 98),Z3540⟩,⟨Z353,Z1344,(R Z2456 u40 40),Z3784⟩,⟨Z657,(R u127 (R u95 Z1595 95) 127),(R (R Z2750 u119 119) u125 125),Z3914⟩,⟨(R u82 (R u65 Z859 65) 82),Z1892,Z3112,Z4009⟩⟩,⟨⟨(R u65 Z127 65),(R u32 (R u23 Z1191 23) 32),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3595⟩,⟨(R u65 Z446 65),(R u32 Z1399 32),(R u34 (R u18 Z2560 18) 34),Z3813⟩,⟨Z724,(R u34 Z1726 34),Z2859,(R Z3936 u76 76)⟩,⟨(R u23 Z934 23),(R u104 (R u98 Z1944 98) 104),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4048⟩⟩,⟨⟨(R u65 Z232 65),Z1242,(R Z2275 u76 76),Z3641⟩,⟨Z529,Z1452,(R (R Z2645 u119 119) u123 123),Z3847⟩,⟨Z777,(R u107 Z1790 107),Z2946,Z3959⟩,⟨(R u82 Z1000 82),(R u104 Z2045 104),Z3333,Z4095⟩⟩,⟨⟨Z315,Z1288,(R (R Z2328 u111 111) u125 125),Z3735⟩,⟨Z626,(R u95 Z1487 95),Z2690,Z3885⟩,⟨(R u32 Z794 32),Z1852,Z2995,Z3984⟩,⟨Z1058,Z2074,Z3467,Z4130⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4162,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u23 Z1135 23),(R u98 Z2158 98),Z3559⟩,⟨Z400,(R (R Z1366 u31 31) u59 59),(R u104 Z2479 104),Z3791⟩,⟨Z664,(R u32 Z1620 32),(R Z2778 u62 62),(R Z3919 u76 76)⟩,⟨(R u18 Z887 18),(R Z1899 u97 97),(R (R Z3119 u123 123) u128 128),Z4013⟩⟩,⟨⟨Z158,(R u32 Z1199 32),Z2239,Z3613⟩,⟨(R u65 Z452 65),(R u32 Z1406 32),Z2604,Z3826⟩,⟨(R Z748 u31 31),(R u98 Z1739 98),(R (R Z2883 u40 40) u55 55),Z3941⟩,⟨Z952,(R (R Z1983 u40 40) u55 55),(R u63 Z3272 63),Z4056⟩⟩,⟨⟨(R u65 Z239 65),Z1251,Z2285,Z3661⟩,⟨(R u107 Z554 107),(R Z1468 u31 31),Z2653,Z3858⟩,⟨Z781,Z1799,(R (R Z2959 u123 123) u125 125),Z3965⟩,⟨(R u82 Z1011 82),(R u104 Z2052 104),Z3341,Z4105⟩⟩,⟨⟨(R u23 Z319 23),(R u18 Z1299 18),Z2336,Z3747⟩,⟨Z632,(R u32 Z1502 32),(R Z2697 u114 114),Z3897⟩,⟨Z805,Z1866,(R u126 Z3004 126),Z3991⟩,⟨Z1076,(R u107 Z2093 107),Z3493,Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R u23 Z1154 23) u31 31) u55 55),(R u107 Z2200 107),Z3575⟩,⟨(R u1 Z421 1),(R u95 Z1372 95),Z2511,Z3800⟩,⟨Z690,(R u32 (R Z1630 u31 31) 32),Z2783,(R Z3924 u76 76)⟩,⟨(R u82 Z906 82),Z1905,(R Z3123 u128 128),Z4038⟩⟩,⟨⟨(R u1 Z206 1),Z1227,(R Z2247 u43 43),Z3617⟩,⟨(R (R Z509 u66 66) u76 76),(R u32 Z1413 32),(R (R Z2619 u55 55) u59 59),Z3830⟩,⟨(R u95 Z753 95),Z1765,(R u104 Z2904 104),Z3949⟩,⟨(R u18 Z971 18),Z1997,Z3318,Z4061⟩⟩,⟨⟨Z281,Z1260,(R Z2300 u61 61),Z3684⟩,⟨(R Z559 u76 76),(R (R Z1473 u31 31) u61 61),Z2670,Z3866⟩,⟨(R u32 Z785 32),(R u104 (R u98 Z1826 98) 104),(R (R Z2964 u123 123) u125 125),Z3972⟩,⟨(R u23 Z1025 23),(R u104 Z2056 104),Z3422,Z4110⟩⟩,⟨⟨Z330,(R u82 Z1323 82),(R Z2354 u62 62),Z3760⟩,⟨Z638,(R Z1525 u62 62),(R (R Z2722 u55 55) u61 61),Z3902⟩,⟨(R (R Z824 u76 76) u96 96),Z1875,Z3085,Z3998⟩,⟨(R u18 Z1087 18),(R u107 Z2103 107),Z3500,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4153,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1109 82),(R u34 Z2125 34),Z3536⟩,⟨Z344,(R u82 Z1334 82),(R u63 Z2398 63),Z3765⟩,⟨Z651,(R u126 Z1546 126),Z2736,Z3910⟩,⟨(R u18 (R u1 Z836 1) 18),Z1886,(R Z3094 u59 59),Z4006⟩⟩,⟨⟨(R u65 Z118 65),(R u32 (R u23 Z1187 23) 32),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3591⟩,⟨(R u65 Z440 65),(R Z1391 u123 123),(R (R Z2539 u97 97) u114 114),Z3808⟩,⟨(R Z721 u110 110),(R u34 (R u1 Z1669 1) 34),(R u126 Z2794 126),(R Z3932 u76 76)⟩,⟨(R u23 Z922 23),(R u104 (R u98 Z1932 98) 104),(R u126 (R (R Z3228 u110 110) u125 125) 126),Z4045⟩⟩,⟨⟨(R u65 Z225 65),Z1235,(R u107 Z2257 107),Z3633⟩,⟨Z518,(R (R Z1445 u76 76) u96 96),(R (R Z2642 u119 119) u123 123),Z3837⟩,⟨(R u95 Z764 95),(R u107 Z1780 107),(R (R Z2934 u59 59) u61 61),Z3956⟩,⟨Z995,(R u104 Z2042 104),Z3325,Z4085⟩⟩,⟨⟨Z309,Z1283,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3706⟩,⟨Z619,Z1479,Z2680,Z3882⟩,⟨Z790,(R u104 (R u98 Z1838 98) 104),(R Z2991 u62 62),Z3978⟩,⟨(R u23 Z1039 23),(R u104 Z2063 104),Z3463,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4158,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1120 82),(R u98 Z2151 98),Z3542⟩,⟨Z361,Z1349,Z2458,Z3786⟩,⟨Z659,(R u127 (R u95 Z1598 95) 127),(R (R Z2752 u119 119) u125 125),Z3915⟩,⟨(R u82 (R u65 Z862 65) 82),Z1893,Z3113,Z4010⟩⟩,⟨⟨(R u65 Z128 65),(R u23 Z1192 23),Z2223,Z3596⟩,⟨(R u65 Z447 65),(R u32 Z1400 32),(R u34 (R u18 Z2561 18) 34),Z3816⟩,⟨Z729,(R u34 (R Z1729 u2 2) 34),Z2872,(R Z3937 u76 76)⟩,⟨(R u23 Z935 23),Z1958,(R u63 Z3269 63),Z4051⟩⟩,⟨⟨(R u65 Z233 65),Z1245,Z2276,Z3642⟩,⟨(R Z534 u43 43),Z1453,(R (R Z2646 u119 119) u123 123),Z3848⟩,⟨Z778,Z1791,Z2947,Z3961⟩,⟨(R u82 Z1007 82),(R u104 Z2046 104),Z3335,Z4097⟩⟩,⟨⟨(R u23 Z316 23),(R u18 Z1290 18),Z2330,Z3737⟩,⟨Z628,(R Z1498 u125 125),Z2691,Z3886⟩,⟨Z795,Z1854,(R u126 Z2997 126),Z3985⟩,⟨Z1059,Z2083,Z3488,Z4131⟩⟩⟩,⟨⟨⟨⟨Z88,Z4163,Z88,Z88⟩,(R u23 Z1141 23),(R u98 Z2163 98),Z3560⟩,⟨Z406,(R (R Z1367 u31 31) u59 59),(R (R (R Z2484 u110 110) u111 111) u128 128),Z3792⟩,⟨Z665,(R u32 Z1623 32),(R Z2779 u62 62),(R Z3920 u76 76)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1900 u97 97),(R (R Z3120 u123 123) u128 128),Z4014⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u32 Z1200 32),Z2240,Z3614⟩,⟨Z455,(R u32 Z1407 32),Z2610,Z3827⟩,⟨(R Z749 u31 31),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2884 u40 40) u55 55),Z3942⟩,⟨Z963,(R Z1984 u55 55),(R u63 (R u32 Z3273 32) 63),Z4057⟩⟩,⟨⟨Z244,Z1254,Z2294,Z3665⟩,⟨(R u107 Z556 107),(R (R Z1469 u31 31) u61 61),Z2654,Z3860⟩,⟨Z782,(R u34 Z1801 34),(R (R Z2960 u123 123) u125 125),Z3967⟩,⟨(R u82 Z1012 82),(R u104 Z2053 104),Z3382,Z4106⟩⟩,⟨⟨(R u23 Z320 23),(R u18 Z1306 18),Z2338,Z3749⟩,⟨Z633,(R u32 Z1503 32),(R Z2699 u114 114),Z3898⟩,⟨Z807,Z1867,(R u126 Z3010 126),Z3993⟩,⟨(R u18 Z1077 18),(R u107 Z2094 107),Z3495,Z4137⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R u23 Z1155 23) u31 31) u55 55),(R u107 Z2205 107),Z3577⟩,⟨(R u1 Z423 1),(R u95 Z1373 95),Z2513,Z3801⟩,⟨Z700,(R u32 (R Z1631 u31 31) 32),(R u126 Z2787 126),(R Z3926 u76 76)⟩,⟨(R u82 Z907 82),(R u34 Z1910 34),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),Z4040⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1229 u87 87) u96 96),(R u107 Z2250 107),Z3618⟩,⟨Z512,Z1424,(R (R Z2620 u55 55) u59 59),Z3831⟩,⟨(R u95 Z756 95),(R Z1768 u43 43),(R (R Z2907 u119 119) u128 128),Z3951⟩,⟨(R u18 Z972 18),(R (R Z2010 u111 111) u119 119),Z3319,Z4062⟩⟩,⟨⟨Z287,Z1265,(R Z2302 u61 61),Z3686⟩,⟨Z575,(R u95 Z1474 95),Z2671,Z3868⟩,⟨Z786,(R u98 Z1827 98),Z2965,Z3973⟩,⟨(R u23 Z1027 23),(R u104 Z2057 104),Z3424,Z4111⟩⟩,⟨⟨Z331,(R u82 Z1325 82),(R u63 Z2385 63),Z3761⟩,⟨Z645,(R u126 Z1533 126),(R (R Z2724 u55 55) u61 61),Z3904⟩,⟨(R (R Z826 u76 76) u96 96),Z1877,Z3086,Z3999⟩,⟨(R u18 Z1089 18),(R u107 Z2106 107),Z3512,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4154,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1113 82),(R u34 Z2128 34),Z3538⟩,⟨(R Z347 u87 87),Z1341,(R u63 Z2402 63),Z3773⟩,⟨Z653,(R Z1547 u96 96),(R (R Z2747 u119 119) u125 125),Z3912⟩,⟨(R u18 (R u1 Z838 1) 18),Z1887,(R Z3096 u59 59),Z4007⟩⟩,⟨⟨(R u65 Z125 65),(R u23 Z1189 23),(R (R u107 Z2220 107) u123 123),Z3593⟩,⟨(R u65 Z441 65),Z1394,(R u34 (R u18 Z2551 18) 34),Z3809⟩,⟨(R Z722 u110 110),(R u34 Z1714 34),(R u126 Z2799 126),(R Z3934 u76 76)⟩,⟨(R u23 Z924 23),(R u98 Z1937 98),(R (R u126 (R Z3229 u110 110) 126) u128 128),Z4046⟩⟩,⟨⟨(R u65 Z227 65),Z1236,Z2261,Z3635⟩,⟨Z520,(R (R Z1446 u76 76) u96 96),(R Z2643 u119 119),Z3839⟩,⟨(R u95 Z767 95),(R u107 Z1781 107),(R (R Z2935 u59 59) u61 61),Z3957⟩,⟨(R u82 Z997 82),(R u104 Z2043 104),Z3327,Z4091⟩⟩,⟨⟨(R u23 Z310 23),Z1285,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3726⟩,⟨Z621,(R u95 Z1484 95),Z2681,Z3883⟩,⟨(R u32 Z791 32),(R u98 Z1839 98),(R u126 Z2992 126),Z3979⟩,⟨Z1043,Z2064,Z3464,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4159,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u23 Z1130 23),(R u98 Z2152 98),Z3543⟩,⟨(R Z379 u40 40),(R (R Z1363 u31 31) u59 59),(R Z2459 u40 40),Z3787⟩,⟨Z660,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2753,Z3916⟩,⟨(R u82 (R u65 Z864 65) 82),Z1894,Z3117,Z4011⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1197 32),Z2235,Z3602⟩,⟨(R u65 Z449 65),(R u32 Z1401 32),Z2594,Z3817⟩,⟨Z735,(R u98 Z1735 98),(R (R Z2880 u40 40) u55 55),(R Z3938 u76 76)⟩,⟨(R u23 Z936 23),(R (R Z1979 u40 40) u55 55),(R u63 Z3270 63),Z4053⟩⟩,⟨⟨(R u65 Z237 65),Z1247,Z2281,Z3644⟩,⟨(R Z536 u43 43),Z1455,Z2647,Z3849⟩,⟨Z779,(R u107 Z1792 107),Z2948,Z3962⟩,⟨(R u82 Z1009 82),(R u104 Z2047 104),Z3337,Z4099⟩⟩,⟨⟨(R u23 Z317 23),(R u18 Z1293 18),Z2331,Z3739⟩,⟨Z630,Z1500,Z2693,(R Z3895 u76 76)⟩,⟨(R u32 Z796 32),Z1855,(R u126 Z2998 126),Z3986⟩,⟨(R Z1070 u87 87),(R Z2086 u43 43),Z3489,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4165,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),(R Z2166 u110 110),Z3572⟩,⟨(R u1 Z417 1),(R u95 Z1368 95),Z2488,Z3793⟩,⟨Z670,(R u32 (R Z1628 u31 31) 32),(R u126 Z2781 126),(R Z3921 u76 76)⟩,⟨(R u82 Z901 82),(R Z1901 u97 97),(R Z3121 u123 123),Z4034⟩⟩,⟨⟨Z194,(R u32 Z1202 32),Z2241,Z3615⟩,⟨Z492,(R u32 Z1411 32),(R (R Z2615 u55 55) u59 59),Z3828⟩,⟨(R Z750 u31 31),Z1746,(R u104 Z2897 104),Z3944⟩,⟨(R Z964 u87 87),(R u104 Z1985 104),(R u63 (R u32 Z3274 32) 63),Z4059⟩⟩,⟨⟨Z275,Z1256,(R Z2297 u61 61),Z3668⟩,⟨(R u107 Z557 107),(R (R Z1470 u31 31) u61 61),Z2656,Z3861⟩,⟨(R u32 Z783 32),(R u34 Z1802 34),(R (R Z2961 u123 123) u125 125),Z3969⟩,⟨Z1021,(R u104 Z2054 104),Z3384,Z4108⟩⟩,⟨⟨Z322,(R u82 Z1316 82),Z2342,Z3756⟩,⟨Z634,Z1506,Z2700,Z3899⟩,⟨Z812,Z1872,(R Z3015 u114 114),Z3994⟩,⟨(R u18 Z1081 18),Z2096,Z3496,Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1182,(R u107 Z2211 107),Z3578⟩,⟨(R u1 Z424 1),Z1375,Z2525,Z3803⟩,⟨Z703,(R u34 (R u1 Z1663 1) 34),(R u126 Z2788 126),(R Z3928 u76 76)⟩,⟨(R u82 Z910 82),(R u34 Z1911 34),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4041⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1230 u87 87) u96 96),(R u107 Z2252 107),Z3619⟩,⟨Z513,Z1429,Z2623,Z3832⟩,⟨(R u95 Z758 95),(R Z1770 u43 43),Z2912,Z3952⟩,⟨(R u18 Z981 18),(R u104 Z2039 104),Z3321,Z4063⟩⟩,⟨⟨Z288,Z1268,Z2320,Z3688⟩,⟨Z585,(R u95 Z1475 95),Z2673,Z3875⟩,⟨(R u32 Z787 32),(R u98 Z1828 98),Z2968,Z3975⟩,⟨Z1032,(R u104 Z2058 104),Z3434,Z4112⟩⟩,⟨⟨Z333,(R u82 Z1329 82),(R u63 Z2390 63),Z3762⟩,⟨Z646,(R u126 Z1535 126),(R (R Z2726 u55 55) u61 61),Z3906⟩,⟨(R (R Z828 u76 76) u96 96),Z1880,Z3091,Z4000⟩,⟨(R u18 Z1094 18),Z2109,Z3517,Z4145⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
