import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2387281 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 11677679662) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7181033515) (lf 7315529805) (lf 136905574121688)) (node (node (lf 3154255887) (lf 15435972710) (lf 3154255887) (lf 3154255887)) (lf 132504104607917) (lf 14564368595) (lf 3440943)) (node (lf 47832446984211) (lf 35737953443865) (lf 14832836817) (lf 3514795)) (node (lf 106113677893777) (lf 1679561) (lf 62129722712141) (lf 9664503824))) (node (node (node (lf 4764917767) (lf 12214747190) (lf 4764917767) (lf 4764917767)) (lf 12684992683) (lf 12322848423588720590862) (lf 25636634718)) (node (lf 927820697673220230) (lf 7717937171) (lf 12617996333166656798742) (lf 3440955)) (node (lf 1946378259) (lf 4094058539) (lf 827491) (lf 3391851)) (node (lf 1417385) (lf 98531217821735768159698950) (lf 70926083956785) (lf 827416))) (node (node (node (lf 1138699) (lf 868419) (lf 1138699) (lf 1138699)) (lf 97318524510375) (lf 14027448525) (lf 3547567)) (node (lf 6493974569610265067656) (lf 12685058227) (lf 66526426767385) (lf 3293509)) (node (lf 85837127663781805736280084) (lf 106115557138589) (lf 127558852591782) (lf 3178869)) (node (lf 127005338443943) (lf 4899528713) (lf 63228563054643) (lf 126454307012636))) (node (node (node (lf 13624369291) (lf 131955757547606) (lf 13624369291) (lf 13624369291)) (lf 62125695688721) (lf 63228026200147) (lf 3440927)) (node (lf 14161436819) (lf 100617327796375) (lf 51133398294557) (lf 3162451)) (node (lf 10551960966120767406094) (lf 11806492703664571285536) (lf 136905372803273) (lf 3441023)) (node (lf 3825606697) (lf 58829979639883) (lf 70926621122665) (lf 1335386)))) (node (node (node (node (lf 1204363) (lf 131953073193006) (lf 1204363) (lf 1204363)) (lf 95669055742114) (lf 15906480331) (lf 1121530463204868280)) (node (node (lf 5301723147) (lf 16643981418) (lf 5301723147) (lf 5301723147)) (lf 132503030800529) (lf 14832836821) (lf 3211569)) (node (lf 47832446984199) (lf 94300641436780481776877608) (lf 14765719760) (lf 3342691)) (node (lf 105563922071696) (lf 1630279) (lf 16175177901) (lf 9664610320))) (node (node (node (lf 10134610055) (lf 117660629778496) (lf 10134610055) (lf 10134610055)) (lf 15906250925) (lf 113813078204559) (lf 1729453183464243264)) (node (lf 82209907429036952849072140) (lf 98968060313746) (lf 118211661586583) (lf 3244349)) (node (lf 6107144219) (lf 172627352502314) (lf 1892455) (lf 3539307)) (node (lf 1368103) (lf 127008023060679) (lf 13577380161132188794928) (lf 933912))) (node (node (node (lf 2885902347) (lf 117661569302606) (lf 2885902347) (lf 2885902347)) (lf 96768768688294) (lf 16174948559) (lf 3457291)) (node (lf 1204243) (lf 16443187381) (lf 16711885015) (lf 3342663)) (node (lf 121508719730829) (lf 12953559197) (lf 62129454243913) (lf 3252619)) (node (lf 127005875364007) (lf 99135754527527676485877768) (lf 1666395090623021106) (lf 136349911810076))) (node (node (node (lf 24740957921293) (lf 15435874394) (lf 24740957921293) (lf 24740957921293)) (lf 62125695639569) (lf 102157552558725185994768402) (lf 3178789)) (node (lf 46731190542357) (lf 101167352037526) (lf 14832803997) (lf 3424599)) (node (lf 1288081172219478030) (lf 106115557105825) (lf 1117024664621465768) (lf 3277185)) (node (lf 11879653543) (lf 99740291179273090748661770) (lf 70926621024345) (lf 1335402)))) (node (node (node (node (lf 1105927) (lf 12214362166) (lf 1105927) (lf 1105927)) (lf 3288703019) (lf 15906611405) (lf 1941725)) (node (lf 81605370723237347941498886) (lf 8855301943827497320592) (lf 9003002018649834406036) (lf 3408183)) (node (lf 117657878806662) (lf 106115288719529) (lf 120960776274080) (lf 3457383)) (node (lf 811043) (lf 47833655336967) (lf 1974385) (lf 1335320))) (node (node (node (lf 13355901063) (lf 12885770304) (lf 13355901063) (lf 13355901063)) (lf 26941189349415) (lf 114363102445710) (lf 3227907)) (node (lf 88520417992841) (lf 3557187605) (lf 118211594469526) (lf 3473729)) (node (lf 6107127819) (lf 1548349) (lf 1612345848116297766) (lf 3285391)) (node (lf 30239724199943) (lf 127008023044231) (lf 132507057660081) (lf 95667980976156))) (node (node (node (lf 9597722763) (lf 13825294414) (lf 9597722763) (lf 9597722763)) (lf 1450033) (lf 14027432081) (lf 3424531)) (node (lf 3422740499) (lf 31339772796967) (lf 1117012018962530504) (lf 3359055)) (node (lf 8117414157133615939724) (lf 1581121) (lf 66528037642281) (lf 3473785)) (node (lf 8486322024707362447522) (lf 14564335817) (lf 64329148440629) (lf 12215148598))) (node (node (node (lf 774704907479523466) (lf 16643981402) (lf 774704907479523466) (lf 774704907479523466)) (lf 97318524526737) (lf 14228807826) (lf 3309861)) (node (lf 47830433718291) (lf 31339772813337) (lf 14832803997) (lf 3391835)) (node (lf 4362346525) (lf 106115490054304) (lf 59930565173291) (lf 9663963152)) (node (lf 15637815465) (lf 113263389532298) (lf 13872528070710125199416) (lf 1335410)))) (node (node (node (node (lf 1543626759) (lf 12214640694) (lf 1543626759) (lf 1543626759)) (lf 4094042157) (lf 44535523139655) (lf 16443613373)) (node (lf 113811198713999) (lf 3691421747) (lf 48934106488855) (lf 3522871)) (node (lf 84628054144109948558278664) (lf 136902151184553) (lf 106994141352965631956762658) (lf 3228009)) (node (lf 1859747) (lf 56630687883271) (lf 70926084186193) (lf 548888))) (node (node (node (lf 22541666230281) (lf 13825065027) (lf 22541666230281) (lf 22541666230281)) (lf 1360113478899417126) (lf 62127843434513) (lf 3416479)) (node (lf 114908697043081) (lf 4094074901) (lf 66526426882121) (lf 3178821)) (node (lf 10403070090) (lf 4094074909) (lf 127558852821190) (lf 3391859)) (node (lf 88858040197222780681601030) (lf 1646665) (lf 132506990543024) (lf 113260167282716))) (node (node (node (lf 10403045515) (lf 14362034262) (lf 10403045515) (lf 10403045515)) (lf 26941189333009) (lf 8855378520966094717072) (lf 3391773)) (node (lf 5570453523) (lf 1396146674501828630) (lf 12765570287955625000986) (lf 3490127)) (node (lf 2214813711) (lf 35737953509409) (lf 132506789404873) (lf 3416479)) (node (lf 3288670247) (lf 8560262142083443769480) (lf 16712114357) (lf 13825761358))) (node (node (node (lf 1171471) (lf 933989) (lf 1171471) (lf 1171471)) (lf 106114751783057) (lf 6241853525) (lf 3309863)) (node (lf 47830433718279) (lf 31339772715033) (lf 778331) (lf 3539291)) (node (lf 18143888220177) (lf 614467) (lf 1630362445917470762) (lf 105562780467216)) (node (lf 1400875) (lf 5436448843) (lf 136905641238745) (lf 105564793733166))))) (node (node (node (node (node (lf 1138823) (lf 11677769774) (lf 1138823) (lf 1138823)) (lf 7181000715) (lf 7315628109) (lf 136905574121656)) (node (node (lf 5301739535) (lf 136354877866086) (lf 5301739535) (lf 5301739535)) (lf 132503030833297) (lf 14832804051) (lf 3457327)) (node (lf 3691175943) (lf 66524816023593) (lf 14832836769) (lf 3162467)) (node (lf 10805813393) (lf 1745097) (lf 62129722712109) (lf 126453501706256))) (node (node (node (lf 4765048839) (lf 136351656640566) (lf 4765048839) (lf 4765048839)) (lf 15906218155) (lf 12322848423038629232654) (lf 8658034801)) (node (lf 44531361882121) (lf 92487031301390908245950482) (lf 12617996332616565440534) (lf 3473723)) (node (lf 1946378251) (lf 4094058523) (lf 860261) (lf 3441003)) (node (lf 1482921) (lf 118211393167559) (lf 13577380161132188991568) (lf 15435874328))) (node (node (node (lf 1812062219) (lf 16107044931) (lf 1812062219) (lf 1812062219)) (lf 97318524510351) (lf 132505178595533) (lf 3383707)) (node (lf 7674566190327676371080) (lf 16443154611) (lf 14564384981) (lf 3342661)) (node (lf 85837127663781805736280076) (lf 12953559221) (lf 127008761233574) (lf 3277173)) (node (lf 100616656707719) (lf 5973352521) (lf 1666395641519816786) (lf 10469851164))) (node (node (node (lf 13624500363) (lf 14362230870) (lf 13624500363) (lf 13624500363)) (lf 62126769446957) (lf 63228026216531) (lf 3473695)) (node (lf 7748434236364146507923) (lf 828762948696850582) (lf 51133398229021) (lf 3277139)) (node (lf 1288081172622163990) (lf 11806492703664302850080) (lf 136905372803241) (lf 3473791)) (node (lf 3288670217) (lf 50033081278475) (lf 70926621122617) (lf 15435874339)))) (node (node (node (node (lf 1335435) (lf 11677876270) (lf 1335435) (lf 1335435)) (lf 94569476931722) (lf 14832771277) (lf 2007277)) (node (node (lf 3154239495) (lf 16107061360) (lf 3154239495) (lf 3154239495)) (lf 132504104607889) (lf 16443449557) (lf 3162419)) (node (lf 118209782145171) (lf 94300641436780481642561560) (lf 14765719712) (lf 3359079)) (node (lf 319523) (lf 47834058006599) (lf 132507057627309) (lf 136349106503696))) (node (node (node (lf 11208351879) (lf 12885639232) (lf 11208351879) (lf 11208351879)) (lf 15906349229) (lf 114363102478534) (lf 3162371)) (node (lf 82209907429036952849072136) (lf 1482805) (lf 118761685926086) (lf 3309885)) (node (lf 221203) (lf 172627352502298) (lf 57731273252903) (lf 3178861)) (node (lf 30239724216359) (lf 127008023109831) (lf 13577380161131920359472) (lf 16643981336))) (node (node (node (lf 5033385995) (lf 13825163342) (lf 5033385995) (lf 5033385995)) (lf 96768768688270) (lf 14027448465) (lf 3244303)) (node (lf 1812111379) (lf 16443220149) (lf 136903762043081) (lf 3424585)) (node (lf 6936696433977169445004) (lf 12685058205) (lf 62129454243881) (lf 3375481)) (node (lf 127005338427527) (lf 14027399367) (lf 2007157) (lf 11677319203))) (node (node (node (lf 42333143965709) (lf 868442) (lf 42333143965709) (lf 42333143965709)) (lf 62126769446929) (lf 118211795902611) (lf 3195173)) (node (lf 117110136348821) (lf 100617260679318) (lf 1810637) (lf 3473751)) (node (lf 1318945) (lf 106115288670369) (lf 1080992019110232232) (lf 3309953)) (node (lf 12416524455) (lf 99740291233316286277107722) (lf 70926621024313) (lf 16107044899)))) (node (node (node (node (lf 1006706695) (lf 113261912113206) (lf 1006706695) (lf 1006706695)) (lf 4094009387) (lf 15906480269) (lf 1941693)) (node (lf 96216999387275) (lf 8855301943827497287824) (lf 1761367) (lf 3424567)) (node (lf 117659959222418) (lf 136902151184567) (lf 1859683) (lf 3506535)) (node (lf 1368227) (lf 56630687948871) (lf 70926084186217) (lf 11677319192))) (node (node (node (lf 13356032135) (lf 131954281152576) (lf 13356032135) (lf 13356032135)) (lf 26941189349391) (lf 113813011087502) (lf 3293443)) (node (lf 97317584773263) (lf 7852171315) (lf 1777753) (lf 3506497)) (node (lf 745499) (lf 4362575925) (lf 1612345848116068390) (lf 3375473)) (node (lf 56628540203047) (lf 963883583378350214) (lf 132506789224625) (lf 100066027552796))) (node (node (node (lf 10403029131) (lf 131955220676686) (lf 10403029131) (lf 10403029131)) (lf 35737416622125) (lf 16174948553) (lf 3490067)) (node (lf 5570224147) (lf 31339772796951) (lf 51133398278219) (lf 3408207)) (node (lf 8117414155484147122316) (lf 35738222010417) (lf 108807751456828358694338600) (lf 3539321)) (node (lf 8486285992611741450374) (lf 15638077641) (lf 13724904574675183108148) (lf 12885426211))) (node (node (node (lf 918820095555379338) (lf 15435874405) (lf 918820095555379338) (lf 918820095555379338)) (lf 132503030849709) (lf 1744981) (lf 3326245)) (node (lf 1677910023) (lf 35737953558569) (lf 14832738461) (lf 3440987)) (node (lf 2214797329) (lf 106115489988768) (lf 59930564976683) (lf 10939924496)) (node (lf 12416524425) (lf 13691871370) (lf 13872528070710125068344) (lf 16643981347)))) (node (node (node (node (lf 2617368583) (lf 126456051843126) (lf 2617368583) (lf 2617368583)) (lf 7315267629) (lf 43435743043599) (lf 16443482301)) (node (lf 113811198697611) (lf 7717953587) (lf 47834326425623) (lf 3211577)) (node (lf 84628054252200188107210772) (lf 864792845495992488) (lf 106994141370980030466244642) (lf 3309929)) (node (lf 10773348927599370633250) (lf 98530627489893313900199942) (lf 70926084186161) (lf 13825064984))) (node (node (node (lf 40133852274697) (lf 14362001475) (lf 40133852274697) (lf 40133852274697)) (lf 1360113478899417102) (lf 62127843418129) (lf 3449251)) (node (lf 114909770817677) (lf 7852236853) (lf 48934106505241) (lf 3195205)) (node (lf 1286173) (lf 4094009373) (lf 127558852821158) (lf 3424627)) (node (lf 88859811084653856798556166) (lf 5436416071) (lf 132506722107568) (lf 117658213859356))) (node (node (node (lf 11476787339) (lf 14362124374) (lf 11476787339) (lf 11476787339)) (lf 62125695688745) (lf 1728595) (lf 3522845)) (node (lf 82814444134824463330082835) (lf 1396146674501730326) (lf 12765570287955624935450) (lf 3539279)) (node (lf 2214780943) (lf 11806208974138999439392) (lf 132506789404841) (lf 3359103)) (node (lf 3825541159) (lf 1663051) (lf 16443416757) (lf 14362001443))) (node (node (node (lf 1140973579) (lf 16643981413) (lf 1140973579) (lf 1140973579)) (lf 132504104607919) (lf 7852466261) (lf 3244331)) (node (lf 47832447000599) (lf 66524279136281) (lf 6376054863) (lf 3178845)) (node (lf 35736342732825) (lf 680003) (lf 1630362445917274154) (lf 113259361976336)) (node (lf 3154485291) (lf 6241755211) (lf 136905641238713) (lf 11677491246))))) (node (node (node (node (node (lf 1204359) (lf 126455514972206) (lf 1204359) (lf 1204359)) (lf 90068884478223274941366282) (lf 14027432139) (lf 136905573990584)) (node (node (lf 43433863553039) (lf 16107044970) (lf 43433863553039) (lf 43433863553039)) (lf 106114751733905) (lf 16443416787) (lf 3506479)) (node (lf 5838659591) (lf 66524816023577) (lf 14832771233) (lf 3260771)) (node (lf 12953329821) (lf 1745101) (lf 13429734148748914294828) (lf 9664544784))) (node (node (node (lf 79187223900077411688054791) (lf 12885450816) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 12685025453) (lf 114912858300615) (lf 8658034753)) (node (lf 82208726765350394861289480) (lf 100617462112403) (lf 119311441748119) (lf 3506491)) (node (lf 237595) (lf 4093992987) (lf 893029) (lf 3457387)) (node (lf 1482925) (lf 127007486189767) (lf 13577380161132188991536) (lf 868376))) (node (node (node (lf 2885804043) (lf 933955) (lf 2885804043) (lf 2885804043)) (lf 97318524477583) (lf 14027448521) (lf 3424519)) (node (lf 7674638256168252850312) (lf 12685090997) (lf 136903762043093) (lf 3162439)) (node (lf 103914386186381) (lf 106115557073053) (lf 1908841) (lf 3309941)) (node (lf 127005875314855) (lf 7047094345) (lf 1666395641519816754) (lf 131951865233436))) (node (node (node (lf 7453250302387237781643) (lf 136353804124246) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 35737416572945) (lf 50033618214931) (lf 3490079)) (node (lf 15944596496403) (lf 101167352135846) (lf 1567303803253391388) (lf 3359063)) (node (lf 1288081172622163982) (lf 106115557171377) (lf 132506789159081) (lf 3506559)) (node (lf 7046832169) (lf 58829174300683) (lf 66528306077753) (lf 15436374118)))) (node (node (node (node (lf 1335443) (lf 136351119769646) (lf 1335443) (lf 1335443)) (lf 95668988559498) (lf 15906513101) (lf 2007261)) (node (node (lf 5301723143) (lf 136355548954736) (lf 5301723143) (lf 5301723143)) (lf 7084346957107568115856) (lf 14564368533) (lf 3506485)) (node (lf 118209782145159) (lf 106115288719541) (lf 14765654176) (lf 3408231)) (node (lf 352291) (lf 56630151028807) (lf 15906480301) (lf 10469212184))) (node (node (node (lf 13355835527) (lf 12885729344) (lf 13355835527) (lf 13355835527)) (lf 8707709976289488486540) (lf 936862535504150670) (lf 3187075)) (node (lf 97316511015053) (lf 3825639475) (lf 118761685926038) (lf 3350935)) (node (lf 6107127827) (lf 172627352436762) (lf 56631493189671) (lf 3244397)) (node (lf 56628003282983) (lf 118211393151111) (lf 132507057856721) (lf 10469269532))) (node (node (node (lf 5033517067) (lf 13825253454) (lf 5033517067) (lf 5033517067)) (lf 96768768655502) (lf 132505178595473) (lf 3457297)) (node (lf 3422724115) (lf 9002857885867424759956) (lf 16711885013) (lf 3293515)) (node (lf 8117288054694580748428) (lf 12684992669) (lf 66527500754985) (lf 3424633)) (node (lf 127005875298439) (lf 14564270279) (lf 66528306159701) (lf 11678277678))) (node (node (node (lf 86321394720907) (lf 16107044954) (lf 86321394720907) (lf 86321394720907)) (lf 91882494582086001678942224) (lf 14363033811) (lf 3227941)) (node (lf 1237015) (lf 1515577) (lf 14832738461) (lf 3490135)) (node (lf 2214830105) (lf 869298094524989600) (lf 1117020816129196200) (lf 9663873040)) (node (lf 15637749927) (lf 113813212455051) (lf 66527500640313) (lf 16107462768)))) (node (node (node (node (lf 2617319431) (lf 117659958689846) (lf 2617319431) (lf 2617319431)) (lf 3020251149) (lf 8707854109071898132620) (lf 1810621)) (node (lf 113809185431691) (lf 8855301943827363070096) (lf 48934106587207) (lf 3473719)) (node (lf 117659959222406) (lf 136901614297257) (lf 63229100089443) (lf 3539303)) (node (lf 1400995) (lf 47834057990151) (lf 62129722695761) (lf 12214255640))) (node (node (node (lf 7305658333200028598407) (lf 12885835840) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941189316623) (lf 1712209) (lf 3326211)) (node (lf 114909770817679) (lf 4094107701) (lf 66526426882133) (lf 3522881)) (node (lf 10470252690) (lf 4362575917) (lf 1612345298024710182) (lf 3457393)) (node (lf 56628003266567) (lf 1035941177416278150) (lf 132506990739664) (lf 105563585773596))) (node (node (node (lf 11476770955) (lf 13825359950) (lf 11476770955) (lf 11476770955)) (lf 26941189365777) (lf 14027399313) (lf 3375385)) (node (lf 3422773267) (lf 31339772698647) (lf 50033349713947) (lf 3440975)) (node (lf 8117414157133615890572) (lf 35738222010401) (lf 108807751488355205353373736) (lf 3187075)) (node (lf 8486322021408760414342) (lf 15638143177) (lf 13724918087123332661300) (lf 12886237248))) (node (node (node (lf 918828891648401546) (lf 868453) (lf 918828891648401546) (lf 918828891648401546)) (lf 106114751783081) (lf 6241820755) (lf 3162407)) (node (lf 3691192343) (lf 35737953558553) (lf 6376087639) (lf 3473755)) (node (lf 4362346521) (lf 106115221553312) (lf 58830516477995) (lf 95667175669776)) (node (lf 15637881001) (lf 13826089098) (lf 13872496542763149099064) (lf 16644333688)))) (node (node (node (node (lf 4764852231) (lf 12214681654) (lf 4764852231) (lf 4764852231)) (lf 7315365933) (lf 12322848423588720623686) (lf 134156258083004)) (node (lf 113811198697607) (lf 3691405331) (lf 12617996333166656897094) (lf 3359035)) (node (lf 84628054252200188107210760) (lf 1116994424628740264) (lf 15436898466) (lf 3342697)) (node (lf 1417379) (lf 98531217785703672605851654) (lf 70926084153425) (lf 14362001432))) (node (node (node (lf 92918464454791) (lf 737347) (lf 92918464454791) (lf 92918464454791)) (lf 1360113478899384334) (lf 62127843385361) (lf 3482023)) (node (lf 114910844559501) (lf 93091568025198314593337364) (lf 66526426882073) (lf 3227973)) (node (lf 51131384569869) (lf 35738221977629) (lf 1044962122311188646) (lf 3506547)) (node (lf 88859811120682653817520134) (lf 5973286983) (lf 1085497268139327664) (lf 10469720092))) (node (node (node (lf 13624270987) (lf 126458199326806) (lf 13624270987) (lf 13624270987)) (lf 35737416622097) (lf 50033618231379) (lf 3359007)) (node (lf 12013723795) (lf 1396146124410372118) (lf 12765570287405265141786) (lf 3211601)) (node (lf 1812127759) (lf 11806492703664571351088) (lf 136904835915977) (lf 3383707)) (node (lf 2751782921) (lf 50033081294923) (lf 136355885252788) (lf 14362632278))) (node (node (node (lf 1140973575) (lf 15435907174) (lf 1140973575) (lf 1140973575)) (lf 132503030849681) (lf 5973385237) (lf 3359023)) (node (lf 3691175955) (lf 35737953542169) (lf 778327) (lf 3244381)) (node (lf 35736342732817) (lf 811075) (lf 1630361895557480490) (lf 117657408552976)) (node (lf 7181017131) (lf 7315497035) (lf 136905641107641) (lf 113261375242286))))) (node (node (node (node (node (lf 1335431) (lf 11677810734) (lf 1335431) (lf 1335431)) (lf 96218878664843) (lf 14832738507) (lf 136904768684216)) (node (node (lf 3154239499) (lf 933994) (lf 3154239499) (lf 3154239499)) (lf 132504104607913) (lf 14295916693) (lf 3522863)) (node (lf 5838921751) (lf 66524279021593) (lf 14564335777) (lf 3309923)) (node (lf 12953329809) (lf 14228750536) (lf 16175177933) (lf 131951059927056))) (node (node (node (lf 9597689991) (lf 113262583201856) (lf 9597689991) (lf 9597689991)) (lf 11879686285) (lf 114912858267791) (lf 8657969217)) (node (lf 82209907356971112272592904) (lf 100067639189666) (lf 119311441649815) (lf 3522875)) (node (lf 6107144219) (lf 1414163271698956314) (lf 958565) (lf 3506539)) (node (lf 98967590600866) (lf 113812943986823) (lf 13577312604388730732592) (lf 16107044888))) (node (node (node (lf 5033287691) (lf 16643981379) (lf 5033287691) (lf 5033287691)) (lf 792729753094504590) (lf 132505178595529) (lf 3391755)) (node (lf 7674638256168252833928) (lf 12416622741) (lf 14564384969) (lf 3211591)) (node (lf 121506572230797) (lf 12953559213) (lf 66528037642343) (lf 3342709)) (node (lf 100617059360903) (lf 5436416009) (lf 1666395641519685682) (lf 10469916700))) (node (node (node (lf 15944059559947) (lf 827482) (lf 15944059559947) (lf 15944059559947)) (lf 62126769446953) (lf 63228026183699) (lf 3522847)) (node (lf 29139004497941) (lf 101167352135830) (lf 1810645) (lf 3408215)) (node (lf 1288081172622131214) (lf 106115557171361) (lf 136904835670185) (lf 3539327)) (node (lf 7046897705) (lf 58829979607051) (lf 66528305946681) (lf 868387)))) (node (node (node (node (lf 89070240874630) (lf 105565330604086) (lf 89070240874630) (lf 89070240874630)) (lf 1417261) (lf 14027432077) (lf 2007229)) (node (node (lf 5301985295) (lf 16643981426) (lf 5301985295) (lf 5301985295)) (lf 8855234388183685070992) (lf 16443482325) (lf 3359031)) (node (lf 100065692762246) (lf 136901614297269) (lf 14497218720) (lf 3424615)) (node (lf 417827) (lf 56630687899719) (lf 131957301805228) (lf 286744))) (node (node (node (lf 11208417415) (lf 126456722931776) (lf 11208417415) (lf 11208417415)) (lf 1433647) (lf 114363102478478) (lf 3195139)) (node (lf 114908697059469) (lf 4094074931) (lf 118761685827734) (lf 3375425)) (node (lf 221195) (lf 172626681348122) (lf 1612345848116297798) (lf 3342701)) (node (lf 56628540153895) (lf 127007486173319) (lf 132507057856689) (lf 10940022812))) (node (node (node (lf 80396297311661228071944203) (lf 126457662455886) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 96218677297294) (lf 16174948557) (lf 3391763)) (node (lf 1812127763) (lf 1499191) (lf 16711885001) (lf 3342667)) (node (lf 8117414157133615939732) (lf 864795044384964764) (lf 66528037642313) (lf 3449251)) (node (lf 6715398561535624495238) (lf 15638012103) (lf 66528306159669) (lf 12214255651))) (node (node (node (lf 95118293082253) (lf 933978) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783085) (lf 117661972979858) (lf 3260709)) (node (lf 1677910035) (lf 35737953558581) (lf 1810589) (lf 3539287)) (node (lf 2214830097) (lf 106115490054320) (lf 1117024664621220008) (lf 85771570872336)) (node (lf 12416589993) (lf 13826097355) (lf 13872528070710125199448) (lf 933923)))) (node (node (node (node (lf 4764803079) (lf 12214550582) (lf 4764803079) (lf 4764803079)) (lf 7315234859) (lf 1695823) (lf 16443613405)) (node (lf 113809185431687) (lf 1466419) (lf 48934106587159) (lf 3506487)) (node (lf 84626873552489231146975240) (lf 136902151184565) (lf 106993846205060452603936802) (lf 3211625)) (node (lf 1466531) (lf 56630151012359) (lf 62129722695729) (lf 12885426200))) (node (node (node (lf 13745036271623) (lf 136352327729216) (lf 13745036271623) (lf 13745036271623)) (lf 25841409253391) (lf 44535523123217) (lf 3350935)) (node (lf 114910844559503) (lf 7852204085) (lf 48934106603545) (lf 3547567)) (node (lf 10470252682) (lf 4362575901) (lf 128108608413863) (lf 3482023)) (node (lf 56628540137479) (lf 1035945575462789254) (lf 132506990739632) (lf 10469531676))) (node (node (node (lf 13624254603) (lf 136353267253326) (lf 13624254603) (lf 13624254603)) (lf 35737416622121) (lf 16174948497) (lf 3424537)) (node (lf 5570256915) (lf 1396146674501828646) (lf 12765570287955625001034) (lf 3457359)) (node (lf 2214813719) (lf 70922862567473) (lf 136905372803303) (lf 3219847)) (node (lf 1384489) (lf 14564270217) (lf 16712114389) (lf 13825064995))) (node (node (node (lf 918828892453707914) (lf 16107044965) (lf 918828892453707914) (lf 918828892453707914)) (lf 132503030849705) (lf 7852433491) (lf 3211559)) (node (lf 5838675991) (lf 66524816023607) (lf 6376087631) (lf 3490139)) (node (lf 4362346513) (lf 581699) (lf 1630362445917470794) (lf 100065222246416)) (node (lf 8560118009301034123400) (lf 1679437) (lf 13872528070709319761976) (lf 100067235512366)))) (node (node (node (node (lf 2617434119) (lf 131953610063926) (lf 2617434119) (lf 2617434119)) (lf 11879686315) (lf 12322848423588720623630) (lf 1056863)) (node (lf 783705509597364358) (lf 7717969971) (lf 12617996333166656897046) (lf 3391803)) (node (lf 1269787) (lf 1116998273120764072) (lf 1859746) (lf 3359083)) (node (lf 1482915) (lf 98531217821732469624815622) (lf 70926084153393) (lf 737304))) (node (node (node (lf 92368641532038) (lf 15435874371) (lf 92368641532038) (lf 92368641532038)) (lf 1360112928808026126) (lf 12396716465226540220488) (lf 3514795)) (node (lf 114910844690577) (lf 12416622771) (lf 66526426865689) (lf 3260741)) (node (lf 85837127537679366701088780) (lf 11658630518499183001628) (lf 1044962122311188646) (lf 3539315)) (node (lf 100617059377319) (lf 7047028807) (lf 64329148424243) (lf 10469810204))) (node (node (node (lf 11476885643) (lf 14362165334) (lf 11476885643) (lf 11476885643)) (lf 62126769446959) (lf 63227757764691) (lf 3408159)) (node (lf 14161207443) (lf 101717107859607) (lf 1810525) (lf 3293521)) (node (lf 1288047087359016974) (lf 11806492703664571351072) (lf 136904835915945) (lf 3408255)) (node (lf 7046766631) (lf 58829979623499) (lf 2039929) (lf 737315))) (node (node (node (lf 43431850270727) (lf 131956831289446) (lf 43431850270727) (lf 43431850270727)) (lf 106114751766673) (lf 7852499029) (lf 3408175)) (node (lf 5838659603) (lf 66524816023605) (lf 778319) (lf 3318163)) (node (lf 35736342700049) (lf 11953940565911115726914) (lf 1941613) (lf 9664413712)) (node (lf 3154468875) (lf 6241787981) (lf 136904835801273) (lf 117659421818926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2246130826b0ff1 0x22443ba825f0ef1 0xddc1be852e9123 0x225618287a69127) (w 0x225e0c581910a61 0x10ba44cc3d1070d 0x14ba44dc4330796 0x22442d5489d8712)) (q (w 0x2286040823a913f 0x1972451c75d0e15 0x1d3c340465d8eba 0x1aba453c70f114b) (w 0x4cc0b148a98eba 0x1ad632086b49157 0x19941b1863f0d65 0x1d363a7874c8d67))) (q (q (w 0x17ba33ec75d0cf9 0x4cc43448ad8a8e 0x190c3ad8620915f 0x22c63ae874a8c87) (w 0x1d2a459c75d0eb5 0x22b429788b59146 0x1d7434e48b78a8e 0x22e631e87108d3b)) (q (w 0x2043c148bb8a6a 0x22ce459874a917b 0x230645688bf8c42 0x15ba458c8b10d1d) (w 0xa421848c383da 0x231e2028898918b 0x1d7439948c98862 0x16ac466c75b1197)))) (q (q (q (w 0x190433348cf8c42 0x1d9c09981650ccf 0x6cc11c48d18c42 0x235612f836291a7) (w 0x18fc46bc7650c41 0x1cdc33148d98cca 0xcdc3e248db8d06 0x237e07b879e91bb)) (q (w 0x592470c0ed05cd 0x232421948e38266 0x227e2a3889e9193 0x1e0a472c2010475) (w 0x10c2473c77d0756 0x1d5434548e98896 0xa8e0cd82a30cd2 0x1a2e1e785370ad9))) (q (q (w 0x12ba475c3ed0855 0x1c2a476c3cb07a2 0x592385c5a31196 0x1a7435748ef91b6) (w 0x23ce2ab85b691e3 0x1af2463c481118d 0x23d61bf86fd0e92 0x155c47bc1c90a75)) (q (w 0x20cc3fc880f105e 0x112428748f9906e 0x1b5e39b86d691f7 0x143a47ec28706e9) (w 0x1c0436c48ff88a6 0x1a4a480c6850db3 0x18fc352463b8c76 0x24163ac869e9207))))) (q (q (q (q (w 0x240c37b49078cbe 0x1f863f0800e9207 0x1b0a3eac7d5001d 0x2426339837f0c6e) (w 0x13ac2738445070d 0x10aa485c50b0a1e 0x1d84310490d8756 0x243e27383868ec3)) (q (w 0x18f4341491189d6 0x4dc00481349227 0x4de16d880e826b 0x212248ac441070d) (w 0x1a3a48bc4ff09fa 0x18fc34b468f8eba 0x246e33282db1233 0x1984374c74f0dd1))) (q (q (w 0x198248fc4a1123b 0x1f4400749218c76 0x248e39b87628fa3 0x249611e86210d06) (w 0x1b52343c6410d0d 0x81c12549278dd2 0x24ae13783729253 0x724175492d868e)) (q (w 0x24c631f8664925f 0x19aa372c8a90dc9 0x24ce0cd869b0eae 0x1a1249ac26f034d) (w 0x18fe332823d0c7e 0xdfa3eec7dd034d 0x18dc33949378d72 0x9d449a46378336)))) (q (q (q (w 0x64c0cb82ea8ce7 0x24e613d836e926b 0x244249dc9050d21 0x1d64378493d88a6) (w 0x14224a0c6e7127f 0x15844888387089e 0x250e30286070bae 0x10c24a2c3ab0861)) (q (w 0x189443249478746 0x188c31388369293 0x253636b86629297 0x161c2dc494f8842) (w 0x7042ad854092a3 0x255645c86ea92a7 0x229434949578a66 0x229614083728d27))) (q (q (w 0x253c0b34959868e 0x198c0b3495b8ffa 0x27a341c6830c7a 0x2576218842b00ba) (w 0x1b524afc91f02cd 0x13fc3fe49618e9e 0x13f427c885892c7 0x259e0e4824e92cb)) (q (w 0x10c421783b700c6 0x118c43449698136 0x22a43ad496b9102 0x1f023adc62106c2) (w 0xcdc3e348a9866e 0x20ac231883492db 0x16e4111824892df 0x21c24b8c44904e6)))))) (q (q (q (q (q (w 0x151c299497389f2 0x1ace359816692eb 0x3a3e6c7cd001d 0x1f640074935926a) (w 0x1a0e341823c8fb3 0x74a4bbc46b0959 0xf4c2b641d38326 0xaa24bcc5b90b6e)) (q (w 0x9d4126497b8586 0x4943e0497d837e 0x1d96380876492ff 0x23640b346658cca) (w 0xf441ea85ba9303 0x261631e87349307 0xc723aec75d0e3d 0x1cea4c3c1a1034a))) (q (q (w 0x10141f9473b8e9e 0x262e21889898866 0x263602a805b0181 0x1cfa38fc8cb0e3d) (w 0x7ac0e8473f8c82 0x205c0d9886883a3 0x26463a585f6931f 0xcaa4c9c6af06bd)) (q (w 0x8fa4cac35f11e2 0x1d5431546938d26 0x66c0008669132f 0x266e2e685f29333) (w 0x16e24cec7590e71 0x80411f499f84a2 0x18b431580009343 0x10bc1e583b68c57)))) (q (q (q (w 0x87c105462d8866 0x26963ac867e9347 0xc143ce49a78d3e 0xbd417b87aa9353) (w 0x26b6478832c9357 0xe1a4d7c2011019 0xa7c19749b1888e 0x190632086a69367)) (q (w 0x1472353c2fb0f3d 0x18f434a451d8332 0x26de17b8362936b 0x17da4c8c5471321) (w 0x232c36849b98a8e 0x18f631e86b08da3 0x1ac60d481f9049d 0x1e6a31ec63d0e69))) (q (q (w 0xbec3ce473585f6 0x26ee24585dc9197 0x1c9239cc9a50e71 0x89412547258e6e) (w 0x7a412549bd8442 0xb5c4da8710937f 0xa7c19549b58a6a 0x270e100857a9383)) (q (w 0x1a444e2c7590e41 0x2726188836e938f 0x163a4e5c2850181 0x1a7c19645b18b62) (w 0xca231cc6390662 0x15642da49cd8c82 0x1c864d28720939f 0x1422370c7550dc1))))) (q (q (q (q (w 0x94412649a58892 0x202412e878693a3 0x2756117825f13a7 0x26e24e9c89113a5) (w 0xbec41b49b98c3e 0xe8c261838693af 0xed24ecc4b1095a 0x276e25884ad079a)) (q (w 0x12ba4eec4f91055 0x12ba4efc4c70746 0x12042418509084a 0x10964ef89d9070e) (w 0x10c24f0c2c90c39 0x1d3c38749e38056 0x74c0f582e693cb 0x27a61d5843293cf))) (q (q (w 0xe1a4f5c1890a15 0x1cfc2e449ed8912 0xe8c215473f8d32 0x27c60d2829493df) (w 0x15b2463c8c7095d 0x27ce2da85b903e2 0xe1a4fac48b070d 0x12c24fbc4c3098e)) (q (w 0x133c1c349f9875a 0x267e2bf899e93f7 0xc7a4fec29705d5 0x22d429849ff8342) (w 0x120c1c348b59372 0x27464e885aa9403 0xa4614981a10521 0xa4e41785151061)))) (q (q (q (w 0xc6a49dc93b05b1 0x172c3004a0383de 0x281e2a28606940b 0x180430281f50ad5) (w 0x282e392857a9413 0x10aa506c4451229 0x279c1754a0f8892 0x1e463c8800e93cf)) (q (w 0x24ee4d9829f1275 0x28461ba82c506e5 0xdfc00089970d71 0x39401d80370d73) (w 0x5e408d811d01d2 0xa6414e8998932f 0x285622983869427 0x285e287840b0a15))) (q (q (w 0x28661c0838509a2 0x26ca50dc5450c05 0x24240cd49b3934e 0xdd411283709213) (w 0x287e2a58530943b 0x288628683d10a15 0x288e42c81290f75 0x1812512c3cd0765)) (q (w 0x1dda513c60103ea 0x127a514c7f70102 0x3dc0b14a2b923a 0xc343394a2d89fa) (w 0x28bc15282e6945f 0x1d6432f46738ce6 0x61c228850c945f 0x188445985f29463))))))) (q (q (q (q (q (q (w 0x22ce49f875e8be7 0x472519c62109ae 0x1ae251ac039060e 0x150251bc3dd07c6) (w 0xcb251cc3d30796 0x4945168a3b920e 0x28fe26484ac947b 0x290616c892102cd)) (q (w 0x1424285818308b1 0x16da521c3850706 0x155c2dd4a45850e 0x1bc651786f0948f) (w 0x28be09984db1156 0x2926232845d0d71 0x17dc12885450b75 0x27ea525c30506c6))) (q (q (w 0x113c50a49fb899a 0xf8409384da942b 0x3c10381a6949b 0x58a527c1cb0382) (w 0x5bc3c64a51824a 0xeac2584a538eda 0x26fe4df824e94ab 0x295e218802b12b9)) (q (w 0x1996310866502c9 0xfa431a86ad0d9d 0xc142fb43e98002 0x296625986cf8f26) (w 0xb6448cc9190dd9 0x297649082d894b7 0x24740b34a5f82c6 0x247c0b14a61893e)))) (q (q (q (w 0x14ea531c107123f 0x58a532c1c50ab6 0x7a40e94a6791b2 0x29ae1a4837094d3) (w 0x1d9631087650dd9 0x23644554a6d8942 0x1d7e3af862094df 0x1c42361c6c306fd)) (q (w 0x151c29786211246 0x10d428447119012 0x1c2e385852e9247 0x1bb2538c5ad0c01) (w 0x41c53646ed8e02 0x29ce21a841c94db 0x188419786410ecd 0x1a6635b869894eb))) (q (q (w 0x29de31082d90ece 0x12b253cc0fb05f6 0x10aa53dc4ab0062 0xdd253ec42f005a) (w 0x7d41ba4a7f85da 0x1d8e3b186209503 0xdba541c44914f9 0x1a6416e4a85850e)) (q (w 0x29ec1da84aa950f 0x10ac53e83b69513 0xcc01882e89517 0x2a3e18a8606951b) (w 0x1422548c4c91411 0xbc0e94a938992 0x58a54ac2e505ce 0x10342844a97820e))))) (q (q (q (q (w 0x29c42844a998822 0x233646686209537 0x1b3a54ec3050f25 0x14ba367c7f90e96) (w 0x1ba424f4a9f8a8e 0x2a8e06f82e69543 0x157c29d81eb0c0d 0x2a9e0e2853a954b)) (q (w 0x1af41bf4aa98abe 0x14ec01983b28d7b 0xebc2a14aab8a72 0x14e44618542875f) (w 0x1a7c3ac875e9187 0x1802556c32d0d3f 0x4cc1974aaf8aae 0x2ace0f6856a9563))) (q (q (w 0xdfa55ac13309b5 0x77c2aa46c18d82 0x2a2255bc52f0a6a 0x1c0437b4ab98992) (w 0x2aee08382d88def 0x2a22388c7111009 0x1a7c1954abd8986 0x201454f88088d3f)) (q (w 0x1c3e4b0870e957f 0x13624b0c33106dd 0x4a4459c6211166 0x1434244850e9583) (w 0x2b161c9841c9587 0x16d2563c3ab0955 0x20c4c04ac98aae 0x2b3604181649597)))) (q (q (q (w 0xbd41b14acf824e 0x20c4a7816495a3 0x2b4e0418774929f 0x227a56ac3130c09) (w 0xaa256bc4350896 0x64c0e742a9832e 0x147e0cc851e839f 0x82a104c1950411)) (q (w 0x64c0ea420b832a 0xa9e0cb82a683ab 0x25ea106c1950419 0xd444e9497b832e) (w 0x7460c981d093a7 0x8124d1c1951345 0x188c4564205831a 0x174e29385d2915b))) (q (q (w 0xe821cfc377073d 0xde41f543a186ee 0x154e291855287d7 0x17522aac5230aa9) (w 0x62c0dc45d58a4e 0x161629285848373 0x6f2234c37b08d1 0x62c0dd41bd8316)) (q (w 0xe761bb839c8377 0x14621cdc3770735 0x64428b45198322 0x146e0c8851a8a2f) (w 0x22da455c4f91155 0x63c15148b78c46 0x19ce00686728547 0x293a521c4e91485)))))) (q (q (q (q (q (w 0xde41f44a4f832a 0x28de1bc8a3687d3 0x253a524c37b1491 0x258c4ad494f89fe) (w 0x2b660b988aa92b7 0x2319c6330001 0x18bc00046358c6a 0x631880008c5f)) (q (w 0x13a012c6450049 0x191c02746318c92 0x191632980da809f 0x36a323c64f01b5) (w 0x19a40cd40db8ca2 0x193e335819a8c93 0x66a328c66d0335 0x19c40cd46538cde))) (q (q (w 0xaf634682bc8337 0xdfa334c6bb06fd 0x1b2c1e4437f8d7e 0x18863b386208793) (w 0x18a2335c7690c51 0x1d6432c46298ed6 0x13e3ac804e8cb3 0x195a323c7590c8d)) (q (w 0x1d3c01246578e9e 0x36e3a780da804b 0x19321e4c74f0791 0x1cdc318464d8e6e) (w 0x191638086448c63 0x1c0a32dc6b70cb5 0x1d54362466d8eaa 0x19c63aa86748cdf)))) (q (q (q (w 0x193a317c7570c5d 0x1d5c334464f8eae 0x19d63a487188cd3 0x1942000c7490001) (w 0x1d2435e46518e92 0x1ade39887048d1b 0xdfa329c7310ca5 0x1bfc366437f8e62)) (q (w 0x1af637f86de8d77 0x1b02319c6ff0c65 0x1ab431a46bf8dfe 0x64e0c9800e8c6b) (w 0x3a0cfc19f001d 0x65400741998332 0x65e0cb800e832b 0x3a0cec19d001d))) (q (q (w 0x1fc400746ad8fca 0x1b163f6800e8d83 0x3a365c7af001d 0x1fa400746cd8fea) (w 0x3e3b9800e8dbf 0x69a003c007034d 0x340d3400b8016 0x69e1be8518801b)) (q (w 0x146a28bc37d0a2d 0x14840d3451986fa 0x145e2908516834f 0x1a2a28cc5210a31) (w 0x10342d8451b83da 0x1a2e27e8a968b63 0x227a37fc4f9145d 0xc4b447018c46))))) (q (q (q (q (w 0x1c160b68a3c8e07 0x14ba38cc4fd14d9 0x12d435f473192aa 0xb3400647378972) (w 0x1d262038508859b 0x1c0621a84510e01 0x108a3a7c3890855 0x1b5c26e84a302ba)) (q (w 0x1d843b1893f0dd2 0xf8456247558ebe 0x1d660948a2c8eaf 0x1d9e3c981850f62) (w 0x1da60058007032d 0xd7a3b5c4df0a19 0x4a43d84773866e 0x1f9649f875e8f5f))) (q (q (w 0x279a3f4c3e11465 0x1aba3f6c00501be 0x161c4f947f18c86 0x227e4a681648feb) (w 0x20c09389698846 0x61c0c287750f62 0x1741f94a2f82d6 0x28f6218842b1467)) (q (w 0x29b609487e509b5 0x10d422b8ad3083d 0x2b163f88362952f 0x143256dc0df08dd) (w 0x13b42288add8306 0x2b8608f815095bf 0xa8a571c1e10545 0x1c3e64ae583fa)))) (q (q (q (w 0x107a3e6c00b001a 0x4cc041889f913e 0x20c21c889e95cf 0x2ba603c8164913f) (w 0x227a3b3c16b0ecd 0x12f45504aeb82e6 0xbb44b04aa18cc2 0x2bb64e9875a92c3)) (q (w 0x2002577c1e905c9 0x5bc4a74af189f2 0x1fc1cb842095e7 0xe5e1c4841c80ff) (w 0x1c4a57ac2ed06e1 0xe4c29784d70dee 0x1fc41af4af787c2 0x28b437884d88fe3))) (q (q (w 0x2be60b58793024e 0x10c253fc25114fd 0x2bee02e8003076e 0x2bfe5458afd87e6) (w 0x3dc24f86e506c5 0x1fe43c984bd060a 0x5ac0c181851122 0x28dc25c849c8dcb)) (q (w 0x59407f81050836 0x235c376893114ce 0x2c063af893f09ba 0x127c581c91d02c1) (w 0x2a7654e8362960b 0x299a52fc29f14bd 0x12ba583c4ad01da 0x3dc5504b0981da)))))))) (q (q (q (q (q (q (q (w 0x2a863c984630ece 0x2c2e1ca838b146d 0x298238dc6bf0e35 0x2c3625e80f702e6) (w 0x2c12587c99d0b85 0x1dd407b8083024e 0x5ac0c281870f62 0x2c4607b849e960b)) (q (w 0x1baa589c0830cc9 0x145424e85770e4a 0x2c5623183e10726 0x2c3258bc5151009) (w 0x1b6454b4b198106 0xcdc3f84a9791ae 0x2c6e0b98a2c8fe3 0x2c163c984bd1609))) (q (q (w 0x28ae07b8a2b1459 0x1dd258ec16b0fe1 0x2c743d881831632 0x2c143fc8793060a) (w 0x2b4c4ad4b0588c6 0x299c09387b10306 0xe2407687fd02d6 0x2c143ff84ab095a)) (q (w 0xcdc576495b8ffa 0x1ec45508ad38ff2 0x20240b584630dca 0x1ec40938b068dcb) (w 0x2b5a576c16b030a 0x2b1c4028aed119a 0x112c40486e50ffe 0x10d4285895b134a)))) (q (q (q (w 0x112c37248cd8a12 0x142c58287fd134a 0x1ebc26e46e58a12 0x235c54b86f71486) (w 0x14243fe880707c2 0x243c40688cd08b6 0x2afa3d7c80b070e 0x12bc1c483ab162e)) (q (w 0x1d8453389e501da 0x6143d88127100e 0xc1456248cd82d6 0x23343fc88910f26) (w 0x1ebc4d2844b1012 0x202c40686e50ffe 0x243c285816b0a12 0x1ec40928acc8dcb))) (q (q (w 0x5ac0c381850eea 0x1b9637288008f5f 0x1d943ff84631621 0x130c466c7930966) (w 0x1b9640583870dca 0x17941ba82510b55 0x894147495b85da 0x17da54bc37506e2)) (q (w 0x17bc399874b12b6 0x1b94400495b8e96 0x1ec40938a2a8dcb 0x1b9657886e49457) (w 0x260255fc4630ffd 0x1fc43fc4ad781ee 0x116452181870f62 0x243c285850902d6))))) (q (q (q (q (w 0x13342eb860505da 0x1fe23f8c6e5070e 0xcc41b386431326 0xbb43f88a710c3a) (w 0x5ac28485d70c0a 0x243c1c384cd0a16 0xa7c53b47f18dca 0xc4c3c987f701ea)) (q (w 0x18f42d547f785da 0x1fe4448863d86c6 0x180417685450fee 0x112c40485d70c0a) (w 0x5ac40587f1134a 0x243c28484350a16 0x1b963728387099a 0x1b923f8c3130c0d))) (q (q (w 0x1fde50b86e595e2 0x1dd23f6c0e10fd9 0x224454e490f959e 0x2a760b581850ff2) (w 0x60c3ba8b190f25 0x24fc27084d8959f 0x2bb6093875f1602 0x1ec2580c1831539)) (q (w 0x199c54e87af15a6 0x113c40486210d6a 0x5ac275850908a2 0x20343fe86e50fee) (w 0x2a7601684b08fef 0x1c02569c5450b69 0x230c402854712b6 0x1b64399841d0712)))) (q (q (q (w 0xf8440488d70c86 0x201c28f8435089e 0x1b94275880d0a1a 0x1fdc25988010ffa) (w 0x2c1628a85768e03 0xe1a583c6350d91 0x1cba278c4f109e6 0x116c25544f38c6e)) (q (w 0xd241b94b178712 0x12ac06f84709633 0x156429c4b1d895e 0x2c861458372963f) (w 0x2c8e1e783cb0b69 0x2c962dc83d30b6d 0xe5425080190845 0x17dc15b85d2964f))) (q (q (w 0xfec20e4b298bde 0xe2429c43ff87fe 0xfc620483f09657 0x12ba596c3410015) (w 0xfec2bb4b2f8712 0x19d43964b318806 0x1cb631b871c8ceb 0x2cce2a183cf0a75)) (q (w 0x12ba569cad30a5d 0x1abc1b143b18762 0x2cde50a850c966b 0x127259cc105146d) (w 0x98c0cd4b3b8726 0x2cdc261850a967b 0x2d061e58b1c967f 0xea458e4b438706)))))) (q (q (q (q (q (w 0x116c2e34b458706 0x2d265a1850e968f 0x1362380ca210e01 0x118c5604b4b824e) (w 0x1ffc2638b489583 0x13bc3d888011582 0x105c38084df1222 0x173c59e47019016)) (q (w 0x266c2f983630d7e 0x1b3c18285510a9e 0x1f2c3fd88030ff2 0x1d843a6864302d6) (w 0x1fe22a8c6210d6a 0x1d344988a590f5e 0x16d42a2876111ae 0x1b3e283880d0b0e))) (q (q (w 0x15463c984b30aa1 0x1ec42a88187121d 0x188449886b51602 0x1fdc367880911ae) (w 0x105c37283f71002 0x1c040b5880d1016 0x2b3c57687b08aa3 0x200c3ff880108c6)) (q (w 0x5ac406880b0f96 0x2d0c28446cf8e02 0x15462a886cf098e 0x1ec426f83e114d9) (w 0x201c2a8880109de 0x1b3e4a6841e8aa3 0x180a380c2ed06bd 0x19ec10247af8b96)))) (q (q (q (w 0xc4c1b742058ca2 0x14e401981ce8cf7 0xafc15447f78a76 0x1812487c2eb05d2) (w 0xe1a4cdc2ed0966 0x13141c34a598ac2 0x157429c4a6d8996 0x2bb608683b0959f)) (q (w 0x2cf629c83cd1555 0x2266244840b1131 0xbc0f582df039d 0x180a29fc4af0a7e) (w 0x43a5a4c5d9061e 0x1cec2e14b4d805e 0xe143724b4f8ec2 0x4cc26c4b518706))) (q (q (w 0x2d56099894e96a7 0x2d5e20284071525 0x2d661a5834d0f99 0x1ffa1cbc435072d) (w 0x2d6e1c48393163a 0x14243b384511121 0x200449185ab0a16 0x2c725aec9110dca)) (q (w 0x2d743ff8a93072e 0x235c39989310db2 0x201c1f085510c86 0x20244888b511002) (w 0x15442a285570aba 0x248c595841c872f 0x1b6423187e909be 0xf841cb880b11ae))))) (q (q (q (q (w 0x1fa628f88071002 0x24441c48a731525 0x1fa43ff8b450a7e 0xf8428f88d70db2) (w 0xe5c3038801100e 0x19d42c243978aa2 0x10042ca8217156e 0x14bc2bb857d078a)) (q (w 0x1b644f289c5083a 0x2d6c46b87610ebe 0x2d441cb88050a2a 0x177c401880707c2) (w 0xe5e40588010aa2 0x2cea29fc3e1100d 0x1324466459588c6 0x202c1cb85510ceb))) (q (q (w 0x1d942ca43979002 0x1d9607a81628aa3 0x1d3a3f4c003021d 0xeac29c48cd87b6) (w 0x10ac1e68a8a94e7 0xe2428a852e9657 0x9b432786889677 0xeb446284ae84db)) (q (w 0xe0c2eb8a088d13 0x158c2ab81d2918b 0x172415985d496b7 0x175c1c342b38b86) (w 0x2d7e021899896bb 0xe0c5b0c3a31639 0x2d9633486c696c7 0x2d9e1a383430f99)))) (q (q (q (w 0x2da613182670c6d 0x2dae2a681af0a61 0x10ba5b6c10702cd 0xac0e74b6f87b6) (w 0x16925b9c31316e3 0x180c1b7854504a2 0x2dde0c0837096eb 0x27b25bcc31306e1)) (q (w 0xf3c21549ed880e 0x2df608584ac96f7 0x27ba4d8c4431361 0x28cc21849ef888e) (w 0x22aa519c3ab121a 0xf6c2194b7f820e 0x22fe45f85f69703 0x11c21d7c1cd075d))) (q (q (w 0x37c5634b838902 0x230a5c2c3ab095e 0x2b3a5c3c53907aa 0x7a40e74acf874a) (w 0x2e2e231849e9713 0xf6c1d58abf09b9 0x127255fc42f0862 0x151c2d54b8d88c6)) (q (w 0x3dc2318a60971f 0x2646321899094c3 0x2e461d1868912b9 0x1c42481c9030659) (w 0x2afc1c488050a2a 0x1ff45a88a0d0862 0x49c0b28079072e 0x14340b58b010f62))))))) (q (q (q (q (q (q (w 0x1ff45a88a0d1222 0x199c35a8809072e 0x203446b86f70c42 0xf3451e46758cea) (w 0x19d455fc3810e23 0x1ff45a88a0d100e 0x19d64058801072e 0x1fe2580c29705c9)) (q (w 0x18741988b670eb6 0x5ac12881f10bf2 0x161c28685b90b6a 0x283426789fb1222) (w 0x2e4e1cb87fd16a2 0x10c42a180b314ad 0x2d4450685b90756 0x143428f89f309a2))) (q (q (w 0x283437289110b0e 0x2e4c1cb87fd16a2 0x2d445068675157e 0x1ffa33ac3970ffa) (w 0x137c4008b631582 0x13bc3d8880b1222 0x2d4450686750a12 0x18021cbc3970ffa)) (q (w 0x15842da86758c2e 0x2e4e28489110dcb 0x2be25cac5d90c09 0x49c5754af988c6) (w 0x61c3c987b10eea 0xe5c31387f9030a 0x2e662678910972f 0x2e5a5cdc50f0a1a)))) (q (q (q (w 0x20045cd853f8a7e 0xe5c311880d0ffa 0x2d9c0f88374973b 0x2e7e2ff85f90c3a) (w 0x20142ca89270ead 0x1ff4403851f1556 0x2e7c5d0c80b0ffe 0x132444c8507081a)) (q (w 0x10d425983d113f6 0x244429f850a973f 0x189c3fc8b9f0ffa 0xe5c4048623101a) (w 0xf845cb850a8a7f 0x203430088070c1a 0x29025cbc3970c46 0xf4c5cb4ba381ea))) (q (q (w 0x1fe45ce8b9f0a7e 0x20243118627101a 0x14fe1cb87fd1002 0xe4c2ca85150e61) (w 0x15142ab8805100e 0x161c3ff880b0b6a 0x2e4c25989fb0992 0x292398c7fd1002)) (q (w 0x18dc1cf8069002e 0x19a436183070d8e 0x172c27084370bea 0x187426d841f0556) (w 0x193436b8a2f0f9a 0xda4294893f0e9a 0xf8412881f10502 0x27cc32f86610cc6))))) (q (q (q (q (w 0x161c56688070b72 0x27dc041812707ee 0x1ffc3c987b10eea 0x5ac5508185030e) (w 0xf54488880b0a1a 0x1f2c3fd88030a8a 0xe5c40686250ff2 0x2a8440547cb8966)) (q (w 0xe5c31287f90a1a 0x161c4fb87ff0c22 0x1f2e40687cb0b6a 0x197c49f8a4d100d) (w 0x1ec43ba8127159a 0x5ac0c2818709be 0x1fe43e5850f0a12 0x2004398880d0c4a))) (q (q (w 0x1cc629f83970ffa 0x16b430e8a8116cd 0x18943fc8ba10b66 0x141c24584c3101a) (w 0x10d41cb84b313f6 0x114c50a84e7089e 0x201c1f08ae68f97 0x115c3ba84350ffa)) (q (w 0x2854273850b02d6 0x200429f87310f96 0xe1c20885b48a7f 0x61457c87b08e63) (w 0x19843748b108f97 0x2d6451547fd8ece 0x16d40f885f90c3a 0x189c40485870b72)))) (q (q (q (w 0x118c0b587fd0ff2 0x1ffc3c9880b0a1a 0x27ec26489110882 0x14fc4008397099e) (w 0x295c2a148058966 0x161c28f89f30756 0x202c55087ff13ee 0x112428681871002)) (q (w 0x1fe429f86231012 0xe5c402880d0c4a 0x20242248abf1222 0xe5c402880d0c46) (w 0x1f2c3ff48058a7e 0x242c400880b16c6 0x244426f853f100a 0x2022403c8050a12))) (q (q (w 0x201c3fc86270dca 0xe5c40285091222 0x136c46684a08dcb 0x197c330893f0dd2) (w 0x1ffc25e876701ee 0x61c3c981271722 0x1b9440686250ff2 0x137c48884ef0f62)) (q (w 0x242c40083970a12 0x150a372c53f100a 0xc4c28f84af169a 0x23143028b850756) (w 0x2dcc2a148078bae 0x175c4628605144e 0x1d0c21982b30a26 0x128c1bf83db0712)))))) (q (q (q (q (q (w 0x267437484bb09ba 0x198427187fd127e 0x1f2c07b84630cbe 0x200c40387ff0ece) (w 0x203440584730ff6 0x49c3c98a0d0c46 0x1fe40c287b11002 0x1b9422488090c4e)) (q (w 0x14fc402890b072e 0xe5e22089fa8567 0x1d1229fc3190c0d 0x17e42da46e58c66) (w 0x1d9e16586028e8b 0x15ba3d8c1fd0af1 0x64a3e5c3d503e2 0x12ba3fdc02f01be))) (q (q (w 0xc1441147fd875a 0x20160fc824a9007 0xeb425784811191 0x26c217480793f2) (w 0x4ac0978634901b 0x94c12b86489457 0x4b40988632945f 0x2a8627885089503)) (q (w 0xd7a573c4010b09 0x66a57cc33305fa 0x1f42588c25304ae 0x2e223e8c00d0016) (w 0x9225acc02b048a 0x1c3e84b6784f6 0x2dce07b87948fa3 0x92a5c4c27d0495)))) (q (q (q (w 0x26c2194b9184e6 0x2e5e240846e9727 0x2e764df81d5049d 0x93a06cc0d90545) (w 0x9225cfc24d1346 0x3dc4af4ba18416 0x2e960e0853a92bf 0x127256dc48115b5)) (q (w 0x14324a0c4dd1282 0xd041b84ba78896 0x2eae0f681d49753 0x16e25d6c1c10491) (w 0x13e40b24baf844a 0x6a41274bb1824e 0x2b4e45c8ad29767 0x2ed625587fb095d))) (q (q (w 0x25e25dbc29f05b1 0x92a5dcc1a104e6 0x26b41b04bbb8b66 0x2efe5c184ae977b) (w 0x10c25e0c0dd032d 0x84c4cc48c7918e 0x2f0e0e482e88427 0x2f160ca8193049d)) (q (w 0x14e42a181ed039d 0x2f1e1008238839f 0x12ba5e4c9a70659 0x2f2e1d689f90902) (w 0x8ea4d3c9a70651 0x1c842bd49b39366 0x2f361d585428e43 0xb9a0e7c3ab039d))))) (q (q (q (q (w 0x74c0d181eb0552 0x6b44cc4bcf921e 0xa7c2e341b5836a 0xddc5b2839a97a3) (w 0x2f4e4ce85c696cb 0xb5a5eac6870471 0x97c5684bd7853e 0x27a44638a5495a3)) (q (w 0x14844cc48c78756 0xf3c257437d86fa 0x6cc28b49e987aa 0xb141b3831a94ab) (w 0x8fa5ecc605144e 0x12cc59749a7934e 0xac0168542965f 0x2c060d48b0097b7))) (q (q (w 0x1a1c32082390652 0x2f7e28f854297bb 0x28325f0c5570a75 0x1e7a5f1c50f09d2) (w 0x27b42864be581f6 0x19a436e843e97cf 0x242c1cb8b9a8dbb 0x2fae1d2891097d3)) (q (w 0xfca5f6c1a913f9 0xf3c1db4bef880e 0x2fce1e683b697e3 0x2fd603380691331) (w 0x16d25fbc5150b89 0x2043bd4bf98ac2 0x258c1594bfb811e 0x2ff61c9842092c7)))) (q (q (q (w 0x26025ffc4390b55 0x6cc4924c01811e 0x300e083849e924b 0x1f12602c1250f71) (w 0x27343104c07824a 0x30260478826939b 0x302e3c482791069 0x303600580070d81)) (q (w 0x303e13a826f000d 0x304613a826f0ed1 0x1c0ca81930491 0x11c2609c00d0016) (w 0x343ea4c158906 0x20aa60bc0070016 0x2ccc1d94c1987c2 0x20bc1c988289837))) (q (q (w 0x7bc0f58248983b 0x11be241846e983f 0x91a5dcc5891771 0x15b2123c1ef03d6) (w 0x28542dd4c2193d2 0x30961b5831a9847 0x2fd2613c36b0499 0xf8420e4c29806e)) (q (w 0x30b61f0841e9857 0x13b4286840f02a9 0xc5c18c8006985f 0x30ce0e3824e9863) (w 0x30d65c285ff14e5 0x1da61bc5151035 0x1de06080c5081e 0x3061f183dd1491))))))))) (q (q (q (q (q (q (q (q (w 0x43a61cc31906e9 0x93261dc4ad14f6 0xe1a61ecbdb0396 0x93261fc45108aa) (w 0x2aca620c029005e 0x310e301860507aa 0x307c126805b0415 0x307e0f781eb0342)) (q (w 0x1072622c5470b49 0x142220ec49d124e 0x311e2eb8927942a 0x1872624c5d90c01) (w 0x180a625c9111536 0x31362ec861d058a 0x2832627c3e109b5 0x1c3c2974c51890a))) (q (q (w 0x2c7400283b498a7 0xf542b74c5588e2 0x31662ff81f518af 0x14ea62dc2010af1) (w 0x240411e4c5d8abe 0x31862ae838698bf 0x318e01d80391211 0x31962258099085d)) (q (w 0x2a2c1db84071479 0x13c41a6861c98cf 0x31ae48889a498d3 0x1d8a636c31305c9) (w 0x2d2a45dc5151176 0xf4c2b74c6f88c6 0x31ce188837498e3 0x3841544c7584ea)))) (q (q (q (w 0x2eec2b54c778586 0xe1422c4bbb87a6 0xb0c1724c798706 0x12b463b82e698f7) (w 0x2a2263bc31315aa 0xdba63ec4ab079e 0x92263fc26f068e 0x3741544c8180b6)) (q (w 0x1872641c2e905ca 0xe142738c858b1e 0x14242d8861c990f 0x3206640824c9913) (w 0x322e224845717f5 0x32360f881ed0499 0x2eee5f88bbb0861 0x323e1c083f31135))) (q (q (w 0x1f423b2c16d0ec9 0x206a648c2870502 0x5cc3ca4c938a8e 0x14342618a0c992b) (w 0x32664fb850e992f 0x326e50a8c3f051d 0x205264ec08f1025 0x124c4b24b7396e6)) (q (w 0x16c611485b0993f 0x2ad256dc4a515b5 0x343b44ab589f2 0x111e2238bf88ed3) (w 0x2e2a601c4fd1805 0x13dc5264b8b89ea 0x1d5e27b8756949b 0x2d0a566c4ff1599))))) (q (q (q (q (w 0x13e44714b4387a2 0x165627b859491c7 0x2afa3acc16d0eb1 0x13f45b64abf87a2) (w 0xdf60c8837c96db 0x23022a8c4f70aa1 0x13ec59348c18c46 0x227e27f889e964f)) (q (w 0x2502586c4fd1619 0x13e4530494189ea 0x6d60c581b494c3 0x10724afc4fd12bd) (w 0x13ec57b441d89f6 0x1d5627f875495ef 0x292a4adc62312b5 0x1408a4a4b8c4a))) (q (q (w 0x13d45c641138226 0x132e2658b62822b 0x2baa27ac62715a1 0x13ec58a4ad189fe) (w 0x2c564df8bba95d7 0x163a5c6c3370eb5 0x192c0484bbb8446 0xa454e40018002)) (q (w 0x192e0e3890e8123 0x2d2a54ec27d1845 0x14542984ca189c2 0x32962c089089947) (w 0x329e01985371755 0x32a6186834306dd 0x88c1054cab9826 0xdba656c2491902)))) (q (q (q (w 0xc346094caf861a 0x27ec56a4cb18622 0x32d61c985329967 0x32de03c81a90499) (w 0x1f3265cc7090a31 0x74a65dc311061a 0x32f664182a9000a 0x12ba65fc6130b6d)) (q (w 0x6fc4bc43b5876a 0xa41744cc18392 0x33160e48c429987 0x18b2663cc8f076d) (w 0x33141744cc980c6 0x14ec599856e9997 0x333e33b81b8999b 0xa6c19c80e70579))) (q (q (w 0x154e3968552857b 0xb92396c1e91905 0xfb42124cd19782 0x334e15282e4884b) (w 0x322266ac16b06e1 0xd0c1b885070a0a 0x22042a3888e9913 0x33660068bc499af)) (q (w 0x9bc13a8c0f0016 0x2c00686ac99b7 0x337613a826f181e 0x1c005800d0d99) (w 0x306e60d85428d9b 0x15f266fc3e109b9 0x10d43ab4ce187c2 0x339624284ac99c7)))))) (q (q (q (q (q (w 0x93464080290141 0x5841f086ce99cf 0x1b3e14389c882c3 0x27da4e4c4630b85) (w 0x7b46414ce989da 0x33b6018811099d7 0x336a039c0730459 0x662116c2790142)) (q (w 0x33be003800b001a 0x64a678c1c91999 0x33d60058cf3801a 0x33de3c4843910a9) (w 0x33e618c827506dd 0x2dee2b583d316f5 0x44267dc5470be1 0x129c0884cfd8992))) (q (q (w 0x340625e8b8a99ff 0x181a661c02b1985 0x333a681c3d307a2 0x7c46664d058c9e) (w 0x2bde2318af69a0f 0x10ba684c10b05cd 0x16ea685c05b00c6 0x1b642114d0d8892)) (q (w 0x2f2411d4d0f91ae 0x344e27c879e9a23 0x1c005800d0f21 0x2c00386de9a2b) (w 0x20c4684d17801a 0x34003819491a3 0x2c00387d89a33 0x6cc40947d9801a)))) (q (q (q (w 0x4943de4d1b909e 0x347e0b288e31a3b 0x145457b463f8c7e 0x1874281860495ef) (w 0x1c844724d2186e2 0x16bc30147218402 0x3242690c36f1a42 0x155c3fb4d2385ca)) (q (w 0x171439c82389a4b 0x1ab428a81b30e73 0x348c167829f1a4a 0x8040c98cef04a2) (w 0x303468b82810f9a 0x1da4006800b000e 0x24e469085cb0bb2 0x2a161b78281150a))) (q (q (w 0x14c42e285450f5d 0x14540d988b90e76 0xca435686a30d42 0xb3c11782011a4a) (w 0x2d9c3e647af853e 0x6541988d170f5e 0x1c0c98cef181a 0xd0c1a3800d0016)) (q (w 0xb943e847af950a 0x3400381930f5e 0xd0c1a3800b0ed2 0x1cec33047af950a) (w 0x80409287c296cf 0x348648283290656 0x158c30186191489 0x21a230cc7af150a))))) (q (q (q (q (w 0x183c30147af8a2a 0x2a160998d1c948b 0x17fc691c9110a15 0xd941b385b70ac2) (w 0x17fc6254d278c32 0x16d2694c5fb0ac2 0x34ae300861d0a02 0x18342db836b0a15)) (q (w 0x349c6948d2b0bfa 0x185c4934d278c32 0x161c4fd86010bae 0xd9c2884d299a4e) (w 0x15842d68c4b1222 0x161c4fd8d290bf6 0xb5a30cc6191a4e 0x14540d98c5b138e))) (q (q (w 0x11dc38d49c7853e 0xefc0f2855507fa 0x14d42be85c90b8a 0x8044e382390a62) (w 0x1c9445c89130a2a 0xb5c348899d0d2a 0x29ea34ac1b3053e 0x834039471b9402)) (q (w 0x836042885480e7 0x280608380f50f39 0x142a625c2011039 0x18741b582c91376) (w 0x205a693c6190b6e 0x21ac4378869138e 0x53c0298074938f 0x16c4286405382aa)))) (q (q (q (w 0x82c125407586d6 0x1d92694c0030056 0x34ae0998bd71242 0x1e6c40987b910aa) (w 0x1082696c4f91856 0x212c041842189fe 0x205a696cd2d0efe 0x1ee2697c86f17ae)) (q (w 0xf843cd88130eca 0x34bc09984f909ba 0x1b4c3338699127e 0x34aa696cd2d0db6) (w 0x1f0c4358d2f89f2 0x34b444387a5103a 0xb1c248845b1a5b 0x7ac1c4831d070e))) (q (q (w 0x147c29d85390352 0x34a40ea449185da 0x8fa0e8c1eb03a2 0x18ec48982db1896) (w 0x34c668f86610cc6 0x34b25b9ca0116e5 0x12b4257845b0712 0x13e469880ed16e6)) (q (w 0x3d43d14d2d938e 0x2d543bb4d318366 0x12bc1c48d311026 0x204a698c0ed16e6) (w 0x2202616c81d185a 0x30b40d98a41053e 0x34c40b386630dae 0x322c4e384f91a5a))))))) (q (q (q (q (q (q (w 0x12440e88cad12c6 0x112421a857f05da 0x15ea0e8c45708a6 0x238c1f0865f138a) (w 0x1f6464587e10402 0x2c00680071a2e 0x32c4188830d1976 0x11240c2850703a2)) (q (w 0x1d42dd837302d6 0x15fc2c485870c16 0x32fa03ac6191a4e 0x24fc52641d186ca) (w 0x258e46d88e28923 0x2c00749c78476 0x184449e85b4985b 0x1ab203ac1d100ea))) (q (q (w 0x746005800d000e 0xdba356c1b317ad 0x14c2658c075197e 0x244c4f287630bd6) (w 0x2bc41594cbb8d02 0x2f5c2f28530997f 0x267431d89e50b8a 0x6cc11c867f0d02)) (q (w 0x21a4100829f0a2a 0x21ac437881710e2 0x349e1a183708bcb 0x2f1e0d98cbb178d) (w 0x8e433f89051561 0x14545e389af053e 0xbec3d24bc78366 0xbec3d14cbb9112)))) (q (q (q (w 0x346064d2d9106 0x223c17d87a8981b 0x2f1e65d8d2d178e 0xdc40b58a29138d) (w 0x207464882010686 0x324613d828b04a2 0x1dbc3c181b31a55 0x271c040876d0f12)) (q (w 0x32ee0b581850402 0x8040998c8b1a21 0x8ec480841e9a23 0x344668885b49a57) (w 0x32ec1b883310c26 0x9ec65f8bc70516 0x186403a8cb104a2 0x3d40408a409977))) (q (q (w 0xa7c1b8816b0f4a 0x345c44387850686 0x13e46488bc71976 0x18643fb8cbf0bca) (w 0xa1c12880750a3e 0x32c413d82810516 0xa8423386469483 0x6d4323c0e501de)) (q (w 0x18fc32f81fb03fe 0x13e40408bb1138e 0x6143d281330f86 0xaac1a1837102d6) (w 0x2104443887d0f0a 0x15ea31fcd1710ea 0x16d4217857f07b6 0x239403c8c8b17f6))))) (q (q (q (q (w 0xcbc35189130e4a 0x94431f82010266 0x9ec65f82810516 0xa5c03a8cb1050e) (w 0x32c4143827b152a 0x258c11e463f80ea 0x221c08a885e92c7 0x2414374832f0402)) (q (w 0x1e125e3c67f0d02 0x8e4648c2010102 0xe9463584b3178e 0x4cc4b18bfb0756) (w 0x6a429c838902d6 0x9ec65f851f0a76 0x258e65882510516 0xd0c3098d111a2d))) (q (q (w 0x258c1b88bc78662 0xa1c140827b197e 0x258e03a8cb104a2 0x32fc1408251178d) (w 0x2f1e658828704f6 0x31ae64584f90d05 0x1344088848d0599 0x182c28483cd094e)) (q (w 0x5ac63585b50c22 0xb9c0768bc706e2 0x6a40e68963052e 0x186431f853b0a72) (w 0x32fc14082510a3e 0x1d4658828704f6 0xd2468e832c859b 0xa5c54a463f8662)))) (q (q (q (w 0x494425832f14e6 0x347c3de896509fe 0x18fc1b8816b030a 0x19fc34289051262) (w 0x1dfc100808111ca 0x147c65f82cd10d6 0xa2c143825100ea 0x271a03accb104f6)) (q (w 0x18fe0b582cd8102 0x188203ac0751481 0x35c2e4496397aa 0x290622685ba81af) (w 0x108a4b4c4ff12d1 0xb6a5e3c393011e 0x4943b24bd5820e 0xd61c4803498d7))) (q (q (w 0xd7a658c25f06c1 0xb7265dc2f502ea 0xadc0cd4d11853a 0x14fa68ec52703b6) (w 0x23c341453f8abe 0x2f462318bd09a5b 0x34c64ea88911065 0x239440e81b310f9)) (q (w 0x18944464d33847a 0x5d43d14d358c4e 0x2b1617b8ac49a6f 0xdca69cc27906e5) (w 0x6944ff4d3b84fe 0x240e48184da93ff 0x297e40a8b7314bd 0x4cc69ec08102c9)))))) (q (q (q (q (q (w 0x350610082cc9a7f 0x341a6a1c54f0d85 0xd8a683c8f70392 0x6c0de49a99352) (w 0x6ea0dec2390476 0x32346664d45803e 0x5d43ce4c8d8a76 0x192433881bc9a8f)) (q (w 0x2dbe03c8b6e837b 0x352619085970af1 0xdb26a5c9ff0415 0x1c942bc4d4d8662) (w 0x354604d824a9a9f 0xe7a6a9cbdb1835 0x2745cf46c98d92 0x9246408d4a9aab))) (q (q (w 0x3566097862a9aaf 0x31726adcb7314cd 0x115c2dc4c5d8382 0x9dc13987dc9abb) (w 0x3586225850e9abf 0x1a8431d8b73176d 0x2594099869e9ac7 0x9ac5ff4d6590b2)) (q (w 0x35a60d482dc9acf 0xd143ee4d6b81da 0xcb403c88049adb 0xb1c029480582ca) (w 0x20126b7cba91432 0x201631086670c82 0xdcc5088c391ad9 0xd046b64d71830a)))) (q (q (q (w 0xcb448381689adb 0x1df40b9879c9ae7 0x18126bbc2791aeb 0x40c3154d79862e) (w 0x35f65b982d89af7 0x35fe3dd816d0f39 0x36061a5834d0fb9 0x2eaa6c1c6f11499)) (q (w 0x28342844bab8056 0x361e23b85d49b0b 0x2d1a6c4c6710c91 0x4cc42c4b478b96) (w 0x24c445588589b17 0xbd44318bb70d2e 0x20a440a879d16e6 0x36362b08c228d2f))) (q (q (w 0x1a5e4148d470d2d 0x142a6c7c29f10c5 0x5526c8cb37099a 0x288c4e04d93891a) (w 0xa7c34f4d9590c6 0x1abc34e89c09b2f 0x366e30885b49b33 0x6146b74d9d8ac2)) (q (w 0x367e52f88629adf 0x1eec0928da192ca 0x232c6bb82791ade 0x9bc13a87dd0686) (w 0x356a6b7c81510ca 0x35bc4b284ef1446 0x9ec43086231aee 0x16c430e4d5b90ca))))) (q (q (q (q (w 0x356c34b4d6f8a1a 0x35de1768d9e9ab7 0x1e740b682fb1b41 0x20541a487bb024a) (w 0x33ea6d1c8650d2e 0x232c6cf4da58c46 0x4940b5881510ca 0x368c1b981850f76)) (q (w 0x356e4b286971ab6 0x18dc36184611941 0x27042d3833b087a 0x198c482893f130a) (w 0x297c63582f90cbe 0x2594099879d0f76 0x163c2a283f7030a 0x15fc42c816b0c06))) (q (q (w 0xc5c30e837110c6 0x1f7415583430bb2 0x9d413c826f0efa 0x1f6c42d883b04a2) (w 0x297e30c8861102a 0x32861988d951029 0x1a94498896518d5 0x35c43dd88151942)) (q (w 0x1a5c6ad8a5f0f3a 0x5ac1768da09943 0x494650837306de 0x356c52f8d710f76) (w 0xd1c3ee4a5f8d2e 0xc642b386089943 0xd0c1a3861b0fba 0x35e2304c911099e)))) (q (q (q (w 0x24442678d718bb2 0x1f746bb8c7e9af3 0x33e43ce816d1af2 0x13bc3dd8a230c12) (w 0x297c6ad869712ca 0x14d41df85548c13 0x10441c345558a62 0x217a208c5b91306)) (q (w 0x4ac6ac4a5f8402 0x35ea6adc6491ab3 0x10442864d7781fa 0x6ac5094d799586) (w 0x35ee0fd81ff0362 0x143a4e6c2011399 0x13a42768a0d13f6 0x143c27689fa9b2b))) (q (q (w 0x175c4d84d9f8a1a 0x17146c385c89b43 0x19b43a385171b0f 0x32826d1c6490c6e) (w 0x21c3194ca18686 0x363c40a4da78116 0x2b7622b8adc9b1f 0x10426d4c187174d)) (q (w 0x23640b444118912 0x35dc3244dab922e 0x241452f832e9b5b 0x36bc3488d7c9b5f) (w 0x35f63ff88151b16 0x36ac0ff81fb1b59 0x1f6c42d883b14ea 0x245e424808f122e)))))))) (q (q (q (q (q (q (q (w 0x21946c788cb1af9 0x24ea465c609102a 0x362c40a8b7314be 0x205414f8d649277) (w 0xb740d98da294bf 0x267431d820103f6 0x57c32f86611366 0xa7c040817304c2)) (q (w 0x61c2258b9a82bf 0xbe448b815f0efa 0x297c15a879d16e6 0x177c3ed885b1276) (w 0x205414f861910c2 0x358c4e0415f9b16 0x29aa48bc8151b16 0x1d940b187bb02d6))) (q (q (w 0x245c176879d16e6 0x20544e086a51262 0x245e0af861f1b16 0x368a348cdaf0d21) (w 0xcec4ce891311ca 0x197c331808104c2 0x6140b1877d0f76 0x1f6c42d816b030e)) (q (w 0xad417c81b306e2 0x1a445db82dd05da 0x245c198879d16e6 0x177c6c5815f0c3e) (w 0x205414f861910c2 0x1a462fe850a82bf 0x232c34b815f10c5 0x8ea0afc6090ffe)))) (q (q (q (w 0xc543ee460991b6 0x162c52c4697861e 0xca22c5c5b90b76 0x31045e048158402) (w 0x7245e182e51902 0x245e28a85c89197 0x187249dcc811741 0x7246ab49b38662)) (q (w 0xf543024a5982be 0x297e5a485d90ad6 0x174a535c1f5154d 0x11ee2f885f708f6) (w 0x1612279c4f30b09 0x1ad438045d387fa 0x316c01e872903ee 0x15fc51c83b30a26))) (q (q (w 0x16ec520853b0a82 0xf62ad81c50b6e 0x8e41fe81ad09e5 0x27144898c5b0afa) (w 0x218c28a875f0ec6 0x216c3ad83350666 0x7de10085910fb6 0x18dc1fe872f0b09)) (q (w 0xa6c380cc5b0afa 0x14543af89cd138a 0x16443ed885b10c6 0x7dc12982570402) (w 0x162401e87dc83ef 0x94412e88f30efa 0x57c2ab8b490eb6 0x1d1c6c3403d90be))))) (q (q (q (q (w 0x233e2a388ce8e53 0x14543af89c50af9 0xb0416282e49473 0x2a9e04788e29483) (w 0x112c5d0c1831b3d 0x23c3be88491783 0x355e09981651a7e 0x26a2402c2511009)) (q (w 0x18b442449a98c4a 0x7e451c83db07c2 0x944126824b038e 0x24c447180791352) (w 0x2194312885d11ae 0x358e0af88631052 0x341c2d782c30c39 0xbb446582e51906))) (q (q (w 0x7241b083630662 0x29644654d0791ee 0x2ccc4888d0704a2 0x1abc6b1851f0392) (w 0x21640af885f0c86 0x296641488650c4a 0x2c42683c6250c85 0x238c4d48d639b4e)) (q (w 0x29d4498829b0542 0x1f6c42d883b11ae 0x26a609982010c4a 0x218a2b2c565070d) (w 0x217c68386af1352 0x20a44328a590ffe 0x2448749a990b2 0x22ac03c80ed173e)))) (q (q (q (w 0xcdc3dd4a5991c6 0x341e0998d57065a 0x357c3ee85890b6d 0x145429885451692) (w 0x6a40e481bf10ba 0x57c4318a591acb 0x216442f88a30cba 0x1a7432e8d069afb)) (q (w 0x21846be87ff0402 0x216442f86430c4e 0xd8234ec9a91052 0xc8451c4805900a) (w 0x1d1c1cd8d8707c2 0xefc32486370cde 0x145445d85310a96 0x7246b2885d10c2))) (q (q (w 0x238c52c80190352 0x299c333899d13ca 0x216c310875f0ec2 0x217c43185df0fb6) (w 0xcd4199813302be 0x1abc4148133100a 0x201642c89a90d3a 0x17e40c48d810c39)) (q (w 0x16e42da827d04ee 0x13ac2c3844f166e 0x27aa52cc9fb099a 0x17ec22b891118d2) (w 0x16242db85b9164a 0x250c18786971abe 0x57c4d4886114b2 0x201641488050c4e)))))) (q (q (q (q (q (w 0x21840fb803d10b9 0xf642f836104be 0xcdc3dd88d91aad 0x1ffc42c8829007a) (w 0x26a434e86af100a 0x7de2a28b3a807b 0x2b242da843110ba 0x1e40478c8b1092)) (q (w 0x1a9445c893111c6 0x804099832d0d46 0x218442f87ff10b2 0x1a7643188290c4e) (w 0x16244fd86971285 0x189c430869d0b0e 0x1df234bc15f1052 0x271c1668c8b1742))) (q (q (w 0x1a5c19b83570f76 0x80401e862710c2 0x20a442c88050ffe 0x270a01ec9a910be) (w 0x6fc64142cd87c2 0x8f40d48c8286af 0xf64b2803c8d2f 0x142a34ecb6f0af5)) (q (w 0x3b417447ff93f6 0x26a622a8910900b 0xf601e8d471051 0x270e2748a151b3d) (w 0x271e1008bc911c9 0xc446b68d3b0fb9 0x27ae0af803d061a 0xdc41ba82851ad9)))) (q (q (q (w 0x8fa4f5c03d13d6 0x207a46dc16711b6 0x128a52cc7d10ac6 0xaca59dc37706f6) (w 0x1e40d48235049a 0x2974345423584a2 0x26c4df4b6f820e 0x2f2617786489743)) (q (w 0x341e115822511e5 0x1e526a3c61b0c09 0x1e5a401c9ab1006 0x2dca4d5c9ab13ae) (w 0x23c0b349d78926 0x97c3ad4d5781ee 0x34660058d189abf 0x1fda1f4c3fb07d1))) (q (q (w 0xbdc3bb4d6583d2 0x18c1f84d6d8f16 0x35f60c982e487e3 0x360641380850ef1) (w 0x20ac4188757105d 0xf844b44d8b904e 0x36ae315872a9b1f 0x32d26c1cd831761)) (q (w 0x7146414cb58352 0x149c29185ee9b5b 0x6a417682e89b5f 0x181a6d8c23d06c6) (w 0x41c40b4db38aae 0x346164db590b2 0x175c3024c2d800e 0x36e612e8d409b6f))))) (q (q (q (q (w 0x22226bec1971af9 0xde44b449af935e 0x97c5624dbb86ee 0x1a4c16e4dbd8c4a) (w 0x357e3138d5e8d27 0x215a6dfc3930a69 0x1b2a6e0c81305ee 0x1b2e0058007001a)) (q (w 0x2c003800d0d89 0xa7c23185c89b87 0x1f7c41e89089b8b 0x210c4844dc790ce) (w 0xc2a6e4c7eb10ee 0x804558430b9266 0x2ac62c38ac89267 0x372e09883e709b9))) (q (q (w 0x328a6e6c21f1a31 0x165443e4dcf8366 0x13542e44dd190a2 0x18644444dd38afa) (w 0x49c44f4dd5910a 0x34fc3c24dd787c2 0xd1c1a18cee9bb3 0xd1c1a186cc9bb7)) (q (w 0x377e47288509bbb 0xa3a6f0c2011109 0x269a6f1c1a3034a 0x9843bd49a78402) (w 0x4945664de590a6 0x984092876e9bcf 0x37644354de9980e 0x37ae1f386309bb3)))) (q (q (q (w 0x1f826f6c28106dd 0x37be006800b000e 0x21c26f8cc0514cd 0xc3c5ca4df38266) (w 0x1e6c6028a2c9beb 0x28b4040876c9bef 0x1df26fdc1651bf3 0x23c5d84d3d9a7a)) (q (w 0x23f618888fc9bfb 0x313a6ffca411905 0x37ba700c1650de2 0x2dda701c3450682) (w 0x30046f84b778692 0x381648e88aa9be3 0x23c6024e079716 0x27aa704c16702c6))) (q (q (w 0x12a42a149eb8302 0x10242dc4e0b85be 0x1dfa706ca33121a 0x4cc11d886d04c2) (w 0x1a1c320832f02ba 0x4cc3bf4e0f8402 0x38460b381630102 0x230a596c3451659)) (q (w 0x384e1d58b87168a 0x1fb44878033179d 0x36b60d18dac9c2b 0x121458e4e178622) (w 0x12ba70cc3ab158e 0xd1c6f64e1b8756 0x2c0038cf29bdb 0x187270ecc8319e7))))))) (q (q (q (q (q (q (w 0x16bc03a4e1f89e2 0x388e099884a9c43 0x38960b38163011e 0xb9454a81e906dd) (w 0x38a61d588c89c4f 0x32160d283431909 0x177246cc8d91a3d 0x53a672c9bb19ca)) (q (w 0x295c5e6414f8302 0x295e2e5861c8303 0x289601884a71449 0xdba715c229051d) (w 0x18e6128865f0c72 0x38b66f182cb0cf5 0x2a52717c03303a5 0x158c54a4cbd997a))) (q (q (w 0x199609286649c63 0x38ce52888ab0f79 0x2292477c8ef0475 0x21442b48a5868a) (w 0x8343c44e358f16 0x34c61178d30841b 0x275a68ec18b1a39 0x27ac01e49d7859e)) (q (w 0x2ff627d8bfc93d7 0x359a615c4f71855 0x13e46e54d678c4e 0x2f1e27d8bc69b97) (w 0x2352696c4ff1a59 0x188c62248d58c4e 0x154e2918552988b 0x35ea6c6c3831b19)))) (q (q (q (w 0x13ec6ab4d7b831e 0x13f627e8a6289f7 0x13ca531c16f1bad 0x69464444f38a4a) (w 0x284e0c78a129913 0x343a600c4ff1801 0x13fc5894d0f89ee 0x313e27b8c4e9627)) (q (w 0x2b1269fc4f91a7d 0x13dc4684ac58c4a 0x211408a883a89ef 0xb45df437786ee) (w 0x311443640918122 0x2efe1118d1891a3 0x32ba6abc5890b71 0x31ca657c3431bc6))) (q (q (w 0xc346934c73850a 0x2c661288b189a4f 0x30840d1831119d5 0x20456b4c2180ea) (w 0x37ec092876f0f1a 0x34f256bc6210cce 0x1eec46b8931024a 0x375e07b8a509a7b)) (q (w 0x61c0c2816b15ad 0x61c0c2816b1a7a 0x3784130878495af 0x9844e34d3d8402) (w 0x2b0c26849c78102 0x364c2854ac38a1e 0x5cc3cf44e989d2 0x5cc3b74d938efe))))) (q (q (q (q (w 0x2040b78bb09bf7 0x38de3c4886f0f8e 0x1df442c81731a7d 0x5b43e24e398f3a) (w 0x38f60b68a509c77 0x294e529816d1bf5 0x12845c5839310d1 0x1e8c671879e9bf7)) (q (w 0x12cc25e850f0f4a 0x23946e8886a99c7 0x8ec6ef89af19c6 0xdd2671c22f17f6) (w 0x2b5c6e8cd270e5a 0x2ab41008d169c7f 0x39063658def0252 0xcc41a383491c7e))) (q (q (w 0x38fe56b8d2706e2 0x1d646b784ef0d95 0x235c2f989310b96 0x1f7468a8def097a) (w 0x26ec6b74e438d9a 0x28343884e458a16 0x391e27389111216 0x1d843748a1919c6)) (q (w 0x38e43b186d71226 0x2fea671c8d71262 0x33340d4823d1c8e 0x244c28f8a1919c6) (w 0x3914721827f0ec6 0xc441b982ed04a2 0x338e56b8d271c7e 0x221c723820d11c9)))) (q (q (q (w 0x9fc3b1891319c6 0x9447228a191c86 0x38fc176831106e6 0x1ae2671cad71a4e) (w 0x2ab4271804d031a 0x2d2c26e80f101f2 0x118c680812906ee 0x24fc3b086e9097a)) (q (w 0x153c2e68def0ebe 0x12f445f85f30a46 0x30346e18d150d96 0xd1c1a48ddd1942) (w 0xbb41888ce30662 0x3c656b8d271c7e 0x13bc6f78ac10d95 0x30341b98e4509be))) (q (q (w 0x3e669388fd12b2 0x3e419883491c81 0x3c44ac88fd0fba 0x33ca078cad71a4e) (w 0xdd41a38c8303d2 0x349c078831316f2 0x1c4456140f195ae 0x10e45fe40f98a1e)) (q (w 0x3e650c80f88be7 0x1e92388cb3b1075 0x2c0a41dc85f097a 0x4945164a19824e) (w 0x1e9c6038a2c9583 0x3740884ad790c2 0x145424c8a9e9607 0x12f43c687a914a2)))))) (q (q (q (q (q (w 0x1e9c6eb87c49677 0x28446094b4b90c2 0x338e47e82b304f6 0x1f0271cc9311c65) (w 0x217642e87a31bae 0x21943d58dd70f91 0x390621e86be9c7f 0x24ea495c3451255)) (q (w 0x6144524e4383da 0x14c40118b64914b 0x392e0b9878a9c93 0x2c220b0c12702c1) (w 0x7a465e4b098712 0x6141b94e4d9906 0x39460c287c49c9f 0x393221dc43b1c81))) (q (q (w 0x2b343c34de39bc6 0x39060b58187180e 0x23621abc1a306ad 0x4945894e5397f6) (w 0x395e092832a9cab 0x39663d4816d0f8d 0x2fea5d4c30d1751 0x251603c8c8b128a)) (q (w 0x6061d584490301 0x28272dc31106ad 0x23444384e5d97b6 0x61c6f148d190d2) (w 0x16fc2f84de386d6 0x2a142a3893309b2 0x7443668c0d1bde 0x391a72fcdc31a2e)))) (q (q (q (w 0x294c68f4e4789d6 0x397c13f8e4717f6 0x1d3472284df09de 0x1d8449886f70c82) (w 0xc441b288d70c42 0x378c6938e4d05da 0x106c5b24de38566 0x59407985250b02)) (q (w 0x2a7c2be84bf0982 0x26440928e3d18b6 0x303436582010a2a 0x345c0e886cd1a2a) (w 0x271446b89311b86 0x391e3b089e50ebe 0xa5c03c880713cd 0x38440768e0f11b2))) (q (q (w 0x235c49886210566 0xacc46b89311bb2 0x3c40c281871ca6 0x391a707c16b0566) (w 0xc4468a86cb02da 0xdd41a4834705da 0x378c70783731a4e 0x378e15980f10926)) (q (w 0x1b2c047816d0cc9 0x2a52332cd150fb2 0x7e41944a9595de 0x10f44844aef8662) (w 0x383e07b8e389213 0x1df42e685831211 0xc1c707886310be 0x2d2c2a388971126))))) (q (q (q (q (w 0x100415b893110ba 0x1ea4637879e860f 0x137c183879d0f1a 0x31142d5857f0c3a) (w 0x61c37b825106d2 0x6145a5885d0a8e 0xc1e2e5816b1262 0x32843658dd71a29)) (q (w 0xc1c4c849098686 0x1d844f2874d115a 0xdbc1288c450a4a 0x2d2c63f83571212) (w 0x61442e8763130a 0xc1e46b893102d6 0x12fc54f80f316c9 0x1e7428a8a5117fe))) (q (q (w 0x2cec43187bb0efa 0x1004183883b0786 0x94462285ab0a4a 0x21742a3890906de) (w 0x6140c38b4b1c7e 0x5ac6f18c7f06ae 0x1d844f288d71262 0x2172183c763130a)) (q (w 0x12fe5a58e3f1322 0x3bc03d8b070735 0x130454f8b1301e6 0x14545118a511a3e) (w 0x218c3dd877d0f3a 0x20ec44988971676 0x38fc42e84bf0a8e 0xbb40c281871696)))) (q (q (q (w 0x1d8449889e5060e 0x3402183c16b11ae 0x31bc6f744bf9432 0xd2428686cb09be) (w 0x1bdc4ad8371086a 0x264446b864305da 0x31d43ee8547181a 0x345242ec92d1a4e)) (q (w 0x1b340e8885d097a 0x24b463a8dc30fba 0xc1e6f183071a4e 0xe242e48bed0a69) (w 0x217625684af08b6 0x1872449cc7f0ed1 0x22b61a3858d8b1a 0x345c60681a91945))) (q (q (w 0x201471949099906 0x2c72402c9750352 0x201430e83890a06 0x321c1288c450afe) (w 0x31fc48483431952 0x27944c282ed0b96 0x1d8c4c888c11262 0x5ac2a388d70ec2)) (q (w 0x74250cce5b030a 0x64c6428cdd1252 0x28342358485121e 0x396c28484ad0882) (w 0x24a640389df1222 0x153c21e803b0791 0xf6c26e8461126e 0x141c4fb842f07ee)))))))))) (q (q (q (q (q (w 0x18ac36383a11252 0x1e403d88690c5e 0x213c49886f702ca 0x1d8407680ef01e6) (w 0x1e0c5338b1311ae 0x21cc44087a312fe 0x124c50c87e3107e 0xc1c0c3818502d6)) (q (w 0x6a45cf403b9bc6 0x10bc1c483ed0a6a 0x141c26189f71192 0x5941d0c85d00f2) (w 0x24c44ce89e501da 0x1d7c3b08a6710ae 0x14540928b1311ae 0x223c44487c90f16))) (q (q (w 0x378c183803b1106 0xee0c3818502d6 0x25d440281a9184d 0x1e407684af0712) (w 0x24c40b588d91c66 0x6143b089e511ae 0x378c183803b0966 0x24c457489288793)) (q (w 0x2c4c46b80ed109e 0x10f64bf878314ce 0x26744f280ed10b9 0x4943af876114ce) (w 0x223c44487c90a2a 0x378c183843d0792 0x12cc0c3818502d6 0x42c60a403b8076)))) (q (q (q (w 0x12cc25784ab0a16 0xbb454f88bf0712 0x345c60689090a2a 0x1b343b089e50a8e) (w 0x349c4968c7503a2 0xee6f183070076 0x59442980ed0741 0x1f146038e4114a2)) (q (w 0x221428a816b030a 0x349c4968dc28743 0xe8672d888b0742 0xe821e4c1851c81) (w 0x1d84498899d13ca 0xec43f88d70ebe 0x38da01dcde3060e 0x1d44ae8dd903ee))) (q (q (w 0x6140b582b30892 0x5ac1598e09030e 0x29443e041f7830a 0x24c44f281f7060f) (w 0x235c3b080ed021a 0x5ac15980f11842 0x279a0fbc03b030a 0x23ec5078a83094e)) (q (w 0x24cc1f082970fb2 0x14542be83db1bde 0x345c10081d1181a 0x18843af8641138a) (w 0x7dc47e8d2712b2 0x7de01d82b301e2 0xe866548e5b1825 0x7dc21ec27b1772))))) (q (q (q (w 0x37a411d403b8076 0x1884498868702ca 0xacc5fd820111ae 0x1f0c72a878483ef) (w 0x384c0fbc1f710a2 0x6140b5803b0a3e 0x201615980f1030e 0x13bc1a48e4506e5)) (q (w 0x24261a38d3a90bb 0x19944848a5303ed 0x147c70b8e1310ba 0x201415980f11a4e) (w 0x396c67841f78076 0x7de01d81f70a3e 0x6140c3894511b1 0x7dc15980f102d6))) (w 0x6658076 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1582191371073917348503010435743750),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(18,127242025229758921382625287),(26,6124994650490130194503),(29,9150620994589386866782),(30,14362869846),(39,126033247002113479417102347),(41,544755279439118145865691332752),(57,4787153802823830214726680507973770),(58,16175136961),(59,435806883542358030672054009992),(63,100949106390483070995275783),(72,968356393055805575),(96,2028466291749516073564784185065478),(107,13651108582381641228307),(108,282280555164959807612756787240),(109,127242468005662085500534803),(120,7896075758889675243567),(124,1117010369292394656),(137,14362787991),(138,12618090910408166268998),(154,1278107),(155,93698835389548385819475990),(167,66498041368780108440174737),(175,14362787926),(176,2170450587824128617940608870432782),(192,72846304045475188767572112),(201,91819019944070),(202,94018043199622),(203,98416089710726),(204,124804368777350),(205,14905419600110310195234),(206,95117554827398),(207,99515601338502),(211,194621209362531),(218,2089335797133173826439968242941962),(220,10846928735012546469894),(221,10847144907794660253702),(222,411078048925814595148352666896638757109794),(231,69823804979453883109982342),(232,1035926881885814886),(233,1035923583082487942),(234,1035927981128999046),(251,9150666030585660571742),(258,2150183021712667094620374800023562),(260,11678351531),(261,11544125578),(262,927820695726317583),(265,16616688737389691836617105506075492358),(278,62266800964111105835221126),(282,51680335159311),(291,833262149740863630),(310,2271877479334687806636249575604240),(328,1080969475564880016),(329,1035933475129811008),(337,282280554095039643588122443794),(339,12215287987),(340,12081062034),(345,11677712430),(350,129359342861335169339727897),(358,13355929156955451023407),(387,86446682307337515656544278),(389,2434136759790973803798492227059736),(427,101167352111273),(443,1540348726412509251),(446,29922832695026112912244742),(447,14794739153262386675778),(459,136903761993935),(461,12027664488512367419398),(462,12027736546106405347334),(463,12027736550504451858438),(464,869295345209041068),(471,1040455772629557383),(472,1040450275608019079),(474,69521204589668203077222534),(484,10552618580186109968463),(500,262471398731836522570574807046),(501,12175328519691929477130),(504,130305953980587),(511,12322848430735546228806),(520,1085489020795486384),(526,26599578134329822517215302),(528,1504246261309030414),(530,968387732962459787),(541,122407908650548009959440401),(542,9150670554526924595375),(547,1121528814205788361),(564,12470404365078758055954),(567,121510397894802),(573,931043344366741608341088698420),(584,15385066493217537122333),(607,20106906146111506177694160173532364814),(613,136903627759817),(628,959370085461631116),(632,14832697501),(633,33853944681719847509622818),(634,96718234826095207838384153),(635,576510785384349713),(637,10551929466763308433433),(638,3247018808627060539418),(651,194620672491619),(652,194621209395299),(653,136355079839911),(654,1884387),(655,227),(671,1121523315305357481),(680,38689869442725882091987023),(681,297137347494716228791800496162),(682,891425031574052344718489354278),(690,1085495617529675945),(706,1639371844329504812),(709,9187564032779745624237),(710,1098999269116313773),(714,103367400792108542938767439),(728,15906513073),(745,1639371844329496620),(746,1675405039931916340),(754,9150620988535831134255),(761,100949475365900790123339790),(772,1292559484488859662),(780,16712081601),(784,28992077918),(788,1819525176011653184),(789,14351864145614343323654),(790,8486466158039661658246),(791,14499438098204019736582),(792,128451098641342737766514699),(793,14942159955973048975366),(794,15089733908562725388294),(795,15089887040847405711394),(796,10589300394195723567130),(797,3449143),(798,316946806048744554688024018976),(799,5940261445691999862801),(800,3547451),(801,27717009502),(802,129660319644891343849947155),(803,126034759855805555414343699),(804,14315123789751604543522),(805,824254949143756935),(806,3481873),(807,14499591230488700059682),(808,14647165183078376472610),(809,14794739135668052885538),(811,3449113),(812,3416349),(813,3547421),(814,3383583),(818,74960522083573860844699742),(819,3547423),(820,14499591248083033849922),(821,1801510777502171200),(822,3187043),(823,3187015),(824,3186983),(825,7121267468502220062867),(826,1121526614914212056),(829,1121502422705299632),(830,3383599),(833,28411527860064937077555214),(835,3547439),(836,972895730972352647),(837,1288077325875019802),(838,14647165200672710262850),(839,3383607),(840,1121531012155121824),(841,16624574905800796888285198),(842,19940752691209069401735408180477222959),(843,91280688606981318882222094),(844,3547447),(846,109415461452963107158966287),(847,576512433376870426),(851,66526493745207),(854,11437499296285676986415),(856,96216797241383),(857,316941062212147251711582584846),(858,3547457),(859,3285347),(860,2028448957264014187361744988487686),(861,3318091),(862,3318097),(863,14942313105852063088706),(864,80273610948722),(865,15052993570294320398402),(866,1080944184179867760),(868,15053002578592818323462),(869,810742502202245148),(870,1116991675178483832),(871,1085473625686335657),(872,3023183),(875,3481935),(876,3514703),(878,277328795044833386145847509058),(879,80273610948714),(880,3187027),(882,13761568335255637671942),(884,3449175),(886,3514711),(888,2842911),(891,3514715),(895,414381198463467542),(896,492747478663925329136374149912835142254626),(897,64685206127272410331078795),(898,391846155748876313),(901,316946806196426614562297086022),(903,2941263),(904,1540348726613663766),(908,576509136654090295),(909,8154433776310325674119),(911,3023211),(912,3984978645766543630350),(914,3481963),(916,123324084731801904668377138),(918,828762948831158441),(920,8892375600151817486536),(922,927808048926761015),(923,122408203798455938494070850),(924,287236849347309189185243791398),(925,3449203),(927,1400682712608161842),(930,9187582063123053093072),(932,118761216123083),(934,3449209),(935,114363102478407),(938,38688983926947801589170246),(939,100949254004974105169363023),(940,1288079527045734425),(941,4722789856972772868128),(942,3383659),(943,27918336094),(944,28186771550),(945,28455207006),(946,10551960978765352484889),(947,1121523863249158325),(948,98968060395688),(949,13959954525),(953,11806492703664302719005),(968,80273610948632),(983,1035891143395270746),(984,1630362445917470765),(997,1117024664621359281),(998,810743601982406702),(1000,819754099772031030),(1002,864771402066083904),(1004,927840490828922958),(1006,963869287847886934),(1008,80273610948698),(1010,23287824478),(1012,100065692762251),(1014,1035943925054292115),(1016,1121523865061171383),(1018,9150670554527931408584),(1019,8560329705972183711912),(1021,116009685147786),(1022,972895730904776839),(1023,136903963279520),(1025,136351656190009),(1027,968387729405624455),(1030,936862535503962251),(1034,1414189110893363247),(1053,117655865213017),(1070,1116998822540869789),(1096,864786795631353905),(1097,7121271973751383515304),(1098,1080930438539124793),(1099,196819561537571),(1100,14832836817),(1101,113813011112078),(1102,1612398074985767010),(1103,4169319985712998858769),(1104,1360113478899417105),(1105,3383655),(1106,132504104575133),(1107,2941231),(1108,1035913683047817277),(1109,157236269940758),(1110,1098999269116354733),(1111,15435874331),(1112,3088695),(1113,4722789871818260496410),(1114,2454451367926602397904283508342822),(1115,36574286196931022469922886),(1116,3481959),(1117,38689869460746878073749542),(1118,1035907085977903119),(1119,4722911475605470642232),(1120,4464634545523806421080),(1121,9150666051479267770566),(1122,1121528264047395029),(1123,1040449725315334286),(1124,977397681265098894),(1125,1040432681274704047),(1126,114363101438023),(1127,38690090848697360352673840),(1128,111230326070596805665177648),(1129,11142297321521979711530),(1130,11806425149669892284448),(1131,28723642462),(1132,702631916922470414),(1133,28411490944058791521599502),(1134,1080949679992610877),(1135,6040510487),(1136,101167352135703),(1137,157236269940750),(1138,1360145914559586318),(1139,7637848342013284106256),(1140,113812742217870),(1141,936862535705477259),(1142,118211527385238),(1143,28411527860067136100843534),(1144,2629947),(1145,1121528814205984944),(1146,12876277769596593307714),(1147,1044962122311065775),(1148,559606930624056423382736355374),(1149,132505648357536),(1150,1085473625350676640),(1151,132505648308384),(1152,2744623),(1153,28413151371721600210911258),(1154,3416379),(1155,2580767),(1156,106114483224721),(1157,14497210528),(1158,1040449725382910154),(1159,100616455241874),(1160,1810632),(1161,3481903),(1162,116562259992776),(1163,13651108587333000773682),(1164,2810167),(1165,1292563883072208918),(1166,2810143),(1167,28413003779752411122581526),(1168,2547999),(1169,14765719633),(1170,38689426680315922522431502),(1171,132505916866772),(1173,869290946961080477),(1174,106114617548960),(1175,1040432131183337622),(1176,3514655),(1177,1414189112973738031),(1178,824241204979908742),(1179,14315123807345938333762),(1180,1085473625686343855),(1181,96768768704678),(1182,16175046865),(1183,3416411),(1184,27506309415048039130251290),(1185,136905372663992),(1187,968388282987126926),(1188,1117010363989803073),(1189,136352327802993),(1190,2744607),(1191,2951834874649145196561),(1192,132505111470256),(1193,1085494517078286505),(1194,2941271),(1195,1544791853705510950),(1196,132504104575136),(1197,1020120928945452853645913292880),(1198,7674777888649368436870),(1199,3247018808625516978190),(1200,106114683740217),(1201,4722789847626051567654),(1202,1753183),(1203,1040432130981970062),(1204,2914918868503589240846),(1205,126450683011155),(1206,85769557909565),(1207,105558955417664),(1208,1085481321395232934),(1209,16643981407),(1210,13208413754460270542886),(1211,972895731307430035),(1212,9150670557827942449320),(1213,16443138194),(1214,869295345141883022),(1215,126454307012635),(1216,576512431497592846),(1217,132505715417264),(1218,3481969),(1219,136351858475181),(1220,941366134862626954),(1221,113812742193290),(1222,6494024117452704669832),(1223,1035927975893524519),(1224,38690090848697360352739384),(1225,15200693613227128848416),(1226,38688024574644483155820570),(1227,3122240455364105195389349438561857214248787978),(1228,2028404384168011861222355525255174),(1229,136905572950073),(1230,3416435),(1231,132505110683697),(1232,1360145914492403726),(1233,11879669898),(1234,132505916866767),(1235,3947873475242431397902),(1236,14832771217),(1237,136352327213111),(1238,176475643133978),(1239,136351119769643),(1240,132505379938511),(1241,134156258082877),(1242,31133455732197912253710374),(1243,96718788480624496352821280),(1244,113643491664804369251631160),(1245,136355885293748),(1246,103915594293390),(1247,96218677321870),(1248,1414193508939915290),(1249,1121528813198770333),(1250,3416427),(1251,4169446078806990471185),(1252,13651113095330339184727),(1253,58336906516558436010918024),(1254,4722848419710847303727),(1255,1085497268072218825),(1256,911176765543606636347134902352),(1257,1080959577744744497),(1258,1080943079768596527),(1259,5838921751),(1260,968389382498779286),(1261,8486470663288824971398),(1262,12885680192),(1263,118211393167510),(1264,1062970470956474549),(1265,936862535235461255),(1266,3449191),(1268,128107534688406),(1269,117658281451606),(1270,121510599155912),(1271,1085485721589465289),(1272,8855301946026721869968),(1273,9150670557827942711496),(1274,134704738697416),(1275,14564384972),(1276,968389382498336903),(1277,16711885004),(1278,100616455241779),(1279,136352328261805),(1280,14361747479),(1281,864792845495992497),(1282,136904768684149),(1283,136903694680169),(1284,9187577558973267247304),(1285,1914089222441615402),(1286,14228791503),(1287,132505044336838),(1288,106115020226720),(1289,247607957162471252242194317318),(1290,16174973137),(1291,14497194144),(1293,136905573728361),(1294,106115221528736),(1295,13208377720165357658150),(1296,14765596832),(1297,117658213859355),(1298,119310837670039),(1299,136905573990569),(1300,819750799357165583),(1301,1842008533760172038),(1302,1288077324331466777),(1303,117269494144196338226946082),(1304,120960037953681),(1305,1040449725382910156),(1306,693282995252667918627511648273),(1307,2028466290842674116885172300431366),(1308,38689869460746878073782314),(1309,157783945461786),(1310,114363102494918),(1311,136903627784342),(1312,103916131229862),(1313,1080982672120594589),(1314,136904768463032),(1315,1121528813870252208),(1316,2028466291749516060052333485178886),(1317,7626978365443625745080110658355225),(1318,12765628834750780792861),(1319,8523206506205483950226),(1320,1288081172622188566),(1321,10470162465),(1322,13060772240176380764199),(1323,129757137567861),(1324,75264229273503114548084790),(1325,1544765462205054998),(1326,1292563883072307222),(1327,75264487744095128357609640),(1328,34759975017706602023297038),(1329,4169446095851568209937),(1330,1085494518957400233),(1331,576512431497625622),(1332,1035925232752582790),(1333,1040455771153162409),(1334,136903762043084),(1335,576512435457097750),(1336,9187577559523492823249),(1337,1044962122311327951),(1338,576512432705716250),(1339,4722789852024635015190),(1340,38690090763120168722120729),(1341,118761685926023),(1342,114363102478471),(1343,106113609965617),(1344,14942272563556993163270),(1345,132505044336775),(1346,1277979),(1347,1950088878576943126),(1348,8486475169637500305608),(1349,8486466158589753508040),(1350,109413756493959),(1351,1121523865061089449),(1352,9187577558973267239112),(1353,136903963369680),(1354,8486331036855090684078),(1355,72542670448848202592682128),(1356,15906570445),(1357,9187577559523492856024),(1358,1085495067773624465),(1359,13208413754460270772294),(1360,118761216082077),(1361,950360688727310483),(1362,1121523315976634537),(1363,1288079526509010976),(1364,1121523315976364201),(1365,8560329705974331457736),(1366,576512433376804890),(1367,1121530463808970968),(1368,1121528813870252237),(1369,1080992019110232231),(1370,190221686366282),(1371,7302553858654636807934968194465862),(1372,9187514494833246453960),(1373,1396163716999209010),(1374,8486470664938361307336),(1375,14564319433),(1376,1288077324331491353),(1377,1117010369292337312),(1378,4464535439940503601184),(1379,1040450275608510671),(1380,1121528814205984976),(1381,4722789864667475001361),(1382,1288072926284955665),(1383,1121523315976560841),(1384,4169319985712596197393),(1385,128457260727661745998151750),(1386,1121530462130938039),(1387,10552618591730646515744),(1388,1288079522884927505),(1389,14564352151),(1390,132505916383377),(1391,13758603409),(1392,8117414157133615824923),(1393,2312442300053332916468614301057042),(1394,2312459644209835472649726114201618),(1395,1639371844329545772),(1397,284758853980834210783664201807),(1398,1040450275608289415),(1399,172636010537010),(1400,11677720622),(1401,2951834874648943869969),(1402,106115489857593),(1403,284758551638698843234070356047),(1404,11806492703664101392409),(1405,69521130771167260804972683),(1406,69521130771167260872106184),(1407,8486466158589753524424),(1408,101167351095335),(1409,117659757895814),(1410,13355960682703672369226),(1412,118761684787223),(1413,2028466291749552967052931537059858),(1414,4464503924086947323918),(1415,1878064824006230098),(1416,122105197422654854925770786),(1417,576504185160417297),(1418,576949579437753854169768378502),(1419,118761684885575),(1420,106113610784817),(1421,1288077323928805393),(1422,118761685942470),(1423,1085494518957547718),(1424,1085473625686147217),(1425,132506990485703),(1426,132506990485680),(1427,103375480398456633684475911),(1428,931043344366741608341088960596),(1429,8486479672687237652682),(1430,869298643206905995),(1431,118207567044679),(1432,1630361895557636173),(1433,127008761258150),(1434,15200693613226860347424),(1435,132505916833952),(1436,16617195862012337906097615701350211602),(1438,8560329705974532849870),(1439,132505916858528),(1440,972895731240804553),(1441,14430118089),(1442,127008090284233),(1443,1666466566462398514),(1444,136904768413877),(1446,100066766545042),(1447,4722888963654916227154),(1448,117109666349102),(1449,1558297154291458130),(1450,3357667752820735213585),(1451,136903627743435),(1452,100067437764751),(1453,9187564044322335940742),(1454,136905641001160),(1455,16616688715104353167133541411229655046),(1456,972895731240788169),(1457,118761685901513),(1459,3039519),(1460,123616834470152191827386402),(1461,13208413748962376736809),(1462,1288077325875019790),(1463,3209985700644520198170),(1464,819750800968704143),(1465,14362787863),(1466,7464543302034975121872213387386988),(1467,106115221397649),(1468,1121502422705299616),(1469,8855486620551492485288),(1470,972895731106373779),(1471,1288079527045947424),(1472,113812742193227),(1473,14564352146),(1474,1040450275608486035),(1475,9150666051479267909830),(1476,1085463728873414798),(1477,12618090910408166268950),(1478,4722789856971967430685),(1479,111225898316026437949849648),(1480,1085463729074946190),(1481,932356186829086859),(1482,136903694680245),(1483,119311374639250),(1484,16711917785),(1485,16711811232),(1486,8486322025257252274310),(1487,96218408665226),(1488,932341341543014539),(1489,28411823044005510519136270),(1490,1044962122311000233),(1491,120960171901073),(1492,869295345544462493),(1493,1049465169229701263),(1494,1040428282691272873),(1495,1085497266528559277),(1496,1288079523354746894),(1497,96218677100583),(1498,972895730300936330),(1499,1396179110161997846),(1500,1117025214175502509),(1501,131957301805227),(1502,38688024574640084572438554),(1503,130304208887976),(1504,136903090479249),(1505,1040432681274695830),(1506,788210208669253766),(1507,12322888959833657655343),(1508,960671696029278924051612762146),(1509,968391031765778567),(1510,1040455773166624934),(1511,8486326528305781686406),(1512,13651113095329869389879),(1513,1878064824006098994),(1514,1396163716999208998),(1515,1396179110161997862),(1516,9187577545776375972001),(1517,127008760782983),(1518,130873009199294453656182826),(1519,15503769766),(1520,1121528813870399654),(1521,995414278797525149),(1522,49483862171671),(1523,977395481973424288),(1524,16711803040),(1525,127008425763015),(1527,14832722058),(1528,1049465171377447046),(1529,1035947225669755014),(1530,16616688715103144019930474951534026758),(1531,13651113095330943262770),(1532,1121528814205796553),(1533,113259361722383),(1534,12322888959833724805134),(1535,111225898279992691517685777),(1536,576504186167099414),(1537,1540279456911474743),(1538,113260167282715),(1539,131951865233435),(1540,927847080649941007),(1541,797233348962942992),(1542,98967590600818),(1543,869293696008708231),(1544,7121253958802984001682),(1545,810744701695393960),(1547,864790096045736000),(1548,864749957629435968),(1549,8523413693231168536710),(1550,8486466149785069477952),(1551,12416573609),(1553,132506722140336),(1554,6826115061372641673377),(1556,136123913954124955811270482328714163101705),(1557,12322906976431257542726),(1558,810742502202146832),(1559,923341288442667156),(1560,1121502422503882887),(1561,824254950485901447),(1562,75264155684704447117074579),(1563,8486321992267675230262),(1564,1121502421899878560),(1565,972895731106365586),(1566,1040455770549117063),(1567,14228791441),(1568,96768768532615),(1569,9187577558973266985127),(1570,13577348635934797389872),(1571,1121531013564694744),(1572,136904768684213),(1573,100059182391339),(1574,1121526065158389941),(1575,12765628834750780792858),(1576,134704336085199),(1577,1508763056686776390),(1578,69521204589671502350762184),(1579,1117024664621359272),(1580,131957033476281),(1581,1630362445917470767),(1582,1121523315976298665),(1583,1508732266602610702),(1584,1121524415823773900),(1585,16617053857904990317674203731435069449),(1586,113813010899089),(1587,69521389052606440527167622),(1588,1099008064873668765),(1589,1288081174165692441),(1590,1121502422369714342),(1592,1117024664621293736),(1593,869295344739156113),(1594,869295345141883040),(1595,9187451444437322227862),(1596,1080981022584717456),(1597,1103483076057931942),(1598,8597218685024632193230),(1599,106115221545133),(1600,96768768655499),(1601,101167352152230),(1602,9003092092840800952501),(1603,1099010264769462444),(1604,9002952466407603216561),(1605,132505177284623),(1606,74962256293718159898493070),(1607,113812943519882),(1608,79167991668751),(1609,8486321995566612815926),(1610,100059182276625),(1611,990911229463224480),(1612,118211460300960),(1613,7822360836893427728552),(1614,927841582420713487),(1615,778327),(1617,13208386729564038815782),(1618,153825742750172195952898288667683769876514),(1619,128106460790951),(1620,106115154485424),(1621,7121267467952464429224),(1622,130303940485286),(1623,8855306450726129352848),(1624,96718788444595699669393440),(1625,1121530461325631671),(1626,13208620915095327400015),(1627,96768767614991),(1628,224308023345251),(1629,11806492703664571342873),(1630,8486331036855224877224),(1631,1425454),(1632,74962293209700666021634215),(1633,101167351849095),(1634,75264635363083714307678375),(1635,69521130766659259036942470),(1636,69521130766643865874161798),(1637,75264635363083714307678358),(1638,9150666051479267508390),(1639,14462490573459618586630),(1640,6789226069126523469958),(1641,828762948898177171),(1642,106115490054177),(1643,1117019159076413545),(1644,54408119017795615619891334),(1645,869293696008708238),(1647,104576031423285595711594522),(1648,13355924648408021327914),(1649,72844901899247160209948718),(1650,1117027412192166038),(1651,7600851288121161212048),(1652,121510599254173),(1653,1049439880529477801),(1654,117661100073106),(1655,124806650757288),(1656,74962256293718160435437736),(1657,98967590600871),(1658,810742502202335366),(1659,927820695726858321),(1660,1121502422705234089),(1661,113643749955257346237980728),(1662,1121515614361501830),(1663,977390530680995974),(1664,103367622207080622914215958),(1665,136903225057464),(1666,2028374673607142817089751238328326),(1667,1121528813870096557),(1668,968375087236792467),(1669,114363102224523),(1670,132506722099376),(1671,4722776353871411855374),(1672,1396146123604934675),(1673,778264),(1674,98967590600728),(1675,98967590600810),(1676,98967590625448),(1677,8486430115490425069607),(1678,1819518574713471015),(1679,1288115261643423758),(1680,1878086810547404847),(1681,14497153184),(1682,75264524642109965081100456),(1683,106115154485408),(1684,792729753228730503),(1685,232756908816962640674497576974),(1686,2914801762269296590870),(1687,34759974873573822164082713),(1688,1080969473349263407),(1689,11142869348493644128270),(1690,136355549028417),(1691,126450682830881),(1692,869298093920878737),(1694,1080943078694838315),(1695,1288079524361404433),(1696,3948013085731368206353),(1697,1010195646232350740450671951938),(1698,10847144907794660253719),(1699,1121517817747185848),(1700,896302744545095595916033155121),(1701,1116998273120690314),(1702,869295894964731965),(1703,1914089222441812010),(1704,932341891634380939),(1705,8523413693231168536719),(1706,932341341274325127),(1707,132505111232685),(1708,1751936541212762118),(1709,247607957051759260403119644678),(1710,132506990280849),(1711,4169387534761486311456),(1712,118761148645521),(1713,2028404388097315963414624241598479),(1714,70126220951324129169359015),(1715,13577312602188029632529),(1716,1396207697397170198),(1717,1396207703839662130),(1718,9150404794861318774800),(1719,1098999267975372960),(1720,136903694753973),(1721,3468258124926527127566),(1722,117657408552993),(1723,14351864157160289263626),(1724,1085486821167988896),(1725,30225580708309479234822183),(1726,828762946549137542),(1727,117658213859361),(1728,7600923328665922953231),(1729,32342160285471891928621070),(1730,120960776306895),(1731,112443752355270242096021554),(1732,10884029392041627942946),(1733,100953792367942524675424320),(1734,136905372541104),(1735,32342123337935601178722318),(1736,136905372696736),(1737,9664413729),(1738,1121517817142968477),(1739,4722884448507866308634),(1740,1445718706331508762),(1741,132506722214096),(1742,1121528813199163593),(1743,136903157612701),(1744,1121531013564604623),(1745,503637843795665278203456558679590902759458),(1746,13872496542763753201720),(1747,14942159963120948363279),(1748,120960172171409),(1749,13466420430076284846086),(1750,127005942538409),(1751,1693423836756484184),(1752,53175245572228331539964286925090848782),(1753,1121528813870317752),(1754,117659958722583),(1755,136903694917816),(1756,3948013095077217042449),(1757,355821206349496334),(1758,36574175430877293685628960),(1759,13208332681419566997542),(1760,9150512902143969075257),(1761,1080962878159519856),(1762,13651108582384393183287),(1763,27203930336646697224339496),(1764,594245071879327059109264850984),(1765,1558304301049856011),(1766,98967926169768),(1767,108203104088588605979025455),(1768,869295895434567840),(1769,7505387856700126030734667175772187),(1770,106110926061674),(1772,10552186186788629766176),(1773,124807523311784),(1774,1116998823144915064),(1775,11142761204927982592014),(1776,131948911910955),(1778,8855364976073895190575),(1779,1288072926284980241),(1780,8855139796090580492315),(1781,1052281375515744511888757719051),(1782,132504104665261),(1783,98967590600794),(1784,62265435670816832381779990),(1785,16643981339),(1786,136903694672053),(1787,10552465437452847923232),(1788,86443509156578222594539535),(1789,846820504349002472911067013142),(1790,10551947481161817915421),(1791,103916198355110),(1792,264947581558443103175523385358),(1793,869298643206905946),(1794,188572351332374),(1795,4243161012903637942294),(1797,69823804979456082334638231),(1798,8892371093253386789040),(1800,10552186180188405760022),(1801,9150666051479267893455),(1802,8486452642841458229398),(1803,127006546518185),(1804,1103508916796055759),(1805,1040450275608486038),(1806,828762948831117480),(1807,1099008064873791645),(1808,132507057529009),(1809,13825064987),(1810,10552465403365302730774),(1811,69520355917831526730317998),(1812,8523373161384681005198),(1813,8855504605810728960144),(1814,616568195125877223662843969680),(1815,1035937327380496551),(1816,616566985941969825737838313646),(1817,1288115261643423766),(1818,9150512881256066572303),(1819,1288115264999538735),(1821,1080949679992348697),(1822,1288081172420829206),(1825,1049435481946030249),(1828,487301631484064890391735115939970007236679),(1829,1116971880478416921),(1831,106115489988765),(1832,1080970024246444060),(1835,172627352502301),(1836,10469916705),(1837,106115154436265),(1838,8523413688828961087626)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387281,get4 s2387281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c43328911167d 0x7dc03a85590566 0x109c05040f18076 0x25646ab802d016a) (w 0x304c2a18c81049a 0x3c413d81c91952 0xec0fb8e170a3e 0x3c61c48a9e8077)) (q (w 0x7de17580e1121d 0x212a159c3050f51 0x3dc3d1466594de 0x20ac66f8826900b) (w 0xe4c42a49299062 0xe0c24083b4928b 0x6442e443b588e2 0x118c48b49e7831e))) (q (q (w 0x20d445d8830922f 0x25144404a19905e 0x2f3a4a2cb8b0942 0xed44ed4ae98012) (w 0x1fd63fa8386876b 0x10ac1c0840913e5 0x110c3fa49f3947a 0xb0430e4b07870a)) (q (w 0x2a8a59dc2a90586 0x30744134aa381c2 0x2d961a5861c9697 0x2f3e413851519c1) (w 0x13fe27c84ff1095 0x1e6a5f6c1c71aa9 0x143254c1582ea 0x307627c88688c97)))) (q (q (q (w 0x2f2c002847113f1 0x27e64b2810d09fe 0x1f82048c0050121 0x13e44364bcb89f2) (w 0x1dfc54289c69843 0x200627c886b1002 0x18f24e3c05d0861 0x20046104c27860a)) (q (w 0x3286488850898df 0x21aa66ec4f910dd 0x131c5b14cdf89f2 0x23145068ca09a77) (w 0x6a417688b49aab 0x11c407081f705ce 0x130c259854715b6 0x12c40858bca81c3))) (q (q (w 0x13fc4b289f911d6 0x92c1008af0916b 0x15f430e81f906d2 0x13fc1ed84090852) (w 0x27c1ab889291d7 0x2b6e1738935054a 0x10bc56d809b15d1 0xc144ee8da911d6)) (q (w 0x27143a589b905da 0x2a7c2e5870d1146 0x22d41c484a7116e 0x27e44fb8a0d0a1a) (w 0x344c26184b309fe 0x337466f851501c2 0x2002070c965183a 0x168a400ce270662))))) (q (q (q (q (w 0x1c7e30f85770e3e 0xd9c1b4824b1001 0x308464281850552 0x94412589d28553) (w 0xaa44ee83050c7a 0x18c38f857f0c3a 0x151c30f83db00ba 0x5ac220844b086a)) (q (w 0x337466f85150a16 0x28342558485183a 0x42c5e584ff0a12 0x3842578d1313f2) (w 0x316a154c9651842 0x15fc2d187330eba 0x187c63783310c3a 0x18f65788cdf1842))) (q (q (w 0x6144ee8891184d 0x344c1548b930c7a 0x12ac08584851796 0x151c4b2861f095e) (w 0x1424506844b086a 0x142c0b589f909fe 0x337c28a8c2101c2 0x2a154cc1d19ba)) (q (w 0x6fc4de82e7058a 0x7dc5e58b3b0c3a 0x11ac25484851c2a 0x1dfa31ec96513f2) (w 0x62238fc2611156 0x2c65485db16ca 0x320412581bf040e 0x42c5e5871f16a2)))) (q (q (q (w 0x94431e84ad01da 0x15fc33387330b56 0x2a7c38587151146 0x14541548389084e) (w 0x33744b2861f19be 0x112c21a8c1d0a8e 0x27e427f8509141a 0x3084070850b02d6)) (q (w 0x259427f8d3b1222 0x13fc69d8d5481c3 0x259407089730992 0xaa6306860081c3) (w 0x18f626184c70fe9 0x3282385c4490992 0x384224870b16c6 0x2f32070c4ff12ca))) (q (q (w 0xeac5c28bb50332 0x383405981808333 0x2cfc5e681c90303 0x131c4f6851f1186) (w 0x10c402e81990992 0x3844fc890d0756 0x13fa38fc4ff12ca 0x622400c71f0892)) (q (w 0x382c30248b5987e 0x147c45bcac71c26 0xeac4fb84af1c32 0x13fc220880101c2) (w 0x36b2070c9650e3e 0x2d642dc471f94d6 0x2f347148a330812 0x13e440b4801921a)))))) (q (q (q (q (q (w 0xa408744f981c2 0x13e417d8d1291d7 0x2f345a684ae93a7 0x13fc07083ab170a) (w 0x384a4fcc9650992 0x193a400c51f1002 0x9d4363800d0556 0xeec4ee839b04de)) (q (w 0x92412885ab06c6 0x2f2c292858303f2 0xfb404e85770afa 0x28f4215843107b6) (w 0x6cc0db838915e2 0x14c454f8b6b0352 0x228c3ae8985112e 0x1d4c3a587510d6a))) (q (q (w 0x1c2c61089b90a8e 0x274c4008c1d0a2a 0x143425984c302d6 0x327c070861f0a12) (w 0x13fc20b8cdd12ca 0x2a4c4b98cdf09f2 0x274457840e192ca 0x228c0d481b30e66)) (q (w 0xe242138a9f136a 0x151c21a84f90c3e 0xe6e27f84491842 0x3b422d873f05b1) (w 0xa7c1cd84af0956 0x11044fb89d309f2 0x337c28a84ff12ca 0x25947098c1d19ba)))) (q (q (q (w 0x38422489730a3e 0x27e46aa439b89fe 0x111422089f70736 0x259428f80e10892) (w 0x34ec48840e189fe 0x13fc4b280e10737 0x13e61d1891081c3 0x120c2478ac71411)) (q (w 0x13fe0be876c891f 0x1dba30fc4bd0f35 0x1e3239fc17b02fe 0x39c08d44ff89fe) (w 0x4740738c628ea3 0xf3c15440e78236 0x359c40f4753963a 0x2cf23aec8130eee))) (q (q (w 0x29c430e48018aae 0x123e264848e9147 0x13fa4b2c3cb0955 0x38432144ff8e7e) (w 0x1cfe4d5880e8c87 0x1dfa4b9ccad0b71 0x38453789810106 0x26e6099882a936b)) (q (w 0x199607089b50cc9 0x1bc44dac0e116a5 0x38446b49d19156 0x1f9607087e491af) (w 0x274e3da816d0f2d 0x2a3a4eec1750f19 0x5d43b649f98ac6 0x11542874a0982ee))))) (q (q (q (q (w 0x2b6e0c28d9e94d7 0x215a4eec17113b9 0x20aa574c8270c4a 0x20ca578c8710c4a) (w 0x264a4a5c94b1a6a 0x246c0b14993866e 0x97c1ae491b81c2 0x2d46100832e969b)) (q (w 0x214a483c907065d 0x22125a9c8570c46 0x21b25e5c8890c46 0x29aa60ec8710c46) (w 0x188c43f4a6b830e 0x17a44cb4c219106 0x10e43c54c278bd6 0x4cc1954c638c46))) (q (q (w 0x3216263891098df 0xd8a46ec8dd1065 0x27744e94c9f9006 0x27762418abc93a7) (w 0x2af63dc816d0f35 0x1f2441181270ec9 0x1dda66ec0e10f56 0x380266fc7830366)) (q (w 0x2fec11d4d1381c2 0x35560bb8acc9a6b 0x359e43f81b3103d 0x20c23b0c0e10ec1) (w 0x2b126c1c7b51b06 0x37f43e04ac581c2 0x22ce07088b29b5b 0x277654489dd18a9)))) (q (q (q (w 0x33a62788ce91689 0xbac17682971329 0x58a4cac1c91786 0x3840b3416381c2) (w 0x1276070849c82cf 0x5a20b2c0e102c9 0x38426d416981c2 0x136607084d889b7)) (q (w 0x128226bc0e109ad 0x38425144a181c2 0x127e070849e8947 0x107a26ec0e109b9) (w 0x384211441f81c2 0x260607089808847 0x1aca341c0e10d05 0x38452846b381c2))) (q (q (w 0x29de0708a7694a3 0x188253cc0e114f1 0x3843af462181c2 0x1d8e07087628ebf) (w 0x299a53ac0e114e9 0x38403f4a6781c2 0xffe07083fe80ff 0x2d3a45dc0e11175)) (q (w 0x3845c64b4f81c2 0x230607088c0971b 0x34aa3b2c0e10ec9 0x38468f4d2b81c2) (w 0x1a7e070869e9a3f 0x31aa481c0e11205 0x3844e64c6b81c2 0x1d6e070875a939b))))))) (q (q (q (q (q (q (w 0x28e26b9c0e11ae5 0x3844b14a3981c2 0x2496070892492c7 0x2ab211ac0e10469) (w 0x3845654aad81c2 0x36f60708dbc9597 0x357a5d1c0e11745 0x3846cb4d5f81c2)) (q (w 0x375e0708dd89b2f 0x2642477c0e111dd 0x3840b0499181c2 0x236e07088da82c3) (w 0x37ea46cc0e111b1 0x3847194dd981c2 0x37ee0708e109bc7 0x338a6fec0e11c79))) (q (q (w 0x38445f4ce381c2 0x37c60708df0917f 0x1c42700c0e11c49 0x38401d471181c2) (w 0x28660708a188077 0x2512494c0e11251 0x38425f494581c2 0x233e07088ce897f)) (q (w 0x29ba48fc0e1123d 0x3841834a6f81c2 0xc1e0148c3281c3 0x16e4545840915f9) (w 0x6cc3414c338892 0x1bc426d4e098102 0x257a705c75907b6 0x383e217838900f2)))) (q (q (q (w 0x11242048e118856 0x8044054e1582d6 0x62438280b31712 0x30341a587c70f52) (w 0x187419882251346 0x2cac57d88870c32 0x16e456485630bf2 0x218c3d48e150b6a)) (q (w 0x143454984b313f6 0x268e2248911134a 0x2fe42b086751349 0x268e22489a3099e) (w 0x14242b084cf0ce9 0x247a70ac4cf17f2 0x76c5724e1981ee 0xcac196853305ea))) (q (q (w 0x1ad432088b906b6 0x2082572c6ef0dd6 0x3b407d8e2585ce 0x25042328ae5128a) (w 0xd2c16087c70252 0xcc41128c0d0556 0x5ac1f0861d0726 0x17e42ff82511102)) (q (w 0x21bc44385450ac6 0x16d42dc8ac91736 0x12cc4fd85870f52 0x244454988631942) (w 0x21e430c88351c2a 0x3032572c9a310aa 0x29c4634861d0696 0x114c27885d7144e))))) (q (q (q (q (w 0x32fa70aca15099a 0x38ce03c80850496 0x31f41248cb510c5 0x137412e845b197e) (w 0x1ad449f89e506b6 0x107c36d86d30daa 0x303409482211c66 0x21bc19882c507c2)) (q (w 0x15142d982ed0c3a 0x1804513860514e2 0x2abc0be8881110e 0x186448885d7106a) (w 0x114c21a89a310aa 0x285426684570f12 0x5f65728e150f8e 0x127a4d1c6ed0941))) (q (q (w 0x255c24e4a5b94b6 0x2b9610088d292af 0x18fa65ac16b1c21 0x5cc4af463f8402) (w 0xe4c62984229c2b 0x38e60b9877898a7 0x2fba2deca030b79 0x280e6338a8b0006)) (q (w 0x128a481c1291205 0x1584488491d923a 0x3ec52d4c678c02 0x38fe4a681669c7b) (w 0x2ff2015c02b03a9 0x24fc26c4e3f9c7e 0x2eac1254e418cbe 0x351c2844bab8492)))) (q (q (q (w 0x391633381649a8f 0x1dfa723c0810ef9 0x20c71f4e4d8102 0x222c42a888119ee) (w 0x59a71fc78910c6 0x2c3c32f4e538106 0xa60148090961f 0x1082048c1a90d05)) (q (w 0xb2418d4b099612 0xf841008d2a9cab 0x2ac62278ab09a57 0x123e222848f1419) (w 0xbb412888cb197d 0x397e1b08cb106be 0x398662c84270a11 0x398e1878c7b0c09))) (q (q (w 0x1e404788e910a9 0x1046208850e9ccb 0x25da684c2a51a11 0x100c2d449778216) (w 0x1ff608687fc9ccf 0x1082734c08f0841 0x27a42b54e6b929a 0x39b6135878893d3)) (q (w 0xd5a737c12502c9 0x18240b34e7183de 0x442739c0810c13 0x8e273ac0030012) (w 0x76c1094e7783b6 0x8ec0678049003e 0x1a1c0b38165047a 0x223a109c2b50cce)))))) (q (q (q (q (q (w 0x16245d74e798566 0x39ee2eb8aae975f 0x39f65648229148d 0x6f22a9c1e70aa5) (w 0x84c1b041bd9cee 0x58a109c6b506c6 0x32e077811b0196 0x36c635a86871b61)) (q (w 0x66c177833306b9 0x6c40fd81ff0c66 0x1a1c11e823b0356 0x272c606435d8d6a) (w 0x5161a28341028a 0x2b605683650295 0x52e2858a6b09e1 0x30e28081470185))) (q (q (w 0x2f628680bd02a9 0x30e27883d70185 0x30fc24680bd06e5 0x2f60b5814b0a1a) (w 0xd040a281f31819 0x5ac0a580c3017a 0x1c6401a86c0817b 0x303415381eb01c6)) (q (w 0x53c03680b90682 0x30fc2468481029a 0x27dc43184b30a1a 0x223c311803b1042) (w 0x2b7c0b5814b13f6 0x1b60998168806b 0x202c73288d71262 0xf3443780c504f2)))) (q (q (q (w 0xd428084f107ae 0xec0898987017a 0x27dc43180f70c46 0x52c4fd888f0f52) (w 0x2b0a01acadf02d6 0xa2c22b80c507ae 0x27ec4fb80351116 0xd656f816b0296)) (q (w 0x2e614584571af1 0x2f6063814906e5 0x2b4498811f02d1 0xa1460682c711ae) (w 0x2b0c28683d7017a 0x1e43d4886301ee 0x188c01d8987006a 0x223c4fb80b91116))) (q (q (w 0x2b7c0b5814b13f6 0x2f63338620815b 0x53408f80c382d2 0x30fc0578899091a) (w 0x3dc01a8079015a 0x222c31187a910c6 0x27ec44789f70172 0x2ddc0b58adf0296)) (q (w 0x2b63f8803a806b 0x1ea401a81730f11 0x2be09484da806b 0x188201ac0351cb1) (w 0x5d43d440b98d6a 0x29d201ac035106a 0x98445040c58402 0x38e07b8796818f))))) (q (q (q (q (w 0x44208fc1730f2d 0x7242a14145860e 0x52623188b2828f 0x2dba0a5c91d02d1) (w 0x39a20a7c29f024a 0x2f1c65f41558712 0xc1e23184dc854f 0x1e5a1ebc43915e5)) (q (w 0x2922240c6670eb2 0x1372246c4dd0406 0x1d643d346c18de2 0x272e28f8b3c9143) (w 0x1612579ce0f141d 0x8f465f45859b56 0x2f1e72286da96ef 0x3366005800719b1))) (q (q (w 0x35e60418e6b1ca5 0x36ae1f6860d0829 0x1f521cdc39b1349 0x10ac02e86c50c4e) (w 0x12bc06f86890862 0x142427c8a0d0956 0x321a27cc39b141a 0x383e18d8bd9034a)) (q (w 0x1814513851f116e 0x231470d890b0bae 0x13e627c839b1296 0xa3245bcb3b05cd) (w 0x132427c4e45975e 0x39961228bde9cb3 0x6945d789bb0c39 0x16d42ad8e65051a)))) (q (q (q (w 0xeac71485870b72 0x131c3fa8911070e 0x39644a584490986 0x273c4f9428d89f2) (w 0x269422489111646 0x2c1444144f99296 0x223a582c889111e 0x13e272cc8350c4a)) (q (w 0x13e64a589a50c22 0x82a735c5d70c01 0x88468c4e7f9a16 0x187430282c5144e) (w 0x26c6644e819776 0x3326104820b0006 0x3a0e44586271069 0x32fa5f5cbeb1479))) (q (q (w 0x158457f4e858492 0x16e452385bb0b0e 0x17ec501861c95ff 0x2bfc2b085570b5e) (w 0x111c2b086749d0f 0x111e27c89a51222 0x305a33ac74907e5 0x143a3a4cdc30c4e)) (q (w 0x14242778e898312 0x18041e78a3c9d17 0x3a3e0c4890a9d1b 0x175c5138e0f0c09) (w 0x3a461ed83069c1f 0x12ec47ac8f509c9 0x1ba426e8b8b07f6 0x2b6432f8661127e)))))))) (q (q (q (q (q (q (q (w 0x3a0c231813313a2 0x3a3c09d87a701ee 0x210c43b878710da 0x11cc146862710c2) (w 0x11041c3890b02d6 0x3a4e2238e8b088a 0x169c1c481471121 0x198c37489850946)) (q (w 0x3a0c2318ad90cc2 0x1d24634851f0afe 0x18047078545061e 0x10d44628a270c0a) (w 0x20cc3bc84f90bae 0xa3441480f71056 0x11041c3890b0f2e 0x3a4c2238e8b088a))) (q (q (w 0x13e62318e82888f 0x20c2223c4471d1d 0x305a3a4c8890c4a 0x111a745c6cd0c4a) (w 0x18943cb4e8f957e 0x257c3cb4e938f56 0x1eaa74ac16b00f2 0x12cc74a862512be)) (q (w 0x1e45078389088e 0x2444286816b085e 0xa3401e84491d1e 0x2a2c55883869d2b) (w 0x111c7478449099a 0x1e5a74ace95051a 0xa3431388291c22 0x24545cd816b0966)))) (q (q (q (w 0x3a3c4a58447099a 0x32d43d34e119d2a 0x24545cd8e1110c2 0xa3474a894b099a) (w 0x32d674784470966 0x34c41cb863f0a19 0x32d44f6882b0ef2 0x187231fce8f088e)) (q (w 0x16d42fc85631c8a 0xa34221858715fe 0x18fc4fd8e11888e 0x3a3c2238cb513da) (w 0x112457e463f845e 0x18fc57ec94b160e 0x18fe65a8e8f051a 0xe2429785930aed))) (q (q (w 0x1bac4c588b90e4a 0x3dc530849f00f2 0x5ac74184630a2a 0xe5c286879715f6) (w 0x20a41ed84b31066 0x27b4417882b051a 0x20c47478447196a 0x6242fc8b6495f7)) (q (w 0x9cc13b85b5182e 0x27ec2868c330b0e 0x32d44f6828d0892 0x18fc65f8e8f088e) (w 0xa3457e8afb1062 0x2bf231fccb51d1e 0x2bee65a8e8f051a 0x336468a807914c1))))) (q (q (q (q (w 0x5ac25981890696 0x2bfc1398277007a 0x2bf61468afb088e 0x37bc5b2c34b0311) (w 0x9dc2fc861d15fa 0x2bfc70885b504e6 0x3a3c4f6828d02fa 0x111c4fd84091736)) (q (w 0x381a57eccb515f6 0x21b43d38e8301ee 0x2e6c0b58afd10c2 0x18fc31384b3051a) (w 0x133448a8afb088e 0x18fe57d8e8f088e 0x250623181331281 0x10c41c48e59007a))) (q (q (w 0x252c578805d0892 0xa341c284cd07e6 0x32d41ed84470966 0x111c14684d095f7) (w 0x62257ecafb1d1e 0x2d940068e07869a 0x17e42af81930c3a 0x10a45ed85390a86)) (q (w 0x27ec1f684090a3e 0x2bf431f8cb5088e 0x1f1431387b496cb 0x20ac313886c9c23) (w 0x23241c489411c8b 0x27ec5588e8316ca 0x32d41ed84470966 0xf457e8afb0c7e)))) (q (q (q (w 0x2452146c50d051a 0xa3231fcafb1d1e 0x3a3c65a863f13da 0x189c3cb428d888e) (w 0x49c72244478f4e 0x20a431388608c7f 0x39145308e82922b 0x38641c488c900f2)) (q (w 0x3844223863f122a 0x132426689fb1562 0x60c0b585090966 0x38a24a0c28d0a1a) (w 0x161c2dc84d10166 0x3a4a57dc381070a 0x391257ec3891c32 0x1984374849f09f2))) (q (q (w 0x384431f816b145a 0xa3422380f70306 0x18fe25984c9122a 0x10c25b2c44b0519) (w 0x32d62dc8b230166 0x2e6a4a4c9491051 0x18fe4a58b650c7e 0x18342758e8d1221)) (q (w 0x2d944a5863f0a12 0x358465a89108c7f 0x18fc5b2828d0c22 0x247a65acb650a12) (w 0xc44878b73150a 0xe245f98e2f000a 0xa2413e80b30862 0x12cc385803d1866)))))) (q (q (q (q (q (w 0x5ac31f8cb5157e 0xa345b2850d0306 0xf40998afc8513 0x2bec5198af1147a) (w 0x14340b582891282 0x12cc31f8b65051a 0x32d455f8911196a 0x15fc56986ea8513)) (q (w 0x14541c98aeb0b2a 0x80c0fe8584851b 0x6cc14f87388b0b 0x107c38785308c7f) (w 0x92c12480790352 0x14c465b841e8dd7 0x1c8c39389e50db2 0x1d22387c51519c2))) (q (q (w 0xf84387472393f6 0xa244fd8ae88e1f 0x1c3c0fc86ea8e4f 0x3962375c3e10a2a) (w 0x27ec441470f82fa 0x2bc239cc82f0c4a 0x1c8c38786eb13f6 0x247e2278727086a)) (q (w 0x1eac4a0c29f1c79 0x28ce31288031046 0x203c3cb873f1281 0xe242a18cc11466) (w 0x27dc01e8463083a 0x1ce42ab8af107c2 0x247c28f87230e1e 0x12cc2db85450e4e)))) (q (q (q (w 0x1ce248fc44f086a 0xf8459e841d0726 0x2bc4387851f08c6 0x2ba44fb8723007a) (w 0x113c21a84b30512 0x28ce2668a149283 0x247e48f85b31282 0x27dc2d682891395)) (q (w 0x25224a0c44f123e 0x250439c870f15d6 0x1c8c51989f715e2 0x12cc48f857f0e4e) (w 0x317c20f491f889e 0x18943c58e3504ba 0x107c480823e9283 0x6a410089411b02))) (q (q (w 0xe241c987390a86 0xf844a48463083a 0x1c9c391851f15e2 0x12cc14484c3099a) (w 0x32fc22b844f086a 0x107650a870f123e 0x24063cb80fb101d 0x18943d580fb1045)) (q (w 0x4cc26e491f9202 0x1b9e373893f1283 0x118c391872707c2 0x2bc426189490e1e) (w 0xb324e5c4cd070a 0x1a1c3928239133e 0x80426e86f90dea 0x6a40e48cbf0266))))) (q (q (q (q (w 0x1ce448f83890a86 0x272c2ca8b8b022a 0xf84387851f08c6 0x1c9c4a4872315e2) (w 0x12cc1c284c3099a 0x23c4774723883a 0x1d241448ae90402 0x16e4128850d02d6)) (q (w 0xb2463d4727883a 0x247e0e48a410c3a 0x1ddc3bc8ac50f15 0x62409d84e4933f) (w 0x11841dd868d0dfa 0x24fc36b84dd083e 0x198c4b48d131b76 0xf8456680830cbe))) (q (q (w 0x85c196446182d6 0x200c39f49cb843a 0x2ba441684608e7f 0x1182519c7490512) (w 0x2ba4519862510f6 0xe1c1fb87490512 0x9f44cf8723139e 0x14340b585b904a2)) (q (w 0x9cc745891f083a 0x16d40f88727197e 0x118620e8af10b72 0xe1c4fb83d51679) (w 0x161c09984608e4f 0x1c8c144872709d6 0xa344a4446195e2 0x1fd41c084c70e72)))) (q (q (q (w 0x1d2428f8af108c2 0x1c3c391841d0966 0x27ec230c28915d2 0x206c17a835a8e47) (w 0x2512393c82f0f46 0x1ad4374872711c2 0x25fc26e86f90de6 0x25ac1f0834b0582)) (q (w 0x213c0e8886910fa 0x2072393c3310512 0x6a43208a411382 0x1f0c4ab86ef0252) (w 0xcc414684630b2a 0xb9c40b45958726 0xd6c25082f501da 0x1c5438986b50dda))) (q (q (w 0x20ac3cf85150a5e 0xcc41c9859510d6 0x25121adc2c10696 0x6a4076853112aa) (w 0x16561608a4105ce 0xbd4389c29f14b5 0x14542ca881301f6 0x212c428879b08c6)) (q (w 0xd6e144835b104e 0x1f6468b828d1bdd 0x18745d7872706b6 0x15140f885f90bfe) (w 0x16e42da816b04a2 0x200427585871736 0x132401e851f0e46 0x12cc144870f08c2))))))) (q (q (q (q (q (q (w 0x1b9c24f428d883a 0xf8474184630966 0xa344a584c9122a 0x111c264891501ee) (w 0x13ea1adc28d1296 0xd6c722441d82ea 0x189c429435b851a 0x2212230c289104e)) (q (w 0xa34230835b0c4e 0xa34230835b1062 0x13bc0c1850a851b 0x2e2c24086ee86b7) (w 0xa341ad8e111d06 0x127c060841e8903 0xe541c586e90dae 0x59c6bc86610cc6))) (q (q (w 0x13bc70845958106 0x16540b5816f0a16 0xa3424087790872 0x38c41987d3105a) (w 0xa2427c89288903 0x111c3ac865f127e 0xa341ad8e11024e 0x1b9c09d81888dcf)) (q (w 0x1362387c28d0a16 0x1a3409686fd09ca 0x1b5c20f83dd146e 0x12541ca868d927e) (w 0x59c6bc865f0cc6 0x111c07b84bb096e 0xa34285816b0e1e 0x120441287d3105a)))) (q (q (q (w 0x1de404188330872 0x125472046fd8dce 0x5bc09383d71762 0x1bf426f84ef1c22) (w 0x120437387790106 0x139c3a944819066 0x120448a828d1222 0x30ac41846e79296)) (q (w 0xe240b186630dae 0x245425684ab01da 0x5ac28484350902 0x49c14686e70a16) (w 0x142c45a85088dfb 0x1c3e09d828d0dce 0x1f52391c2891251 0xec465f81c91902))) (q (q (w 0x1d94076808f101e 0x1be4333816302ca 0x11ac05f84470e46 0x116c3878c79118a) (w 0x245414481270dfa 0x5ac284894b0902 0xec614686e70a16 0x20cc44f83e11061)) (q (w 0x38440c1877902d6 0xa34373850b0762 0x32fa1d8ce450266 0x182c300448191ee) (w 0x125425b868c8dcf 0x394c2ca865f0cc6 0x62407b80830276 0x10d443b88430fd6))))) (q (q (q (q (w 0xa34285816b0a12 0xe2c1ca84471c8a 0xe2e1d886270f0e 0x24fc26e83e11109) (w 0x301c27c87590cbe 0x189c1c5835b1c22 0x111c722828d0762 0x3dc48e87588717)) (q (w 0xa341ad8e1109f2 0x13e607b8d78872b 0x189c1c583950f0e 0x5ac28484350762) (w 0x111c722828d0a16 0x5ac21a8b548717 0x189c3c38e450a16 0xe5614685090762))) (q (q (w 0x25dc57680650d89 0x4d470783ef1d02 0x114461f85d7118a 0xa241ad80bb016a) (w 0xa3428585091296 0x2ee1c48b1c816b 0x218405a8c79072a 0xec431382890716)) (q (w 0x320a05ac28d0a12 0x2934442438b8bf6 0x2454450865f127e 0x39141d8862709be) (w 0x1d4c05a84ef1c22 0x252c05a891109ce 0x185c2de40b5851a 0xec663e8600872b)))) (q (q (q (w 0x23fc69143ef955e 0x249c2fd8394888f 0x17641468943142a 0x315423643958bae) (w 0x16d22cac5d708db 0x285456445bd942a 0x137c6c1882a8d1b 0xa3405a844702d6)) (q (w 0x107c4a68acc8dfb 0x189409387c88e1f 0x32fc04786fd1a26 0x2c743a483cf153a) (w 0x13bc4888af10312 0x111c0b584df09ce 0x1d2237ec28d016a 0x198c36b841f07c2))) (q (q (w 0x10d40b588e30e47 0x1bf41468509088e 0x18943bc4727816a 0x1c9c57847398f16) (w 0x142422b87390106 0x1bf614680b50dfa 0x3a4a393cbc7083d 0x1d4e0b5816701ee)) (q (w 0x111c21a8af10e46 0x1bf44a4828d016a 0x293431287c88e47 0x197c49f87491b06) (w 0x137c2778af10ea6 0x111c0b587230a12 0x1bf44a4828d016a 0x1bf630885b88c4b)))))) (q (q (q (q (q (w 0x1ce422b827d0a12 0x18940478083197e 0x1e12312c0b5051a 0x1c8e28484570106) (w 0x158430086170b79 0x1baa2dec4e71222 0x18043c185450b66 0x1dfc50a85d71cf6)) (q (w 0x115c6458cbf0106 0x16f42848723086a 0x189405a828d02fa 0x13e61c984f88b7b) (w 0x289a375c51f1549 0x2d431289f9072a 0xa342234395851a 0x622391c16b016a))) (q (q (w 0x16ec27782838506 0x158422988ff124e 0x2d4312828d0706 0x115c703850a8e73) (w 0x1d261468509016a 0xa343a48c470c39 0x244405a85890c4a 0xa0c2dd47398e72)) (q (w 0x13bc4888a150ac2 0x2d4223862509ce 0x31a40c44283851a 0xe0c2eb84570e93) (w 0xa0e14189270a12 0x345c3a9c2c51285 0x1fd649385d70c3a 0x1fd42d68c491a2d)))) (q (q (q (w 0x2fe41c347f58a12 0x1fd427584e7142a 0xe1c2b086009003 0x139c27588010c2e) (w 0x4cc68946178fea 0x2a6a3fac92709be 0x2d431285d709ce 0x1ce430b87f5051a)) (q (w 0x18942de83950e46 0x170a3fac28d016a 0x1514369899d140a 0x14541c98c530846) (w 0x238a400c46307c2 0x1a32412c1330d82 0xfbc01e468d9cf6 0x1764412845b08c6))) (q (q (w 0x185c1f0868d03a2 0x1c8c39c828902fa 0x18943fa85bd072a 0x25a23fac28d016a) (w 0x4cc412803d162e 0x185c3fa880107c2 0x5f41ca87230e72 0xa3431285bd016a)) (q (w 0x185e21a841e8b7b 0x198c26f86d70a12 0x1c8e1f081651a26 0x176428487531145) (w 0x18942ec8c670e73 0xa0a3a9c28d016a 0x111c3a98def0b12 0x2d431283950b7a))))) (q (q (q (q (w 0x1d243ec40b5851a 0x1ce42238e6b0ac6 0x175c284845708a6 0xa24574828d124e) (w 0x175c53880b508c2 0xa245748509124e 0xa0e14680b508c2 0xa0c48885051b39)) (q (w 0xa24574828d088e 0x1a3205ac0b508c2 0x176437587d90b12 0x2b3c1c34283955e) (w 0x39f45648cef0b0e 0x1bac2ec82831362 0x2cd2141caaf1cf6 0x1b9c2da42898c86))) (q (q (w 0x14bc4668576851b 0x1d843af89e5138a 0x345c0e88c0d0a2a 0x151405a857f0b12) (w 0x242a1cac28d0ac6 0xbb41b1846182d6 0x14c40d98a591afa 0x190c3b086af13ca)) (q (w 0x342a280b50f9a 0x145460b80070016 0x5dc1b145bd981a 0x1cec29885c505a2) (w 0x190c3b086af13ca 0x18142e58d7d14b2 0x145460b8545016a 0x3400386df181a)))) (q (q (q (w 0x18962c885630016 0x189417684610511 0x1b7c2de827d001e 0x2c0038c1703a2) (w 0x158c2c880b5001a 0xe542dc8251051a 0x17ec488861c801f 0x36ac1c344618ac2)) (q (w 0x2040b245bd8bae 0x16f423086048c4b 0x2ebc0ce85b9044e 0xa342b08395001e) (w 0x1fb45be8e8688c3 0x16f62dc8a691906 0x16f44a185630635 0x2ebc146827308c2))) (q (q (w 0x3e1ca85b9001e 0xa342b08a031349 0x2602007c00f0d12 0xe6c743431b80f2) (w 0x3c2ec8605058a 0x118c251400f851a 0x3e141800e851b 0x3a05cc0b906bd)) (q (w 0x190c4c9400f8892 0x31a43cd87b902f6 0x1804302856105da 0x27e46fa87d90b12) (w 0x171439d8760872b 0x175c30689268737 0x3c41380b5072a 0x116c1f78848872b))))))))) (q (q (q (q (q (q (q (q (w 0x17142e48dc50b96 0xa7c28a87610e76 0x213c428884b10aa 0xa0c00783951026) (w 0x190c3994283816a 0xf2c29c43ef8b56 0xe3c29744619556 0x16f607b879a8ac7)) (q (w 0x127a344cdc1104d 0x260236fc4bd01ee 0x5d451646e782e6 0xe6413580008e73) (w 0x23541b18131025a 0x5d439c84a302ce 0x1bb4251400181ee 0x1d4e12f82888e93))) (q (q (w 0x2823e6cbd30ebd 0x1fb64be81bf1902 0x5a23fac1851751 0x106c2514801811e) (w 0x1d9220dc4dd02d2 0x2f0c65f489f824e 0x1b5c3b148a181da 0x22d622685b89147)) (q (w 0x35fa470ce4702c9 0x282c3b148ff93d6 0x23fe47f8d74922b 0x1d9a48ec6af11a9) (w 0x39543034767858a 0x1c943b1491f8c02 0x92c01582489293 0x139c2ac8c228057)))) (q (q (q (w 0xb442aa45599222 0x252e4c38dec85a3 0xf8448a494d8c32 0x255605e8164922b) (w 0x24a23aec75d101d 0xf8426e495792de 0x2edc2f38bd092d3 0x1be434c81071806)) (q (w 0x118c379873b0dd2 0x1bce59189108bcf 0x6143bb8de70f65 0x10aa4b7c16b030e) (w 0x244c3b14993880e 0x8f469e823e933f 0x273e54f882e9363 0x11400c81fd1331))) (q (q (w 0x24c45338165065a 0x27ae3af890511ae 0x292a387c0830e1d 0x3732501c6af0e96) (w 0xcdc5564a0583de 0x268c46b4a0b8252 0x2662519c3931347 0x78c00982190572)) (q (w 0x4741b180cb0236 0xf344f6401382ce 0x78e21784310197 0x28444de81eb1a31) (w 0x34e4125824d06ea 0x23c3c3880904f2 0xae603c80b50106 0x10c428680cb0a1d))))) (q (q (q (q (w 0x1e415c8853085e 0x3dc37f886c8197 0x1e9c0b583a310c2 0xae61ed891109be) (w 0x27142bb89cb15cd 0x14d438a870d0c82 0x18ac28a81a90e56 0x1b14064888b173e)) (q (w 0xeb443f83ed110a 0x386443083ab13ee 0xae428484b3180e 0x10bc21883db0712) (w 0x20c03e880910a6 0x1e1c3d3808100f6 0x32c0b58187030a 0x2d421a87eb1086))) (q (q (w 0x13bc28640cb80f2 0x1c361c48e188573 0x10aa395c3990c55 0x24441e687a71c16) (w 0x1f144368c0710c2 0x143c15c84df190a 0x301c26d48098a1a 0x14344ccc4df10da)) (q (w 0x59c20c865f127e 0x20244298e3b12be 0x12f407b84350196 0x1e9c21a82b9111a) (w 0x202421a8b9a9013 0x1434642850e9013 0x287650e80b49397 0x2182389c4630e25)))) (q (q (q (w 0x202621a89cb1012 0x290617d829f1745 0x37244cb81fd1bd5 0xfdc07483c70146) (w 0x27dc51a811b023a 0x21dc3f588430966 0x24445b088528237 0x21b4284872309ce)) (q (w 0x12cc3a8811a878f 0x171458085308237 0x46c17685e30bd6 0x12fc28a8861078e) (w 0x2794603886d110a 0x1984331899d0cae 0x207c21a81670cbe 0x1f14446888b1482))) (q (q (w 0x16346e1411b8196 0xd9c18683111376 0x17142f085308b1b 0xb9c17482970352) (w 0x27dc4ce89e50b1a 0xf1c32f86610a06 0x301c4428d1f0a2a 0x46c07680f710c2)) (q (w 0x22343d38a41103e 0x6140c387871116 0x10d4065816b016a 0x214c1c48d8e8237) (w 0x21b41e38e13170e 0xf1e60388850a3e 0x218407b84bf10d9 0x222c08d887f078e)))))) (q (q (q (q (q (w 0x1f140b580cb086a 0x223405a87a7030a 0xf1e1988d728237 0x4fa08dc11b1011) (w 0x257a2f1c0e908ea 0x14221e1c3c30776 0x17ae21a83f713f6 0x46424f80a30bc5)) (q (w 0x17ac35f80e9096e 0x2a4c43080f70786 0x21dc42186291332 0x61c3c38351086a) (w 0x177c3d381850f8a 0x197c49f86590236 0x59433086e90cae 0x2d440480cb02d6))) (q (q (w 0x2d44048185180e 0x20240c28c068147 0x29346ea4119816a 0x214c26f87c510da) (w 0xf6c2ef856716f6 0x28c0c282a90aba 0x4640b2865f127e 0x2d440480cb02d6)) (q (w 0x46c26784350a12 0xdc0db80248acf 0x2a4c26489dc804b 0x1c5c28a8ab68bd7) (w 0x12dc231866907d6 0x218407b8e190296 0x10dc20c888b0bd6 0x10d443b8843082e)))) (q (q (q (w 0x177c3d381870f0e 0x279405183f90236 0x5ac08c81650cc2 0x159c05a88090196) (w 0x1af4314414b90fe 0x2d41a883c3087e 0x10fe4888a9287d7 0x10d40a583eb10c2)) (q (w 0xfe408d85df0f4e 0x2024065816b0146 0x2434430414b8ace 0x10d421b83c310a6) (w 0x24341f588608cd3 0x177c3d3843510a6 0x28c1fc83db0236 0x52c40480cb02d6))) (q (q (w 0x12dc1bf866a87d7 0x21dc42188611c32 0x106421f80b506a2 0x159c0a5866907d6) (w 0x1e9c0c38787086a 0xfe41ed811b0bbe 0x32c0b581190146 0x18a20a5c0b51012)) (q (w 0x46c2ef83510d76 0xee448843eb816a 0x137c09f80e90dba 0x1e9c43b88431526) (w 0x197c32c83f90236 0x32c0b5811902ca 0x1e1c0c287c500ce 0x61c21a83eb0296))))) (q (q (q (q (w 0x3a605180b51012 0x1b742f184b7093d 0x3a443080f70786 0xfe43d388771086) (w 0x1ba432f86590146 0x5ac08c81650cc2 0xfac0a580670196 0x61c3c381850f8a)) (q (w 0x21b2065c0b51012 0x52c05180cb07c6 0x9c01f40a387d6 0x150421881eb0162) (w 0xe94287860707b2 0x1dca013c4cf0aba 0x2f6c4b3403f82e2 0x4e009835e8163))) (q (q (w 0x1b12065c1750f4d 0x1d7a074c10b021a 0xfdc6134119816a 0x3a4255804113ee) (w 0x1e9c3e2886108b6 0x17840c28b8b0b86 0xe245a4888d0bd2 0x279429885350a8a)) (q (w 0x19844ce86570dd2 0x9e40b187870cbe 0x370c6938ca902d6 0x210c07682df18fe) (w 0x6fc0d488770fd6 0x13e4429413f8266 0x52e258843110c2 0x199c217842515ad)))) (q (q (q (w 0x14d44a7871510a6 0x1e1c238814b0712 0x9143d38c871912 0xb0c362816b030e) (w 0xd0c6938ca90fea 0xb9c63f8dc3054a 0x4cc0e381bf0352 0x221428a886d027e)) (q (w 0x52e051887f1116 0x24440e3c2230c39 0x1e44ef8ce50496 0x214c3338d1f15ae) (w 0x145429a894f0e2a 0x4cc442887f1116 0x32142c643c390da 0x1b7a1ecc4af13ee))) (q (q (w 0x2b5c23186610dd2 0xf0c1c483d910c2 0x5ac0c281870f0e 0x1e9c1a3826f125a) (w 0x28c0a5830d1b86 0x4fc0df81a9111a 0x222c442851510da 0xb0c6e1414b90fe)) (q (w 0xc4c66282e718fe 0x222c28a813f0296 0x221443681bf10fe 0x31fc2ec8dc2827f) (w 0x4fc01d8313198a 0x25242be413f837e 0xf0e27e88208297 0x8f21eccab50f79))))))) (q (q (q (q (q (q (w 0xd45b643eb933e 0x4cc43644199042 0x10fe5438620884b 0x25e225bc31d06dd) (w 0x29d22b3c1a10b12 0x97c11c458d853e 0x1db417d878a8b87 0x128448c8bb68bc3)) (q (w 0x1ea22f1c4bd01f6 0x196614485e985ea 0xbcc19a8d5b02c9 0x1d6c333810305de) (w 0x2d431089810512 0xccc324466986a2 0x1aee0ae8d770656 0x299c53b8d591791))) (q (q (w 0x18843208a130d76 0x23435dc351016a 0x19a419a82f30112 0x190c357836106c6) (w 0x143235ec351016a 0x29ba30bc6d70c2e 0xb2460646c581ea 0x1b761b9837103de)) (q (w 0x37ba36fc08111dd 0x108a38ac311061a 0x9cc3b44717811e 0xe6e28a839a8ea3) (w 0x2122404cd311a69 0x2154428884f122e 0x24fc08c49199096 0x2b7c0c187fe9293)))) (q (q (q (w 0xe4c14647ff89e2 0x28341cb88c4851b 0x26665fb886a932f 0x141c2184a3590de) (w 0x292e05a88d69483 0x171e2e384631469 0x222c41a8d5f1015 0x12142384a35806a)) (q (w 0x296e5c1860514b3 0x1812538c4cd1b6d 0x3dc0b34a8799fa 0x2f605e88e29537) (w 0x1a7a393c3e10e4d 0x2a7607682e7052e 0x360a552cbfb0d05 0x108255bc8271812))) (q (q (w 0xf142a94ac98872 0xc5ed8b9e8aa7 0xdd2569c1c91836 0x181a573c18704f2) (w 0x33fc5204ae993f6 0x2bb62538bf295d7 0x332c0df82c31125 0xec18982e905ce)) (q (w 0xec1898c7e9127 0x29440c287b895e3 0x2de446b893102d6 0x6fc66287d90596) (w 0x224c076803b0626 0x2f7c2b54af195e2 0x289430183d515f7 0x9d46088e630586))))) (q (q (q (q (w 0xec63680dd0626 0x2bf46ff836e95fb 0x224c01d831315e2 0x2bf60df893a95e3) (w 0x183c6624b019826 0xec189836f1bfe 0x29040188aea962f 0x150c5e68cec95d7)) (q (w 0x398c5a483d50ad6 0xc4c6368c8301ba 0x336a59ac51f0076 0x2cd466282450bb2) (w 0x2c5c13a803b0626 0x10c2449c89315e2 0x2bc62198405880a 0x2b5430185371481))) (q (q (w 0x1a0a58bc03b0626 0x38a41c489a31c8e 0x32fc259848b1482 0x2b5a341c16b01da) (w 0x235c39989310b56 0x12140c28ac70c86 0x10c45788435070e 0x2b42a2855d0a6e)) (q (w 0x2de40b58b170d06 0x7a467a822504fe 0xec1898251152a 0x2b6170802f0352) (w 0x1a0e0b58a510f89 0x33d2520c12514cd 0xdbc01781c5068e 0x2a5601d8313015a)))) (q (q (q (w 0x2a5456bc60f1885 0xec18980ad06de 0x38b458b8a96815b 0x2a560d1803b0626) (w 0x112c6d481e31ac1 0x74c54a8187162f 0x2b601780ad0346 0xb841898ad71c4d)) (q (w 0x24346288ac685c3 0x17467e8a871cea 0xbc189809f0012 0x2cc5bc42e185c2) (w 0x2f9c2154a958cf6 0x14dc0c38a11016e 0xb2c3b38ad507aa 0x2a5401781a303a6))) (q (q (w 0x2de01d80ad05c2 0x31cc1ba822519e9 0x2a5405b81870ecf 0xc4c01780ad05c2) (w 0x37fc5bc40ad8076 0xc446440b78626 0x2b5454384cd1986 0x31b406e831312f6)) (q (w 0x26c2056c0ad0076 0x19fa06ec2391922 0x1da2170c0dd1a42 0x132463b497b844a) (w 0x20454d49b18076 0x2a1e3b7878d0f76 0x21843be826105c1 0x24c46fc823e952b)))))) (q (q (q (q (q (w 0xc9c35186a51226 0x2a541708d3d1bd2 0xd245bc42e194a6 0x267c06e4327830a) (w 0xb84198867b04a2 0xb9c14b81a9197e 0xc4c05682e91362 0x1da2170c03b064e)) (q (w 0x61c63989091a4e 0xdd40f48a968ed3 0xb9c3b482e0933f 0x2b6056803b0626) (w 0xdd463982c112f5 0x2142160c31316f2 0x30145fd88ef0402 0x37940b5818505c3))) (q (q (w 0x25ee4498cbf015a 0x25ec5bc899f1bfd 0x25ee01d88930626 0x137c4258c050291) (w 0x132451888551092 0x2ea41658ad51966 0xdd463982250fb2 0x2b44bd818716f2)) (q (w 0x2b601d83131126 0xb2e693876716f1 0xb2a3b3c313030e 0xbc3b342cb8626) (w 0x1d9e1898c6d05ce 0x224e6e186230d99 0x61c6398d271212 0xd1c13f867a92f7)))) (q (q (q (w 0x1d9c0c382c0933f 0xdba160c0ad12f6 0xc440f481c515ae 0x7a618881a31906) (w 0x31a3b3c3111ba1 0x1b7a063ccbf135e 0x396c65f89af04c2 0x5ac0c287c9024a)) (q (w 0x1d9e311878b0ece 0x9441a48c0711dd 0x23ba4d8c37506e2 0x1f146038e6f0c72) (w 0x5cc04089b1030a 0x396c5e58cbf0402 0x7a43b387870f4e 0x7a616080ad0622))) (q (q (w 0x384c02081b51841 0x18e6421887701d2 0x39c2be83fd0af1 0x12f4586845f0b82) (w 0x147c150863910c2 0x6a417580ed1116 0x8fc17682af052e 0x244c1b7832d065e)) (q (w 0x94448289c50cae 0x23bc32f86610cc6 0x6143e28c071cde 0x210c43b87eb1796) (w 0x5cc0408de1111a 0x350460e40e78f4e 0x5cc073837304a2 0x1e1c10783470f4e))))) (q (q (q (q (w 0x32bc65f8bcb1b86 0x5cc69f8c1c81cf 0x31c34287ab1262 0x32fc07386230f16) (w 0x6145d4885c818f 0x349c49686cc81cf 0x14c40ee8c2887fb 0x16642c980ab0152)) (q (w 0x15e415782a10b36 0x77628a832d065e 0x2fd449b85d10579 0x2a41ef80370c56) (w 0x15242ce8b050156 0x3242cf85930a96 0x2740d481930a62 0xbb412582490136))) (q (q (w 0x1fcc43d8c7f04de 0x188c4478515108e 0x45c23e843a813b 0xdc18480ab023a) (w 0x193c315869b01e6 0x45e0b986490336 0xe2421583db1609 0x2ac29784350b32)) (q (w 0x47631180390a96 0x94408e8647022d 0x7f436682ab1952 0x7740fc8203013a) (w 0x271432b89e50c9a 0x19843318931120a 0xd4416788e30cbe 0x4cc42387f310f6)))) (q (q (q (w 0x5cc311888f0a2a 0x1724322873c813b 0xa8423380ef01ca 0xce463741178266) (w 0x4764ce89051b0e 0xf6c2c9889d0865 0x197c4e2857d0af2 0x287a0eec66113ca)) (q (w 0x7f412786490352 0x47414d81dd03f2 0x188c32f866113ca 0x92a0eec7410a2a) (w 0xdac3668ce5038e 0x71e1fe8ddd061a 0x163c209840900c9 0x9043398b3b0326))) (q (q (w 0xdbc63f82e705d2 0x277c4038911038e 0x378c3ac80ed10ca 0x1f408b862b03ba) (w 0x1f2404e807900f6 0x223c28a87ab02e6 0x21ec3f988470f16 0x30745e586231bba)) (q (w 0x4d428f8cf11842 0x22b2032c0c701ce 0x27640068ce5190a 0x243c430830d095a) (w 0x3b407b82e903ee 0x3a4672409d8f4e 0x9bc6568c810c3a 0x203208bc1a5068e)))))))) (q (q (q (q (q (q (w 0x3a42d8858f0812 0x342417282e91676 0x45c6e1830d1952 0x34044308d3b1222) (w 0x27452886610dd2 0x4fc445816f0f4e 0x1943e2888d0f0e 0x307428f8cf101ce)) (q (w 0x321407c4065818e 0x349c4dd8d6f0a02 0x2d4a04ec3731216 0x7a416080ad00ca) (w 0x2f34121814480cb 0xf54669856b15d6 0x32a45ca8ccb198a 0x32bc69385d91692))) (q (q (w 0x10aa056c51f0626 0x17e430e89ed1132 0x18342eb8d84818f 0x14dc0638ad5022f) (w 0x2b3c1898caf1906 0x170424e40c78a3e 0x15f4092832f11c2 0x375c71b8a870402)) (q (w 0x24144e286e91262 0x19fc340868507b6 0xc9c1cb80dd082a 0xe241c384b302d6) (w 0x29cc29c860d0bae 0x89c06386030fe2 0xd1c33d82511c56 0x6a40e68acf19ea)))) (q (q (q (w 0x32fc6418cbd0a3e 0x31e1898a97195e 0x31c6f2832705c1 0xb0465f8a9702d6) (w 0x31e032831303d2 0x33141ea8a2515f5 0x17645a48b951996 0xc4c63f87d901bb)) (q (w 0x7240568c82826b 0x297c70e40ad8626 0x31c63f8135015a 0x19418981e90582) (w 0x444253895c80cb 0x31e7378a86815b 0x4d611e86851262 0x4fe0e98e2f13c5))) (q (q (w 0x1b7a0a2cbdb013d 0x33ac03a41c7824a 0xfcc21741d38346 0x10a46d4895c83bb) (w 0x36a40a241e997de 0x283c1e789110ada 0x1c00581dd03d2 0x34342dc85890b0e)) (q (w 0xc34224851f0c32 0xd9404e41458622 0x27630c814506d6 0x242c2868abf1221) (w 0x43405641458892 0xb0c26882e71a12 0x16bc30e848b1376 0x2b630c836900ea))))) (q (q (q (q (w 0x2b41b786130b71 0x2742248911134a 0x2bca056c145030e 0x21c442c879f097a) (w 0x350442f41dd8892 0x199c68f41e98efa 0x4cc37c84d8844f 0x32fc0f48463044e)) (q (w 0x1e246a0888683d3 0x1e402e81dd03d2 0x2ad443541dd997e 0x90e11387210df2) (w 0x199c3208b511bad 0x393409984db0df2 0x77421783db0486 0x4441718297032e))) (q (q (w 0x323a0cbc449197e 0x9440cb8009013e 0xe8c2dd857f14d2 0xf3c59183a5074e) (w 0x2afc4d284df147a 0x5ac0c380ad0702 0x1124073809d028a 0x1afa04ec0650c32)) (q (w 0xdc26080a700d6 0x1042e5862b0bea 0x11cc039861d0a8a 0x2854227893d00ea) (w 0x21546ab82a1086a 0x215c3eb8839109a 0x1d343cd877b0c32 0x377c128864d0cc2)))) (q (q (q (w 0x5ac73786631226 0x61c5fd81850f72 0x1f641768589197e 0x1b3c1b786490336) (w 0xcb46548331055e 0x24cc128825504b2 0x21344288ddf0402 0x30143bd80650fae)) (q (w 0x198c489865f120a 0x6143dc816b1cde 0x212c65f818717f6 0x349c3ec4037813a) (w 0x19401b88fd12b2 0x2a745334037813a 0x25f466187ec8083 0x2b9c63f8ca91826))) (q (q (w 0x1ae032803704f6 0x934640851f1cb9 0x25642b38cc1030e 0xc4c1888c130b12) (w 0xdc13d806b061a 0x7244f9406b80ca 0x112468689710a36 0xc341888c130626)) (q (w 0x31fc655409d84f6 0x29c13d8afc814f 0x24e422485b90456 0xdc13d806b013a) (w 0x14dc559403780ca 0x1ae225877880cb 0x20a441a89171055 0x20d204ec831105e)))))) (q (q (q (q (q (w 0x2d4418882f0736 0x2b62b28c22814f 0x39e1c38983124d 0x65e20b8a6d001d) (w 0x1de20eec2f50f49 0x8ae27f87b502de 0x9a121c6190505 0x25ec05a4027888a)) (q (w 0xa0e0b68ac084b3 0x39aa15ec6271961 0x5cc27c42c1899a 0x8160c682048587) (w 0x12fa170c2fb0bc5 0x188c46742e381ee 0xe6e3138e5e8613 0x16121d2c18510b9))) (q (q (w 0x17e42ca43a7831a 0x104e529813487fb 0x10ee1a880b506c1 0x264223ec03115d9) (w 0x2d450c44bf8c46 0x2de16580b68983 0xb8a165c30f14bd 0x23c65f42e382da)) (q (w 0xc7148bb489f3 0x73c5e68bdb0756 0x14060c2850a89ff 0x1f2229bcc630235) (w 0x15966038623024a 0x16163c586230f0d 0x139c30880ad12f1 0x1afa056c55909d6)))) (q (q (q (w 0x13a270c4e309c2 0x10dc52480670406 0x12f43878b2709c6 0x1fbc43c83e11a26) (w 0x1e2444388630f52 0x1ba432f8127006e 0x2ec433186d70cc2 0x1e94586878480cf)) (q (w 0x19c26e83e110be 0x49c5d8865f127e 0x5ac3e3886f006e 0x32fa033c187030a) (w 0x221c128827b1a82 0x61c0b585b90f12 0x27dc391459590de 0x166644387c7024e))) (q (q (w 0x5ac01b85950b0e 0x1656033886f030a 0x5ac2ca844f0b31 0xdc033886f030a) (w 0x46c393888480cf 0xdc033811b980e 0x188c437818502d6 0x1b2c1718d1480cf)) (q (w 0x242171c7dd1bde 0x2394435459581da 0x31c331891303d2 0x176c26841e9997e) (w 0x137c284861d07aa 0x165417241e983d2 0x1bcc58e42e785ce 0xb9c59d850309ce))))) (q (q (w 0x6140b581e91a12 0x94465f8067030e 0x1d41b785af0b66 0x7a63678ded1c3a) (w 0x1c428385870829 0x1c8c4fb80ad07ea 0xb8c68b800b0266 0x5ac01b84170e2a)) (w 0xdac1868187030a 0xe3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2096693378458565422175678352261156432077299289423905832985),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,9187564034978701901902),(9,239478555724340992991440336951216474191485872852090890),(18,8539149479943677134524627072172039),(19,136904701501641),(20,14429577351),(21,8486322025807343861928),(26,933921),(27,12953509966),(29,136352395354240),(30,14362869846),(31,1441222253865271325),(32,6789226048229694767130),(39,126033247002113479417102347),(41,544755279439118145865691332752),(50,1080992017096958119),(51,614076596908578503651968827406),(53,941366134459334672),(54,157236269858830),(56,337600154893907122980349504307434219266062),(57,4787153802823830214726680507973770),(58,16175136961),(59,435806883542358030672054009992),(63,12322888955985366491143),(72,6161428719241774940174),(78,13651626560119993008178),(81,131950053294161),(83,1035933475196633138),(87,1558296054712582173),(88,8523413676186657964167),(90,1572993),(91,9187347844051491758214),(92,576496490458316832),(93,118761685942343),(94,70374851346446),(96,2028466291749516073564784185065478),(97,70370489188366),(98,576519579531337754),(99,86446092011550243540959246),(101,131948912058401),(107,13651108582381641228307),(108,282280555164959807612756787240),(109,127242468005662085500534803),(110,616566682714183575967479750824),(112,10552573523844911071254),(113,105558955261975),(115,1085488470704095408),(116,8855405529915917942896),(120,13208765039629923311714),(124,1117010369292394656),(137,14362787991),(138,12618090910408166268998),(139,136905641099471),(140,3408064),(141,5030631840077337977065616122839054),(142,1032554427292967855308734349341),(143,105557411504145),(154,529885490233986220046177009678),(155,93698835389548385819475990),(159,8486439136440018600103),(162,16174932128),(163,1040455772025577647),(164,4722884447410435317786),(165,576519582752784426),(167,4243142980910794932253),(170,1504311682318065711),(175,14362787926),(176,264946674421302465400360058894),(177,157232310468630),(178,157232310468622),(179,157232310435854),(180,157231907782670),(190,16712081522),(192,4888632711090444262899068058214543),(201,91819019944070),(202,94018043199622),(203,9187564034428946186432),(204,8523368657784717525126),(205,14905419600110310195234),(206,95117554827398),(207,99515601338502),(211,194621209362531),(218,2089335797133173826439968242941962),(220,10846928735012546469894),(221,10847144907794660253702),(222,411078048925822023393198867443441444667426),(227,1771099123350495272977),(231,69823804979453883109982342),(232,1035926881885814886),(233,1085473625417900201),(234,1035927981128999046),(238,58278478815287),(241,995414828620832910),(244,337600154893914550923222526883960818966542),(251,116010759012502),(258,262473513392659557448776220682),(260,11678351531),(261,11544125578),(262,927820695726317583),(265,71947061667895796566125446952206467086),(275,238054736658446),(277,105563586428961),(278,62266800964111105835221126),(282,3288653839),(289,136905372663886),(291,833262149740863630),(300,1117024661265326209),(310,2271877479334687806636249575604240),(321,157236001480729),(324,576496490189815840),(326,103367400792108542871592982),(328,1080969475564880016),(329,1035933475129811008),(337,282280554095039643588122443794),(339,12323208724203830894666),(340,136904768725208),(345,66528104423481),(348,13959954589),(350,11806425149670160719904),(352,16712007893),(353,3800421136337515782161),(357,9187559539074045223080),(358,13355929156955451023407),(360,59822521210098784730594229708680224808),(368,4464630027628312977433),(387,12765664862997775466522),(388,544997684231667760),(389,2434136759790973803798492227059736),(397,78623671582742),(403,136902151168157),(427,101167352111273),(429,14496800913),(430,589390329183402365469957920360253899292686),(443,1540348726412509251),(446,29922832695026112912244742),(447,14794739153262386675778),(453,9187582058721449509030),(458,9187564034977695195214),(459,136903761993935),(461,96722588789153246367678496),(462,12027736546106405347334),(463,12027736550504451858438),(464,869295345209041068),(466,136352395329693),(467,277331515976455221854708318214),(471,1040455772629557383),(472,75264635318065312367788238),(474,8486470661086043586694),(481,55010331046479033889194010),(483,851203421062217742),(484,10552618580186109968463),(491,4169319983513774276625),(492,1558331239151779868),(500,262471398731836522570574807046),(501,576487143736918030),(503,576522881690370096),(504,130305953980587),(510,75264672225071954981929160),(511,1504253408134668358),(514,932357836432261262),(520,1085489020191244448),(521,64683287382078396001730574),(524,1288129556637212686),(525,7018560560291902968519433935601686),(526,10551929466764516515865),(527,1504246261309063182),(528,1504246261309030414),(529,1504245711217672206),(530,16107044891),(541,1441187618913386528),(542,9150670554526924595375),(543,576490992228941846),(547,16175005856),(560,8560329705974331482318),(564,12470404365078758055954),(566,8486475167988299972808),(567,121510397894802),(573,931043344366741608341088698420),(574,126458401448087),(576,1044962122311065646),(582,3858174576816035827157961455477566301433708550),(583,9187559534128390611151),(584,15385066493217537122333),(590,1540279456911474758),(591,1540279456911474710),(592,1540279456911376406),(593,1540278906820018198),(603,74960522106096258303525032),(607,544997684231733304),(608,1035933472109625382),(613,136903627759817),(619,1558296054712647754),(620,1558296054712647706),(621,1558296054712582170),(622,1558295504352788506),(624,122407429003680743806222365),(628,959370085461631116),(632,14832697501),(633,33853944681719847509622818),(634,96718234826095207838384153),(635,576510785384349713),(636,11677589519),(637,10551929466763308433433),(638,3247018808627060539418),(639,69823804979456633566838958),(640,120960776151197),(651,194620672491619),(652,194621209395299),(653,136355079839911),(654,1884387),(655,227),(667,9150666003644001427535),(671,1121523315305357481),(680,38689869442725882091987023),(681,297137347494756763937762803746),(682,891425031574052344718489354278),(684,132506655105200),(689,13208337187768711700553),(690,1117024659453255707),(691,1117025214175510701),(706,1117024658647949328),(709,9187564032779745624237),(710,576523977913352218),(728,15906513073),(734,113255536771095),(737,11142342363015744405542),(739,13651113095330674696242),(745,1639371844329496620),(746,1675405039931916340),(752,1116971876250738704),(754,9150620988535831134255),(755,12802585385937366868023),(756,62676525326391),(757,9187514494833112236232),(761,100949475365900790123339790),(772,1771099123350495215630),(779,15680723342537372811278),(780,16712081601),(783,927808049665204302),(784,3539072),(786,1288055334098911249),(788,1819525176011653184),(789,14351864145614343323654),(790,8486466158039661658246),(791,14499438098204019736582),(792,128451098641342737766514699),(793,14942159955973048975366),(794,15089733908562725388294),(795,15089887040847405711394),(797,3449143),(798,9150670554528535470288),(799,287236849531992806552810938410),(800,3547451),(801,3383424),(804,14315123789751604543522),(805,100617059221639),(806,3481873),(807,14499591230488700059682),(808,14647165183078376472610),(809,14794739135668052885538),(812,4722879928964984733728),(813,3547421),(814,3383583),(818,927820696665718806),(819,3547423),(820,247607957531424150313515614222),(821,1801510777502171200),(822,3187043),(823,3187015),(824,3186983),(826,118761216106634),(829,1121502422705299632),(830,3383599),(833,10552618562593588379670),(835,3547439),(836,9150512907648506642489),(837,1288077325875019802),(838,1121528814205984984),(839,3383607),(840,1121531012155121824),(841,16624574905800796888285198),(842,19940752691209069401735408180477222959),(843,91280688606981318882222094),(844,3547447),(846,109415461452963107158966287),(847,70372771119130),(851,66526493745207),(854,11437499296285676986415),(856,96216797241383),(857,38688024556625685391785998),(858,3547457),(859,3285347),(860,2028448957264014187361744988487686),(861,136123914217833421882641177194563043934214),(862,247611886577276425851256455200),(863,14942313105852063088706),(864,1292583126337929242),(865,15052993570294320398402),(866,576510783773736985),(868,15053002578592818323462),(869,810742502202245148),(871,1085473625686335657),(872,3023183),(875,3481935),(876,3514703),(878,9039773894211399843954),(880,3187027),(882,13761568335255637671942),(883,576474497675304974),(884,3449175),(885,136904701575337),(886,3514711),(888,2842911),(891,3514715),(894,132505983910064),(895,414381198463467542),(896,492747478663925329136374149912835142254626),(897,64685206127272410331078795),(898,391846155748876313),(901,1085493968597868751),(902,7342200505934513651737),(903,2951834876848168452113),(904,188030850195478),(905,34759975017706603634155542),(907,1504245711217672239),(908,576509136654090295),(909,8154433776310325674119),(911,127008761110697),(913,65285942272292748225888270),(914,3481963),(916,123324084731801904668377138),(917,963148483613934191257938182154),(918,828762948831158441),(920,8892375600151817486536),(922,927808048926761015),(923,122408203798455938494070850),(924,1288077326546059289),(925,3449203),(927,136352328237113),(930,9187582063123053093072),(932,1932092074401251350),(934,3449209),(935,114363102478407),(936,8892141389879100956840),(937,4722875425365424463904),(938,38688983926947801589170246),(939,100949254004974105169363023),(941,576496490458251296),(942,911196412064140109638250856502),(943,3408000),(944,3440768),(945,3473536),(946,1288059731944095769),(948,106115154469009),(949,13959954525),(953,11806492703664302719005),(968,80273610948632),(983,1035891143395270746),(984,1630362445917470765),(997,1117024664621359281),(998,576524531696025650),(1000,819754099772031030),(1002,864771402066083904),(1006,963869287847886934),(1008,80273610948698),(1010,2842752),(1012,100065692762251),(1018,106115154485405),(1019,8560329705972183711912),(1021,116009685147786),(1022,972895730905047175),(1023,136902620717201),(1024,1288072927291588630),(1025,136351656190009),(1026,126450683011095),(1027,968387729405624455),(1028,91282754745906969293742122),(1034,1414189110893363247),(1042,409872651033772046),(1053,117655865213017),(1096,864786795631353905),(1097,9150666023438097121409),(1098,1080930438539124793),(1099,196819561537571),(1100,14832836817),(1101,113813011112078),(1103,1288079524898250777),(1104,1040432681273638935),(1105,2744448),(1106,132504104575133),(1107,2941231),(1108,1035913683047817277),(1109,157236269940758),(1111,15435874331),(1112,3088695),(1113,576511335945879578),(1114,1085497266461343889),(1115,8707854095876281778322),(1116,3481959),(1117,4722884455657577693222),(1118,1035907085977903119),(1119,576527279736946744),(1120,544999334170386520),(1121,9150666051479267770566),(1122,1121528264047395029),(1123,1040449725315334286),(1124,977397681265098894),(1125,1040432681274704047),(1126,114363101438023),(1128,111230326070596805665177648),(1129,11142297321521979711530),(1130,11806425149669892284448),(1131,3506304),(1132,85770497163278),(1133,1734183115005916004366),(1134,1080969474155085885),(1135,6040510487),(1137,157236269940750),(1138,1360145914559586318),(1139,7637848342013284106256),(1140,113812742217870),(1141,100065692762255),(1142,118211527385238),(1144,2629947),(1145,1121528814205984944),(1146,30226576963107594317611036),(1147,1044962122311065775),(1148,559606930624056423382736355374),(1149,132505648357536),(1150,1085473625350676640),(1151,14362001441),(1152,864791189852258327),(1153,3394610777814605316125),(1154,3416379),(1155,157783274373146),(1156,106114483224721),(1157,14497210528),(1158,1040449725382910154),(1159,100616455241874),(1160,1810632),(1161,3481903),(1162,4722852930459380867114),(1163,111829881547431942942285874),(1164,13651626560120932646962),(1165,2066283055127843782678),(1166,15200626059232449781792),(1167,9187523502581048852648),(1168,2547999),(1169,14765719633),(1170,4722830383871055749134),(1171,132505916866772),(1172,12766074746088867758106),(1173,869290946961080477),(1174,106114617548960),(1175,1040432131183337622),(1176,3514655),(1177,1414189112973738031),(1178,824241204979908742),(1179,14315123807345938333762),(1180,1085473625686343855),(1181,96768768704678),(1182,16175046865),(1183,3416411),(1184,190221619183690),(1185,136905372663992),(1186,103371644007116257754800150),(1187,968388282987126926),(1188,2842816),(1189,1117025211692531885),(1190,132504104648877),(1191,2951834874649145196561),(1192,132505111470256),(1193,1085494517078286505),(1194,70370891874318),(1195,12766074746089203302426),(1196,132504104575136),(1197,1020120928945452853645913292880),(1198,7674777888649368436870),(1199,3247018808625516978190),(1200,106114683740217),(1201,576487143736950822),(1202,972895731106586825),(1203,1040432130981970062),(1204,12765628834200420999194),(1205,126450683011155),(1206,85769557909565),(1207,10552406904956309332022),(1209,1085481871218172070),(1210,13208413754460270542886),(1211,972895731307700371),(1212,9150670557827942449320),(1214,869295345141883022),(1215,126454307012635),(1216,70370891841550),(1217,132505715417264),(1218,3481969),(1219,136351858475181),(1220,941366134862626954),(1221,113812742193290),(1222,6494024117452704669832),(1223,1035927975893524519),(1225,995409880751382726),(1226,4685689757393953524971057843535898),(1227,1121528264047337679),(1228,13651113095330674720818),(1229,136905572950073),(1230,3416435),(1231,1121502422369673361),(1232,1360145914492403726),(1233,576509136654090262),(1234,132505916866767),(1235,3947873475242431397902),(1236,14832771217),(1237,136352327213111),(1238,176475643133978),(1239,136351119769643),(1241,134156258082877),(1242,190221686366290),(1243,96718788480624496352821280),(1244,12885426203),(1245,136355885293748),(1246,103915594293390),(1247,96218677321870),(1248,1414193508939915290),(1249,1121528813198770333),(1250,3416427),(1251,936862535571259531),(1252,13651113095330339184727),(1253,14430109856),(1254,576519580202450991),(1255,886434588447054839993682411584),(1256,414381199000338454),(1257,12886179873),(1258,1080943079768596527),(1259,5838921751),(1261,8486470663288824971398),(1262,8486497688185728516296),(1264,1062970470956474549),(1266,3449191),(1267,203417369329699),(1268,8855486620552029077654),(1269,174242352316368503129206535781290741022738),(1270,121510599155912),(1271,1085485721589465289),(1272,8855301946026721869968),(1273,9150670554527931424966),(1274,134704738697416),(1275,14564384972),(1276,1121528812863414441),(1277,16711885004),(1278,100616455241779),(1279,136352328261805),(1280,14361747479),(1281,1020135437826175646525613670425),(1282,101716906614955),(1283,136903694680169),(1284,9664208929),(1285,576510784444907549),(1286,14228791503),(1288,106115020226720),(1289,247607957162471252242194317318),(1290,16174973137),(1291,14497194144),(1293,136905573728361),(1294,101166680899713),(1296,14765596832),(1297,117658213859355),(1298,119310837670039),(1299,136905573990569),(1300,819750799357165583),(1301,1842008533760172038),(1302,1288077324331466777),(1303,117269494144196338226946082),(1304,120960037953681),(1305,4722830402015615115286),(1306,1080969475363061820),(1307,2028466290842674116885172300431366),(1308,4722884455657577725994),(1309,157783945461786),(1310,114363102494918),(1311,136903627784342),(1312,70370891898902),(1313,1080982672120594589),(1314,136904768463032),(1315,1121528813870252208),(1316,2028466291749516060052333485178886),(1317,3506368),(1318,12765628834750780792861),(1319,8523206506205483950226),(1320,157232310493206),(1321,10470162465),(1322,13060772240176380764199),(1323,129757137567861),(1324,16443400338),(1325,136903359135890),(1326,1292563883072307222),(1328,34759975017706602023297038),(1329,4169446095851568209937),(1330,1085494518957400233),(1331,70370891874326),(1333,118760746262673),(1334,136903762043084),(1335,70374851346454),(1336,16711852216),(1337,1044962122311327951),(1338,70372099964954),(1339,576491542320398358),(1340,4722911466257004249113),(1341,118761685926023),(1342,114363102478471),(1343,106113609965617),(1344,14942272563556993163270),(1345,132505044336775),(1346,1277979),(1348,8486475169637500305608),(1349,8486466158589753508040),(1350,109413756493959),(1351,1121523865061089449),(1352,9187577558973267239112),(1353,136903963369680),(1355,72542670448848202592682128),(1356,15906570445),(1359,13208413754460270772294),(1360,118761216082077),(1361,116010826260627),(1362,62264992588645254035669014),(1363,1288079526509010976),(1364,1121523315976364201),(1365,8560329705974331457736),(1366,70372771053594),(1367,1121530463808970968),(1368,136905372786893),(1369,1080992019110232231),(1370,190221686366282),(1371,510089330380716707653997682720),(1372,9187514494833246453960),(1373,1396163716999209010),(1374,113260167282721),(1375,14564319433),(1377,1117010369292337312),(1378,544971292731113504),(1379,1040450275608510671),(1380,12322933991431280402446),(1381,576504185160384529),(1382,1288072926284955665),(1384,4169319985712596197393),(1385,8523413693231168676015),(1387,9187559539074447900839),(1388,1288079522884927505),(1389,136903157883037),(1390,132505916383377),(1391,13758603409),(1392,8117414157133615824923),(1393,2312442300053332916468614301057042),(1394,11142315362309238030383),(1395,106115221545105),(1396,136904768585912),(1399,172636010537010),(1400,113813212414094),(1402,106115489857593),(1403,284758551638698843234070356047),(1404,11806492703664101392409),(1407,9187564033879257505968),(1408,824257699667894444),(1409,117659757895814),(1411,9150670554527864299720),(1412,100953275899579284265820174),(1413,2028466291749552967052931537059858),(1415,1292596872448065618),(1416,122105197422654854925770786),(1417,576504185160417297),(1418,576949579437753854169768378502),(1419,932351236476379278),(1420,106113610784817),(1421,1288077323928805393),(1422,118761685942470),(1423,1085494518957547718),(1424,1085473625686147217),(1425,132506990485703),(1426,132506990485680),(1428,931043344366741608341088960596),(1429,8486479672687237652682),(1430,869298643206905995),(1431,118207567044679),(1432,1630361895557636173),(1433,127008761258150),(1435,132505916833952),(1436,16617195862012337906097615701350211602),(1437,129757137494162),(1439,132505916858528),(1440,972895731240804553),(1441,14430118089),(1442,127008090284233),(1443,1666466566462398514),(1444,136904768413877),(1445,8486466157489234174016),(1446,96718788444595699669467183),(1447,576524531696156754),(1449,1117024662808698958),(1451,136903627743435),(1452,100067437764751),(1453,9187564044322335940742),(1454,136905641001160),(1455,16616688715104353167133541411229655046),(1457,118761685901513),(1459,3039519),(1460,123616834470152191827386402),(1461,13208413748962376736809),(1462,1288077325875019790),(1463,3209985700644520198170),(1464,819750800968704143),(1465,14362787863),(1466,7464543302034975121872213387386988),(1467,1360182748199043086),(1469,8855486620551492485288),(1471,1288079527045947424),(1472,113812742193227),(1474,1040450275608486035),(1476,1085463728873414798),(1477,12618090910408166268950),(1478,576496489652813853),(1479,111225898316026437949849648),(1480,1085463729074946190),(1481,932356186829086859),(1482,136903694680245),(1483,119311374639250),(1484,16711917785),(1485,16711811232),(1486,8486322025257252274310),(1487,96218408665226),(1488,932341341543014539),(1489,2066283061724913541134),(1490,1044962122311000233),(1491,120960171901073),(1493,8597218666330316988586),(1494,1040428282691272873),(1497,96218677100583),(1499,1396179110161997846),(1500,1117025214175502509),(1501,131957301805227),(1502,38688024574640084572438554),(1503,130304208887976),(1504,136903090479249),(1505,1040432681274695830),(1506,788210208669253766),(1509,136355549028458),(1510,1040455773166624934),(1511,7342742365850772844723108072390698),(1514,1396163716999208998),(1515,1396179110161997862),(1516,9187577545776375972001),(1518,130873009199294453656182826),(1519,15503769766),(1520,1121528813870399654),(1521,995414278797525149),(1522,49483862171671),(1524,16711803040),(1525,1040453023917793484),(1526,932345739924816007),(1527,14832722058),(1528,1049465171377447046),(1529,1035947225669755014),(1530,16616688715103144019930474951534026758),(1533,113259361722383),(1534,12322888959833724805134),(1535,111225898279992691517685777),(1536,576504186167099414),(1537,1540279456911474743),(1538,113260167282715),(1539,131951865233435),(1540,927847080649941007),(1541,797233348962942992),(1542,98967590600818),(1543,869293696008708231),(1545,810744701695393960),(1546,113254932684833),(1547,864790096045736000),(1548,864749957629435968),(1549,8523413693231168536710),(1550,136355549028442),(1551,12416573609),(1552,1117024664419311718),(1554,6826115061372641673377),(1557,12322906976431257542726),(1558,810742502202146832),(1559,923341288442667156),(1560,1121502422503882887),(1562,75264155684704447117074579),(1563,8486321992267675230262),(1564,1121502421899878560),(1565,972895731106365586),(1566,1040455770549117063),(1567,14228791441),(1568,96768768532615),(1570,13577348635934797389872),(1573,100059182391339),(1574,1121526065158389941),(1575,12765628834750780792858),(1579,1117024664621359272),(1580,131957033476281),(1581,1630362445917470767),(1582,1121523315976298665),(1584,1121524415823773900),(1586,113813010899089),(1588,1099008064873668765),(1589,157233853997081),(1590,1121502422369714342),(1591,172629432959026),(1592,1117024664621293736),(1594,869295345141883040),(1596,1080981022584717456),(1598,8597218685024632193230),(1599,106115221545133),(1600,96768768655499),(1601,101167352152230),(1602,14832836823),(1603,1099010264769462444),(1604,9002952466407603216561),(1605,132505177284623),(1606,74962256293718159898493070),(1609,8486321995566612815926),(1610,100059182276625),(1611,990911229463224480),(1612,118211460300960),(1613,7822360836893427728552),(1614,927841582420713487),(1615,96723215973956399202172960),(1616,14497218760),(1617,13208386729564038815782),(1618,153825742750172195952898288667683769876514),(1619,128106460790951),(1620,106115154485424),(1622,130303940485286),(1623,8855306450726129352848),(1628,224308023345251),(1629,11806492703664571342873),(1630,8486331036855224877224),(1631,1425454),(1632,74962293209700666021634215),(1634,75264635363083714307678375),(1635,69521130766659259036942470),(1636,1035945575932330155),(1637,75264635363083714307678358),(1638,9150666051479267508390),(1639,14462490573459618586630),(1640,6789226069126523469958),(1641,828762948898177171),(1642,106115490054177),(1643,1117019159076413545),(1644,810744151738220686),(1646,10552654602935479500891),(1647,8486322008206566809616),(1648,13355924648408021327914),(1649,8892199938872944361518),(1650,1117027412192166038),(1651,7600851288121161212048),(1652,127008425828509),(1653,1049439880529477801),(1654,117661100073106),(1655,124806650757288),(1656,74962256293718160435437736),(1657,98967590600871),(1659,927820695726858321),(1660,1121502422705234089),(1661,113643749955257346237980728),(1664,103367622207080622914215958),(1665,136903225057464),(1666,2028374673607142817089751238328326),(1667,1121528813870096557),(1668,968375087236817043),(1669,114363102224523),(1670,132506722099376),(1671,4722776353871411855374),(1672,1396146123604934675),(1673,32342160285471891928596494),(1674,98967590600728),(1675,98967590600810),(1677,8486430115490425069607),(1678,1819518574713471015),(1679,157240632016910),(1681,14497153184),(1682,75264524642109965081100456),(1683,106115154485408),(1684,792729753228730503),(1685,32342123342444149682331662),(1686,2914801762269296590870),(1687,34759974873573822164082713),(1688,1080969473349263407),(1689,11142869348493644128270),(1691,126450682830881),(1692,869298093920878737),(1693,14430101705),(1696,3948013085731368206353),(1697,1010195646232350740450671951938),(1698,10847144907794660253719),(1699,1121515068431245496),(1700,896302744545095595916033155121),(1701,1116998273120690314),(1702,869295894964731965),(1703,1914089222441812010),(1704,932341891634380939),(1705,8523413693231168536719),(1706,1288072928499548177),(1707,132505111232685),(1708,1751936541212762118),(1709,247607957051759260403119644678),(1710,132506990280849),(1711,508942496047685664),(1712,118761148645521),(1713,2028404388097315963414624241598479),(1714,70126220951324129169359015),(1715,8855473083357954695207),(1716,1396207697397170198),(1717,1396207703839662130),(1718,9150404794861318774800),(1719,1098999267975372960),(1720,136903694753973),(1721,270239069131423758),(1723,14351864157160289263626),(1724,2951834874649145163793),(1725,30225580708309479234822183),(1726,828762946549137542),(1728,7600923328665922953231),(1730,120960776306895),(1731,112443752355270242096021554),(1732,10884029392041627942946),(1733,100953792367942524675424320),(1734,136905372541104),(1736,136905372696736),(1737,9664413729),(1738,1121517817142968477),(1739,576523978249003034),(1740,1445718706331508762),(1741,132506722214096),(1743,136903157612701),(1744,1121531013564604623),(1745,503637843795665278203456558679590902759458),(1746,13872496542763753201720),(1747,14942159963120948363279),(1748,120960172171409),(1750,708171221461708926612297605152),(1751,1693423836756484184),(1752,8782736489774992637541603795533838),(1753,1121528813870317752),(1754,117659958722583),(1756,3948013095077217042449),(1758,4464621008333423632416),(1759,13208332681419566997542),(1760,9150512902143969075257),(1761,1080962878159519856),(1762,13651108582384393183287),(1763,27203930336646697224339496),(1765,1558304301049856011),(1766,98967926169768),(1767,108203104088588605979025455),(1769,7505387856700126030734667175772187),(1771,1288108665379086368),(1772,103371643597287042329468950),(1773,124807523311784),(1777,157240632016918),(1778,8855364976073895190575),(1783,98967590600794),(1784,7600761190282103619606),(1785,16643981339),(1786,136903694672053),(1787,10552465437452847923232),(1789,1288108661419540502),(1790,157232109133846),(1792,1288142746280001558),(1793,869298643206905946),(1794,188572351332374),(1796,31131869213123432084062225),(1798,8892371093253386789040),(1801,9150666051479267893455),(1802,3247018808625047150606),(1803,127006546518185),(1804,3247018808625516986393),(1805,1040450275608486038),(1806,828762948831117480),(1807,1099008064873791645),(1808,132507057529009),(1809,13825064987),(1810,828760198038306870),(1812,8523373161384681005198),(1813,8855504605810728960144),(1816,616566985941969825737838313646),(1817,792726998207307791),(1819,1288115264999538735),(1820,864770297587572761),(1823,594280739987744657372539518998),(1824,1292583676697788442),(1825,1049435481946030249),(1828,487301631484064890391735115939970007236679),(1829,1116971880478416921),(1831,106115489988765),(1832,1080970024246444060),(1833,1288072926284922897),(1835,172627352502301),(1837,106115154436265),(1840,72544146350521829964587151),(1841,1121515066753458342),(1842,1040440377453437071),(1843,111225898279986644271079472),(1844,1504246261309030447),(1846,648581026087968817),(1847,157232310493198),(1848,100617193644201),(1849,1771099123350495215633),(1850,14362534027),(1851,11142090152090762821673),(1852,136347092787257),(1854,1121528813870252205),(1855,114363102232747),(1858,96768433111086),(1860,972891881607495824),(1864,12766061192959392145434)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12b433380ed02cd 0x121421086db1836 0x105c2a18a150712 0x80441d40ad886a) (w 0x1d3448985f5047e 0x12ac06386610cc6 0x2b452c81a90a36 0x1cc2e580030012)) (q (w 0x141c282844f0c3a 0x1c42c485671aae 0x32fc0f482ed06d6 0x61c0c2816b006e) (w 0x1d42a280670a3e 0xa405040678d9e 0x724640824d15a6 0x105c033827b087a))) (q (q (w 0x19e28f8187006e 0xd9c64181d319e5 0x19e0338343068e 0x188c033811b1839) (w 0x19e0c2816b006e 0xdc4468a631795 0x6143e481870f16 0x1382038c06710e2)) (q (w 0xf84689870f086e 0x16443148889024e 0x1f243c5887100e2 0xd44033884710f6) (w 0x61c0c2816b006e 0x7242b340678076 0x25f46548c13049a 0x1dd401d858504f6)))) (q (q (q (w 0x19c03c808f0106 0x338a033c037030e 0x1c6033858512b2 0x34e412c89bd19c5) (w 0x23c0418cbf00e2 0x1c603c8067006e 0x30b2039cb91197d 0x1c401d40ad8106)) (q (w 0x31e033895880e3 0x240c35184df0c2d 0x313a08dc129065a 0x10d433f893f0ed6) (w 0x9440e9cd2b11ca 0x80408d833106e6 0x1b2c0948d1707c2 0x23f40388d271bde))) (q (q (w 0xdc03380c719c6 0xdc58c81d28237 0x1fd46f78ce300e2 0x31c03388fd0236) (w 0x1fd46f78d170266 0x31c03388fd0236 0x1f2431187c4818f 0x74e6958bca8237)) (q (w 0xdd412882590a6e 0x32fc01b80710622 0x31c60e806718ea 0x9440e941e98076) (w 0xd1c4968373197e 0x14dc69381e91126 0x31c01d8259183a 0xee01b806700e2))))) (q (q (q (q (w 0x684033cc7f1979 0x14a401d8313034a 0x181c6758c2c80e3 0x1db44af84b31bea) (w 0x5ac18980370872 0x30b2063c1870076 0xdc1658d150586 0x1cb20e9c5290076)) (q (w 0x7a60d1803b0626 0xec12cc3131905 0x32fc2cf823c8587 0xb0c0d481bf0a66) (w 0x1a1c4f281d30346 0x31c5fe86db0daa 0x31e01b8393030e 0xdd469381e91c39))) (q (q (w 0xec18980c703a7 0x32fa038c071018f 0x33cc11e82e3837e 0x198c4898c830352) (w 0x5ac01d831302ce 0xb0c13082e285cf 0x1e0c3d180f705ce 0xc4c70e42c39c2e)) (q (w 0x61c16182e78076 0xc365128bde8587 0x61c6578ccb198a 0x68c2ec8b950596) (w 0xc4c01b84170586 0x7a417342c38076 0xb0c0e943119a4e 0x1c6038803b0626)))) (q (q (q (w 0x94464181a90269 0xd1c63f836f197e 0x694249813b133e 0xc4c0388a1d02d6) (w 0xf3c03240718076 0x181c6fa8c83163a 0xec1898a710992 0x31fc34b8cbe80cb)) (q (w 0x94401d8313034a 0x18dc29486c8826b 0x7a43ee82ab0596 0xf0401c8069026a) (w 0x244c05580a9002e 0x10e41eb86630c9a 0x1e743be8a231cde 0x944032885b0fb6))) (q (q (w 0x4ec038816b006e 0x96200bc1870076 0x104a12cc03b1952 0x2a3c264877d04c2) (w 0x6a40df81ed197e 0x32a41a382e704b2 0x4ec03880170cf6 0xc4200bc1870076)) (q (w 0x5c038c375143a 0x13e200bc03b0626 0xec189803718fe 0x9645fd82e2837f) (w 0x7a401b8417030e 0x2b406e8cbe85c7 0x105c0c382e317f6 0x2b601d8313006e)))))) (q (q (q (q (q (w 0x2b2171c2790741 0xc4c0e941bf837e 0x6fc03841d38076 0x5e00b803b0626) (w 0x31fc72d80dd1b85 0xdc20b8085197e 0x32fa042c03b0626 0x1e1c4cf808f05c6)) (q (w 0x21601d8037010a 0xaac01c80690ca5 0x94417380ab0152 0xec189836f026a) (w 0xd1c1a182e68073 0x132454740398072 0x9645fe81ed10c2 0xe470b81e910fe))) (q (q (w 0x198c32689130dae 0x19ac05187a70f0e 0xdc1a881870792 0x1fac43b803b0bbe) (w 0x1c400b808502d6 0x1c200bc03b0626 0x32ba01cc03b0626 0xec18985d9198a)) (q (w 0x31c26487ba80d3 0x7140f687c1151e 0x1dbc041803b05ce 0x5c0c28069006e) (w 0x1eea034c039030e 0x94469680f700ca 0xd1c63f836f197e 0xdc0c2878d00d2)))) (q (q (q (w 0x6a400b803b0626 0xe4728803902d6 0x6946414039802e 0xb2a034c03b0626) (w 0x105c0d18b95061a 0xec18982e9006e 0x1eec1c982c280e3 0x10e40b580651af2)) (q (w 0x1f143b781d3015a 0xdc19380690ed2 0xba40768c6d002e 0x5e01d83130072) (w 0xc4c33d8ad704b1 0x19c17340398076 0xec18981e90596 0x2fec1f540398072))) (q (q (w 0x94400b8417030e 0x2a5a01bc037197e 0x6a40e68037016e 0x7a401c803b0626) (w 0x1a43b4828e806f 0x7a401d803718da 0x72403882e6806f 0xc4c0f4803718fe)) (q (w 0xb9a01bc0390076 0x19ec65483471c2e 0x186401d8039006e 0x171c4b540378076) (w 0x67201cc7cd133a 0x59201dc10d0216 0x205a032c4d90de2 0x2eb2033c79f01ea))))) (q (q (q (q (w 0x25a2034cba503e2 0x28ec68f40718266 0xbec4384085950a 0x2ae02c81388153) (w 0x2b600280090141 0x299a05bc1270f65 0x22ac41540c781ea 0x37646b875b1262)) (q (w 0x20ac41384f70ef1 0x23c4294135816a 0x14405581528273 0x6fe13b87508157) (w 0x342a0e2c3930939 0xa5c49741d38892 0x7a6289851d0b92 0x1ba426e88cd0229))) (q (q (w 0x118c32f8661127e 0x206c07d87a283db 0x122444c873084b3 0xf401b815e8587) (w 0x4e0218012807b 0xca402482110409 0xcd45ee42e38656 0x1ffa173c25303f6)) (q (w 0x290a186cd9f08aa 0x27d2188cc3f08ae 0xc4e277835b1442 0x32644fb844b0621) (w 0x1d1430e431195be 0x28344e3890c864f 0xe861d58ac70906 0x57c2648c351875)))) (q (q (q (w 0x32621e0c45b08c6 0x244427583c99686 0xfae348861c87af 0xfd61e985b30ad5) (w 0xd3a209ca990b1d 0xd9416282950ffe 0xd3e0f885fb0c3a 0x283464d822d0529)) (q (w 0x7c4003800b187e 0xd3c5ca8a710a12 0x1e2ae85571222 0x10843bd8d4110a1) (w 0x2e5fd82270db6 0x212c3bf8a85129d 0x14041378cbf0016 0x2fc0b5843504a2))) (q (q (w 0x2072005c5090a16 0x207c3d9877714c6 0xbb41448134844f 0x2d412883f50c0e) (w 0x7241c588f6845b 0x110428f81a1045a 0xa440d283850bba 0x2b452c8c3a845b)) (q (w 0x150c127802d0766 0x214c35e8832805b 0x16ac38888770fd6 0x1d844c286e90eba) (w 0x329c58e8b730ec6 0x247c2a283f5005a 0x87c0d08251045a 0xe040b584350a3e))))))) (q (q (q (q (q (q (w 0x11040d283850bba 0xb605f8291016a 0x1d8c14486d71b15 0xb4285422d807a) (w 0x89411485090c3a 0x150c5b98090805b 0xe241fa8bfb163a 0x9bc0058607197e)) (q (w 0x1774016803706d6 0x69412883850882 0x5ac28f861d0342 0x8a4284850b017e) (w 0x2d74638400b844a 0x4da016c1a107a6 0x2d439f8c9f16e6 0x2d431086b50d32))) (q (q (w 0x1fdc56381a904de 0x147c0d082510a76 0xb4160848502d6 0x2fc63c861d0016) (w 0x89411485090a16 0x20d468088368123 0x327c5b987971056 0x4de0af80b502d6)) (q (w 0x12ac53d84271739 0x1d8435a86e9026e 0x94413780b50c42 0xb41608485043e) (w 0x2fc63c861d0016 0x89411485090a16 0xc2407041378122 0x3860b5868319ba)))) (q (q (q (w 0x235c69980810b09 0x87e33189311226 0x38407684ad16e5 0xa442f28501043e) (w 0x9440488137197e 0xb41608485086a 0x142c05f861d0016 0x24611282290a12)) (q (w 0x20c440e89b71111 0x17746128ae881c3 0x142c0d081a50122 0x1874284800b005a) (w 0x8b2048c2250452 0x28345748b4305da 0x10d40d285dd070e 0x33ec41b4137816a))) (q (q (w 0x1d2c1448833105e 0x20da116c0b50c86 0x2d4419882f171e 0x211c6528888852b) (w 0x151c2a585490fe6 0xd3e2d585a90a46 0x350a1c5c8951119 0x21f444186370b02)) (q (w 0x148c0f3883f0fc6 0xe2c2d585a9069e 0x8b414a875b056a 0x11cc1608763130a) (w 0x2d414888f7026e 0x2c0168091006e 0x18742e5820f04a2 0x2fc0b584350a3e))))) (q (q (q (q (w 0x89411485090a16 0x34cc64f8d808017 0x1ad4343831f197a 0x5ac0d081a50c42) (w 0x2a92016ccbf016a 0x2aac0d48ce501da 0xb0465f802d0a76 0x9cc14084530892)) (q (w 0x94400589270b66 0x5ac28f861d034a 0x8a4284850b017e 0x139c630400b844a) (w 0x246005802d89d6 0x4de0a48a3d1809 0x2d400b8b7313a1 0x5ac2318493026e))) (q (q (w 0x13ac27784df0a1e 0x36b465f41378016 0x5ac3af80b504de 0x1be449f86670a1e) (w 0x4dc1f08af709ae 0x15841fa854509de 0x137c0488911079e 0x4de231800b0342)) (q (w 0x9bc65f86671bad 0x136405a86f9030e 0x143c0b581290292 0x13bc23181370f86) (w 0x68426f809107ea 0x382465f41378016 0x205c6da877f1b26 0x2d400b827f04de)))) (q (q (q (w 0x28f4425422984a2 0x1d8c45c852f0726 0x13ac24985450452 0x24442b083cf07ea) (w 0x24443485150342 0x4de005813710d6 0xa9a057c6f5015d 0x1b5c3ab8cf704e2)) (q (w 0x137c20b83e1015e 0x13bc3e3886f1116 0x28f442a40af8016 0x221c00584eb015e) (w 0x15841fa81371102 0x6840488911079e 0x2c7443140918016 0x24458e803c815f))) (q (q (w 0x2c2738911079e 0x4de0a788168123 0x53e05a82891055 0x24600580910551) (w 0x2444ff8037130d 0x179410f88e28453 0x32fc01b8bfb168a 0x9fc12889111a76)) (q (w 0xa041eb816b04de 0x179210fc00b0122 0x32fc65e8c9f156e 0x684128818904e2) (w 0x2d8c11484ef09be 0x1ad45a1850f02d6 0x2d44888b450c42 0x6940058091043e)))))) (q (q (q (q (q (w 0x6261f0841e8017 0x1ea210fce4102c5 0xacc41a42298d8a 0x1ee419b8826845b) (w 0x1c623180708503 0xa4605a87e512ad 0x2ab214ac4bd1405 0x25844e042a78402)) (q (w 0x18ec32f8905176e 0xfdc1bf431f8cc2 0x1e7c17a882a86ff 0x1ea42a887a28717) (w 0x5dc10943b38f3e 0x210c05a8d310f0e 0xf5e41987eb10ee 0x105641384fb0f2d))) (q (q (w 0xf843b187250aed 0x10de05a882b1062 0x21fa21ec1710f89 0x222c4368885122e) (w 0x31c4287444f90c2 0x19a419f445398ae 0x93c12886a900f2 0x6a40ed82490ca2)) (q (w 0xad40fc81fd197e 0xcbc4998bb705ba 0x1984482863b18de 0x1efc3db8de30cbe) (w 0x1f0c54287bd0f5a 0x14ba239c7c7053e 0xdc3da449d9c92 0x136617d83050f66)))) (q (q (q (w 0x1eaa27ccc15104d 0xac4571451b82f6 0xd7c1b08215019a 0x196c35a81430282) (w 0x50607d8a32819b 0x34420a1c4d90f19 0x4cc0f641018202 0x15da0f6c0f71156)) (q (w 0x14c210ac3f90802 0xfa0f3c1e703b6 0x2072158c337135a 0x31ac3e343f9986e) (w 0x136605a86208803 0x22fa28ec4491a61 0x47c3bc45338e7e 0x330412645379412))) (q (q (w 0x1f5404b88e88abb 0xc44874097806e 0x1f5404b80330063 0x2fb465f4033806e) (w 0x3b408f8980812f 0x2044878037016a 0x258c28e813e823f 0x47c0d481cd0386)) (q (w 0x1de405a822f0402 0x1f5404b80371062 0x84a019c033006e 0x12fa04bc25d0102) (w 0xf5447d411f860a 0x216a09fc5690ada 0x148443388791392 0xe5c28541c38a4e))))) (q (q (q (q (w 0x14766cf81cd9b2a 0x1e1a01cc0390ebd 0x5d43d545698102 0x166604b86208b2b) (w 0x2be45178d590e71 0x1e9c42188770fd6 0x24c435a825f0b37 0x2d452586210512)) (q (w 0x167665f8011006e 0x1ad46af859b0eb5 0x147c1d7459b8c42 0x17060c1830c875f) (w 0x299c4988a851bf6 0x2fb22e3c0b51496 0x3b42e345d18006 0x174465f80370b8f))) (q (q (w 0x2cec1768e308bb7 0x9442c383630b6a 0x2bfc26789fb13da 0x105c5418449001e) (w 0xcc1d78037016a 0x178e2e88003000a 0x27ec4f68409116d 0xf622f2c005099e)) (q (w 0x179428484df09de 0xbb419b8a7d07b6 0x178c2ce859b132e 0x188449886f70d6a) (w 0xdc05a80111496 0x14019803d075e 0x176c2e88cbf0006 0x5ac28e89d2875f)))) (q (q (q (w 0x1ff21d7c037075e 0x13621d7c3af0992 0xdc4e944d9806e 0x166e0d189f08a3b) (w 0x167629d81f51999 0x2d022edcdb10c41 0x143c285891109ce 0x321459f811a8bc7)) (q (w 0x1f1a2f1c5e30992 0x50c3c680fb0e26 0x12cc3dd80370f66 0x124c05a86190f92) (w 0x3d423945e58f7a 0x178c0b585f58f1a 0xdc3d985e50f76 0x275c23945e3816a))) (q (q (w 0x11ce0b580370f66 0x1ea41f08129060d 0x33bc5f045e58f3e 0xbc403460d99e6) (w 0xbe5e681cf16e2 0x22aa0e7c9651511 0x14018461781ea 0x1628f8bdf1836)) (q (w 0x2eaa018c6d117fd 0x3562110c2211a0e 0x18a60b3816300fa 0x20da188c1830621) (w 0xefc47a45958b2a 0x313c26e85ab08ea 0x1b6437b89851856 0xefe1f088d70ec6)))))))) (q (q (q (q (q (q (q (w 0xefa31cc3491c9d 0x313c3b189851cce 0x321a1dfc8d70dee 0x30fc18984e900de) (w 0x1be277850d15be 0x9ac2078ae1077d 0x2114037878908b2 0x4ec20b886f10f2)) (q (w 0x288441a80b51116 0xefe277850d086a 0x9ac3c4830d1cf1 0xefc198836106be) (w 0x1ad441a80351116 0x6221dfc0b50c42 0x1e2467b81898106 0x235c36c83bf0306))) (q (q (w 0x222c20b886f016a 0xb242fe89ba877f 0x61431c8d6f06e2 0x13bc1df85010692) (w 0x60c7368834877f 0x2be46ad440f830a 0x191607b8a3289d3 0x1e22323c0f51ce5)) (q (w 0x20845d18081030e 0x2972328c16b006e 0x195e07a876505f6 0x27ea32dc16f0c49) (w 0x223a335c50b1462 0x13a339c62317d2 0x954509888707ce 0x6ac6bd823b17ea)))) (q (q (q (w 0xa6448d89130362 0x3d432f8663053a 0x4cc3e386510102 0x61417d87891c6e) (w 0x1fbc0a287a9030e 0xdc4108879108a 0x5f4447803510de 0x8fc0d584f2809f)) (q (w 0x138c19c833b059a 0x344c04289c51226 0x2a9c047865f0cc6 0x1d212ac1290402) (w 0x9543e3429983ea 0xd401b88210fde 0x35ba166c86f0b22 0x2294271c4ef0dba))) (q (q (w 0x13ce1a481850c72 0x13cc02782cd10a9 0x227a027c80b110e 0x4a419686a51262) (w 0x208419883490f8e 0x21bc4438201006e 0x1e22166c7a91016 0xdbc0c382511a82)) (q (w 0x9846a044f386e2 0x34aa328c1870f12 0x21541068cf704a2 0x194433983731212) (w 0x13cc18c8317181a 0x188c4478887059a 0x202c01a804f1116 0xcc457a404f90de))))) (q (q (q (q (w 0x208401a8228841b 0x13e437804f006e 0x1a72114c1870ce5 0xb363b189810e4a) (w 0x1d6c02783351069 0x2d441a880b04a6 0xc0414444f3809e 0x1044286465184ae)) (q (w 0xbf419e80b88823 0x1f1c091862b145e 0x3bc07988630622 0x300420e821302ca) (w 0x25c3c48667011e 0x18843f7884510f2 0x20d43d48035016a 0xba219ec80b009e))) (q (q (w 0xebc2dd8b5b0b8e 0xc144108251111e 0x32ec51a875b05da 0x215422586b506be) (w 0x21e404b8789067a 0x2d431087ef108a 0x13c41a87a9006a 0x17043e3441d9016)) (q (w 0x18ac0778a670242 0x13cc043808b0c92 0xbf41a9888f0426 0x25c3c48651060a) (w 0x18843f7884510f2 0x20d43d48035016a 0x48620e880b009e 0xb364c082330599)))) (q (q (q (w 0x3dc431831112d9 0x94445a857f059a 0x4843a982891116 0xcf442a844b083a) (w 0x221c31080970f12 0x21143f787a9006a 0x20d405a880b10f2 0x34c26e404f809e)) (q (w 0x235c37b812d14ce 0xb3619182d88243 0xd433386990d16 0x299a19ec821020e) (w 0x188434c80f5059a 0x10761b08834859b 0x1072279c5e91041 0x303220ec25104f6))) (q (q (w 0x171e1b3804f18fe 0x143a33dc07902c9 0x31c3d441e383c6 0x13a063c0371042) (w 0x2d2473c441d883a 0x17a42d788210d07 0x20d413b8273181a 0x387a348c04f04f6)) (q (w 0xc1444785d90ac2 0x1a4434185618f52 0x25b414485e91042 0x9cc13b8835181a) (w 0xcc4027825104f6 0x3b41698e248d07 0x24c40b182ed052e 0x1d5c431469191ae)))))) (q (q (q (q (q (w 0xff4121888118fa 0x223c2ab8da10bf2 0x172c43786910be2 0x13c421a88870c3a) (w 0x16dc59285b90a8a 0x1d843a688d70db2 0x1a5e224842e87fb 0x21bc48a88550cf6)) (q (w 0x24c41ed88870afe 0x15fc443857b11ae 0xcc4341896d07fa 0x1d8c3928a75155a) (w 0x75429481a687fb 0x162465685791a52 0x69e443804f0afe 0x69c4bc85590c39))) (q (q (w 0x11ec2e587410cda 0x1d3403a85450be2 0xdc3b187250ec2 0x307c1768619111e) (w 0xff441a804f1272 0x29d419882af0d06 0x68472141a7955a 0xff60d4893a83ab)) (q (w 0x1ea417680f51236 0x9ec60683431272 0x11ee01b8821009e 0x75423d898718fd) (w 0xdc30c827b00ea 0x69e02781a7016a 0x2d453a86910511 0x19b6128847b906a)))) (q (q (q (w 0x30341a1818509c5 0x138e027827504de 0xe245498e1910c5 0x2154311842b111e) (w 0x12cc2048a630d8a 0x21bc209858f0b62 0x20841a88c0b0c3a 0x222c4438343006e)) (q (w 0x9bc60687a9034e 0x138c3e3804f04ea 0xb3455644098cda 0x1764447862305f6) (w 0x69c44580371042 0x9d41378c0d0f52 0x1b12271c66d009e 0x19ee447858f8c46))) (q (q (w 0x20841b58503172a 0x9bc60687a9006e 0x19ea341c04f04ea 0x21bc3418371062e) (w 0x20843d484e30812 0x9bc6068343006e 0x222c336804f04ea 0x335c2d54409834e)) (q (w 0x1434207847a89c7 0x19b627781a71116 0x265c3c4826b09c5 0x19b4271c4350896) (w 0x2ab4321896d0e66 0x31c0d3888b106a 0x18c41f3886e818f 0x9345098bf500f2))))) (q (q (q (q (w 0x6a40db81af110e 0xa741b782ed05b6 0xcbc198833b0672 0x198c482863b065a) (w 0x3d4635865f0cc2 0x6143c487c70f52 0x5c33982291042 0x21143f780c7016a)) (q (w 0x69c445804f10f2 0x284a063c8810812 0xb6c44383e5035e 0xcec07a807f15a2) (w 0x1f1c3d4878919ee 0xdcc31c82ed030e 0x5c198882106de 0x1b5c46b832d016a))) (q (q (w 0x198c49889050c76 0x21e4422865f0cc2 0x1ea203fc8551116 0xdcc0c281af8802) (w 0xb343d441b7816a 0xcc40db836f05da 0xbd416642298812 0x6dc11488350f52)) (q (w 0xa8a0dbc3310812 0x299c23d80ef04ce 0x2d40d3888b10f2 0x1ea44108037106a) (w 0x208401b8835066a 0x31c03f82af036e 0x6de0d384091102 0x8a64108639035d)))) (q (q (q (w 0x6dc55680b5002e 0x69c440840900fe 0x24c4114407f818e 0x29d435280b5002e) (w 0x69c204807f065e 0x1644207806e802f 0xa24135878912da 0x106a03fc3310c4e)) (q (w 0x24ba0dbc46501fe 0x18c4c54229857e 0x2844606429d8866 0x223c2648db28547) (w 0x20d414482ed0566 0xd4027827b016a 0x662157c25110c6 0x142c22c83a10e36))) (q (q (w 0x1a159c9f71932 0x132421880910b62 0xeac5398e131cca 0x1c2b742cd8a3e) (w 0x1e0058b450826 0x1e00384c90f95 0x2e264867b0f51 0x298c3c443a1806a)) (q (w 0x142c28480bf07cb 0x20841d489110742 0x1a400388f70a72 0x1f1c094840903f2) (w 0x21bc1668855077e 0xabc445851f110e 0x2fe431804f006a 0x1d8c05a818707c9))))))) (q (q (q (q (q (q (w 0x142c4918c2b0dae 0x24443e3800b055f 0x21541c483a9077e 0x23dc53985391042) (w 0x218c437851f006a 0x2e02788871116 0x43a166c4c918ad 0x51c25784ab01be)) (q (w 0xefc3e382af0712 0x147c61e888710aa 0x2d14488888b10de 0x13c05f81d5059a) (w 0x2e4a087c8630016 0xeac0cc8d5100c6 0x2c0ea82cd021e 0x13c28f8c3d10c6))) (q (q (w 0x4a43e3400b817e 0x7e452781a70696 0x2092087c035009e 0x296430e810f1c66) (w 0x12ac2d6845b01be 0xd429c8543095e 0x269442a83e10a3e 0x1e24431886f110e)) (q (w 0x2fc2ac850908ae 0x185c3d4410f8016 0x1d8c05a80371042 0x30ac36d86d70cce) (w 0x215421a810f0712 0x221c01a89a50a12 0x2c05f855910de 0x27dc2838950821f)))) (q (q (q (w 0x2c2ac8b3f021e 0x2f52005c0bf10c6 0xbb403f40bf8352 0xd402788cb0736) (w 0x20845bf886e821f 0x18843578667021e 0x2d400580350c86 0xc8c53b410f86a2)) (q (w 0xd4405a8a670172 0x2c01a81070bd2 0x25cc21380048333 0x20840e48543049a) (w 0x13c087888b0332 0x43e28f800b0926 0xdd41b783430b8d 0x61449582a28333))) (q (q (w 0xbb448d81250f8e 0xd40d481c10332 0x20840058107009e 0x7060878835006e) (w 0x20d40c2892b0415 0x7046408249021e 0x244473042a3809e 0x2ccc2a1853b1836)) (q (w 0x66409281a7187a 0x147c0058493006a 0x7e4126810f106a 0x1f1c02781c10492) (w 0x254c44541998546 0x260425086230712 0x317444787a9097a 0x2084083851f006a))))) (q (q (q (q (w 0x1e420c86610dd2 0xdc02781c1049a 0x664005810f106a 0x1afc1c8862a821f) (w 0x19240cd845d08ca 0x38644378c0307ee 0x27ec37481fd0406 0x2e5433084090966)) (q (w 0x1f1c4478a51024a 0x1ea40c282fb05f2 0x1fbc083834306e2 0x2c01a8879108a) (w 0xaac44380371042 0x43c13a826f181a 0x1c320ccc2ed009e 0x2e5409285430966))) (q (q (w 0x9144c08623111e 0x303428f803500f2 0x9ec445827504de 0x20840058107009e) (w 0x1f1c087836b006e 0x246a0d3c7a9030a 0xd409284090d62 0x41c0cc810f009e)) (q (w 0x1f1c01b88210016 0x14f20d3c1a7030a 0x18841c48699017e 0x114c25e86231346) (w 0xdc43d48317111e 0x2c08381a70686 0x303401b88210a3e 0x9ec445827504de)))) (q (q (q (w 0x2fe0cc810f009e 0x150c5e18a8d1605 0x124c02781c905ca 0xa24176851f0016) (w 0x43c1288035106a 0xa2427980bf016a 0x2d40878251006a 0x1962005c0bf106a)) (q (w 0x2fe01a8351016a 0x3134447858f10dd 0x15ac60689110f52 0x9ec13a826f1116) (w 0x9442d880bf106a 0x43e0058035009e 0x21ba0ccc0351481 0x1f1c01a808302c2))) (q (q (w 0x223c55982c082c3 0x222c0fc86230492 0x21545068449018e 0x3d40cc812502c2) (w 0x61c3e387a90f12 0x2c01a804f030a 0x31e0878435110e 0x28444968c1f1819)) (q (w 0x21520d3c04f06ea 0x31c0d341418282 0x3ec4a240c7821e 0x2cfc431886f0f52) (w 0x142c259800b0892 0x223c66b8532821f 0x12cc05a800b099a 0x1e2413580be834f)))))) (q (q (q (q (q (w 0x222c0d38c3f0383 0xb3c488850b021e 0x2d446b86ed106a 0x704445410f818e) (w 0x6ba0d3c0c7106a 0x6be31086670306 0x3d401a8acb10a9 0x1e240d384490f52)) (q (w 0x31c05a810f035e 0x218c5458140818f 0x1ea4501888f0992 0x15fc0fc857b07b6) (w 0x9442dd85b91756 0x244428484b3017e 0x2d432187630e4a 0x2c440803506a2))) (q (q (w 0x13c0638887059e 0x5f40ea856c821f 0x20d413d85bb0016 0x43e063804f021e) (w 0x12320a0c0c71941 0xf6c49f838f0732 0x2a2c32f83c3002e 0xfdc4378de3150a)) (q (w 0x13244fd88631c7e 0x3d40cc8623111e 0x61c0c287a90f8e 0x220401a88790fde) (w 0x222c44382cf0016 0x14340a084b3021e 0x4a00bc0c71222 0x3d43b2816705ea)))) (q (q (q (w 0x199c20787c70f52 0x188405f86af0caa 0x5c05a88350c86 0x50425989110a1a) (w 0xd443c88450fde 0x4e087888b018e 0xbd400bc07f0171 0x2e203fc0350f52)) (q (w 0xd43d482f512da 0x131c19e8862817f 0x1ea428482f51976 0x188416780bf09de) (w 0x222c50a86430d5e 0x1fe009838300fe 0x22044378757015d 0xe0c44380af8016))) (q (q (w 0xf4421a88d70db2 0x4c22288550796 0x1ea42778400817f 0x2dcc0cc87c6818f) (w 0x142428684c7030a 0x1fc41a80bf059e 0x188433380c70026 0x218c0128a4880ff)) (q (w 0x226c1c483a300f2 0xf6c1f383df0856 0x24fc52684db10aa 0x49c32f8661043e) (w 0x61c3c480f5113e 0x220401a88790fde 0x260a012c3b90016 0x223c311888b04f6))))) (q (q (q (q (w 0x2d4027850f1736 0x218c51e8944817f 0x1ba425984c7079a 0x227c26f86610a12) (w 0x1f1c443800b004a 0xe043d480f5030a 0x9605a80bf10de 0x221c0c280f502c1)) (q (w 0x1e242228855086a 0x4c01287a908aa 0x1b4a05fc07f016a 0x1f1c43780af0922) (w 0x2fc51084df09de 0x11141e883cb10aa 0xe0c03f8025086a 0x12fa009c8870026))) (q (q (w 0x15844b6402585f6 0x10741448c0d0662 0x16d4128827704e6 0x1abc41a80350b72) (w 0x2d402784490c86 0x1fe0098821006e 0x17444d289f717e5 0x161c2248611147a)) (q (w 0x12cc50187a8815f 0x208401b8835006a 0x2bc03f40bf8026 0x4c410804f0016) (w 0x223c08f87a880ff 0x2c44089fb015f 0x4c4108037106a 0x2bc41a40c78966)))) (q (q (q (w 0x12cc01b800b1102 0x208403f888b0a12 0x3dc18d40af8026 0x1c0c1db87a91316) (w 0x2bc54983af10c6 0xd428480c70702 0x20840278037016a 0x2c03f888b0026)) (q (w 0x28f45f882a8809f 0x136a057c3af0996 0x2a7c0948a0b0aea 0x20d44438a3d0712) (w 0x1d844f288d70dee 0x137c01b80b51102 0x2bc447886f0f8e 0x13bc03f888b018e))) (q (q (w 0x2084027891109d6 0xcaa027c00b0026 0x25b40948a0b019a 0x190441a803510f2) (w 0x208401b80b50c42 0x13a057c7c70026 0x222c321873309c6 0x20d405a800b00fe)) (q (w 0x13e0098821006e 0xd43ad83bf12d9 0xdc05a8887106a 0x13c42a80131042) (w 0x1334462407f8b22 0x1fc1358789187e 0x208401b88350016 0x5a03fc5910026))))))))) (q (q (q (q (q (q (q (q (w 0x1fc44787a9060a 0xdc05a8835006a 0x21ba03fc0131042 0x222c22b87890312) (w 0x221c46b86d900fe 0x4c4108037016a 0x1fe21a804f10aa 0x20d405a8035002d)) (q (w 0x5e0098821006e 0x4c41080370459 0x137c27780ae819b 0x2be03f850910de) (w 0x1ea42f5864510c5 0x31c0668381111e 0xdc05a807f002e 0x13c42a80131042))) (q (q (w 0x2bc259800b1102 0x10742fc89b28017 0x27ec2c385b90b6a 0x190c357807f006a) (w 0x4c4108037016a 0x5e005888b015e 0x190c03f80bf111d 0x4c4108037016a)) (q (w 0x2e005888b015e 0x2c5cd8503002d 0x59a005c07f015e 0x3064211401382e6) (w 0x51c1c48831104e 0x4a00bc0370ff2 0x2f343bc882901ee 0x199c36b80170132)))) (q (q (q (w 0x2d43cb86210ec6 0x1fe428f80790392 0x28947314013806e 0x398a00bc1470392) (w 0x2f3441489a30966 0x51c1c480b5002e 0xdc3fc81c90a3e 0x5cc729401781da)) (q (w 0x209c31086670f2e 0x9f42d98779085e 0x243c0768017199a 0x2e7c6e6800900c6) (w 0x2d438f8013049a 0x1fe428f88f70392 0xdc6a54013806e 0x260404c8e38802f))) (q (q (w 0x209c29b8aca806b 0x3b44b380b50136 0x1a4666827d0ef2 0x72400982490a3e) (w 0x3852027c0370ff2 0x42c4148797097a 0x1de460b804f033e 0x20dc666827d04e6)) (q (w 0x72412481470712 0x1e428f80b100d2 0xdc3fc801312ce 0x306c01a8796809f) (w 0x72401b80b50216 0x2b2201ac0ed00f2 0x209c3bc80318062 0xd43ea809b0126))))) (q (q (q (q (w 0xb3c02785df11f2 0x23dc2a28529016a 0x147c05881470712 0x924128896700f2) (w 0xdc3fc81c90026 0x20a407b86e6806b 0x1e5c0188827179a 0x6fc13888330ef2)) (q (w 0x2f0c49782bf182e 0x1a403c8251006a 0xe2400989670492 0x147c47b81470a8a) (w 0xdc3fc81c9016a 0x22e43a78a9e8027 0x1e6c50686230ec6 0xc626487ab0986))) (q (q (w 0xd3c12882311d09 0x7e410b81a90776 0x52c2988a9f0aee 0x1ccc45c8725093a) (w 0x1d8c2e785cd07b6 0x151c46080310c86 0x145458387a70c46 0x124c3d087a30016)) (q (w 0x13243d584c70966 0x1e943cd89f707ee 0x2d42ed87968063 0x9440b58037197e) (w 0x2cfc5ac82450216 0x384c5e687911c1a 0xfb4264851f0052 0x24347148079080e)))) (q (q (q (w 0x1e6c2618a0d0062 0x1b5c615402993ee 0x10e446187630712 0x1e4a018c5910c46) (w 0x61413d878d04aa 0x161c59f85b902d6 0x147c01887a7142a 0xdc51887950eda)) (q (w 0x1eac26189f70f1e 0x1e7c01487a50992 0x295a01ac4c71222 0xd842f7804f8662) (w 0x16d40b582510a8a 0x28542c38b3f0b72 0xfc4ca873e80d3 0x1e3409989d3066e))) (q (q (w 0x1db438b8adf197e 0x230c0188389144a 0x1d2c36c80690f4e 0x188432188d70d6a) (w 0x130c4fb84b30a3e 0xf8420b84c90f56 0x24443d280290f3e 0xd43cb80b5098e)) (q (w 0x1a6188876c806b 0x1ec2018c51f0061 0xe3436186370b06 0x79c2e68725153e) (w 0x23043b189e5056e 0x2c28a8761117e 0x1e3c3d386230a8e 0xfdc25987a10f32)))))) (q (q (q (q (q (w 0x1e8c01487a513ee 0xa626487ab006a 0x285426480350c79 0x1db2014c4c30052) (w 0xf3c6cd407f84ba 0x249c50a8911163a 0x394c3b640af8052 0x199c3af80b5030e)) (q (w 0x2c60b586f9127e 0x1e7c3d281330e45 0x1db4041844702d6 0x26943cd850908ae) (w 0x2be01480af09ce 0x2fe18881250f19 0xd84135876d0082 0x1e5c05a80af0f4e))) (q (q (w 0x16ac2778922818f 0xa419b83530f1a 0x1e5c05a80af0f4e 0x1db405f8d96819b) (w 0xd84063826b0f2a 0xbb43038545019a 0x1e5c05787a70052 0x2d432187330d5e)) (q (w 0x1e341358068817f 0x2bc3d3803f0512 0x2282034c797016a 0xc443b68629012e) (w 0x151c3c686490f46 0x31c0668337066a 0x1eac39f82ff0606 0x1e3c03482ed017e)))) (q (q (q (w 0x2bc3d387a10f32 0x190c39986af0f2e 0x1a605a86210cce 0x274c04bc4ef0a15) (w 0xa403480bf82d6 0x2c2472940698016 0x2ec4a740c78106 0x1e343b68c79024a)) (q (w 0x142c280816b030e 0x10d4057879b0052 0x2d0c22c40bb80d2 0x29ac48840cd8816) (w 0xa405d80cd021f 0x1e7a05dc0af00d2 0x24fc255845b136a 0x39bc4a7865f0712))) (q (q (w 0x1db421c8083024a 0x137c0b581870f1a 0x2ec284850f15b6 0x2bc3d380290f36) (w 0x2d8c48840bb80d2 0x33601485090176 0x47e05780bb132e 0x1984176863b176d)) (q (w 0x3b46f18a5b0016 0x47c5c28e1b158e 0x123c285850102d6 0x2bc01480bb019a) (w 0x2ee03480370f2a 0x3b40b58a6f0f3d 0x11042258e1b0566 0x1e9c3118029088a))))) (q (q (q (q (w 0x33605d87ab015e 0xe0c63c81871a45 0x47e03480af0052 0xf4c4768d6b0a81) (w 0x5ac06341418796 0x1db40a08459142e 0x1a6436c811f187e 0xa7c31088d70cce)) (q (w 0x1eac31180290016 0x1a401b87950176 0x1e9c066879b086a 0xa448540cd815e) (w 0x3345a189dc823f 0x47e08f80290a16 0x1e40fc89bf0055 0x4947378cbf0b1a))) (q (q (w 0x61c3c6876d04c2 0x94408f816b030a 0x188439986670b56 0x1e8c2a3800b0c86) (w 0x1e9c3118435019a 0x1e5405d87ab015e 0x251a066c069006e 0x199c737891100f2)) (q (w 0x2ec3d586230c42 0x6143c6816b0a12 0xa406680690a1e 0x1e6a08fc0af0f4e) (w 0x1db4092811f1626 0x5ac0c281870f1a 0x1eac31180cd0a1e 0x2bc3d380690176)))) (q (q (q (w 0x13dc3b640298052 0x5ac0c28183016a 0x2d401b8b728177 0x179449f80b10ebe) (w 0x2b0c3cf80bb0f1a 0x1e6c01487a50f3a 0x33603a87a68163 0x26ac18182ff01b1)) (q (w 0xcac10884dd060e 0x1ad432086f706be 0x235c19b8a0b0eb6 0x33405a87970c42) (w 0x5ac05d878d0252 0xa43ce87ab0f42 0x143205dc79f07c2 0x1e943d380bb1b36))) (q (q (w 0x2c63cd80b107aa 0x27ec05a8ab10765 0xa43ce80b10c32 0x2c625987a70f36) (w 0x2ee3bb80831025 0x118c3cf84bd10e1 0x71a066c4a10946 0x1ecc3bb881d0402)) (q (w 0x4cc43540d9997e 0x5145e5411f82d2 0x1e1422581871736 0x506047808110a2) (w 0x177c0b0cda30015 0x5a432f899d0366 0x6ac3248d59046e 0x35ec0d8818d03f6))))))) (q (q (q (q (q (q (w 0x312c100884110ea 0x5f605a8037197e 0x62644286190169 0x1f0c0ccc1330cad) (w 0x2d401b881d030a 0x111c6428b3e833f 0x57c07d8712834f 0x67c22384b3034e)) (q (w 0xdc40e829f05f6 0x1e94005886b016a 0x22141178189135e 0x5f6178817c8313) (w 0x20740cfc29f0015 0xb620d7c0b5006e 0x18ec0d782dd02fa 0x50407a811f0cc2))) (q (q (w 0x2f2c01b881d045e 0x1e9405a81890b22 0xf546cd411f8402 0x207c31188228283) (w 0x373a0bec0b5006e 0x286c0c4c8d3114e 0xdc0d38b72835f 0x161c30e41bf816a)) (q (w 0x3d401441c189d6 0x2a144838d1e838f 0x87e01b896e842f 0x18ec4698a7f17ad) (w 0xca435186a11226 0x8b60d980b5053e 0x4940b78a3b1cdd 0xf6c34b42558102)))) (q (q (q (w 0x28f43088b2284e3 0x346a13bc4eb1222 0x182446d82510ab2 0x29ac0b58bfb01ea) (w 0xdc4098911088e 0x1d2151c0b50f36 0x244413b82a307aa 0x9de49e811f016a)) (q (w 0x1872151c0750169 0x322c71189d7078e 0x2cdc0af848b0b5a 0x204c0d384470a1a) (w 0x2e8a0d3c0b5006e 0x1e6c5fd82fb033e 0x204c0d3816b030e 0x186408f803710ae))) (q (q (w 0x69e1518277016a 0x1c2c2ad851f005d 0xaa64d280b5006e 0x33437786671bf5) (w 0x186451e800b0712 0x2dcc2688385016a 0x5ac1ea82a902be 0x5142248da9134a)) (q (w 0xdc13b82a3034e 0x69e05a8619045e 0x9de30c80371295 0xdba151c31f02c5) (w 0x12da154c0b50c26 0x4da157c0b5006e 0x2d401b815f14c2 0x2c4159c9f7026f))))) (q (q (q (q (w 0x14245fd84b30bc6 0xbb40b58185030e 0x184415483730b5a 0x105c05a859100ea) (w 0x38842c3800b034e 0x61c59040b1816a 0x14144f042a9816a 0x16cc1b78373055e)) (q (w 0x2c405a861900ea 0x5ac0df8168857f 0x1a144988d1f150a 0x105c08f8bfb0476) (w 0x94415484ef034e 0x6fe05882bf0b72 0x8ec34289311a3d 0x14340b5818517f6))) (q (q (w 0xafc2dc8251037e 0x2d408f80b10552 0x3452058c1a7082e 0x23c0928d7301ea) (w 0x1b2c05a80370fa2 0xcc41a483470686 0x69c05a811f0162 0x5ac04780848163)) (q (w 0x47c03a81f506ea 0xcc40588287034e 0xdba042c0b50692 0x2c405a82870532) (w 0xa7c10b4085810a 0x98406c40b1823e 0x2d401b881f0eee 0x335206cc085045e)))) (q (q (q (w 0xa7c16c816705da 0x1ecc3c6800b01ea 0x359a0d3c0b5006e 0x8fc11d8cdf04c2) (w 0x21408f80b5006e 0xbb42e581ae837f 0xde42c986950c7e 0x148c4e2857d0af2)) (q (w 0x234c28a81890cfe 0x359429d41898bbe 0x26746e9832e835f 0x18720fac905138a) (w 0x17fc2fc83710a06 0x157c715828f0122 0x85e05a8037035e 0x47c11fc1891179))) (q (q (w 0x147c10b800b04a2 0x24210bc22f010a 0x38ac14783eb1732 0x7be05a836b03de) (w 0x5ac0c28e6f034d 0x18ec49881ef06e2 0x85c11d86810d0a 0x8bc0428251023e)) (q (w 0x1c60d41a7816a 0x6bc6188cf317d2 0xdc418b818903a2 0x69c0c3827f050a) (w 0xdc128800b0a3e 0x21408f822f016a 0x57c0178bfa800f 0x147c0928b6f0162)))))) (q (q (q (q (q (w 0x2d401b822f053e 0x2d418c82ed0bea 0xa44988c6a805f 0x2dbc197815f0d4a) (w 0x2c605a8037024a 0x1f043b782610311 0xa7c01780b10f8a 0xbb40b58085023e)) (q (w 0xdcc0c2818706de 0x1e00580b5000e 0x191a017c1ef06e1 0x29ac3c2826102f2) (w 0x13bc48889fb0f86 0x214442811f09d6 0x2c600380b50f4a 0x62613081731ce5))) (q (q (w 0x6243c281870cd5 0x22143d280b101ea 0x21408f80b5000e 0x2e6c4d4866a800f) (w 0x5bc06c40b1830e 0x2d401b87770276 0x614017837281b3 0x2c411780d90f66)) (q (w 0x1c05a8037010a 0x1ecc05880d8800f 0x2d40038349006e 0x150c0aa8de4805f) (w 0x244c36b81bf0476 0xca44d386a30352 0x47c005851f053e 0x168405140d9810a)))) (q (q (q (w 0x2145fd80d90476 0xa7c19486a31226 0x2dca051c11f0016 0xdc5388dfb09fe) (w 0x373c3c140d9845e 0x15a4040823f0b3e 0x5ac1b380d9037e 0x22e449880a317d2)) (q (w 0xca435186a51226 0xcc4042811f053e 0x1c28f800b005e 0x9543c2402f816a) (w 0xcc408f802f0f86 0x1e05a80070692 0x1e00380b10169 0x5a4083802902bd))) (q (q (w 0x1c0be80b5006e 0x2c5c5a9402f810a 0x61c0178079011e 0x24c4635865b0b0a) (w 0x2d42b2832f0d4a 0x5f4005829f023e 0xbe04280070236 0x1c05a81a3074a)) (q (w 0xdcc12888d28147 0x8b40fa83310cfe 0x3074610829f0a2a 0x8bc05a80370fee) (w 0x147c5e5817d023e 0x21400384530016 0xd0c44940078146 0xba042c0b5068e))))) (q (q (q (q (w 0x1e05a8007030a 0x14842e28b6718d5 0x2f62017c29f0a4e 0x2d401b85030c36) (w 0x39423380da8147 0x36609280ef0542 0x36e19c829b0655 0x1042072c6230f4d)) (q (w 0x1eaa08fc28b08ae 0x41c0af40e581ca 0x1b6047806c82ab 0x32fc1b78c1f055d) (w 0x30720b7c0b5000e 0x5f4072811b1a5e 0x280407a80ae8313 0x2ec15940af9236))) (q (q (w 0xdc54280af0f2a 0x28f42f184b3016a 0x1d42d68ca70a12 0x2c0d481890382) (w 0x5bc164861d195a 0x5ac1b782ed006e 0x32fc1b98185030e 0x1bf2057c0b5000e)) (q (w 0x2bc05a83730a0a 0x18ec0cf82d8815f 0x46c60e889f0cc2 0x3d41b782ed030a) (w 0x5f405a837301ca 0x145408e40af815e 0x18dc610811b0e8e 0xdc443d8ccd030a)))) (q (q (q (w 0xbb40ed82fb0352 0x2edc16e818d03fa 0x1984482863b065e 0x3d40998ad90cbe) (w 0x2c28f8c1d053e 0x224c15580e51796 0x9bc13c817d0b0a 0x32fc057827b04ea)) (q (w 0x1dea057c0b5000e 0x29426484ab11ce 0x4f40af845b0846 0x137400d80150046) (w 0x15d41be86ff060e 0x18dc3a3811d0a2a 0x2d401b802f01b2 0x1b5c326893f0bbe))) (q (q (w 0x270419d80db0cc6 0x24141978203031a 0x2edc0ed81270cbe 0x378c330863b05ba) (w 0xc2a00ac29f0276 0x6340ed80150f42 0x36c5db82dd0676 0x241431d89c1065e)) (q (w 0xd446f1865f0cc2 0x294c09385df016a 0x280200ac29f0276 0x2e2c0af402f838e) (w 0x52052c4b30992 0xbc005827904a2 0x2d40038cbf015e 0x1b2c2778500802b)))))))) (q (q (q (q (w 0x32fc0578cf91ae2 0x30b206cc0b5000e 0x11ca072cd1515b2 0x39418b8371030a) (w 0x2940af86ef0cce 0xbc00a80d90992 0x9e41378cf9006e 0x1c65f80af0016)) (q (w 0x7b44094015816a 0x13240c2815f044e 0x35c41b88c890966 0x1f440b983170bb2) (w 0x33e401b87950eee 0x1864005827904de 0x2d40038cbf015e 0x35c470280a481b3))) (q (q (w 0x1e143d28d1702e6 0xdc06c802f002a 0x32fc13c826f19f2 0x2bc05a800b000e) (w 0xbc18f88aa802b 0xdcc099800b02d6 0x1802052c0b5002a 0x14145f58bef16f6)) (q (w 0x2efc30e84eb0a06 0x2bc30c8cf9040e 0x3660038cbf016a 0x10d40cd82690b4d) (w 0x180428484e10a8a 0x15fc25984bb01b6 0x57c09b8905130a 0x30d432f86630c3a)))) (q (q (w 0x67473780651222 0x72c03c83c1004e 0x9246a8824b0056 0x2c0b582ed01b2) (w 0x20443e781330a3e 0x1ddc3ca881f1032 0xc5c3e8820f0f66 0x89c4098cf906de)) (w 0x541b98185030e 0x2d401b80af0c32 0x1960038cbf014a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2096693378458565422175678352261156432077299289423905832985),(2,1040449175492681894),(3,1056815),(5,114),(6,98967590600851),(7,9187564034978701901902),(9,127005874454574),(10,103365972336731),(11,1116994424695775370),(18,4464621029226359218201),(19,136904701501641),(20,1761304),(21,8486322025807343861928),(22,136904835915997),(23,450583),(24,5030609570454519712588806033629201),(25,932345737978658880),(26,127008157392920),(27,1581239),(28,8486078798438089809970),(29,968374536809668746),(30,1753174),(31,1441222253865271325),(32,6789226048229694767130),(39,129757136986173),(41,544755279439118145865691332752),(50,134153036111963),(51,12214550551),(52,14429978648),(53,941366134459334672),(54,1288079526509010966),(55,1080967275400634513),(56,12765664871794137030735),(57,1085462629361762350),(58,16175136961),(59,435806883542358030672054009992),(63,648554083757973528),(66,1117024661668167809),(72,136903694622893),(75,14496825501),(78,13651626560119993008178),(81,1121517815935017089),(82,103362750799927),(83,1035933475196633138),(84,1116942189436788761),(85,66497856761722834556936331),(86,113259563843727),(87,16644538497),(88,16711688337),(90,1572993),(91,819740900195745819),(92,576496490458316832),(93,927841588460568591),(94,70374851346446),(95,14497087521),(96,2028466291749516073564784185065478),(97,70370489188366),(98,576519579531337754),(99,827030392408698227366784401425),(101,131948912058401),(102,12618689902352678830102),(107,13651108582381641228307),(109,1414193508469940250),(110,7084126218045341564950),(112,792356585627828932756778647584),(113,105558955261975),(115,1085488470704095408),(116,8855405529915917942896),(120,13208765039629923311714),(124,1117010369292394656),(128,1396163716931960851),(135,121510531965073),(137,14362787991),(138,12618090910408166268998),(139,136905641099471),(140,3408064),(141,1117024659453255708),(143,132504104468625),(144,576510785048805395),(154,927847086018789408),(156,1080977167783157775),(159,9150634525730845032608),(160,1085489020795486409),(161,85770027606044),(162,16174932128),(163,1040455772025577647),(164,4722884447410435317786),(165,576519582752784426),(167,864740610236874784),(170,117659958435863),(175,14362787926),(176,61479228956678916948735770943967002658),(177,157232310468630),(178,157232310468622),(179,157232310435854),(180,157231907782670),(190,136355549028406),(192,4888632711090444262899068058214543),(201,91819019944070),(202,94018043199622),(203,9187564034428946186432),(204,4464521923643727650841),(205,14905419600110310195234),(218,2089335797133173826439968242941962),(219,856757880895007686586643202067),(220,10846928735012546469894),(221,10847144907794660253702),(222,411078048925822023393198867443441444667426),(225,24832032869),(226,12618036865563303231567),(230,1121511220073201821),(231,8486475169637500330190),(233,132505044082827),(234,128104917229737),(238,58278478815287),(241,995409880751014030),(243,1612345298024603689),(244,111834013960417611940257874),(251,116010759012502),(258,262473513392659557448776220682),(260,11678351531),(261,11544125578),(262,106113609998393),(265,71947061667895796566125446952206467086),(266,1630361895557537869),(271,1288135607105216566),(272,616566985941785177053134708909),(275,72542264494361293573709878),(276,8523229028602338467990),(277,105563586428961),(282,3288653839),(289,136905372663886),(291,833262149740863630),(300,1035927976699158551),(310,2271877479334687806636249575604240),(312,132505043845195),(315,16174817453),(320,927847086824210493),(321,157236001480729),(324,576496490189815840),(326,103367400792108542871592982),(328,927847082193584154),(329,1035933475129811008),(330,1020135437826175645975857856537),(334,113812742430862),(337,58337164568263999306809366),(339,576519580202426394),(344,4722659247634568683546),(348,13959954589),(350,11806425149670160719904),(353,1085495068377948360),(357,9187559539074045223080),(360,59822521210098784730594229708680224808),(368,4464630027628312977433),(369,6368939089060312347606961734664232),(371,15975709130773584273453),(387,12765664862997775466522),(388,544997684231667760),(390,136899936362641),(392,14429692049),(393,1103494069630509201),(397,78623671582742),(399,86747548793258855199096854),(403,75264524664624667032158396),(427,101167352111273),(429,14496800913),(430,589390329183402365469957920360253899292686),(443,1540348726412509251),(447,14795212040019890470978),(453,105559156531255),(458,9187564034977695195214),(459,136903761993935),(461,96722588789153246367678496),(462,12027736546106405347334),(463,12027736550504451858438),(467,277331515976455221854708318214),(471,136903090692231),(472,75264635318065312367788238),(474,8486470661086043586694),(484,118211191840928),(491,130875075275209289555632142),(492,1558331239151779868),(500,262471398731836522570574807046),(503,576522881690370096),(504,130305953980587),(506,1049465171041722536),(508,1035927977571672118),(510,96768768704551),(511,1504253408134668358),(514,932357836432261262),(520,132505111232672),(522,86445797025743315833053216),(527,1504246261309063182),(528,1504246261309030414),(529,1504245711217672206),(530,16107044891),(539,864750508660351040),(541,1441187618913386528),(542,1080949679992610849),(543,576490992228941846),(547,16175005856),(551,13651671604913836523570),(560,8560329705974331482318),(564,12470404365078758055954),(566,8486475167988299972808),(567,121510397894802),(574,126458401448087),(576,1044962122311065646),(591,1540279456911474710),(593,1540278906820018198),(607,544997684231733304),(608,1035933472109625382),(613,136903627759817),(619,1558296054712647754),(620,3539127),(621,1558296054712582170),(622,1558295504352788506),(628,3568293472953451970429802359976174214271148038),(632,14832697501),(634,96718234826095207838384153),(636,113262583201825),(637,10551929466763308433433),(638,3247018808627060539418),(640,120960776151197),(651,194620672491619),(652,194621209395299),(653,1116958682647896093),(654,12282200097),(655,227),(667,12886081569),(671,1121523315305357481),(680,38689869442725882091987023),(681,297137347494756763937762803746),(682,891425031574052344718489354278),(686,74962293209700666021634190),(689,13208337187768711700553),(691,1117025214175510701),(692,1080943082922696719),(709,9187564032779745624237),(710,576523977913352218),(714,136352327729185),(716,316942875637810693649788567569),(717,1080969475833340048),(718,9150666051479267647654),(734,113255536771095),(736,16711393425),(737,11142342363015744405542),(744,113811735830663),(745,1639371844329496620),(746,1675405039931916340),(752,1116971876250738704),(755,12802585385937366868023),(757,9187514494833112236232),(761,100949475365900790123339790),(762,85765598216220),(774,9187564043223227007144),(779,1288079524898275353),(780,16712081601),(783,927808049665204302),(784,3539072),(786,1288055334098911249),(788,117578587792389118355488785),(789,14351864145614343323654),(790,8486466158039661658246),(791,14499438098204019736582),(793,14942159955973048975366),(794,15089733908562725388294),(795,15089887040847405711394),(797,3449143),(800,3547451),(801,3383424),(804,14315123789751604543522),(805,100617059221639),(807,14499591230488700059682),(808,4722659242686699274265),(809,14794739135668052885538),(814,3383583),(818,927820696665718806),(819,3547423),(820,247607957531424150313515614222),(823,3187015),(824,3186983),(826,118761216106634),(830,3383599),(835,3547439),(836,9150512907648506642489),(837,1288077325875019802),(838,1121528814205984984),(839,3383607),(841,16624574905800796888285198),(843,132505044336782),(844,3547447),(847,70372771119130),(851,66526493745207),(854,11437499296285676986415),(857,38688024556625685391785998),(858,3547457),(859,3285347),(860,2028448957264014187361744988487686),(861,136123914217833421882641177194563043934214),(862,247611886577276425851256455200),(863,14942313105852063088706),(864,1292583126337929242),(865,15052993570294320398402),(866,576510783773736985),(875,3481935),(876,3514703),(880,3187027),(882,13761568335255637671942),(885,136904701575337),(886,3514711),(891,3514715),(896,492747478663925329136374149912835142254626),(897,64685206127272410331078795),(898,391846155748876313),(901,1085493968597868751),(908,576509136654090295),(911,127008761110697),(914,3481963),(916,123324084731801904668377138),(917,963148483613934191257938182154),(922,927808048926761015),(923,122408203798455938494070850),(924,1288077326546059289),(925,3449203),(927,136352328237113),(932,1932092074401251350),(934,3449209),(937,4722875425365424463904),(938,38688983926947801589170246),(941,576496490458251296),(943,3408000),(944,3440768),(945,3473536),(953,11806492703664302719005),(968,80273610948632),(983,1035891143395270746),(998,576524531696025650),(1000,819754099772031030),(1002,864771402066083904),(1008,80273610948698),(1012,100065692762251),(1021,116009685147786),(1022,972895730905047175),(1023,136902620717201),(1024,1288072927291588630),(1025,136351656190009),(1026,126450683011095),(1028,91282754745906969293742122),(1034,1414189110893363247),(1096,864786795631353905),(1099,196819561537571),(1100,14832836817),(1105,2744448),(1108,1035913683047817277),(1109,157236269940758),(1111,15435874331),(1112,3088695),(1113,576511335945879578),(1116,3481959),(1117,4722884455657577693222),(1119,576527279736946744),(1120,544999334170386520),(1122,1121528264047395029),(1123,1040449725315334286),(1124,977397681265098894),(1125,1040432681274704047),(1128,111230326070596805665177648),(1130,11806425149669892284448),(1131,3506304),(1132,85770497163278),(1134,1080969474155085885),(1135,6040510487),(1137,157236269940750),(1138,1360145914559586318),(1140,113812742217870),(1141,100065692762255),(1144,2629947),(1145,1121528814205984944),(1147,1044962122311065775),(1149,132505648357536),(1151,14362001441),(1152,864791189852258327),(1154,3416379),(1157,14497210528),(1158,1040449725382910154),(1159,100616455241874),(1160,1810632),(1161,3481903),(1162,4722852930459380867114),(1163,111829881547431942942285874),(1164,13651626560120932646962),(1166,15200626059232449781792),(1167,9187523502581048852648),(1168,2547999),(1170,4722830383871055749134),(1171,132505916866772),(1172,12766074746088867758106),(1173,869290946961080477),(1174,106114617548960),(1175,1040432131183337622),(1176,3514655),(1177,1414189112973738031),(1178,824241204979908742),(1179,14315123807345938333762),(1180,1085473625686343855),(1181,96768768704678),(1182,16175046865),(1183,3416411),(1184,190221619183690),(1185,136905372663992),(1188,2842816),(1190,132504104648877),(1194,70370891874318),(1196,132504104575136),(1197,1020120928945452853645913292880),(1198,7674777888649368436870),(1201,576487143736950822),(1203,1040432130981970062),(1207,10552406904956309332022),(1209,1085481871218172070),(1210,13208413754460270542886),(1211,972895731307700371),(1215,126454307012635),(1216,70370891841550),(1218,3481969),(1220,941366134862626954),(1221,113812742193290),(1222,6494024117452704669832),(1223,1035927975893524519),(1225,995409880751382726),(1227,1121528264047337679),(1228,13651113095330674720818),(1229,136905572950073),(1230,3416435),(1232,1360145914492403726),(1233,576509136654090262),(1234,132505916866767),(1237,136352327213111),(1239,136351119769643),(1242,190221686366290),(1244,12885426203),(1245,136355885293748),(1248,1414193508939915290),(1249,1121528813198770333),(1250,3416427),(1253,14430109856),(1254,576519580202450991),(1255,886434588447054839993682411584),(1257,12886179873),(1258,1080943079768596527),(1261,8486470663288824971398),(1266,3449191),(1267,203417369329699),(1268,8855486620552029077654),(1269,174242352316368503129206535781290741022738),(1270,121510599155912),(1271,1085485721589465289),(1273,9150670554527931424966),(1275,14564384972),(1276,1121528812863414441),(1277,16711885004),(1278,100616455241779),(1282,101716906614955),(1283,136903694680169),(1284,9664208929),(1286,14228791503),(1290,16174973137),(1291,14497194144),(1299,136905573990569),(1300,819750799357165583),(1301,1842008533760172038),(1302,1288077324331466777),(1304,120960037953681),(1305,4722830402015615115286),(1307,2028466290842674116885172300431366),(1308,4722884455657577725994),(1309,157783945461786),(1310,114363102494918),(1311,136903627784342),(1314,136904768463032),(1315,1121528813870252208),(1316,2028466291749516060052333485178886),(1317,3506368),(1320,157232310493206),(1321,10470162465),(1322,13060772240176380764199),(1330,1085494518957400233),(1331,70370891874326),(1333,118760746262673),(1334,136903762043084),(1335,70374851346454),(1336,16711852216),(1337,1044962122311327951),(1339,576491542320398358),(1340,4722911466257004249113),(1344,14942272563556993163270),(1346,1277979),(1352,9187577558973267239112),(1353,136903963369680),(1359,13208413754460270772294),(1360,118761216082077),(1361,116010826260627),(1363,1288079526509010976),(1364,1121523315976364201),(1366,70372771053594),(1367,1121530463808970968),(1368,136905372786893),(1370,190221686366282),(1372,9187514494833246453960),(1373,1396163716999209010),(1374,113260167282721),(1375,14564319433),(1378,544971292731113504),(1379,1040450275608510671),(1380,12322933991431280402446),(1381,576504185160384529),(1382,1288072926284955665),(1389,136903157883037),(1390,132505916383377),(1391,13758603409),(1394,11142315362309238030383),(1395,106115221545105),(1396,136904768585912),(1399,172636010537010),(1400,113813212414094),(1404,11806492703664101392409),(1407,9187564033879257505968),(1408,824257699667894444),(1413,2028466291749552967052931537059858),(1415,1292596872448065618),(1416,122105197422654854925770786),(1417,576504185160417297),(1418,576949579437753854169768378502),(1421,1288077323928805393),(1423,1085494518957547718),(1425,132506990485703),(1428,931043344366741608341088960596),(1429,8486479672687237652682),(1430,869298643206905995),(1431,118207567044679),(1432,1630361895557636173),(1433,127008761258150),(1435,132505916833952),(1436,16617195862012337906097615701350211602),(1439,132505916858528),(1441,14430118089),(1443,1666466566462398514),(1444,136904768413877),(1445,8486466157489234174016),(1446,96718788444595699669467183),(1447,576524531696156754),(1451,136903627743435),(1452,100067437764751),(1455,16616688715104353167133541411229655046),(1460,123616834470152191827386402),(1461,13208413748962376736809),(1462,1288077325875019790),(1465,14362787863),(1466,7464543302034975121872213387386988),(1467,1360182748199043086),(1471,1288079527045947424),(1472,113812742193227),(1476,1085463728873414798),(1477,12618090910408166268950),(1478,576496489652813853),(1483,119311374639250),(1485,16711811232),(1486,8486322025257252274310),(1487,96218408665226),(1488,932341341543014539),(1491,120960171901073),(1494,1040428282691272873),(1497,96218677100583),(1499,1396179110161997846),(1500,1117025214175502509),(1501,131957301805227),(1502,38688024574640084572438554),(1503,130304208887976),(1504,136903090479249),(1505,1040432681274695830),(1506,788210208669253766),(1510,1040455773166624934),(1511,7342742365850772844723108072390698),(1515,1396179110161997862),(1518,130873009199294453656182826),(1520,1121528813870399654),(1521,995414278797525149),(1522,49483862171671),(1524,16711803040),(1525,1040453023917793484),(1529,1035947225669755014),(1533,113259361722383),(1534,12322888959833724805134),(1537,1540279456911474743),(1539,131951865233435),(1540,927847080649941007),(1543,869293696008708231),(1545,810744701695393960),(1549,8523413693231168536710),(1551,12416573609),(1558,810742502202146832),(1559,923341288442667156),(1564,1121502421899878560),(1568,96768768532615),(1570,13577348635934797389872),(1573,100059182391339),(1575,12765628834750780792858),(1580,131957033476281),(1581,1630362445917470767),(1582,1121523315976298665),(1586,113813010899089),(1588,1099008064873668765),(1589,157233853997081),(1598,8597218685024632193230),(1599,106115221545133),(1600,96768768655499),(1601,101167352152230),(1602,14832836823),(1606,74962256293718159898493070),(1609,8486321995566612815926),(1610,100059182276625),(1611,990911229463224480),(1612,118211460300960),(1614,927841582420713487),(1616,14497218760),(1617,13208386729564038815782),(1622,130303940485286),(1628,224308023345251),(1631,1425454),(1632,74962293209700666021634215),(1635,69521130766659259036942470),(1636,1035945575932330155),(1638,9150666051479267508390),(1639,14462490573459618586630),(1640,6789226069126523469958),(1641,828762948898177171),(1644,810744151738220686),(1647,8486322008206566809616),(1648,13355924648408021327914),(1651,7600851288121161212048),(1652,127008425828509),(1654,117661100073106),(1656,74962256293718160435437736),(1657,98967590600871),(1660,1121502422705234089),(1665,136903225057464),(1666,2028374673607142817089751238328326),(1667,1121528813870096557),(1668,968375087236817043),(1669,114363102224523),(1670,132506722099376),(1671,4722776353871411855374),(1678,1819518574713471015),(1679,157240632016910),(1681,14497153184),(1682,75264524642109965081100456),(1684,792729753228730503),(1688,1080969473349263407),(1691,126450682830881),(1692,869298093920878737),(1698,10847144907794660253719),(1699,1121515068431245496),(1700,896302744545095595916033155121),(1702,869295894964731965),(1703,1914089222441812010),(1704,932341891634380939),(1705,8523413693231168536719),(1706,1288072928499548177),(1708,1751936541212762118),(1709,247607957051759260403119644678),(1710,132506990280849),(1711,508942496047685664),(1712,118761148645521),(1713,2028404388097315963414624241598479),(1716,1396207697397170198),(1718,9150404794861318774800),(1719,1098999267975372960),(1720,136903694753973),(1723,14351864157160289263626),(1726,828762946549137542),(1730,120960776306895),(1731,112443752355270242096021554),(1732,10884029392041627942946),(1734,136905372541104),(1736,136905372696736),(1737,9664413729),(1739,576523978249003034),(1740,1445718706331508762),(1741,132506722214096),(1744,1121531013564604623),(1745,503637843795665278203456558679590902759458),(1746,13872496542763753201720),(1747,14942159963120948363279),(1748,120960172171409),(1751,1693423836756484184),(1753,1121528813870317752),(1754,117659958722583),(1756,3948013095077217042449),(1758,4464621008333423632416),(1759,13208332681419566997542),(1760,9150512902143969075257),(1762,13651108582384393183287),(1763,27203930336646697224339496),(1765,1558304301049856011),(1767,108203104088588605979025455),(1771,1288108665379086368),(1772,103371643597287042329468950),(1773,124807523311784),(1777,157240632016918),(1783,98967590600794),(1784,7600761190282103619606),(1785,16643981339),(1786,136903694672053),(1787,10552465437452847923232),(1789,1288108661419540502),(1790,157232109133846),(1792,1288142746280001558),(1793,869298643206905946),(1798,8892371093253386789040),(1805,1040450275608486038),(1809,13825064987),(1812,8523373161384681005198),(1820,864770297587572761),(1829,1116971880478416921),(1833,1288072926284922897),(1835,172627352502301),(1841,1121515066753458342),(1844,1504246261309030447),(1847,157232310493198),(1848,100617193644201),(1850,14362534027),(1851,11142090152090762821673),(1854,1121528813870252205),(1855,114363102232747),(1860,972891881607495824),(1864,12766061192959392145434)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387281 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdbc03285fd022d 0x6140c382271026 0x2bc30c801506e6 0x5605280b5006e) (w 0x1e7c542831f18d5 0xdc40b87bd00ce 0x35a42a14065816a 0x13f433083890c76)) (q (w 0x57c2b58a851bc6 0x12cc26484cf030a 0x17646b883710c06 0x147c30c8cf9062e) (w 0x205c005829f00ce 0x540588d93006e 0x2d40038cbf015e 0x9bc0c28064814b))) (q (q (w 0x2c0528def125a 0x1c65f80af19f2 0x17ca00ac015016a 0x306c1fa40658106) (w 0x33cc6078be90992 0x183c285850d0c06 0x2141b283690c2a 0x32fc13d82751bb6)) (q (w 0x541a18347000e 0x304c65f4085816a 0x541a18347000e 0x2be04280a5816a) (w 0xc6400a81d51489 0x1c65f8085015e 0x34a40c940af816a 0x32fc66482491742)))) (q (q (q (w 0x2d400a8347000e 0x1d60ea807481b3 0x2140528007197e 0x49415140e5816a) (w 0x5ac072811b005e 0x2d405780150692 0xdd2057c00b010a 0x32fc05280af183e)) (q (w 0x21604280b5000e 0xd1c3e8827500e9 0x2d401b80150686 0x59203ac007197e) (w 0xfe405d845b161e 0x172c0058d031572 0x289c6a3853f1b0a 0x57c26480a314e2))) (q (q (w 0x4940b580b10632 0x9d403a817d1872 0xd1c3e88007197e 0xdc04287b30686) (w 0x28e05a80150692 0x6a4324872b0a69 0x92406483f901b6 0x19440980d90016)) (q (w 0x24144f286d71036 0x197c3308663175a 0x124c0fc820303fa 0x28c3ca87051636) (w 0x5f40588777024a 0x75c13a8075103e 0x206440e87d10f66 0xdc04287cf1022))))) (q (q (q (q (w 0xd1c1988007197e 0x2d400a83430692 0x188200ac31b000f 0x21634c8075800e) (w 0x1d6a051c4eb17d5 0x1c41988dd087a 0x1c0478954814b 0x2d60038b4c815f)) (q (w 0xfba064c00711ad 0x1c56540d9800e 0x3961c480cc81b7 0x1a4a08bc0071625) (w 0x46e0c6818f0316 0x20ca08ec12d036d 0x2c2c20f4127939e 0xa7c17782e2825b))) (q (q (w 0x8dc21f413783c2 0x4f6003858d053e 0x17da0b7c00706c5 0x1c2f8417d800e) (w 0x64e00385a88313 0x16920cec0070b45 0x1c1af419f800e 0x6be00385aa834f)) (q (w 0x1aca0dbc0071301 0x1c53b41bf800e 0x71e0038a788383 0x1d520e5c0070e31) (w 0x1c32141d1800e 0x7be003876083db 0x1d8a0fac0070ebd 0x1c5944217800e)))) (q (q (q (w 0x8de0038a66845b 0x2be211fc0070aa1 0x1c45d4255800e 0x9a60038b4e84c3) (w 0x1a7a137c0071719 0x1c687427f800e 0xa2e00389cc850b 0x28e2147c0070eb5)) (q (w 0x1c4b14299800e 0xaa60038dae8547 0x2ab2157c0071249 0x1c6cb42b3800e) (w 0xb0600388d8857f 0x37c2164c007117d 0x1c53742cd800e 0xbc600388b285c7))) (q (q (w 0x84a17cc0070cc9 0x1c0a44213800e 0xa2600382888293 0xfa185c00706b9) (w 0x1c2c6403f800e 0xc6e00389ea8633 0x1dca18fc0070d89 0x1c5194339800e)) (q (w 0x600380008677 0x24520a5c0070295 0x1c5ba433d800e 0x30e00380c2868f) (w 0x1021a7c0071345 0x1c3e64041800e 0x2e600380b886bb 0x2f2062c0070189)))))) (q (q (q (q (q (w 0x1c06e40bd800e 0x38600380e081bb 0x16621afc0070ca1 0x1c1534361800e) (w 0xd8e0038752854f 0x13a201cc0070071 0x1c1584365800e 0x48600381208563)) (q (w 0x228a1b3c0071779 0x22445bb4007800e 0x21ac10085c286d3 0x7e418c436b90da) (w 0x20bc5e7882a86fb 0x2160428bd6870b 0x7021c8c8030511 0xcf44094399853e))) (q (q (w 0xcf434b88128743 0xe8e2bf8817103a 0x353a002c1c90009 0x21441d2c2170a2a) (w 0x1ebc2bc43a9909e 0x15fc10b8725067a 0x15fc0fc83a903f2 0x2efc6fa8b728767)) (q (w 0x21ac146860b144e 0x2ce40e843b9807a 0x222425c84b501fe 0x118c14684b30772) (w 0xf41c9886b047e 0x32437687e710ea 0x20740a8851c83a3 0x4cc171831902d6)))) (q (q (q (w 0xed4309861101da 0x17c02a81d110d6 0x21f410580030012 0x7e42bf83a90766) (w 0x398c67840558446 0x243c2538bbf0b5e 0x23dc0a3871f049a 0x16c004851f0392)) (q (w 0x207202fc2230412 0x154099805f06fa 0x2074099837c80bf 0x82402a805f000a) (w 0x1d2002c86b0446 0x14105405f8d0e 0x2141d140058446 0xfc40fc893905da))) (q (q (w 0x184c111820900b6 0x20ac19e882682a3 0x7e42bf81a902a2 0x8bc02a8013000a) (w 0x14ea0a8c2230412 0x2f5a0e8ccad0b5e 0x21c440b869905ee 0x2121bec33d00ea)) (q (w 0x5441be88131b82 0x6a400281f90afe 0x82428f81d10392 0x1182042c0550446) (w 0x155c5238aaf14da 0x161c0e88241010a 0x88c10480550a3e 0x184454940858c16))))) (q (q (q (q (w 0x5460428bbb081a 0xe8e14f810705b9 0xe8c1d0c3a1102d 0x54401e80750d32) (w 0x7e42bf81a90392 0x88c104800500aa 0x5445498c1a82a3 0x184400180550a3e)) (q (w 0x5460428bbb081a 0xdf6425837d1055 0xcf4409868917ad 0x2f5c1d0433d86fa) (w 0x1a6419e836f05da 0x6a40e4824100ea 0x15fc0428151191a 0x1402a851f03f2))) (q (q (w 0x184c111820900b6 0xf2002c2230416 0x140054055895e 0x3b44978db4800b) (w 0x88c0e9820a80b7 0x103473f4085800a 0x88c00280851776 0x205415d835c810b)) (q (w 0x54603a86410536 0x333429d81f106dd 0x147c40a898f0662 0xa7c03a864110d6) (w 0x74e0d4800b102e 0x205c14f86a70381 0xf2104c00b10e2 0x5f425984950956)))) (q (q (q (w 0x173422d8dc70606 0xaac14b89990b92 0xdc4158c8305ca 0xe24435800b0a2a) (w 0x12cc0b5850e8417 0x82c176817d029e 0x6bc1dd81a9086a 0x160c2c08a9f1946)) (q (w 0x21a446885150a8e 0x147c1288e7119e2 0x22e44c2886d10d6 0x1d340fa899d042e) (w 0xdc005887103de 0x320400b8248829f 0x3204668401785be 0x21a42a38ca30352))) (q (q (w 0x53c62080171196 0x85c45c886d10d6 0x3b4104800b10e2 0x145406b81b4802f) (w 0x333406288690086 0xb9419981a3052e 0x147c1738bdd1906 0x7d44ce8867107a)) (q (w 0x97c11d836b0352 0x3b410480371056 0x5c65f820110da 0x2c03a868710d6) (w 0xeec2e68dc681af 0x6b46d28581153e 0xcd419985150612 0x167405a886911a2))))))) (q (q (q (q (q (q (w 0x97c0d480d705da 0x20ac00b8cbf06d6 0x147c0768209006e 0x1a1c35a886d10d6) (w 0x85c45c898500ea 0x2c43881ef0e9a 0x17244fe8208802f 0x12bc01e84950932)) (q (w 0x12fc54f84b30712 0x147c2ce88690a2a 0x85c45c886d10d6 0x2c43881f5133a) (w 0x328a06bc2ed002e 0x33c4434814f8a8e 0xdc415836b197e 0x6a40f58bd7102e))) (q (q (w 0x21ac28f82ed01ae 0x1d434c868710da 0x2c43882171172 0x20ac1b58cbe81af) (w 0x6b60d480370392 0x205c105c6a717ad 0x6a40a78869035a 0x1a64343886d10d6)) (q (w 0x21c410b88b900ea 0x1a6410542238016 0xba440b887100ea 0x2c06b80170446) (w 0x125c1c480548417 0x12fc54f85c90966 0xc2a02ac00b0a2a 0x33c19a825f16be)))) (q (q (q (w 0x74c06288151056 0x7540c48cbf0b9e 0x14ec0eb854503e2 0xb5402a8869199a) (w 0x82414f820b003e 0x35c11182e9102e 0x22e44ce874d002e 0x85c0fa81ef0c82)) (q (w 0x2c28f887100ea 0x21ac43387df107a 0xb3c033401790da 0x1d434c829f05b2) (w 0x34c37240558016 0x67a06bc5c91b0e 0x11a20c9c1930aa6 0x4263a081090dc2))) (q (q (w 0x361c06b847701a6 0x64c2b885c50b92 0xafc10181fd056a 0x85c4c2829f0632) (w 0x4220e9c1f5133a 0x17246c380d708ee 0x35e0c985710b8a 0xbbc6f78c7f1055)) (q (w 0x35a084c2ed0556 0x261414f820303fa 0x33c0fa899d042e 0xb430e40cf83a6) (w 0x31fc6f785d90c06 0xd1a016c51f18ba 0xe2c016857f0c16 0x20f406783290662))))) (q (q (q (q (w 0xa7c2ef886b0fbe 0x85c4c280750c82 0x317408482ed0a52 0x37ba067c00b0a3e) (w 0x35e63f836f0686 0x317406782510716 0x312067c2ed0a3e 0x33c65f89a102ba)) (q (w 0x1a1c14f886b05aa 0x356a067c00b00ea 0x20f411a819f0b06 0x85c4c288670fbe) (w 0x97c1b7882a82bb 0xad40ae88e504a2 0x6c406288150662 0x76c17686410d0e))) (q (q (w 0x57603a869905ba 0x20ac0fc83530651 0xbb412880d70492 0xd5400d866881af) (w 0xca4198802d1056 0x1d1c0dd8d870ae2 0x160c32486370ce2 0x42406b819f0afe)) (q (w 0x15142af815d197e 0xb740d481db0a76 0x14a402a82ed019e 0x219c3ef883d0a3e) (w 0x5c2ef886d10d6 0x1d43208699053e 0x7d44ce8217130a 0x7c40ea402d8016)))) (q (q (q (w 0x373c2b58cbf00ab 0x180c302854507aa 0x85c45c801710d6 0xb443489990b96) (w 0x2c0fa899d053e 0x14bc24d803c819f 0x35e076854513d2 0xe2424d84b10079)) (q (w 0x1b8a084c0ed08b6 0xf42348a6d06fe 0x424297854917ca 0x32fc60f80d70c02) (w 0x2f5c16c898f01a6 0x172c23b80cf05da 0x21a428a89990b92 0x1a6445c899d005a))) (q (q (w 0xa7c03a821703ea 0x219c41e800b059e 0xb600b886d10d6 0x5bc12a8b690e51) (w 0x1ef4186877e819f 0x34e0b5817b02fe 0x180c176879f019e 0x219c3ef89990b96)) (q (w 0x145401b882b0bbe 0x20aa067c86b0016 0x2e2069c79f01a6 0x85c392816f1a92) (w 0x42601b80d281af 0xfdc01e845f0d7d 0x83c0cd8ae90992 0xdac65f83571bde)))))) (q (q (q (q (q (w 0x320c2e581a904d2 0x35c17686070c06 0x2d24067829b0212 0x20f42a2854b0a92) (w 0x5c43688670fbe 0xb440b80371056 0x7b4357886b0a2a 0x7d44ce80750d0e)) (q (w 0x68c16540cf8016 0xd8c0ec8d0481af 0x34c107825502de 0xbb418a8def0f3e) (w 0x6a401180d71906 0x22e40678ca30a5e 0x7b428a82170d5e 0x219c3ef800b0a52))) (q (q (w 0x20ac00b886d10d6 0x33e0168817006e 0x32fc6568c690f79 0x2e41b18251066e) (w 0x14ec59985fb0512 0x37bc176882b10da 0x33c434871f061e 0x205c01b80d30a3e)) (q (w 0x32fa084c017005a 0x6b40e4867d123a 0x21b417680d30212 0x205c01b882b002e) (w 0x34e0678869005a 0xb440b805f0359 0xf202fc0cf10d2 0x398c25984a7069e)))) (q (q (q (w 0xba4641838901da 0x21a4069805f0a86 0x5c0168817019e 0x226430e402d8a3e) (w 0x33e37680c880bf 0x147c2a18389022a 0xb401e800b0966 0xf5402a856a81a7)) (q (w 0xe414f83f880ab 0x172c2ec8c8304d2 0xfe201cc00b08c6 0x118c06486ed1806) (w 0xf4259800b005a 0x160c1f381b48213 0xa6c6518c5b0532 0x207c40d8c4b0542))) (q (q (w 0x4246e285c9103a 0x85c39289e508c6 0xb406486ed06ee 0x7bc39d81c30966) (w 0x68c641800b007a 0xf5402a856b197e 0x34c01c86030a8a 0x1e8a01cc03d005a)) (q (w 0x371407d8bd70a5a 0x7bc39d863b05da 0x324376849f022a 0xf4259800b08c6) (w 0x2cc423f86b880ab 0x9a415089b51b96 0x206c1fc8917071e 0x1cec37b881d0f9e))))) (q (q (q (q (w 0x8410b872503de 0x1bb4231849f022a 0xddc02a800b0192 0x12cc01680c90dda) (w 0xf40f7873b0386 0x8fc00087a48043 0x17240c888050a2a 0x127c07682eb052e)) (q (w 0x113c04e800b08c6 0x8401b82eb052e 0x1ad41bb849f01da 0x1d449886ed0e76) (w 0x118c25980c903de 0x14ec176802d007a 0x2c28f803918b2 0x203c14f80a68003))) (q (q (w 0x20c46e7880e8043 0x13240004039905e 0x15614f80c48003 0x5ec3bb8a31101d) (w 0x1cfc05c80d382f2 0xd4426484eb0052 0x3ee4fb87b3066e 0x27dc3d98c8501a5)) (q (w 0xc464940d38052 0x204c40e802d12b6 0x143440f8435141a 0x130c26384b3166e) (w 0x1ddc26481ed1046 0x203c4fb8c851462 0x7e40a5403181f6 0xf6c5ce881d07f2)))) (q (q (q (w 0x231c578842f075a 0x39bc07680791452 0x141c4b788131bfa 0x34c6428a310062) (w 0x27dc01480c91262 0xc607d880f0f66 0x24c43d98dfd0f29 0xc60188b730192)) (q (w 0x2ec1cb84050859 0xd3c0db838900f2 0x133c3ff89fb0966 0x5cc264815f0062) (w 0x133c3ff8b730eee 0x34e3ca80310992 0x3243768b8b102d 0x3ee259815f16e6))) (q (q (w 0x206c1fc80f1103d 0x38a4220870b0862 0x2f44f280790176 0x1ddc0b9881703de) (w 0x3ec4fb84c30622 0xc43ca80d31046 0x33e0678b8a8063 0x13bc069c16d0f65)) (q (w 0x34c3ca40f18f2a 0x3ee018800a81a7 0xd241898d6f06e5 0x34c0ba880f15be) (w 0x34e078816b0f2a 0x34e0698c950eed 0x52078c0fb06b5 0x325c280410996e6)))))))) (q (q (q (q (q (q (q (w 0x111464c415d830a 0x6140ae84f109da 0x3b470d8b7282bb 0x5ee05e881682f3) (w 0x6ba0bfcbe30a15 0xa2439982ed140e 0x10d413581ed0722 0x14042848777101e)) (q (w 0x34c40f84ef06b6 0x10d406341938062 0x2dcc49886d90a12 0x204c05d81b70192) (w 0x6b63bb80d3134a 0x34c0e9c0830179 0x27bc084869683ab 0x42606981d51026))) (q (q (w 0x42440b83db1569 0x205c3bb80c90dee 0xc40d684df09e2 0x2b6a078c19301e2) (w 0x2a084c185039a 0x2dcc06d419381e2 0x20dc28d87c881b7 0x7360b58446835b)) (q (w 0xf541e88d9b0c39 0x26ec2c48c69069a 0x5041c341d5834a 0x50644c848909d6) (w 0x8942db85450591 0x7540d681410c3a 0x6940e684b31376 0x5060b589590b12)))) (q (q (q (w 0x5040b589591355 0x364449e8b9a8283 0x249a0a0c14102d6 0x18742eb8a15064e) (w 0x6b61a6858909de 0x68447982731a49 0x7560d681d4839b 0x147c2788b23163d)) (q (w 0x26ac0e041d78b12 0x82625680ed053e 0x172c231829f06b9 0x16241a681d70c3a) (w 0x1dfc06d884a8417 0x124c105835b134a 0x75c0ea8141059e 0x36c104815e81b7))) (q (q (w 0x12140ea8277059e 0x18740d681a50bba 0x36e2c4834d03ae 0x20ba0d2cae51105) (w 0x3840d28ac515ca 0x94403a86b50d0e 0x36c5dc8567197e 0x6b40a082cf04ee)) (q (w 0x38645c821681b7 0x253206dc0db0015 0xcdc6cc41a5859e 0x1f0c41881290672) (w 0xcdc2fa412990d6 0x1cfc0a080db0172 0x1e5a0d6c1a5059e 0x20ac41b87b50332))))) (q (q (q (q (w 0x694005829f035a 0x81c6a8419981b6 0x20c40ee8128835b 0x2c0d280db0282) (w 0xcdc67087bc8253 0x25fc19483850a2a 0x85c18c86410e4a 0x50614f841700ea)) (q (w 0x50412185f900bd 0x684015822103f2 0x6640e681a501b6 0x4a4167800b0a3e) (w 0xae2c485b70b72 0x7bc4bf89e51b9d 0x15140158cbf00aa 0x6640e680db0b6e))) (q (q (w 0xb3c2c4800b0a3e 0x6cc151402b8252 0x32fc02a820112fe 0x36c015825104e6) (w 0x2c28f8199039a 0xae09482cf0b12 0x1d0c38e82d11b0d 0xbbc17986530c6e)) (q (w 0x36e17a87a280bf 0x4a616c8d4505ad 0x5062c384430b71 0x8f209ec13d0185) (w 0x35dc32481ab04b6 0x86411d419982b6 0x68619282b5067e 0x69628b8d1d0b89)))) (q (q (q (w 0x684194828b03f6 0x6c431987070d56 0x4bc0ac812b0366 0xa7c09e81c105ba) (w 0x1d432086990d0e 0x17120d0c1ef0e76 0xad415d8bd714aa 0x7fc31981990e0e)) (q (w 0x31415f831903f6 0x68408180fd02ae 0x7bc34386990e76 0x20ba07ec29f00ea) (w 0xda4564852b0a82 0x36434386d90a8a 0x164469880750192 0x3663bc84390ff2))) (q (q (w 0x66622f847f04d1 0x2b220d0c3c50ac5 0x1bac48f41cd8712 0x75e17b81a683ab) (w 0x672103c7490191 0xbb46414209886a 0x436086864a8417 0x1a6415f820d176d)) (q (w 0x5d40db420d80ea 0x1e404a87d50f22 0xdc06f80ed0866 0x143a107c4a50ffa) (w 0x3b40db816b141a 0x6da10cc079094a 0x8aa110c07901da 0x144110816b029a)))))) (q (q (q (q (q (w 0x121c107803700b2 0x6fa028c2190906 0x35f412482ed04a2 0x1f5404f8a0900b3) (w 0x1e402887fb032a 0x1ff401b80df01da 0x6da028c20f094a 0x144219414d8102)) (q (w 0x83e09986c080a3 0x5341ed877f1bf6 0x38e4014414d88b6 0xdc0a682199412) (w 0x22aa0a6c0ed00a2 0x2522107c77f041e 0x121c5064221806e 0x135c54284df02a6))) (q (q (w 0x54e110845b09ba 0x58c180807d06c9 0x1ad4333816f02ce 0x1e7c415833500ea) (w 0x54c41e87df10ce 0x1f601b82190662 0x1f401b821901b9 0x944107843100ae)) (q (w 0x2f1403180610496 0x32fc06f84a50ffa 0xf6c01b8219029a 0x15e076845b00a2) (w 0x6543ea8059013d 0x15c03c805d0ff6 0xdc06f80ed0432 0x14602884a50ffa)))) (q (q (q (w 0x113465f836301d1 0x1f541768431178a 0x37c25287fd006e 0x1f543c88175002a) (w 0x1ff401b80df01da 0x23a200ac051094a 0x54028c051012a 0x540288d7c802b)) (q (w 0x5606f84a50ffa 0x24c46fd844b0a11 0x4442e88cbf0192 0x37c2378b9701da) (w 0x2e5c1ad4051802a 0x14406f89d31412 0x5401b80df0066 0x33b200ac0151cea))) (q (q (w 0x5606f80150952 0x19d421640338226 0x5406f88eb1312 0x1fa401984a9094a) (w 0x285a00ac0df002a 0x4b42104033830a 0x2b1c00a8e1a80a3 0xdec1bc8940802b)) (q (w 0x1660bb828880af 0x15a02ec4c90029 0x142202bc0c90dee 0x15c41e40618146) (w 0x1e003842280af 0x6fa03ec3371cad 0x130c464409580f2 0x6e204fc3ab002a))))) (q (q (q (q (w 0x4c40b240a383be 0x172c4cd40dd8112 0x37e1ae81c1019e 0x20a2074c2930295) (w 0x1ce442441118522 0x35543c141138f36 0x9ac02c412d909e 0x4c651d816280b3)) (q (w 0xe241d581cb02bd 0x54e51889f6829b 0x1ae20bbc54702f9 0x135c26e804307fe) (w 0x12e425a8a37050a 0x1f8a0cac05708c6 0x77e0c581911b7e 0x320a107c66700e9))) (q (q (w 0x24840b1421999a6 0x1b64525416385b2 0x8cc73742219cd2 0x32405282b31262) (w 0x20cc21e88dd0f8a 0x26846b182a2814b 0x88e02b82171226 0xca2112c5151109)) (q (w 0x2bbc1b6422b8662 0x1b6402842338492 0x1e1a028c4350192 0xa7c0b141d383a6) (w 0xbc11b4163884a 0x90602b8736846b 0x18d2124c0570c65 0x15c49b425580ae)))) (q (q (q (w 0x9de02b86c284d3 0x18ba142c0570c55 0x15c515429180ae 0x6d602b81b4852f) (w 0x356214cc0571b4d 0x15c54042a380ae 0x84e02b82128557 0xc6a15ac057074d)) (q (w 0x15c35d42cb80ae 0xb5602b86bc85a3 0xd9216bc05706c1 0x15c31442df80ae) (w 0x15e02b80fc85cb 0x2a1207ec6af034d 0xdc1ca413b8276 0x65e30c819685cf))) (q (q (w 0x24ea174c9c31b21 0x11244cb42eb9a52 0x2600480aa8603 0x10ec055c3250475) (w 0x24c435a868702ca 0xaca185ca4b00ea 0xafc4074313824a 0x9ac6b6431b851e)) (q (w 0x1d435a828f034e 0xce6083813c864f 0xcf625f8b2f12e9 0x328a19fcb9f197d) (w 0xb8c43840e181c2 0xd1e07b876c8687 0xcaa052cc070149 0x20ca024c3290092))))))) (q (q (q (q (q (q (w 0xb4c11b40cb8196 0x1cec02f42d384fe 0xa2428a83351172 0x2b14147821703de) (w 0xcae3f58877110a 0x58e17a80f502c5 0x1e9a022c0450409 0x804418416382c6)) (q (w 0xd2639a8856840b 0x30b21a6c2850c91 0xca21a0c3450682 0x18ec3208bb706aa) (w 0xd1614f81ef00ea 0x1a1aec4df0291 0x8a45e140078726 0x270447881d68453))) (q (q (w 0xbf415d81a686c3 0x84c03a41a78baa 0xa1429386488577 0xa7c0fd81ff0b8a) (w 0x2d0c27841ff831a 0xa1c486813e86cb 0x131c26482c313da 0x112447d8b3f0822)) (q (w 0x11544fb8d22827f 0xa1e0b589cb08a2 0xdd40f5892b1275 0x1e0a0f5c34104ea) (w 0x14c21a8ce90612 0xb1c3c58c2f1932 0x9ec6168787062e 0xdcc1b8825104ea)))) (q (q (q (w 0x5ac495817303d6 0x14e1438a530052 0xdc069835100ad 0x7ae2638a6a80af) (w 0x24440a9c1530a15 0xf220f5c1eb02d6 0x294c0b584f109da 0xa44363428783d6)) (q (w 0x153c0d8839f0096 0x354210841f097e 0x1dec3c382d905b6 0x5cc07a80c30ee2) (w 0x32436c82fb0592 0x2fec24980750d32 0x12cc26484351c96 0xa1c285850d167e))) (q (q (w 0x32fc0f58a5302ba 0x34c0b5802900a6 0xc4429b4029806e 0x93a014c02913a6) (w 0x142a025c24d140a 0xe62029c9f706ca 0x32fa06ac2bf06aa 0x18dc13b40f58132)) (q (w 0x7ae13e8cbe82e7 0xaea029c0531931 0x19bc1ce427784be 0x78473b427d84d2) (w 0xa461398cbe850f 0xaee25e80f70685 0x24ea163c3350379 0x2dc11b42c984a2))))) (q (q (q (q (w 0x68205bc193102e 0x30606082551972 0x6860dd82490cf1 0x33c209bc353026d) (w 0x22c45eb41bb8e3e 0x21b20bec54502fa 0x73406c41d383a6 0x1b641eb82130ef2)) (q (w 0x34c411e81a90192 0x36603a8687197e 0x12cc0ab835d0a21 0x1bb40b58115040e) (w 0x2f0a08ac4630192 0x362409441cd8096 0x1b603688688253 0x732154c2a910f5))) (q (q (w 0x1e40e6c1c90452 0x24c411b816501da 0xb6609982298192 0x9a41f081210509) (w 0x24c406e8819103a 0xbc0c940dd8192 0x1ecc401803e84d3 0xbc0c9880f05f7)) (q (w 0x3b403c8cbf039a 0x1ad417180bd154e 0xc2606480751262 0x14dc4e984570571) (w 0x62215cc30902d6 0x151418280b9009e 0x13bc47b81d10f3e 0x8a40e48a850a3e)))) (q (q (q (w 0x702027c1ed0e96 0x205c14f82f700ce 0x60c20841899056 0xb043bf825108ae) (w 0x32fc04782d70426 0x1d443387df009e 0x20ac0ba879e809f 0x20ac02781888427)) (q (w 0xae4438800b0426 0x2b6056890e809f 0x3fc18389e707d1 0x231c01e84630292) (w 0x3b403c80870116 0xb8c05e86f7133a 0x62609980c90232 0x66c58883030511))) (q (q (w 0xa8414d83350532 0x32fc3208933054e 0x21441148075017a 0x21343eb8e2310ae) (w 0x27a109c04f104e 0xc1a0c0c4490302 0x2f449f807904e2 0x4cc0c0803d0232)) (q (w 0x147c10982d9028a 0x76410182d08303 0xc645eb8103066a 0xb8c05e8361158a) (w 0x215c42888130d12 0x209c42687d71c46 0x150a081c0750d32 0x10c42c385b916b2)))))) (q (q (q (q (q (w 0x12cc018814d147a 0x147c081844900c2 0x342a030c04f0302 0x259c2ae8b9f0b66) (w 0x264c51e41038392 0x186030800a829b 0x1c0c1288095173d 0x944706409592e6)) (q (w 0x1a1c3bf8239089a 0x32fc03a82d70402 0x21ac5e681470352 0x219c3ef83ab0a3e) (w 0xa9402d80948303 0x9cc10c800d05da 0x109c04d89730fc2 0x23dc0e88b330206))) (q (q (w 0x174428f8a65028e 0x1e7a006c1810392 0x1dfc226805b852a 0x3465f81ed05ae) (w 0x219c3ef8181007a 0x18442588711056 0x6a40be400d809e 0x545e68a730966)) (q (w 0x1a3c224805a802b 0x147c00a803d1576 0x21c417b804f1096 0x3440b829f1056) (w 0x512006c00b00c2 0x3402784f902d6 0x2bc1148cbe801b 0x340b1881e802b)))) (q (q (q (w 0x16e0c1806e809f 0x44a030c1330029 0x8a465f8bfb0622 0x24c435a839b0502) (w 0x4cc0648075017a 0x186006806110a6 0x1ad401780f105f5 0x5c030807505c6)) (q (w 0x63c0de4061801a 0xcd40e180c50402 0x231c12f818905fe 0x3b465f88d5057a) (w 0x1ad4343899d00f2 0x46405e82e30452 0xb3c20b852900ea 0x60c5d3406f8266))) (q (q (w 0x32fc052856909de 0x25609980bd0452 0xcdc3c5805b0f91 0x32fc1cd80810662) (w 0x1d405e82290d6a 0x18404a813300de 0x5e0068017001a 0x3c43d9404f809e)) (q (w 0xcdc04f803d16fe 0x2f4193866700f2 0x3a4401e406f80ea 0x1bdc03c809f085e) (w 0x25609980c9017a 0x184027806f0896 0x164436404f802e 0xe24170879e80df))))) (q (q (q (q (w 0x26404f88e9007a 0x36f465f806f0efe 0x21c4436881705ee 0x340308017009e) (w 0x5c00680ca802f 0x145c0cc84e4809f 0xa1412a86fb0e12 0x74023828480c3)) (q (w 0xa8410381690df6 0x6642e480ed09ca 0x199c0dd851303d2 0x13741fd89e700ea) (w 0x52423180c90dee 0x12d413e406f8266 0x33c0b483bd003a 0x1d43338801040e))) (q (q (w 0x32437b84dd07f6 0x18204cc14908c6 0x3fc11d88e5009a 0x97c04c815b020a) (w 0xfec2ca806f197e 0x267426e81c313ce 0x4640a486870dee 0x5c400680750192)) (q (w 0x23fc027813308c6 0x1e7c29480170052 0x352006c01702ea 0xa447f81070266) (w 0x21c417b8398809b 0x340698107009a 0x3600b802911fe 0x199c40786170f2d)))) (q (q (q (w 0x20ac4138075002a 0x20403540159372 0x5e00980bd012a 0x1e4083809f0079) (w 0x5c40780bd05c6 0x44200ac82b002a 0x13600a80291372 0x14a400980e30131)) (q (w 0xa447f89b9105a 0x3441b882b002a 0xf6c6328536809f 0x179c09e8307197e) (w 0x13402780d3020e 0x20dc00a802911fe 0x36006882b1372 0x562918525033d))) (q (q (w 0x6f2006c00d0015 0x13bc5d3404d8402 0x72405681cc809f 0xccc133812880c3) (w 0x234168406b866a 0x6dc13182670112 0x51c65f406f85aa 0x2b625481f68133)) (q (w 0xe62035c06b03ad 0x7f419440af820e 0x33e10c8d7c818b 0xb4c01f40d58392) (w 0x7b43578125066e 0x62c2e187ea81c7 0x44604782768207 0x59c166831117f5))))))))) (q (q (q (q (q (q (q (q (w 0xe620a3c0c91262 0xbc0374163805e 0xab406882ca82d3 0x5f6635879682e3) (w 0x6060b58ba70a6d 0xad20c4c3370625 0x640a585770242 0x2ad420182e3017a)) (q (w 0xbb419e41218aee 0xed40fb8aa30352 0x93a0c7c10d13b6 0x1320ccccbf053a) (w 0x13643e88730fc6 0x2b1417b8dbd00d5 0x21cc3f1881b053e 0x18ec0f686af10fe))) (q (q (w 0xa8c324406b83de 0xa6c0da8222833f 0xa9c145812f0256 0x1fcc43d8cbf135e) (w 0x174c0a541bb9112 0x1d1c6c383210af2 0xccc19a86370e5e 0xb2a0dec1ef0e76)) (q (w 0x1714150829b1be6 0x7bc39d87f310f6 0x7f410d857883a3 0x2ee41fe855483d3) (w 0x7a431b81bb0e3a 0xa3c12881d1056e 0x1fcc43d81e7037a 0x220c44485150b22)))) (q (q (q (w 0x3820ddc1ef13ca 0x6f40f2820383b2 0x79628a80b90512 0x222408c89c50376) (w 0x220c3f9887b0b22 0x11c12441bb801a 0x8dc0b2814b0032 0x361c15083230642)) (q (w 0xcd431b819b0e8e 0x1cec06489310666 0x26d4438404783de 0x361c0d385bf08fe) (w 0xadc5b487470f56 0x79c023828f03a2 0x7b435787f310f6 0x1cec4f280c90dee))) (q (q (w 0x11a0a5c51503de 0x52c05c828904ce 0x6ec44688890a2a 0x3443d87f31106) (w 0x1ee03d81648297 0x3cc07782df0492 0x66c324826d05ca 0x69e0178bb681e7)) (q (w 0x6e42f6801f0675 0x14541c982610a5e 0x26945f989f2803f 0x7c3cd84490ba2) (w 0x193c277803d0cee 0x1e3c3c680690f2a 0x7bc4f287a50f42 0x7e006822f0f46))))) (q (q (q (q (w 0x1e6c3b681830289 0xc2c04780810f1a 0xc0c1a9801f197e 0xccc19b82f7060a) (w 0x1534101401f866a 0x1eb43df878d01e6 0x2820c1c7c30f82 0x343412584570012)) (q (w 0x3ac2b680850b76 0x68c27780e70706 0x24ec004ccc10b0e 0x60c0c98b0105d6) (w 0x7b43578591034e 0x7bc31d80c91262 0x2ee4117828904a2 0x14541008700810b))) (q (q (w 0x1f043d687bf01cf 0x1e0407340eb8f86 0x2b743c287830ee2 0x97412b80eb09de) (w 0x7c1448085197e 0xcc419b8333066a 0x4644e285910296 0xa84165401f801a)) (q (w 0x1e843c7812500fa 0x1d432081430f4a 0x2e4181830505fe 0x24ec1a5800880fb) (w 0x345dc8b0105d6 0x32fa004c19304a2 0x13bc56e800900fe 0xa3c0eb830500fa)))) (q (q (q (w 0x7b4357801f0172 0x11473740098296 0x7e06489310312 0x2302022c57f0411) (w 0x160430e82410b96 0xf40cd84ef0afe 0x1e3c3d18143188a 0x1e943d380690f42)) (q (w 0x1ccc182830306a6 0xccc19b833103da 0x8c667407d866a 0x1454327852f010b) (w 0x151c46a8267029e 0x22a43e187ad0f7e 0x99407940e791ba 0x1e9c02d89d50f0e))) (q (q (w 0x1e0a075c7eb10ee 0x11430e405b80b6 0x369425985cb0a12 0x16402d8547097e) (w 0x69c07384ef01d6 0x7b43a587330d5e 0x279431d80c91262 0xccc19b833103de)) (q (w 0x11603e8289066a 0x97c3278085153d 0x1e8c28a814f03d2 0x1e943d387a10f1e) (w 0x75c17f83050606 0x52c02280b9051e 0x27940f686af0012 0x3408c89c503de)))))) (q (q (q (q (q (w 0x8542c0819c8013 0x34414d82ca808b 0x209a02dc23704fe 0x59403c8697086e) (w 0x15dc1d283db064a 0x27140648931105e 0x1f641882930232 0xf6c2b986970709)) (q (w 0x59403c882b0242 0x24c42c8807d1372 0x4644e280c90dee 0x24418800d0526) (w 0x15345d980e080fb 0x16c65f81f900f2 0x26e415382b302ca 0x324498883100fa))) (q (q (w 0x20bc41b882d0fa6 0x3a203ec009001a 0x372042c0791702 0x32fc23a818f005e) (w 0x2d2c494838d189e 0x1bdc3e988271812 0x1ccc08c89c5008a 0x151c298802303da)) (q (w 0x5940f789e5105e 0x8dc07680c91262 0x20ac14988311372 0x8041278cbe808b) (w 0xe24022808503f2 0x24c44dc816500f2 0x151c29881a90192 0x20bc14981ef13ca)))) (q (q (q (w 0x279414981271062 0x20dc03e883303de 0x26005800d0012 0x32fa020c2ed0081) (w 0x10405c40458ba2 0xa3408281948083 0x24c411f8393023a 0x32437b86ed0db2)) (q (w 0x3764259809680fb 0x5ac0ab8a851c46 0xa406486ed11fe 0x11e40ad8050810b) (w 0xa3408e823f022a 0x21c442b83930292 0x24c447f87f31106 0x70c06486f70dda))) (q (q (w 0x14601481ef0e76 0x3460068d370011 0x77c068807d0f3d 0x70c4f2817511fe) (w 0x14401481ef0e76 0x13e40068009010a 0x4cc3cf40518012 0x602042c00902ea)) (q (w 0xa447f814909be 0x5d402880850f3e 0x12e452440518012 0x56c04680890676) (w 0xa447f84dd000e 0xf74120822c810b 0x1d2c17884db08ba 0x1c1c06486f703da))))) (q (q (q (q (w 0x712044c6b70e86 0xffc042824109a6 0x1bb436c87070112 0x23fc1c980c90dee) (w 0xffc04240898052 0x23fc1c98c4f07c2 0x165400440858052 0x1c26a84a2811b)) (q (w 0x3045fe40078726 0xcec1f1815b020a 0x1bdc36c81df010a 0x11940f789e50192) (w 0x13e2060c02911fe 0xaa41ed80c11656 0x137c25982f109b6 0x14dc22b8add0a1e))) (q (q (w 0x7b43a589d302d6 0x30601480c90dee 0x10d425f8359035d 0x13bc04b850d0966) (w 0x146204bc54702d6 0x1bdc36c80850112 0x7bc4f288970192 0x274c04b80ca810b)) (q (w 0x4cc06081ed0e66 0x2402880d1011a 0x240ba879f001a 0x49c2a3808480a3) (w 0x7bc06089e51066 0x23fc41589b900fa 0x20bc41b882d0fa6 0xa40288b4b104e)))) (q (q (q (w 0x14da028c00d0012 0x13e4e9816b009e 0x23da004c0510012 0x12c64140518a3e) (w 0x37d40e4851f1aa6 0xec16481be80fb 0x1e404984ad01da 0x12c2a180ad05da)) (q (w 0xee0e4851f1906 0x12e179826702dd 0x592042c30f1a11 0xc541ab40899476) (w 0x24e2de81b6811b 0x25e2ab803103a9 0x14540f281e900bd 0x22c19a82d0815b))) (q (q (w 0x15413b8d5f025e 0x3060f686af0096 0x2a2056c0ad0655 0x18ec01a81a7063e) (w 0xcc029403583de 0xce0178de3030a 0xd60648931006a 0xbe45db82ed15cd)) (q (w 0x380465f81ef0c76 0xd4029c03d020e 0x142a01ac0c91262 0x347c10f80bb021e) (w 0xd407880311026 0x2c01b80c91262 0x76c0c581a0806b 0x14c26480328153))))))) (q (q (q (q (q (q (w 0xce01a80c91262 0x3c416080b10175 0x2c01a8033006e 0xd655380668067) (w 0x2edc09580a905b9 0x2f40334053853e 0x3b44638079006e 0x2a60198107007a)) (q (w 0x1bb4066801d00a5 0x10c0f7863b0192 0x3341c488e8803b 0x27c01e801d1bf6) (w 0x8dc49886ed00f2 0xcc29480c9036e 0x238c033401d8152 0x41c01e88c700f2))) (q (q (w 0x4246f1404381da 0x24c401980370086 0x5e200ec01d0192 0x7401b80330062) (w 0x29440c987b28067 0x7406489310066 0x215a00ec00b006e 0x61407c40338c3e)) (q (w 0x4cc70140438892 0xdc410681f1150a 0x6a40b5853d06ea 0x18ec5db82ed0746) (w 0xa447f810703de 0x19e01b801d01a6 0x27e06486ed01c9 0x21b409e813b00ad)))) (q (q (q (w 0x27c03385131b8a 0x18ec08383a30316 0x23fc0f7873b0386 0xdc00e80d30052) (w 0x2a1419c4057997e 0x23fc65f80570212 0xdc00e80d30052 0x4cc5738d9280af)) (q (w 0x5ac5db820d05da 0x7bc31d8057020e 0x74069802911fe 0x145c0ff4057806e) (w 0x7bc39d823b11ca 0xdb2033c0750d0e 0x27e12882310456 0x19c28b82b70b89))) (q (q (w 0xa5c384809f11ca 0x46c1d181b10356 0x1cec343864105da 0x7040ac812b0c76) (w 0xa7c09e81ef00ea 0x34c083816b0a52 0x7401488ff006e 0x108459687b880cf)) (q (w 0x143c12784350142 0xd3c19484b303f2 0x4401182750662 0x2b9c1ba83710352) (w 0x4bc17683a300a6 0x18ec3208159024a 0x1d410681c10db2 0x41c0b580c903de))))) (q (q (q (q (w 0xa7c65f802911fe 0x74294803701a6 0x692008c06700ae 0xa5c0fd82490e12) (w 0x205402483290256 0x7bc39d829f057e 0x6c40c580750c82 0x4f40ac80aa8047)) (q (w 0x1a1c0b5809f0046 0x70417680750c82 0x18ec1d1829f020e 0x34c01488ff03de) (w 0x9ec1194023806e 0xe8c0d48023197e 0x70431d864105da 0x41c0b581ef00ea))) (q (q (w 0x34c14f802911fe 0x4400e8529006e 0x761768d4c8023 0x6a40fc82db065a) (w 0x30c03c824d0496 0x7bc31d810702d6 0xa447f80750c82 0x2a011c03701a6)) (q (w 0x200455e40118022 0x41c1064057950a 0xacc00e82da80cf 0x92c12681f90352) (w 0x1ea00ec1ef0c76 0xaec012407b8246 0x10944578df30f3e 0x5da012c23705c6)))) (q (q (q (w 0x213c42b83490066 0xcec036403390a6 0x41c1ad80330966 0x7b43a580c91262) (w 0x112c07c406d861a 0xc5ce409f830a 0xe01b898b053a 0x20466f85e105b5)) (q (w 0x30c03c8003197e 0x9404f8d930266 0x1d40e586990712 0x57401784b3007a) (w 0x64c0c2810902fe 0x242a040c011006e 0x2a1401b823501f6 0x28c297409f8102))) (q (q (w 0xe2433c83f904c2 0x3bc00182490016 0x1ec03c80191452 0x1ecc3bb87950c4a) (w 0x206c3e7881d02f6 0x8dc11a893113ca 0xdc00880c903de 0x27c001c187150a)) (q (w 0x5b43cf407b8102 0x10b41ed84db07b2 0x12cc26f81cb0712 0x5ac2258d611b52) (w 0x41c54280c300f2 0x32437b88ff01a6 0x1ec52980370052 0x2dcc012407b8102)))))) (q (q (q (q (q (w 0x614188830d007a 0x9600880370326 0x9417c803704d1 0x22bc011402580f6) (w 0x12cc65f833b04f2 0xc341ad806d0066 0x7b43a5818500f6 0xa447f81070022)) (q (w 0x8e01b8193004a 0x364c09980670015 0x9401488ff0046 0x8e01b8193030a) (w 0x8c012ca850469 0x137c0a98b728067 0xdc06486f7189e 0x207440b8813016e))) (q (q (w 0x2a1403d80370066 0x89c40940678046 0x19c019806d902e 0xce011807b006e) (w 0xcc0c3823500d9 0x8c542807b006e 0x91c4c680768067 0x24b4162831d03e6)) (q (w 0x32fc5738d3904f2 0x5ac03d80b100ae 0x30c03c80c91262 0x8c54288ff020e) (w 0xdc01980d30052 0x8e011803314a6 0x10a019c4ef15b9 0x10e0c282e902ba)))) (q (q (q (w 0x56445780071c45 0x72003c02911fe 0x765fd8cbf04f6 0x364c00380c300f2) (w 0x10c06486ed05f2 0x64c0c2802f0066 0x1e01180370022 0x2caa017c11f0045)) (q (w 0x14340a681e30852 0xce224813f11f6 0x2f2012c0070049 0x94021c8170176) (w 0x8c0198037005e 0x47c00e40258022 0x34c08380c300f2 0xcc012802911fe))) (q (q (w 0x2a1401180370022 0x1c0014011800e 0x10a001c01102d6 0x5ac0c38003046a) (w 0xdc0038a850022 0x54426a832e8007 0x1e03a86410536 0x32fa008c1c9197d)) (q (w 0x26c65f401d848a 0x96117895c8047 0x32fa017cc65197d 0x2c5465f40339712) (w 0x10e66c8cbe806f 0x32fa02bcb01197d 0x24ec65f4067835a 0x1de11780d880db))))) (q (q (q (q (w 0x32fa028c051197d 0x18465f403b8076 0x1ee0468cbe80c3 0x32fa03ec07d197d) (w 0x73465f408199ce 0x26e06a8cbe811b 0x23fa04fc10d197d 0x118c06f40298052)) (q (w 0x28e00180088143 0x181c3028b4718f9 0x149c29085c48153 0xccc0d58da28157) (w 0x1f8c14f833517ae 0x31a058c0b50d5a 0x62c0cf40b58872 0x2db41d1868b0036))) (q (q (w 0xbbc09b828f066a 0x190434c8667015e 0x1cec14f80ab00ea 0x2be05782f303de) (w 0x27ec29b8adf13a5 0x132405440b7817e 0xb7400c82848153 0x19240d982af0202)) (q (w 0xca40c681fb1b46 0xd5417982ef0092 0x2ac014825f0162 0x2d43bc4019853e) (w 0x274a024c4c90622 0x71c3cb40b1861a 0x7640c58128816b 0xa245eb83350666)))) (q (q (q (w 0x2ac03a86990172 0x2ee14f81ef0e76 0xc41b829f0169 0x4cc1c540b58052) (w 0x1454023805b0172 0x1cec14f80ab0bbe 0x7b4357804b03de 0x1ae0358882817f)) (q (w 0x21fa061c0db0175 0x27144f287eb015a 0x1cec14f80ab03ea 0x23146c240ad83de) (w 0x24057815f0992 0x2142057c2cf0006 0x89443f40c782d2 0x1bc05481548197))) (q (q (w 0x2ec427806b05da 0xb3c0c880cb0a2a 0x7bc39d829f0156 0x57c2658a9080d7) (w 0x2a62e289170b96 0x20ac41882930012 0x1cec1678003105e 0x13bc3e140cb83de)) (q (w 0xa7c06580af01c6 0x1f7c05f80ac815f 0x145405185df0152 0xc06580c3015e) (w 0xa7c0f7873b059e 0x2be26483b08153 0x2dac2e7838d02e5 0x11dc0578837153e)))))))) (q (q (q (q (q (q (w 0x172c2c1858108b6 0x8421b809d0b92 0x20cc41388310526 0x279416787d3105e) (w 0x7bc39d829f0156 0x1f9c06388848043 0x41c0ef806e813b 0x2794167815f1232)) (q (w 0x7bc39d829f0156 0x28c2ef80af015a 0x17242e2845b0b96 0xa7c055809d00d6) (w 0x2a401081ef0e76 0x2dc00440218006 0x86010806b8006 0x316a037c003009d))) (q (q (w 0xa4c01c8ae50b2e 0xb3c41788331062 0x221427a87a48073 0x8401c81ed0d5e) (w 0x7bc4f281f5138a 0x27600180750d0e 0x6cc572835317ad 0xb2054c29f0516)) (q (w 0x170c0cd81b10556 0xcd4054887f0096 0x15414581030666 0x2ac01c809d0402) (w 0x7b43578003053e 0x279403a86990d0e 0x7d44e281ef0e76 0xc01c40558042)))) (q (q (q (w 0x7bc4f280750d0e 0xe601081f5138a 0x21f400c82f70d59 0x1a640f686af110a) (w 0x7bc39d80750c82 0x6602a80390042 0x80405482590689 0xb3c02a80290032)) (q (w 0x8403a86990d0e 0xc00680198072 0x4bc00d80528043 0xe8c0838b6d0d16) (w 0xe648080a08037 0x6c0af40539056 0x14a4167805d0037 0x15603a86990cce))) (q (q (w 0x199c024817d0f69 0x209c06486d900ea 0xb2024c83300aa 0x84024815f0072) (w 0xc14f8019059e 0xa402980b48043 0xb3c001829f0042 0xc034801a8043)) (q (w 0x1d434c8667059e 0x14a401080bb05ea 0x2dc006401b8032 0x6c010c0190006) (w 0x36001800c8037 0xa7c014c9330059 0x1d432080031062 0xa444240398036))))) (q (q (q (q (w 0x1260c681028053 0xbbc19a80c11b45 0x1abc02588d51abe 0xa7c05585df03da) (w 0xa7c01481ef0e76 0x6400686410a52 0x1d434380390092 0x3600580210036)) (q (w 0x660d4825100d9 0xa2200dc0c500bd 0x1a640158bd70032 0x6a00cc00d00ea) (w 0x1d43208515037a 0x2ac0fa89c513ca 0xbcc0f7873b053e 0x28c2ef85910f46))) (q (q (w 0x6600c82f5001a 0x1a6434380a90f49 0x6e3d182f500ea 0x7f41d2821d0651) (w 0x361c0f387430ca6 0x29c4178293056e 0x1d432087d31062 0x7bc39d80ab13ca)) (q (w 0xa626489428043 0x1f8c130849b05b9 0x77400c818b13ce 0x34167802902be) (w 0x7bc39d80750d32 0xa7c0b1802105da 0x6c00180a30bbe 0xa7c0b1802105ea)))) (q (q (q (w 0x2c05185df0006 0x2ac44fd81d48033 0xb3c00180190aae 0x3603580a3001a) (w 0x16a00cc2910b15 0x79c023401b83ce 0xa603380568043 0x2f340468e75067d)) (q (w 0x7a015c0110a3e 0x2e41088267055a 0xcdc0c4828f04fe 0x165c297401f824a) (w 0x23a41ed83890aee 0x9ac3bb802f01ea 0x7d413789e5138a 0x1ecc40d851503de))) (q (q (w 0x207c40e800b0326 0xbe0068003101e 0x27ec1f980910051 0xe045ab83b68053) (w 0x10c218842f0052 0x1ec02280d70602 0x132c1808ca08053 0x2f401640398992)) (q (w 0xbc051802900f2 0xbe663898a8053 0xa6001804f0051 0x203c18d826700b5) (w 0x3440c87cf0006 0xcdc40f81250016 0xc40781930f66 0x237a025c00d103a)))))) (q (w 0x3a22027c16711c6 0x109c04d85ff1542 0x26424080f50046 0x114001851f0056) (w 0xa405180270096 0x2780de 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136905305563302),(1,193),(2,15906488491),(3,34760565327021163950759978),(4,2031808),(5,114),(6,55),(7,9187564034978701901902),(8,127005875298350),(9,127005874454574),(10,202317723639856),(11,571990867145384690327489085472),(12,9187564032779745599534),(13,487303459253696161310808276219261161308186),(14,97317987409966),(15,34156065564252600562614301),(16,3991996745182926505078987246476521126098124832),(17,113809051181102),(18,7674777888647355088943),(19,16107823150),(22,1966170),(23,8486466158035635093638),(24,119309226369078),(25,1085460978416599086),(26,10552357308727908630551),(27,576949579437753851419110195246),(28,136904634458319),(29,4685771473527022275555519187238944),(30,1753174),(31,175926222979101),(32,824194469963497498),(33,810742502202130478),(34,113811735502894),(35,19940752678827553204072210356523778080),(36,1360219033223684131),(38,6125857183550587315178940731351084),(39,157236001505294),(40,127558852468782),(44,62126769504273),(48,8523323604192432619566),(50,12322934004626561294353),(55,1695777),(56,12765664871794137030735),(57,1085462629361762350),(58,432),(59,4868253717376505698524505139576846),(61,136901479964718),(62,75264155639667901020430382),(63,648554083757973528),(64,7600851283172352196654),(66,1121514516997644435),(68,270239069534109710),(73,927789357228883982),(74,8523332624583477649440),(75,75264524642091273382944822),(79,118209782013998),(81,248),(82,1080969474155085871),(88,1121501871070126113),(92,35738154893344),(100,428),(103,828762947891314822),(105,12214255649),(116,69520318695538267999698986),(126,1855518784631537696),(136,34155844108748123940339744),(137,10552501493737053495322),(139,43432856993809),(140,3408064),(150,86446682532540587306393626),(152,270239069534109718),(154,927847086018789408),(156,1080977167783157775),(160,132505044361392),(162,16174932128),(163,968387172736696342),(176,61479228956678916948735770943967002658),(184,17780452833153648756054013807327133719),(196,4362420253),(201,12215099446),(203,1121528812796502220),(204,932353985658077230),(205,14905419600110310195234),(218,255045873156951779398740230154),(225,24832032869),(231,8486475169637500330190),(233,1080943082922958880),(245,132503030603822),(246,413),(247,420),(251,116010759012502),(258,105557411618859),(261,100617394896953),(263,287),(267,424),(272,864735114222420015),(283,2147696662),(289,136905372663886),(304,517972787932479526),(310,2271877479334687806636249575604240),(311,35737349390365),(319,4026941466),(320,927847086824210493),(321,157236001480729),(323,1360118426701742121),(324,35737886392352),(327,35738154827808),(332,1823983689890152463),(344,292764764923469850),(353,1085495068377948360),(355,3367551376800496292246586264113355109792301090),(371,1121528812863414350),(372,136905372205213),(380,113259361599510),(389,7083842484671680348174),(392,14429692049),(419,79170675859472),(422,247603725516224686323537100806),(431,292759817054060569),(433,508942495779250208),(435,2398346971950981840922),(466,517973337956999210),(471,136903090692231),(474,8486470661086043586694),(491,130875075275209289555632142),(522,86445797025743315833053216),(530,16107044891),(566,8486475167988299972808),(574,126458401448087),(608,1035933472109625382),(620,3539127),(637,10551929466763308433433),(655,227),(667,12886081569),(717,1080969475833340048),(736,16711393425),(757,9187514494833112236232),(774,9187564043223227007144),(790,8486466158039661658246),(814,3383583),(819,3547423),(835,3547439),(838,1121528814205984984),(875,3481935),(891,3514715),(925,3449203),(1028,91282754745906969293742122),(1108,1035913683047817277),(1111,15435874331),(1116,3481959),(1122,1121528264047395029),(1134,1080969474155085885),(1161,3481903),(1176,3514655),(1178,824241204979908742),(1211,972895731307700371),(1218,3481969),(1230,3416435),(1232,1360145914492403726),(1244,12885426203),(1257,12886179873),(1276,1121528812863414441),(1277,16711885004),(1286,14228791503),(1290,16174973137),(1302,1288077324331466777),(1311,136903627784342),(1317,3506368),(1336,16711852216),(1346,1277979),(1353,136903963369680),(1364,1121523315976364201),(1368,136905372786893),(1375,14564319433),(1382,1288072926284955665),(1400,113813212414094),(1407,9187564033879257505968),(1444,136904768413877),(1503,130304208887976),(1504,136903090479249),(1520,1121528813870399654),(1529,1035947225669755014),(1533,113259361722383),(1540,927847080649941007),(1573,100059182391339),(1614,927841582420713487),(1657,98967590600871),(1667,1121528813870096557),(1679,157240632016910),(1688,1080969473349263407),(1710,132506990280849),(1711,508942496047685664),(1734,136905372541104),(1744,1121531013564604623),(1753,1121528813870317752),(1756,3948013095077217042449),(1771,1288108665379086368),(1777,157240632016918),(1786,136903694672053),(1787,10552465437452847923232),(1809,13825064987),(1833,1288072926284922897),(1841,1121515066753458342),(1847,157232310493198),(1854,1121528813870252205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2387281 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x2400680310485 0x9c20b800b0006 0xdc5a48cf28013 0x2fcc031819900e6) (w 0x9c022862d005e 0xfb404289348053 0x64217847d0086 0x65c262844315e2)) (q (w 0x6602280270052 0x65c01e820f009d 0xc007801900f2 0x28c03d8417004e) (w 0x17fc06740298012 0x50422185b5003a 0x6401180290b0e 0x3c004807b008a))) (q (q (w 0x105c05180270006 0x76737878c8033 0x9c051851f17c1 0x1bc00480190022) (w 0x6600182048013 0xd8c3438333058d 0x8e12f80751abe 0x21c07782fd0699)) (q (w 0xac412982570116 0x312c1b380890262 0x1ecc19b81250f2a 0x1f3c40c80d30326) (w 0x240068003101e 0xc00b882a804f 0x96c0cd4017804e 0x6d44d082390532)))) (q (q (q (w 0x1c343858301fe 0x13641d2803d046e 0xe44dc882b07ce 0x28c01380e9105e) (w 0xc418882d0fa6 0x1e00b80090032 0x246eb8bc10f85 0xa1c02340178146)) (q (w 0x1d434382010a2a 0x70c024804d002e 0x1a1c19b8333066a 0x357c1b1899d1262) (w 0xe408c80c900ea 0x28c2ef800d0006 0x5e004800704be 0x29c450680950059))) (q (q (w 0x1c00b836305da 0x292003c0090146 0x21b46dc87871782 0x28c0018833110a) (w 0x1bc00580070012 0x341c6d0861c800f 0x2aa467985891cfa 0x2afc161851f17c2)) (q (w 0x155c20b800f1692 0x2bc40598024802f 0xe457f89fb17e6 0x112420b800f028a) (w 0x28c01383af000e 0xc00b80090006 0x1e00380a3004e 0xcdc45c85150035))))) (q (q (q (q (w 0x1abc00f8125007e 0x206c0f687b3042e 0x203c3e788190326 0x1f0a004c00d0006) (w 0x9842778875003e 0xf2c0d48a930982 0x7dc235846d0712 0xc51f83b5095e)) (q (w 0x28c004809f0992 0x13bc6f1400f800e 0x231423881cf1526 0x199c00780ed0216) (w 0x1324003800900ea 0xc44454400f8146 0x20bc08b80410f06 0x22bc003884f0006))) (q (q (w 0xa3a007c009001e 0x9ac02c85150042 0x1f5c426877b10a2 0x1e5a00bc2171172) (w 0x6600189b9145a 0x3dc02083370f19 0x199c2e08de3150a 0x2400c801b80ea)) (q (w 0x3c03a8667007a 0x1c43c240198146 0x1c00b80650efe 0x1bdc10b86d70bbe) (w 0xc00c81350192 0x1c051800f007a 0x22bc00d812c802f 0x1d43338017105e)))) (q (q (q (w 0xc004800f007a 0x2372004c0a3000e 0x10940e980410b82 0x2440f883310a6) (w 0x28c003800d0006 0x1dc41340098016 0x20240c68bfb105a 0xc00482171226)) (q (w 0x34c45fd830b000e 0x28c00480030b82 0x39bc3da400f800e 0x5e00380031812) (w 0x357c00a81110501 0x29400b804904be 0x26144898931001e 0x1c00182170192))) (q (q (w 0x99c0b840098012 0x9bc11b827f0172 0x1ecc00f8125066e 0x1f3c40c881f0326) (w 0x3e0068003101e 0x4731803b00f9 0x240098011000e 0x166c10582888003)) (q (w 0xc030808104a2 0x3c0098011000e 0x28c00780010012 0x5c2e080768003) (w 0x1f4c41688271812 0x28c0018a4b1262 0x1e32007c0070002 0x76c11e8bfb0b82)))))) (q (q (q (q (q (w 0x85c489800706be 0xc840b0836304be 0xccc19b83350402 0x1246af80150046) (w 0x14a4006800f04be 0x244c4c285df0012 0x28c0f7873b042e 0x17041eb40098002)) (q (w 0x1d40018139014a 0x40518009000e 0x13ec047801c8003 0x5ac00180b08013) (w 0x14da007c0010146 0x600780010006 0x7841568acd04d9 0xa3c13f86670422))) (q (q (w 0xcdc03a81890172 0x206440987b3024a 0x1644003800d0f9e 0x170409a400f8002) (w 0x460518003000e 0x7ac22b8d8d0bd5 0x1ed40928acd0ef2 0x199c41380010022)) (q (w 0x28c001800700ea 0x1ed42e087788023 0xf407b82831ca6 0x28c03a86670022) (w 0xc0038797104e 0x340c9800e8023 0xb9c000400f8022 0x13bc54940138992)))) (q (q (q (w 0xbe407683b4802b 0x5450a8977013e 0x132400080070b82 0x7ac5df8d5c802f) (w 0xcdc3b780331bea 0x347c0208acd00f2 0x27e403a8667150a 0x4400980170002)) (q (w 0x3e05184c9001e 0x199c0038e230225 0xd1c17c401780ea 0x7ac0028d5c8033) (w 0x1e404180190066 0x199c0038017009e 0x44000803d00ea 0xd44094005801e))) (q (q (w 0x52007c007001a 0x23c1108d1f086a 0x292c498800f0026 0x3b425783890006) (w 0x13240028007028e 0xc20a400f8146 0x17045fd4011800e 0x24c40038df70126)) (q (w 0x4e05180031496 0x13ec18585c100fd 0x292c498808f0012 0x292c49880110026) (w 0xf400280a30006 0x14404b4005801e 0x42ab800d0006 0x197417680fc8013))))) (q (q (w 0xc419b8e6f1b66 0x203c0c98c9d0f66 0x4003800d0006 0x162430640078012) (w 0x2ac44fd89f90d1a 0x400385571692 0x1600580a3000a 0x140b582e913a5)) (w 0x80030146 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h15 h29 h31 h55 h59 h61 h76 h79 h95 h97 h112 h114 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have good : Claims4 f s2387281 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4024 u109 109),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u29 Z1038 29),(R u34 Z1917 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u15 Z308 15),(R Z4155 u121 121),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1223,(R u98 Z2145 98),Z3539⟩,⟨Z528,Z1411,(R u112 Z2472 112),Z3763⟩,⟨Z817,(R u98 Z1735 98),Z2756,Z3910⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4047 u121 121),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1107 82),(R Z1983 u55 55),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R Z348 u79 79),(R u29 Z1254 29),(R Z2195 u59 59),Z3593⟩,⟨(R u15 Z619 15),(R u29 Z1452 29),(R u34 (R u18 Z2551 18) 34),Z3803⟩,⟨(R u82 Z906 82),Z1772,Z2879,(R Z3932 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4093 u117 117),Z194,Z194⟩,Z1156,(R u112 Z2039 112),Z3339⟩,⟨Z400,(R u82 Z1319 82),Z2243,Z3639⟩,⟨Z694,Z1538,(R (R Z2645 u119 119) u123 123),Z3842⟩,⟨Z950,(R u34 Z1803 34),Z2932,Z3955⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4120,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1192,Z2070,Z3463⟩,⟨(R u65 Z452 65),Z1381,Z2336,Z3697⟩,⟨(R u15 Z746 15),(R Z1630 u31 31),Z2690,Z3883⟩,⟨(R u18 Z981 18),Z1866,Z3082,(R Z3998 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4030,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1071 u93 93) u117 117),(R u98 Z1937 98),(R Z3123 u128 128)⟩,⟨⟨(R u15 Z315 15),(R Z4160 u117 117),(R u15 Z315 15),(R u15 Z315 15)⟩,Z1227,(R u98 Z2154 98),Z3546⟩,⟨Z532,Z1416,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3774⟩,⟨(R (R Z824 u76 76) u79 79),Z1746,(R u126 Z2794 126),(R Z3915 u121 121)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4068,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1115 82),Z1997,(R (R Z3290 u48 48) u62 62)⟩,⟨Z377,(R (R Z1286 u93 93) u121 121),Z2211,Z3601⟩,⟨(R u29 Z628 29),(R (R (R u29 Z1469 29) u31 31) u61 61),Z2594,Z3809⟩,⟨Z917,Z1780,(R Z2883 u55 55),(R (R Z3937 u76 76) u121 121)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4103,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1177 u95 95) u119 119),(R u112 Z2045 112),Z3366⟩,⟨Z406,(R u82 Z1329 82),(R u112 Z2255 112),Z3651⟩,⟨Z717,(R u126 Z1542 126),Z2653,Z3854⟩,⟨Z961,Z1824,(R (R Z2938 u59 59) u61 61),Z3959⟩⟩,⟨⟨⟨Z261,(R Z4127 u109 109),Z261,Z261⟩,Z1201,Z2086,Z3488⟩,⟨Z472,(R (R Z1392 u95 95) u123 123),(R u112 Z2368 112),Z3719⟩,⟨(R (R u15 Z750 15) u31 31),Z1646,(R Z2695 u114 114),Z3890⟩,⟨(R u82 Z997 82),Z1875,Z3088,(R Z4008 u117 117)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4036,Z88,Z88⟩,(R u18 Z1077 18),(R u98 Z1948 98),(R u126 (R u125 Z3211 125) 126)⟩,⟨Z323,Z1232,Z2166,Z3574⟩,⟨(R (R Z560 u76 76) u79 79),Z1425,(R (R u112 Z2487 112) u128 128),Z3789⟩,⟨(R u18 (R u1 Z840 1) 18),Z1755,Z2859,(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4074 u117 117),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1130,(R (R Z2009 u111 111) u119 119),Z3321⟩,⟨Z384,(R u18 Z1296 18),(R (R Z2222 u111 111) u123 123),Z3617⟩,⟨(R u15 Z633 15),Z1500,(R (R Z2616 u55 55) u59 59),Z3823⟩,⟨Z934,Z1792,Z2901,Z3943⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4109 u117 117),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1182,(R u112 Z2052 112),Z3405⟩,⟨(R u1 Z420 1),Z1343,(R Z2273 u76 76),Z3680⟩,⟨Z721,Z1606,Z2665,Z3862⟩,⟨Z965,(R u98 Z1836 98),Z2975,Z3984⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4131 u109 109),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1211,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3495⟩,⟨Z516,Z1397,(R u126 Z2374 126),Z3735⟩,⟨(R u15 Z780 15),(R (R Z1655 u95 95) u128 128),Z2707,Z3898⟩,⟨(R u82 Z1009 82),(R (R Z1901 u97 97) u117 117),(R Z3093 u59 59),(R Z4012 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4042,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1087 18),Z1959,(R u126 Z3221 126)⟩,⟨Z336,(R u29 Z1236 29),Z2179,Z3579⟩,⟨Z587,Z1438,Z2512,Z3795⟩,⟨(R u82 (R u65 Z866 65) 82),Z1766,Z2873,(R Z3926 u76 76)⟩⟩,⟨⟨⟨Z158,Z4079,Z158,Z158⟩,(R (R Z1151 u31 31) u55 55),Z2021,Z3331⟩,⟨Z392,(R u18 Z1305 18),Z2231,Z3632⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R u29 Z1506 29),(R (R Z2641 u119 119) u123 123),Z3835⟩,⟨Z938,Z1799,(R (R Z2909 u119 119) u128 128),Z3949⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4114 u109 109),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1188,Z2060,Z3452⟩,⟨(R u1 Z426 1),(R (R Z1364 u31 31) u59 59),(R Z2299 u61 61),Z3686⟩,⟨(R u15 Z726 15),Z1623,Z2679,Z3875⟩,⟨(R u18 Z971 18),Z1850,(R u126 Z3004 126),Z3994⟩⟩,⟨⟨⟨Z300,(R Z4147 u121 121),Z300,Z300⟩,Z1216,(R u34 Z2128 34),Z3505⟩,⟨Z521,Z1402,(R u63 (R u15 Z2398 15) 63),Z3741⟩,⟨Z788,(R u34 (R u1 Z1666 1) 34),(R (R Z2722 u55 55) u61 61),Z3903⟩,⟨Z1023,(R u34 Z1906 34),Z3111,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4026,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u29 Z1043 29),(R u34 Z1922 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u15 Z309 15),Z4156,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1224,(R u98 Z2148 98),Z3540⟩,⟨(R u15 Z529 15),Z1412,(R u112 Z2474 112),Z3765⟩,⟨(R u112 Z818 112),(R u98 Z1736 98),Z2757,Z3912⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4048,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1109 82),(R Z1984 u55 55),(R u63 Z3269 63)⟩,⟨Z366,Z1259,(R Z2196 u59 59),Z3594⟩,⟨(R u15 Z620 15),(R u29 Z1453 29),(R u34 (R u18 Z2557 18) 34),Z3805⟩,⟨(R u82 Z907 82),Z1777,(R Z2880 u55 55),(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4095,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1158,Z2040,Z3341⟩,⟨Z401,(R u82 Z1323 82),(R u112 Z2250 112),Z3641⟩,⟨Z695,(R u126 Z1539 126),(R (R Z2646 u119 119) u123 123),Z3847⟩,⟨Z951,(R u34 Z1810 34),(R (R Z2933 u59 59) u61 61),(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4121 u121 121),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1197,Z2076,Z3464⟩,⟨Z455,(R Z1388 u95 95),Z2338,Z3703⟩,⟨(R (R u15 Z747 15) u31 31),(R Z1631 u31 31),Z2691,Z3884⟩,⟨(R u18 Z982 18),Z1867,Z3084,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4031 u121 121),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1074 u93 93) u117 117),(R u98 Z1942 98),(R u126 (R u125 Z3208 125) 126)⟩,⟨⟨(R u15 Z317 15),(R Z4162 u121 121),(R u15 Z317 15),(R u15 Z317 15)⟩,Z1228,(R u98 Z2157 98),Z3553⟩,⟨Z554,Z1420,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3784⟩,⟨(R u18 (R u1 Z833 1) 18),Z1751,Z2795,Z3916⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4069 u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1120 82),(R (R Z2005 u111 111) u119 119),Z3317⟩,⟨Z378,Z1288,(R (R Z2217 u111 111) u123 123),Z3603⟩,⟨(R u29 (R u15 Z630 15) 29),(R (R (R u29 Z1470 29) u31 31) u61 61),Z2604,Z3810⟩,⟨Z922,Z1789,(R Z2884 u55 55),(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4104 u109 109),(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1179 u95 95) u119 119),(R u112 Z2046 112),Z3385⟩,⟨(R u1 Z411 1),(R u82 Z1332 82),Z2257,Z3654⟩,⟨Z718,(R u126 Z1545 126),Z2654,Z3858⟩,⟨Z962,(R u98 Z1826 98),Z2965,Z3981⟩⟩,⟨⟨⟨Z262,(R (R Z4128 u109 109) u117 117),Z262,Z262⟩,Z1202,Z2094,Z3489⟩,⟨Z504,(R (R Z1393 u95 95) u123 123),(R u126 (R u112 Z2369 112) 126),Z3721⟩,⟨Z777,Z1649,(R Z2696 u114 114),Z3891⟩,⟨(R u82 Z998 82),Z1877,Z3089,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4038,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1081 18),(R u98 Z1950 98),(R u126 (R u125 Z3212 125) 126)⟩,⟨Z329,Z1233,Z2170,Z3575⟩,⟨(R (R Z561 u76 76) u79 79),Z1427,Z2488,Z3791⟩,⟨(R u82 (R u65 Z859 65) 82),Z1763,Z2870,(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4075,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1132,(R (R Z2010 u111 111) u119 119),Z3325⟩,⟨Z387,(R u18 Z1297 18),Z2223,Z3618⟩,⟨(R u29 (R u15 Z634 15) 29),(R u29 Z1501 29),(R (R Z2619 u55 55) u59 59),Z3826⟩,⟨Z935,(R Z1794 u97 97),Z2904,Z3944⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4110,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1184,(R u112 Z2054 112),Z3408⟩,⟨(R u1 Z421 1),Z1344,Z2281,Z3682⟩,⟨Z722,Z1617,Z2671,Z3864⟩,⟨Z966,(R u98 Z1837 98),(R Z2990 u62 62),Z3987⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4141,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1212,Z2117,Z3496⟩,⟨(R u15 Z517 15),Z1399,(R u126 Z2375 126),Z3737⟩,⟨(R u15 Z782 15),(R (R Z1656 u95 95) u128 128),Z2710,Z3899⟩,⟨(R u82 Z1010 82),(R (R (R Z1903 u97 97) u109 109) u117 117),(R Z3094 u59 59),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4044,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1089 18),Z1971,(R u126 Z3222 126)⟩,⟨Z342,(R u29 Z1242 29),Z2185,Z3582⟩,⟨Z588,(R Z1441 u76 76),Z2513,Z3799⟩,⟨(R u18 (R Z900 u2 2) 18),Z1768,Z2874,(R Z3928 u76 76)⟩⟩,⟨⟨⟨Z159,Z4081,Z159,Z159⟩,(R (R Z1153 u31 31) u55 55),Z2027,Z3333⟩,⟨Z394,(R u18 Z1306 18),Z2232,Z3633⟩,⟨Z671,(R u29 Z1508 29),(R (R Z2642 u119 119) u123 123),Z3837⟩,⟨Z940,(R u34 Z1800 34),(R (R Z2910 u119 119) u128 128),Z3950⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4116,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1189,Z2064,Z3458⟩,⟨Z429,(R (R Z1366 u31 31) u59 59),(R Z2300 u61 61),Z3688⟩,⟨(R u15 Z729 15),(R Z1627 u31 31),Z2680,Z3880⟩,⟨(R u18 Z972 18),Z1852,(R u126 Z3010 126),Z3995⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4149,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1217,(R u34 Z2131 34),Z3521⟩,⟨Z522,Z1404,(R u63 Z2399 63),Z3742⟩,⟨Z789,(R u34 (R u1 Z1668 1) 34),(R (R Z2724 u55 55) u61 61),Z3906⟩,⟨(R u29 Z1025 29),(R u34 Z1910 34),Z3112,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4028,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1046,(R u98 Z1932 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z310,(R Z4158 u117 117),Z310,Z310⟩,Z1225,(R u98 Z2151 98),Z3542⟩,⟨(R u15 Z530 15),Z1413,(R u112 Z2476 112),Z3771⟩,⟨(R u112 Z819 112),(R u98 Z1739 98),(R Z2779 u62 62),(R Z3913 u117 117)⟩⟩,⟨⟨⟨Z113,Z4065,Z113,Z113⟩,(R u82 Z1113 82),Z1985,(R u63 Z3271 63)⟩,⟨Z374,Z1264,Z2200,Z3595⟩,⟨(R u29 (R u15 Z621 15) 29),(R u29 Z1455 29),(R u34 (R u18 Z2560 18) 34),Z3806⟩,⟨(R u82 Z910 82),Z1778,(R Z2881 u55 55),(R (R Z3935 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4097 u121 121),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1161,(R u112 Z2042 112),Z3343⟩,⟨Z404,(R u82 Z1325 82),Z2252,Z3642⟩,⟨Z705,Z1540,Z2647,Z3848⟩,⟨Z952,(R u34 Z1811 34),(R (R Z2934 u59 59) u61 61),Z3957⟩⟩,⟨⟨⟨Z244,Z4122,Z244,Z244⟩,Z1199,Z2077,Z3465⟩,⟨Z460,(R (R Z1389 u95 95) u123 123),(R (R Z2355 u48 48) u62 62),Z3716⟩,⟨(R (R u15 Z748 15) u31 31),Z1643,Z2692,Z3885⟩,⟨(R u18 Z983 18),Z1868,Z3086,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4032,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1075 u93 93) u117 117),(R u98 Z1943 98),(R u126 (R u125 Z3209 125) 126)⟩,⟨⟨(R u15 Z318 15),Z4163,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1229,(R u98 Z2158 98),Z3569⟩,⟨Z558,Z1421,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3786⟩,⟨(R u18 (R u1 Z836 1) 18),Z1752,(R u126 Z2799 126),(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4071,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1126,(R Z2006 u111 111),Z3318⟩,⟨Z382,(R u18 Z1290 18),(R (R Z2219 u111 111) u123 123),Z3613⟩,⟨(R u15 Z631 15),(R (R (R u29 Z1471 29) u31 31) u61 61),Z2610,Z3813⟩,⟨Z924,Z1790,Z2897,Z3941⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4106,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1180 u95 95) u119 119),Z2047,Z3395⟩,⟨(R u1 Z414 1),Z1337,(R u112 Z2261 112),Z3668⟩,⟨Z719,(R u126 Z1546 126),Z2656,Z3860⟩,⟨Z963,(R u98 Z1827 98),Z2968,Z3982⟩⟩,⟨⟨⟨Z275,(R Z4129 u109 109),Z275,Z275⟩,Z1205,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3491⟩,⟨Z512,Z1394,(R u112 Z2370 112),Z3722⟩,⟨(R u15 Z778 15),(R Z1653 u95 95),(R Z2697 u114 114),(R Z3895 u76 76)⟩,⟨(R u82 Z1000 82),Z1882,Z3091,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4039,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1082 18),Z1955,(R u126 (R u125 Z3213 125) 126)⟩,⟨Z330,Z1234,Z2172,Z3577⟩,⟨(R (R Z563 u76 76) u79 79),Z1429,Z2499,Z3792⟩,⟨(R u82 (R u65 Z862 65) 82),Z1764,Z2871,(R Z3923 u76 76)⟩⟩,⟨⟨⟨Z139,(R Z4076 u121 121),Z139,Z139⟩,Z1135,Z2011,Z3327⟩,⟨Z388,(R u18 Z1299 18),Z2226,Z3619⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R u29 Z1502 29),(R (R Z2620 u55 55) u59 59),Z3829⟩,⟨Z936,(R Z1795 u97 97),(R (R Z2906 u119 119) u128 128),Z3946⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4111 u121 121),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1185,(R u112 Z2055 112),Z3432⟩,⟨(R u1 Z423 1),Z1349,Z2294,Z3683⟩,⟨Z723,Z1618,Z2673,Z3866⟩,⟨Z967,(R u98 Z1839 98),(R Z2991 u62 62),Z3988⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4143 u117 117),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1213,(R u34 Z2122 34),Z3498⟩,⟨(R u15 Z518 15),Z1400,(R u63 Z2394 63),Z3738⟩,⟨(R u15 Z783 15),(R (R Z1657 u95 95) u128 128),Z2719,Z3900⟩,⟨(R u82 Z1011 82),(R (R (R Z1904 u97 97) u109 109) u117 117),(R Z3095 u59 59),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4045 u117 117),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1094 18),(R Z1979 u55 55),(R (R u126 Z3229 126) u128 128)⟩,⟨Z345,(R u29 Z1247 29),(R Z2191 u59 59),Z3589⟩,⟨Z590,(R Z1444 u76 76),(R (R (R Z2538 u97 97) u114 114) u121 121),Z3800⟩,⟨(R u82 Z902 82),Z1769,Z2876,(R Z3929 u76 76)⟩⟩,⟨⟨⟨Z173,(R Z4083 u109 109),Z173,Z173⟩,(R (R Z1154 u31 31) u55 55),Z2030,Z3335⟩,⟨Z395,Z1311,Z2233,Z3635⟩,⟨Z691,Z1512,(R Z2643 u119 119),Z3840⟩,⟨Z941,(R u34 Z1801 34),(R Z2911 u128 128),(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4118,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1190,Z2065,Z3460⟩,⟨(R u65 Z446 65),(R (R Z1367 u31 31) u59 59),(R Z2302 u61 61),Z3690⟩,⟨(R u15 Z735 15),(R Z1628 u31 31),Z2681,Z3881⟩,⟨(R u18 Z973 18),Z1854,(R (R Z3015 u114 114) u121 121),Z3996⟩⟩,⟨⟨⟨(R u15 Z305 15),(R Z4153 u117 117),(R u15 Z305 15),(R u15 Z305 15)⟩,Z1218,(R u34 Z2132 34),Z3536⟩,⟨(R u15 Z524 15),Z1406,(R u63 (R u15 Z2401 15) 63),Z3745⟩,⟨Z791,(R u34 (R u1 Z1669 1) 34),(R (R Z2726 u55 55) u61 61),Z3907⟩,⟨(R u29 Z1032 29),(R u34 Z1911 34),Z3113,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4029 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1052,(R u98 Z1936 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u15 Z314 15),(R (R Z4159 u117 117) u121 121),(R u15 Z314 15),(R u15 Z314 15)⟩,Z1226,(R u98 Z2152 98),Z3543⟩,⟨(R u15 Z531 15),Z1414,(R u112 Z2479 112),Z3773⟩,⟨(R u112 Z823 112),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u126 Z2793 126),Z3914⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4067,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1114 82),Z1991,(R u63 Z3273 63)⟩,⟨Z375,(R (R Z1283 u93 93) u121 121),Z2205,Z3596⟩,⟨(R u15 Z622 15),(R (R u29 Z1468 29) u31 31),(R u34 (R u18 Z2561 18) 34),Z3808⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1779,(R Z2882 u55 55),(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4099,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1176 u95 95),Z2043,Z3363⟩,⟨Z405,(R u82 Z1328 82),(R u112 Z2254 112),Z3644⟩,⟨Z706,(R u126 Z1541 126),Z2652,Z3849⟩,⟨Z960,(R u34 Z1812 34),(R (R Z2935 u59 59) u61 61),(R Z3958 u121 121)⟩⟩,⟨⟨⟨Z249,(R Z4125 u109 109),Z249,Z249⟩,Z1200,Z2083,Z3467⟩,⟨Z471,(R (R Z1390 u95 95) u123 123),(R u126 (R u112 Z2367 112) 126),Z3718⟩,⟨(R (R u15 Z749 15) u31 31),Z1644,Z2693,Z3886⟩,⟨(R u18 Z985 18),Z1872,Z3087,(R Z4007 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4035,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1076,(R u98 Z1944 98),(R u126 (R u125 Z3210 125) 126)⟩,⟨⟨(R u15 Z320 15),(R Z4165 u121 121),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1231,(R u98 Z2160 98),Z3572⟩,⟨(R (R Z559 u76 76) u79 79),Z1424,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3787⟩,⟨(R u18 (R u1 Z838 1) 18),Z1754,(R (R Z2802 u114 114) u117 117),(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4073,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1129,(R (R Z2008 u111 111) u119 119),Z3319⟩,⟨Z383,(R u18 Z1293 18),(R (R Z2221 u111 111) u123 123),Z3614⟩,⟨(R u29 (R u15 Z632 15) 29),(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3817⟩,⟨Z926,Z1791,Z2898,Z3942⟩⟩,⟨⟨⟨Z218,Z4108,Z218,Z218⟩,(R (R Z1181 u95 95) u119 119),(R u112 Z2051 112),Z3403⟩,⟨(R u1 Z417 1),Z1341,(R u112 Z2266 112),Z3670⟩,⟨Z720,(R Z1547 u93 93),Z2664,Z3861⟩,⟨Z964,(R u98 Z1828 98),Z2969,Z3983⟩⟩,⟨⟨⟨Z287,(R (R Z4130 u109 109) u121 121),Z287,Z287⟩,Z1210,(R (R Z2112 u97 97) u109 109),Z3493⟩,⟨(R u15 Z513 15),Z1395,(R u126 (R u112 Z2371 112) 126),Z3724⟩,⟨(R u15 Z779 15),(R (R Z1654 u95 95) u128 128),(R Z2699 u114 114),Z3896⟩,⟨(R u82 Z1007 82),(R (R (R Z1899 u97 97) u109 109) u117 117),(R Z3092 u59 59),(R Z4011 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4040 u109 109),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1083 18),Z1958,(R u126 Z3220 126)⟩,⟨Z333,Z1235,Z2174,Z3578⟩,⟨Z586,Z1433,Z2511,Z3794⟩,⟨(R u82 (R u65 Z864 65) 82),Z1765,Z2872,(R Z3925 u76 76)⟩⟩,⟨⟨⟨Z146,Z4077,Z146,Z146⟩,Z1141,Z2018,Z3328⟩,⟨Z389,(R u18 Z1303 18),Z2227,Z3620⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R u29 Z1503 29),Z2630,Z3830⟩,⟨Z937,(R Z1796 u97 97),(R (R Z2907 u119 119) u128 128),Z3947⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4112,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1187,(R u112 Z2057 112),Z3434⟩,⟨(R u1 Z424 1),(R (R Z1363 u31 31) u59 59),(R Z2297 u61 61),Z3684⟩,⟨(R u15 Z725 15),Z1621,Z2678,Z3868⟩,⟨Z970,(R u98 Z1840 98),(R u126 Z3003 126),Z3993⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4145,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1215,(R u34 Z2125 34),Z3500⟩,⟨(R u15 Z519 15),Z1401,(R u63 Z2396 63),Z3739⟩,⟨(R u15 Z785 15),(R u34 (R u1 Z1663 1) 34),(R (R Z2721 u55 55) u61 61),Z3901⟩,⟨Z1021,Z1905,(R Z3096 u59 59),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4046,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1103 82),(R Z1982 u55 55),(R u63 Z3235 63)⟩,⟨(R Z347 u79 79),(R u29 Z1248 29),(R Z2193 u59 59),Z3591⟩,⟨Z618,(R Z1446 u76 76),(R (R (R (R Z2539 u97 97) u114 114) u117 117) u121 121),Z3801⟩,⟨(R u82 Z903 82),Z1770,Z2877,(R (R Z3930 u76 76) u109 109)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4091,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R (R Z1155 u31 31) u55 55),(R Z2032 u48 48),Z3337⟩,⟨Z399,(R u82 Z1316 82),Z2239,Z3637⟩,⟨Z693,(R Z1526 u62 62),(R Z2644 u123 123),Z3841⟩,⟨Z948,(R u34 Z1802 34),Z2922,Z3953⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4119 u117 117),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1191,Z2067,Z3462⟩,⟨(R u65 Z447 65),Z1375,Z2329,Z3694⟩,⟨(R (R u15 Z745 15) u31 31),(R Z1629 u31 31),Z2682,Z3882⟩,⟨(R u18 Z974 18),Z1860,Z3071,(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z307,Z4154,Z307,Z307⟩,Z1222,(R u34 Z2134 34),Z3538⟩,⟨(R u15 Z525 15),Z1407,(R u63 (R u15 Z2402 15) 63),Z3756⟩,⟨Z794,(R u34 (R Z1729 u2 2) 34),Z2753,(R Z3908 u109 109)⟩,⟨(R u29 Z1037 29),(R u34 Z1916 34),Z3117,Z4023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
