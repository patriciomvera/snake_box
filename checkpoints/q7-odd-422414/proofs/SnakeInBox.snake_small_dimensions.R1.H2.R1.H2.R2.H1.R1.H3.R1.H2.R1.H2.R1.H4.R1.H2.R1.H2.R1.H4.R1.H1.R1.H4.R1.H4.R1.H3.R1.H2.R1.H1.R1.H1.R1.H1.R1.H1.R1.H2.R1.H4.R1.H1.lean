import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2574829 : Store4 := (node (node (node (node (node (lf 155655) (lf 62125695688721) (lf 15101321423) (lf 11677491246)) (node (lf 927837190414786694) (lf 103916399648939) (lf 1062978719843958954) (lf 128656685744206)) (node (lf 121508719730837) (lf 56630687948871) (lf 68726792364093) (lf 121508719730837)) (node (lf 11745419399) (lf 114912858284177) (lf 113259898847256) (lf 11745419399))) (node (node (lf 13355835527) (lf 11289920812058490978322) (lf 1013430876934635680) (lf 113262180548666)) (node (lf 5570453523) (lf 106115557187757) (lf 16040911055) (lf 1876058)) (node (lf 35736342749201) (lf 14027399305) (lf 3195173) (lf 35736342749201)) (node (lf 1908905) (lf 14295916693) (lf 13087506460) (lf 1908905))) (node (node (lf 10403029131) (lf 12148170901) (lf 7047274567) (lf 123158187999296)) (node (lf 954862087519248530) (lf 9298023808194401697964) (lf 133605831098546) (lf 917605)) (node (lf 123705863938193) (lf 14832771277) (lf 3342709) (lf 123705863938193)) (node (lf 8633913990596238000266) (lf 48934106505241) (lf 548894) (lf 8633913990596238000266))) (node (node (lf 918828892453707914) (lf 1581209) (lf 1049465172316979368) (lf 15435874371)) (node (lf 50031738724379) (lf 811075) (lf 9298262528114529304756) (lf 16241279088)) (node (lf 1384611) (lf 8781650092566125297862) (lf 123154966773776) (lf 1384611)) (node (lf 216198623455920142) (lf 53332555817045) (lf 1597603) (lf 216198623455920142)))) (node (node (node (lf 1597575) (lf 106114751783085) (lf 53332488683552) (lf 11677679662)) (node (lf 97316511015053) (lf 103366643826842) (lf 68727060930637) (lf 138552290541646)) (node (lf 8117414157133615939732) (lf 127007486173319) (lf 68726725247036) (lf 8117414157133615939732)) (node (lf 8486285992611741450374) (lf 941365585509941392) (lf 15369175064) (lf 8486285992611741450374))) (node (node (lf 7305658333200028598407) (lf 133603213615283) (lf 133606435250403) (lf 15369453626)) (node (lf 14161191059) (lf 139100906021045) (lf 62129655578704) (lf 16241279066)) (node (lf 35736342732825) (lf 1663051) (lf 3162419) (lf 35736342732825)) (node (lf 102816082665643) (lf 14832803989) (lf 123155772080156) (lf 102816082665643))) (node (node (lf 11476787339) (lf 2007221) (lf 131407143526567) (lf 12885819456)) (node (lf 83573018345606) (lf 9298023808193998979228) (lf 68727597867061) (lf 16644874360)) (node (lf 123708011454609) (lf 14832738445) (lf 3219847) (lf 123708011454609)) (node (lf 12684992683) (lf 123709622493337) (lf 737310) (lf 12684992683))) (node (node (lf 43433863553039) (lf 2039961) (lf 59380809351242) (lf 917571)) (node (lf 85772310036618) (lf 1859779) (lf 991319) (lf 138554706460786)) (node (lf 1482921) (lf 8781650092566125265038) (lf 9664593936) (lf 1482921)) (node (lf 25841342136334) (lf 68725718605853) (lf 1335386) (lf 25841342136334)))) (node (node (node (lf 1335443) (lf 106114751783057) (lf 123710025212113) (lf 128654538260526)) (node (lf 114910844559501) (lf 35738222026805) (lf 130307900154029) (lf 1876054)) (node (lf 1318945) (lf 5973352521) (lf 139104597409980) (lf 1318945)) (node (lf 11879653543) (lf 133604958691475) (lf 133051108442136) (lf 11879653543))) (node (node (lf 110511187370119) (lf 16308920467) (lf 827491) (lf 133053390143546)) (node (lf 12013756563) (lf 106115557138589) (lf 1990771) (lf 126458870415456)) (node (lf 35736342700049) (lf 129206509461643) (lf 3227973) (lf 35736342700049)) (node (lf 129205167038635) (lf 5839151175) (lf 10469900316) (lf 129205167038635))) (node (node (lf 13624500363) (lf 1466519) (lf 1071984270166769830) (lf 13826023502)) (node (lf 10268893321) (lf 35738154827808) (lf 136905641320629) (lf 15435956326)) (node (lf 319523) (lf 43985767317518) (lf 10939924496) (lf 319523)) (node (lf 11879686285) (lf 136904298930329) (lf 15704342558) (lf 11879686285))) (node (node (lf 96216999387271) (lf 12953395353) (lf 131407546245347) (lf 16644595832)) (node (lf 1286173) (lf 1679561) (lf 1684412238985478230) (lf 1286173)) (node (lf 1876149) (lf 53331750412305) (lf 85772107743256) (lf 1876149)) (node (lf 1071953480082866318) (lf 123709890928797) (lf 1335408) (lf 1071953480082866318)))) (node (node (node (lf 10134560903) (lf 864788446912544912) (lf 1013431976714764496) (lf 138550143057966)) (node (lf 7674638256168252850316) (lf 68723570860085) (lf 1135037413527748780) (lf 16241279062)) (node (lf 53328528793629) (lf 15638012103) (lf 1958111) (lf 53328528793629)) (node (lf 1450153) (lf 7852466261) (lf 10940022812) (lf 1450153))) (node (node (lf 756688309946753158) (lf 7852171315) (lf 1908965) (lf 13087801408)) (node (lf 99516339626131) (lf 139101174472861) (lf 134156727894226) (lf 136354475212896)) (node (lf 88521223381137) (lf 14027432139) (lf 3318163) (lf 88521223381137)) (node (lf 129204361715851) (lf 48934106603545) (lf 1335326) (lf 129204361715851))) (node (node (lf 95118293082253) (lf 1581237) (lf 66528037642313) (lf 1597530)) (node (lf 7969714099905612644488) (lf 106115489988768) (lf 139104933028021) (lf 15704391786)) (node (lf 1400995) (lf 114912858300559) (lf 13087408144) (lf 1400995)) (node (lf 15906218125) (lf 50583642456090) (lf 16912449566) (lf 15906218125))) (node (node (lf 113811198697607) (lf 32989308665898) (lf 131407411962027) (lf 13825163342)) (node (lf 103914386186381) (lf 1876173) (lf 16712114393) (lf 103914386186381)) (node (lf 11745435815) (lf 62128917192721) (lf 102264782405656) (lf 11745435815)) (node (lf 35737416622125) (lf 139103053717661) (lf 16912449571) (lf 35737416622125))))) (node (node (node (node (lf 1138823) (lf 62126769446957) (lf 15034212558) (lf 13087653934)) (node (lf 927837190347636870) (lf 102816351084699) (lf 1071985919098699946) (lf 13825343566)) (node (lf 121508719730829) (lf 127007486189767) (lf 68727262249052) (lf 121508719730829)) (node (lf 15503581351) (lf 123709085573265) (lf 10201251864) (lf 15503581351))) (node (node (lf 11208417415) (lf 12550840499) (lf 1859683) (lf 12482953274)) (node (lf 10134659219) (lf 106115557187741) (lf 16040911023) (lf 15435874394)) (node (lf 53328528793617) (lf 15638143177) (lf 3309861) (lf 53328528793617)) (node (lf 15637749897) (lf 14832836821) (lf 113260167282716) (lf 15637749897))) (node (node (lf 11476770955) (lf 16443154611) (lf 7047274535) (lf 15369502784)) (node (lf 47830836387863) (lf 9298023808194401697948) (lf 2007157) (lf 1876080)) (node (lf 123708011454621) (lf 15906513101) (lf 3252619) (lf 123708011454621)) (node (lf 8633913991695749628042) (lf 66526426882073) (lf 1597470) (lf 8633913991695749628042))) (node (node (lf 1171471) (lf 2040001) (lf 1117020815994978472) (lf 15436636262)) (node (lf 50031738740763) (lf 1630403) (lf 9298276040562678857908) (lf 16643981424)) (node (lf 1417379) (lf 8191291231262545068174) (lf 15369109520) (lf 1417379)) (node (lf 26391433527334) (lf 53332555817037) (lf 13825761358) (lf 26391433527334)))) (node (node (node (lf 1204363) (lf 97318524526737) (lf 53332488618016) (lf 123156980039726)) (node (lf 114908697059469) (lf 103366643761306) (lf 68727060930605) (lf 737366)) (node (lf 8117414157133615939724) (lf 927851487757353094) (lf 139104664527069) (lf 8117414157133615939724)) (node (lf 3288670247) (lf 1008921229187940496) (lf 126454038577176) (lf 3288670247))) (node (node (lf 1122313) (lf 133602810945683) (lf 8634112179769926238370) (lf 126456320278586)) (node (lf 10403111059) (lf 103916399599773) (lf 62129655578672) (lf 16643981402)) (node (lf 53328528777241) (lf 58829979639883) (lf 3277107) (lf 53328528777241)) (node (lf 96218878664843) (lf 16443416725) (lf 15369207836) (lf 96218878664843))) (node (node (lf 13624270987) (lf 12685058197) (lf 127008828350631) (lf 133053792796736)) (node (lf 1253401) (lf 1581121) (lf 112434528969722038816768052) (lf 16912449637)) (node (lf 864779649611399312) (lf 15906480269) (lf 83572547584016) (lf 864779649611399312)) (node (lf 11611234445) (lf 136903762026649) (lf 15033171998) (lf 11611234445))) (node (node (lf 43433863667727) (lf 12953493657) (lf 59380809351210) (lf 1597552)) (node (lf 102265051635858) (lf 11953940565911115726914) (lf 942183) (lf 138555109113976)) (node (lf 1876137) (lf 8781650092016033906830) (lf 133050571571216) (lf 1876137)) (node (lf 97318524510351) (lf 68725987057693) (lf 15033720928) (lf 97318524510351)))) (node (node (node (lf 1597587) (lf 106114751766673) (lf 123710025212065) (lf 11677859886)) (node (lf 6493974569610265067656) (lf 35738222026797) (lf 139104127393965) (lf 15435874390)) (node (lf 18144022470681) (lf 5436416009) (lf 139104597278908) (lf 18144022470681)) (node (lf 1384615) (lf 116562394103954) (lf 136349643374616) (lf 1384615))) (node (node (lf 92919001391241) (lf 133603213598867) (lf 893029) (lf 136351925076026)) (node (lf 14161240211) (lf 139101174472885) (lf 64329148424243) (lf 128657893703776)) (node (lf 53328528744465) (lf 927853687049044106) (lf 3293509) (lf 53328528744465)) (node (lf 129204227498123) (lf 396364601467912214) (lf 133051376877596) (lf 129204227498123))) (node (node (lf 86321394720907) (lf 1368215) (lf 1071983720075411622) (lf 704579)) (node (lf 14563877013) (lf 4362469408) (lf 139104664576213) (lf 133056342933606)) (node (lf 417827) (lf 43985767284750) (lf 95667175669776) (lf 417827)) (node (lf 15906250925) (lf 136903761928345) (lf 917534) (lf 15906250925))) (node (node (lf 113809185431687) (lf 16711688361) (lf 130307900334283) (lf 16912449603)) (node (lf 103914654638235) (lf 1745097) (lf 2039929) (lf 103914654638235)) (node (lf 1026919682631073954) (lf 62127843434513) (lf 10200793112) (lf 1026919682631073954)) (node (lf 1071953480082833550) (lf 139103322218701) (lf 16241680498) (lf 1071953480082833550)))) (node (node (node (lf 11208302727) (lf 864788446912512144) (lf 1013431976714764448) (lf 105565599039546)) (node (lf 7674638256168252850312) (lf 68723570860061) (lf 16040943847) (lf 16643981398)) (node (lf 18144022437905) (lf 13490512009) (lf 1949918) (lf 18144022437905)) (node (lf 11879653513) (lf 14564368595) (lf 95667980976156) (lf 11879653513))) (node (node (lf 900812294115631238) (lf 7852236853) (lf 1941733) (lf 113262583201856)) (node (lf 99516339658901) (lf 139100905971869) (lf 134156727894194) (lf 138553498501216)) (node (lf 106113677893785) (lf 14832738507) (lf 3260771) (lf 106113677893785)) (node (lf 129205167022219) (lf 53332287348809) (lf 11677319198) (lf 129205167022219))) (node (node (lf 112710479126669) (lf 1482905) (lf 136904835915977) (lf 15033172035)) (node (lf 1269787) (lf 581699) (lf 139104664330421) (lf 133056611369066)) (node (lf 1466531) (lf 122609439695047) (lf 113259361976336) (lf 1466531)) (node (lf 8707709976289488486540) (lf 50583642390554) (lf 11678277678) (lf 8707709976289488486540))) (node (node (lf 783705509597364358) (lf 32989308665882) (lf 1071986469458690250) (lf 13825253454)) (node (lf 121506572230797) (lf 1876181) (lf 16712016089) (lf 121506572230797)) (node (lf 96218610196615) (lf 123709085573325) (lf 105563317338136) (lf 96218610196615)) (node (lf 35737416622121) (lf 139103053652125) (lf 16912769148) (lf 35737416622121))))) (node (node (node (node (lf 1204359) (lf 62126769446953) (lf 1843297) (lf 113261375242286)) (node (lf 2951695242168969052168) (lf 846779546229620890) (lf 1941613) (lf 133054732320846)) (node (lf 6936696433977169445004) (lf 113812943986823) (lf 68727262249020) (lf 6936696433977169445004)) (node (lf 127005338427527) (lf 123709085556881) (lf 10201284632) (lf 127005338427527))) (node (node (lf 13355901063) (lf 16308936883) (lf 63229100089443) (lf 12482986042)) (node (lf 10403094675) (lf 139101174472891) (lf 16040714415) (lf 15704342618)) (node (lf 53330676293663) (lf 15638012041) (lf 3326245) (lf 53330676293663)) (node (lf 1400875) (lf 16443449557) (lf 10469687324) (lf 1400875))) (node (node (lf 13624254603) (lf 1548469) (lf 131407277777123) (lf 126456722931776)) (node (lf 10268893331) (lf 9298023808194401632412) (lf 68727597867123) (lf 16242221170)) (node (lf 106113677861009) (lf 14027432077) (lf 3342711) (lf 106113677861009)) (node (lf 4094042157) (lf 66526963769369) (lf 13825064990) (lf 4094042157))) (node (node (lf 25840603766799) (lf 1384601) (lf 1925227) (lf 15704342595)) (node (lf 102814874558611) (lf 1663171) (lf 991347) (lf 16912449648)) (node (lf 1482915) (lf 8781587041621250719886) (lf 126453501706256) (lf 1482915)) (node (lf 26391433527310) (lf 68725987057755) (lf 704547) (lf 26391433527310)))) (node (node (node (lf 1335435) (lf 106114751783081) (lf 53332220182560) (lf 15369355310)) (node (lf 88520417992841) (lf 102816283967642) (lf 139104127639757) (lf 15033172054)) (node (lf 8117414155484147122316) (lf 1035937878814244998) (lf 139104664395965) (lf 8117414155484147122316)) (node (lf 3288670217) (lf 1728595) (lf 128653061865496) (lf 3288670217))) (node (node (lf 84122371432583) (lf 12550824083) (lf 8929260084949279064226) (lf 128655343566906)) (node (lf 12013723795) (lf 139100906021037) (lf 62129655382064) (lf 16912449626)) (node (lf 35736342732817) (lf 129206509478091) (lf 3326259) (lf 35736342732817)) (node (lf 129204361732267) (lf 5973401683) (lf 126454307012636) (lf 129204361732267))) (node (node (lf 11476885643) (lf 16443220149) (lf 1071984270166999238) (lf 136352327729216)) (node (lf 396334361072549896) (lf 4362567728) (lf 139104933028083) (lf 16913309820)) (node (lf 1008894837687255184) (lf 1695823) (lf 85771570872336) (lf 1008894837687255184)) (node (lf 15906218155) (lf 136904298930377) (lf 1875998) (lf 15906218155))) (node (node (lf 96216999387275) (lf 16711688373) (lf 59380809154602) (lf 16241942642)) (node (lf 102265051635850) (lf 1646787) (lf 942167) (lf 102265051635850)) (node (lf 1482925) (lf 1712209) (lf 136349106503696) (lf 1482925)) (node (lf 792729753094504590) (lf 105181121531399715324264476) (lf 15436374118) (lf 792729753094504590)))) (node (node (node (lf 873787397950750854) (lf 106114751733905) (lf 123710025179345) (lf 133052584837166)) (node (lf 7674566190327676371080) (lf 35738222026781) (lf 1135037413930598604) (lf 15704342614)) (node (lf 18144022470673) (lf 14027399367) (lf 139104060407996) (lf 18144022470673)) (node (lf 11342766217) (lf 133055068520594) (lf 138548666662936) (lf 11342766217))) (node (node (lf 110511187435657) (lf 8929061900174174208146) (lf 958565) (lf 138550948364346)) (node (lf 14161436819) (lf 106115557073053) (lf 134706483716275) (lf 15033303136)) (node (lf 53330676293657) (lf 1053954476615417994) (lf 3342661) (lf 53330676293657)) (node (lf 102816082649227) (lf 1777753) (lf 136349911810076) (lf 102816082649227))) (node (node (lf 95117487743115) (lf 12013854871) (lf 1908841) (lf 1597526)) (node (lf 10805780617) (lf 12953559217) (lf 139104664576181) (lf 136354877866086)) (node (lf 811043) (lf 43435675926542) (lf 102264245534736) (lf 811043)) (node (lf 12684992653) (lf 1008925627771322520) (lf 16241279006) (lf 12684992653))) (node (node (lf 113811198713999) (lf 1116998272785121432) (lf 130307900334251) (lf 16913031292)) (node (lf 121506840682651) (lf 1876169) (lf 66528238960728) (lf 121506840682651)) (node (lf 1368103) (lf 62128917192781) (lf 10939990040) (lf 1368103)) (node (lf 1071952929991475342) (lf 123709890863261) (lf 16643981347) (lf 1071952929991475342)))) (node (node (node (lf 10134610055) (lf 864788446778294416) (lf 1013431976714698912) (lf 12482797626)) (node (lf 7674638256168252833928) (lf 68723839311901) (lf 16040943823) (lf 16912449622)) (node (lf 35736342749209) (lf 14564335817) (lf 3350935) (lf 35736342749209)) (node (lf 15637815465) (lf 14832804051) (lf 102265050841116) (lf 15637815465))) (node (node (lf 900812294652502150) (lf 1482931) (lf 2007269) (lf 12885606464)) (node (lf 117108525703317) (lf 139100905906333) (lf 134156727763122) (lf 15436914790)) (node (lf 123705863938201) (lf 15906480331) (lf 3285391) (lf 123705863938201)) (node (lf 6862972516324592599178) (lf 66526963769431) (lf 12482723870) (lf 6862972516324592599178))) (node (node (lf 918820095555379338) (lf 2039989) (lf 136904835915945) (lf 15033983072)) (node (lf 32437673631771) (lf 614467) (lf 9298276040563618513076) (lf 136355146301546)) (node (lf 1859747) (lf 122609439694991) (lf 9664380944) (lf 1859747)) (node (lf 1433647) (lf 50033282596890) (lf 12483584058) (lf 1433647))) (node (node (lf 927820697673220230) (lf 32989308600346) (lf 1071986469458690218) (lf 15369617486)) (node (lf 121508719763613) (lf 1026937276964864194) (lf 136905574121688) (lf 121508719763613)) (node (lf 127005338443943) (lf 114912858316945) (lf 10201096216) (lf 127005338443943)) (node (lf 35737416622097) (lf 1008927826794610844) (lf 102266258800686) (lf 35737416622097))))) (node (node (node (node (lf 1335431) (lf 62126769446929) (lf 53332488683600) (lf 11677646894)) (node (lf 79724190736521) (lf 103366643826858) (lf 68727060930667) (lf 136353267253326)) (node (lf 8117288054694580748428) (lf 127007083520135) (lf 68727262117948) (lf 8117288054694580748428)) (node (lf 15503515783) (lf 123709085524113) (lf 123155503644696) (lf 15503515783))) (node (node (lf 13356032135) (lf 102816485367955) (lf 106994141352965631956762658) (lf 123157785346106)) (node (lf 12013707411) (lf 103916399665309) (lf 1076488969238724782) (lf 917594)) (node (lf 18143888220177) (lf 8560262142083443769480) (lf 3211559) (lf 18143888220177)) (node (lf 58827831894059) (lf 16443482325) (lf 10469720092) (lf 58827831894059))) (node (node (lf 10403045515) (lf 1482901) (lf 128108608643239) (lf 128655746220096)) (node (lf 10268893319) (lf 9298010295745849426076) (lf 68727597867093) (lf 16643981413)) (node (lf 123705863905425) (lf 15906611405) (lf 3187075) (lf 123705863905425)) (node (lf 11879686315) (lf 136904298930389) (lf 704542) (lf 11879686315))) (node (node (lf 43432789811215) (lf 2039977) (lf 59930564976683) (lf 15705071722)) (node (lf 102814874558603) (lf 1728707) (lf 991335) (lf 136355683172466)) (node (lf 1417385) (lf 8781650092566125297806) (lf 128652524994576) (lf 1417385)) (node (lf 26391433494542) (lf 53332555816989) (lf 1335382) (lf 26391433494542)))) (node (node (node (lf 1597579) (lf 97318524493969) (lf 123710025212121) (lf 126455514972206)) (node (lf 114908697059465) (lf 1548349) (lf 139104127639725) (lf 827478)) (node (lf 8117414157133615890572) (lf 1646665) (lf 139104597410012) (lf 8117414157133615890572)) (node (lf 7046832169) (lf 63228026216531) (lf 10201464856) (lf 7046832169))) (node (node (lf 110510650499207) (lf 16308986035) (lf 8929278099347788546210) (lf 12483166266)) (node (lf 14161207443) (lf 139100906021021) (lf 62129386946608) (lf 15369764960)) (node (lf 53330676293661) (lf 129206375243915) (lf 3350935) (lf 53330676293661)) (node (lf 102815948431499) (lf 5973401671) (lf 128653330300956) (lf 102815948431499))) (node (node (lf 13624369291) (lf 1466535) (lf 1071984270166999206) (lf 138551351017536)) (node (lf 10268893333) (lf 4362567712) (lf 136905641320661) (lf 128658296356966)) (node (lf 1008911880453030032) (lf 43985767317574) (lf 9663922192) (lf 1008911880453030032)) (node (lf 12685025453) (lf 123709622395033) (lf 15435874334) (lf 12685025453))) (node (node (lf 113809185431691) (lf 16711590041) (lf 58830449360938) (lf 16643981379)) (node (lf 102264984453258) (lf 1745091) (lf 843863) (lf 102264984453258)) (node (lf 1876141) (lf 62128917192783) (lf 138548129792016) (lf 1876141)) (node (lf 1071953480082866342) (lf 139103322218709) (lf 15704809578) (lf 1071953480082866342)))) (node (node (node (lf 9597689991) (lf 864788446912544936) (lf 123710025113761) (lf 136351119769646)) (node (lf 7674638247921714299016) (lf 68723839311931) (lf 1067481769849749676) (lf 917590)) (node (lf 35736342749213) (lf 14564270279) (lf 1139544861982818492) (lf 35736342749213)) (node (lf 15637749927) (lf 7852433491) (lf 10469228572) (lf 15637749927))) (node (node (lf 110512261243017) (lf 4094074931) (lf 1876195) (lf 12885450816)) (node (lf 86321931657363) (lf 139101174472877) (lf 134706483585203) (lf 133055940280416)) (node (lf 53330676293649) (lf 6241755211) (lf 3244381) (lf 53330676293649)) (node (lf 129205167055019) (lf 53332287348821) (lf 138548935098396) (lf 129205167055019))) (node (node (lf 95118293049483) (lf 11946737814) (lf 66528037642343) (lf 737347)) (node (lf 14563877001) (lf 12953559201) (lf 139104933028053) (lf 138553901154406)) (node (lf 1368227) (lf 114912858300615) (lf 105562780467216) (lf 1368227)) (node (lf 15906349229) (lf 50583642456138) (lf 16643981342) (lf 15906349229))) (node (node (lf 113811198697611) (lf 1531963) (lf 130307900137643) (lf 13825130574)) (node (lf 121506572230805) (lf 1745101) (lf 16712114409) (lf 121506572230805)) (node (lf 10847144904496058220550) (lf 62128917192777) (lf 95667712540696) (lf 10847144904496058220550)) (node (lf 1450033) (lf 139103322218653) (lf 16644333688) (lf 1450033)))) (node (node (node (lf 11208351879) (lf 1466419) (lf 1013431976446263456) (lf 13087752250)) (node (lf 1204243) (lf 106115557187765) (lf 16040943791) (lf 15033172058)) (node (lf 53328528793625) (lf 15638077641) (lf 3178789) (lf 53328528793625)) (node (lf 1384585) (lf 16443416787) (lf 105563585773596) (lf 1384585))) (node (node (lf 9597722763) (lf 12685058227) (lf 1892455) (lf 12885639232)) (node (lf 954862087250813074) (lf 7084401006900703232156) (lf 1099011914909499570) (lf 15705350250)) (node (lf 106113677893777) (lf 13758980237) (lf 3309941) (lf 106113677893777)) (node (lf 8633859947400709554314) (lf 53332287348761) (lf 12885426206) (lf 8633859947400709554314))) (node (node (lf 918828891648401546) (lf 1581225) (lf 136904835670185) (lf 1876163)) (node (lf 50029859676187) (lf 680003) (lf 9150688575524852891828) (lf 138554169589866)) (node (lf 10773348927599370633250) (lf 122609439662223) (lf 9664413712) (lf 10773348927599370633250)) (node (lf 26941189349391) (lf 1810525) (lf 12886237248) (lf 26941189349391))) (node (node (lf 927837190414786698) (lf 32438948806682) (lf 1071986469458493610) (lf 126457662455886)) (node (lf 121506572181645) (lf 1630279) (lf 2072701) (lf 121506572181645)) (node (lf 15503532199) (lf 123709085573321) (lf 13087473688) (lf 15503532199)) (node (lf 62126769446959) (lf 1135028616360984732) (lf 105564793733166) (lf 62126769446959))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bb610082070bfd 0x1bb42a981ff0aad 0xdac18a83668ddf 0x1bce03281e48de3) (w 0xb4237ac1fd05a5 0xf142c746f7852a 0x1ea37cc6e30d6a 0x81c169407b8092)) (q (w 0x1bf6214844c8df7 0x159237fc1250819 0x95a380c6d106f2 0x8c400a47038326) (w 0xb94174847a8e0b 0x1c260cb84628e0f 0xe061be838105f9 0xa1a385c1b703e9))) (q (q (w 0x7fc169470d845e 0x1a9c1f385b08e1f 0x1c4e14a85b08e23 0x1c561bc81330819) (w 0x1c5e27384e90d25 0x1c5c36a84ef0d35 0x185c27486068e33 0x1c760d381e48e37)) (q (w 0x4842b0471f8b7a 0xef42064721824a 0x1c8e31186270c66 0x1c960ad82330029) (w 0x88428f85470a51 0xa5c166451f82be 0x151e12484e28a53 0x11fa00dc01b0079)))) (q (q (q (w 0x1442393c1f10096 0xb3a394c1c9039a 0x60c227472b852e 0x1cbe26684bc8e5b) (w 0xa8e32782a30c69 0xa8c15c82af0c35 0x19542f380148547 0x19642f480148e63)) (q (w 0x18e42ef80148bd3 0x17ac32e80148bbf 0x187c2ee80148bd7 0xbac28e85348bbb) (w 0xdfc17e47338a4a 0x106c20f83f307de 0xfcc1bd841c8e6b 0x1cd41e783c905fa))) (q (q (w 0xfbc17e47358802 0x74c16c473787e6 0x7ba39cc2b70a2a 0x129428d473b8306) (w 0x3b400580ea8e7b 0x18ec25285fe81d7 0x1cfe1bd82fc81db 0x143a3a0c21f04f5)) (q (w 0x1baa3a1c43b087a 0xb623a2c69d09d2 0x1d2615b87478412 0x1ae23a5c18304ad) (w 0x5ca3a6c68d09d2 0x14422f3c6910bce 0x5ca3a7c43b087a 0x18ca2fdc6cd0bf6))))) (q (q (q (q (w 0x175a3a8c62309d2 0x14923a9c5c709d2 0x7d228ec15f0a3a 0x93c00a8525808e) (w 0x6a414582870162 0x1d5e21e84ba8eab 0x1d66144804d050d 0x1d6e32684e50c95)) (q (w 0x1d7631e84ed0c95 0x11f23afc4cd0975 0x100428d47618852 0x1d9621484c08ec7) (w 0x3023b3c4cd09f9 0x40612583a90202 0x1a42125c2e30619 0x11423b4c6c909d2))) (q (q (w 0x7d23b5c1830946 0xc34028876d8306 0x1dc252836906ce 0xa5c14a85b68edf) (w 0x18ac14a85ac8ee3 0x166c14e86188ee7 0xb8c17484528eeb 0x6d4292828a8eef)) (q (w 0x180c00a45258a32 0x3dc06047798bb6 0x523bdc0a50752 0x3022f1c6510bc6) (w 0x10f425c42418482 0x55c0c4477d886e 0x13bc27586988313 0xa7c11182868eff)))) (q (q (q (w 0x181c1de86168f03 0x1aec1f4869e8f07 0x75c23f47858b52 0xd0c24c47878392) (w 0xbdc1c547898876 0xc241b4438b85e6 0x1e3614e82ce8f17 0x1e3e14d81a704f9)) (q (w 0x1e4602180490125 0x140a3c9c48708d5 0x8042564795890e 0x914144479786f2) (w 0xa6c2844799847a 0x1e760d281e88f37 0xa2414681c9037d 0x1e8624385088f3f))) (q (q (w 0x7023d1c02506d1 0x44416747a5838e 0xa3c16747a7851e 0x1eae0fb82d28f53) (w 0x1eb631981a70c2d 0x10b23d7c4850a11 0x120a216c15d086e 0x120a3d8c04d009e)) (q (w 0xb3a3d9c0490096 0x7fc25747b5852a 0x1ee610081e48f6f 0x7c23ddc3a509bd) (w 0x14523dec1c9039e 0x5643cf47bf874e 0x7f42b4479f851a 0x7740ff87c18c26)))))) (q (q (q (q (q (w 0x1f0637787c08f87 0x12b23e2c1a508d9 0x64c0c447c7890e 0x1f2614d859e8313) (w 0xbf23e5c1cf057d 0x59c13a47cd879a 0x1f4623f86468f9f 0x1f4e27e824909c1)) (q (w 0x8623eac23f057d 0x118210cc21b02ce 0x12a210dc4fd0342 0xdfc39f47d7890e) (w 0x15fc2ba801486ff 0x1cfe12282d88aeb 0x1f66251849f0855 0x1f4a0b0c1610029))) (q (q (w 0x12ea3edc4fd087a 0x8bc12b47dd8846 0x115e22b84ae8fbf 0xa323f0c20103cd) (w 0x1ccc0af47e3845e 0x1f96266850e8e67 0x10aa3f3c3e90a11 0xde4206442b886e)) (q (w 0x1fae1d384b88fd3 0x25a3f6c1a109f9 0x1d821a4c3410692 0xf7c20447618936) (w 0x1fc611784c08fdf 0x12e23f9c29704f5 0x37413e47f58852 0x9140eb81728fef)))) (q (q (q (w 0xe223fcc7ed0a1e 0xbcc20c841b0282 0x121c23447fb85ee 0x1ffe07183da8ffb) (w 0x20061e783c905f9 0xf6a3e6c3c70f99 0x11ba401c32b01be 0x93414348058656)) (q (w 0x4542b848078486 0x5c01e48098a96 0xb4a405c09d0132 0x8bc25d480d8dde) (w 0x204624784e2901f 0xe4c227824f0981 0x146418582f30632 0x133c23148138852))) (q (q (w 0x205412784ba902b 0xe4a40bc19705fa 0x20440b948198c06 0x206425c84c10486) (w 0x65c40b82f308b6 0x18342ed844d08a6 0x204621485190c06 0x204240bc3e50a05)) (q (w 0x11f4198832f1026 0x10a428c86030906 0xf9c204432f8016 0x204e08f85ba9023) (w 0x126230bc4e70c2d 0xcbc25c81b309a6 0x206617b860d0852 0x102240dc3c50811))))) (q (q (q (q (w 0x13bc307481d87ca 0x206640c881f8c0e 0x4942bb82610bfd 0x133c30b48139026) (w 0x182a410c60f0c2f 0x208e2008609102e 0x120c39281cd0379 0x12f2392c5190982)) (q (w 0x10a430782310c2e 0x180c40c80150e4a 0x208c19946178bb6 0x12e426184d30c32) (w 0x180c40c861708e6 0x166a239c2f7090a 0x14d41754617855e 0x1c96013844e8a6b))) (q (q (w 0x12640b38815089a 0xbdc21484b909a6 0x1464239881f1033 0x127428d44738c1a) (w 0x130c24288169047 0x4d416748178c32 0x12e4238851a904b 0xd3e180834e88e3)) (q (w 0x209e14d80e104f5 0x20a61b3802106c1 0x11c6239882108e1 0x1c12239c775059d) (w 0x120c226830b0662 0x10a40b381cd102a 0xbdc30184990936 0x176c306849b1032)))) (q (q (q (w 0x10a425c84d30982 0x130c281447188e2 0xd84414830c8eeb 0x20561b784ac861b) (w 0x12a240cc3b5080d 0xed4204482188aa 0x11740bf844e9057 0x90c0b984e3105b)) (q (w 0x10a424d84b90982 0xbf42468491103e 0x180c30685db08e2 0x20be07183d888e3) (w 0xf5a418c2690aed 0x1e0c20448338652 0x73419484828f07 0xe4c17b849907ae))) (q (q (w 0x114c0128256906b 0x20e624d851a906f 0x12440b9483b903e 0x20f61cf84d105fa) (w 0x134441fc2250975 0xe743fc85129083 0x123426682fd0736 0x20c61df88308ff3)) (q (w 0x205a298c53105d5 0x183430184710ff2 0x2d441a48178bb6 0x10a41c688170976) (w 0x18641f2881f0936 0x183430184710ff2 0x117441e48178bb6 0x2d418584bb089a))))))) (q (q (q (q (q (q (w 0x20d624d8429000a 0x120c1998003065d 0xe4c17b8499039a 0x205c3058401106a) (w 0x1fe440f849b0852 0x176c306860308e2 0xc2a238c6091076 0x1fe6226844f004e)) (q (w 0x114a40bc30908a5 0x1c6a384c44d0e12 0xf941eb447188e2 0x20661b78818906b) (w 0x9fa41ec3e50815 0x21162fe884381c6 0x12741bf832d0619 0x5042a9430d85fa))) (q (q (w 0xdb41b9841d108f 0xdcc42384209093 0x14cc175484786da 0x14ce1f2860885d7) (w 0x138a425c4230971 0x213625c84c10486 0x17f2427c06706a1 0x185e07180df0c2e)) (q (w 0xf6a428c06706a5 0x11cc2ff485381c2 0xbdc3fd83890292 0x11ce20d81110832) (w 0x11ec42ac0510665 0xfbc287485788fa 0xf94287861890b3 0xf7c205485b87be)))) (q (q (q (w 0x10741d1841e90bb 0x218639b850e90bf 0x1c2442a83090e09 0x130425c82f7099e) (w 0x7240de470580a2 0x176c38247098502 0x2112382c6030c1a 0x16ec22e81730362)) (q (w 0x182428a884d0ff2 0x1c1417e833b065a 0x87c0d286030c1a 0x14438484b90486) (w 0x10a4260849b08f6 0x176c238881f0ec2 0x1c1603385528bb7 0x6a216c2e90859))) (q (q (w 0x29c120401b832a 0x9060ae842a814f 0xe4a11ac15b0469 0x10f426f439385ce) (w 0x137e21e84e08857 0xc2a217c15d085d 0x5640de430b85c6 0x7060ac81c0837b)) (q (w 0xcca0dfc159037d 0xb9c1ca433385ca 0x137621e84dc872b 0x138a270c43d0a8d) (w 0x5640e144e3887a 0xcd617283348387 0x118224bc43b092d 0x10e423144618872))))) (q (q (q (q (w 0x126621d849888c7 0x1f0224ac43b0929 0x10f43dd45478596 0x1e960ac87a48e13) (w 0x132a3ddc15d0fb1 0x54c11044cb886a 0x5460a881768443 0x147a0aac155084d)) (q (w 0xfc43fd417782a6 0x147e007876e884f 0x57a3aac1630ea9 0x148c0af45218a42) (w 0x13c62a284f082bf 0x14c2290c5490a41 0x14f429d45238a86 0xbae29c82ea8a63))) (q (q (w 0x52296c52f0a59 0x59400a415782ae 0x5760ae801482cb 0x520acc1590029) (w 0x58c00a415b82b6 0x14be2dc801482c7 0x5229cc5ed0029 0x17c400a453b8be6)) (q (w 0x150e2cc80148a7b 0x522a2c5f70029 0x154400a45498bde 0x1e0038172802b) (w 0x5ca006c00d02e5 0x17840b940118022 0x10c4170815482e7 0x906174824082ab)))) (q (q (q (w 0x1eea217c437085d 0xba40ae4551886e 0x5ce32f817282bb 0x14ba2ccc343092d) (w 0x198c29c452f8b86 0x14ee336853a8a73 0x150a29ec66b0a79 0x19c42a245438b42)) (q (w 0x152633385488a8b 0x147a00ac5590029 0x2d41c9451f8006 0x14540e480108b73) (w 0x65c27b84e10492 0x2d418584bb08a6 0xbdc19d8393000a 0x20ec20087f90666))) (q (q (w 0x1d8424d847b00a2 0x11c42ed881f0852 0xd3a2f0c60d0c06 0x50c2cd434f8656) (w 0x2d425d45ed87d2 0x34003815a8bdf 0x12e42f783928be3 0x17ce19583d68bdf)) (q (w 0x1e7a2fbc04d037d 0xb4232fc00b0166 0x200c2dd476f852e 0x1e7e1fa859b07be) (w 0x1faa3ddc32b07b9 0xe7c26047c1873a 0x200c2cd47d98976 0x18141ef83f50fd7)))))) (q (q (q (q (q (w 0x1fee30485bb0802 0x184c41dc32b0ff9 0x211628d84a10c0a 0xda41b0804b0669) (w 0x1824422861090ab 0xfbc3e084230c32 0x18643fe8612908b 0x108c234848510b2)) (q (w 0xd3423948638656 0x182443183a509a6 0x183417e88450c22 0x218e2f0881f0c06) (w 0x1814432c4a10a35 0x218e40f886310cf 0x12b428185ed0dd9 0xe9423945ed8c12))) (q (q (w 0x218c25c84d3108a 0x180c30682fd103e 0x121c2f644738bc2 0x11cc1c186130aa6) (w 0x106420d861906da 0x12e426183a509a6 0xbf4422861110c6 0x178440f86030c1a)) (q (w 0x144c0eb849688e7 0x13f2376c8590bdb 0xfa41eb48219042 0x109c376859b0c32) (w 0x211430886050656 0xe6c1cf860910ca 0x183417e8473071a 0xf5e2f0881f0c06)))) (q (q (q (w 0x184430984230ff9 0x11ce14d87e6884f 0x1faa3f3c2b505b1 0x20823f5c3df07e2) (w 0x184c243871b099e 0xfa440148218c22 0x2084423859b108b 0x183417e86130fd6)) (q (w 0x100430285bb0c06 0x178430883d70c12 0x1c1638283508fd7 0xf74234838d1095) (w 0x144c42c8617090a 0x1fac30c873709a6 0x16ec301860d05fa 0x182420086050656))) (q (q (w 0x1fae2f0861107ae 0x9ec30c850107b5 0x12142fe885901c6 0x108c10f8469045e) (w 0xe6c1d284b9097a 0x16ec304832b0fd6 0xbf41eb84010c0a 0x1784308860d0c06)) (q (w 0x154c42785ba87af 0x1e7c20c836d070a 0x178430883d70656 0x1082280c81f10ce) (w 0x19c2a983850282 0x21142cd884706a2 0xcac2dd83d70ff6 0x184428084010c0a))))) (q (q (q (q (w 0x2bc1c945018bc2 0x140628086128f3f 0x118a3f5c373109d 0x108c41d47fb8342) (w 0xe140a0841c9043 0x2124382884787ea 0x184c422859b07ea 0xf5c2dd86110656)) (q (w 0x1c1640f88670bc2 0x180c27d84270ff1 0x181438d86110656 0x178440f85190802) (w 0x1de2213c7050a02 0x14060068011000e 0x17fa382c38d0979 0x10743bcc2d70f4e))) (q (q (w 0x13343f285130686 0x109c30c83f30e36 0x87c3ee47a787ae 0xa942fe827b08d2) (w 0x4743d447dd851e 0xf442bb87dd0bfe 0x1004302832b0842 0xd0c24285e10c22)) (q (w 0x16ec26685130c2e 0xfcc38d87e50f4e 0x1de4213861907ae 0xfcc38d84cd0a26) (w 0xf5e1eb84270c32 0x1822213c2a50a29 0x1e5430843d787ae 0x178625983d88aef)))) (q (q (q (w 0x209a30bc0e107b1 0x38414d85070bc2 0x1de624284a88bc3 0x1e9e0a1880d0bfd) (w 0x1f7624181cd0931 0x1cca406c01f02ad 0x181a244c48b0912 0x208a245c61509da)) (q (w 0x17b428747338802 0xfa42f045ed89ae 0x37c1f483d88bc3 0x1e9e08887a6904f) (w 0x1e9a424c24d0855 0x29405f47a78282 0x1452425c10f0216 0x1402424c50f1092))) (q (q (w 0x20cc23d45018c1a 0xfe41fd82fc8c1b 0x126c1c6860c9067 0x184a2edc5db0852) (w 0x1314281460d9032 0x213e17888569033 0x213237ec49b0df9 0x10a423d48598852)) (q (w 0x12ea433c49b10c7 0x1262434c22509aa 0x120c23881cd05e2 0x21ae24d842910c6) (w 0xc662298319089d 0x138a436c36f0819 0xcec42b486f849a 0xa2a438c42910c6)))))))) (q (q (q (q (q (q (q (w 0xe4a439c1bb01ce 0x197a43ac3330016 0x1bf4307465f816a 0x122410282cc90ef) (w 0x142428384c9098e 0xc0443b86108913 0x19c1a883530656 0xe1c18f83150aa6)) (q (w 0x6c414544c786da 0x154e19587ea8993 0x131e21084c707ad 0x19c43bc32b06a1) (w 0x21ee2a382d290f3 0x8d243ec36f0815 0x113211ac257047a 0xc5c3fc487f88b6))) (q (q (w 0xf2c17e4881889a 0xab428a43cb87a6 0xaa428943d3891e 0x126c216488389b2) (w 0xbcc18f87d2910b 0x22261168256910f 0x222e15382230511 0x123c446c2bd0a29)) (q (w 0x11840b484de911f 0x184c1b787d689bf 0xaec15e85008faf 0x224e24985149123) (w 0x182444ac3e50c19 0x176e23885da912f 0x180c214849b1101 0xf9422d85da9103)))) (q (q (q (w 0x122c38d881f0c32 0x8bc0d882868bb7 0xa3c14b85fd1133 0x99c2ff85010a0e) (w 0x13f426184d104c6 0x122c38d83e50bb6 0x182c3048619112e 0x13ec440881e8bb7)) (q (w 0x21c43f245fd869a 0x180c24d845b08e2 0xd342fe84fd103e 0x1c6c24585db099a) (w 0x182c44a861888e3 0x144c448859a8bb7 0x182a2fec3df07ce 0x75c289460d8c1a))) (q (q (w 0x18341ef885b1103 0x133412e82670a02 0x182c38d848b0bb6 0x11543eb86108bb7) (w 0x184c1f287948c1b 0x186430684fd0986 0x17fa306c71b0c22 0x14042cd82b7025e)) (q (w 0x14423ebc2451122 0xdbc20587d70ef2 0x133427e84550fda 0x1834309871b0916) (w 0x183426687ed0bfa 0x182c38d848b0bb6 0x8bc144447188e2 0x11c623886088bb7))))) (q (q (q (q (w 0x207a306c0590125 0x11c41eb877988b6 0xb4a3ebc71b0916 0xcbc41c485b8222) (w 0xc1c42b833308ee 0x1bf4214849b10d6 0x180c30384ef0c1e 0x11c41eb82f1069a)) (q (w 0x130c30c85770916 0xf5c1e687d709fa 0x184c38d84710916 0x16ec3d384c6865f) (w 0xf7c38d83cd0c0e 0x11c41eb83e90b36 0xcbc30c86090916 0x1de427e432f8c26))) (q (q (w 0x122c1eb83cd099a 0xcbe19784710e36 0x86a1ebc1cd0379 0x1442238c2f309ae) (w 0x17b417e44c7891e 0xbf4246884889af 0x166e02483668aef 0xff22f6c4c50a0d)) (q (w 0x81428e460385e6 0xa9414342038406 0x183e1c882fc840b 0xe64175853f0995) (w 0x133c25c423b8476 0x142411d85028733 0x140e19683608477 0x12f229fc2330519)))) (q (q (q (w 0x1022309c22f09c2 0x182c3c186071062 0x1de62dd860b1026 0x1e0e0c3830908a1) (w 0x1de430585330c31 0x1284181887e8a67 0x133413385fc8c33 0x122c3bc860b0e36)) (q (w 0x125a245c6090a66 0xc141b4453385ee 0x18143b1848a8bfb 0x128440f448b865e) (w 0xcbe19786050916 0x144a245c4cd0bdd 0x74c288460589aa 0x1c6e05580c88c17))) (q (q (w 0x1de601180af02ad 0xa323d3c3e70815 0xf1420647d7836e 0x207e21484829027) (w 0xb42418c3bf0819 0xfc417e484983fe 0x21ae20c885787ea 0xa2a43fc291059d)) (q (w 0xe6c25c4891854e 0x1c40f94895874a 0x226e0db828a912f 0x225244ec1fd0edd) (w 0x1dc1b5489f8852 0x228e1cd83929143 0x7d2452c23f0a25 0x144a3d2c1f30f4a)))))) (q (q (q (q (q (w 0x5f422748a78576 0xe6e1cd879e9153 0x120c23e833d0665 0x1f9e10987e68f3f) (w 0x2002455c2330511 0x39408448ad908e 0x29408740b98172 0x10a43ee40a58216)) (q (w 0x5f40f747dd90c6 0xa2c0588286915f 0x22ce070878e9163 0x11aa45ac32b07b5) (w 0x5d40f348b7834e 0x1f4c26f821a9173 0x1f4e10384ae89bf 0x1dba45dc0ad02b5))) (q (q (w 0x55c0fa48bd840e 0x4b437b48bf82b2 0x2306194846e8def 0x11ea3c5c4a10f15) (w 0x15521ebc48307ae 0x69c13c48c38402 0x231602481c284f3 0x231e00f802108a5)) (q (w 0x902464c1ff03c9 0x7f416848cb90ca 0x1096212846a919b 0x203a467c1db0019) (w 0xcf424148d1899a 0xdcc3e948d388fa 0x1a4035854e8fa7 0x1714032855a91ab)))) (q (q (q (w 0xc041a948d791aa 0x236e1b984ae91b3 0x155a46ec81d0c7d 0x237e32085bf0246) (w 0x238631d806b0b7d 0x1b1400680070a75 0x7bc0e481c091c7 0x239e2e6801091cb)) (q (w 0x18a400680070bb9 0x3400385e891d3 0x5640ab81ee91d7 0x23b60b9800d000e) (w 0x23be29785cd0019 0x239c47785cd000d 0x7bc023880c91cf 0x44474480d83e2))) (q (q (w 0x10f417d85ee91d3 0x22c440648ef886e 0x23b600888ec91e3 0x6a4478c8f10515) (w 0x23d61b987c691e7 0x23de28883a70855 0x442ef48f98a2a 0x6a40da800711f7)) (q (w 0x3447d48fd8c86 0x95a47dc643000e 0x138247fc181018e 0xa22480c4bb0fb2) (w 0xa2481c28d0392 0xc6418540298612 0x241e2148452920b 0x242632283010c79))))) (q (q (q (q (w 0xa1a485c429089d 0x64c0f7490d848a 0x23dc1e9490f8332 0xe4a47bc2ad091e) (w 0x244e25e8911873a 0x125a3dfc7bf0855 0x24562898511068e 0x220428749178e52)) (q (w 0x7d40d687a49103 0x6b4247847c9233 0x8f4486491b893e 0x13763df84dc921b) (w 0x1efe1b883790d05 0x24761f283e70b6d 0x12ea48fc15704ad 0x1612490c51b0aa2))) (q (q (w 0x146a491c6ab078a 0xf1438a49258946 0x24a624f879e924f 0x1ab2495c1af0515) (w 0x24b648e85a707d6 0x1334288492f8812 0x24a60db89289263 0x120a385c49f0e15)) (q (w 0x130c3824933836e 0xbc417983fe8e0b 0x1e16496878487ff 0x12f249ac42308d5) (w 0x1742455c8ab0166 0x6140f94937890e 0x7b249dc8c71273 0x5ee107817b00e2)))) (q (q (q (w 0x24f61c2838705f9 0x24fe00e802303e5 0x74c0f749418a32 0x1d4a4a1c519039a) (w 0x1240e0494584d2 0x59c487894783e6 0x3624a4c1990326 0x69c460494b806a)) (q (w 0x13445580e89183 0x118a4a6c2870512 0x253e27d81a10646 0xc8e19183170df9) (w 0x12e4268817f11cd 0x20b447349518852 0x10a424d84d112a7 0x12ec112895292ab))) (q (q (w 0x2556214849b12aa 0x218c297832d0c1d 0x170c4aa81cd0366 0xc0c184849b0b9a) (w 0xbf41c8852e8c1f 0x183c24188d30662 0x10a424d85cd0b86 0x113a307c3030612)) (q (w 0x12444a888e708ba 0x134417e832d10ce 0x170c30784b9099e 0xc0c214849b0b9a) (w 0x218e24d87dc8c1f 0x7640eb810d0b2d 0x1764242849908e6 0x183e307875288e7))))))) (q (q (q (q (q (q (w 0x5f44a8c1a1089d 0x10a424d88e7037a 0xbdc426495580a2 0x72443883330a2a) (w 0x170c05a822b12aa 0x183c214849b0b9a 0x1fe2115c05108ee 0x14bc18387fb8ff6)) (q (w 0x170c30780510456 0x2132115c49b0852 0xccc17b85b90a2a 0x170c115828110e2) (w 0x183c214849b0b9a 0xe4a115c05108ee 0x213c140c30b000a 0x11dc11584c10fb2))) (q (q (w 0x183c214849b0b86 0x25c46a83548457 0xccc19487b3008a 0x239c0c8817d0b76) (w 0x13044268243091e 0xc6c18c88750972 0xbfc2e682f3062a 0x234c23e860f0b8a)) (q (w 0x16e6214849b0456 0x16e419980030615 0x10a424d822b11a6 0x5fc4a8422b8c1e) (w 0x126c2e187fa8b73 0x174a3fdc60f0852 0x153c46a835306e6 0x64c473484f812e)))) (q (q (q (w 0x120c43381cd09aa 0x17bc27084290936 0x8ac3fd82f30632 0x254a115c4290936) (w 0x21d44338483039a 0x183c214849b05e2 0xa0411584d1099e 0x1fee11584cf0c1e)) (q (w 0x113c01382310a5d 0x1304115849b09ee 0x20fa3fdc7fb0852 0xbdc199483f8852) (w 0x126c48c83d70502 0x239c11784290972 0x9c3fc845d107e 0x2d42978307118e))) (q (q (w 0x170c3fd84b90976 0x8ac30784290936 0x123c3948760860f 0x12ec112882d11ce) (w 0x1fee214849b099a 0x228c27e845b0615 0xc1c00580030972 0x20fe30784290456)) (q (w 0xbf446ac24f0631 0x6cc469883f099e 0x170c112882d11ce 0x126c11583070b9a) (w 0x654427483f8852 0x239c3c485bb0322 0x17140e681b90086 0x120c46988748323))))) (q (q (q (q (w 0x1f64260860f0936 0x6420cac429107e 0x219c3d9860f05fe 0x239c22e844f00a2) (w 0x1fec18381950366 0x8ac41f84bb09a2 0x1f720c8c49b0852 0x134426a846305e2)) (q (w 0x6cc47382250976 0x126c229819700a2 0x6560c886fd0852 0x8a429781850379) (w 0x92425c84bb016a 0x644214845302da 0x138a115c49b032a 0x1bf4115839f09ee))) (q (q (w 0x61c297422b8322 0x12ea05ac0b5060f 0x13fc0ca80b50456 0x644214849b08a6) (w 0x114c1188306816b 0x176426687528457 0x8ac26084bb016a 0x644214849b032a)) (q (w 0x123c43488e6816b 0x64437e8453032e 0x126c21480b508fa 0x153c46b87e0832b) (w 0x8ac3d98331012e 0x120c0c8845302ea 0x16ec24d8429016a 0xc9427184bb0306)))) (q (q (q (w 0x65c23182f3063e 0x174c0c886fd08a6 0x12640ec81d302da 0x2d423e819511a6) (w 0x11ca183c49b0852 0x8bc2de822b009e 0x1f6425c83a10b92 0x116c17e84cf0f82)) (q (w 0x1bf42e685c3060e 0x120c469847d0322 0x654214849b016a 0x64602780ee816b) (w 0x10041c1807506cd 0xd8c28c8364832b 0xb0c0b682c48457 0x18cc1e185788587))) (q (q (w 0xc1e18f8462858b 0xd8e1de83c30b0d 0xd8c2c983bf0d71 0x1a341e2858286cb) (w 0x11ce12084b8877b 0xe222ddc49f0a35 0x1a6a307c2f305ee 0x185a3d9c365077a)) (q (w 0xcac36f47dd87ce 0x1db6251876c8fc3 0x1fee35983bf0b19 0x7ba41fc2410981) (w 0xac4473484f8092 0x6e43934875856a 0x213e42781f28e4f 0x1454020834b00bd)))))) (q (q (q (q (q (w 0x239a4a8c109021e 0x17524a9c27304da 0x13942e78955816a 0x81c256495789ce) (w 0x9040be88ec92b3 0xf5427e495b886e 0xbd421e82fb0872 0xa2c0da88ba87ab)) (q (w 0x4dc2e5495d8512 0x201a390c7210a9e 0x4644084807836e 0x25860d2847e92bf) (w 0x9ea4b1c0dd0f1d 0x10ba13dc29b01ba 0xba42a8442f85d2 0x16660e985988aa3))) (q (q (w 0x237a3bcc2e70ef1 0xd8c1de47218e42 0x656252819486c7 0x2e21dec49d0a05) (w 0x442f840b9854e 0x17c625188ae8a07 0x1c9a457c16d11ed 0x1df44264727893e)) (q (w 0x11c617d84708efb 0x202186c4010619 0xcca03fc07f0006 0x20623d847d00a2) (w 0x22aa281c1730a05 0x126c438484d8466 0x22ae31488e890e3 0x237e3ec84e30975)))) (q (q (q (w 0x1bf421487250615 0x213c0e681c08617 0x964476472583de 0x3c00985de91d3) (w 0x259619c833291ef 0x259e17c843b0101 0x9642804969886e 0x2cc260496b84be)) (q (w 0x23ec0d5816292db 0x23de47b82250462 0x167a4b7c7930c9d 0xc6423149718256) (w 0x1f042f74973889e 0x11ec02881bc92eb 0xeac05f497788fa 0x25ee1c783dc92f3))) (q (q (w 0x1e8a4bec3f70a25 0x1d8a3d1c4a500f2 0x234c24c497f894a 0x4445f498188fa) (w 0x340088544917f 0x114a4c1c6c9000e 0xcac3e84905920a 0x13b434647d18652)) (q (w 0x261e195846c930b 0x1824c4c0ab01d1 0x93c143498b8696 0x263e0558288931b) (w 0x1e042fbc5f70511 0x3a214fc29f02da 0xa24143865f035e 0x264611789008f03))))) (q (q (q (q (w 0x1e0611787810979 0x76a4c9c1cd050d 0x7b202ec49500ba 0x1407441ed931a) (w 0x34008815c931b 0xa1a4cac437000e 0x88c2814997834a 0x266e00881569333)) (q (w 0x22c4145804f01d1 0x267e0c2842c933b 0x1e82225c44b0455 0x1c40fa49a1853a) (w 0x11fc44284809347 0xa1607282848903 0x14d2442c7b30811 0x1f1c2ec49a58406))) (q (q (w 0x26a612484ba934f 0x22ba4d5c45511b5 0x22be15081b10e1a 0x239a4d6c28f050d) (w 0x3a24d7c245055a 0x14cc21549b187ee 0x8aa299c91511f2 0x11c3de4305860a)) (q (w 0x6040fa49b3851a 0x26ce4d98286936b 0xa324dbc1cf109d 0x74c47c49b98156) (w 0x74c23e45338a66 0x8042a749bb9302 0xf643828506937b 0x2d605a85d08e0b)))) (q (q (q (w 0x26524dfc4a10ec5 0x26524e0c90d121e 0x15d24e1c25d04ce 0x1c2c4800d0022) (w 0x197c25e45898b12 0x340038548938b 0x236a35fc6bf0022 0x11061b988510882)) (q (w 0x56246dc1a91161 0x237a4e3c011000e 0x2726131825f132a 0x4400680070bc5) (w 0x3742d345e38cfa 0x272e0d3846c81bb 0x1ffa06ec0e301b9 0x1c2f549cd8656))) (q (q (w 0x17a4e7c00d0022 0x274608781090082 0x38607080e30b2d 0x274e08d811f0ac1) (w 0x273a4eac00d0029 0x4447146af8d5e 0x273e032871c91c7 0x275e007801301dd)) (q (w 0xd524ecc1ff0599 0xb3a4edc06b0602 0xd2c24c49dd823a 0x278608b870e93bf) (w 0x884265852d0a81 0x23c01d42398472 0x10e427e408f8642 0xfc46744cb887a))))))))) (q (q (q (q (q (q (q (q (w 0xcac367452d8092 0x15061a983510602 0x1b3e3e186ef0c91 0x2002377c199042d) (w 0x1a442d283f50caa 0x2540cd82168f87 0x4742e7419b8132 0x84416c48cf8b16)) (q (w 0x279612781ee93c7 0xbbc3be49e7850e 0x1c324f4c2e905ce 0x12f24f5c2a1035e) (w 0x11e40df49ed845e 0x84c16c49ef8aa2 0x1f3e0b687ce93e3 0x1a5a4f9c11d10fd))) (q (q (w 0x63c0af82eb08b2 0xf8428984c309ea 0x1a3c32983df07c6 0x474204415f8bca) (w 0xa4c34e82d302be 0xb3c08e828f052e 0xd8c08e868d0d16 0x57e27489f30196)) (q (w 0xa5434e897d0b49 0x60c4a1418f852e 0x59c0ba897285d7 0x1440d281bd03c6) (w 0x10a424d88670ec2 0x83c2f341bd83ba 0x6d44d941e38416 0x13d6072873088b3)))) (q (q (q (w 0x1e2a18cc31905f9 0x6e40f8494380e6 0x26ce03b81f092fb 0x7ca4f9c8c71209) (w 0xe0c20f49f58302 0x100445689f78802 0x106c1f8893c915b 0x211c40089f9883e)) (q (w 0x27f609088bc93f7 0x1a342ae89fb0b49 0x4440928121022e 0x4742c186550d22) (w 0x13043ec839293ff 0x280e15a85e69403 0x280a502c9470be1 0xdec4004a038562))) (q (q (w 0xaec15e85e6940f 0x7cc1af84529413 0x2836167863c9417 0x179a4d2c3751349) (w 0x1f52302ca090c0a 0x133449047d583ae 0x10741e4893c9243 0x1f543f24a0f8836)) (q (w 0x72415f47d59242 0x284626685129243 0x2212509c7eb0ab9 0xadc2f34a1587be) (w 0x28660ff876e942f 0x121c4e5c32b1395 0x28760ff86969437 0x287e4fb88470f99))))) (q (q (q (q (w 0x1f3420f4a218802 0x288e1f883f506fe 0x107420f83f50f99 0x289e09285c6944b) (w 0x135a50bc2b3142d 0x28a617982f70f82 0xc62515c4d30a25 0xc6624d842909a6)) (q (w 0xa5450883f70b49 0x38c3824a2d851e 0x1d06071874107ca 0x28be12e82670bcd) (w 0x28c60e381d308fd 0x18f4311872b0d39 0x1a3431e8a271467 0x9241228510946b))) (q (q (w 0x57e0af8582946f 0x91412d8a150a25 0x1a6250ac68d0492 0x9940af4a3989ca) (w 0x7bc0d68a150bce 0x1eac31187190306 0x1cc20afc5c70d36 0x12d412b88ff018a)) (q (w 0x10bc3e781c90a22 0x7bc39289730382 0x1eac4a48183109e 0x28d431e815f0e32) (w 0xd74199415f8c0e 0x73c3de833b0e4e 0x6b423f89310fca 0x1eac0f74a15891e)))) (q (q (q (w 0x285421681831477 0x28bc24781ad08fa 0x1ca44f24a158a36 0x1eac3bf84cd0ebe) (w 0x27963498241145e 0x1d42ae837910b9 0x231c27b89050a2e 0x724498842f0e5a)) (q (w 0x1eac0f981ef0e4a 0x285451789e50306 0x1a34303869702be 0x1a5a0afca350c7a) (w 0x10a443443798e1e 0xc6624683188a2f 0x18f21d5c3ab0855 0x57e0af848d86f2))) (q (q (w 0x245242eca290bdd 0x289c0af486989b2 0x181a0afc63d0d1a 0x128c38c49e586f2) (w 0x282250ac3790c0e 0xf7c43e4a2984ce 0x28a43bf87d5147b 0x129433b86930caa)) (q (w 0x28d428c8a150946 0x57c34b863d0d1a 0x28a63bf86928fab 0x1f545148a3d1421) (w 0x128c25286970cee 0x28d40af8a150d1a 0x289c31e89e50c7a 0x284a0afc63d0d1a)))))) (q (q (q (q (q (w 0x1a54392832b041e 0x195434886050632 0x1a4c1758a390306 0x1a2c33b869709ce) (w 0x63c20085c70d36 0xa542d283f70a2a 0x28cc0af863d0c46 0x1f5628d8a0d051e)) (q (w 0x1a5450e88b90631 0x1c6427286991396 0x12143ea860700d6 0x63c2d283f70a2a) (w 0x1a6c506828f052a 0x28cc31e86550d22 0x1a2c20086770b8e 0x63e311815f0a36))) (q (q (w 0x133432a869110b9 0x28bc1758a288d33 0x28b42d283f70a2a 0x188c506828f052a) (w 0x57c28d8a330c7a 0x1234303418f831e 0x106a0c7c18f091b 0x110c0f347d58f9a)) (q (w 0x63c50a863c90bb 0x127c34c8a289397 0x272c4f285510946 0x63e519818f0c7a) (w 0x79234cc147141d 0x27fc2e349cb80d2 0x283638e869493cb 0x272507c25b03c5)))) (q (q (q (w 0x200402d8a0f01ae 0x35e32a86910842 0x18f434e85290c45 0x7bc12980d88a53) (w 0x1ef40e48071011e 0x96c2f38059021e 0x105449e80bd04ca 0x7dc0ff860701ae)) (q (w 0x44432a86910a52 0x157408b85a50d2e 0x171c08e85830242 0x18f40c7815f0a36) (w 0x194c244869a811f 0x1a7414b85e50d1e 0xf7c34b862304d2 0xfd41f882fd061e))) (q (q (w 0x160c04786550d22 0x171c08b85a5023a 0x23e0c7863d02be 0x15dc44782650c09) (w 0x1ac50686550d22 0x35c1e783c90c0e 0x19dc088815f0842 0x157408b85a50c46)) (q (w 0x171c08e85830242 0x43a187c63d031e 0x96c50485e700b2 0x1a4449e80bd04ca) (w 0x7fc18743c98caa 0x108406b83d10c0e 0x16942ae85830792 0x171c08b8121023a))))) (q (q (q (q (w 0x57c31e851b0802 0x23c34b818f0222 0xc3e08b85c681af 0x23c06b83f70b4a) (w 0x23e0c7815f0c7a 0x18f4047851913c9 0x27c42f3408f831e 0x23c12c825f1406)) (q (w 0x179c50b89f081af 0x57e047825904be 0x63e27484ed0dcd 0xf2637583e50d55) (w 0x782244c3e50d4d 0x1fa437241e182ea 0x1c006891e8a53 0x15de4cc81730022))) (q (q (w 0xa2414681c90591 0x179603a84028593 0xa2a302c1750f39 0x1e760eb868f839a) (w 0x24e248fc1831209 0xeb41ec493980f2 0x7f437949e58812 0x1246248847e9407)) (q (w 0x12424d1c1b71345 0x1e40fa44918362 0x156c1b785689413 0x3d414447bf8f7e) (w 0x82c0f840fd81fa 0x7ca507c1a9141b 0x28561078a1382f2 0x271e0b9800d138d)))) (q (q (q (w 0x285e008800d01d1 0x6c4247899d08fd 0xab40064a1d8a32 0xaa43574a298eb2) (w 0x96c2bb4a2d855a 0xab44c94a2f84ca 0x28761568a1c9327 0x1ada519c70f0d69)) (q (w 0x10a44074a3589ca 0x28fe03181e8947b 0x238a2fbc5f7050d 0xab426448e38d8a) (w 0x20560ff88148993 0xab43474a418ba6 0x1efe3df840c8d1f 0x23e20fec1fd1395))) (q (q (w 0xa24281822f0d1e 0xff43a1468f8e9e 0x1a3a521c2f905f6 0xb3c47d4a45855a) (w 0x29160b38a44948f 0x157a244c4890dc9 0x1b92524c56f07ca 0x3a2525c5b1053a)) (q (w 0x1c3c5254a4d808e 0x293e1978a4b859e 0x294628189c70519 0x1bd4529c70f0ad1) (w 0x271c50b828c94ab 0xa2c45880e894af 0x1c3430287de94b3 0x296e3c686ac8c0b))))))) (q (q (q (q (q (q (w 0x27922f6c29d0bd9 0x13b42d94a5d81c6 0x2986274856c94bf 0x159a531c3e714b9) (w 0x77c13e4a658656 0x1ed42d341df85a2 0x294c09286f485a3 0x1132529c125065e)) (q (w 0x1c3a533c2e905c6 0xa2534c6e3024a 0xb40638073030e 0x13d607384f48053) (w 0x1c12082ab1131 0x574132825b0052 0x39c1178a01086e 0x28e434d4a6b81ca))) (q (q (w 0x29ac536c18f1473 0x29be132899494d7 0x8bc46f82890556 0x28e40c78a719116) (w 0x1a3a0c7ca6b14e2 0x222c0c782af04ca 0xc4c6418f94d6 0x26360928a4e8d1f)) (q (w 0xdf419d80630895 0xff430281890fe2 0x145406288890166 0x28a44c984d301d2) (w 0x1a3c197822f0f02 0x96c50b82ad143a 0x1c621bec2651486 0x23e44c9824f12e6)))) (q (q (q (w 0x2874156837d085e 0x290c132825b142e 0x9a40c78519131a 0x6c423e437d94a6) (w 0x2632225c5190f3a 0x18165298269031e 0x29143c0c50314ad 0x1814521826504b6)) (q (w 0x294c134818f06fa 0x72c082418f8806 0x24aa1bec2ab0516 0x444ea46058556) (w 0xab4528479d800e 0x1407748898552 0x16c083492b8006 0x275601a809c931b))) (q (q (w 0xfee15e83fb1125 0x285e05d82bb0211 0xcba50ec7ad0db9 0x9a404784e914d2) (w 0xab444c418f831e 0x291614a854c9473 0x13a40c782690d71 0x17aa0c7c18f0d1a)) (q (w 0x16e2527c0e701ca 0x1ac38e4a518a32 0x27ce28c89f294a7 0x5723cfc5190f3d) (w 0x251252bc241030e 0x121c341418f831e 0xa9c2f34a698d02 0x1c008854294d7))))) (q (q (q (q (w 0xaec4554a71801a 0x13b43694a73857a 0x169253ac77f0d26 0x139c2e74a5f94be) (w 0x4429e4a778bae 0x25da29ec00d000e 0x25de28c847d0392 0x130450080b30511)) (q (w 0x29ee08c859e94f3 0x18f2421c1a71085 0x29fe3268a7d89d2 0x271a0c7c18f04d2) (w 0xa844e34a81838e 0x2802541c289051a 0x1fda542c5030022 0x26f42e947f7834e))) (q (q (w 0x2a1e2818a00937b 0x8fe11f824d0975 0x1bac2da88b30d55 0x1b6225dc6330dba) (w 0x16f2544c62f034e 0x18ba545c62100d6 0x259c4e348c39186 0x259e4ca85190f3e)) (q (w 0x1e3a546c4e90d0d 0x17442de859701c2 0x2452547c5d90b92 0x27c2548c16d09aa) (w 0x1d640744a938542 0x9840c74a958512 0x163c09a8648831f 0x49408f857a952f)))) (q (q (q (w 0x49409a85729533 0x75c15d88fa9537 0x2a7626687e50a26 0x36c30d82a30bb5) (w 0x2a72151c9e514ba 0x13a41ef864d04ce 0x167c27f875d0546 0x2a6431e83bf1022)) (q (w 0x63c31f85bf0af6 0x260a151c40503ba 0x84c10a89e584b2 0x1b8a54ec13f05b2) (w 0x13a454e856d0e2a 0x9644e34a9d8572 0xb643868213042a 0x57e15c813f02be))) (q (q (w 0x57c2ae87150d2d 0x1ecc5368769153a 0x57e20281dd031e 0x8560088995150d) (w 0x164a38ac01111d5 0x2a1e2c188eb89d2 0x7740c7826302be 0x84c2c4415f880a)) (q (w 0x2a76091811f0a96 0x2a7e35588110b69 0x13a42d288110d15 0x63c13187b3153e) (w 0x20460af840503ba 0x2a7e08f81190ae1 0x2a7c2b9812b0b2d 0x63c0af88110257)))))) (q (q (q (q (q (w 0x14f20afc40503ba 0x57c151453d8d86 0x163c436858082bf 0x19dc43686968547) (w 0x16041e286869023 0x1ecc43686e29543 0x4fc4f84aa3880a 0x1c563508714954b)) (q (w 0x175a553c3c50c65 0x21dc31f48139026 0x812555c6471553 0x8163a78999138e) (w 0x219a3cec5630f39 0x1baa556c81f039a 0x15e2557c595078a 0x63c3d94aa7954e))) (q (q (w 0x2ac6204840503ba 0x102452487e90911 0xc1619a83048913 0x2ace2ca83bf0d39) (w 0x1e1438a8aa50911 0x7740c787b30812 0xf943a24489880a 0x98c3d984090912)) (q (w 0x10140ee818f04b2 0x84c2a7448984be 0x2a742b988e70266 0x44416c825904be) (w 0x10140ee818f0912 0x63c491892e8913 0x2ac2497c40503ba 0x179a48ec92f123a)))) (q (q (q (w 0x207438a492f89d2 0x17ec2c48983078a 0x10140ee818f056a 0x122412c8263123a) (w 0xad408f8588923b 0x247409582b110ea 0x122420281dd031e 0x48c09985728563)) (q (w 0x153c08f854a8267 0x97c15844898266 0x21d654686768563 0x247634584ef0d45) (w 0x2a3634e84ef0dad 0x2a7635584e90d15 0x2a962da84e90b49 0x13a42d288b30d29))) (q (q (w 0x2a743a287510976 0x2ac627288e29167 0x2ad634b84e90dc5 0x16fc54c88dd0c9d) (w 0x7740c7815f0562 0xefc31e48dd880a 0x57c158857b11ba 0x57e20281dd031e)) (q (w 0xca41958aad0c8d 0x42c1d480be8563 0x99c32640bf820a 0x13a455143a989d2) (w 0x140c3af48dd90ea 0x32c13188dc9547 0x98c38c48dd823e 0x146c46e84a1156f))))) (q (q (q (q (w 0x226246ec2cb02be 0x743ef4ab98542 0x1a5c3d9886c9577 0x4fc06b4abd8cee) (w 0x1af627386bc81af 0x272209fc13f0fcd 0x8bc55c87e784b2 0x10141318abc9393)) (q (w 0x2af622482409573 0x98c55c88cb11bd 0xa7e11789c9053e 0x1b4a465cab11305) (w 0x1b9a369c4e509ce 0xdc42b54ab989d6 0x9ec2da43718d0a 0x1b5213dc6330dd6))) (q (q (w 0x1b42369c6d31572 0x3d43474ab989d6 0x5cc003899a81eb 0x47c408499b801a) (w 0xb2c0af88dd10ca 0x182e30589149023 0x131a408c811156d 0x98c3d944c7856e)) (q (w 0x20460658811080a 0x2a8403588771245 0x137426348dd86de 0x562263c2b7091e) (w 0x3d621382d901ea 0x17141b782631025 0x57c28d85d30942 0x153a409c8110596)))) (q (q (q (w 0x204c0958133027e 0x32c12c825f11ce 0x139c2eb40cb9022 0x32c2e782630267) (w 0x9044c840cb9022 0x2cc07a48119132 0x1fc414481c7039a 0xa9411789eb0e1a)) (q (w 0x20e438e858c81eb 0x80403284e70b16 0x164c2c4813f0a96 0x163c12c826304be) (w 0x57c13085730af2 0xa8a409c0cb0596 0x21942c6858111ba 0x57c273858b1072))) (q (q (w 0x15cc4098a9f0596 0x32c13185930b1e 0x98c2c942a384c2 0x163a409c2610196) (w 0x13162c884c50f2a 0x77414f83650811 0xa8c165815f080a 0x1efa46ec81309e6)) (q (w 0x101414f886506ca 0x13942c8429f89e6 0x204c0ee829f06cb 0x32c165815f0546) (w 0xfac46e84c4853f 0x163414f813f0ae2 0x204c165815f1072 0x96412f85890b2a)))))))) (q (q (q (q (q (q (q (w 0x2724120429f8196 0xa8c14f83651322 0xa7e065881309e6 0x96412f813f0b11) (w 0xa7c0918a9f0a96 0x67422741238196 0x16ac538429f82fe 0x48e130812287d7)) (q (w 0x1c340d287b90b1d 0x1e5a227c065054a 0x113c47c858f090a 0xa8c12c8263054a) (w 0x113e06582610246 0x21941ef887d0b01 0x734120858f084e 0x15fc152870d01ea))) (q (q (w 0x152c09f812b06ca 0x16242c988af089e 0x964130826304be 0x32c165815f0246) (w 0x13b42e341238546 0x48c13085728547 0x13a434a40cb8196 0x163c1df86968247)) (q (w 0x109e3fd869486cb 0x113e36884ef0d2d 0x13162d684ef0b49 0x16b62bc83bf0c45) (w 0x1e5e2b883bf0b49 0x24c04c83210079 0x1b9c2f086aa8643 0x178631986eb0b6a)))) (q (q (q (w 0x1b9e2b680690d0d 0x277a3dcc1d91315 0x77436747bf83b2 0x1fee24d881e8d9f) (w 0x2ab2302c0e70c09 0xabc53948138936 0x35e06b808e903f 0x2822396c4a30e59)) (q (w 0x5b4263487d894a 0xc2e24d830a898f 0x2702056c0ad131d 0xfbc37648af8aa2) (w 0x221e17a88868ddb 0x271246ec55112b5 0x4e445642338466 0xc6621e8318915b))) (q (q (w 0x233248ac13913f5 0x48437a49238242 0x262e2008a2292b7 0x1bb24c7c49f1345) (w 0xc7444346ed89a6 0x46608c87a6863b 0x15723d3c1cd138d 0x21d4373806909d2)) (q (w 0x221e09186dc8dcf 0x15724d1c2ff064d 0x24bc4c149c194c2 0x2716100871c925f) (w 0x1b724e4c6950d2e 0x272427486e3138a 0x1b9e3a886e71382 0x1aca4e2c1c7037d))))) (q (q (q (q (w 0x32c3a649c9890e 0x27ae10088f493bf 0x1b744df86e30d0e 0x19da4fdc83909d2) (w 0x1a544df869713d6 0x27ec38c87451072 0x52438c87451382 0x2af412b49eb93be)) (q (w 0x3a400980ab01ea 0x1c34144804d037e 0x1b9a07ac2a5045e 0x52428d80f5137e) (w 0x1d3453688390286 0x32c0ee89eb0e32 0x27ae17384b881eb 0x171c4fdc4ed0ba9))) (q (q (w 0x2a2410085669413 0x98c07a4a23834e 0x11f424e833281eb 0xb143114a618902) (w 0x157c08d8584858b 0x46c2a64a718b92 0x2026404857294e7 0x2a7e2e981130b61)) (q (w 0x29ce404811314e5 0x29b2180c3010d45 0xdcc46c46a384c6 0x2a864df871891b3) (w 0x2a84556c8f510e9 0x1c6441c87450d2a 0x26fc5564abd9382 0x1d1455e84e90dba)))) (q (q (q (w 0x2ad44e087191072 0x32c3a6892f0426 0x2ab60fb825904be 0x1f9a55ec0f505b2) (w 0x22ca3f3c22f0542 0x97c39f892f056a 0x2af407a8aad0fce 0x20e438c47e78d46)) (q (w 0x26023f3c7e71167 0x55c482498183ae 0x5cc003800d0022 0x81255ec995155b) (w 0xa9438682d9038e 0x84c373420584b2 0xb6438c892f10ca 0x1f9c12f820504b2))) (q (q (w 0x24ba07ac0f50d46 0x96412f80f5056e 0x56a07ac8b30fce 0x128c4b946a3845a) (w 0x9ec2eb46e78306 0x1f9e12f88ca84f7 0x83437382591329 0x249438c420d8412)) (q (w 0x1d1a07ac0f5065e 0x213c47242b5856a 0x8340c184a305b2 0x1d1e54f858e841b) (w 0x1b42459c3e90e09 0x7ac1b348cb89ce 0xd9e0d681f083d7 0x16cc31889630db5)))))) (q (q (q (q (q (w 0x149c000815091cb 0x60a9852102ee 0x42188433116d 0x7a40e282370316) (w 0x69c38e884304fa 0x49c2a7415181c6 0x49e53988090b2e 0x16220a9c94703dd)) (q (w 0x232c371417784c2 0x71651a86b88317 0x81211bc06b02a1 0xa9416c853304be) (w 0xadc4f8420584b2 0x10ce0d489c68863 0xc82290c06d12f9 0x16fa293c1f10396))) (q (q (w 0x1f7a299ca991536 0x5744c841898312 0x20261208a008dc7 0x562421c70f065d) (w 0x232e1458289045a 0x20924a3c22f1401 0x29ec2df4825851e 0x25f610f827e92c7)) (q (w 0x258c09781250b2d 0x177c092852e825f 0x18fc3dd863a92c7 0x127c29049f18c8e) (w 0x29ce09285d6946b 0x22922cdc0510b35 0xa5413e48a58486 0x2a7e0a789d094f7)))) (q (q (q (w 0xcca4b6c0b112d9 0x4d42a5435986b2 0x22d42e24137826e 0xa5c3a04abf8ba2) (w 0x176161805c8e83 0xb0e0c384a1102d 0x160240bc70f0ba5 0x29c06c4ac1823a)) (q (w 0x7d40cc84329587 0x6fc486443383e6 0xb3c5228554958b 0x12ae0ff84aa948b) (w 0x10ba563c8bd0c49 0x1bb41bf4ac99072 0x26b42824acb86f6 0x121c3ba4505834a))) (q (q (w 0x26b60e880608eeb 0x12fe1ce83a7097d 0x1b0e361866b05f9 0x106a3d0c2970f41) (w 0xa3c1664acd90b6 0x36412380c0959f 0x1bac3c785b495a3 0x22d42d7478f8dba)) (q (w 0x18b4401859c95a7 0x16f456ac6250c42 0x2b6607088b495af 0x2b6e09081170a99) (w 0x18fa56ec8bd0b7d 0x274c2e54adf85a6 0x191a244c4890b0e 0x169a4e9c6b3024a))))) (q (q (q (q (w 0x16fa570c5c9022e 0x2b8e2cf857b0226 0x18e22b8c11d0ae1 0x4c42b04ae5823a) (w 0x174209bc1370b0e 0x132c10d45f38be6 0x24de49b85d28437 0x1ad22b8c1170ae1)) (q (w 0xdbc35349c99392 0x98c07a4ae78cf2 0x16a408b85ca95d3 0x17ca097c12f0c82) (w 0xbc430145f3905e 0x2bae18a86fc8c07 0x1222168c2d10c7d 0x1922576c11113c6))) (q (q (w 0xdbc54b47138e26 0x2bbe45a8666952f 0x23d636788f50aad 0x15c42b981290b2d) (w 0x26842e9457195c6 0x2bc636781e495c7 0x209c2e24af391ae 0x272c2ab4af58b46)) (q (w 0x1c3c2d849cb8d9e 0x61444b4af78f1a 0x3940ac880c830b 0x3940ac489781ce) (w 0x2be638685db009a 0x186c31381250b79 0x2bf6072815c95f7 0x1a243408a6908d5)))) (q (q (q (w 0x2bf60738afc88d7 0x324e4c9c90d75 0x4743874aff8c0a 0x7dc14788f09603) (w 0x200c3234b03859e 0x4b42a748038b3e 0xb4a096cadb0b2e 0x29cc35c4adb9606)) (q (w 0x2a8e4ca8aa294e7 0x2c0e2ed804d0e19 0x1fc2582c11705a5 0x2c261748b0785ce) (w 0x1464487890d0aed 0x243600e89b48aef 0x149628c89b70a49 0x27aa4dac1f1065d))) (q (q (w 0xfa442949b785d2 0x17bc2688a8490a7 0xcac2a0869493d7 0x2c2e37d856a8a83) (w 0x1b82586c70f0c95 0x14c0834b0f8e1e 0x2c4e39586309623 0x2c562b586fb0dc1)) (q (w 0x29d258bc2690295 0x9a42c84b19937e 0x17545878b1b823a 0x24140d6842e961f) (w 0x128c105818503de 0x2c7413388e2963b 0x9745858b1d8306 0x2c3c1978b190dc2))))))) (q (q (q (q (q (q (w 0x192a585c5d51636 0x29d45858b0f84c6 0x20e421784529617 0x2c6e25081870612) (w 0x2c32585cb0b14d9 0x49458586b70196 0x1adc2ea80cb0c96 0x1ac1a94b0d9616)) (q (w 0x8240d681ee963f 0x25cc217825911c6 0x1b4c251818304be 0x192c065832f161e) (w 0x2c72369cb0b0d6e 0x2c3e53a825d00ea 0x2c762b582070dc1 0x128c48c8b0f1629))) (q (q (w 0x99c12e88e314ea 0x1adc1348591026a 0x29d2587c6d31616 0x15aa587cb0f0306) (w 0x7dc10381ed00e2 0x236c29d86e105a6 0x238c58781a9055a 0x164409a826704ba)) (q (w 0x1b4c58586b704d2 0x2c3e3b68a748ad7 0x238c2b581ab008e 0x16ca58ac26704ba) (w 0xdc40a78119017e 0x2c2c35b806d007e 0x9a412e86d30596 0x1eaa1b8c5d50016)))) (q (q (q (w 0x1adc1348591026a 0x1aa23d5c6d31616 0x238c0d581f106e2 0x29d21b8c26704ba) (w 0x2c543d583710946 0x1dc58743718ad6 0x238c2b581ab06e2 0x1644412826704ba)) (q (w 0x1b4c58586b704d2 0x238c0d58b0e86e3 0x2fa2b5c26704ba 0x1e3416785b3051e) (w 0x2c2c35b8591026a 0x11c01f814f0da6 0xb2c005856b00da 0x1b4c585826904ba))) (q (q (w 0xa12165c3710dd2 0x1c458e4285845a 0xa3c0d482850a76 0x1cac16785b30c62) (w 0x97447182d30f1a 0x9a42c8813504ce 0x1ba43698b0b0d6e 0x1ada142c2cb06e2)) (q (w 0x16443698b0b104a 0x7b431842cb84d2 0x4d4169872b03ee 0x2c2c35b82690b22) (w 0xa141b886e90da6 0x6a458942858596 0x238c1b886e9050a 0x164409a826704ba))))) (q (q (q (q (w 0x1b4c58586b704d2 0x2c064428594da 0x2c3430a42cb8006 0x11421b8c6e1050a) (w 0x1ac1aa456b9172 0x51c40084208b23 0xd6619c83588b67 0x1c2a30ac99d0901)) (q (w 0x92421946318302 0x1eae3cc82748da7 0x56e43e807702b5 0x1162412c22d1371) (w 0x149628c8525049e 0x18fa45cc37306a5 0x26e62cf864f1166 0x18fa585c4a308a5))) (q (q (w 0x108c4024b0d908a 0x6944024b0f834a 0x2c563ca86489627 0x190258ec37306a1) (w 0x61c41b415f82be 0x91428948378a32 0x75404e44d989b2 0xcac4bd4b21839e)) (q (w 0x2c8e19586dc92f7 0x22fa592c33b0665 0x6fa45fc00d000e 0x71c2cd833503d6) (w 0x1fb40e489c683d7 0x22dc1974b27848a 0x2c7658e8556916f 0x52594ca670ff1)))) (q (q (q (w 0x198a595c00f0026 0xdb41a84b2d869e 0x38c1ee4b2f8832 0x22d41ef8b2e9663) (w 0xce40404b2f8656 0xc542264b3388f6 0x29442314b358ff2 0xfbc28585ee966f)) (q (w 0x21c6214840110e2 0xf4c264804f1649 0x280259cc5191462 0x100443a4b3b81ca) (w 0x19dc2768684967b 0x2cf259fc4010d0b 0x28443444b4184c6 0x2d0e167872b051e))) (q (q (w 0xa5434483f70b45 0x2d0e167872b1686 0x1602506c1ad1419 0x18ec5a1811d04d2) (w 0x17143108b3d1682 0x19fa5a0cb3f0802 0x100433b8b4389de 0x1dac11988a2968b)) (q (w 0x19dc1d982ff13da 0xe344f64233876a 0x160418580c30466 0x19dc1e883cd09f2) (w 0x2d145a084010b8a 0x11aa119cb3f167a 0x12d43448a690a0a 0x2d145a084230852)))))) (q (q (q (q (q (w 0x8cc3b384fd0986 0xece2008b3d167e 0x2804059844b0cbd 0x178c117872d0fe2) (w 0x13f426883b314a2 0x2cf42008b3f0466 0x224a119cb451682 0x135c2f183b3855a)) (q (w 0x194422d845d0e6e 0x2d0459e84010cfa 0x28f433f444b8466 0x19dc27784ed06e2) (w 0x2cf427b8b410802 0x112c34444d18466 0x11ac15589968897 0xe3422584ff15ea))) (q (q (w 0x203c4f6822f0846 0x13bc27683710cfe 0x13dc268825d0bc6 0x2cf45a082330342) (w 0x8ce20086790cee 0x193c225c117059d 0xa3c15582a10b6e 0x11ac589828688d7)) (q (w 0x108c11985d90dbe 0x1ac0ff81e088d7 0x1b6430882b10fbe 0x22d41ed82051312) (w 0xfdc0d281a9157e 0x24c414383df0826 0xab451489930a2a 0x8cc200851908d6)))) (q (q (q (w 0x8bc48180db02de 0x278431f41e18482 0x6a410285a70c12 0x24c4143841307ee) (w 0x172415689930a2a 0x81611786ad0d4e 0x8140f0896d1401 0x272a0f0c22f1206)) (q (w 0x15c419786cf05a6 0x20c13482630132 0x104c0d281c70396 0x22c446d88f90822) (w 0x8cc15689930a2a 0x39400580050802 0x25ec37442059206 0x814158c69d0dbe))) (q (q (w 0x81648180db0466 0x240c06d82b10465 0x11ae4d885148563 0xac41568a291326) (w 0x240c0f0816f040a 0x1aa4276868a840b 0x1ce2102c1e1040a 0x1b82158c3f70286)) (q (w 0x1cda268c69709da 0x29d4276865511aa 0x2352282c51906e2 0x5bc282465f8a32) (w 0x13fc0f08205085e 0xd420f0c16702da 0x197c53a42058a82 0x135c5364505885e))))) (q (q (q (q (w 0xab428a816f0926 0x1954276866c8927 0x13b447144938926 0x19b62f3821509af) (w 0x10e43fc85ef14e9 0x19b417a843d05f6 0x267a17dc99502e6 0x24a40f1898f0452)) (q (w 0xa1c43988f109ea 0x6dc24f86551136 0x14fc216466d81ae 0x5ec0ab8929112e) (w 0x179c2f881ef0a42 0x19b415382ab03c6 0x127c32a80d7036e 0x1fec221869282f7))) (q (q (w 0xb404d44438902 0xc3c31e452180e2 0x12444885e6861f 0x14c04e80990066) (w 0x19f6513868c8cdb 0x169408982610b05 0x179a06bc0d70b8e 0x35c549825f04b2)) (q (w 0x44e18780d78222 0x2574082808701b1 0x121c3e2890e810f 0xa9c15785e70d3a) (w 0x1a5c0888655010e 0x44c2d280d7011e 0x103c4c68800810f 0x1a541958086861f)))) (q (q (q (w 0x1a2c28c808302f6 0x160c39880b706fa 0x44c2d28111023a 0x23c31e85c713fe) (w 0xfd44c6408781ae 0x10440f189d482f7 0x41408382a710ae 0x3621fac6910caa)) (q (w 0x215c081803512ba 0x179c0f18a128cff 0x14641fa867f0172 0xc3c043808f06fa) (w 0x8cc20086550d22 0x160c39880b713fe 0x35c31e85c7023a 0x2e608881130b4a))) (q (q (w 0x2dc0f1cacf0211 0xd405680d88cff 0x23c33f88570206 0x160c39880b7061e) (w 0x44408985a5023a 0x1a5c0ff86550d22 0x171c4ff80b90c0e 0x66a081c0d70c7a)) (q (w 0x2e408181070822 0x2dc1be830f010e 0x44434886550e62 0x8cc08985a5011e) (w 0x4742c189ff0802 0x21e06b863d0b8e 0xfd420886ef0cd9 0x4742c18111020e)))))))))) (q (q (q (q (w 0x44c2d2860500a6 0x18f42e389ff011e 0x83c37740b981ae 0x2ec49e85e70cda) (w 0x21c30280b9017a 0x23c08886910caa 0x4742c181130b4a 0x21e06b863d0b8e)) (q (w 0x2e649e80d30841 0x171c08e8583017a 0x44c2d280d70c7a 0x34e08886910caa) (w 0x40414581c70ddd 0x25404e807101a6 0xb4002808f0222 0x160c05e893d010e))) (q (q (w 0x35c31e85c7023a 0x1a4432a81130b4a 0x16c07f85b281a7 0x195405e893d01a6) (w 0x160c08985a50d22 0x35c31e85c7023a 0x7fc20881e281a7 0x10cc0cc86070136)) (q (w 0x1e64011801d0bce 0x34c1be830f01b2 0x14642c18087005a 0x19542e389ff023a) (w 0x23c34b81110d22 0x44c2d280d70c7a 0x110c2288540810f 0xd4422a8485034a)))) (q (q (w 0x12bc25681e503ce 0x43a069c1ff00d6 0x24fc2198091054e 0x9400e80d3065e) (w 0x10544b280d90046 0x1a5c088869106da 0x8cc28c868b01ce 0x160c01689ff0802)) (w 0x13d431e85c7023a 0x23c08985a5010e 0x2381ae 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281160255049905683988545575),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,109962371203209),(17,68010194862049018992312353),(20,1040445323644903559),(46,343043509913269664301935038368942962901130),(61,783720353071489158),(63,113261375783055),(64,8781713157805590560972),(67,1013394588285190177),(71,12886425686),(82,8117414157133615882380),(83,116560246309013),(86,103366643605651),(90,133606165790750),(92,4624946529149001649861834266812561),(95,465519862336850895076083253388),(101,12952805423),(107,106112603570209),(110,85765866643483),(112,85768014356507),(117,12483526811),(118,1076465869292830766),(122,16644817089),(126,995398333932773533),(137,79720364646429),(140,436899197002965021),(145,15704465514),(147,85772108693537),(149,85772108308513),(150,85771571175457),(151,123158188490785),(153,16643842078),(155,1008889889078911009),(159,106114483200145),(168,282282671486287045049010348046),(169,71939720181063231424790694),(170,194621209362531),(171,873790146729820294),(172,873792345753075846),(173,512565815771121345115649622159),(174,124804368777350),(175,1008928924962914351),(176,873791246241448070),(177,873793445264703622),(178,873797843311214726),(185,107214464712872),(187,869293695673106456),(189,68009641239055374371422353),(194,8781690607368437637255),(196,8966153550553152667782),(197,16644882544),(199,123160269013145),(200,111612913737874),(202,1013423729169260689),(222,614091710437011880781745094703),(223,1053937981860438154),(224,1053944578930204810),(225,1053944579064422538),(226,136355684024416),(239,19647258443764787920977935),(240,76473192180284317907771565),(245,589330189051579697921382555819),(246,6936818041613878378638),(254,355820107844632593),(257,123616834470152191827386402),(258,8634112104443513790478),(262,74962034932771134180286624),(266,1094500065857601704),(268,105564995960976),(269,1121530463070650568),(272,1378164161628233746),(277,936862535504150670),(281,15101321294),(282,1089973375546343570),(283,282282671486287056044932063263),(284,4427745561524495081490),(285,20771621605574722358532351492748804162),(287,133605830926517),(288,15705358563),(293,126457260597382),(316,481918149437308975),(317,9298276008122253246514),(320,954879133305340103),(322,16241778802),(335,1071983720075239593),(337,942110),(344,1139534413736288413),(346,869290946961080477),(353,127008761307271),(354,1116994972370542650),(356,76169411027718040785748122),(357,10201784459),(360,864776896402382880),(373,1067480120246526125),(381,1071969973092843688),(384,1035877398157582407),(386,579418810166048820720061988999),(387,136355079921832),(389,8966176093294126809288),(390,581901340111485294469973606594),(396,626471715551038917278556504230),(398,1135044011537080521),(400,435805674616520401644369838214),(401,1094503917571219657),(407,1425454),(409,113263389532298),(410,128656552321162),(420,8154384215269987958920),(423,3948067152569081397327),(428,114912589373578),(433,123155503849561),(434,83570400698457),(435,8781708621766947348622),(440,1982578),(444,47283362455584),(447,8412728724089973891266),(448,8412670175645416308881),(453,123159598211216),(457,14228807826),(458,16242073746),(460,1121529913046376658),(461,14564352151),(468,105564458377280),(469,1117027414004105365),(473,1139531665762640045),(478,8670969628123868012742),(484,1135043453593067613),(485,9187505488733100589209),(489,1139539913106481325),(490,136904567423128),(491,71939757254709658328088714),(501,810742502202245148),(509,139101979648157),(511,138553297805468),(530,517973337956999210),(531,1053965468308422745),(533,1117027414004367540),(534,16242229475),(535,16242262243),(536,1139516820207960209),(537,71939498824640145560748174),(544,4169428074853908602897),(549,35738154688541),(551,1884272),(555,544997684231667760),(556,8781492450084345192587),(560,128108541313192),(561,136355079848104),(565,76473265967241366862971018),(568,1139547610359202005),(569,1099011915446534354),(576,1090000867967975594),(580,123155504037921),(581,1139547611231699156),(582,105564793913376),(584,8781708637711678005421),(585,76473487368720243230204077),(586,138554371817676),(587,130307833036972),(588,138554371571884),(597,508966138500620335),(605,76171477274726775800135727),(607,1094498969097773234),(610,15436316700),(611,9335169527061300125869),(612,1139539910891774106),(613,16711983320),(616,1982576),(619,1089970077414260823),(620,139104932823221),(622,9150688575525389566132),(623,623997044361362754163825082568),(624,138555110105300),(625,1135043461982617780),(632,1837534626316075094),(634,842259452384034902),(640,810743601982406702),(641,1026919683100868776),(642,1089999767651033267),(651,1139544312159985845),(654,15089887040847405711394),(655,8191291231262410662027),(656,62870636662092568835793031),(657,14647165200672710262850),(658,1004405532986286219),(659,39548103012022795903290971965470392454),(660,9297717512835627745297),(662,584376614251204040031361687691),(663,80273610948638),(664,3285347),(665,105563317608481),(666,15052993570294320398402),(668,1035908187906162790),(669,1089951383434608754),(670,98967590600816),(671,1094477525197996179),(673,702641815480746012),(674,1116972981198831736),(675,95667175825457),(676,1053922586415644778),(680,16040878255),(681,4169446095851568226321),(693,71939646596761005922312206),(696,105563586494497),(698,684627416971264024),(699,68916999808160086548103318),(708,810742502202212376),(712,355825057190502431),(716,130307833077937),(717,8781650092566125043851),(726,837753100084912186),(729,564568668108990981562980049041),(732,130857387704489),(733,15772401839),(749,133603280773274),(750,837749804301860922),(751,864771402066083904),(752,9298276038910592385144),(753,927840490828922958),(754,1008928923822727311),(755,98967590600790),(756,80273610948698),(757,1008886590141939808),(758,4612231017210392879133),(759,134156727894228),(760,1040428282691272873),(761,8633490607695070879803),(763,8633923006042299809964),(765,1135006073687965820),(766,71939277558301698372518023),(769,123160135016604),(770,102815948316811),(773,1139544861848338609),(774,53199119357155448965939336),(775,117112015798416),(777,9298276039462093471931),(778,73148720008337135053914268),(779,414381199000559645),(780,1121523315976560841),(792,1058448728514478215),(815,1040455773703446707),(830,123151074205729),(834,16242032718),(839,10470252679),(844,68917073752787108832157841),(849,873801144060690566),(855,1008905284121591904),(862,15436914809),(863,1053941280395296874),(865,116561924391024),(871,105562780344367),(873,74055488128498653820403854),(881,76171477315259721531342982),(883,1117019716348928168),(886,9335147004664445837516),(887,105564995961004),(888,8781650092016033931406),(889,216198623455862801),(890,35737282281489),(891,292766414593564689),(892,1117015863091658841),(893,62126769307665),(894,1094503917638443206),(895,436897547735801887),(896,1035907085978312785),(897,11946762390),(898,73448811145479500027363354),(899,130857723322563),(900,1117027414004408500),(901,1058448728514674830),(902,133603280773290),(903,62126769430560),(904,85769423954013),(905,864776897878794299),(906,98967590600794),(907,1884281),(908,2031846),(909,85222352937094),(910,481917598943272974),(911,6862670706971515273230),(912,123158188392481),(913,9150593969136419160096),(914,71939831077705953421156518),(915,1062978716488294539),(916,139104596893867),(917,68723839295520),(918,127558852821167),(919,1139547611231568050),(920,80273610948694),(921,15772426447),(922,76472970819346635487969433),(923,9335079445721964413122),(924,1139531664957218976),(925,1071983716719780010),(926,14899863727),(927,106115020226720),(928,73446855664506345747865631),(929,16980418780),(930,16913465468),(931,85772108431393),(932,1139516820342284448),(933,127005539819670),(934,16644833376),(935,16980418748),(936,16644522042),(937,2031646),(938,71938244450550581229363334),(939,133606032556210),(940,103366643826827),(941,136355683762240),(942,16241918016),(943,1139547611231699122),(944,1094504467595583658),(945,15973753039),(946,1094503917571162290),(947,1139547611231748312),(948,2031845),(949,127558852591791),(950,127005338452110),(951,562985691509030944),(952,1134992872366907451),(953,8486340029205837258813),(954,1103450635766685788),(955,130857387450534),(956,116009685147786),(957,121508115734677),(958,9298276039463033012434),(959,1982567),(960,8412557569709464420508),(961,1071984270166843527),(962,138553498763357),(963,1071985917487980717),(964,138554371612844),(965,8523395675534191083655),(966,68723839074333),(967,623996741834426619570587820058),(968,6494024117452704669832),(969,563012083009732650),(970,563013732679901276),(971,702645111263797276),(972,12550840474),(973,563009333223710749),(974,810742502202146832),(975,8670987650768647307402),(976,4612194984015327404091),(977,8191291231260732743815),(978,71939720181062681064751242),(979,1067478468093370536),(980,12684107808),(981,9150449854504005484696),(982,9150422825756194070571),(983,130300517253180),(984,1071985919098314891),(985,136354475475033),(986,35738087587869),(987,508963937866752047),(988,130302598029450),(989,481935193411280922),(990,1071960626908471438),(991,16913375373),(992,133605831188693),(993,8302030247994227081244),(995,563012083009585200),(996,7084252354570109820987),(997,7084401006900703273116),(998,9187505493132019597506),(999,136352328163480),(1000,589330792407513660247492878400),(1001,508963937799643153),(1002,616563056637872164009267445920),(1003,1058448728716075162),(1004,133605831123122),(1005,9298280542513307254996),(1006,436899197137412125),(1007,133603213492374),(1008,9298212923638247186507),(1009,133603213525146),(1010,1139547611231781084),(1011,1117025761448329388),(1012,508960090112655377),(1013,508950193568473105),(1014,136905573990569),(1015,121502545149984),(1016,133605831098555),(1017,562985691509047322),(1018,1099011915513651410),(1019,3947873480190233665565),(1021,1094503917571096746),(1022,563012083009732682),(1023,414381198463688735),(1024,8412728726838417309849),(1025,579413972580698003049355411487),(1026,481939042305957930),(1027,1103511113872875695),(1028,1094503367747977362),(1029,515043509127709532471063355532),(1030,71938244396500788295458962),(1031,134156727894203),(1032,76171477315283363850313901),(1033,1094503917571096749),(1034,4169450602749730758703),(1035,35737282281502),(1036,563016481593196636),(1037,544988887400054809),(1038,563003285842886688),(1039,1139514620849135674),(1040,8375384821547146109007),(1041,15772401871),(1042,102815746941075),(1043,562999986703556637),(1044,8781650092566125297799),(1045,119303521927200),(1046,1121527164602957993),(1047,414381199000559647),(1048,436896997979717657),(1049,9335079443521531822237),(1050,563003285842837578),(1051,1040455773703258247),(1052,15772475614),(1053,4612194984015730270287),(1054,563003285842821152),(1055,1094503367748239538),(1056,136905506963637),(1057,95665095450656),(1058,4612167953620597465117),(1059,1013431975707648145),(1060,508942496047685664),(1061,544757697290793403921059741836),(1062,1099011912359174291),(1063,1071953480082833547),(1064,360331405596811281),(1065,562999986166915101),(1066,71939720343210412343918790),(1067,8412728729037172129949),(1068,623996742166823858302160109778),(1069,10805059632),(1070,472934588944343054),(1071,1013431976244936864),(1072,76473561164708137047490754),(1073,9298253517067185127626),(1074,15503966415),(1075,1094504467595583690),(1076,9335174026259726770348),(1077,564568668182813988854263464093),(1078,508960090113040416),(1079,1135043461982617789),(1080,626471110792954177688757313730),(1081,1058449279075721355),(1082,16644685902),(1083,481935193277063182),(1084,3948013103325701726225),(1085,95667175825440),(1086,932341341542989959),(1087,35738087759904),(1088,139104597278893),(1089,1139547609687875765),(1090,9150593950445862617120),(1091,16644915306),(1092,9335079425928473149594),(1093,102816485187738),(1094,1139540462862180509),(1095,1139539913106366621),(1098,133605831155925),(1100,1094503914685292717),(1102,4611978784841914384401),(1103,1094503917571219669),(1104,71939277553795349765021835),(1105,14564352146),(1106,139102986346675),(1107,1139544860908757149),(1108,8781695141208057569449),(1109,837768498281513018),(1110,68917073685218818287411345),(1111,1022419931495760042),(1112,103366643761299),(1113,73448811145478948190920730),(1114,481935743771074586),(1115,783685715971817531),(1116,508950193299922958),(1117,873796744135131270),(1118,4612194960923368357905),(1119,589328374629706489465985630350),(1120,914289554805448751),(1121,837748699420827695),(1122,1053944579064422543),(1123,1071983720074961031),(1124,508942495175229454),(1125,7158183480143924772998),(1126,292766964282294289),(1127,1035911484024561697),(1128,1139547611231699131),(1129,1071985919098724522),(1130,1071983720075436211),(1131,113259361722383),(1132,4169428079254035374094),(1133,846779546028318867),(1134,70730536080009972552138919),(1135,9298276039463032750258),(1136,927847080649941007),(1137,1089970077414260850),(1138,599233708037462934546846965791),(1139,98967590600734),(1140,71939498851659544301764776),(1141,136349643104280),(1142,71939498793112749145948328),(1143,1990885),(1145,71938244450550581296488621),(1146,475412501027287136226008105007),(1147,601696894136758918143689146432),(1148,9335169527061367193780),(1149,864790096045736000),(1150,58035339234529919429312576),(1151,97868280176775),(1152,1135043461848514738),(1153,102816283992218),(1154,8781690634858308878470),(1155,8966189605742276296870),(1156,1035933472713662528),(1157,8966189605742343676070),(1158,1071952929991352455),(1159,130853629149353),(1160,14832787602),(1161,1099011914573693074),(1162,68917073752772812697968785),(1163,1139544861848338603),(1164,71937949244090909535092874),(1165,1139539913509036205),(1166,1884250),(1167,8781690634858308952198),(1168,7084401006900703223964),(1169,292766964282286097),(1170,15503966383),(1171,544997683828563985),(1173,12483518599),(1174,138548934877277),(1175,136351522848936),(1176,1139547611231781052),(1177,8781708649256550097071),(1178,124801818386474),(1179,128651249950750),(1180,8781690624410935222407),(1181,8781690634856295686279),(1182,8412728724089973784721),(1183,1071953480082710663),(1184,1004399485672153223),(1185,8523395675534191108231),(1186,1253406),(1187,133605830910098),(1188,1071985366658310313),(1189,65289410570967669760229521),(1190,9003105586046356045980),(1191,1908953),(1192,626464157735231702525732356240),(1193,136902151077918),(1194,129208119345182),(1195,15771574302),(1196,508966136890007569),(1197,35737282273297),(1199,436899197539835933),(1200,1071986469458493483),(1201,7084207325725359611937),(1202,114912791191690),(1203,71032620078056829302931594),(1204,130857656164558),(1205,106114550431790),(1206,133605830647955),(1207,76169410694411530816454698),(1208,7084252339176946802713),(1209,9150657044280012767398),(1210,134156727894237),(1211,71335294344913888814252206),(1212,1103480874954039442),(1213,4243233072146943696922),(1214,98410250453018),(1215,15101190319),(1216,76171108353383043224281258),(1217,1116991675178483832),(1218,15033327712),(1219,486447589735653418),(1220,85772310077578),(1221,616563056637867653262143127709),(1223,8670811983992216232071),(1224,1135043461848514747),(1225,1139541010403442861),(1226,124806650757288),(1228,1026923531391565992),(1229,1026919682631073959),(1230,914334090999971996),(1232,4612194984015327404061),(1233,8560262142083443261511),(1234,153824247165813226898073070772647151149090),(1235,9297667978736748068894),(1236,133605830860978),(1237,1049400840886288401),(1238,918831641232777354),(1239,1139514622124294174),(1241,8781582520977380950155),(1242,1071953479747092526),(1243,16376553667),(1244,623995229127724698075864203290),(1245,9298230999068712509610),(1246,79168125919262),(1247,15503990991),(1248,16644177936),(1249,16711966892),(1250,1053939631262097546),(1251,1026919682631098536),(1252,1135035763991093344),(1254,3948017612972643278879),(1255,3947868970543292342289),(1256,544755279439118145865691332752),(1257,8634085138372831223839),(1259,13087752347),(1260,62126769537071),(1261,3800421135787424604191),(1262,35738154688537),(1263,136354475810863),(1265,869298093920878737),(1266,1116998822004064376),(1267,8781496958631842013354),(1268,138555110088899),(1269,75264598415575463050444968),(1270,134156727763131),(1271,1076485117055426698),(1272,8634004073577928196122),(1273,8523413698178970861711),(1274,1071953480082636935),(1275,1013428677307007121),(1276,564568668182813981154997411985),(1277,16241057822),(1278,4612194960923368349713),(1279,999846400638591007),(1280,133605830836370),(1281,292759817121161233),(1282,4827792911429812183138106617438374),(1283,68917073730263064254103705),(1284,1982494),(1285,589329282504856493531709431974),(1286,8781708621217057087630),(1287,8781492448434943303822),(1288,1139547611231649980),(1290,1071952929924194446),(1291,76472675473257231524511897),(1292,4612194960923368480800),(1293,37783101309053013278023727),(1294,9150639005139001606187),(1295,5050884559977448709011623921295505),(1296,616563056637804595718252634257),(1297,70729023284802011896602667),(1298,616563056637872157411526312093),(1301,1139544311153205436),(1302,9335061411529963667552),(1303,1026923530921648278),(1304,1071985917487882413),(1305,1008859097451585568),(1306,1058442681200550027),(1307,16980476085),(1308,1139544312159625389),(1309,8781438402490165370912),(1311,78618235846694),(1312,3984933612520189845534),(1313,139103590678684),(1314,6862891436131022536720),(1315,7084360466806669279264),(1316,1134986277444886544),(1317,1134992872366792736),(1318,85772310036623),(1319,8264983604474263158880),(1321,3947959048583220944927),(1322,79169199661088),(1323,1053967118582825098),(1324,846779545692635274),(1325,1134956588482953245),(1326,29319845736439718850330655),(1327,16241623068),(1328,73148720008358026915692682),(1329,29319808824921777947009053),(1330,8633724794875492786192),(1331,130857454854339),(1333,6973711527561804357718),(1334,2031858),(1335,124806650757273),(1336,83572548124705),(1337,1117015860943790113),(1338,1982694),(1339,16644882462),(1340,1094498966882967730),(1341,292766414190911514),(1342,12885893184),(1343,16644571200),(1344,1026919682966642856),(1345,68915893003518413156712602),(1346,8966144564794777501864),(1347,16644243480),(1348,1053944574902657067),(1349,927843781712404495),(1350,16913318012),(1351,9298212957727469461534),(1352,1139544312092524725),(1354,846779546229506194),(1355,7084234324779578548257),(1356,864774697848676383),(1357,83569393803297),(1358,2031706),(1359,37222846517228019213326997614924824720),(1360,16644841679),(1361,76473745663674068514472104),(1362,16644276252),(1363,9150422813660022513722),(1364,7084031653450363699214),(1365,8633940961610292527118),(1366,589329282578656980075942346920),(1367,9298275989428407902297),(1368,1089970077414260857),(1369,1134990677303369817),(1370,2031728),(1371,1884353),(1372,15435980912),(1373,1094477524929470599),(1374,71939609689766466527002792),(1376,7600743148397011410975),(1377,534854176644378894203255701640),(1378,8633918499143869104266),(1379,56219662807054924290195473),(1380,133056410968286),(1381,626471110756047178741516460226),(1382,8302034753247349579824),(1383,12684107824),(1384,534854175943384603354314457224),(1385,70727916245988002899394586),(1386,70729761343769473827946527),(1387,8634004070284359598138),(1388,5755866086741151178811),(1389,71938244446040384195797024),(1390,58033051536459823407415313),(1391,105559156457504),(1392,85767947296801),(1393,4612167954169413746717),(1394,878307482668359705),(1395,113256207958097),(1396,1818817),(1397,8966176093294126833865),(1398,8265010643115799937057),(1399,8633954479007049834522),(1400,864770296446795790),(1401,927847086018650154),(1403,702630265708994592),(1404,8965991421517195616390),(1405,1008911882129981473),(1406,1022419930287661190),(1407,8412557569709195894923),(1408,508942495175139353),(1409,133603280773259),(1410,35737349382173),(1411,133605830975675),(1412,16309051579),(1413,1040455772025512102),(1414,58033051509449222906961949),(1415,1022411130838671439),(1416,66496823744058005491163275),(1418,7084112738036744945728),(1419,1121501871137325200),(1420,16242188495),(1421,1089998118316531847),(1422,58033752512745622305505294),(1423,360331405596942367),(1424,7674696810111240904840),(1425,9150638968849547518027),(1426,121509860958346),(1427,9187577552375257735339),(1428,8781695141208057823432),(1429,107212048482320),(1430,69520429339965118017568847),(1431,557140121030885110659537911822),(1432,409872651033993247),(1433,8781713157805590585550),(1434,71939646596776409890930882),(1435,9150634526281876365512),(1436,76473229064755917941514413),(1437,8966135536154911678619),(1440,123710024925262),(1441,126457662333006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574829,get4 s2574829 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574829 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43c03882ab0ddd 0x16cc02d8095013a 0x44434886550046 0x171c08e8583005a) (w 0x169404384f50c7a 0x8e06b808f0226 0x3ec06c801d0129 0x44401187c30822)) (q (w 0x4742c1802d13fe 0x21c27a863d0b8e 0x35c04781130b4a 0x2f407b80b88047) (w 0x171c08e85830046 0x4443488655010e 0x44c2d280d70c7a 0x8e06b863d0cfa))) (q (q (w 0x171c09082610c79 0x171a043c0230aba 0x157404385830236 0x2a0414540238046) (w 0x2461558a6a810f 0xe4a05cc02305a5 0x8fc53c40d38166 0x2e431e40d78452)) (q (w 0x6dc24f8ada81ef 0x3fe0b6886881f7 0x40642682291225 0xa24260896d0725) (w 0x44e1ce80d28207 0x230a0cdc5310a55 0x78e0f381e91446 0x1e6c13e848512c1)))) (q (q (q (w 0xeec29a41e78536 0x664540423f876e 0xa5c284430f85b2 0x5c06a803886fb) (w 0x11441b48193011a 0x116c181841f064e 0xe62508401079a 0x14f2046c1170f69)) (q (w 0x87206ac2a9055a 0x6d442781f500da 0xede570863e864f 0xeee1c184010839) (w 0x165c2d387ff0b39 0x18941db82d087eb 0x193408b85b485a3 0x2a82295c4e90887))) (q (q (w 0x18ba298c9f707a2 0x19022a0c6a701c6 0x146447446079532 0x6a415089e68cdb) (w 0x43233ec5190412 0x4e44a5467f8742 0x1b860ff84ac8d53 0xd62377c0b11499)) (q (w 0x11459243598096 0x123c1e981db0902 0x127c49944818362 0x124e1e984928f37) (w 0x1e2628c87891665 0x161c2e5811d0c0d 0x13b41b846078a66 0x211c0a087d48f87))))) (q (q (q (q (w 0x72c0df47c590ae 0x13b431e4097812e 0xece1f983b28fab 0x190435a89c90955) (w 0xd961b286b48957 0x1a9a0ddc1bb0c29 0x76a30ac6d9116a 0x7fc32747f9835e)) (q (w 0x39c588484d8dca 0x21a6088812f0e42 0x19142e789230ac9 0xc02a83209123) (w 0x98c127832680ab 0x6d4292857702d6 0x190a193c51904a2 0x140c47385011602))) (q (q (w 0x99c13185890a7a 0x1d72280c22304d2 0xcbc292c5711496 0x1404302826904c6) (w 0xf52193c22f064e 0x98c0e243d584d2 0x19f4117832f0196 0x88c11787e6838b)) (q (w 0x2ac20e2c263038a 0x10f40b786c9101e 0x97c12c8263086e 0x271c16a82868447) (w 0x97c12c867d0cda 0x1abc065896a8a03 0x1ada2bbc25f04b2 0x109640886b1084a)))) (q (q (q (w 0x10bc41b8a4f0f09 0x109435d84b11032 0x2a0c06581b10d66 0xa1c0d2825f04b2) (w 0x88c28085770542 0x237a212c263038a 0x272421286b7126a 0x96406586b3034a)) (q (w 0x15dc15082870362 0x98c0e282230a02 0xd240ba8a3e884b 0x534347803d0fbe) (w 0x3f430183fd1312 0x144447c851509a6 0x71c0e681a50eb2 0x964541830f04c2))) (q (q (w 0x15dc150828704be 0x98c0e282230a02 0x32c35c403d884a 0x14041978263007a) (w 0x102201ec1c50446 0xf7c13087b315da 0xb5447640cb8a2a 0xacc12f8a430a32)) (q (w 0x32e06582b70572 0x14f43ce89270b11 0x1464476821104c2 0x32c12f843b04b2) (w 0x536175871881fb 0x1022065c0cb01fa 0x1ecc1ef87490222 0x98415b814d0a2a)))))) (q (q (q (q (q (w 0x53612f89e481fb 0x260a065c0fd0196 0x3f612c825f056a 0x3f4088813b1109) (w 0x32c37586ab07ca 0xe5c259823881fb 0xf943ee85070142 0x3f42da827b0536)) (q (w 0x18cc06586eb0d56 0x98409540a1807a 0x5dc08f88e681fb 0x44412f8259056a) (w 0x162207ec32f01fa 0x17ec1f282611036 0x28407e825904be 0x2a9a0bbc32f0196))) (q (q (w 0xf94204803d04c2 0xcbc06580fd0c6a 0x5142c5403d807a 0x6943c941458e02) (w 0x1be4557858d038b 0x204c13081ef0846 0xf140a281830dce 0x1ffc20584090652)) (q (w 0x139c104825f0a32 0x32c05084e5050a 0x7bc21181c4828b 0x255c0c186e70ba2) (w 0x5142ec8a770ba6 0x32c12f80a10a32 0x2abc29441458412 0x1e1409f813b1492)))) (q (q (q (w 0x4ee065814507ca 0x93c14287050dad 0x7bc27284e70306 0x24b4070828f0392) (w 0xf409d82b505b2 0x146407e81770412 0x2a7419780a10196 0xebc1a9403d83ba)) (q (w 0x1d34131803c8143 0xca4429403d84c6 0x277a065c51908f6 0xf601e832f04c6) (w 0x191a07eca671659 0x12a442681ff090e 0x214c30d413b895e 0x219c2148329101e))) (q (q (w 0x5de2438648828b 0x121426181450c8e 0x5161f485090a0e 0x10a42618b150c8d) (w 0x3a4059896d097a 0x186c11785db1606 0x19140a2828f0536 0x1f0c07883e90f1a)) (q (w 0x64408640f189de 0x17bc1d08391073a 0x2cc20a2c4290fea 0x64619485bf071a) (w 0x38c0c8897d0981 0x2a140c8c1b10c36 0x10a40d2882d1082 0x191c24d876110ce))))) (q (q (q (q (w 0x19343e1848502ee 0x19142df864309d2 0x6940c8417789de 0x190c54288130b7e) (w 0x10a4420849b105a 0x13bc32284e90c9a 0x164419741918f86 0x1bf4396863b05fe)) (q (w 0x133c17e845b0c32 0x7640eb8899028a 0xca40c8847d11a6 0x20b44208a851026) (w 0x19343e1849b0852 0x16fc31c864309d2 0x29720a2c4ef0c8a 0x8dc31d419187ca))) (q (q (w 0x191425184a1065e 0x1bc43e28556838b 0xca40a8806300ca 0x69c31d846d0802) (w 0x190c274864d046e 0x13b427781c50c72 0x654133821c8447 0x144236832b0c76)) (q (w 0x1e940f981a50356 0x13a432686470eda 0x65627786450306 0xa640aa819b0441) (w 0x13b413e827f0f26 0xe442b415589de 0x7443e3810d06da 0x6940f781f7039e)))) (q (q (q (w 0x974008864902aa 0x1d2c05180ab04ce 0x1dc2ef809f0462 0x13a432687c300f2) (w 0x19140c186390c86 0xec41aa403989de 0x18ec4f8832b013f 0x17fc0ca80630072)) (q (w 0x6440e286410446 0x13bc276827701c6 0xaac38640398c8e 0x99c12e821511fa) (w 0x24d450040a38c86 0x176c38680e5034a 0x23ea0aac7c3045e 0x5520cac5f7054e))) (q (q (w 0x28c13381950556 0x191c01c861b045e 0x167c2df8177028a 0x3c427487c30c9a) (w 0xd9437f89c88073 0xdac115823306da 0x24dc19486830942 0x5542378793100a)) (q (w 0x108c38681a509fe 0x61c3ef8025003a 0x3941178a0102ba 0x5163e18b030bb6) (w 0x9a40a2870f0db1 0x226438681a9065e 0x26220a2c7c30556 0x556251874b08b2))))))) (q (q (q (q (q (q (w 0xb240aa8af7065d 0x5b401c84ff028a 0x2cea0a2c7c3045e 0xaac44c85db0482) (w 0x5563e1822f098a 0x61c13a80c70fbd 0x16d433882ab15f2 0x3c42748155028a)) (q (w 0x5160b3816d0f86 0x10f4270826713d5 0x556117880f0fb2 0x1b542da818715f9) (w 0x55427484ef1386 0x6fa0bbc7c309fe 0x2bf40fb89ef127e 0xb4c581870d0852))) (q (q (w 0x270c14786d50b6a 0x13bc0bb87df059e 0x1f0c27f815509d2 0x64c3cc89c682ab) (w 0x5543d485da82ef 0xe407887c3028a 0x5562d68408828b 0x1bec2aa419587ca)) (q (w 0x2d040e2c7c50337 0x18bc0ca86271076 0x886314861f08b6 0x128422883030389) (w 0x189c41d8b410c42 0x9a4110862f032a 0x108c314861f0072 0x13a431984290c5a)))) (q (q (q (w 0x13bc31580f10b3a 0x287a0cac7c3028a 0x7161a681411682 0x6540c188430c5d) (w 0x514277862b0072 0x18cc1348154832b 0x55631383e509d2 0x187c0aa81c50335)) (q (w 0x13a4319862f0c52 0x18bc396884282ab 0x24620cdc4ef0c56 0x128c4828003118e) (w 0x22ac0aa88430306 0x18bc420819b08ba 0x18ac2ce8633032a 0x13a427787c3028a))) (q (q (w 0x19120aac03901e2 0x6562778ab70e56 0xdfc24e85fd0619 0x23b40bc81528337) (w 0x13bc0ca86d682a7 0xdac19c8368832b 0x886266860a838b 0x171c2ae89cf0d29)) (q (w 0x2ba4119803c8447 0x986276869c8473 0x9ee01380250fbd 0x2b213fc01f1575) (w 0x1712142c8250392 0x212419742999582 0xb564d380b48567 0x7240bb89950ead))))) (q (q (q (q (w 0x9140c9822f0fc6 0xda616789b88693 0xe5e0ac815d160d 0x1fc21e2c70d015a) (w 0x2094057828513de 0xd242ed42858016 0x6221a4c22f04ae 0xd244b685510892)) (q (w 0x8bc002828504ae 0x1c340ff8ace850b 0x208c23c86830c76 0x1544224832f0482) (w 0x8bc12b851b0472 0x8bc1428a0087fb 0x19e21fec3fd0a36 0xa3c2d186891166))) (q (q (w 0x8bc15582c901b6 0x109611c816d055a 0x2644134857106d1 0x109424e84a10482) (w 0xaac16480db051e 0x8e40b682ad045e 0x3245378a00884b 0x9141fe8425050a)) (q (w 0x18ea212c22f0a36 0x112611c868313b2 0x127422cc4a11011 0xa14117832f0892) (w 0x17144ee85808893 0x11240ee84a501da 0x8e41478425018e 0x29e2076c3fd0a36)))) (q (q (q (w 0x3b428d822f0aa2 0x59c4f78a78884b 0x11263868b03045e 0x1f3c13a89ef1351) (w 0x17dc41185e288df 0xa14117845888f3 0x1714580858088b3 0x226422c86830c76)) (q (w 0x1124237825d08f2 0xf140638425065e 0xff40768b030e1a 0x3b611c822f0a36) (w 0x1e9a1e2cb030789 0x4542ab43fd8876 0x456096859f0b7e 0x242a212c4cd0971))) (q (q (w 0xbdc376443b8936 0x116625288a08893 0x5ea0c2c4a30309 0x128449c417b8282) (w 0x11e625188a888df 0x1520a3c1470a61 0x299c59a405582ce 0x5ce0b988be8953)) (q (w 0x137a081c4bf0205 0x59c29344b38996 0x6ee43981ba897f 0x1bea0cdc0090335) (w 0x132c59344c38242 0x12fe10584be89bf 0xcba0cdc4010335 0xaa44ca450180d6)))))) (q (q (q (q (q (w 0x14262898507855a 0x3d2293cacb0831 0x1fc43a8403d807a 0x29b438c842903ce) (w 0xf6c1c68329110e 0xfa406f8845104e 0x8e454e8745154a 0x3d428c87530286)) (q (w 0xd9c19741e7807a 0x1b621b3c06300d6 0xc04345452990ee 0x1452102c20506a6) (w 0x79c01e841305ae 0x97c10a42d781ea 0x3d401e84130e86 0x29b40f382d7091e))) (q (q (w 0xec41ee41e784b2 0x37c19582d786aa 0x16d4355869b0dba 0x13a42a986948603) (w 0x52454e8ab51382 0x1d4c0f381430602 0x27020f3c239007a 0x1d4c11c81e700ce)) (q (w 0x239a0a4c03d0292 0x97c12c879d00ce 0x1ef416c41e78472 0xcbc0f382098412) (w 0x52411c834d11ae 0x79e07a851900c6 0x23b40a681830d79 0x844104873f03e6)))) (q (q (q (w 0x97c07a851900c6 0x1d4a0a6c14903ce 0x8e40a6832f00d6 0x140c0648256829b) (w 0x79e008899b000e 0x8264b389690019 0xd3407a851905f5 0x1c3453643018472)) (q (w 0x9640b782a1061e 0x97c180430f8292 0x6f2180c259061e 0x286c36e84ad090a) (w 0x1d4427483730402 0x2a7438c8ab51382 0xc3e19487fa837b 0x11043f581a50d26))) (q (q (w 0x188c10082230de6 0x6f4111c55d0d2e 0x6f653682390602 0xb5622b82d50b9d) (w 0x175c2e989bd06e6 0x8e453681bd0a9e 0xad417d41bd89fe 0x146411c834d04b2)) (q (w 0x1b9a1a9c14904be 0x97c180820d0852 0xcbc106c7190292 0x1c620deca6d037a) (w 0xb1c0e481ef0306 0x8444f183530e7e 0x6f418084ff0a32 0x12c04142118292))))) (q (q (q (q (w 0xdb45908099002e 0x7543c3832906a2 0x84e1a6821305b2 0xd3412c813f05f5) (w 0x6f412f85190472 0x48e091878e858f 0x48c21487af0195 0x37414d83e915b2)) (q (w 0x1c6454e8751154a 0xcbc27f82390ea6 0x32e16383010422 0x84c54784e511c9) (w 0x32c2f0825905f6 0x97c108832f058e 0x8e41a684ff037a 0x1464180814d0292))) (q (q (w 0x32c13086e88197 0x6f628c82088247 0xf7c30b4209898e 0x16bc34a8739071e) (w 0x1afc36d86a50c5a 0xd3409182590412 0x97c11c83010292 0xb64215860a8413)) (q (w 0x84639c82b707de 0x1c542f380dd12f5 0x84447188e71156 0xc040a482390246) (w 0x82412c8465007a 0x276c0a8412384be 0x176434e86df0656 0x852104c6350d5a)))) (q (q (q (w 0x23bc0a4825f0862 0x13a42a986dc8423 0x2ad410882231382 0x9641048753153a) (w 0x8e40658301029a 0xc3a0a6c1230962 0x80437987eb034a 0x2ad428b82111382)) (q (w 0x32c38c87450ea6 0x5360a681230472 0x534197820d0245 0x66410a83aa8247) (w 0xb643a7851312a2 0x1d1415c83f70562 0x48c12c80cb0292 0x4fc497403d807a))) (q (q (w 0x48c12c803d04be 0x171a01ec26301ea 0x18aa065c5cf09de 0x26ca07ac4ef032a) (w 0x12d412b4123894a 0x52628c85b90326 0x140a0a6c1831615 0x1ec41454201914a)) (q (w 0x43a104c5190f3e 0x3ae07780eb0082 0x1b7c35682370c69 0x17c2106c6890bb2) (w 0x1452108c479033a 0x1eea109c2ad1326 0x8dc317422381c6 0x11ea11cc6a70db2)))))))) (q (q (q (q (q (q (q (w 0x96628c834b067e 0x3ba12fc7b101dd 0x6ac0fa4261808e 0x88c36f42638f4a) (w 0x1a242ec86ad0c6a 0x98e28c82628537 0xade002800b00f9 0x1222163c7e10d59)) (q (w 0xf413a42fb831e 0xc3e0ff8a528603 0xcca1a5ca730c99 0x764020847f067e) (w 0xd4e1d284e2867f 0x44409f82b505f5 0x28440eb87e4856b 0x1894395863e85f7))) (q (q (w 0x10c639586ba8757 0x153a1d5c3ab0d59 0x270a220c5d3040e 0x139c2b2446582ce) (w 0x131e2428814895b 0x1a0a273c1a108a1 0x2812281c5d300d6 0x59c28c824111ba)) (q (w 0x924122894c8a2f 0xa7431a45318452 0x229a2a8c7710b3a 0x984086455389aa) (w 0x3ac0844577807e 0x16b6395862481d7 0x56c0fa45b98d5a 0x11ec1fe848282b7)))) (q (q (q (w 0x11ec19d80808bc3 0x11ee20f85190842 0x101a047c03d011d 0x18ea203c409152e) (w 0x18ba2f1c64906de 0x20b42f045f186de 0x21042f045fd8852 0x2cc058872e8c07)) (q (w 0x18161228aa28163 0x6fe58181bf0e19 0x1f12305c9a10b2d 0x183230bca25070e) (w 0x1762038c071005a 0x116c3b384fd0eea 0x1762311c0b507be 0x173439b88570c16))) (q (q (w 0xf42df83df0b86 0x182c1e686228c17 0x174c0658753016a 0x17641ef8ae28c17) (w 0x170c42b85970e6e 0x2d605a85bf0b9a 0xb3c311c2690ae1 0x165c01e85bf053a)) (q (w 0x170c39b85d910ae 0x17b42df466d8b9a 0x175c2ec8597007a 0x17b405a85d48bdb) (w 0x170c39b88570cda 0x2d601e83df0b9a 0x15c42e6c3d113ed 0x173a096c111025a))))) (q (q (q (q (w 0x2d630580b50efe 0xfbc24789c30915 0x74c49887c28bab 0x4a43da45ed839e) (w 0x3de01e80f68cdb 0x3da33ec8b50d29 0x268a07bc1f70bda 0x21445c84550056)) (q (w 0xae10383730fa6 0x103c20886a700ce 0x18fc20086790b92 0x1a8439b83f7076e) (w 0xedc56f40858cb2 0x2c8446d82d0840f 0xfc290806102c6 0x7fc04d809d0c12))) (q (q (w 0xfcc353820703ee 0xfdc31f84130822 0x1cdc042855f006a 0x362042c6590d42) (w 0x2b454a4207848e 0xb4625e89fa815b 0x2b5438788f30c21 0x45c04688b50c2a)) (q (w 0xede3e883da811b 0x2361db808d15a5 0x37c070828b0b39 0x8cc23f808d01b6) (w 0x1843dc8b210396 0x146401f8089164a 0xfcc1fb83df0802 0x21a030c4130822)))) (q (q (q (w 0x3842ce87991112 0x21e0cc80db01be 0x22614586ef050d 0xfd2046c2511585) (w 0xfac0448a310652 0x22d42d7825b1502 0x168c2cf82cd051e 0x6640fb83df0a32)) (q (w 0x12c5924089810e 0x23ec0e983b687b7 0x96c5408b050c76 0x7dc0cc80870112) (w 0x100428c8061013a 0x104c20883f707be 0xbd41768945010a 0xfae12d800c810f))) (q (q (w 0x26c0cc81d1135a 0xfcc1fb8087012a 0x21e17a84130822 0x1cdc0448b050c71) (w 0x251404283f70802 0x190a044c1f7010e 0x7dc04485ab160a 0x2bba044c94507ee)) (q (w 0x1ee42d0870701be 0x27401f80610466 0xfdc1ef85190112 0x251404284130822) (w 0x1b14276869080c3 0x27639b808991de 0x25404d89ad001e 0xfcc1fb808700c2)))))) (q (q (q (q (q (w 0x872030c4130822 0x862043c16b02de 0x22d430f86670f36 0x18e432880150dee) (w 0x24007801305ca 0x5ae06f81f705d2 0x24221fac1f71609 0x2144325852190e2)) (q (w 0x19241b9880309da 0x8cc1fa863d0aae 0x21403083f702d6 0x16c20b5c40107be) (w 0x153439b80670056 0x5ac2d085a30b3e 0xfdc08a840f0802 0x5ae2088061010e))) (q (q (w 0x16fc2cb86f70b79 0x26bc12880ac87eb 0x2a0445845ed8332 0x26bc2f6820715a2) (w 0x5ac2a783f50332 0xfbc1fb81f7010e 0x21e030840f0826 0x81c053877b0511)) (q (w 0x1ed42de40a781b2 0x1d2c41f84dc82d7 0x73439481ad04d2 0x7cc0f881931336) (w 0x30405480cf0a32 0x1d3c1f7824707ee 0x69423f8802819f 0x8cc3678af305a6)))) (q (q (q (w 0xfdc08a83df0a32 0x12f43e142078802 0x81e04782070a16 0xcbc0f88921019d) (w 0x2a40058b25040e 0x100428c82470182 0x30604283ef07ee 0x22e2067c95b1489)) (q (w 0x186c324882f0762 0x235c06785570c76 0x36412981f3065e 0x1464047808d0182) (w 0x104c1f783df0802 0x18408a8085081e 0x2364a2808707ee 0xdcc3258521163d))) (q (q (w 0x18ec401864909da 0xf7c31c863d0aae 0x306200832f07ee 0x304197811514a9) (w 0x26240bb40c187ee 0x291a053c74f014e 0x6d4053828f048a 0x7cc0f881930352)) (q (w 0x21c4a2808d0182 0x103c20983ef0a32 0xfdc0308115010a 0x236128828c810f) (w 0x9a413287690019 0xb4c1db40a784b6 0x28c41198ad701c2 0x29c0f781d303ee))))) (q (q (q (q (w 0x11c024808d04a6 0xf6c568801d00fa 0x454043807f056e 0xf7c200851900c2) (w 0x103c20983ef07ee 0x5ac2df4049810a 0x1ed455240618b2e 0xac317408787ee)) (q (w 0x1672015c55500ce 0x1cda046c0df01c2 0x1cda053c6390c86 0x33e1fb85ab0b42) (w 0x187c39b40e18f6a 0x45c070416b8c52 0x2d405380cf02d6 0x5ae274864c81c3))) (q (q (w 0xfdc0478115010e 0x1884015861a810f 0xd408a8061010e 0xfdc200826901c2) (w 0xae024840f0822 0x33a043c4ed0a75 0xd405a80a7022e 0x1a42053c3f7022a)) (q (w 0x5c40b788ef09ae 0xa2c1cb8086819f 0x4c32a80e91112 0xb40678737001e) (w 0x12401583f70066 0x198c46c86c2805b 0x540d1806714ce 0x4c32a86510076)))) (q (q (q (w 0x100428c8009001e 0x27405a83f307de 0x1e02016c049005a 0x30201dc16502c6) (w 0x2143c082ad11b6 0xdc018803b006a 0xac01682ed05ea 0x245a043c3f70092)) (q (w 0x22c412480c101f6 0xfdc01d80870552 0xbb4053802b010a 0xc401a803705ea) (w 0x2a5201dc049005a 0x302043c2a9047a 0xbb404285190eaa 0x1e041568031006a))) (q (q (w 0xb417a83f7006e 0x2c04380490056 0xee01583f70076 0x1e040d7870d1411) (w 0xfdc0058087135e 0xb401b82f50056 0x1bd419740878092 0x44c16840c191b6)) (q (w 0x239c11387990492 0x29c01589af0182 0xd42a785c7006e 0xc401d80870a5e) (w 0x2422015c049005a 0x13b4428864b0dfa 0x16fc401864906e6 0xac2ab863d0c76))))))) (q (q (q (q (q (q (w 0xb419280350636 0xf7c20080850092 0x1892015c03d07ee 0x23a016c0dd011a) (w 0x12040f040318f86 0x1e041568a6d01ee 0x100401887c30d22 0x99c536403587ee)) (q (w 0x117c3b34035806a 0xde05a840f0ea6 0x6c459c833f03b5 0x100428c848f0992) (w 0x13a42e3403b855a 0x90451c80608093 0x175c3b3848b08b6 0x2d401b82150092))) (q (q (w 0xf42b8840f07de 0xd447783f70056 0xab41178102806f 0x116c3b34049806a) (w 0x103c024824104ea 0x85401d8b090e6e 0xd4477802b007a 0x1264e686dc8077)) (q (w 0x23c2748a9d0ea2 0x21622d873680c3 0x133424589b70482 0xf7c11980610ece) (w 0xd4477840f07de 0x2422043c0370076 0xcbc1aa86cf059a 0x8cc393805506ce)))) (q (q (q (w 0x1f2c1948b250096 0xf428c828f0f0e 0xfdc01b803b0056 0x854247847b0852) (w 0x104c207841111de 0xae04380350802 0x10a401589310e31 0x1004043848f08f6)) (q (w 0x85420784130822 0x8ca015c03511de 0xde01b83df00c2 0x1f7a01dc4cd0fd9) (w 0x27b40bf8393015e 0xfbc01b85ef0482 0x103c01a802b0076 0x2b40bc825680c3))) (q (q (w 0x184286822f037e 0xec0b383f7006e 0xde20780350056 0x1464438817f0eed) (w 0x1c6401b802b006a 0xac20780350076 0xac12e8a6c8057 0x914548802a806b)) (q (w 0x175451b40378056 0x26dc01b88710e32 0xae01a802b09aa 0x181201ac4ed011d) (w 0x19341d48a1105f6 0x99c302403789d2 0x1a02030ca1105f6 0x1d8438c4087834e))))) (q (q (q (q (w 0xafc17d81c903ae 0x236018802b048a 0x1d4427481510db9 0x1ac04780a7953a) (w 0x2d439d832e816b 0xafc3e582fb0392 0x8cc258802b0a32 0x91421f808d0062)) (q (w 0x18c03589b4816b 0x122c38c40c18a32 0x23422480b50482 0x24f42d9408d8062) (w 0x1d443da8036816b 0x33e047802b0e86 0x2a9206ec4e90ce1 0xac0468a11019e))) (q (q (w 0x2844047852b0062 0x236018802b011a 0x18650480610ea5 0x2360158743011a) (w 0x186015874300c1 0x232067c4ef011d 0x1eb44c3408d807a 0x121444782eb0dba)) (q (w 0x2874211821081c3 0x704195846d08d2 0x52418c82cb0dba 0x19c4070821502fe) (w 0x121443a8a9d0e32 0x1d0c28a85131422 0x1ea404784e90aa6 0xdc0308401023a)))) (q (q (q (w 0x23c018808d007a 0x2a8a030c02b0e86 0x1842c9826705f6 0x154c047874309d2) (w 0x18604680310056 0x9b40de85990841 0x1454289819909f2 0xac415c814305b2)) (q (w 0x3aa070c02b0802 0x854008842b017a 0x38413582710a26 0xac3a182b10572) (w 0x3860468061027a 0x17c06c80330021 0x43c00580ab03b2 0xbdc05e80eb0212))) (q (q (w 0x2d2008c42b0e12 0x1d0c087895100b6 0x234030813d0056 0xc7c2b582048067) (w 0xc5446b86cf06da 0xbf405a832f0842 0x2944eb880d1002 0x7640e682330216)) (q (w 0x14641fd888f03a6 0x18409e87430802 0x134c28a80e1011a 0x18202dc02b0a26) (w 0x16c02fc21504ca 0x4f428a85130022 0xac3a1808d00c2 0xac3a1805e8023)))))) (q (q (q (q (q (w 0x460468011057a 0x16e31f81210abd 0xca008c0110061 0x2ec28989d709b6) (w 0xac0b682bb142e 0xce0468061027a 0x440478a110f85 0x2a8a02fc02b0066)) (q (w 0x17c15e80310076 0x184019801107a2 0x460158743011a 0x8044e3881f050d) (w 0xce13b87430f02 0xac008888304ce 0x1952030ca6d00bf 0x112c552408d81ba))) (q (q (w 0x5fc27340b58ea6 0xa3c02f80b48177 0x18f205ac011055e 0x1843a180b5006e) (w 0xde00882a50056 0x2b611780ad0e05 0x2b41178b3b0bb5 0x144c26a803308ea)) (q (w 0xdc28a801100c2 0x12d410440b58056 0x100405a80d9850e 0xac01b85130022) (w 0x13a436e40b580c2 0x3861b9895881bb 0x2b457c8199127d 0x2341178703037e)))) (q (q (q (w 0x144c26a8033016a 0x146402f8061006e 0x124a019c0110056 0x440198213045e) (w 0x84c11785050056 0xac008803307a6 0x1f342808b2e8023 0x195434586950946)) (q (w 0x146c50487c314ea 0x2c64342402b8022 0xf4c1d9816f0056 0x14540e6828b01b6) (w 0x29d2015ca6d055a 0x2982019c01110ca 0x123c0d8842d0376 0xab41d980111072))) (q (q (w 0x10407b87f8806f 0x6a414580e9055a 0x23e428d84a711b6 0xfdc156816d0022) (w 0x10601980370056 0x11c28d81ed094d 0x74c0e68a590516 0xfdc01b80330082)) (q (w 0xae00882ad0056 0x128c27680230919 0xf401580110a36 0x734235402b86e2) (w 0x1c3458185db050a 0x44156802b0a36 0x74404a82188057 0x175c1e185728067))))) (q (q (q (q (w 0x10614c863a806f 0x1c3202fc8f50c91 0x1d9a030c1d50396 0x116c2b081371056) (w 0xf7c41983f704d2 0xa542b7854d1422 0x155c2ac8563052e 0x552046c28f007a)) (q (w 0x153c2ae854b023a 0x24c42b7855f04d2 0x1554133870d07fa 0xa3c01e8557011a) (w 0xec2658604811b 0x2ac3a5403b9422 0x10a44b640958462 0x114c13d825e815b))) (q (q (w 0x1ec40568545030e 0x29b438c84290936 0x2d61fc8a2a815b 0x149a07bc1290b51) (w 0x126c48340fb8022 0xee17d803a8207 0x174a084c99904ad 0x4a632485690242)) (q (w 0x4de44f832305f9 0x1fa20a4c4a10f05 0x19242008641077e 0x13a432682690af6) (w 0x15ec08d851b007a 0x13bc32284a104d2 0xf42ab84e90c9a 0x1e94460832e82df)))) (q (q (q (w 0xd34076836b0c36 0x1cc25084530846 0xc240c381030c8e 0x28c2cf4171807a) (w 0xcbc1df895f0f4a 0x10040af86410c7e 0x1cc014857b02e2 0xc2408185bf02de)) (q (w 0x193432284a1030e 0x18f4274875d09de 0x181a014c03d0bbe 0xe3c59840a3807a) (w 0xf410e416f8c7e 0x5de03c863082e3 0x14c412282f7153d 0x10cc1c9839d0742))) (q (q (w 0x8bc4f688ff12fe 0x6a403c84a5007a 0x1294369818110fa 0x25a0bcc18100f2) (w 0x2c6c53a4097938a 0xc120c9c34d01da 0x68e00182f1063e 0x17220d7c03d0e41)) (q (w 0x251c53a405b80b6 0x7cc0d4821c8377 0xf403c818110fa 0x1412081ba837b) (w 0x2624155810e8377 0x240c1c981130742 0x27b411780610fbe 0xb0c27b842f1386))))))))) (q (q (q (q (q (q (q (q (w 0x53c0dd81870292 0xf413381bd031e 0x100428c8003000a 0x2b1418041138326) (w 0xf418480bb0f9e 0x10040c785190006 0x44c0c987190177 0x10e40bc842e829f)) (q (w 0x53c38c81490586 0xa2089c0050226 0x6bc001800510f6 0x64c200811302ee) (w 0x164c08e85d68227 0x163c4188696829f 0x5240d0830682ef 0x40c53641798e32))) (q (q (w 0xc240bc878b0176 0x44c0398719030e 0x5e60d184628177 0x7ac3d182f90211) (w 0x263c43e83830802 0x283c0c081f3142a 0x1c62084c073094a 0x263c50a81790292)) (q (w 0x1cc05d84a50302 0x5e613480bb8226 0x15c20c9c22f14e9 0xf408880a31442) (w 0x280453a41a38012 0xaac14381b10482 0xc002890301d2 0x99c12e80070326)))) (q (q (q (w 0x3b456440e98176 0x12ac09d81768327 0x6c4394809706da 0x240c4c482ab050e) (w 0xc01e82570032 0x1c3c2684177865e 0x64c2008177045e 0xb0c22a84f71386)) (q (w 0x68c07481870292 0x1cc00180050052 0xcbc0bc80bb0226 0x203c3e140bb869a) (w 0x2ec21b843d0d22 0x7dc05182d28177 0x12940c081f30212 0x44c03981790176))) (q (q (w 0x2ee00180050052 0x2ec48c83d5000d 0x129403c81810006 0x1e40c081f30332) (w 0x20a2074c25d094a 0x2842084c3410676 0x5441ef81df051e 0x1ad4197860714ba)) (q (w 0xa401e80e904d2 0x13bc2768003000a 0xc2408186d90c5e 0x1a9c04787c3030e) (w 0x1b0a089c0bb0a82 0x21841bf8361067a 0x133408984010892 0x40c22d84a10012))))) (q (q (q (q (w 0x23c3e181870612 0x44e0a484390176 0x1e42a3871d065d 0xdec0e2894300c6) (w 0x5de20083090942 0x21541c181290e55 0xc24250840102ee 0x181c0c841778db2)) (q (w 0x1b940bb82690d6a 0x14014803d0226 0x61c18481030006 0x2ec317808f0f86) (w 0x1ad2089c5d30d4e 0x5220bbc365081a 0x1c3c0144179929e 0x3a41978003000a))) (q (q (w 0x44e08982690146 0x100420c810910a9 0x1741f88acc8213 0x1e446282190a8e) (w 0xdec224833506d6 0x1c084838306fe 0x5e4089840104ba 0x128401e80090206)) (q (w 0x10e422e8309030e 0xc00280290292 0x1ccc217405d8176 0x5da084c05d0586) (w 0x9a4303832f0f6e 0xf41b6810901d2 0x14014814908aa 0x21ac58b41098006)))) (q (q (q (w 0x250c17e87cd10be 0x4240898401077a 0x116c21c805d085e 0x2418481490586) (w 0x44407a405d807a 0x133c1bf84f9083e 0x174004843d099a 0x11ca084c08f0802)) (q (w 0xe4c084805d0336 0xc342394113800a 0xe4c084805d079a 0x3d20a4c009000a) (w 0x1064088814b07ee 0x44c0398149083e 0x17401e800906fe 0x1ce04782690802))) (q (q (w 0x1cc17983c70435 0x1ce477810900ba 0x2ec039805d14e9 0x3d607a808e80e7) (w 0x17602e870f089d 0x189a074c07301d1 0x17419741098862 0xc002802901d2)) (q (w 0x3a613480a280bb 0x174202ec07300ba 0x2bc1a440738e3e 0x8bc3f88a010166) (w 0x4bc0a381148227 0x150a08ac03d0ae2 0x11f208bc5df022e 0x281c20d412f9302)))))) (q (q (q (q (q (w 0x2b742e94147883a 0x52e0da876c8293 0x1c320bbc2251401 0x7dc0604179855e) (w 0x146a060c7c710ee 0xd7424141818022 0x213a0c9c51903e2 0x73c457419b8306)) (q (w 0x128c0c181ef050e 0x82c1948b1c8347 0x190c0cc89991462 0x18ec0f7870b00c6) (w 0x8b431c84a302b6 0xf40db86490306 0x24343d885de82b7 0x1d2c3eb81a30156))) (q (q (w 0x128c01e81b702b6 0xf4518821c8157 0x128c487818303de 0x177c3b6804b00da) (w 0x5bc1b8406d807a 0x28c40e983290ec2 0x1d720adc5bf0946 0x56c47d8249097a)) (q (w 0x243c03680af0c7a 0x186c251818303de 0x1b63a5803d0156 0x177c05787650eb9) (w 0xf43a5806d0372 0x94081875c80db 0x60c01e874b00da 0x2ae01e875c80db)))) (q (q (q (w 0x7bc49d81a111ed 0x56e2518183007a 0x2a0447d81d30ec1 0x10a4112815b033a) (w 0x60c01e86430876 0xf42ff80ab00da 0x58c06287ce80db 0x18fa0adc03d0382)) (q (w 0x5be32780398072 0x19341fe81c91262 0x6be01e88fb09d2 0x7bc0e7822102dd) (w 0x99c12e88fb035e 0x128c0c184e90c9a 0x15ec08d806d0c7a 0x177c118874b018a))) (q (q (w 0x16fc055807900ee 0x193a03cc03d0bfe 0x12d40e487930a22 0x1d2c211872502a6) (w 0x177c49f893b04fe 0x190c0f7884f034a 0x191c2ff84a30306 0xf432480ab00da)) (q (w 0x155c4d5864882a7 0x1dac17f88b882df 0x19242ff81f702de 0xf42ab80790c76) (w 0x5b413f81c082df 0x7bc42781530bbe 0xadc03684a302de 0x1e42ff81830156))))) (q (q (q (q (w 0x87203cc03d0aae 0x7cc3b681c70332 0x17fc251818300f2 0xf453e4079807a) (w 0x5c4232829e82a7 0x1db40e381530c9a 0x60c03c806303e6 0x1e601e85ff0946)) (q (w 0x83c47d825d14fd 0x1e401e85ff0416 0xf43d5815a82a7 0x24c44b7864882df) (w 0x9744e183fd0392 0x2540d2864702de 0x108c3a580c500da 0x2ac2ef8231120a))) (q (q (w 0x1d431c81ef109e 0x614251818303e6 0xf42ff807902a6 0x1b601e863d0752) (w 0x18fa03ac03d14fd 0x256323807982a2 0x1d9a055c26700e9 0x106a042c03b010a)) (q (w 0x40c1b8415387ee 0x5be54d85868207 0x9cc09f826d0b11 0x5c62338350827f) (w 0xdc20d7c90106e1 0x8841b841b58982 0x6f621489ba8377 0x20e20dfc42908c1)))) (q (q (q (w 0x1cbc1b841c18022 0x71e46f8370838b 0xdc20e6c7d906e1 0x14fc1b841d393d6) (w 0x13a4134844283ab 0x15c42df8277011e 0x1d4c295802283bf 0x25d20f0c57104d2)) (q (w 0xdb421083df0eea 0x261c21181a50182 0x193a060c4871076 0x18f4008863f01e2) (w 0x57c036864483d7 0x7ac0f6c63d09de 0x19da0f5c1e10b3e 0x1a2433c85a301e2))) (q (q (w 0x3c41f4867c83e3 0x974540420181be 0x99c0c1876d03e6 0x1464031806b065e) (w 0x13bc36b82d700c7 0x1b343a282c70d3a 0x296c00880df0402 0x100400881f103d6)) (q (w 0x27c59840df83c2 0x16bc0aa832b00c6 0x2a942d285a70b6e 0x7c406f85ab098a) (w 0x27e008840103c2 0x171c2e480f10bb1 0x78404f80df8b2e 0x78406f409f8022))))))) (q (q (q (q (q (q (w 0x1e6416440df8022 0x36c01681f1845e 0xda206fc0df0022 0x7840db870d051e) (w 0x8bc06f809f0022 0x9a438d818881bf 0x3d40f8868f01be 0x37e00881e10e32)) (q (w 0x7ac2a881e1059d 0x37c21481130022 0x5bc2bd40df813e 0x4fc08f895283d7) (w 0x10140958489056a 0x4ae1348533023f 0x1e2209fc5e5031d 0x24f4174860302ce))) (q (q (w 0x14642fe821b099e 0xe1c26580110802 0x83c105817283e3 0x100430741738a32) (w 0x77e0ef861a8403 0x4ea102c5190e75 0x12c411c813b8022 0x81e01e843f0466)) (q (w 0x17642e989370dc1 0x81419782070b7e 0xdb400881cf09be 0xf420a84fd08aa) (w 0x4ee01e813a840f 0x1b6431780630e39 0x7dc197813b0ba6 0x3bc4958055097e)))) (q (q (q (w 0x81c052810b04c2 0x105c208836d0a32 0x86c11982690996 0x105427e8455070e) (w 0x4ee01e80df00b2 0xaac4f683a1021d 0xf406f80590276 0x104426787ed042a)) (q (w 0x4ee20a84cb082e 0x26dc33384f701f9 0x4ec49e86550cb2 0x1054265836d0a32) (w 0x6f419040fd8466 0x14426787ed0436 0xd6402282fd0006 0x3f40f882e512ca))) (q (q (w 0x100428c8387070a 0x105426584170022 0x6cc07740fd84d2 0x4ee05281db0216) (w 0x17ba0d9c0fd0401 0x1fb418f81b3037e 0x37a0d9c41509fa 0x28c43c3813b05b2)) (q (w 0xd0c19c83450922 0x4ee20b84110a32 0x6f6008812701e9 0x7444b2804f0215) (w 0x104420085191462 0x15c08541bf882e 0x11fa02bc965009e 0x15c42581cb03b2))))) (q (q (q (q (w 0x10442008519037a 0x235c1a84057882e 0xca44b28727065e 0x15c0e7878703ae) (w 0x1004119836d0a32 0xaac15080de80af 0x10040d880d9037b 0xe24575805681b3)) (q (w 0x9a4200813b01b2 0x99c10a4057899e 0x13dc07e805701b3 0x15e20a84cb0366) (w 0x36620a84cb01b1 0x37c030860f1095 0x9a420b84110802 0xf406c81bd01fa))) (q (q (w 0x1b64261864680c3 0x21da06cc5d10ace 0x21e4119856500c6 0x4c40a4413b8466) (w 0x16fc2ec854f0b7a 0x2b1c35341498ae6 0x18fc3568a710abe 0x6cc277813a8367)) (q (w 0xdb401e80d90292 0x3f413484150996 0x184047801100ae 0x100428c8abc80af) (w 0x3f602b803080c3 0x10040d0860f0fb5 0x4ee0088057082a 0x1d720a4c2ab1095)))) (q (q (q (w 0xd140a4812705a6 0x100430783890d9e 0xc7413484170822 0x27ca093c011065e) (w 0x12440c1876d085e 0x183c1c484b30672 0x105420085190352 0x79c0938011063a)) (q (w 0x105426580fd0276 0x3f601e805704d2 0x1564b2835900a9 0x1f0c3ae8023059d) (w 0x27d425f4127851e 0xa1c018413b8a32 0x6c12780930396 0xa0c495401b882e))) (q (q (w 0x76c190801904ae 0x104402c860d0216 0x6c2928167082e 0x125420b813b065e) (w 0x29d200dc3850022 0x10bc28c8083118e 0x6a4018413b8802 0x22c29681db0276)) (q (w 0x59c20a84cb0036 0xf40938385092a 0x15c008831d01fa 0x8c1bc401b84d2) (w 0xcbc3e1875d0117 0x15c00d820b024f 0xc200dc03d01fa 0x73c51881bf133a)))))) (q (q (q (q (q (w 0x105426585191502 0xf4093403182ce 0x6b4102412780ae 0x1542f0842d024e) (w 0x14640b3801b0062 0x15c13484170802 0x99c0f3401b81fa 0x9a420a84cb0036)) (q (w 0x1cac317401b84ba 0x7440e7884a8063 0x1d444fe83a880ab 0x443a989c10e8a) (w 0x15e00d8ab5011e 0x3f62eb844105a9 0x138c2f780571329 0x274202bc01b0022))) (q (q (w 0x91c122810f068a 0x23c00d816a821f 0x153c08e854a824f 0x4c409085728277) (w 0x43c02b41318276 0x15e06f84170822 0x157c35389fd0c49 0x43e31f85c90d5a)) (q (w 0x4843a288bd0ea1 0x4ee008801b156a 0x12b207ec0fd0ba5 0x15bc06085670852) (w 0x3f409d856d0ad2 0x17bc119810f024e 0xdb402b816d09c6 0x4400d8417082a)))) (q (q (q (w 0x15c00d8a6c80af 0x15e200860f007a 0x314437839313d9 0x3f600883490bb6) (w 0x3f407283930c25 0x4420080df0c1e 0x29b401e80570036 0x21e434a40fd8036)) (q (w 0x1d1408981550852 0xf413b871914da 0x1d409880571382 0x441b6801b0466) (w 0x15e00d8a9d01fa 0x15c03ac01b0ea5 0x3f6089808e80af 0x146438c8b370951))) (q (q (w 0x15c1c3801b0802 0x1c642148a6c80af 0x49e00d8057021f 0x1a2c34b883b0d29) (w 0x15c09382330846 0x105406080dc8277 0x6c1198075082e 0x4ec02b8127085e)) (q (w 0x6c55a801b153a 0x6e008801b0e8a 0xdc202bc76106e1 0x12e41b840758452) (w 0x37625e83708183 0x10ba093c42906e1 0x13341b8413b8962 0x6ce1c883708293))))) (q (q (q (q (w 0xdc20dec4b10729 0x8bc1b841bf896e 0x74626783708397 0x1d6a0ebc23106e1) (w 0x1fc41b841d98962 0x79e3be837083b7 0xdc20f8c7df06e1 0x21641b842018892)) (q (w 0x82637e8370840f 0xdc2108c7c106e1 0x17bc1b8421390ce 0x88644a83708433) (w 0xdc2112c4b10469 0x218c1b8422791a2 0x8b63af83708453 0xdc2117c99106e1))) (q (q (w 0x203c1b842318616 0x8e63868370846b 0xdc2123c93106e1 0x22641b8424f93d2) (w 0x986508837084a3 0xdc2135ca0106e1 0x12c4536426d8ff6 0x9ce2588a7484e3)) (q (w 0xdc213dc4b114bd 0x6241b842839026 0xa2637183708313 0xdc2145c96d06e1) (w 0x2be41b8428d9606 0xa7e51c83708533 0xdc2150c7e306e1 0x122c1b84215842a)))) (q (q (q (w 0xac62128370854b 0xdc215ac76706e1 0x4041b840d781ae 0xae62ed83708203) (w 0xdc215dc4b10f85 0x25d41b840ed81da 0x3ee07d8370857f 0xdc2161c8b306e1)) (q (w 0xf141b842c9872e 0xa161428370859b 0xdc213fc27f06e1 0x182c1b842d18732) (w 0xb5e17d837085ab 0xdc2058c0b106e1 0x154c1b842d99546 0x236046837085db))) (q (q (w 0xdc217cc74106e1 0x5e41b840b5816a 0x5de0bb837082f3 0xdc209bc13706e1) (w 0x44c1b8403b8076 0x21604283708227 0xdc206fc0df06e1 0x1c4c31740fd81fa)) (q (w 0x78e46b81e285f7 0x36107820b0019 0xbfe35c87dd0b69 0x29605280ef0215) (w 0x5ba077c3771349 0x6c34c416f826a 0x5ec40043018b66 0xc1e0a089f8860b)))))))) (q (q (q (q (q (q (w 0x1972184c1ab0245 0xc2e004800f12c6 0x8a15ac45b0569 0x4d407b430d89da) (w 0x3dc4b8864081ef 0x2a40da40f783d6 0xbd421c8b288153 0x57c0364135886e)) (q (w 0x6dc09d89f282bf 0x6de28c81ef03e6 0x2ab20f7c3c90d71 0x4d4133825d1386) (w 0x15443e4864e826b 0xc564b185ea85eb 0x3b218cc72100de 0x1d4a18ec34d037a))) (q (q (w 0x251405780c900ba 0x157c5988554863f 0x94e12981f48643 0xc8e31f8b310c35) (w 0x1c62192c2951091 0xcae05780c900ba 0x31c0ae88bb04d5 0x2bc17381bd0656)) (q (w 0x1ecc206874c8657 0xdac115840106da 0x6f417b8103066a 0x17400e80c70726) (w 0xcac250845302ba 0xc1a195c779015e 0x15c409884011146 0x22405782e70c0e)))) (q (q (q (w 0x17ac4568014860f 0x48418380c7022e 0xb9c014832b024a 0x22418f803d015e) (w 0x128410d8718802b 0x41c027802986d6 0xc18c872100a6 0x14e01e81e10222)) (q (w 0x41e022804f020d 0x14e088841b00a5 0x285407587bd07d5 0x63c18c872110d2) (w 0x78402985190802 0xe4c17983a1073e 0xf408888a31222 0x32029c0890006))) (q (q (w 0x5da006c08904b6 0x28d40cd89c70482 0x285400681230612 0xb2c0c780770a32) (w 0xe4c1c580890802 0x5420080af037a 0x954120826a801b 0x1dc006822a822f)) (q (w 0x5420082cb031e 0x1db408b81f4801b 0x1dc006833100a2 0xb2c28c8401031e) (w 0x3605781bd002a 0x12c02884a504a5 0x69c53d404b802a 0x18fc35286250b4e))))) (q (q (q (q (w 0xc8a016c02d07ba 0x4e414783211246 0xcbc0168107021a 0xcc4022804f0096) (w 0xb2c01e838d0652 0xe4c1d08911063e 0x2bc00a800d063a 0xdb41c18722805b)) (q (w 0xdac11584a10436 0x256c2aa404b80de 0x1164197861b0096 0x280c27780788097) (w 0x13e1978065034e 0x227414780b50dbd 0xcbc02786471246 0x2342b2404f88b2))) (q (q (w 0x9f427789c104de 0x159c2af81a701c6 0xcbc047803d009e 0x1bc014404f88b2) (w 0xf4027804a8053 0x2242025c2f30052 0x15dc136828f09de 0x12c24e836b00f6)) (q (w 0xbcc001803d0052 0xa622c832f011e 0x13bc32287731121 0x1bc03d826d0097) (w 0xcbc001849d06d6 0xbfc3a8404f88b2 0xb9c01d80fb0d56 0x22404784e9071a)))) (q (q (q (w 0x1e413484ba80f3 0x13c22c832f09d2 0xe4c1d0839f0052 0x23c01688a31222) (w 0x14c0de800d063a 0xc7c00a80af0596 0x2874501400d807a 0x1c644e0864d04da)) (q (w 0x2c4200ac08f09d2 0x52c0c740298272 0x23c18080ed005b 0x26fc016404f8112) (w 0x125a016c34d01da 0x2d415e850f015a 0x20bc17f83c90052 0xc0435587510e9a))) (q (q (w 0xbdc1c682e704d2 0xb4044839f0742 0x92c037804f09d2 0x6f41c982f705e6) (w 0xa61a682e71222 0x191c30d806502a1 0x8a44e0812100da 0x16c0f081070e6a)) (q (w 0x10fc01e82e70222 0xf40b5404f8112 0x2a9409e80ea80a7 0x1d44167828f052a) (w 0xc74047804f00a6 0x6f4488840104d2 0x13e1c983a105ee 0x1d4400a83291661)))))) (q (q (q (q (q (w 0x147c2cd832f153a 0x252410e4015807a 0x60c0f981ab0372 0xf40c7835f0eda) (w 0xe341c580150942 0xb200ac4a105e6 0xb61a680ed06be 0x13c01682690029)) (q (w 0x6f4179824b0052 0x94064831f0726 0x24ba00ac00d015e 0x9a40b2816302c2) (w 0x94064801505ce 0x186a006c0af001a 0x16fa00ac2f50aa2 0xa62e980258e1e))) (q (q (w 0xdfa016c08905f9 0x2243e6404f8112 0x196044820680b7 0xf2a003c089000d) (w 0x224419406f8112 0x1ee044899880f3 0x2892046c0891315 0x22448a40ad8112)) (q (w 0x2d60448a2e815f 0x2bfa075c0890865 0x22442b40fb8112 0x45e0448214820f) (w 0x2a02091c08903a5 0x2241c041398112 0x58604482d88297 0x4da0b2c0890c2d)))) (q (q (q (w 0x2240a341378112 0x2160448084828f 0x5ca030c08900c1 0x22403141738112) (w 0x226044830480c7 0x108c18b876b116d 0x13f41d182a5005a 0x121435981490cba)) (q (w 0x66e1308247068e 0x3dc39282950565 0x189c01e82690c82 0x84422384450b52) (w 0x1ad40dd8079005a 0x189c32e819b08b6 0x3de1308247068e 0x17020cdc7fd0ce5))) (q (q (w 0xb7459841a78b22 0x19920d5c5c105be 0x8ba0dcc1270ffa 0x9a42be41bb915e) (w 0x5bc41841bd877e 0xf431b865b06de 0x66a0e9c57d0cd2 0x9a44e181d30056)) (q (w 0xb7433286530226 0x1464076866905c2 0x127c0d386008337 0xb6c28c80ed0336) (w 0x69e28d819b85ba 0xb7427781b90cc1 0x100a0dcc66905c2 0xd340dc86730302))))) (q (q (w 0x69c08986530336 0x99c1ef85088303 0x194c0a481bd0812 0x18dc2e081250226) (w 0x604119865b007a 0x20d4339419b834e 0x604119865b0336 0x195c16f82dd034e)) (w 0x303 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281160255049905683988545575),(3,98967590600839),(6,14161666199),(8,16980386015),(10,1135012671697158205),(13,15101321425),(17,704545),(18,864753254016483358),(20,105556270645278),(21,139103321940141),(22,116561924391106),(24,837738257684373536),(25,515041091312990820105259696264),(26,1523827),(27,1116976276444995614),(28,864759853770866720),(29,1139547609688113266),(30,193),(32,927847086555775009),(36,614088986073629031045777547295),(37,69520319015320784275693615),(39,1013426478418354370),(41,16643711040),(42,544757696995631995089851752600),(43,1062978720179241074),(45,1121520016837673154),(46,16711803015),(47,58033752566804211332284463),(48,8523409194577598709928),(49,9187519002822127640591),(50,76171477279255118197964914),(54,15502671918),(55,1121515617918664857),(56,435807790716356108556700885127),(57,8633913922418194497550),(58,102816485367922),(60,1139532215182966941),(61,102816351092904),(63,113261375783055),(64,8781713157805590560972),(66,76473745609629226134683762),(67,8634004010904221769771),(68,557138609062179067750801113233),(69,5771894831),(70,75263934301253165546471581),(71,1523798),(72,851283145185796182),(74,4746559250687725748300001191387150),(75,579418808948415062281202778248),(78,1139534415615557826),(79,1053966022829670556),(80,400868200961138702),(81,15033630753),(82,66497856892333821558620298),(83,5030616993863256752251627412643854),(84,1017911382321029234),(85,1384512),(86,75263934305757314929655965),(87,8302034738949739716753),(88,1139547605325471858),(90,102815881175190),(92,5771894832),(93,13893066887),(95,465519862336850895076083253388),(96,134155586912370),(101,1884190),(103,1523815),(105,14228807835),(106,1139514622124294256),(107,124257364779122),(108,128655746531434),(110,134154512908402),(111,1013432524591038578),(112,508966136822898705),(116,16711942177),(117,8781492451183856763022),(118,122058340974670),(119,18777373921608059924054163248659177506),(120,7084112724291506929693),(122,138553901662240),(123,5132066194594120588763097979568224),(125,842272097640358027),(126,15167537238),(127,1139547610627408053),(128,9003006506854553919602),(129,1058472919313989746),(131,1013431425616593053),(132,9298167921727169372192),(135,16644923619),(137,15168135282),(138,13892812833),(139,98967590600818),(140,436899197002965021),(143,9187482957537333747745),(145,9187496478782919082098),(147,129208120270962),(148,105562780860449),(149,136904163729441),(150,75263934238194521875161121),(151,9298230999068712607914),(152,83572547919905),(153,16643842078),(154,1121527164602794156),(155,8671010165468115255410),(156,98967926169768),(157,15705333875),(159,1008928922346332303),(162,7084391966160370458656),(163,68010268698597348613554329),(164,139104933027954),(165,954878033860771985),(166,127008761233583),(167,1116976278525190177),(168,282282671486287045049010348046),(169,9335065933273478987933),(170,7084112724291507142688),(171,873790146729820294),(172,873792345753075846),(173,614088988804170536305061609606),(174,124804368777350),(175,1040454674191745088),(176,9335173996571838972018),(177,873793445264703622),(178,75263934305749616066535569),(181,136352327458880),(183,1008889885924794401),(184,4021872137214577958926),(185,8228058602125911007374),(187,124256961839218),(188,1139513521471725682),(189,8301958157414907936913),(192,136901747949635),(194,1040428282691068039),(196,8486344542704291070066),(197,16644882544),(199,123160269013145),(200,37782510941182860168790047),(201,71032730835097308901007530),(202,1135033555773513760),(209,8523418181985509957802),(213,6107455547),(215,1135043460707270770),(217,117112149532786),(218,124258908258418),(219,571995703365190030847307464819),(221,76171477063051547073921138),(223,134704335839346),(224,139103993389281),(225,1053944579064422538),(226,1139547609016713330),(227,9298276030114096889970),(229,12550824050),(230,124259109585010),(232,136905641074802),(234,842266599142613106),(235,12013690994),(236,136352327688256),(237,124258908332146),(239,864793393506025505),(240,12886179873),(241,8634004070283553923110),(243,9298276030116244635762),(245,1008911879848075288),(246,123160269160512),(247,1135043460572577885),(248,102815478497394),(254,355820107844632593),(256,1139539363686424690),(257,123616834470152191827386402),(258,1040454121281675434),(260,1058473471284658290),(262,623992509561175410432277266479),(264,124259646742642),(265,1062978720179503218),(268,134155586928754),(272,124259378307186),(273,3948013104425213583391),(274,837760800223543411),(275,1139547610090528882),(276,9298217486069330952306),(278,1139547610090455154),(280,8671014676764458287218),(281,15101321294),(282,134155586723954),(283,282282671486287056044932063263),(284,103366643761266),(285,20771621605574722358532351492748804162),(287,123314123386405015691821122),(288,15705358563),(291,1139547610761625714),(295,138555109695602),(296,1058449279075852402),(300,1058470172212961421),(303,8781708649255476093074),(304,1139547609687883890),(305,70730388533078430749868174),(309,124256760512626),(310,1058472919582457970),(312,2031731),(313,1884275),(316,481918149437308975),(317,10469924892),(319,102813934870642),(320,954879133305340103),(321,1058472919582482546),(322,131404190081138),(324,76171477063035601873322098),(325,124255217016946),(326,103366643507314),(332,7158183480144126066802),(333,9298212968724599636050),(335,1139539910891774066),(336,102815746965618),(337,942110),(338,1139547610090733682),(344,1139547610090717298),(346,9335174024612338540658),(347,113259563843727),(348,103366643630194),(349,942167),(351,134155587002482),(353,53801811172329814988398618),(354,1116994972370542650),(355,1135035757279961163),(356,6899852479377263607922),(358,846779544417386610),(360,1121520566325100658),(362,123709890117662),(363,1139547609687761010),(373,1067480120246526125),(374,1139531664151781490),(380,37783138157505163483897887),(381,864793393506418749),(388,932341891634405515),(389,1008913531800797217),(390,942113),(391,34156102363165156679475231),(394,8265006116423945207841),(402,4169256927072885145629),(403,9298280532064926589067),(407,1425454),(409,113263389532298),(421,1117015865776078881),(423,3948067152569081397327),(425,1135043461982658740),(433,123155503849561),(434,123155503775833),(446,563009333223759931),(457,14228807826),(461,14564352151),(469,1135012671696617504),(477,1013430876330262673),(491,71939757254709658328088714),(509,139101979648157),(510,130304208887976),(511,138553297805468),(515,7084234324780316819535),(531,1053965468308422745),(536,9298167872247065698336),(551,1884272),(555,544997684231667760),(561,136355079848104),(567,1040445325188653191),(568,1139547610359202005),(572,1044962122311000233),(588,138554371571884),(609,62126769299473),(610,15436316700),(611,8744265651027836411951),(620,139104932823221),(624,138555110105300),(625,1135043461982617780),(632,1837534626316075094),(634,842259452384034902),(641,113257214238735),(643,1139535512979595432),(644,9335151504415446753448),(651,579424553153906724231464738985),(654,15089887040847405711394),(657,14647165200672710262850),(660,8633580679687484071950),(663,80273610948638),(666,15052993570294320398402),(668,1035908187906162790),(670,98967590600816),(676,1053922586415644778),(696,105563586494497),(698,684627416971264024),(708,810742502202212376),(726,837738256207978528),(732,1135009366719078432),(733,15772401839),(742,9187491972433707212945),(750,837749804301860922),(751,864771402066083904),(752,8781708649256550039720),(753,927847082864812096),(755,98967590600790),(756,80273610948698),(760,837722862441324602),(761,8633490607695070879803),(763,8633923006042299809964),(765,1135006073687965820),(771,123158188458017),(780,1121523315976560841),(785,136902083837985),(815,1040455773703446707),(822,35738087563289),(831,66498779342142890883367052),(849,873801144060690566),(852,65289410557456870878118033),(855,1008905284121591904),(883,1117019716348928168),(889,216198623455862801),(890,35737282281489),(903,62126769430560),(904,85769423954013),(907,1884281),(908,2031846),(912,123158188392481),(917,68723839295520),(920,80273610948694),(926,14899863727),(930,16913465468),(931,85772108431393),(933,127005539819670),(934,16644833376),(936,16644522042),(937,2031646),(938,71938244450550581229363334),(945,15973753039),(951,562985691509030944),(955,130857387450534),(962,138553498763357),(963,1071985917487980717),(966,68723839074333),(968,6494024117452704669832),(970,563013732679901276),(971,702645111263797276),(975,8670987650768647307402),(976,4612194984015327404091),(978,71939720181062681064751242),(980,12684107808),(984,1071985919098314891),(985,136354475475033),(990,1071960626908471438),(991,16913375373),(1002,12885844032),(1014,136905573990569),(1015,121502545149984),(1017,562985691509047322),(1019,3947873480190233665565),(1026,481939042305957930),(1027,1103511113872875695),(1029,515043509127709532471063355532),(1035,35737282281502),(1038,563003285842886688),(1039,1139514620849135674),(1040,8375384821547146109007),(1041,15772401871),(1047,414381199000559647),(1052,15772475614),(1054,563003285842821152),(1057,95665095450656),(1059,1013431975707648145),(1060,508942496047685664),(1063,1071953480082833547),(1069,10805059632),(1070,472934588944343054),(1074,15503966415),(1078,508960090113040416),(1082,16644685902),(1085,95667175825440),(1087,35738087759904),(1088,139104597278893),(1093,102816485187738),(1094,1139540462862180509),(1105,14564352146),(1116,508950193299922958),(1124,508942495175229454),(1125,7158183480143924772998),(1126,292766964282294289),(1127,1035911484024561697),(1129,1071985919098724522),(1130,1071983720075436211),(1131,113259361722383),(1136,927847080649941007),(1141,136349643104280),(1149,864790096045736000),(1153,102816283992218),(1154,8781690634858308878470),(1160,14832787602),(1164,71937949244090909535092874),(1165,1139539913509036205),(1166,1884250),(1167,8781690634858308952198),(1169,292766964282286097),(1170,15503966383),(1173,12483518599),(1175,136351522848936),(1179,128651249950750),(1184,1004399485672153223),(1191,1908953),(1194,129208119345182),(1199,436899197539835933),(1209,9150657044280012767398),(1211,71335294344913888814252206),(1212,1103480874954039442),(1218,15033327712),(1225,1139541010403442861),(1226,124806650757288),(1245,9298230999068712509610),(1248,16644177936),(1249,16711966892),(1254,3948017612972643278879),(1257,8634085138372831223839),(1262,35738154688537),(1285,589329282504856493531709431974),(1286,8781708621217057087630),(1292,4612194960923368480800),(1293,37783101309053013278023727),(1302,9335061411529963667552),(1305,1008859097451585568),(1309,8781438402490165370912),(1312,3984933612520189845534),(1317,1134992872366792736),(1323,1053967118582825098),(1326,29319845736439718850330655),(1329,29319808824921777947009053),(1330,8633724794875492786192),(1339,16644882462),(1343,16644571200),(1347,16644243480),(1348,1053944574902657067),(1349,927843781712404495),(1350,16913318012),(1358,2031706),(1364,7084031653450363699214),(1365,8633940961610292527118),(1369,1134990677303369817),(1370,2031728),(1372,15435980912),(1394,878307482668359705),(1395,113256207958097),(1400,864770296446795790),(1401,927847086018650154),(1405,1008911882129981473),(1406,1022419930287661190),(1414,58033051509449222906961949),(1415,1022411130838671439),(1424,7674696810111240904840),(1425,9150638968849547518027),(1426,121509860958346),(1428,8781695141208057823432),(1429,107212048482320),(1432,409872651033993247),(1441,126457662333006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574829 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x194c0c084e90cdd 0x6040d5861c8303 0x60632984ed0cae 0x4320cdc1870205) (w 0x25dc0eb828b0152 0x2c9423b815904b2 0xf5c3cf82e50666 0x244433f40a98226)) (q (w 0x4f44bc41a78726 0x138a0d5c10b021a 0x6ac108810708b6 0x14409781a70182) (w 0x1ec40bb85e1008a 0x37c054800f0016 0x49c24d84010022 0xf40cd8209032e))) (q (q (w 0x11641c81030306 0xbbc0e681d702ad 0x234c46a802c80a3 0x2c13581270936) (w 0x9b401683030666 0xb8c093849b11a6 0x43406f40a9808a 0x1efc01e825f0a36)) (q (w 0x4bc0d983a1046a 0x15c16881d1010a 0xb8c24d88d3026e 0x49c0548211008a) (w 0x55c19882308183 0x59c4b98463004e 0xb8c093849b0932 0x126c469826d00ae)))) (q (q (q (w 0x49c05482f3008a 0x2a40e681d70182 0xb2013c1c1024e 0x15e1718303065a) (w 0x2a612681c90581 0x49c10c84f70461 0x30414080648183 0x15c04082f100cb)) (q (w 0x70402281270936 0xd5c20c40578426 0x88410880810802 0x126c109805705ee) (w 0x8a202bc045024e 0x15c23b81c105ee 0x1940224081804e 0x8a2022c0810382))) (q (q (w 0x15c23b81c105e2 0x1d8c0224027804e 0x2fa013c49b004e 0x37c0d5841304d2) (w 0x146c01e81130152 0x9ac1c9824303ce 0x864005804d0086 0x44c0c181c28087)) (q (w 0x13627b8b28808b 0x10e01380430089 0x14bc2a489cd0bb9 0x1382022c1870bd2) (w 0x100428c83ff009a 0x26c0f1404d857e 0x48c226831b0066 0x6bc197808309ee))))) (q (q (q (q (w 0x41c01e818302fe 0x5d402181d5009a 0x34c002800b120a 0x8441738393037e) (w 0x104c200801b0a32 0x6d2005c027057e 0x1dda019c00b03ae 0x37c083800f008a)) (q (w 0xcc01e81130cbe 0x9c00581b50466 0x85a005c3df0a32 0x1a019c80b039e) (w 0x27742ba404384ce 0x14bc2ef828904d2 0x11601e80e701ca 0x2ac3a989231381))) (q (q (w 0x6640cf832f0126 0x9fc02180070376 0x3e415382ab008a 0x8e40bc828f01e6) (w 0x161408e85c8800f 0x46c2df40458c7e 0x136098857b0aae 0x15e2e18ae50afd)) (q (w 0xc2a032c4ef119d 0x88415240818026 0x3940938a568107 0xa3415c811303e2) (w 0x8041524093818e 0x10e12e80428137 0xa6415382ab022d 0x1e5421a823a8153)))) (q (q (q (w 0xc441b2848706ea 0x1024205842706c6 0x101401e815f02de 0x1032055c18107ca) (w 0xd9420340a18142 0xf3c08340c18d6a 0x396294868281a7 0x372069c0d3028d)) (q (w 0x107402781b3074a 0x1b92073c1d70026 0x47407383f70e56 0x3b4317803d0c92) (w 0x13a073c5d3069a 0x13e20f841b07e2 0x146a073c01301ce 0x59455a40f3850a))) (q (q (w 0x9c1b680e481f3 0x1a9c55a844f015a 0x1a0c07c856900ce 0x163c2e9801301ce) (w 0x13e069804e80cf 0x5ec04486a90059 0x4a406e80b30366 0x2ad2044c0b70026)) (q (w 0x19e03380ad84d2 0x1cac37283f705ad 0x99c079853d0c5e 0x50c324811104ba) (w 0x24940c540b380ce 0x192408880b310f6 0x19e03381410286 0x13841a983a70841)))))) (q (q (q (q (q (w 0x31412d82690112 0x174c088811d0b1e 0x75c03380110036 0x1b92044c03d0c92) (w 0x192400880318062 0x51435340b3807a 0x1b9404480b3007a 0x19e03380110d2e)) (q (w 0x1a5a027c13d009d 0x13b403340898576 0xf4455a40678d2e 0x3c404286e48167) (w 0x7840598ab5089e 0x19c2d886a70026 0x2ce01e80890d2e 0x37c07982fb059d))) (q (q (w 0x2cc3a3803d0c92 0x8b2033c08900ce 0x1b9455a82d71386 0xd94204881d07be) (w 0x75c3248125015a 0x1ad42e986a7007a 0x604291406780ce 0x2ce0c08534815b)) (q (w 0x3ba05bc181047d 0x1c15040d38302 0x39613b808e800f 0x23a073c4f5011d) (w 0x127c50640918122 0x3c62508a0a81df 0x15207cc1690a2d 0x654072405582da)))) (q (q (q (w 0x186c3fb859e81cb 0x1912086c6470b7e 0x12c047411b89de 0x48e16383548097) (w 0xa62094c85d095d 0x6c40e482410126 0x96c13281c70bf6 0x7842ca800704d2)) (q (w 0x193c0e58675023a 0x1c3c3724093807a 0x4be197803d0c9e 0x6a4098c7a9050d) (w 0x1d1412e82670bf6 0x4bc01e864f0396 0x4bc04985d8825f 0x1d4c0248a9c8127))) (q (q (w 0x10841ef875109d2 0x23c00d8233129e 0x4f4010851908a2 0x59c12b823d04ea) (w 0x7400f822501be 0x157a024c03d000a 0x28ea097c5c90986 0xc40978805034a)) (q (w 0x1fc06c81dd00da 0x41c21081110282 0x12427d845b0466 0x24211824108a2) (w 0x44200801b0a32 0x7c11280df0042 0xc601e8005003a 0x2fa024c04d01e9))))) (q (q (q (q (w 0x1fe02c81411642 0x4400d80498092 0x364134871881b3 0x24ac28c803108a6) (w 0x95c11e80170042 0x7400f822501be 0x1c62018c03d000a 0x89401880d9804e)) (q (w 0x41e002801d003e 0x9c08382690091 0x24ac00d80110062 0x37c12b823d002e) (w 0x1400e801f044a 0x114438c4017807a 0x5c08b81a104ce 0x7412b8225047a))) (q (q (w 0x1464002801f0042 0x76029808e802f 0x1e9436e830f065d 0x9c42748ab5004e) (w 0xc119808f0a32 0x7438c8187002e 0x7e274808e803b 0x175a00ec01d0ea1)) (q (w 0x9a400ec01d003e 0xc612e801c8043 0x1640178033017d 0x5b4002814100fe) (w 0xbe026887a800b 0x84495801b000a 0x13b4133803d01be 0xc48c801d011e)))) (q (q (q (w 0x3d2002c519002e 0x5e04784ef119e 0x61c002803100c1 0x740088267002e) (w 0x9c32340058042 0x1b43248a1b09da 0x186c31d863f0236 0xf404780050c9e)) (q (w 0x132002c4010022 0x640638007012e 0x7c413f80df004e 0x6c00184ed02aa) (w 0x193c0c3800504ee 0xf431f863d0022 0x22a00bc06d03ba 0x2e200ec01709da))) (q (q (w 0x61c0db81f709da 0x14200801d065e 0x216c210401d802e 0x92406e81010736) (w 0x250407581f7048a 0x72c00b801b0a32 0x140c381f104fe 0x25c0174021803a)) (q (w 0x1c00c80c70042 0x7c413f80df004e 0xf40c38017003a 0xe002801b0006) (w 0x5e12082730225 0x1c0d88043021d 0x5c139811301be 0xe0018005007a))))))) (q (q (q (q (q (q (w 0x162ec81250c9d 0x5340e1849b07ad 0x56417282e302ba 0xb2415d8730802f) (w 0x14e200bc0170033 0x5e00c8017019e 0x6629c84ef0e61 0x7cc0fa81990271)) (q (w 0x1600286ba803b 0xd52010c14f0c99 0x2ca017c8b914ca 0x13b42c140318a3a) (w 0x2acc3d981490067 0x22042c440498b0e 0x15ca029c7ed09b2 0x160c01e81eb14ba))) (q (q (w 0x2acc024805307be 0x15e43d983b50b0e 0x9741fe823880ff 0x22e15f85070a22) (w 0xcc2c287ed00fe 0x1242c38ab300a6 0x1a8a024c3b50f66 0x47c0f54053864e)) (q (w 0x25e01e815480ff 0x16142c185730322 0x1ecc03f80490b0e 0x14643aa40498b0e) (w 0xab44218655011e 0x179c01e863d011e 0xd94201805d04ba 0x2acc02483bf0f66)))) (q (q (q (w 0x39c3c6879680ff 0x100c02e80531206 0x18f432a808f0f66 0x1241df84ff007a) (w 0x1ecc12e85e700fe 0x1ecc1338049077e 0x22a03fc30d130a 0x179c16b808b8292)) (q (w 0x2ce047826704ba 0x2a43cb829d0585 0x18f432a840300ba 0x179c48180db007a) (w 0x23c0e5826704ba 0x1a2c3d980b31566 0x12603f8049077e 0xf641ef803b0861))) (q (q (w 0x1a7c1da80e3075a 0xf432085cb0c4e 0x1243d9807f0d1a 0x28b44c982468167) (w 0x1a7c0aa868c8173 0x2e435d803d04ee 0x2cc0e5825d0d5e 0x1243d9807f04ce)) (q (w 0x1fe045803a8093 0xfb2024c0a30091 0x2b429b872b0cda 0x22e598882f066e) (w 0xf431e878d0b49 0x14c2f3890301ce 0x195412e869d04ce 0xc1388011011e))))) (q (q (q (q (w 0x28e18682bb0092 0x37c31e87a90531 0x93c047803d0006 0x2b602480110146) (w 0xeb40138b231661 0xdc05182c50e32 0x12435584010d0e 0x4404b86ea806f)) (q (w 0xdc13b83c30d56 0xde02480ad0786 0x25e00180a901bd 0x2b60478655007a) (w 0xeb4091882f02a9 0x440318027075e 0x3d401e8267015a 0x124051801107be))) (q (q (w 0x88c01786d88167 0xebc1d6812302aa 0x2b40088063004e 0x50407a803d04ce) (w 0x6c1da80b30842 0x12401e80df0022 0xeb4045402f8146 0xbc33d86210c76)) (q (w 0xee41e08401080a 0xdc133803d015a 0xf41d580490146 0x16fa045c0490022) (w 0x442ec803d0e56 0x22e024808b0b7a 0x37c08b8afd1205 0xc12e81cb0226)))) (q (q (q (w 0x22c059c267007a 0xde0518049006e 0xbc2c2408b950e 0x100401b85810ae6) (w 0x22c059808b0092 0x82017c0a30092 0xbc01183c3007a 0x191401385f2806f)) (q (w 0x186c01e83ad09de 0x100401e8041008a 0x44421083df0046 0x28c02483b50036) (w 0xb52045c02f023a 0x444210808b0146 0x1241da801b005e 0x12405180370166))) (q (q (w 0xbc01188eb006f 0x9c2f985788117 0xeb4277858b0166 0x10841ef80230146) (w 0xed400d802f0222 0x100401b85810b0a 0xa62017c08b0092 0x257c2d24037855e)) (q (w 0x43c055869d006e 0x100c2e380bb0e2e 0x3f432a869b005e 0x126138808f0d16) (w 0xa4c189818d0061 0x21fc16780cd05a6 0x297420683e307c2 0x1d440f686c70bea)))))) (q (q (q (q (q (w 0xf401784e9153a 0x16d2018c0490186 0x5544af8093006e 0x9dc01e84e9153a) (w 0xc405d811305d2 0x9c401784030ea6 0xf4303874d0092 0xc413880d88063)) (q (w 0x126032811a806f 0x3f404f8b0f000d 0x19dc34a803d09ca 0x100434d808f0d16) (w 0x22e395815480cb 0x193400886eb0d56 0xc401b80650042 0xc403284e9007a))) (q (q (w 0x13bc2c54031806e 0xc60188a86806f 0x146409a81b10261 0x440018053069a) (w 0x210a029c08f0caa 0x4ec48286970306 0xd34201800300a6 0x3ec46540538a32)) (q (w 0x39c44582670122 0x174346895f04f6 0xbc02986770802 0x195404782730062) (w 0x1f54276868b09da 0x17405485a480a7 0x2b4346840312be 0xc4017868b04ce)))) (q (q (q (w 0x1960298655011e 0x3da048c25d0061 0x102435881270f52 0x52416b83df057e) (w 0x40a04fc031005e 0xcc41ad802d00a2 0xa0c30c82e5065a 0xb4a016c05d024e)) (q (w 0xf8443f86e501a6 0x1b2c31a840d14ba 0x16e401780ab0bf2 0x3d40848031005a) (w 0x100c0488117013e 0x99c03284ef03da 0x4d2016c03100a6 0xec4091409f8a32))) (q (q (w 0x22c2d640a38536 0x186c50d86488157 0x2ac31f864700da 0x9c11980630146) (w 0xb4008840101ea 0xb603280530062 0x1fc0e280b11145 0x554204869e80ff)) (q (w 0x240c03f80930f0a 0x24402e81170152 0x99c032802f0806 0xba40e582770062) (w 0x25c029802d0226 0x99c016811305d2 0xa8c016c0530062 0x16fc04585c680a7))))) (q (q (q (q (w 0x172420180110bb2 0x1fbc16b4065805a 0x45a03fc031005e 0x20742ec807f0122) (w 0x10042e585c9005e 0x194018805304ce 0xbe186802d805a 0x181c200809f0061)) (q (w 0x191c0a8861a80a7 0x10fc08e806300da 0xf1c02a880a80c7 0x15602c8421079a) (w 0xc054806305a9 0x14c02a802704ce 0x15c00d84010082 0x4443038571009a))) (q (q (w 0xbc133802d008a 0x181c016402f8062 0xb402480228083 0xcc017c03d005e) (w 0x10601e80408067 0x15400588210b1d 0xb4088804d00a6 0x161400d80270b1a)) (q (w 0x10042c080110b2a 0xbc019826701be 0x160c01b80310082 0x9a4005c03d005e) (w 0x64a017c271005b 0x1ef2018c91b1376 0xc2019c78706ba 0x247a018c519035a)))) (q (q (q (w 0xde20085190006 0x16d2020c25b0015 0x1d3431986ab14c6 0x2c134808f09d2) (w 0x126175888c808b 0x7bc0248265125d 0x1d3454e8a5d07be 0x2c0c7804109d2)) (q (w 0x2c1348751011e 0x11601680450e32 0x5f423c819d01e1 0xbc0938031022e) (w 0x126137800a8063 0xfec03c806f0569 0x14e017800b05ae 0x26412080510295))) (q (q (w 0x23c274834a80a3 0xf7c3d04055808a 0x4ac05280670c82 0x1ef41848315000a) (w 0x274c237805300b2 0x1240188173022e 0x444201818f0a32 0x1c8409f808103c2)) (q (w 0x99c0228afb0016 0x142002c02f00aa 0x1c402c80ef0612 0x1240b9811703e6) (w 0x4fc02a8267000a 0x4440f087210102 0x2c0c78519008a 0xb43a9802f0806)))))))) (q (q (q (q (q (q (q (w 0x1dc1644005807a 0x7c400e81a3018a 0x10408981cb0176 0xbc00585190306) (w 0x2c0c780050806 0x37400680b4803b 0x35c03a8241100e 0x36017800b02da)) (q (w 0x44c11c80330481 0x45c0d4802f0a32 0x1c62006c00d005e 0x342014031803a) (w 0x99c002800b031e 0x1d2a002c01d0062 0x6140b1815b03ae 0x2654105884f040a))) (q (q (w 0x14640c187770dce 0x1fcc319400d805e 0x2c1328060803b 0x72018c041000a) (w 0x13a454e875101c6 0x138c06e821f011e 0x41408580bd1222 0xfc023884f039e)) (q (w 0xc413182b700fa 0x4f420085190e8a 0x44013800b01be 0x60c0028003005e) (w 0x1d4c02081dd00da 0x3410780f8803b 0xdc020801d001b 0x760178005004e)))) (q (q (q (w 0x2a743a882370db9 0x23c20084e910ea 0xbc0028027087e 0x9a43a9801d065e) (w 0x1400880f50016 0x994054401d807a 0x2c001811305d2 0x74001c005005e)) (q (w 0xf4017800501be 0xbc013800c803b 0x27040208005006e 0x740ee806d0242) (w 0x29a006c00b04d2 0x1ac00e8023005e 0x14013843f065e 0x100443a800d005e))) (q (q (w 0x1c640058269000a 0xbc06f8003005a 0xb63a9800d800a 0xbc013893706f9) (w 0x342df80110bb2 0xb41e8842107be 0x444002801b0016 0x2e00680cb003a)) (q (w 0x37c00580030b79 0xf4002802f001a 0x208a002c5bb0007 0xc492400b8006) (w 0x1c3c008c32f001b 0x80c05b84f08037 0xf8c167829105a6 0xdbc21f840b081a))))) (q (q (q (q (w 0xb60018838803b 0x219200dc01b1569 0x7c326402f8006 0x2bc010401b8036) (w 0x13a43a689c10ce2 0x48409281e10046 0x8c0b5801b0006 0x14197401b8036)) (q (w 0x7e0a6832e800b 0x44402783bb0099 0x6c38c40318006 0xce39586888037) (w 0x188201bc83d0c69 0x99c0b0403f8be2 0xf7c38882d705da 0x582020c08f14ba))) (q (q (w 0xf9c16b85a305da 0xdbc0478a5d07be 0x99c573803f0082 0x102c1ef8260808b) (w 0x189408c859d103e 0x1c3c02086a6808f 0xcbc5198045008e 0x1b92006c267001a)) (q (w 0xdbc019404185f2 0xce573803f0082 0x1a2436585f90039 0x13cc01b80410e56) (w 0x42401985b90036 0x3600d8035001a 0x9ca00ec70f1571 0x7fc0944033801a)))) (q (q (q (w 0xfc002862f1516 0x64454640378c56 0xed4436844e8083 0x29741ef80410076) (w 0x6c01b808f1686 0x23a01bc033001a 0x188401f862d069e 0x20c01d403f8c56)) (q (w 0x23c52e83df0082 0x3401b8241007e 0x3448e80330036 0x3406786b08067) (w 0x2074573400d8066 0x1cf41974033881a 0xc42340378006 0xfe00180ec8077))) (q (q (w 0x3ca020c00302c9 0xc0a940458006 0x11e0ee81888007 0x782024c1dd0bed) (w 0x15c2001c1110006 0xf4402d804d0076 0xf4402b403b8006 0x1762001c03b0006)) (q (w 0x10201dc5d31432 0x234018404f8282 0x18e40ef80318222 0x131c1234051807a) (w 0x5c2029c849051e 0x7f4070806906e6 0x174c02985c480ab 0x15ba029c5bf0b96)))))) (q (q (q (q (q (w 0x29da02cc6df00aa 0xbc02dc03d0036 0x18e275864480c3 0x7401b4065807a) (w 0x884238403780ca 0x19e067864480cb 0x33c3154069807a 0x18403282a480df)) (q (w 0x3d400580370482 0x9a4303400b805e 0xde01e80610016 0x48402b85cd1655) (w 0x45401b80510062 0x444030805d007a 0xc409640518016 0x1442df85c3006e))) (q (q (w 0x2e030803d0016 0xf4275802d0c89 0xc400688168063 0xc601e800b000a) (w 0x178c47080a1011d 0x1401e863b0c82 0x115c2eb40378016 0x174c00585c506de)) (q (w 0x14c01d40518b9e 0x172c4aa81ff00a2 0xdc00685bd0ba6 0x2c01e80050062) (w 0x2c554863a8063 0x19a01bc8e1007a 0xf4006803d00da 0x44065403b8016)))) (q (q (q (w 0x178c01b403b8076 0xf400686410c8e 0xa401d800b0062 0x1882006c03d0076) (w 0x392014c00b010e 0x6c00282410136 0xf406785cf0c56 0x74018c273001a)) (q (w 0x113c19284c4803b 0x1bc018800d009e 0x233201bc05b00d2 0xfdc2b28513051e) (w 0x23c07284ef0292 0x1bc01b804b00b6 0xc4006803d003a 0x4c00c401d80d2))) (q (q (w 0x2600e8009001e 0x154316400f8022 0x6c3a940138aaa 0xf40864019807a) (w 0xf404280151092 0x640078035004e 0x5200ec00d0012 0xc601e828f04c2)) (q (w 0x2c01486f30ab5 0x162009c0130053 0xb3c3b7828f04c2 0x25201bc0290026) (w 0xf430d85bf11c2 0x274018403b8016 0xf34424803d002a 0x9c01d804f003a))))) (q (q (q (q (w 0x10fc01a800d0032 0x4a00ac00f0012 0x1cc009c1ff0ede 0xec0ff8085041a) (w 0xd40068019004e 0x5446b8009087e 0x1ca00ec00b001e 0x28a018c00b11ae)) (q (w 0xa401b8013013a 0x235c00e83cd0062 0x9c01d81ff002a 0x2c0078035011e) (w 0x64004843f001a 0x417d82788027 0x21fc0fc81fb009e 0x1b640f281e915e6))) (q (q (w 0x23c27680271512 0x64004843f001a 0x18bc01e86490d82 0x2c009800f0a06) (w 0xf400d85c28003 0xa5c33a400b8002 0x23c27688490562 0x187c335801f0016)) (q (w 0xba417382e30c72 0x601e80090002 0x132004c0410c45 0x400c803d04d2) (w 0x6407480008017 0x44401e800b0012 0x6a004c0010032 0xf42e1805704d2)))) (q (q (q (w 0x9dc000c0090002 0x2e15480008013 0x2006c1db0001 0x89c000400f83e2) (w 0x5603d80008027 0x200cc2390001 0x11c000401b84a2 0x7e0248000803b)) (q (w 0x2004c00902a9 0xb340004027807e 0xae01580008053 0x2018c5090001) (w 0xa7c00040358226 0x1e0038000806f 0x201dc0d50001 0x24c000403f808a))) (q (q (w 0x15c4027804c8003 0x9041398034808b 0x1c3c002c011000a 0xb438780628023) (w 0xb455c8005007a 0x178c01e8aaa806b 0xf431d88e10c82 0x22401a80050022)) (q (w 0x2c42488fa808f 0xac00a801f051e 0x2c342cf400b807a 0x193c02f8647009e) (w 0x191c00282670016 0x1c3c01a8047007a 0x13b433b4015800a 0xf40ec4015802a))))))) (q (q (q (q (q (w 0x56002870f002a 0xac01d80ff0a79 0x5600a8088803f 0x542e9803d0049) (w 0xf43ea4015800a 0x560178014804b 0x14012870f0da1 0x56186801509d6)) (q (w 0xfc02180c90039 0x54002802d006e 0x740168718803b 0x1914277863c803b) (w 0x10c38c4025805a 0x7a40ba800f0052 0xa3c00c801b034a 0x54013806b059e))) (q (q (w 0x174a00cc02d000a 0x9400c801b8022 0x13c38c40198c0e 0x1c3c37a8a4b0ad2) (w 0x740168025000a 0x23242c7401d8032 0x14013806b023a 0x4cc00a8007034a)) (q (w 0x1340208025119e 0x6400e811103c2 0x178c5544019805a 0x961ef8030803b) (w 0x9c002806b0039 0x643208647002a 0x99c01280c0803b 0x2ad401380130292)))) (q (q (q (w 0x181c00a801d0022 0x16fc303801a8027 0xcc35a40138026 0x44009800106ca) (w 0x6e3038015003a 0x16fc2e589371481 0x1400980010036 0x4e00a80270032)) (q (w 0x18f2001c0030015 0x99c00180010072 0x192400a80050026 0x5ac00980450032) (w 0x2435340038c7a 0x1a5c133801f0002 0x4c0228011002a 0x2ad2000c0030032))) (q (q (w 0x13a401040098022 0xc00080090046 0x41a680268003 0x9a4000c03d002a) (w 0x31406380168007 0x3c06887910002 0x7a40f2817503ee 0x6940008015000a)) (q (w 0xc0048a7e8003 0x140008af08013 0x4440f08007034a 0x9c002806b0012) (w 0xc3a94001802a 0xba4000c03d0002 0x1617380008007 0x3415d86550001))))) (w 0x50006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h55 h59 h79 h91 h92 h95 h107 h109 h120 h123 h125 h128 h143
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u151 := (R Z3540 u211 211)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574829 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1192,(R u127 Z2416 127),Z4020⟩,⟨(R Z351 u79 79),Z1478,(R Z2751 u125 125),Z4109⟩,⟨Z716,Z1763,Z3197,Z716⟩,⟨(R u91 Z960 91),Z2044,Z3928,(R u91 Z960 91)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1259 u27 27),(R Z2487 u128 128),Z4053⟩,⟨(R u1 Z426 1),Z1528,(R u127 Z2849 127),(R Z4126 u109 109)⟩,⟨Z785,(R u98 Z1838 98),Z3489,Z785⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u98 Z2152 98),Z3948,(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1322 82),(R u59 Z2602 59),Z4070⟩,⟨(R Z510 u66 66),Z1548,(R (R Z2964 u123 123) u125 125),(R Z4145 u120 120)⟩,⟨Z818,(R u98 Z1942 98),Z3849,Z818⟩,⟨Z1074,Z2232,(R Z3967 u79 79),Z1074⟩⟩,⟨⟨(R Z298 u66 66),(R u92 (R u91 Z1426 91) 92),(R Z2696 u120 120),Z4091⟩,⟨Z628,(R u34 (R u1 Z1669 1) 34),Z3016,(R Z4162 u120 120)⟩,⟨(R u82 Z901 82),Z2005,Z3909,(R u82 Z901 82)⟩,⟨(R (R Z1150 u31 31) u151 151),Z2330,Z3992,(R (R Z1150 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1210,(R (R (R Z2458 u47 47) u64 64) u176 176),(R Z4024 u109 109)⟩,⟨Z382,(R (R Z1496 u95 95) u125 125),Z2767,Z4113⟩,⟨Z720,Z1791,(R (R (R Z3201 u61 61) u64 64) u190 190),Z720⟩,⟨Z966,(R Z2060 u120 120),Z3933,Z966⟩⟩,⟨⟨Z139,Z1268,Z2525,Z4058⟩,⟨(R u65 Z441 65),Z1533,(R (R (R Z2880 u55 55) u64 64) u184 184),(R Z4130 u109 109)⟩,⟨Z789,Z1852,Z3553,Z789⟩,⟨Z1051,(R u98 Z2161 98),Z3952,Z1051⟩⟩,⟨⟨(R u65 Z232 65),(R u92 (R u82 Z1329 82) 92),Z2633,(R Z4075 u120 120)⟩,⟨(R (R Z560 u79 79) u107 107),Z1552,Z2978,Z4150⟩,⟨Z823,(R u98 Z1949 98),Z3868,Z823⟩,⟨(R u82 Z1107 82),Z2262,(R (R Z3971 u79 79) u109 109),(R u82 Z1107 82)⟩⟩,⟨⟨Z310,(R u92 (R u91 Z1430 91) 92),(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z4095 u120 120)⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 (R u65 Z1695 65) 98),(R u63 (R u59 Z3024 59) 63),Z4166⟩,⟨(R u82 Z907 82),Z2009,(R Z3914 u120 120),(R u82 Z907 82)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2339,(R Z3998 u109 109),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1216,Z2463,Z4029⟩,⟨Z395,Z1501,Z2789,(R Z4117 u107 107)⟩,⟨Z777,(R u34 Z1810 34),(R (R Z3225 u125 125) u128 128),Z777⟩,⟨(R u82 Z997 82),Z2100,Z3937,(R u82 Z997 82)⟩⟩,⟨⟨Z176,(R u91 Z1277 91),(R u34 (R u18 Z2551 18) 34),Z4062⟩,⟨(R u65 Z449 65),Z1538,Z2912,Z4135⟩,⟨Z794,Z1894,Z3635,Z794⟩,⟨Z1058,(R u59 Z2184 59),(R Z3957 u120 120),Z1058⟩⟩,⟨⟨(R u65 Z239 65),(R u92 (R u91 Z1370 91) 92),(R Z2645 u123 123),Z4080⟩,⟨(R u92 Z599 92),(R (R (R Z1630 u31 31) u64 64) u160 160),Z2995,(R Z4154 u120 120)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z1982 u47 47) u55 55) u167 167),Z3899,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1114 82),Z2268,(R Z3976 u79 79),(R u82 Z1114 82)⟩⟩,⟨⟨Z332,(R u92 Z1437 92),Z2727,Z4100⟩,⟨Z671,(R u98 Z1735 98),(R u59 (R Z3042 u27 27) 59),Z671⟩,⟨(R u82 Z914 82),Z2020,Z3918,(R u82 Z914 82)⟩,⟨(R Z1179 u95 95),Z2368,(R Z4010 u120 120),(R Z1179 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1232 u120 120),(R Z2482 u128 128),Z4033⟩,⟨Z403,Z1507,(R Z2805 u120 120),(R Z4121 u107 107)⟩,⟨Z781,(R u98 Z1828 98),(R u127 Z3260 127),Z781⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u34 Z2131 34),Z3942,(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨(R Z188 u66 66),(R u18 Z1297 18),(R u98 (R u82 Z2583 82) 98),Z4066⟩,⟨Z491,Z1542,(R (R Z2959 u123 123) u125 125),Z4139⟩,⟨Z814,(R u98 Z1932 98),Z3756,Z814⟩,⟨Z1065,Z2227,(R Z3962 u79 79),Z1065⟩⟩,⟨⟨Z287,(R u92 (R u91 Z1421 91) 92),Z2664,(R Z4084 u109 109)⟩,⟨Z613,(R (R Z1656 u95 95) u128 128),Z3004,(R Z4158 u120 120)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1988,Z3905,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1121 82),(R (R (R Z2299 u47 47) u61 61) u173 173),(R Z3980 u79 79),(R u82 Z1121 82)⟩⟩,⟨⟨Z345,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2739,(R Z4104 u109 109)⟩,⟨Z705,(R u98 Z1740 98),(R u92 Z3113 92),Z705⟩,⟨(R u91 Z948 91),Z2031,Z3924,(R u91 Z948 91)⟩,⟨Z1184,Z2374,Z4015,Z1184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1197,(R (R (R Z2430 u79 79) u107 107) u109 109),Z4021⟩,⟨(R Z352 u79 79),Z1490,(R Z2752 u125 125),(R Z4110 u120 120)⟩,⟨Z717,Z1778,(R (R (R Z3198 u61 61) u64 64) u190 190),Z717⟩,⟨(R u91 Z961 91),Z2046,(R Z3929 u107 107),(R u91 Z961 91)⟩⟩,⟨⟨(R u65 Z128 65),(R u91 Z1262 91),Z2488,(R Z4054 u107 107)⟩,⟨(R u65 Z434 65),Z1529,(R u127 Z2850 127),(R Z4127 u109 109)⟩,⟨Z786,(R u98 Z1839 98),Z3495,Z786⟩,⟨(R u82 Z1012 82),(R u98 Z2154 98),Z3949,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1323 82),(R u59 Z2603 59),Z4072⟩,⟨Z519,Z1549,Z2965,(R Z4146 u120 120)⟩,⟨Z819,(R u98 Z1943 98),Z3854,Z819⟩,⟨Z1075,Z2233,(R Z3968 u79 79),Z1075⟩⟩,⟨⟨Z300,(R u92 (R u91 Z1427 91) 92),(R Z2699 u120 120),Z4092⟩,⟨Z634,(R u98 (R u65 Z1689 65) 98),Z3017,(R Z4163 u120 120)⟩,⟨(R u82 Z902 82),Z2006,Z3911,(R u82 Z902 82)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2331,Z3994,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1211,(R (R (R Z2459 u47 47) u64 64) u176 176),Z4025⟩,⟨Z383,(R (R Z1497 u95 95) u125 125),Z2768,(R (R Z4114 u107 107) u109 109)⟩,⟨Z721,(R Z1794 u107 107),Z3220,Z721⟩,⟨(R u18 Z971 18),(R Z2063 u120 120),Z3934,(R u18 Z971 18)⟩⟩,⟨⟨Z141,Z1271,Z2537,Z4059⟩,⟨(R u65 Z443 65),Z1534,(R (R (R Z2881 u55 55) u64 64) u184 184),(R Z4131 u109 109)⟩,⟨Z790,Z1866,Z3559,Z790⟩,⟨Z1052,(R u98 Z2163 98),Z3954,Z1052⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1331 82),Z2636,Z4076⟩,⟨Z565,Z1606,Z2989,Z4151⟩,⟨(R Z824 u79 79),(R u98 Z1950 98),Z3895,(R Z824 u79 79)⟩,⟨(R u82 Z1108 82),Z2265,(R Z3972 u79 79),(R u82 Z1108 82)⟩⟩,⟨⟨Z320,(R u92 Z1432 92),(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z4096 u120 120)⟩,⟨(R (R Z667 u79 79) u109 109),(R u34 (R Z1729 u2 2) 34),(R u63 (R u59 Z3029 59) 63),Z4167⟩,⟨(R u82 Z909 82),Z2010,Z3915,(R u82 Z909 82)⟩,⟨Z1158,Z2345,Z4000,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1222,Z2465,(R Z4030 u120 120)⟩,⟨Z400,Z1502,Z2799,(R Z4118 u107 107)⟩,⟨Z778,(R u34 Z1812 34),(R (R Z3226 u125 125) u128 128),Z778⟩,⟨(R u92 (R u82 Z998 82) 92),(R (R Z2112 u107 107) u109 109),Z3938,(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨Z184,Z1280,(R u34 (R u18 Z2560 18) 34),Z4063⟩,⟨(R u65 Z450 65),Z1539,Z2922,Z4136⟩,⟨Z795,(R Z1900 u109 109),Z3639,Z795⟩,⟨Z1059,(R (R Z2192 u47 47) u171 171),Z3958,Z1059⟩⟩,⟨⟨Z275,(R u92 (R u91 Z1375 91) 92),(R Z2646 u123 123),(R Z4081 u107 107)⟩,⟨(R u92 Z607 92),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2997,Z4155⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z1983 u47 47) u55 55) u167 167),Z3900,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1115 82),Z2269,(R (R Z3977 u79 79) u120 120),(R u82 Z1115 82)⟩⟩,⟨⟨Z333,(R u92 Z1438 92),Z2732,Z4101⟩,⟨Z700,(R u98 Z1736 98),Z3071,Z700⟩,⟨(R u82 (R Z916 u66 66) 82),Z2021,(R Z3919 u79 79),(R u82 (R Z916 u66 66) 82)⟩,⟨(R Z1180 u95 95),Z2369,Z4012,(R Z1180 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1233 u120 120),(R Z2484 u128 128),Z4050⟩,⟨Z404,Z1510,(R u127 Z2843 127),(R Z4122 u107 107)⟩,⟨Z782,(R u98 Z1829 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z782⟩,⟨(R u82 Z1008 82),(R u98 Z2145 98),Z3943,(R u82 Z1008 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1306 18),(R u98 (R u82 Z2586 82) 98),Z4067⟩,⟨Z497,Z1545,(R (R Z2960 u123 123) u125 125),Z4140⟩,⟨Z815,(R u98 Z1936 98),Z3771,Z815⟩,⟨Z1069,Z2228,(R Z3963 u79 79),Z1069⟩⟩,⟨⟨Z288,(R u92 (R u91 Z1423 91) 92),Z2681,Z4085⟩,⟨Z618,(R u34 (R u1 Z1663 1) 34),Z3010,Z4159⟩,⟨(R u82 (R u65 Z864 65) 82),Z1995,Z3906,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1126,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3982,Z1126⟩⟩,⟨⟨(R Z347 u79 79),(R (R (R Z1470 u31 31) u61 61) u157 157),(R Z2747 u125 125),Z4106⟩,⟨Z706,(R u98 Z1742 98),(R u92 Z3117 92),Z706⟩,⟨Z949,Z2039,Z3925,Z949⟩,⟨Z1187,Z2375,Z4016,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1200,Z2435,Z4022⟩,⟨(R Z378 u136 136),(R Z1494 u95 95),Z2753,Z4111⟩,⟨Z718,Z1779,(R (R (R Z3199 u61 61) u64 64) u190 190),Z718⟩,⟨Z962,Z2052,(R Z3930 u109 109),Z962⟩⟩,⟨⟨(R u65 Z129 65),(R u91 Z1265 91),Z2499,(R Z4055 u109 109)⟩,⟨(R u65 Z437 65),Z1530,(R u127 Z2852 127),(R Z4128 u109 109)⟩,⟨Z787,(R u98 Z1841 98),Z3496,Z787⟩,⟨Z1023,(R u98 Z2157 98),(R Z3950 u107 107),Z1023⟩⟩,⟨⟨(R u65 Z227 65),(R u92 (R u82 Z1325 82) 92),Z2621,Z4073⟩,⟨(R u91 Z541 91),Z1550,Z2966,Z4148⟩,⟨Z820,(R u98 Z1944 98),Z3857,Z820⟩,⟨(R u18 Z1087 18),Z2242,(R Z3969 u79 79),(R u18 Z1087 18)⟩⟩,⟨⟨Z308,(R u92 (R u91 Z1428 91) 92),Z2700,Z4093⟩,⟨Z650,(R u98 (R u65 Z1692 65) 98),(R u63 (R u59 Z3019 59) 63),(R Z4164 u120 120)⟩,⟨(R u82 Z903 82),Z2007,Z3912,(R u82 Z903 82)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2332,(R Z3995 u107 107),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1213,(R (R (R Z2460 u47 47) u64 64) u176 176),Z4027⟩,⟨Z384,(R (R Z1499 u95 95) u125 125),Z2787,(R Z4115 u107 107)⟩,⟨Z722,(R Z1796 u107 107),Z3222,Z722⟩,⟨(R u18 Z982 18),Z2064,Z3935,(R u18 Z982 18)⟩⟩,⟨⟨Z172,(R u91 Z1273 91),Z2538,Z4060⟩,⟨(R u65 Z446 65),Z1535,(R (R (R Z2883 u55 55) u64 64) u184 184),(R Z4132 u109 109)⟩,⟨Z791,Z1881,Z3561,Z791⟩,⟨Z1053,(R u59 Z2173 59),Z3955,Z1053⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1332 82),(R Z2641 u123 123),Z4077⟩,⟨(R (R Z590 u28 28) u140 140),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z2992,Z4152⟩,⟨(R Z825 u79 79),Z1958,Z3896,(R Z825 u79 79)⟩,⟨(R u82 Z1109 82),Z2266,(R Z3974 u79 79),(R u82 Z1109 82)⟩⟩,⟨⟨Z329,(R u92 Z1433 92),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4098⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1730 98),(R u63 (R u59 Z3030 59) 63),(R (R Z668 u79 79) u109 109)⟩,⟨(R u82 Z910 82),Z2011,Z3916,(R u82 Z910 82)⟩,⟨(R Z1176 u95 95),Z2355,Z4006,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1225,Z2466,Z4031⟩,⟨Z401,Z1503,(R Z2800 u120 120),(R Z4119 u107 107)⟩,⟨Z779,(R u98 Z1826 98),(R (R Z3227 u125 125) u128 128),Z779⟩,⟨(R u82 Z999 82),(R (R Z2116 u107 107) u109 109),Z3939,(R u82 Z999 82)⟩⟩,⟨⟨Z185,Z1286,(R u34 (R u18 Z2561 18) 34),Z4064⟩,⟨(R u65 Z452 65),Z1540,Z2947,(R Z4137 u120 120)⟩,⟨Z796,(R Z1903 u109 109),Z3641,Z796⟩,⟨Z1063,Z2223,Z3959,Z1063⟩⟩,⟨⟨Z276,(R u91 Z1381 91),Z2647,(R Z4082 u107 107)⟩,⟨(R u92 Z608 92),(R u92 Z1643 92),Z2998,Z4156⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z1984 u47 47) u55 55) u167 167),Z3902,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1119 82),(R Z2271 u107 107),(R Z3978 u79 79),(R u82 Z1119 82)⟩⟩,⟨⟨Z336,(R u92 Z1446 92),Z2733,Z4102⟩,⟨Z701,(R u98 Z1737 98),(R (R (R Z3097 u28 28) u64 64) u188 188),Z701⟩,⟨Z917,Z2025,Z3921,Z917⟩,⟨(R Z1181 u95 95),Z2370,Z4013,(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1234 u120 120),(R Z2485 u128 128),Z4051⟩,⟨Z405,Z1516,(R u127 Z2846 127),(R Z4123 u107 107)⟩,⟨Z783,(R u98 Z1836 98),Z3328,Z783⟩,⟨(R u82 Z1009 82),(R u98 Z2148 98),Z3945,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u92 (R u82 Z1316 82) 92),(R u98 (R u82 Z2587 82) 98),(R Z4068 u107 107)⟩,⟨Z498,Z1546,(R (R Z2961 u123 123) u125 125),Z4142⟩,⟨Z816,(R u98 Z1937 98),Z3823,Z816⟩,⟨Z1070,Z2229,(R Z3965 u79 79),Z1070⟩⟩,⟨⟨(R Z295 u66 66),(R u92 (R u91 Z1424 91) 92),Z2682,Z4086⟩,⟨Z621,(R u34 (R u1 Z1666 1) 34),Z3013,Z4160⟩,⟨(R u82 (R u65 Z866 65) 82),Z1999,(R Z3907 u107 107),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1129,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3986,Z1129⟩⟩,⟨⟨(R Z348 u79 79),(R (R (R Z1471 u31 31) u61 61) u157 157),(R Z2748 u125 125),Z4107⟩,⟨Z713,(R u98 (R Z1745 u66 66) 98),(R (R Z3118 u123 123) u128 128),Z713⟩,⟨Z950,Z2041,Z3926,Z950⟩,⟨Z1190,(R Z2377 u109 109),Z4018,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1202,(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z4023 u107 107)⟩,⟨Z380,(R (R Z1495 u95 95) u125 125),Z2755,Z4112⟩,⟨Z719,Z1782,(R (R (R Z3200 u61 61) u64 64) u190 190),Z719⟩,⟨(R u91 Z963 91),Z2055,Z3931,(R u91 Z963 91)⟩⟩,⟨⟨(R u65 Z130 65),Z1267,Z2512,Z4056⟩,⟨(R u65 Z440 65),Z1532,(R Z2855 u120 120),(R (R Z4129 u109 109) u120 120)⟩,⟨Z788,Z1850,Z3500,Z788⟩,⟨Z1038,(R u98 Z2160 98),(R Z3951 u109 109),Z1038⟩⟩,⟨⟨(R u65 Z231 65),(R u92 (R u82 Z1328 82) 92),Z2624,Z4074⟩,⟨(R u91 Z546 91),Z1551,Z2977,Z4149⟩,⟨Z821,(R u98 Z1948 98),Z3866,Z821⟩,⟨(R u82 Z1103 82),Z2261,(R (R Z3970 u79 79) u107 107),(R u82 Z1103 82)⟩⟩,⟨⟨Z309,(R u92 (R u91 Z1429 91) 92),Z2710,Z4094⟩,⟨Z652,(R u98 (R u65 Z1694 65) 98),(R u63 (R u59 Z3023 59) 63),Z4165⟩,⟨(R u82 Z906 82),Z2008,Z3913,(R u82 Z906 82)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2333,(R Z3996 u107 107),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1214,Z2462,Z4028⟩,⟨Z386,Z1500,Z2788,(R Z4116 u107 107)⟩,⟨Z723,Z1799,(R (R Z3224 u125 125) u128 128),Z723⟩,⟨(R u18 Z983 18),Z2076,(R Z3936 u120 120),(R u18 Z983 18)⟩⟩,⟨⟨Z174,(R u91 Z1274 91),Z2539,(R Z4061 u120 120)⟩,⟨(R u65 Z447 65),Z1536,(R (R (R Z2884 u55 55) u64 64) u184 184),Z4134⟩,⟨Z793,Z1888,Z3613,Z793⟩,⟨Z1057,(R u59 Z2178 59),Z3956,Z1057⟩⟩,⟨⟨(R u65 Z238 65),(R u92 (R u91 Z1369 91) 92),(R Z2642 u123 123),Z4078⟩,⟨(R u92 Z594 92),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),Z2994,Z4153⟩,⟨(R Z828 u79 79),(R (R (R Z1979 u47 47) u55 55) u167 167),(R Z3897 u79 79),(R Z828 u79 79)⟩,⟨(R u82 Z1113 82),Z2267,(R Z3975 u79 79),(R u82 Z1113 82)⟩⟩,⟨⟨Z330,(R u92 Z1436 92),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4099⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1732 98),(R u63 (R u59 Z3035 59) 63),(R (R Z670 u79 79) u109 109)⟩,⟨(R u82 Z912 82),Z2019,Z3917,(R u82 Z912 82)⟩,⟨(R Z1177 u95 95),Z2367,Z4008,(R Z1177 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1230 u120 120),Z2470,Z4032⟩,⟨Z402,Z1504,(R Z2802 u120 120),(R (R Z4120 u107 107) u120 120)⟩,⟨Z780,(R u98 Z1827 98),(R Z3229 u128 128),Z780⟩,⟨(R u82 Z1000 82),(R u34 Z2125 34),(R Z3940 u79 79),(R u82 Z1000 82)⟩⟩,⟨⟨Z187,(R u18 Z1293 18),(R u98 (R u82 Z2577 82) 98),Z4065⟩,⟨Z486,Z1541,Z2948,Z4138⟩,⟨Z797,(R u34 Z1910 34),Z3745,Z797⟩,⟨Z1064,Z2224,Z3960,Z1064⟩⟩,⟨⟨Z281,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2652,(R Z4083 u109 109)⟩,⟨(R u92 Z611 92),(R u92 Z1644 92),Z3003,Z4157⟩,⟨(R u82 (R u65 Z859 65) 82),Z1985,Z3903,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1120 82),(R (R (R Z2297 u47 47) u61 61) u173 173),(R Z3979 u79 79),(R u82 Z1120 82)⟩⟩,⟨⟨Z342,Z1447,Z2736,(R Z4103 u107 107)⟩,⟨Z704,(R u98 Z1739 98),(R u92 Z3112 92),Z704⟩,⟨(R Z941 u27 27),Z2028,Z3922,(R Z941 u27 27)⟩,⟨Z1182,Z2371,Z4014,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1235,(R Z2486 u128 128),Z4052⟩,⟨Z406,Z1527,(R u127 Z2847 127),(R Z4124 u109 109)⟩,⟨Z784,(R u98 Z1837 98),Z3488,Z784⟩,⟨(R u92 (R u82 Z1010 82) 92),(R u98 Z2151 98),Z3946,(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1319 82),Z2594,(R Z4069 u109 109)⟩,⟨(R Z509 u66 66),Z1547,(R Z2962 u123 123),Z4144⟩,⟨Z817,(R u98 Z1938 98),Z3848,Z817⟩,⟨Z1072,Z2230,(R Z3966 u79 79),Z1072⟩⟩,⟨⟨(R Z296 u66 66),(R u92 (R u91 Z1425 91) 92),Z2693,Z4090⟩,⟨Z622,(R u34 (R u1 Z1668 1) 34),Z3015,Z4161⟩,⟨(R u18 (R Z900 u2 2) 18),Z2002,(R Z3908 u109 109),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1132,Z2329,Z3988,Z1132⟩⟩,⟨⟨(R Z350 u79 79),(R (R (R Z1473 u31 31) u61 61) u157 157),(R Z2750 u125 125),Z4108⟩,⟨Z715,Z1746,Z3177,Z715⟩,⟨(R u91 Z952 91),Z2042,Z3927,(R u91 Z952 91)⟩,⟨Z1191,(R Z2380 u109 109),Z4019,Z1191⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
