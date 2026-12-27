import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2576214 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 11678277678) (lf 90119) (lf 90119)) (lf 811043) (lf 5973286983) (lf 62129454063665)) (node (node (lf 9887797121271134789642) (lf 15435874371) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11611234443) (lf 1080987069898621072) (lf 1933532)) (node (lf 954848893111279762) (lf 8855234388183685070992) (lf 136903762043033) (lf 3440961)) (node (lf 10537361547) (lf 106115288703129) (lf 860261) (lf 3219847))) (node (node (node (lf 2617319431) (lf 16107462768) (lf 2617319431) (lf 2617319431)) (lf 1026919682631073954) (lf 8560262142083443769480) (lf 1085497268139327664)) (node (node (lf 87420906365067) (lf 133055269191766) (lf 87420906365067) (lf 87420906365067)) (lf 15906218125) (lf 6241853525) (lf 3383707)) (node (lf 118207768879251) (lf 7852204085) (lf 14832722075) (lf 3457359)) (node (lf 121506840682651) (lf 11946770586) (lf 131407277777063) (lf 126453501706256))) (node (node (node (lf 13356032135) (lf 133052584837166) (lf 13356032135) (lf 13356032135)) (lf 127005338427527) (lf 13758980237) (lf 66528306159701)) (node (node (lf 79724190736521) (lf 16644874360) (lf 79724190736521) (lf 79724190736521)) (lf 792729753094504590) (lf 1540279456911474710) (lf 3440927)) (node (lf 7896026202252887867526) (lf 101717107957927) (lf 1810589) (lf 3490145)) (node (lf 720663361889681550) (lf 614467) (lf 132506789404873) (lf 10201415704))) (node (node (node (lf 1812045835) (lf 117660629778496) (lf 1812045835) (lf 1812045835)) (lf 7046766601) (lf 7583965257) (lf 13872496542763149099064)) (node (lf 5570256915) (lf 106114751783085) (lf 66526963769431) (lf 3506479)) (node (lf 119307817394313) (lf 66524279136281) (lf 193520556769360) (lf 3457393)) (node (lf 106113677893777) (lf 1026937276964864194) (lf 7181459531) (lf 10940039198)))) (node (node (node (node (lf 1204359) (lf 12886237248) (lf 1204359) (lf 1204359)) (lf 1859747) (lf 5973286921) (lf 1657386792527724592)) (node (node (lf 918820095555379338) (lf 16107044931) (lf 918820095555379338) (lf 918820095555379338)) (lf 4094009387) (lf 14430150867) (lf 3162371)) (node (lf 30238650343447) (lf 133602945179827) (lf 136904298930377) (lf 3547567)) (node (lf 1302683) (lf 136902151184553) (lf 1908965) (lf 85771570872336))) (node (node (node (lf 4764852231) (lf 16644333688) (lf 4764852231) (lf 4764852231)) (lf 56628540203047) (lf 12175328511995280900106) (lf 7852679219)) (node (node (lf 96217938927759) (lf 126458870415456) (lf 96217938927759) (lf 96217938927759)) (lf 11142049619144025096206) (lf 14564368595) (lf 3293453)) (node (lf 118207768879239) (lf 12416622771) (lf 122060556288154) (lf 3342675)) (node (lf 990879889489084556) (lf 1581121) (lf 1071984270166999206) (lf 136349106503696))) (node (node (node (lf 9740205152083657170950) (lf 13087719478) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 8486285992611741450374) (lf 14832738445) (lf 136905641320629)) (node (node (lf 6493974569610265067656) (lf 136354877866086) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1071952929991475342) (lf 122610110881943) (lf 3178789)) (node (lf 48929945346057) (lf 828762948696850582) (lf 123709890863261) (lf 3359079)) (node (lf 999886538786652302) (lf 1663171) (lf 128108608430249) (lf 86871887822876))) (node (node (node (lf 2885902347) (lf 126456722931776) (lf 2885902347) (lf 2885902347)) (lf 15637749927) (lf 62128917192781) (lf 136905641107641)) (node (lf 10403111059) (lf 97318524493969) (lf 66526963769429) (lf 3326259)) (node (lf 7969822190145161576596) (lf 66524816023593) (lf 123709890961569) (lf 3195253)) (node (lf 123705863905425) (lf 5839052807) (lf 1941613) (lf 10603749406)))) (node (node (node (node (lf 1335435) (lf 14362632278) (lf 1335435) (lf 1335435)) (lf 1417379) (lf 15638012103) (lf 132507192107185)) (node (node (lf 2080514063) (lf 16643981379) (lf 2080514063) (lf 2080514063)) (lf 4094009357) (lf 16309215443) (lf 3285391)) (node (lf 47830836371475) (lf 16308953267) (lf 9150593986187843240136) (lf 3260741)) (node (lf 33537051025429) (lf 9150449853405433594024) (lf 57731273482311) (lf 95667175669776))) (node (node (node (lf 10134560903) (lf 13087653934) (lf 10134560903) (lf 10134560903)) (lf 100617059377319) (lf 6241755211) (lf 134706483716275)) (node (node (lf 783705509597364358) (lf 136354475212896) (lf 783705509597364358) (lf 783705509597364358)) (lf 1360112928808026126) (lf 16443449557) (lf 3375385)) (node (lf 118209782145171) (lf 16443154581) (lf 53332555767837) (lf 3490135)) (node (lf 157232243359758) (lf 175926222979120) (lf 1071983720075411622) (lf 100065759117336))) (node (node (node (lf 92919001325703) (lf 15369420854) (lf 92919001325703) (lf 92919001325703)) (lf 3288670247) (lf 183623811153990) (lf 16712114357)) (node (node (lf 7674638256168252850312) (lf 133057014022256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416622097) (lf 8191327264458147414166) (lf 3309861)) (node (lf 101715094462613) (lf 100617260679318) (lf 15101321375) (lf 3539303)) (node (lf 106113677910169) (lf 11953940565911115726914) (lf 136904835670185) (lf 105563585773596))) (node (node (node (lf 11476770955) (lf 136352327729216) (lf 11476770955) (lf 11476770955)) (lf 12416524425) (lf 132505178579089) (lf 136905573990584)) (node (lf 14161240211) (lf 132503030849681) (lf 123709622509781) (lf 3506487)) (node (lf 1269787) (lf 101717107974297) (lf 1013431976714698912) (lf 3252619)) (node (lf 8264866511433774596240) (lf 127007083520135) (lf 132507057627309) (lf 10604027934)))) (node (node (node (node (lf 873787397950750854) (lf 15436374118) (lf 873787397950750854) (lf 873787397950750854)) (lf 1876137) (lf 14027399305) (lf 1085498367919587536)) (node (node (lf 3154239499) (lf 15369683030) (lf 3154239499) (lf 3154239499)) (lf 11611234445) (lf 8929188018558074372242) (lf 3449251)) (node (lf 47832447049751) (lf 3825639475) (lf 14967087315) (lf 3342663)) (node (lf 51131384569883) (lf 1458346) (lf 1612345848116068390) (lf 13087408144))) (node (node (node (lf 11208351879) (lf 15369355310) (lf 11208351879) (lf 11208351879)) (lf 127005875314855) (lf 7315496973) (lf 134156727894194)) (node (node (lf 1187857) (lf 16108003440) (lf 1187857) (lf 1187857)) (lf 131403519221927) (lf 16443416725) (lf 3244315)) (node (lf 118209782145159) (lf 1396146674501828646) (lf 15101305037) (lf 3318163)) (node (lf 88521357615247) (lf 12953452704) (lf 66528037642281) (lf 117657945423896))) (node (node (node (lf 110512261177481) (lf 133053121708086) (lf 110512261177481) (lf 110512261177481)) (lf 3288670217) (lf 1712209) (lf 66527500640313)) (node (lf 3422724115) (lf 62126769446957) (lf 1777753) (lf 3309863)) (node (lf 119307280507017) (lf 35737953558569) (lf 1843297) (lf 3244397)) (node (lf 123708011454623) (lf 1745097) (lf 7315742819) (lf 131951865233436))) (node (node (node (lf 13624270987) (lf 15033983072) (lf 13624270987) (lf 13624270987)) (lf 1400875) (lf 1080987069898653896) (lf 16443613405)) (node (lf 46731190542357) (lf 106114751733905) (lf 136904298930391) (lf 3277113)) (node (lf 87421711769747) (lf 136902151184567) (lf 106994141352965631956762658) (lf 3473785)) (node (lf 1335331) (lf 1035937878814244998) (lf 16175194287) (lf 131951999451166))))) (node (node (node (node (node (lf 155655) (lf 12214255651) (lf 155655) (lf 155655)) (lf 1368227) (lf 4899528713) (lf 1657386792527921232)) (node (node (lf 86321394720907) (lf 15436636262) (lf 86321394720907) (lf 86321394720907)) (lf 11745452171) (lf 1728595) (lf 16376496348)) (node (lf 954862087519248530) (lf 1466419) (lf 136904298930389) (lf 3473729)) (node (lf 1286299) (lf 136902151184565) (lf 893029) (lf 3416479))) (node (node (node (lf 4764803079) (lf 16241279011) (lf 4764803079) (lf 4764803079)) (lf 1368103) (lf 1663051) (lf 1990771)) (node (node (lf 96216999387275) (lf 136353804124246) (lf 96216999387275) (lf 96216999387275)) (lf 1062946280693907596) (lf 7852466261) (lf 3178761)) (node (lf 87421443301511) (lf 4094074901) (lf 14967005339) (lf 3490127)) (node (lf 720662262378037388) (lf 35738221977629) (lf 131407143526599) (lf 9664544784))) (node (node (node (lf 7305658333200028598407) (lf 136351119769646) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127005875298439) (lf 14832771277) (lf 66528306159669)) (node (node (lf 97316511015053) (lf 15435907174) (lf 97316511015053) (lf 97316511015053)) (lf 1071953480082866342) (lf 1540279456911376406) (lf 3473695)) (node (lf 7896026205551489900678) (lf 101717107957911) (lf 15101305045) (lf 3514795)) (node (lf 999887088878043286) (lf 680003) (lf 132506789404841) (lf 131951596797976))) (node (node (node (lf 1812062219) (lf 123158187999296) (lf 1812062219) (lf 1812062219)) (lf 11879653543) (lf 7584096337) (lf 1693419987324829752)) (node (lf 5570453523) (lf 97318524526737) (lf 53332287348761) (lf 3522863)) (node (lf 119309428072601) (lf 35737953542169) (lf 1585320401323098192) (lf 3482023)) (node (lf 123705863938193) (lf 1630279) (lf 7181459499) (lf 95668115193886)))) (node (node (node (node (lf 1335431) (lf 1597475) (lf 1335431) (lf 1335431)) (lf 434217) (lf 7047028745) (lf 1657386792259289136)) (node (node (lf 918828892453707914) (lf 16107724912) (lf 918828892453707914) (lf 918828892453707914)) (lf 3020251149) (lf 133605092925651) (lf 3187075)) (node (lf 47830836387863) (lf 12148170899) (lf 123709622395033) (lf 3178821)) (node (lf 1269907) (lf 136902151184537) (lf 1941733) (lf 86871082516496))) (node (node (node (lf 2617434119) (lf 100067235512366) (lf 2617434119) (lf 2617434119)) (lf 56628003266567) (lf 13758980235) (lf 64329148424243)) (node (node (lf 96217938911371) (lf 15033253984) (lf 96217938911371) (lf 96217938911371)) (lf 1360113478899417126) (lf 14832804051) (lf 3457297)) (node (lf 118209782161559) (lf 12148170901) (lf 120960373571738) (lf 3359063)) (node (lf 1302559) (lf 35738222010417) (lf 8781695141208057757862) (lf 86871619387416))) (node (node (node (lf 84122371432583) (lf 117659958689846) (lf 84122371432583) (lf 84122371432583)) (lf 8486322021408760414342) (lf 15906480269) (lf 16443662549)) (node (node (lf 7674566190327676371080) (lf 16107044970) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1450033) (lf 119311441649815) (lf 3195173)) (node (lf 10330573028832560988180) (lf 101167352135846) (lf 14832738461) (lf 3424615)) (node (lf 88521357631641) (lf 1728707) (lf 136905372803273) (lf 10940022812))) (node (node (node (lf 5033385995) (lf 12885770304) (lf 5033385995) (lf 5033385995)) (lf 12416589993) (lf 62128917192721) (lf 136904835801273)) (node (lf 12013723795) (lf 132503030849705) (lf 66526963769417) (lf 3359031)) (node (lf 7969822186296669536392) (lf 66524816023577) (lf 123709890896033) (lf 3277173)) (node (lf 123708011454617) (lf 98531217821732469624815622) (lf 13429720636300764741676) (lf 13087522846)))) (node (node (node (node (lf 1597579) (lf 15033172003) (lf 1597579) (lf 1597579)) (lf 1482915) (lf 13490512009) (lf 132507191877809)) (node (node (lf 3154255887) (lf 16644595832) (lf 3154255887) (lf 3154255887)) (lf 7315365933) (lf 14430134419) (lf 3293443)) (node (lf 47832446984211) (lf 16308920467) (lf 8265118743802991411352) (lf 3293509)) (node (lf 51129237069845) (lf 9150418326558640242840) (lf 57731273252903) (lf 100065222246416))) (node (node (node (lf 11208302727) (lf 117659421818926) (lf 11208302727) (lf 11208302727)) (lf 96218610196615) (lf 5167996941) (lf 134706483585203)) (node (node (lf 783713206245908618) (lf 868453) (lf 783713206245908618) (lf 783713206245908618)) (lf 97318524510375) (lf 14564368533) (lf 3424537)) (node (lf 100615985488007) (lf 1098979476296319124) (lf 53332555702301) (lf 3539287)) (node (lf 157232243326990) (lf 106115288670369) (lf 1908841) (lf 105563317338136))) (node (node (node (lf 110511187370119) (lf 126456051843126) (lf 110511187370119) (lf 110511187370119)) (lf 3825541159) (lf 183623811153934) (lf 16443416757)) (node (node (lf 7674638256168252833928) (lf 136355548954736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446959) (lf 999917878962176150) (lf 3326245)) (node (lf 88520954929289) (lf 1515577) (lf 1827031) (lf 3211625)) (node (lf 123705863954585) (lf 1646787) (lf 8855486620552901755048) (lf 13087506460))) (node (node (node (lf 13624254603) (lf 14362001475) (lf 13624254603) (lf 13624254603)) (lf 15637881001) (lf 132506252353737) (lf 136904768684216)) (node (lf 14161436819) (lf 106114751766673) (lf 136903762043093) (lf 3522871)) (node (lf 17044376608787) (lf 136901614297269) (lf 1013431976446263456) (lf 3375481)) (node (lf 8265006124671624773784) (lf 127008023044231) (lf 15906480301) (lf 15369224222)))) (node (node (node (node (lf 1105927) (lf 868387) (lf 1105927) (lf 1105927)) (lf 1482925) (lf 15638143177) (lf 1085498367919587504)) (node (node (lf 25840603750407) (lf 126458199326806) (lf 25840603750407) (lf 25840603750407)) (lf 15906218155) (lf 1744981) (lf 3482023)) (node (lf 47832446984199) (lf 4094074931) (lf 14967087259) (lf 3342667)) (node (lf 51131384569877) (lf 1458330) (lf 1612345298024710182) (lf 117657408552976))) (node (node (node (lf 13355835527) (lf 126455514972206) (lf 13355835527) (lf 13355835527)) (lf 127004935774343) (lf 14027432139) (lf 134156727763122)) (node (node (lf 44533509398543) (lf 16241279077) (lf 44533509398543) (lf 44533509398543)) (lf 96218744414351) (lf 1761367) (lf 3326235)) (node (lf 6715326495144419672198) (lf 1396146674501828630) (lf 1843421) (lf 3375457)) (node (lf 122606352326811) (lf 106115221553312) (lf 108807456308923179341512744) (lf 123155503644696))) (node (node (node (lf 110512261243017) (lf 136351656640566) (lf 110512261243017) (lf 110512261243017)) (lf 7046832169) (lf 6510223437) (lf 1693419988130267224)) (node (lf 1812127763) (lf 35737416572945) (lf 53332287348821) (lf 3359023)) (node (lf 119307280490633) (lf 35737953558553) (lf 1585320401323098192) (lf 3342701)) (node (lf 88521223381137) (lf 1876169) (lf 7315742795) (lf 133051376877596))) (node (node (node (lf 11476885643) (lf 1876035) (lf 11476885643) (lf 11476885643)) (lf 58827026571307) (lf 1008921229187940496) (lf 16376496348)) (node (lf 86321931657363) (lf 132504104607913) (lf 123709622509721) (lf 3277117)) (node (lf 87421711769739) (lf 101717107875993) (lf 1035953273856082082) (lf 3506553)) (node (lf 319523) (lf 1035945575395639430) (lf 16040911023) (lf 133051511095326))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12215148598) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1400995) (lf 7047094345) (lf 1657386792527921200)) (node (node (lf 95118293082253) (lf 868419) (lf 95118293082253) (lf 95118293082253)) (lf 783720904639398026) (lf 63227757748243) (lf 1958111)) (node (lf 1237015) (lf 11289920812058490978322) (lf 123709622493337) (lf 3506497)) (node (lf 10671579283) (lf 136901614280857) (lf 958565) (lf 3383707))) (node (node (node (lf 1543626759) (lf 16241680498) (lf 1543626759) (lf 1543626759)) (lf 30239724216359) (lf 7181279307) (lf 7852679267)) (node (node (lf 87420906365063) (lf 15033213024) (lf 87420906365063) (lf 87420906365063)) (lf 1433647) (lf 7852499029) (lf 3260681)) (node (lf 118208171548823) (lf 7852236853) (lf 122060556353738) (lf 3539279)) (node (lf 8117288054694580748428) (lf 35738221912093) (lf 131407143526567) (lf 131951059927056))) (node (node (node (lf 13745036271623) (lf 105565330604086) (lf 13745036271623) (lf 13745036271623)) (lf 6715398561535624495238) (lf 15906513101) (lf 13724904574675183108148)) (node (node (lf 114908697059469) (lf 131956831289446) (lf 114908697059469) (lf 114908697059469)) (lf 1071953480082866318) (lf 1540278906820018198) (lf 3490079)) (node (lf 7896026205551422750854) (lf 101717107859607) (lf 123709890928797) (lf 3539297)) (node (lf 999887088878043278) (lf 811075) (lf 136904835915977) (lf 133051108442136))) (node (node (node (lf 2885804043) (lf 12885729344) (lf 2885804043) (lf 2885804043)) (lf 12416524455) (lf 6510223377) (lf 136905641238745)) (node (lf 10403094675) (lf 132503030849709) (lf 66526426882121) (lf 3277107)) (node (lf 6789122479188201341064) (lf 66524816023605) (lf 123710025212113) (lf 3506545)) (node (lf 123708011454621) (lf 5839069255) (lf 7181262891) (lf 100066161770526)))) (node (node (node (node (lf 1597575) (lf 1597603) (lf 1597575) (lf 1597575)) (lf 10773348927599370633250) (lf 14027399367) (lf 132507192107241)) (node (node (lf 1171471) (lf 16241279043) (lf 1171471) (lf 1171471)) (lf 4094042157) (lf 16309199059) (lf 3227907)) (node (lf 47832447000599) (lf 16308936883) (lf 136904298930329) (lf 3195205)) (node (lf 1269899) (lf 136901614182553) (lf 2007269) (lf 9663963152))) (node (node (node (lf 4765048839) (lf 105564793733166) (lf 4765048839) (lf 4765048839)) (lf 88859811084653856798556166) (lf 112163810721930) (lf 7718330451)) (node (node (lf 96217938911367) (lf 131956428636256) (lf 96217938911367) (lf 96217938911367)) (lf 1360113478899417102) (lf 16443416787) (lf 3490065)) (node (lf 100615985488019) (lf 16443154611) (lf 122059885199514) (lf 3424599)) (node (lf 1288046537603203086) (lf 175926223011896) (lf 1044962122311188646) (lf 10939990040))) (node (node (node (lf 92918464454791) (lf 123157516910646) (lf 92918464454791) (lf 92918464454791)) (lf 8486322024707295297670) (lf 5436432455) (lf 16443662517)) (node (node (lf 7674638247921714299016) (lf 16241279082) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416622125) (lf 122609976533143) (lf 3227941)) (node (lf 10330573028832560988168) (lf 101167352135830) (lf 1843423) (lf 3457383)) (node (lf 88521357631633) (lf 1859779) (lf 136905372803241) (lf 95667980976156))) (node (node (node (lf 5033517067) (lf 131954281152576) (lf 5033517067) (lf 5033517067)) (lf 11879653513) (lf 132506252353741) (lf 136905574121688)) (node (lf 14161207443) (lf 106114751783057) (lf 66526963769369) (lf 3424567)) (node (lf 7969822190145161576584) (lf 94300641405253634983526424) (lf 1013431976714764496) (lf 3309941)) (node (lf 123708011454609) (lf 127008023060679) (lf 16175177933) (lf 117658348077086)))) (node (node (node (node (lf 1335443) (lf 15033720928) (lf 1335443) (lf 1335443)) (lf 1417385) (lf 14564335817) (lf 132507057856721)) (node (node (lf 25840603750411) (lf 123159664394326) (lf 25840603750411) (lf 25840603750411)) (lf 7315234829) (lf 133605092909203) (lf 3326211)) (node (lf 30238650327047) (lf 8929043885775664726162) (lf 9150562459341049888920) (lf 3342661)) (node (lf 33537051025421) (lf 9150449853405299277976) (lf 1612345848116297798) (lf 105562780467216))) (node (node (node (lf 13355786375) (lf 123156980039726) (lf 13355786375) (lf 13355786375)) (lf 127005338443943) (lf 6241787981) (lf 133605898215603)) (node (node (lf 783713206245908614) (lf 1876074) (lf 783713206245908614) (lf 783713206245908614)) (lf 97318524510351) (lf 16443482325) (lf 3490073)) (node (lf 118208171532423) (lf 1499191) (lf 1567303803253391388) (lf 3211609)) (node (lf 1288046537603203086) (lf 12953518256) (lf 66528037642343) (lf 10201096216))) (node (node (node (lf 92919001391241) (lf 12214681654) (lf 92919001391241) (lf 92919001391241)) (lf 2751782921) (lf 183623811121166) (lf 9150688575524852891828)) (node (node (lf 1204243) (lf 136355683172466) (lf 1204243) (lf 1204243)) (lf 62125695688721) (lf 999917878962077846) (lf 3162407)) (node (lf 101715631349911) (lf 35737953558581) (lf 1826975) (lf 3342697)) (node (lf 106113677910161) (lf 1745091) (lf 9150634525732254580904) (lf 117658213859356))) (node (node (node (lf 10403045515) (lf 14362894422) (lf 10403045515) (lf 10403045515)) (lf 15637749897) (lf 123709085524113) (lf 1121530463204868280)) (node (lf 15944596496403) (lf 132504104607917) (lf 119311441764505) (lf 3178809)) (node (lf 17044376608779) (lf 106115288719529) (lf 1013430876934635680) (lf 3424633)) (node (lf 8265006124671624773776) (lf 1035945575462789314) (lf 1080994217999302828) (lf 126454441230366)))) (node (node (node (node (lf 1006706695) (lf 1335402) (lf 1006706695) (lf 1006706695)) (lf 1876141) (lf 14564270217) (lf 1085498367919390896)) (node (node (lf 2080497671) (lf 14362165334) (lf 2080497671) (lf 2080497671)) (lf 11879686285) (lf 6241820755) (lf 3514795)) (node (lf 87421443301523) (lf 7852171315) (lf 14832787659) (lf 3359055)) (node (lf 51131384569869) (lf 1392794) (lf 131407277777123) (lf 123154966773776))) (node (node (node (lf 11208417415) (lf 11677810734) (lf 11208417415) (lf 11208417415)) (lf 100617059360903) (lf 14832738507) (lf 133605831098546)) (node (node (lf 10035389090457605750796) (lf 16242221170) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 131403384971431) (lf 48934106488855) (lf 3359007)) (node (lf 7895918115861830975622) (lf 1396146674501730326) (lf 1810645) (lf 3440993)) (node (lf 122606352326807) (lf 1597507) (lf 108807751456828358694338600) (lf 15369175064))) (node (node (node (lf 900803498022609030) (lf 12885450816) (lf 900803498022609030) (lf 900803498022609030)) (lf 3825541129) (lf 7583965261) (lf 1693419988130267192)) (node (lf 3422740499) (lf 62126769446953) (lf 66526426882133) (lf 3440943)) (node (lf 119309428007061) (lf 66524816023607) (lf 193520556802136) (lf 3285391)) (node (lf 106113677893785) (lf 1745101) (lf 7315742763) (lf 136349911810076))) (node (node (node (lf 13624369291) (lf 1597541) (lf 13624369291) (lf 13624369291)) (lf 58827026554891) (lf 1080978823225868432) (lf 1999084)) (node (lf 99516339658901) (lf 132503030800529) (lf 136903762043081) (lf 3350935)) (node (lf 10671595675) (lf 136901614297257) (lf 1089996469384528034) (lf 3539321)) (node (lf 352291) (lf 1646665) (lf 131957436235950) (lf 136350046027806))))) (node (node (node (node (node (lf 1138823) (lf 12885426211) (lf 1138823) (lf 1138823)) (lf 1466531) (lf 7047159881) (lf 13577312604388730732592)) (node (node (lf 112710479126669) (lf 1597546) (lf 112710479126669) (lf 112710479126669)) (lf 1417261) (lf 12470512450370236071954) (lf 1949918)) (node (lf 17044108140563) (lf 12282405043) (lf 136903762026649) (lf 3522881)) (node (lf 10671579275) (lf 106115288604825) (lf 1876195) (lf 83572547584016))) (node (node (node (lf 2617368583) (lf 16643981347) (lf 2617368583) (lf 2617368583)) (lf 56628003282983) (lf 7181262859) (lf 7852679251)) (node (node (lf 96216999387271) (lf 15369764960) (lf 96216999387271) (lf 96216999387271)) (lf 26941189316623) (lf 7852433429) (lf 3326217)) (node (lf 100615582834823) (lf 7852171285) (lf 122060556353690) (lf 3277139)) (node (lf 990879889489084564) (lf 1423171020843745308) (lf 1071984270166999238) (lf 133050571571216))) (node (node (node (lf 40133852274697) (lf 12214362166) (lf 40133852274697) (lf 40133852274697)) (lf 8486322024707362447522) (lf 15906611405) (lf 16712114419)) (node (node (lf 114909770817677) (lf 133056342933606) (lf 114909770817677) (lf 114909770817677)) (lf 1071953480082833550) (lf 119311441748119) (lf 3522847)) (node (lf 1253401) (lf 100617327796375) (lf 15101305037) (lf 3162467)) (node (lf 999887088878010510) (lf 1630403) (lf 136904835915945) (lf 136349643374616))) (node (node (node (lf 5033287691) (lf 15369502784) (lf 5033287691) (lf 5033287691)) (lf 11342766217) (lf 7583965201) (lf 136905641238713)) (node (lf 12013707411) (lf 106114751783081) (lf 66526426882073) (lf 3309875)) (node (lf 7969714099905612644488) (lf 35737953443865) (lf 123710025179297) (lf 3539313)) (node (lf 106113677861009) (lf 6912925767) (lf 13355929156955920744490) (lf 105563719991326)))) (node (node (node (node (lf 1204363) (lf 14362001443) (lf 1204363) (lf 1204363)) (lf 1384611) (lf 14564270279) (lf 132507192107217)) (node (node (lf 25840603766799) (lf 16241942642) (lf 25840603766799) (lf 25840603766799)) (lf 7315267629) (lf 14295916691) (lf 3260675)) (node (lf 30238650327059) (lf 12282388627) (lf 136903761928345) (lf 3227973)) (node (lf 1286173) (lf 7084382990303170461848) (lf 1892455) (lf 10939924496))) (node (node (node (lf 9597689991) (lf 11677491246) (lf 9597689991) (lf 9597689991)) (lf 88859811120682653817520134) (lf 1679437) (lf 134706483716307)) (node (node (lf 711647915559436422) (lf 133055940280416) (lf 711647915559436422) (lf 711647915559436422)) (lf 1360113478899384334) (lf 14832836821) (lf 3522833)) (node (lf 118208171532435) (lf 16443187381) (lf 1810525) (lf 3473751)) (node (lf 157232243359766) (lf 175926223011888) (lf 1071984270166769830) (lf 95667712540696))) (node (node (node (lf 110510650499207) (lf 12214640694) (lf 110510650499207) (lf 110510650499207)) (lf 1384489) (lf 5436399631) (lf 16712114389)) (node (node (lf 7674638256168252850316) (lf 16643981418) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416622121) (lf 999917878962176198) (lf 3260709)) (node (lf 84122774184073) (lf 101167352037526) (lf 15101321431) (lf 3506535)) (node (lf 88521357598865) (lf 696397) (lf 132506789159081) (lf 100066027552796))) (node (node (node (lf 9597722763) (lf 133053792796736) (lf 9597722763) (lf 9597722763)) (lf 15637815465) (lf 123709085556881) (lf 136905574121656)) (node (lf 12013756563) (lf 132504104607919) (lf 103972048106303450790821912) (lf 3473719)) (node (lf 7969822190145161560200) (lf 106115288719541) (lf 1013431976714764448) (lf 3342709)) (node (lf 7084274890716363292816) (lf 118210990497927) (lf 16175177901) (lf 123155906297886)))) (node (node (node (node (lf 1597587) (lf 1335397) (lf 1597587) (lf 1597587)) (lf 1482921) (lf 15638077641) (lf 132507057856689)) (node (node (lf 2080497675) (lf 14362124374) (lf 2080497675) (lf 2080497675)) (lf 11879686315) (lf 16309182611) (lf 3350935)) (node (lf 47830836371463) (lf 1482805) (lf 9150593986187708924056) (lf 3211591)) (node (lf 51129237069837) (lf 12013887643) (lf 1612345848116297766) (lf 9664225296))) (node (node (node (lf 10134610055) (lf 11677769774) (lf 10134610055) (lf 10134610055)) (lf 100616656707719) (lf 7315628109) (lf 134156727894226)) (node (node (lf 783713206178758790) (lf 16107044965) (lf 783713206178758790) (lf 783713206178758790)) (lf 131403519221931) (lf 14832803989) (lf 3522841)) (node (lf 118209782210711) (lf 31339772698647) (lf 15101305045) (lf 3244381)) (node (lf 88521357615255) (lf 12953518240) (lf 66528037642313) (lf 13087473688))) (node (node (node (lf 110511187435657) (lf 131953610063926) (lf 110511187435657) (lf 110511187435657)) (lf 3825606697) (lf 183623408467982) (lf 2039929)) (node (lf 1812111379) (lf 35737416605713) (lf 999917328870719638) (lf 3211559)) (node (lf 119307817394327) (lf 66524279136309) (lf 14967038111) (lf 3391851)) (node (lf 123705863954577) (lf 1679561) (lf 9150666052578913616040) (lf 10469851164))) (node (node (node (lf 11476787339) (lf 15033172035) (lf 11476787339) (lf 11476787339)) (lf 8560118009301034123400) (lf 132505178546321) (lf 942187)) (node (lf 29139004497941) (lf 132503030833297) (lf 123709622509769) (lf 3211577)) (node (lf 1270030489893355530) (lf 106115288719513) (lf 1859683) (lf 3449251)) (node (lf 8265006124671490523280) (lf 963880284776317062) (lf 16175194343) (lf 10604068894)))) (node (node (node (node (lf 1543577607) (lf 16107044899) (lf 1543577607) (lf 1543577607)) (lf 1876149) (lf 15638012041) (lf 1085498367650955440)) (node (node (lf 3154370575) (lf 131955757547606) (lf 3154370575) (lf 3154370575)) (lf 15906250925) (lf 7852433491) (lf 3547567)) (node (lf 100615582834835) (lf 4094107701) (lf 14832787611) (lf 3440975)) (node (lf 88521223397525) (lf 11946770586) (lf 128108608643271) (lf 9664503824))) (node (node (node (lf 13355901063) (lf 131953073193006) (lf 13355901063) (lf 13355901063)) (lf 127005875364007) (lf 15906480331) (lf 2007157)) (node (node (lf 10035389090457605750792) (lf 16643981413) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 131403384971407) (lf 1540279456911474758) (lf 3408159)) (node (lf 7896026205551489900690) (lf 1396146124410372118) (lf 1810637) (lf 3473761)) (node (lf 122606352326799) (lf 581699) (lf 136905372803303) (lf 126454038577176))) (node (node (node (lf 1138699) (lf 13087801408) (lf 1138699) (lf 1138699)) (lf 7046897705) (lf 6510223433) (lf 1693419988130136120)) (node (lf 3422773267) (lf 62126769446929) (lf 53332287348809) (lf 3457327)) (node (lf 101715631349897) (lf 66524279136297) (lf 193520556802128) (lf 3375473)) (node (lf 123705863938201) (lf 1876181) (lf 59930564976683) (lf 10603487262))) (node (node (node (lf 13624500363) (lf 1876163) (lf 13624500363) (lf 13624500363)) (lf 11745468587) (lf 1080987069898653840) (lf 1999068)) (node (lf 117108525703317) (lf 132504104607889) (lf 119311441666201) (lf 3375425)) (node (lf 10537361555) (lf 136901614297241) (lf 827491) (lf 3187075)) (node (lf 417827) (lf 5436416071) (lf 1974385) (lf 11677319203))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20d246bc491099d 0x17aa46cc79d05aa 0xb7c41645eb8b06 0xb4c3ca48db85aa) (w 0x114246ec8db0f22 0x10541f048df88c6 0x238e46e860a91c3 0x1d22472c08f0559)) (q (w 0x1e1435e47498f0a 0x6bc474c6ff11cf 0x23b63bb86dc91d7 0x23be45485b51161) (w 0x1f0a478c7850dfd 0x23ce46988ad09da 0xec4383c69f0e0d 0xec434e870491eb))) (q (q (w 0x5c41cd48f78d8a 0x23ee3bb877491f3 0xec432e88fd8e02 0x240620a851691ff) (w 0x1b1c32f869f0ef9 0x241627f83e09207 0x1dca483c7850db5 0x242e0d9890991ce)) (q (w 0x24363ba87770e79 0x244632f890f8ac2 0x1cea489c5b50cb5 0x245e0d9891591ce) (w 0x197a48cc7850ee5 0x1cea3bac6990eea 0x1d243b9491b8f0a 0x1fe4235878a923b)))) (q (q (q (w 0x1d3634d874c923f 0x1baa478c8f10db5 0x10ec47049199232 0x248e3c2875e9243) (w 0x1b1a492c90d0cbd 0x1d0c35649278d3e 0x24a611482aa8d5b 0x5c4495c2790739)) (q (w 0x1af436d81b1055a 0xc441a646bd8d42 0x49c11e834e8db7 0x24be483875e925b) (w 0x1b0a498c2d30761 0x1352499c6df0ec6 0x16d447149358252 0x158432c860a91c7))) (q (q (w 0x1bfc39d875f0762 0x81c1898018926f 0x24ee0eb81c69273 0xce249ec1370391) (w 0x105426a493f86ba 0x24cc0d84941881a 0x251608481b29287 0x218a4a3c29b0cf9)) (q (w 0x12a449049498a76 0x14a4293856f0ae2 0x8fc2d4494b8a9a 0x253e323863a929b) (w 0xebc474c8e90365 0x254e1c0822092a3 0x255643a88110031 0x1c144abc7430e81))))) (q (q (q (q (w 0x1c824adc55f12b3 0x1d0c391495d8ec6 0x11544afc6e10e47 0x1a643764961855e) (w 0x258e48a855e8d33 0x202642f88090031 0x205640a88790031 0x1b4c1e886970e29)) (q (w 0x151c2a183e092cb 0x1a0414f83b88a87 0x254e1c3895292cf 0x252a27ac4f51209) (w 0x1a6c36f49058a76 0x25a638182af0dbf 0x162c4b5c58d0cf9 0xf241e5852492db))) (q (q (w 0x25c63c286ea92df 0x197a4b9c9190679 0x25c437f497591fa 0x1bc24bcc33d12ef) (w 0x1b1419e897b8d3a 0x162c2c6867a92fb 0x1cb63bb872c92ff 0x260e26189818d82)) (q (w 0x1dcc4c2c7850e55 0x262634c86c0930f 0x262e305869f0ecd 0x2636362897b067d) (w 0x201642488050031 0x1c7a34fc69f0dc5 0xb841dc498f8e5a 0x212c1ae88a29323)))) (q (q (q (w 0x14fc1f0499390c2 0x212c270885a932b 0x261439d4997909a 0x1b1634e86c49333) (w 0x2134431835d1161 0x1bdc3c086ca9337 0x1d042af46f7841a 0x61c00c469d8d3a)) (q (w 0x267e4c181ac933b 0x1b3c18286910dc9 0x226440882208d23 0x81410383989343) (w 0x268c4b689529347 0x83434b86d292a7 0x1b4e03a82c88d2f 0x70a395c72b0985))) (q (q (w 0x19c24d1c185023a 0x21d44ce49a58c8e 0x6341ce48119022 0xed414b8398933b) (w 0x26a62c68638934f 0x1ec1cc49ab8b0e 0x241c39d49ad8736 0x26c64ac83ae935f)) (q (w 0x20524d9c1890391 0xd424dac8350506 0x7224dbc203040e 0x135a4dcc1870156) (w 0xed24ddc3c70796 0x191c31c49bd85de 0x27064b483ae937f 0x1cec4e1c7850e39)))))) (q (q (q (q (q (w 0x150a4e3c455138b 0x27263f987f908e6 0x150c1f0846d0ad9 0x19c4339864f0b96) (w 0x2736323866c9397 0x18724e7c95d0d85 0x170c2d749d18bda 0x1d3439749d3846a)) (q (w 0x1bb647686ec93ab 0xeda476c2f50771 0x27661bb89d783d6 0x1c7a4edc9830365) (w 0x17ec2d749dd8eee 0xf342d849df847e 0x23dc0d949e1878e 0x1bde37b836c93c7))) (q (q (w 0x1a1414186d30739 0x200441880188da7 0x26ec4db80189003 0xcae1958102936f) (w 0x6ca4f2c2830589 0x9224f3c2af1266 0x105c2ea42498406 0xe624f4c61d0c36)) (q (w 0x163433749eb860e 0xc3c1a649ed8b12 0x106c30f49ef823e 0x1a6c3b049f1882a) (w 0x20cc270884293e7 0x85410d839293eb 0x27e616883b093ef 0x27ee10a821b0721)))) (q (q (q (w 0xf824fec4f509a1 0xc0c1cc49ff8912 0x24342b14a0184f2 0x280e194839a8ac7) (w 0x1a22502c26b1341 0x143648a078efe 0x9ec13e8a09841a 0x9f62d9865c84f7)) (q (w 0x1872505c4ed0cbd 0xd744354a0d8596 0x23c41d74a0f919e 0x1a240024a11855a) (w 0x1bac19d46898d16 0x2464331468b8d42 0xd743e346a1867a 0x80c1234a1386b6))) (q (q (w 0x20ac1ae882c848f 0x285e0c48526942b 0x197a50cc07f0a59 0xd845054a1b86c2) (w 0x158e27685631417 0x11ea50ec2290b35 0x287e30d861d082e 0xec2497c92f055d)) (q (w 0x16d43314a2186ba 0x1c76491871c9447 0x19ea34dc69b0e05 0x1a6c3b049238c7e) (w 0x19fa3b0c3b10d37 0xd743f34a258c7e 0x217c1ae8892944f 0x265629e89949453))))) (q (q (q (q (w 0x12c432a4a2b8a4a 0x28be4bb833a945b 0x17a44914a31875a 0x28ce2978a249247) (w 0x1d5a51ac18b0a4d 0x7443dc47578f06 0x1e0e19a899306c2 0xed251bc4ad0931)) (q (w 0x17a43404a3986ea 0x28f62e086189477 0x14b251fc4b50d01 0x197a520c3c90796) (w 0x4343dd4a438c7e 0x291e0ec81c2948b 0x1e92524c61f10d9 0xb4c525c83f05a2))) (q (q (w 0x23745254a4d854a 0x293e1b088709497 0x1d2a528c4910a59 0x14e41f04a538eee) (w 0x25ce4b9865c94ab 0x135a52bc3610b6a 0xf8252cc03d0082 0x10741f04a5b895e)) (q (w 0x13dc1f04a5d8962 0x10341f044f189e2 0x297e2b684d50876 0xe52530c50907c1) (w 0x139c32f4a63842a 0x299e18183a094cb 0x19b433882730ba5 0x29ae31f865c94d3)))) (q (q (q (w 0x1b8a536c6df0559 0x99412446e39316 0x624c5c351069a 0xee23d6c7b70f5a) (w 0x29be10b821b0602 0xf440028a070e15 0x3d402380450e17 0x1160a5814d01f2)) (q (w 0x62023c5fb0af5 0x9ac1c940f5841e 0xf82107c3b9076e 0x105c1f04a0788e6) (w 0x29ce05081c494e3 0xd4253ac5770c71 0xc441d04a778622 0x25964b2820c94f3))) (q (q (w 0x29ee2b884150add 0x19b253ec2291135 0x161c2bd4a7f8ba2 0x86402c83e08af7) (w 0x86620783f680b3 0x15824d8c9b10ab9 0x1d0c3b24a8188d6 0x2a1624884d29507)) (q (w 0x18da49ac4f51269 0x12342938a87896a 0x15440e989a29513 0x2a36271855c9517) (w 0x19c2547c53b0cfd 0x134a548c66d04e6 0xec2549c4d7081e 0x2a5619d897792ee))))))) (q (q (q (q (q (q (w 0x20ac4168843142a 0x20ac0478792952f 0x1a46348820c9533 0x130254dc31d0c52) (w 0x157254ec1af1302 0x10f42934a9f922a 0x42c0d74aa18a5a 0x2a96188863c9547)) (q (w 0x2a9e0f6846f0ae1 0x2aa620b840d0b5d 0x149c292807d0859 0xcec4c481b29557) (w 0xcb43198654955b 0x25d64ba83ac955f 0x156a558c1890735 0x26642b04ab3938a))) (q (q (w 0x7741db49998986 0x142c28283e0956b 0x2ae62d9861e956f 0xdac1d886630596) (w 0x29862818a609577 0xe62503c46d140d 0x24542b04abd865a 0x1194560c1b1157f)) (q (w 0x243c3314ac38122 0x260a487c5b509da 0x2b16551810b09c6 0x1d02563c1cf038d) (w 0xc4431c47419506 0x2b2623186089507 0x1142565c4630abd 0x2b3e2b08acd938a)))) (q (q (q (w 0x25ee19d897b0e61 0x273c0d94ad18986 0xcea56ac45315a7 0x262419d4ad78606) (w 0x6ca56dc1af15b3 0x6ba56ec4c11302 0x118c3014adf957e 0x260e4c181ae95c3)) (q (w 0x153441a4ae38232 0x8e42e185a895cb 0x2ba622f856095cf 0xd3a395c7850e55) (w 0xf423c2c23706f6 0x2bae22d87158e2a 0x1baa576c171035d 0x2662375c55d1236))) (q (q (w 0x1d0c398491b821a 0x2bbe0f485728e63 0x1bca578c3f9099d 0xfc26946f38e12) (w 0x1d042ad4af3899e 0x1340664af58c06 0x20b45258a96809b 0x2bde17d83b4952f)) (q (w 0x19ca57cc6f3067d 0x2bcc5784afb89b2 0x245648a81b095e3 0x157257ec37d0ce5) (w 0x13e42b64aff89b2 0xd3401e82489603 0xf9c25f4b038696 0x2c1e08c81ae960b))))) (q (q (q (q (w 0x2c2622384450ad9 0x191438987390ed9 0x16d42ca4b0b87a2 0x2c3e135834e961b) (w 0x2c4639e872d0981 0xf42589c3750695 0x1041fb470f8e1e 0x19b258ac5a70b52)) (q (w 0x7ac3d74b178b7e 0x2c664158a1506c2 0x265458dc6470cf5 0x2c7e13485d2963b) (w 0x133c26b812b0a2d 0x1c4e38983d09643 0x1eba591c90d0cb5 0x136427684d30242))) (q (q (w 0x41436381b2964b 0x27142af46c78e12 0x244594c453164f 0x1b0c0d84b2b88ca) (w 0x1154390c7210ec6 0x271c2b04b2d8122 0x2cc60c6852c965f 0x2662559cab311bd)) (q (w 0x46419d4b338216 0x2cde29e867a966b 0x2ce641d8b0d107d 0x2ce446f89dd0e95) (w 0x16cc30d474b907e 0x118c55949dd8596 0x2ce61f388de9567 0x6c259dc54d0d0d)))) (q (q (q (w 0xd6c1d84b3d8122 0xd3401e834a967f 0xcae073832a9683 0x9122bdc2090af5) (w 0x80c12642458406 0x19562c68654849b 0xfea2bec2090af9 0xf1c1fa43fb878e)) (q (w 0xfde1e383f687eb 0xa1218ac2070629 0xf2c24c4285840a 0x92e101824a8933) (w 0x17d21fcc3c707f1 0xf2421645f58b16 0x24861e48920885b 0x175a2e9c5890ba5))) (q (q (w 0x16242ea45d78b12 0x29462a98a508bab 0x2972525c3a91495 0xf2c51b4a5d8b1a) (w 0x28b62c68a2c946f 0x862023c209008d 0x16345574219878e 0x2c062a78b00955f)) (q (w 0x19122ddc5810b75 0xefc1f546458b0a 0x10a61e0842887d7 0xc122dec5810b79) (w 0xf0c243430583fe 0x8be0fd822e890f 0x15e2116c1fb0459 0x49c3c242018402)))))) (q (q (q (q (q (w 0x1e163f589c88af3 0x2a6a3c1c7831145 0x7f413d49c98b0a 0x272e4f689ca84f7) (w 0x1248dc4e31235 0x1a5400246938d26 0x1a3634680048d2b 0x832002c68f0009)) (q (w 0x1b2c106468f8d92 0x1b2e366820c8d93 0x832366c6cf0419 0x1c341e8420d8da2) (w 0xf4638883d08d9f 0x1aaa359c7770d65 0x1d0c35a46ab8ec6 0x1abe38486ae8d6b))) (q (q (w 0x1d1a35bc7090d6d 0x1dfc36a46d18efe 0x1c263c087688dab 0x1b3a364c7810d91) (w 0x1dc434646cf8f02 0x1b2e3b886ca8d1b 0x1a92386c7710e1d 0x1d7400246a58eba)) (q (w 0x1b363ae86cc800b 0x1aa21e8c75d07a1 0x1ce434946a98e72 0x1c3e39c87128d27) (w 0x1aea353c6fd0d4d 0x1bf437446bb8dfa 0x1a5637e86948dd3 0x62101c2030031)))) (q (q (q (w 0x82400c42138426 0x7e60fc80188413 0x62102c2050031 0x84400c4207840e) (w 0x1bf640b80188423 0x62388c7e10031 0x209400c47139032 0x1d0e41080188e73)) (q (w 0x623a3c7cb0031 0x207400c475d9052 0x663c780188ec7 0x882005c00b0441) (w 0x5411040118022 0x8864068220802b 0x8062bf83c50401 0x15f22bfc3cd0af5))) (q (q (w 0x161c023457d8b0e 0x1da62568aae808f 0x7e2104c3cd0411 0x21f437e41f99016) (w 0x88643f82208dfb 0x1c4a388c7eb0e21 0x223c39c47139106 0x1d0e44587428e73)) (q (w 0x1d723a3c7d30e8d 0x221c3b1475d9126 0x663cc80188ec7 0x1c3a3b8c1ff1391) (w 0x19723bbc4e509ba 0x14dc555477f8756 0x20c441c83e1091a 0x1e0601982488a6f))))) (q (q (q (q (w 0x1e3e008800b040d 0x17f23ccc4470c39 0x1ec14247cb88da 0x1f86078839a8fa7) (w 0x1b9a3e5c7cb0d0d 0x10fc34046e78d26 0x14e4406c5251017 0x4644bd84c0902f)) (q (w 0x136428a81d30fc6 0x1f2c2b8856d1632 0xf7418183111056 0x20cc24185370a72) (w 0x130240cc8430922 0x2c6408c865f130e 0x55c3f1834d1056 0x136428a816303a6))) (q (q (w 0x18fc3e585710ada 0x20c42bd88190c72 0x20cc241853907ba 0x210c29b88170922) (w 0x20663238a8e8f97 0x1ddc10647cb8f96 0x2076379833a8eef 0x18f2410c4ab150d)) (q (w 0x115a412c639095a 0x15343e548298e42 0x21f62fb86868f97 0x44434a487f907e) (w 0x14da4e4c1b3022e 0x27cc30445378a9a 0x2a6e121834e950f 0x152423781e30ae1)))) (q (q (q (w 0x152603b828483c7 0x23f61d888fd0cc5 0x187430c82cb0b66 0x540058800955f) (w 0x88c2d74b438022 0x119c3044b458b66 0x1c863908452968f 0x29d25a4c09108ce)) (q (w 0x90c4004a758606 0x2d2e188818d0696 0x111429b85390d01 0x2d2443f4b4d8a6e) (w 0x2a8429281710846 0x1e443f185150922 0x1f2c55381d903d6 0x14e42b6857107ba))) (q (q (w 0x17b434047cb8a9a 0x2d3e2ed860890ff 0x270c048846708a6 0x2d4638189f30dfe) (w 0x2d441d886db1429 0x1e4443f883f1496 0x58c0ab81e90fc6 0xf7441e851503a6)) (q (w 0x14e42b685711086 0x2d343e5882d0a9a 0x17dc30c47cb8a6e 0x1f2c248880c969b) (w 0x1f2e29b85390a9a 0x14925a9c3110735 0x153458084910876 0x42c54e4b558a72)))))))) (q (q (q (q (q (q (q (w 0x2d5c0c487e296af 0x136428687af02e2 0x1494294856d0906 0x20cc58d843f088a) (w 0x153429c87cb16aa 0x1c7422845378a6e 0x3fc0d345398c06 0x2d56256867e8f97)) (q (w 0x80a5acc10d0981 0x42c56e4b5b8072 0x289432f4add89ce 0x26145afc77316bb) (w 0x1b243a985ba96c3 0x2d96273877496c7 0x71a23ec47d0ad9 0x2444cf4b67814a))) (q (q (w 0x3a4400499f87ce 0x149c03e84d315e6 0x189c3ba4b698a4a 0x1dd65518b570d82) (w 0x1ebc3f1809115b9 0x20f25b5c1eb03b2 0x1bfc55d4b6d8cee 0x2dbe36088e711f6)) (q (w 0x19fa5b8c105038d 0x5c42944b738c9e 0x2db44204b758846 0x182a5bbc53716db) (w 0xc025bcc3b10d36 0xc0c1cd4b7b86ea 0x135a5bfc17116fb 0x20e45a14b818076)))) (q (q (q (w 0xa601483ea9687 0x19725c1c25f0b75 0x2e162dc860b04ae 0xfb42fb85c10b4d) (w 0x2e2617f83b8970f 0x2e2e30e84170c35 0x11425c6c33102d5 0x187a014c4530052)) (q (w 0x9422b4b8f85fe 0x1912012c3e90986 0x18da5c8c6630642 0x196a5c9c64b0916) (w 0x193431c4b919722 0x10d42188450972b 0x2e5e21f842c8863 0x2e0e32d8b830cbd))) (q (q (w 0x14d25ccc6cf0ea6 0x1a1a29ac70d0e6e 0x4a426b470d8aa6 0x19c214473787e6) (w 0x32a033c45508a2 0x12445b44b9b8882 0x1a5c3aa4b698aa6 0xeb44ac855c973b)) (q (w 0x2e8602f8688973f 0x5aa5d1c24306a1 0x108c2294ba58656 0x2ea636c822c974f) (w 0x2eae2d884110b51 0x2eb6292880b1555 0x202c2164baf9062 0x2ece49381ae9763))))) (q (q (q (q (w 0x29dc3be8bb5820a 0x20041a982430cbe 0x14ac0b8818b1696 0xc4431d863f1762) (w 0x2e625dbc5550fc6 0x117c22d849d144a 0x1cec54e8adf0aba 0x2bb436088e711f6)) (q (w 0x4645d8852b02e2 0x20bc41b8bb71056 0x2ebc2aa87e30b1e 0x210c41989f516da) (w 0x1fc1ce4b998bfe 0x2eee0c6852b1773 0x5c456f4b999732 0x20ac08c8bb10a56))) (q (q (w 0x2ebc2aa87e3176e 0x210c41989f516da 0x2eec5cc883f08c6 0x20ac1888ba29733) (w 0x1f8c54e81050232 0x2ec429481710312 0x2e8e24b84831002 0x73c2fb8303152d)) (q (w 0xe84082814103a2 0x2a5e0e481c50d0e 0x2e8c0c68bb90a51 0x2db45cc89f51066) (w 0x19fc319839a9747 0x2e8c5dbc523175f 0x156a5cccb6d1732 0xd2c2318353124a)))) (q (q (q (w 0x18ec2d2883f0c7e 0x1a1c1888aa510fa 0x1f8c54f8b06924b 0xcfa54fc1710312) (w 0x2e141ab822d060a 0x121c24f8b830cbe 0x1ca43aa86e50db2 0x113c34a80050d26)) (q (w 0x130401284c302e6 0x27cc47d81af0366 0x249c37989c3130a 0x1d1439d873f0e7a) (w 0x2a5c3f181190aba 0x1c007805f00f2 0x14b4211842d00fe 0x20bc492882b153e))) (q (q (w 0x27d441988430ffe 0x14bc5b6858f0c46 0x20e44ca83fd0a7e 0x2e642a087cd1062) (w 0x9603f842c800b 0xd7c04e86931751 0x6cc19f817502e6 0x20ac08c8b070676)) (q (w 0x1bcc1cd83030622 0x1f8c2ae8745124e 0x20bc00285550a36 0x27d441988430ffe) (w 0x1f342978b6d0b1e 0x1572002cb990a82 0x292c1d8444f9622 0x7440e7882d142a)))))) (q (q (q (q (q (w 0x4643d787e30386 0x26142608105021a 0x156c3a2873b0e0e 0x21f4415883f08c6) (w 0x120c28c851f16a6 0x210c5cc852f000a 0x165b689f51066 0x127e418857b1549)) (q (w 0x1f8c24f8ae31055 0xf9c29381710312 0x27d45b680051076 0x1424f46d99066) (w 0x1fc14246e596da 0x1a041ce829b142b 0x1ccc4938aed0a56 0x1b9441581190986))) (q (q (w 0x27d436c85550fc6 0x20cc002883b07ce 0x1b960c1839a8db3 0x14b454bcbb90859) (w 0x20ac29f8a9f1623 0x1436c852f093e 0x127e41989f516da 0x261441581190985)) (q (w 0x15741cd873b0622 0x127c2aa851b0fc6 0x2db44fa86d90a5e 0x20cc002883b07ce) (w 0x14a45dc8bb0893f 0x117c04b870a8db3 0x15840d884310a62 0x6c57681110aba)))) (q (q (q (w 0x62440087cd0fc6 0x1b640b8818d0306 0x125c3ff882f106e 0x1cbc4ae8733124e) (w 0x120c25f872d0e7a 0x2db45db883b07ce 0x20cc00289f5093e 0x10c4297855c8863)) (q (w 0x120c25f872d0e7a 0x1441d83e7093e 0x19f2002c9f51066 0x1352218c39b0c62) (w 0xfbc26a449f87e6 0x2db42488bac8db3 0x1c2e00285531062 0x1dbc2f583cf1721))) (q (q (w 0x95c19086970eb6 0x182c4898663051e 0x1cfc39e89f311f6 0x95e2da855b15ea) (w 0x2b5a147c963035d 0xd8419d43218de6 0xf3e18183111056 0x18f433c8b4d0af5)) (q (w 0x1d1437983cf0c76 0x106c08287af0aba 0x133c26b84ff082a 0x29423adc52f1062) (w 0x18f449c818d1772 0x12441f783ed0af6 0x133c26c875a8f9b 0x20e441889950f9a))))) (q (q (q (q (w 0x1d6e24885531086 0x158c41d89251055 0xf3c31d863f1226 0x1d1439e86f311f6) (w 0x13fc082855b0f5e 0x14bc26784d709b2 0x17643a543cf88c6 0x20dc12b8af50bb6)) (q (w 0x20ec2da84630ffe 0x176441e4257907e 0x2944211874b0a72 0x95c5928801031a) (w 0xfbc1f6883b0b6a 0x118c4ca83cf07c6 0x188c248875b107e 0x154c385852f16da))) (q (q (w 0x1442188391062 0x19341868638800b 0xf3e0c0839c84af 0x14e629480f10931) (w 0x1f822b1c0ef0699 0x1d2e24c870b81e6 0x2dda3adc3e70985 0x2dda3e6c56d08e6)) (q (w 0x1441a853b14f6 0x249621685288fc3 0x2aac24c800f01e2 0x2a7e188834a94f7) (w 0x1441a854d0fc1 0x2b5e0028ae48fc3 0xe82572c633151d 0x2bb62948025804a)))) (q (q (q (w 0x5c45764b258312 0x2c943f18b5715db 0x1ebc555848315ca 0x136427b850b1066) (w 0xf5c4188ad70f9a 0x1441a8b6d0a6e 0x2aac5728b248f9b 0x20c429b83d70a9a)) (q (w 0xe6c5a585fc95af 0xd4c58c86870622 0x2b5c3f18b510762 0x125c5b5882d11ba) (w 0x1e4441e8aab0906 0x20c42a6856d08ea 0x2db429b83d71086 0x20fc3f08005106a))) (q (q (w 0x2da44194ad78f9a 0x182256bcb6d15ae 0x23ec4f9865f1246 0xdac1d887010e06) (w 0x1e4441688dd08ce 0x2bb23c8c1d703b2 0x2aac2418b5715ca 0x159c26c83d71062)) (q (w 0x142c3d784f71066 0x1ebc3c887e30a6e 0x20fc56b84d90a16 0x2db429b88430f9a) (w 0x159e3f08005106a 0x159a3c8c0971411 0x1600288350a76 0xed22b3c5550d0d))))))) (q (q (q (q (q (q (w 0x10412247cd86f2 0x248e2f6867a8fc3 0x1f862d487e10b4d 0x121624281110989) (w 0xf8256bc5cb07c1 0x127a279c4fd09e6 0x103c58a4ae58272 0x141c1f04aed8b4e)) (q (w 0xe2c1dd4b198a1e 0x12bc22188e0964b 0x14e629c852491c3 0x2d2e32883730cdd) (w 0x3325a6c6510cfd 0x3bc18a4b518116 0x2dae1cc8b69873a 0x25c04e86950e35))) (q (q (w 0xf9c242845500ce 0x1216187835080cf 0x171c57e4b778262 0x1ebc086882a970b) (w 0x18f25ccc37d071a 0x17f43434ba3892e 0x2eb63a0855e9753 0x14925d8c109035d)) (q (w 0x2c6a5ddc447087e 0x17a457a4bbd8a7e 0x265441f8b1b08c6 0x20c42d9841b0b7e) (w 0x2a6a57ac4d91072 0x10b42954a9b824e 0x154c5dd84f2977f 0x255c2b04bc18922)))) (q (q (q (w 0x13cc5e08bbc9787 0x2f060c4839c977b 0x4645a187e3128e 0xc44415833b1732) (w 0xd4c32383030652 0x2d342f98b42978b 0x20c44ca83e11636 0x16943434b439072)) (q (w 0x20ac3f18a770aaa 0x143c3d7810d0216 0x13040828b991686 0x18e431d84830952) (w 0x1cec3798985178a 0x20cc32384d90e8a 0x15744188839177a 0x136441a8af50cde))) (q (q (w 0x2bd60028b6d0c8e 0x2bd45a1c52f0cfd 0x2bd60028b6d0c8e 0x2c6c2f688df107d) (w 0x16544ca83e10bc2 0x2f1433785b30836 0x1cbc379895d0e9a 0x120c25484bf0e66)) (q (w 0x15ec1f386370c72 0x2ef44198af51076 0x20c426c8647107a 0x20d40028b6d1072) (w 0x2e662aa81c495eb 0x180a5e2c5e90cf9 0x118c33e85e9175a 0x191c33685b3106a))))) (q (q (q (q (w 0x2eb60028b6d15ea 0x2c6a5e3c5ef0cf9 0x12344ca83e10bda 0x172c2bd86371793) (w 0x20c45d6883f0b7e 0x2bd4323866d1072 0x191c5a1800516da 0x2c0a41cc00516da)) (q (w 0x1c09d4af58622 0x105c29d856c975b 0x14dc28486470cda 0x1641c800516da) (w 0x16002854d1071 0x29a229bc26f0ba5 0xf8241cc3d90c9e 0x138c5ac4a69895a))) (q (q (w 0x2db65b983e096b3 0x27260d881751391 0x1a0a5e5c7410c11 0x24342ae4bcd8ed2) (w 0xb6416e8696921b 0x2f4608c81b2979f 0x296a5e9c379076d 0x11642ad4bd5887a)) (q (w 0x125409884d28ab7 0x1a3c06f868897af 0x2f6e47a874497b3 0x1db25eec64b0cfd) (w 0x1d042b0476d8e1e 0x13842b04bdf8c06 0x2c8e591856097c3 0x2f8e2e3838d0ce5)))) (q (q (q (w 0x17d25f2c2150be9 0x1d043054be787ba 0xe6a5f4c46b1502 0x4b40e14beb9272) (w 0x2fbe086833c97db 0x19b25f8c6510ce1 0x14242a14bf391c2 0x2ab25fac5730ae2)) (q (w 0x3cc24c4bf78212 0x2fee1c4867297f3 0x17b433d86650c31 0x2ffe14f867c97fb) (w 0x2f2e2358bcb1501 0x300601e80ed0405 0x15ee16382410af5 0xe72601c1350391))) (q (q (w 0xdac42d4c058506 0x30263a2855e980f 0x812605c9c308a9 0x11942af4c0d80f6) (w 0x23c647882ac981f 0x8324e8c47113a1 0x14b2608c2cd059e 0x444024c138312)) (q (w 0x1e4a60ac851002a 0x60c1ce4c1788ca 0x30560058c149833 0x306e25884a90c6d) (w 0xb1260ec0a7058d 0x12bc52a4c1f85e2 0x14a4078852494ab 0x276e08589da9843)))))) (q (q (q (q (q (w 0x14b2611c2f1058d 0x3b4612caa1085a 0x30a61868398984f 0x2e424e2c9c508a5) (w 0x214460a476d8eda 0xbe41c383ba9723 0x30ae1c083b6982b 0xe6a616c2f30771)) (q (w 0x5fc0d34c2f8626 0xb4c2da88fc9863 0x198c48e859891fb 0x2e8e49c8ba2923b) (w 0x18e2619c849100a 0xeea61ac30d0c92 0x3bc1cc43bb83aa 0x1cec2ae4c37873a))) (q (q (w 0x30ee4ca85269873 0x182261ec32d0629 0x88c3504c3f8bd2 0x31062d385b10b66) (w 0x310e0758037040d 0x27a610a82e513d1 0xaba622c69f0559 0x25e41d846e38dc6)) (q (w 0x311e075820692f3 0x18f21fcc40f07f1 0xcb431e4c498922 0x2822625c4910c6e) (w 0x8fc1a74c4d8512 0x81410182c8989f 0x25e61ad897898a3 0x169c2d882690489)))) (q (q (q (w 0x4be09781c298a7 0xf8248cc9190675 0x89c5044c5587da 0x9e4533422b8456) (w 0x315e1558a67867e 0x2cfa62cc32d0cf9 0xbd41da4b3f85a6 0x106c20884d498b7)) (q (w 0x1bfc4b8833898bb 0x134c01d83f898bf 0xec2d843f989ae 0x202c2944c618072) (w 0x31741f0899518c7 0xe44dd857d0b5a 0x12ac2944c658076 0x502633cb310932))) (q (q (w 0x311a634c007001e 0x31ae1a7834b0266 0x30ea636c2291151 0x30ea637c3e1091a) (w 0x29041ec853d16aa 0x2ae622c8ab896ab 0x2a0a638c5f30d01 0x172c30c4a838c8e)) (q (w 0x31d62338b2c98e7 0x31de049809f0f15 0x182a63cc3e708a9 0x118c5ef4c7b88ce) (w 0x31b6636884c97bf 0x158263ec4670f39 0x31fe23189c5938a 0x1302640c3e713b5))))) (q (q (q (q (w 0x32043d84c838232 0x4244f14c8590a6 0x3226135866e990f 0x18da645c1191559) (w 0x118c2294c8d8922 0x324604f87e6991f 0x18b625f862d0b29 0x324e3d382ed10dd)) (q (w 0x22f4008800b0e71 0x325e2978680992b 0xb840054c998bd2 0xb843c74c9b85ce) (w 0x6241d04c9d85ce 0x81410182c2993f 0x328611080110016 0xb14161807516b5))) (q (q (w 0x3282651cc3716b7 0x328c1ce4ca1802a 0x1fd2653c27f194b 0x443884ca987ce) (w 0x1fcc00a87f30016 0x4400a88089957 0xd42656c8670016 0x27a2657c23d024e)) (q (w 0x2b440449e98bf2 0x4740c281c89963 0x32c60558cb09967 0x14b2486c90d0cbd) (w 0x2eac1fb4cb581e6 0x21a41f38860996f 0x9ac13282c29973 0x2d9e0e78b669977)))) (q (q (q (w 0xe6265ec3e30b61 0x3cc6124cbf862a 0x28fe51f86549983 0xa1422385f90be9) (w 0x330e4a3867f0cfa 0xa6c2fa85f90509 0x330c1ee84b50d02 0x1da428f867e998b)) (q (w 0x33260778350998f 0x27a2665c0b10391 0x9fc1ce49e98bde 0x333e1948398999b) (w 0x334613582650581 0x334e2a881d3038d 0x243a66ac4630ac1 0x31742ea4cd788ce))) (q (q (w 0x3366503861e8bab 0x4ba66dc9c308a5 0x722097c557030a 0x155c09a8cdd815a) (w 0x8142498c2499bf 0x155c0c48a4119be 0x8f41a84cdf8506 0xe0c1c4800a99c3)) (q (w 0x28405289b699c7 0xe6a672c1370aae 0x311c6654ce7862a 0x339e5018ce69997) (w 0xe72674c29b0d01 0x61c0e28ceb80ee 0x33be2fb857e99db 0x310e0e28c430735))))))))) (q (q (q (q (q (q (q (q (w 0x1caa678c6470cf9 0x33b4621472b87ce 0x19f422385f49887 0x33d61978cf38cfe) (w 0x33de61780f10c75 0x2f2a67cccf5076d 0x2bcc09d4cfb89da 0x9041634cfd89a6)) (q (w 0x8cc60e4cff98c2 0x340e05382c09a03 0xf82682c2e90466 0x11e2237c46f08ea) (w 0x341e22284170c2a 0x342601b803d058d 0xd2c6238d0b8d0a 0x26543404d0d869e))) (q (q (w 0x19c420d8b1e9a1f 0x840244b1f8cde 0xf5c24040218812 0x1384488447f88fe) (w 0x2af403d839a8903 0x16d43024d11865a 0x32aa68ac2d31a27 0x182268bc2f705fa)) (q (w 0x158439f89f31476 0x102401180489a33 0x119405f856108aa 0x28f62fb8a3c8813) (w 0x346e2df85f70c35 0xf9c3fd88d70fd9 0x1cec4e184550cee 0x1fdc3fa8c770abe)))) (q (q (q (w 0x1a142fc85f70fc6 0x1fda68ec7ef1716 0x270c15684530bca 0x157c3a2873b0d3e) (w 0xb2c17287e318ee 0x17bc340852f1a3a 0x1fbc206841508b2 0x2aaa239c47708e6)) (q (w 0x11cc6874d1d8a9a 0x11ce3f587f30bde 0x280a68fc6510cf9 0x19bc690cccf0fa6) (w 0x2652691c61f0bf2 0x1fcc3f58d230b96 0x1fea691cb4d0ca2 0x18545f94d258cee))) (q (q (w 0x349e3f987eb0c2b 0xe0c3f38bdb0ab9 0x19b433784d906a6 0x19b25edc52f0ca2) (w 0x2f6c3f785430a12 0x349c69182cb0c2e 0x1fac3288b4d1a3e 0x9ac3104bdb8fe6)) (q (w 0x142453f86730cf2 0x1fcc3f585430f0a 0x34923c2c5cd0bfe 0x348e3fb8a7f8c8e) (w 0x1bcc5f74d279522 0x1fd43a287ed0452 0x17dc2ae84f30fc6 0x188430f85ed0bf2))))) (q (q (q (q (w 0xdf413587ab0fca 0x14bc2e68353071a 0x238426c87850fde 0x19ba3c2c7eb0fe6) (w 0x349c3fb878514fe 0x19dc3fb47858b9a 0x2fbe1c483b494ff 0x1fea693ca070ad9)) (q (w 0x348c33f4a7f94fe 0x1a1466c47858f0a 0x1e146554d239a4e 0xb444b0478597b6) (w 0x19b24b0c3e70452 0x150c33f4bdb8ca2 0x34ae4ca867e9a53 0x23d2696c47707c1))) (q (q (w 0x60c2934d2f8596 0x9cc20d85d69a63 0x171c2d4466b8cd6 0x34d64af82ae9a67) (w 0x17145d583410ce5 0x34e61eb85d69a6f 0x1ff269dc4730c39 0x34f626c84e10ce6)) (q (w 0x3340f080710115 0x34fe1eb841301a2 0x20d26a0c3790695 0x139c3d849f593ea) (w 0x139c3ae4d4390b6 0xde43394d458f5a 0x138427387ba9a8f 0x1f1c27188b09a93)))) (q (q (q (w 0x13b43dc4d499a92 0x13b43d54d4b912a 0x4b46648bec9a9b 0x353e1f385989993) (w 0x35266a48d4b1145 0x3326a5c9b712a9 0x10445784d51883e 0x138c3e04d53899e)) (q (w 0x138c4574d559156 0xb841da4d578f8a 0xb1c03b82c29ab3 0xbec17a8caa9ab7) (w 0x9bc13482c69abb 0x4400a87629abf 0xe241c188b519c6 0x358623287a299c7))) (q (q (w 0x35226b1c30b0735 0x311a6b2c4d90ce6 0x359e1cd839d0506 0x215a6b4c5fb0d0d) (w 0x3f40b74d6b88c6 0x35be04f81b29adb 0x249c6b8c09f0361 0xe146b64d738e8a)) (q (w 0x13dc52a4d759632 0x15f61e6857c94ab 0x3002023c3cd008d 0x154c46b4c018796) (w 0x24f62ab893c91af 0x2f526bbc1dd1855 0x9540104bd58792 0x2cde3258b368043)))))) (q (q (q (q (q (w 0x1e3a4e9c5f713a5 0x48c5b3478f802a 0x27a610e89e896cf 0x24d2670c13919c1) (w 0x25bc5554935801a 0x20e61ef88389557 0x2f226bcc4e31665 0xf7c5aa4bc98796)) (q (w 0x33e610d8cf896ab 0x35d258fc9ed163d 0x11c2bd4d75843e 0x35ee29e8bdc8af7) (w 0x29ea115c1fb0455 0x26ec52f4a7b92de 0x319601b8c6494bf 0x2ce05980070169))) (q (q (w 0x2d609f80090285 0x33da09fc2210f1d 0x342bd41438626 0x1e3e2a78a5e8af7) (w 0x17d252fc55318c9 0x24c22a4c658536 0xed267bc3e708ca 0xdc5c04d7d93ee)) (q (w 0x35fe1b783b49703 0x32823c4c4650f11 0x88c1634d819afe 0x332e0078cca9b07) (w 0x80a6c2c037069d 0x175a6c3c0110442 0x291a6c4c5a91756 0x7b43c54a478aa2)))) (q (q (q (w 0x362e23184670fde 0x158e096856317d9 0xf641ee84ab08f9 0x2e765ce85bc88fb) (w 0x235249dc0a91275 0x31425f6c8c70b6a 0x326c0088d8d802a 0x363e17082e70442)) (q (w 0x2c00880150eb9 0x32dc2d84d919182 0x364e0068742996f 0x134a69dc5ef1a75) (w 0x15342944d95895a 0x3666225808a9b2f 0xe6a6cdc0e90735 0x86c4f587d38fa6))) (q (q (w 0x367e29d86809b3b 0xd326d0c2fb1471 0x17bc3404da38256 0x17bc51f8bc69b4b) (w 0x36a614d83989b4f 0x2a7a6d5c5b30b59 0x363a57acaf504c6 0x2241514dad856a)) (q (w 0xb041a083989b5f 0x4400a82089b63 0x4fa6d9c5870016 0x541014db5860e) (w 0x36e623387a69b6f 0x36ee4f582b30769 0xed2366c6cd0df5 0x36f61c486fb85ce))))) (q (q (q (q (w 0xe6a6dfc5b50cb9 0x2bca65ac18b196a 0x5cc34a4dc18922 0x60c294417382ea) (w 0x37166da8d9c9b87 0x307a6e3c7310989 0xbe46da4c1f8bf2 0xc441cc4dc985e6)) (q (w 0x2a7c01e834c9b97 0x36d41a64dcd8622 0x33d26e7c03d046e 0x28fc33e4dd18436) (w 0x26ec2078a5a947f 0x195252dc4d309ae 0x2f9e6798a3f17ce 0x15fc02383f30b5d))) (q (q (w 0x375623589109ba7 0x36126ebc95719a9 0x10543394d858072 0x143409e4dd9882e) (w 0x377611e82c89bb7 0x377e5f3829f147d 0x36d26f0c2d50f15 0x378e1a6834f0472)) (q (w 0x4f265bc239196d 0x351c1a781570992 0xedc6da826f04c6 0xa126f2c39b0f9a) (w 0x116422a4de7801e 0x139c08686a09bd3 0x17ec14246a186c2 0x154c1fb4deb8536)))) (q (q (q (w 0x1ec03f8a509bdb 0x4400a87ac9bdf 0x1ef63de800b0f7a 0x1d8a67fc68519fd) (w 0x22d400a80110016 0xdec118834e9be3 0x37d613f8c369be7 0x37de00a800b0409)) (q (w 0x186c30f85ed08f5 0x19f430b866e9bf3 0x19dc2ae88ae9bf7 0x37ee6fd83b49bfb) (w 0x5464a86771be1 0x163432386511bff 0xed417a8af71bf6 0x37ee323866e95ef))) (q (q (w 0x19f2700c3e71589 0x15943434e038cce 0x184c2b945658c32 0x1882702c6850766) (w 0x159470283b90ad6 0x380c33e86690d02 0xecc2ba456595ee 0x193c33c8a071a46)) (q (w 0x162c2f68a610cda 0xe242b285ef0442 0x34a22bacaf70706 0x8842ba86670b96) (w 0xe0c2b2858b0bde 0x37fa2b2caf70712 0x36cc2c5813f137e 0x2bdc1c183890bde))))))) (q (q (q (q (q (q (w 0x325433b8ce28aeb 0x8846d98207137e 0x338e57b83830712 0xe0c671896b0015) (w 0x338e2ba8af70712 0x15d4671896b0021 0x25ae57b83830712 0x37c433b8c8d1179)) (q (w 0x19b41ef85131b66 0xe2c2b283db0b12 0xe244b580150b1a 0x25521efcaf70706) (w 0x1c4c67e81711c02 0x5c3db8a41102a 0x2654140800d0796 0x11cc06384770546))) (q (q (w 0x15941c5837903e2 0x188433488ed043a 0x199c30d85f70d0a 0xbd42ba8af70cfa) (w 0x339a063c54107be 0x624140839b1982 0x186c34280c71782 0x2bdc1bc867d0cce)) (q (w 0x15d41ef8cf105ea 0x46408487b8818f 0x11ce2a081f087bf 0x1a022b2c44308f5) (w 0x2052063c575018e 0x15d600880150016 0xf7c3d8810b1095 0x15d6453857487bf)))) (q (q (q (w 0x3252334c9af0559 0x8a44f3496b802a 0xab44af8452992b 0x216c11488c892bf) (w 0x2a8452d852699c7 0x235a694c5530922 0x235a6ffc4110836 0x354a701c40d082a)) (q (w 0x2f5441088d70b3e 0x29045288dff07c2 0x12442a985271542 0x2b2c04f89168b3f) (w 0x381604f84569043 0x46419e4e0787ce 0xaac0328c4c9c13 0x7541dc4065855e))) (q (q (w 0xb4c3b08d149c17 0x189631285968ec3 0x24fc2cb863f14e9 0x23ec34c8a530cba) (w 0x1bfc4738d7094eb 0x1c944938bd09a2b 0xeb2703c09f1c0e 0x373c1a74e0d86b6)) (q (w 0x48409482049c1f 0x2fee2e38bfa8243 0xf46888d9b0405 0xcb4197834b069a) (w 0x384604f89e69a23 0x384e168808f13c5 0x154c3f781191129 0x1ba43b74e158aaa))))) (q (q (q (q (w 0x385e2a0867e8dd3 0x38662c685890cd9 0x237652688dd10d9 0xb0a526c2ed0771) (w 0x372a70dc3990682 0xc4431d4e1d8502 0xd6c5178b3e9c3f 0x388e07584d29c43)) (q (w 0x298a712c0470509 0x8cc1634a638436 0x38a604781b09c4f 0x70a715c08f0fd9) (w 0x2f3c3b74c439886 0xb8c17489a09c5b 0x2ba62758ae89c5f 0x2c562d3840d1629))) (q (q (w 0xaac1568027045d 0x38ce015822c9c63 0x38d62d48d5f1b11 0x255271bc09f0fd9) (w 0x164c44d417f82fe 0x38ee0828a769c73 0x38c634786d51c61 0x255271ec0a90389)) (q (w 0x31841fb4e3f814e 0x24525d5cbab0b62 0x279248ac55f02e2 0x5ec53949e58146) (w 0x2ba411485ba82f7 0x23ec4ab83390cba 0x1bfc380870512e2 0x39062df866e94e7)))) (q (q (q (w 0x2682699c2351a65 0x11ba721c2eb05ca 0x2adc2b9856f0a8a 0x13645ef41e383c6) (w 0x31ea2a2c6710b66 0x5e40e04e4585be 0x11943cd411d823a 0x391e1c389a082f3)) (q (w 0xb1a724c1dd0771 0x17e43434e4b811a 0x393e11182c29c9b 0x35dc17382e11341) (w 0x4543444d779c92 0x394619489bc9c93 0x394e3048c990abd 0x1c0c38289f312ae))) (q (q (w 0x395e27487149cab 0x2cf272ccb8b1329 0x111455b4e5b91ce 0x397e2f68a609cbb) (w 0x1a3a2a2c5451bf5 0x2c643394e618daa 0x398e1c685ed0b9a 0x2c62732c54d0a4d)) (q (w 0x14142374e678a7e 0x19fa282c56f0ae2 0x19e43364e698c8e 0x172c4f88b8b1cd7) (w 0x39be197867e9cdb 0x36fa738c463121d 0x2e2c6874e738c7e 0x39de4938b3c9ceb)))))) (q (q (q (q (q (w 0x6ca73cc55f0e8a 0x89419c4e7b866e 0x43c7244e7d86be 0x39fe1c183b69c93) (w 0x722740c2cb0559 0x2aa451e4e838aaa 0x1dac3224aa98bee 0x3a1e705879a9d0b)) (q (w 0x1a4a744c2cb055d 0x1fb204ac09b012a 0x3974340409b87be 0x397629d85710ade) (w 0x16b2745c5430add 0x24cc1564e8d8afa 0x1b3c39a84ee9d1f 0x187c2f88ad689df))) (q (q (w 0x11c469645f18c3a 0x26822f8c5f10e6b 0x255256bc2fd05ee 0x34246234d2d9a12) (w 0x8fc627834b1ab6 0x3a46197867c989f 0x2682686cd5b1a19 0x14da749c37106f6)) (q (w 0x14de4d28dfb0836 0x2e5274ac09308a5 0x11dc51e43098612 0x3a66082816a9d2f) (w 0x197433184a30c89 0x3a6e049879a8947 0x3a762e084770c3d 0x268274fc5e917bd)))) (q (q (q (w 0x1f2c1f04ea18c9a 0x171428786728f97 0x28dc33d4ea386fe 0x16d43bf8d129d4b) (w 0x3a9e0eb879a8eff 0xeb20f4c1e90a09 0x15540fa450586ba 0x1b9e37383049d53)) (q (w 0xab2510c2d11441 0x1d1434f892b9256 0x245e48b85609d57 0xd3c13c82230551) (w 0x6cc0b88105073a 0xaa634f89270362 0x3ab6006823d1a19 0xe721e7c283079d))) (q (q (w 0xf8c2d74eaf852e 0x2dfe5bf833a9d63 0x386a759cdb50735 0x80c1a84e1b84fe) (w 0x88400a800b0022 0x28c4024eb59b6a 0x1a3435c81769d6f 0x278a35cc0df0d1b)) (q (w 0x27c5e84eb9813e 0x6cc49982b09d77 0x88c08282791267 0x3af61a5834d0742) (w 0xe726b9cd730ab9 0x117c4e34ebf8536 0x3af24e3c3e515d2 0x19dc4674ec1813e))))) (q (q (q (q (w 0x3b1675f861c9d87 0x215a763c08f13cd 0x1ca2764cb910b9a 0x38424381770d76) (w 0xefc1e184c482ef 0xa9c16380048d77 0xa9e165808d0446 0x37e0ff80df0dcd)) (q (w 0x30e20ffce8f17a1 0xec2373c8e709b2 0x30e61ac872985b6 0x3b2e08c8ad9160d) (w 0xe9a35cc0630d71 0x23c4a843a78d9a 0x3b3602b80cc8d9b 0x215446581191041))) (q (q (w 0x9fc14b80050be2 0x3b461f38a1c9d9f 0x1a3a769c05502d5 0xa9c57c4ed586aa) (w 0x13642ae89b10e8a 0x26c6181832d0ce2 0x29b636183ab14d9 0x3b5e04b809d0d19)) (q (w 0x1f9276cc5550f91 0x29b45e84edb8aaa 0x29b608c809f155a 0x26c433886e717a1) (w 0x2662373c119065a 0x26c61f284df08be 0x1572366c2d10d99 0x13843d44edd89c2)))) (q (q (q (w 0x2f82607cc0f0aba 0x1e923c4c7dd0f12 0xed23eec46508c6 0x13844694eaf9d5e) (w 0x3b7e2af855d08d6 0x16ba770c5c70ae9 0xa9c5e84ee38b8e 0x3b9e28d839a9dcb)) (q (w 0x3ba61ad810d1461 0x19bc257841b0a25 0xb8c1624eeb8ce2 0x37646a84eed84fe) (w 0x3bbe04383e09aa3 0x215a778c09f0fc9 0x322a703c8c51c0e 0x322c3d54ef3813e))) (q (q (w 0x301c3d84ef58f62 0x293c3d94c079426 0x4343d54a4f9426 0x35ba77bc4bb07be) (w 0x8c41634ef98216 0x2c3c1634efb85d2 0x446fb4b0f8462 0xe143384df78442)) (q (w 0xa6c6f34efd8ca2 0x3bfe7348681062a 0xc5419580eb02d5 0xe3454889a50c9e) (w 0x4fc780cefd00aa 0x5cc38a4f039dfa 0x386670c8f029e0b 0x3c0e02a838d02d5)))))))) (q (q (q (q (q (q (q (w 0x157234dc69b0c09 0x23ec4ab865f1466 0x832519c7010e0a 0xbf409f4f07874a) (w 0xd4c4fc4f0985ee 0x3c2e16887070552 0x37a786c5790015 0x3b941d84f0f863a)) (q (w 0x3b963428707124e 0x3c461bd83711d69 0xd32789cd110cf9 0x14bc4864f119e22) (w 0x3c5633e86810c7e 0x2d3477fceff0735 0x7d460c85410306 0x191c2f485449e2f))) (q (q (w 0x3c6628d839c8a8b 0x2f4278dc29b0cfe 0x3c7e6418f1d9302 0x334046854510ae) (w 0x17d431b844b0906 0x171c2e6826f0afe 0x5840b1866f1a0e 0x3c6c70c813f09b2)) (q (w 0x162c0ed8647061a 0x86c14d8b688897 0x3c1428c3696d3 0x2da46798651062a) (w 0x3c86079852a9a0f 0x3c8e44386770e71 0x2c640068013002e 0x341c2f685ef1c32)))) (q (q (q (w 0x112e2c581db0896 0x21643798ee51c11 0xd4c2af86770e8a 0x15c066816b08b2) (w 0xa5c14c8ecf1632 0x14bc29f84b5132a 0x874340867d073a 0x118c68c4ecf8d0a)) (q (w 0x9dc1658e071a33 0x1a142be8c53049a 0x248430c8009000a 0x19ec29586650846) (w 0x8644f6813f132a 0x143c283816102c6 0x2dc7678e1909b2 0x62c07380eb01e6))) (q (q (w 0xc540048017001e 0x76c2258d1f19e2 0x39e34284bb1e2e 0x191c31d85230735) (w 0x112e3e9839882c3 0x232c283c67711a1 0x381e6d4844a8fa7 0x3b9c3404ecf81ce)) (q (w 0x173417e861a9dcb 0x22f44b54f258d0a 0x39c7678ee492d7 0x3c6c2e38cac81cf) (w 0x3b3e323830d1bf6 0x3c9e437867710d5 0xd4c11488691d9e 0x4641818c8b067e))))) (q (q (q (q (w 0x21145e886c10d32 0x3b3c0b08f269d9f 0x33c47934ecf9922 0x39e00280e71d9e) (w 0xc346fd8f1b1dc1 0x19dc4554ecf8c8e 0x3b3e7678ee1915e 0x22a47678cf11dc1)) (q (w 0x322c19f83530452 0x1b0434c8e150606 0x3b3e04f884d17a2 0x39c76781611dc1) (w 0x15143fc40e7800a 0x3c6c70c878502c6 0x341a0b0c1db0c8e 0x5860b08b690f0a))) (q (q (w 0x29fa68cc2d31a31 0x25920b0c16119e2 0xe9426f84db0a66 0x1584565835506b2) (w 0x1c1c4ab8931075e 0x118c30487670eca 0x36a43c287f905a6 0x1fc43f487df0bd2)) (q (w 0x3b640b08ee512cb 0x39c3f787e70fca 0x39e0028f1703b6 0x157a0b0c0930f4d) (w 0xe7429782790cd2 0x155407346698d02 0xe7414b8e7481cf 0x3c9270cc6851d7e)))) (q (q (q (w 0x146c6d24ecf9cc6 0x399c77e4e199c32 0xd743c94e67969a 0x28542954ed98f52) (w 0xe6c34087691d7e 0x30642a081830cfe 0x216c75d87fc942b 0x2a1e54386c29d77)) (q (w 0x234c75d82d308c6 0x2c1c1ae89029e4b 0x138468c87f910ae 0x15540b8851b144a) (w 0x118c72a89309207 0x3bcc3fc4f2985a6 0xab2779c35d1e52 0xb4c2318937120e))) (q (q (w 0x3bcc3f28857013e 0xe741cd82790606 0x15547928ef39206 0x170c13b4f258bd2) (w 0x88c671805505fa 0xcec19f8d9106a6 0x112c42d8303061a 0x1b0434c867711aa)) (q (w 0x1ff44678ebb0232 0x17bc2aa800510b6 0xf842e7861e9e57 0xc54488864b08b2) (w 0x1fac655863f1a2e 0xe5c765867f157a 0x1a140b8851b0316 0x345e18184e10aaa)))))) (q (q (q (q (q (w 0x3cb633f87690a55 0x11dc3a28d2f0199 0x14bc4ca855d00ae 0x1fc03880771e5a) (w 0x345c1ce82850026 0x345e22584e106ba 0x196c17e8ab90ac1 0x18fc00588fb0e76)) (q (w 0x201455e86c111ce 0x62c1cb81b10cfe 0x1a140b8851b031a 0x3a0255cc5550fca) (w 0x11dc3a280cd0d3e 0x14bc4ca855d00ae 0x1fc03880771e5a 0xe7413c82850026))) (q (q (w 0x345c3f2809f1572 0x13842aa80050896 0x345e33b88589573 0x17bc2f68ab91e55) (w 0x3a06002858b1e4a 0x234c08c8c971041 0x1554779885b0ffa 0xcfc74b8ce2992f)) (q (w 0x3b943408303132a 0x1a6442d88931182 0x1ff475d81190d82 0x3c5274bc55510b6) (w 0x196a75dc4e106ba 0x1a7c47d82ad13ba 0xe743a2873d04f2 0x14bc28d863f0aba)))) (q (q (q (w 0x277634286810cfa 0x138475d87e5013e 0x147408c971d2e 0x82c2dd4ef38aaa) (w 0x2e0c31386450eda 0xf44367876b0ea6 0x12741f3846308b6 0x320c26185610aba)) (q (w 0x239c47d872d0e76 0x2f444e384e10d82 0x324443888450232 0x3bcc432885d0fce) (w 0x3b92105c555000a 0x2ab4181849d9c0e 0x21344cd809f0232 0x28540fa820b0fde))) (q (q (w 0x39e00280e70aaa 0x14ac105c07f172d 0x19fc7348681146e 0x1dae60c85410306) (w 0x1b0c4f98ae10fa5 0x364a5c1c09f0362 0x19cc26c8b191a32 0x372c53f8b830b66)) (q (w 0x17cc0b8851b031a 0x27bc4f68ebf0536 0x2b225c1c5e906fe 0x3c343a14b9785a6) (w 0x2d3436189f3172e 0x5c428d818d0362 0x27c1bf89ef13da 0x2e5c15487669a33))))) (q (q (q (q (w 0x14aa6c9c09f05a6 0x17d4679853f146e 0x15e46c9874300fe 0xe6c1888307027e) (w 0x27bc4f68d19073a 0x29fa68cc5e906fe 0x2e0c68c87f90a8a 0x3c8a2a2c4bb06fe)) (q (w 0x15e47678b838026 0x112c1888307027e 0x27bc4f685450bde 0x311a68cc00506fe) (w 0x5ac6da81270502 0xf8433980570ba2 0x3bce1bf89ed1632 0x3c3639c86770ec5))) (q (q (w 0x40c779800d1705 0x146c29f84b5073a 0x1a0433e8cf11dca 0x12ec1bf89ef0ed6) (w 0xc443e94b839a3e 0x3c8e101834a9e2b 0x2e0a795c00b0022 0x19dc4374d199a32)) (q (w 0x3cbe14d886b1b96 0x3cc64d683111e4d 0xdfc4f681271c1d 0x3cce231886c9c1f) (w 0x383c798cf311011 0x2e0c1bf89ef1e5e 0x36146a84d199a32 0x2c645b688150ce6)))) (q (q (q (w 0x17cc14f851b031a 0x27bc4f68ebf0542 0x3b826a8c87906fe 0x20544d68f2f8622) (w 0x383e1bf89ef1c1e 0x12d41ce81031de5 0x19f4772851b0a7e 0x383c10d8d510d02)) (q (w 0x346443c837f13de 0xdfc4f7876b03ea 0x1e5225ac4bb01ce 0x398c30d4d198126) (w 0x12d62aa84b49aa3 0x4fc1888ebf147d 0x332707c96d0736 0x11e4103804b1b0a))) (q (q (w 0x372c32a83d907aa 0x36a415085f3053e 0x27bc10d829b1b4a 0x3d223cc6810cfe) (w 0x4fc6e7865507aa 0xd341a78311060e 0x8245528f0c9b9f 0x11e46e781271de7)) (q (w 0x146c291818d0cfe 0x33223cc96d13de 0x1c403b899508ee 0x4c03f8f2d05fa) (w 0x3afc02a8be7050a 0xc441838a3f1c1e 0x25b423c839d0736 0x22d633b88b488f3))))))) (q (q (q (q (q (q (w 0x230a6e7cec311a9 0x7d2761c8c70cee 0x155425a8a1508f2 0x12044384f3581ce) (w 0x12063e984631e52 0x22c445687611151 0x15f46c4848110c6 0xa6c6d48dcb0682)) (q (w 0x1a046d2863f0bd2 0x383c75a851b0cfe 0x12061a9868512da 0x3cd40aa837b06e2) (w 0x39e00280e7096a 0x2b2a25ac2151c1d 0x40a3a0cb970e82 0xcaa3b0c0e50972))) (q (q (w 0x159430e44b98972 0x154c44a45659716 0x2b2c4ac89309e6b 0x27e473d82ae92b3) (w 0xb44383869f124e 0x100620084ee9cf7 0x3022277c5551e2d 0xe72604c4651cf6)) (q (w 0x28540fa4eff9dfe 0x13be2778f178aaa 0x229c73185ef0ae9 0x1af437f4f3790f2) (w 0x3b3c70c89a08d7b 0x3ce644c88751cce 0x45419b869f00c9 0x157c4108745021e)))) (q (q (q (w 0x17a4543406588c6 0x14bc0cc86810362 0xd541ac83af00ca 0x118c04f8f291caa) (w 0x3ce444f806585a6 0x218442587ed0faa 0xcde4398897101e 0x3cd40e781db0aa6)) (q (w 0xbdc72c8da49e53 0xec272cc6850bde 0x164410046bd8d7a 0x23ec31185e70946) (w 0x1afc36083150eae 0xa140d88829186e 0x1dbc02f8175084e 0x1a3c34b86d11c92))) (q (q (w 0x2ab408a810f04f6 0x1404f844b0606 0x164622d8e568403 0x2ba42af855d02e6) (w 0x1c1447389570362 0xe8c1d685e78dfe 0xc0c55681150402 0x212c2f4889d0896)) (q (w 0xb3444b8873101e 0x93c002809f0d7a 0x1a1473a46bf9342 0x1d4c27586ce8da3) (w 0x18fc1d68a7312ea 0x804181867f0746 0x112c29785330a62 0x1b442f486bf113a))))) (q (q (q (q (w 0x396456b89a1049e 0x203c4258065113e 0x226443a889710e6 0x1404f86bd059a) (w 0x17c142839c8403 0x2ab433f8e490a36 0x1a3c2258303065a 0xb3410082cf062e)) (q (w 0x19444f8e590d7a 0x203c44c889710e6 0x1404f884b10ea 0x14cc298871480cb) (w 0x157c2c8855c8403 0x1fb403287d48b23 0x225443088a31326 0x1afe1d183ac80cb))) (q (q (w 0x1bb615886ed127d 0x73c794855300c9 0x39c00284ef03b6 0x1d5e297855e89df) (w 0xdfc4f7876b1d51 0x19a23b7c4ef0aa6 0xb4c2f486810a36 0x3ce444f84631b26)) (q (w 0x225443087ed013e 0x13bc1bf80e7000a 0x1dbe2a9876f039e 0x2ba42c84a739e2e) (w 0xda415486970e8a 0xe8c1d286bd06a6 0xac1574e57813e 0x254437f85e7120e)))) (q (q (q (w 0x179e04f8e57075e 0xc4472bc6771141 0x2272754c89d0896 0x3ca64508f178cee) (w 0x39647544f358622 0x179c754c2d3113e 0x203c44c889710e6 0x1fb40ed87d510ea)) (q (w 0x80279cc005039e 0x239c34b873b15d2 0x66435e81b106d2 0x3cee04f83a3074a) (w 0x5d401586950401 0x6c41578ae901b6 0x1c14473890712ae 0x3cec1d789510dfe))) (q (q (w 0x1cec5744f3b813e 0x30440d8870f11ce 0x14cc04f83a30332 0x3aa479d41998a62) (w 0x73c3ea87ed1e72 0x21844518a7303b6 0x22644078875112a 0x142778873112e)) (q (w 0x3c42073c76f01ce 0x154c07344ef9b6a 0x1b3608c86cc81cf 0x31e2387c5550fdd) (w 0x1e123b7c2291a6a 0xb2c16987f91a76 0xd745cf4a738d0a 0x1a5c1004ae989c2)))))) (q (q (q (q (q (w 0x34d64e18cf6973f 0x1c8c22a89c915d5 0x384437084bd0d8a 0x136c26f809f055e) (w 0x157422f820095d7 0x1b144ab89c90ac2 0xe9412986f69393 0xebc1d882af0746)) (q (w 0x37a237bc6e10e0a 0x1cec30f83e71386 0x15743a985b30b76 0xeac0cc86c90cc6) (w 0x1dec4e386850746 0xb2c270809f1392 0x66616782cd05a6 0xeae2c285810cb5))) (q (q (w 0xec41118353069d 0x239c36f86ff055e 0x97434749c78d86 0x36a46fb4de98d12) (w 0x2da409f4ea98732 0x169a5b4c96d1d52 0x1a02788c3cd078e 0x112a79cce6916d2)) (q (w 0xe943474f3d861a 0x3d06140839c9e7f 0x5fa7a1cdb51605 0x12cc195417f8302) (w 0x15820c0c16d02ca 0x1ea2200c4550802 0x322a259c85b0d9a 0x2d3477f46cd86ba)))) (q (q (q (w 0x3bfe0c18a150a82 0x9dc2e385cd1189 0xac27a2c2230452 0xb2c1698f4514ce) (w 0x1b0c34c86df1256 0x299e08c8bd10d82 0x627a2c0690d19 0x45c3cb878d1742)) (q (w 0x6c40d9840901b6 0x1be435686c50d4a 0xc7c1b686e10dea 0x284415687250e8a) (w 0xcd404f82a90d7a 0xdfc4f7876a86db 0x3ce2352ceff142a 0x1be628d86f5969a))) (q (q (w 0x305c05e819d0abd 0x1ab44ab87cf0f26 0xab450886e114da 0x3b1409f419d813e) (w 0x14fc73686e708f6 0x1e4c53686f50a5e 0x67416582d11496 0xe6c1ce830304f2)) (q (w 0x1be44f680050d0a 0x1a0418a8e0688f7 0x85c28d818b1cd2 0x19cc20e8df88ed7) (w 0x292c3c985cd14ce 0x284634282cb05a2 0xe7418182790339 0x1dac508819d8736))))) (q (q (q (q (w 0x11ee002809f08f6 0xc0c1688c8b0f25 0xe3437c839b0d7a 0x1404f847b06a6) (w 0x14cc298840088f7 0x39ec60487250e8a 0x1e6c42587d508ca 0x51c23d8873112e)) (q (w 0x195c3528005013e 0x11ee3b586f88803 0xc543e980170be1 0x1a1409f8ebf19e2) (w 0x14bc29e86e70736 0x254416582d30dea 0x27c342811914da 0x9e41cd830313da))) (q (q (w 0x345c42a4533873a 0x17c65c88ebf19e2 0xc2c00680131009 0x27b429985f11cce) (w 0x3b2413b45338736 0xac416582d30446 0x13644e486e10dee 0x200c42387cf1e02)) (q (w 0x85402a8a67109e 0x195c04f8147042e 0x14cc1ce82790736 0x1004352800508f6) (w 0xc0c64585f088f7 0xe3437c809f0736 0x1423d8353070a 0x140d58401066e)))) (q (q (q (w 0xcb409f43378d4a 0x3c946d2844b0803 0x25fc00286810cfe 0x12ce28284b288f7) (w 0x1b3445f8827173d 0x854127844b0606 0x12cc1d183a508f6 0x146c08c89b10d76)) (q (w 0x303c37f86c10e5a 0x6c4473873b0f12 0x11ee002809f02e2 0x11ec3c989971585) (w 0x3aec74b447b82e2 0x14160028e81192e 0x3cec22c8e811419 0x216c2ae85611206))) (q (q (w 0x200c42387cf132e 0x1cec23d8505109e 0x1a140b881b111ce 0xcdc3528005013e) (w 0x1e7c0cc87a888f7 0x1e241688a4b0f1a 0x1cec35d892b0966 0x239c39686df0dfe)) (q (w 0x4645e886c10d86 0x6720ccc005013e 0x140cc879305a2 0x3a044ee8c968333) (w 0x664282899710b6 0x1a94002809f08f6 0x3cec6044199866e 0x1f54032879b05a2)))))))))) (q (q (q (q (q (w 0x225c407884b1146 0x6ac19b819910e6 0x1963528005013e 0x7e437e82d10ded) (w 0x6020ccc7470032 0x49c5a0834f0066 0x6c436281988303 0x3c320ccc171031a)) (q (w 0x4c6a8419d9e82 0xb4452580190b9a 0x1a14127836d0596 0x27bc32b8005028e) (w 0x6720fcc37f13da 0x9e40fc419d93de 0xc440ce8db5073a 0xdfc4f680051d82))) (q (q (w 0x1404f81470332 0x6044f78657066a 0x39c352806506fe 0x148c0c68ef28333) (w 0x4c767419d93de 0x151475f8db5050a 0x27b40d5839d1706 0x674002837f1d82)) (q (w 0x39c1bf81810332 0x620ccc0650d4a 0x1d7423c84e11586 0x62c0c681710302) (w 0x12041a18ea8833b 0x6741bd83710d02 0x14073851b12fe 0x1d143638164833b)))) (q (q (q (w 0x2654607832b00b6 0x1fc796852f0a7a 0x383c4b682850026 0xc1c25a809f073a) (w 0x1e8a0fcc0051d82 0x7e219bc7a70cee 0xdc470741f988f2 0x6640ce81f906f6)) (q (w 0x66603286a501ce 0x157c05e81970361 0x1bdc3a286ad0d8a 0x27c16884651e16) (w 0x17a43344197866a 0x227c2318d9305a6 0x26840cb879b1d9e 0x63476083071e82))) (q (q (w 0xdfc4f7818112aa 0x225c04f81470cae 0x1f5443a880f1132 0xb4c6d2889e8303) (w 0x49c2bc89c709de 0x6340c581b112aa 0x65e44c81710a36 0x3b020cecf3b0bcd)) (q (w 0x65e04f81971e6a 0x1e6c0cb8e591d25 0x67416982d1113e 0x21d43ea81811146) (w 0x21cc44b8899101e 0x39c35280650332 0x17343394065800a 0x65e2a58c708303))))) (w 0x3c8a0ccc13f1e55 0x99c1a7419d840e 0x3f3 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1425454),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(16,1188999232510689289),(18,112163810590874),(20,100957333674372041076719688),(34,3122240455364105195389349438561857214248787978),(35,16040878255),(38,62870636635062723996123271),(44,7822338328240803946633),(50,4543811937160111137384208924155935),(51,465561775549407417096910745158920901509151),(74,122406174417886809864421391),(77,7896026205551489368087),(89,95668115996815),(90,963870386419859607),(99,16712081601),(111,34456821063449881121734662),(115,8265145753303577272473),(122,873791246241448070),(142,5903674262249740066958),(144,7932973744041330139274),(151,118208238706835),(159,1026919683100868776),(161,16376553619),(176,1089950282311655439),(185,123615100178952994481725446),(187,4206235996806088712202),(188,963849491604750417),(189,8191075032089131884683),(191,963856642323038294),(192,1121528812863422633),(203,13758734493),(204,564559297605610791693488291986),(206,7158165463545855164550),(241,564568668182714883271296229521),(244,68917073752787108832157841),(252,828762948092739721),(255,26296165934664916056399886),(256,123314123386407213708361757),(257,873790146729820294),(258,873792345753075846),(259,873796743799586950),(260,124804368777350),(261,15906463915),(262,14905419600110310195234),(263,9150454355355659141272),(264,873793445264703622),(265,873797843311214726),(268,119311374540934),(272,107214464712872),(277,2089335797133173826439968242941962),(278,10847144907794660253702),(279,10847144912192706764806),(290,819750800968704134),(291,1035927981531660455),(292,1035923583082487942),(293,1035927981128999046),(294,1035927981531652230),(299,16309305525),(317,2170465435547780508135207559380998),(318,1693481561117065272),(322,95669055742090),(327,3579082725447916797974),(339,130845172359183),(340,130873009199287856519176206),(386,1378164161628233746),(388,133605830877365),(394,1089971177462849682),(400,1950157048700657686),(405,116560246309013),(411,16241524752),(467,30225396227354094496661532),(469,206716307021912),(477,869295894964723857),(487,11745337483),(488,14794739153262386675778),(495,963870386016215063),(501,12027736550504451858438),(506,126458200129735),(507,117661167575174),(508,8486502191235264069775),(509,126458200121478),(512,1103507265045233832),(516,58492806812863092119915089178528981006),(532,1486246156249423882),(534,13691871370),(536,133606502326426),(549,11946803372),(551,3579082729849721864214),(567,8412728724089973784721),(569,8265136729060818485392),(574,72543851211628798608564368),(575,131956429430928),(578,100616455241875),(579,1522279351851835410),(588,1089988771796639890),(590,14966735022),(591,8523395679932774531207),(593,113652751966364216383176756),(602,1116993324982837402),(604,134702188167317),(632,8412728726839155589314),(633,9187505488733838868674),(634,8412692696941886718105),(643,133057014005867),(666,30226576963107594317611036),(667,9187573055373639614641),(668,8929224051753341321418),(673,1026944424931295426),(676,95669055742095),(685,1585381974309830744),(689,8191183131674529751187),(690,72846562344933165716865168),(691,1949855),(698,1008905284121591904),(700,100616656593031),(701,1022413884181561479),(702,1982691),(703,1884387),(712,1010265461993558870817996603458),(719,1094502817858248858),(733,13282160193960348811304),(734,13282196222757367775272),(745,1080992019110232232),(746,74961998034795331998515350),(747,1117024664621220008),(757,1639370194860736556),(762,131957301805228),(778,616567892931513991278269964482),(786,13208395741161340067878),(790,886468435529128895567408848966),(802,1675403390463148084),(810,1117027414004367540),(820,71332305391330971391221774),(821,131957033476281),(836,14351864145614343323654),(837,1860017436120989718),(838,19948530528354027813552134),(839,14315123789751604543522),(840,282280554021248159845097685010),(841,14942159955973048975366),(842,15089733908562725388294),(843,15089887040847405711394),(844,3449143),(845,1445717610041507888),(846,235851754471504),(847,3547439),(848,4464580488031405129753),(851,3350793),(852,3318029),(853,3481873),(854,3514641),(855,3547409),(857,3449113),(858,3514649),(859,3547417),(860,19949157744674682062364678),(861,188022327369750),(862,2398328957552807895054),(863,1441187618644992029),(866,3514655),(868,14499591230488700059682),(869,14647165183078376472610),(870,36573216069575573701386254),(871,14499591248083033849922),(872,8892393618399355748528),(873,122607291908235),(874,3186983),(876,8191327264457543041159),(877,133603012305046),(879,3481903),(881,34155991687194967395319822),(882,1458333),(884,3055923),(885,170980568432728),(886,299601136580997818180438376462),(889,3547447),(893,106115221545129),(899,3547457),(900,3219829),(901,1728659),(902,1949911),(903,123160268374046),(904,711649014735487006),(905,1035908187906162790),(906,15052993570294320398402),(910,3023183),(912,360328654200455182),(913,3514703),(916,1441187618644893713),(917,1860043276859138070),(918,3449175),(920,3514711),(922,8892357580805304238225),(923,8523395679382683197575),(924,1089951383434608754),(928,4169450602750603173935),(929,1080944184179867760),(932,3383655),(933,133055269994707),(934,3481959),(939,193528878342224),(941,1540287703315832854),(942,1116972981198831736),(944,1103480875222524053),(945,80273610948714),(948,136355885244595),(950,62476170255734852596722090179832643650),(951,31133049948863736691679246),(952,526949196901974034),(954,299616249371394748043229347865),(955,20106601897586841678289148997976522786),(959,7627097171416228316220263823319101),(960,1035923583082487945),(961,74961296747737513472761911),(962,1121528809910419486),(967,564568668109027016408521334934),(968,16616688715104353167133543610252910598),(972,8892402621749313249456),(982,684627416971264024),(990,810742502202212376),(997,4624934144912462795742799815983257),(998,136902151168176),(1001,16242311280),(1006,131951059804241),(1008,71939646596776408078729384),(1024,783706608773414958),(1026,819735405792378934),(1028,864771402066083904),(1029,14765629643),(1030,122060556353741),(1032,7895922621110390145110),(1034,1008886590141939808),(1035,123709958013133),(1036,16712098017),(1038,1950089428668399638),(1040,4169401060402902851606),(1042,133605831123122),(1044,333304857412976654),(1052,1121528264047395029),(1086,16175128798),(1087,16175038669),(1114,1876083),(1131,133605160050886),(1132,8264925050529462878257),(1133,864786793550454801),(1134,8855301942176215605295),(1135,1504264404458881094),(1136,1026942225639678146),(1137,911181903773496907051444265040),(1138,11142049619144025038865),(1139,3383583),(1140,176473696813070),(1141,176473696845846),(1142,132504104575136),(1143,9150621011627119288416),(1144,1445681871819456526),(1145,9150666047626010296409),(1146,238048629948464),(1147,157784281120816),(1148,1458203),(1149,3449209),(1150,36574175471422335386845231),(1151,4464634540573453647920),(1152,9150593986187708997784),(1154,1026944423119028378),(1155,3383599),(1156,3088671),(1157,207260022390798),(1158,4464634536726975152184),(1159,36574175471427284195803161),(1160,4464634536726706651192),(1161,13872496542763753201752),(1162,5718927562596719779854),(1163,3579064711049407283214),(1164,1697887849535651862),(1165,3579060207452397428761),(1166,36573843430029008950460454),(1167,8855148803293056737310),(1168,1026940026280878283),(1169,134156593627341),(1170,999920077246775434),(1171,3547423),(1172,11142297321521979711530),(1173,1360171753082839054),(1174,828762948495417479),(1175,1661854653933207566),(1176,1441214007528063023),(1177,1734183115005848895502),(1178,68916963040788673358667911),(1179,124523824041332732282282032),(1180,1094481374092542086),(1181,8302034728504513446033),(1182,968374535870169230),(1183,11437526296992653131814),(1184,999917328803635350),(1185,166578092195854),(1186,1288059732078305294),(1187,16375980203),(1188,121508920557632),(1189,8412728728487013384346),(1190,8781695141208057634991),(1191,136905506832562),(1192,2398346971950243561486),(1193,106115288629401),(1194,963850593868234838),(1195,3514721),(1196,4169401060404111015983),(1197,176478126571600),(1198,3481935),(1199,2951812344557387202574),(1200,255041945181136770822800809998),(1201,157786428899408),(1202,338960619443289965564328551803479247798301),(1203,120959232483488),(1204,1445681871819423758),(1205,1089970077414260850),(1206,229),(1207,14899970243),(1208,3383607),(1209,36574286156372784414244886),(1210,4464634531777360658488),(1211,170978420654128),(1212,2398324453952576495638),(1213,1544765462205054998),(1214,1292563883072208918),(1215,1876188),(1216,2810143),(1217,3247018808625449877526),(1218,3383639),(1219,3088727),(1220,2547999),(1221,8486326530506415587462),(1222,1292563332980850710),(1223,2810191),(1224,106114617548960),(1225,9150548936445525671993),(1226,125359158264002),(1227,9150593984536427307062),(1228,3579064714900986707990),(1229,9150593972441799458873),(1230,1392779),(1231,31133086873863885886242833),(1232,963869287847886934),(1233,999887088878035091),(1234,136905506881720),(1235,106115221569709),(1236,133606032556210),(1237,16309330098),(1238,1458315),(1239,2892079),(1240,53332153016342),(1241,122056462221454),(1242,8264911540831501680686),(1243,67103315912804819283296390),(1244,999895335215218827),(1245,122060220686486),(1246,132504104665263),(1247,136905506963634),(1248,2398346971951317434382),(1249,3383631),(1250,436897547735875598),(1253,75264524615086170575487160),(1254,136905507012824),(1255,2744607),(1256,1085498365838753937),(1257,1085494517078286505),(1258,2941271),(1259,123708011643033),(1260,123708011634841),(1261,3247018808625449869326),(1263,1044962120432017583),(1264,130857387450534),(1265,2398328957551734079502),(1266,1071953480082661515),(1267,1771099121151404851214),(1268,1117025214175502509),(1269,12282405034),(1270,16711983288),(1271,101167351931027),(1272,1085498366644265136),(1273,3481969),(1274,9150593984535890436142),(1275,1116994424628682904),(1276,1441187618644942865),(1277,1116998273120780461),(1278,4624939099997534921142493311606934),(1279,8412683687543608770754),(1280,417835),(1281,12416622746),(1282,7896039728446677811286),(1283,8892357587952331268290),(1284,2028404384168011861222355525255174),(1285,13872496542762679066649),(1287,1116998267818156087),(1289,1116976274834137143),(1290,16644423837),(1291,122060556353695),(1292,999914577474044043),(1293,13872496542762075086873),(1294,13208332681418425950255),(1295,72846562344933164576014480),(1296,11806461178466844139537),(1297,13872496541113814548536),(1298,1802357),(1299,7084261359569871495198),(1300,1116999922856960055),(1301,8412715212191110332610),(1302,1117027414004408500),(1303,1445686270402904086),(1304,2398346976349900914710),(1305,1445722007349690424),(1306,122060556353683),(1307,1103514963975757970),(1308,106115154444457),(1309,1802349),(1310,1085497268072218825),(1311,136355684122804),(1312,14899765402),(1313,1693488158186602552),(1314,8264825944947636494359),(1315,1013416029702013078),(1316,71939646493174924548374592),(1318,106114617442449),(1319,1116998270905163831),(1320,133605092835482),(1321,3449191),(1322,8412728729038313152706),(1323,299616552525258912430752473110),(1324,999917328870465671),(1325,68916963067816319242567830),(1326,1103501219409182857),(1327,599232802892890485976024080519),(1328,9187505493132019597506),(1329,1116998273120706712),(1330,13872496542762007986201),(1332,9039931532844889342146),(1333,1693488158186733624),(1335,8855306449626147848336),(1336,8597209675625951494338),(1337,75263860230472019126640670),(1338,8539496118570289373311757392994342),(1339,133602945056918),(1340,133602945089690),(1341,8929224051753341321420),(1342,8486466091509342396455),(1343,16241639454),(1344,1585329197751664657),(1345,136905506963639),(1346,1094496769738989718),(1347,1292595222710714416),(1348,1094498969164882074),(1349,123705729687699),(1350,1585320401323089945),(1351,1999073),(1352,136905573990569),(1353,999917328870744214),(1354,2398328961401300058134),(1355,13691871386),(1356,6715398548333900587023),(1357,1040432681274515591),(1358,3247018815222519644182),(1359,133603012305062),(1360,122059885224090),(1361,1288077324264357913),(1362,133605831098551),(1363,8302034753246612430993),(1364,1085497268072161446),(1365,122060556353740),(1366,2066283061724846407694),(1367,596759038729620380977033912376),(1368,1458335),(1369,4169401060405654667334),(1370,106115221397657),(1371,8412728726838417309849),(1372,185597648312729544069826765484599244925335791332941889),(1373,7626978365444732941555844298317849),(1374,16443154602),(1375,157786428866640),(1376,3579064711049407315982),(1377,436897544447148049),(1378,3579060201952221806617),(1379,8191070525190499868814),(1380,1657386792527863856),(1381,193521630584924),(1382,194069171617862),(1383,436897547735875654),(1384,26599578080273431238426646),(1385,184170278207502),(1386,360328654200422414),(1387,8892294512816187121750),(1388,1292563883072307222),(1389,2066283061724846440470),(1390,4464503924087350042638),(1391,3579064711049407315990),(1392,1657386792527921249),(1393,3247018808627060531226),(1394,8523395679932774801543),(1395,8892402627248079167657),(1396,36573585126071831024336951),(1397,136129065463174153731190248294983984734237),(1398,71939646596776410427867330),(1399,8302034751047790174353),(1400,69521425955105635693035714),(1401,999917878962176135),(1402,8966153548904489427118),(1403,136905372475576),(1404,1950088878576943126),(1405,136904768421977),(1406,1121523865061089449),(1407,193528609906780),(1408,1121520017039089872),(1409,8486331036855090659496),(1410,1540287703315832914),(1411,1288077325875011610),(1412,1067476821644869837),(1413,289712427268365160154757873716),(1414,13208413754460270772294),(1415,8781474434036165427342),(1416,122059885215898),(1417,869295345343209638),(1418,71939646596776410226499778),(1419,1121530463808970968),(1420,9187505488733100589209),(1421,136905507045596),(1422,9187573053174482272450),(1423,9187577558973266985127),(1424,5030592245946530158944270576828599),(1425,4464634540575601393744),(1426,1121502421899804825),(1427,184174707966032),(1428,436899746759131150),(1429,436899746356125713),(1430,360326455177199633),(1431,436897547735842830),(1432,122059885199499),(1433,29319698144468883111927833),(1434,11437373169657520209951),(1435,16309387477),(1436,12322934004627232448586),(1437,1949921),(1438,157232243359761),(1439,11806425149669825175577),(1440,101167352135815),(1441,1998941),(1442,1071983718195601447),(1443,1657386792527462417),(1444,508947441903681553),(1445,136904768413877),(1446,16711909557),(1447,13577312603837364265008),(1448,4219246330294658328979492876402824),(1449,16308953242),(1450,14899912858),(1451,3247018815222519644185),(1452,12618009843415447429145),(1453,71938244396500788295458962),(1454,1693474414291255352),(1455,1855604000876593208),(1456,1544855626588028984),(1457,2271889873848535090615370251567138),(1458,15532703509395867631641),(1459,999886538719502471),(1460,1090001414166839464),(1461,133053122248874),(1462,9187505490382368080066),(1463,710650429112027053534472577049),(1464,999887088877944855),(1465,16711909589),(1466,122060555247643),(1467,118209782268051),(1468,4169432579004432842800),(1469,594269556353898501132059508880),(1470,1261619),(1471,1396146674501640214),(1472,999917328870269063),(1474,1121523315305275561),(1475,1085494518957662409),(1476,132504104468625),(1477,1085498367919333552),(1478,74054676273597726984421512),(1479,8892402627796627103889),(1480,819754099772031030),(1481,133605831139541),(1482,133605830860978),(1483,13577312604388260847663),(1484,87971601793166),(1485,62871706699349633019265160),(1486,2434149150677748454006948261855266),(1489,8966135540001121845382),(1490,534854176828931903333271257224),(1491,183632065593358),(1492,131956832190638),(1493,8781690634858845749391),(1494,6715326495144419672203),(1495,133605428453530),(1496,1288059732078313497),(1497,238046348001302),(1498,238054401105946),(1499,133605629853907),(1500,13624361099),(1501,130307027779789),(1502,9187573048775697686722),(1503,990907380433895562),(1504,1392799),(1505,235851754438736),(1506,1998957),(1507,16376537261),(1508,9187573055923261432008),(1509,4169450602750334599185),(1510,1117022464725639347),(1511,123616834470152191827386402),(1512,1288077325875011598),(1513,136902151168160),(1514,1026942225639629000),(1515,8966117537701804040339),(1516,16616688715106468934918845048620662790),(1517,136904768684213),(1518,16309256405),(1519,508966138500882520),(1520,1585333595798167632),(1521,1121523315305160857),(1522,131957301805225),(1523,1117025764602445996),(1524,4169432588351825117201),(1525,1094481372414820486),(1526,9150675058121249792105),(1527,136902151110825),(1528,136903694680245),(1529,75264635327079109094940866),(1530,75264044999740253590274208),(1531,2066283061724846432270),(1532,1089988771796639923),(1533,1121523315305357481),(1534,75264524673631866286899405),(1535,16376012973),(1536,116009685147786),(1537,8191322730068435910791),(1538,11745312907),(1539,1116992773347090489),(1541,227054520418318),(1542,873792346357121158),(1544,122105197422654854925770786),(1545,122059885199519),(1546,869287647553724561),(1548,1392797),(1549,133605831155925),(1550,8781442908838572466311),(1551,1085463728873414798),(1552,122060556288147),(1553,8892402596457726746766),(1554,122059884806282),(1555,999883789806231690),(1556,16308936874),(1557,106115020095641),(1558,106114483224721),(1559,16308715667),(1560,990879889489035411),(1561,8966135533403448066102),(1562,136905506963637),(1563,1392787),(1564,1441187618577784849),(1565,8412715212190976065690),(1566,1103514961828012178),(1567,1657454962584191024),(1568,4827785482278861670450123736801302),(1569,999905780642865306),(1570,1950085030084952078),(1571,873796744135131270),(1572,133605831139506),(1573,133605831139509),(1574,16616688737389691836617105506075492358),(1575,71939609536631984769859759),(1576,71938244391981243870298246),(1577,71939609680754869359984774),(1578,69823878766432928203858114),(1579,767614103938161574013628104726),(1580,15839174835),(1581,132504104665261),(1582,1049460773398061206),(1583,1445686270402904102),(1584,1071983720074961031),(1585,122060556312730),(1586,131957301805227),(1587,73148203404935173378293899),(1588,963870386017198219),(1589,7158165463547197513866),(1590,8486511180284925698087),(1591,73450656256797614804582554),(1592,14765629613),(1593,9187564047075276095689),(1594,508945242880426001),(1595,86871082655759),(1596,1504258906229702670),(1597,1657386792259026961),(1598,1008885488952279121),(1599,508960090112999438),(1600,3800425643782212624398),(1601,12617969311018801094687),(1602,569507429804273955088338509838),(1603,19647110851798349423779854),(1604,1121530463204548777),(1605,3209985700644520189966),(1606,134156727894231),(1607,1504264404458881038),(1608,864777994169081871),(1609,8929021365024385925136),(1610,31131869213123432016953358),(1612,893021),(1613,8412584591307564245127),(1614,564559297937638673671957897362),(1615,11946770591),(1616,71939498793112749145948328),(1617,8781523974182225133723),(1618,1071963375754666154),(1619,1071963375754666157),(1620,1035914781552861214),(1621,810742502202261534),(1622,864790096045736000),(1623,824256600088977543),(1624,7084337941660231131200),(1625,999886538719518862),(1626,14899822739),(1627,71939609680763665520074886),(1628,1035945574924869696),(1629,1071958427885191337),(1630,1071983720075149383),(1631,1089971177462775954),(1632,999897533902905482),(1633,134156459008138),(1634,131405935108234),(1635,136353603281051),(1636,8191178618729053544595),(1637,4503175306851764172512270151188614),(1638,11745468570),(1639,12416622762),(1640,833262149740863630),(1641,1013397337601654926),(1642,193521630584920),(1643,36574175471427282584936465),(1644,596759038582136557562832109744),(1645,227054520451086),(1646,8191142586083341156487),(1647,118209245438111),(1648,968374537145409671),(1649,9150620988537844391975),(1650,7932924197847889485967),(1651,1089972826864304274),(1652,14765367467),(1653,10335936651),(1654,122056529404043),(1655,16175194339),(1656,16712098028),(1657,16376529068),(1658,131953811955884),(1659,12322888965331752443921),(1660,131954348826784),(1661,36574175493945280184918033),(1662,549710667370013839713662861458),(1663,8523413698176957669511),(1664,8781442908838773792903),(1665,6494042137350181625991),(1666,788223404620783751),(1667,75264561576136556460531886),(1668,1071953480082710663),(1669,1004399485672153223),(1670,589326863472449989976341733542),(1671,129757674537154),(1672,134703195021493),(1673,13577348635934797389872),(1674,176474770628634),(1676,864770297587687439),(1677,1121528814205984944),(1678,1013430876531949762),(1679,16712040629),(1680,101716973699244),(1681,4888635187575354732396552516026544),(1682,133051511037982),(1683,596756016009306079611686912194),(1684,1094500068206264470),(1685,134155721048258),(1686,589324142725232520416308838486),(1687,238056146214968),(1688,122060556353693),(1689,9187550532427431927977),(1690,15237474528977861599249),(1691,616566079173800141666003640499),(1692,1117024664621260968),(1693,8892402597007952429086),(1694,70124486651089690659840030),(1695,4219238909606520932819894937985166),(1696,1121502422369714342),(1697,9150404799260976144438),(1698,74959009283906837427200087),(1699,1121523865061171383),(1700,1117015867252736089),(1701,67102135172563114608607318),(1702,5829855740962542395422),(1703,1612345848116207654),(1705,70428415494743934782554306),(1706,1008889886528970839),(1707,8929233021562488823895),(1708,106115221545133),(1709,1071953480082833547),(1710,8892199937224012447774),(1711,1071984816164249742),(1712,79171951534161),(1713,12147966099),(1714,8560298174177856389209),(1715,873794545313308806),(1716,15503966383),(1717,1080963972637270070),(1718,65288783476248604570755208),(1719,157233317142550),(1720,157233317142554),(1721,3579082729847037091866),(1722,616555801939071663091001532552),(1723,7896075754493575372886),(1724,3579060207452397232153),(1725,1990869),(1726,9150454355355390812312),(1727,106115154485424),(1728,589328374592826512667405811880),(1729,1071953480082636839),(1730,101167351849095),(1731,68915413320611904489668742),(1732,74962256325246109491724454),(1733,7121168378860896133150),(1734,39549157744366023161490262293113553030),(1735,71939498851661743459262606),(1736,1116991675178483832),(1738,9039904513996642492566),(1739,123709823729818),(1740,1067447680156934282),(1741,11946614931),(1742,100617462104238),(1743,1933537),(1744,132504104657065),(1745,968375087236792473),(1746,16175038637),(1747,1117025764669554861),(1748,15906259117),(1749,1040455772025438313),(1750,71939498851661743459262635),(1751,584369360253532965990552436874),(1752,6826119562773111586958),(1753,124806650757288),(1754,1026921332368310440),(1755,564559297457987292910505246854),(1756,1089950282312196177),(1757,7121271975400785174695),(1758,136902151102633),(1759,13872496542763753201720),(1760,1094496769738989703),(1761,122060556288157),(1762,8412539555860845002920),(1763,1932092074401251350),(1764,8412584592956965920913),(1765,16308953258),(1766,133603012305031),(1767,16644980856),(1768,16107643061),(1769,8560311685525890449543),(1770,36574286196927723263688721),(1771,235852828254296),(1772,136903225057464),(1773,616562149648323484972597002374),(1774,8781474434036232470663),(1775,1117025764602446001),(1776,5829819707764255350814),(1777,8523422683936205406358),(1778,338959124974589821798725514139534621819014),(1779,95669055742099),(1780,16616688727486171559200521059907477510),(1781,1076490618572988554),(1782,122608969900166),(1783,133605092581515),(1784,98967590600810),(1785,824254950418882710),(1786,11745468563),(1787,1026919682631098536),(1789,136905507012792),(1790,12987597822153831710808),(1791,133606300901577),(1792,3800466176178858967065),(1793,133605092892873),(1794,1504242962169978911),(1796,11437373169657520111647),(1797,106114684543121),(1798,1441187618913443865),(1799,1116993324982796442),(1800,216198623187427350),(1801,2398328957001978265617),(1802,1008928918520389655),(1803,1999005),(1804,1085492869488722093),(1805,8781483445633936646317),(1806,133602945114251),(1807,134156727763127),(1808,34154552728568326877552662),(1809,8191327264458147258515),(1810,1076485117055426698),(1811,8781442908838773768327),(1812,1288055334031802385),(1813,7895918079570966880271),(1814,112736502093620529255030818),(1815,7896017208799139078230),(1816,411078048925814595148352666896638757109794),(1817,10847144907794660253719),(1818,614090803816416128956676489358),(1819,963857187447627791),(1820,8486466101956783431719),(1821,133602945056791),(1822,8191142586633432547473),(1823,64683988367413728976650326),(1824,1121530463808970936),(1825,8892294512816187367510),(1826,1657386792259166225),(1827,64684652625860011387723862),(1828,117570471175457090184601610),(1829,1071953480082833423),(1830,16175055023),(1831,1071953480082866215),(1832,1085473625216540847),(1833,13578388967447981588528),(1834,1445717609303113776),(1835,133055269134422),(1836,8892357586851611386001),(1837,227051231723537),(1838,8412728729586525012121),(1839,75264524669132665242984642),(1840,10884029392041627942946),(1841,75264524669132663162216601),(1842,123709823795354),(1843,1121521664561422489),(1844,16712098012),(1845,1121526614914212056),(1847,14765465781),(1848,4464621029226963206169),(1849,13873054991866326212664),(1850,8892402629996992544944),(1851,238046348001297),(1852,3579082725447916797969),(1854,11437526291494759424041),(1855,136902151151776),(1857,87421510402190),(1858,1801504180029521972),(1859,7896075755043464855568),(1860,1360184397399375886),(1861,68917073752784910211891360),(1862,1089998668676251814),(1863,1292559484488859662),(1864,15839207605),(1866,1504246260973297681),(1868,7969822186296535220247),(1869,963849490866233359),(1870,8892402627246401388689),(1871,1067415241073893464),(1872,9039999088486419595350),(1873,1121523314298642585),(1874,8929287102148124500114),(1875,8301998692010912563216),(1876,1067478468093427880),(1877,1589855334078734350),(1878,71939314343690258917744775),(1879,106115221528730),(1880,1071984270166507591),(1881,1026921331898515610),(1882,8412539555310954938518),(1883,55012581810496695578968118),(1884,2398328957552807895062),(1886,55617340012329318954033166),(1887,15906218138),(1889,16242229350),(1891,1771099121151404851217),(1893,3209985700644520189978),(1894,62871559003796005113151628),(1896,13208332681419566800943),(1897,65288783422201560281809041),(1898,960671696029278924051612762146),(1899,19948530541865377055522831),(1900,9150404794861318774800),(1901,122607760752670),(1902,1585333595798208599),(1903,106394622792065170369339409),(1904,16242180192),(1905,9187550532425552830630),(1906,15839518898),(1907,14967087282),(1908,3210026235790281293849),(1909,75264635291046463315312792),(1910,1071952930192629902),(1911,68916594038347704447410317),(1912,819741997224288271),(1914,450657932477955240280648253454),(1915,6715326495140123959319),(1916,1288077325338140697),(1917,8781474434036165386382),(1918,136903694655641),(1921,75263602025642968384438417),(1922,16617053857906804222867422093791944710),(1923,1000285777286429105597358293021),(1924,8892357563211104788625),(1926,133050705985670),(1927,35365286378642323902906374),(1928,130857454854339),(1929,129755392696501),(1930,131953677721712),(1931,14362239062),(1932,14967087274),(1933,134156325216429),(1934,1544782504635129870),(1935,3247018815224130297870),(1936,990902980709662867),(1939,16241918016),(1940,16242098262),(1943,123157584699488),(1944,864791743568068672),(1945,1080969470195408960),(1946,117660026560598),(1947,75264524669130463199305824),(1950,133602810904748),(1951,960671696029296936800586317853),(1952,11611095179),(1953,69521647171901737529606312),(1954,19948862596769502709563398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576214,get4 s2576214 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576214 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19fa1b6ca330761 0x280415844018802 0x1b0c34c86df0672 0xf0441444798d82) (w 0x1a144e8447b877e 0x1962a980648903 0xe644d68b410409 0xc1c1b88b028967)) (q (w 0xdec75e44ef842e 0x9e47348cbe8a0b 0x24ac156851b0316 0x22b479b86d08a67) (w 0x399c29982cb05a6 0xa12299c879114e 0x22b44d683991cb2 0x1b34498879d0606))) (q (q (w 0x14cc458899b1442 0x1b7c43c88a7000a 0x2f4447386ff0d86 0x1404f8065109a) (w 0x27bc79784b28a67 0x39643ce454590f2 0x15d416982d1115a 0xd4c1bd83710d7a)) (q (w 0x21e445385330a8a 0x2254002809f00ca 0x9942d4406580ca 0x192299c68504e6) (w 0x48c4aa40658aa6 0x152e3428baa8a8b 0x39a4340831512c9 0x60c28d818b0f92)))) (q (q (q (w 0x398c00882848bcf 0x191c6788f1b19e6 0xe722f8c96d1cce 0x25b473385f10bce) (w 0xd741b645e78fd6 0x34921b6c7fd09c2 0x1fb41b687f70bce 0x179e22480ca86db)) (q (w 0x114a1b6c36d1db5 0x15541b645f18bca 0x1ce21b6c065000a 0x226a352c00d002e) (w 0x316451f46bd89c2 0x1b3612182108d8f 0x3b92373c3111a49 0xc4424e46f59b52))) (q (q (w 0x82224ec7f71a4a 0x127237bc57f0486 0x154c1b680650aaa 0x120455c87fc86db) (w 0xb2c3428a731a76 0x1e2c16987f90fe6 0x60224ec7ed05a2 0x12741b64181871a)) (q (w 0x353a24ec065000a 0x138433146f98452 0x155424e46fd86ba 0x1fdc373844a893b) (w 0xb2c34287f91a76 0x1424e855505a6 0xdb62a9836d00ca 0x1e2c63b84650edd))))) (q (q (q (q (w 0x1b9e47081a4893b 0x34c068806f1b31 0xd4c4ac47478c3a 0x1e262a086808ed7) (w 0x4400580150e85 0x99e13387808f1b 0x1c3a3c0cb8b07c1 0x37ea032c36d00ca)) (q (w 0x7e40b6436d8b9a 0x120c6e386f083f3 0x191c1818637067e 0x3c74261470f937e) (w 0x32e4387887109c2 0x154c4308c910232 0x21ac2bf867710de 0x20b443482290fce))) (q (q (w 0x6d40b884308e1f 0x10c62a98860836b 0x21142aa870f10c5 0xbdc3ca470f80ca) (w 0x1a1422c84650c3a 0x148c28c8bae8f3f 0x24ae32386371207 0x2596032867710de)) (q (w 0x390470c838d1959 0x271e433885f1cce 0x4640da8f1b19e5 0x15f4323855310c2) (w 0xac45a28ae0836b 0x11542f285db07c6 0x27cc36f895d191e 0x21b423181b50d86)))) (q (q (q (w 0x25942be8647138e 0x1f9c42288630d0a 0x1554648886b0e1e 0x3420dac065105a) (w 0x318401982231d12 0x1e543428c530b62 0x15841f1845908ca 0x1cb436f873b0986)) (q (w 0x2f4436086c311ce 0x1f9c08c882d1922 0x154c43084e1108a 0x39f24b2c86310e2) (w 0x1d4c24385bb01c6 0xf44367876d0e4e 0x1574231845b0a62 0x1cb439d84c10ac2))) (q (q (w 0x1b0447388fb0d32 0x28543e889b117a2 0x13844b2857d0c46 0x21c42a988610232) (w 0x217443280e7036a 0x163c3f3884510c6 0x20b42aa8c910e1e 0x14bc29540e380ca)) (q (w 0xc0c19f40e78846 0x88c65e41b58732 0x20b42aa8c90890f 0x19dc541886e8a63) (w 0x1942bf886b01c6 0x12d42828cac8e1f 0x13bc1888aa50a46 0x21bc29885550fce)))))) (q (q (q (q (q (w 0x1c3c071857f0cee 0x13be032882d10d6 0x3cc2282c0651e4d 0x141436d8a9b023e) (w 0x13be03284ef01c6 0x32b479383110de9 0x38c277837b06e2 0x17bc3cf406580ca)) (q (w 0x37da071c46310da 0x31e43fa44ef852e 0xc5407786688a0b 0x33cc22586511a0e) (w 0xa5c5b54531800a 0x31dc3ee85310436 0xed41db82cb03ce 0x1403280c70aaa))) (q (q (w 0x1fb424e87f48a63 0x3aac2ae449d9db6 0x4fa334c52f0a36 0x1b6e4b68be705f6) (w 0x19fc14f844b065a 0x373c27086690d02 0xb2c0f38c771e52 0x154c2aa83b5076e)) (q (w 0x3b8400280650a62 0xe045b48a3e8a63 0x194298838b070e 0x232c06388ce8a63) (w 0x9bc13185a88cd3 0x1c3e10d8cf28deb 0x1e8c44e80930edd 0xa5c78c47279186)))) (q (q (q (w 0xedc1dc895312ce 0xbd409f844a8edb 0xbd479e876f85f6 0x17bc2b28da48f3f) (w 0x1a143cf83b512a6 0x1c9c42a456592da 0x25962f882ac8e4f 0x1d1439d869f1386)) (q (w 0x338c11486bc9363 0x265c0b581051c22 0x12744d8856109b2 0x9b42a9872718ee) (w 0x112c67983010972 0x1f7400281d103ba 0x15941da85370596 0x194298876d03ce))) (q (q (w 0xa7c28d868084db 0x9b4393ceaf0d7b 0x1bd2136c065076a 0x112c67983010c62) (w 0xed413687270d0a 0x14c43b681e70aca 0x148c75f426d80ca 0x3b9237ac67d0c6e)) (q (w 0x38e24e3c96d1d52 0x1974488845509c2 0x270c47d82b119c6 0x1cec39e82790d3e) (w 0x146c2af839d0e8a 0x1fb24e4c5530a5e 0x249c4e181b10a0a 0x1fe2282c7450e76))))) (q (q (q (q (w 0x29f423c49d19bc2 0x127223cc1b11916 0x15844cb847913a2 0x1a0475f81710a0a) (w 0x18fc4e383031392 0x31dc2bf85530dea 0x3c6c33e44798fba 0x157c4d782b0893b)) (q (w 0x1a04151852f04f2 0xabc0d889d08a0b 0x234a37ac69f124e 0x1d9c3be86030cba) (w 0x17a475f81710dea 0xf5c00380890a0a 0x16cc2eb8223048a 0x18fc31887e11b12))) (q (q (w 0x254c23c89c7093a 0xe2c1c383810766 0x15943ee826d06a6 0x7740f381d118ee) (w 0x14c400286850eda 0x79c1dc408980ca 0x25b43cf8565048b 0x11e64d8856084db)) (q (w 0x2592282c76d00c9 0x6cc36186df12ba 0x22b463e88d91c2a 0x2134455853104da) (w 0x74463b80890fde 0x14032850503ce 0x88400a81988113 0x4ac5d28da2802b)))) (q (q (q (w 0x9b61bb83b48333 0x141610b821b0601 0xd3a298c7570d01 0xc1c225456584c6) (w 0xed44b682f50ede 0x19404483770baf 0x6347a08de48deb 0x7444b68127188e)) (q (w 0xddc4f784b3076e 0x2bac5e186e08edb 0x1db41a78223055e 0xc446ef8553113a) (w 0x221c3fb87d70966 0x27bc44288b31036 0x1f741da82cb156a 0xedc0f381d118ee))) (q (q (w 0xc446ef476f86ee 0xed44f784b30eda 0x19dc352476d86ee 0xf341e58013154a) (w 0x1fe2352c76f0eda 0x1a040d8852f1596 0xa7c362895702e2 0xabc6da86e11d5e)) (q (w 0xd341a7822304c6 0x7442828c770d4a 0x25b41db82cb03ce 0x2241bb8005076a) (w 0x15d2352c6f500ca 0x9b417a82fb1b8a 0x192136c8a700ca 0x30ac2ba46f5876a))))))) (q (q (q (q (q (q (w 0x1dbe0f38c1505e6 0xd3c13187270ae9 0x1bd43b785050eda 0xddc352887904da) (w 0x80a032c0650112 0xd341a58b41023e 0x47e34e86e08113 0x88c4008e110e21)) (q (w 0xd2c5a089ad020a 0x1934679426d869a 0xd3a352c21b0d3b 0x3bac33f46f582ae) (w 0x10023b6c6510e4f 0x7c2200c96d1b4a 0x1dbe1db83b505fe 0x1e323cfc96d0029))) (q (q (w 0x118c55f478d9172 0x229e46587e19df2 0x37241a68d9b04d9 0x1e7c10f83b50596) (w 0xed40f882f305f2 0x15641528065076e 0x1e7e1f388c484db 0x2f7c3e385b50f7d)) (q (w 0x17a43e98d890fc2 0xc4434084010afa 0x383c4e3851b0682 0xa940328d490d0a) (w 0xdbc1bc83750ab2 0x3cd44e3440184da 0x9b41b783750802 0xc4453f426d8aa6)))) (q (q (q (w 0x10061ba836f138e 0x27cc30485e91e25 0x1eac27685610e7e 0x23663f5855900ca) (w 0x23643fe85530ed9 0x362c17982f91956 0xed43fc81f10596 0x1564032876f076e)) (q (w 0x9b6152826d0802 0x30b2200c2a51429 0xbd450f476d83c2 0x1a140cb876d0bde) (w 0x9b41bc8400832f 0x23660d086808803 0x25b400a829f1d5e 0x14c24b2c3b5076e))) (q (q (w 0x15640cb829f0fba 0xa942eb8300832f 0xedc0f08745032e 0x30fc4794197876a) (w 0x136429786730d02 0x9bc3ee85610abe 0x1d143b3819705f6 0x7841658c770552)) (q (w 0x19420083b7076a 0x65e1368559054a 0x13b4154c5b517d1 0x19cc2d787fd0fea) (w 0xd3c34284c9099a 0x150451d8bca899b 0x98c13784cd1aca 0x1eac6ae87f912ca))))) (q (q (q (q (w 0xed4165855900ca 0x13361db81e10f16 0x10cc04086a90419 0x114c036828b04aa) (w 0xabc15680bf017a 0x1cec34f86af1386 0x1ff427685610e8a 0x133418b8505018e)) (q (w 0xb2c63b878b08ca 0x10041db83b503c2 0x1943d5826d031e 0x1fc43ef8559054a) (w 0x3be4218406d832e 0x1d140cbc9270103 0x14bc7348f2683c3 0xe5407181e10abe))) (q (q (w 0xa9403287b3195a 0x118c52442558ab2 0x1582136c68508b2 0x21c4276826d03c2) (w 0x1ecc1be826b04e6 0xa2e2ac82a500ca 0xa2c12a832f1c2d 0x3c9a12ac06d0fce)) (q (w 0x13b433f88710c8e 0x7842af85610a5e 0x1f9c071c7b301c6 0x1564152806500da) (w 0x14bc688867e83c3 0x21c2145c85f0aba 0xa2c26c84ed17e2 0x1ecc04088e70e76)))) (q (q (q (w 0xa94032806d0fce 0x14d212ac2550ab2 0x12042e783e10936 0x21b43ca82fd04da) (w 0x116c231846508be 0x217443385610aba 0x10c2200c85f10ca 0x1d14200843189c6)) (q (w 0x78412a8cad032e 0x1b43f387b3031e 0x65e2ac82a500ca 0x38a0f0c4310ac1) (w 0x38e2ac82a500ca 0x204473873b0515 0x156415280650f66 0x2fc212ac06d0fce))) (q (q (w 0x13b4438828b86e6 0x1b43d9825509b2 0x9562ac82a500ca 0xbf413682750e8d) (w 0x118c232886d0f2a 0x32b40f0868508b2 0x204473873b04aa 0x1ecc0cb81f301c6)) (q (w 0xa94032806d0fce 0x37dc1cc406d8ab2 0x38e4b68db50103 0xedc1da81bd0ac9) (w 0x1554036419786ea 0x15642a98d4880db 0x1e6c71487ec837b 0x956082882083c3)))))) (q (q (q (q (q (w 0x9b617982f50fb9 0x100663b87dd122d 0x2342218c13f137d 0x39a2219c4e30fc2) (w 0x7c2240c6471dd6 0xbcc24dc29f0f12 0x369a266c3b7076a 0xdc53b45318436)) (q (w 0x159604f8c808a6b 0x1574712852f19d1 0x239c241873b154a 0x5c403d8aa316ae) (w 0xc443438dcb0736 0xdbc3b745d789c6 0xe641cd8df70306 0x25b406385311b6a))) (q (q (w 0x10cc33b88a68d53 0x1b42eb86a909c6 0x10ce2ac81470752 0x36d41cc8d9d1bed) (w 0x25b406385310baf 0xe6c5aa8bf88d53 0x1d1e0c185411a62 0xed417c82fb0801)) (q (w 0x138c085843306ea 0x1dbe0b8828e8867 0x145a3c4c5cd04ed 0x4e410447e187ba) (w 0x11943d348a78262 0x27c231891691e7 0x36724b2c89f122f 0x37243e649af860e)))) (q (q (q (w 0x27766e483b49393 0x27741a589a71b0d 0x19ae33585ac93bb 0xa046a583f3093e) (w 0xe6c1ce830f0682 0x27b44e48d40893f 0xa942fe49c986f2 0xea40368687141b)) (q (w 0x1cec2328cda9423 0x28ce5d38528943f 0xbd431089411a1d 0x18fc5e34a3b8bde) (w 0x4fc005898a9493 0x33bc1848a3b1317 0x17dc06385d51376 0x147c34043098d0e))) (q (q (w 0x1ec14285ef0bab 0xc4455283990736 0x1b4152868719de 0x2c6db4a3b8752) (w 0x1aa2525c0110442 0xa9451d86a99b42 0x168c5c985169477 0x299e26984d7081e)) (q (w 0x145a536cbff19e5 0x29ce26984d7081e 0x2aaa53ec647163d 0x19542f98a83895a) (w 0x195254dc67f0d02 0x35ca55cca2d1b2a 0x1a1c6f586810a5e 0x1ec0b883a900da))))) (q (q (q (q (w 0x2bae6e583110736 0x35245eb8ae50eb9 0x2bac67884d909da 0x156415285fd1bd6) (w 0xea40368687028e 0x372c188839b00f6 0x13346f14aeb9476 0x15644b28105099b)) (q (w 0xbe44ee496592da 0x41409c81310802 0x259426682a5135e 0x25b42ac83790f9a) (w 0x133652d867e8803 0x331c79489659572 0xa6c1cc839d0686 0x2f9c51f83b50be6))) (q (q (w 0x26bc4b684011bbe 0x100615283a900da 0x36d24eec8d90739 0x16846a089c90936) (w 0x1f345e98bfb1a8e 0x331c269449b92da 0xa6c1cc839d0686 0x2f9c51f8d49076a)) (q (w 0x100426c849b1bbe 0x15641528687135e 0x100650883a900da 0xd341a782631b69) (w 0x262a24dc96d076a 0x51c20045a186ea 0x10065758a3b0866 0x3032219c4630ff1)))) (q (q (q (w 0xe6c1cc834d01d2 0x29fc3f583111b9a 0x24424e4c4011317 0x38746e58cc30c7e) (w 0x1fe423186870ffa 0x28463fb8d2510fa 0x2a941cd829b0ba9 0x34942eac3111b96)) (q (w 0x13b43fb8a110afe 0xde41ba87fd1956 0x10044e4835306de 0x862200c3a900da) (w 0xc0210cc03f0996 0x4146b749c9853e 0x11ac16a860a9423 0x31dc1564a3b8b6a))) (q (q (w 0x29f437a8b2495d7 0x1bd61bb89a50a6e 0x18dc1e589951cd1 0x191c37a85c50b3a) (w 0x2bdc34383771bf6 0x9bc2d446f586ee 0x250c15642398472 0x29f669a873a9287)) (q (w 0x16945ca89a71bed 0xc4454f8dcb15ea 0x2bd61da896d0d0e 0xc044e4829713b9) (w 0x7c41da8af50d52 0x19dc3e046a9876e 0x2a7c20089dd8f8a 0x156415286a904c6)))))))) (q (q (q (q (q (q (q (w 0x1aa61da83a900da 0x1a041ce852f1229 0x27243ee8c77052e 0x1b4152887d0602) (w 0x3d0a48ac3b50752 0x2ea457ac96d18b6 0xea403682a5122a 0x55c6a38dde922b)) (q (w 0x85410b83b70936 0x1aa41318a9f04de 0x1aa61da891505f6 0x9e40b8809f1285) (w 0x372448ac3990736 0x25b41da82cb0d52 0x2bde33b87c48d53 0x1694297825514ed))) (q (q (w 0xa6c2bf87c30d02 0x1a1c6e585d519de 0xdd43de87c115ee 0x1b4354836f06ee) (w 0x262a12ac4010752 0x95420087ab06ee 0x10066aa889c84ab 0x92600482491991)) (q (w 0x3662354c0930f51 0xcc43b042a18542 0x1d862a98dc08663 0x167a3dec2a511b9) (w 0x153470a45898b12 0x23762fb8ae68b3f 0x25324c5c3351ded 0x17dc74e494d8bf6)))) (q (q (q (w 0x4760e5811c95cf 0x3ab257bc685161d 0x31c2984b0f8d0a 0x5ee0e6817a963f) (w 0x313a0e6c0eb1b35 0x1a146864b258bf6 0x12d610d84b4968b 0x2e725b4c40d1a7d)) (q (w 0x12a423e4b838b02 0x78e0ed81e288fb 0x24ea5cec54d1cb9 0xdbc6dd493b8aa2) (w 0x2e862328452973f 0x8125d2c46518f1 0x24925d3c133025a 0x309424c84ab07ba))) (q (q (w 0x152424f85fc8957 0x4dc25d839d0d0e 0xc1c36d449f927a 0x24961ce839b052e) (w 0xa7c14286db0731 0x24925d5c9af147e 0x24961da82550312 0x144c1e98a1918d5)) (q (w 0x19bc3398a370c9e 0x37dc187826304de 0x25b41ce839b1d5e 0x14140c483b503a2) (w 0xa941da8925018e 0x7541d4806d0ab2 0xa6c6fb492584aa 0xde451f8bc11433))))) (q (q (q (q (w 0x954492837506de 0x4fc040492592da 0xee45e98baa8103 0x1b4152892519da) (w 0x377a492c2550752 0x14146bf4bab8a0a 0x2f5e1888ab09787 0xa12492c255124a)) (q (w 0xdbc1db4be9852e 0x2fe628f8a5a97e3 0x19fc1da8447093e 0x2ae45d58a3f0afa) (w 0x127e4b68bc3026e 0x6144db82430bf9 0x29dc6e5839b00f6 0x4dc343849f0622))) (q (q (w 0x1b412a892503aa 0x126a24fc2a50752 0x14c22d0c96d0b42 0x21f42d082150612) (w 0x127c184c96d135e 0x1b44928255026e 0x3aba24fc2a50752 0xde409b849b0312)) (q (w 0x127e12a8925093e 0xee414f8ce516f5 0x2fc451f812f076e 0x26da097c137038e) (w 0x71c03a85631b0a 0x2e022b1c1370386 0x1d44db85a18922 0x26de09b81c3038e)))) (q (q (q (w 0x26dc24a8a670491 0xdd409b812f0d0e 0x4dc184856306ee 0x249424f856306f2) (w 0xa942ac806d04aa 0x764770406d8752 0x1c7463c412f80da 0x2f5c09742498c16)) (q (w 0x3112184ca7f025f 0x29944e8877d18ee 0x269c2ea835319de 0x1ec66182850c7e) (w 0xc446e5839b04f2 0x7b43fe87ed054a 0x1b43f781eb0f56 0x4be09783090d0e))) (q (q (w 0x28e2184c06d1dc1 0xe6c50c829b0db6 0x127e51f896d073a 0x28b451b8b091555) (w 0x28fc29d818b151e 0xa942b1c9af093e 0x1d1c0f846db8612 0x26de04f89da924b)) (q (w 0x1eec32f89091545 0x269c1a983771a92 0x330c0b882850c7e 0xc446e5839b00f6) (w 0x4bc15288951162 0x4be03686db0d0e 0x1ec142829b1b3d 0x24261888dcb0736)))))) (q (q (q (q (q (w 0x4be36d812f054a 0x27b418486f50901 0x4f2184c12f06f2 0xa14187849b000e) (w 0x12061ce839b1d5e 0x14ec53d8a371019 0x29fc4a18279186e 0x29b40b88c770c9e)) (q (w 0xa941da84810596 0x7644ec81ed06f2 0x120609780c70612 0x18da37ac95d18f1) (w 0x15a473449d98796 0x4bc1bc8481134a 0x377c1dc412f8612 0x2f4c36d430997e2))) (q (q (w 0x119c63c4481825e 0x1aee35d88728db7 0x28e644e84e70f81 0x299e0978375076d) (w 0x372c1dc829701c5 0x14ec4b34b7b97e2 0x4bc5338b7a9703 0x14ec2b8412f8902)) (q (w 0x84405381f08903 0x36c41ce818d0306 0x84613f8df51782 0x299e44d84e70f7d) (w 0x1cae489872b0ee5 0x8fc2fd89e11649 0x2c96097800493c3 0x1e82523c189148d)))) (q (q (q (w 0x2c825d5c8c505aa 0x14921eac3c707aa 0x5c46cb4b218922 0xd0c66389649787) (w 0xed42f98a190732 0x2f9c51f8ddf042a 0x25964b689af093e 0x14c4071836f15e9)) (q (w 0x17541424af59b42 0x372c2bf839b00f6 0x2bd65d48af50622 0x2f5e6ef82b713d5) (w 0x127c50c81b91b61 0xed46bf8375147e 0x6dc1a44bfb92da 0x377c6da839b173e))) (q (q (w 0x2fec1d982e105ce 0xbb44924bfb92da 0x6427082a8924b 0x26d43a187130eba) (w 0xa94492812712aa 0xa0c17682cb17f6 0x2e7c1a480e913d6 0x36d46ef839b0766)) (q (w 0x25b457a82e705c2 0x14ec4068a7a8553 0xd240748a370552 0x36d41cd8b9f0ca6) (w 0xb841738ddf14da 0xaa657a896d0766 0x20541d9c5b517bd 0x194e3a187130eba))))) (q (q (q (q (w 0x3524329800d0421 0x2a6a108c0751bea 0x28646d882110a76 0x28fc071849f0bd2) (w 0xed46bf837706ea 0x84657a896d0552 0x36c41a18cc707f1 0x28fc24f8a190732)) (q (w 0x2f5c1da8d7f06ea 0xc22154c96d0d0e 0x84657a82a90422 0xbbc2fc89e91b01) (w 0x2c4c07142a99b42 0x15fc5ca82bd04fe 0x84434383111b96 0x38e4b68af50552))) (q (q (w 0x234c44f84e11159 0xf8c2128ace8423 0x19042d686970e2a 0x16cc2dc85b70c86) (w 0x118c5ef89110682 0x20d442083530732 0x20bc41f883d13ea 0xa6c42188370ffe)) (q (w 0x4bc2f483b5050e 0x259451f8ddf17ce 0x4be07189af0afa 0x168c453862f09ad) (w 0xa146618b250baa 0xc446e5839b00f6 0x4be0718687025e 0xedc6ef837516f5)))) (q (q (q (w 0x158a154cbf10772 0x4be097890912ca 0x4ba15ec53b0a49 0x38c43e80e31ad2) (w 0x4be141819c81c7 0x4f400b80e91acd 0xd2c15983988613 0xfe613f8df686ef)) (q (w 0xf561e983cb07a9 0x23f21bbcdb506ed 0x375c382449f86d6 0x16e60e789a28ac7) (w 0x3b4a095c12b1a95 0xa0475945d586f6 0x17a43414641873a 0x1c4e67581c88ca7))) (q (q (w 0xe741cd830f0409 0x20de45a88bc8fff 0x6661bd805b0331 0xdec0fc85d503e9) (w 0x20f6187839a83f3 0x634453c18b0e85 0x120c297844e916b 0x592227c52d0a52)) (q (w 0x128a47ec0fb03b6 0xeb41d883251c5a 0x30145d449098cba 0x122e245863a924b) (w 0x1eb2492c18d1249 0x8141d0412b8256 0x259652087ad840e 0x3d410981470729))))))) (q (q (q (q (q (q (w 0x12ec1ea812b033a 0x259400b87fe8257 0x2a721cac925033b 0xf2c24182031c76) (w 0x3c341eac209154a 0x255427081890e22 0x62c2ac812b02e2 0xe560718925072a)) (q (w 0x373a492c5410a4d 0x1d724b2c39516a6 0x1d724d7c185030e 0x25941ca818b031a) (w 0x1ca61b48728872b 0x17e417582310585 0x1fc0078c6692cb 0x29045e087ff136b))) (q (q (w 0x27ae60287fe93d3 0x29043ff89b50739 0x27d622c8620936b 0x67254dc32d0cfd) (w 0x2c4e2968af59772 0x14a20fcc4f503f1 0x19dc3d34af595ea 0x7cc0678336964b)) (q (w 0xb2c168894103f2 0x27c6b782ad020a 0x1c403b893d14fe 0x1a7c793883704f2) (w 0x15743a2839d124e 0x20dc320852f0ab2 0x13b40cc89dc80e3 0x85c081807109b2)))) (q (q (q (w 0x1c2c4ca8c670c82 0x29040718837033a 0x14fc29e8541000a 0x39345898af50a3a) (w 0x1642104071872a 0x2d4c03840598b9e 0x4ae095895480e3 0x1c40c5818d1e19)) (q (w 0x67669787448333 0x3c607780f10c79 0x4ac38884e107a9 0x15640718189031a) (w 0x3c40cc807102e2 0x1c603881990afe 0xb1c164826b07f1 0x66614183a08257))) (q (q (w 0x19fa0fcc64b0915 0x6346334395946e 0x10ac29243d5801e 0x14762448af08917) (w 0x24f61e583c7099d 0x2bd61ee843f0a71 0x2c4e215818d0a51 0x2dee49882d312d1)) (q (w 0x2aaa51ac4931469 0x1114340448b8916 0xb7c5bc4b9f89e2 0x26e4c5809a9773) (w 0x310a5ebc2f51bed 0x31a40e44bf18312 0x2d1e16f8b4697f7 0x3152022c6b30089))))) (q (q (q (q (w 0x215a5ffc8d7127a 0x1d0a604c7931c8a 0x133a0c2c185030e 0x293c4224c0d881a) (w 0x21a464a8844981f 0x135260ac7e71922 0x23aa60bc03b006e 0x157a475ce0d0212)) (q (w 0x287e2328093143e 0x39e2615c0650d0d 0x110c3cc4c3f88ca 0x31162e68afc8f33) (w 0x15ca627cc3f0f45 0x4244104c5588ea 0x319e2fd85a698b3 0x24d2577c47515dd))) (q (q (w 0x25f40d74c6b87de 0x32ae1788ae6992f 0x1b62656c3650d1d 0x21f42bf46d98272) (w 0x32fe17a8620997b 0xec262ac1ed18a9 0x17bc65f4cc9980e 0x336e2338b78997f)) (q (w 0x1e4a672c1950179 0x4fa674c7a10452 0x33f2683c30d04fe 0x341c1cd4d0d9c46) (w 0x90460e4d07873a 0x20c0428284983b 0x345e23188ca9a23 0x34962fd82351dc5)))) (q (q (q (w 0x17ec1f982410b61 0x34c62fd8d329a5f 0x1f0c699c1091add 0x81269ac8570ff2) (w 0xb2c6524d3b8506 0x29d61ae8a749a7f 0x351e462822910ad 0x35ba497c92f18f5)) (q (w 0x75c2b9497d92fa 0xb7c4f1457388ea 0x17646894c7b8122 0x344e35987008bb3) (w 0x2b1a6a7c10912f9 0x34fc1d84ac7824a 0x353e1148d4e9a7f 0x230e3fb88c30f82))) (q (q (w 0x35f26a8c90715d5 0x83a6aeccf314da 0x31d43c94a6f94de 0x254a63ac7e510ae) (w 0x35964de82ef194e 0x10c25ebc2fb17ad 0x1ec6e544319b66 0x4c41024d7396a6)) (q (w 0xd32098c35119c2 0x35fe75a8db5199e 0x35fc1188cbb069d 0xdc6ee4d7f8d0a) (w 0x361e135896a9b03 0x223c45e85ed16d9 0x348c72f86209b17 0xf344ec4d93940e)))))) (q (q (q (q (q (w 0x365639884c293b3 0x26e1ef809b0fc9 0x13121efc95d08a5 0xf9c2624d999302) (w 0x1fd464588529b37 0xe41254d9d9136 0x36860468c788497 0x368e1c483831941)) (q (w 0x1fb44258c951135 0x369e715879a992b 0x36a61da838316d5 0x36e40488ad318f1) (w 0x1e9c45088d1118e 0x25b41fc4ad38ff6 0xed45f78da90706 0x36a604881b287f3))) (q (q (w 0x182c30482931705 0x36de11189e69b63 0x36a26ddc685158d 0xb7c4a84dc1924e) (w 0x177c2144dc58122 0x118422e85bd0c0a 0x41f4845508ae 0x1c6c3aa86d5045e)) (q (w 0xab414486970d1e 0xc7c4f986df12ba 0x25444f186c304a6 0x27c0858ef91c22) (w 0xd9c34b400185a6 0x10a660586fe845f 0xf8222ec57d0b61 0x10dc3044461887e)))) (q (q (q (w 0x11a439d875f0abe 0x1a5e0f980c88b7b 0x19cc33885cb14d1 0x1c6e04f84548dab) (w 0x19023aac46b017d 0x39541d84a69831a 0x361e14b8d869817 0x23c6e3ce8f0365)) (q (w 0x600088d09bbb 0xc7c1b382931c61 0x1c1c34f83b1075e 0x24c4689814a8527) (w 0xa4400f8de886cf 0x2fc0d880db00c2 0xc7c04781b3017a 0xac1298c4c8523))) (q (q (w 0xabc15680db00d2 0x249c34f81b30362 0x1a434a4253863e 0xabc15680db0056) (w 0x239c4838d6f0362 0x61c389402b813e 0x97e12f8b828e27 0x1c1c1d88253075d)) (q (w 0x52c06b81ae84a7 0x28439c40d7820e 0x1cd40654107814a 0xe720a7c14f01fe) (w 0x56c0694c4d9a22 0x13c20adc087034a 0x69644788bd1016 0x2d7636088fb16b9))))) (q (q (q (q (w 0x2c2a2b1c5631261 0x16dc252832708d2 0x198c32f85610aba 0x1c0438288fb12ae) (w 0xc9e1b5893106ce 0x1164231856d115d 0xd9c329860886cf 0x94c3b384a9095a)) (q (w 0x223441182d3013e 0x118c59744699176 0x191437483048b6f 0x12c4257867e860b) (w 0x12c62a98aaa895f 0x2392322c4ed0ab9 0x3bf446a465385aa 0x22bc26c8d5709c2))) (q (q (w 0x1ba42a988a08dd3 0xe62472cadf0ab2 0x2b4a585c8bd1b6a 0x259465b8b4505d2) (w 0x4146c082311976 0x223c45e8d7f1616 0x15542a9857d0d0a 0x329435e839c92cb)) (q (w 0x1af6342888f12ca 0xe6c6c3851b1cdd 0x41456949658696 0x2bdc17582e90472) (w 0xad415989651b6a 0x9fc2be8685117a 0xace2aa85530d7a 0x355c47983e71665)))) (q (q (q (w 0x15e405388c70f8a 0x8c410282c719fe 0x223c45e8db5061e 0x1fec13f82830d0a) (w 0x62c3ff4965915e 0xb1c1a880370e72 0xe6a3ffc685111e 0x1ffc11e87390316)) (q (w 0x153445082b312ca 0x15f414185530aaa 0x23742eb42b38d7a 0xf9c2f788c70afa) (w 0x42c48b89db11a2 0x19404f87c51aae 0x153445087fb115e 0x210445e85530aaa))) (q (q (w 0x62429445d78566 0x11c197812a8d7b 0x1ffe6e68aa51c3e 0xe824b2c0a31dd9) (w 0x12aa569c30f01d2 0x309a57bc30f072e 0xc3c1014b2f8316 0x80e1a7834d047a)) (q (w 0x2c22599c98714c9 0x17ec2d84c278a2a 0x1c7638e8452996f 0x144a67fc37d0699) (w 0x9ac03286731bb2 0x1a142e6861b05d6 0x1734644861e9a23 0x2c640c04c898d0a))))))))) (q (q (q (q (q (q (q (q (w 0x344e3c287fc8303 0x36326bfc0910f49 0x2daa008c0110016 0xe1433a4d8d999e) (w 0xa1403f83d4870b 0x1ecc08688449bb3 0x301e6038c0e9bc3 0x21fa607c53b14f5)) (q (w 0x319c0024de58a8e 0x75c2b98e8a98cf 0x4146e087248ae7 0x244211878f08a6) (w 0x370608181668f1f 0x2c5e58b8d530cd9 0x2aaa333c6670841 0x1fc6124de98bda))) (q (q (w 0x37e60c4852d1782 0x311432086d9040d 0x1c2c3a58ce70736 0x1c82673c9cd0ce6) (w 0x149461d842302e2 0x4c00b80189c0f 0x25fc5b98a069c1b 0x2dce29d856d12de)) (q (w 0x20a2707ce6b0c41 0x149461d842302e2 0xb946534e1592de 0x15442b94e178bf2) (w 0x139c08584c08ae7 0x152c6af85a89c33 0xb1a2d4c6851b12 0x34da6c7c6851b1e)))) (q (q (q (w 0xdd437d4d378d0a 0x1bec1bb83b48df7 0x358a1bbc21f1ab2 0x78a6b1c95502fe) (w 0x16e44aa4e1d8aa2 0x38740328b6702f6 0x25520bdc89910ea 0x71409185b999d6)) (q (w 0x5f40e589a30386 0x33ae1c38ab48397 0x387644f8ad701a5 0x6c2237c46f01a1) (w 0x15340f148f791ee 0x3ca20f1c89910ea 0x23f40768c470c7a 0x8d414189550afe))) (q (q (w 0xb1c1628e2704ca 0x38bc342805510ea 0x3b610b81e300ca 0x69a062c0c50dcd) (w 0x3ec0c181db0a82 0x3b405180a712aa 0xe9a373c1e300ca 0x1bfc1d6831b051a)) (q (w 0x6cc55689e311ce 0x5bc0b38353020a 0x63c425880f112e 0x1fb46758861049e) (w 0x14bc6e148fd811a 0x20cc39a889f12b2 0x1e41a9826b01a6 0x3d40b680830146))))) (q (q (q (q (w 0x218444c8875028a 0x3ec07f86e719d6 0x78c44a805511fa 0x10847774e1f83b6) (w 0x43c7a24e2381a6 0xab44738d6f0362 0x227c1698937120e 0x228c71184590e6a)) (q (w 0x5b41c6826b04e6 0x29c01b803b1066 0x23f407f8e1f0036 0x2264439880f10ea) (w 0x22540ed818f1096 0x33ac430805503c6 0x1c5247ec08d0fda 0x197c37f84a50056))) (q (q (w 0x2c6445189930762 0x14bc44f8ad702b6 0x116422f846308b6 0x1d143be85610aba) (w 0x203c44b887504a6 0x22540ed889910e6 0x33ac430821703c6 0x187a015c4d90306)) (q (w 0x14420adc5c30bee 0x9cc20d816501fe 0x31462680d288b7 0x76c22d827702ba) (w 0xe343c4415d80aa 0xb2c169889f02ba 0xdc01c88330056 0x78c44c8875014e)))) (q (q (q (w 0x60c675886100aa 0x11c4069415d811a 0x17e405b445f810e 0x2de069861f00de) (w 0x76c06280ff0e69 0x198c082890a818b 0x31405b85b308b6 0x117c58c88a31326)) (q (w 0x78c0ed889910ea 0x2340c18ceb00aa 0x1fb447e815d09b2 0xec43008560816f) (w 0x23ec37f873b0cc6 0x30c2062c6c111ce 0x94c3a2855d0a5e 0x226c6b4883305a6))) (q (q (w 0x203c44b86630b6a 0x14bc0d3445b90e6 0x116c3bd89570aba 0x2c6407d88a31326) (w 0x21d4037808701ea 0x78c44a81db1132 0x1b9c0c18ceb10c2 0x23f40ae84d9011a)) (q (w 0x1be05b889f0fda 0x1bc06988e10351 0x1540ed889910ea 0x20ca037c8fd0306) (w 0x1bc16582e90056 0xae3f6808d11fa 0x78c037ccd51129 0x57604f8252816f)))))) (q (q (q (q (q (w 0x203c44b80b70e8a 0x1fb4675886110e6 0x2de17488330596 0x218449886731325) (w 0x182c1a985b308b7 0x117e43082d31262 0x8cc021815104ed 0xf8407a8417081a)) (q (w 0x37a20bc0ff01f6 0x18c01383250c52 0x6cc488833b067a 0x4141d688a315be) (w 0x5bc0b38353071a 0x21d422f8005082e 0x1c1c425889910e6 0x27cc3a286f3124e))) (q (q (w 0x218422c85610e7e 0x10543e5441799d6 0x20c043841711c2 0x21d405b80d10192) (w 0x78c44a81db1132 0xac3f6818300aa 0x21d447081a6816f 0x17e409544179132)) (q (w 0x9940828d6f000a 0x249c20b816f02ce 0x1cd42b080ff0e8a 0x227c56b80d108b2) (w 0x76c44c8875016e 0x15410b81e3112a 0x2de01587ed0306 0x9c031831b17b1)))) (q (q (q (w 0x1bcc0d9833b067a 0x157c1478745124e 0xeb414681a70a5e 0x9c35c44178762) (w 0x6cc0d7833b067a 0x105c37f88e712e2 0x9ac08280d108b2 0x225c0b7816706a6)) (q (w 0x63c4258873101e 0x93c0f1889503b6 0x60c675886100aa 0x2dc26c802b0fda) (w 0xf84206804282df 0x324041808701ea 0x76c0a8826b04ca 0x54607d80ff00aa))) (q (q (w 0x32413b808714e1 0x1bfc4738d6e88bf 0xba4137883308b6 0x4140a2803d08be) (w 0x1cd444f815102da 0x33ac0ed889910ea 0x136401587ed00aa 0x5bc07d80ff016e)) (q (w 0xf8401f842082a3 0x20c043816d01ea 0x344065826b04de 0x5bc07f80fb02a2) (w 0x21d401580b709b2 0xae02a81db1132 0x72c0bd80a901d9 0x15140e0402b8056))))) (q (q (q (q (w 0x5ec05483cf023a 0x3ca202ac1db02fa 0xac0c188991a0e 0x3ec7a08954810f) (w 0x76c0c180850346 0x15740ce80d0816f 0x3b629784d911c2 0x3f40d180831ac5)) (q (w 0xac0ed81831342 0xb3c20b4083816e 0x157c3a287070762 0x3441658eb8816f) (w 0xe0443080b708b2 0x21cc407889706a6 0x20cc02a87ed1096 0x2144d0852f020a))) (q (q (w 0x68c0d380830096 0xac0ed80870306 0x3b205bc1e3112a 0x35b455a88611326) (w 0x2144d08d75016e 0x21d40d381a30892 0x60c01588951132 0x20c02581db03c6)) (q (w 0x14bc410889e816f 0x268404281a9029e 0x21d408280b701fa 0x1543f688951132) (w 0x21c0c188330056 0x218205bc1db03c6 0xbcc0b6889f0ed6 0x32429788e10e6a)))) (q (q (q (w 0x268404281a90196 0x226443a80ff01fa 0x3b443040c983b6 0x2141a989a10702) (w 0x69c0d1816502ce 0x20c02580b70192 0xac44a889910ea 0x78c04381831066)) (q (w 0x9441d3408383b6 0xec41d6833d051a 0xc5c6ba88611326 0x30c06089a10772) (w 0x69c0d18449010a 0x239c07d86990dfe 0x6cc0bf81450d82 0x225c43a8105006e))) (q (q (w 0x76c0c7884b101e 0x23401580550fda 0x96c1d340878106 0xec41d68663051a) (w 0x1d1439e870711f6 0xd4c45188610aba 0xc5c6ba838109b2 0x3044d0816702ca)) (q (w 0x68c2978449010a 0x203c44b8875034e 0x78c44a81db031e 0x21e04380830056) (w 0x2de22c84631c39 0xb4c0698735113d 0x157c3a282530596 0x12c0538833016e))))))) (q (q (q (q (q (q (w 0x21cc407889710ea 0x21842dc808d1132 0x2140d4852f0eda 0x3fc07d80fd1342) (w 0x1fb40418183010e 0x78c44a802b00aa 0x12dc081402b83b6 0xf6420a8dc080ab)) (q (w 0x2162f48cf08107 0xd4c042869b0761 0x21633686710b66 0x21e142854917f5) (w 0x191c2a38a610109 0x227c44c88751cd2 0x15841a98afa816f 0x1d9438389570762))) (q (q (w 0xb8465240c18ece 0xec1fb40c384fe 0x32e6b887ec8193 0x23a2068c0650a25) (w 0x9fc7768d3f011a 0x86c2ff8cf281db 0x32409540fb8c92 0x191c67940fd881e)) (q (w 0x47610a85ff01ff 0x1fb404d8ad91761 0x6240a2c7b91096 0xd4c1c581710606) (w 0x251c1da839d0732 0x26842ff864714da 0x3baa0a7c0fb023a 0x226443a89a51632)))) (q (q (q (w 0x2c641c741518c8e 0x2dc2238151010a 0xb4c3238e6919e2 0x21d4419814f10c2) (w 0x3ec08e85ff1132 0x2de14f8cf0810b 0x341c6fa827f16b6 0x4744d080850bf6)) (q (w 0x21644c887501f6 0xe6c01d818b0409 0x14cc13986310b5e 0x363c36982c3076a) (w 0x33cc4d0823505ce 0x17ec6b480c30d4a 0x19207dc89910ea 0xb2c6be411d83d6))) (q (q (w 0x9e403d82ad050a 0x1b0c1cc839b0dbe 0xd845fb81b30606 0x228c42587b90136) (w 0x323a0a7c7ed1066 0x377436185e512ba 0x54616a809f0366 0x1b7c30485dd0ca5)) (q (w 0x59616a86c313e6 0x1c8c4ab8e7d0811 0x1b7437086990d5a 0x9e418186a3055a) (w 0x5d41ce839b1c92 0x5440b281b102e2 0x1f543cd87dd05aa 0x7ac0ee81e7112a))))) (q (q (q (q (w 0x1fb404f814f028e 0x17fc4258873101e 0x546419889d1146 0x35743cd863f1ba9) (w 0x7543c188951a92 0x3ec0a881d903a2 0x17fc04288a31096 0x784233816481f7)) (q (w 0x20cc0b88bc10fda 0x30b44c8839d0f36 0x9ac19789a109de 0x3ec1dc83b714da) (w 0x3ee2ff889d1132 0xb7c4aa8c1d0f35 0x118c1cd8c0b0316 0x15342d488950c62))) (q (q (w 0x17ec6b48283046a 0x27c47841518bfe 0x302a0b7c2d31262 0x268423181510596) (w 0x153467988950d4a 0x5bc0028d6904fe 0x1e6a0a8c5ff04f2 0x34fc71786ff1cb6)) (q (w 0x5be43a85fb194a 0x5bc4198d151261 0xe741cc8171061a 0x3ec4c9886102a2) (w 0x159a0a8c7ed010a 0x176c5d0416f8bf6 0x22543cd8b970126 0x3a9a0bdc1d3039e)))) (q (q (q (w 0x323c229889508ce 0x38820bec2ad0bca 0x2340e4810516fa 0x310c0bd87b902fa) (w 0x270c4f981890aaa 0x24c437f8703120e 0x5440b7883305a6 0x227407d88611326)) (q (w 0x216042884b10ea 0x18f207dc54d00c9 0x546186839b0a46 0x228c4c985b519b5) (w 0x1e6c29b816f90c2 0xb2c71782e704d6 0x242a0bdc89b0bfe 0x6fc32e87ed0136))) (q (q (w 0x363c31f85b5011a 0x99467983b91146 0xed45f78353070e 0x5f610a85ff1132) (w 0x5c43cd8c2f1c7d 0x249c1d881b105be 0xa0c32e877d0e0e 0x21d46798ca50c7e)) (q (w 0x264c2da808d0bfe 0x5f443086851146 0x226c0a8821502f6 0x85407f417d810a) (w 0x218416f816e82ff 0xa0c5d18c5082df 0x1fb40be82c51c4e 0x5ec0bf88750aaa)))))) (q (q (q (q (q (w 0x17fc042868502a2 0x38bc7278a7482f7 0x16d469f879b0e02 0x212c451899302de) (w 0x218413f80851136 0x5440bd89a10186 0xb0a0b7c8750d0a 0x2dc0bec2c50496)) (q (w 0x5ec4d0827f02de 0x15fc342808502a2 0x155471b40b7810a 0x4144d9416f9066) (w 0xb4c04687b912f2 0x2d9c40881c482f7 0x3a6c0bfccb3039e 0x20cc425822902f6))) (q (q (w 0x315a0bdc16f011a 0x18220cec69f0de6 0x1d9c72941a39932 0x11ac0ce81a78e8a) (w 0x4140ea879b05aa 0x21840c481c9038a 0x20cc425822902f6 0x26920bdc16f011a)) (q (w 0x5ec71b419d9632 0x7b41db417b9066 0x25e20d4c8331d36 0x5fc0e387b9020a) (w 0xb4c74d8e3703ae 0x5ec44a81a910c2 0x212c114808d02de 0x5d4724416f9066)))) (q (q (q (w 0x203c3f68c950362 0x1920bdc84b10e6 0x33b44aa41a98aa2 0x73c0d489a316ce) (w 0x1f541d2868f02f6 0x1b843dc86c50056 0x27041ad835906aa 0x21841698b7b055e)) (q (w 0x8a42c7880f112e 0xed2015c8331096 0x79c04d8c950596 0x163c01583b703aa) (w 0x1220dfc16f1066 0x1b8c13080498816 0x1b84356846b0eaa 0x22520e0c2d5055e))) (q (q (w 0xd545bd41c793ae 0x270461c83a5041a 0x1bfc407889710c2 0x71c16a82af120e) (w 0x5d435186930382 0x36c439880f02f6 0xabc37086c503c2 0x42408a809b0452)) (q (w 0x1e6c16a816f192a 0x212c2c78833037e 0x119c14841758fda 0x2ad44308b7b1382) (w 0x325404d81750faa 0x21cc40788970fda 0x1b8436286ad0b1e 0x6fc3cd82d5055e))))) (q (q (q (q (w 0x5bc419884b0452 0x119c47188a282eb 0xbc0b683b70a1a 0x334c0e1807512aa) (w 0x15443cd81d31516 0x2cfc523886082f7 0x414419817b0f72 0x704353871482f7)) (q (w 0x7c20581490942 0x1d5454086e30abe 0x5ec44a846b0b7a 0x255c3568873112e) (w 0x241c3af86ff0dc2 0x8a43cd82d5055e 0x37ec72b401f9066 0x228c36587590bd6))) (q (q (w 0x16cc2da8439052a 0x203c44b86e30c12 0x8a415789070ebe 0x1ab405f80bd04ba) (w 0x8a416a82af0dc2 0xcf419f831908ce 0x1b7434c8175003e 0x6fc3cd82d5055e)) (q (w 0x20cc425822902de 0x108c2338e94803f 0x270c0c4853b1b2e 0x1e6c4308b3f0dfe) (w 0x74c0eb81d90f72 0x5be0c489048293 0x21479441498292 0x7e00f81759136)))) (q (q (q (w 0x228c51f85e919f5 0xd6c0ce87b882f7 0x226442588751326 0x2b2c44a419d90c2) (w 0xc520dfc52f0a76 0x11ac2af41c181e6 0x182c02480be838f 0x89472486a308ce)) (q (w 0x2dec03481150212 0x369c0f08e130ca6 0x212c439880f0fda 0x1bfc48388e705a6) (w 0x24c438186ab13e6 0x1e6c419801f06a6 0x226443a81488093 0x12602488331096))) (q (q (w 0x12444a846b1815 0x7c1a982d30f36 0xc0c64f40499066 0x8a4155833904f2) (w 0x241c169884b02ea 0xd4c49886ff12e2 0xaa034c833003e 0x12441983a9013e)) (q (w 0x2bba015c0690fda 0x1260f485430a16 0x30b2015c02b02e9 0x24ba034c95303ce) (w 0x1e6c6d385b505aa 0x5261c580691146 0x8a40a4809b12f9 0x20cc42580851136)))))))) (q (q (q (q (q (q (w 0xac430801f06a6 0x2fc20a4cf290356 0x218443a81a903a2 0x5d60a487ed0056) (w 0x75444a8cd70f35 0x374410741cb83b2 0x17fc042889b0396 0x76e45187b906a6)) (q (w 0x78616582d51d0d 0x5ec67d85e91d21 0xee43cd81d9112a 0x280a0bdc8a31c16) (w 0x5ec13584ef0312 0x7c44c81db1b1a 0x1fb40f081750f72 0x20cc01588610292))) (q (q (w 0xa7c6788d8c82eb 0x33c4794417b852e 0x76c14d8bc083b7 0x5d41c483831342) (w 0xac43081490fda 0xe04723401f803e 0xeb418d86908057 0x1dc432e877d0e0e)) (q (w 0x165a0a4c2dd05b2 0x1c0c3a489f30bb2 0x16d40a483b10dfe 0xc0c06e89bf1146) (w 0x376450880f112e 0x27ec2da8a6b19e5 0xd4c3b985ff1146 0x5d40df8e6882eb)))) (q (q (q (w 0x226c378897112ae 0x37419e4175810a 0x22742bf81750672 0x226c430884b06a6) (w 0x3720bac8a1010a 0xcf444d889d0afe 0x1dfc45140dd8672 0x19fc73485e90c7e)) (q (w 0x76e1d681bf0d02 0x27cc4ab86ff0ee6 0x37437786f112e2 0x1ba06ec89b1142) (w 0x2252037c4d90a1a 0x14342d98b1b1d3e 0x26946fd853f09b2 0x264c1ad87b9033a))) (q (q (w 0x2284042817501ba 0x37678b88611096 0x5d623581a3038d 0x22646de81891a0d) (w 0x1ee43c181ca8347 0x68c5f888a303a2 0x33e450241a390ea 0x71e1db83b91322)) (q (w 0x72e1708ea114d9 0xc0c19c89891679 0xd4c4a9827f0732 0x341c0b881cb076a) (w 0xe1c1da41cb9132 0x71c0f881cb05ce 0x17fc0d187ed0172 0x288a05cc18f0ab2))))) (q (q (q (q (w 0x1dcc1c488a31a92 0xcf40b889711a0e 0x79c1a9809b192e 0x382c52683b50fda) (w 0x226c44c884b05da 0x3c5c00f88a1010a 0x243a0c7c55901ba 0x36f41da88a306a6)) (q (w 0x60c68341cb85ce 0x1f546bb87b90396 0x63c3cd846b0172 0x226c05b88991096) (w 0x3c5c00f88a1010a 0x18fc52b40b981ba 0x226c2ff8d5d1146 0x7ac04d87b9010a))) (q (q (w 0x37405c889503b2 0x20644258f171142 0x2e444a8f171142 0x37400f85ff038e) (w 0xe2c66385248173 0xed41a98145037e 0x3ca405b830d1936 0x29c3cd8b490846)) (q (w 0x226418180ef12aa 0x239c39d8075003e 0x1fb40b8808d0362 0x33cc739889a81bb) (w 0x368c4518f29010a 0xad415f83b506a6 0x23ec06e839904fe 0x226404681b10d82)))) (q (q (q (w 0x1fb40b8801f0bfe 0x26c5d9877c81bb 0xed41a9802b0cba 0x19342da8df705ce) (w 0x26fc67988a30c7e 0x226c3f685ff1132 0xe6413f80850afe 0x3274160418f803e)) (q (w 0x63c1cb80ef061a 0x88c00f889910ea 0x3ca406e81710172 0x68c44d40dd8312) (w 0x7c42580b7010a 0x29ac66140b79e52 0x2344b882c70ee6 0x1ee404d8bf70676))) (q (q (w 0x228c1a9802b0b6a 0x226c1738dbd076a 0x226442580851a0e 0xe6c18180b90446) (w 0x3741ce828304fe 0xae05b87ed003e 0xcb45f38dbd1bed 0x3ca205bc27f19e6)) (q (w 0x1944679402b8056 0x153402440dd8436 0x68e44c8875031f 0xc46348cc508dd) (w 0xb1c16080e90282 0x2a449d81d7038a 0x88c00f889910ea 0x2dfc5d840a98172)))))) (q (q (q (q (w 0x153405487ed0136 0x68c3dc82cb1096 0x269403787b88153 0x212c1a9899306b6) (w 0x226c0ed802b10c2 0x1d7c3b98f29010a 0xac43086ff0e76 0x25c447380a880df)) (q (w 0xec416f879b00de 0x2b8444a802b10c2 0x27cc0df86810bd2 0x19fc31f865d0ef2) (w 0x21444d85b5037e 0x6fc33f406f9e52 0x1c0447d865d0c7e 0x21444d85b500de))) (q (q (w 0x23ec484406f9e52 0x1bc3a2873d0e0e 0x218440788970b6a 0x3ca4042889b0cee) (w 0x854683406f8056 0x18dc734851f19e6 0x226403788a30c8e 0x3ca4042857f0bfe)) (q (w 0x14fc734401f803e 0x7c1a98993033a 0x1fb200fc02b1e52 0x7c44e402b815a) (w 0x1be55e867c803f 0x2d8a042ce91147d 0x103406440a984b6 0x8d40ad82c70b56)))) (q (q (q (w 0x23fa05cc5f90b86 0x187430c82cb0b66 0x186030868c8193 0xa1403d8555010d) (w 0x1fb404f814e8283 0xe1c06388330282 0x7c44f82fb076a 0x25544a2802a8283)) (q (w 0x18fc3a28143124e 0x22546a489110ac2 0xae04687b91146 0xac66c856b17b9) (w 0xb1c6ad861f08b2 0x31c44c88750bf2 0x9cc1c383530772 0x53e17d83b504ca))) (q (w 0xe740b88bc10289 0x53c0a083990606 0xbec1da8353070e 0x227c794884b1342) (w 0x141803e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,22107888517408210002651508771497545159121364574233),(2,1425454),(5,1026919682631073927),(8,589328374629706489465985630350),(10,8412544060560386654376),(12,657604719695413264),(15,117659958911062),(16,1188999232510689289),(18,112163810590874),(20,100957333674372041076719688),(21,2765623196301169172694699572122944142278328375),(34,4694442991860514126867617576783566700420407306),(35,16040878255),(36,8412728729586524954769),(38,62870636635062723996123271),(42,995394484165582994),(44,40047374898444427758836872034806734993),(48,19948530528354027813576710),(50,123160269013145),(51,465561775549407417096910745158920901509151),(52,106115288473745),(54,106115153797167),(55,15839174826),(56,74961887318280646809296993),(64,125356406571176),(65,4239521313466557384883049461858440),(66,136355684122809),(67,4503224825360030010990379807228056),(68,7158165463548002771082),(74,122406174417886809864421391),(77,963870386419859479),(84,2271889873848535090615370587144226),(89,95668115996815),(90,963870386419859607),(91,73148867550767275580973227),(92,72846304045474636931391657),(96,111532594382886693956493360),(97,1071963376895516845),(98,86744892178375571109584952),(99,16712081601),(100,596759038729620380978912960568),(101,10552501467349311152154),(104,67708074123674889355853998),(107,86448526675474818955157523),(110,16712073397),(111,34456821063449881121734662),(113,136354341593271),(115,115459056443467),(118,4827693859301228123093320419500054),(120,133605830647955),(122,873791246241448070),(125,14966702233),(126,4827778051919133511180022975946918),(127,136905507078316),(131,8928940284290255675506),(142,1004408831453962393),(143,166582521921616),(144,7932973744041330139274),(149,71939498815632946306007182),(151,58639691477383590641287302),(152,532372856547274895651708911754),(159,1026919683100868776),(160,7896075758343409729622),(161,16376553619),(164,164715609380843958333816125575734799646738),(168,133605831205045),(173,1085494517749383337),(174,1072086299601892661888882589727),(176,1089950282311655439),(178,86744597003439445391958033),(183,1026944423119028383),(185,123615100178952994481725446),(186,13578388967447981326353),(187,4206235996806088712202),(188,963849491604750417),(189,1121498024256086189),(190,71939572589096243238879400),(191,67103278911231930007666774),(192,75264524628587072376348825),(194,1080951332146298992),(199,1026944423118971025),(203,1004408832058007711),(204,97868280184971),(210,73148314112429463831142514),(211,1945617167941238832),(212,122607224742041),(218,1396209346664513558),(222,1117015313335722073),(224,1089987120515678387),(230,1237139),(244,68917073752787108832157841),(252,133605092925618),(255,26296165934664916056399886),(256,123314123386407213708361757),(257,7158165463547801419914),(258,873792345753075846),(259,873796743799586950),(260,124804368777350),(261,15906463915),(262,14905419600110310195234),(263,9150454355355659141272),(264,9150666047630171045977),(265,873797843311214726),(268,14564253847),(272,107214464712872),(277,2089335797133173826439968242941962),(278,10847144907794660253702),(279,1012665177679264893948108488729),(284,8781690634856765464745),(290,106114684493969),(291,1035927981531660455),(292,34155991790799201516257294),(294,1035927981531652230),(297,8782530966338704686193726175043598),(298,869295344000442415),(299,16309305525),(303,297137347494716231541116469282),(307,126455515504777),(310,869292046472192081),(317,2170465435547780508135207559380998),(318,1693481561117065272),(322,95669055742090),(325,136903694672053),(327,3579082725447916797974),(329,589387172307561375424697627036926494392345),(336,130302598029450),(339,130845172359183),(340,1117024661936726176),(345,1089993717652512882),(350,123709958013130),(386,4317051569788533760018),(388,7895994680354098307206),(394,1089971177462849682),(400,1950157048700657686),(403,164715609380834053907656073093647085805590),(405,116560246309013),(408,134700644655253),(411,16241524752),(435,73148203431964465039286353),(438,1121529914052772009),(443,869295895434666159),(450,9187577554574280925337),(458,1089992070465740946),(469,206716307021912),(473,4464621031976145264728),(477,869295894964723857),(487,11745337483),(488,14794739153262386675778),(490,1089993169977294987),(495,233651590217742),(501,12027736550504451858438),(506,126458200129735),(507,117661167575174),(508,9187568525932267700399),(509,126458200121478),(512,1008923974476578905),(532,176476985540622),(534,13691871370),(536,9187573048773214306472),(537,1080950778497736734),(549,11946803372),(551,67102836166825372690341910),(558,1090001967211135142),(560,8744783628215225221314),(564,40213650112183716196675551412154130463),(569,8265136729060818485392),(572,32342344739402380971728910),(573,36835720118286),(574,8855450587356829737104),(575,131956429430928),(576,123709957996704),(578,100616455241875),(579,1071983720074371111),(581,122060556353675),(588,1089988771796639890),(589,869295895434592406),(590,16376389805),(591,36574175471422335386771481),(593,113652751966364216383176756),(597,8929224048450779365514),(599,1777877),(600,120960709181644),(601,873799495062012050),(602,136351724183706),(604,134702188167317),(614,73752887711707320083382422),(631,1026919682966642856),(632,8412728726839155589314),(633,9187505488733838868674),(634,8412692696941886718105),(642,1080963428250927248),(643,133057014005867),(654,69521425955105635894362306),(664,136355684163757),(666,1094475325906215047),(668,8929224051753341321418),(673,1026944424931295426),(676,95669055742095),(677,8523413698179507732623),(685,1585381974309830744),(689,4169401058205087760431),(690,3800425643783286415385),(691,1949855),(697,8412728726287990120593),(698,1008905284121591904),(700,100616656593031),(701,1022413884181561479),(702,1982691),(703,1884387),(708,133606300901530),(712,1010265461993558870817996603458),(719,122601989398551),(720,1094496769671291015),(724,614090803558139192279955792038),(731,508960090112966670),(733,13282160193960348811304),(745,1080992019110232232),(746,65288746528713412862705809),(747,1090001416918327410),(755,66800826302568819349110920),(760,1504261104782893070),(762,131957301805228),(778,616567892931513991278269964482),(786,13208395741161340067878),(790,886468435529128895567408848966),(800,1026921331629965451),(802,1585333595798208537),(809,11142342353119804121105),(810,1117027414004367540),(819,616568194240501072015941640328),(820,106110926061674),(821,72544072590572630381633702),(836,14351864145614343323654),(837,1860017436120989718),(838,19948530528354027813552134),(839,14315123789751604543522),(840,282280554021248159845097685010),(841,14942159955973048975366),(842,15089733908562725388294),(843,37222278540424197716425408041853223048),(844,3449143),(846,133606770385068),(847,3547439),(848,4464580488031405129753),(851,3350793),(852,1116971880478531599),(853,3481873),(855,3547409),(857,3449113),(858,3514649),(859,3547417),(861,188030850195478),(862,122060556288159),(863,1441187618644992029),(866,3514655),(867,136355684122803),(868,14499591230488700059682),(870,69822624243699284918288522),(871,14499591248083033849922),(872,8892393618399355748528),(874,616566985757439349450776002744),(876,8191327264457543311495),(877,12322934004626560786446),(879,3481903),(882,1458333),(884,8929233037505407426647),(885,170980568432728),(886,299601136580997818180438376462),(889,3547447),(890,1914086472320417806),(891,1022417731935420554),(892,13208337187767973240879),(893,106115154436265),(894,113643491624268673533354039),(899,3547457),(900,3219829),(901,1728659),(902,1949911),(903,16376529077),(904,711649014735487006),(905,122056462221451),(906,15052993570294320398402),(909,1504246260704862239),(910,202865264640014),(912,360328654200455182),(913,3514703),(915,9187577550176100221080),(916,1441218405574451217),(917,36574286196931021798826006),(918,3449175),(920,3514711),(922,8892357580805304238225),(923,8523395679382683197575),(924,1089951383434608754),(928,4169450602750603173935),(929,1080944184179867760),(931,133055806881949),(932,3383655),(933,133055269994707),(934,3481959),(939,193528878342224),(941,1540287703315832854),(942,1116972981198831736),(944,133605160050823),(945,80273610948714),(948,136355885244595),(951,5718927562596719779862),(954,299616249371394748043229347865),(955,20106601897586841678289148997976522786),(960,596759038729710503005146071216),(962,1121528809910419486),(966,1080962878159519856),(967,37887561966789831216485226702486888465),(968,16616688715104353167133543610252910598),(972,1085498366912733360),(975,1080990361923018823),(982,873782999904239750),(990,1080969473349263407),(998,136902151168176),(1001,16242311280),(1006,131951059804241),(1008,9150593986187239162008),(1023,601707775612869613372161769607),(1024,783706608773414958),(1026,819735405792378934),(1028,864771402066083904),(1029,14765629643),(1030,122060556353741),(1034,1008886590141939808),(1035,123709958013133),(1038,1950089428668399638),(1040,4169401060402902851606),(1042,133605831123122),(1044,333304857412976654),(1051,1982693),(1052,1121528264047395029),(1054,12282183827),(1086,16175128798),(1087,16175038669),(1107,1080949131982192752),(1114,131951798304880),(1121,69519064483573890999050287),(1131,133605160050886),(1132,129753177890971),(1133,864786793550454801),(1134,1085494518957400233),(1135,1504264404458881094),(1136,1026942225639678146),(1138,4908895300049325154301762154479638),(1139,3383583),(1141,2398346975798534291481),(1142,132504104575136),(1143,9150621011627119288416),(1145,1089950282312065105),(1146,238048629948464),(1147,2398328957551734112270),(1148,1458203),(1149,3449209),(1152,9150593986187708997784),(1153,16309280979),(1155,3383599),(1158,4464634536726975152184),(1160,4464634536726706651192),(1161,13872496542763753201752),(1162,97859756482591),(1163,4169401058203879596054),(1164,1697887849535651862),(1165,3579060207452397428761),(1166,36573843430029008950460454),(1167,8855148803293056737310),(1168,1026940026280878283),(1169,134156593627341),(1170,122059884830874),(1171,3547423),(1172,11142297321521979711530),(1173,136905506963679),(1174,828762948495417479),(1176,1441214007528063023),(1177,1734183115005848895502),(1178,68916963040788673358667911),(1180,1094481374092542086),(1182,122060287959235),(1183,11437526296992653131814),(1184,999917328803635350),(1185,1771099123350428139534),(1186,1288059732078305294),(1187,16375980203),(1188,121508920557632),(1189,8412728728487013384346),(1190,1044962122311065775),(1191,136905506832562),(1192,2398346971950243561486),(1193,106115288629401),(1194,963850593868234838),(1195,3514721),(1196,4169401060404111015983),(1197,176478126571600),(1198,3481935),(1199,2951812344557387202574),(1200,255041945181136770822800809998),(1201,157786428899408),(1202,1071952930192629899),(1203,120959232483488),(1204,1445681871819423758),(1205,1089970077414260850),(1206,229),(1207,14899970243),(1208,3383607),(1209,36574286156372784414244886),(1210,4464634531777360658488),(1211,170978420654128),(1213,1544765462205054998),(1214,2066283060076048801814),(1215,1876188),(1216,2810143),(1217,3247018808625449877526),(1218,3383639),(1219,3088727),(1220,2547999),(1221,711652309847171095),(1222,1292563332980850710),(1223,2810191),(1224,106114617548960),(1225,9150548936445525671993),(1226,125359158264002),(1227,9150593984536427307062),(1228,3579064714900986707990),(1229,9150593972441799458873),(1230,1392779),(1231,31133086873863885886242833),(1232,963869287847886934),(1234,136905506881720),(1235,106115221569709),(1236,133606032556210),(1237,16309330098),(1238,1458315),(1239,1116980129165262968),(1240,13023883245182758805518),(1241,122056462221454),(1242,8929224048452725588102),(1243,3247018808626523660313),(1244,999895335215218827),(1245,122060220686486),(1246,132504104665263),(1247,136905506963634),(1249,3383631),(1250,436897547735875598),(1251,122607627550888),(1252,8855504605810728960144),(1253,75264524615086170575487160),(1254,136905507012824),(1255,2744607),(1256,8855148803289835233310),(1257,1085494517078286505),(1258,2941271),(1259,123708011643033),(1260,16376553667),(1261,3247018808625449869326),(1262,16241590296),(1263,1044962120432017583),(1264,1040432681274704047),(1265,2398328957551734079502),(1266,1071953480082661515),(1267,1771099121151404851214),(1268,73148203404924728353439878),(1269,873798944769130630),(1270,16711983288),(1271,101167351931027),(1272,1085498366644265136),(1273,3481969),(1274,1085497268139065425),(1275,1116994424628682904),(1276,1441187618644942865),(1278,4624939099997534921142493311606934),(1279,8412683687543608770754),(1280,417835),(1281,12416622746),(1283,8892357587952331268290),(1284,2028404384168011861222355525255174),(1285,13872496542762679066649),(1286,131957436235823),(1287,1116998267818156087),(1288,157240296595487),(1289,1116976274834137143),(1290,16644423837),(1291,122060556353695),(1292,1067478468093370536),(1293,13872496542762075086873),(1294,13208332681418425950255),(1295,436899746356256785),(1296,11806461178466844139537),(1298,1802357),(1299,7084261359569871495198),(1300,1116999922856960055),(1301,8412715212191110332610),(1302,1117027414004408500),(1303,1445686270402904086),(1304,2398346976349900914710),(1305,12323424961311871205390),(1306,122060556394643),(1307,1103514963975757970),(1308,963853891262038105),(1309,111225640025575111036100625),(1310,1085497268072218825),(1311,136355684122804),(1312,14899765402),(1313,1693488158186602552),(1314,8264825944947636494359),(1316,16174653557),(1317,1026919682631073959),(1319,1116998270905163831),(1320,133605092835482),(1321,3449191),(1322,8412728729038313152706),(1324,999917328870465671),(1325,68916963067816319242567830),(1326,1103501219409182857),(1327,599232802892890485976024080519),(1328,9187505493132019597506),(1329,1116998273120706712),(1330,13872496542762007986201),(1331,8486466127797655748697),(1332,125356607864971),(1333,1693488158186733624),(1334,16376529073),(1335,614090802155988457352766619792),(1337,614085967522769794793001386134),(1339,133602945056918),(1340,133602945089690),(1341,8929224051753341321420),(1342,13023865240132715405329),(1343,16241639454),(1345,1103503969262149836),(1346,1094496769738989718),(1347,1292595222710714416),(1348,1094498969164882074),(1350,1585320401323089945),(1351,1999073),(1352,136905573990569),(1353,999917328870744214),(1354,2398328961401300058134),(1355,13691871386),(1356,6715398548333900587023),(1357,14765433011),(1358,3247018815222519644182),(1359,133603012305062),(1360,122059885224090),(1361,1288077324264357913),(1362,133605831098551),(1363,8302034753246612430993),(1364,1085497268072161446),(1365,122060556353740),(1366,2066283061724846407694),(1367,596759038729620380977033912376),(1368,1458335),(1369,4169401060405654667334),(1371,8412728726838417309849),(1372,74962440810696296556298390),(1373,7626978365444732941555844298317849),(1374,16443154602),(1375,157786428866640),(1376,3579064711049407315982),(1377,436897544447148049),(1378,3579060201952221806617),(1379,8191322730068368826510),(1380,1657386792527863856),(1381,193521630584924),(1382,194069171617862),(1383,436897547735875654),(1384,26599578080273431238426646),(1385,100616723685523),(1386,360328654200422414),(1387,8892294512816187121750),(1389,2066283061724846440470),(1390,4464503924087350042638),(1391,3579064711049407315990),(1392,1657386792527921249),(1393,3247018808627060531226),(1394,8523395679932774801543),(1395,1085494517279621265),(1396,36573585126071831024336951),(1397,11142545068429752524842),(1398,71939646596776410427867330),(1400,69521425955105635693035714),(1401,999917878962176135),(1402,8929291606847666176205),(1403,73148203404924729695756426),(1404,1950088878576943126),(1406,1121523865061089449),(1407,193528609906780),(1408,1121520017039089872),(1409,8486331036855090659496),(1410,1540287703315832914),(1411,1288077325875011610),(1412,1067476821644869837),(1413,8929048384976641654898),(1414,13208413754460270772294),(1415,8228076619823022727303),(1416,122059885215898),(1417,122060556312715),(1418,71939646596776410226499778),(1419,616567892931446430686386995394),(1420,9187505488733100589209),(1422,9187573053174482272450),(1423,133057081778349),(1424,1094496770007425226),(1425,4464634540575601393744),(1426,133050571513872),(1427,184174707966032),(1428,436899746759131150),(1429,436899746356125713),(1430,360326455177199633),(1431,122055925325962),(1432,122059885199499),(1433,12655011433897177579545),(1434,11437373169657520209951),(1435,16309387477),(1436,12322934004627232448586),(1437,1949921),(1438,157232243359761),(1440,101167352135815),(1441,1998941),(1442,67404772608979124358602918),(1443,1657386792527601681),(1444,508947441903681553),(1445,136904768413877),(1446,16711909557),(1447,13577312603837364265008),(1448,4219246330294658328979492876402824),(1449,16308953242),(1450,14899912858),(1451,3247018815222519644185),(1452,12618009843415447429145),(1454,1292654047455281208),(1455,1855604000876593208),(1456,1544855626588028984),(1458,15532703509395867631641),(1460,497712046973484638866670493838),(1461,133053122248874),(1462,9187505490382368080066),(1463,710650429112027053534472577049),(1464,999887088877944855),(1465,1121528813467713752),(1466,122060555247643),(1467,118209782268051),(1468,4169432579004432842800),(1472,123708011552928),(1473,297137347494716228791800496162),(1474,1121523315305275561),(1475,1085494518957662409),(1476,132504104468625),(1477,1085498367919333552),(1478,74054676273597726984421512),(1479,8892402627796627103889),(1480,819754099772031030),(1481,133605831139541),(1482,133605830860978),(1483,13577312604388260847663),(1484,87971601793166),(1485,62871706699349633019265160),(1486,1026944423119028377),(1487,68917073743778261719720130),(1488,1504255606821888014),(1490,12322888965331752198158),(1491,7158160953350030549130),(1492,131956832190638),(1493,8855473062466562695215),(1494,6715326495144419672203),(1495,133605428453530),(1496,1288059732078313497),(1498,238054401105946),(1499,133605629853907),(1500,4169432579004432842769),(1501,130307027779789),(1502,9187573048775697686722),(1503,990907380433895562),(1504,1392799),(1505,123709823729691),(1506,1998957),(1507,16376537261),(1508,9187573055923261432008),(1509,4169450602750334599185),(1510,1117022464725639347),(1511,123616834470152191827386402),(1512,1288077325875011598),(1513,136902151168160),(1514,1026942225639629000),(1515,8892357570357997478059),(1517,136904768684213),(1519,508966138500882520),(1520,1585333595798167632),(1521,1121523315305160857),(1522,131957301805225),(1523,1117025764602445996),(1524,97318457401482),(1525,1094481372414820486),(1526,9150675058121249792105),(1527,136902151110825),(1528,122058811113631),(1529,75264635327079109094940866),(1530,75264044999740253590274208),(1531,2066283061724846432270),(1532,68916963067816318839513238),(1534,75264524673631866286899405),(1535,601708682971492773926331384012),(1536,116009685147786),(1537,8191322730068435910791),(1538,11745312907),(1539,1116998272919207993),(1540,111230030661435568656228406),(1541,4169401053807041249328),(1542,8191327264458147504329),(1543,8929237563651735060684),(1544,122105197422654854925770786),(1545,122059885199519),(1546,569510453225942875412978065430),(1547,999917878961627271),(1548,1392797),(1549,133605831155925),(1550,8781690607368437637255),(1551,1085463728873414798),(1552,122060556288147),(1553,8892402596457726746766),(1554,122059884806282),(1555,5030624433294504206967720870740120),(1556,16308936874),(1557,130856917516441),(1559,16308715667),(1561,8966135533403448066102),(1562,136905506963637),(1563,1392787),(1564,1441187618577784849),(1565,8412715212190976065690),(1566,1103514961828012178),(1567,436899743470403601),(1568,4827785482278861670450123736801302),(1570,1121528812863414441),(1571,873796744135131270),(1572,133605831139506),(1573,133605831139509),(1575,5313139728121340354586),(1577,71939609680754869359984774),(1578,8302034751047320739985),(1580,34155733486824979280683033),(1581,132504104665261),(1582,1049460773398061206),(1583,1445686270402904102),(1584,1071983720074961031),(1585,122060556312730),(1586,131957301805227),(1587,1044962122311188526),(1588,963870386017198219),(1589,68916963040788673559994503),(1590,8486511180284925698087),(1591,73450656256797614804582554),(1592,14765629613),(1593,9187564047075276095689),(1594,72542264503368491418959898),(1595,86871082655759),(1596,1504258906229702670),(1597,4169256925422543880209),(1598,1008885488952279121),(1599,508960090112999438),(1600,3800425643782212624398),(1601,12617969311018801094687),(1602,569507429804273955088338509838),(1603,19647110851798349423779854),(1604,9187577559522553233577),(1605,3209985700644520189966),(1606,134156727894231),(1607,1504264404458881038),(1608,864777994169081871),(1609,8929021365024385925136),(1611,2066283055127776673814),(1613,8412584591307564245127),(1614,564559297937638673671957897362),(1616,71939498793112749145948328),(1617,8781523974182225133723),(1618,1071963375754666154),(1619,1071963375754666157),(1620,1035914781552861214),(1621,1085494517279613073),(1622,960678044181140015910979174434),(1623,824256600088977543),(1624,7084337941660231131200),(1626,14899822739),(1627,1040455772025512102),(1628,1035945574924869696),(1629,1071958427885191337),(1630,16175096030),(1631,1085495067505336493),(1632,999897533902905482),(1633,134156459008138),(1635,136353603281051),(1636,11807033199947460124720),(1637,4503175306851764172512270151188614),(1638,11745468570),(1639,12416622762),(1640,833262149740863630),(1642,193521630584920),(1643,36574175471427282584936465),(1646,8191142586083341156487),(1647,118209245438111),(1648,968374537145409671),(1649,9150620988537844391975),(1650,673463562138358127848027463694),(1651,338961285152711326008646944881743075229850),(1652,8486322008206566809616),(1655,16175194339),(1656,16712098028),(1657,16376529068),(1658,131953811955884),(1659,12322888965331752443921),(1662,549710667370013839713662861458),(1663,1121496924475957398),(1664,8781442908838773792903),(1665,6494042137350181625991),(1666,788223404620783751),(1667,1094500065522024602),(1668,1071953480082710663),(1669,1004399485672153223),(1670,549710667370013839715072196760),(1671,129757674537154),(1672,5050916749743089991883889011466409),(1673,1085462078800461854),(1675,131948509667409),(1676,864770297587687439),(1677,1121528814205984944),(1678,1013430876531949762),(1679,16712040629),(1680,101716973699244),(1681,4888635187575354732396552516026544),(1682,1121523314097250473),(1683,596756016009306079611686912194),(1684,1094500068206264470),(1685,134155721048258),(1686,589324142725232520416308838486),(1687,1040455773166362759),(1688,1121523315976298665),(1689,1288059733152096281),(1690,86447051359343370377756719),(1691,616563963369134864528970277043),(1692,1117024664621260968),(1693,873794546454118534),(1694,70124486651089690659840030),(1696,1121502422369714342),(1697,9150404799260976144438),(1698,74959009283906837427200087),(1699,8855473083357954695207),(1700,1117015867252736089),(1701,67102135172563114608607318),(1702,5829855740962542395422),(1703,3800281511003024515097),(1704,15237722252793272983594),(1705,70428415494743934782554306),(1706,1008889886528970839),(1707,8929233021562488823895),(1708,106115221545133),(1710,9150684070823364837528),(1711,1071984816164249742),(1712,79171951534161),(1714,8892402606904899395737),(1715,873794545313308806),(1716,15503966383),(1717,1080963972637270070),(1719,157233317142550),(1721,16308953227),(1724,3579060207452397232153),(1725,1990869),(1726,9150454355355390812312),(1727,1080943082922565647),(1728,8781474434036232544391),(1729,1071953480082636839),(1730,101167351849095),(1731,8929057396574412693618),(1732,74962256325246109491724454),(1733,75264561580640158638211186),(1735,68916999835184433292689550),(1736,1116991675178483832),(1737,5050916748534311755232347302674608),(1738,1932092624492609558),(1739,123709823729818),(1740,1292580927314640918),(1741,1540287703248683030),(1742,569517102317950776764696772622),(1743,1933537),(1744,1504280897536057424),(1745,616566079062971041391935086764),(1746,16175038637),(1748,157232243326993),(1749,1040455772025438313),(1750,71939498851661743459262635),(1751,584369360253532965990552436874),(1752,500915584819723041118006952914951292125218),(1753,124806650757288),(1754,1026921332368310440),(1755,6161428719241707831310),(1756,1089950282312196177),(1757,8818512028574493581454),(1758,136902151102633),(1759,13872496542763753201720),(1761,122060556288157),(1762,4169256927621567135761),(1763,1771099123350428106766),(1764,8412584592956965920913),(1765,16308953258),(1766,133603012305031),(1767,16644980856),(1768,16107643061),(1769,8560311685525890449543),(1771,235852828254296),(1772,8929224048452121755819),(1773,616562149648323484972597002374),(1774,1771099123350428106769),(1775,1117025764602446001),(1776,7084369463005371957271),(1777,8523422683936205406358),(1778,16175079629),(1779,95669055742099),(1780,1085497817224151250),(1781,1076490618572988554),(1782,122608969900166),(1783,133605092581515),(1784,98967590600810),(1785,824254950418882710),(1787,1026919682631098536),(1788,14899888287),(1790,12987597822153831710808),(1791,133606300901577),(1792,3800466176178858967065),(1793,133605092892873),(1794,1504242962169978911),(1795,4624939101508692177644174595842062),(1796,11437373169657520111647),(1798,107212048482320),(1799,75264524646610818211381424),(1800,216198623187427350),(1802,564567761414635275583008006158),(1803,132504171700397),(1804,12618117929806504124441),(1805,8781483445633936646317),(1808,34154552728568326877552662),(1810,1076485117055426698),(1811,8781442908838773768327),(1817,10847144907794660253719),(1818,614090803816416128956676489358),(1822,8191142586633432547473),(1825,8892294512816187367510),(1829,1071953480082833423),(1830,16175055023),(1832,1085473625216540847),(1833,13578388967447981588528),(1840,10884029392041627942946),(1842,123709823795354),(1844,16712098012),(1847,14765465781),(1848,4464621029226963206169),(1850,8892402629996992544944),(1851,238046348001297),(1855,136902151151776),(1857,87421510402190),(1858,1801504180029521972),(1862,1089998668676251814),(1868,7969822186296535220247),(1873,1121523314298642585),(1874,8929287102148124500114),(1879,106115221528730),(1880,1071984270166507591),(1883,55012581810496695578968118),(1889,16242229350),(1891,1771099121151404851217),(1893,3209985700644520189978),(1894,62871559003796005113151628),(1896,13208332681419566800943),(1898,960671696029278924051612762146),(1899,19948530541865377055522831),(1900,9150404794861318774800),(1901,122607760752670),(1902,1585333595798208599),(1903,106394622792065170369339409),(1904,16242180192),(1906,15839518898),(1907,14967087282),(1908,3210026235790281293849),(1909,75264635291046463315312792),(1910,1071952930192629902),(1912,819741997224288271),(1914,450657932477955240280648253454),(1916,1288077325338140697),(1917,8781474434036165386382),(1921,75263602025642968384438417),(1922,16617053857906804222867422093791944710),(1923,1000285777286429105597358293021),(1924,8892357563211104788625),(1926,133050705985670),(1927,35365286378642323902906374),(1928,130857454854339),(1929,129755392696501),(1930,131953677721712),(1933,134156325216429),(1935,3247018815224130297870),(1936,990902980709662867),(1939,16241918016),(1940,16242098262),(1943,123157584699488),(1945,1080969470195408960),(1950,133602810904748),(1951,960671696029296936800586317853)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576214 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30fc08a84251e09 0x13ac44e897d143e 0x226c486822909d2 0x1f543f6889510fa) (w 0x7ac08e852f0f36 0xd4c0f381dd03a2 0x27dc340863f1066 0x2f1c70b88ed18b6)) (q (w 0x21d440788970bde 0x31c451884b10e6 0x18ea0a2c01f113e 0xe6c33f814f8a3e) (w 0xc340d1c64d033b 0x3ca40a28141037f 0xc340a78d068283 0x59c0154145842e))) (q (q (w 0x1540fa89f108ca 0x2a3c2a08995112a 0x29c01780ad0f36 0xa0c4aa8d091c4e) (w 0x5144d08e43194a 0x226443a867f0286 0x7d4041402b8bf2 0x2ebc29540558832)) (q (w 0x62c69680548107 0x352404181830312 0x116439a8911085a 0x173c691861f112a) (w 0x17b433c83e113e2 0x192c31f88a31132 0x19347218ca50506 0x390c73a88750bf2)))) (q (q (q (w 0x264c015864d1342 0x3ca444c884b10ea 0x7c44f85f90282 0x2a444708c888057) (w 0x15428d8d0680ab 0xac3238e691c9a 0x7c44f889910ea 0x4540b9402b9e52)) (q (w 0x244041c1b10366 0x53e35382008287 0x1e6c44a895b1441 0x14bc22c8735140e) (w 0x226443a86810192 0x15340328d488193 0x1c0447d865f0d0e 0x5ce32388a30c7e))) (q (q (w 0x1e6c16587350c3d 0x5cc0e3ca210762 0x3242f683e10b9e 0x191c32588a31326) (w 0x226442588750c7e 0x2184794801f113e 0x5ce01588330282 0x71e44c8875038d)) (q (w 0x116430f8ad702f1 0x255c54788950abe 0xf842e781c70e0a 0x111c297889910ea) (w 0x14f4419867d0cfe 0x15434341798cfe 0x71e44c88751146 0x19fc0e3835d02f1))))) (q (q (q (q (w 0x2184425801f113e 0xdb44c941798282 0x5cc0bc41c786a6 0x3ca479e802b1342) (w 0x71c44f41738056 0x5e60a08f29003e 0x27c3f6817f010d 0x9e42a483970562)) (q (w 0x5c4065417f9066 0x1e6c0bf839d1782 0x1b7c36286ff13f2 0xce437786f112e2) (w 0x2184425844b0606 0x8a44d081791066 0x17dc677889b04ae 0xac41981730d0a))) (q (q (w 0x3ca400f889f1096 0x147c31e402b8282 0x1cd431040cb8736 0x1974165879b0b66) (w 0x1bfc3b983b113f2 0x32c181833912e2 0x17dc677889b0452 0x20cc45189930192)) (q (w 0x33c4340863f0c96 0xac2f78bc71c2e 0x227c44c884b10ea 0x5044308f29003e) (w 0xc3410d844a803f 0x32660488448057 0x50626d84df0e29 0x5ce37f87731575)))) (q (q (q (w 0x5e624984910629 0xee41db826b09dd 0x71e271856082ff 0x7414683231411) (w 0xec406b814b04b2 0x32b200ec1b3029a 0xebc1d682d705b6 0x7b46bf87f88397)) (q (w 0x1d416041db83b2 0x7860938347188e 0x30dc0f1c18d0e85 0x92e11e888b13d6) (w 0x27ac1258283114d 0x1f4a125c23d1116 0x1e32125c24b14ee 0x2f9a12cc37106f6))) (q (q (w 0x741d6425d9ba2 0x1d0c0c28198803b 0xa46125812d0266 0x334414ac0750741) (w 0x2ccc70c42ab8506 0x3124241863f113e 0x19dc468863d0c72 0x232c4698353008e)) (q (w 0x92c1a182910ff2 0x34240988308856b 0xa4444582b51976 0xd0c15587c304d6) (w 0x9643c6824b068a 0x4b609683088523 0xaae125803716ee 0xaac10982830529)))))) (q (q (q (q (q (w 0xd0c1a2888b006e 0xa0c66742138496 0x1ffc2418b56852b 0x280c18488d102e2) (w 0x227c3fc84e70cee 0xa546678131174e 0x234c14882131196 0xd0c1a288b91116)) (q (w 0x84e12c87c30496 0x84c1b9837d0f19 0x84c13f83988427 0xd2c109c24b0686) (w 0x96411e81e284b3 0x3c541258ad30742 0x30042bf8aa483c7 0x141c1418a9f047e))) (q (q (w 0x78c465824b0426 0x1fec571885883c7 0x21645e887fa8427 0x23541ae8930847f) (w 0x1fba125c85910de 0xed44cd4259966a 0xd843d4429186a6 0x18ac26042958f0e)) (q (w 0x1b0447d872d0cbe 0x139c0848ecb1762 0xad61b783768557 0x1a146ac82e11c35) (w 0x8c454f83368587 0x342453b8b24858b 0x4b424242cf8f46 0xa0c167801916ee)))) (q (q (q (w 0xb141bd8cbb04d6 0x7ca00cc2310d0a 0x22c06780cd00ae 0x4b629d8541132a) (w 0x2e6a162c71d0c11 0x116456a42cf8876 0x235216bc7fb0ada 0xb5c28482db95ba)) (q (w 0xf8445087c50216 0x120c247849303d6 0x223c45e85271296 0x308421187fb0122) (w 0x4e45b543098a76 0x17d463289410436 0x63439c43198d02 0xf842b683190647))) (q (q (w 0x223c24484f11a4e 0x14a218cc8bd0a76 0x11643d383190f1e 0x13c41f0856d18aa) (w 0x1fec29d888f117a 0x2c2434043198912 0x1121b8c53b06db 0xd845a486c1084e)) (q (w 0x38c42c81091762 0x23440f281710fb6 0x1f1446684811b2e 0x2e7c0d288d51bca) (w 0xdc426c84f909f6 0x208c2178aa70f4e 0x223c45e88bb111a 0xc62022c53b0ff6))))) (q (q (q (q (w 0x11429d85251842 0x11403e842c834b 0xc2418c41a5834a 0x7b43d381a50a4e) (w 0x22f402284f10ade 0xb6a022c53b111e 0xb5a0d2c7fb018e 0x69423e85390846)) (q (w 0x1f143d3810b0122 0x1fec2b781eb03da 0x120c02288a10a76 0x6942548c0e834b) (w 0x14ec5538aab008a 0xc540048cca834b 0x7540ec88af00da 0x223c0c48bf10736))) (q (q (w 0x1c2c61241e59082 0xc5216bc00f0316 0xe741cd8be90f9a 0x181c1218daa85b7) (w 0x177c1f189f316d6 0x250c59686c304f2 0xb6c0b88b49167a 0x27c2be88cd0e72)) (q (w 0x378a16dc84105aa 0xc546ee8379020a 0xe741cd82790502 0x36e416a82db031a) (w 0xb6e42088bd0f4e 0x1f14340852f18b1 0x5fc22581e70536 0x1b442c8b6b062a)))) (q (q (q (w 0xb5c16d81a5115e 0x210406e81e50ff6 0x31c46888bd1ad2 0x7962a08dc2834b) (w 0x31aa16dc05302d5 0x94c3a2430987ae 0xc6604f82d31596 0x2daa1b8c35b190d)) (q (w 0x24fa1bbc67f157a 0x38f21c4c35d12ee 0xd6c5fb43a18312 0x5c413c8942874f) (w 0x1026169839b0732 0x1584201814f0041 0xabc22a80bf0abe 0x241c4e186ab12ae))) (q (q (w 0x119437f87030e0a 0x2fe4c28b588043 0x53e084835b0679 0xb44047896913f1) (w 0xf961f28db08807 0x105e08c8d9917a1 0x3c3220cc2e5027d 0x342212c30f0622)) (q (w 0x4f2068c4c91bb6 0x320221cc0650aa6 0x3b0c79489dd0122 0x6433984d914fe) (w 0x13bc11c8efb04de 0xc445878d810afa 0x49c6c28133060e 0x27b434284250272))))))) (q (q (q (q (q (q (w 0x32043dd40198686 0x8e645487ef112a 0xedc4e488d903e1 0x11260638eaf076a) (w 0x159222dc7bd15d5 0x1f1445088411aae 0x159222fc8c70ff6 0x3b0c79489dd1aaa)) (q (w 0x117c002867714fe 0x4cc093854d0032 0x6618884250272 0x1fec3e280011141) (w 0x62000c8231176 0xd1c188868508ba 0x277200cc425007e 0x29fc7618f291c02))) (q (q (w 0x117643e84ab02e2 0x2db4237caf50d01 0x15f42d685c5132a 0x27b4343845d141a) (w 0x341a3830f0622 0xfc09c81270686 0x3cbc21281330032 0xf9c5628ee088bb)) (q (w 0x5c47618f2913ba 0x1a1c2fd84ab14fe 0x4e4093830f0622 0x117409980050032) (w 0xa64142445d884a 0x31c45b6447d819a 0x171c2e2800b0a86 0x31c2242c00d1d1a)))) (q (q (q (w 0x126440b448f8a8e 0x20e4607449387ba 0xc44242849314c2 0x341a38307061e) (w 0x27b400c803f0272 0x1216212834308ba 0x7ba249c1710955 0x150c43f41ef85fa)) (q (w 0x27b44e5850914c2 0x3400c845d090a 0x29a200cc343084a 0x643c28425842a) (w 0x109222ec34313da 0x9e44ce442593da 0x23c19b44859b8e 0xcde16582fd090a))) (q (q (w 0x1742f684710c41 0x9dc20e815914ba 0xbac19b800480bb 0x1734622866f00ba) (w 0xc1c1888425027e 0x4c0038347020a 0x11741a189ed0032 0x13cc58c813c80bb)) (q (w 0x5662aa8a16827b 0x4dc0c3855513d1 0x1c188805d026f 0xc4409b405d8032) (w 0x27aa09bc019000e 0x640098007031a 0x3a342fe4187800a 0x1a1c29f867f0cca))))) (q (q (q (q (w 0x8641eb83dd01a2 0x3460098007027a 0x2e142fe84390d0d 0xc1c18785f3027e) (w 0xa944f68019000e 0xd0c02e8187026e 0x4f4632899c827b 0x27b40c382a501a2)) (q (w 0xd1c00c805d026e 0x1a041a18311061e 0x8664ce8018827b 0xe5c32085d11329) (w 0x344339813d0432 0x4c1a3830f0622 0xa941a189ed0032 0x17602e8187026e))) (q (q (w 0x1741cb807f1b2d 0x14ec00c899d0032 0x273c702401980ba 0x31f4456405d9ade) (w 0x3aba09bc7dd01a3 0x13b41d9413d8376 0x20d43d7883f1076 0x3b820c3c0651086)) (q (w 0x15f46c4818704aa 0xd041bc80850bd2 0x2c7c16182150d0a 0x112451f41878622) (w 0x61c1da829f1b92 0x87410a83070622 0xaa20c3c2c300ca 0x6ee58f84b50376)))) (q (q (q (w 0x6ec1bc813d17a5 0x7c209ec311030e 0x372400c8187942a 0x1941db83b50936) (w 0x4fc37d819706ea 0x4f609e830712da 0x5615a82310029 0x73440a806d1001)) (q (w 0x4f45a0834d135a 0x4f41a589a7002a 0xdbc4e3401592da 0x5600a813d06ea) (w 0x1c3a09ec5190c6d 0x6bc3fc4197865a 0x6ee38389271262 0x97a10cc46708a9))) (q (q (w 0x2443c94255880a 0x9945018df684bf 0xad608684c28553 0x191c53642c389c6) (w 0xd0600c834e866f 0x29da1a1c3791a82 0x14d2020c041007e 0x36cc4d440398072)) (q (w 0x8241e58aa4868f 0x372c0e6836f840a 0x1ecc5ab886086eb 0x6bc3f343b38fce) (w 0x352a0ddc9270376 0x317436c8afd0c82 0x12ec34283e109e6 0x1a1429f8c62880b)))))) (q (q (q (q (q (w 0xc3c00c8404884b 0x373c0388ee0880b 0x2a3c63280070bee 0xe7432a8a3f1986) (w 0x1a145aa839b060e 0x2bda21ccb53084a 0x10e420289b5000e 0x20dc5208b55084a)) (q (w 0x1a141ce8b530736 0x80c1bf87c4880b 0x5c41f385fd158a 0x64794818914fe) (w 0x10e67618405031a 0x3c9a224c685181d 0x69475180050002 0xcd421c858f0bf6))) (q (q (w 0xf8432b84050312 0x20dc22488af0d0a 0xdfc58c82da834b 0x11262a68c0e8873) (w 0xd3c195826702d5 0x1941bf8b190e8e 0x1c4c21642678032 0x99c22f85551826)) (q (w 0x126400c88370892 0x694343445d861e 0x69222fc2b31c9a 0x117c22e868710fa) (w 0x1a145768d36834b 0x117c22e85c5034a 0x69641b83e10afa 0x155458a8c730001)))) (q (q (q (w 0xcd432b86850bae 0x25340028ea30b1e 0x177414940018b8a 0xb4c56587410e8a) (w 0x21f453d88d10a5e 0x140368f270002 0x1714751894d13ba 0x22ec411857d0b1e)) (q (w 0x112445783e1119a 0x2a000c335106e 0xdf4597820504fe 0x88c1a583510582) (w 0xf54304859b0596 0x23421185db0bc2 0x1d244f98c791672 0x2b2c39d873f1386))) (q (q (w 0x20dc46885fd08c6 0x3b0c1f38687119a 0x2b144ee42939e52 0x101453f837f02e2) (w 0x112c10a8df91606 0x2d2c14985f90e96 0x3ca476183e70d0e 0xa2c149445d8a5e)) (q (w 0x14bc22e85cb0836 0x112445783e114f6 0x69600081a5106e 0xa2e4ee8d57136d) (w 0x1941f38a7f000a 0x3b0c0d285550566 0x62248f290002 0x1941f3828b14fd))))) (q (q (q (q (w 0x21ba0d2c0050aaa 0xcf40a78353076a 0x6cc16586c10d32 0x12b453d428b93ce) (w 0x2ec2149c87f1556 0xbac4b5445d96ba 0x19e470b8b8b08bf 0x11c62fc888f132a)) (q (w 0x31cc30f85ef08bd 0x172c5f985cb0bf2 0x117e4478837132a 0x1852242c91b13b9) (w 0x223c41b8d1f0ca2 0x26542e58bda8933 0x23d224dc88f106e 0x37f44ee874506b6))) (q (q (w 0xb2c24d84d91632 0x2d2c42c84990c3e 0x14fc29785f9119a 0x223c41b89950b96) (w 0x12660638f270a76 0x20dc24c847108bd 0xf9c0c0848488bf 0x186c7618459088a)) (q (w 0xbac69885cd0c3e 0x3ca4457885912d6 0x154c2a682b31b4a 0x15f422f8b4d1c9a) (w 0x117e2fc888f106e 0x84c0b88c05177d 0xbac05c8ec307ce 0x3ca4457896b09c2)))) (q (q (q (w 0x15341598da5095a 0x393432a85530aaa 0x117c43f88d50afa 0x2d7458340b98cfe) (w 0x3c9c109c4e106ba 0x26f479488af10b2 0x29fc2a9854d0566 0x5c40c48e4d065e)) (q (w 0x2e454d839b0cfe 0x3b0a05cc45f11aa 0x130c3d383e71956 0x1cec49389851b52) (w 0x138408c855d0e8a 0xacc7948a7f10b2 0x117c46a85530aaa 0x223c41b89950a5e))) (q (q (w 0x393405c853b115e 0x175c7898a3e8173 0x117e3438657111e 0x3ca468d81a51d85) (w 0x1a1c2a9854d0bae 0x117c46a44718172 0x2a6c18a445f88e2 0x624238c70b0736)) (q (w 0x11c4293448582b2 0x634298828488e3 0x86c5b5449988e2 0x112c1968b6a8937) (w 0x1264252c49b0cfe 0x1c6411483ea8933 0x20c22a82b1022a 0x270c2f28d6f047e)))))))) (q (q (q (q (q (q (q (w 0x1cec50f869f124e 0x1cd42af87a70e8a 0x223c446882308b2 0x20e04f81ab10b2) (w 0xa2c761848713b5 0x277404d81a5013e 0x1947948a7f1aae 0x1a1c2a985550a9a)) (q (w 0x142be845f10b2 0x121c70843eb8172 0x27c0858ec313b6 0x29fc6ab89dd034a) (w 0x15542a680651e52 0x696002857d0aa6 0x2e41f582cb0d0e 0x239c39d8dfc87d7))) (q (q (w 0x8fe457823f09c2 0x14ec6fe84e1115d 0x1d2c58844558a5e 0x172c2798ce688bf) (w 0x41c6dd44a98d0a 0x157c27688f30f8a 0xcf2083c8af1bfa 0x2b1c0ea8105149e)) (q (w 0x2340b081c9038a 0x1d1434f86f30562 0x1d2c25488d5020e 0x14ec13c8a971826) (w 0x14bc29f89950a7a 0x2164242839d0452 0x14466888f106e 0x2e416b85f71d86)))) (q (q (q (w 0x41e0c483eb0d0a 0x41a0b0c4f11a4d 0x41e1f58189080a 0x1a14238840507d5) (w 0x3c0c4b5448587d6 0x140409487a70936 0xac43e282d104f2 0x2164114814f055e)) (q (w 0x1b646c58680829f 0x12a443f84f28953 0x1b0c34c86df029e 0x6c408187390d82) (w 0x12140b88183031a 0x3b0c4478837169a 0x27c34282d70bee 0x141f5810714fe))) (q (q (w 0x53e0638f270172 0xb5c20286d90645 0x1882242c3eb0d0a 0x12140418b6b1b0e) (w 0x19b433986510cf2 0xff42e588af0fb6 0x265429d854109e6 0x20dc0a7852f0a7e)) (q (w 0x2e400288cd111e 0x1472041c10714fe 0x223c04183d9095e 0x20e1f585f70d0a) (w 0x26546c58ea51c29 0x4644be414f911e 0x19cc42c83530452 0xf5c1ec85cb0002))))) (q (q (q (q (w 0xb5c4478837029e 0x41c53f809f0d0a 0x3ca41f380b9000a 0xfac2fb8ec30106) (w 0x143c29f8e14829f 0x15943a587c51632 0xf9c0a784d9095e 0x223c41b80831e52)) (q (w 0x27c2fb8ec30d0a 0x141f5810714fe 0x124c0d840838172 0x1d140388927000e) (w 0x22bc2978455047e 0xf5c1ec8c0f14f6 0x1a1416b85f7119a 0xfac0838a7f013e))) (q (q (w 0x20c46a80b9000a 0xa4c33f414f9e52 0x223c41b814f132a 0x2aaa0a7c3eb0d0a) (w 0x265443f823f93fe 0x2cc0f980d2890b 0x3064138808b0086 0x15e411b8285069e)) (q (w 0x2c2a069c007042a 0x34c31085ef050a 0x13646fe40d3800e 0x94c34087450a5e) (w 0x106c06982cb0c22 0xfbc36c894109e2 0x22ec44688230272 0x41c53f809f119a)))) (q (q (q (w 0x12141eb80b9000a 0x3c9c41b888f029e 0xfac342808301c6 0x58629d816081a7) (w 0x23542fb80d300e1 0xf5c1ec8161115e 0x1a140a78083090a 0x1c641b888f07d6)) (q (w 0x1a1404180b90931 0x1642069c07107d6 0x45408789570d2a 0x9e415889330dc2) (w 0x208c02f818d073a 0x216404f88bb111a 0x2774084828a80bf 0x17c39c83ef126a))) (q (q (w 0x216411480d30a5e 0xff40b088af00e2 0x53c24283d707b2 0x29fc04f808311aa) (w 0x17dc76182d7020e 0x2e400283eb0d0a 0x1e9a02fc88f106e 0xb543e2886f048a)) (q (w 0x279c14582cb05a6 0x20e635801e80e3 0xf5c08481190f8a 0xf5c04140b9866a) (w 0x14ec41088ae8107 0x29ec02f88d10a5e 0x34e1ec83d70976 0x92c1b08a6b1ab9)))))) (q (q (q (q (q (w 0x27742d985c511aa 0x20dc2be80830b5a 0xfc419a805f11a2 0x23ec37f80d31d86) (w 0x1b0447382230452 0x2e446881b300e2 0x22a038c83700be 0x27c03840838532)) (q (w 0x9fc15b8b5080e3 0x25ac2fa806e8173 0xed2069cd050936 0x1a5a083c3f9010a) (w 0xf5c05c808b08ea 0x79405cc2b704fe 0x34c15b8c65020e 0x10b404887a7009e))) (q (q (w 0xf5c003805f0d0e 0x1c400283350356 0x60c05c40d3811a 0xe6c1cc80a7009e) (w 0xd6c63d83030f4e 0x17c4688f27074e 0x277408481ab000e 0xb2c1fc8bec8173)) (q (w 0x118c2ed86090c06 0x2e402288af191e 0x1b0c4f9895d0d0e 0x277408480d30366) (w 0x2344466883718d6 0xcd40d583d700be 0x2e62c78071000a 0x34e632849b0be9)))) (q (q (q (w 0x21451f8b8d0cf9 0xcd405c801e810b 0x2e46978ec28173 0x1419a857d003e) (w 0x1dbc255407180e2 0x2e6004800708c6 0x22bc08c88d10a5e 0x1c425d83d90892)) (q (w 0xf5c53d805f07ae 0x1c61ec80710976 0x2b3c76185e11619 0x14c02183e307e2) (w 0x6c43e2823d011a 0x5c4082810b000a 0x12ac23180b90632 0x234445d888d1046))) (q (q (w 0x3c9c004800700be 0x22bc270852f01c6 0x1d243a289270a76 0x235479484550e76) (w 0xf6444783d70002 0x29ec466807110b2 0x1e9a000c3d907ae 0x10c76180a719ae)) (q (w 0x23442be823d1a5e 0x16b205cc13900be 0x1424f8ec30486 0x22bc793836b0172) (w 0x13c420e88d501c6 0x31744ee84d909e6 0xfbc09c8c6b0db2 0x15f403888590002))))) (q (q (q (q (w 0x17c468888f106e 0x297c5d4400187ae 0x4cc0e480ad0956 0x1c60c48009000e) (w 0xe6c142821b0629 0x12aa05cc009000e 0x1c41ce80b919be 0xf6400087fb0312)) (q (w 0x24003805f106e 0x17c06986808003 0x223c41b8001132a 0x20dc0008d0e80e3) (w 0x1c408acaf5111e 0x223c41b8001132a 0x62405c839c829f 0x17cc14284a48173))) (q (q (w 0x265400380710d02 0x1c644788370002 0xe6a026c04d0f4d 0x10fc33d8009187a) (w 0x20dc00089950a52 0x43c3c84161911e 0x6bc0d882dd05b2 0x1df438389270762)) (q (w 0x19fc5f6863f0cba 0x2d3446a835d1ad2 0x22ec4468823062e 0x265400d805f11a2) (w 0x216444788370002 0x62453f817100e2 0x195433f401b9e4e 0x20dc000810f932a)))) (q (q (q (w 0x58400d83dd111e 0x1d9c73b87a68497 0xa842228603019a 0x305c1b386810bd2) (w 0x174c137866504ea 0x5c400388d10b66 0x30430442759ad2 0x30416f804c8183)) (q (w 0x286458088af08c6 0xadc2f482a1088a 0x1c5b58681057e 0x92c33f868704ea) (w 0x265402f88d10036 0x53c44788370002 0x62453f818300e2 0xfe200dcf2702c2))) (q (q (w 0x50a026c687056e 0x1d9c38a8c93124e 0x2b8427584e9076a 0x19545f68b23065e) (w 0xe64231804d11aa 0x17a431f8c3d115e 0x35a4340867f008a 0x29fc3ed801b0752)) (q (w 0x10bc0b081890306 0x22ec446882307ba 0x2654004805f11a2 0x216444788370002) (w 0x53c11f8071029e 0x223c41b8001132a 0x223c1ee810e8037 0x25aa022cce1060e))))))) (q (q (q (q (q (q (w 0xc1c022837d18e2 0x1c09c8ce10406 0x223c41b8001132a 0x44ca81150036) (w 0xe52022c88f106e 0x241f08aab0912 0x223c41b8001132a 0x19ac1a74045808a)) (q (w 0x17f4572824307e6 0x1022026c1390d0e 0x1342374071813e 0x44ca805f0afa) (w 0x11400d888f106e 0x1af42348a7e809b 0x1c468842d1556 0x3c9c1f08045000a))) (q (q (w 0x26540268b6d01c6 0x17c41b888f0002 0x62c41e40018036 0x1a1a022c7390037) (w 0x3060c6804d880a 0x1ce2022c001008a 0x62c191410f85ae 0x50e62f8930822b)) (q (w 0x53e61e870f0629 0x53c00081150735 0x43c02f8045001e 0x2dc1cd40018002) (w 0x36f45f34045873a 0x62c4728c3d138e 0x30c679804502e2 0x118c342888f106e)))) (q (q (q (w 0x46402f88d1115e 0x29fc2a6801510b2 0x42a98f290aaa 0x1946ab8916808b) (w 0x216408c8045000a 0x3ca402f88d1002a 0x22bc2aa8a7f0aa6 0x692022c0010a9a)) (q (w 0x17c468800505a6 0x11479380010d0a 0x1a2476a8e08816f 0x320c04b82a701c2) (w 0x249c379898517a2 0x2b7c3a2873b07d2 0x223441185611332 0x37a070c1191176))) (q (q (w 0xa9c704833f06aa 0x1bcc5e88097013a 0x180a087c119124e 0x2f3c2d98141086e) (w 0x13641a983550ce6 0x3b0c6d08d5e822b 0x25ac1c68d310ce6 0x1d9c2af811501da)) (q (w 0x208c2be87250e8a 0x46444788bb111a 0x1ba426c82df0f4e 0x38427088d51aae) (w 0xacc42c82dd05b2 0x118c0228f27016e 0x155453f805f11a2 0x22bc2a98f290d0a))))) (q (q (q (q (w 0x2c1a070c0010a9a 0x22340708927021e 0x3c9c2a98f290d0a 0x21642aa8a7f008a) (w 0x38600080b70566 0x25ac19f82e91b05 0x235466680df01ba 0x25c04e81710f4e)) (q (w 0x36a41ae8355011a 0x1bcc1d88bd1160e 0x17c4468707124e 0x4640228f270d0a) (w 0x29fc05b82b310b2 0x42a98f290aaa 0x118c07081a701c2 0x2344000854d115e))) (q (q (w 0x2bd4224400180be 0x1162a6853b0d02 0x11445584631ca5 0x19dc4658cf30c9e) (w 0x1d9c3a284bb0002 0xf9c2d38ec280bf 0x100408584c307c6 0x29ec342818113ba)) (q (w 0x1a0433f85ed0c9e 0x19dc44388370afa 0x2de2e684bb0002 0x13643d182fd1c1d) (w 0x157c2ae845908ca 0x156405b85cd0a5e 0x1d1439980010cee 0x14340f78d9281bf)))) (q (q (q (w 0x17345fa856d0a06 0x11b45308b7281c3 0x433b8887106e 0x60c212410f8a9a) (w 0x15b40708a6117fa 0x22ac2a6853b021e 0x20dc6f8805f01be 0xea40008677110e)) (q (w 0x193c022405f8356 0x193c6954045951e 0x2b2c46540df87b2 0x38633f8bc70a5e) (w 0x172c31082f70f45 0x157c465845908ca 0x14bc4ca86791596 0x2b24465410f910e))) (q (q (w 0x43c34085e90bde 0x20dc02288ab01c2 0x1d1425d80010cee 0x13641c240e18ece) (w 0x22ac546855d0f82 0x11429789950b96 0x17c5a6865101ba 0x19dc443883701c2)) (q (w 0x17e3a284bb0002 0x22ac08ac52f1db9 0x433b8a8f0cfe 0x53e178861e8283) (w 0x1f04149868500ca 0xdac2d988cb0f46 0x116423184650a5e 0x15842ae865f0cb6)))))) (q (q (q (q (q (w 0x1d1425d855909c2 0x433b88cf0efa 0x2bd42fa41618c7e 0x153429d86810526) (w 0x12ec0a081611156 0x433b88cf0e8a 0x14ec2478a828303 0x86c45586550a9a)) (q (w 0x233c0a0818102c2 0x1d14000867700be 0x69618c800480bf 0x3b0c340894d0a5e) (w 0x18242d985b50bd2 0x206c459857d0c16 0x69e0008677110a 0x31e40828de31d85))) (q (q (w 0x2220f7c8370366 0x307c77d82831b6a 0x7bc04680910f46 0x69c46585310bf2) (w 0xd4c4938887106e 0x206c442815d000a 0x21541b587c11166 0x433b88cf06ba)) (q (w 0x270c02f87070762 0x22639f89f30e76 0x3b0c2d983e70c59 0x17e417889e10c3e) (w 0x118c23288cb0f46 0x26143a4808908b2 0x57400283530e76 0x1384459881b110a)))) (q (q (q (w 0x19dc467835d10aa 0x17c38383b10002 0x32944f7812e8113 0x1e8c2fc82f1125a) (w 0x158423184651196 0xd4c44384e10112 0x206c442815d000a 0x21541b587c11166)) (q (w 0x1c1c1d888cf06ba 0x226000867700be 0x119c59e809119c9 0xa4c3d187d71196) (w 0x2a3c0248b9d03be 0x224455854d0a76 0x20dc467836b0f82 0x12ec0008677110e))) (q (q (w 0xebc1d886af124e 0x182044c05f0e0e 0x2f406d8117032a 0x18659e80911b52) (w 0x21541ce82830405 0x6cc5e88171020a 0x433b88870362 0x36e2028efa817b)) (q (w 0x35476b86891e7d 0x37c412780db062a 0x5c41ce839b04fe 0x19dc442881b1166) (w 0x27404b808d0002 0x80c1188a6881b7 0x2154082812f869e 0x2f406d8b07035e))))) (q (q (q (q (w 0xc7c06e80610f46 0xec41d7800506a6 0x1c1c49386af02ba 0x206c459883700be) (w 0x433b8887110a 0xbb43e683f8817b 0x27c04880050f46 0x1206dc0010cee)) (q (w 0x1f341a186870572 0x37c2036c01500da 0x249c00280e11b7a 0x4645e882791b8e) (w 0x36c036885516d6 0x21ac02280dd1156 0x12ec0008677017a 0x13645f1840080db))) (q (q (w 0x1cec63c85611d86 0x2f4436188e712ba 0x433b88ab0976 0x34c2178066817b) (w 0x14bc5f186811d86 0x158456584d90802 0x239c396895d0e76 0x221440d86c10d86)) (q (w 0x12ec02288ab1196 0x19dc5b5827f1be2 0x28c2033c0dd0002 0x1a2434783550746) (w 0xc0c18a80d51dae 0x19c58381710736 0x37c405e8097013a 0x3c9c13f82dd05b2)))) (q (q (q (w 0x206c45983f916d6 0x1b416588cb110a 0x46406e84bb008a 0x19e000867710aa) (w 0x21ac20082450f45 0x14169891705aa 0x232c42a811900ce 0x114455806d0596)) (q (w 0x19e00086770976 0x10141cc81e102d5 0x174c653827f00ae 0x433b88871be2) (w 0x641a5405793c2 0x37402b82310baa 0x27aa02bc37f0ce6 0x15c0818183125a))) (q (q (w 0x3b0c1f3899909b2 0x37c1bf89e113de 0x12ec02288ab01ba 0x433b8837110e) (w 0x101460e89ea80af 0x2b7c1f381711d86 0x15c4ee84011af2 0x221c25d80451156)) (q (w 0xb7c3d182d3000a 0xb2c03387cd1e4e 0x433b806d1196 0x1f041bf812e80af) (w 0x1402b81050216 0x19c3e68f2705a6 0x19dc4658887106e 0x15e03682cb0002))))))))) (q (q (q (q (q (q (q (q (w 0x3b0a033c3410695 0x624255406d8aca 0x29943138e1914fe 0x25e4ee80011e52) (w 0x62409281cf0385 0x1b041b58b64813b 0x41409381af13ba 0x233c31f832f0692)) (q (w 0x29fc0b880dd19e6 0x3384794823d0312 0x62c3b1821b0896 0x433b839b031a) (w 0x28e41b58774817b 0x5c4000867713ba 0x36e794818914fe 0x86c2258e4d0179))) (q (q (w 0x8dc1bd8348817b 0x10e44ca40e1824e 0x1a0451f83310a7e 0x3846f88a19128e) (w 0x60c1cc8887024e 0xe6c0c6818b0ec6 0x1004121806c81c3 0x147c52d83511e52)) (q (w 0x1a04002853f0a76 0xe646f88a1904fe 0x29fc0c6818b0ec6 0x3844ee839b0312) (w 0x1b641b80010cee 0x112c09880db119d 0x1b410a823719fe 0x62c3b18399110e)))) (q (q (q (w 0x2f4070839b031a 0x1b641b80010cee 0x4be0a5819b0759 0x22ac2008353151a) (w 0x1bfc39d804500ce 0x1b0447388cf0d66 0xf40d78f2901b6 0x277403681050272)) (q (w 0x29fc3eb80bd01c2 0x6240c1818d0ec6 0x20dc1cd81710316 0x101201ec0010cee) (w 0x64467868701b6 0xf400086770272 0x2ae45dd84cc8033 0x28fc02680db198e))) (q (q (w 0x433b8837119e 0x1b600c803d060e 0x1b6205ec53f17f1 0x19a06dc3e109e6) (w 0x36a070c23706fa 0x36e06f80bd18e2 0x4bc1008363045d 0x1bfc39d83ff151a)) (q (w 0x239c5628adf0d66 0x2a8c45584010d82 0x36c79480450216 0x1f5c0708df1050e) (w 0x5c40c4818314fe 0x640368687080a 0x206c459883713ba 0x433b8887110a))))) (q (q (q (q (w 0x31c200cc03d060e 0x37c412182670a7e 0x37c07080670406 0x49c0038307110e) (w 0x244c2da862480db 0x90c2988ec31196 0x15e41a78df10446 0x433b88cf024e)) (q (w 0xd4c0368a5311f6 0x20dc00086770032 0x7d2085c03d060e 0x28b40b581690096) (w 0x42c39e81410972 0x20dc1a9806d119e 0xc1c1d480010cee 0x3ca400c8127007a))) (q (q (w 0x12c066410b8e8e 0x2ec04684590f46 0xec40d885610596 0x2ee38086c10e7a) (w 0x10c04a823d0009 0xa3412d808d041a 0x249c1d883ad0362 0xf8c08880530e0e)) (q (w 0x12fc54e89950e8a 0x189c321867f0282 0x1cb432f86630c7e 0x28fc15080bb11f6) (w 0x206c4598837119e 0x433b8887110a 0x1b204ac127000e 0x42c04a806d86fe)))) (q (q (q (w 0x433b88371156 0x1340b88019060e 0x6ac3a38f29007a 0x2ee3b48d1c812b) (w 0x1a04547804515ea 0x19dc44380950a76 0x2ea04ac03d0002 0x1a0454780451612)) (q (w 0x433b88870a76 0x11604a84d9007a 0x22ac270806d119d 0x19dc41b8095008a) (w 0x3ca400c803d0002 0x37c406d8ab8808b 0x11405e85790cfe 0x49c026818914fe))) (q (q (w 0x19dc44388370032 0x6601e83070002 0xc3c00c80c10ec5 0x660008677007a) (w 0x17f46f8818d0d99 0xae413184050036 0x31c3e6868701ba 0x19dc44380e30686)) (q (w 0x64793403d8002 0x11744674019807a 0x13e401ec9dd180e 0x6442a84d909f6) (w 0x433b81710752 0x34a022c18914fe 0x2c2468e84891a4e 0x221c3408019008a)))))) (q (q (q (q (q (w 0x11641b80010cee 0x11451b8af51a39 0x433b818b110e 0x2aaa022c67f0d02) (w 0x1a040c58a3715ea 0x13d401e404d8cfe 0x221c41b84d909fa 0x5c41d4801910aa)) (q (w 0x62453f80010cee 0x4a416d403d809a 0x1954505832f0f82 0x12036c63f119e) (w 0x39341a980959186 0x6442a8c6b0daa 0x221c24483e1170e 0x15f441b80010cee))) (q (q (w 0x1f0408282da8177 0x1df44938bb1035e 0x2ec32a806d065e 0x37a424483e1007a) (w 0x6442a8887106e 0x62c0c6876302e2 0xcc4340818914fe 0x11445581830cfe)) (q (w 0xf602680010cee 0xf84635804f0d2d 0x13660b8af30912 0x1a0400c803d01a5) (w 0x33402581f2807b 0x2a1c59e404b819e 0x1a1a05dc2df00db 0x1e8c053804b056e)))) (q (q (q (w 0xe6422584630176 0x17cc22285ed1196 0x30f402288ab007a 0x1a0433f85e90542) (w 0x1d8c0b883a90032 0x19dc0c1818b031a 0xf60c48a7f0002 0x14fc00c85ff01a5)) (q (w 0xfbc2104045807a 0x17c2ae801f09b2 0xbc4002815d0e8a 0x206c45982cb0c2e) (w 0x13c0008677110a 0x16cc37c8f28817b 0x157426c842109a2 0x1b044738a530e76))) (q (q (w 0xdc76181b1000a 0x2b9c04680a70076 0x2f1c39a80bd025a 0x215402780451196) (w 0x1d8c0b883a90032 0x62453f818b031a 0x20dc4ca853f0a5e 0x22ac28f853d110e)) (q (w 0x19e400086770a76 0x29fc0b88c4f007a 0x14ec455852f0312 0x1160008677007a) (w 0x1f0400f83ef13f9 0x221c08281090232 0x199c0b540bd90aa 0x13442008053010a))))) (q (q (q (q (w 0x1972029c4d90cfa 0x232c2e588cf06ba 0xc421085b308c6 0xcc431f885500a6) (w 0xa3c22c80450cfa 0x157426c86c111f6 0x2f40d788e70e76 0x14fc44389950a3e)) (q (w 0x640c5818d0ec6 0x29fc0c18171106e 0x14ec455852f0312 0x14e0008677007a) (w 0xb2c087812d03e9 0x100402f816102ce 0xfbc01a803b1e52 0x157426c8053007e))) (q (q (w 0x239c49384590e76 0xcc405e81af051e 0x147c45580450cfa 0x14bc29f89950a76) (w 0x63453f8763007a 0x5c40c581890306 0x433b8887106e 0x12aa01ec3a90032)) (q (w 0x1354004800707de 0x2e44614045932a 0x13d46038e4d000a 0x232c5c3804509e6) (w 0x6442a857d08c6 0x20dc4ca853f0752 0x19dc29d88ab110e 0xf400484ab0002)))) (q (q (q (w 0x337c5e04053800e 0x33ca042c0b900bf 0xe6c13f8c3d1c9a 0x6401e8009073a) (w 0x1f0427a80448173 0x2e40028d6f0212 0x14c2af8745124e 0x14bc42a8887106e)) (q (w 0x19dc29d88ab0a7e 0x12ac0428a7f0002 0x6401e80070012 0x2e1c7268094808b) (w 0x19dc00c88550afa 0x20c1ce40538002 0x302c3d182cb009a 0x14c465846318f6))) (q (q (w 0x131c09489dd06b6 0x21453f8045020a 0x6442a84ab184a 0x265429f803d0752) (w 0x14ec4558887106e 0x1c00086770a82 0x30f433e40458012 0x1d8a026c39b01a6)) (q (w 0x14e602839b1982 0x2772041c03d0735 0x255c04e855d09da 0x27c37887a314fe) (w 0xe24376893f05a2 0xc0c29d88ab0a5e 0x3b0c114839d04f2 0x14fc54b83d5170e))))))) (q (q (q (q (q (q (w 0x221c41b89950ec6 0xc5410d8c3d19e6 0x142be82d70106 0x215401e804500a6) (w 0x14e00086770032 0x14c46784f30da9 0x33cc54b83d51662 0xc5461e821b0652)) (q (w 0x11416b87630106 0x19dc44388370a7e 0x11c401e80190002 0x149a01ec019007a) (w 0x2f9a022c39b0382 0x6341428dbd1c9a 0x2dac14d8a19008a 0x119c03640458d02))) (q (q (w 0xb2c1768a7f0f46 0xed40b881891196 0xcbc1cd844b137a 0x17a4022821b065a) (w 0x6441b86810cfe 0x433b803d10d6 0x25c20884d0808b 0x187c684866906a6)) (q (w 0x17fc4de8d6505de 0x21ac33c80d31986 0x23ec1478459007a 0x157426c86c10e5a) (w 0x2f40d788e70e76 0x14fc44389950a3e 0x640c5818d0ec6 0x62453f8171106e)))) (q (q (q (w 0x11429d88ab0a5e 0x1f72029c0010cee 0x14c08382ef05da 0xf443583990896) (w 0x265428f80bd051e 0x6343b1853f110e 0x14bc41b80190316 0x14ec455818914fe)) (q (w 0x5c40008677008a 0xed417f8d6080a7 0x14c61e83290e1e 0x29fc3b180bd051e) (w 0x62c0c4818d0a3e 0xf4435801902e2 0x20dc4ca853f0a5e 0x11429d88ab110e))) (q (q (w 0x1b610d80010cee 0x3b0c232811f1251 0x1e8c22f8005170e 0x13416582ff1ca2) (w 0x280c13c830b076a 0x15f4036839d0736 0xf4435801910aa 0x20dc4ca853f0a5e)) (q (w 0x14ec455853d110e 0x1360008677008a 0xc54007842d1969 0x64022853f0736) (w 0x345c147406d809a 0x1d8c02980bd163e 0x63428f839714fe 0x1b40b8818b0312))))) (q (q (q (q (w 0x14ec455804d16d6 0x114297853f132a 0x20dc00c803d10d6 0x660008677110e) (w 0x19a401ec46300ad 0x3b943638657018e 0x155453f85531e52 0x19dc00c854d1156)) (q (w 0xe5c79040458002 0x233a026ca9b062a 0x5c402b8adf09c2 0x10fc1bb804d0736) (w 0x232c06984630a7e 0x215408c854d1156 0x155453f80010cee 0x14e00c85531e52))) (q (q (w 0x5c41a982ab13b9 0x112c1cd89bd1aca 0x154c7948685110e 0x2c7c00c855514fe) (w 0x433b85ff0cd2 0x134007842c80db 0x1361bb8a9b062a 0xcec00283531379)) (q (w 0x1d1449386f31ade 0xc0c02686790282 0x17fc2f6866900da 0x215408c804500a6) (w 0x155453f80010cee 0x11600c85531e52 0x195c1ae881d0301 0x154c79488550232)))) (q (q (q (w 0x433b80451e4e 0x1b600c855514fe 0x172c6f883290cdd 0x19e403688cf00aa) (w 0x20dc181804d132a 0x640008677110e 0x13602985ef0bda 0x1cb45a680b71be1)) (q (w 0x2c1c10986c1119e 0x1341cd81710a36 0x154c79480530bde 0x11479388551156) (w 0x29fc00086770a9a 0x13ba022c0190aaa 0x1a143688c731a22 0x232a026c54d0aa6))) (q (q (w 0x1b1c1ce804d007a 0x265429e851b065a 0xf6340867d1dca 0x3ca44438837008a) (w 0x22ac2aa8a7f0aa6 0x433b80190a9a 0x221c41b803c808b 0x153445585531e52)) (q (w 0x155453f80010cee 0x329c002403d8032 0x2f9c0448ddf05a6 0x221c465846300ae) (w 0x22ac2a98f290d0a 0x153402280151e4e 0x155453f80010cee 0x37cc032404d8032)))))) (q (q (q (q (q (w 0x35e44cc87c1020a 0x155453f854d1156 0x37c446e8ec307ce 0x433b803d0bde) (w 0x3ca4026857d008a 0x12029c0190aa6 0x9cc5a2834f1422 0x14c22c861f04d2)) (q (w 0x22427089270596 0x1a1444388cf0302 0x3c9c45585531e52 0x29fc2a68045002a) (w 0x17bc6f880190aaa 0x433b803d009a 0x19c13189f080a7 0x37c1be8c4507c2))) (q (q (w 0x17b42f78df100a6 0x19dc4438837009a 0x11400c86850002 0x39bc259403d807a) (w 0xc1c1cd818b0a36 0x221c00c8045007a 0xdd2000c0010cee 0x37341a680199ae6)) (q (w 0x372c000403d8002 0x38c2a68014808b 0x17d2026c379002b 0x277c34186171a72) (w 0xa142bf81450af6 0x87c3268b9506e6 0x1c01e82170436 0x10600080390082)))) (q (q (q (w 0xadc13583470255 0x1e6c5ab878680a7 0x302c3f740558f16 0x15423382df18f6) (w 0x15b40258d490766 0x17d41eb84450a2a 0x60c0f186810542 0x17e407184830a3e)) (q (w 0xb1c6858aa5104a 0xd4c14280530af6 0x1c01e8345020a 0x4cc09380010072) (w 0x11409c804102e2 0x14c0268a6280a7 0x2862026c127007a 0x38467880538b16))) (q (q (w 0x1140008041009a 0x11604887a88083 0x64000804116a5 0x286434040198002) (w 0x95c28f858d1b96 0x62c37b8aa50c72 0x29dc1328b53031a 0x6601e80010032)) (q (w 0x15540e9853b0add 0x6c45ba8456807b 0x1ccc397892712ba 0x55c2404041897e) (w 0x2026c53b0ada 0x154c59040559cd2 0x19e323863680af 0xaa036c5550d79))))) (q (q (q (q (w 0x154c51a402b8bf2 0x2162ab8ac68107 0x2fc2044c5fb1839 0x153424040958aaa) (w 0x2762aa8c12812f 0x2cba026c54d0099 0x73c1d040b7801e 0x2f649e8af08173)) (q (w 0x42060c93d1aa5 0x160405440118442 0x33e10d8d208153 0x2ea02cc3d900b1) (w 0x24c01040bb88ce 0x34e27683268043 0xc2206dc9951c0d 0x11dc02c40df87b6))) (q (q (w 0x3862a98bfe80b3 0x15fa071c4fb0ec1 0x124462484d707e6 0x6bc00f81050aa6) (w 0x41e00c8001160e 0x1d8431d84d91485 0xe04005410b8922 0x9c787400b870e)) (q (w 0x18c7048b350cbe 0x1a340318bd0804f 0xf9c0488416821f 0x49e2a98d68823f) (w 0xc12095c12319b9 0xcec18e84a701b2 0x4341b08a1b0296 0x1ccc37986b709ce)))) (q (q (q (w 0x130206cc9850ee6 0x16d4350412d96c2 0x1c3a098c229025f 0x5fc225864d05de) (w 0xe644b683b9052e 0x1e643c041338002 0x5061e68bd719de 0x26520a2c4e11219)) (q (w 0x58c0af847f0842 0x168c4fb81eb03ce 0x35a4343844b0b3a 0x4cc00c83b50a36) (w 0x15fc1e686470736 0x193432586790282 0xe644b68001033a 0x2fa47128dac8267))) (q (q (w 0x62c07a4141852e 0x1a1c6c785af0076 0x37ac225826504e6 0x4cc340829b00a6) (w 0xf342bf8141076a 0xe641cd807b12da 0x4ce000819d0c9a 0x9c41fa80b50085)) (q (w 0x17d41da83d70016 0x17e464d82bf0466 0xa6c0298deb0896 0x148c34082050d0e) (w 0x18f406580f10796 0x25b455880190266 0x19341cc839b00f6 0x2e00084bb033a)))))))) (w 0xe7a029c43b1555 0x33c428f844718ca 0x27342bf85bf0cfe 0x4ce00089bf0c8e)))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,242),(2,1425454),(5,12953469015),(8,71939498793112199188775054),(10,16644579511),(12,1499314),(13,1499283),(14,29233222134314316329596799643072931737703702249482),(15,14362787926),(16,6510901100098929594213157218484241),(18,112163810590874),(19,4192962067565624963148821973895515243332984847),(20,100957333674372041076719688),(21,133606837969077),(28,133602944868487),(30,123709554942105),(32,549711871609806461884956925966),(34,1116971880478400527),(35,16040878255),(36,8412728729586524954769),(37,37222603098597377640277616519279640711),(38,123709018022039),(41,999920077649879243),(42,2040028),(43,133605428486346),(44,596752388456989396940082192529),(46,333304858486759446),(47,14429839519),(48,47525417880148683497959840170805288977),(50,123160269013145),(51,136905506963666),(52,106115288473745),(54,14765605023),(55,15839174826),(56,801702860441378847),(64,125356406571176),(65,14765711507),(66,968361341327909006),(67,4503224825360030010990379807228056),(68,1040428282691068039),(74,13020430495),(75,15101198496),(77,963870386419859479),(78,14094516383),(84,277330306866150144393750085666),(89,95668115996815),(90,963870386419859607),(91,14899404947),(92,999895335215243409),(93,4169450585154323169297),(94,8486502191785355919560),(95,15237447501882203758617),(96,8597218688323234226386),(97,1071963376895516845),(98,86744892178375571109584952),(99,16712081601),(100,111230030706492458335535158),(101,133605831188658),(103,12416622766),(104,1080987065535692881),(105,20106885910746344471050343242298236950),(107,86448526675474818955157523),(108,12655011432797665943577),(109,564567761045655354814679474190),(110,16712073397),(111,999917328266371207),(112,73450766964290252902662348),(113,1094498418938814599),(115,115459056443467),(118,4827693859301228123093320419500054),(120,133605830647955),(122,873791246241448070),(125,14966702233),(126,4827778051919133511180022975946918),(127,136905507078316),(131,10552339325116261589018),(133,113647993129766750744682552),(135,47521665582370969321846107249393680390),(138,1585388572990251095),(142,1004408831453962393),(143,3800421137435416846353),(144,7932973744041330139274),(147,15503909039),(149,8191142586083341181063),(150,66495384587235043788128278),(151,36574175471421784959795225),(152,36574175471421784959868953),(153,136903694901426),(155,131956428898385),(158,1099011914909606109),(159,1026919683100868776),(161,34154552733074675485499430),(162,4464634536726975143992),(164,164715609380843958333816125575734799646738),(167,8892402627796626956433),(168,133605831205045),(172,14765670559),(173,1085494517749383337),(174,1072086299601892661888882589727),(178,86744597003439445391958033),(183,1026944423119028383),(185,1020135438933372122259253633049),(186,13578388967447981326353),(187,4206235996806088712202),(188,968389930576674995),(189,1121498024256086189),(190,71939572589096243238879400),(191,1026926829993549984),(194,1080951332146298992),(195,74961665741166887163854992),(199,1026944423118971025),(203,16107610291),(204,97868280184971),(206,16376553650),(209,16308936882),(210,3529419075710993722792431910666271),(212,122607224742041),(218,1396209346664513558),(221,1072128616654577519648196214806),(222,1117015313335722073),(223,1990837),(227,1585320400987488281),(229,960738189015586725194300145681),(230,1237139),(237,8855450571410420662287),(242,14899822749),(244,68917073752787108832157841),(252,133605092925618),(255,26296165934664916056399886),(258,873792345753075846),(259,873796743799586950),(260,124804368777350),(261,15906463915),(263,9150454355355659141272),(264,9150666047630171045977),(268,1504264402646474766),(277,2089335797133173826439968242941962),(278,10847144907794660253702),(284,569520125813091461545520201742),(291,1035927981531660455),(292,34155991790799201516257294),(294,1035927981531652230),(297,8782530966338704686193726175043598),(298,297137347494756763937762803746),(299,16309305525),(300,767590530032437710360200798258),(302,1117025764602486956),(303,819734300642762767),(310,869292046472192081),(317,2170465435547780508135207559380998),(318,1693481561117065272),(322,95669055742090),(327,3579082725447916797974),(328,9150593966943838666809),(330,9150269686871960772624),(336,130302598029450),(340,8412548558112096051354),(346,12617969311017995788313),(350,123709958013130),(353,12618009843414642122777),(354,4169450593403546238990),(359,7564079388915934544008),(396,2292159902540341457798651953037343),(400,1950157048700657686),(405,116560246309013),(411,136905507078321),(438,1013431976714764493),(439,8965941872572694085766),(440,2398324453952106733582),(452,4464404830053416173606),(469,206716307021912),(477,869295894964723857),(487,11745337483),(488,14794739153262386675778),(495,233651590217742),(498,4103500470843171170172291728889250162424479778),(506,126458200129735),(507,117661167575174),(509,126458200121478),(513,2398328957002448101393),(516,6567549832735775514638),(523,3210102802481504575502),(524,72846193157825370428661928),(532,176476985540622),(534,13691871370),(536,9187573048773214306472),(537,1080950778497736734),(549,11946803372),(551,67102836166825372690341910),(557,91282754682837882812882986),(560,8744783628215225221314),(569,8265136729060818485392),(572,32342344739402380971728910),(573,36835720118286),(574,515036255499018370953050669192),(579,1071983720074371111),(581,122060556353675),(583,15101173933),(590,16376389805),(593,113652751966364216383176756),(600,120960709181644),(604,134702188167317),(631,1026919682966642856),(632,8412728726839155589314),(633,9187505488733838868674),(634,8412692696941886718105),(642,1080963428250927248),(677,8523413698179507732623),(685,1585381974309830744),(689,4169401058205087760431),(690,3800425643783286415385),(691,1949855),(697,8412728726287990120593),(698,1008905284121591904),(703,1884387),(708,133606300901530),(719,122601989398551),(720,1094496769671291015),(724,614090803558139192279955792038),(731,508960090112966670),(733,13282160193960348811304),(755,66800826302568819349110920),(760,1504261104782893070),(762,131957301805228),(802,1585333595798208537),(809,11142342353119804121105),(836,14351864145614343323654),(837,1860017436120989718),(838,19948530528354027813552134),(840,282280554021248159845097685010),(841,14942159955973048975366),(844,3449143),(846,133606770385068),(847,3547439),(848,4464580488031405129753),(852,1116971880478531599),(855,3547409),(857,3449113),(858,3514649),(859,3547417),(861,188030850195478),(863,1441187618644992029),(866,3514655),(868,14499591230488700059682),(871,14499591248083033849922),(877,12322934004626560786446),(879,3481903),(882,1458333),(885,170980568432728),(889,3547447),(890,1914086472320417806),(892,13208337187767973240879),(894,113643491624268673533354039),(899,3547457),(900,3219829),(902,1949911),(904,711649014735487006),(909,1504246260704862239),(912,360328654200455182),(913,3514703),(915,9187577550176100221080),(916,1441218405574451217),(917,36574286196931021798826006),(918,3449175),(920,3514711),(922,8892357580805304238225),(923,8523395679382683197575),(928,4169450602750603173935),(929,1080944184179867760),(932,3383655),(934,3481959),(939,193528878342224),(941,1540287703315832854),(942,1116972981198831736),(944,133605160050823),(948,136355885244595),(955,20106601897586841678289148997976522786),(962,1121528809910419486),(966,1080962878159519856),(975,1080990361923018823),(982,873782999904239750),(990,1080969473349263407),(998,136902151168176),(1008,9150593986187239162008),(1026,819735405792378934),(1028,864771402066083904),(1029,14765629643),(1030,122060556353741),(1034,1008886590141939808),(1035,123709958013133),(1040,4169401060402902851606),(1044,333304857412976654),(1086,16175128798),(1087,16175038669),(1114,131951798304880),(1131,133605160050886),(1133,864786793550454801),(1135,1504264404458881094),(1136,1026942225639678146),(1139,3383583),(1141,2398346975798534291481),(1142,132504104575136),(1143,9150621011627119288416),(1147,2398328957551734112270),(1148,1458203),(1149,3449209),(1152,9150593986187708997784),(1153,16309280979),(1155,3383599),(1158,4464634536726975152184),(1160,4464634536726706651192),(1162,97859756482591),(1163,4169401058203879596054),(1164,1697887849535651862),(1166,36573843430029008950460454),(1167,8855148803293056737310),(1168,1026940026280878283),(1169,134156593627341),(1170,122059884830874),(1171,3547423),(1173,136905506963679),(1176,1441214007528063023),(1177,1734183115005848895502),(1180,1094481374092542086),(1182,122060287959235),(1183,11437526296992653131814),(1185,1771099123350428139534),(1186,1288059732078305294),(1187,16375980203),(1188,121508920557632),(1191,136905506832562),(1192,2398346971950243561486),(1193,106115288629401),(1194,963850593868234838),(1195,3514721),(1196,4169401060404111015983),(1198,3481935),(1199,2951812344557387202574),(1200,255041945181136770822800809998),(1201,157786428899408),(1202,1071952930192629899),(1203,120959232483488),(1206,229),(1207,14899970243),(1208,3383607),(1209,36574286156372784414244886),(1210,4464634531777360658488),(1213,1544765462205054998),(1214,2066283060076048801814),(1215,1876188),(1216,2810143),(1217,3247018808625449877526),(1218,3383639),(1219,3088727),(1220,2547999),(1221,711652309847171095),(1222,1292563332980850710),(1223,2810191),(1224,106114617548960),(1226,125359158264002),(1227,9150593984536427307062),(1228,3579064714900986707990),(1229,9150593972441799458873),(1230,1392779),(1231,31133086873863885886242833),(1234,136905506881720),(1235,106115221569709),(1237,16309330098),(1238,1458315),(1239,1116980129165262968),(1240,13023883245182758805518),(1241,122056462221454),(1244,999895335215218827),(1245,122060220686486),(1246,132504104665263),(1247,136905506963634),(1249,3383631),(1250,436897547735875598),(1251,122607627550888),(1252,8855504605810728960144),(1254,136905507012824),(1256,8855148803289835233310),(1257,1085494517078286505),(1258,2941271),(1259,123708011643033),(1260,16376553667),(1261,3247018808625449869326),(1265,2398328957551734079502),(1266,1071953480082661515),(1267,1771099121151404851214),(1273,3481969),(1274,1085497268139065425),(1275,1116994424628682904),(1280,417835),(1284,2028404384168011861222355525255174),(1285,13872496542762679066649),(1286,131957436235823),(1287,1116998267818156087),(1289,1116976274834137143),(1293,13872496542762075086873),(1294,13208332681418425950255),(1295,436899746356256785),(1298,1802357),(1299,7084261359569871495198),(1300,1116999922856960055),(1301,8412715212191110332610),(1303,1445686270402904086),(1304,2398346976349900914710),(1305,12323424961311871205390),(1309,111225640025575111036100625),(1310,1085497268072218825),(1314,8264825944947636494359),(1316,16174653557),(1317,1026919682631073959),(1320,133605092835482),(1321,3449191),(1322,8412728729038313152706),(1324,999917328870465671),(1325,68916963067816319242567830),(1326,1103501219409182857),(1331,8486466127797655748697),(1335,614090802155988457352766619792),(1337,614085967522769794793001386134),(1340,133602945089690),(1342,13023865240132715405329),(1346,1094496769738989718),(1348,1094498969164882074),(1351,1999073),(1352,136905573990569),(1353,999917328870744214),(1354,2398328961401300058134),(1356,6715398548333900587023),(1357,14765433011),(1358,3247018815222519644182),(1360,122059885224090),(1361,1288077324264357913),(1362,133605831098551),(1364,1085497268072161446),(1365,122060556353740),(1366,2066283061724846407694),(1367,596759038729620380977033912376),(1368,1458335),(1369,4169401060405654667334),(1371,8412728726838417309849),(1375,157786428866640),(1376,3579064711049407315982),(1377,436897544447148049),(1380,1657386792527863856),(1381,193521630584924),(1382,194069171617862),(1383,436897547735875654),(1384,26599578080273431238426646),(1389,2066283061724846440470),(1390,4464503924087350042638),(1391,3579064711049407315990),(1392,1657386792527921249),(1393,3247018808627060531226),(1396,36573585126071831024336951),(1397,11142545068429752524842),(1404,1950088878576943126),(1407,193528609906780),(1410,1540287703315832914),(1411,1288077325875011610),(1414,13208413754460270772294),(1417,122060556312715),(1419,616567892931446430686386995394),(1420,9187505488733100589209),(1422,9187573053174482272450),(1427,184174707966032),(1428,436899746759131150),(1429,436899746356125713),(1432,122059885199499),(1434,11437373169657520209951),(1435,16309387477),(1436,12322934004627232448586),(1437,1949921),(1438,157232243359761),(1441,1998941),(1443,1657386792527601681),(1446,16711909557),(1447,13577312603837364265008),(1449,16308953242),(1452,12618009843415447429145),(1454,1292654047455281208),(1455,1855604000876593208),(1456,1544855626588028984),(1460,497712046973484638866670493838),(1461,133053122248874),(1463,710650429112027053534472577049),(1464,999887088877944855),(1468,4169432579004432842800),(1472,123708011552928),(1473,297137347494716228791800496162),(1475,1085494518957662409),(1476,132504104468625),(1477,1085498367919333552),(1479,8892402627796627103889),(1480,819754099772031030),(1481,133605831139541),(1483,13577312604388260847663),(1484,87971601793166),(1488,1504255606821888014),(1490,12322888965331752198158),(1493,8855473062466562695215),(1494,6715326495144419672203),(1496,1288059732078313497),(1498,238054401105946),(1499,133605629853907),(1500,4169432579004432842769),(1501,130307027779789),(1502,9187573048775697686722),(1504,1392799),(1505,123709823729691),(1506,1998957),(1507,16376537261),(1508,9187573055923261432008),(1509,4169450602750334599185),(1510,1117022464725639347),(1512,1288077325875011598),(1514,1026942225639629000),(1515,8892357570357997478059),(1519,508966138500882520),(1520,1585333595798167632),(1522,131957301805225),(1523,1117025764602445996),(1524,97318457401482),(1525,1094481372414820486),(1527,136902151110825),(1531,2066283061724846432270),(1536,116009685147786),(1537,8191322730068435910791),(1539,1116998272919207993),(1542,8191327264458147504329),(1544,122105197422654854925770786),(1546,569510453225942875412978065430),(1548,1392797),(1549,133605831155925),(1551,1085463728873414798),(1553,8892402596457726746766),(1554,122059884806282),(1555,5030624433294504206967720870740120),(1556,16308936874),(1557,130856917516441),(1559,16308715667),(1561,8966135533403448066102),(1562,136905506963637),(1563,1392787),(1564,1441187618577784849),(1565,8412715212190976065690),(1566,1103514961828012178),(1567,436899743470403601),(1568,4827785482278861670450123736801302),(1571,873796744135131270),(1572,133605831139506),(1573,133605831139509),(1577,71939609680754869359984774),(1581,132504104665261),(1584,1071983720074961031),(1587,1044962122311188526),(1588,963870386017198219),(1590,8486511180284925698087),(1591,73450656256797614804582554),(1594,72542264503368491418959898),(1595,86871082655759),(1597,4169256925422543880209),(1598,1008885488952279121),(1599,508960090112999438),(1601,12617969311018801094687),(1602,569507429804273955088338509838),(1605,3209985700644520189966),(1606,134156727894231),(1607,1504264404458881038),(1608,864777994169081871),(1611,2066283055127776673814),(1614,564559297937638673671957897362),(1616,71939498793112749145948328),(1617,8781523974182225133723),(1618,1071963375754666154),(1619,1071963375754666157),(1620,1035914781552861214),(1621,1085494517279613073),(1623,824256600088977543),(1624,7084337941660231131200),(1626,14899822739),(1627,1040455772025512102),(1628,1035945574924869696),(1629,1071958427885191337),(1630,16175096030),(1631,1085495067505336493),(1633,134156459008138),(1636,11807033199947460124720),(1642,193521630584920),(1649,9150620988537844391975),(1652,8486322008206566809616),(1655,16175194339),(1656,16712098028),(1657,16376529068),(1658,131953811955884),(1659,12322888965331752443921),(1662,549710667370013839713662861458),(1664,8781442908838773792903),(1665,6494042137350181625991),(1666,788223404620783751),(1667,1094500065522024602),(1670,549710667370013839715072196760),(1673,1085462078800461854),(1676,864770297587687439),(1678,1013430876531949762),(1682,1121523314097250473),(1683,596756016009306079611686912194),(1684,1094500068206264470),(1685,134155721048258),(1689,1288059733152096281),(1690,86447051359343370377756719),(1693,873794546454118534),(1694,70124486651089690659840030),(1697,9150404799260976144438),(1698,74959009283906837427200087),(1699,8855473083357954695207),(1700,1117015867252736089),(1702,5829855740962542395422),(1703,3800281511003024515097),(1704,15237722252793272983594),(1710,9150684070823364837528),(1715,873794545313308806),(1716,15503966383),(1717,1080963972637270070),(1719,157233317142550),(1725,1990869),(1726,9150454355355390812312),(1736,1116991675178483832),(1738,1932092624492609558),(1739,123709823729818),(1740,1292580927314640918),(1741,1540287703248683030),(1742,569517102317950776764696772622),(1743,1933537),(1745,616566079062971041391935086764),(1746,16175038637),(1748,157232243326993),(1751,584369360253532965990552436874),(1753,124806650757288),(1755,6161428719241707831310),(1759,13872496542763753201720),(1762,4169256927621567135761),(1763,1771099123350428106766),(1769,8560311685525890449543),(1771,235852828254296),(1772,8929224048452121755819),(1774,1771099123350428106769),(1776,7084369463005371957271),(1779,95669055742099),(1780,1085497817224151250),(1782,122608969900166),(1783,133605092581515),(1787,1026919682631098536),(1791,133606300901577),(1793,133605092892873),(1794,1504242962169978911),(1796,11437373169657520111647),(1798,107212048482320),(1800,216198623187427350),(1802,564567761414635275583008006158),(1808,34154552728568326877552662),(1817,10847144907794660253719),(1818,614090803816416128956676489358),(1829,1071953480082833423),(1830,16175055023),(1840,10884029392041627942946),(1842,123709823795354),(1844,16712098012),(1848,4464621029226963206169),(1855,136902151151776),(1857,87421510402190),(1858,1801504180029521972),(1868,7969822186296535220247),(1880,1071984270166507591),(1883,55012581810496695578968118),(1891,1771099121151404851217),(1893,3209985700644520189978),(1894,62871559003796005113151628),(1896,13208332681419566800943),(1900,9150404794861318774800),(1901,122607760752670),(1902,1585333595798208599),(1903,106394622792065170369339409),(1906,15839518898),(1907,14967087282),(1908,3210026235790281293849),(1909,75264635291046463315312792),(1910,1071952930192629902),(1912,819741997224288271),(1914,450657932477955240280648253454),(1916,1288077325338140697),(1923,1000285777286429105597358293021),(1924,8892357563211104788625),(1928,130857454854339),(1933,134156325216429),(1935,3247018815224130297870),(1945,1080969470195408960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576214 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19fc0a0c51f0735 0x5860c6819882bf 0x2c1a0b1c9030d0d 0x606493816991f2) (w 0xf9c0cac4c50e66 0x120c0b185fb1192 0x67c08141638232 0x9e40b5816d073e)) (q (w 0x25f449983911426 0x88c11d8c010066 0x234a019c007013e 0x314a081c5f70812) (w 0x232408185b10066 0x27c20b83e307ce 0x216c08c88710906 0x19343178163000a))) (q (q (w 0x216c24b848d02be 0x426c81330ffa 0xce0058ab10032 0x464081c8f91539) (w 0x643fe885b0267 0xce01984831562 0x1c6099807110ad 0x1c44228c911e3d)) (q (w 0x19fc2238cf080e3 0x58e32385c507c2 0xcc000864702bd 0x57e3428aaa8067) (w 0xa120b5c3d71555 0x26b41cc8215046a 0x57c2d7816b138e 0xf5c000863d0afe)))) (q (q (q (w 0x6920b5c40f0836 0x3b9445888d31ad2 0x14bc33c853b147a 0x209c448841502d6) (w 0x15fc326894f117e 0xf820b6c0010c7a 0x265431d864b101a 0xcc4a788c11126)) (q (w 0xba404441998002 0x82405d87a9033f 0xa140b8818b11a6 0xe6c2f485f30bda) (w 0x1a044e389ad0732 0x23041f089950332 0x2c4388ab10ffa 0x18ec325864d1126))) (q (q (w 0xcc31e857f129e 0x2f9477240bb8002 0x942954199938e 0x18ec3268198804b) (w 0x22c20d3c0010066 0x14bc29d8d69034a 0x1ff446981a71556 0x224400588711562)) (q (w 0x15fc4a788bf104e 0xf5c00080330c7a 0xb2c6db41a58176 0x145c58aa9013e) (w 0xf5c5558e4d0cf2 0x112c1f889d2834f 0x940c6818b0412 0x69c7738da51b22))))) (q (q (q (q (w 0x216c08c81a519de 0x193455887fd0032 0x18f42bf894f0c76 0x2ec1eb80010066) (w 0x14ec0a287ee8067 0x2cc02140bb8a5e 0x14540f4804d00a2 0x10ec11d85a30ada)) (q (w 0x14946d982090d0e 0x35a40c6818b07ae 0x399468e854d091e 0x2032028c57f079a) (w 0x163432583e10d0a 0x431e83cd0c76 0x170c175861a8167 0x6962f68da51b66))) (q (q (w 0x21b423188f915bd 0x1f920d3c4e1034a 0x67c3c941c1944e 0x62c6d98ac30412) (w 0xe641cd827f02e2 0x20320cfcc2b02c2 0x4641ae81a700ca 0x266c27081c1033e)) (q (w 0x15fc0058019180e 0xf84558864d00a2 0x12ec31d858d0c96 0x18f41e680330cae) (w 0x35ba0cfc0b30002 0x197c002877d124e 0x218c08c84e1034e 0xc6c05441a7908a)))) (q (q (q (w 0x197432f83ad080e 0xb3416988fb0dfe 0x322c36088e703f6 0x27c6b7897d13c6) (w 0x16cc0a441df8232 0x278c64585af01aa 0x22404683f70412 0x36cc11a82e9058e)) (q (w 0x229463d879d01da 0x12ec27082111026 0x22608c83cd0cae 0x197c06ac1810ef9) (w 0x140b081a50112 0x2262c7862303be 0x215c076c5ed155d 0x2134488845908c6))) (q (q (w 0x12ec0d38089132e 0x3b421940898cae 0x1fbc270891108b2 0x2cc0cf80890fce) (w 0x18fc005801907c2 0x18f4028857f079a 0x18ec2c6864d0c96 0x12ec55880330cae)) (q (w 0x32ac22540898002 0x10cc2328da50f16 0x2ac43f784e11222 0x1643c940b38066) (w 0x2cf40b58199138e 0xf3400c8b5d160e 0x62c10483f102e2 0x2aac0598025031a)))))) (q (q (q (q (q (w 0x192c028808907ae 0x15fc558858d0c9a 0x12ec31d863f0c7a 0x16601986570002) (w 0x90447d827d0b5d 0x352458380650d82 0x16432b84bb132e 0x14431f80190166)) (q (w 0x18ec2c6864d0c96 0x12ec55880330cae 0x8241f8817102be 0x2aac012818d0316) (w 0x431e857f07ae 0x17244e340598112 0x301c03282410b5e 0x62c10483f100b2))) (q (q (w 0x2aac0af8025031a 0x64028808907ae 0x19342c6800b1562 0x195c25d863b0c96) (w 0x431e857f0066 0xd9416680a8804b 0x200c422815d0632 0x2f441d5865b108e)) (q (w 0x1d1439e892711f6 0x7042708edd013e 0x218a028c6571336 0x2ec0a2884d03be) (w 0xff46b4800500a2 0x14bc4ca853b1dce 0xf342bf858f004a 0x18ec31f858d0c7a)))) (q (q (q (w 0x2c55880190002 0x4646cd40258066 0x1660a0802480a3 0xa342c283250eed) (w 0x27c4f181df075a 0x1bfc4be822503f6 0x22608c8d6f11ce 0x1384431854d06d9)) (q (w 0x2ce43383e109b2 0x1bcc3b9802717a1 0x2a743998985124e 0x188c42e80b30982) (w 0x128a013c1190002 0x1b5c38486cf0b02 0xf842178089045a 0xf9c128831b12fe))) (q (q (w 0x13141d883ad005a 0x1cb437f8e09166a 0x1b0447388fb0d32 0x139426e811902d2) (w 0x7a43cb402d8266 0x21dc20b854d0122 0xb41df887b0f6a 0x9c09984e709c2)) (q (w 0xf2c019800b0c46 0x4012848d0906 0x2f0c63a402780b2 0x15b469381e90876) (w 0x13644cb8d430a9a 0x12fa016c8510976 0xb632b802d16c2 0x118c044ca251221))))) (q (q (q (q (w 0x18fc22c89108167 0x248c2fb85ed155e 0x2ee42280b310ae 0x21f46b480710009) (w 0x2ec426854d00e3 0x1e4c63d88568177 0x12f42a6804910fa 0x12ec05d89971a86)) (q (w 0x214c42288510cae 0x21441f0802d07ce 0x2c5588019004e 0x123424183cb0066) (w 0x9e02c8001004a 0xf9c4298bb700e1 0x2ac40008b61097e 0x16401284830066))) (q (q (w 0x10a2016c00b0032 0x31ec04883b1097a 0x1e4c22c885705be 0x1534024856d1a4e) (w 0xb426c89971a86 0x2c25d8019108a 0x12341e580330cae 0xf6c02c8001004a)) (q (w 0x23bc108402d804e 0x88c2948d970b52 0x382432e842d02e2 0x1bcc3b98161160e) (w 0x1ccc4c28005124e 0x12ec20b84c5013e 0x16401284830cae 0xb408c802707ae)))) (q (q (q (w 0x319a038c03309c2 0x218c10888ef03be 0x16cc27086570976 0x88c4be80048177) (w 0x2312076c5ad1ad2 0x3b465c87a118f6 0x2ec2a6856d08ea 0x136408c84bb0b66)) (q (w 0x197205dc3e707c6 0x18bc03880bb01aa 0x2c000867f0c7e 0x9c02c80250066) (w 0x15346934071805a 0x169c317867e8177 0x22a42fb80d58b82 0x2ec0ca83e307ce))) (q (q (w 0x123424183cb00e2 0xf6c02c8001004a 0x13640168119004e 0xb4099803309c2) (w 0x116a013c0250906 0x142338c770be2 0x167c0248d690f16 0x1fcc3fc80b30fde)) (q (w 0xb65af89c3120e 0x1c605d887f156d 0x2abc2f680d507c1 0x2ce2fb83cb0e6a) (w 0x2cc3c584650111 0x32a401680710fde 0x2d7c4c284bf07c6 0x120c1e5812d1316))))))) (q (q (q (q (q (q (w 0xb63f387f3091a 0x35a42ee845b0009 0x241c4f987f50c12 0x2de437f87030b6a) (w 0x1e2c22c82df0762 0x2ec024856d0ff2 0x13843d587ef0a9a 0x1fdc01684d909ce)) (q (w 0x9c3f287f30fce 0xcc0058ab10032 0x4012848d0796 0x1841d7402780b2) (w 0xb7c38389270d5e 0x32442b84590ece 0x19642a680bb0ada 0x211c25d84d9132e))) (q (q (w 0x3b641ae880310a2 0x5c4519402d8cae 0x5940ae8b3d0e4a 0xf9c4298d69000a) (w 0x213c40188470082 0x12623382df0122 0x213463f85db1795 0x24416f80490a9a)) (q (w 0x18647c8ac28093 0x2144024807110ad 0x3b640168061109a 0xb61ae8657180e) (w 0x201430e82a10095 0x140b085f905e2 0xf9c020808d013e 0xf2c39a887d10a6)))) (q (q (q (w 0x214424684970906 0x27c16989b08083 0xf9c4298d69000a 0x335439d8985097e) (w 0x1b94020885708c6 0x2154016818f109a 0x123402c8ab10382 0x301c42880010906)) (q (w 0x941e5800b0cae 0x64019802706ba 0x940008059176e 0x2154016818f132e) (w 0xf2c25d835d10a2 0x4012848d0906 0x70432b8c0700b2 0x2ac40058033004e))) (q (q (w 0x1384081402d8032 0x464433818f10c6 0x21b40b280048083 0x15b405d8d6908b2) (w 0x1364270899b0a9a 0x21a4360872d1906 0x1043ca811f1b52 0x211443588670232)) (q (w 0x9c60381c1005a 0xf2c241848d00b2 0x2ac400c8001004a 0x2e01986570016) (w 0x34a40c6818b0411 0x9608381af020a 0x6340c583f30411 0x6bc0828d2909ae))))) (q (q (q (q (w 0x18fc32f877d124e 0x1244624863b0afe 0x2c00f89ab0aa6 0x822013c0010032) (w 0x30ec515842b01d2 0x134c2bf83ed01c2 0x31243b088d7127a 0x26ac0fc85530922)) (q (w 0x400c800b003e 0xce1658e4a805b 0x9e01384d90059 0x2c4c04187370411) (w 0x15fc27f84f5132a 0x154c2488c49005a 0x26ac603835d1092 0x400c800b003e))) (q (q (w 0x1c42020c3a90cae 0x34a426b818d07e6 0x6ea024c4910aa6 0xc36b822d197a) (w 0xcec12886910d92 0x1bcc2a983a9067a 0x122001c7f10fbe 0xc0828d290316)) (q (w 0x31243118ab10fca 0xe9438383b10b1e 0x197c4ba877d0746 0x18ec2bf84d90c7e) (w 0x26ac2488c49005a 0x400c800b003e 0x1f3a001c041004e 0x249c37287c9004a)))) (q (q (q (w 0x136431f865f0efa 0x1244624802d0c76 0x64005801f1356 0xc55880410002) (w 0x55c4fb89a68007 0x168c225817f09ae 0x26ac3438d690732 0x31242bf802d0aa6)) (q (w 0x7c248863b0c9a 0x9600080190016 0x23ec0908c070215 0x41c1f986c109ae) (w 0x1f9c0c6818b1012 0x154c558839b0732 0x31242bf83cd0922 0x2114000800b003e))) (q (q (w 0xc00c8657004a 0x5ac23086808007 0xb44d581f900ae 0x18ec3268c49079a) (w 0x64005801f0922 0x202c0af40278002 0x2432020c49100ae 0x2654013404986c2)) (q (w 0x26ac55887fd02da 0x31241e6863b005a 0x12444a7802510e2 0x400c800b003e) (w 0x202001c8f90006 0x1f3400a401992da 0x5419b8000804b 0x31c00a4025804a)))))) (q (q (q (q (q (w 0x19143fe4015804a 0x26346b740258fde 0x1254189863c804f 0xbcc13680d0805b) (w 0x7043fe4059876a 0x21b41ae88d280c3 0x39c4436407190ae 0x218c43488710f66)) (q (w 0x114c6478c7c8103 0x2ce1b887ba8107 0x2ee17486851a01 0x112a059c0b31099) (w 0x27c3fc40c98606 0x3566d4879c81a3 0x2d7a074c2eb0831 0x3b649f835d12e2))) (q (q (w 0x40e37883e31b29 0x41e42981190fe9 0x2652085c73b19a9 0x4343df411f92da) (w 0x48658284c110a6 0x41a096c7310eb5 0x41e26084bf07ce 0xd7c08d81131411)) (q (w 0x46e15f839c8227 0x1eaa099cd070001 0xd4c030836113ae 0x9220a0c7fd0fca) (w 0x36426141498b6a 0x26c3d587ed09ce 0x191c548415d8fca 0x5a6181800282bf)))) (q (q (q (w 0x83a0b5c2fb02b5 0x57c218416d802a 0x62e1cb80028303 0xe6c1ce830d02fd) (w 0x6560df8000831f 0x1fba0ccc5f70e19 0x1b0a0cfc84d1d96 0x36a423280910dea)) (q (w 0x69e5a98000834b 0x294c15885e31da1 0x8a4392871f0d3e 0x7064a4806c8377) (w 0x6ec22b8cf70846 0x26c42af41bb87ce 0x20220efc2a511b6 0x77c3ca80a50142))) (q (q (w 0x21f4799852f10da 0x2342aa81c100da 0x400183130846 0x13644d288708383) (w 0xd4c39d855d1dba 0x1f9c5e88c8b11ce 0x6ec0e0886883bf 0x143ca808d143e)) (q (w 0x25240ef8cb10142 0x2114430867f0a5e 0xc0c188863314a2 0x3c046886b0006) (w 0x16820efc07500f2 0x340449c41e18aa6 0xc00081951496 0x78e4f28eed058e))))) (q (q (q (q (w 0x1fe20f4cbe908f9 0xa8a0f7c7a5011e 0x38d20f9c3b10596 0x34a20fccc610482) (w 0x303405e42018312 0x1eec35088b0817b 0x2c47414203909a 0x2c6004800f01d6)) (q (w 0x5fa106c11d0d0d 0x138426142119cfe 0x14bc594421387ce 0x87e29685270846) (w 0x108c39d87570a49 0x5c40d8872111ce 0x82c340421f843e 0x8961b0833c8443))) (q (q (w 0x365a116c4e70569 0x43c0d7422f8a76 0x8c600a8d5c821f 0x5d2119cc490001) (w 0x2faa0bac75f0e76 0x329211bc1b9015a 0xf5c613418b8316 0x1534426423b8bea)) (q (w 0x18fc23386871222 0xd4c00a8cf310ae 0xf9c6ce423d876a 0x1e4c11e89d313b6) (w 0x368c5fb8d4310b6 0x7c1818ef512da 0x541da83530e1a 0x130c2d78ca8847b)))) (q (q (q (w 0x139c19d86f10e62 0x3bd411e87fd0fca 0x24e41398d010076 0x62c1cd8d070606) (w 0xa0c1a9808d0576 0x30c6d1801f194a 0x5404d83b512da 0x68c00c418b8e1a)) (q (w 0x25b41548265072e 0xb1c11b818a8347 0x30c65282830346 0x1ff20c5c3b9076a) (w 0x7c1f3815d82ba 0x350c4cf8792846f 0x3674053823717ee 0xc0c49c809b1dea))) (q (q (w 0xe640b881b900ea 0x7c04682bf0236 0xfd208dc5fb0c46 0x1a0402185f507ae) (w 0xe5c07880cb01ea 0x276a065c2570032 0x7c77a8bf71a86 0x76c6df8a6681e3)) (q (w 0x1dcc2618d49008a 0x2cd437889710e62 0x26c00f80f104be 0xfd45b4815d002a) (w 0xc0c49c804307c6 0x188c05a80cb0736 0x254c00a83b906a6 0x99467986470c7e)))))))) (q (q (q (q (q (q (q (w 0xed412b801904e2 0x32e06581c8808b 0x6dc1cd87691849 0xb0414180450196) (w 0x191c13282710236 0xd4c4a98cf30032 0x17e434283b9076a 0x542fd804704ae)) (q (w 0x39a428f8066808b 0x147c319867e8197 0x1a042f98aaa81e3 0x19e429f8dae81eb) (w 0x3c431b818d01ea 0x32c4fb806903ba 0x11413f839d0732 0xed400a8685008e))) (q (q (w 0x254c0c540458772 0x1161da80450186 0x1b042c988fb0cc1 0x1fac0d68ae3192e) (w 0x2340dc88830c7e 0xe5c1638cb7033a 0xf1c1dc83530346 0x340098d451126)) (q (w 0x5c1e683cb00ce 0xed44a987b7021a 0x540228849003e 0x30a409f406982e2) (w 0x1faa061c3991976 0x2341818bf7013a 0x68c03482c70736 0x25b44a987b70186)))) (q (q (q (w 0x21241e483b506a6 0x1a602283cb002a 0x5c41818ecb0fd5 0x27dc683839903a2) (w 0x21241a9821504fe 0x18fc39540c3802a 0x4344ec88831116 0x1edc6a285fb0bf2)) (q (w 0x224c061895300d2 0x4c00b884900ce 0x1141e6800d0796 0x5400f83b50772) (w 0x1a7400c404592da 0x11417782e705c2 0x191c6be40458002 0x1a600a8947052e))) (q (q (w 0xedc1dc817b041d 0x35f2061c21b002a 0x543408e691392 0x7b429d80cb842a) (w 0x3d600080450186 0x316a08dc1eb1701 0x46c07a80c713ee 0x6240c740f5802a)) (q (w 0x46e000896d03a2 0x51442d8ecb0ff9 0xc0c31f815d833e 0x5c429783990cfa) (w 0x5fc1a9838b053e 0xedc1dc818f12ce 0x410d896d003e 0x5ee08d801501ea))))) (q (q (q (q (w 0x249c0c7ca990361 0x369448f877d1d96 0x138429789110cbe 0x7c0b4819f02ba) (w 0x79c08d80f5008a 0x541c5835302f6 0x1fbc0478c8a82bb 0x14bc0a2884d0f3a)) (q (w 0xe6c14d83030d02 0x7c0ae8171073a 0x46c022800501ea 0x541a9817b03ce) (w 0x68e765818e82bb 0x27443c58bcb0ff1 0x13843a289270346 0xe740b8819f1dba))) (q (q (w 0x251c2f4852f0606 0x19f433f8bc7033a 0x400f815d0c7e 0x11400a800501ea) (w 0xd4c0bd81e70236 0x194c43e88d282bb 0xe64704827919c6 0x1b0c18186990dbe)) (q (w 0x23c0d98aad0d82 0x216c3fe87a90232 0x7c1a9838b02ba 0x5400280f500ca) (w 0x5ec0f3811b008a 0x1ea476f88b082bb 0x22b402c8164833b 0x67476e879d1156)))) (q (q (q (w 0x63a02cc8e70e76 0x1400a8059160e 0x241c2ee8aea80b3 0x1fdc27081751796) (w 0x1e2c3fc87ef0ffa 0x33c40b8852f00b2 0xa5c14f839d0d02 0x5741da8c5b0596)) (q (w 0x1408d817b03ce 0x40228015003e 0x2f040f8405981ea 0x316c17980cb0342) (w 0x30c07a8045076a 0x402c8069073a 0x3dc1308b828197 0x53457087df0f92))) (q (q (w 0x27cc5518d350296 0x1d1439f89270d6e 0x1364046855d1dea 0xff4027866d0086) (w 0x8240b185a30b4a 0x14f428d8687132a 0x30dc143896d031a 0x33c42f4852f0cae)) (q (w 0x114002858f13b2 0x6840f8809b016a 0x19c323857f1782 0xe4c0638e6901e2) (w 0xe740b882150436 0x30c065835301ea 0x16403483990606 0x67c00a801f0002)))))) (q (q (q (q (q (w 0xc0c06583531782 0x1a41ce839902e2 0x7c00080f500b2 0x31c07f8043802a) (w 0xbe429d8472809f 0x5fc021801917de 0x25b4027801516d6 0x3baa034c65100b3)) (q (w 0xed41db89c903da 0x11402c82170652 0x16606380690cfa 0x2d625b80e50201) (w 0x7c2061c3830665 0x9bc17c86750ad2 0x30c00c8bef04d6 0xe6410881a1016a))) (q (q (w 0x25b403480590736 0x31c67940598086 0x30f41cb80b080d3 0x2dac0bf81d51562) (w 0x5402c80690ca2 0x13c021804512da 0x10c022844a80b3 0x1a46f38c3c80d3)) (q (w 0x16433f8b4d16d6 0x10c0228015009e 0x1a600a8a6e80b3 0x2c66e38a011559) (w 0x1ea4674812f0f41 0x2d60f7808f0f0e 0x338c11483610f7d 0x2c605a89e70162)))) (q (q (q (w 0x1fe43fe81310fe9 0x3822061c7ab0fca 0xed4114869906a6 0x6cc1658bab0d82) (w 0x5406180b50162 0x2d631f8bc48163 0x23ec4f9865b0c0a 0x16d416a86c10d86)) (q (w 0x1e4c42b88530366 0x2c46a18a9910b6 0x764002809b0186 0x164022801f00d2) (w 0x2a646424069802a 0x11402c801f1a86 0x1a640da40cb802a 0x6cc49986c104f2))) (q (q (w 0x3d663b80e58452 0x23c1b080c917ed 0x3d446487a10f7e 0x1402c80430196) (w 0x540ec809b008a 0x1cc465484c28197 0x139c114833d0de2 0x1f9468987f50282)) (q (w 0x1404d80cb0f56 0x10c022801f03b2 0x1a6034801500b2 0xedc065c0cf041d) (w 0x11400a806901eb 0x33d4107406980b2 0x1a40f68b89076e 0x1a602c8043002a))))) (q (q (q (q (w 0x164022801501e9 0x4060218cf481ff 0x351a08dc9150009 0x27c70882391042) (w 0x30c08d8a9b0a5e 0x14140ea809b000a 0x7c08083b50596 0x16407f8d49002a)) (q (w 0x80a080c04500d2 0x31b445488ad0b6a 0x27c556411b9162 0xbe41da8353025f) (w 0x2c600a80c30162 0xc0c058891710ad 0x10c08080191a92 0x30c04d80690236))) (q (q (w 0x7c02c8045000a 0x245c3cf40b1802a 0x2c41cd81711306 0x46c6a4809b0186) (w 0x1640348045000a 0x215a058c015003e 0x1efa061c7c3021a 0x4063e387871476)) (q (w 0x216c4298a3b0f25 0x4c60618101021a 0x2eac50d80b51591 0xf9c08088531192) (w 0x23ec09889990f3e 0x158439f873d13e6 0x46c05881d5026e 0x352400a801f000a)))) (q (q (q (w 0x114034805901fe 0x2d653e85608163 0x1efc04d81d50f0e 0x1646a480ff000a) (w 0x11400a801f00d2 0x26c0ea878708ca 0x2d2080c0ff002a 0x434429879308ca)) (q (w 0x1646a480050202 0x754022801f00d2 0x2d607f80150136 0x7c05a8a451099) (w 0x1bc205ac069002a 0x1eec1b0833d025a 0x22c463688a9109a 0x1a402c8d49000a))) (q (q (w 0x2d40228015003e 0xd840648aac8203 0x143fa88c9013e 0xcf41b08d128193) (w 0x1ccc49386f31a66 0x32411483e70986 0x352405880050086 0x5400f806900b2)) (q (w 0xa52058c0b5008a 0x1bcc4ae833d19ee 0xf9c26187330e5e 0x352400280c98452) (w 0x5400f806900b2 0x75408080b5008a 0x1d1208dc0ff0162 0x11942b0844b0642))))))) (q (q (q (q (q (q (w 0x46c46487a106c2 0x3fc02180b103aa 0x11403480591a92 0x322058c101016a) (w 0x1efc08080b503aa 0x352407f80050162 0x5400f806900b2 0x27c07240c9808a)) (q (w 0x2c43df80c90f56 0x2c605a8045000a 0x352400285650fc9 0x1640348045003e) (w 0x5405888530f62 0xf9c23289988193 0x214c06481d50f26 0x3fc05a81010162))) (q (q (w 0x16400f80691a92 0xcb46794069802a 0x272058c44b17ce 0x21f42258cf30ed2) (w 0x270c5d08edb0846 0x213423285610e76 0x1a402181ab03b2 0x24c02c801f1a86)) (q (w 0x2d602280151056 0x1584426854d0579 0x3262418423089a 0x119c2a6887d10ad) (w 0x3245d08453109a 0x1b0c473895d0e76 0x1f946d489db15ba 0x350c03480b50136)))) (q (q (q (w 0x1ec402c885b003e 0x11400a882b0126 0x11400a879301ea 0x6fc05840b580b2) (w 0x164021820f1712 0x32605a8045002a 0x1164067816b0031 0x1cec17f8561076a)) (q (w 0x35bc48b88e710ae 0x754426809b0fca 0x20ac05a80c903da 0x11400a801f1a86) (w 0x2d603480590086 0x1bc43988eb10985 0x17dc22583030676 0xcec08185ac8193))) (q (q (w 0x33cc12e83030c62 0x9cc06483530896 0xbe41da835304ca 0x33c0ca8018819f) (w 0x7b40ea8d490136 0x10c02c8069016a 0x33e00a801f008a 0x1640678045030d)) (q (w 0x2f042aa8dd881cb 0x10c02281bf01ca 0xd4c13280c881cb 0x6417d85c3076a) (w 0x10c022801f01ca 0x352403480b5002a 0x17dc2b340b580b2 0x1a400a80b50136))))) (q (q (q (q (w 0x2d42a6887c816b 0x8ec6cf406980d2 0x10c67980b10c96 0x1142a6806900b2) (w 0x15540438bc08163 0x31dc23c40878312 0x1f8c3f787f713a2 0x1146a48137010e)) (q (w 0x2c406780150086 0x61a034c06900b2 0x33c05880690356 0x32a034c059008a) (w 0x1a41db8059002a 0x21f41804059808a 0xed400a8263048e 0x254c1db811d03ce))) (q (q (w 0x1a602c80450086 0x10c4a9820d076d 0x17d2043c059008a 0x16b42fe40b19776) (w 0x474058867d0c62 0xc04137808700d2 0x545b5839901e2 0x79c1da80450a0a)) (q (w 0x1640218953076e 0x1b0c4ae871a80d3 0x16da058c1370362 0x2c43fc87ef1a7a) (w 0x7c03483e318ee 0x7440f58015000a 0x79c180826f02e2 0x254c1da8045076e)))) (q (q (q (w 0x2fa2034c04300b2 0xed4022806900f6 0x1a602c804312a6 0x64225839700dd) (w 0x21c03482fb0c22 0x1140218953076a 0x241c0ba401980b2 0x31dc6e340698ca6)) (q (w 0x5d2037c7930232 0x1e2c3fc87ef1aa2 0x1ba03dc39d04f2 0x9e4002801500d2) (w 0x7bc0ff4069873a 0x1400a806910ae 0x3772034c39d04f2 0x1a4426879d0232))) (q (q (w 0xb2c002801500f6 0x3762034c39d04f2 0xe740348bd7037e 0x79c0e8811d0032) (w 0x254c1da83b703d6 0x25b4022804300b2 0x1ac200cc015003e 0x14ec732404392e2)) (q (w 0x1a631e800080b3 0x1be2a6853b12dd 0x1ee241857700d1 0xeea043c30315f1) (w 0x24436d40b185fe 0x3264c68da8816b 0x3092065c0ad135d 0x2ac407980cf8aaa)))))) (q (q (q (q (q (w 0x2ac056875d0196 0x32e49c80008157 0x3e00780090006 0x28c3ae40e59126) (w 0x1e459840f1814e 0x40f08491015e 0x3c400c80af8aa6 0x2ba079c0ab01ca)) (q (w 0x2be05580e501e2 0x2e842af863501cd 0x88c4ae873b0a96 0x32436188e71192) (w 0x216c08c8bd1034a 0x23400183030622 0x153445884651146 0xbc25c816681cf))) (q (q (w 0x19fc26c81bd006e 0x146c560875d03ea 0xc0b880750306 0x1534458846501ce) (w 0xbe3d487fd011a 0x371405a83e50431 0x3934469846705be 0xd641aa89f312ba)) (q (w 0x4645e88c8b0d86 0xc181831110b6 0x228c000802f104e 0x1ea40798871015e) (w 0x1ff404680e501e2 0x3c6c58e402f8156 0x16bc2078d2a806f 0x1a14032838f04ca)))) (q (q (q (w 0x349203ac66f0a9a 0x36ca055c23501fa 0x13c03a80ab093a 0x6542a986850cde) (w 0x18c42c383cd0622 0x36ca027c0031256 0x171c01bc5c5006e 0x161c1e68195009e)) (q (w 0x13e001892b0c62 0xda03ac19302ed 0x654027866d1522 0x24ac3188587079a) (w 0x15fc49540378006 0xb8c0084037806e 0x36a2008c68505d2 0x1faa027c46512c6))) (q (q (w 0x35343fe40ab813e 0x2d62488000815f 0x2072c6370001 0x18c400040e78c76) (w 0x3ce31a800081e3 0x207ac6470001 0x18cc00040fd8c96 0x406188800081ff)) (q (w 0x2081c3130001 0x2a94000411b94a2 0x4b65448000823b 0x2098cb930001) (w 0x235c0004141966e 0x58e5de800082bb 0x20b2cbc90001 0x35ec00041679836))))) (q (q (q (q (w 0x5d6625800082d7 0x20bbcc350001 0x30cc000417b98de 0x61e617800082ff) (w 0x20c7c9bf0001 0x323400041938ec2 0x6866788000833b 0x20d1cdef0001)) (q (w 0x380c00041ad8b12 0x6de6948000836b 0x20dcc2570001 0x15c00041bd9bfe) (w 0x386070800080af 0x20dfcbeb0001 0x19c00041d194f2 0x7564e6800080cf))) (q (q (w 0x20a8c1510001 0x4f4000402b8056 0x1060208000827b 0x20ecc36f0001) (w 0xe400041db8c46 0x6060c080008073 0x20afc15f0001 0x804000402d805a)) (q (w 0x77e0ef800083bb 0x2071c0e30001 0x78400041eb950a 0x62e0c5800083c3) (w 0x1e52000c0370001 0x34ec1ce40379db2 0x2d46124187830e 0x5e00b800e83df)))) (q (q (q (w 0x1812021c0430295 0x2b3a0fac60904aa 0xf5c3f041ff88c6 0x3be42718abe8403) (w 0x15c05a80528407 0x284052880480a7 0x2114603801c841b 0x6f40da8618841f)) (q (w 0x844005801e8423 0xcd4677867d01e2 0x85e10e89950bde 0x25c41818bc104b1) (w 0x266c0f986ff0016 0x1f9a0f9c33510c6 0x8a45e082af011e 0x1b2432d87530b76))) (q (q (w 0x1a7c47d8865100e 0xd741af803706ae 0x3b740a287450e7a 0x1414381f309c2) (w 0x2aa4671408f866a 0x1ff408c8ec70446 0x18fc04787a91782 0x13bc14e80050cfa)) (q (w 0xb2c17b82f505ca 0x85410d83350bfe 0x14ec29785ef043a 0x11944b0408f87fa) (w 0xcfa0f9c7a90d52 0x1f1c181832b1d32 0x1bcc39882c30016 0x107c37c87510e9e))))))))) (q (q (q (q (q (q (q (q (w 0x11dc31085b30836 0xcd41c8887103e6 0x2324671801907ce 0x85410d88b11086) (w 0x17dc2fc8335003e 0x11420f9c5ef1716 0x16642f085b313ea 0x1bbc4ae874d1da2)) (q (w 0xf9c00583030672 0x266c4558c6d1152 0x156c3104219866a 0x247437885b312ae) (w 0x21aa11bc35d127e 0x44c04c82b10bc6 0x1d241ab833f1da2 0x1cec0a2869f0de6))) (q (q (w 0x19f476e863f0e8a 0x8dc432885d100e 0x14bc143800b0606 0x17e4002822909c2) (w 0x8744ca85ef1716 0x29240a2409987ce 0x86404c886906ba 0x17dc0f98019000a)) (q (w 0x7c0478b8b0bf2 0x14bc2f78141066a 0x8744ca853b0a82 0x284c5178cc8811f) (w 0x63460a820701be 0xb2c277839d1782 0x18842fc8303000a 0x2e1c08280eb197e)))) (q (q (q (w 0x6f40da82110466 0x23c2a980b514b6 0x86c19a8995042e 0x14fc2f7821d042a) (w 0x8a45148c96811f 0x220c47688310fd6 0x55c726809d02e2 0x46c08285170332)) (q (w 0x8742a98a5b127a 0x14fc29d85ef0282 0x23c1e483cb07a6 0x6451481448133) (w 0x7c5e380eb8c7e 0x23c44988790132 0x1a0419a852f0a76 0x23e2f781a10bde))) (q (q (w 0x5f204cc553099d 0x44e10a85f904fe 0x620a0c53b00a9 0x38cc19c417d80be) (w 0x177416241f38676 0x6ec43481c112be 0x2340f0886b003e 0x32c441685ff0f7a)) (q (w 0x2114052879508ce 0x77c04e40398072 0xe601c880900f2 0xe7464e81a317d1) (w 0x24341a98c07076a 0x13cc278885b109a 0x5d442484d909ea 0x8cc081819d0c7e))))) (q (q (q (q (w 0x14bc550857f10a2 0x2962a980b50a4e 0x215c3c98f090199 0x6ee428846308ca) (w 0x7060dd8acd0abd 0x1cc0e0853b1099 0x20141f1841300f2 0x6d4052819302ba)) (q (w 0x2a841f0852f0846 0x212409685270236 0x40c0ba80b50aa6 0x296428857f0466) (w 0x2d42a9881709e1 0x19c1008aaa825b 0x4a4424815d025a 0x2144293818d02fe))) (q (q (w 0x6d605a855309ae 0x14fc3a28bb514b5 0x1364096884d0aba 0x6240bf87e50326) (w 0x2d42a98849031a 0x2920e0c52f10a2 0x154c52c803f0b5a 0x2d442881b7035a)) (q (w 0x2960d1839c807f 0x8cc081803f100a 0xfc0b881c0807f 0x11040dd8ace807f) (w 0x4b449083e1109a 0xfbc01a84d902ce 0xf8c0bf81e10326 0x149c0da8423031a)))) (q (q (q (w 0x8cc0ba803f00ae 0x2d42a988511092 0x2d42a9880c807f 0x59c05a84b082cf) (w 0x2124428899502cf 0x374c48b882a836b 0x62410487e514b2 0x2940f741bb831a)) (q (w 0x213401f80b70376 0x6f426c884914aa 0x6d41eb8a5b020a 0x214405a855302ce) (w 0x2e3c10740b790ae 0x2cac0d980630f26 0x13d408287b1035e 0x10f40d681b709e6))) (q (q (w 0x200c42784230a42 0x249c38388e1108e 0x21342ae87450d6e 0x1364424885114aa) (w 0x159c3f281670a5e 0x6b605b803f19de 0x1e4c7788c231055 0x30fc0d881e114b2)) (q (w 0x32d459881710412 0x159c3f281ad0236 0x2d42a980b719de 0x15743a28927007e) (w 0x21244288a55109a 0x2de0b3852f09b2 0xfc2bf83ed1329 0x59c42880b702ba)))))) (q (q (q (q (q (w 0x17c002403f9092 0x59e2aa89b2816f 0x33f20d6c9870cc5 0xf820dac96d09e6) (w 0x25b427a41bb92da 0x58e4b68162837b 0x2c620b2c96d02c9 0x25b409f41c192da)) (q (w 0x5ee4b6817a827f 0x30ea0efc96d1455 0x25b464e420f92da 0x85e4b68bd48423) (w 0x6da10cc96d1941 0x25b46fb41b792da 0x8de4b68a54843b 0x3c22099c96d0265))) (q (q (w 0x25b4070423992da 0x8ee4b6873481c3 0x15ca11ec96d1c29 0x25b406d423f92da) (w 0x5be4b6816e81b7 0x602121c96d1495 0x25b4074418192da 0x7764b681dc81d3)) (q (w 0x420f1c96d03c5 0x25b4096401192da 0x8960868224825b 0x15d2122c3290005) (w 0xee2122c2451322 0x9161db824504d6 0x62a093c1270089 0x26f4093811312a6)))) (q (q (q (w 0x5443c85f905de 0x11638680448227 0x7c41e7818303dd 0x1140be82450d0a) (w 0x13fc0aa84d2824f 0x2d410880db076a 0x21e40ca8003001e 0x1e7404881370d0a)) (q (w 0x11412281270fde 0x36fa06dc17d0226 0x18fc14888b11232 0x2d40ce80670606) (w 0xbb43dd81090006 0x22a402380db03ce 0x44c45680450bf6 0x21340be87ef048a))) (q (q (w 0x2cd2022c019002a 0x18fc50540479336 0x44e297805481b7 0xefc37087231c09) (w 0x5c423d41278782 0x49c1568279073a 0x21cc08c86ba824f 0x21f42a980188317)) (q (w 0xec2068dec848b 0x8d44e9815b058e 0x654074808f0432 0xee6b485f70006) (w 0x1fa4603809b025d 0x154c000855501f6 0x14001830310fa 0xee12283350076))))) (q (q (q (q (w 0x11642d9814f0f2d 0x115c22885950122 0x1aec397895d0e9a 0xf141e083bf0232) (w 0x4be01d888110e6 0x73c0d48b710d75 0x2c442e4085810a 0x1e5c04287b506b6)) (q (w 0x381404680930fd2 0x1c8c1a983c108ae 0x8a42cd874f0e62 0x22041df83c5105e) (w 0x159c3f440858076 0x2c62fc870d025e 0xc18180850671 0x8a42cd87510de6))) (q (q (w 0xec44080b1105e 0x287201dc3c5077e 0x105a042c3c5077e 0x1a1c2a98873013e) (w 0x159c3f483c3077e 0x38843da40b1905e 0x7143cb8105039e 0x222404680930392)) (q (w 0x75c04b412f8076 0x2e5c22c879710ee 0xab42ee8609168e 0x1c944e1869f0ebe) (w 0xefc0c4812f08ae 0xec44482d30782 0x1fa404f8126812f 0xb4c0018303012e)))) (q (q (q (w 0x1a14442803b1112 0x25e058882f10ba 0x7b411f82370ae1 0x24c43b84590f2e) (w 0x1fa422b88df08a2 0xef41e083bf1c0a 0x136455988768163 0x14fc070852f0a76)) (q (w 0x21444080410a7a 0x1c7c52983c1077e 0xec44486850162 0x26c02e40858032) (w 0xefc2aa80fb0fd2 0x1a1a058c82f0782 0xcd441780b1010a 0x21438640b1812e))) (q (q (w 0x21641780970162 0x1fa43da803d10ed 0x62c11684d909c2 0x21cc1e183bf097e) (w 0x25e58689d5007b 0x34340f580bd0099 0xef4001812d016a 0x153c042805f066a)) (q (w 0x15fc07a819c809b 0x1c7c5298b0d1122 0xefc026887711be 0x222444083c50782) (w 0x118c593404d8076 0x14bc29d887711be 0x224202fc3c1077e 0xefc02f8055012e))))))) (q (q (q (q (q (q (w 0x220401d8889078a 0x34ec4ce404d809a 0x17e04283bd0196 0x21dc01e898f11bd) (w 0xefc6128b3b0aa6 0xf601d88890782 0x1fa4164808d1051 0xf40b88189072e)) (q (w 0x1c12081f901e6 0xf041df889100be 0xee01d80850bf6 0x3c01d80010d0d) (w 0x1342fd83bd0006 0x404001403b810a 0xee01d8847007b 0x249c1d880330365))) (q (q (w 0xb8c68140338e0e 0x17e0c48c02809b 0xcea012c0250f55 0x77a042c69902d2) (w 0x3bc1f9820700fa 0x2d40db8a9309ae 0x1f62a989bb0006 0x7ba04bc3250151)) (q (w 0x12445640a98aa6 0x136427e823711a6 0x8a411240498a5e 0x2f601d827a8163) (w 0xf42070c03b0d25 0xec36740ef8076 0x49e01d868881f7 0x1a32097c03b0455)))) (q (q (q (w 0xec129414f8076 0x34e01d80d282b7 0x8200ec03b0039 0xec08740218076) (w 0x43e0c280a48077 0x222c08f80410d0d 0x1c08740418aa6 0x62e00b8742821f)) (q (w 0x43e00b810f0e85 0x62e0c588b50149 0x179a0d4c8b5036d 0x79c16780570886) (w 0x6f44568ac30f4a 0x13640f0888b01c6 0x2d426b80350326 0x3f453940358aa6))) (q (q (w 0x157429781630cfe 0x2d42a9888b0ab2 0x15e0c5819309b2 0x1cec02b812d1159) (w 0xd43e18bb111ce 0x64c00a88571116 0x13dc02040358316 0x234a020c18b0326)) (q (w 0x14bc0b1867f01b6 0x1cec02088ad0aba 0x1f0c36088e711f6 0xd40828129035e) (w 0x215c445819309b2 0xd60b8818b002a 0xd601a81890ff1 0x18fc3a2832101cd))))) (q (q (q (q (w 0xd84024855d0083 0x6d43e188ad11a6 0x4d42978217046e 0x2a8426c81050252) (w 0x64c29681b70a4e 0x62c0048035016a 0x154c445801510ae 0x251403181ae8013)) (q (w 0x1c1c49386b7003a 0x1f0c2ae8a130e8a 0x4a429781b510ae 0x149c55081050272) (w 0x222c40f88b7036e 0x136400b80b50aa6 0x157200ec1ab0326 0x1acc39d814b0336))) (q (q (w 0x23ac5d886c111ce 0xd4201ac35b0212 0x1e32024c1010272 0x1417182e902ea) (w 0x1104068804b0afe 0x14c0ef87a5047a 0xf8c1f98ac30a7e 0x37c09481bd09ae)) (q (w 0x60c3ec80350f86 0x222c0d5801d02e2 0x784456800910da 0x12442b819309b2) (w 0x762a980b514b2 0x78400e805f0ff1 0xd6087801d8aa6 0x174024c1870009)))) (q (q (q (w 0x6f404c804b87c6 0x74401a87f90276 0x2a8408281a30846 0x22d40d487430a5a) (w 0x2d42a9888b003a 0x64c025401d802e 0x149c21182370132 0x742a9888b0a5a)) (q (w 0x284c0424035816a 0x4e436084f910ae 0x22d40d7819301c6 0x24436803502e2) (w 0x162004c105003a 0x243fc8135030a 0x7aa004c01d016a 0x222c00e8009025a))) (q (q (w 0x1bc0b740098aa6 0xd62718564803b 0x12e08c8d99160d 0xea029c0850e79) (w 0x53406b84c30046 0x1bc435a86c50e62 0x90a011c109166a 0x3c442d8827f04d2)) (q (w 0x87a01dc3c718a6 0x1d0c04f805788c6 0x1a142fd85f7000a 0xec40a809d0e22) (w 0xf2c104819500de 0xee0ec82050792 0x2afa02ec70d0031 0x3ac4aa405f89c2)))))) (q (q (q (q (q (w 0x14ac08d80e50a5e 0xe5c4028893102a 0xc0ec806700de 0x8141e483cb0412) (w 0xd840848ada8133 0x35e22c8b6e81a3 0x154c4dd8a930375 0x37e160800481b7)) (q (w 0x512071c10500f9 0x3a12020c55d0082 0x3dc205843501de 0x157450d866301f2) (w 0x1dcc0a5814d0ac2 0x1bc44b886b512ae 0xc0ed83030676 0x3522073c4ed06c2))) (q (q (w 0x12075c5530002 0x171408f40ef84fe 0x1ea07bc05503aa 0x8a4768833f0606) (w 0x3ae2a680ea80f7 0x35e77c80d70405 0x10439d8483017d 0x11640b940bf8aba)) (q (w 0x84c4cc898501f3 0x2d7a087c3e70d0a 0xc29783030d16 0x4d600c8844825b) (w 0x2e42096c12d017d 0x1a1407489d3194e 0x1a1406b41399092 0x2340f1825e81af)))) (q (q (q (w 0x3a409c83e313b6 0x7c34280d7000a 0x35e2a981351092 0x234008c01103c5) (w 0x34c0d98793000a 0x213c34280c518f6 0x35c42940c59092 0x301c0628857021e)) (q (w 0x6540018019026a 0x76c075885b1db6 0x154c2aa809b003e 0x64402140c5807a) (w 0x3ba4765833b0046 0x641818c0710e2 0x8e00f88270006 0x2d6450d84a700e9))) (q (q (w 0x1ad439887730296 0xcec03186f112e2 0xc18180d1155a 0x3ac0118361017e) (w 0x155404d801f03b6 0x8e062803d0aa6 0x8c3fe83610259 0x26c00f80eb018a)) (q (w 0x8e01e85530aaa 0x42021c3610109 0x35bc0468005032a 0x10c36080d517a2) (w 0x15543f788790d0a 0x26c011884d1162 0x154c01e801f0aaa 0x2ec0c340238a9a))))) (q (q (q (q (w 0x24400287870266 0x3b2c5568171013e 0x4043d88c070136 0x1edc3d580030606) (w 0x155401185530f72 0x8e00085530032 0xce01982230679 0x10e3c9825f1749)) (q (w 0x18e3ae82831339 0xac203ac0e11821 0xca048c1fd03f6 0x1ea2019c6850de6) (w 0x22205fc8c9034a 0x2263fe806109c2 0x31601987330425 0x76408e852303a1))) (q (q (w 0x584657801b0412 0x6e01180650202 0x42027cb43009d 0xbac10e40118d0a) (w 0xb2416385a904fe 0x324027822301e2 0x224c01780110f52 0x194342899709c2)) (q (w 0x6c2a9801f0046 0x3460018303032a 0x17e232805f1b51 0x2662069c85b0f26) (w 0x119406480f1090e 0xc0c34287a9009e 0x2d0c020404f8006 0x154c00f87951db2)))) (q (q (q (w 0x10600180f301e2 0x10426183e31881 0x1e5476c80330e66 0x1a14069804f00be) (w 0x154c00f802300ca 0x3ada019c0d10036 0x1064248011014e 0xbe449802f0021)) (q (w 0x4405380a30195 0xf1c5148c408023 0x1040178011079a 0x19434280d10066) (w 0x40c0ca801b0046 0x14bc5af40338006 0x72c1d18f06809f 0x49c0a780e10e52))) (q (q (w 0x27143a284270e0e 0x97c2328ac317c2 0x216c42a80410f26 0x21144278803132e) (w 0xcc0888119022e 0x1940ca80030206 0x154c00d801f0046 0x30e473081f28067)) (q (w 0x1c1c3798325074a 0x15043a28ae90f92 0x2245f089110a5e 0xc0c008878b08ca) (w 0x18427081950006 0x1f7c3f387fd0fca 0xa9401987f10fd6 0x163c2aa802300ca)))))))) (q (q (q (q (q (w 0xce00d8553003e 0xc360801101a9 0x266c2cf8085032a 0x10643c87ef109a) (w 0x155401180650066 0x328c0df40338036 0x259477682e3014e 0x8c032868504fe)) (q (w 0xce00080328147 0x270c232873b17c1 0x5fa021c0430f26 0x2e4417480bb13ca) (w 0x10c051857f02a2 0x1a1442d88531092 0x6c00f802300ca 0x312021c0330aa6))) (q (q (w 0x17c3d087951db2 0x154c00f8119017e 0x220c51480c480bf 0x17c017801110be) (w 0x4642bf81510006 0x7c01180650086 0xbe00d85530066 0x2444044863f0279)) (q (w 0xc008878b08ca 0x184270857f032a 0x19401787eb0ffa 0xcc00f85550046) (w 0x194020801b0aa6 0x400d85550046 0x62a685530032 0x8b43d9401190fa)))) (q (q (q (w 0x8e00086868037 0x212017c0011ad1 0x335403e873d020a 0x1060008e4c8067) (w 0x2f82021c0ff0cfd 0x122c103405f9ad6 0x15a032c00100d2 0x176c0ff40578002)) (q (w 0x3354462406997be 0x56a044c4e10426 0x3da048c69f0122 0x58c58b40a382c6) (w 0x29e00080b501ea 0x3d40b180c10cd9 0x1205dc001016a 0x6b41164045808a))) (q (q (w 0x1ccc37980b0817f 0x30600084d68163 0x1492062c0010a59 0x40e140c98002) (w 0x34e000896e81a3 0x2aaa06ac00114b1 0x45dd40d78002 0x3a6000817a81c3)) (q (w 0x83a075c00103bd 0x467e40f38002 0x40e0008c248203 0x113a087c00114e5) (w 0x4492411d8002 0x4b600089b8824f 0x2e2099c0011bd1 0x409540b98002))))) (q (q (q (q (w 0x4d6000821e8257 0x2a4a09cc00103c9 0xa9412640018002 0x2b60568004827b) (w 0x120a2c2a50509 0x844002414b8506 0x53e6828004829b 0x120a8cd670009)) (q (w 0x307c002402f805e 0x4b6096800482b7 0x12020c0410009 0xa9422540b98172) (w 0x4ae095800482c3 0x120b7c2a503d1 0x134002417382fa 0x160318004809b))) (q (q (w 0x16d43318dd70ef5 0x4dc5dc879c80c7 0x1eec6a480be82eb 0x32e400d40bf912a) (w 0x32624180c88037 0x18120bdc1cf18d1 0x17a43a0417d85a6 0x5fe02a81a10a5e)) (q (w 0x6163f387ef0ff2 0x63a0c3ca0d0045 0x44c2ae418b8606 0x49c1058bcc8227) (w 0x60c09c86e50a82 0x4e42a08220824f 0x40c07f8cf28273 0x52c0778003072e)))) (q (q (w 0x63e07a8cf28297 0x32c0f080d501bd 0x2d41ce814d031a 0x47c40580ea81bf) (w 0xcea000c00101b6 0x40828129180e 0x64c26c810b12e2 0x2d401f83030196)) (w 0x37c2bf80bb0262 0x1b7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,968390482211651734),(1,178),(2,1116972980930281518),(4,16107888752),(5,1458263),(7,1589395),(8,1974503),(10,1581239),(11,147),(12,1753281),(13,6937153601551558143637048504352823),(14,15100805279),(15,14362787926),(16,794787731945589051136841809937),(17,238),(18,106394622720041115462631454),(19,2029367053930492846102),(20,100957333674372041076719688),(21,16175194293),(22,15168364691),(23,1892398),(25,69823398691656620059328567),(26,3800466176179932749849),(27,9150449851753615007760),(28,7084265876919166050368),(29,1040425531965784198),(30,183),(31,14429896758),(32,1974318),(33,14765678771),(34,123158255108142),(35,51512615428902368443526764086327394335),(36,106662963757102),(37,3210102802481504575514),(38,6383339152709354840110),(39,1855549573171970104),(40,12618036865013211652127),(41,194067560849430),(42,2040028),(43,945818050664587278),(44,15101214874),(46,1949889),(47,106394327382964407104102454),(48,9150449851754554531870),(49,4464621029226963468344),(50,8338919228696480071814),(51,16711958738),(52,4169446102999602233414),(54,14765605023),(55,1843395),(56,9150666030035837517881),(58,2028401908288117789427740214116358),(61,886458763679773548573985464342),(62,15503909014),(64,614090803521236679886690058296),(65,12323433926726932578318),(66,231450956193814),(67,1950157048633409558),(68,871613159669957814145264574486),(71,16174653495),(72,130869909614858717284786190),(74,13020430495),(75,2373319253934111589751169952874530),(76,94018043199622),(77,963870386419859479),(78,14094516383),(81,136904701567170),(82,14429667467),(83,136905372655810),(84,14429667466),(85,107212987293711),(86,87420772081710),(87,9150296712870456139806),(88,103669853607938883508887577),(89,554652149332885408491537424398),(90,1761491),(91,14429708334),(92,87421443252270),(93,136904634458306),(94,264949393471234821048244518918),(95,41210611658967890494061589598656987191),(96,118211594469526),(97,8855256894083166822423),(98,14094516378),(99,16712081601),(100,14765604947),(101,106664641511558),(103,115459392487562),(104,87971601793174),(105,1802435),(106,118211594215559),(107,14765670604),(108,12655011432797665943577),(109,2564878372904044410399780471166672605364887598),(110,16712073397),(111,532372856916218786524110667822),(112,15906521293),(113,15503908887),(114,16376414418),(115,36573695829036676816248854),(116,112163609395354),(118,66495384587222947348234278),(119,11611234350),(120,16443531443),(121,115462144278682),(122,2040053),(123,136904701575362),(124,1020135438932980290949260779545),(125,1769969634775760968),(126,2007253),(127,16443400371),(128,65289927304997658451706002),(129,14094123146),(131,103371643899066700337438802),(135,74961665925842512922214550),(137,193530757390424),(138,1585388572990251095),(141,14430060698),(142,7453178213453494149142),(143,14832697538),(144,103371643899063401802555474),(147,16644399261),(149,716157013416009774),(150,87421241876526),(151,255045873156951779398740230154),(152,15168364757),(153,132507057750226),(154,945809253430714382),(155,131956428898385),(156,1400989),(158,1035927981061619759),(159,98968060395688),(160,2040033),(161,34154552733074675485499430),(162,94569476735023),(164,36574175471421786637598734),(165,16107528238),(167,765704855117422638),(168,873783000239751214),(172,14765670559),(173,1085460978416599086),(174,14497276102),(175,16711876777),(176,11946786863),(177,136903762043074),(178,136905372623048),(179,10671538318),(180,51),(181,213),(182,1116998822540869784),(183,62870452059533946307805231),(185,12953313326),(186,594278924016052208352654532664),(187,16711958709),(188,968389930576674995),(189,64684246689392452439253131),(190,13577312604388730609711),(191,1121458436132315183),(192,136903694647468),(194,75264487717077926961078302),(195,16108011567),(197,16711958579),(199,16712073388),(202,181),(203,16107610291),(204,16175128791),(206,16376414423),(207,554652149554246349471216975898),(211,1499290),(219,14429667478),(220,1851573),(224,1121515617918664857),(227,1585320400987488281),(230,1237139),(234,16712007896),(237,115),(238,14429708438),(240,14429577351),(250,61146921975065661993044060364001869858),(256,1117015867454496920),(257,3579060207450853728281),(262,6715330995445109481526),(265,12618117938603604238358),(270,98967590625448),(278,12618117929805699014681),(279,15101149338),(280,1117026864114180248),(281,15168364722),(284,1085466478256726161),(285,1085484072456175761),(327,3579082725447916797974),(353,12618009843414642122777),(452,4464404830053416173606),(495,233651590217742),(509,126458200121478),(513,2398328957002448101393),(534,13691871370),(689,4169401058205087760431),(703,1884387),(844,3449143),(847,3547439),(863,1441187618644992029),(885,170980568432728),(889,3547447),(894,113643491624268673533354039),(913,3514703),(915,9187577550176100221080),(918,3449175),(920,3514711),(929,1080944184179867760),(962,1121528809910419486),(982,873782999904239750),(990,1080969473349263407),(1044,333304857412976654),(1139,3383583),(1143,9150621011627119288416),(1147,2398328957551734112270),(1152,9150593986187708997784),(1163,4169401058203879596054),(1166,36573843430029008950460454),(1169,134156593627341),(1176,1441214007528063023),(1183,11437526296992653131814),(1185,1771099123350428139534),(1192,2398346971950243561486),(1195,3514721),(1196,4169401060404111015983),(1198,3481935),(1208,3383607),(1209,36574286156372784414244886),(1213,1544765462205054998),(1216,2810143),(1218,3383639),(1220,2547999),(1227,9150593984536427307062),(1229,9150593972441799458873),(1240,13023883245182758805518),(1249,3383631),(1265,2398328957551734079502),(1273,3481969),(1286,131957436235823),(1287,1116998267818156087),(1300,1116999922856960055),(1304,2398346976349900914710),(1321,3449191),(1326,1103501219409182857),(1351,1999073),(1354,2398328961401300058134),(1366,2066283061724846407694),(1381,193521630584924),(1384,26599578080273431238426646),(1389,2066283061724846440470),(1407,193528609906780),(1411,1288077325875011610),(1434,11437373169657520209951),(1436,12322934004627232448586),(1447,13577312603837364265008),(1456,1544855626588028984),(1468,4169432579004432842800),(1483,13577312604388260847663),(1484,87971601793166),(1494,6715326495144419672203),(1504,1392799),(1520,1585333595798167632),(1536,116009685147786),(1539,1116998272919207993),(1548,1392797),(1567,436899743470403601),(1571,873796744135131270),(1588,963870386017198219),(1590,8486511180284925698087),(1605,3209985700644520189966),(1620,1035914781552861214),(1628,1035945574924869696),(1633,134156459008138),(1642,193521630584920),(1649,9150620988537844391975),(1655,16175194339),(1657,16376529068),(1676,864770297587687439),(1689,1288059733152096281),(1700,1117015867252736089),(1703,3800281511003024515097),(1717,1080963972637270070),(1719,157233317142550),(1742,569517102317950776764696772622),(1746,16175038637),(1763,1771099123350428106766),(1776,7084369463005371957271),(1798,107212048482320),(1808,34154552728568326877552662),(1857,87421510402190),(1893,3209985700644520189978),(1894,62871559003796005113151628),(1912,819741997224288271),(1945,1080969470195408960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576214 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x3ae003818d0091 0x266c000810515b5 0x2a406d81710fde 0x4c405d80df01d6) (w 0x15fc004803f016a 0xc0c0ca800f0296 0x108c06440db8006 0x23241f38b390096)) (q (w 0x1cec56580890a5e 0x239c038872d12ba 0x2c1c76586c10d86 0xf9c034404b8232) (w 0x214c42a89970b6a 0x1a600f885710b6 0x1ff403084e100c5 0xe72031c7f90fea))) (q (q (w 0x18c025808982e2 0x7c001830300d2 0x266c044819e8097 0x7c00183030096) (w 0xe7428f80548097 0x36c00c804b00ce 0x12e01e814b0afe 0x13843fe80511191)) (q (w 0x14600f8107132e 0x12025c0410095 0x2dc2708d490256 0x4144bd40058312) (w 0x4ac0b38c070242 0x40c0658483015a 0xc0c0c480b7003e 0x1c0a8812c80c7)))) (q (q (q (w 0x5cc020806900c6 0x62400780050006 0x1602580b7003e 0x23bc0ba80b9017d) (w 0x266c1f38041115a 0x22a402288b110c6 0x2dc00f8005109a 0x36411640058096)) (q (w 0x1601e8004808b 0x12602581890091 0x63a031c1391831 0x4fa020c04101de) (w 0x7dc020804d029e 0x2e64095817300c6 0x2b40b381031802 0xc0c4800702ee))) (q (q (w 0x12c002857f0092 0x10605a8058800b 0x1a0407f80e101ad 0x126001853b151e) (w 0x6c4384005800a 0x12e0e9801c8037 0x2132002c02f0009 0x1cb4028802f808e)) (q (w 0x582023c01f0d32 0x1312026c21b032e 0x3ccc5f0406380f6 0x1ee0938c1880d3) (w 0x1d12044c3650d7d 0x260410940ad8122 0x5f445b40b79ade 0x1eb205cc5810b06))))) (q (q (q (q (w 0x3a0a05fcb990142 0x1eb40e780a118d2 0x5ec5cc40bf817e 0x21b2050c0a11d06) (w 0x9e45e040398072 0xe6a064c69f055a 0xf9c03140d7988e 0x213401a87b080c7)) (q (w 0xb0a06dcaad1b3a 0x1f9465487fd01b2 0x21a206cc7ab0fde 0x1ecc3f388451a9e) (w 0x1fbc057856281bf 0x1ecc799820281c3 0x21442b40eb90c6 0x35bc4f186c105a6))) (q (q (w 0x1efa077c005013e 0x1a64002835b00c6 0x214a031ca530e5a 0x18c42687b1006a) (w 0xd60028d6f0d82 0x1ecc43480b10035 0x4040b18c068037 0x3c18181790676)) (q (w 0x424031c003032a 0x1f9c69986c10d32 0x2c600287b3108a 0x2c400f801101d5) (w 0xcfa058c0050fce 0x37c1148c070316 0x1a64058857f10d2 0x1ecc69981090d82)))) (q (q (q (w 0x2c600287e7108a 0x24169817f0165 0x2ce002809f014e 0x301c0cc80e301dd) (w 0x5a471040df8166 0x2cd4498885681d7 0x42607a8726820f 0x4241a98011020d)) (q (w 0x216a083c01f000a 0x15842fb87b101f2 0x352401780ef166a 0x1bfc39d8107180e) (w 0x1b0447383030d32 0x7c0028d6f0016 0xbe05880df0136 0x6dc05481cd1759))) (q (q (w 0x35bc4c4806281bf 0x2d40874063800a 0x15fc0988063020a 0xfc05880b3005e) (w 0x2c18180da80c7 0x7c002809f006a 0x2c401780630136 0x6140708008805f)) (q (w 0x1f941ad80050022 0xd601787ab0162 0x1ff4057804f0049 0x1bc44b880a712ae) (w 0xd6c075833d0ff2 0x9600287ab0fde 0xc0bc80bb021d 0x13e2bf81b90262)))))) (q (q (q (q (q (w 0x1fd41148025020a 0x2c43f28005006a 0x4406c4025805e 0x3ac3fc808f0f0a) (w 0x1f94012801f0136 0x76c058802f0f56 0x9601e8049000a 0x1401180a31419)) (q (w 0x20201ac0a7005f 0x21c427680090066 0x1f42019c7b310c6 0x13c03d810501ce) (w 0x301c43880330022 0x21143d98865006a 0xd4c084403390c6 0x2c37983030676))) (q (q (w 0x1ecc43181c70e8a 0x2c0438732806b 0x21a465c82290586 0x1401a8f330022) (w 0xcc00f8de1108a 0x1a201ac7b310c6 0x44438886300a6 0xd460388710036)) (q (w 0x14019801f1bc2 0xd60a08033908a 0x10200dc01b003d 0xf7c39740418312) (w 0x1e5468c84c108ce 0x1640eb84230906 0x21b40c4801d045e 0x7c6f084e7000a)))) (q (q (q (w 0xcc3d980250082 0x6a00ec03510e2 0x21c400e80110082 0x144228033006a) (w 0x6240d3401b804a 0xce297806c803b 0x2f0200dc03d0035 0x62408d80a900fe)) (q (w 0x213408680ea806b 0x854679404f8f76 0x3d406e8109071e 0x108c036402f805e) (w 0x101c07d87170052 0x2de429784370942 0x118c4ac8b9719aa 0x1bfc4e182d30976))) (q (q (w 0x27cc05c870512ae 0x3aa014c9310e06 0x143dd884d01c6 0x6c012858f0052) (w 0x240178c07000a 0x13a014c005030e 0x39c3ec404f8ac6 0x30c46988b700f6)) (q (w 0x13c42b88ad0f86 0x301c014801f1a92 0xa600d8005005e 0x4844c2873b0225) (w 0xe3c241815f09b2 0x33bc00f810900ce 0x4401a80230056 0x19a017c0250052))))) (q (q (q (q (w 0x1bc439884c50906 0x4341ad83e7067a 0x1eec4268c6d1152 0x33bc01a801f005e) (w 0x9400280230022 0x92017c0290036 0x1fc0a2404f806a 0x14086811d1782)) (q (w 0x14bc37540538312 0x1efc11480ed0672 0xc0c00280530f8e 0xf9c02240538016) (w 0x14c3dd88b11152 0x352400f808f03b6 0xbc603804f0022 0x6e012801b0052))) (q (q (w 0x8ec0b3803102dd 0x7dc10680a1017e 0x1ec0b580951782 0xa40c480170036) (w 0x940278005005e 0x7c021800a8037 0x6c020853b00b2 0x2e01e80250312)) (q (w 0xe6200dc09f00ad 0x3540b785ad01e2 0x297420d813b03c2 0x80428b89010996) (w 0x63408081f1021e 0x37c00b807b016a 0x14026816d002a 0x64051823101fa)))) (q (q (q (w 0x96005805d0bee 0x297404581e10199 0x8e4065823b0402 0x6340f88101011e) (w 0x2d401f819d0466 0xb400a80df00f6 0x31c0b680190262 0x15fc005805d0056)) (q (w 0x1740028025141a 0x6200ac0490016 0x2e0058015006a 0x5643880b710d1) (w 0x3bc41698d6b0291 0x213442d885710a6 0x138448b4025908a 0x338a014c01f0232))) (q (q (w 0x14fc02a402b86ba 0xb600580f70382 0x19c0c0850f02c9 0xbe0bb800b011e) (w 0x2400dc01b0009 0x1d9c0fa4009816a 0x2441aa82890bba 0x46464589511b8e)) (q (w 0x61c002403185a6 0x15fc017802d0083 0x5fc002402f805a 0x10e42b884d108a) (w 0x59428785cb03a9 0x15fc021800b00ce 0x6a017c02f005a 0x21c40028029016a))))))) (q (q (q (q (q (q (w 0xc200dc86310da 0xd7445f8827013e 0xc0c1698a95141e 0x3ba014c1190006) (w 0x142c7802900e2 0x26004801f0232 0x41408c807d003d 0x22b44cd82d3152a)) (q (w 0x1400183030012 0x17a004c02f0036 0xb4c4278ef1015a 0x1401f801f10ae) (w 0xbc42d884d108a 0xb4c54a40098012 0x2600880088037 0x9c014c1050001))) (q (q (w 0x8a418180b5000a 0x2ab2018c00510d2 0x9e04f80270056 0x12015c6790c41) (w 0x15fc1198303004e 0x15fc09880b50052 0x15fc09882330062 0x218a014c009005e)) (q (w 0x5608c8005002a 0x9a018c11501d9 0x46400280030606 0x24014801f002a) (w 0x1cf408a4015805e 0x7c028804716c2 0x1bfc044812e804f 0x1f3c47382cd084e)))) (q (q (q (w 0x60c0d888f71052 0x3b32014c84f02e2 0x3cc062807900e6 0xa411c80438206) (w 0x4d422c84650f26 0x211400580270906 0xf9c778899710aa 0x213405b8111004a)) (q (w 0x24429802f10b6 0x5401f801f000a 0xa60018303032a 0x115c166806b025d) (w 0x1b0438f80910362 0xf9c02880470e66 0x109c03a4045803e 0x10a023c8291286))) (q (q (w 0x1e4c11c804702e2 0x120c09a845908ca 0xa41b280bd008a 0x213c401800b044e) (w 0x947788855108a 0x2dc088811707ce 0x214c017885b109a 0xfc00f80050012)) (q (w 0xc1818195002a 0x4cc33c80e48053 0x16cc11c823b0c42 0x9c48e87930906) (w 0x216c42688450806 0x5ac42983e7132e 0xfc00f802f004a 0x242bf8005002a))))) (q (q (q (q (w 0xa40018303032a 0x166c2f08456804b 0x1b743708a530e46 0xda41b280bd0562) (w 0x21144278029004a 0x45c1f38ef110aa 0x216c42680b70222 0x140048853005e)) (q (w 0x2600a803f003e 0x1f43fc81050035 0x563f280050022 0x1bf432f83ff012d) (w 0xb3439e877317c2 0x214568897105a6 0x1419d8a951462 0x1fe200dc4e10b1e))) (q (q (w 0x138400285630022 0x561818015003e 0x25cc03285b30055 0x431f81050252) (w 0x5ac00580b5033a 0x7c2708030804b 0x1e2c0b5823b004a 0xb2c16887f912ae)) (q (w 0x24fc1c481430de2 0x542bf87f50452 0x14001800f0606 0x1ff403087e70fca) (w 0xf401780090fde 0x108c01940098092 0x1c943a280830abe 0x26c200ac2d30192)))) (q (q (q (w 0x7c23580691a32 0x73c09287bd0f2a 0xe40c48b9902ce 0x218c435887110da) (w 0x3c004800b000a 0x2c09281dc801f 0x22ac5a78082804b 0x32400a87250ece)) (q (w 0x41454a401585a6 0x24c0b38793006e 0xc1818015011a 0x2540e7813705a6) (w 0xb4007800b000a 0x841d840158012 0x3440e787bd0f4a 0x207c469801b020a))) (q (q (w 0x1c445688b70fb2 0x1403d801510ae 0xc181800b028e 0x7c0c4802d001e) (w 0x3e0088009004a 0xd400440118082 0x3a0c0ab8420802b 0x1c03c83fb1732)) (q (w 0x1834074842d00b6 0x4fc33d89230c1e 0x5640368da501fe 0x6240ca80030016) (w 0x9dc3098420800f 0x554140821d0b9e 0x2545e0815702a6 0x48c06b813d07f6)))))) (q (q (q (q (w 0x6240ca800b000a 0x33a002c007023e 0x2f0403b8cc301fe 0x624001800502ce) (w 0x5400880090046 0x2c004804b001e 0xec0658398800b 0x2400e8004800f)) (q (w 0x640c680a4800b 0xfcc0604009800a 0x2d400480070252 0x1400c800b002e) (w 0x409480ca800f 0x2c05a80090466 0x15fc00280190262 0x161e68001800e))) (q (q (w 0x2003c00d0001 0xf1c00040098796 0x3600980008017 0x262007c3c90001) (w 0x460068007002e 0x41408c80c110e9 0x21240b8852f051e 0x21e401e80c501a6)) (q (w 0x3c000800b0012 0x1fac3a1887908c6 0x5c003800d0002 0x24007809d0092) (w 0x1cec57f815c801b 0x5c429781b111ce 0x21d443c80c501a6 0x2400780010016)))) (q (q (w 0x2b6c00c8a288017 0x19c00584bb0232 0xc181803d1092 0x43f580c502e2) (w 0xe002800f0012 0x234055815b1c19 0x5c43f58003187e 0x21e4069852f018a)) (w 0x4008800d00de 0x6240078009000e 0x4800f018a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h16 h39 h55 h59 h61 h93 h94 h95 h109 h117 h123 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576214 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3982,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 (R u1 Z840 1) 18),(R u34 Z1801 34),Z2878⟩,⟨⟨(R Z272 u2 2),Z4091,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u93 Z1057 93),(R Z2062 u103 103),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨(R Z507 u66 66),Z1231,Z2259,Z3616⟩,⟨(R u93 Z652 93),Z1432,(R u34 (R u18 Z2557 18) 34),Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4010,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 (R Z916 u66 66) 82),Z1850,(R Z2911 u128 128)⟩,⟨⟨Z328,Z4121,Z328,Z328⟩,(R u82 Z1121 82),(R u34 Z2128 34),Z3341⟩,⟨Z542,(R u18 Z1303 18),(R u109 Z2311 109),Z3684⟩,⟨Z701,(R (R (R u93 Z1499 93) u95 95) u125 125),Z2627,Z3912⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4031,(R u65 Z130 65),(R u65 Z130 65)⟩,Z962,(R u98 Z1938 98),Z2968⟩,⟨⟨Z380,Z4150,Z380,Z380⟩,(R Z1176 u95 95),(R (R Z2193 u47 47) u59 59),Z3463⟩,⟨Z562,Z1369,(R u126 (R u109 Z2365 109) 126),Z3762⟩,⟨(R Z771 u95 95),(R u34 (R u1 Z1666 1) 34),Z2679,(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4068,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z986 18),(R u39 Z2017 39),(R Z3095 u59 59)⟩,⟨(R u1 Z424 1),Z1210,Z2229,Z3542⟩,⟨Z609,Z1404,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3829⟩,⟨Z817,(R u98 (R Z1745 u66 66) 98),(R u61 Z2717 61),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3988,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1814 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R Z295 u66 66),Z4095,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u18 Z1081 18),(R u109 Z2091 109),Z3317⟩,⟨Z518,Z1265,Z2266,Z3620⟩,⟨(R u109 (R u93 Z660 93) 109),Z1438,(R u98 (R u82 Z2583 82) 98),Z3896⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4014,(R u1 Z101 1),(R u1 Z101 1)⟩,Z935,(R Z1877 u45 45),(R u61 Z2919 61)⟩,⟨⟨Z334,Z4135,Z334,Z334⟩,(R Z1150 u31 31),(R u98 Z2145 98),Z3378⟩,⟨Z547,(R u82 Z1316 82),(R (R u109 Z2326 109) u125 125),Z3706⟩,⟨(R Z721 u94 94),Z1606,(R Z2642 u123 123),Z3916⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4037,(R Z165 u2 2),(R Z165 u2 2)⟩,Z966,(R u98 Z1949 98),Z2995⟩,⟨⟨Z400,Z4156,Z400,Z400⟩,(R Z1181 u95 95),Z2203,Z3488⟩,⟨Z574,(R Z1388 u95 95),Z2370,Z3784⟩,⟨(R Z776 u95 95),(R u98 (R u65 Z1692 65) 98),Z2683,Z3940⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4073,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1000 82),Z2025,Z3113⟩,⟨(R u65 Z443 65),Z1214,Z2235,Z3561⟩,⟨Z614,Z1412,Z2474,Z3843⟩,⟨Z821,(R u39 Z1764 39),Z2753,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3996,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z902 82),(R u98 Z1828 98),Z2889⟩,⟨⟨(R u39 Z309 39),Z4099,(R u39 Z309 39),(R u39 Z309 39)⟩,(R u18 Z1093 18),(R u109 Z2102 109),Z3324⟩,⟨Z525,(R u93 Z1274 93),Z2270,Z3637⟩,⟨Z677,Z1442,Z2597,Z3900⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4021,(R u65 Z116 65),(R u65 Z116 65)⟩,Z948,(R u34 Z1910 34),Z2947⟩,⟨⟨(R Z349 u103 103),Z4139,(R Z349 u103 103),(R Z349 u103 103)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2157 98),Z3432⟩,⟨Z554,(R u82 Z1334 82),Z2342,Z3722⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z1631 u16 16) u31 31) u64 64),(R Z2646 u123 123),Z3923⟩⟩,⟨⟨⟨Z175,Z4043,Z175,Z175⟩,(R u18 Z971 18),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u126 Z3004 126)⟩,⟨⟨Z404,Z4162,Z404,Z404⟩,Z1190,Z2218,Z3495⟩,⟨Z594,(R (R Z1393 u95 95) u123 123),(R u127 Z2418 127),Z3792⟩,⟨Z809,(R u34 (R Z1729 u2 2) 34),Z2693,Z3946⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4077,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1010 82),Z2053,(R (R Z3120 u123 123) u128 128)⟩,⟨(R u65 Z450 65),Z1218,Z2250,Z3578⟩,⟨Z618,Z1423,(R Z2485 u128 128),Z3854⟩,⟨Z825,Z1782,Z2795,Z3973⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4006,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z909 82),(R u98 Z1838 98),(R Z2906 u128 128)⟩,⟨⟨(R u39 Z316 39),Z4117,(R u39 Z316 39),(R u39 Z316 39)⟩,(R u82 Z1108 82),Z2114,Z3333⟩,⟨Z531,(R u18 Z1290 18),(R u109 Z2303 109),Z3651⟩,⟨Z681,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3905⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4027,(R u65 Z126 65),(R u65 Z126 65)⟩,Z952,(R u34 Z1924 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z353,Z4146,Z353,Z353⟩,Z1162,(R u98 Z2163 98),Z3445⟩,⟨Z558,(R (R Z1363 u31 31) u59 59),(R u109 Z2357 109),Z3756⟩,⟨Z752,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2665,Z3929⟩⟩,⟨⟨⟨Z186,Z4047,Z186,Z186⟩,(R u18 Z982 18),Z2011,Z3091⟩,⟨(R u1 Z414 1),Z1197,Z2223,Z3505⟩,⟨Z600,Z1399,Z2435,Z3813⟩,⟨Z813,(R u98 Z1736 98),(R u61 Z2705 61),Z3957⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4086,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1023,(R Z2058 u103 103),(R u126 Z3220 126)⟩,⟨Z472,Z1225,Z2255,Z3585⟩,⟨Z645,Z1427,Z2512,Z3862⟩,⟨Z830,(R Z1795 u103 103),(R u127 Z2841 127),Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3983,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 (R u65 Z859 65) 82),(R u34 Z1803 34),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z275,Z4092,Z275,Z275⟩,(R u93 Z1063 93),Z2064,(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨(R Z510 u66 66),Z1235,Z2261,Z3617⟩,⟨(R u109 (R u93 Z654 93) 109),Z1433,(R u34 (R u18 Z2560 18) 34),Z3875⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4011,(R u1 Z92 1),(R u1 Z92 1)⟩,Z917,Z1852,Z2912⟩,⟨⟨Z329,Z4122,Z329,Z329⟩,(R Z1126 u94 94),(R u34 Z2131 34),Z3351⟩,⟨Z543,(R u18 Z1305 18),(R u109 Z2315 109),Z3686⟩,⟨(R Z718 u94 94),Z1512,Z2632,(R Z3913 u117 117)⟩⟩,⟨⟨⟨Z139,Z4032,Z139,Z139⟩,Z963,(R u98 Z1942 98),Z2969⟩,⟨⟨Z382,(R Z4153 u117 117),Z382,Z382⟩,(R Z1177 u95 95),(R (R Z2195 u47 47) u59 59),Z3464⟩,⟨Z563,Z1370,(R u126 Z2367 126),Z3763⟩,⟨(R Z773 u95 95),(R u34 (R u1 Z1668 1) 34),Z2680,Z3936⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4070,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z997 82),(R u39 Z2019 39),(R (R Z3096 u59 59) u64 64)⟩,⟨(R u1 Z426 1),Z1211,Z2230,Z3543⟩,⟨Z610,Z1406,(R (R Z2461 u16 16) u64 64),Z3830⟩,⟨Z818,Z1746,(R u61 Z2718 61),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3990,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z891 18),(R u34 Z1815 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R Z298 u66 66),Z4096,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1082 18),Z2093,Z3318⟩,⟨Z519,(R u93 Z1267 93),Z2267,Z3632⟩,⟨(R u109 (R u93 Z663 93) 109),Z1439,(R u98 (R u82 Z2586 82) 98),Z3897⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4017,(R u1 Z102 1),(R u1 Z102 1)⟩,Z936,(R u109 Z1887 109),Z2922⟩,⟨⟨Z340,(R Z4136 u117 117),Z340,Z340⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2148 98),Z3395⟩,⟨Z548,(R u82 Z1322 82),(R (R u109 Z2327 109) u125 125),Z3716⟩,⟨Z724,Z1617,Z2643,Z3919⟩⟩,⟨⟨⟨Z172,Z4039,Z172,Z172⟩,Z967,(R u98 Z1950 98),(R u126 Z2997 126)⟩,⟨⟨Z401,(R Z4158 u117 117),Z401,Z401⟩,Z1182,Z2205,Z3489⟩,⟨(R Z588 u16 16),(R (R Z1389 u95 95) u123 123),(R u126 Z2375 126),Z3787⟩,⟨Z804,(R u98 (R u65 Z1694 65) 98),Z2690,Z3942⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4074 u117 117),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1007 82),Z2031,Z3117⟩,⟨(R u65 Z446 65),Z1215,Z2240,Z3572⟩,⟨Z615,Z1413,Z2476,Z3847⟩,⟨Z822,Z1770,(R Z2778 u62 62),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3999,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z903 82),(R u98 Z1829 98),Z2895⟩,⟨⟨(R u39 Z310 39),Z4100,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u18 Z1094 18),(R u109 Z2103 109),Z3325⟩,⟨Z528,(R u93 Z1280 93),Z2271,Z3639⟩,⟨Z678,Z1444,Z2604,Z3901⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4023,(R u65 Z117 65),(R u65 Z117 65)⟩,Z949,(R u34 Z1912 34),Z2948⟩,⟨⟨(R Z350 u103 103),(R Z4143 u117 117),(R Z350 u103 103),(R Z350 u103 103)⟩,Z1156,(R u98 Z2158 98),Z3434⟩,⟨Z555,(R Z1337 u94 94),Z2344,Z3724⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1649,Z2647,Z3925⟩⟩,⟨⟨⟨Z176,Z4044,Z176,Z176⟩,(R u18 Z972 18),(R (R (R u39 Z1982 39) u47 47) u55 55),(R u126 Z3010 126)⟩,⟨⟨Z405,Z4163,Z405,Z405⟩,Z1191,(R Z2219 u123 123),Z3496⟩,⟨Z596,Z1394,(R u127 (R u109 Z2420 109) 127),Z3794⟩,⟨Z810,(R u98 Z1730 98),Z2696,Z3948⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4081,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1011 82),Z2054,(R (R Z3122 u123 123) u128 128)⟩,⟨(R u65 Z452 65),Z1222,Z2252,Z3579⟩,⟨Z619,Z1424,(R Z2486 u128 128),Z3858⟩,⟨Z826,Z1792,(R u126 Z2799 126),Z3974⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4007 u117 117),Z88,Z88⟩,(R u82 Z910 82),(R u98 Z1839 98),(R Z2907 u128 128)⟩,⟨⟨Z317,Z4118,Z317,Z317⟩,(R u82 Z1109 82),Z2117,Z3335⟩,⟨Z532,(R u18 Z1293 18),(R u109 Z2306 109),Z3670⟩,⟨Z690,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3907⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4028,(R u65 Z127 65),(R u65 Z127 65)⟩,Z953,(R u98 Z1932 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z363,Z4147,Z363,Z363⟩,Z1167,Z2170,Z3449⟩,⟨Z559,(R (R Z1364 u31 31) u59 59),(R u126 (R u109 Z2358 109) 126),Z3758⟩,⟨Z754,(R (R Z1657 u95 95) u128 128),Z2670,Z3931⟩⟩,⟨⟨⟨Z187,Z4048,Z187,Z187⟩,(R u18 Z983 18),(R u39 Z2013 39),(R (R Z3092 u59 59) u64 64)⟩,⟨(R u1 Z417 1),Z1199,Z2224,Z3536⟩,⟨Z606,Z1400,(R (R Z2456 u47 47) u64 64),Z3817⟩,⟨Z814,(R u98 Z1737 98),(R u61 Z2708 61),Z3958⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4088,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1027,(R Z2059 u103 103),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z486,Z1226,Z2256,Z3602⟩,⟨Z646,Z1428,(R Z2537 u117 117),Z3863⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1798 u103 103),(R u127 Z2850 127),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3984,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R u65 Z862 65) 82),(R u34 Z1811 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z287,(R Z4093 u117 117),Z287,Z287⟩,(R Z1072 u117 117),Z2080,(R u127 Z3260 127)⟩,⟨Z512,(R Z1260 u29 29),Z2262,Z3618⟩,⟨(R u93 Z656 93),Z1436,(R u34 (R u18 Z2561 18) 34),Z3881⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4012,(R u1 Z99 1),(R u1 Z99 1)⟩,Z922,(R u39 Z1855 39),(R u61 Z2917 61)⟩,⟨⟨Z331,Z4133,Z331,Z331⟩,Z1129,(R u34 Z2134 34),Z3355⟩,⟨Z545,(R u18 Z1306 18),(R (R u109 Z2323 109) u125 125),Z3688⟩,⟨Z719,Z1514,Z2633,Z3914⟩⟩,⟨⟨⟨Z146,Z4035,Z146,Z146⟩,Z964,(R u98 Z1943 98),(R Z2990 u62 62)⟩,⟨⟨Z383,Z4154,Z383,Z383⟩,(R Z1179 u95 95),(R (R Z2196 u47 47) u59 59),Z3465⟩,⟨Z564,Z1375,Z2368,Z3764⟩,⟨(R Z774 u95 95),(R u34 (R u1 Z1669 1) 34),Z2681,Z3937⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4071,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z998 82),(R u39 Z2020 39),Z3111⟩,⟨(R u65 Z437 65),Z1212,Z2231,Z3559⟩,⟨Z612,Z1407,Z2463,Z3831⟩,⟨Z819,(R u39 Z1751 39),(R u61 Z2720 61),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3992,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),Z2886⟩,⟨⟨Z300,Z4097,Z300,Z300⟩,(R u18 Z1087 18),(R u109 Z2096 109),Z3321⟩,⟨Z522,(R u93 Z1268 93),Z2268,Z3633⟩,⟨(R u109 (R u93 Z664 93) 109),Z1440,(R u98 (R u82 Z2587 82) 98),Z3898⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4019,(R u1 Z104 1),(R u1 Z104 1)⟩,Z940,(R (R Z1901 u103 103) u117 117),(R u61 Z2929 61)⟩,⟨⟨Z343,Z4137,Z343,Z343⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2151 98),Z3397⟩,⟨Z550,(R u82 Z1323 82),(R (R u109 Z2328 109) u125 125),Z3719⟩,⟨(R (R Z746 u16 16) u47 47),(R (R (R Z1629 u16 16) u31 31) u64 64),(R Z2644 u123 123),Z3921⟩⟩,⟨⟨⟨Z173,Z4041,Z173,Z173⟩,Z969,(R u39 Z1959 39),(R u126 Z2998 126)⟩,⟨⟨Z402,(R Z4159 u117 117),Z402,Z402⟩,Z1184,Z2214,Z3491⟩,⟨(R Z590 u16 16),(R (R Z1390 u95 95) u123 123),(R u127 (R u109 Z2411 109) 127),Z3789⟩,⟨Z805,(R u98 (R u65 Z1695 65) 98),Z2691,Z3943⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4075,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1008 82),Z2051,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u65 Z447 65),Z1216,Z2242,Z3575⟩,⟨Z616,Z1418,(R Z2482 u128 128),Z3848⟩,⟨Z823,Z1780,(R u126 Z2793 126),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4000,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z906 82),(R u98 Z1836 98),Z2897⟩,⟨⟨Z314,Z4115,Z314,Z314⟩,(R u18 Z1095 18),Z2106,Z3327⟩,⟨Z529,Z1285,Z2273,Z3641⟩,⟨Z679,Z1446,(R (R Z2615 u55 55) u59 59),Z3903⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4025,(R u65 Z118 65),(R u65 Z118 65)⟩,Z950,(R u34 Z1916 34),Z2958⟩,⟨⟨(R Z351 u103 103),(R Z4144 u117 117),(R Z351 u103 103),(R Z351 u103 103)⟩,Z1158,(R u98 Z2160 98),Z3437⟩,⟨Z556,Z1341,(R (R Z2354 u45 45) u62 62),Z3726⟩,⟨(R (R Z750 u31 31) u47 47),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2652,Z3926⟩⟩,⟨⟨⟨Z184,(R Z4045 u117 117),Z184,Z184⟩,(R u18 Z973 18),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3015⟩,⟨⟨Z406,Z4165,Z406,Z406⟩,Z1192,(R Z2221 u123 123),Z3498⟩,⟨Z597,Z1395,(R u127 (R u109 Z2424 109) 127),Z3800⟩,⟨Z811,(R u98 Z1732 98),Z2697,Z3950⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4082,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1012 82),Z2055,(R Z3123 u128 128)⟩,⟨Z460,Z1223,Z2253,Z3581⟩,⟨Z620,Z1425,(R Z2487 u128 128),Z3860⟩,⟨Z827,(R Z1793 u103 103),(R Z2802 u117 117),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4008 u117 117),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z912 82),(R u98 Z1840 98),(R Z2909 u128 128)⟩,⟨⟨(R u39 Z318 39),(R Z4119 u117 117),(R u39 Z318 39),(R u39 Z318 39)⟩,(R u82 Z1114 82),(R u34 Z2122 34),Z3337⟩,⟨Z539,(R u18 Z1297 18),(R u109 Z2307 109),Z3680⟩,⟨Z691,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z2621,Z3909⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4029 u117 117),(R u65 Z128 65),(R u65 Z128 65)⟩,Z960,(R u98 Z1936 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z377 u16 16),Z4148,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1168,Z2179,Z3460⟩,⟨Z560,(R (R Z1366 u31 31) u59 59),(R u126 (R u109 Z2361 109) 126),Z3760⟩,⟨Z757,Z1659,Z2671,Z3933⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4065,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u18 Z984 18),(R u39 Z2014 39),(R (R Z3093 u59 59) u64 64)⟩,⟨(R u1 Z420 1),Z1200,Z2226,Z3539⟩,⟨Z607,Z1401,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3823⟩,⟨Z815,(R u98 Z1739 98),(R u61 Z2709 61),Z3959⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4089,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1039,(R Z2060 u103 103),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨Z497,Z1227,Z2257,Z3613⟩,⟨(R u93 Z647 93),Z1429,(R Z2539 u117 117),Z3864⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,(R (R Z2855 u103 103) u117 117),Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3987,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 (R u65 Z864 65) 82),(R u34 Z1813 34),(R Z2882 u55 55)⟩,⟨⟨Z288,(R Z4094 u117 117),Z288,Z288⟩,Z1076,(R Z2089 u45 45),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z513,(R u93 Z1262 93),Z2265,Z3619⟩,⟨(R u93 Z658 93),Z1437,(R u98 (R u82 Z2577 82) 98),Z3895⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4013,(R u1 Z100 1),(R u1 Z100 1)⟩,Z924,(R u39 Z1868 39),(R u61 Z2918 61)⟩,⟨⟨Z332,Z4134,Z332,Z332⟩,Z1135,(R u34 Z2137 34),Z3359⟩,⟨Z546,(R u18 Z1308 18),(R (R u109 Z2325 109) u125 125),Z3703⟩,⟨(R Z720 u94 94),(R (R Z1525 u29 29) u62 62),(R Z2641 u123 123),Z3915⟩⟩,⟨⟨⟨Z159,Z4036,Z159,Z159⟩,Z965,(R u98 Z1948 98),(R u126 Z2992 126)⟩,⟨⟨Z394,Z4155,Z394,Z394⟩,(R Z1180 u95 95),Z2200,Z3467⟩,⟨Z565,Z1381,(R u126 Z2369 126),Z3765⟩,⟨(R Z775 u95 95),(R u98 (R u65 Z1689 65) 98),Z2682,Z3938⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4072,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z999 82),(R u39 Z2021 39),Z3112⟩,⟨(R u65 Z440 65),Z1213,Z2233,Z3560⟩,⟨Z613,Z1411,Z2468,Z3832⟩,⟨Z820,(R u39 Z1763 39),(R Z2723 u55 55),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3995,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z901 82),(R u98 Z1827 98),Z2888⟩,⟨⟨Z308,Z4098,Z308,Z308⟩,(R u18 Z1089 18),(R u109 Z2097 109),Z3323⟩,⟨Z524,(R u93 Z1273 93),Z2269,Z3635⟩,⟨Z671,Z1441,Z2594,Z3899⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4020,(R u65 Z115 65),(R u65 Z115 65)⟩,Z941,Z1905,Z2946⟩,⟨⟨(R Z348 u103 103),Z4138,(R Z348 u103 103),(R Z348 u103 103)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2154 98),Z3399⟩,⟨Z551,(R u82 Z1329 82),Z2329,Z3721⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z2645 u123 123),Z3922⟩⟩,⟨⟨⟨Z174,Z4042,Z174,Z174⟩,Z970,(R u39 Z1965 39),(R u126 Z3003 126)⟩,⟨⟨Z403,(R Z4160 u117 117),Z403,Z403⟩,Z1187,(R Z2217 u123 123),Z3493⟩,⟨Z593,(R (R Z1392 u95 95) u123 123),(R u127 Z2414 127),Z3791⟩,⟨Z808,(R u34 Z1723 34),Z2692,Z3944⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4076,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1009 82),Z2052,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u65 Z449 65),Z1217,Z2247,Z3577⟩,⟨Z617,Z1421,(R Z2484 u128 128),Z3849⟩,⟨Z824,Z1781,(R u126 Z2794 126),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4003,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z907 82),(R u98 Z1837 98),Z2898⟩,⟨⟨(R u39 Z315 39),Z4116,(R u39 Z315 39),(R u39 Z315 39)⟩,(R u82 Z1103 82),(R u109 Z2109 109),Z3328⟩,⟨Z530,Z1288,Z2275,Z3644⟩,⟨Z680,(R u93 Z1490 93),(R (R Z2616 u55 55) u59 59),Z3904⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4026,(R u65 Z125 65),(R u65 Z125 65)⟩,Z951,(R u34 Z1922 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z352 u103 103),Z4145,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1159,(R u98 Z2161 98),Z3439⟩,⟨Z557,Z1349,(R u109 Z2356 109),Z3745⟩,⟨Z751,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2664,Z3927⟩⟩,⟨⟨⟨Z185,Z4046,Z185,Z185⟩,(R u18 Z981 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3071⟩,⟨(R u1 Z411 1),Z1196,(R Z2222 u123 123),Z3500⟩,⟨Z598,Z1398,(R u127 Z2427 127),Z3803⟩,⟨Z812,(R u98 Z1735 98),Z2699,(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4085,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1021,Z2056,(R u63 (R u61 Z3135 61) 63)⟩,⟨Z471,Z1224,Z2254,Z3582⟩,⟨(R (R Z643 u29 29) u45 45),Z1426,Z2488,Z3861⟩,⟨Z829,(R Z1794 u103 103),(R u127 Z2837 127),(R Z3976 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4009,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z914 82),(R u98 Z1841 98),(R Z2910 u128 128)⟩,⟨⟨(R u39 Z320 39),Z4120,(R u39 Z320 39),(R u39 Z320 39)⟩,(R u82 Z1115 82),(R u34 Z2125 34),Z3339⟩,⟨Z541,(R u18 Z1299 18),(R u109 Z2309 109),Z3683⟩,⟨Z698,(R (R (R u93 Z1498 93) u94 94) u125 125),Z2623,Z3910⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4030,(R u65 Z129 65),(R u65 Z129 65)⟩,Z961,(R u98 Z1937 98),Z2965⟩,⟨⟨(R Z378 u16 16),Z4149,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1171,(R (R Z2191 u47 47) u59 59),Z3462⟩,⟨Z561,(R (R Z1367 u31 31) u59 59),(R u126 (R u109 Z2363 109) 126),Z3761⟩,⟨Z759,(R u34 (R u1 Z1663 1) 34),Z2678,Z3934⟩⟩,⟨⟨⟨Z194,Z4066,Z194,Z194⟩,(R u18 Z985 18),(R u39 Z2016 39),(R (R Z3094 u59 59) u64 64)⟩,⟨(R u1 Z423 1),Z1202,Z2228,Z3540⟩,⟨Z608,Z1403,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3826⟩,⟨Z816,(R u98 Z1742 98),Z2710,Z3961⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4090,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u93 Z1051 93),(R Z2061 u103 103),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨Z498,Z1228,Z2258,Z3614⟩,⟨(R u93 Z650 93),Z1430,(R u34 (R u18 Z2551 18) 34),Z3866⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1800 34),Z2859,Z3981⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
