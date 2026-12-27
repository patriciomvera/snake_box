import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2577049 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 12482797626) (lf 155655) (lf 155655)) (lf 3825606697) (lf 120410819158163) (lf 16712130803)) (node (node (lf 1171471) (lf 136354072559706) (lf 1171471) (lf 1171471)) (lf 2007189) (lf 136904298930391) (lf 3391773)) (node (lf 3691175943) (lf 12953559227) (lf 139103322218701) (lf 3490135)) (node (lf 8117288054694580748428) (lf 15638012103) (lf 7315742819) (lf 123154966773776))) (node (node (node (lf 2617434119) (lf 119859653066816) (lf 2617434119) (lf 2617434119)) (lf 3288702989) (lf 5973385237) (lf 1693419987324829752)) (node (node (lf 720655664502898824) (lf 138553901154406) (lf 720655664502898824) (lf 720655664502898824)) (lf 1107986675685277846) (lf 1794139) (lf 3244331)) (node (lf 84628054252196339615170568) (lf 1441187618644951072) (lf 1585320401323098144) (lf 3539297)) (node (lf 6509830173) (lf 981896882577490058) (lf 16980484331) (lf 123155503644696))) (node (node (node (lf 110511187370119) (lf 15435874371) (lf 110511187370119) (lf 110511187370119)) (lf 1369121227708629008) (lf 122610110882003) (lf 139104597410012)) (node (lf 10403094675) (lf 16711622839) (lf 999920078253867162) (lf 3326265)) (node (lf 50029725442067) (lf 1728707) (lf 827491) (lf 3424627)) (node (lf 88521223381137) (lf 15906480269) (lf 1990771) (lf 126454307012636))) (node (node (node (lf 13624254603) (lf 16241279054) (lf 13624254603) (lf 13624254603)) (lf 16308986035) (lf 66526426882133) (lf 3547567)) (node (lf 10268876947) (lf 102816351084699) (lf 68725987057693) (lf 3260741)) (node (lf 981886983818403986) (lf 56630687883271) (lf 128108608413863) (lf 3416479)) (node (lf 417827) (lf 1513252360850833424) (lf 66528306159701) (lf 16912449571)))) (node (node (node (node (lf 1597575) (lf 119859250413626) (lf 1597575) (lf 1597575)) (lf 1400875) (lf 133605092909203) (lf 16577880295)) (node (node (lf 5301723147) (lf 128657893703776) (lf 5301723147) (lf 5301723147)) (lf 11437233557518980268054) (lf 136903762043033) (lf 3408159)) (node (lf 84023517546404981246148614) (lf 16980091067) (lf 139103053652125) (lf 3359067)) (node (lf 8117414157133615890572) (lf 15638012041) (lf 7181262891) (lf 133050571571216))) (node (node (node (lf 11208302727) (lf 128655746220096) (lf 11208302727) (lf 11208302727)) (lf 11879669927) (lf 14832804051) (lf 1121531563521933496)) (node (node (lf 1204243) (lf 136355683172466) (lf 1204243) (lf 1204243)) (lf 35737953558569) (lf 1558296054712582170) (lf 3244337)) (node (lf 119309428007049) (lf 869298094524989600) (lf 123709958095064) (lf 3211625)) (node (lf 4362346513) (lf 630859) (lf 138554371817676) (lf 136349643374616))) (node (node (node (lf 1138699) (lf 16241279043) (lf 1138699) (lf 1138699)) (lf 12953460881) (lf 122610110881943) (lf 2023647)) (node (lf 12013723795) (lf 12953526425) (lf 1810525) (lf 3506491)) (node (lf 6107127819) (lf 11953940565911115726914) (lf 1892455) (lf 3309941)) (node (lf 123705863938193) (lf 5302181903) (lf 1666395641519685682) (lf 138548935098396))) (node (node (node (lf 11476885643) (lf 123159664394326) (lf 11476885643) (lf 11476885643)) (lf 133602945163411) (lf 53332287348761) (lf 3244303)) (node (lf 10537345173) (lf 103366643761306) (lf 105181121531399715324264476) (lf 3211591)) (node (lf 51129237069845) (lf 127008023044231) (lf 1108013067185963174) (lf 3383707)) (node (lf 1368103) (lf 63228026200147) (lf 13724936101522781798484) (lf 13087719478)))) (node (node (node (node (lf 106662426919046) (lf 128655343566906) (lf 106662426919046) (lf 106662426919046)) (lf 15771984011) (lf 8929206032956583854226) (lf 16577781943)) (node (node (lf 9731956871) (lf 15435874405) (lf 9731956871) (lf 9731956871)) (lf 1396146124410372118) (lf 136904298930377) (lf 3178789)) (node (lf 118207768879239) (lf 139101174472861) (lf 9298167940976811278492) (lf 3539291)) (node (lf 157232310468630) (lf 58829979623499) (lf 129207851638955) (lf 100065759117336))) (node (node (node (lf 13355835527) (lf 639043) (lf 13355835527) (lf 13355835527)) (lf 11812552870) (lf 14564368533) (lf 2072701)) (node (lf 5570207763) (lf 66524279136281) (lf 122610379350171) (lf 3309875)) (node (lf 7969822186296669536392) (lf 106115221553312) (lf 123709958062240) (lf 3309933)) (node (lf 53328528777241) (lf 761933) (lf 201217742258254) (lf 102265050841116))) (node (node (node (lf 2885804043) (lf 16912449603) (lf 2885804043) (lf 2885804043)) (lf 63225610002451) (lf 9076798002144061571270) (lf 3195139)) (node (lf 14161436819) (lf 1116998273120780440) (lf 53332555816989) (lf 3408193)) (node (lf 120407060603027) (lf 1745097) (lf 57731273252903) (lf 3424633)) (node (lf 123708011454617) (lf 5302181903) (lf 135805995344051) (lf 639011))) (node (node (node (lf 15944059559947) (lf 133055269191766) (lf 15944059559947) (lf 15944059559947)) (lf 1548467) (lf 66526963769429) (lf 3326229)) (node (lf 1237015) (lf 35738222026781) (lf 123709890977949) (lf 3211601)) (node (lf 85837127663781805736280084) (lf 598087) (lf 1908841) (lf 100065222246416)) (node (lf 12282290311) (lf 63228026183699) (lf 139104664576213) (lf 123157516910646)))) (node (node (node (node (lf 4764803079) (lf 12885450816) (lf 4764803079) (lf 4764803079)) (lf 4094009387) (lf 6241820755) (lf 66528305946681)) (node (node (lf 3288473613) (lf 16912449637) (lf 3288473613) (lf 3288473613)) (lf 135801968418983) (lf 9150593986187843240136) (lf 3326245)) (node (lf 963853893275631750) (lf 35738222010417) (lf 14967070935) (lf 3408225)) (node (lf 1318945) (lf 99740291179273090748661770) (lf 129758144315562) (lf 13087473688))) (node (node (node (lf 7305658333200028598407) (lf 14630469699) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11409866894) (lf 1540279456911474758) (lf 1711436585662906428)) (node (lf 3422773267) (lf 66524279021593) (lf 122610245066907) (lf 3506487)) (node (lf 1946378259) (lf 680003) (lf 133606435250403) (lf 3285391)) (node (lf 35736342700049) (lf 7315496973) (lf 15839592624) (lf 10469621788))) (node (node (node (lf 5033517067) (lf 15033172046) (lf 5033517067) (lf 5033517067)) (lf 12550856883) (lf 9076798002144061472918) (lf 3326211)) (node (lf 46731190542357) (lf 1414163272302936090) (lf 68725987057749) (lf 3547567)) (node (lf 120409073868947) (lf 47834058006599) (lf 128108608643271) (lf 3187075)) (node (lf 1008911880453062800) (lf 5302198289) (lf 1099011914909499570) (lf 15435874339))) (node (node (node (lf 86321394720907) (lf 14630559834) (lf 86321394720907) (lf 86321394720907)) (lf 1515669) (lf 123709622509781) (lf 3490073)) (node (lf 47832447000599) (lf 68723570860061) (lf 121510733389981) (lf 3342675)) (node (lf 121506572230797) (lf 598025) (lf 136904835915977) (lf 13087408144)) (node (lf 126456052375686) (lf 120410953392339) (lf 16980582645) (lf 133053121708086))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13087752250) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288670217) (lf 133604958691475) (lf 16712130791)) (node (node (lf 1140973579) (lf 138553095848026) (lf 1140973579) (lf 1140973579)) (lf 1098981675520901268) (lf 123709622509721) (lf 3490077)) (node (lf 5838659591) (lf 106115557187741) (lf 123709890863261) (lf 3539287)) (node (lf 8117414157133615939732) (lf 13490512009) (lf 7315742795) (lf 9664503824))) (node (node (node (lf 4764917767) (lf 123158187999296) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 6241820693) (lf 136905775456473)) (node (node (lf 792721505079378060) (lf 133056611369066) (lf 792721505079378060) (lf 792721505079378060)) (lf 1107986675685179542) (lf 51133398212635) (lf 3309867)) (node (lf 84628054252200188107210760) (lf 106115557171361) (lf 123710025212121) (lf 3162467)) (node (lf 2214797329) (lf 1053954476615417994) (lf 15906726093) (lf 126454038577176))) (node (node (node (lf 110511187435657) (lf 15436636262) (lf 110511187435657) (lf 110511187435657)) (lf 12953460881) (lf 119311441748167) (lf 139104597409980)) (node (lf 12013707411) (lf 106115288719513) (lf 999920078253801626) (lf 3359035)) (node (lf 50031738724379) (lf 1859779) (lf 860261) (lf 3506547)) (node (lf 106113677893785) (lf 1062970472097464460) (lf 64329148424243) (lf 128653330300956))) (node (node (node (lf 10403045515) (lf 16643981390) (lf 10403045515) (lf 10403045515)) (lf 16308920467) (lf 48934106603545) (lf 3383707)) (node (lf 117108257235091) (lf 846779546229620890) (lf 68725718556701) (lf 3293509)) (node (lf 981886983818403978) (lf 98531217785703672605851654) (lf 135805190037671) (lf 3441021)) (node (lf 811043) (lf 1728595) (lf 68727329415253) (lf 102266795671606)))) (node (node (node (node (lf 1204363) (lf 123157785346106) (lf 1204363) (lf 1204363)) (lf 10994736873683535806474) (lf 133605361344659) (lf 16577880279)) (node (node (lf 5301723143) (lf 133055940280416) (lf 5301723143) (lf 5301723143)) (lf 1396146674501828646) (lf 136904298930389) (lf 3440927)) (node (lf 100615582834835) (lf 139100906021021) (lf 9298167940976811344076) (lf 3391835)) (node (lf 1812127759) (lf 1044953874296258696) (lf 130307900334283) (lf 136349106503696))) (node (node (node (lf 13355786375) (lf 133053792796736) (lf 13355786375) (lf 13355786375)) (lf 11879669903) (lf 16443416787) (lf 1121531563521802424)) (node (node (lf 1543675923) (lf 138554706460786) (lf 1543675923) (lf 1543675923)) (lf 35737953558553) (lf 1558295504352788506) (lf 3309873)) (node (lf 6789122479188201341064) (lf 106115490054320) (lf 1013431976714764448) (lf 3309929)) (node (lf 6509830161) (lf 6241755211) (lf 876647) (lf 138548666662936))) (node (node (node (lf 1006739467) (lf 16241942642) (lf 1006739467) (lf 1006739467)) (lf 1466419) (lf 122609976631495) (lf 2015454)) (node (lf 14161207443) (lf 16711688377) (lf 53332555817045) (lf 3522875)) (node (lf 6107389979) (lf 1646787) (lf 7047274595) (lf 3252619)) (node (lf 123708011454621) (lf 647183) (lf 1666395090623021106) (lf 12214255651))) (node (node (node (lf 13624369291) (lf 14362124374) (lf 13624369291) (lf 13624369291)) (lf 133603213598867) (lf 66526426882121) (lf 3178773)) (node (lf 117108525703317) (lf 102816283967642) (lf 123709890978005) (lf 3342663)) (node (lf 51131384569883) (lf 963880284776317062) (lf 1044962122311188646) (lf 83572547584016)) (node (lf 56628540153895) (lf 63228026216531) (lf 139104933028083) (lf 12214452278)))) (node (node (node (node (lf 1105927) (lf 133053390143546) (lf 1105927) (lf 1105927)) (lf 129205167022219) (lf 8929206034056095482002) (lf 16577650871)) (node (node (lf 79174434898054) (lf 15704342629) (lf 79174434898054) (lf 79174434898054)) (lf 101717107957911) (lf 123709622395033) (lf 3195173)) (node (lf 118209782161559) (lf 16980091037) (lf 9298154428528259072156) (lf 3244381)) (node (lf 157232310468622) (lf 58829979639883) (lf 129758144512202) (lf 102264782405656))) (node (node (node (lf 11208417415) (lf 1597518) (lf 11208417415) (lf 11208417415)) (lf 96768433111182) (lf 16443482325) (lf 68727329235005)) (node (lf 1812127763) (lf 35737953443865) (lf 121510733439131) (lf 3359031)) (node (lf 7969822190145161576584) (lf 1597507) (lf 123709823844512) (lf 3342701)) (node (lf 35736342732817) (lf 893005) (lf 15906709681) (lf 105563585773596))) (node (node (node (lf 5033287691) (lf 16913031292) (lf 5033287691) (lf 5033287691)) (lf 11289668611578869858322) (lf 8191327264458147414166) (lf 3227907)) (node (lf 7748434236364146507923) (lf 1531963) (lf 68725718605909) (lf 3440961)) (node (lf 102814874558603) (lf 1745101) (lf 6913024071) (lf 3449251)) (node (lf 123708011454609) (lf 6510207053) (lf 1108019665061036242) (lf 14362001443))) (node (node (node (lf 24740957921293) (lf 136353804124246) (lf 24740957921293) (lf 24740957921293)) (lf 1466517) (lf 66526963769417) (lf 3211543)) (node (lf 1677910035) (lf 68723839311931) (lf 139103053766869) (lf 3162451)) (node (lf 85837127663781805736280076) (lf 4899528713) (lf 13282128667113555558440) (lf 102264245534736)) (node (lf 15503646887) (lf 102157552558725185994768402) (lf 16980549875) (lf 12214640694)))) (node (node (node (node (lf 1543626759) (lf 13087801408) (lf 1543626759) (lf 1543626759)) (lf 3020251149) (lf 7852433491) (lf 1693419988130267224)) (node (node (lf 3288473609) (lf 128658296356966) (lf 3288473609) (lf 3288473609)) (lf 135801968320663) (lf 8265118743802991411352) (lf 3162407)) (node (lf 963870385950048390) (lf 1441187618913452080) (lf 123160269373654) (lf 3440993)) (node (lf 2214830105) (lf 129207314784459) (lf 129207784521898) (lf 10201186328))) (node (node (node (lf 40134926082057) (lf 14631329882) (lf 40134926082057) (lf 40134926082057)) (lf 1450033) (lf 1540279456911474710) (lf 1711436585126035516)) (node (lf 5570256915) (lf 11511308769138242289688) (lf 122610245001371) (lf 3522871)) (node (lf 1946378251) (lf 811075) (lf 128658297348290) (lf 3309935)) (node (lf 53328528744465) (lf 14832738507) (lf 1933488) (lf 117658213859356))) (node (node (node (lf 9597722763) (lf 827470) (lf 9597722763) (lf 9597722763)) (lf 12282388627) (lf 9076798001593970114710) (lf 3350935)) (node (lf 1243039678253408274) (lf 1414162721943142426) (lf 53332555767837) (lf 3178821)) (node (lf 120409073868939) (lf 56630687899719) (lf 128108608643239) (lf 3219847)) (node (lf 1008911880453030032) (lf 6510206993) (lf 1108019114164240562) (lf 15704342563))) (node (node (node (lf 112710479126669) (lf 126458467762266) (lf 112710479126669) (lf 112710479126669)) (lf 2007225) (lf 136903762043093) (lf 3522841)) (node (lf 3691175955) (lf 68723839311917) (lf 139103053766813) (lf 3359063)) (node (lf 121508719763613) (lf 7047159881) (lf 16712016073) (lf 9664315408)) (node (lf 3288670247) (lf 133605092925651) (lf 16712114389) (lf 136351656640566))))) (node (node (node (node (node (lf 1138823) (lf 12482887738) (lf 1138823) (lf 1138823)) (lf 7046832169) (lf 133605361377491) (lf 16712130775)) (node (node (lf 1140973575) (lf 15033213024) (lf 1140973575) (lf 1140973575)) (lf 1499191) (lf 136903762043081) (lf 3522845)) (node (lf 5838921751) (lf 139101174472891) (lf 139103322218653) (lf 3211609)) (node (lf 8117414157133615939724) (lf 15638143177) (lf 7315742763) (lf 126453501706256))) (node (node (node (lf 4765048839) (lf 12885729344) (lf 4765048839) (lf 4765048839)) (lf 7315365933) (lf 7852433429) (lf 136905641238745)) (node (node (lf 792721505079378056) (lf 136355146301546) (lf 792721505079378056) (lf 792721505079378056)) (lf 1107986125593821334) (lf 1558296054712647754) (lf 3326251)) (node (lf 119307817394327) (lf 106115557105825) (lf 123710025212065) (lf 3309923)) (node (lf 4362346521) (lf 1053962173196812426) (lf 139104127639757) (lf 128653061865496))) (node (node (node (lf 109960827576454) (lf 15704342595) (lf 109960827576454) (lf 109960827576454)) (lf 1581233) (lf 119311441748119) (lf 139104597278908)) (node (lf 14161191059) (lf 136902151184567) (lf 990912328639266970) (lf 3391803)) (node (lf 3959644179) (lf 630857) (lf 893029) (lf 3539315)) (node (lf 123705863938201) (lf 647243) (lf 1666395641519816786) (lf 133051376877596))) (node (node (node (lf 11476787339) (lf 16912449614) (lf 11476787339) (lf 11476787339)) (lf 102816619585683) (lf 53332287348809) (lf 3260681)) (node (lf 10537312403) (lf 103366643826858) (lf 68725718491165) (lf 3342661)) (node (lf 981886983751221386) (lf 127008023060679) (lf 127008828350631) (lf 3506557)) (node (lf 368675) (lf 50033618231379) (lf 68727597867093) (lf 105565330604086)))) (node (node (node (node (lf 1597579) (lf 12483076154) (lf 1597579) (lf 1597579)) (lf 12550758539) (lf 8043744303020015894674) (lf 16577880247)) (node (node (lf 9961593089371192508422) (lf 136354475212896) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1396146674501828630) (lf 123709622493337) (lf 3490079)) (node (lf 118207768879251) (lf 12953559197) (lf 8265136760400524181660) (lf 3440987)) (node (lf 1288047087359016974) (lf 1663051) (lf 130307900334251) (lf 138548129792016))) (node (node (node (lf 10134610055) (lf 136352327729216) (lf 10134610055) (lf 10134610055)) (lf 11879637135) (lf 14832836821) (lf 1121531562716496056)) (node (node (lf 1812111379) (lf 138555109113976) (lf 1812111379) (lf 1812111379)) (lf 66524816023607) (lf 122610379350227) (lf 3162419)) (node (lf 7969714099905612644488) (lf 106115490054304) (lf 1013431976714764448) (lf 3178861)) (node (lf 6510092321) (lf 7315497035) (lf 876623) (lf 10469269532))) (node (node (node (lf 2885787659) (lf 16643981379) (lf 2885787659) (lf 2885787659)) (lf 32439284424723) (lf 122609976631447) (lf 3162371)) (node (lf 12013756563) (lf 16711622809) (lf 53332555817037) (lf 3350935)) (node (lf 85232590957988797898440714) (lf 1745091) (lf 7047274567) (lf 3375481)) (node (lf 106113677861009) (lf 5302214727) (lf 135806129692899) (lf 12482723875))) (node (node (node (lf 13624500363) (lf 126458199326806) (lf 13624500363) (lf 13624500363)) (lf 1089973376620322962) (lf 48934106505241) (lf 3227925)) (node (lf 14295441557) (lf 1548349) (lf 123709890977997) (lf 3162443)) (node (lf 85835946946058649289785356) (lf 1035937878814244998) (lf 1108013067185733798) (lf 85771570872336)) (node (lf 56628540137479) (lf 50033618214931) (lf 136905641320661) (lf 117659958689846)))) (node (node (node (node (lf 1006706695) (lf 136351925076026) (lf 1006706695) (lf 1006706695)) (lf 128655344099466) (lf 1744981) (lf 9150697582724241866934)) (node (node (lf 1187857) (lf 16241279077) (lf 1187857) (lf 1187857)) (lf 101717107859607) (lf 136904298930329) (lf 3227941)) (node (lf 118209782145171) (lf 1135012671898730652) (lf 15101321435) (lf 3318163)) (node (lf 157232310435854) (lf 50033081278475) (lf 129758144512170) (lf 105563317338136))) (node (node (node (lf 13355901063) (lf 14362001475) (lf 13355901063) (lf 13355901063)) (lf 11812552846) (lf 9003002018649834406036) (lf 1711436585663037532)) (node (lf 3422740499) (lf 66524816023593) (lf 121510733373595) (lf 3408183)) (node (lf 7969822190145161560200) (lf 581699) (lf 1859683) (lf 3162479)) (node (lf 53328528777233) (lf 630797) (lf 1933544) (lf 10469531676))) (node (node (node (lf 2885902347) (lf 14362001486) (lf 2885902347) (lf 2885902347)) (lf 11289920813158002606098) (lf 9076798002144061571222) (lf 3260675)) (node (lf 1220629) (lf 1414163272303001642) (lf 68725718605901) (lf 3506497)) (node (lf 120407060603019) (lf 116561924391106) (lf 6912794663) (lf 3506553)) (node (lf 864779649611399312) (lf 5302231057) (lf 1108019665061036210) (lf 14630469667))) (node (node (node (lf 42333143965709) (lf 138552827412566) (lf 42333143965709) (lf 42333143965709)) (lf 2007219) (lf 66526963769369) (lf 3375385)) (node (lf 3691192343) (lf 33539064438813) (lf 121510733455517) (lf 3277139)) (node (lf 121506840682651) (lf 729161) (lf 16712016103) (lf 105562780467216)) (node (lf 15503515783) (lf 102158438002440724053245970) (lf 16443662549) (lf 126456051843126)))) (node (node (node (node (lf 2617368583) (lf 12885540928) (lf 2617368583) (lf 2617368583)) (lf 7315234859) (lf 6241853525) (lf 1693419988130267192)) (node (node (lf 88520417992841) (lf 133056342933606) (lf 88520417992841) (lf 88520417992841)) (lf 828762948696850582) (lf 9150562459341049888920) (lf 3211559)) (node (lf 1253401) (lf 1441187618913452064) (lf 1843297) (lf 3490145)) (node (lf 2214830097) (lf 120410282221707) (lf 1941613) (lf 117657945423896))) (node (node (node (lf 9740205152083120300038) (lf 15033172035) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 35737416605713) (lf 1540279456911376406) (lf 139104664527069)) (node (lf 5570453523) (lf 12953526455) (lf 999920078253867210) (lf 3211577)) (node (lf 3959660571) (lf 1630403) (lf 133056343859394) (lf 3359091)) (node (lf 53330676293657) (lf 15906480331) (lf 1900720) (lf 119857237147676))) (node (node (node (lf 10403029131) (lf 15435874382) (lf 10403029131) (lf 10403029131)) (lf 16308953267) (lf 1777753) (lf 3449251)) (node (lf 1243039678521843730) (lf 103916399648923) (lf 68725987057741) (lf 3195205)) (node (lf 837755303000948874) (lf 56630687948871) (lf 135805324288199) (lf 3375485)) (node (lf 319523) (lf 6510190609) (lf 2007157) (lf 16241279011))) (node (node (node (lf 112159850864778) (lf 128657491050586) (lf 112159850864778) (lf 112159850864778)) (lf 1548437) (lf 119311441764505) (lf 3244315)) (node (lf 5838659603) (lf 68723839311901) (lf 139103322218709) (lf 3408215)) (node (lf 121506572181645) (lf 7047028745) (lf 136355080093896) (lf 117657408552976)) (node (lf 3825541159) (lf 118211795902611) (lf 16980549845) (lf 138550679928886))))) (node (node (node (node (node (lf 1204359) (lf 117660227125306) (lf 1204359) (lf 1204359)) (lf 7046897705) (lf 120410953375891) (lf 16712130743)) (node (node (lf 5301739535) (lf 126458870415456) (lf 5301739535) (lf 5301739535)) (lf 31339772796951) (lf 119311441666201) (lf 3359007)) (node (lf 47832446984199) (lf 12685107357) (lf 139103053717661) (lf 3293529)) (node (lf 8117414155484147122316) (lf 14564270217) (lf 59930565173323) (lf 128652524994576))) (node (node (node (lf 9597689991) (lf 126456722931776) (lf 9597689991) (lf 9597689991)) (lf 7315234829) (lf 14564368595) (lf 1121531563521933528)) (node (node (lf 792721505079361672) (lf 138554169589866) (lf 792721505079361672) (lf 792721505079361672)) (lf 1515577) (lf 1558296054712647706) (lf 3211569)) (node (lf 119307280490633) (lf 106115288670369) (lf 123710025179297) (lf 3342691)) (node (lf 6509830169) (lf 1679437) (lf 16980484301) (lf 133051108442136))) (node (node (node (lf 109961364447366) (lf 15705071722) (lf 109961364447366) (lf 109961364447366)) (lf 1450129) (lf 122610110881991) (lf 139104060407996)) (node (lf 10403111059) (lf 136901614297241) (lf 999919527894007962) (lf 3440955)) (node (lf 3959644171) (lf 696393) (lf 958565) (lf 3277173)) (node (lf 106113677893777) (lf 647239) (lf 1666395641519816754) (lf 136349911810076))) (node (node (node (lf 13624270987) (lf 119861129461846) (lf 13624270987) (lf 13624270987)) (lf 133603213631667) (lf 66526963769431) (lf 3326221)) (node (lf 14295408787) (lf 103366643826842) (lf 105180088500219139439820828) (lf 3162439)) (node (lf 1286173) (lf 127007083520135) (lf 1108013067185963206) (lf 3539325)) (node (lf 1315106069726691362) (lf 63227757764691) (lf 13724918087124272316500) (lf 12214362166)))) (node (node (node (node (lf 1597587) (lf 126456320278586) (lf 1597587) (lf 1597587)) (lf 15772115115) (lf 8929188018558074372242) (lf 16577781975)) (node (node (lf 9731956875) (lf 138553498501216) (lf 9731956875) (lf 9731956875)) (lf 1396146674501730326) (lf 136903762026649) (lf 3522847)) (node (lf 100615582834823) (lf 16980123837) (lf 9298167940976811344028) (lf 3490139)) (node (lf 1288047087359016974) (lf 50033081294923) (lf 130307900137643) (lf 85772107743256))) (node (node (node (lf 11208351879) (lf 138551351017536) (lf 11208351879) (lf 11208351879)) (lf 11476983951) (lf 16443449557) (lf 1121530463204868280)) (node (lf 3422724115) (lf 66524279136297) (lf 122610379350219) (lf 3277107)) (node (lf 7969822190145161576596) (lf 106115489988768) (lf 123709958095008) (lf 3244397)) (node (lf 35736342732825) (lf 5167996941) (lf 843855) (lf 100066027552796))) (node (node (node (lf 1812062219) (lf 16644595832) (lf 1812062219) (lf 1812062219)) (lf 63225878470707) (lf 122609976533143) (lf 3187075)) (node (lf 14161240211) (lf 136902151184537) (lf 68725987057755) (lf 3375425)) (node (lf 102814874558611) (lf 1679561) (lf 7047274535) (lf 3408249)) (node (lf 123705863905425) (lf 5302214671) (lf 134706483716307) (lf 12885426211))) (node (node (node (lf 7453250302387237781643) (lf 128657222615126) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1515699) (lf 66526426882073) (lf 3277077)) (node (lf 14295474325) (lf 35738222026797) (lf 139103322218715) (lf 3342667)) (node (lf 85837127537679366701088780) (lf 1646665) (lf 1108012517094375590) (lf 9663963152)) (node (lf 10847144904496058220550) (lf 63227757748243) (lf 16712114419) (lf 119858981978166)))) (node (node (node (node (lf 2617319431) (lf 138550948364346) (lf 2617319431) (lf 2617319431)) (lf 3288703019) (lf 5973385299) (lf 2039929)) (node (node (lf 3288473615) (lf 16643981413) (lf 3288473615) (lf 3288473615)) (lf 100617327796375) (lf 136903761928345) (lf 3309861)) (node (lf 118209782145159) (lf 1581121) (lf 15101321431) (lf 3375457)) (node (lf 157231907782670) (lf 58829979607051) (lf 1062978719843958954) (lf 10201096216))) (node (node (node (lf 13356032135) (lf 14362894422) (lf 13356032135) (lf 13356032135)) (lf 11812520078) (lf 1761367) (lf 1711436585663037500)) (node (lf 5570224147) (lf 66524816023577) (lf 122610245066955) (lf 3424567)) (node (lf 1269787) (lf 614467) (lf 106993846205060452603936802) (lf 3211631)) (node (lf 53330676293661) (lf 7315628109) (lf 15839592624) (lf 13087506460))) (node (node (node (lf 5033385995) (lf 14630469710) (lf 5033385995) (lf 5033385995)) (lf 11289920815357025861650) (lf 9076770979996205891734) (lf 3293443)) (node (lf 15944596496403) (lf 1414163272303001626) (lf 68725718605853) (lf 3522881)) (node (lf 120409073885339) (lf 1630279) (lf 135805324288227) (lf 3539321)) (node (lf 1008894837687255184) (lf 6510207049) (lf 1108019665060905138) (lf 15033172003))) (node (node (node (lf 9887797121270329483274) (lf 123159932829786) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1548473) (lf 103972048106303450790821912) (lf 3424537)) (node (lf 5838675991) (lf 68723570860077) (lf 139103053766861) (lf 3293523)) (node (lf 121506572230805) (lf 860233) (lf 15638257865) (lf 9664225296)) (node (lf 127005875298439) (lf 102158438020455122562727954) (lf 139104933028053) (lf 128655075131446)))) (node (node (node (node (lf 4764852231) (lf 117660629778496) (lf 4764852231) (lf 4764852231)) (lf 4094042157) (lf 7852466261) (lf 1693419988130136120)) (node (node (lf 6493974569610265067656) (lf 136354877866086) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1107986675685277862) (lf 9150593986187708924056) (lf 3309863)) (node (lf 84628054252200188107210772) (lf 1441187618913386528) (lf 6510321753) (lf 3514795)) (node (lf 4362346525) (lf 129207314768011) (lf 13429720636300764741676) (lf 119856968712216))) (node (node (node (lf 84122371432583) (lf 15033983072) (lf 84122371432583) (lf 84122371432583)) (lf 35737416572945) (lf 1540278906820018198) (lf 139104127525053)) (node (lf 10134659219) (lf 12416639129) (lf 8191345281055680184474) (lf 3309881)) (node (lf 6107144219) (lf 1663171) (lf 133056612294850) (lf 3391859)) (node (lf 53330676293649) (lf 15906611405) (lf 15839592624) (lf 123155772080156))) (node (node (node (lf 11476770955) (lf 15704342606) (lf 11476770955) (lf 11476770955)) (lf 12550824083) (lf 53332287348821) (lf 3514795)) (node (lf 86321931657363) (lf 103916399583387) (lf 53332555702301) (lf 3227973)) (node (lf 981870491076804746) (lf 47834057990151) (lf 135805324288167) (lf 3391869)) (node (lf 352291) (lf 6510157841) (lf 68727597867123) (lf 16643981347))) (node (node (node (lf 112160656171146) (lf 133055537627226) (lf 112160656171146) (lf 112160656171146)) (lf 2007229) (lf 123709622509769) (lf 3375389)) (node (lf 47832446984211) (lf 68723570745373) (lf 123709890928797) (lf 3424599)) (node (lf 6936696433977169445004) (lf 14564270279) (lf 1925227) (lf 119856431841296)) (node (lf 7046766631) (lf 133605361361107) (lf 1135043461982863572) (lf 105565599039546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b3c343c7690d0d 0x1e8a458c191115f 0x1da436748b388ea 0x22de457831e916b) (w 0x1b5a45cc14b0321 0x22cc44346d78cc2 0x197c36a48b3913e 0xb9a45dc68d0642)) (q (w 0x1d4c3a848bd826e 0x1874460c6d3117f 0x14e42b348c38642 0x231e2438354918b) (w 0x1d44464c7530e35 0x232e34387168ea3 0x1da43a648cd832a 0x1b0e3b486c2919f))) (q (q (w 0x79c37187150d2d 0x230419048d18692 0x233c35948d38c3e 0xcfc1a18592919f) (w 0x235e15382a091ab 0x1a3a46cc65f0ea9 0x83c11c468f8cc2 0x43c0f882a291b7)) (q (w 0x237e08288b891bb 0x238618e82f10f79 0x64a471c0f10541 0x239e0d688e58296) (w 0x23a60d681a90f01 0x1ab2475c26b0021 0x95434886ad8eb2 0xab414548ed83ce)))) (q (q (q (w 0xe042b0857c91df 0x23ce179831a91e3 0x65245ec2ed1179 0x1b3a47ac1a701ea) (w 0xc7416a88f78d86 0x65247cc1ad05e6 0x13bc41748fb8d16 0x16d247ec8211046)) (q (w 0x1d2c33648ff8b42 0x240628a852e8cdb 0xd24389874b0dbd 0x7cc2b444e789ce) (w 0x24162f585d69207 0x164a483c6130c95 0x22bc0ca49098b42 0x124c298490b863e))) (q (q (w 0x19bc39c86e0921b 0x1d7c3b08718921f 0x244e24a85309223 0x192a48ac57b0c4d) (w 0x20dc00849178c1e 0x246e331875c9233 0x1b5438ec71f0e39 0x197632e86b6923b)) (q (w 0x247e3af87610da1 0x1da43844921863e 0x1b22492c7171247 0x1d8436249278cbe) (w 0x1c3a494c6890d8b 0x20ec0084927924e 0x24b6491875c9257 0x42497c8530021))))) (q (q (q (q (w 0x20fc00849319036 0x24d640180109267 0x243e1a4890f01b5 0x24de28084fd06a9) (w 0x8c2463c47d118d 0x182c228493983e6 0x13bc480493b880a 0x58c0058160927b)) (q (w 0x34007815c82c3 0xcfc1a084bc82bb 0x1ace3b486b282c7 0x187a49fc8cf051d) (w 0x230430f48d991b2 0x250e35986ce9283 0x184c1504945851e 0x252612582d6928f))) (q (q (w 0xa3c4a5c65f0d71 0x1d4c37f494d8d1a 0x10f44a8c68b129f 0x1bee3b486fa92a7) (w 0x197434549558e9a 0x1a344a5829092af 0x1fa40084959849e 0x236646c870092b7)) (q (w 0x207c3f682ad10e5 0x257e0f982a492bb 0x1fea4b0c4f706a9 0x258e3f887ed08ce) (w 0x1a323afc7610ebd 0x1224315465f8cbe 0x208c156888c8d1b 0x1d6c34949658fe2)))) (q (q (q (w 0x201a35ec1e70d7a 0x254c0c749678602 0x25a636d8348831f 0x196e0f3865b0d31) (w 0x8e234cc60d0c95 0x17ac315496b80c6 0x25be28b864a92db 0x25c6173806905c9)) (q (w 0x24ca4b9c91d063d 0x101c22a4975841a 0x25e6107823092ef 0x25ee19e834108b5) (w 0xcaa4bec20f0b31 0x1b1435a497f848a 0x260e2f585d49303 0x1c2a4c2c5390b29))) (q (q (w 0x262637e89878ec2 0x6324c5c5390bb5 0x15d4450418d92ae 0x263e1f584a6931b) (w 0x16ea4c8c57510d9 0x1d4c47d49938b4e 0x254c0ca46b78d6e 0x26560f9856c91f7)) (q (w 0x1f224cbc1f30471 0x1f024ccc2f305e2 0x204a4cdc80f05e2 0x229a4cec7c505e2) (w 0x15ba4cfc7c305fa 0x6524d0c33d0686 0x25ac17449a39176 0x25ec008496b841a)))))) (q (q (q (q (q (w 0x16bc43649a58c26 0x20cc00849a790aa 0x1efc09f88769353 0x11f41fe84549357) (w 0x203c09e87c0935b 0x26c61c285bc935f 0x1efc44784d710ed 0x26d62b885bc9367)) (q (w 0x1b1c3a0c7530e81 0x1da63b4873c936f 0x16742dd49b98d9e 0x26f648f831c9377) (w 0x246c39e49bf8c72 0x183c305889c9237 0x21b430488709383 0x9dc17349c19382))) (q (q (w 0x1d7c3a749c384de 0x271e367831c938b 0xc744e4c8f705ad 0x27363ac864c9397) (w 0x273e0f380030d22 0x187a4e8c5710c39 0x11d430f45e18bc2 0x1cfe3b0873e93a7)) (q (w 0x16ea4eac7690e99 0x1cf42e349d78476 0x198e367824b0cc6 0x11239ec59d0b69) (w 0x183c43949d9870e 0x181443649db913e 0x20a24edc9db0c06 0x21c24eec8a5055a)))) (q (q (q (w 0x1fe24efc7ed0c1a 0x277e4ef86130c16 0x1936327864d0005 0x1722327c2450b79) (w 0x260414849e18bbe 0x233c31049e385aa 0x85411c49e5851e 0xaac15687a893cf)) (q (w 0x27ae47b82d893d3 0x198436549ed863a 0x1b2e2ef86388cc3 0x27be42a860510c5) (w 0x1d724e9c2b113a5 0x1ac2cd49f18d86 0x19c2cd49f380d2 0xab419049f580ca))) (q (q (w 0x27e63a8862093ef 0x8e24fdc5a10b29 0x8d24fec1e90412 0xbb432249ff841e) (w 0x16843204a018bba 0x206c156884e9407 0x281e12785ca940b 0x282630186010a79)) (q (w 0x282e30686110a79 0xa324b0c4f312c1 0x283e18e8a0d9286 0xac407a818d0519) (w 0x28460ac84c0831b 0x284e323827f0c81 0x16d250ac24f05ad 0x8ec2de4a178aee))))) (q (q (q (q (w 0xcfc1a084c69433 0x1bce3ac86f29437 0xd241f98a1d8db6 0x1bb63ac86ec943f) (w 0x1912510c5df10c9 0x109c2944a23860a 0x289e158882c944b 0x1eca514c4ed06a9)) (q (w 0x24fc30e4a2b85f2 0x28b62168354927f 0xd52517c57d0b69 0xd5223cc47908fe) (w 0x16744eb447f8922 0x189c13d862c93af 0x13ae2758a289463 0x177c514c46f0c3d))) (q (q (w 0x28d612582ea9467 0x4251bc5dd0c39 0x9dc1974a398f32 0x273436d4a3b8662) (w 0xbaa36dc3490006 0xbb432349cd84ce 0x28fe2178640947b 0x290643381430f75)) (q (w 0x1482521c37f06d5 0xd4c288497392e6 0x1834152450f8a1e 0x10cc2e9451184ce) (w 0x25b6300896c948b 0x1152523c4ef0c89 0x10ea524c45b06fe 0x89c4684a4b92a2)))) (q (q (q (w 0x18ec15a84250772 0xc740b881730c72 0x19fe367867f0eba 0x644526c8cb0a41) (w 0x131c1dd84c0949f 0x294e07b819094a3 0xa8252ac2670bb5 0x1d843444a5784b6)) (q (w 0xb5c494819294b3 0x14f252dc2f30352 0x1b6a52ec60b0c1e 0x19fa52fc38f072a) (w 0x19fe0cf82fd027e 0x294c530c92905b1 0x1ac1d14a63827a 0xa32532c4c1097a))) (q (q (w 0xbf418e46b78d6e 0x25064a0831c94cf 0x11a534c3bf0b51 0x16f2023c02b0706) (w 0x70c1964a6b8aea 0x1c2e52c870a94db 0x29660a584a91172 0xf961f683e50db5)) (q (w 0xd521f6c6030c51 0x26d2246c493091a 0xc8431089b58476 0x122c23f4a6f856e) (w 0xe4c09f84a888ff 0x29a653485b494e3 0x29ce13a827f05c9 0x254a53ac13d0321))))))) (q (q (q (q (q (q (w 0x29de52980f708d2 0xcfc1aa83f90741 0x1dac0ce878e94f3 0x29f626784a894f7) (w 0x29fe25389250a41 0x1c3c2e2871f0e85 0x196436686ee9503 0x1752541c0030732)) (q (w 0x66418e4a8584ce 0x252e4a58700950f 0xa32544c2ed05d1 0x255c1464a8b8496) (w 0x1482547c191151b 0x65237fc6ff1192 0x642464c43b12a2 0x2a46082895392a6))) (q (q (w 0xd22549c2131399 0xc4453646e58dca 0x2a5e01b8568952b 0x18ea54cc60b0c95) (w 0x2040ca4a9b923e 0x2a7e4888634953b 0x14c2380c71f0e01 0x1b5c5334aa1839e)) (q (w 0x1b6435d4aa38e42 0x114401a84548d77 0x2a9e163862a954b 0xcb2554c2f905ad) (w 0x11742944aab83a2 0x2a941b68450955b 0x2ac622e8520955f 0x642559c4810a51)))) (q (q (q (w 0x1c543a44ab5820a 0x2ade1a485e90dc6 0x1c6c55cc94f0875 0x2af606582a09577) (w 0xa9255fc38d0b35 0x1752560c56f006a 0xd22561c5ef04ba 0xdc1b546df8dbe)) (q (w 0xb9a562c5670ad2 0x15d43134ac784fe 0x2b2e2f586409593 0x2b361cd84ed0979) (w 0x2b3e2f7825d0bad 0x127a568c14b0951 0x127e228845b0226 0x176a371c6e30691))) (q (q (w 0xd22569c5d304ea 0x15c42da4a1d943a 0x1c3e38f870e95ab 0x1c2256bc15b098d) (w 0x4141464709916a 0x2b660758434916b 0x148256dc4f30c81 0x1b41d04aa39546)) (q (w 0xc7256ec5950b26 0x2b863108adf9182 0x2b8e2f884fd0c81 0x14c2572c2ed0655) (w 0x1924573c52f085a 0x2bae18182e695d3 0x2bb611d85710b6d 0x14a2577c9370c81))))) (q (q (q (q (w 0x15c430d4af18a2a 0x2bd6304864a95e7 0x16d257bc9f10c71 0x21c0c94af98aea) (w 0xa84019829e95f7 0x2bfe162862a95fb 0x103229ec3430a79 0xcf41b5440d8682)) (q (w 0x10461a0841086d7 0x103a1d0c33f0741 0xd04209440f8682 0xdb619e836c8827) (w 0xe921d1c33f0745 0x18444ca43a5867e 0x290e19e8a42932b 0x2b2252ac60d14a9))) (q (q (w 0x145c5594b018c06 0x82e0ef820a9567 0x17a22b9c5430ae5 0xcdc1cc45e98a8e) (w 0x179e2a385e68733 0x95212bc1e104ad 0x784129425583c2 0x167e2a2859e84a7)) (q (w 0xfca1fbc33907ed 0xce41fa43f38672 0x7be0ee81ee87eb 0x14da1b1c33506c5) (w 0x4344d6453783c6 0x23b60f088ec935b 0x297a541c3371505 0xce41f24a5f866e)))) (q (q (q (w 0x195e32b800287cb 0xa32cc6590005 0x194c00146518ca2 0xe32a80028ca7) (w 0x79a32ac69103cd 0x1a540f346918d26 0x79e34b81e68d27 0xd2234ac6dd0691)) (q (w 0x1cdc2d843498dc2 0x1b7639d85b08d2f 0x1a022d8c7350b61 0x1d4c33b46818ec2) (w 0x19e638f86788cef 0x19ea341c71f0d05 0x1b64342467b8db2 0x1b663ac87228d0b))) (q (q (w 0x1a6a370c7590dcd 0x1d642d8469b8eb2 0x19463ad86508b63 0x1a52348c75b0d21) (w 0x1d2c32946958eb6 0x1a4e3a586928ca7 0x199236fc74b0dbd 0x1ce400146658e72)) (q (w 0xd2639c83488007 0x1c1a373c7150ded 0x1c5432b46f78e2a 0x1b8e38a86e28caf) (w 0x19c2333c6cd0ccd 0x1b3435246718d9a 0x1b0636686c08d4b 0x14da32cc6cd0cb1)))))) (q (q (q (q (q (w 0x14ea29bc5410676 0xd0c50446cd8686 0x1c561a18a0a8e0f 0x4238fc34314b9) (w 0xccc00847238686 0x1cde42180108e6b 0x4239cc84b0021 0x213c008473b8f6e)) (q (w 0x1d4e42380108e97 0x298a3acc7790021 0x69c53b475b8336 0x11ac23086e28ec3) (w 0x282636282d688c3 0x14ba505c1431551 0xbc418e4a5d8a06 0x29de1df85ba94c7))) (q (q (w 0x64a554c2b70641 0x195c3584b038e16 0x187c4aa843a8d63 0x28265048688960b) (w 0x2c1e34588bf0c41 0x28ba584c13f1569 0x10a45224b0b8b4e 0x175421585da948b)) (q (w 0x2c3e2d485b4961b 0x65408180fd0cb1 0x2c4e17d865a9623 0x2c5631d892d0951) (w 0xc7258bc5ed1601 0xc7a58cc2f3056e 0x32c2064b1b9536 0x2c7e068840c963b)))) (q (q (q (w 0x14ba590c6590e4d 0x1882591c5030392 0x8ec2b883211182 0x175a592c5bb0b6a) (w 0x2ca61258b2787c6 0xb62595c13f14a5 0xa7a596c63b13e2 0x29a2597c6290ab6)) (q (w 0x92c46b4b318aea 0x167411d8b1a91af 0x2c6e2ba85b50b7a 0x2ae6345846f1571) (w 0x2c5a572c2a715c9 0x167431a448b8916 0x2cce49684a6962f 0x3dc25389890875))) (q (q (w 0x2c1259ac3eb08de 0x180c3254b0581f2 0x2ce638584a6966f 0xbe40a18b330c71) (w 0x17142c386349667 0x129a2c3c75f094a 0x2cee31c8a0b0b86 0x2a3a59ec2c90659)) (q (w 0x248431c4b3f849e 0x24862ef84d705fa 0x10ea55cc0f71571 0xbc0084b4181f2) (w 0x238e12588e29687 0x2322582c2b11609 0x2d1623780f70346 0x10ea5a3c73f0b89))))) (q (q (q (q (w 0x280430f4b4981ee 0x1bec36b874d063a 0x18443254b4b8e06 0x167c3718730969b) (w 0x1a443948572969f 0x2c86590853696a3 0x17125a9c5170a51 0x63a5aac4390aa6)) (q (w 0x187a0c7c35d010e 0x29ba5abc28d0b86 0x1a2c34388bf0d9e 0x2cce26b8b3296b3) (w 0x18aa2fbc5f70c81 0x2cea5adc2a70bba 0x129a59dc4d70286 0x280a5aec13f09ae))) (q (q (w 0x169c5afc64704fe 0x2d8e12582e696c3 0x12925b2c7410e19 0xc422d4a819502) (w 0x22fc56a861a96cf 0x134c3714ad58e1a 0xd6429b84a50e4a 0x1da421c85c5079a)) (q (w 0x152430d874d0df6 0x2b542da8a2f0ae2 0x177c1d3857f0b46 0xeec2c94ad587d6) (w 0x2dae0db897296d3 0x10e25b6ca1d07e9 0x2dbe386894f078e 0x2dbe5b783c50949)))) (q (q (q (w 0x2dba5b8c2070ae5 0x14241aa4b6f87d6 0x2dd63238b738a0e 0x28fa5bbc3130c85) (w 0x32c2084a3f885a 0x167a5bcc45908a2 0x2dee31a8639044a 0x159a5bec72f0b3d)) (q (w 0xd943078b7f8aee 0x2e0e3078a2e9703 0x186c31a85710e79 0x2e161f184a68e7b) (w 0xc445c3c249065d 0x2e2e29b85c69713 0x16d25c6c5391701 0x9242de4b8f8702))) (q (q (w 0x182429c8ad29723 0x2e5629c85929727 0x182c2f883fb0ba5 0x2e661b2856c972f) (w 0xfda5cdc5f30ba9 0x2e7621c843d016e 0x187a5cfc3bd0745 0xcba5b8c61b16e2)) (q (w 0x2f41f94ba1838e 0x164a05ec5c70b8a 0xcc25d1c5a30736 0x15dc47f4ba58492) (w 0x2ea64888520974f 0x24742904bab8c72 0x14643254bad863a 0x1b8c3988b7a975f)))))))) (q (q (q (q (q (q (q (w 0x287650e80bc9763 0x15a25d9c69f03dd 0x10f25dac56f0702 0x2aec29043c98792) (w 0x2ede2e685949577 0x2b725b5c2f116d5 0x2ee629c8b950776 0x2eee307836908b1)) (q (w 0x2ef6175827105d1 0x23fa5dfcb8f08a1 0x16845df8bc1870a 0x173e2e78642977f) (w 0xc825e1c15305d1 0x173c56e4bc58d9e 0x130c067840e8b9f 0x14ae22e852a978f))) (q (q (w 0x16d233fc4d70cfd 0x18244624bc9962e 0x2f2e28b852e918b 0xd44307836516f1) (w 0xd3c2bb8b0e979b 0x1d7c45f873c979f 0x2f462d38a128e7b 0x33c5e9c3a30985)) (q (w 0x2f56532840f0016 0x23fc56e85770a79 0x99c14f4bd78b42 0x16845924bd98c1a) (w 0x2f76153831c97b7 0x2f7e27c84f506a9 0x2f8634986a10415 0xcaa5f1c5a115f1)))) (q (q (q (w 0x244431d4be5858a 0xa9413782a297cf 0x18aa5f5c1f717d3 0x168c2da4bed88ba) (w 0xfbc07e843e97df 0x121423d835497e3 0x159c1bf8ac497e7 0x125c247835497eb)) (q (w 0x2fe6167833097ef 0x2fee2ba86031461 0x2fca5fec57b1461 0x2f1c25e4bff97de) (w 0x3006179831c978f 0xc7a601c1510981 0xc243224c0585e6 0x30262b88566980f))) (q (q (w 0x17ec605c2c10c55 0x9641734c0d8c92 0x15c447f4c0f860e 0x304e26485289823) (w 0x11fa60ac2f312e5 0x17bc6054c1797de 0x102c2ed4c0b8c02 0x2b2e4b08aca9833)) (q (w 0x64260dc2f31635 0xef425e4c1d81ea 0x99c1734c1f877e 0x308e220864a9843) (w 0x17bc612c2610bad 0x133c3ae8bc8984f 0x174c58f85d49793 0x2cee17c8b3a963f))))) (q (q (q (q (w 0x2a0c375834506c5 0x8c02b80b30cb2 0x10ec21c84a5094e 0x2ce0fd88d080af) (w 0x1a9e12086910d4d 0xe62375c42b06a9 0x2d02376c9690dda 0x17dc1aa4b4188d2)) (q (w 0x177431745f792c2 0x30ae5ef84c29853 0x10ec21c802306c5 0x2d865b08354985b) (w 0x2f2202bc3eb00ad 0x1cf438d4bc995e6 0x2ec239ec5210e32 0x1262617c6350766))) (q (q (w 0x30c62d08bc1147e 0x2d525e4c74d1791 0x177c5e486fb0ed2 0x38c0694b5587d6) (w 0x1d463a885209867 0x143261ac6950dd1 0x4140ca4c3786a2 0x1b8c3a485e69873)) (q (w 0x30f60ad8a929877 0xd5261fc3bd0b69 0x31062d08bc1147e 0xbcc31d858505a9) (w 0x311611d8c049887 0x65a61fcc3f161d 0x311e0a584a90e16 0x15a624c5a10b75)))) (q (q (q (w 0x148438b86fb1246 0x2c0e58184a69897 0x283e179824f141d 0x1042601c40b1805) (w 0x1c043a14c4d884e 0x31461f5843a989f 0x2502629c3eb0871 0x23ac1734c558bbe)) (q (w 0x3dc1f588c898af 0x12944c4843e98b3 0x6e415b88d29313 0x234e49382d88373) (w 0x2d8262dc6010c95 0x17e43154b61926e 0x317e2fc864498bb 0x1902630c0f514b1))) (q (q (w 0x3d435b4c638b4a 0x319e2f9864498cb 0x16d2634c5f30c85 0x16d2635c355077e) (w 0x31b62d386410c4a 0x31be315827f0659 0x192a638cbe70a41 0x13845d54c738c0e)) (q (w 0x13840da8baa98eb 0x31e65d4863498ef 0x4263dc143094d 0x1faa63ec0330196) (w 0x16b43f54c7f87b6 0x320e1cf8c818fee 0xba260ac4cf1829 0x120c22c4c85841a)))))) (q (q (q (q (q (w 0x2a8e2708aa2990f 0x322617e84e112e5 0x1fea645c3db0ee1 0x31fc3b84c8d856e) (w 0x324610782ea991f 0x8da649c5390b35 0xbe431d4c958486 0x32661048234992f)) (q (w 0x196254dca9b1809 0x301264dc145028e 0xd5264ec2f313d6 0x323a64fc50309fe) (w 0x1fc411a8ca1848e 0x13542698c349947 0x248c37d8057185a 0x177c2e2405787d6))) (q (q (w 0x30d61238c8a985b 0x124624887f11362 0x1fc424981b90f21 0x91c3f2877107b6) (w 0x177c22e823b048a 0x23fc3fe84910ff6 0x16b43fb88c50ff2 0xe141bf85af0fea)) (q (w 0x12463f583850b7a 0x1cf62ef84cf0e79 0x1ebc124830d065d 0x6b40d087710fca) (w 0x1cf4645c1990356 0x186c29a8c08994b 0x1bec39f874d0b8a 0x1e4407b843b0dfa)))) (q (q (q (w 0x16bc56a87f5091a 0x145c3f687eb07d6 0x1fec2ef8ca50fe2 0x11743f987e70fd2) (w 0x2b563248c810922 0x16bc604c5750fe9 0x1fa423f87eb17de 0x2ffe2ba8bfe994b)) (q (w 0x16bc5b787f50fda 0x133c3f5845d0fd2 0x320456a8ca50fe2 0x30d45354ad58ff2) (w 0x16bc3fa85150fe2 0x30d42de4ca58fd6 0x1454654c7f1194f 0x163c51a4cab8fd6))) (q (q (w 0x13142dd85c70fc6 0x4dc1238537028e 0x64c3b886d91622 0xf2c1ed89690dca) (w 0x1c7429084dd07ae 0x1d343aa868f0ed2 0x32ac2b8861b0eae 0x177c20a842d084e)) (q (w 0x322c65287fb0932 0x1fac3f887ed0b5e 0x2b543f785150a32 0x11743f987cb0fce) (w 0x1fe4640857f0922 0x2d8465087f0946b 0x168451f87e90922 0x14f45b48a02947f))))) (q (q (q (q (w 0x16ea312c5750c4a 0x28d43fe85a1147e 0x18946204a359902 0x192a312c8ff0b42) (w 0x1faa311c5b50c46 0x1fc43f684cf16de 0x188c2d1847f17e6 0x11743f486250ffa)) (q (w 0x188e51a87f91902 0x133c5aa8b6f00ad 0x1f9202bc5df1792 0x6ec0de87711722) (w 0x15c3f688c70f22 0x22fc30d857106ee 0x133c39e86350ec6 0x1fcc3e587e70fd2))) (q (q (w 0x1faa02bc5df08ba 0x248c62984a5079a 0xfac31a875d0df6 0x1cf604387ea8c4b) (w 0x1ebc0e4877118b2 0x1fb40cc862509ae 0x123423c852f0f22 0x10b42ef80570fe2)) (q (w 0x168c2d083550ffa 0x124422e87e90b3a 0x28d43fc8c810afe 0x195c0a484aa80af) (w 0x2d42c98725071a 0x172401185350a6e 0xfac629843b0b8a 0x8e2bf87cb0fce)))) (q (q (q (w 0x6643c88aa90fc9 0x1ebc29784830396 0x132426784d70fe2 0xec06e81208c4b) (w 0x1a4c0788b3b0572 0xfa422d8bb104a6 0x17142e383e307e2 0x1b64356866d0a6e)) (q (w 0x1e445bd872d0e5e 0x1fa423c8483074e 0x11743f987cb0fce 0x177c31c8635044a) (w 0x1dc412487e48077 0x2ec412983df05e6 0x17142e383f107d2 0x1cb436c86ad0a6e))) (q (q (w 0xec3f883b316f6 0x2e0c31286350c72 0x1da43af80230fda 0x19ec33086fb1246) (w 0x1d5c3a6874f0dae 0x1fcc3f385df0c36 0x1fe4640857f08ba 0x8ec2da8571146a)) (q (w 0x15c51785490b76 0x8e24886230ff6 0x24dc6188b830c95 0x8c3fe8c4117a2) (w 0x1fa431187fb00ae 0x8e51a8c810922 0xee3fa85af0fd5 0xbcc260813705b1))))))) (q (q (q (q (q (q (w 0xd543f1842d084e 0x16545d18209041e 0x9143f2864b0aae 0x1fd424887e90b76) (w 0x157c11840578b5e 0x12f42c7864b0243 0x18d41aa84c9084e 0x15c2ce85a30b66)) (q (w 0x1d5c3a786610ebe 0x11743f485df0c36 0x15c42d787f50922 0x31044b08bd080af) (w 0x75624681d484a7 0x256c651815115d2 0x2fd42b5822d03ea 0x1304641858b0b1e))) (q (q (w 0xd542168427097a 0x16d412282470b46 0x16bc3fa80570b7a 0x94c3fe8a350ff2) (w 0x124464080230fde 0x2cdc3fd89170fd2 0x28d43f585af0fea 0x10bc21385d28047)) (q (w 0x16ec114898480af 0x15bc02b83550b46 0x8c01d86090a72 0x8e64084910fd2) (w 0x8da116c4cf1895 0x84403742538122 0xae617986ca80df 0xba22abc5df15e5)))) (q (q (q (w 0x14e402b4623841e 0x19b6213840c8c4b 0x1fc236cc2710c89 0x1824312472d8a5e) (w 0x1e4458c87e48c4b 0x275c18f472f8ff6 0x161431b474f8c76 0x28d613b812a93af)) (q (w 0x28fe26180cf0979 0x32a247dc0f711f5 0x1fdc3f48575182e 0x1fac2d787f50b5a) (w 0x2b5665387ea9553 0xc452184470c95 0x30d42ae8561046e 0x16bc3fa802315aa))) (q (q (w 0x168c2dd4a438fd6 0x192c2ae85b495ab 0x8c3f585af0fea 0x1ff41408aee8abb) (w 0x52c1538c9d0256 0x6a43f1849d164a 0x1dc4104820f06a6 0x91c11c8add0fca)) (q (w 0xac2ac823b048a 0x1fbc01a8031006e 0x149c1b585b50b76 0x1fa42ae84470a2a) (w 0x1fdc011849108ba 0x1fec2d787f50b5a 0x1fac52187f11552 0x1f940dc87708057))))) (q (q (q (q (w 0x8dc11d8245048e 0x1fe401880370bbe 0x1ff4312836b0f22 0x16841aa8479091a) (w 0x290c3f8802b0b46 0x1fdc3fa8aa90ff6 0x8c3f585ad0b5e 0x8e22e87e90922)) (q (w 0x1852015c4271639 0x12920dcc53b0bb2 0xb92248c521124a 0xef41d0455d84c2) (w 0x2cf2492c59b0b2a 0x9ac1734a43861a 0x2b76186832c9553 0x622023c0470141))) (q (q (w 0xd52060c1850182 0x18945fa8ae9870a 0x23ac60c4aef8a72 0x1752579c7e912b6) (w 0xb9258cc2610bde 0x64a58ec2e9019a 0x9142dd4b3b827e 0x2d8612785c696ab)) (q (w 0x15bc2b881e913c9 0x27542e24b7b8ace 0xd5421684c093ab 0x27ae4f5831e9707) (w 0x11624a2c9450641 0x3240084bb1989a 0x11541bf836c9793 0x312e2038c3188b6)))) (q (q (q (w 0x2ef2626c4050bb5 0x15d43274c83841a 0x2e0e5288b829917 0x2512650c1f30545) (w 0x6cc18f49458556 0x13ec3dd4ca385e2 0x329e1b28354994b 0x191432183bf0a19)) (q (w 0x32ae12785c89953 0x1162656c24f0515 0x18e2657c3850702 0xc42b74b5b96b6) (w 0x177c30e4cb1805e 0xd945c14cb3917e 0x2e0e4bd845b08aa 0x172a65ac5df0c69))) (q (q (w 0x10a42614cb78e7e 0x18da56bcad7081e 0x297424649c5938a 0x32ee2ef88829973) (w 0x1ce0388073139d 0x35e0a080d702e1 0x5061378ae90c51 0x166a65ec26f0c55)) (q (w 0x10ea65fc595077a 0x6ac3ba4cc1820a 0x4f43dc4cc39046 0x13842904cc5900a) (w 0x332607a89a2998f 0x110458f8ba30281 0x174c1a080570c96 0x330a0a0c6010baa)))))) (q (q (q (q (q (w 0x66405388e991d2 0x332e08286b69987 0x18042ea81411979 0x32f62338a7e8283) (w 0x8d411880631685 0x33361ed87729687 0x2c745a14ccf900a 0x271430e4cd185d2)) (q (w 0x7c408782a4938b 0x335613d85d499a7 0x187a599c5df1665 0x3442634cd78ea2) (w 0x336e5da836a99b3 0x207a66ec5390add 0x15a266fc82706ba 0x9dc1724ce18a72))) (q (q (w 0x33961ab856e99c7 0x103265ec3eb1979 0xf6c4024ce78852 0x2182674c7731016) (w 0x9bc6714ceb87b6 0x133c26887c899c7 0x1f1c23a878e99db 0x220423a879e99df)) (q (w 0x33ce13782a499e3 0xe8a67ac4790a61 0x222a67bc4c714a2 0x177c66b4ceb99d6) (w 0x184c0f882a499f3 0x33f62678a7e99f7 0x1dfa67fc3db0f0d 0xf6c3c54d0187b6)))) (q (q (q (w 0x220a682c8631a07 0x33b667687bd09c2 0x2182683c3db10ad 0x177c3c44a219442) (w 0x177c43f4d098f1a 0x34361ae87ea9a17 0xf9237fc6ff18a1 0x1e6a1f2c395071e)) (q (w 0x34463d08d0f87b6 0x2492689c3db0f41 0x83c2cd4d15841e 0x6e630481b89a2f) (w 0xa0a593c5dd164d 0xf6c3be4d1981aa 0x341c43b4d1b90aa 0x33b44d94d1d8efe))) (q (q (w 0x347e1ed885e9367 0x175c10786090a75 0x2aa40678b1d0bb2 0x1324295453b801e) (w 0x12cc673452b8c3e 0x17542ec860b1553 0x145428b840c99cf 0x32c40fa82369a43)) (q (w 0xb401982369a47 0xa7c693cbc91a4b 0x130a694c6490546 0x14c2695c39f02aa) (w 0x1a41734d2d8332 0x34be13a827f14e6 0x14c2698c0430259 0xc141954d3383a6))))) (q (q (q (q (w 0x321e28b8c869a6b 0x11fa5afc5a116bd 0x16843214d3798da 0x34ee2fc86409a73) (w 0xdb269ec3930951 0x2de62088b79000e 0x231269fc3130c89 0x2e0a6a0c38506fe)) (q (w 0x1c2064b838a32 0x16cc11b4d4386d6 0x351e108859a9a8b 0xd52582c46f1609) (w 0x1e4a6a4c5a30aee 0x1e426a5c81508de 0x1e826a6c7fb08de 0x22326a7c46708de))) (q (q (w 0x353e6a787a908d2 0x21cc43484750f39 0x11a442a4d519a9e 0x9d414f4d538f36) (w 0x26964d289189aab 0x1e9248dc91b0c6d 0x222a6abc88908d2 0x8c26acc7a708d2)) (q (w 0x1f2032c23700ca 0x624323805d0782 0x12342984d5b8306 0x31363058c4c9abb) (w 0x226a60ec19b1839 0x97c1734d5f8b5e 0x1bbe35286ee9ac3 0x358e16783030659)))) (q (q (q (w 0x29ca6b2c3830089 0x13c44804d67841e 0x35ae2818d5c9ad3 0xa0a6b6c0e90269) (w 0x35be06a824b0bba 0x4d26b8c5fd06a9 0x35ce2be83850712 0x35d61a783530935)) (q (w 0x31f229fc3430a7d 0x11140154c7d8682 0x111628c893a8057 0x260a49dc1c31485) (w 0x70c6b149838c02 0x2b3e3038ace9487 0x2bfa56dc5f115b5 0x45c67d4aff8c0e))) (q (q (w 0x2cae0cd8b2a99f7 0x2db2532c16314c9 0x151c61d4b6d8672 0x1bb619b86ec9877) (w 0x127a644c1b71911 0xd2c5eb449f8c26 0x2f560b18bd497af 0xe82577c60915dd)) (q (w 0x358e2c9859500da 0x2c62566c5151599 0x9ac29d4b198c02 0x14ee1a78bd684d7) (w 0x2322e7c3410b9d 0xcaa5ebc6530cd2 0x6843e44d7784f6 0xb45b34d79911e))))))))) (q (q (q (q (q (q (q (q (w 0x35ee0f88be896cf 0x23626bec2470b79 0x130246ccc530bbe 0x2a5c1b54d7f8992) (w 0x2a5e46286090a72 0x360615e830f0655 0x21946c1c3db0f19 0x1db41ed87b89b0b)) (q (w 0x163c03682149b0f 0x8c403282149b13 0x363615e832a9b17 0x1e126c7c34f0b51) (w 0xd744504d9187b6 0xdb422c4d9390ca 0xb4138829c86db 0x363e6c7857c9b2b))) (q (q (w 0x1b2a6cbc3db10c5 0x3644684d99925a 0x366e13f862891a3 0x181c31482750541) (w 0x32863088ca09b3b 0x15ba6cfc2f90d95 0x31444344cdb99b6 0x12aa6d0c88b10ee)) (q (w 0x177c43a4da38726 0x2d7c4174da590e2 0x1d463a886209b4f 0x25fa6d4c0c702bd) (w 0x24b431c4dab85da 0x1454261492d96ba 0x36be20084c49b5b 0xb9a6d8c0630125)))) (q (q (q (w 0x44c4a34db3818e 0x36de2c685b69b6b 0x2eba6dcc3eb0b89 0x140c23c4dbb8c26) (w 0x4fc26b8b349b7b 0x1f1c26b88809b7f 0x1f1426b887e9b83 0x37162ef87fa9b87)) (q (w 0x2c74174806b02bd 0x372607b8c509b8f 0xb9a6e5cd4d0fd9 0x334266cc15919b2) (w 0x10142e94dcd841e 0x10145524dcf8c16 0x4e432c4dd18c16 0x18342eb41398276))) (q (q (w 0x375612382349ba7 0xb8a6ebc25905d5 0x8e2171c30704b2 0x99c1724dd98122) (w 0x2f6401982a09bb7 0xdfc5164ddd84ce 0x377e22a845b12f6 0x15b26f0c46f18a1)) (q (w 0xa8a6f1c6cd06d2 0xb8a6f2c02f005a 0x31c15042e382a6 0x37a611485bc9bcf) (w 0x251a6c7cd8f0b79 0x7cc14f4947822a 0x35fa6f6c6111bd7 0x9641504def87c6))))) (q (q (q (q (w 0x18e26f9c6111be3 0x1b2a593c4a7164e 0x2d0a488c5211222 0x182c5d74df582b2) (w 0x37e60e883309bef 0xac423780f913c9 0x37ee0f98cda93cb 0x171a6fec24f0519)) (q (w 0xc24173491b9236 0x2a165638a849bff 0x1b2a563c51906d5 0x380e18f8e01923e) (w 0x215a702c6491a45 0x4f43de4e078a32 0x382e0c988e51c13 0x383640885ab101d))) (q (q (w 0x1a2a707c30f12fd 0x384e2e38e118e82 0x385630085eb0c51 0x385e42c839310ed) (w 0x383a704c14b1c11 0x16ac39b4e0f8596 0x296270cc00f108e 0xc141724e1b8726)) (q (w 0x387e18286429c3b 0x7a4710c2090461 0x1e7463287ec9c47 0x41407a879c9c4b) (w 0x60c02e807c9c4f 0x85411a4e298312 0x1ec2715c005005e 0x3dc4034e2d827e)))) (q (q (q (w 0x3dc3f64e2f8f26 0x1e02718ce270f22 0xcb2719c1a3034e 0x377c2604e35861e) (w 0x294628c840514a2 0x377e006800f02c9 0x307271bc105051d 0x9845cd4e39827a)) (q (w 0xaac0d2831c9c77 0x43408880109c7b 0x37ae3248dea9c7f 0x9fc6978db30021) (w 0x9ec14f82a10066 0x2d72697c2750c92 0x10bc2ff4e418e16 0x390e1bd8572885f))) (q (q (w 0x167a655c3eb1955 0x1a9610586a50e66 0x18e402a821d076e 0x19843ae82d705aa) (w 0x171c48d87450ed2 0x17745f64e4585e6 0x12325f6c6390a42 0x120c3dd8503106e)) (q (w 0x39260d287a29c8f 0x392e1a1834115a5 0x24b617e84d71259 0x12a26e9c2671ba5) (w 0x38c459f4e4d91a6 0x1cc42cf4b3f8fda 0x393e26c86e28e63 0x394626e84d90dc9)))))) (q (q (q (q (q (w 0x393a729c39f0b35 0x840f74e4f89ba 0xabe157865a9cab 0x2d8272bc14f1231) (w 0xc6a5b0c8711b4a 0x84411a491f923e 0x1ba72dc9f51cb3 0x5541cf808f00f2)) (q (w 0x39766588cda80df 0x287272fc4e10f75 0x11cc26784dd0ed2 0x31544df86cf08e2) (w 0x14e44d34a1d863a 0x269a731c5d51cc3 0x21bc7318e658c12 0x39a60a3864c9ccf))) (q (q (w 0x39ae361895d138d 0xfb2736c5ad10a9 0x39b47334e6f8aea 0x2b545fb4e6784fe) (w 0xc7c4ae823b0c56 0x1e7441b81ad11f2 0xb5436186cf1c7a 0x39c63f6881f05e6)) (q (w 0x1354111837b169d 0x18dc30f861d09a6 0x25746d286cb11e6 0x269c4338e6f10e6) (w 0x192c73888690a2a 0x22fc318886b106a 0x1b0c3ae86cf0d8e 0x1fb4438824f05aa)))) (q (q (q (w 0x134e437881f05e6 0x25746d2852b0d95 0x14ae438863110e6 0x269a739c4950c55) (w 0x207c47c895d166e 0x244c2954e758c92 0x192473a8869038a 0x1d7436388bf09a6)) (q (w 0x1b0c3678e3d0f3a 0xbcc438824f05aa 0x18a2489c7ed103e 0x23e44ae85ab1322) (w 0x391c0974e77903e 0x391e0b381c50302 0x39dc2d582ad13b5 0x46c723886911f2))) (q (q (w 0x14005805f00d2 0x1e74489857f042a 0xb5436186cf1c7a 0x9f47338871049e) (w 0x1fb418a827f04ee 0x201c40f82f30c62 0x398c437405f8412 0xa3c00e8194862b)) (q (w 0x1b0c16c8c9b0202 0x1b3c72886870d66 0x250418e89bf08e6 0x21ac41a887312ba) (w 0x6b417987ed0fa6 0xc542ee85ef103e 0x1a4c5be4e478412 0x18e411184dd16fb))))) (q (q (q (q (w 0x39c418f85dd0c6e 0xa9c15486cf0eba 0x93c16a88f90d86 0x21ac0d68e4710e2) (w 0x207c17987ed0fa6 0x60a723c86f0412 0x129c18e84c90332 0x1b24361870f0d9e)) (q (w 0x52c49682d90f76 0x14546908867019e 0x16ea731c3e305e6 0x398c57a4e679a92) (w 0x21bc10489a71726 0x17bc2fa828112ba 0x21a418a85dd103e 0x15c42b443159c8e))) (q (q (w 0x2d846d2861d0a6a 0xb34656887303d2 0x22fc31884d3054e 0x1e7436387410cba) (w 0xb5436186cf1c7a 0x207c1798871049e 0x2a1c29544d38fda 0x17fa295c81f12ba)) (q (w 0x2b146b183531322 0x152441b864b0a2a 0xedc39286e306de 0x14d429b84190b3a) (w 0x171c2e486370c72 0x269c2a484d30bba 0x1b1c36187410eba 0xc54438824f05aa)))) (q (q (q (w 0x21ac41a8e4710d2 0x207c17986310fda 0x399418ac86f0412 0x269c301852a89a7) (w 0x14ae324881f05e6 0x1d742958e7510d1 0x1b1c36188bf0d9e 0x134c438824f05aa)) (q (w 0x207c17987ed062a 0x26442de43158412 0x17c736831489a7 0x16ac436405f900e) (w 0x14ae1148568862b 0x1b5c2de823b11e5 0x17746a486370ece 0x14e42ce85d5161a))) (q (q (w 0x20dc4d382f3130a 0x5022ffc81f12ba 0x2a1e29c81418bde 0x17fe43785ff134e) (w 0x8c411a802f03f1 0x17fe73285fe9c8f 0x8429b8c9b0e4d 0x23bc6fe82d716c2)) (q (w 0x20d435986c30ed2 0x93c17986310fa6 0xedc5a74b6190e2 0x18dc111841d06f6) (w 0x23cc30f861d0d96 0x2d84367874d0eba 0x20d4439895d1b4a 0x207c179863110d6))))))) (q (q (q (q (q (q (w 0x172a5b0c7ed10e2 0x326c29a86f907e6 0x7a401080fb0ad2 0x1da41458dfd05ae) (w 0x133c36786b30d86 0x6b458d831d09b2 0xfce2ba824f05e6 0x177456285351c89)) (q (w 0x21a460b8b0117fa 0x1f4c41a857507e6 0x21c4127886f106e 0xe6c2cc43f3934e) (w 0x2fdc4338e458b46 0x15d458d862d099e 0x2c6e17981ad106e 0x21a424a89910c59))) (q (q (w 0xa9c155879d1636 0x269c2a48b6107e6 0xfce3f6886f103e 0x269c2a4860316c1) (w 0x17fe2ff83f387e6 0x35724c8c59d15f1 0x1df43dd8b1b9646 0x17c73685fe96c3)) (q (w 0x39b4437405f900e 0x67c5b088688bff 0x20dc0cc81ad0352 0x18b25b0c1a50f3a) (w 0x19746564e6397ea 0x176c586840c9ccb 0xc5618a886e9cef 0x2db273ccaf5134d)))) (q (q (q (w 0x399c2de4e7b86ea 0x14e41228b0d1cfb 0x269c42a85ad10de 0x246273fc649106e) (w 0x39e26a3c4b71a8e 0x38c273fc05f1cfe 0x261c5934e819276 0x3a0445c4b278ebe)) (q (w 0x32660408c989d03 0x8da741c19305b2 0x72c4804e858102 0x4f43dd8e8789e2) (w 0x1df40e38a3a9d13 0x19847414e8b810e 0x160c5414e8d8d1e 0x4041e780530752))) (q (q (w 0x239453e863b01f6 0x197c387875d1172 0x52c16b86c90d86 0xdd43764e8f899e) (w 0x16241e283a907d2 0x29f4253852100b2 0x1b144c3871705b6 0x1eec74086890d0e)) (q (w 0x21ac2678e8f05f2 0x52c3f6824f0fa6 0x3a461228a3a9d03 0x22e47188e9383a2) (w 0x93c16b86c90cbe 0x3a04434814b0fda 0x24ec59f4e95900e 0x1eec0e5832d054e))))) (q (q (q (q (w 0x21a474a82ed05f2 0x3a06403814b1d02 0x178c1d980ab121d 0x18ec0b8819106ea) (w 0x1a0c32f85210c72 0x3a3436487210ece 0x1eec09e84e105ae 0x21ac41a811d1276)) (q (w 0x23d474587ba8767 0x388c14845e394ea 0x1a2c362865d05aa 0x38c442a85e30d12) (w 0x1fb412783b30f3a 0x38c40e88a3a8767 0xb5c364865f0322 0x9141d988691d12))) (q (q (w 0x219c40387ed049e 0x21521d9c8711d02 0x1df471285e3810e 0xcac49d81c7054e) (w 0x1fb4438824f065e 0xbe43dd8245100e 0xece40383b305da 0x8dc10481e913c5)) (q (w 0x39fc1d9490f846a 0x24ec3ce43b380be 0x6840d389e38f76 0x39fe49481969c4b) (w 0x6647484e8185b2 0x68c0ce89e29d2b 0x66451d82430efa 0x17e02f83b313c7)))) (q (q (q (w 0xece0a58e8910cd 0x17bc744c2cb0c55 0x3a6626b88669d2f 0x7140e08d1b10d1) (w 0x166274dc13d0f76 0x16744378e79095e 0x1d7c264863b1886 0x219c16a82090da2)) (q (w 0x1b3c36182d70296 0x35b2621c81f05e6 0x231454b826f0706 0x261429c85b317ea) (w 0x21544d385ad10de 0x20dc74d8e790c92 0x4f43dd82d50412 0xc7c36786c305ae))) (q (q (w 0x92c40f82f30476 0x3a6e155828c8707 0x1acc1c1879d1c62 0x92c3f6831f0d9e) (w 0xe0e11d881f05e6 0x3a760d482470ef9 0x201c02f881f0706 0x82473683f28707)) (q (w 0x1b3c36182d50706 0x92c11d8e9d063e 0x201c40f82f300be 0x98c6a38ad28707) (w 0x16b443785391c0a 0x39e43248855134e 0x1fb43e98e8f10ce 0x207c179805f0496)))))) (q (q (q (q (q (w 0x20435b4d47900e 0x1e7471882ab121e 0x18044ae4e798fda 0x4f42f18a5a9d1f) (w 0x7140e787bb0efa 0x310c29745e3903e 0x192c300895d063a 0x39aa621c81f05e6)) (q (w 0x219c0a582d714d6 0x178c6218515134e 0x92c6a388691cf2 0x201c40f82f300be) (w 0x310e2bb85bc8bc7 0x38c41558a0d1c79 0x23ba506c7ed0f3a 0x21cc32e8cdb03d2))) (q (q (w 0x14e453586c71c0a 0x219c0a585ff05ae 0x21a43248515134e 0xbcc3f681ad16c2) (w 0x8f44e74d47903e 0xc7418f80fb0552 0x20c32f86cf0322 0x296c36486c3010a)) (q (w 0x178a735c2f305ae 0x17c12583831a8e 0x39d47384383900e 0x125409745e390de) (w 0x1df42f18869039e 0x67c18e8e6b12ba 0x1b0c3dd86cf027a 0xfcc10482d51226)))) (q (q (q (w 0x324061827504de 0x28341c1826d1cda 0x1fb43e9886b106a 0x207c179805f0496) (w 0x40432640c3900e 0x8ce104823284db 0x2ac00d83750db5 0x18e41da804b084a)) (q (w 0x5c40c981910a42 0x197c38e875d02e6 0xb5c36486c30d06 0xe0e17c813d09c2) (w 0x1adc153830d0655 0x1fb4122890f0102 0xe0c3dd893b1c62 0x20d443587d31c4a))) (q (q (w 0xa9c74586b6876b 0xfce122832b10aa 0xfca2f1c2431741 0x38c43f683b505da) (w 0x38941c187bb1276 0x92c41a886b0fa6 0xed6061880700be 0xece1d98a090321)) (q (w 0xeca1f9c26f0659 0x72c71883f305da 0x17c12588071276 0x243e1da88690186) (w 0x38c40e8827107e5 0xed443480c30766 0x201c48787bb05f2 0x30c4f1805f0496))))) (q (q (q (q (w 0x9c4137897e80bf 0x1a1c3618e828187 0xed62d085fe8767 0x27421f9c05f10ea) (w 0x2e142eb490f8bba 0xe242de49139246 0x17cc1f9864293a3 0xfce02f88750626)) (q (w 0x14ca4f1c63f0b75 0xa44ec4a0d891a 0x9dc13e812f0256 0x2e8657d8854970b) (w 0x1b3c34382470efa 0x8ec09e82f1063e 0x39ae3858a709a8f 0xfcc3dd8d47103d))) (q (q (w 0x31243664d47900e 0x257470a89830aea 0xecc3674e15854e 0x17c43a8e15063a) (w 0x201c3dd813d05e2 0xece1f98d47103e 0x292119c0810465 0xfce3be81c10086)) (q (w 0x31ea6a3c31318cd 0x3645b64e1589a2 0x5c406b8c7b075e 0x35e340898702e6) (w 0x21ba1d7c69b0ca9 0x215434dc5ad16be 0x2fdc3164b6d90ea 0x2db602f8b6c9ce3)))) (q (q (q (w 0x21c273ac1c50a65 0x201c125824f0766 0x145426043b38fda 0x105c1d486da9cf3) (w 0x3ec08080531d07 0x239456884a70a42 0x197c387871d1172 0x21a40a582d70d92)) (q (w 0x2dcc282886706de 0x1f4c435883509f6 0x2722745c4c9106e 0x12c32649c9827a) (w 0x29d40c980fb0202 0x5cc1108655027a 0xb5c36486830cbe 0x20d418f831d0552))) (q (q (w 0x207c3f687d310d6 0x16f274ec13d0992 0x272474e4e9f8af6 0x27263f68e8b0f76) (w 0x3ec08080511d05 0xb6c56884a70a42 0x248c38e81910326 0x1b3c36a86870d86)) (q (w 0x249c5684e838296 0x1934028805305b6 0x6440c980fb0202 0xfa423b4e8b8296) (w 0x261c38b84a70a42 0x21c474586890d0e 0x19540f386f712da 0x257415682a9092e)))))))) (q (q (q (q (q (q (q (w 0x1f4c4358835054e 0x52c1b7811d0fda 0x8fc1f946f7903e 0x64c74580810caa) (w 0x52c3e9886b106a 0xe4c1f043f38476 0x79c378820b047e 0xea437186950d46)) (q (w 0x129c2908059082e 0x261c38b82db15a2 0xfcc34486870d8a 0x52c74186f70642) (w 0x1414433836f10d2 0xbc43dd84fb16e6 0x21ac41a89c905de 0x207c3f688370fa6))) (q (q (w 0x105c05943f38992 0x129c144852105de 0x1c5c71e83210752 0x1a1c74189870cba) (w 0x22e452c86890d16 0x219c1b788690296 0x20d427d8b730a0a 0x132441b87d310d6)) (q (w 0x282471c40b38556 0x2cc3dd82f1027a 0x2db41f9879d1c62 0x21d43f688070766) (w 0x1a6a059c81f00be 0x21d40cf87bb0a0a 0x6b4434885500be 0x1912059c81f0166)))) (q (q (q (w 0x91c68d42898bd6 0x1b0c50a43b390d2 0x7443ce43f38d9e 0x105e15382b1065a) (w 0x2ca34dc2c91555 0x9ec32246f7848a 0x17c4f188749393 0x219a504cb6d0dee)) (q (w 0x1a3c45c8e39194a 0x38c46a885210e42 0x21a426487ed0f3a 0x3894504832b0592) (w 0x2cc02f8875100e 0x2aae4348b6d0dee 0x1a2452c8b3f01ad 0x21ac60e8e310336))) (q (q (w 0x35e3ce84c90fda 0x5bc37380d907e9 0x7b40f5807303ce 0xa34147886d049a) (w 0x261c32e8af518f6 0x1a2434588710d02 0x30747188b3f05ea 0x74c06b879d0efa)) (q (w 0xcbc20b819903a2 0xdbc4338a411412 0x141449b84ef0f76 0x1bdc5b684c91556) (w 0x20dc3e9886b106a 0x17c43a87ed100e 0xcba039c8730166 0x9145558525061e))))) (q (q (q (q (w 0x17c43a807316da 0x17c43a8e0f0166 0x264431b405f8166 0x1ce4368e6f0bba) (w 0xd52059c5a315f1 0x35e2dd89b1077e 0x39a206cc68f11c9 0x3ec13641eb828a)) (q (w 0x274c4678dfc83db 0xb2c196424d8562 0xfd6267863884db 0x13b420bc47f0a61) (w 0x140c20b46e79202 0x243c2b444178a5e 0x1bde30485390baa 0x339a06bc42d01ad))) (q (q (w 0x2c9a487c5d9019e 0x1bda4c8c4cf0296 0x1bde02f89a703e6 0x7cc29c8e5d132d) (w 0x92c47c8209134e 0x1b4c45f860d0dee 0x21a417981ad063a 0x21cc2ff805f100e)) (q (w 0x7cc6798ca08def 0x1bdc43a4a09934e 0x16042a585368def 0x393c31b861d0e4a) (w 0x1b4c239875f117e 0x26fc62a8a1d0da2 0xbcc43881ad063a 0x20d4435880710d2)))) (q (q (q (w 0x21cc43a86f71b4a 0x160629c8cda8a97 0x7cc650886f021e 0x183442a89a70b5a) (w 0xadc3ce82a700be 0x3a3237bc54b10e6 0x1b2c70187670476 0x6b417984cf0296)) (q (w 0x17c5a689a6943b 0x16642ce891a9483 0xe7c66d82110a6a 0x21bc087824b1792) (w 0x16b40f98ca11bd6 0x19244338855134e 0x17c41b8a41143a 0x21c440382f310d2))) (q (q (w 0x1e7437b8da510e6 0x21cc2a582a7056e 0x25244c8454b90ea 0x1b4436186f78296) (w 0x91c2dd491b8d9e 0x28763038ac29323 0x11de34a870508ed 0x1cc382c549134d)) (q (w 0xc7c16086d10ebe 0x201c43a82f30476 0x134a039c05f0a96 0x1ce2a580730e0a) (w 0x134e0408209132d 0x328414f80651a4d 0x1cc40f454b83e6 0x1ce434881f035a)))))) (q (q (q (q (q (w 0x52c47284d305b1 0x22e447182d689a7 0xc7c36786870d86 0xecc2dd47058296) (w 0x190a1d9c5ff0b42 0x34a2471c27b04ee 0xecc0394aab80ca 0xece5d185f680e7)) (q (w 0x17a22fbc10b1231 0x17a630e8621083e 0x2dd2561c23b1891 0x9dc14f4b3f942e) (w 0x134c4034b6d84e2 0x1b3c361868700be 0x2dd628a8b4c89a7 0xc7411d82a70a95))) (q (q (w 0x329630882f3180a 0x17c5ba84d310cd 0x1cc41b89a7194a 0x207c403887505e6) (w 0x3c450444d380be 0x219c02f86871172 0x152c4d34a09900e 0x8ec153805f106e)) (q (w 0x2824367831f063a 0x19240398515103e 0x8246ea4a099482 0x14141da86469483) (w 0x207c40382f10f76 0x282417684d300e6 0x282629d893689a7 0x134a5bac1cf0a5d)))) (q (q (q (w 0x15f25b0c81f16c2 0x16f405381290a96 0x1234249807b048e 0x66402f8837092a) (w 0x1e740cf87bb0c92 0x207c0d4877d034a 0x35b2094c07309a6 0xd54021857d857e)) (q (w 0x4a429984ff0a06 0x6943dd877d0f3a 0x20dc5b0819f0352 0x134c0cc807300be) (w 0x177c3e44073903e 0x16b443141298f8a 0xab418e44d3914a 0x228c2d6886096c3))) (q (q (w 0x20742d68828994b 0x346e15687ae99cf 0x95a693c4671b2d 0x133c44046b18d62) (w 0x21c61c4d29915a 0xc74319861e9b2f 0x15c458346338e9a 0x17261f585c8960f)) (q (w 0x1d4a701c08710c5 0x2aaa712c7370b56 0x2f0a555c00903e2 0x192446e4bc3841a) (w 0x255e4ab8e3691bb 0x30e2734cd270a41 0x532741c6fb0792 0x37520a6c6530cfa))))) (q (q (q (q (w 0x3a2e106867d811e 0x2fb2746c8af0325 0x1c5c344875f0c92 0xce421f4bed8d0e) (w 0x7a411b4e9d866a 0x1ac2750c23b0102 0x2ad205cc1e10172 0x211a358c105151a)) (q (w 0x1ee2546c8330b5a 0x33c3364ea385fa 0x3a9e1238a6a9d4b 0x229a754c5af0f82) (w 0x2ef2755c5ad041e 0x83c6ec4ead841e 0x3abe0f488da9bb3 0x1482758c0811871))) (q (q (w 0x119c3c54eb388ce 0x3612734ce690a42 0x39a475acd8709c2 0x21841ed87889cd3) (w 0x3ae61f58b5c9d6f 0xb9a527c13f149d 0x1e2a0bac17b02ea 0x341a693c4671a4e)) (q (w 0x126a683c521099e 0x18ac314842d070a 0x3af626786fe9d77 0x32364f48c8d0f21) (w 0x27a64f48a270f29 0x1e6c513c5ad0f49 0x1d4626787509d7f 0x1d4a760c4371c61)))) (q (q (q (w 0x192457e47538b5a 0x17e4166862a95fb 0x13445264ec38c92 0x169c3234ec59612) (w 0xf82763cb7306aa 0xafc15043e18de2 0x134452746f18c92 0x3b264a88c38949f)) (q (w 0x3b2e3c582ad0ee1 0x2e7a766c4671649 0x16625cfc06d0b1e 0x133c3bf4ecf873e) (w 0x39ac59d4ed18f1a 0x137c26d86e49cd7 0x3b4e12c86f089bf 0x2eb623382ad1759))) (q (q (w 0x186a76ac57510f5 0x2ac276bc5470a86 0x15d43164ab1899e 0x219c08287ee9db3) (w 0xd0c19e85669db7 0xc844a18e369dbb 0x54c72b4943835a 0x14003815e9caf)) (q (w 0x3b861ed876c9dbf 0x592482c6491209 0x1f8a771c005000e 0x1ec0c04ee58296) (w 0x13d407581809dcf 0x3a4189818289eb 0x5540a880109dd3 0x42633981089dd7))))))) (q (q (q (q (q (q (w 0x24ca339c2670de1 0x3972776c153029e 0x17bc3154e5d8c92 0x119c3104eef859a) (w 0xc1c3dc4ef1855a 0x346e68d87c69de7 0x3bd63f582ad10c5 0x3bde12783eb0b95)) (q (w 0x3be645384cf10f9 0x1a3277dc26f0ba9 0x169c57c468d8c92 0x1af635e82ba9dfb) (w 0x65a672c1e919c9 0x3c063a28eff8d1e 0x1bb4541835b17e1 0x129c25584cb099a))) (q (q (w 0x6843d946ed87d6 0x3c0e0a9893097e3 0x1db2782c13d0325 0x1752783c1a10356) (w 0x3c26324827104fe 0x2cf2785c4270931 0x7345d24f0d8602 0x3c3e0d08a74974b)) (q (w 0x3b12788c19d0f7d 0x25c40af4ec58342 0x3aec3224f1385ce 0x6b40d387949d77) (w 0x69c0d0878e9e2b 0xcac12481d69e2f 0x11d44314f19865a 0x52c40a4f1b8f36)))) (q (q (q (w 0x11d440a4f1d9102 0x1e2c23a876a9e3f 0x3c862908f1b07b6 0x2192791c2c118b9) (w 0x11d44564f25899e 0x3c7c3c94f278f56 0x3ca670388549e3f 0x14746a8851919e1)) (q (w 0x146472f88749e57 0x294a72fc51d1366 0x1f1a796c79b198a 0x13844324f2f89c2) (w 0x133c6c24f318f72 0x133c7934f338a42 0x3cbc4564f359e42 0x3cd679a8f329e5f))) (q (q (w 0x3cde1508afd0231 0x3ce60d581a70ed5 0x18e279dc4690f45 0x3cf643a88731b4a) (w 0x3cfe0c9870b1a79 0x215c2678a4d1171 0x254445c4a4d900a 0xb42884f4198a2)) (q (w 0x2104116889c9e87 0x8b643d88a10fb2 0x3b444418cf11a0d 0x2932678cf211e6a) (w 0x220a526c8651e36 0x28a683c8170296 0x2e943c34ed180f2 0x3d1618683289e6b))))) (q (q (q (q (w 0x1ec47a3c13f1011 0x3d2e0c98e0b1e93 0x4ba52bc10b14ad 0x3d360898db504e6) (w 0x3d3e53a88b90f79 0x21b42ef846718ed 0x228444e87c10f0a 0x355e6ab886e98ef)) (q (w 0x37427a8c71719e1 0xa147604dd18a32 0x36761608d9c9d83 0x36ca6cac02f1b29) (w 0x1c7c6f14db38192 0x2a1612c8a848e3f 0x2d3a528c60b14a1 0x15145be4b4f8a8a))) (q (q (w 0x2c6e0e08b1a96fb 0x2e0a615ca1b1855 0x6841c14b838c1e 0x14e430485d28707) (w 0x37763068ddc9bc7 0x309a481c6111205 0x18345424c278c02 0x152e308854a950b)) (q (w 0x2a8a527c1a1149d 0x3ad42904aa3836e 0x10a41a98bd29ea7 0x2ec25e9ccf7081e) (w 0x35c25b3cb670062 0x25845d8c64517a2 0x3d5615e8e349ae3 0xb527abc5af10b1)))) (q (q (q (w 0x1cfc2c34f59843a 0x55c5754587930e 0x3d6e237876a95d7 0x28627aec0f714e9) (w 0xd042e94a198aea 0x14c4573849c9ebf 0x3d866a58806893b 0x3d8e40484d70f61)) (q (w 0x1f227b2c1a30ed9 0x66c53a4f678336 0x2dd42768d5c9ed3 0x29ec0cd8f6489db) (w 0x3d9674e883494f7 0x3dae437846f0f49 0x427abcf57110d 0x119c4054f6d84ca))) (q (q (w 0x32408c4f6f900e 0x7cc4d0854a8193 0x3dce15e897e9ee3 0x3dd645385ab1141) (w 0x3dde45185ab1139 0x16ea7bcc3011ee5 0x1d7c64b4d8f9b1e 0x20143dc8f311ef7)) (q (w 0x31dc7a985af0e32 0x3df62d788649ea7 0x31de7ab8c771ea6 0x22344568f2f18e1) (w 0x3cbe347819498e3 0x13840944f538ece 0x1e8a7bfc63b0c6e 0xf2c1e385af11f6)))))) (q (q (q (q (q (w 0x3dfc3b3868f1e5a 0x16740cc8f57134e 0x4f46c987609f03 0x21d43e487ab102e) (w 0x16746388f81111e 0xc9417681990b76 0x3e067b98f791aa2 0x3e0e0328d950125)) (q (w 0x3dcc5a6830d1f01 0xbb463b8c709f03 0x31c65a685bb0b3a 0x24d439d813d1d01) (w 0x2046ca80f10216 0x8dc032829d0412 0x11263bc2ed0462 0xa6c32549d193a2))) (q (q (w 0x31dc0f889d10262 0x30c13e8c7108ba 0x3de47c081cd0386 0x6647b98323064a) (w 0xc967c182368537 0x18ec31b84d70251 0x1a3c7058e2e98e3 0x342a63bc7671ea6)) (q (w 0x1e12638c63718e2 0x36560438d0b8b5e 0x1a3c6ca8f2d134d 0x31c6638876718ee) (w 0x31c463bcf7d1141 0x177c51f873898e3 0x28fe31d86370992 0x16bc6ca89af0325)))) (q (q (q (w 0x1d9c34789a71e5a 0x23ea51fcc71147e 0x1eac4328d93010e 0x2052638c8750f1a) (w 0x21cc3e387a90eb6 0x1eac2378c709b27 0x163c6c98a3f10ea 0x28fe2ce82090422)) (q (w 0x28fc11a89f50125 0x16ec6c7832503e2 0xbb41918b4d0a7a 0x74c1228f791ee6) (w 0x66414d81cb03a2 0x3c1c78887808537 0x1a6414d8e90864b 0x223c23388748537))) (q (q (w 0x31c62678520947f 0x364e3e085ab0f85 0x3c4643d85ab10f9 0x1efa7a9c1f31b15) (w 0x68c3c54f798336 0xcf41a6849e9f03 0x3e0e267887a893f 0x31ea677ccef0f7d)) (q (w 0x1b0c49182d71652 0x2b3423c8aae9653 0x101425e4acd880a 0x3e1e09e82d69f0b) (w 0x66c3e24f8985f2 0xaf456e4f8b8f4e 0x367e26b8d9e9f1b 0x2172161c2c30661))))) (q (q (q (q (w 0x217a7c7c5ab0b5a 0xa6a6afcf8f1abe 0x20c32c429b920e 0x3dbc40a4f8f89be) (w 0x3e4e53a87c09f23 0xa6c7cac2451b01 0x3e5e13289468537 0x3e6614f822905c9)) (q (w 0x127e1a58341093d 0x39627ccc2591f31 0x4544bb4e59811e 0x2a4c3668a8492ef) (w 0x269608989a4950b 0x2a4e3068e4b0021 0xfd62678ba907e9 0x1bfa5d4c08f1da1))) (q (q (w 0x53c7814f9b89a2 0xb9a781c1a10f66 0x44c2fb4f6d9eda 0x3e7615b87a68bef) (w 0x130c1f184c91575 0x184c22a4abb898e 0x117423380731f3f 0x31c2fb8a389f43)) (q (w 0x3e961088e529f47 0x28e27d3c3fb0bad 0x99417549a5934a 0x127c0084a39841e) (w 0x2fc60d68bf09f53 0x209a7d5c1ad1039 0xc2c7b64fad835a 0x4bc4ec812a9f5f)))) (q (q (q (w 0x3c0e0d68f0293b3 0x2827d8c1ad1261 0x13ec3e34fb38086 0x18341348c189f6b) (w 0x30662688d9284d3 0xdb27dbc35d10c1 0xdb62088351084e 0x20a2208c2131bad)) (q (w 0xc527dcc8270b56 0x364c268813f197a 0x104654284111eee 0x78e0f081e30b95) (w 0xf3442f85ab10b9 0x1bec4918c53094a 0x32f61f585210e2e 0x133c7ba830b1785))) (q (q (w 0x3ddc18a8467197a 0x84c1714a85950a 0x215a109c411150a 0x104643d82e38b5e) (w 0x363a109c9070426 0xcfc0084a858452 0x3eee51c820f0b36 0x314c2e285531135)) (q (w 0x1c6437d87690b0e 0x177c1f585210e2e 0xc547ba8f77099e 0x3ef623383148b0f) (w 0x4fc53f45878b0e 0xc547bb8d9307d6 0x84c29e8fbb1832 0x306470c8fae9833)))))))))) (q (q (q (q (q (q (w 0x84c29e8fbb0b0e 0x84c29e8fbb1f7a 0x3ddc2678cf89833 0x241c60c4cf99eea) (w 0x3eec7884c198d32 0x1a6460c82130a7a 0x10f47db889c8427 0xdb46184c1998a2)) (q (w 0x1f440a586ec86db 0x1bb62d7880510c2 0x40c3768d910459 0x248c45f8ed71832) (w 0x3ccc38b871b0df6 0x15fc024807308ce 0x1a3c6ca8194845b 0x1bb67998721149a))) (q (q (w 0x1bb445985af1e35 0x184c1b680f10226 0x8444fd867d045a 0x147414d853d1abe) (w 0xd52116c00b0426 0x16ac3d2436d9616 0x1a6411646ed9166 0x22ce17983f4845b)) (q (w 0x2c2e4508a4d8bbe 0x24d439c8a4d125d 0x153430d4a4d9262 0x1bec45f8c531833) (w 0x133c29087170e36 0x203c40988170bbe 0x22cc40e4e1988ce 0x22ce2d788651442)))) (q (q (q (w 0xa6c0398e1908ce 0x2c2c4134faf8426 0x1cc70c84671f5e 0x2182109c2130536) (w 0x84c585c89d0b5e 0x3ebe1dd83a08427 0x84c2d0859316be 0x84e29e822d1abe)) (q (w 0x84a116c8b31141 0x16bc40e4213920e 0x84a7dbc8271167 0x3db2109c4110d32) (w 0xa6c7dc4c85990a 0x3eec1cf8ad69edb 0x3db46dd8fbf9472 0x375a6ddc53d0426))) (q (q (w 0x2b5e0058ad700da 0xbac1538a850539 0x3ddc13280cb18aa 0xbb46dd84c11c4a) (w 0x2a161098a1b190a 0x13245d585df1eed 0x286c64282ed150a 0x84c56b8f750426)) (q (w 0x2a16109853d1f7e 0x2b5e7bb89111ee9 0x375a542c9071509 0x184c4bb4bab841a) (w 0x25dc5d58fa892ef 0x1174109851d062a 0x394a542ca8508ce 0x14f45428fbb041e))))) (q (q (q (q (w 0x8ec4f14a858426 0x278e17684c912e6 0x2a1450d83091909 0x132463c4a858426) (w 0x2eae2c984c30b3a 0x31e640785af1009 0x1bec45f8c190871 0x4ba60cc6cf0da6)) (q (w 0x8f44d8877b0382 0x196c60c8c050476 0x1cc1aa836f1ca2 0x101c0658401018a) (w 0x3cc43e8879b1352 0xf8c2d7885b1062 0x14dc4ea8b709833 0xdbc72787250e56))) (q (q (w 0x224439b840106aa 0x177c1f18c191082 0x35fc63c82f31222 0x315415382b5056e) (w 0xe7c63c82f31222 0x15fc50d85df1756 0x357c29e8b0b1746 0x2af21b7cc771f6e)) (q (w 0x2a141b740d181a2 0x1ca1b7c29b0426 0xdbc4eac467120e 0x1b621b7ca850536) (w 0x2d7c6af46d984ea 0x5c25d5c36f157b 0xa6414180d5027a 0xa9c2dd863d1b16)))) (q (q (q (w 0xbc45b5831d0476 0x3ee47068d9313c6 0x1a1436b84fb0c96 0x35626485210e42) (w 0x33143dc82f105b1 0x26bc16c4299903a 0xa642d788271336 0x3544fd820918f2)) (q (w 0x13ec29087210cc2 0x1cc2338bab0992 0x2a141b7864b0c26 0x356109829b0a7a) (w 0x352109ccdf1039 0xbf46c940d58d32 0x33b456b8f751f72 0xa6606a829b02a6))) (q (q (w 0x3c421b7c5871e21 0x3ea47cb82a719f2 0xa6628e829906de 0x1e9c67789210f29) (w 0x1154089879f1e4e 0x2d0c11d8fbd0c26 0x34005806902a6 0x117406a851d0536)) (q (w 0x3e7a2c3c29908ea 0x3542c3836f1f46 0xa6423a846708ba 0x3dd44908d9286df) (w 0x8ec7dc8f111eee 0x18c0348153046a 0xdbc0678413134a 0xa6c14c846708ea)))))) (w 0x29981aa 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(17,14564114486),(21,119861331779735),(29,15436529718),(35,7342524800849396482188),(43,1108019114164297941),(47,117660227911766),(50,11812520075),(55,1058466319492587659),(57,117660630597718),(89,136904970133709),(92,34456821090471478885957638),(94,916177787583101432530488442964),(96,8117414157133615882380),(97,1581235),(100,963868736749756550),(104,1108001519159402643),(106,5030607101225820730636286823243808),(107,121510599082160),(108,1950108670390173710),(132,118477903405421912725274630),(144,1112517216568737962),(148,9298248970029465772060),(156,15089733908563463725062),(160,136905507037410),(166,1825580289944514897476308764278790),(174,107214867234971),(176,119859250954395),(177,122060556427459),(186,995398333932773533),(198,36572035410388215885144078),(199,255042247670909129261018431505),(220,41211078228692684071460008990963318962),(234,557138609431280603302462718096),(241,203417369329699),(243,1819509227992186914),(245,14351864159359312551942),(246,14351864157160289263626),(247,1324114368224616454),(261,1342130966025822218),(265,1035945574924869696),(278,343044839668608080172371685006764564504608),(281,96768163667983),(294,299616552599018869327990562838),(297,96768164503687),(298,1378164161762451474),(299,1378164162030886930),(308,1094498968963309715),(309,1099011912359174291),(310,136902151209120),(324,1139547611231649980),(332,23021416409798554522826648076860304170060117450784),(333,136354341593271),(343,123617129618052973334986786),(348,114852565094406981989965883),(353,869295345208918169),(369,14630576218),(394,128658297241686),(402,123155772473377),(420,14794739153262386675778),(433,12027736546106405347334),(437,117661167575174),(438,9335169520462686912706),(449,309515236545801054768156917789),(460,12175328513094859710474),(464,119860459298954),(465,128656552321162),(466,128657491845258),(471,1328616868608802850),(473,626472924218595102727935164610),(474,139104127467606),(484,12617969311018599497743),(496,1765453939983581200),(498,2028466291749516073564784185065478),(502,1121530463204991160),(505,11843327642267988451354),(506,37783211944481459865616416),(507,12470512453668838203410),(518,981902380739747986),(519,1089988771796639890),(520,15436824666),(523,9187491980682326179997),(535,1135043461982863577),(546,1094495120471548102),(560,122408203798455938494070850),(571,2434136767347830231678982132613144),(572,1013429227600052418),(575,1121520016837673154),(581,1121529913382019285),(582,1013429226861772953),(584,29319845736440270149992480),(590,74961702850856956573515928),(591,9150593988936689279159),(617,16644915320),(623,123314123386407213708361757),(627,2028478672963555933725056765018140),(629,1013431426891710658),(630,68010268694086599878844561),(634,66196547657538609962229900),(647,1135030266232520860),(648,1094477526070509718),(661,9076843046387410411691),(667,194620672491619),(669,1139543762404065481),(670,16242229475),(671,16242262243),(677,1040438178900009136),(683,13873000950870357991512),(686,133603280773290),(697,1621353597059530792),(702,7969817686545802666120),(704,74357904082392437474246790),(719,1639370194860736556),(728,213862125977678),(740,13651113095329869389874),(743,626471110829865676385589756092),(752,13872496542212319518776),(753,106115489833105),(755,1675405039932162132),(756,113652751979878864227467320),(763,6752197464743073595478),(767,15705227350),(785,129205234262170),(786,1094503917571219669),(793,8357145076113027251948350610014240),(806,14351864145614343323654),(807,1900737),(808,14499438098204019736582),(809,14647012050793696149510),(810,1747451633954258978),(811,14942159955973048975366),(812,15089733908562725388294),(813,1842027226129039394),(814,3449143),(815,3514655),(816,3547451),(817,1445753894462185570),(818,3285257),(819,3350797),(822,981904030141407378),(824,3350805),(825,8966122025356365078678),(827,3449113),(828,3514649),(829,3547417),(830,11409694859),(831,68457777383735339923533166142359355421),(832,3416349),(833,3514653),(834,3547421),(835,3383583),(838,9187577549626411516057),(839,3547423),(840,1769969632091111458),(841,1787984030600593442),(842,14499591248083033849922),(843,215511393419342),(844,16309272759),(845,123708011675801),(850,4021867631413578522634),(851,3689569515315591921680),(854,3186995),(856,3209985700644520198170),(857,3383607),(859,2066283061724913516558),(861,3547447),(862,297135834935421602510680637464),(864,3350841),(865,3383611),(866,3416379),(869,14020088512500852293692),(870,15705358563),(875,3547457),(876,16980345011),(877,2028448957264014187361744988487686),(878,222108463185998),(879,14647165200672710262850),(880,3187015),(881,14942313105852063088706),(882,15052993570294320398402),(883,9187491980684004180128),(885,1103497920874348738),(886,74962034928284574700740632),(887,2711851),(888,1004403334164193430),(889,3187027),(891,8458542305425321372521443365453883),(893,3383639),(895,284755528881373903497283764246),(896,3514711),(898,4989928379744481791789851663007776),(899,16712130787),(900,2842945),(901,2842911),(903,3514715),(906,16577749175),(910,3514721),(911,8634121186418619629703),(913,124804368777350),(918,8191345260711358758966),(919,6490985149463174725240367836741664),(920,1819514179955556396),(922,80273610948675),(923,1035908187906162790),(924,1089951383434608754),(925,702641815480746012),(926,100059182145551),(927,3416435),(928,3449203),(933,1116972981198831736),(935,114859759342597481028878368),(936,309521583664748077786442694688),(937,1053922586415644751),(940,657604719695413264),(941,3210003717241516040217),(943,3416445),(944,436896997308579865),(948,3383667),(1111,2629919),(1112,176473763954710),(1113,12885745728),(1114,1396163716999209010),(1115,1292568831210160160),(1116,1288079525166710806),(1117,1292568830941724704),(1118,102816283074587),(1119,3449209),(1120,3088705),(1121,36574286156377732283760672),(1122,1094503917638443206),(1123,977399330331181209),(1124,3247018815222586720270),(1125,2892063),(1126,194065949966350),(1127,3088695),(1128,16616891588724640494861850376637980693),(1129,1562782060006162458),(1130,15839617219),(1131,1107986123713880115),(1132,309521584070549424160954171448),(1133,129205166981262),(1134,1004403884255551623),(1135,10551947485560669921312),(1136,792347517355601883927392223264),(1137,16980476089),(1138,1288079525166710798),(1139,10551974509357860085774),(1140,123158188392481),(1141,8965991420966902775942),(1142,34458075451054093767082002),(1143,11437526296992653131814),(1144,136355079839911),(1145,11806479192865622130736),(1146,1288082823433101326),(1147,2629947),(1148,37782510824073876493189162),(1149,3247018808625516978190),(1150,8154325639884241059904),(1151,16980467944),(1152,123709823869088),(1153,127558852821175),(1154,9335174031209878143154),(1155,14899929271),(1156,139103993348298),(1157,2398346971950310670350),(1158,1013431975439237273),(1159,9003105606939358675099),(1160,309521584070576447957808676896),(1161,1022612830390735987303342891034),(1162,1121531563521802441),(1163,15503966423),(1164,963850593868234838),(1165,794831863124801059288166924347),(1166,2892097),(1167,1715907196183052336),(1168,309521584070549411513952895005),(1169,3383643),(1170,1058470171877130378),(1171,2842939),(1172,2580767),(1173,981864992377716826),(1174,4612208486017445404701),(1175,1134987379708313724),(1176,864771402066083904),(1177,1008886590141939808),(1178,837749804301860922),(1179,1139534415615557826),(1180,127005875372202),(1181,12953297049),(1182,139103322202272),(1183,36574286156372784414244886),(1184,36574286084320138514333728),(1185,29319661151888348744646694),(1186,19647073926779507122053142),(1187,968375087236792467),(1188,1414228693312036890),(1189,2810167),(1190,1292563883072208918),(1191,3449175),(1192,2810143),(1193,3247018808625516986390),(1194,3088727),(1195,1292580925569687590),(1196,10588949044705714552854),(1197,819735405792378934),(1198,9150548936445525671993),(1199,1108012514208530582),(1200,1139532216458084546),(1201,9150593984536427307062),(1202,9150593972441799458873),(1203,963876435813646394),(1204,14315123807345938333762),(1205,103366643728523),(1206,1139547611231617208),(1207,16510623959),(1208,103366643826827),(1209,29319845722916825407553568),(1210,8264983612170240573536),(1211,8191340775807120760979),(1212,129205167063206),(1213,1108007568553828502),(1214,129758144315579),(1215,12953551032),(1216,2580791),(1217,1139547611231699122),(1218,1094504467595583658),(1219,3416411),(1220,27808651550416138681237526),(1221,9076892588182670557362),(1222,1135044010932404326),(1223,12765664863547799822362),(1224,1933457),(1225,16980222128),(1226,127558852591799),(1227,127005875323022),(1228,1134992872366907451),(1230,8929061886975671803965),(1231,9298212941231439749181),(1232,135255433961638),(1233,2398328957551801188366),(1235,15436791894),(1236,80273610948686),(1237,1008926173768187931),(1238,9076798001594171072659),(1239,1035930179346415643),(1240,14564270256),(1241,1135030266030686301),(1242,860209),(1243,3039547),(1244,3039553),(1245,1441901),(1246,1715907196183052320),(1247,37783211921949166198521888),(1248,135797337276502),(1249,12550873242),(1250,37783396497499936803749944),(1251,1855518784631537696),(1252,139102986404025),(1253,19647258443769736931311642),(1254,1094477526070542490),(1255,247607956756593337525648572422),(1256,96766688043142),(1257,13872496542762679066649),(1258,67102467376106367789834329),(1259,14020088509751536091179),(1260,55616491349509745386061958),(1261,135797739929686),(1262,9150639008432972570679),(1263,135797337145398),(1264,13651153631026661179442),(1266,4464580488031405129753),(1267,1053944578527314058),(1268,1116998270905163831),(1269,19647258443765338347929626),(1270,19647258443769736394440730),(1271,135797739798606),(1272,3121467),(1273,129207784136843),(1274,129207784038539),(1275,11806461178466844147744),(1276,1589837195895308344),(1277,139103993348266),(1278,9529810983),(1279,129205167063182),(1280,139102985822269),(1281,139104597401820),(1282,1116999922856960055),(1283,13651108582383788974135),(1284,76473487373226593046184130),(1285,11585118278274758623261),(1286,8302025737250526199961),(1287,309519768837001462063827255318),(1288,8191345281055680061587),(1289,16980476124),(1290,11585073225236054728730),(1291,15839584457),(1292,16711999537),(1293,122060489121946),(1294,136905506963639),(1295,2028463815567242959403672777801746),(1296,1135040155125456974),(1297,1139544860908855483),(1298,1013431976714739923),(1299,128653061644312),(1300,13872496542762007986201),(1301,7084252354570109820987),(1302,995414828352340162),(1303,136355281420488),(1304,136905708339416),(1305,113643639274792352479641625),(1306,6973589919925296857224),(1307,1693488158186733624),(1308,1058448729051447443),(1309,12953452704),(1310,139104060407869),(1311,9298167937122211668057),(1312,9731948587),(1313,1121502422637977753),(1314,1108019114164330709),(1315,1139544861244612796),(1316,9076798001593970139286),(1317,1292581477406097430),(1318,2810223320251282772810597565744056755414564896),(1319,436899197539819542),(1320,1094495120403939478),(1321,1288077324331466777),(1322,1094498968359362743),(1323,1107986675685073043),(1324,3394610777814538125334),(1325,37781330205426611501801486),(1326,1013431975707672733),(1327,2028466290842674116885172300431366),(1328,1292566082363932698),(1329,11806208973589243494429),(1330,8634076146574324023500),(1331,11806479192865420607517),(1332,138554170474717),(1333,16711999664),(1334,869298094524833945),(1335,113650833504966254321205273),(1336,12765628834750780792861),(1337,16443203754),(1338,1288061931168702486),(1339,14832738480),(1340,7933050323380293140618),(1341,85772108693537),(1342,12765709902292852490266),(1343,29319845736440270149648410),(1344,35063091961364546388115530),(1345,262466865186225991416331452422),(1347,136905507037415),(1348,102815746965565),(1349,1396214294534086678),(1350,1917123),(1351,2066283061724913549334),(1352,3247018808627060539418),(1353,1094475324563996806),(1354,1139516820946133145),(1355,8966176093294126874824),(1356,16309272791),(1357,309517654212968340240143351840),(1358,157239759601686),(1359,1589839395724034140),(1360,1013431976445812881),(1361,4612122915974116999197),(1362,9076798002144061571207),(1363,9187586568370605449369),(1364,995413179554291858),(1365,1004403884255740039),(1366,123709958094937),(1367,609136020754362200886062153922),(1368,12987485177736650776608),(1369,136904298954967),(1370,1288077325875019802),(1371,307044495029306091031447011394),(1372,1292599619347955737),(1373,4503237210804313755287719671758870),(1374,16980426972),(1375,129207784259659),(1376,74357461319975881103687815),(1377,16980467761),(1378,74357498236005668575838402),(1379,1004423126850265222),(1380,1121531563521925336),(1381,76473745663678469178458306),(1382,40878690077821190448496409363344851138),(1383,136905506832567),(1384,1558296054712582203),(1385,135256239522002),(1386,15772262576),(1388,73752592536779443454320793),(1389,1139544312226996437),(1390,106115221422237),(1391,1697892797673570336),(1392,36573843362462369485094944),(1393,1139544312227045589),(1394,106114683740217),(1395,123709958037664),(1396,1049458024417689794),(1397,986394433817034909),(1398,15838552113),(1399,73450914551754191149826242),(1400,123709823869144),(1401,4990074469669792943508653083770934),(1402,16309346526),(1403,1418702609883824188),(1404,16712040679),(1405,1288072926284955665),(1406,1004403884255756423),(1407,1121530462130938039),(1408,136905574113496),(1409,3394610782210772647950),(1410,4464634531228745654297),(1411,1292661194280861752),(1412,10551947485560401297437),(1413,16242229362),(1414,1108019114164265138),(1415,138554170474700),(1416,1012721393541574235948188811274),(1417,123617277192009961460531234),(1418,37782916774058281436413978),(1419,1711498158918238300),(1420,136905506963643),(1421,8302034738949739716753),(1422,103366643761299),(1423,74357941011906633402073300),(1424,262474119589653374185372729350),(1425,1013431975707648145),(1426,8707408186728694349856),(1427,8458373944670886119360754182750234),(1428,68626385359346965059001263501881876506),(1429,1288079527045734425),(1430,37782916774041237999403034),(1431,616568497505077240885111349426),(1432,1135044011000389853),(1433,37783396492986989851140125),(1434,36574249208860685067567129),(1435,16711999710),(1436,1292583676697788442),(1437,1288079523354746894),(1438,106115489857689),(1439,9335115477815706222749),(1440,12618009843415447429145),(1441,873795096142897298),(1442,4464503924086947323918),(1443,1878064824006230098),(1444,1540279456911474713),(1445,849303339624973870246088081440),(1446,15503966391),(1447,32947139672586426409041964),(1448,31738066351074600693334050),(1449,123709823844567),(1450,1933505),(1451,7626953570371634206016490371997718),(1452,10588976082247068418073),(1453,940909694565930950099722534969),(1454,1558314196654506013),(1455,16980467932),(1456,11806461178467179749408),(1457,103366643630131),(1458,3039579),(1459,4990071992580751785728524608987271),(1460,1062978719844114637),(1462,135252615291046),(1463,4243165518152600313935),(1464,113652309244507546731610184),(1465,1139532215182966941),(1466,1013431976714248337),(1467,139104597409949),(1468,40878669783029768294051512579830472904),(1469,4990044759108075033841701747089430),(1470,4021867631413578498082),(1471,1108012517094400198),(1472,127008761372873),(1473,8523382168583801094294),(1474,6973621448971180490896),(1475,106115489857681),(1476,1139516819335520401),(1477,111838699131638170830815282),(1478,1094503917571203273),(1479,15839338695),(1480,15570837649),(1481,133606435250386),(1482,1094504467595583690),(1483,1139544311555875029),(1484,9076843046386672410790),(1485,1139545961964257458),(1486,846853145309220565352855535686),(1487,15906463915),(1488,10552501427763268501521),(1489,129207784661197),(1490,106115221364881),(1491,139103993389257),(1492,792721505884709003),(1494,299610809352780439751368302624),(1495,16510574807),(1496,1139531665427153084),(1497,1819510327235371014),(1498,1108012517094400166),(1499,9113795087927726661802),(1500,73450951463264434129682626),(1501,8523395679932774531207),(1502,12550750362),(1503,76473634947177533052436681),(1504,139103993274569),(1505,103366643654795),(1506,1855518784363036704),(1507,73148203431966121018425546),(1508,873796744135131270),(1509,123709823836320),(1510,73148535482366097423524041),(1511,138554170466505),(1512,16980345037),(1513,599233709365912283561411625098),(1514,599233709365916789913845137612),(1515,193138594659002634868287946758),(1516,1094477526137757862),(1517,76473228605323876575412256),(1518,1441253589946695712),(1519,995415927595483293),(1520,32040223766784440828968970),(1521,139104932946151),(1522,1121502422705299632),(1523,1589839395187032124),(1524,135252212498582),(1525,1108012514208301191),(1526,5821668117791996939387748397580320),(1527,15772483789),(1528,105563586043937),(1529,1121515618656944322),(1530,74357498236005668777279682),(1531,1121515617918664857),(1532,1121502421899804825),(1533,16711999704),(1534,136905708208329),(1535,9187537021627946164418),(1536,11806479192865622130720),(1537,8966117539901095518355),(1538,11806479192865622065184),(1539,139104597278907),(1540,1121524412534538294),(1541,136905506881719),(1542,1121518917259010231),(1543,102816619405466),(1544,16980467817),(1545,123709958062173),(1546,309514329630174497402702397472),(1547,9187537022178238865602),(1549,75264155229773255257055264),(1550,1288059731944095769),(1551,1067475172176052429),(1552,1094478076094898330),(1553,135254494601427),(1554,1108019665060905147),(1555,136905506832571),(1556,1121523865061097589),(1557,8191340768109532520602),(1558,13651153631026661310546),(1559,7707625169460216035147098670825538),(1560,74357424408490929508499590),(1561,64383048328715367900954771),(1562,819752445470695478),(1563,8265136760399987286172),(1564,1288077325875019790),(1565,36272091640008665385730114),(1566,8966176086144348250251),(1567,138554170474699),(1568,1139539912905294018),(1569,15503794352),(1570,11806713413031996907552),(1571,3394610777814538043406),(1572,16980467888),(1573,609136020754375711680917299334),(1574,1094498968963571890),(1575,3039575),(1576,12618090910408166268950),(1577,12618090910408166268998),(1578,309521584070535900715876286496),(1579,73449401725068866288173190),(1580,34759975017706602023297038),(1581,16712098014),(1582,1139547611432943800),(1583,139104932823228),(1584,27808651491856697866321945),(1585,1139544861915709645),(1586,2066283061724913541134),(1587,139104530170044),(1588,139104530301116),(1589,1044956623813542082),(1590,1139547609688121549),(1591,9187586552975899164832),(1592,12987070831177367224352),(1593,16711925943),(1594,37783211944479808718897181),(1595,16913318012),(1596,15436562490),(1597,12765561280206010277917),(1598,116009685147786),(1599,100062068129809),(1600,15704965174),(1601,12550619275),(1603,9076811512392046551190),(1604,4612122915974116933661),(1605,16711999681),(1606,1116992773347090489),(1607,100065222598710),(1608,129205167079578),(1609,1094503917571096746),(1610,106114013339790),(1611,14020088505352482938909),(1612,11811512335),(1613,15089733922307694616582),(1614,37781330205425513064038426),(1615,1013431425616593053),(1616,127005942538390),(1617,11806208973588706598929),(1618,16242262130),(1619,8523364152535621886146),(1620,76473561110659443088392348),(1621,111829918476942290041921591),(1622,11437499272096421175334),(1623,9076847545038497456278),(1624,1108012517093924999),(1625,15532721526545035624504),(1626,14020088512500852424796),(1627,1878064273109434418),(1628,68010268685079400624136345),(1629,9298140864396686942298),(1630,4746653334432758550782198227329056),(1631,129207784546474),(1632,1540279456911474743),(1633,8265006132916753858593),(1634,102265051004955),(1635,12987070831177165439005),(1636,19647110851798349490888718),(1637,3209985700644520198158),(1638,837748702038319162),(1639,102264245854266),(1640,873801694353686698),(1641,1107986125593714823),(1642,1108019114164035762),(1643,36574286124867380446691360),(1644,8191340768108727459987),(1645,9076838540038198575238),(1646,9076892588182670459046),(1648,9076892588182737838246),(1649,12550873258),(1650,1108012517093335079),(1651,15705047104),(1652,123157785739322),(1653,133055940280337),(1654,1135026963334570077),(1656,871585959134110364018242494496),(1657,1107987225440993430),(1658,8302034750497766260896),(1659,8634076146023963771018),(1661,118209782366343),(1662,37782510941183411468107802),(1663,1053921484756230223),(1664,981863890114265167),(1665,1116971880478941263),(1666,136349106503777),(1667,1135026965348057115),(1668,9298248963432396005392),(1669,126453501517840),(1670,819711762869313590),(1671,83569393467409),(1672,123155503054865),(1673,1008889884716498961),(1674,1058470171877269642),(1675,129207784521915),(1676,1098981675520901141),(1677,9150404801458388541468),(1678,123159933223002),(1679,128649974784017),(1680,1013432525933666450),(1681,1108012517094195335),(1682,11812397191),(1683,1116971878935371863),(1684,9298276025712023183453),(1685,8670969634721742692491),(1686,123709958062113),(1687,1103504517272920247),(1688,65289410570967669760229521),(1689,1013431976446140561),(1690,1139516821147680944),(1691,9335174021314072223938),(1692,139104597401788),(1693,139104932954332),(1694,12765628834750780792858),(1695,139104597278877),(1696,1094503917571219657),(1697,8043744303020015943879),(1698,130307765616782),(1699,139104530170013),(1700,8744815164959368052930),(1701,9150422813659485626426),(1702,9150404799260976144438),(1703,1117015863091470423),(1704,1117015867252736089),(1705,963853889651286094),(1706,1108020210857074854),(1707,8634085150470546735193),(1708,8929233021562488823895),(1709,76472675504782428916056208),(1710,8302034744449780940953),(1711,1917158),(1712,103366643630227),(1713,1062978719844090060),(1714,109411071762566),(1715,16443596987),(1716,123709756276893),(1717,68010268703093799133618329),(1718,7969822190145430036616),(1719,846777892867563541),(1720,1139531115671339196),(1721,74961998034774437586477204),(1722,1008925627905581208),(1723,134703127953584),(1724,1135030261869674529),(1725,135252212367495),(1726,1900689),(1728,139101174423728),(1729,1134986279256858703),(1730,138548129792097),(1731,85771571437596),(1732,130305752514731),(1733,128655344140454),(1734,106115490046128),(1735,1135043461244567728),(1736,1035907085978312783),(1737,128658296766492),(1738,126453501517839),(1739,10551929466763845304337),(1740,12802603403636021887036),(1741,1121531562716274872),(1742,136904768413846),(1743,114852565094406981922807837),(1744,846824135148410040490903928854),(1745,12765628834200420999194),(1746,9298249001915302977622),(1747,1058466871597039680),(1748,981870491076845706),(1749,12953518141),(1750,1013430877135913114),(1751,8117553797862142460051),(1752,85221816000646),(1753,103366643605651),(1754,968375087236792473),(1755,1058473471016042667),(1756,13651113095330339184727),(1758,8302030247998388715677),(1759,37783396492986990186438681),(1760,9150566931049000927325),(1761,8929206002164486258781),(1762,9150404784419448447030),(1763,8043694750228364476572),(1764,12618090910408166268953),(1765,9150548930945954291766),(1766,1058452577677959344),(1767,1099011914909573335),(1768,1094495120471548039),(1769,1099011913835569335),(1770,11409694862),(1772,1058448727910523015),(1773,1094478076094898346),(1774,1094477526137757831),(1775,119859855179931),(1776,103367622207080622914215958),(1777,1099011915513651410),(1778,1107986675684991111),(1779,9076626847213796155539),(1780,15570657447),(1781,1040454121818611890),(1782,127005942538418),(1783,999919524135018579),(1784,1107988325019869334),(1785,1040434330609311894),(1786,8080547705428643233947),(1787,16309248215),(1788,1013416031379914905),(1789,9076838540038198714502),(1790,11437499272096421175318),(1791,139100771729562),(1792,11843372711803125203004),(1793,136347495047183),(1794,1040455773703241863),(1795,122609975640142),(1796,119857236893723),(1797,10552519480646496944142),(1798,128658297012282),(1799,16980582593),(1800,3039519),(1801,1292596872448065586),(1802,12765583798204147130397),(1803,1008926170479853643),(1804,41875590779857571287148489379047489568),(1805,32342160285471893740584982),(1806,1139516821147631786),(1807,1139544861982597307),(1808,11812519979),(1809,11811512359),(1810,1053968766440915078),(1811,117657945169943),(1812,66498447197151379519078544),(1813,1053944579198607495),(1814,837755298705260571),(1815,963872585039691799),(1816,117659959230487),(1817,123154966257689),(1818,139101174431904),(1819,1396163716999208998),(1820,1288061932712206361),(1821,1139545961964257467),(1822,1441187618913443865),(1823,968380582781444234),(1824,1292601818639646749),(1825,1621353597059670056),(1826,129207314784426),(1827,126456052449450),(1828,1035911484024561697),(1829,16510771395),(1830,27808651491857247890653210),(1831,122408351372412926619615298),(1832,123315045737123898500644930),(1834,1324114368224616471),(1835,7896048723000072126550),(1836,129204428611723),(1837,129207784308875),(1838,8523413698179507732623),(1839,9298163401634934923350),(1840,1094503917302759510),(1841,616568497062355382568339652792),(1842,15532676456459941634086),(1843,8671019180364488261808),(1844,871585959133831136440144814112),(1845,32342160285471891928621070),(1846,14362173526),(1847,136905574113464),(1848,75264709114042207981469849),(1849,9187586568371209437337),(1850,1013430876934217881),(1851,74357904041852894002430098),(1852,1013430877135978650),(1853,282280555386464869279681052690),(1854,1058472920253743280),(1855,173174826385422),(1856,2213875024314650247182),(1857,1022624913892845366627530965014),(1858,11812519951),(1859,123709756547229),(1860,1121531563521802433),(1861,12550545547),(1862,176473763954702),(1863,74660135442699059968262201),(1864,1581216),(1865,15101075609),(1866,1581089),(1867,1121531563454693569),(1868,8043744255183340355613),(1869,11437274089915626496022),(1870,188022327369750),(1871,16711753904),(1872,3288653839),(1873,702630266581557309),(1874,981904030141407387),(1875,16711999633),(1876,1121482078853652508),(1877,1135009921911193679),(1878,15772115098),(1879,129205166784551),(1880,1288108114348269600),(1881,12987052816778924843040),(1882,1134992877668802653),(1883,133050571571297),(1884,12765709912188457246749),(1885,5132066198221377662967195737981080),(1886,309519770017737215563647942678),(1887,15704719384),(1888,83568722632727),(1889,1139547609889439897),(1890,3579078226250094272541),(1891,9335007374382219100317),(1892,1544782504635138062),(1893,9150404794861318774800),(1894,71331087906225955992436768),(1895,1062978719373934731),(1896,6493974576207536177291),(1897,1004405533522993302),(1898,1121524414950457434),(1899,206716307021912),(1900,1121531562649387192),(1901,981902378725490711),(1902,135255501365443),(1903,119857237680263),(1904,702640713217204252),(1905,119859250946183),(1906,837769592356388891),(1907,66498483964537087903039633),(1908,9335043381186522202265),(1909,986394981559394438),(1910,8264983604474263158880),(1911,1121531563454693529),(1912,113643491624268673533354039),(1913,103916398821404),(1914,1116992768381034553),(1915,111829881506892948957519927),(1916,9298212975316300472413),(1917,1108019665061036217),(1918,139104932913357),(1919,238046012424206),(1920,203961151963150),(1921,7084391982655930638369),(1922,1288061931168702478),(1923,85771571437601),(1924,133605831205053),(1925,9150593986187843231944),(1926,106115422748825),(1927,1288082823701569558),(1929,8043627195683594010770),(1930,105563317608481),(1931,85772108308513),(1932,8265010643116403949720),(1933,1116976276981882958),(1934,1117012566838542363),(1935,9150422813660022513722),(1936,106394622395774242019573792),(1937,1139547611432943799),(1938,1134960438653182030),(1940,122601586999374),(1941,9150589446846235230297),(1942,86445058993886516537311264),(1943,238046415077390),(1944,1134992874514653262),(1945,106394769933672195751084064),(1946,8633945522389490941968),(1947,609133904838885837323243815058),(1948,83572548182049),(1949,8486186877131357364311),(1950,940910601334199779885021052988),(1951,32342160285471891928596494),(1952,34759975017706603835293718),(1953,8965959893569615552647),(1954,869295894964732061),(1955,981886977240703003),(1956,981886983817609243),(1957,10552519497145680920590),(1958,7969961814929762943129),(1959,10552519480646496944150),(1960,1020138763848355997006137401376),(1961,1053969318881452208),(1962,139101174423712),(1963,15436873824),(1964,11585046203638290464813),(1965,5608458783280471924752),(1966,10551929455767185498137),(1967,1108019665061036227),(1968,9150548933144977547322),(1969,8043618171438351753274),(1970,188030850195478),(1971,1134992876326101017),(1972,1288061930967343126),(1973,8634040080387332194393),(1975,8265105217604838694970),(1976,1108012514275680432),(1977,12953551031),(1978,138554170458236),(1979,133056612319346),(1980,1008892084880678937),(1981,15385147566806989758493),(1982,16912449639),(1983,7707939644313202626611048220467260),(1984,1116971880478416921),(1985,8486484127351483146333),(1986,8966117539901095993546),(1987,1414163272303001629),(1988,1414199006430904349),(1989,1089956881932107809),(1990,106115154313373),(1991,136129065544266653944101778672672598777862),(1992,9150593984536695742522),(1993,86446682307337513307734038),(1994,16980123831),(1996,9076644863811731775665),(1997,284755528844466903997535723542),(1998,8928908745346887721017),(2000,4503214924862473048370571058618457),(2001,55314075418151553732362264),(2002,129207784661131),(2003,9076897096179270721714),(2004,614085967522769778845787701382),(2005,105559626465313),(2006,1035933474257379361),(2007,121510666264714),(2008,7084207325725359611937),(2009,7416311777693990502540),(2010,9335169515515353694236),(2011,15436611648),(2012,128658297061440)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577049,get4 s2577049 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577049 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3dd42678cbd1eed 0xa6414d80730822 0x1a1c7a8436f920e 0xa6c4ea836e8827) (w 0x293449542998532 0x5640ad8e2486df 0x20bc27087b28b0f 0x3ee46448d929337)) (q (w 0x5545a1823b1eea 0x2696006800b00d2 0x364c2ef899918e9 0x3ddc7ba8e0d1f72) (w 0x161c4d28e2502a2 0x7641538f4c934b 0xbcc270867d137e 0x3ee46c986ed0bbe))) (q (q (w 0x5547bb8f751c1a 0x1cc23a851d00d2 0x389422e829b08ce 0x1174233807312ee) (w 0xa6c14c8587134a 0xfac67e429981aa 0x1ce449789190b0f 0x3dfc44146ed9256)) (q (w 0xe342ce82ed0952 0x83c2cd8595163a 0x1c5c38c89230ebe 0x1bb40a78ced0a42) (w 0x1bb629e89f3026e 0x8d434380811675 0x248411d867f041e 0x1f4c41a886b0f76)))) (q (q (q (w 0x219c72b881f10e2 0x1bb451f846708e6 0xa6428e829b120e 0x119c48846ed81aa) (w 0x246417e84e10fa7 0x3ea439c892f1262 0x1bb40ab81590e76 0x35428e829b13e6)) (q (w 0x352376c2990a7a 0x241e14c853d13e6 0x161e4158587105d 0xb6415a821711d9) (w 0x1b5c330831d05ae 0x148448885470e42 0x305417984cf07ea 0x4dc70c8587045a))) (q (q (w 0xa1420880730152 0xa6c376890706de 0x184c618422d81aa 0xdbc06780c7045a) (w 0x35414d86ed120e 0x3e840678fa8845b 0x119c23a80731f46 0x147414d8907045a)) (q (w 0x26a2116c6ed01aa 0x24421b7c7370b5e 0x1ecc4cd83f585f2 0x161e3ff882b105e) (w 0x1ee239bc2fd18e9 0x26963e089078b5e 0x85c16c47378e6e 0xad41c1866111da))))) (q (q (q (q (w 0x21243ee88130e42 0xbf46638c891546 0x1cdc2a381290bbe 0x2a40a8858718ee) (w 0x14f44f9813706de 0x127c4bb80108253 0x4a422e846700e6 0xa64376822d13e6)) (q (w 0x35428e829b050a 0x76c71441298a7a 0x8a4471829c845b 0x4406680c70b76) (w 0x27ec4f98593067e 0x14f406a8d5f0b42 0x33c2ed40d58252 0x1a6406a4129819a))) (q (q (w 0xa660d68fb681ab 0x3eb224fca450a15 0x6b414d80d51166 0x91c5d440d581aa) (w 0x1b1417986f68b0f 0x1cde2d788628ddb 0x1b2418e88d705ad 0x1cdc44f48b38daa)) (q (w 0x235e0d2879a8e6f 0xbaa4bbc00716cd 0x17c47d349d5841a 0x278e20485da8be3) (w 0x29361a0833d08a1 0x2a1630981151895 0x2012508c4071421 0x18da56bc7b91f12)))) (q (q (q (w 0x26dc50a49bd937a 0x2c761538dfc936f 0x1e6a5b3cdc70b35 0x177c4df4b6b88de) (w 0x304a5d5c2fd1753 0x29346534c1388ba 0x3bec3154445888a 0x15d45fa4c158c02)) (q (w 0x6e60dc85d69833 0x30c609682790265 0x2852625c5a11ac5 0x393263acdfd1302) (w 0x27a43f24c8585e6 0x1d4e3a989a8994f 0x32f640285ad1021 0x337e45385ad10c9))) (q (q (w 0x33b60d4819f0ed9 0x1e32677c14b094d 0x1c2c6774cf9810e 0x36144474cfd9172) (w 0x364e68088769aff 0x22243d08e1718c1 0x16b443e4c618fe2 0x3ce471987a09b77)) (q (w 0x375e7d588589b8f 0x2224706c1ad1051 0x38660d688209c2f 0x22ca712c5ad1c2d) (w 0xc341364e338e1e 0x394e123877484db 0x2222788c6d71809 0x67c3de4f278b5a)))))) (q (q (q (q (q (w 0x1ecc0cd87949e73 0x3d460d2878e9e9b 0x3db60a182f91c99 0xc827bac08711e9) (w 0xac45bd47098e12 0x3dfe0d2881a9eef 0x22c27cbc5171531 0x3e8671e8f9f81ea)) (q (w 0x2c027d1c949164d 0x16b442b4fa78bde 0x364c7034fa990fa 0x381e3688c009b27) (w 0x216477a8fab8dda 0x1bb43448afa9f73 0x52c2d688890f0e 0x1b446228d8a9f77))) (q (q (w 0x21647dc86ed03e6 0x357c6738b311f76 0x182c4748a991b26 0x26ea622cf9705a6) (w 0x248c3ae863b048e 0x132470b814b1a7a 0x364e70c88769377 0x229437682ad1c0d)) (q (w 0x3ee42d688890fee 0x8c410489ec8ddb 0x1bb42a581f3054e 0x1bb60a582f31abe) (w 0xbcc37689bb1bad 0x29ac7d4824719ce 0x182c6228d5f048e 0xefc24f46ed9f2e)))) (q (q (q (w 0x175a24fcbb90a72 0x10a421986611292 0xefc31d850b0ece 0x3e8a4a4c4c90b3a) (w 0x301436786d10d86 0x52c4a485bb0476 0x209a4a4c2f30992 0x6b44a449bb8b5e)) (q (w 0x27b62d7887a9293 0x3d5c7db89490821 0x3e5c30586ed093e 0x52c4698cee8ddb) (w 0xc342f1877091a7 0x31161df8a2e9293 0x175a703c2491475 0x10a42198fa38186))) (q (q (w 0x9147dcca770a16 0x1bb67cb86ed0c16 0x337c24f85af1141 0x1bb44328f970c16) (w 0x3eee0e38d028ddb 0x1a2437bc6c50ded 0x189c2ac85d29f7b 0x3a263058e889f7f)) (q (w 0x357a7a8c19f1ea1 0x3c9c42c4fc1922e 0x20740d4877a9e4f 0x208c0cf87be9f87) (w 0x108473d4fc597e2 0x5c47a785210156 0x1b24341865f0e3a 0x12a42c4839105b2))))) (q (q (q (q (w 0x3262055c14b19de 0xc7c70582d90476 0x1c4436b868f0cc2 0x1ee442f82f10156) (w 0x1fda055c14b10b6 0xc7415382ad0a96 0xd542198b290d9e 0xbc41238c4314ee)) (q (w 0xf6c3e188a50f0e 0x339c79380ab0b5a 0x2ae0a585c10992 0x2aa1c8c247046d) (w 0x357c28b860b086e 0x10864a681908157 0x239433480970119 0x1b5c34786530642))) (q (q (w 0x33bc4d487110092 0x40422b83e30812 0x7d421080f101f6 0x20c43058ef50fd6) (w 0x26540f4814b0fa2 0xd942bb860b0ada 0x132440e8b731abe 0x2367e080ab0dda)) (q (w 0x2dcc329c2471885 0x1bb42d683db0f0e 0x145c793808d0156 0x23a2046cd5f1f82) (w 0x4b2334c5170ca6 0x357a341c0df021a 0x3f143768b730cd2 0x3ea47e08517011a)))) (q (q (q (w 0xefc5cb850c811b 0x3d5c334cbb90a72 0x2e347ab494d8dda 0x2a6428b894d16e6) (w 0x30da4a6c08d0dda 0x16845174b97869e 0x147464ccb97186f 0x382e376851d0cd2)) (q (w 0x382c2d085f316ed 0x236376808d129a 0x3ec24a6c2471891 0x1b3460a4b77811e) (w 0x17ac31389370af2 0x17ac5644c158c16 0x1b3477d4ac98c16 0x182c2f5896d1592))) (q (q (w 0x238a564c6ed011a 0x234564896d0b42 0x2efc1aa408d8dda 0x173e30585a10b9e) (w 0x29dc28680c30be1 0x2b2628b860b048a 0x39ee286824514ed 0x2a643768ac90119)) (q (w 0x30de3348c369593 0x1c5c1f1892319dd 0x30c6308f210bae 0x6640e381c30be6) (w 0x182c2648245065e 0x2b241888a990a2e 0x31867d486ed011a 0x31a277dcb871b8d))))))) (q (q (q (q (q (q (w 0x2b241888c610b42 0x1b32564c08d0dda 0x29dc2868a451ea6 0xb4c28b860b048a) (w 0x3f1e0a582d698c3 0x2e5c3768c3718c1 0x2a640468ac90a2e 0x2b241888f72986f)) (q (w 0x2b26376808d186e 0x23456485eb1d11 0x19a4622408d8dda 0x143437680ab172e) (w 0x2342918fc5085a 0x382c6dd40ab9532 0x148c055885710ee 0x3c9a055c08d1532))) (q (q (w 0x32341904ac99782 0x175c12e8ce7186f 0x35c2da823b0c7a 0x148439086d7070a) (w 0x231c564845d1e2a 0x11040558b730a12 0x23454c85230c16 0x2dcc5e084c90dda)) (q (w 0x2ae04686ed0156 0x10b454c85231cf5 0x26c2564c0ab011a 0x1bb40558b73048a) (w 0x2ca2055c08d1592 0x308c2eb4ac98286 0x32a42f5860b04e2 0x120437685eb085a)))) (q (q (q (w 0x12145b9808d0156 0x236376808d0156 0x232055c60b1c95 0x3d32046c60b1c96) (w 0x3a8c43246ed9ea2 0x143e7cb850e9653 0x20ba611c4830a61 0x1e7a622c7c9033e)) (q (w 0x66c3cd4c61856e 0x4fc60e4dbb8f72 0x1ea43e387fb1c17 0x32f413081749cf7) (w 0x315e5e18c569d13 0x3a26287808d1d11 0x27e2751c08d1979 0x3d364318cf11e36))) (q (q (w 0x8dc253823b0e11 0x4b422b802707c6 0x26a41b481f50222 0x4dc0a9814f02ee) (w 0x98417341778992 0x5dc7a8cef30e13 0x59c30585711e9a 0xc84750819482ef)) (q (w 0x1b5c34786bb051e 0x1e6c39080f51e9b 0x5dc5344f7399e2 0x33fa0bbc50f1dea) (w 0x2bb43104a698b5a 0x1c6c36b88bf0642 0x231c79983bf0e42 0x1fac0bb8f7308ba))))) (q (q (q (q (w 0x3c9c53488631dea 0x25bc7448ea319ce 0x83467141778c16 0xa945ec81151526) (w 0x182c13381f319f6 0x5de5988ea302ee 0x42129c1f504a5 0x2a4e0a98a69829e)) (q (w 0x94c549830718ad 0x3a8c0bb8aed848e 0x2bb447441778a1e 0x143c4b78ea302ee) (w 0x2bb468e41778c16 0x182c4b781771012 0x29a20bbc50f011a 0x1a66ed8c2100d2))) (q (q (w 0x357a287c2471999 0x145c7dc417782ee 0x5dc305864b048a 0x2bb628b891682ef) (w 0x15ba666c14f0e45 0x315a67fc36903ea 0x3332534cbc314d2 0x53c4d44c5782a6)) (q (w 0x8340084ccd82a6 0x3e5c24f8c789a3b 0x127e04681770c16 0xc7411d82ed19a1) (w 0xefc1dd897c9d13 0x10a42198c248777 0x182c7cb83bb0a16 0x2aba0bbc49f02ee)))) (q (q (q (w 0x374a24fc429085a 0x309a285c4290866 0x21c3b94c258852 0xf6c4a687729e67) (w 0x3ee60bb8f739016 0x3e5c7518fc9900a 0x2fcc48a4fcb811a 0x20a27e6c50916e6)) (q (w 0x17a27e7c7b31cd6 0xd243698747117e 0x15c423884730642 0x29dc2da8b250476) (w 0x20c442d83a7077e 0x143413085f08bd3 0x218c77a85e90e8f 0x18c42e08859103a))) (q (q (w 0x3f2c0bb8fc50c16 0x3a2c47545e99f2e 0x94c53b850d0be2 0x16b41ed8787048e) (w 0x3f2c0bb860b1e4e 0x17a66af85e91f2e 0x17c60bb8aed0cd1 0x140428b83090b9d)) (q (w 0x17a47e5817709fa 0x19a674483208b9f 0x17a42f88c9902ed 0x6b444645cf8b9e) (w 0x17c60d687f08bd3 0x7d467f85770e3d 0x357c185860b14d2 0x173c7e58c9996e6)))))) (q (q (q (q (q (w 0x83c2ae4e8982ee 0x173c7e58e890616 0x16844be45cf82ee 0xc9c53b87469d13) (w 0xc9e1828f190c16 0xc9c3a3c245065d 0x3f2c2e78517060a 0x25fa193ca9902ee)) (q (w 0xc9c1828e8b8592 0x32640bb8fcb0b9e 0x3872193c1771f96 0x3f2c2e7820f04c2) (w 0x238a193c32702ee 0x30522e7ce3b0b1a 0xc246544c158902 0x2a6428b85eb184a))) (q (q (w 0x3f340bb83271f96 0x5dc30583270bd6 0x37aa612c699064f 0x142c133836d11c6) (w 0x145c5cb850d077e 0x3a8c2858177184a 0x33ec0344c25864e 0x3a8c1338c250616)) (q (w 0x3f22612c32702ee 0x309454c808d0a2e 0x142c1dd850c9933 0x3772285c517064e) (w 0xc2c0348ddb0b9e 0x309464c8a990a16 0x142e19381770c16 0xc9a286c5a116a9)))) (q (q (q (w 0x2f744b645cf969a 0x1244388845d0dae 0x32a41f182ed094a 0x173c366849f0ba6) (w 0x13243d88b97036e 0xe4c3ff85eb0c16 0x202c40288091022 0x2340bb850b182a)) (q (w 0x1b3414989828923 0x25b43138579195e 0x12442848b7317e6 0x142c2f583270c16) (w 0x1174605429382ee 0x29c449187170a42 0x3f343d84491900a 0x145c40581ad0922))) (q (q (w 0x182c26488110526 0x5dc28585eb064e 0xa4e04687ff1012 0xa4c54c85171f71) (w 0xa82046c08d100a 0x374c160896d0056 0xa4e2f5860b04ce 0x142c1498e0f0119)) (q (w 0x2360558177064e 0x234557849f16f1 0x5de51088628157 0xa4e6cf89f11415) (w 0xc9e64f8dbd1799 0x124616b89f10d95 0x1a3c24fc3cb0325 0xf161e284a90e22))))) (q (q (q (q (w 0xa9467d81150021 0x92c4e544a58c26 0x7cc65082a5054e 0x4401682388a17) (w 0x2aa132c265052e 0xd0c7af40ab89d6 0x260e26b8f6c8b9f 0x272e30085ef163d)) (q (w 0x18042bd85ef0c4d 0x29c64a8843e9443 0x140449b847f1441 0x288630085eb0b9e) (w 0x2d5642a8ccb0fd5 0x2de63e082f9101d 0x1ec25cbc6011d2d 0x202440288111cd6))) (q (q (w 0x30560ae8a1a97bb 0x18aa612c92718f5 0x38b263dc6490a4e 0x34d264cc1911172) (w 0x21c0ca4ca98596 0x2d1e5a386889a6b 0x25da5b3c20f16cd 0x1e40c04977805a)) (q (w 0xc9e27883269b7b 0x376e47288af1801 0x37761608d550c55 0x38b609e8e8d1945) (w 0x251a71dc0d70a61 0x1baa4a3c01104b6 0x1bae316862b0af6 0x1e22542c5191509)))) (q (q (q (w 0x35547374e6b848e 0x2c08c4e8d8582 0x2ec36d4e97800a 0x2b436d4ea38832) (w 0x2b40c844238846 0x2dca056c0f3023e 0xb247a240f39f66 0xcc236dc7c50486)) (q (w 0x1b6c3c44f198592 0x69c0d581a10f4e 0x1b6e0d6882b0332 0x14ba7a2c0d70a5d) (w 0x6a44154d6b9ad6 0x1f127afc7891d2a 0x1b6c4458b1b033e 0x3d7c74a882b1096))) (q (q (w 0x3db615687f89ebf 0x1ec0c08127014d 0x3d7c0d287a69f2f 0x196a7afce951056) (w 0x73c5064fb9842e 0x11bc5ac8a52941b 0x3f2e62888209f93 0x1e527e6c3e31ba5)) (q (w 0x18442b74fd18346 0x5640658cf69fa7 0x3f5e08b89309fab 0x37842ef89551451) (w 0x3f362ee8fcc9fb3 0x146a7edc1f31fa5 0x2f0c5b34fdd82b2 0x2b025b3c5151a2a)))))))) (q (q (q (q (q (q (q (w 0x65a560c64903ee 0x339421f4fdf94e2 0x192432e894f0522 0xd742b6888699cb) (w 0x1ac27f0c64906ae 0x10f27f1c24f027a 0x1c046294fe59296 0x3f9e1f584aa98a7)) (q (w 0x18ac7f4c2770c89 0x10fa7f5c6490bf2 0x26dc6554c4f989e 0x3fb638584aa936f) (w 0x2c22553c607154d 0x18a27f7c13f1fda 0x180c60c4ff1870a 0x180c2ba8edc9833))) (q (q (w 0x175c38a81b89fe7 0x323465341b98bb2 0x3fd62808bd0994f 0xa427fbc0c71261) (w 0x293441b4ff9849e 0x3ff646a88469ff7 0x14a431e8a17126d 0x40062778a089fff)) (q (w 0x15d4562cedd1589 0x16841d950038c06 0x52c7f688e48767 0x401e2fc8b00a00b) (w 0x10d2804c9610c89 0x402e13e80110802 0x208c4058a630f7d 0x3d3c64c8808a01b)))) (q (q (q (w 0x3c8e3038f22a01f 0x168429e88e312d9 0x18ba808d0071abe 0x3ebc1d988e30af6) (w 0x16842c988331406 0x40444fd82110bf2 0x25121d9d0071abe 0x18aa4a2c0f5034a)) (q (w 0x6947d0500799c6 0x404610786689f43 0x2ee427e863d163d 0x14e428b85150c92) (w 0x3ebe0358fae9773 0x4143cd86730fd5 0x2072339c0f101ee 0x11bc5a450139dea))) (q (q (w 0x14e47848b669693 0xe64377820a96cf 0x12ac10c80590756 0x1c3c16d82d719de) (w 0x172c3a287430cc2 0x93c3f543998296 0x40560d28a528ddf 0x1b5c347831d117a)) (q (w 0x318c23f48bd834a 0x318e324862b0a46 0x175a80bc19f0f71 0x4066324827f04e2) (w 0xc043248f990655 0x406e0e58f8c9f33 0x40763c780f71a69 0x97480fcdeb134d))))) (q (q (q (q (w 0x1b6480f5021857a 0x3d5615e8f550a4a 0xcb41498c7b10e5 0x9641388275100e) (w 0x406c3dd82bd0496 0x21c47aa8875203e 0x128428d82bd2042 0x3d5618185e2900f)) (q (w 0x18a44ae891f1e79 0x14f40f9855b0ac6 0xe3458a491f903e 0x247c2ca859b0b3a) (w 0xbac43a813709ae 0x338c53982710612 0x259c11d820f05da 0x1a1c59d491f85a6))) (q (q (w 0x2040cf831f0d9e 0x83c176891f0472 0xb4c4b3881f0476 0x9141808cd0923f) (w 0x18347474967841e 0xdec1288a1e962b 0x171c2e284e309ca 0x247c79e8c550c3a)) (q (w 0x20d443588711b4a 0x1b3c3b4887510e6 0x1b4c45f86d10ebe 0x398411d82ed0636) (w 0xc1c18487bb0366 0x207c29a820f05ca 0xc6e123877d048a 0x138e048803f0149)))) (q (q (q (w 0x138c48c8e571ac1 0x247e0cc82471786 0x207c48f819f0f75 0x1eea48fc199170e) (w 0xc0440f819f060e 0xb0c02f491f923e 0x91c0cc891f00e6 0x207c1808b86923f)) (q (w 0x247c3ce8199034a 0x247c7488072923f 0x327c506491f8332 0x35b40bc89c2943f) (w 0x5e603d848d141a 0x1df40d4893b103d 0x6743dd4e57923e 0x395e48f877d1cae))) (q (q (w 0x1df472b81a30f39 0x22ec0c9491f923e 0x395e01a838a9177 0x31c26cdc2771b35) (w 0x12e42064a9f953e 0xb9c2ed8b0d019e 0x2a82730c2611e12 0x2dd449b8aa18926)) (q (w 0x16941cd897c9d1f 0xc2453986429e7b 0x408610789faa03f 0x2d42811cc43126d) (w 0x40842ff4b51840a 0x8ec4a2502580be 0x7a416585bd103e 0x15a41f682cd0f3a)))))) (q (q (q (q (q (w 0x21cc2ba854913b6 0x251413d8e62928b 0x15244ed87ed106e 0x27124a2c8730aea) (w 0x3344176830112ba 0x20dc02f85710b66 0x34524edc59d0c2e 0x188c3dd89f302ae)) (q (w 0x1d7c31b82ed05fa 0x207c4ae83210da2 0x185c48f823b048a 0x17c10785950b3a) (w 0x398c4ed85bc9cc7 0x17fc02f820f0b2a 0x7146b549db90ea 0x25146d289da9ad7))) (q (q (w 0x83c7234945a04a 0xc56107831493b7 0xc6a4a2c945134d 0x207c4ae83210cc6) (w 0x1fb448f823b048a 0x3a62331c05f0a6a 0x1eec64889bf1bea 0xc1c138881f12ba)) (q (w 0x198c66882ed0602 0x247c41b88751b4a 0x29cc737887310e2 0x14fc107853d19c6) (w 0x407a331c05f128a 0x14fc10786630b42 0x230a331c05f128a 0x16ec2da823b0ae2)))) (q (q (q (w 0x25161588cd69187 0x6e26d2c1570989 0x9ac13087091552 0x17cc1da86429553) (w 0xed602f83090cc6 0x10a425980cf0819 0x398e180805e8967 0x160e31d85830951)) (q (w 0x117424a8cc710d1 0xaac58a862b0f3a 0x198c3f6891f12ba 0xed640f83b510ea) (w 0x12ec1f184ab10cd 0xe34331864b0bae 0x219e02f8c91026e 0xed443386010635))) (q (q (w 0x1b3c36a89230e3a 0xc7c671897d0b2a 0x391c11d85b304e2 0xbb433187ed123e) (w 0x21bc1078e63103e 0x17c18387bb1cda 0x2bd429c8f088637 0x39b443786630636)) (q (w 0x27e4663431b84fe 0x1fb610785fe876b 0x219e172820f0d99 0xc6c13087ed05c9) (w 0x17fa18dc05f0cc6 0x182473086630a72 0x1fb602f866315ea 0x324409b891f1741))))) (q (q (q (q (w 0x1b3c736868710de 0x8ec48f82ed063e 0x1df4331805f04c2 0x1df6122881f048e) (w 0x1fb43be831505c9 0x17e02f866304c2 0x17e02f831b0b79 0x1fc44b184e11221)) (q (w 0x1fdc1f58da2862b 0xc6e3fc87ef0fd6 0x33046fe86191955 0x253c38886bb020a) (w 0x198e1f5870d0e82 0x2082386c4eb0a59 0x1194372477d91c2 0x16b43fb47ed88be))) (q (q (w 0x1b3c3a68a6e90d3 0x25762d787f491c3 0x25f6304853f0ad5 0x14c24fcc4ef16bd) (w 0x31fc3f84a6f9e8a 0x5410f89ce962b 0x48c19080ad0406 0x38c44d1421f832a)) (q (w 0xf7c4b449cf994e 0x14e44924ba187ba 0x120430280aa98ff 0x257a055c5171566) (w 0x67c531495f8c22 0x87e10f831c9567 0x9926d1c8b10639 0x99614b823900c6)))) (q (q (q (w 0x1f0a14bcf391041 0x1ffa731c8a709ae 0x1f0a736c815055a 0xa5c3be4e99827e) (w 0x67c3e3477d9012 0x3d7c61c4f39905a 0x3c544114f458ff2 0x3b663018ed8a04b)) (q (w 0xb52813c6070535 0x275e362875f13ae 0x40a6153832b12c9 0x10ea1b3c3670ad5) (w 0x22fc4a7861f0b86 0x3d43588c1d0d16 0x3904705502b88de 0x40b64948f889c83))) (q (q (w 0xf2817c24f1c72 0xaf47cc403d8406 0x33863048ce08407 0x3e6621e894b1bf9) (w 0x40ce237903181f2 0x1b3470f858d1c39 0x173630485cd0ba2 0x38767c4813d1cfd)) (q (w 0x3b6270fcc410765 0xab43d388a917ee 0x39fe42582a70556 0x40d61568a6b1151) (w 0x1fa81bc105087d 0x704698503980b6 0x33261558cc89a63 0x16522fbc10f0bed))))))) (q (q (q (q (q (q (w 0x694632503b8e0e 0xe1c516503d8556 0x4ba1c3c12b025e 0x1fba04ec131013a) (w 0x1bec5a04a2d855a 0x41060e680a6a07f 0x410e0828a711871 0x411644381a70f45)) (q (w 0x1e84812c1a52049 0x11a43b550479e2a 0x3f2e7e5881ea093 0x27ec6af504b9056) (w 0x113c7e9504d8a7a 0x27c474504f99b6 0x83c2ca409f8332 0x414e6fb808ca0a3))) (q (q (w 0x29142e984ad163d 0x232c66345d38c92 0x21cc3d48f2b1eba 0x3d7644081a10a32) (w 0x90c7ae81cd0585 0xb0e43183db0f16 0xb0c3e38fbb1f19 0x71c68242c390c6)) (q (w 0xf144314d059f1a 0x1f1c0a188ad099e 0x1f1c0d08203102a 0x205445682c31a0a) (w 0x36d2161cf950406 0x1f12682c2bd0186 0x3d76125825d1416 0x3d7415080f10321)))) (q (q (q (w 0x1c841f5868f0cc2 0x201c233852114fe 0x201e0a582bd0c92 0x22ac378c25d0de1) (w 0x29fc52783eb01e2 0x201c51f87c910ea 0xb0c49d8d050296 0x52c1e248079f2a)) (q (w 0x3e3606182a09ebb 0xaf432488b901e2 0x3eee29087210d1e 0x3c6a82ac0c31bd5) (w 0x201c7dd814b078a 0x3eee186897e900f 0x26ca403ce95100d 0xaf425088071f76))) (q (q (w 0xaf47dd48079f2a 0xa84078900ea0af 0xaf4101864904ba 0xeb469e8b7ca0b3) (w 0x18d417f8805040e 0x177c4888cd70c36 0x4fc25490591026 0x1f3425090570f62)) (q (w 0x1c5c49187210d1e 0x1c6c45f87190ebe 0x201c40b84cf0a42 0x80c7ca82c31d2a) (w 0x3c7c6828f90840f 0x81e1018807040e 0x164c104838d1305 0x152c7ab42ff8b2a))))) (q (q (q (q (w 0xe3615e883f048a 0x152e15e86491f19 0xb0c403c467198d 0x13843438bed0e2e) (w 0x22843e08f9310da 0x260e1c68203101e 0x1ee2682ccc50321 0x34143438717198e)) (q (w 0x269c7be84670b5e 0xe3410182c30332 0xcac176830d1306 0x152c07882451b02) (w 0x2fb2682c2bd0332 0x16bc79688651e62 0x341457f8125134e 0x3c41c682031306))) (q (q (w 0xbb46c081990a96 0x914195827f061a 0x3cac4884125857a 0xb0c103888310fe) (w 0x44c72f901915fe 0x10dc28c844d0892 0xbb4186827f024a 0xe341228d810656)) (q (w 0x41540cc854b057a 0x9141984125857a 0x371a092c2bd024a 0x3dc2103c1991c0e) (w 0x28643fd82c38c22 0xaac15b82a70476 0x113607c843c871b 0x1bec21f454b88d2)))) (q (q (q (w 0x18b623f862c9307 0x192c57fc649204d 0x34f68168a749a0b 0x218272fcad710c9) (w 0x3cb459a8689164e 0xbb426b88630f36 0x1ee40cc8c7b03a2 0x3634138827f10ca)) (q (w 0xaf46c0901b1476 0x52c28b88550c92 0x3414402851510ae 0x36367bd86889b03) (w 0x9146828d810249 0x181c101864a9a0b 0x34126c0c29b1a0a 0x1b42101cd810406))) (q (q (w 0xbc7a14b27964e 0x1c8c1a08a549a0b 0x28a43ca4d818022 0x22fc367831d105a) (w 0x3082795c68b0d0e 0x99c30682a104ee 0x3d0e16f8df49843 0x1c0a7b8c4671149)) (q (w 0x6743ba4eff9dfe 0x3e127bdcced0f66 0x183c67f4f7d8a32 0x284628c8a1099ff) (w 0x174a7c2c11d2049 0xafc52b45d3a0a6 0x13de27b8bd094af 0x3772542c0071509)))))) (q (q (q (q (q (w 0x2c7ea4ddd8c0e 0x3a363038e8c9f1b 0x3322730c6491cc1 0x29345574cc9834a) (w 0x2fd676e8bf4955f 0x1baa5f0c1df17c1 0x145c67a46eb8682 0x38b60cf8e2c99eb)) (q (w 0x40ca5a8c54316a1 0xb841324f938562 0x3f56324904e84cb 0x11127dfc6011f7d) (w 0x9fc80544458c1e 0x3a8e19c8ea2a017 0x161a7cbc1c11f2d 0x70407945878382))) (q (q (w 0x2b3628b8acc81e7 0x3520bcc1c102f1 0x3fcc60c40d58c2e 0x111628c84449833) (w 0x2b32805c34d2015 0x18442854acd8c16 0x406e2418dd08a17 0x30e245bc8b70325)) (q (w 0x10fa812c14d009e 0xd0c2ec502786ae 0x1aec45a41b98372 0x12cc2e685d68bb3) (w 0xc141738a23121e 0x243e2338cd68b9b 0x4d24eac15b13a9 0x15441b1502d83b2)))) (q (q (q (w 0x3a1611d8e848aa3 0xa6a819c1cb0a59 0x145414d504f824a 0x40644bf5055a09e) (w 0xa8414f8e9718fa 0x145c0e882bd04ba 0x415e14d904f15fe 0x227c3d18dbf1139)) (q (w 0x269c45087c110f6 0xaf45b6897ea0b3 0x415482b905903e6 0x145c57f81cb03a2) (w 0x413c14d82030b5e 0xa6e1878c668407 0x80e7488f950405 0x2afa15ece091e8d))) (q (q (w 0x8ec1614abf8412 0x80c0928c7295ff 0x9fc63d864a824b 0x9145f281251d22) (w 0x49610182c50c0e 0x3efa101c3eb1671 0x318444042c58bda 0x3c5c7bc87a08bdb)) (q (w 0xf142d68e9897cb 0x4fc1e24c619f52 0x8446a489849d33 0x33fc4c2c8c50022) (w 0x14e4204844b07f6 0x3d1e30585cf1bc6 0x9847d68f5d18f1 0x31e27aec5af0186))))) (q (q (q (q (w 0x3de609b814b1922 0x41147cac2451e31 0x3de41e281991f5a 0x280c45084cf1eba) (w 0x14647a3887b110e 0x3d1e2d790530a2e 0x3eb43c2827f170d 0x221c1e283db0332)) (q (w 0x414c5af4f5d8b5e 0x3d7413a8f789f7f 0x221c7df88a1099e 0x16bc28b851910f6) (w 0x112c4c24f5d9e8e 0x17d45c98e4b0812 0x3d7429c8cff0c16 0x134474c45f59e8e))) (q (q (w 0xc3c3e18e17130b 0x16b42f986450626 0x204418387089e8f 0xf1463081370296) (w 0x81a630c5ad1f52 0x66470b8f5d9f2a 0x3d1c77c8c611f2b 0x16b42fa8fa91e4e)) (q (w 0x17d682985170a32 0x31860cc8f5d1bad 0xf8c2ad8e2111a5 0xc0480c8f09100a) (w 0x1d42710c24505da 0x3a2c1958f1b054e 0x15c42ba84d31c42 0x133c6af82450b7a)))) (q (q (q (w 0x4dc5814e2199be 0x8dc10a80811386 0xf8c2ad823100ca 0x9ec13785d70baa) (w 0x4dc09f8f508bab 0x22fc51b85d69e8f 0x64c581868b07c6 0x7d44f18010946f)) (q (w 0x8d411b820d0ab6 0x9847a38a370102 0x318428c88570c16 0x15c428b85f51066) (w 0x278e6af857509a6 0x3bd44f18fab1009 0x16f42ba85d50586 0x207466f84cf0c16))) (q (q (w 0x21646af8c611c42 0x17d428c88570a2e 0xbcc48d8c048bab 0x278e593831e9237) (w 0x230c36785dd1225 0x16cc2698ef50642 0x129467f871f0aea 0xb944b88a690452)) (q (w 0x3d1c4f182ed1652 0x8ec48d880504c2 0x133c710881d0baa 0x146442b860b19be) (w 0x20cc6af8c6110b2 0x271a2eac5170bea 0x37b42688ac91dea 0x1ee4402881d12da))))))))) (q (q (q (q (q (q (q (q (w 0xc2418782770882 0x19142eb82ed0626 0x31842ea85f30db2 0x146442b90530c16) (w 0x17d46af851710b2 0x1e6c7848e8a8883 0x8d42dd8e390b1a 0x175609282450fd6)) (q (w 0xa9c14382a10fd5 0x3c42ea881d063a 0x1a2447288b90102 0xbe412586f70da2) (w 0x1f4442d88310706 0x2d7c43242878342 0xa1e42b82870bab 0x1c7e1798fbd11cd))) (q (q (w 0x244e42b8c6111c9 0x18d41f185dd1f45 0x1a244c3875f19de 0x9142dd859d1226) (w 0x215c267871f103a 0x175604085d510b2 0xf8c40e8d770bad 0x33bc17682f30496)) (q (w 0x198449186f705b6 0x52c39087170e32 0x2e5c78d4719899e 0x2cb238fc45d1276) (w 0x167438f881d05e6 0x82438c8c710b76 0x1c66267814b046a 0x8ec122891b1039)))) (q (q (q (w 0x2d7c63088650e32 0x201414387b90baa 0x146442b90530c16 0x110428b85f510b2) (w 0x2d0c11d89e2850f 0xbb41808409103a 0x324417285d7099e 0x9845398f4710ca)) (q (w 0x414c3058b5f18c2 0x17d442c88571066 0xa1c10785190a2e 0x4c43cd42878882) (w 0x6640c186ec8883 0x1e7c07a87ee8bab 0x58402e81888beb 0xadc40a405d82ca))) (q (q (w 0x73402241618f26 0x201238cc131025e 0x59238fc8570296 0x2c049491380c6) (w 0x17a4416491b800e 0x271e73687e28bd3 0x391a4f1c2ad1801 0x1a0a51bc5bb0b1a)) (q (w 0x1a3c7ba4b27918e 0x218c678878b0e42 0x34a596c7a9034e 0xbf440b4c61821a) (w 0x60a4ccc9990f62 0x3c9442b405d80ba 0x371c49d83249aef 0x2a6e1798a9a9c43))))) (q (q (q (q (w 0x93c255892705b5 0x280c4174e3987d6 0x257a501c4c9099e 0x14d429e85cb0496) (w 0x23740084e6d8b82 0x3c9632482bf14ae 0xb6c179824f1155 0x36242db4f4785b2)) (q (w 0x370e6e188aa9ea3 0x31aa7aec1050fe9 0x49402f4c6b885a 0x1c8c2ed407380e6) (w 0x11542608bc9018e 0x3df42028aa5073e 0x180477745db850e 0x33046868f5c9ddf))) (q (q (w 0x2f82686c43b0872 0xb5c16a8055042e 0x119c6e880729eeb 0xedc2734f7d88ba) (w 0x13b628a84ec89cf 0x2fea591cb2319e9 0x328267ac57518d6 0x93c1494fa38226)) (q (w 0x3eae1f58b048527 0x1102385c70b1655 0x64c8078d9501e2 0x3f2418f86cf0d0e) (w 0x110663c8ced1c12 0x11027dec5af0f35 0x190c176830904fa 0x9147db88e30be6)))) (q (q (q (w 0x1cdc4d3823b048e 0x28840468c490712 0x14f449b8c4111fe 0x15fc2d08c4b1ffa) (w 0x13bc28085051abe 0x190e1878b868883 0x229234dc30f0d35 0x27de41487f713ee)) (q (w 0x1f0a5c3cfe30fdd 0x3b4c76d4fbf85e2 0x14147a5819501e2 0x3c4a827c5150a2e) (w 0x414e09a827301c2 0x414c1c488ff1f51 0xc7c40482a705da 0x21c11d8e2d0642))) (q (q (w 0x215c3de8821052e 0x41548118440a0ab 0x21c82786870d9e 0xa5c42b85230a4a) (w 0x145441d89370a0a 0x29481c80a6a0ab 0xbc48298808a073 0xc8418f82a705da)) (q (w 0x1a1c36790390476 0x148c2928501209e 0x141414b88210f7a 0x24dc82a877f0086) (w 0x292827c5151076 0x10c8278081048e 0x20ec49b90550efe 0x1102827c5250a2a)))))) (q (q (q (q (q (w 0x1edc50450559772 0x218282bc5050a2a 0x12a459d83eb079e 0x1a1c09f819f094e) (w 0x16b43e150599246 0x41643dc905720b7 0x1ee282bc5050992 0x91c81c505ba0b6)) (q (w 0x40e629285010a0a 0x1ec282ecdb31e25 0x4dc09f814b1386 0x41860cf8320a0bf) (w 0x21c79f8c4b108d 0x3400788330eb2 0x1d6609f83430012 0x21c7e790550a75))) (q (q (w 0x132428a8775103a 0x3f3e49b85051ef6 0x414c1408d3917b9 0xa9c17682f1026a) (w 0x1a1c3679061063e 0x3ccc40250639676 0xa9c17682f120a6 0x1a1c3679061063e)) (q (w 0x418c61880f10322 0x145409f87591f9e 0x148c29285010992 0x8ec2828f7b209e) (w 0x386c3e14759a072 0xa0407887b11a72 0xbb409a813320a6 0x386e190831f054e)))) (q (q (q (w 0x1a1c69a80f11861 0x1db47bd85230a4a 0x3cce28287b92072 0x1ecc79986cf1c35) (w 0x132428a87590f72 0x3dec82785230a4a 0x1d6681c823b0a0a 0x386e09a827d20a5)) (q (w 0x110469282c30235 0x149409a813301c2 0x4ce28b87590a46 0x1ebc3f28a630fc5) (w 0xa9c0f482951c6e 0x1a1c32e86cf046e 0x4b40788c990d16 0x145c039813304f2))) (q (q (w 0x3dec82785230a4a 0x9e63ac85052072 0x386c6188da91385 0x1d6413c8235041a) (w 0x141429185250a2a 0x46c15f813284f3 0x9e448d8c31005a 0x148c29285172072)) (q (w 0x9e63678a628267 0x1b3c190823b13a1 0x21c47f8bdc852b 0x415c14a47598ee6) (w 0x4fc0a587b0852b 0x9e682b827897bb 0x24da64cc81b126d 0x24da6d4c5050f6e))))) (q (q (q (q (w 0x10c3ac4e1b9006 0x14544028e1b0712 0x1d6609985050992 0x23fc11d8e2d0f85) (w 0x386e0438f3f0b7a 0xfac2208bb90f11 0x132479f8b030f0e 0x22cc3b84bb98296)) (q (w 0x296438780f1020a 0x2ee41e786490952 0x132470d876d05e2 0xd2c282904f0296) (w 0x296609980430712 0x328c3678ac920ad 0x16f42da823b0c7a 0x29643dc877b05e2))) (q (q (w 0x413c28284c90c92 0x1cc09980430712 0x29021c4c7590a2e 0xe4c79f8e4d0102) (w 0xd0c0a58c4b108e 0x24dc00480451066 0xbc428084c90a2a 0x4cc82783891b52)) (q (w 0x10c7e743898eb2 0x413c1c4881b1932 0x67c6d443898266 0x14147bd80431932) (w 0x16b431188468c7b 0x3c419815f0612 0x141428a8937001a 0x57e099863d0712)))) (q (q (q (w 0x9ec25985d70529 0x17c09782e7054e 0x295c070825f1b66 0x145c32480110612) (w 0xe2482785230a4a 0x104021834b0c7a 0xe1a14ac13302be 0x9cc12c826f0236)) (q (w 0xa5400583091e26 0x140428285150a2e 0xd2c31e83890a4a 0x3f3c099815f0082) (w 0x4cc0af834b0086 0x38247a44041a09e 0x10634d80408267 0x1a3c0c8864314f5))) (q (q (w 0x38c426484a70e22 0x14142928041024a 0xd641f2415f8a2e 0x2a444c3835f0952) (w 0x1e9c55a846f0d12 0x218444a87dd0ff2 0x13240af83eb1f16 0x1414020812500be)) (q (w 0x80c73d42958a2e 0x17c26482951152 0xcb482f82cb024a 0x149428b8041061e) (w 0xf8c0af42038a0a 0x192482f82030bae 0xcb413d826f0a0a 0x403a0afc525061e))))))) (q (q (q (q (q (q (w 0x175c2e683e31572 0x40aa101c12500be 0x2e1c40482e7026e 0x1e7c0cd820310fe) (w 0x57c3de87ef1102 0xa9c165826f04f6 0x17c324830f065a 0x149402081251c62)) (q (w 0x57e28b85150a0a 0x298c4ce838d063d 0x20ac3d387c51026 0x1b3c22084a707d6) (w 0x403c3448687130e 0x132428b807317ba 0x1414020815f0dda 0x2ce40c842038a2a))) (q (q (w 0x3ff42f98a08852b 0x15fc28a85a11a72 0x4fc82d43598612 0x3ea465283eb052a) (w 0xd7e376805f1c62 0x96482e895f0881 0x132428a851706be 0xc24282804102be)) (q (w 0x173c554435f86b2 0xd641af85f31442 0xd6628b86490612 0x314141895f05a1) (w 0x1b342eb840d0196 0x30da062c5f3163e 0x38c4673900f115e 0x408c11d80c504ba)))) (q (q (q (w 0x1040af86ed1442 0x1b341ac85cf0a0a 0x145428b85f3163e 0x285a062c4fd0c92) (w 0x2c7c36680c50c7e 0x24dc27e85150a2e 0x415432485f30b9e 0x31632485f30b9e)) (q (w 0x21fc3f78fe31011 0x38c415382030f7a 0x14543248f2318ba 0x1040af86ed0a46) (w 0x145c1ac80730a0a 0x40ac3f7435f818a 0x1ef43cf887f1102 0x38c465381330406))) (q (q (w 0x1040af86ed0a2a 0x145c1ac80730a0a 0x1df21c4c35f018a 0x1454101900f115e) (w 0x1414020815f0dda 0x1e3a1c6c0c506b2 0x38bc3cf879504f2 0x1bb428a838d01ee)) (q (w 0x1cc282804102be 0x9e6062851706b2 0xfac25382f11c65 0x38bc3cf87950f1e) (w 0x1cc37680f101ee 0x17b4410438d8266 0x192413c838d0406 0x10428284c90a2e))))) (q (q (q (q (w 0x1454062835902be 0x20aa101c38906be 0x9e410188a91f3a 0x1040af80c506be) (w 0x2bf405480108083 0x85c74b824b11da 0x1d6c459831f1f8e 0x213c44087c705e2)) (q (w 0x19246538161112e 0x1b3c34486c50cbe 0x4cc0398a530d0e 0xacc15582a70dda) (w 0x225447640c5856e 0x46463e80a9120a 0x3a5c1258afd053e 0x22cc18f8fc7042e))) (q (q (w 0x197c32482f10eb6 0x1a1c36786890d8a 0x25b20afc07314a6 0x200c40982039a6e) (w 0x80c3e242798082 0x10413c815f0f6e 0xacc15586ed0266 0xa9c28b8515018a)) (q (w 0x1fe43f4820282bf 0xac56742038082 0x21fc178896d1166 0x80c13c815f0f7a) (w 0x192415382ab018a 0x145c0398a530cbe 0x31637685150266 0x28a43e38ab31029)))) (q (q (q (w 0x267432282890bba 0x104062831d05da 0x1a1c367868b117e 0x4cc28b807314a6) (w 0x218a062c6ed0a2a 0x10fc22e83cd0766 0xfac6288de10956 0xc7c57f87ee82bf)) (q (w 0xbc415382ab10f6 0x1ef4404877d0b5e 0x3dc062815f10ae 0x1a2c4a78689130e) (w 0x1cc52986870d9e 0x1bb428a81330a2e 0x261c07b815e818b 0x294c345894f0d12))) (q (q (w 0x339a101c51700e6 0x104062827996be 0x16b45af87a4818b 0x10406283598f36) (w 0x357c6f687ea818b 0x215c4308b5f136e 0xd7e02086d90a2a 0x357c4db8ded0fed)) (q (w 0x16b42d0887d1146 0x145436c827b06be 0x19142ee851700e6 0x339a1afc0410c8e) (w 0xe262d68b5f1f7e 0xe363dc82f11039 0x1454099835f0712 0x1684408435f8082)))))) (q (q (q (q (q (w 0x191c1af88050b5a 0x1624541435f8082 0xeac08180fd00a2 0x403c7a582d90956) (w 0x1a1c361892320b2 0xfac3dc819f0fa2 0x3b621c4c85710c2 0xb0c77a83e5892a)) (q (w 0x2af418f82a70476 0x67c1c486cf1566 0x145c03980410f72 0x1b1a1c4c5150266) (w 0x41450a824f19ca 0x142c0878cda8967 0x12cc0cf87f703e6 0x3ea465283eb0f86))) (q (q (w 0x192455e8b5f0a7e 0xe242d682ed00e6 0x145409985170082 0xd7e1af82ed018a) (w 0x20142d68b5f1021 0x10413c804106be 0xe26040823486bf 0x12ce3db819f1035)) (q (w 0x2ad425583cf0fd5 0x13f632f870f1e96 0xc7480982ad10d1 0x134c67384fd0daa) (w 0x28347bd8ded1f52 0x9dc24683e30dd6 0x173c2eb86cd05da 0x1b642f98b9b0c8a)))) (q (q (q (w 0x10432485a10b4e 0x1454099851700e6 0x104509835f018a 0xd7e23788e0818b) (w 0x13f6020829b0189 0x383c7f182b110c5 0x21843f58dbb0f36 0x145c03987b9100a)) (q (w 0x140627e80c5024a 0x1b146fe8ae51429 0x1626345865d0d12 0x14022f6c69b0189) (w 0x226a31ec5ed0b5a 0x253c672843f06ba 0x307412783eb0d16 0x1e9445187c310fa))) (q (q (w 0x1cc28a81330c7a 0x145c06281251c62 0x13f429f85ed0a02 0x1ebc385831a8c7b) (w 0x1cc31e87910fde 0x4cc06281250a2e 0xc6e2f684fd0a2a 0x10ec22e8feb1a99)) (q (w 0x2cac1f5868b129e 0x1e443fc87ef0f5e 0x28545008caa8c7b 0x191a31fc73f0d8a) (w 0x3252321c30f0b42 0x403c0cb8a7b0102 0x190c18d46eb8266 0x3faa18dc0c50082))))) (q (q (q (q (w 0x3784628881508ba 0xc6c3c988091026 0x104375868b129e 0x38c428a84fd00e6) (w 0x17b428b80c5024a 0x20442fc8c628637 0xa9c1588393102a 0x66c1f584211fde)) (q (w 0x202440987b10fc6 0x145409988030f26 0x494718807309fa 0x17b42808517018a) (w 0xa421c9c31b03d2 0x1406127863f0d6a 0x10841588e0f1151 0x10428087a71f16))) (q (q (w 0x1cc27e85150266 0x145c06281251c62 0xe4c18d81e90bda 0x21fc4ac8f688a03) (w 0x145428087bd0f3e 0x4942f68e3109fa 0xc6c0f48517018a 0x17b4718863d0726)) (q (w 0x1454062812509fa 0x31628b80730082 0x1454652815f1f51 0x1a244c3851700e6) (w 0x2d7a0afc68b129e 0x3ea20afc15f0082 0x1040af814b16be 0xa040c1415f8a2a)))) (q (q (q (w 0x1dfc0e483130c8a 0x49441081a51a6a 0x4dc38f814b0fde 0xc6e06280410a2a) (w 0x1740c18de70fc9 0x191413d8281065a 0x6440cc86d90626 0x19240af831b202a)) (q (w 0x145c03980410a2a 0x31c0c1415f818a 0x9ec14082a100ba 0x66436c83130c8a) (w 0x10fa18dc79f1172 0x261c4a784ab079a 0xfac18d86890d16 0x1e7c3c887a70296))) (q (q (w 0x104324815f0f36 0x145c0398515018a 0x57c07b835882bf 0x351c28b80730082) (w 0x351a0afc0c50082 0x9e218dc0c50082 0x1ad213cc041034a 0x1e9c0a58dfd0c7e)) (q (w 0x3e4c44043598f3e 0x1ac4632814b07a2 0x28f47d04393849e 0x20ac652814b0b42) (w 0x145413c839310fe 0x69410142798082 0x215c40e871f10c2 0x27a4020835904f2)))))))) (q (q (q (q (q (q (w 0x145c0398ec10636 0xcb20afc51502be 0x80e18881cb1392 0x17e4062804102be) (w 0x57e06280411a7e 0x31e42d68be31021 0x204a13cc15f100a 0x5845a58c510636)) (q (w 0x69413c8d4b102a 0x1e4c03980410ffe 0x57c71785151012 0x31402082030a2e) (w 0x356c03d8a0c82bf 0x57c0e280410312 0x6a43b84203818a 0x6a43bf42798fca))) (q (q (w 0x3b943f7431b9042 0x3a46ef820286b3 0x10428a83131dd2 0x316062815f038a) (w 0xd545da85771bd1 0x1914172815f8bfa 0x168429f86d90612 0x2f4441980c50c92)) (q (w 0x1045098041157a 0x14fc423815e8407 0xc245af864505ca 0x19245e88abd0db2) (w 0x80c2d680c50082 0x31618480c482bf 0x1f0c3fb819f1611 0x2cec61c87ae8407)))) (q (q (q (w 0x57c0628c668727 0x2fbc23c40418082 0x57e46b881c818b 0x10f227ec27b1fd1) (w 0x1a2c4a78501878e 0x4f428587368bdb 0x2054092882d05e2 0x4f40c880f10f8e)) (q (w 0xf1231ec7c7102a 0x218c446888109a2 0x2ad403985170a32 0x205409e863d0ff6) (w 0xcfc2cd463d8f8e 0x404431fc20f0686 0x66429788e88c87 0x208c716880a8dd7))) (q (q (w 0x14e4094470b8f7e 0xfec23e84548eb3 0x13dc620477d850e 0x20475787fe8f6f) (w 0x23d445c828f1147 0x20ba46bc68f0d76 0x1d5c63886211822 0x20b423a88d70e42)) (q (w 0x3d428e8f85194e 0x53246bc7950fca 0xa3c6fe801d009e 0x1aec47a8191015a) (w 0x187c3ab868f0cf6 0x23fc41785df198e 0x3e1423a87cf1032 0x228a482c0f50a3a))))) (q (q (q (q (w 0x1aec47a828f1bfa 0x2412451c0f50d1e 0x1c843ab86210ae2 0x20b423a88d71146) (w 0x228e3ca8ca70fca 0x391246bc3790845 0x44449849058422 0x2bdc16c4959821a)) (q (w 0x28063048cdc9393 0x3eda504c2871531 0x288601780311402 0x13aa51ec8eb1921) (w 0x2da46254a419542 0xc042ae4a598b42 0x1dd46b58fd08abb 0x1de46b54a7b9036))) (q (q (w 0x29ec0d281a90ed6 0x33ba53dcf7b11d2 0x32aa541c3eb0cc6 0x35041aa4a998bbe) (w 0x52c25546258c4a 0x13242678da69593 0x21b480a87a295cb 0x228417e87c095ef)) (q (w 0x171c1f58cba95ff 0x36e44354b2b8b96 0x151c2a08879112a 0x2ce6233843890d7) (w 0xa525a5c6d72021 0x37243d44b6987d6 0x2e1e43988a91102 0x22e25cdc1a50f51)))) (q (q (q (w 0xa9c5dccc01115e 0x1eac6838a5297a3 0x33c0658c2097bb 0x99c3068a551cee) (w 0x140fc806494ab 0x8561228e47042a 0x120c5f1c5171a59 0x312e7e286ed1823)) (q (w 0x3176498819f0e75 0x1c3628a8aa10e19 0x1ee2550c0411d1d 0x1b5c3194c638b5a) (w 0x1efa319c7030df6 0x43c6bd4c679b0e 0x32660208530992b 0x300265dc0410a5d))) (q (q (w 0x72c5e5491d923a 0x337607a88b89797 0x2fcc1aa82c508a1 0x3cec44342c5850e) (w 0x339615b8fd888a3 0xcba69bc3011d15 0x11d43a84d3f8602 0x2cb659687fa8ea3)) (q (w 0x2cb43a88d0f0ed5 0xa9c79384a10c62 0x4940eb830312fe 0x66469b85bd0ae2) (w 0xc04165897e83af 0x32cc44541d783ae 0x25d460e826b0d16 0x1fc43d0888d1356)))))) (q (q (q (q (q (w 0x16b478d426b8f7e 0x1d443d2878f076a 0x7a421043b589a6 0x26ac13580f50462) (w 0x94c1da87f10f42 0x4941658d8f04f6 0x7347aa81990ae2 0x28ec19182a703ae)) (q (w 0x75e31884a10b7a 0x75e0eb830112fd 0x6540c8808503d5 0x13245af8d2884d7) (w 0xed60e48b228647 0x145448684eb0a5d 0x1b9e28a86e68ea3 0x24364e084671151))) (q (q (w 0x3ada0ebc24503ad 0xb446d4975848e 0x31c6484b238066 0x2c8c42587391792) (w 0x3076158828e965b 0x32ce32482cd1ce1 0x83c6718a730c51 0x24a47824d0f8c92)) (q (w 0xf2c4304d5b9f12 0xb64364865f1e0a 0xbe40cc82350412 0x204c45587c5027a) (w 0x218457d8e6a9b1f 0xbe418f86cf0d0e 0x20aa6d3c23b027a 0x363c6d38da9848a)))) (q (q (q (w 0x204c3e288ab0332 0x8ec18f8da89b1f 0x1f1417c81991b4f 0x16143524da99156) (w 0x18ec10d804d00ea 0x158c7d2407582e6 0x74c28a80930c96 0x22ac6e184e11116)) (q (w 0x1cca2c2c02f0f8a 0xee403b859f0cce 0x18ec03a821b009a 0x16b444e858502e6) (w 0x1a044308ca50b5e 0x1b3c6d482310ebe 0x1b1416c82090d0e 0x22ac17c813d0d12))) (q (q (w 0x1f140cc80811e0a 0x2540248092809b 0x21842d682410416 0x1a4c35086a9042e) (w 0xc7c18e82170402 0x8c4017804d1056 0x1b3c16c82091b52 0x3c1434486870d8a)) (q (w 0x1f7409e8d8f0102 0x1f1417c8199112a 0x1d2026c8ab1026 0xc7c36886810ebe) (w 0x1d610482350476 0x218203bc46f0899 0x4c210dc0f51a6a 0x32744154131891a))))) (q (q (q (q (w 0x25ba1dcc23b048a 0x16bc55a88711382 0x197c09287f910c2 0x132226c2d90d92) (w 0xbb43a345858396 0x18c41698585089a 0xb0c81a87f8889b 0x21842d7889d0ccf)) (q (w 0x1b0c367831d054e 0x3274179823b05b2 0x199a226c44d1056 0x1b3c44e831d054e) (w 0x8ec16c86c30b5e 0x1e22333cc9d05e6 0x28ec02681c715f6 0xb64364865f0772))) (q (q (w 0x199c415863105a6 0x178c75b41c790c2 0x71c17682f90f8a 0x222c43086671056) (w 0x3db445441c7889a 0x199e6248ca48773 0xb6436186cf1b4e 0x3b1a349c1c71156)) (q (w 0x34e444e8a170bfa 0x218465285af0b42 0x914415899d1096 0xb4c34982ed0cce) (w 0x1fe20e3c1c71156 0x17f61538e7f1bda 0x181e16386070541 0x204a333c2f305b1)))) (q (q (q (w 0x4fc0a587c5060e 0x52c4098ca50c46 0xf2c0ca4693826e 0x1aa623386a18bda) (w 0x1fe44548747820a 0x227413b82c314d6 0x1b6c28c88710b5e 0x21fc43085151116)) (q (w 0x2f7c6d747dd8d26 0x1ce42de85771a92 0x8445cf858d1c0a 0xcac41547399096) (w 0x197414782a71cfe 0x1fe40828c390d16 0x8c41c481e903e6 0x1f142dd85a30e72))) (q (q (w 0x1f746e68813027a 0x21c42d786db113a 0x14644308ca51116 0x212c349887f0a2a) (w 0xafc6504739826e 0x3dc08287a70ff2 0x14fc29547dd81e2 0x14ae324862305d2)) (q (w 0x1a4c43f851519d5 0x1a4e39c82470f12 0x3b6239cc3070c45 0x356423388a9059a) (w 0x44ec51d08ba 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(17,14564114486),(21,119861331779735),(29,15436529718),(30,9740205157030922625030),(32,16980386015),(35,7342524800849396482188),(38,9298248986524824862834),(43,1108019114164297941),(46,544759510679549847462585991314),(47,14362787926),(50,11812520075),(52,73449401725068868234485894),(55,1058466319492587659),(57,14362820694),(58,23596332454183327689727238255170240529),(59,12618117929805699014681),(70,133605495619799),(78,65288783350142316842197135),(79,67706930240855147390500897),(85,9187514500331140088002),(86,86448526675474819022266387),(89,136904970133709),(92,34456821090471478885957638),(94,916177787583101432530488442964),(96,8117414157133615882380),(97,1581235),(98,8671014673466661724354),(100,963868736749756550),(104,1108001519159402643),(106,8486502173637977514081),(107,121510599082160),(108,1950108670390173710),(121,626464460187979977224034041996),(132,118477903405421912725274630),(144,1112517216568737962),(146,1581239),(148,1108019114163789971),(152,557134680053386916845965181064),(153,119859250954267),(156,15089733908563463725062),(160,136905507037410),(166,1825580289944514897476308764278790),(174,107214867234971),(175,105563317452833),(176,9150422813657874776121),(177,122060556427459),(186,995398333932773533),(187,1135043461780512846),(188,557131657480461866050820087944),(198,36572035410388215885144078),(199,255042247670909129261018431505),(220,74962403921718345767469234),(227,8928737574471355072538),(234,557138609431280603302462718096),(235,8634085138928023609435),(241,203417369329699),(243,1819509227992186914),(245,14351864159359312551942),(246,14351864157160289263626),(247,1324114368224616454),(257,708172431347002435701389844545),(259,123158255566881),(261,1342130966025822218),(265,1035945574924869696),(266,1053968769595424950),(269,86447124840018257652162577),(271,29233222134314316329596799643072931738253458063370),(278,4543804506497560939118584090755216),(281,96768163667983),(294,299616552599018869327990562838),(297,127005405356167),(298,1378164161762451474),(299,1378164162030886930),(306,7158178974346952007831),(308,1094498968963309715),(309,963203791195364248659031146513),(310,136902150979741),(316,864791193677381665),(323,16309280983),(324,1139547611231649980),(329,37783396492986988307603485),(330,3394610782210772647958),(331,981890282352754721),(332,126456722890785),(333,139104530170049),(343,123617129618052973334986786),(348,114852565094406981989965883),(350,981886983817371675),(353,127005942538416),(354,5050929131259361248398274413002946),(369,14630576218),(383,71335294344860006166781981),(394,337597330710339236539262759284722513477661),(397,981890281547448353),(401,9150643526327190954077),(402,123155772473377),(403,599232802782241551683054747805),(420,14794739153262386675778),(428,981886985562406939),(431,15200662100124700508185),(433,12027736546106405347334),(435,8560329705973458714759),(437,117661167575174),(438,9335169520462686912706),(439,126453636219014),(449,309515236545801054768156917789),(451,547231159739103878495264227476),(452,11812552719),(454,864776895597092923),(456,11141259406),(457,86444911419900391755874318),(460,284758249185828961998302830642),(464,119860459298954),(465,128656552321162),(466,128657491845258),(471,1328616868608802850),(473,139104932790350),(474,8302034750497094869137),(476,9150675031732970332217),(477,129207449002171),(482,414381198799011866),(484,12617969311018599497743),(496,1765453939983581200),(498,1121523315909263513),(502,1121530463204991160),(505,11843327642267988451354),(506,2535600816706162261670368614023197),(507,12470512453668838203410),(518,981902380739747986),(519,1089988771796639890),(520,15436824666),(521,710653754027010928281356345376),(523,9187491980682326179997),(528,2066283055127843782678),(529,16617236399593237087901235419493253126),(535,1135043461982863577),(544,139103657795805),(546,73450766923757856256327884),(550,599230985703676837165573341210),(552,8486511163792654278743),(560,122408203798455938494070850),(571,2434136767347830231678982132613144),(572,1013429227600052418),(575,1121520016837673154),(581,1121529913382019285),(582,1013429226861772953),(584,309521584070553912365539541018),(590,74961702850856956573515928),(591,157235464634394),(594,7932973750640077750410),(601,107215269888033),(617,16644915320),(623,123314123386407213708361757),(625,792721505616273543),(627,2211030263823540322784191168659484),(629,1013431426891710658),(630,8302021228151058931857),(634,66196547657538609962229900),(635,16980336845),(638,16980345017),(640,1540279456911450134),(645,571983612040409045366091284506),(646,16980467905),(647,837766843980177466),(648,1094477526070509718),(661,599233105235061869680669368474),(667,194620672491619),(669,1139543762404065481),(670,16242229475),(671,16242262243),(677,12618009843414642122777),(680,98531328466168114862940166),(683,13873000950870357991512),(686,133603616317610),(697,1621353597059530792),(702,7969817686545802666120),(704,74357904082392437474246790),(705,940939006552453628518105317402),(706,76171255873269344943480946),(707,86321931624587),(708,710635919714376543991970873366),(719,1639370194860736556),(728,213862125977678),(740,13651113095329869389874),(742,76473561196225635710099634),(743,135256306770115),(745,1099011914909606109),(746,66498004475290311619412001),(748,1950106471165780018),(749,609139950242909310945263804610),(752,13872496542212319518776),(753,106115489833105),(755,1675405039932162132),(756,1117015865776078881),(758,1292581477406072854),(760,1008906376451637281),(762,981884784526180375),(763,824242854582894678),(766,73148535401279307051966521),(767,15705227350),(771,1121496924475826326),(785,129205234262170),(786,8966176092743431454914),(790,75264709114053753524732088),(793,849264650346164774728439889952),(798,86447346691911527884062752),(799,15772180667),(801,11806974655895244832800),(806,14351864145614343323654),(807,1900737),(808,14499438098204019736582),(809,15503794321),(810,1747451633954258978),(811,14942159955973048975366),(812,15089733908562725388294),(813,1842027226129039394),(814,3449143),(815,3514655),(816,3547451),(817,104878779481598909382877239),(818,3285257),(819,11585118263981107396634),(820,96721223748137526451699744),(822,981904030141407378),(824,3350805),(825,8966122025349922013207),(827,3449113),(828,3514649),(829,3547417),(830,11409694859),(831,68457777383735339923533166142359355421),(832,3416349),(833,65289927079803932852248712),(834,3547421),(835,3383583),(838,9187577549626411516057),(839,3547423),(840,1769969632091111458),(841,133055873171483),(842,14499591248083033849922),(843,215511393419342),(844,16309272759),(845,139103321989273),(848,396364601266274326),(850,4021867631413578522634),(851,3689569515315591921680),(852,4464548962835624099862),(854,3186995),(856,3209985700644520198170),(857,3383607),(859,2066283061724913516558),(861,3547447),(862,297135834935421602510680637464),(864,3350841),(865,3383611),(866,3416379),(869,14020088512500852293692),(870,15705358563),(875,3547457),(876,16980345011),(877,133048558166049),(878,222108463185998),(879,14647165200672710262850),(880,3187015),(881,14942313105852063088706),(882,15052993570294320398402),(883,1121520016971808928),(885,999920076441387041),(886,105563586494497),(887,819718359335002163),(888,1094497317279703190),(889,3187027),(891,1032516350667594072068798775355),(893,3383639),(895,284755528881373903497283764246),(896,3514711),(898,4989928379744481791789851663007776),(899,16712130787),(900,133603280773274),(901,554655172902083275096796045326),(902,68010158000111358739423377),(903,3514715),(906,16577749175),(908,534850550383536969121187135622),(910,3514721),(911,119859250315291),(913,124804368777350),(918,8191345260711358758966),(919,6490985149463174725240367836741664),(920,1819514179955556396),(922,80273610948675),(923,16644882552),(924,129205166907546),(925,702641815480746012),(926,100059182145551),(927,3416435),(928,3449203),(931,4464548962835624288288),(933,1116972981198831736),(935,114859759342597481028878368),(936,1013430325702033561),(937,128652659474566),(940,9076892588182670106771),(941,3210003717241516040217),(943,3416445),(944,436896997308579865),(948,3383667),(958,9076892577186345853078),(987,1139539913039618242),(1001,309521584070576447957741568032),(1006,1089998111067791383),(1014,123314123386405015691821122),(1027,106390084357094681826557981),(1075,1035952721482965170),(1076,128655074910262),(1077,1666464917665529957),(1102,8929264525868018638935),(1105,614089290961820438821230878784),(1111,2629919),(1112,176473763954710),(1113,8681480432176133911903036615426074),(1114,1396163716999209010),(1115,2398346971950310703118),(1116,1288079525166710806),(1117,2398328957551801221134),(1118,130873119857255742324539417),(1119,3449209),(1120,3088705),(1121,8707408202121857138720),(1122,1094503917638443206),(1123,977399330331181209),(1124,3247018815222586720270),(1125,2892063),(1126,194065949966350),(1127,3088695),(1128,16616891588724640494861850376637980693),(1129,3394610782212651966506),(1130,15839617219),(1131,16617236399591422518548664261655207942),(1132,309521584070549424160954171448),(1133,129205166981262),(1134,1004403884255551623),(1135,10551947485560669921312),(1136,15200662100674456322073),(1137,16980476089),(1138,1288079525166710798),(1139,10551974509357860085774),(1140,123158188392481),(1141,8965991420966902775942),(1142,34458075451054093767082002),(1143,11437526296992653131814),(1144,136355079839911),(1145,11806479192865622130736),(1146,1288082823433101326),(1147,2629947),(1148,37782510824073876493189162),(1149,3247018808625516978190),(1150,8154325639884241059904),(1151,16980467944),(1152,123709823869088),(1153,127558852821175),(1154,129207314784395),(1155,10469826588),(1156,139103993348298),(1157,2398346971950310670350),(1158,74962514597613210182623321),(1159,36574286124867380379582496),(1160,309521584070576447957808676896),(1161,981886983751221391),(1162,1121531563521802441),(1163,15503966423),(1164,963850593868234838),(1165,9866182799),(1166,13023964301730452537376),(1167,14362001441),(1168,309521584070549411513952895005),(1169,3383643),(1170,1058470171877130378),(1171,2842939),(1172,2580767),(1173,981864992377716826),(1174,4612208486017445404701),(1175,1134987379708313724),(1176,864771402066083904),(1177,1008886590141939808),(1178,837749804301860922),(1179,1139534415615557826),(1180,127005875372202),(1181,12953297049),(1182,139103322202272),(1183,36574286156372784414244886),(1184,36574286084320138514333728),(1185,29319661151888348744646694),(1186,299616551934913580619228512281),(1187,7932973751190168879238),(1188,869294794177167376),(1189,2810167),(1190,16980467857),(1191,3449175),(1192,2810143),(1193,3247018808625516986390),(1194,3088727),(1195,1292580925569687590),(1196,7932964726946336424000),(1197,819735405792378934),(1198,126456051654710),(1199,127005875388566),(1200,1139532216458084546),(1201,9150593984536427307062),(1202,9150593972441799458873),(1203,129205636964539),(1204,14315123807345938333762),(1205,103366643728523),(1206,1139547611231617208),(1207,16510623959),(1208,103366643826827),(1209,29319845722916825407553568),(1210,133052786163809),(1211,74357867130350348140667015),(1212,129205167063206),(1213,1108007568553828502),(1214,9113745542284175786150),(1215,12953551032),(1216,2580791),(1217,1860034480363323414),(1218,436899196935864349),(1219,3416411),(1220,27808651550416138681237526),(1221,9076892588182670557362),(1222,1135044010932404326),(1223,12765664863547799822362),(1224,1933457),(1225,16980222128),(1226,127558852591799),(1227,127005875323022),(1228,1135009371148263485),(1229,9298023790046486437952),(1230,8929061886975671803965),(1231,9298212941231439749181),(1232,135255433961638),(1233,2398328957551801188366),(1234,15436316700),(1235,15436791894),(1236,80273610948686),(1237,1008926173768187931),(1238,9076798001594171072659),(1239,1035930179346415643),(1240,14564270256),(1241,1135030266030686301),(1242,860209),(1243,287236849089221411937397956634),(1244,3039553),(1245,126456722743360),(1246,37783211994006760236449824),(1247,37783211921949166198521888),(1248,135797337276502),(1249,12550873242),(1250,37783396497499936803749944),(1251,9150449853955188408377),(1252,37783211921946417352228890),(1253,9187573047676253159636),(1254,1094477526070542490),(1255,5030567478077583048824486516490254),(1256,96766688043142),(1257,13872496542762679066649),(1258,120409074057355),(1259,126035128903319903525101618),(1260,55616491349509745386061958),(1261,1058472368820109488),(1262,9150639008432972570679),(1263,135797337145398),(1264,13651153631026661179442),(1265,96718677800160054364004384),(1266,4464580488031405129753),(1267,1053944578527314058),(1268,1116998270905163831),(1269,19647258443765338347929626),(1270,126458467663951),(1271,135797739798606),(1272,3121467),(1273,129207784136843),(1274,129207784038539),(1275,792356587177400500631468638240),(1276,139103993340123),(1277,139103993348266),(1278,9529810983),(1279,129205167063182),(1280,1094503917571063974),(1281,73753145830951484157288512),(1282,1116999922856960055),(1283,13651108582383788974135),(1284,1990871),(1285,11585118278274758623261),(1286,8302025737250526142609),(1287,309519768837001462063827255318),(1288,990912328974688403),(1289,16980476124),(1290,11585073225236054728730),(1291,15839584457),(1292,16711999537),(1293,122060489121946),(1294,136905506963639),(1295,68009604525731553213620369),(1296,8966176071297988091968),(1297,1139544860908855483),(1298,1013431976714739923),(1299,128653061644312),(1300,13872496542762007986201),(1301,7084252354570109820987),(1302,8043600137796039745593),(1303,136355281420488),(1304,136905708339416),(1305,113643639274792352479641625),(1306,6973589919925296857224),(1307,1058472371504464048),(1308,1058448729051447443),(1309,12953452704),(1310,73450914385104508235628678),(1311,9298167937122211668057),(1312,68010268703107545310634129),(1313,1121502422637977753),(1314,1108019114164330709),(1315,1139544861244612796),(1316,9076798001593970139286),(1317,1292581477406097430),(1318,1108007568621101251),(1319,436899197539819542),(1320,1094495120403939478),(1321,1288077324331466777),(1322,8966135553199758074039),(1323,135252212392083),(1324,1139539913509413082),(1325,37781330205426611501801486),(1326,1013431975707672733),(1327,2028466290842674116885172300431366),(1328,1292566082363932698),(1329,11806208973589243494429),(1330,8634076146574324023500),(1331,11806479192865420607517),(1332,8965991421517195616390),(1333,16711999664),(1334,869298094524833945),(1335,1013431974969606304),(1336,1292580927314640918),(1337,16443203754),(1338,1288061931168702486),(1339,14832738480),(1340,7933050323380293140618),(1341,122058676764705),(1342,12765709902292852490266),(1343,29319845736440270149648410),(1344,35063091961364546388115530),(1345,36574249208860685067837495),(1346,1035948325248360595),(1347,136905507037415),(1348,102815746965565),(1349,1396214294534086678),(1350,1917123),(1351,2066283061724913549334),(1352,3247018808627060539418),(1353,873801142584434822),(1354,1139516820946133145),(1355,8966176093294126874824),(1356,916113412467674390415538610231),(1357,37782916774043986778521632),(1358,157239759601686),(1359,309520072655047512639608127520),(1360,1139534413803233425),(1361,4612122915974116999197),(1362,9076798002144061571207),(1363,1121530462130856089),(1364,5030641769895663143941465938821307),(1365,1004403884255740039),(1366,123709958094937),(1367,74357424408491479600349384),(1368,12987485177736650776608),(1369,1441187618846343197),(1370,1288077325875019802),(1371,307044495029306091031447011394),(1372,1292599619347955737),(1373,4503237210804313755287719671758870),(1374,16980426972),(1375,129207783481387),(1376,8523413698177427456135),(1377,16980467761),(1378,9076843046387410714824),(1379,1004423126850265222),(1380,1558295504352788539),(1381,76473745663678469178458306),(1382,601709891971112877298493751490),(1383,136905506832567),(1384,1558296054712582203),(1385,135256239522002),(1386,15772262576),(1387,11585393033590585540658),(1388,73752592536779443454320793),(1389,1139544312226996437),(1390,106115221422237),(1391,1697892797673570336),(1392,36573843362462369485094944),(1393,1139544312227045589),(1394,8670834459104500211776),(1395,123709958037664),(1396,1049458024417689794),(1397,986394433817034909),(1398,15503990999),(1399,73450914551754191149826242),(1400,123709823869144),(1401,4990074469669792943508653083770934),(1402,16309346526),(1403,86446682568573782371868698),(1404,16712040679),(1405,1288072926284955665),(1406,1004403884255756423),(1407,9298194926832661831741),(1408,136905574113496),(1409,3394610782210772647950),(1410,4464634531228745654297),(1411,1292661194280861752),(1412,10551947485560401297437),(1413,16242229362),(1414,1108019114164265138),(1415,138554170474700),(1416,1012721393541574235948188811274),(1417,123617277192009961460531234),(1418,123157516566545),(1419,1711498158918238300),(1420,136905506963643),(1421,8302034738949739716753),(1422,11437814554856864014358),(1423,74357941011906633402073300),(1424,262474119589653374185372729350),(1425,129205166858375),(1426,8707408186728694349856),(1427,532375879267571227156150378632),(1428,1134992873239355453),(1429,916151799441142539984130727986),(1430,8929282580402326814834),(1431,616568497505077240885111349426),(1432,1135044011000389853),(1433,37783396492986989851140125),(1434,36574249208860685067567129),(1435,16711999710),(1436,12618117935304398225478),(1437,1288079523354746894),(1438,106115489857689),(1439,9335115477815706222749),(1440,12618009843415447429145),(1441,873795096142897298),(1442,4464503924086947323918),(1443,1292596872448065618),(1444,1540297598853333017),(1445,130874890816799388060811296),(1446,15503966391),(1447,32947139672586426409041964),(1448,3874275662226704924706),(1449,123709823844567),(1450,64684246315537051739750414),(1451,7626953570371634206016490371997718),(1452,10588976082247068418073),(1453,940909694565930950099722534969),(1454,1558314196654506013),(1455,16980467932),(1456,11806461178467179749408),(1457,103366643630131),(1458,3039579),(1459,8966176092743968481467),(1460,34760011924705548324519958),(1461,684613669787197518),(1462,135252615291046),(1463,4243165518152600313935),(1464,113652309244507546731610184),(1465,1139532215182966941),(1466,1013431976714248337),(1467,58033826443872293618458657),(1468,8486340029207381065789),(1469,4990044759108075033841701747089430),(1470,4021867631413578498082),(1471,1108012517094400198),(1472,127008761372873),(1473,8523382168583801094294),(1474,6973621448971180490896),(1475,846825949201222249091968204888),(1476,1139516819335520401),(1477,111838699131638170830815282),(1478,1094503917571203273),(1479,15839338695),(1480,15570837649),(1481,133606435250386),(1482,1094504467595583690),(1483,136905506881729),(1484,9076843046386672410790),(1485,1116976278525190177),(1486,846853145309220565352855535686),(1487,15906463915),(1488,14315123814493300736017),(1489,129207784661197),(1490,106115221364881),(1491,139103993389257),(1492,309521584070553915114385768480),(1493,309521584070553915114117136413),(1494,299610809352780439751368302624),(1495,16510574807),(1496,1139531665427153084),(1497,1819510327235371014),(1498,1108012517094400166),(1499,9113795087927726661802),(1500,37782289463144991978422294),(1501,8523395679932774531207),(1502,12550750362),(1503,76473634947177533052436681),(1504,139103993274569),(1505,103366643654795),(1506,1855518784363036704),(1507,73148203431966121018425546),(1508,873796744135131270),(1509,1013430876867403933),(1510,73148535482366097423524041),(1511,138554170466505),(1512,55917431253058330896367638),(1513,599233709365912283561411625098),(1514,599233709365916789913845137612),(1515,193138594659002634868287946758),(1516,1094477526137757862),(1517,76473228605323876575412256),(1518,708177872841491408119566884896),(1519,995415927595483293),(1520,3911160127781303812106),(1521,123709555400737),(1522,123155772538913),(1523,1589839395187032124),(1524,135252212498582),(1525,1108012514208301191),(1526,5821668117791996939387748397580320),(1527,15772483789),(1528,105563586043937),(1529,1121515618656944322),(1530,9076843046387410739414),(1531,1121515617918664857),(1532,1121502421899804825),(1533,16711999704),(1534,136905708208329),(1535,9187537021627946164418),(1536,11806479192865622130720),(1537,8966117539901095518355),(1538,11806479192865622065184),(1539,139104597278907),(1540,1121524412534538294),(1541,136905506881719),(1542,1121518917259010231),(1543,102816619405466),(1544,123709487783969),(1545,123709957054553),(1546,999919526887243932),(1547,9187537022178238865602),(1548,1121523315976642774),(1549,75264155229773255257055264),(1550,11437526291493953937430),(1551,1067475172176052429),(1552,1094477526070411414),(1553,1013431976378761369),(1554,11621863147636018077725),(1555,136905506832571),(1556,1121523865061097589),(1557,8191340768109532520602),(1558,13651153631026661310546),(1559,7707625169460216035147098670825538),(1560,972865490711134344),(1561,64383048328715367900954771),(1562,819752445470695478),(1563,96723215973969593341706272),(1564,1288077325875019790),(1565,36272091640008665385730114),(1566,8966176086144348250251),(1567,138554170474699),(1568,1139539912905294018),(1569,15503794352),(1570,1135012669683630113),(1571,3394610777814538043406),(1572,16980467888),(1573,118210386165793),(1574,1094498968963571890),(1575,1670883296013762582),(1576,12618090910408166268950),(1577,15827824379233628250182),(1578,309521584070535900715876286496),(1579,1022419930287661190),(1580,34759975017706602023297038),(1581,16712098014),(1582,7084252366119948566561),(1583,139104932823228),(1584,64987511238522682488291475),(1585,10469859356),(1586,2066283061724913541134),(1587,123155772473372),(1588,139104530301116),(1589,1044956624149086402),(1590,1139547609688121549),(1591,9187586552975899164832),(1592,12987070831177367224352),(1593,16711925943),(1594,34758831188952601950634006),(1595,16913318012),(1596,15436562490),(1597,9187577550726460014753),(1598,116009685147786),(1599,8966176092743498285194),(1600,15704965174),(1601,12550619275),(1602,309512818472836928721450778650),(1603,9076811512392046551190),(1604,4612122915974116933661),(1605,16711999681),(1606,1116992773347090489),(1607,100065222598710),(1608,129205167079578),(1609,1094503917571096746),(1610,135252212392071),(1611,14020088505352482938909),(1612,139103322177696),(1613,15089733922307694616582),(1614,37781330205425513064038426),(1615,1013431425616593053),(1616,127005942538390),(1617,11806208973588706598929),(1618,16242262130),(1619,1116998272919207993),(1620,1139547607875936432),(1621,111829918476942290041921591),(1622,11437499272096421175334),(1623,9076847545038497456278),(1624,1108012517093924999),(1625,9187523506430144954521),(1626,14020088512500852424796),(1627,1878064273109434418),(1628,68010268685079400624136345),(1629,139103322210464),(1630,15704997946),(1631,129207784546474),(1632,1540279456911474743),(1633,8265006132916753858593),(1634,102265051004955),(1635,12987070831177165439005),(1636,292764215570276366),(1637,3209985700644520198158),(1638,842259452384034894),(1639,102264245854266),(1640,873801694353686698),(1641,1107986125593714823),(1642,1108019114164035762),(1643,36574286124867380446691360),(1644,8191340768108727459987),(1645,9076838540038198575238),(1646,10551947470167238508569),(1647,16913350780),(1648,1094503917638443174),(1649,12550873258),(1650,309521584070549423609721593878),(1651,15705047104),(1652,123157785739322),(1654,85771571175457),(1655,1558296054712647739),(1656,871585959134110364018242494496),(1657,1107987225440993430),(1658,1121523315640959170),(1659,8634076146023963771018),(1660,1134986279256711183),(1661,118209782366343),(1662,3394610782212584636438),(1663,127008761372807),(1664,981863890114265167),(1665,1116971880478941263),(1666,1094477526070321287),(1667,1135026965348057115),(1668,9298248963432396005392),(1669,126453501517840),(1670,12618608874393092939858),(1671,1121525515402600635),(1672,123155503054865),(1673,1008889884716498961),(1674,1058470171877269642),(1675,129207784521915),(1676,1098981675520901141),(1677,9150404801458388541468),(1678,873801143523885190),(1679,128649974784017),(1680,1013432525933666450),(1681,1108012517094195335),(1682,11812397191),(1683,1116971878935371863),(1684,9298276025712023183453),(1685,8670969634721742692491),(1686,123709958062113),(1687,1103504517272920247),(1688,65289410557456870878118033),(1689,1013431976446140561),(1690,1288072926284922897),(1691,12953542809),(1692,139104597401788),(1693,139104932954332),(1694,4611951758295341178902),(1695,106115422879904),(1696,1094503917571219657),(1697,8043744303020015943879),(1698,130307765616782),(1699,139104530170013),(1700,8744815164959368052930),(1701,9150422813659485626426),(1702,9150404799260976144438),(1703,1117015863091470423),(1704,1117015867252736089),(1705,963853889651286094),(1706,1108020210857074854),(1707,8634085150470546735193),(1709,4611951758295341178894),(1710,8302034744449780940953),(1711,1917158),(1712,103366643630227),(1713,1062978719844090060),(1714,109411071762566),(1715,16443596987),(1716,123709756276893),(1717,1013431974969450649),(1718,7969822190145430036616),(1719,846777892867563541),(1720,1139531115671339196),(1721,74961998034774437586477204),(1722,1008925627905581208),(1723,1135026959375114318),(1724,1135030261869674529),(1725,135252212367495),(1726,1900689),(1727,138553498665084),(1728,8965959893568273334406),(1729,1134986279256858703),(1730,138548129792097),(1731,85771571437596),(1732,130305752514731),(1733,128655344140454),(1734,10588994107642506338333),(1736,1035907085978312783),(1737,1008926176184057889),(1738,126453501517839),(1739,10551929466763845304337),(1740,12802603403636021887036),(1741,136905708339389),(1742,136904768413846),(1743,114852565094406981922807837),(1744,846824135148410040490903928854),(1745,2398346976348357214230),(1746,8117553796212875288733),(1749,12953518141),(1750,1013430877135913114),(1752,85221816000646),(1754,968375087236792473),(1755,1058473471016042667),(1758,66496823744058005491163275),(1759,37783396492986990186438681),(1760,9150566931049000927325),(1762,9150404784419448447030),(1763,123155504037921),(1765,9150548930945954291766),(1766,1058452577677959344),(1767,1099011914909573335),(1768,1094495120471548039),(1769,1099011913835569335),(1770,11409694862),(1771,123158187851809),(1772,1058448727910523015),(1773,37782289463144991978422286),(1774,136903694672038),(1777,1099011915513651410),(1778,1107986675684991111),(1780,15570657447),(1781,1040454121818611890),(1782,127005942538418),(1783,999919524135018579),(1784,1107988325019869334),(1785,1040434330609311894),(1786,8080547705428643233947),(1787,16309248215),(1788,1013416031379914905),(1789,9076838540038198714502),(1790,11437499272096421175318),(1791,139100771729562),(1792,11843372711803125203004),(1793,136347495047183),(1794,1040455773703241863),(1795,12953321617),(1796,119857236893723),(1797,1288079524898250777),(1798,1053947873035296801),(1799,16980582593),(1800,3039519),(1801,1292596872448065586),(1802,12765583798204147130397),(1803,1053965470992777249),(1804,981890278393331745),(1806,4611951758295139794958),(1807,9335174026810556432462),(1808,123158255501345),(1809,11811512359),(1810,1053965470992556065),(1811,117657945169943),(1812,66498447197151379519078544),(1813,1053944579198607495),(1814,2398342468350481932302),(1815,963872585039691799),(1816,117659959230487),(1818,139101174431904),(1819,1396163716999208998),(1820,284753715308100463677694885914),(1821,8302034753795629908128),(1822,1441187618913443865),(1823,968380582781444234),(1824,4612095891077146583065),(1825,1621353597059670056),(1826,129207314784426),(1827,126456052449450),(1828,1035911484024561697),(1829,16510771395),(1831,122408351372412926619615298),(1832,123315045737123898500644930),(1833,105564995059728),(1834,1324114368224616471),(1835,8560262138231797121159),(1836,129204428611723),(1837,129207784308875),(1838,8523413698179507732623),(1839,11585690287660746784818),(1840,1094498969231999163),(1841,9298212941231439978587),(1842,15532676456459941634086),(1843,8671019180364488261808),(1844,871585959133831136440144814112),(1846,13651613032275862511698),(1847,136905574113464),(1849,9187586568371209437337),(1850,1013430876934217881),(1851,74357904041852894002430098),(1852,1013430877135978650),(1854,1058472920253743280),(1855,73148535401244119391477815),(1856,2213875024314650247182),(1857,1022624913892845366627530965014),(1858,11140472847),(1859,123709756547229),(1860,139103993151675),(1861,12953551001),(1862,136904701304998),(1864,1581216),(1865,15101075609),(1866,1581089),(1867,117657945956491),(1868,414381198799011869),(1869,11437274089915626496022),(1870,188022327369750),(1871,16711753904),(1872,3288653839),(1873,2028471242300489109506482273075206),(1874,981904030141407387),(1875,16711999633),(1876,1121482078853652508),(1877,1135009921911193679),(1878,15772115098),(1880,1288108114348269600),(1881,12987052816778924843040),(1882,1134992877668802653),(1884,12765709912188457246749),(1885,5132066198221377662967195737981080),(1886,309519770017737215563647942678),(1887,15704719384),(1889,1139547609889439897),(1890,3579078226250094272541),(1892,1544782504635138062),(1893,9150404794861318774800),(1894,71331087906225955992436768),(1895,1062978719373934731),(1896,6493974576207536177291),(1897,1004405533522993302),(1898,1121524414950457434),(1899,206716307021912),(1900,136904701575352),(1901,981902378725490711),(1902,135255501365443),(1903,119857237680263),(1904,702640713217204252),(1905,119859250946183),(1907,66498483964537087903039633),(1908,9335043381186522202265),(1909,986394981559394438),(1910,8264983604474263158880),(1911,136905506881689),(1912,113643491624268673533354039),(1913,103916398821404),(1914,1116992768381034553),(1915,111829881506892948957519927),(1916,9298212975316300472413),(1917,8265010643114793304097),(1918,139104932913357),(1919,188567989174286),(1920,203961151963150),(1921,7084391982655930638369),(1922,1288061931168702478),(1923,85771571437601),(1924,133605831205053),(1925,9150593986187843231944),(1926,106115422748825),(1927,1288082823701569558),(1928,15975443353523980730400),(1930,105563317608481),(1931,85772108308513),(1932,106114684551321),(1933,1116976276981882958),(1934,1117012566838542363),(1935,9150422813660022513722),(1936,106394622395774242019573792),(1938,1004409381813690506),(1939,15705309280),(1940,122601586999374),(1941,5821665632541562634455208732065824),(1942,86445058993886516537311264),(1943,238046415077390),(1944,1134992874514653262),(1946,8633945522389490941968),(1947,609133904838885837323243815058),(1948,1116998271174115361),(1950,1139539913039519931),(1952,34759975017706603835293718),(1953,8080547706528893108379),(1954,86447125326476841899974670),(1955,777502515926371432365142917146),(1958,15975173132598267609110),(1959,10552519480646496944150),(1960,1044946726463865003),(1961,1053969318881452208),(1963,15436873824),(1964,11585046203638290464813),(1965,5608458783280471924752),(1966,1035927976699158551),(1967,133055806062625),(1968,9150548933144977547322),(1969,8043618171438351753274),(1970,188030850195478),(1971,1134992876326101017),(1973,8634040080387332194393),(1975,8265105217604838694970),(1976,9150638961153368858711),(1977,9335110970367250391098),(1978,777458384895057663468281143336),(1979,4990044759108075033841701679734806),(1980,1058472368215384091),(1981,105563586428961),(1982,73450324053236762993762393),(1983,107215268880409),(1984,1116971880478416921),(1985,8486484127351483146333),(1987,1414163272303001629),(1988,1414199006430904349),(1990,8634076146022420242579),(1991,136129065544266653944101778672672598777862),(1992,9150593984536695742522),(1993,36574249186331140179812377),(1994,128657893703713),(1995,544759209075239204665674637457),(1996,284752808613717738307371589654),(1997,284755528844466903997535723542),(1999,1445685719103389721),(2000,292766964819116057),(2001,1040449723772100761),(2002,129207784661131),(2003,136905507004632),(2004,15705260122),(2005,36574286205931623916429337),(2006,1035933474257379361),(2007,121510666264731),(2008,7084207325725359611937),(2009,7416311777693990502540),(2010,9335169515515353694236),(2011,15436611648),(2012,15089887039198071160866),(2013,12953518237),(2014,10201391128),(2016,15705293015),(2017,105562780581921),(2018,123158188490785),(2020,4464503914741568323609),(2021,846816881224440323224990384150),(2022,1094477526070108243),(2025,1040455772025577638),(2026,69823805015469484915482758),(2027,64986847178252377344000064),(2028,309521584070549423609117614102),(2029,127008761233591),(2030,8265145765399077544083),(2031,3210102802479558344718),(2032,574471886302310373981977960519),(2033,34759827313132582266470429),(2034,1400667868462891030),(2035,12765664862997775466522),(2038,1292583126337929242),(2040,9187586568370672705720),(2041,16711999683),(2042,16980385997),(2043,7084247865269100265536),(2044,11437499272096353927190),(2045,1108007568620937302),(2046,15839289450),(2047,76473598035676636861104322),(2048,9335142501614574346434),(2049,1121523315976618184),(2050,3357676757270472687630),(2051,9187586568370605482154),(2052,9335151500016058122428),(2053,66499000725603519577538694),(2054,792349332072929274772731658272),(2055,10552519497145680920598),(2056,96722736412686113875361824),(2057,1116998272918601785),(2058,1288077326546059289),(2059,85767141990433),(2060,133605629771965),(2061,8966131050149953347719),(2062,708148856186404542788254531601),(2063,139104060137642),(2064,139103993348283),(2066,3189129079498663883898924197570814065795809286),(2067,1540340479806816278),(2068,74961665804228828026634297),(2070,4543794599350173905209930653237384),(2071,4612203964823819755545),(2072,284752808613717738307371589657),(2073,8302034753247350628509),(2075,1540278906820018231),(2077,1121532112740901034),(2078,292764215704494094),(2079,15237447501882203758617),(2080,7121235930108675588232),(2081,3210102802481504583694),(2082,1035951069798907937),(2083,123158188458017),(2084,5608458770086332391440),(2085,846824134927031085112714854422),(2086,139104463143082),(2088,129758144512187),(2093,15704752156)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577049 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2274675c3c712a5 0x218458586930fba 0x2d7c455489d8db6 0x21fc1e284c9099e) (w 0x1b6c44e88710a32 0x218436dcca50d26 0x83c2268812913b 0xc042c2444d8412)) (q (w 0x17f4415832b0662 0xa44210824b054e 0x7a40f985a30ff2 0x197422682310b76) (w 0x22ac34981910d16 0x21c43ee8ca50082 0x2c2c44e888b0a2e 0x2b546218a1e8b0b))) (q (q (w 0x1f143d387890bfb 0x20ac0cf81a50352 0x222c2c281991476 0x2c2c4258ca5113a) (w 0x37cc73783b88b0b 0x204c5e18d67165a 0xbb417e82f30f8a 0x1f744d1890b054e)) (q (w 0x22ac4308871010e 0x8ec58580410a2e 0x1e24122882b0352 0x222a1dcc585048e) (w 0x329443083b90db6 0x1524301890c8773 0x404460088128b0b 0x1a4e1dc8f5f1096)))) (q (q (q (w 0x1a4a36dc3b90c95 0x7cc06a4693855a 0x13451d47dd83e2 0x106434a8696913b) (w 0x3acc1b883c70762 0x253c38b843d0876 0x2254424868b0d0e 0x1a5e4e083b91ebe)) (q (w 0x21fc55d8b9f0b71 0x27fc2af88130296 0x6540408237046a 0x1fe40828697156a) (w 0x18442c289c11152 0x15fc1dc8f5f0c06 0x2c2c36d8549194a 0x21261e38a908d2f))) (q (q (w 0x18442c289c10ff2 0x1a5c09b83b91ebe 0x1b6c4308b0b0a92 0x13645d0458592ea) (w 0x245a34bc2f312e6 0x376236dc8710772 0xee4298487183ea 0x20ac15686b0912b)) (q (w 0xb9412281370496 0x3d7c4258dcd0c46 0x2ad2486c20f0772 0x2ef41dc8f5f026e) (w 0x20ac34986cf0d0e 0x243418483011156 0x2cdc5a688a90ff2 0x1a4e36d83b9041e))))) (q (q (q (q (w 0x3d12486c1e91c6d 0x1b6c48682390102 0xc7436786b30d0e 0x1fe459b88a9055a) (w 0xee441582ed1ebe 0x3fd46208530921b 0x35a40e4878892eb 0x21fc43087c5010e)) (q (w 0x1b6c7a2814b027a 0xab418e86cf0d0e 0x16144458b371152 0x71c41582ed0ff2) (w 0xee47af890d0412 0xee45a686931026 0x2272486c30d038f 0x71c122890d061e))) (q (q (w 0x1a1c7a241c78d26 0x168c73f831d0d9e 0x7cc04087f90b76 0xee47af8231046a) (w 0x204c45582f90db6 0x134197882b0f8a 0x22760e386931892 0x50c43f8e3b1201)) (q (w 0x22ac026889d089a 0xee47af884b1892 0x1a4c40985851116 0x3ffc69c444d8f8a) (w 0x212c0268ff51882 0x222c0e386930772 0x2254445404d8b0a 0x92c68c47c58b0a)))) (q (q (q (w 0xb4407c828d023e 0x15c45f7848d0f4e 0x1f1422e842f0c42 0x2cdc3fc88a9055a) (w 0x1b3c35986db169a 0xc7c3698677117e 0x20ac4ce8f5f0476 0x25d422681c7048a)) (q (w 0xee42c2888b009a 0x1a92026c6931096 0x12a410e8059075a 0x301436789231536) (w 0xee44258a6e80b3 0xa32217c5851116 0x19dc08f89411ade 0x1b4c07c846f0d66))) (q (q (w 0xb4465388a90d9e 0x2cdc1798c050ff2 0x8ec122882b169a 0x3d7c4ba88ab085e) (w 0x71c34988130db6 0xee40268d6b0f4e 0x71e42585851116 0x2cdc4e7808710c1)) (q (w 0x1b6c21b8f5f169a 0x1e2442583b91ad6 0x71c0e5882b0392 0xb462c2888b009a) (w 0x1fe418e88af0435 0x2cdc4548b4d056e 0x8ec62488ab05e6 0x72c3c4882b05a2)))))) (q (q (q (q (q (w 0x35ac3d381c70392 0x212c3498813009a 0x161444583b91ebe 0x7446ae404d994a) (w 0x1360268b0a838f 0x37b210dc5b31c8d 0x83c12c82d199c6 0x10be0318ff68773)) (q (w 0x2654325844f1d2d 0x18442cc85b3057e 0x37b40f9823112be 0x494498899700ce) (w 0x412c0a58efe889b 0x91c04945859042 0x265c118844d0016 0x2334759444d83e6))) (q (q (w 0x132428a8823208e 0x164441684c5098e 0x37b43088cdb0582 0x7cc252881f01e2) (w 0x24c408580c70196 0x257c226881b0422 0xb0441644c7824a 0x1646092881f08de)) (q (w 0x131c2c8898b0b09 0x37b41dc87ff0c22 0x32c0f984a501e2 0x24c408587951036) (w 0x4944af844d0422 0x175445c45858102 0x1c0c59a868f0992 0x11bc410904b0296)))) (q (q (q (w 0x1646026881f0f2a 0x131c40e80871ca5 0x2db44168de30b22 0x161411b82c104f6) (w 0x32c063810b017e 0x113410884a51262 0x1ffc0f986111036 0x257c07881250772)) (q (w 0x68c0ca40bf9bda 0x10f412383d10eea 0x1d5c3a6868f0df6 0x2074416846f0c42) (w 0x1e5440f85710582 0xd40878cfb0ada 0x3c415380bf1a4a 0x1844092895f1bda))) (q (q (w 0xf1c47d40bf83e6 0x91c3ba80870346 0x24c4692881d024a 0x207c0f9861117d2) (w 0x96c05f444d824a 0x2fa474b844c898f 0x4740f98611098e 0x11bc6ee882c889b)) (q (w 0x207c0f9844d08ba 0x66469a444d824a 0x1ecc3a2817f0d1e 0x14d42ef8e1d0b8e) (w 0x16c3ba882d105e 0x207466d8081085e 0x265c1238e8d1a72 0x9c413980f10422))))) (q (q (q (q (w 0x131c13a8be90022 0x92c3ff81f31036 0x1e5464a804d017e 0x184409283b9089a) (w 0x113613782c2885f 0x2fa217c0bf085e 0x16cc2cb44c784ba 0x33fc12d801100ce)) (q (w 0x2fc092881b1206 0x177c7094585932e 0x68c416882f032a 0x1e547468d390eea) (w 0x3c45e48113011e 0x9c41378be91bca 0x7cc308881b04ea 0x131c02680bf0496))) (q (q (w 0x161429a8081024a 0x3f5c5f44585932e 0x4942c2821104b6 0x113405f81f30c22) (w 0x2fe05f84c7085e 0x37b2217c12519ce 0x40940c8444d84ba 0x16160e5878e898f)) (q (w 0x2bb42c8cfbd0f45 0x14a4277808c8b2f 0x110429445998a2e 0xbcc5ad8c008883) (w 0x14e45d18aee8d27 0x1b6e500804c8d4b 0x25a23c4c4cf1909 0x1e823d3c4cb099a)))) (q (q (q (w 0x1ec02347c5835a 0x1fe6626804c808f 0x1322edc6250bb5 0x17cc2e646258dee) (w 0x1dc2170c9c305c2 0x380c3c545cd8e7a 0xc14170832a8def 0x3ea2170c2450aba)) (q (w 0x310c6b8804d16d2 0x1cf60cc805f1c62 0x1cf2409c1f50021 0x4dc51184c9151a) (w 0xb2419789c304f6 0xcac0928ce3041e 0x1cf618282e1048a 0x270c27e84b10a35))) (q (q (w 0x1cf430a864b0082 0x494122832b1952 0x15a2170c2e1060a 0x11bc44043058c06) (w 0x10f421f83eb0f3e 0x1e8407c8da08e7b 0x212e07a85969057 0x642430caf50099)) (q (w 0x13bc0b1487f8b12 0x1204557488b8082 0xd041a585170c0a 0x52c7808ef6912b) (w 0x1924229489d820a 0x212c713445388ae 0x19065db864088af 0x132425c13d0f8d))))))) (q (q (q (q (q (q (w 0x27cc31148a998b6 0x18ec11186a69157 0x80418488ad09ae 0x1d7c3678669063e) (w 0x220417686890d0e 0x2046fa8dcd0326 0x20b479c8dd5048e 0x25442787df112e)) (q (w 0x19a609b87c7041e 0x19a412183011b99 0x7143e34669909e 0xc7c1ed82fd111a) (w 0x1ea4343812b0d9e 0x22b40d4903d0326 0x9cc0618d39105a 0x9643fd827519c6))) (q (q (w 0x8ec125820f10c6 0x1e2c591884f1b9a 0x3343a58091004e 0x18c09b808105ba) (w 0x6a445b42dd9d5a 0x2a4c334474b905a 0x19a6756884f0122 0x2d0c11d82450e95)) (q (w 0x204334878b1236 0xb941768137109e 0xb76756820f05ba 0x2345ba466989a6) (w 0x66428b84830e1a 0x3f143768f7b1036 0x3dec0cc84ec8e1b 0x291450644ed8dda)))) (q (q (q (w 0x2b142dd8ad51a92 0x182429c8653048e 0x3dec3868ce71f6e 0x1c3640d8fc50dda) (w 0x29ac3f282931059 0x20bc7db8247085e 0x1d44410881b1542 0x1bb47bd881b0332)) (q (w 0x1c3402687b31f8a 0x1d2e80b881c8e1b 0xd5245bc24715a9 0x14e445b8a0d148a) (w 0x16bc3e187c10ca6 0x67c324874b0b5a 0x3dec3768fc50966 0x12341df8990916f))) (q (q (w 0x22dc466cb751a5a 0x3dec7e286ed0966 0x3dec40d88cc916f 0x233645b8fc50dda) (w 0x24366738b671f6d 0x22dc38687ff119a 0x16746c648b79f8a 0x1ffc6b187e511be)) (q (w 0x3edc4868539017e 0x208426b8287103e 0x339c020882f0a2a 0x119c0a0882c919b) (w 0x25d629c8287103e 0x1c8438b868f1d05 0x2d7c4cd498b820a 0x20744c585210992))))) (q (q (q (q (w 0x26544ba8fb6932b 0xa1c411881f0fca 0x207c05f8fb6903f 0x22dc466881f99ce) (w 0x22dc40f48cd8f66 0x2a5c6a482fe903f 0x24347db87ff0a72 0x1454410881b050e)) (q (w 0x207c6738041105e 0x1ecc466834f06a6 0x7cc1c8878685ff 0x2cec1018afb0102) (w 0x2df2101c7c3027e 0x299c18f82210402 0x1d7c36781730c76 0x80c34486870d02))) (q (q (w 0x1f0c4cf8e63027e 0x160a110c5ad0fb6 0x32822c1c9870ebe 0xa9c3f5881f81e2) (w 0x1a245338b090322 0x135c09f85830da2 0x88459487b910be 0x357c66f8fa90bfe)) (q (w 0xbfc14388b7074e 0x3bd2466c0410a2a 0x299c0c882a7103e 0x4fc2c186d10d12) (w 0x2ca43dc885f09ae 0x19fa2c1ccdf1abe 0x1f0c10183450d0e 0x88444987db108a)))) (q (q (q (w 0x122c26985830b5a 0x17fc7258bcf06aa 0x23346af8cdf1f52 0xbfc1438649116e) (w 0x1d3a101c0410a2a 0x88617e86cf0eba 0x19cc03a82d91009 0xf3c02987d117ae)) (q (w 0x20408180fd0672 0x2cec0c88b5d0952 0x88434386c31246 0x269c26b813f05fa) (w 0x14541714075850e 0xbfc45b807510f6 0x3c9203ac9a50a2a 0x1d463b42218422))) (q (q (w 0x16cc6b140758082 0x2b4c670840d06a6 0x19240038d2303ea 0x8d2171c539050e) (w 0x8444fa8d630b66 0x98c58f801106a6 0xa1c324853904ea 0xd4413a8b1e868b)) (q (w 0x192429c8345152e 0x8a473e4583850e 0x2c3473b800b18fe 0x392c17185810b06) (w 0x14e428a82870c92 0x1e5203ac20300ea 0x9b478b45818f8a 0x90c5fc426d8332)))))) (q (q (q (q (q (w 0x19ce38687fe8b07 0x1fac402902f0f71 0x1daa33fc8650f36 0x3f7a386c1a9034a) (w 0x3f34514474f879a 0x22f438187571692 0x3eda40fc04d04ce 0xbcc16b48bd885e)) (q (w 0x52c33348cd8296 0x226c104820f18f2 0xe82333c5ad0b5e 0x345c4558cbf02ae) (w 0x98469c853d15fe 0xbb4172862304ea 0x343c3754623841e 0x8ec12385b3063e))) (q (q (w 0x3d7414846eb862e 0x28e44d3824b0fea 0x447a18a111922 0xbc4fa81e90742) (w 0x1bac6e689ff0462 0x18ec2ef84c90e6e 0x32fc63b859d0c6e 0x14f482690511a2e)) (q (w 0x1ae436a8843009a 0x226c311820f0eca 0x391a375c5af0b5a 0x16bc44d820f139a) (w 0x374c72348ab8b5a 0x22ac5a180cf1ace 0x16bc44d8843041e 0x1e12375c6eb0b5a)))) (q (q (q (w 0x8ec123831f0352 0x16bc44d86230dd6 0x3dd2311c6d50b5a 0x14f2375c201049e) (w 0x199c0688925159e 0x1a2439b86c50582 0x269c57b8c771f92 0x49441385170082)) (q (w 0x16b444d825b1ef2 0x192452b87a310f6 0x2af463b46678b5e 0x3d5c1e284c9099e) (w 0x21ec12d8f790cce 0x7c400885ad1136 0x1a82333c5af1086 0x1e8a455c0f708d2))) (q (q (w 0x269c7ab88ab1e4a 0x443338a850a2a 0x199e2d7884303e2 0x199c06a8c730e6d) (w 0x91c6c8466783e2 0x36424bac5af1eae 0x3544ba82370122 0x16bc7ab8c73113e)) (q (w 0x1e8c42186671e4a 0x16bc4d38f571156 0x84433e8d908ccf 0x16bc33385ad1136) (w 0x35dc66b46679eae 0x260416d489b82ee 0x5dc7988cd6913f 0x1016202804c92eb))))) (q (q (q (q (w 0x132306c60d0099 0x1804026460b8c16 0x97612e804c8c03 0x132130c2610099) (w 0x17bc026426384c6 0x17ce2f9804c8bdf 0x1322ebc5d70099 0x23ac02645398a72)) (q (w 0x14fe2e0853e91d7 0x1322e8c5d10099 0xfec02645eb8bd6 0xffe1ff804c87f7) (w 0x103a201c4030099 0x102c026440f8b82 0x1026204804c8817 0x1852304c6090099))) (q (q (w 0x99c02646158b82 0x14f62e0853c84cf 0x1324c0cad30099 0x144402646998d32) (w 0x2656567804c8a23 0x1324cecae30099 0x122c02649c19726 0x27365c6804c8917)) (q (w 0x132462c8c50099 0x2c3402649f5948a 0x284656d804c9403 0x2f3250fcb950099) (w 0x17045ea4a238b82 0x29162e08bc69473 0x14ea542cc0b0099 0x15c026453b8b82)))) (q (q (q (w 0x2b3e601804c80af 0x132569cb190099 0x35040264adb95e6 0x2bb666a804c95c7) (w 0x132577c5c11a11 0x37440264a97952e 0x2bd66e7804c95e7 0x13257bcbd90099)) (q (w 0x309c0264aff9c96 0x2b2e565804c9617 0x132586cdf70099 0xa240264a5194a2) (w 0x25b64b6804c8513 0x13250eca1d0099 0x324c0264b199cee 0x2cb6784804c963f))) (q (q (w 0x13259acde30099 0x9a40264acd959a 0x25de2e0897684d3 0x132094c1290099) (w 0x29a4026408d811a 0x1a6034804c94d3 0x132384c7090099 0x11140264b3b9f4e)) (q (w 0x5de2e08176888b 0x1325adc5c117a5 0x6e402649cb9396 0x173e2e7804c8373) (w 0x40025b4cb970099 0x39840264b7d8b82 0x2d9e5b3804c971b 0x132554caa90099)))))))) (q (q (q (q (q (q (q (w 0x174c0264b93a032 0x2e566c0804c8ba7 0x1325cbcc210099 0xa6c0264b9f9a0a) (w 0x2ede6a3804c8537 0x3d1a0a0c1410099 0xa1c0264bc78b82 0x2f367be804c850f)) (q (w 0x132504ca090099 0x1d64026455d8aba 0xb16162804c8eb3 0x2e1a435c5c110d5) (w 0x406c0264b878b82 0x28f651e804c97a7 0x1325eacc3d0099 0x2954026477d8efa))) (q (q (w 0x2886510804c94ab 0xc9a295c5c10a55 0x113402643278b82 0x16662cc804c889b) (w 0x132352c6a50099 0x170441545db8bb6 0x2f66634804c9057 0x132320c6410099)) (q (w 0x1bc40264bf99dde 0x2436486804c8de3 0x13245bc8b70099 0x80c02642ff85fe) (w 0xb8e171804c8407 0x1321a2c3450099 0x2a1c026407580ea 0x226e2e0889a809b)))) (q (q (q (w 0x1dd22e0c5c112e9 0x29045ba49759d96 0x192413d8d549483 0x2dd61568baa950f) (w 0x18725d5c5751abd 0x300e40e8ef502ee 0x282a605cc091461 0x1acc6fe4a0b984a)) (q (w 0x2202610ccbd0d9e 0x61a612c87708ce 0x16b480940e581ca 0x318c7314c27862e) (w 0x5940c24c3d89ae 0x74422b40c18182 0x294c1f58ab882cb 0x31362ce86369573))) (q (q (w 0x18da62dcaa10ee1 0x139e2ef86cb09ce 0x1f943b88b890f5d 0x6640de81bb0362) (w 0x14140cd87ae8363 0x6c63c881b10fe2 0x6640dec2c91c69 0x316c3f84c638362)) (q (w 0x6ce3f481b70366 0x6c40d98c630fc9 0x1f941888b3c836f 0x1ebc2828c5b8be2) (w 0x6c60cc81b1036e 0x1fa4550819918b5 0x6cc0de87e4836f 0x6ce0cc81b70f5e))))) (q (q (q (q (w 0x69c0dbccbb0fe1 0x6c40cc81b30f22 0x14cc0208cb88367 0x68c0d587910fe2) (w 0x1dc40d881990fd2 0x6d40db41ab8366 0x6cc3b881ab0f5e 0x2e920d5c1990362)) (q (w 0x6743b881b18592 0x6ce3d7819b0f22 0x1ebc0d9819f0fc9 0x17c449d87e48367) (w 0x6cc3f48b1a836f 0xe1a0dbc1b3036e 0x66456e41bd8592 0x1cb21c3c2c90366))) (q (q (w 0x6641c387e5037e 0x9e20dfc1b70ee2 0x140c0e3472d836e 0x6cc0df872d162a) (w 0x6de0db87710fd2 0x6fe1c385f10fc9 0x71e0d9893b04f1 0x348213cc49517f1)) (q (w 0x91c0e34387819e 0x175c1f5874e8be3 0x1f8c065814b188e 0x5e4040802d12b6) (w 0x3c4137827b00f2 0x34c46b680a7014a 0x14cc2648c9f0086 0x6643f480e90046)))) (q (q (q (w 0x1fbc3f586490366 0x6fc28b805f0a2a 0x29e2f881c7036e 0x5e605381a50f21) (w 0x29c3c881a31291 0x29e0bc87e50366 0x327a0bcc4e314d1 0x14cc3fa81b38ca6)) (q (w 0x7243f480230b5e 0x91c74f41b78fd6 0x71e053872e837f 0x14a22f8c3270a51) (w 0x8c2f8472d8046 0x31622f8c7e90076 0x13c45fd87ef1b96 0x1e442f8805f0e5a))) (q (q (w 0x8c05387e91ad6 0x17c60db85cd0076 0x2fec50b8dc5162d 0x8c3f484c9193e) (w 0x17c402087fd0076 0xd7c60587fa8e5f 0x72c0e287e50f22 0x29c3ae872f0a66)) (q (w 0xec32485490046 0x1cbe2f8851700be 0x239409b8ead0fc5 0x1fbc397868715f6) (w 0x1dc42e685f10a2a 0x1fac2d687f7036e 0x13c404645f1814e 0x145c24085290e5f)))))) (q (q (q (q (q (w 0x16bc59d87f494d3 0x2a862f887eb0046 0x239456ec1b70b99 0x11e258ac7e3014e) (w 0x2f4c0e4845b008e 0x1dc4078808115e6 0x2bec0c8819312b6 0x1014260813702aa)) (q (w 0x29c3f4805f13be 0x17c428a84f1159e 0x6546b58e30808f 0x1454023843715ba) (w 0x29c3f48b150fde 0x27446b640478fd6 0x35ac3a881b705c6 0x16bc2d687f50fee))) (q (q (w 0x1fac2f887e90046 0x120c29942e3838a 0xa9c11d82e288f3 0x1b3c6008c05038e) (w 0x29c3f280470d0e 0x40ca023c7e31542 0x17c428b872f0046 0x1fdc4e087f4838f)) (q (w 0x2d142d685af07c6 0x71c02f893b0f22 0x11c0db87710b9a 0x1fac55087fb0be2) (w 0x1414020872c808f 0x1fd2023c0470ffa 0x1fac43485af16ce 0x17c402380230a62)))) (q (q (q (w 0x8ec6e687f6838f 0x5ec39789cf0b5a 0x11c2f880a70fd2 0x71c0e281cb0fca) (w 0x5ee0db85cd0fd6 0x1a1c3fb86cf2021 0x1fa47188d350b5a 0x1fac0bd8b53014e)) (q (w 0x1dc40238023194e 0x7140e587e5036e 0x17c4454817b838e 0x149c59d862285c7) (w 0x38c469a865f05c6 0x11c05387eb14d2 0x1f940e281b70ee2 0x17c40bd81c70396))) (q (q (w 0x6de181870882f7 0x71e7d484d120b5 0x20ca171c3db12e9 0x2e3c5bf472f8b5a) (w 0x202c7b78ec490d3 0xa1402f87b11012 0x1d5c31084d2939f 0x298c17883f293bf)) (q (w 0x1f0c41488110286 0x2594806414390fa 0x2a8656f861c94d3 0x2b768098863103a) (w 0xa2a550c2ad1541 0x23a256fc28d1caa 0x3ec441f4af39c42 0x357a58ac009001a))))) (q (q (q (q (w 0x14ee1898bd90a76 0x2c9a58bce251bad 0x168458b4b1b801e 0x2dcc27d853b164f) (w 0x2c9c59f453b801e 0x14ee00783130a76 0x31c0dec00f0379 0x371c03e80df02fe)) (q (w 0x142429d83111712 0x410229dc00b0332 0x2c9e12483550086 0x2cfe5418c490371) (w 0x32c3dd82e10f62 0x3c0038bc9021a 0x383c3e382490016 0x1eec07181bc8f77))) (q (q (w 0x2c9c21984f30f7a 0x2c00784c900fe 0x264e12489928f77 0x247c1708b3f139d) (w 0x22340de8bc9021a 0x10a421984f310ee 0x1eec59381a101c6 0x3c00384c917ca)) (q (w 0xc944c9807f0492 0x6ac707800b0332 0x1fe29d8fc5024a 0xc941248f1917c9) (w 0x2cf2071c1991f8a 0x6ae07183110332 0x66407183111df5 0x26ec6eb41ab8356)))) (q (q (q (w 0x23a412381ad1886 0x4b40888932837b 0x244a214c17d00f2 0x30c40bf81111dda) (w 0x10a4079831301d2 0x664823804309f6 0x2c541aa88e9037a 0x38c283850900fe)) (q (w 0x16cc72b40f38356 0x30c46b688e30236 0x38c021807f0afa 0xb449944298332) (w 0x2940be8079025a 0x66407984291986 0x23a40de90470086 0x142403f8b1506aa))) (q (q (w 0x2960d580e30a0e 0x26c2079c2610371 0x2c541aa80a5048e 0x141c03f81ab11d2) (w 0x23a2052c0e30a12 0x25440c940e3848e 0x19643798089173a 0x40c37289691936)) (q (w 0x2e9c3fe417d81fa 0x5f420a84d906aa 0x1fcc75983d70762 0x1fa405387e70f96) (w 0x2e8c586805f0942 0x21a41aa417d8a72 0x2e8c30485a11422 0xf8c4c041ab8a72))))))) (q (q (q (q (q (q (w 0x5f438b86fb0872 0x1a9459d87fb12c6 0x17c3f486090a72 0x1f8c4ae851d161a) (w 0x17ac5e0891482fb 0x6f62d086011596 0x27e43fe88ed1f11 0x1a2411e823f0d8a)) (q (w 0x17343f28afb1c5a 0x1d4452081d10ee2 0x38c43f480a70fe6 0x1454586805f01fa) (w 0x1f8c0bd87af027a 0x2cd20bec17d0fe2 0xd541ff8a0104ea 0x14e44628ba30aee))) (q (q (w 0xd5c1ae87f50c12 0x2c3402f87e902fa 0x37143958b7082fb 0x1fec3f387f31c9e) (w 0x13ce4388c568853 0x141e17382730305 0x14262fc830f1d75 0x218a29dc5df1609)) (q (w 0x3e4c40b457d8b82 0x17063fe87ab115a 0x35f2352c4cf16dd 0x14fa3ddcd85131a) (w 0x119c35248699a1e 0x24560fa88da91db 0x1ad436282d51979 0x3fc59049518522)))) (q (q (q (w 0x1d0421f8ef7020e 0x1b1c1ca83cd0e02 0xfac16d8e390d92 0x119c26940ff849e) (w 0x29ac24c41079e4e 0x12666a98858872b 0x39724c0d0490f01 0x8c411b820f0a7e)) (q (w 0x1c74290882a9327 0x34a4446482b8e02 0x27e631f8dcc939f 0x2ca2508cc3d19bd) (w 0x2ff2582c99f0b5a 0x2c8630190031832 0x20ba2bcc5791461 0x134a515c9991456))) (q (q (w 0x6644804b279916 0x45e08b8d7a966b 0x58a59ec303065d 0x4620aec15d09e2) (w 0x24ca08cc009001e 0x25543104b3f9f62 0x14c447449558876 0x6640c08f7a96a7)) (q (w 0x22e40a58fec96cf 0x2dfe298904696df 0x18e031805b16cd 0x186030806b0301) (w 0x22b2035c1c11b79 0x26643ff4b67947e 0x249c25549999456 0x205a493c14b142a))))) (q (q (q (q (w 0x1f8a515c88316de 0x3f125c4c7ef16de 0x2d9a030c19900c2 0x2e3e30e86210bbe) (w 0x29161a9839b1489 0x30725d3c26f15d9 0x259445a4bc181f2 0x92c18382e697a7)) (q (w 0x235c0914c0b916a 0x60a46bc3b1023e 0x5442058acf1726 0x2ebe3028bae959f) (w 0x307619c833b1859 0xb82616c5ad1061 0x24ec3cb4c3d922e 0x310e0d681a71032))) (q (q (w 0xf6c3bb830d0bc5 0xc1c4fc4c479062 0x1bec28c8f6498b7 0x38f40a586cf1072) (w 0x2142631c0f51f42 0x200463182f31892 0xf6c3bb824718b6 0x20644188c2d108a)) (q (w 0x2a0441c4c63988e 0x191c5ec84c909f6 0xcdc69c85a10bba 0x1dda540c3390676) (w 0x20d25ecc24707b6 0x401482188390a32 0x31a619c8337066a 0x31fe5ef81510305)))) (q (q (q (w 0x20e23c4c14b0f11 0x1cd43c480df18fe 0x8440fa81c10ca6 0xe2411b87770412) (w 0x2f646348081010e 0x310c4188333066e 0x318c3cb8c471032 0x30b44228a8110a2)) (q (w 0x20045ec89f88f13 0x20c461688450f12 0xc1c49388008f13 0xcdc250851b050e) (w 0x20f43c482ed0672 0x2d84535884c924f 0x1c0c3bb86d7048e 0x4148218e9d010e))) (q (q (w 0x249c41c8519106a 0x311c40c878905da 0x20c419c83351886 0x27fc4004789907a) (w 0x1ddc347824714ea 0x3a7404080870e06 0xce419a81052086 0x14644c28838924f)) (q (w 0x1ed40d08927106a 0x20c461688450f12 0x1ce44004789907a 0x1ed425581370296) (w 0x262437e84d7130e 0x20d441c81051d3a 0x10428b851510a2 0xce419b83350f12)))))) (q (q (q (q (q (w 0x29ba39ccc2d108a 0x20d23c4c1c9048e 0x68c4c2d043122e 0x1e5c3c48777010e) (w 0xce419983351ad6 0x6744c247898e72 0x67619c8335010e 0x4dc27583f91cf1)) (q (w 0x249c7d08839106a 0x20643cb82fd1c82 0x74c0e78d4910a2 0x16ec2de8c490332) (w 0x1ddc123865314de 0xccc3c487b5033a 0x1ce461688450672 0x1e2639c8916833b))) (q (q (w 0x1ed40d08927106a 0x67441e8c2d108a 0xab45618320924f 0xce419d8a06930b) (w 0x91c4ff88611002 0x204043873f0eee 0x41474e90430dfa 0x249c6218789106a)) (q (w 0xce419a819d107a 0x20c439c8c2d108a 0xce419b8ac8833b 0xd5421985da866f) (w 0x14e44e68ba315ea 0x1bec1af44338c1e 0x21042d788308bb7 0x2ce20cec19d0e73)))) (q (q (q (w 0x2bb23c4c339066a 0x113629c844d04ba 0x1f9c30685ad108a 0x249e39c8831033a) (w 0x3b62349cab10d25 0x11a44268797058e 0x20d421c878908ba 0x6743f38339066a)) (q (w 0x10e61788f86866b 0x1e261cd8a790981 0x3c41238d350eed 0x20640d68ca10586) (w 0x20f40ce87e7024a 0x1a3c418826f0e72 0xcec12585cb0e8a 0x65219dc9270672))) (q (q (w 0x1b5c34783211d0a 0x8ec04089a28eef 0x1cd41088065132e 0x1c0c19a8cfb022a) (w 0x37b407882a70eee 0x20640d6833b12be 0x1f9c0f9883d024a 0x30b44228739033a)) (q (w 0x6745a687e6822b 0xc1c17243358e72 0x24b410787b504b2 0x21442d685df108a) (w 0x145402088391062 0x49440c8339066a 0x1f9c493884d022a 0x2d9460e4335833a))))) (q (q (q (q (w 0x10441c8851066e 0x192c49381150a2a 0x1ce430883351002 0x6760ce87e7109a) (w 0x2fea19ac45d17f5 0x211419bc575182e 0xccc2d785ad1082 0x456418819d022a)) (q (w 0x67644782e11045 0x2182199c1f50db5 0xd1458c4339850e 0xcee3048aff0a72) (w 0x8a41318a011ccd 0x2bfc19d800b124a 0x14e4304833910c2 0x98e19986db118a))) (q (q (w 0xe84005840d1381 0x32fc58f835506ca 0xcce131833d0a72 0xfec1d0800506d5) (w 0xd441318cbf163e 0x14a2199c5390666 0xccc4e0433b850e 0xb5418f87fe8667)) (q (w 0x1a2434386c50d9e 0x27042218d42868b 0x102400843fb84c6 0xd3c4e08d4306d2) (w 0x98c19e85391ac6 0x1b61998a1f00da 0x14e403683531ac5 0x32c401b8d4480db)))) (q (q (q (w 0x14a4143836b152e 0x27d4036835104c6 0xde304853900ae 0xfec4e0833b1a85) (w 0x98c19e8355077e 0x37a201bc03700da 0x14e43048bb50702 0xde01b833304c6)) (q (w 0x15e292817f0a25 0x1b604481490325 0x1c22131c3071ac1 0x145c1da4333860e) (w 0xe06143851a8677 0xa8c18f82651511 0x1a1c15386cf053e 0x20411d81931176))) (q (q (w 0x10bc10788db0462 0x99630881f31342 0xd521dfcb510c41 0x15dc2b643fb8bf6) (w 0xda45dd8c7d14f2 0xd52204c60f154a 0x7e446d444387f2 0x144e1fe8c3283f3)) (q (w 0xbe474082091c8d 0x9146458125027a 0xc044fc452581ea 0x21c2928c790adb) (w 0x1fd43c287a30f82 0x383c09285af18ee 0x15b2292c2451916 0x28044e5456d848a))))))))) (q (q (q (q (q (q (q (q (w 0x25bc28a8a370496 0x1ee432580f51a7a 0x31dc402879b0fd6 0x914292856d0cfe) (w 0x6640928e0f1916 0x14960e581d103a6 0xd522b6ca610321 0x18ac2bd866d0806)) (q (w 0x17bc13b8d9b1726 0x6943cf46db8c92 0x68c3ba47099042 0x1e62386c70d0f2a) (w 0x16bc72447359efe 0x3c58a47399376 0x1e5e2678a9e8eeb 0x45426684cb156d))) (q (q (w 0xa1e1438b8c8f6b 0x68c44783b50f19 0xed64298f67034e 0x298a3dac3770f69) (w 0x98c68e41af835e 0x29645af426385d2 0x1f9e12380a285d3 0x28c2400c2290b75)) (q (w 0xc1c03448198c92 0x1146228886c80d3 0x22443ec83830f81 0x20c608a88871142) (w 0x3d5c6458a190e15 0x145442c8781010e 0x162429c8b2c906b 0x1fc4534810512fe)))) (q (q (q (w 0x202c09e80730586 0x3d5c34386cf0f7e 0x162628a8f270a32 0x145415382c92019) (w 0x8ec122870a9073 0x1b3c04388390b12 0x202c09e8afb0d0e 0x20d428a88590f7e)) (q (w 0x162628a83250f02 0xbc428548359a06 0x254c3b8842f01e2 0x16bc1e387851522) (w 0x361c1ed8773027a 0x1cc41a84671073 0x162428a83250a32 0x3c147c78eb2906b))) (q (q (w 0xe34459865f0e3a 0x3f43f58125103a 0x192407881050206 0x1f4442d851900e6) (w 0x45466287b9100a 0x170c17682d681fb 0x42ee83f70c8a 0x2af42a4836316e2)) (q (w 0x1a5439586f50dd2 0x132426d86e30692 0x1c5c21d8e691d66 0x1a1c36288bf129e) (w 0x6444a986890d16 0xc941ee83df01fa 0x2014250885b0a2a 0x119c3bd8cc50f72))))) (q (q (q (q (w 0x1cc2c4883510c6 0x207207ec1150a32 0x181c092824b0872 0x3c3c55a80f10fd6) (w 0x179a1c6c68f0cc2 0xe0c2ee8aa70dde 0x35fc3a482f90c72 0x117c28f83b30dc6)) (q (w 0x1f4442d861708ba 0x4543bd83df07ba 0xecc6368bf685f3 0x331c29088650992) (w 0x1d9c41987b905f2 0x1ee4662838d0e42 0xc9428c8073100a 0xbe607e85890a2a))) (q (q (w 0x1cc761845d1071 0x162428a83250a32 0x162475a82f901fa 0x167457c8d0a871b) (w 0x1dcc7618d7f192e 0x148422e8d8707b6 0x14541928767071a 0xe3617c80fd0b12)) (q (w 0x2ad407886070b99 0x4f47878f050496 0x1dcc3b787830706 0x4546c383db1b0a) (w 0xc9428c80730767 0xbe407e85890a2a 0x31b21c6c38d0d1e 0x1de424b8bf712c2)))) (q (q (q (w 0xe341ed851f9d86 0xe3617c80fd0b12 0x1cc1ed851f0765 0x162428a83250a32) (w 0x1c8434782f901fa 0x3c1471740fd871a 0x3cb480e80871a6a 0xc9428c807305f3)) (q (w 0x5b21c6c51501fa 0x26411e823f11a2 0x1a2434082f11946 0x26608a86870d9e) (w 0x2644118c8b1ead 0x1f5c442880b027a 0x344c1ed83d907aa 0x145419280fd071a))) (q (q (w 0x264707881c82db 0x331c1ee83df10ca 0x216c3e88805198a 0x5b442c8d530f36) (w 0x3f428a83250a32 0x319c1c686870e2e 0x4f4675416d8a2a 0x216440587bf071b)) (q (w 0x15421d9c07301ee 0x2f0415889df004a 0x1b8409287eb16be 0x254c4b4881d0cba) (w 0x136c04c868b0d1e 0x331479688630992 0xf7c42d87d1100a 0x3c847348d8707ba)))))) (q (q (q (q (q (w 0x1cc07b83b307b6 0x3f40b68d51064a 0x26608a85190a2a 0xbe20b6c4e107e9) (w 0xc9403987210d1e 0xbe628c851501fa 0x145417c80991a21 0x33ac039409981fa)) (q (w 0x1dcc3b6813d01ee 0x2643bd89810ed6 0x1cc28a832501fa 0x366c62f40998a32) (w 0x3ee217cc6490aea 0x2acc3ad831f0566 0x224441384df05e2 0x132470782f90fb2))) (q (q (w 0xc7c4174325822a 0x29ac5c8823b1332 0x16bc19288a1131a 0x148436783d70132) (w 0x1cc3438717198e 0xbe440b43258a32 0x132419285af101e 0x1a1c38b8521198e)) (q (w 0x16bc75389ae85f3 0x146417c807314a6 0xbe604c8ea90132 0x29ac192c5af0f45) (w 0xbe604c82f9048e 0x320a1d9c1cd0b05 0x357c1eacd1513e6 0x24ec7d643d98a7a)))) (q (q (q (w 0x20c40a583c5208a 0x93c1748c77099e 0x1fd46af83d9101e 0xf6628e887b0a7a) (w 0x2b6c3fc82691231 0x4dc756426991d6 0x2e621facab507bf 0x1cc226dc60f195e)) (q (w 0xeb402982270cae 0x5cc31d80b70036 0x1d7c0c88b5d0952 0x1b4434389230d02) (w 0x2de08a84d70d9e 0x2902113c6090eb1 0x9ac5d044df8a2a 0x232c759451f822a))) (q (q (w 0x3d40d28a0e8aa3 0xa9c6d145838556 0x10041aa4589853e 0x3c5ef84c1148a) (w 0x3c3c49484388bcf 0xf2c764843c8c0f 0x1bbe08286e1878e 0x30e22bcc6490af1)) (q (w 0x32aa398cb61115e 0x19ec10f47498e7e 0x1c0c04186d70d1e 0x20e08a8c5118b2) (w 0x18842908c710f69 0x1a1c45f87170c3e 0x11823acc1910d16 0x4540014461822a))))) (q (q (q (q (w 0x195e08a86568007 0x2c4232cc1150cb1 0x45436f476b822a 0xd2608a83488dbf) (w 0x25a2371c1150dc5 0x454372476d822a 0x1a5608a86948dcb 0x1942326c1150c99)) (q (w 0x45461d4651822a 0x1de608a8c9a8edf 0x2d3a09cc1150271 0x4547274783822a) (w 0x1fe608a8e508f6b 0x7b21c1c1150705 0x4540f541ed822a 0x53608a814c83d7))) (q (q (w 0x2e2407c115185d 0x45421140b9822a 0x87e08a821e8847 0x1fb223bc11508ed) (w 0x4545d047ed822a 0x20d608a8bd69063 0x1a5a135c11504d5 0x4542634697822a)) (q (w 0x1e9e08a87a6898f 0x3fa273c11509cd 0x45446b40ff822a 0x20e61698072822b) (w 0x1df215ec1670579 0x4944a4477d8c16 0x2ae44a80aa907b 0xc9a0d0c1a11d31)))) (q (q (q (w 0x69c45543278a2e 0x21167158d8a9083 0x20aa426ca370d99 0x49410a482b886e) (w 0x20e0d18082842b 0x2ad20d1c61117d5 0x2292308c10514e2 0x1fdc414881113c6)) (q (w 0x1bec1e44851914e 0x22b45ac835f032a 0x1eec447486d81ee 0x1eee63b85490a2a) (w 0x219443a886d0f55 0x21b6092882f035a 0x24bc3c6824700c9 0x3c4085810f1a6a))) (q (q (w 0x1941238d84912b 0x2286085810f125e 0x22ae4af826f1941 0x21b463b81f31142) (w 0x14643dd8b67111e 0x1ddc3ab486d8a2a 0x15c45bd8ef10ab6 0x194c12985bd158e)) (q (w 0x2d9c3248d85048e 0x6b428c8875020a 0x1ff41568515111e 0x22863dd88ad10da) (w 0x231644781b11b09 0x7a43478eb10721 0x15c431089e50eae 0x69c1588d850b7a))))))) (q (q (q (q (q (q (w 0x20bc12288c50f56 0x22b444788751142 0x145428c87bb16ce 0x20ba3ddc86d0ffa) (w 0x35e4436c7ab1276 0x21d644781a7035a 0x4523ddc7bb18ed 0x19343b648a18562)) (q (w 0xa342f08251118b 0xed461187aa9197 0xed643a81990a2e 0x19b243ac51710e9) (w 0x2a144ca82c101a2 0x19b60f98e8c81a3 0xfea468c2ad16ad 0x2fdc166862b0af2))) (q (q (w 0xdc66f45798c06 0x7cc1238d8a91af 0xb46798de491d7 0x2d12016c649005e) (w 0xe443d5878d19f2 0x235c0d183eb021e 0x14540208865115a 0x7dc016851700e6)) (q (w 0x3c943868c9c805f 0x8e411b82090476 0x14092842f0722 0xb40a581f70012) (w 0x20c3c9402f805e 0x3c43b981611a96 0xdc0d18391192a 0x1cc28a8649197a)))) (q (q (q (w 0x20340fb802d0a2e 0xbc09287ff0f9a 0x68c078890a805f 0xc6c3bf823b010e) (w 0x215c1798391046e 0xbc44188091042 0x1454020812503ee 0x327463b402f805a)) (q (w 0x8ec792870d1f6e 0x8e411b83910412 0x494208814b03e2 0x10428a8009000a) (w 0xbc63c802f005a 0xbc16388dc805f 0x5863248d7a8107 0x17544cc8345201d))) (q (q (w 0x148c125827300ba 0xb046ee8c7b15fa 0x1c0928b6d150e 0x145477180410c92) (w 0x82411d8083005e 0x3c401682391a4a 0x3f4a016c1610066 0x7dc01a8b230a7e)) (q (w 0xbc12c82a4805f 0xbe0fb802d0c92 0x14cc0cc88b10641 0x4dc2eb8aa90056) (w 0x2db46078a870582 0x19240048d250476 0x3c401b8267085e 0x7dc57b82a70a22))))) (q (q (q (q (w 0x1d401685170a2a 0xe42015c125005e 0xac6af402f8122 0x236c29e8b9e8067) (w 0xac0f880331a2a 0x160028515005a 0xae4d785af1989 0xb67db8c7913d6)) (q (w 0xce16a805505ad 0x148201ac3f3063d 0x1bec38e843b1bde 0x131a02ac6cf0daa) (w 0x48c056843d0032 0x1ae433c865f0e02 0x532041c0f5116a 0x13c09180ad002a))) (q (q (w 0x542668422815b 0x48c08f852106f2 0x13c35c86790e3a 0x69c632828d151e) (w 0x52408a416181ea 0x64447a8521002a 0x19e432f871d0246 0x29fa00ac0f5034e)) (q (w 0x95c0a484cd0b86 0x19bc356864d0692 0x2bc21280dd0cd6 0x48c08f837d002e) (w 0x232c05c40af834e 0x52400e84cd06ee 0x1c840c888f50a42 0x2bc33a867b0d0e)))) (q (q (q (w 0x1ae44e98621051e 0x3d40b080150eaa 0xf200ac475034e 0x1e6a01ec3790136) (w 0x411a04dc8630562 0x47428e80af840e 0x3bdc1f58c4e8173 0x2bca0b0c5350a72)) (q (w 0x2445bb41a38a3a 0x5841e8889c83ef 0x58629c8535020a 0x2fc40cc8ed11f61) (w 0x138c0d1824703ee 0x16040d18199048e 0x1ffa0d1c51d0172 0x1fc5af4257835a))) (q (q (w 0xa960d6882e80ff 0xb1e2cd85650461 0xf5c31a838f0f05 0x1b0c387875d14fa) (w 0xb1c10482db0d92 0x93c16685e90bbe 0xff4229877d025e 0x10540cc810d08fa)) (q (w 0x385c5f88f1501d6 0x133c28e88e9048e 0x23b420189c085af 0x247c0b090030bd2) (w 0x2fc0a580a705ae 0x312415282f705e6 0x16b47d68e17048e 0x386428e88e90b5e)))))) (q (q (q (q (q (w 0x95c1a9800b0742 0x6641a682ed18fe 0x2fc478a80eb06a2 0x138c03c8fb0817f) (w 0x2fc478a81990146 0x3ae28e88e903ee 0x114c2ac8db7058d 0xb1e23e810d07fa)) (q (w 0xb5e008860915fd 0x24bc54c8a1b1075 0x211c7f98c49109e 0x1cfc16d85ad026e) (w 0x26a412786b50d8a 0xd140828290868b 0x93c10481e90452 0x16cc2c943798022))) (q (q (w 0xcf42b589e7046e 0x32d4427437d867e 0x132427d8bfb125e 0x1cec28a84c5072a) (w 0x4dc0a5813d1076 0x1ad4362875f05b6 0x164c082859d0522 0x7a411483790ea6)) (q (w 0xd2c391820906fa 0x4419f834d0682 0x24d44ad82d7049e 0x2e94049434b886e) (w 0xa9c1588a050f32 0x3a2c40d434d909e 0x3e417682f30f32 0xd141a68dfd138a)))) (q (q (q (w 0x15c4484892f0bbe 0xcfc2c9859d109e 0x19243018d8b0e46 0x8bc11589a10ad6) (w 0xcf439182090696 0x8ae1428011126a 0xd1614888cf0c35 0x25ec52680f108ba)) (q (w 0x18d44f882da8697 0x24cc2ce84cf0296 0x146428b85931256 0x213c49785df0696) (w 0x15c40f48ff31212 0x183c76e856f0ea6 0x824127822b00e6 0x24d419f833d0e46))) (q (q (w 0x3f6c3f4422b8022 0x4419e87230456 0x83c3a9422b85ae 0x286a16bc36f0456) (w 0x30520aec51502ba 0x3b3a0b1c16309f6 0x3c16b433d8422 0x9bc1a5c4a519f6)) (q (w 0x24e40f982c30422 0xf542ad8978869b 0xea41ba847686df 0x2b44677852107d2) (w 0x197c387871d19ba 0x82412782db0d92 0x216c0a58e470fd6 0xdd4555894686eb))))) (q (q (q (q (w 0x31e40a583c51066 0x357c29e8e5b1a2a 0x14641c0843714d6 0x21ea1bac6170a2e) (w 0xdd442b85af14d6 0x234c20843758a32 0xbcc4df88f90b86 0x34547db820918f2)) (q (w 0x31dc72d82cb124a 0xa9c6af853d05d2 0x145c1c0837514d6 0x3d454743758a32) (w 0x31dc2d78f8286f3 0x357c5af837d9aee 0x132428c8a6b071f 0x37c4011437586ea))) (q (q (w 0x1c8436b83210556 0x112424485210f36 0x357a1f9c64908ba 0xfcc5fd862b1ace) (w 0x91440e823b0c92 0x3e7c3cd43f386ea 0xb0416683210fd6 0x91440e83f3054e)) (q (w 0x100e1e283750476 0x14aa1f9c9c307e5 0x3b845d58d5f060e 0xfcc5de8247041e) (w 0xe042018137027e 0xfce1ba85170a32 0x32f4201cbff17f5 0x219220acff30296)))) (q (q (q (w 0x31ac6cd8c1b18be 0x9145fd881d090a 0x15d47f983750c92 0xfcc20a83c5100a) (w 0x207402c8c9c882b 0x52c63b8245078a 0x14f463c857f05d2 0xe041f984151abe)) (q (w 0xdd411d85170a32 0x16bc201887a80b3 0x146441d8fa910ae 0x159c059853e86eb) (w 0x19245fd844717e6 0x3fcc28b85190702 0x13241c783f38aea 0x16628c837500b2))) (q (q (w 0x145c02c83f31ead 0xe2406c874480b3 0x36629a858d0b8e 0x9fc36390291cc9) (w 0x39c104843505b6 0x112c0f48933124a 0x15a472d8cff06aa 0x16dc06c8b810ace)) (q (w 0x223c2ef883f0c92 0x21dc0a58059111a 0x26cc62d880b049e 0x1fc41c084c916be) (w 0x3c9c7ab8519069a 0x6343d040e78a2e 0x9ec0498081013a 0xda421a8e5b046e)))))))) (q (q (q (q (q (q (w 0x113c22585590ac2 0x27628b834d0fe2 0x43443f89e9151d 0x1641fe845301e2) (w 0x145c28c8381049e 0x33fc06c85ba831b 0x36628b85190702 0x44032855b1cb5)) (q (w 0x3bc04e818d01b2 0x20fc073857706aa 0x164446888f0bbe 0x202c12788770296) (w 0x13245af89b318b6 0x14641a687f10702 0x27628b8f271eae 0x1e8406cc2b106f1))) (q (q (w 0x93c56a809d118e 0x26cc62d880b0296 0x20fc1c084c916be 0x1fc443b8059111a) (w 0x3c9c7ab8519069a 0x24ec411409d8a2e 0xa4c24887bf05e6 0x312444740e7849e)) (q (w 0x93c06c87a101ce 0x146443b83810296 0x39e28b834d0fe2 0x223c3df8b751045) (w 0x27e46248c5b0602 0x1fc404e80e71016 0x1644468381069a 0x145c28c8f271eae)))) (q (q (q (w 0x22ec1328964813b 0x208c1078bbd026e 0x25947d187a081cf 0x52c45d82a7056e) (w 0x1e0404380e71016 0x8ec12282471046 0x216443b8f57013a 0x145c28c8f27111a)) (q (w 0x104c0c8409d80b2 0x16428c80f10226 0x3c4439040e7813a 0x44c0738cf11a0e) (w 0x2db45438d391156 0x1464324842f03e6 0x39e169809d00b2 0xb4c0a58d010e3d))) (q (q (w 0x23bc4fe82da81df 0x20437b85cd049e 0x1a1c35986c30326 0xda615687fc831b) (w 0x1b3c19082e31de9 0x2b941e242e3831a 0x3bc171881d1042 0x30141798e0081df)) (q (w 0x3edc174837d18ee 0x3bc073853d0e6e 0x16428b85190702 0x3f5445540e7813a) (w 0x309c4fb40ef83e6 0x3bc0c686cf0642 0x357c6738cff0296 0x91c073853f1f52))))) (q (q (q (q (w 0x145c28c8381048a 0x2f12073c23b00b2 0x63640e9013031a 0x239a06cc24f01b1) (w 0x16846af42e396b2 0x20411b85bb03e6 0x3c6c15b889b05c6 0x49440e88630f36)) (q (w 0x7cc1108d5e85c7 0x357a110c237046a 0xbcc4328c491156 0x204473865f1166) (w 0x207417181130442 0xe0432488331e52 0x145c02c809d01ce 0x44e09284370a32))) (q (q (w 0x31da110cf531abd 0xf1426484cf16be 0x8842d7834d10f6 0xb4c073809d0226) (w 0xdf41e241138a32 0x16bc29e887b05d2 0x16bc1a6887a8443 0x44c0a5871f1f52)) (q (w 0x44e28c80e705a6 0x1e7c15883cb18c9 0x1db2171c7ef1102 0x7b4239847109ba) (w 0xbcc5078c55137e 0xab46248d070bbe 0x93c171893b1042 0x21e43ea88810fde)))) (q (q (q (w 0x382438f81471f52 0x2d821bac2d30296 0x220a1bcca1511ee 0xe261bc82f31892) (w 0xc3c3de83831105 0xe244108e8b1276 0x22043f7824f05c6 0xb8e7d488790faa)) (q (w 0xc3e5af886d0f91 0x339c3e1893b0f49 0x2ec2187c4c9061e 0x337c42383899702) (w 0x145c28c83810a7e 0x7b43d3438f8b5a 0x226432f806d07ae 0xb6a1f9c4cf0fc2))) (q (q (w 0x1ae436488ef1c46 0xff462483f287fb 0xde454782ed071e 0x93c06c830f055a) (w 0x13242d783d90b5a 0xb8c1e284d1099e 0x164073811306ea 0x27428c85170702)) (q (w 0x1ff45af87f6861f 0xc3c19184d2871f 0xf1426484cf071e 0x44c1ba85ad05c6) (w 0xe0402c809d01ce 0x32b2171c5190a2e 0x8d40f48209113e 0x197c0c98081046e)))))) (q (q (q (q (w 0x218c809881d07fa 0x2312187c7eb049e 0x14c1c7c3e908e6 0x38541fec5210752) (w 0x1c3c38e819315a2 0xa2a201c4d10cbe 0xcac11882a703d2 0x285416d82ed0412)) (q (w 0xa2e12786b90d92 0xa2c201893b0f71 0xc3c43f810101f6 0x218c3f580d90f36) (w 0xb8c794885b0fa2 0x10dc073811306ea 0x16428b85190702 0x333417340e7813a))) (q (q (w 0x129a089cef30f72 0x44c26884a907fa 0x83467f89a904be 0x27fc11a853f1abe) (w 0x644040810101f6 0x197c387871d0326 0x27428b85190702 0x218c3e8885b1e52)) (q (w 0x10dc073880500b2 0xcae69b81d885c7 0x117406b86451135 0x4b45c2901304f6) (w 0x27441958d3f13b2 0x114a195c8631066 0xb9c2de80cf11e2 0x5cc29082ed08ba)))) (q (w 0x1c4449186850e2e 0x20d402580530952 0x1e6c070832b012a 0x64c0c88e0b01e2) (w 0x1f4402c85170702 0x3ca42688167050a 0x146412f80a9013a 0x12e21b80e7100a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(2,123710024900743),(10,20106601917395090568547027024315908121),(17,14564114486),(21,126456320720923),(22,569510453373507818604376440864),(23,11141259399),(25,1414163272303001611),(26,284745856294081232413839851546),(27,1058472921126355058),(29,15436529718),(30,145138823274502),(32,16980386015),(35,1013412182954844214),(37,26126828593051607782811893028368764896465528242182),(38,136904970133618),(42,6511203194343999572902320936321046),(43,343042014917211998935973173808766475468940),(44,136904164696096),(46,544759510679549847462585991314),(47,14362787926),(48,67707963380147953391984673),(49,66498004295140828362399777),(50,11812520075),(52,7158178974345475440754),(53,66496713050082214595928203),(54,1288079526508888075),(55,1058466319492587659),(57,14362820694),(58,1013432524591038578),(59,12618117929805699014681),(63,1139539913374588961),(65,122516275364204734410660073199990510682137),(70,121510666362994),(76,1004423125910388880),(77,1116976275706552375),(78,122609975689248),(79,67706930240855147390500897),(82,139103255109665),(83,12214255649),(85,1121522766153703624),(86,26127463994133958726140578880025561940489595437071),(87,15033630753),(89,136904970133709),(91,53337808894540999463727531619107684367),(92,6509830169),(94,916177787583101432530488442964),(95,527420492037764377204205527073),(96,544759510679549847462585925770),(97,1581235),(98,8671014673466661724354),(100,963868736749756550),(104,9187586554076820070514),(106,8486502173637977514081),(107,121510599082160),(108,36574249060222102464053273),(113,123158188662817),(114,8117414155484147114124),(115,122609975386144),(117,864787895277068321),(119,1040455773703299206),(121,74962403881174953736233074),(126,8228234247457905778832),(127,156547503123606954285140045239261426106394),(131,1117021365481447511),(132,118477903405421912725274630),(137,842270995846381596),(138,3122240456195116056904715727660354541403062278),(139,135254360121479),(140,117660831645847),(144,1112517216568737962),(146,1581239),(148,1108009763550158962),(152,557134680053386916845965181064),(153,119859250954267),(156,1841990941238583302),(160,136904970092658),(161,38884340917427581238689006064270499872),(166,222846737750257574251306500102),(174,123709756563642),(175,105563317452833),(176,581901642305443158901712707639),(177,1139532766213857466),(178,1013416029835419671),(182,309521584070576445756839034909),(186,995398333932773533),(187,1135043453391888462),(188,3935252985086971406789250810781810),(189,123707273224246),(190,581898014015761143379503005719),(198,41209962542629993053226413617454514202),(199,255042247670909129261018431505),(206,8265105218154795892800),(208,436899747497369629),(209,105562914955297),(213,9335110974217756622962),(215,11806208973589243469849),(216,12953264273),(217,8523409193479026483345),(219,869297542957056114),(220,74962403881174953736159346),(222,9335174026811563065458),(223,16711753873),(227,1053962170041901149),(234,557138609431280603302462718096),(235,8634085138928023609435),(241,203417369329699),(243,1819509227992186914),(245,1751932692922064902),(246,1751930493898776586),(247,1324114368224616454),(251,7084207329574254288929),(252,8671005645374336647302),(257,8634089659020661194866),(259,123158255566881),(261,1342130966025822218),(265,1035945574924869696),(266,128658297069754),(269,1067481220227973290),(271,3568508561317665567577431767834423961730596874),(272,581901339742054953806261911578),(275,1058472916428152946),(277,8523233525602546958470),(278,4543804506497560939118584090755216),(281,96768163667983),(294,299616552599018869327990562838),(297,127005405356167),(298,1378164161762451474),(299,864793389546553377),(302,12282388594),(304,12550824050),(305,7158183480144126230662),(306,8671010148974030225434),(307,102816619585650),(308,40878345237232965378259603094080503862),(309,117578587760863920963895313),(310,1121502420288675873),(316,136904298406002),(323,124259780747378),(324,1139547609687883890),(325,129362183934674533876162586),(329,37783396492986988307603485),(330,3394610782210772647958),(331,981890282352754721),(332,126456722890785),(333,139102986444914),(338,1135012667535925281),(343,123617129618052973334986786),(348,114852565094406981989965883),(350,119859249913883),(353,127005942538416),(354,5050929127631993471222731243012210),(355,4766938253770765717774291336110227),(360,1040434330542162090),(363,94018043199622),(366,1117021912754675832),(368,139102583791803),(369,1062219959254192419554107588634),(372,139103993348314),(380,41376744888421078880312927123663347744),(383,1004408280489803840),(386,1121523866068074662),(391,5030513005693318415500894854709274),(394,337597330710339236539262759284722513477661),(397,981890281547448353),(401,9150643526327190954077),(402,126454038388760),(403,69823768112991732306780275),(409,102814874550386),(410,16711999577),(411,1121525515335508162),(412,15503908978),(413,1013428126678753425),(414,129758144454795),(418,299616552193149965110375399446),(420,1805998431794724936),(421,7932924208294927843466),(422,1058472920454979760),(428,981886985562406939),(431,15200662100124700508185),(433,12027736546106405347334),(435,8560329705973458714759),(436,9297978736459637071929),(437,117661167575174),(438,9335169520462686912706),(439,8671019180364890857648),(444,299616248522722925113529073690),(446,1135033564565086301),(448,123160269373554),(449,37782621648653506423570461),(451,1013432525933666459),(452,76473081504321825607794876),(454,26599578120807475608526870),(455,1349351631017203898131095543070799652517396486),(456,11141259406),(457,86444911419900391755874318),(458,69823731201488637830693040),(460,284758249185828961998302830642),(464,119860459298954),(465,128656552321162),(466,128657491845258),(471,1328616868608802850),(473,136902150922385),(474,138552894521377),(476,129208119943351),(477,129207449002171),(479,7626485623293390492850671692644386),(482,414381198799011866),(484,12617969311018599497743),(490,129207784652987),(492,69521278227975675856035919),(495,15772114971),(496,1765453939983581200),(498,1121523315909263513),(502,1121530463204991160),(505,8701777671066249073455387914797079),(506,10552596058884471709728),(507,12470512453668838203410),(509,1121531011081502914),(511,120410819158130),(514,120410953375858),(516,571995401502796124848812802183),(517,120410684416114),(518,981902380739747986),(519,963886882650996851),(520,15436824666),(523,9187491980682326179997),(528,2066283055127843782678),(532,511825889608668849075781676435295168954422),(535,15503646784),(537,8671010166568365080690),(540,1414166021082071069),(544,1139537164663242968),(545,8080642294216836841666),(546,69823546729544850863652978),(550,1108014716453052530),(552,8486511197880870289497),(555,123705259122711),(560,14942407690241203429452),(572,1013430876867133593),(575,1121520016837673154),(581,1121523315909501042),(582,1013429226861772953),(584,309521584070553912365539541018),(588,1008923974476439630),(590,74961702850856956573515928),(591,157235464634394),(601,107215269888033),(617,16644915320),(621,8523395679382079324310),(623,1013430325701976209),(625,792721505616273543),(627,517249969361716922252418954640481151582236),(629,1013431426891710658),(630,8302021228153206439969),(633,71032915320541448114495633),(634,66196547657538609962229900),(635,16980336845),(638,16980345017),(640,1540279456911450134),(643,8117414171977224265882),(644,626472924587480438007410393240),(645,571983612040409045366091284506),(646,16980467905),(647,837766843980177466),(649,64987621918987124745617555),(655,5801016763971785261694106244136977),(658,9187586563423407186081),(667,194620672491619),(668,129208120270962),(669,37783396492984790827851801),(670,15436898419),(671,15705333875),(677,12618009843414642122777),(680,10588976087196683132960),(683,13873000950870357991512),(686,106115422830706),(694,2213875024315052933142),(697,1621353597059530792),(700,9187519002830517584025),(702,5111781285532056648456095901614112),(704,1008911879848075288),(705,4612203968122623287321),(706,8301904116418267545624),(707,86321931624587),(708,4989925902356012958122070016999446),(712,15436283928),(715,123709487775768),(716,1139534415280136306),(719,1639370194860736556),(728,213862125977678),(736,5111781294601472406989464989786182),(740,13651113095329869389874),(742,100065222246415),(743,135256306376818),(744,135804921208946),(745,1099002568859426930),(747,1108019662846050418),(748,1950106471165780018),(749,12655011417952782385177),(752,13872496542212319518776),(753,106115489833105),(755,4766915968432169989640401739473011),(756,1117015865776078881),(757,139104933027954),(758,1292581477406072854),(759,16712114290),(760,1013409982253522998),(761,16980549746),(762,981884784526180375),(763,824242854582894678),(766,581901642232120102301996359825),(767,15705227350),(768,16712130674),(771,3578961116714380795926),(772,16577781874),(773,16577650802),(774,16577388658),(776,3210102802481504583706),(778,9150697576126098096243),(785,1927667096901771329),(786,1032516346314112931077443518523),(790,75264709114053753524732088),(793,849264650346164774728439889952),(798,86447346691911527884062752),(799,15772180667),(800,76473671845176427259707506),(801,11806974655895244832800),(806,1751918947952836614),(807,1900737),(808,1769933346462318598),(809,15503794321),(810,1747451633954258978),(811,1823976541990764550),(812,1841990940500246534),(813,1842027226129039394),(814,3449143),(815,3514655),(816,3547451),(817,104878779481598909382877239),(818,3285257),(819,8486511197882950475808),(820,136351992373368),(822,16711999671),(824,3350805),(825,864793393506025505),(827,3449113),(828,3514649),(829,3547417),(830,11409694859),(831,76169189644257962249576526),(832,3416349),(833,65289927079803932852248712),(835,3383583),(838,9187577549626411516057),(839,3547423),(840,1769969632091111458),(841,4237620758467613838740568924691081802153418784),(842,1769969634775760968),(843,64470093344386203849759068954793607185),(844,14899667058),(845,139103321989273),(848,396364601266274326),(850,37783175050993312446734415),(851,3689569515315591921680),(852,4464548962835624099862),(856,3209985700644520198170),(857,3383607),(859,2066283061724913516558),(861,3547447),(862,297135834935421602510680637464),(864,3350841),(865,3383611),(866,3416379),(869,14020088512500852293692),(870,15705358563),(875,3547457),(876,16980345011),(877,616561545222307191097082224754),(878,222108463185998),(879,1787984033285242952),(880,3247018813574862864406),(881,1824012830304206920),(882,1837523629186318408),(883,1121520016971808928),(885,6368961373795883989433495803322417),(886,105563586494497),(887,396364601266462752),(888,1004403332486447218),(889,3187027),(891,136349106503695),(893,3383639),(895,284755528881373903497283764246),(896,3514711),(898,4989928379744481791789851663007776),(899,16712130787),(900,981890282084319265),(901,554655172902083275096796045326),(902,105563317993505),(903,3514715),(906,16577749175),(908,534850550383536969121187135622),(910,3514721),(911,119859250315291),(913,124804368777350),(918,1013431976714485814),(919,1597547),(920,36573216069578322816008206),(922,107215269855265),(923,16644882552),(924,1035933477612675105),(926,846825948315481241548315213846),(927,3416435),(928,3449203),(931,4464548962835624288288),(932,126034796857414182844719159),(933,105563585888289),(935,26297162198471876909645838),(936,1013430325702033561),(940,20106885878558996534003890481518559254),(941,3210003717241516040217),(943,3416445),(944,436896997308579865),(948,3383667),(949,123623216985037856403734538),(950,1747451636638908488),(951,4427745561524495286344),(954,123158390112289),(955,15975628001108501463062),(956,1842004685469474822),(961,4021867635813772754988),(964,4766915968734585979564082393727114),(971,37783211994024354503131168),(979,14315123814493904920648),(986,14942425704640249831496),(987,1139539913039618242),(989,138553432170620),(994,1008889883777048600),(1001,309521584070576447957741568032),(1006,999899733798363233),(1011,87970662170764),(1014,15052993577442018517068),(1020,15053106169082507141192),(1024,15839092903),(1027,106390084357094681826557981),(1031,940872213068874027727917318216),(1033,1040438177758855306),(1036,136904768741592),(1039,463044887513605116125365338137),(1045,71284395073505132211378290059744043040),(1048,1747451637511389201),(1050,23575307942155871548686342),(1052,14362001467),(1054,106113408614416),(1056,53332153065497),(1058,128655344140423),(1060,3247018813574862864410),(1061,1116978477548396571),(1062,126459072397488),(1064,6490995069910369124448569723273248),(1072,15503966322),(1075,1035952721482965170),(1076,9187523508630443221107),(1077,1666451723256750181),(1080,1058472918575620231),(1082,1135029716073283617),(1087,477898052143236709364678213654),(1093,139103322202307),(1098,5801393123738658828442983778082848),(1104,25577627984503713000079161318581366893230698872838),(1105,614089290961820438821230878784),(1108,16711925874),(1109,15503646870),(1111,2629919),(1114,1396163716999209010),(1115,105563586183201),(1116,1288079525166710806),(1117,2398328957551801221134),(1118,12886401088),(1119,3449209),(1120,3088705),(1121,8707408202121857138720),(1123,977399330331181209),(1124,3247018815222586720270),(1126,11585118278275161350194),(1128,7626953570371634206016490975977494),(1130,15839617219),(1132,309521584070549424160954171448),(1133,129205166981262),(1134,1004403884255551623),(1135,10551947485560669921312),(1136,15200662100674456322073),(1137,16980476089),(1138,1288079525166710798),(1140,123158188392481),(1141,1053969318881452177),(1143,11437526296992653131814),(1144,136355079839911),(1145,11806479192865622130736),(1148,37782510824073876493189162),(1149,3247018808625516978190),(1150,8154325639884241059904),(1151,16980467944),(1152,123709823869088),(1153,127558852821175),(1154,129207314784395),(1155,10469826588),(1156,139103993348298),(1157,2398346971950310670350),(1158,8302039241451868405824),(1159,36574286124867380379582496),(1160,309521584070576447957808676896),(1161,981886983751221391),(1162,1058472918575595655),(1163,15503966423),(1165,9866182799),(1166,13023964301730452537376),(1167,14362001441),(1168,309521584070549411513952895005),(1172,2580767),(1174,4612208486017445404701),(1176,864771402066083904),(1177,1008886590141939808),(1178,837749804301860922),(1179,1139534415615557826),(1180,127005875372202),(1181,12953297049),(1182,139103322202272),(1183,36574286156372784414244886),(1184,36574286084320138514333728),(1185,29319661151888348744646694),(1186,299616551934913580619228512281),(1189,2810167),(1190,16980467857),(1191,3449175),(1192,579412155650027063224675123222),(1193,3247018808625516986390),(1194,36573843362474465589395478),(1195,1292580925569687590),(1196,7932964726946336424000),(1197,819735405792378934),(1198,126456051654710),(1199,127005875388566),(1200,1139532216458084546),(1201,9150593984536427307062),(1202,9150593972441799458873),(1203,129205636964539),(1205,103366643728523),(1206,1139547609419415666),(1208,103366643826827),(1209,29319845722916825407553568),(1210,9150449851753615007760),(1211,74357129242571347149774963),(1212,129205167063206),(1214,9113745542284175786150),(1215,12953551032),(1217,1860034480363323414),(1218,96723400680084068257685536),(1219,3416411),(1221,13023797680640209903648),(1222,1135044010932404326),(1223,12765664863547799822362),(1224,1933457),(1225,69823694294474845706305651),(1226,136903292018802),(1227,127005875323022),(1228,1135012671697158205),(1229,9298023790046486437952),(1230,1139540463198052466),(1231,9298212941231439749181),(1232,135255433961638),(1233,2398328957551801188366),(1234,15436316700),(1235,15436791894),(1237,1008926173768187931),(1238,9076798001594171072659),(1240,14564270256),(1241,1135030266030686301),(1242,860209),(1243,287236849089221411937397956634),(1244,3039553),(1246,37783211994006760236449824),(1247,37783211921949166198521888),(1248,129208120131698),(1249,12550873242),(1250,37783396497499936803749944),(1251,9150449853955188408377),(1252,37783211921946417352228890),(1255,9298276029017134923869),(1258,120409074057355),(1259,126035128903319903525101618),(1260,55616491349509745386061958),(1261,1058472368820109488),(1262,9150639008432972570679),(1263,15939103901042480971832),(1264,13651153631026661179442),(1265,96718677800160054364004384),(1266,4464580488031405129753),(1270,126458467663951),(1271,135797739798606),(1273,129207784136843),(1275,792356587177400500631468638240),(1276,129205234262192),(1277,139103993348266),(1279,129205167063182),(1281,73753145830951484157288512),(1284,1761394),(1285,37782326473739374294351901),(1286,8302025737250526142609),(1287,309519768837001462063827255318),(1288,1135035759427559515),(1289,16980476124),(1290,11585073225236054728730),(1291,15839584457),(1293,122060489121946),(1294,136904365760626),(1296,8670834484396086411328),(1297,69823657419017042332819571),(1298,1013431976714739923),(1299,128653061644312),(1300,13872496542762007986201),(1301,623987673119747942697870295062),(1302,8043600137796039745593),(1303,136355281420488),(1304,136905708339416),(1305,113643639274792352479641625),(1306,6973589919925296857224),(1308,579423041886100378984556101747),(1309,12953452704),(1310,71031550081317865295757426),(1311,9298167937122211668057),(1313,1121502422637977753),(1315,1139544861244612796),(1316,9076798001593970139286),(1317,1292581477406097430),(1319,436899197539819542),(1320,986406526230118514),(1321,1288077324331466777),(1322,8338910223695779127410),(1323,135252212392083),(1325,37781330205426611501801486),(1326,1013431975707672733),(1327,2028466290842674116885172300431366),(1330,8634076146574324023500),(1331,11806479192865420607517),(1334,869298094524833945),(1335,1013431974969606304),(1337,16443203754),(1339,14832738480),(1341,122058676764705),(1345,36574249208860685067837495),(1346,136903694671986),(1347,134705141178534),(1349,1396214294534086678),(1350,1917123),(1351,2066283061724913549334),(1352,3247018808627060539418),(1353,873801142584434822),(1354,1139516820946133145),(1356,916113412467674390415538610231),(1357,37782916774043986778521632),(1358,157239759601686),(1360,36574286156377732552253472),(1361,4612122915974116999197),(1365,1004403884255740039),(1366,123709958094937),(1367,74357424408491479600349384),(1369,1441187618846343197),(1370,1288077325875019802),(1372,36574249204354882725953561),(1373,4503237210804313755287719671758870),(1375,129207783481387),(1376,8523413698177427456135),(1378,9076843046387410714824),(1379,1004423126850265222),(1381,76473745632143924662911090),(1382,581901340000777810078749704306),(1383,66499000473371151367823474),(1385,136904365793394),(1386,15772262576),(1387,11585393033590585540658),(1388,73752592536779443454320793),(1390,614076294640027436117242904608),(1391,93702598165047054264844328),(1392,36573843362462369485094944),(1393,1058472920589344882),(1395,123709958037664),(1396,1049458024417689794),(1397,986394433817034909),(1399,9297807598024261525520),(1400,123709823869144),(1401,15033565217),(1404,16712040679),(1407,16510378098),(1408,136905574113496),(1409,3394610782210772647950),(1410,1135035759427330109),(1411,1292661194280861752),(1412,10551947485560401297437),(1413,136903292051570),(1414,14698602610),(1415,138554170474700),(1417,123617277192009961460531234),(1418,1008913531800797217),(1419,128657894408225),(1421,64987289796530653948436616),(1422,11437814554856864014358),(1423,1058472919582457970),(1424,136904701657302),(1425,129205166858375),(1426,8707408186728694349856),(1427,128658364178552),(1428,1134992873239355453),(1429,916151799441142539984130727986),(1430,124259780763762),(1431,616568497505077240885111349426),(1432,1135044011000389853),(1433,37783396492986989851140125),(1434,123709823868961),(1435,16711999710),(1437,136904701575282),(1438,869297544232173725),(1439,8265006116423945207841),(1440,12618009843415447429145),(1441,873795096142897298),(1443,1292596872448065618),(1444,1540297598853333017),(1445,130874890816799388060811296),(1446,15503966391),(1448,3874275662226704924706),(1449,8191327251810407809057),(1450,64684246315537051739750414),(1452,10588976082247068418073),(1453,579423041849184339849221587059),(1454,1558314196654506013),(1455,16980467932),(1456,11806461178467179749408),(1457,103366643630131),(1460,136903694753906),(1461,684613669787197518),(1462,135252615291046),(1463,3357676757270472687638),(1464,113652309244507546731610184),(1465,1139532215182966941),(1466,309521584070553915114050027549),(1468,8486340029207381065789),(1469,4990044759108075033841701747089430),(1470,9335110970919355957363),(1471,8191327251810407874593),(1472,127008761372873),(1473,8523382168583801094294),(1475,846825948315760485068392259672),(1476,539798078894022058797917536278),(1477,111838699131638170830815282),(1479,7626810007714493832351594782195768),(1480,15570837649),(1482,6899906522572792053874),(1483,842273745968218226),(1485,1116976278525190177),(1486,846853145309220565352855535686),(1489,129207784661197),(1490,106115221364881),(1491,135255098335346),(1492,309521584070553915114385768480),(1493,16712024297),(1494,299610809352780439751368302624),(1495,16711901399),(1496,1139531665427153084),(1497,1819510327235371014),(1499,139102986150002),(1500,37782289463144991978422294),(1501,8523395679932774531207),(1502,12550750362),(1503,76473634947177533052436681),(1504,11437526309087280939033),(1505,103366643654795),(1506,1855518784363036704),(1507,777502511240898437642916806682),(1508,873796744135131270),(1509,1013430876867403933),(1510,66195551420748845068066905),(1511,138554170466505),(1512,55917431253058330896367638),(1513,6288161063098433647891450694131762),(1514,8670956105778502656114),(1517,76473228605323876575412256),(1518,708177872841491408119566884896),(1519,995415927595483293),(1520,3911160127781303812106),(1521,123709555400737),(1522,123155772538913),(1523,1589839395187032124),(1524,135252212498582),(1526,5821668117791996939387748397580320),(1527,15772483789),(1529,1121515618656944322),(1530,9076843046387410739414),(1531,1121515617918664857),(1532,136903694426226),(1533,16711999704),(1534,136905708208329),(1536,11806479192865622130720),(1537,7626810007713313096615689295036494),(1538,11806479192865622065184),(1539,139104597278907),(1540,1121524412534538294),(1541,93698650809567138143469623),(1542,1121518917259010231),(1543,102816619405466),(1544,123709487783969),(1545,123709957054553),(1546,999919526887243932),(1548,1121523315976642774),(1549,75264155229773255257055264),(1551,1067475172176052429),(1552,97024930938033243708383254),(1553,1013431976378761369),(1554,9150593986729276547159),(1556,1121523865061097589),(1557,8191340768109532520602),(1560,972865490711134344),(1562,819752445470695478),(1563,96723215973969593341706272),(1564,1288077325875019790),(1566,1139537714217492667),(1567,138554170474699),(1568,1139539912905294018),(1570,1135012669683630113),(1572,16980467888),(1573,118210386165793),(1574,1711498158918238268),(1576,12618090910408166268950),(1577,15827824379233628250182),(1578,309521584070535900715876286496),(1579,1022419930287661190),(1581,129205167063197),(1582,7084252366119948566561),(1584,64987511238522682488291475),(1589,1044956624149086402),(1591,9187586552975899164832),(1592,12987070831177367224352),(1593,16711925943),(1594,34758831188952601950634006),(1595,16913318012),(1596,15436562490),(1599,542278190656160757165270925459),(1600,15704965174),(1601,12550619275),(1603,9076811512392046551190),(1604,4612122915974116933661),(1605,16711999681),(1606,1116992773347090489),(1607,100065222598710),(1608,129205167079578),(1610,135252212392071),(1612,139103322177696),(1615,1013431425616593053),(1616,127005942538390),(1619,1116998272919207993),(1622,11437499272096421175334),(1625,9187523506430144954521),(1627,1878064273109434418),(1630,15704997946),(1632,1540279456911474743),(1634,102265051004955),(1635,12987070831177165439005),(1636,292764215570276366),(1637,3209985700644520198158),(1638,842259452384034894),(1639,102264245854266),(1640,873801694353686698),(1641,1107986125593714823),(1643,36574286124867380446691360),(1644,8191340768108727459987),(1645,9076838540038198575238),(1647,16913350780),(1649,12550873258),(1650,309521584070549423609721593878),(1651,15705047104),(1652,123157785739322),(1654,85771571175457),(1658,1121523315640959170),(1659,8634076146023963771018),(1660,1134986279256711183),(1661,118209782366343),(1662,3394610782212584636438),(1663,127008761372807),(1664,981863890114265167),(1665,1116971880478941263),(1667,1135026965348057115),(1670,12618608874393092939858),(1671,1121525515402600635),(1674,1058470171877269642),(1675,129207784521915),(1677,9150404801458388541468),(1678,873801143523885190),(1679,128649974784017),(1683,1116971878935371863),(1685,8670969634721742692491),(1687,1103504517272920247),(1688,65289410557456870878118033),(1689,1013431976446140561),(1690,1288072926284922897),(1691,12953542809),(1692,139104597401788),(1693,139104932954332),(1694,4611951758295341178902),(1700,8744815164959368052930),(1701,9150422813659485626426),(1702,9150404799260976144438),(1703,1117015863091470423),(1704,1117015867252736089),(1707,8634085150470546735193),(1709,4611951758295341178894),(1711,1917158),(1713,1062978719844090060),(1714,109411071762566),(1715,16443596987),(1716,123709756276893),(1717,1013431974969450649),(1720,1139531115671339196),(1721,74961998034774437586477204),(1722,1008925627905581208),(1723,1135026959375114318),(1727,138553498665084),(1729,1134986279256858703),(1730,138548129792097),(1731,85771571437596),(1732,130305752514731),(1733,128655344140454),(1737,1008926176184057889),(1738,126453501517839),(1739,10551929466763845304337),(1740,12802603403636021887036),(1741,136905708339389),(1742,136904768413846),(1743,114852565094406981922807837),(1745,2398346976348357214230),(1746,8117553796212875288733),(1749,12953518141),(1750,1013430877135913114),(1752,85221816000646),(1754,968375087236792473),(1759,37783396492986990186438681),(1760,9150566931049000927325),(1763,123155504037921),(1765,9150548930945954291766),(1766,1058452577677959344),(1770,11409694862),(1771,123158187851809),(1773,37782289463144991978422286),(1774,136903694672038),(1781,1040454121818611890),(1782,127005942538418),(1786,8080547705428643233947),(1788,1013416031379914905),(1789,9076838540038198714502),(1790,11437499272096421175318),(1791,139100771729562),(1794,1040455773703241863),(1795,12953321617),(1796,119857236893723),(1798,1053947873035296801),(1799,16980582593),(1800,3039519),(1803,1053965470992777249),(1804,981890278393331745),(1807,9335174026810556432462),(1809,11811512359),(1810,1053965470992556065),(1811,117657945169943),(1812,66498447197151379519078544),(1814,2398342468350481932302),(1816,117659959230487),(1822,1441187618913443865),(1823,968380582781444234),(1824,4612095891077146583065),(1825,1621353597059670056),(1826,129207314784426),(1827,126456052449450),(1836,129204428611723),(1837,129207784308875),(1839,11585690287660746784818),(1841,9298212941231439978587),(1844,871585959133831136440144814112),(1846,13651613032275862511698),(1847,136905574113464),(1849,9187586568371209437337),(1850,1013430876934217881),(1852,1013430877135978650),(1859,123709756547229),(1860,139103993151675),(1861,12953551001),(1864,1581216),(1865,15101075609),(1866,1581089),(1867,117657945956491),(1869,11437274089915626496022),(1872,3288653839),(1873,2028471242300489109506482273075206),(1874,981904030141407387),(1875,16711999633),(1877,1135009921911193679),(1878,15772115098),(1881,12987052816778924843040),(1884,12765709912188457246749),(1886,309519770017737215563647942678),(1887,15704719384),(1894,71331087906225955992436768),(1897,1004405533522993302),(1898,1121524414950457434),(1899,206716307021912),(1900,136904701575352),(1901,981902378725490711),(1903,119857237680263),(1904,702640713217204252),(1907,66498483964537087903039633),(1908,9335043381186522202265),(1909,986394981559394438),(1913,103916398821404),(1914,1116992768381034553),(1916,9298212975316300472413),(1918,139104932913357),(1921,7084391982655930638369),(1922,1288061931168702478),(1923,85771571437601),(1925,9150593986187843231944),(1926,106115422748825),(1927,1288082823701569558),(1933,1116976276981882958),(1934,1117012566838542363),(1935,9150422813660022513722),(1936,106394622395774242019573792),(1938,1004409381813690506),(1939,15705309280),(1940,122601586999374),(1941,5821665632541562634455208732065824),(1942,86445058993886516537311264),(1943,238046415077390),(1944,1134992874514653262),(1946,8633945522389490941968),(1947,609133904838885837323243815058),(1948,1116998271174115361),(1950,1139539913039519931),(1952,34759975017706603835293718),(1953,8080547706528893108379),(1958,15975173132598267609110),(1959,10552519480646496944150),(1960,1044946726463865003),(1963,15436873824),(1964,11585046203638290464813),(1965,5608458783280471924752),(1966,1035927976699158551),(1968,9150548933144977547322),(1969,8043618171438351753274),(1973,8634040080387332194393),(1976,9150638961153368858711),(1977,9335110970367250391098),(1979,4990044759108075033841701679734806),(1981,105563586428961),(1984,1116971880478416921),(1990,8634076146022420242579),(1992,9150593984536695742522),(1993,36574249186331140179812377),(1994,128657893703713),(1995,544759209075239204665674637457),(1996,284752808613717738307371589654),(1997,284755528844466903997535723542),(2000,292766964819116057),(2002,129207784661131),(2004,15705260122),(2005,36574286205931623916429337),(2006,1035933474257379361),(2007,121510666264731),(2008,7084207325725359611937),(2009,7416311777693990502540),(2010,9335169515515353694236),(2011,15436611648),(2013,12953518237),(2016,15705293015),(2017,105562780581921),(2018,123158188490785),(2021,846816881224440323224990384150),(2028,309521584070549423609117614102),(2029,127008761233591),(2030,8265145765399077544083),(2032,574471886302310373981977960519),(2033,34759827313132582266470429),(2034,1400667868462891030),(2035,12765664862997775466522),(2040,9187586568370672705720),(2041,16711999683),(2042,16980385997),(2044,11437499272096353927190),(2045,1108007568620937302),(2046,15839289450),(2049,1121523315976618184),(2050,3357676757270472687630),(2051,9187586568370605482154),(2052,9335151500016058122428),(2053,66499000725603519577538694),(2055,10552519497145680920598),(2056,96722736412686113875361824),(2057,1116998272918601785),(2058,1288077326546059289),(2063,139104060137642),(2064,139103993348283),(2067,1540340479806816278),(2070,4543794599350173905209930653237384),(2072,284752808613717738307371589657),(2073,8302034753247350628509),(2075,1540278906820018231),(2077,1121532112740901034),(2079,15237447501882203758617),(2081,3210102802481504583694),(2083,123158188458017),(2088,129758144512187)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577049 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14841d48397071d 0x261c38b84a9094e 0xe0402586890d0e 0x1f4442d85170a32) (w 0x3ca4268805910c6 0x12e054809d086e 0x404c71f80e10e31 0x108422e8f1b054e)) (q (w 0x34740258101149e 0x20cc04e8059041a 0x10dc07388051e52 0x339a025c1e9050a) (w 0xbb4180805396c2 0x11cc34a83e08153 0x1c5c25485210752 0x1a2434383e9130e))) (q (q (w 0x24c0c98b03012a 0x83402582370102 0x217c5c080a919a2 0x145c1c08cff07aa) (w 0x164431885b1066 0xb8c36a80e7100a 0x27421b8f2909a2 0x2d8440e404b8a32)) (q (w 0x14fc4fc82ed0602 0x145c28c83810096 0x39c402805910c6 0x357a025c2e30daa) (w 0x2014142804b13b6 0x97c089404b81ce 0x14fc6af8cff1a3a 0x12c77989f919a2)))) (q (q (q (w 0xe0407388051066 0x3472025c5190a2e 0x33441738cff04be 0x316c183853f1abe) (w 0x20cc09b813f0f72 0x145c1c084371e52 0x9641a540a98a32 0x5ce49c81f3041a)) (q (w 0x357c29e8e5b1a29 0x12c3f5817305c7 0x145c28c83810152 0xf12025c0e7100a) (w 0x2dd444140a987be 0x2a43f787bd1042 0x316c18083091366 0x2a64fc89ff05ba))) (q (q (w 0xc2473181a10f85 0xf12195c5ad060e 0xb9c09b8a93038e 0xcac6688d1d04be) (w 0x14fc7d4884719fe 0x27402c81730152 0x145c1c0804b0b5a 0x14641c082e30a32)) (q (w 0x25143c940a98a2e 0x6520b9c8151e3e 0xf4c3b683cb03da 0x2d4430e42e38cbe) (w 0xb8c36a87550642 0x11c44df82fb06eb 0x312466b881708e6 0x5cc49d87ff138e))))) (q (q (q (q (w 0x205440687cd0b5e 0x5ce1e281490fc6 0x177c68383131a71 0x20241e281730bba) (w 0x2d7c40b4173902a 0x4ca1c7c4c9099e 0xd341c783c502e6 0x2a44048c79197a)) (q (w 0x145c28c83810096 0x12e073809d00b2 0x98a054c50f1009 0x211c770832b19fe) (w 0x91c5de820f0a7e 0x6842d685170702 0x39c05483c5026e 0x5ce0258519013a))) (q (q (w 0x146428b838107b2 0x1f021cbc09d0b5e 0x4dc1cb8173181e 0x2a42d783c50342) (w 0x5ce04e80e70096 0xb944b882290695 0x44c49088650612 0x145c1c0825919f6)) (q (w 0x39c02580a90476 0x1644318519013a 0x6860b98125103a 0xf5436e85490a79) (w 0x9cc816434b8afe 0x2ef467182e5199a 0x5d43238c02872f 0x4b42b885b303b2)))) (q (q (q (w 0x38fc2b4825f01c2 0xe5c114820d1a3a 0x145c28c83810c92 0x11412288631066) (w 0x1161238cff1702 0xbb418486cb10c9 0xd2c29f8d5f008a 0x11cc23883dd0dc6)) (q (w 0x1c742908f2108ba 0x1b4c36a875f117e 0x404c40e83210da2 0xe0412382450ef6) (w 0x12c054823b0a2e 0x216c28c809d01ce 0x68402c817310c6 0x215c1238d00808b))) (q (q (w 0x146404e804b008a 0x99451688ba808b 0x20845de8087026e 0x91c122820f0efe) (w 0x215c44085af10f6 0x22ea070c23b1f52 0x33e409b826506d2 0x2d7c5de8a0318ee)) (q (w 0x132410783231ace 0xe2477c412d899e 0x14fc6af88470656 0xe041238245025a) (w 0x114264823b0a2e 0x27407380a901c2 0x16b428c80590096 0x357c67f8112825b)))))) (q (q (q (q (q (w 0x191c2d086d90a7e 0x4b46bb87b90616 0x11426480e109a2 0x274073804b0152) (w 0x145c28c838100b2 0x12e7928ef4808b 0x1661898b731761 0x205204ec64917d1)) (q (w 0x2a609b814b181e 0x386410814b0ffd 0x22e404586510211 0x31d2073c06d11ca) (w 0xbb440582a70296 0x90c1978b3d0662 0x371c09280a701ea 0x6648238be50f42))) (q (q (w 0x44e0cc8a3a8213 0x17a46b185df1899 0xe8443a8579058e 0x194c56a8c4906aa) (w 0x3964129875d1266 0x28547938f570d86 0x42408988e9107e 0x21dc0a580450702)) (q (w 0x3c9a084c5170a32 0x424179888f1892 0x145c02281131046 0x20fc6e68f268213) (w 0x3f14084880b060e 0x42628b80450226 0x145c793834d1ead 0x42628b81090fe2)))) (q (q (q (w 0x145c084824715e5 0x3c0c1734109808a 0x1c0cc8f0d04be 0x27a096c109008a) (w 0x231c01c807b0452 0x4ac6188ce3088e 0x2c540748111007e 0x3c340fb8fc51f62)) (q (w 0x424022819915e6 0x3f1201cc12d0a2e 0x66401c8bc31e1a 0x3c1a01cc517008a) (w 0xcbc04fc2431276 0xfc618412b8332 0x4ac07141118222 0x38e02281090a2e))) (q (q (w 0x1ec27e88c7025d 0x132426780c1076a 0x146470c80390332 0x206c7e280e911d2) (w 0x114084812b12b2 0x2b641aa412d8a2e 0x231c0978d3104f6 0x1740c1807b019e)) (q (w 0xe40cc85190182 0x206c7e280e911d2 0x114084812b12b2 0x29dc1aa405d8a2e) (w 0x17a443a8491017e 0x34c47d882cd16e6 0x375c0cc8111025e 0x3f1407480e311d2))))) (q (q (q (q (w 0x93c4ac8e190296 0xe0440d8f25014e 0x145c09582570a32 0x6b402e812d0072) (w 0x17406b80450212 0x42409581ad1036 0x3aa01cc0e3008a 0x4ac07180390016)) (q (w 0x3aa01cc109008a 0x27c089405d848e 0x93c0a58490813f 0x95c05385e9099e) (w 0xc1c6da868d10ea 0xbb4138827f0626 0xe404f8fc51c32 0x11428c83810212))) (q (q (w 0x2bc01c82770a2e 0x175a01cc517008a 0xce2022c27b04de 0x27e01c860f12ee) (w 0x44205fc0390c95 0x66401c8b530332 0x66401c8b7f1d2a 0x3eb444340c19d2a)) (q (w 0x3ae12b880a81c7 0x66401f80910141 0x3f1400488c700f6 0x3042418e9511d2) (w 0x42619d870c8183 0x30482381118dda 0x12fa060c0091d2a 0x44e01c840702a2)))) (q (q (q (w 0x2cfc0aa80e900d5 0x3f1482380c10226 0xe2a035ce9511d2 0x10c7ab857706ca) (w 0x17474a88e9208e 0x13e44638e9511d2 0x1ac8238b1517be 0x34c202ece951f8a)) (q (w 0x43406f8bdf118e 0x1ac27c805d001e 0x3a544748fc5208e 0x1ae152888e80bb) (w 0xe7427a8fb306a9 0x411c0cc807900ce 0xcfc74a88e91f8a 0x2f7c0218b1a80cf))) (q (q (w 0x9c40c1411389f2 0x37c2038c610226 0x3040cc8067167e 0x3a544748fc5208e) (w 0x54459f4067867e 0x3f1402e806702aa 0x165a02ec0c11d2a 0x66449881a508f2)) (q (w 0x19e27880c11d2a 0x174278819908f1 0x3a54033800d0212 0x3426f406780ba) (w 0x317474a86ed1ef6 0x1740608e9500ce 0x3c74a84ec80cf 0x14b4241870c8213))))))) (q (q (q (q (q (q (w 0x3c08484f10676 0x66401c805d00ce 0x67c3d8405d9d2a 0x4260d4878680cf) (w 0x20b2089c1fd0d79 0x1cd4088412b9736 0x304474a8111a08e 0x375c2d780e2825b)) (q (w 0x5ce74a812d02ab 0x11541aa80cf1dcd 0xe408680df135a 0x33c13b817e82eb) (w 0x66401c8455025e 0x37c08681730c1e 0x35e12380d68343 0x3c1aa807b0342))) (q (q (w 0xe40b9860f135a 0x7de2438d308343 0x89e6eb82271c49 0x3a542d685a31c2d) (w 0x95e74a8dd70487 0x31242df855700d5 0x285436388bf048e 0xf0c1d2895f014e)) (q (w 0x3ac2f4822704ae 0x122409b80cd05da 0x6040c4845d0906 0xd540d0807b02ea) (w 0x17474a819903ee 0x26b4086800b001e 0x37c01c81730c1e 0x321c6b286828017)))) (q (q (q (w 0x66400588e90906 0x5cc30780c11d2a 0x2e74a8c4b021a 0xe421b8ffb19e9) (w 0x23c4cb40cd8c1e 0x27241278209014e 0x3342f485df0922 0x2cfc6c988e90296)) (q (w 0xbcc26480c10016 0x288c5b9806b01d6 0x10dc7fd805d011a 0x3f140b9860f0072) (w 0x208a066ce9517c6 0x2f8c00580cd0346 0x244c3f340cd9d2a 0x1e40cc80e90302))) (q (q (w 0x3f14060800b167e 0x33474a8be311d2 0x23c59f405d80ba 0x120c47480c10016) (w 0xf0a047ce9500ba 0x23a47e2807900c2 0x375c093824301ae 0xd5403c808f0142)) (q (w 0x3f144748775167e 0x174241847d090e 0x30474a81990016 0x5fa005ce950222) (w 0x54c02ec0e9060e 0x66400590471f8a 0x53c02e40619d2a 0x3040cc8061167e))))) (q (q (q (q (w 0x3a547e290470016 0xd5412f851280bb 0x53c08680df1a62 0x1e403d8b3f118e) (w 0x3f14474877500ba 0x2c0608e95208e 0x6a44ba400b825a 0x1861868e0c80bb)) (q (w 0x18416482490651 0x1e92030ce0d0332 0x1e92030c0610172 0x1843c381bb14da) (w 0xb24706830d1c1a 0x1843c381bb0f4a 0x381c3c340619c1a 0x383403087c3036a))) (q (q (w 0x347c3c340618332 0x180c7b8886e80f3 0xabc30e408f8c1e 0x30601c8fc08143) (w 0x6da066c039122d 0x1c843478ab5026e 0x18417088a718e2 0x41443e8a4f0f86)) (q (w 0x4943fb80c110de 0x22942ee8b7081af 0xc4439582890c8a 0x132477c84cd0dc6) (w 0xdc421d85210832 0x2a4445f894f0e2e 0x237c0a5868b0d0e 0x293c3e180d71022)))) (q (q (q (w 0x21bc08280611126 0x21f409287f70182 0x22941678ed8821b 0x1524086845d08ce) (w 0x203a086c0c110de 0x1f0c58486890ebe 0x18043158a430bba 0x119c23288a5059e)) (q (w 0x229c77c845d08be 0x18444982e101ae 0x4943fb80c110de 0x35e086821510fa) (w 0x4fc4528a430f85 0x3be437f829508ce 0x1fdc082806105c2 0x21f406b83eb024a))) (q (q (w 0x1f0a086c0c110de 0x3be426882a7152a 0x93c0a58cfd0d62 0x35c1f5810d1022) (w 0x21bc082806110fa 0x35e09287f70182 0xa9c3628dab1429 0x18455a86b10d12)) (q (w 0x204412780c110de 0x3ba2086c1250fee 0x4dc09e87c30386 0x44a086c811021a) (w 0x28541488eb305ea 0x1a1c362865d0e2e 0x3c3c7f186890d16 0x132427d87c3027a)))))) (q (q (q (q (q (w 0x18444987db021a 0x21bc082811d062e 0x204412780d70182 0x1e1a086c1250fee) (w 0x7c75141118766 0x4147cc8cc106e2 0x1c043588ccb009e 0x44e12788b50d72)) (q (w 0xe0c093c93b0f85 0x204412788930fb6 0x43445381250fee 0x1fb41b8843c821b) (w 0x3aca096c4dd0ff2 0x55c45285070992 0x1840e18a430606 0x35c08680c110de))) (q (q (w 0xa440fe82ba82e7 0x197408286b102eb 0x1e1a0bfcab50d16 0xbb4038832d039a) (w 0x196406d817102de 0x19c4360817f04a2 0x1a0408e83170fb6 0x4943fb8ab50d12)) (q (w 0x3cd2038c8a5059e 0x56468e416f87ba 0x5c417682e705ca 0x4c000824b01b6) (w 0x1afc337807102fe 0x5bc37183490fda 0x1194452845f059e 0x1f0c663880709c2)))) (q (q (q (w 0x1a1c340871702e6 0x211c4498ab50d12 0x21bc08e831700c2 0x229c06b81250fee) (w 0x6060810d05c2 0x4e125830105cd 0x1c608281751169 0x1c206dc0850221)) (q (w 0x36c61c868b0cba 0x290c3e181390026 0x1843ed8467114a 0x47409287f7062e) (w 0x4dc060810d10de 0x1962009c6c10002 0x10f402783ef003e 0x1a3c37d8c391982))) (q (q (w 0x41429087210e2e 0x1fdc03087db0026 0x4060886f024a 0x22942ef890e8027) (w 0x21bc03082a7059e 0x30408682e1114e 0x14844c5885e80e3 0x21bc09287f700c2)) (q (w 0x5bc3f640db8182 0x224c009807101b6 0x141a009c0c110de 0x13843e181c30606) (w 0x409b80130992 0x30408682e1114e 0x4e27081268003 0x4c45380010535))))) (q (q (q (q (w 0xecc03c40138992 0x1e61ae885e80e3 0x1ba403c83d106c5 0x1bd41fb83470ca2) (w 0x7c3ed804f0006 0x2ec000843d1872 0x1284390868f156a 0x1c5c37d843b01ae)) (q (w 0x41400980610a42 0x30443781250fee 0x119c03888a48003 0x6060886f0002) (w 0x177435d8a8b0371 0x4e290890f0e42 0x13e1e383cb11f5 0x18400087a510de))) (q (q (w 0x2fa038c0c110be 0x1e9423a88a50c0a 0x147403880011aae 0x7fc2a785728003) (w 0x1cac6038811195a 0xddc1d888a70dc6 0x18842f085dd0bbe 0x1b4c35988bf0c3e)) (q (w 0x1c626488930d9e 0x2ec42de85771abd 0x103a03cc23b108e 0x39426284c30a32) (w 0x16a41a983c1077a 0x267c4288157164a 0xbb426480791df2 0x1c44fb882916c2)))) (q (q (q (w 0x40308617050a 0x20c0ab8b6280c3 0x283c55188050f72 0x69c25087d10556) (w 0x215407b851510b2 0x12c80840718072 0x201436b8ef31786 0x132431a8a9b0ece)) (q (w 0x20cc5f7848d0a66 0x167411d804110ca 0x91c7e1881d0b6a 0x1ee40e285bd048a) (w 0x357c5e78ac48097 0x10401c86490a7e 0x1e6c07b8ce480f3 0x91440e892d0096))) (q (q (w 0x215c1f588650b7a 0x218c01c88550a2a 0x12e03c804102ee 0x11fc316827b0c4d) (w 0x1e45f7804b0177 0x2a6a025c6491066 0x26471480bf8992 0x343c40e81db100a)) (q (w 0x1e5c42b81bf048a 0x2164432879b0172 0x206422e8d9b0096 0x19242da859d0476) (w 0xb04697862a8133 0x17c03988370173 0x2e2060c0390c92 0x2fec22840b98c92)))))))) (q (q (q (q (q (q (q (w 0x270c31540d78b5e 0x192458585ef0972 0x30040d784e881b7 0x1b7c32d87130566) (w 0x1a1c1d586cf0dca 0x3dc5b788b919fa 0x117406b849881cb 0x18f206bc0391aa2)) (q (w 0x11bc52988810152 0x1cf2054c03900e6 0x253c1f58b6f079a 0x3dc345888110c6) (w 0x3d8428a80a908de 0x2a606b803900e6 0x3c474b8bc90b11 0xbcc3d1850b03e6))) (q (q (w 0x1e6c3ca814b0b5e 0x2a43cc879f0f56 0x1043248125000a 0x35c01c8f610a2a) (w 0x2dbc1e686108153 0x220443183eb0296 0x237c7088a98821b 0x434237879f0f56)) (q (w 0x1cc0548dcb1c62 0x35c02085151ec2 0x83c16840a98072 0xe42ff89a70223) (w 0x44439b412784b2 0x3daa09cc25909a6 0x16bc2d687a30222 0x49c09c846f0f36)))) (q (q (q (w 0x315a088c03904b2 0xf5475682dd122a 0x1cdc1f58e410f8e 0x11bc44088ad09a6) (w 0x2d1a09cc03900be 0x3dac1ea83f50a6a 0x1e6c1f585df0b5a 0x4e43d4879f0f56)) (q (w 0x2a40888dcb00be 0xe406b85150082 0x2a422e80c08153 0x1c1410b856c8183) (w 0xbcc072814b0223 0x209c4488c790fb2 0x19242d7898d03e6 0x3dc09280410a3a))) (q (q (w 0xbcc08880e48273 0x1f444328805103a 0xfac09c871f10b6 0x1454020851d0c92) (w 0x27b2072c0f7024a 0x377407288571db2 0x39628a88190582 0x2e412c81190541)) (q (w 0x117401c86490582 0x4465d580788173 0x35c22e80b901c9 0x304231846d0152) (w 0x52c2ba8c788173 0x4664c38fe681cb 0x294c3088689079a 0x302476a83eb01ca))))) (q (q (q (q (w 0x154c1cc40e58b5e 0xfac127885d0c22 0x215c40287eb0aea 0x2eac2bf80e50e3e) (w 0x401a072c8190a2a 0x4e6324820f1ace 0x2e407288191756 0x117406b80a90182)) (q (w 0x16bc5fd87a28173 0x117405480b90f36 0x66c0d987c68153 0x11bc39b884f1f02) (w 0x3065fd8fb68173 0x69406082cb18dd 0xe448f86490172 0x117405481990a66))) (q (q (w 0x194c38640b981ae 0x29c3c78125193e 0x1e642648a831666 0x13cc38640c187d6) (w 0x83c7488bbd0dda 0x1ea40608f6107aa 0x16b43d187a517f6 0x1e7c3d5879b0b5e)) (q (w 0x66448f85330172 0x145422e80390152 0x1cda054c0d70082 0x269a05cc4d3006e) (w 0x1c7a060c5ff006e 0x91c7d08cc91b2a 0x21340bd82f30476 0x50403a8fb718f2)))) (q (q (q (w 0x357c5b48a850272 0x11bc05c8b3b18ee 0x1454060804108ba 0xdc3d240e58072) (w 0x1e6c2d785ad0f46 0x2a406b851501ca 0x35e62888808153 0x208a072c3df14a5)) (q (w 0xe428d41419146 0x17fc1dc89a682df 0x31520b8c03900e6 0x2104431417385e6) (w 0x357c1ab8fda82eb 0x1bec2d0843d0a7e 0x5d415b835f164a 0xf4332866e82ff))) (q (q (w 0x10f405880dd0032 0xc8408f81230876 0x1b5c33d86fb09b2 0x2a8c3ab874d19ae) (w 0x5fc3dd8a330bbe 0x5bc07b8175056e 0x22f200cc0a902e2 0x15c47f0403d824a)) (q (w 0x1c0c3ab843d0c42 0x3dc15b81f30eee 0x6444688591eae 0x660548171007a) (w 0x2c66fe86b306bd 0x37641080e11571 0x150c5c487cd0029 0x2ae44aa84a30296)))))) (q (q (q (q (q (w 0x561f586ff1f36 0x1ae441583b10225 0x21e43f788091bfa 0x218a00ac0150faa) (w 0xf1c3b04113809e 0xc043d787e3027a 0x329c3f5897f061a 0x17c08982a70562)) (q (w 0x5c605480390032 0x21043f580b11009 0x2c601c8e3100be 0x20f20bfc04f1009) (w 0x1eec0b687af07b6 0x16b43fb82451892 0x14820c0c7eb0fca 0x19e438e801f022a))) (q (q (w 0x1f4435c86b7028e 0x37f412780d910b6 0x5fc0c0804f2062 0x5bc0898e310162) (w 0x2a401c801900be 0x176c2a540b182e2 0x3ddc6af418186ae 0x19245ed853f0302)) (q (w 0x315417680708303 0x21043f581810f76 0x17c0b781131c62 0x5c405480390032) (w 0x16b44b387f68303 0x6263f587e90fca 0x59c575824b0105 0x1f4440e82e10afa)))) (q (q (q (w 0xb4c0c08189009e 0x6402f80a90162 0x5c40b784a10072 0x93c1e886b68107) (w 0x190c0ce40b1a062 0x1a1c45f86cf1466 0x2c440583f50d16 0x1fc479388590562)) (q (w 0x17c7188083111a 0x2bc01c80a90032 0x20e48e8c708033 0x207a0b8c0190701) (w 0x19242264181856e 0x14e456082688313 0x99c41b82850c92 0x66e01c807317aa))) (q (q (w 0x269a0bac17510e5 0x66e01c85ff0336 0xfdc20c841b121d 0x10f400f86590df2) (w 0x1bec0a381451692 0x2d641af8a53032a 0x21040c087d1100a 0x5d415b819b01ee)) (q (w 0xe40b884a1007a 0x3d5a01ec0190152 0x6401e8f270312 0xf40929046807b) (w 0x5d629c8b7a807b 0x2f6a0cdc53905d1 0xf8c81f419d8152 0xe429080130e2e))))) (q (q (q (q (w 0x13245db81c68027 0x15342aa89e48343 0x148400b88a0834f 0x1aec38b8123051e) (w 0x1c0c37d81470cf6 0x5d200bc54b1522 0x156c6c541758c92 0x14e414341af8c9e)) (q (w 0x7a432e8bc08367 0x9141fa82310d16 0x21043f541b5841e 0x21720dbc03900be) (w 0xac41ab8175034e 0x2b40b485208373 0x1a3c33d8717023e 0x23ec00b87030df6))) (q (q (w 0x2b6158854b1522 0x51c00f8ea31681 0x238455a8c390df6 0x47e1b883b116b2) (w 0x47c6738245035d 0xd5c6af8b7b02fe 0x2b40dc80130c92 0x13c250885b0fa2)) (q (w 0x38c40db81130562 0xe401e805f02e2 0x301a08fc0a90032 0x55c19941698be6) (w 0x132408f81691e62 0x1f4405681b90026 0x6dc02782b110b6 0x17c00c80a90226)))) (q (q (q (w 0xe40b88e310942 0x194c1aa4013807a 0x21c4e0878107fe 0x5d41ab8ba311f6) (w 0xac47938f570a72 0x20fc44687f110b2 0x2a40b88e310026 0xe401e805f0032)) (q (w 0x49c0394013815e 0x205200cc03900be 0x3dc34788b901ca 0xf64408b870e06) (w 0x1eba057c8bd194d 0x5ec3f787fd1b7e 0x2be15b80ae81cb 0x1d5c6288a331105))) (q (q (w 0x3f6440441138e06 0xc745ee82f3023f 0x404445e40dd81ba 0x1b5c34780dd0c7e) (w 0xf402080af0226 0x2a400985150032 0x39407b81250072 0x10428a8039007a)) (q (w 0x49e05480130032 0x65437d83c90e3d 0x2d64470818114a6 0x2a401d81251f6e) (w 0x1cdc07b8515006e 0x6428a8127006e 0xfd406e41278026 0x2f7206ec2b101f2))))))) (q (q (q (q (q (q (w 0x9144bc411f823e 0x2f040f480dd023e 0x1b5c34786bb1bfa 0xe401e82b10226) (w 0x49c07c80410a2a 0xf605480130032 0xfd438f83d100ed 0x238452981950df6)) (q (w 0x145407c80a916b2 0x16f45838f4e81bb 0x3a441228c790396 0xac406e8fb7036a) (w 0x3e401e80370e6e 0x14540548019024e 0x3a44095403d8026 0x69441740dd8332))) (q (q (w 0x47e0578fd88227 0xd5c3b48e6d1fb5 0x3dc08f41278e9a 0x10409287090226) (w 0x4c28a8039123e 0x47c089412b81ba 0x247c02085150e12 0xe40958e3101ba)) (q (w 0x3760cc8e910026 0xdc748873902bd 0x145401e819901ba 0xe42ff403d8026) (w 0x3ea408f8cde81bb 0x3f62089c0f709a6 0x3947d48cdf0562 0x134c08981251c62)))) (q (q (q (w 0x37402085150072 0x2e2072c013007a 0x44e07280130a2a 0x339c0348bb91979) (w 0x1040028fa919be 0x302a08fc2030a2a 0x40543598cbd026e 0x339c5ac835f1772)) (q (w 0x47c0bd8fa919be 0x10457f8515015e 0x2a406e81130c92 0xf400980e50406) (w 0x4c0d28ce68027 0xf406e80f7007a 0x1a3c54e82368027 0x15c44f289df03d2))) (q (q (w 0x320415882450c9e 0x2a401e80dd0226 0xe400981251c62 0x3232009c0131d2a) (w 0x187c12582a71bda 0x1bec39f874d13c2 0xfac62885df0dfa 0x1ea42d787a3006e)) (q (w 0x49c30f403d8f3e 0x1e8c65082a711b2 0x2a41f585af0bbe 0x1eac01c879d0f52) (w 0xdc19240af8026 0xf40788e31015e 0x5bc02087ab0f36 0xe43ce80a90f3e))))) (q (q (q (q (w 0x10ea01ec0130f2a 0x22fc32e894f11a2 0x1e7405486a0815f 0x14543e2879b0072) (w 0x3760098795007a 0x14f448484af0db1 0x3c432482a11942 0x168447180391c62)) (q (w 0xa82072c0dd007a 0x3c432482a704ba 0x39401c80dd1c62 0x1f140ce87a881cb) (w 0x4c3ca803d0a2a 0xa9c65040e581ca 0x1e4a089c0390cce 0x187c17987571696))) (q (q (w 0x2a42ef811318aa 0x4c3e287a90f32 0xe40c486668227 0x38c407287bb0226) (w 0x1e6c3e280dd01e2 0x1e5401c803d0a2a 0x376286803d8026 0x261c7488b5d0b09)) (q (w 0xdc1f58c510dfa 0x38c428d85af0f46 0x49401c879d0152 0x3743cf87ab007a) (w 0x1bbc3c840dd8026 0x1454103812501cb 0x2a400980390f3a 0x4c3cd803d01ba)))) (q (q (q (w 0x4c3cd8013144e 0x287412e8b2e8027 0xf632482c10bde 0x35d431483ff15d1) (w 0x2a142f789950582 0xe4324803d1086 0x1d201ec5150026 0x192406840dd82f6)) (q (w 0x270c7f840d18072 0x2c2c21384b90936 0xe432485ef01b6 0x205a06dc5150026) (w 0x37b2089c8091d7a 0x1de2064c8ab0192 0x253c21e812d06c2 0x4c054868b17da))) (q (q (w 0x31e47a08410823f 0x5bc00282c10192 0x1cc07b80130152 0x32600980d10072) (w 0xaac5298149043d 0x203436b868f0cf6 0x1c0c3f187ff0f9a 0x34607b8c511e82)) (q (w 0x19e432f86cf043d 0x2a3c35c86b3028e 0x2024155824f1bfa 0x1f5443c88210fde) (w 0x2322068c0f701a2 0x3a6c011412787c6 0x1142eb862b0496 0x19744a7843b07c6)))))) (q (q (q (q (q (w 0x4c2f780a90c92 0x337c5e88fa88257 0xdc7378ce7197a 0xbcc369831c82d3) (w 0x31dc63c812b0556 0x10406e81691f6e 0x3dc00985ef02de 0xe403980c901a2)) (q (w 0x338c73740c98152 0x324088820f1ace 0xf52068c01302de 0x5bc08880d10a7a) (w 0x4e2068c0c90026 0x2b4c3668c911d4a 0x4e601c82611616 0x366c0c283871615))) (q (q (w 0x15d4293847f0782 0x2be45988ff30916 0x10432480371676 0x5bc03a813902d3) (w 0x32600980c901a2 0x2072068c66d0025 0x8c3dd804f00e2 0x15d46cd8a3111fe)) (q (w 0x32400980a90c92 0x3062038c03900e6 0x15d40388a310a7e 0xe4009864901a2) (w 0x15d44348b2080e3 0x1c603880130072 0x96c00882471555 0x17ec1608283045a)))) (q (q (q (w 0x4c6068431085a 0x3444008b6c81a3 0x1ee409b84c50b1e 0x1924104875b0ada) (w 0x1eec1798fa501ee 0x357c29e8ba31c3e 0x14547ab88411066 0x1c47db8039134e)) (q (w 0x3034213842d0192 0xacc12040d18026 0x15b46d186ab042e 0xd6c08f8bed0f6a) (w 0x23ec0ca890b012a 0x2aac11a80810126 0xd5406885950b66 0x216c07b80a90af6))) (q (q (w 0xbcc7d2885d0fa2 0x14f45d18e1f0f76 0x3d5c42088331abe 0x3edc01c89a70a2a) (w 0x4c16080c900e2 0x17ec04c849a81a3 0x16f431485dd0502 0x192416080d11032)) (q (w 0x4c29e8ba31c3e 0x3d5c42088331abe 0x1c401c89a70a2a 0x31e42c187eb0192) (w 0x14f45d18e1f0f76 0x21044198d5f0026 0xe44d385151eae 0x26606480711f6e))))) (q (q (q (q (w 0x34675684bb1a2d 0x1c429e8d5f0132 0x2edc3dd40718192 0x1a2c2568c011e5a) (w 0x210415580450da6 0x3c9c64086290256 0xf45d58ce7197a 0x4c32485ef009a)) (q (w 0x152403880c90a2a 0x36c01c807301ee 0x3cda01ec0710192 0x265412e82c10816) (w 0x11600980390c92 0x1fac09586d31c79 0x1eec17980f7008a 0x3d5c4208833037a))) (q (q (w 0x4c01c89a70a2a 0x36c40240459abe 0x3d5c7db8841008a 0x1454038803d134e) (w 0x1c3201ec0390192 0x11601e80131d4e 0xf402281a51f6d 0x19241658508807b)) (q (w 0x202a022c0130072 0x322c009404d8226 0x20ac1454071807a 0x1343158e090046) (w 0xc34180827f1366 0x2a4324897f048a 0x11400982cb00be 0xf409280391c62)))) (q (q (q (w 0xc3417c867e808b 0x391c165820f12fe 0x357c7ab8e0f048a 0x49400980a9008a) (w 0x25fa022c071007a 0xb2c6ba85cf0db6 0xe43248b690bde 0x136022803d0026)) (q (w 0x26c424d83ff0bad 0x9145b485ef0186 0xe43248045009a 0x3a42022c03d0026) (w 0x1924088804d8a4a 0x1c6022803d0026 0x357a04cc037164d 0x14540388099009a))) (q (q (w 0x4c30b8649008a 0xf601e8e95007a 0xe40788d9d1c61 0x2a42ba86a10026) (w 0x1e6c01c879d0026 0x164401e8581007a 0x3943ce4045807a 0x4c13681250f36)) (q (w 0xe405487a1008a 0xcdc0094045807a 0x1e8c2d687a50f32 0xf4022879b0b5e) (w 0x5640ad88128027 0x18fc3348ead11b6 0x64409b8bbc807b 0x195c34f4045841e))))))))) (q (q (q (q (q (q (q (q (w 0xc64375404d83de 0x14fa04ccdfd00e3 0x325466d8f2500de 0xe400981f30a36) (w 0x34d43b9406f8c92 0x3c403285ed048e 0x3e4440288ab1e4a 0x7cc4d0803900e6)) (q (w 0xf2054c6490026 0x37aa01ec10708ce 0x2a40098259057e 0x204179890a8153) (w 0x34e411d82390f76 0x2db407880650422 0x4c4558f25150e 0x14fc32481f31342))) (q (q (w 0xe43248c9519b6 0x2a4032c1f30026 0x2a601c851b085e 0x3ab43f48c351be9) (w 0x34a064c7eb041e 0x9ec13784350962 0x34e200801301da 0x1ebc624816d0f75)) (q (w 0x3b4069812f0382 0x396456a835512b6 0x323c123865304a6 0x3c43f480230026) (w 0x1fac06487e30d42 0x1fec3f889631902 0xe4054805f0a36 0x3e4435088048193)))) (q (q (q (w 0x98c3dc40d3820a 0xbb409b816b1c0a 0x644759853f0476 0x1c6c3218321063a) (w 0x404c05786d30d16 0x414350883310c6 0x11206dc03900be 0x36c40e8ce70bda)) (q (w 0x324082851b007a 0x36e01c80a900be 0x3a4008900b18fd 0x7041aa80e597be) (w 0x194c1298ad50b0e 0x181c3e38d27048e 0x41c233884f105a 0x41428d801308ba))) (q (q (w 0x17c06d80d3049e 0x3b606480390152 0x51c19080971069 0x2a3c369801f028a) (w 0x404c5aa80af1f32 0x41435087d110c6 0x207204bc24f00be 0x34c07680970dc2)) (q (w 0x17c064810501b6 0x190a06dc0390152 0x11602280ed915e 0x1eec35986cf1309) (w 0x1144058a0f1bfa 0x223441189651e4e 0x17c064810501b6 0x11601c851b0152))))) (q (q (q (q (w 0x201408283350d41 0x2a601c805f0fc6 0x10ec3dc83e31b49 0x1eec4a78717198e) (w 0xeec1cd868b0d0e 0x400a064c3f51e7a 0x2fdc06480db8a7e 0x125c01186a11066)) (q (w 0x17c0098bfb08ba 0x8c5fd40c98072 0x3dc08280c881ef 0xe4336805f0152) (w 0x146c032842e8153 0x1bbc07b40658072 0xe40548839066a 0x284c34b87ba8193))) (q (q (w 0x168c2d8823b0ef6 0xe42a483951d4e 0x15fc247849710b6 0xcd4009883317ee) (w 0x181c3dc849717be 0x2fec41c8105049e 0x4c41980390a36 0x1fac5fd849701b6)) (q (w 0x2a403280c9103a 0x11401c851b0026 0x2fec0598bf680cb 0x114032883f1e4e) (w 0x26143dd40458026 0x1960578a0f0da6 0xe403985f71da5 0x4fc14a40a98026)))) (q (q (q (w 0x253c05780d68167 0x35e4a78fcb0193 0x301206dc0ed07e9 0x1b5c35d86610132) (w 0x146c0ab8bbc8133 0x83c0228fc50072 0x3de2c585ba81db 0x2fd40f485710689)) (q (w 0x1ac2ef80f719b6 0x1004262807f01ca 0x2f7c498835502a2 0x194c2c3825315aa) (w 0x19240d68467048e 0x41428d81990026 0x29c1278039123e 0x1dd44748fc500de))) (q (q (w 0x1fe02280ed01d6 0x3dc5bd845d01c9 0xd540a88401098a 0x2b541b58bdf1266) (w 0x91c329858704a6 0x29c082807f12ca 0x4c324851b00de 0x3f1401c891f0332)) (q (w 0x1142f4877511d2 0x23a2037c045162e 0x11603780451d4e 0x1be01c80a900bd) (w 0x333a03fcf250025 0x166a054c53d01a2 0x346007833f05ae 0x3963248c9500fe)))))) (q (q (q (q (q (w 0xea076cfa50026 0x3edc39b8467012e 0x3e9403780a901da 0x11429e80390a36) (w 0x3ab2054c0451eae 0x91c107863f1bea 0x44e0828ff881ef 0x16bc2338f5d0d41)) (q (w 0x19208fc0450e6e 0x1fac8098467020a 0x1bc08f881d10c6 0x3dc0768c791f4a) (w 0x14f401c851b0152 0x1960228f57008a 0x32cc315857b07f5 0x1fd46cb878480df))) (q (q (w 0x2fdc166806e8153 0x342037c0130c92 0x2e8c03740d18012 0x146c7d280d100ca) (w 0x196022853d0072 0x20147c886a5102d 0x3d02076c0731012 0x1146af40f7820a)) (q (w 0x11414c406580ca 0x1160228f5700ca 0x345412c89f31921 0x237c40b40658a2a) (w 0x1ff41fa88830ffa 0x1fbc75c87ae823f 0x396c03f412b82f6 0x91c2fe4139848e)))) (q (q (q (w 0x12545fd413f8026 0x92c65b868882d7 0x3bc14f88950a6a 0x140f982bf1156) (w 0x10443280130c92 0x3aac5de40ef808a 0xf347f38a2b026e 0x1a2c4c3894f087e)) (q (w 0x1ff408f81050d12 0x1454020886501de 0x3be00c83eb008a 0x172c0408f2f0e89) (w 0xa7c108824b132e 0xafc792853501e2 0x7cc4d08cdb013a 0x1400980390c92))) (q (q (w 0x27600c83eb008a 0x1f1c6e081050165 0xf4481b40b38ff6 0x1c0438783930256) (w 0x17143a287430d1e 0x47e1f580b30bbe 0x1a241e681370231 0x205469a90431d5a)) (q (w 0x4141f5878b0dee 0x30e41e8843e8233 0x1d143a1868f0e02 0x4642ef85c50257) (w 0x4fc0bd810502c2 0x14541a18535023e 0x3bc00c83eb008a 0x3dc3d74119813a))))) (q (q (q (q (w 0x135426b8f6308c2 0x5c46cc898e82e3 0x26642a085370e4a 0xfac059811f0266) (w 0x41408688148167 0x47e082812a821b 0x1cc44d1823f1625 0x1c9c09f8773010e)) (q (w 0x14dc3ff8803138e 0x21ac0f185c51532 0x41408685df023e 0x4641ea80b302f6) (w 0x11428a80410072 0x15fc2a4801907d6 0x4c0b5809d01de 0x13fc73a40ef808a))) (q (q (w 0x2b746a4845d1652 0x5dc43188c312aa 0x15c42ba81052026 0x20cc40e804b0fd6) (w 0x114020801301de 0x12e04e801907d6 0xe432480051bf5 0x16cc0f48992813b)) (q (w 0x283c461893f197a 0x2746408105055a 0x134c03c85df0ae2 0x14fc0888cdf19ce) (w 0x11402080390096 0x396c072404b8032 0xbcc15f87050476 0x4c324806518f2)))) (q (q (q (w 0x3edc0208c770a7a 0x196022804b1abe 0xde4072c17b0f5d 0x392077c2f31666) (w 0x39cc2ee892d136e 0xbcc0778737059a 0x1941ea8c790296 0x14f46af8c771f6e)) (q (w 0x4c32483eb0096 0x6402280410a2a 0x171c4dc8c048097 0x92c11d85df1012) (w 0x2db429a888112d6 0x19b47928ded0586 0x192415f81f3013a 0x220c41d88210026))) (q (q (w 0x215c2d7887b0082 0x2022032c0450a2a 0x2202072ca0f01b6 0x39415382ad07ca) (w 0x21ec03287ef1db6 0x3ea442b88830b5e 0x4c01c804b1042 0x6402280410a2a)) (q (w 0x6a409f878c8097 0x104622882f10a6 0x13fc281805680cb 0x33b4031891300b6) (w 0x25ac1398247132e 0x2db46f682c30422 0x192415f8a571e4a 0x7cc02085150026))))))) (q (q (q (q (q (q (w 0x12c217809d0686 0x14fc04e4057808a 0x1e1202bc04500ae 0x3f0a02dc8430272) (w 0x16c2d788330272 0x14f46af8fb70352 0x1dca02bc04b00ae 0x16f202dc067027e)) (q (w 0x1762031c51506de 0x171417287450496 0x1743c58aef060e 0x83c031824719da) (w 0xd0c29a816100b6 0x641f58057014e 0x114009804102d6 0x26da02ec04b0352))) (q (q (w 0x4cc4cc80670bbe 0x2bbc4db40639e72 0x4fc0a582f30f16 0x5ac03181a900b6) (w 0x15c05380650026 0x145402080190096 0x34068405b808a 0x1741ea805b00c7)) (q (w 0x65a02dc0450a2a 0x2ef421f813707a2 0x1d0c107868f0e02 0x5842e287ff0e8a) (w 0x15c05381050a6a 0x17600c83eb0096 0x3fc3318abf1fcd 0x1741ea87ff01c2)))) (q (q (q (w 0x16c3e7882d0bbe 0x152402b80a70032 0x12c0b580650afe 0x16e02285150026) (w 0x20cc7e1813f0e95 0x16e025804500b6 0x7a437d90270add 0x15c430e893f0e9a)) (q (w 0x134c03c85df055a 0x14fc0888cdf19ce 0x114020864900b6 0x12c02b80a7020a) (w 0x39ca02dc01907d6 0x1b1c39b865d163a 0x26dc50a85dd0bbe 0xf5463c814b05e6))) (q (q (w 0x14f46af8c771f6e 0x1454009864900b6 0x29c08280450082 0x6600c804b00ae) (w 0x215c2d7813f10f5 0x20ec14b831b1f52 0x11428a804b0032 0x11649d80128033)) (q (w 0x3f2025ce930025 0x11402bc0130362 0x640098d370032 0x6600c804b02de) (w 0x7cc15f825d053d 0x16e00c80130c92 0x4c16685ef1cdd 0x154446f405d8032))))) (q (q (q (q (w 0xdc40128ea280cb 0x1acc21e8cc1051e 0x1b3c31984dd028e 0xbcc4f18bad1b46) (w 0x7644ec4067855a 0x27600c833280f3 0xa1c130830710cd 0x91c70240d18032)) (q (w 0x12dc2058b1f0456 0x6429c89c11f4a 0xab45bd40e182de 0x134c640810501cb) (w 0x2b1c2de855b020e 0x194c1238d8b108a 0x16c17f803900e6 0x3f407086490032))) (q (q (w 0x3fe02e816f0026 0x12b40c38ba300f9 0x3845968fa50972 0x5bc00c85391382) (w 0x2eda03ec01301d2 0x44600c80e189f6 0x743bc87030259 0x3d344b9854703ba)) (q (w 0x25044d189431b46 0x32f4156810505e6 0x41c67384d31902 0x23a43dd803900e6) (w 0x394269411982de 0x323c082810719ce 0x16c01c80730c92 0x362c2de88f10ab6)))) (q (q (q (w 0x44402d81190476 0x42072c16f01fe 0x91c5ef8845159e 0x3940e085870ca6) (w 0x2bfc07f80e902de 0x1f432480190026 0x3c9a072c05d01fe 0x1f607280ff00fa)) (q (w 0x39640a8a5b0f15 0x5bc009894d01f9 0x3860b7801901c2 0x1fe1238e5900fd) (w 0x2bfc0b7801301fa 0x3aca07ec6490032 0x292c28f40ff97ce 0x132426c84c507c6))) (q (q (w 0x1f443bd846701fe 0x199c39b82f310b6 0xe4039816f18f2 0x1eec474807d1f6e) (w 0xcf42ce8f5702de 0x237477580f1073e 0x4c15f86f11e4a 0x640708aff00fa)) (q (w 0x1fc07e816f0c92 0x3f6324801915fe 0x3fe082817d0fd5 0x1cda033c46700cd) (w 0x19c43141118d52 0x46642d87d1100a 0x46401c811100e5 0x5bc3dd803900e6)))))) (q (q (q (q (q (w 0x6407f803b1f6e 0x3f403e803900e6 0x1f40aa816f01c2 0x2b2a070c07d1eae) (w 0x173c24b8bf70b4a 0x4c32485eb12da 0x24145fb40fd8032 0x5bc00c8a851e4a)) (q (w 0xd0c03141118026 0x18c08880e080c7 0x4c16680fc8223 0x21432640fd82de) (w 0x51c11d890b0d2e 0x8242b685bb028a 0xbcc42d87d10ef6 0x31e435085a31c8a))) (q (q (w 0x4c22e8bf71f6e 0x38407e87bb00c6 0x1cc08880ff00fa 0x2160b780190072) (w 0x214009801917f1 0x2b54037408581c2 0x3840428063048e 0x1f47ab807d02aa)) (q (w 0x2e52037c07d1abe 0x3f745cb407d8032 0x2754669807d0216 0x6401c864904ce) (w 0x27203ec16f0026 0x6417f808582ae 0x6ca04ec06f02de 0x177407940e18032)))) (q (q (q (w 0x1d5c21d861f07c6 0xab47a680f38e06 0x27464084d3020a 0x17c0b78019007a) (w 0x1bc070807d0072 0x1f61d78ade807b 0x1bc070803d1e4d 0x12e42eb403d80ba)) (q (w 0x19241308d67177a 0x176107816f0032 0x1ba04ec6231f6d 0xf601e8d5f00ba) (w 0x5bc01e8085116d 0x30e201ec06f0032 0x15c0b7405d92ae 0x4c0228d37007a))) (q (q (w 0xab45dc403d807a 0x3ea467384d319be 0x16c06e8105197a 0xdc01c80730082) (w 0x11600c803d0a2a 0x6402284951675 0x14ca022c03d0026 0x12342ce823b017e)) (q (w 0x35cc5f785b50b7a 0x31e463b82bf01d2 0x4c03a81c51f6e 0xf40208aff008a) (w 0x1146af86490032 0x2ee44f6871e80af 0x31dc17982ad1b46 0x4147db8c790e6e))))) (q (q (q (q (w 0x145400c805701ba 0xe4039803d0082 0x9e40094045808a 0x11601e8019008a) (w 0x114025c04b0079 0x29541a18068808b 0xf428a8039000a 0x117407940058032)) (q (w 0x327c15685331e9a 0x2f3c0b48aff09a6 0x24340208649006e 0x3740828013038a) (w 0x12c0228075000a 0x6401e85150182 0x12c03a80d10072 0x16022803d0032))) (q (q (w 0x2bfc24685a3145d 0xf424986490032 0x1fc3c240398026 0x16c7db8d5f0352) (w 0x6457f80050b5e 0xdc47540458c92 0x15e01e85150032 0x3f0c02b807f1abd)) (q (w 0x143248aff008a 0x4a45a140458032 0x3e5c051855b045e 0x91c03d85bd1b16) (w 0x42402bc533141a 0xdc5e78ce7193e 0x66402080130c92 0x145400c8075000a)))) (q (q (q (w 0x271202dc5ad007a 0x15c42ce85d30bba 0x91c2de85bb109a 0xbcc3c280698a66) (w 0x31dc0d482ad0072 0x16c7db8d5f18f2 0x10400281990b5e 0x19240228aff01ba)) (q (w 0xf428a80190172 0x2f3c64f805680b7 0x1040098649006e 0x145400c80050332) (w 0xe40344057807a 0x3f0c17980571abe 0x207440288652026 0x140cc80b900b6))) (q (q (w 0xf428a804100ea 0x192400c804515fe 0xf400c801304f2 0x10676b88968073) (w 0x424123830702f1 0x140cc8013006e 0x16b401e85150032 0x643248aff01a2)) (q (w 0x91c2718ccc808b 0x140cc80130666 0x24340228fc30032 0xf403a80050072) (w 0x1bda002c04b0032 0x1a62009c0810722 0x144304019800a 0xf650480728073)))))))) (q (q (q (w 0x1fec45682f31429 0x214c6b54045905a 0x120c2cc404b88ae 0x15e46f845700e6) (w 0xa5c0d28d6b0f3d 0x16e00288211076 0x2d32034c33b0efd 0x273c1e2406f800a)) (q (w 0x1b423882e280eb 0x1a1c38e852107ae 0x261436786d5071e 0x16b440887cd101a) (w 0x11cc238837480db 0xf1466b82fb0292 0x205c2ef84cf137e 0x20543f189c700da))) (w 0x202c40687cd0ffe 0x6d8a92 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,128655813328993),(1,1805962143481282566),(2,223),(5,1761313),(9,136350582898703),(10,167636614816232281719457502895606133460501026836783126),(11,11053721301619061488093166188639214806018325422102),(12,1499250),(17,14564114486),(21,126456320720923),(22,569510453373507818604376440864),(23,11141259399),(25,1414163272303001611),(26,284745856294081232413839851546),(27,1058472921126355058),(28,1892466),(29,15436529718),(30,12483182678),(32,206724829847640),(34,6369300612286909530330409959120922),(35,1013412182954844214),(37,76170628670440244565696535),(38,30829084315358019092299782),(39,396364601266274329),(41,96722699510154482982248480),(42,6511203194343999572902320936321046),(43,47525032856069703264229073831980171287),(44,139101644275869),(45,1013429775811428385),(46,3209985700643714891790),(47,14362787926),(48,4746383463504526401794694638403639),(49,1925315),(50,299610809352798466244438581280),(51,170161290062386625613588299056110062796822),(52,68010121102119611491106832),(53,1135030264285593633),(54,337598493987684421616323213878002341855264),(55,1892535),(56,6368961373795884011951493940174897),(57,14362820694),(58,5111781306087595714768416803127322),(59,12618117929805699014681),(60,4543735175809403536546901261418630),(62,6287799547125243822427182406631458),(65,309514329630174497402702463008),(70,121510666362994),(71,9113745541726030536793),(75,41210408780411558971014724227671973920),(76,71947000857817277339220382600986361878),(77,1116976275706552375),(78,1927667097238200399),(79,1040451375119589511),(80,8296436495377361965758123587502114),(82,139103255109665),(83,12214255649),(84,708171222421128775677394935840),(85,1121522766153703624),(86,1349331213576586159108473548230447996395003926),(87,1042382087327481035551121268758),(88,19109437506878732317551123123868475414),(89,12656157502500991103093832069792875865355885443823409033764896),(91,53337808894540999463727531619107684367),(93,9187586561774139834562),(94,916177787583101432530488442964),(97,1581235),(98,8671014673466661724354),(100,8539508527287539113596986302324758),(102,1892567),(105,614085967227491216494776737824),(106,8486502173637977514081),(107,69955653855569445169670854628402978838),(108,36574249060222102464053273),(109,71031291376491936853975072),(113,1035951072483262497),(114,5030498138926170159213951238488078),(115,47521746761534239977301491585189609490),(117,1008911882129981473),(118,5111781306087596138159010994724922),(119,306284372701349540659086563992056210128922),(123,34759975017706603835482144),(127,71032472414033342697758743),(131,1117021365481447511),(134,614084152805446904242982281248),(137,11437499287489785290790),(138,3122240456195116056904715727660354541403062278),(139,135254360121479),(144,1112517216568737962),(146,1581239),(147,7784922363703542857742),(152,557134680053386916845965181064),(153,119859250954267),(160,614089292142457112030073479232),(161,38884340917427581238689006064270499872),(166,222846737750257574251306500102),(170,126458871152673),(174,123709756563642),(175,105563317452833),(177,1139532766213857466),(178,1013416029835419671),(182,309521584070576445756839034909),(185,309521584070535900715809177632),(187,1135043453391888462),(189,123707273224246),(198,41209962542629993053226413617454514202),(199,255042247670909129261018431505),(205,1139539913844932722),(208,9335106463464256446557),(209,105562914955297),(211,4464575984432851640345),(213,9335110974217756622962),(227,1053962170041901149),(234,557138609431280603302462718096),(235,8634085138928023609435),(243,1819509227992186914),(245,1751932692922064902),(246,1751930493898776586),(247,1324114368224616454),(252,8671005645374336647302),(261,1342130966025822218),(265,1035945574924869696),(269,1067481220227973290),(272,581901339742054953806261911578),(281,96768163667983),(294,299616552599018869327990562838),(297,127005405356167),(298,1378164161762451474),(302,12282388594),(304,12550824050),(309,117578587760863920963895313),(325,129362183934674533876162586),(329,37783396492986988307603485),(330,3394610782210772647958),(343,123617129618052973334986786),(348,114852565094406981989965883),(350,119859249913883),(353,127005942538416),(354,5050929127631993471222731243012210),(372,139103993348314),(386,1121523866068074662),(391,5030513005693318415500894854709274),(394,337597330710339236539262759284722513477661),(401,9150643526327190954077),(403,69823768112991732306780275),(413,1013428126678753425),(420,1805998431794724936),(428,981886985562406939),(435,8560329705973458714759),(438,9335169520462686912706),(444,299616248522722925113529073690),(446,1135033564565086301),(449,37782621648653506423570461),(454,26599578120807475608526870),(465,128656552321162),(479,7626485623293390492850671692644386),(482,414381198799011866),(502,1121530463204991160),(505,8701777671066249073455387914797079),(506,10552596058884471709728),(514,120410953375858),(516,571995401502796124848812802183),(518,981902380739747986),(520,15436824666),(523,9187491980682326179997),(528,2066283055127843782678),(532,511825889608668849075781676435295168954422),(535,15503646784),(537,8671010166568365080690),(540,1414166021082071069),(544,1139537164663242968),(545,8080642294216836841666),(546,69823546729544850863652978),(555,123705259122711),(560,14942407690241203429452),(581,1121523315909501042),(590,74961702850856956573515928),(591,157235464634394),(601,107215269888033),(617,16644915320),(621,8523395679382079324310),(625,792721505616273543),(627,517249969361716922252418954640481151582236),(629,1013431426891710658),(630,8302021228153206439969),(635,16980336845),(640,1540279456911450134),(667,194620672491619),(668,129208120270962),(669,37783396492984790827851801),(670,15436898419),(671,15705333875),(677,12618009843414642122777),(686,106115422830706),(694,2213875024315052933142),(697,1621353597059530792),(705,4612203968122623287321),(706,8301904116418267545624),(712,15436283928),(715,123709487775768),(719,1639370194860736556),(736,5111781294601472406989464989786182),(740,13651113095329869389874),(742,100065222246415),(744,135804921208946),(753,106115489833105),(755,4766915968432169989640401739473011),(756,1117015865776078881),(759,16712114290),(760,1013409982253522998),(762,981884784526180375),(768,16712130674),(772,16577781874),(773,16577650802),(774,16577388658),(776,3210102802481504583706),(778,9150697576126098096243),(786,1032516346314112931077443518523),(800,76473671845176427259707506),(808,1769933346462318598),(809,15503794321),(810,1747451633954258978),(811,1823976541990764550),(812,1841990940500246534),(814,3449143),(815,3514655),(816,3547451),(817,104878779481598909382877239),(819,8486511197882950475808),(820,136351992373368),(825,864793393506025505),(827,3449113),(828,3514649),(830,11409694859),(831,76169189644257962249576526),(835,3383583),(839,3547423),(840,1769969632091111458),(841,4237620758467613838740568924691081802153418784),(844,14899667058),(845,139103321989273),(851,3689569515315591921680),(856,3209985700644520198170),(857,3383607),(859,2066283061724913516558),(865,3383611),(866,3416379),(869,14020088512500852293692),(875,3547457),(876,16980345011),(878,222108463185998),(881,1824012830304206920),(882,1837523629186318408),(883,1121520016971808928),(887,396364601266462752),(889,3187027),(891,136349106503695),(893,3383639),(896,3514711),(899,16712130787),(901,554655172902083275096796045326),(902,105563317993505),(903,3514715),(906,16577749175),(910,3514721),(911,119859250315291),(913,124804368777350),(918,1013431976714485814),(919,1597547),(920,36573216069578322816008206),(923,16644882552),(927,3416435),(928,3449203),(931,4464548962835624288288),(932,126034796857414182844719159),(933,105563585888289),(935,26297162198471876909645838),(936,1013430325702033561),(940,20106885878558996534003890481518559254),(943,3416445),(948,3383667),(949,123623216985037856403734538),(950,1747451636638908488),(951,4427745561524495286344),(955,15975628001108501463062),(956,1842004685469474822),(961,4021867635813772754988),(964,4766915968734585979564082393727114),(979,14315123814493904920648),(986,14942425704640249831496),(987,1139539913039618242),(1001,309521584070576447957741568032),(1006,999899733798363233),(1020,15053106169082507141192),(1027,106390084357094681826557981),(1045,71284395073505132211378290059744043040),(1048,1747451637511389201),(1054,106113408614416),(1060,3247018813574862864410),(1061,1116978477548396571),(1064,6490995069910369124448569723273248),(1072,15503966322),(1080,1058472918575620231),(1087,477898052143236709364678213654),(1093,139103322202307),(1108,16711925874),(1111,2629919),(1114,1396163716999209010),(1115,105563586183201),(1117,2398328957551801221134),(1119,3449209),(1120,3088705),(1123,977399330331181209),(1124,3247018815222586720270),(1126,11585118278275161350194),(1130,15839617219),(1133,129205166981262),(1135,10551947485560669921312),(1138,1288079525166710798),(1140,123158188392481),(1143,11437526296992653131814),(1145,11806479192865622130736),(1148,37782510824073876493189162),(1150,8154325639884241059904),(1151,16980467944),(1152,123709823869088),(1153,127558852821175),(1155,10469826588),(1157,2398346971950310670350),(1160,309521584070576447957808676896),(1163,15503966423),(1165,9866182799),(1167,14362001441),(1172,2580767),(1176,864771402066083904),(1178,837749804301860922),(1179,1139534415615557826),(1181,12953297049),(1182,139103322202272),(1183,36574286156372784414244886),(1184,36574286084320138514333728),(1189,2810167),(1190,16980467857),(1191,3449175),(1192,579412155650027063224675123222),(1193,3247018808625516986390),(1196,7932964726946336424000),(1197,819735405792378934),(1198,126456051654710),(1200,1139532216458084546),(1201,9150593984536427307062),(1202,9150593972441799458873),(1203,129205636964539),(1209,29319845722916825407553568),(1214,9113745542284175786150),(1215,12953551032),(1217,1860034480363323414),(1218,96723400680084068257685536),(1219,3416411),(1221,13023797680640209903648),(1223,12765664863547799822362),(1224,1933457),(1228,1135012671697158205),(1229,9298023790046486437952),(1230,1139540463198052466),(1233,2398328957551801188366),(1234,15436316700),(1237,1008926173768187931),(1241,1135030266030686301),(1242,860209),(1246,37783211994006760236449824),(1247,37783211921949166198521888),(1248,129208120131698),(1251,9150449853955188408377),(1259,126035128903319903525101618),(1262,9150639008432972570679),(1264,13651153631026661179442),(1265,96718677800160054364004384),(1271,135797739798606),(1273,129207784136843),(1277,139103993348266),(1284,1761394),(1285,37782326473739374294351901),(1287,309519768837001462063827255318),(1288,1135035759427559515),(1291,15839584457),(1293,122060489121946),(1296,8670834484396086411328),(1298,1013431976714739923),(1300,13872496542762007986201),(1303,136355281420488),(1306,6973589919925296857224),(1308,579423041886100378984556101747),(1309,12953452704),(1310,71031550081317865295757426),(1311,9298167937122211668057),(1315,1139544861244612796),(1316,9076798001593970139286),(1320,986406526230118514),(1326,1013431975707672733),(1327,2028466290842674116885172300431366),(1330,8634076146574324023500),(1331,11806479192865420607517),(1335,1013431974969606304),(1337,16443203754),(1341,122058676764705),(1345,36574249208860685067837495),(1350,1917123),(1351,2066283061724913549334),(1352,3247018808627060539418),(1357,37782916774043986778521632),(1360,36574286156377732552253472),(1366,123709958094937),(1367,74357424408491479600349384),(1369,1441187618846343197),(1370,1288077325875019802),(1372,36574249204354882725953561),(1373,4503237210804313755287719671758870),(1382,581901340000777810078749704306),(1387,11585393033590585540658),(1390,614076294640027436117242904608),(1392,36573843362462369485094944),(1393,1058472920589344882),(1395,123709958037664),(1400,123709823869144),(1404,16712040679),(1407,16510378098),(1408,136905574113496),(1410,1135035759427330109),(1414,14698602610),(1415,138554170474700),(1419,128657894408225),(1424,136904701657302),(1425,129205166858375),(1426,8707408186728694349856),(1429,916151799441142539984130727986),(1432,1135044011000389853),(1433,37783396492986989851140125),(1434,123709823868961),(1435,16711999710),(1437,136904701575282),(1441,873795096142897298),(1444,1540297598853333017),(1448,3874275662226704924706),(1453,579423041849184339849221587059),(1455,16980467932),(1456,11806461178467179749408),(1461,684613669787197518),(1463,3357676757270472687638),(1466,309521584070553915114050027549),(1468,8486340029207381065789),(1469,4990044759108075033841701747089430),(1470,9335110970919355957363),(1472,127008761372873),(1473,8523382168583801094294),(1477,111838699131638170830815282),(1479,7626810007714493832351594782195768),(1480,15570837649),(1486,846853145309220565352855535686),(1489,129207784661197),(1490,106115221364881),(1491,135255098335346),(1492,309521584070553915114385768480),(1494,299610809352780439751368302624),(1495,16711901399),(1497,1819510327235371014),(1499,139102986150002),(1500,37782289463144991978422294),(1501,8523395679932774531207),(1502,12550750362),(1503,76473634947177533052436681),(1504,11437526309087280939033),(1506,1855518784363036704),(1507,777502511240898437642916806682),(1509,1013430876867403933),(1510,66195551420748845068066905),(1511,138554170466505),(1513,6288161063098433647891450694131762),(1519,995415927595483293),(1520,3911160127781303812106),(1529,1121515618656944322),(1531,1121515617918664857),(1533,16711999704),(1534,136905708208329),(1536,11806479192865622130720),(1538,11806479192865622065184),(1545,123709957054553),(1546,999919526887243932),(1549,75264155229773255257055264),(1551,1067475172176052429),(1552,97024930938033243708383254),(1553,1013431976378761369),(1554,9150593986729276547159),(1556,1121523865061097589),(1557,8191340768109532520602),(1560,972865490711134344),(1563,96723215973969593341706272),(1564,1288077325875019790),(1566,1139537714217492667),(1567,138554170474699),(1568,1139539912905294018),(1572,16980467888),(1574,1711498158918238268),(1577,15827824379233628250182),(1578,309521584070535900715876286496),(1579,1022419930287661190),(1589,1044956624149086402),(1593,16711925943),(1595,16913318012),(1596,15436562490),(1600,15704965174),(1601,12550619275),(1604,4612122915974116933661),(1607,100065222598710),(1608,129205167079578),(1612,139103322177696),(1619,1116998272919207993),(1622,11437499272096421175334),(1630,15704997946),(1632,1540279456911474743),(1634,102265051004955),(1637,3209985700644520198158),(1640,873801694353686698),(1644,8191340768108727459987),(1647,16913350780),(1649,12550873258),(1651,15705047104),(1652,123157785739322),(1659,8634076146023963771018),(1660,1134986279256711183),(1661,118209782366343),(1662,3394610782212584636438),(1663,127008761372807),(1665,1116971880478941263),(1670,12618608874393092939858),(1674,1058470171877269642),(1677,9150404801458388541468),(1678,873801143523885190),(1685,8670969634721742692491),(1689,1013431976446140561),(1690,1288072926284922897),(1692,139104597401788),(1693,139104932954332),(1694,4611951758295341178902),(1701,9150422813659485626426),(1702,9150404799260976144438),(1703,1117015863091470423),(1704,1117015867252736089),(1709,4611951758295341178894),(1711,1917158),(1716,123709756276893),(1717,1013431974969450649),(1720,1139531115671339196),(1722,1008925627905581208),(1723,1135026959375114318),(1727,138553498665084),(1729,1134986279256858703),(1730,138548129792097),(1731,85771571437596),(1732,130305752514731),(1733,128655344140454),(1737,1008926176184057889),(1738,126453501517839),(1741,136905708339389),(1743,114852565094406981922807837),(1745,2398346976348357214230),(1750,1013430877135913114),(1752,85221816000646),(1760,9150566931049000927325),(1765,9150548930945954291766),(1770,11409694862),(1771,123158187851809),(1773,37782289463144991978422286),(1786,8080547705428643233947),(1788,1013416031379914905),(1790,11437499272096421175318),(1791,139100771729562),(1798,1053947873035296801),(1803,1053965470992777249),(1807,9335174026810556432462),(1809,11811512359),(1811,117657945169943),(1814,2398342468350481932302),(1816,117659959230487),(1825,1621353597059670056),(1826,129207314784426),(1827,126456052449450),(1839,11585690287660746784818),(1844,871585959133831136440144814112),(1847,136905574113464),(1852,1013430877135978650),(1859,123709756547229),(1860,139103993151675),(1861,12953551001),(1864,1581216),(1866,1581089),(1872,3288653839),(1873,2028471242300489109506482273075206),(1878,15772115098),(1881,12987052816778924843040),(1887,15704719384),(1894,71331087906225955992436768),(1901,981902378725490711),(1903,119857237680263),(1918,139104932913357),(1922,1288061931168702478),(1925,9150593986187843231944),(1934,1117012566838542363),(1936,106394622395774242019573792),(1939,15705309280),(1941,5821665632541562634455208732065824),(1953,8080547706528893108379),(1960,1044946726463865003),(1963,15436873824),(1964,11585046203638290464813),(1965,5608458783280471924752),(1969,8043618171438351753274),(1977,9335110970367250391098),(1981,105563586428961),(1990,8634076146022420242579),(1992,9150593984536695742522),(1993,36574249186331140179812377),(1994,128657893703713),(1996,284752808613717738307371589654),(2000,292766964819116057),(2004,15705260122),(2005,36574286205931623916429337),(2007,121510666264731),(2010,9335169515515353694236),(2011,15436611648),(2013,12953518237),(2018,123158188490785),(2034,1400667868462891030),(2041,16711999683),(2042,16980385997),(2046,15839289450),(2050,3357676757270472687630),(2052,9335151500016058122428),(2055,10552519497145680920598),(2057,1116998272918601785),(2063,139104060137642),(2064,139103993348283),(2072,284752808613717738307371589657),(2073,8302034753247350628509),(2077,1121532112740901034),(2083,123158188458017),(2088,129758144512187)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577049 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x223426983230789 0x1fe2648b5e80f7 0x28e0a58085878a 0x7b41f180892009) (w 0x23c52f87a708aa 0x404039845d08e6 0x1ac403080f101f6 0x93c15684cb151e)) (q (w 0x1f6c4498c81078a 0x52c2d680a31e4e 0x2146734061800a 0x1b40a5807b00c2) (w 0x7ec03e406180de 0x1b5435c8321195a 0xde454782ef07e6 0x22643fe824f055a))) (q (q (w 0x52c1e284cf0fc2 0x1f6179837880f7 0x52c03d888f0fe2 0x21626783c480f7) (w 0x1ec047c823105e 0x1b40a5806100ea 0xb0a030c54900de 0x1d3a036c247057e)) (q (w 0x41433184ab079e 0xfac0a5806d014e 0x29ec82380eb0bd2 0x14030800b123e) (w 0x1ee5be8b5e80c3 0x187430f87291c85 0x8f411f88bf0d22 0x21c69a89a30d16)))) (q (q (q (w 0x3eac039833b0ee6 0x200c6b5879308ae 0x28e00287cd101a 0x28c3d88f6316e9) (w 0x271c03d88170bbe 0x1ffc40a88110fc6 0x1842d685491006 0x1ec26940a380de)) (q (w 0x235403d40b9909e 0x35ac3d240bf8b42 0x32044ee80d90286 0x16b405c80bf108e) (w 0xf3c25440b9800a 0x1c3c6b588e51b82 0x160c36487a90cbe 0x20b43fd88ad008a))) (q (q (w 0x2fe002814b109e 0xfc43b3868f01cd 0x1ebc05980ef1b3e 0xab40bd87cb0ffa) (w 0x2ce0a585ad056e 0x1ff43d780b71bb5 0x26641bc831d0f96 0xbcc02540c18296)) (q (w 0x5ec1278379151e 0x52c2d680b30182 0x1eca025c005017e 0x36414987951ad6) (w 0x12c40d87e5105e 0x28c0a580b9017e 0x14030854900de 0x1b4541895a8097))))) (q (q (q (q (w 0x340078803109e 0x29bc24e84c90012 0x29ec12386530a5e 0x12c0cc800b123e) (w 0x1ca004c00500c2 0x1f8c504800d81a6 0xf12007c0090032 0x240cd8f270342)) (q (w 0x1ff2025c00f0296 0x28fa030c7f1010a 0x226444787591412 0x28e082803c810b) (w 0x52c0518bb90109 0x1d4030808f055a 0x64007814b0096 0x1a1c02b400f8012))) (q (q (w 0xbc45598da30d9e 0x14145db404b8296 0x12e65e804b0f86 0x115c05b8d6b0f85) (w 0x21441798bb91bb6 0x27740a5804b19be 0x32f43ed88471902 0x64007803719ce)) (q (w 0x3e00280090b5a 0x2bfc7068a6f1111 0x140cc86090336 0x10340658c308097) (w 0xd4457180431382 0xfc065811a80af 0x2e9c7858135025e 0x14e402b89c101d2)))) (q (q (q (w 0x66430490471c2e 0xd5201fc8b70016 0x29745e7884715ce 0x64025803f006e) (w 0x66453d88b7048e 0x142d68009001e 0x1ef426d80588013 0x10e40788edb03d2)) (q (w 0x1acc3618dfd195a 0x93c41d89850d9e 0x3e00287ef055a 0xaf43bc87f909cd) (w 0xde41bd841d0ebe 0x25044df86d10202 0x278c50782f31542 0xab400788830bbe))) (q (q (w 0x21e43ea806f0fde 0x364a007c8811012 0x19c01e403f80b6 0x220c00c87ef0146) (w 0x3c01b819b10ee 0x20847d48881007e 0x243ea88791012 0x1fac4f188648013)) (q (w 0x3e40e880510c6 0xc3c11d82470319 0x1bc00488050e3e 0x186a01bc00510c2) (w 0x8ec2b88c051182 0xf62ef85bb0b6a 0x22fc60289b50c35 0x18dc3b387630dae)))))) (q (q (q (q (q (w 0x177c179803d0b3a 0x375c6b5874a807b 0xfe002815f1066 0x1d22004c009006e) (w 0x237c35886890c32 0xf2c485403781ee 0x14dc05e404b85e6 0x15cc3da872a80af)) (q (w 0x38b47da8b5e80b7 0x361a033c78b0dee 0xbb4178864709f6 0x285c02c40758b42) (w 0x140b18f051b0e 0xde40c5828c810b 0x23e2e6824f055a 0x212051c1010cad))) (q (q (w 0x1b3c34386b3011e 0x19c2d08075063e 0x21627d8b5e80cf 0x21643c080870e16) (w 0x8ec674806f00ce 0x19e00485a10b76 0x1bd43b5872500ad 0xd2437286e303ca)) (q (w 0x51c26c85450f06 0x1b2c31b83d307ae 0x1a1c3b4875f0326 0x177c60286cf0da2) (w 0x12a047cd8505e6 0x173467c807d0316 0x28a025cd03011e 0x1b0c019808f828a)))) (q (q (q (w 0x1f450782f30dba 0x404c43286cf049e 0x1f44431800f0fd6 0x2425085490096) (w 0x197c0f6826a8097 0x8f403886c90caa 0x195c35140a3847e 0x2e608080b38416)) (q (w 0x5140518a0f11f2 0x93c11e80e5028e 0x1fec3c586f7115a 0x256a051c8970fbe) (w 0xd942038bdf1a56 0x183c22c8bbb08aa 0x323a05ec0050fd2 0x1ed40f340bf80de))) (q (q (w 0x8141bd81df042e 0x23e462a89bf0a86 0x2fc12782ad1542 0x28c6c182f30bbe) (w 0x1bc67480670096 0x51c04740bf8afe 0x219403e8a0f0dba 0x2fc3e887eb2026)) (q (w 0x15fc2a4804b0146 0x12e0338ce900de 0x10741bd875f09cd 0x26fc550808f8da2) (w 0x93c4f18d5b18aa 0x259404382f30bbe 0x21643c0888f0fe2 0x19c0258885111a))))) (q (q (q (q (w 0x1bc00484a119d2 0x285c4b08b5e8097 0x15a033c8030b42 0x1b8c3b687250de6) (w 0x187c1e983d708e2 0x1b4c21b8769117e 0x1524190800d0d9e 0x201440680090942)) (q (w 0x28e40a85df1016 0x2e0c20384e31269 0xbf40e0814d0092 0x205c3e684a11332) (w 0x81402d4049826e 0x31544df8aa108e6 0x12424f405b8bbe 0x3ec08080f50f26))) (q (q (w 0x22fc49f868b01e2 0x1a9c10281fb0c3a 0x8ec3e6880d012a 0x3402d881705f6) (w 0x19c40b85df0146 0x20543f189c71016 0x15fc2a4880d100a 0x36025806f0012)) (q (w 0x14dc39283d70f69 0x132426083e30b96 0x1e0a024c0050afe 0x2a6c20f821d07ae) (w 0xf4c02489730c72 0x1b0c3b4875f05aa 0xd436786d1026e 0xbcc127857f180a)))) (q (q (q (w 0x88c024863a806b 0x1b0c35387410eba 0x15fc10080710d8e 0x12609b82f3049e) (w 0x23e450782170171 0x15fc0a381450092 0x127a024c035049e 0x12402286c90cbe)) (q (w 0x1fec45687df112e 0x1bd402b404590c6 0x1ed41a484670e4a 0xf4c1eb84d90852) (w 0x1da43af88bf0d96 0x1fcc36786d10da6 0x10a475940498bbe 0x3c405e807312c6))) (q (q (w 0x4f43d783cb032a 0x1c7445f82d907ae 0x1d943b1868f0cc2 0x88c10b86370ece) (w 0x301460082010d4e 0x1ff417985df0092 0x15243f987cb0046 0x30aa024c57f0942)) (q (w 0x15e0028d2b0f12 0x4dc45d8233178d 0x1f2426d8bdf00ae 0x10e40f480f100e6) (w 0x1b0c4778dfd116a 0x93c19086cf0d66 0x28e0028853055a 0x11641b28bdf00ad))))))) (q (q (q (q (q (q (w 0x183c1e586b701e2 0xf5c1df8b8f08ba 0x7ec65686b30e9a 0x152417786a7040a) (w 0x1f84156824f012a 0x1f2409b88531132 0x79a02bc005027a 0x840fd82170cae)) (q (w 0x1b0c4778dfd05aa 0x15c5b086cf0d66 0xab41278147028a 0x2ca010c8990fc2) (w 0x1b140c98bc70112 0x32b435c86b50cbe 0x3ec08086a703f6 0x841bc8a8f05de))) (q (q (w 0x15fc3f088990146 0xab41278247012a 0x150c32c87f88043 0x5140ef810108e6) (w 0x315455089bf028e 0x177c03e88f9141e 0xab4010805785e6 0x25340228049049e)) (q (w 0x1bc0258095001a 0x3a8a010c5490012 0x4044f0847309ba 0x1da462a89bf028e) (w 0x93c179807d141e 0x404c0bb88650d9e 0x216c3e8800f0fd6 0x2542a480450042)))) (q (q (q (w 0x1bc025800d129a 0x4f404740218012 0x278c62a8aa1137e 0x259417985df00fa) (w 0x2214446888f0fe2 0x12c006894d0042 0x3600484a100de 0x8600281630355)) (q (w 0x7ac08181271381 0x140068860808b 0x126002864a801b 0x2ba025c105141d) (w 0x4dc4244089820a 0x1cc23381051576 0x2421787e5019a 0x3440e8823105a))) (q (q (w 0x101c498408f800a 0x231c4ac840908aa 0x256002881b0c1e 0x50404a874700e5) (w 0xe6c1cf842f0fca 0x208c4168009011e 0x2a42047c00d103a 0xf1c1e5876d008a)) (q (w 0x262c75983d309b2 0x119c21787e507ae 0x84219882f00e6 0x1f3c40d8009011e) (w 0x208c41687ff104a 0x356a006c00d103a 0x194c3e388ad0dee 0x8627584f109de))))) (q (q (q (q (w 0x1ff43e4813d06f1 0x1b443af86cb102e 0x26642de823b063e 0x13ac27884ef0aee) (w 0x35ac3e340458992 0x22b42c18d3d0f52 0x414127802116be 0x1cc0ae88150ff6)) (q (w 0x3a8c4c14021800a 0xf44367846b09ca 0x31544df813b0116 0x1ec43988b611b46) (w 0x4143e6880d1332 0x39e2045c8170bbe 0x1a2c1f18ab5026e 0x352c3c980890a76))) (q (q (w 0x57440b808b1ad6 0x1f8c4e38067000a 0x840228073100a 0x340ae806f019a) (w 0x1edc29440678012 0x1f22045c00502ba 0x12e3d78d1b0096 0x12c09e83790e59)) (q (w 0x1702025c0051332 0x283c665886507a2 0x17c46538e27049e 0x19c045804b1ad6) (w 0x3340398021008a 0x1bc004800d02ba 0x1eca010c039000a 0x13c447e80459a7a)))) (q (q (q (w 0x2c2025c51d0942 0x20b43ca8ca708de 0x20ba033c7e5020a 0x5740458d6b008a) (w 0x1ffc3f2824f0096 0x1cc0828067000a 0x2421787e5019a 0x8440e87ff001a)) (q (w 0xae4035400d8072 0x411a010c4c9014a 0x11600688e900da 0x85c0f383b708c1) (w 0x1b2c16a86370c3e 0xbcc2ef88f3040a 0x845af806b171e 0x1b143af86cf0e9a))) (q (q (w 0x93c45a86b50d66 0x247c02280a712ca 0x1f5c00585e901d6 0x218400681ad110a) (w 0x13c459a4021800a 0x840ae84ed008b 0x1402010c00d0012 0x167431a875d0df6)) (q (w 0x29c08282470b72 0x20bc2ef8577085e 0x206c2648bdf09f6 0x247c411846711d2) (w 0x28d2025c81d0016 0x179c0c180cb0086 0x68c0a880df0982 0x23a4823800b0332)))))) (q (q (q (q (q (w 0x20b4339804b1046 0x14004800d0042 0x11433940438072 0x3401080090086) (w 0x860028c14801b 0x10e6408107012d 0xab45d4404580e6 0x266464084d319be)) (q (w 0x32f40228b8112c2 0x84264800d0a7e 0x240a010c06f0012 0x32f2022c53f0aee) (w 0x2e0402280730086 0x2a345ef800d0a7e 0x2c5c00680090042 0x110c5324021801a))) (q (q (w 0x2e04002816309ee 0x119c04b40438a7e 0x15c66f404580e6 0x93c15680450086) (w 0x3c9c65e806f1902 0x84006800909a6 0x34673800d162e 0x116233803c8043)) (q (w 0x1ca010c0210071 0x14294404b94a2 0x13c425984ea80af 0x2449e8b35179e) (w 0x19e0cc8021001a 0x13bc5e78a8d09d5 0x1ae00680210012 0x10c5328a251471)))) (q (q (q (w 0x84006800909ee 0x1f0a036c00500d6 0x177c368813d13ae 0x337c1278b6106f2) (w 0x26642698cbd1902 0x1b6037800d00da 0x28e2045cc210639 0x10c5238a650856)) (q (w 0x337a021c00509ee 0xbb40218cbd141e 0x35ac65384570116 0x84004806d0be2) (w 0x14035806f001a 0x12fc09b807c8087 0x222c42787e910a6 0x10c1a0833f1006))) (q (q (w 0x1bc010800900d6 0x339c0028861000a 0x2012004c067001a 0x1d401640219ee6) (w 0x312411d82471eae 0x14f44fd820905d2 0xba404280210012 0x246af80090a7a)) (q (w 0x35430981168043 0x2574007402d800a 0x119c36b8073005a 0x26fc4888767055a) (w 0xbcc39b85df0d96 0x1ca021cc7918ee 0x31dc7ab802d008a 0xab402d402d98f2))))) (q (q (q (q (w 0x16bc44887f5006a 0x1acc477404585e6 0x2b74367824f0a9e 0x114007885d0fd6) (w 0xbcc021837d005a 0x31dc39b8f570bbe 0x357c010800918f2 0x2439b40218012)) (q (w 0x1f046b587a2805b 0x31042204043800a 0x242d08ff511aa 0x2463b80050042) (w 0x10e4218042808b 0x11602280091abd 0x164202dc00918f1 0x304c4df4067856e))) (q (q (w 0xbcc2ef806702e6 0x2ab401e4067800a 0x18e4035c4c9000a 0x177c60286d10ebe) (w 0x216c5f0406d85e6 0xb646ca8051042e 0x1a3c330802b0326 0x14c431b81cf0ece)) (q (w 0xf42dd845d0b3a 0xad417985df0afe 0x19c03680050476 0x24010804500b6) (w 0x16bc419403d805a 0x59c6b5804300db 0x26fa03ac005023a 0x19c03a803d00d6)))) (q (q (q (w 0xb42ef805b05e6 0x357c02280210012 0x247db40218012 0xa8a010c021005b) (w 0xf6002860d0fba 0xadc01e810f0f35 0x414025403d854e 0x2efc517404581e2)) (q (w 0x19e12e8cfa8097 0x101400285a10095 0x35ac3cd404b8c16 0x1102035c0050f72) (w 0x2345af407d800a 0x257480940859abe 0x119c592808b855a 0x3d5c2d0808500e6))) (q (q (w 0x2401080191abe 0x23fc1c2836c810b 0x16847fe899d00fa 0x2146af807d8afe) (w 0x2439b80210012 0x152042c00918ee 0x3b340394055826e 0x168403e8f570096)) (q (w 0x1cdc6af80190116 0x31dc01080850012 0x19c06a404b8012 0x1b440074085800a) (w 0xbcc30580850c4a 0x52c1e287370042 0x241be805b0822 0x352007c04b0c62)))))))) (q (q (q (q (q (q (q (w 0x119c3f58083007a 0xf140078073175a 0x1cdc179802106fa 0x10440a5804b0c62) (w 0x3e002805b0012 0x115c0218075120d 0xc35782551f42 0x78405a8051016e)) (q (w 0x6c36188cd05b2 0x30046ed8bb90d9e 0x3c7ab86990116 0x1cdc2bf84110296) (w 0xbcc01080091abe 0xe002805b0096 0x1bec5ce86f31061 0x25042a686cf0bca))) (q (q (w 0xf43bd8ae11802 0x1cc333885d10b6 0x1f745e6802f00ce 0x3d5c25082f301aa) (w 0x1546d1400f800a 0x2c3403980ff08ce 0x3d5c007808b1802 0x12c001873705e6)) (q (w 0x14004802100b6 0x1e6a007c0091abe 0x13046ca83e31692 0x35a403a84f10392) (w 0x368c0ca81370056 0x1cc34386fb01fe 0x22c6008b0d0d9e 0xbcc00487370d32)))) (q (q (q (w 0x84001805b0096 0x246af8005001e 0x29245664003805a 0x3e002860b080a) (w 0xc0d680091ead 0xfc2d780428037 0x2400d81a5033e 0xe0048fb70006)) (q (w 0x262f782cd07d9 0x2cda00dc00518e5 0x307c57c4021800a 0xd442428444805b) (w 0x11ec557403d869e 0x2ff201fc00507f2 0xb4162404b890a 0xf4202860115fe))) (q (q (w 0x594298402d800a 0x774026403d800a 0x14699404d83fa 0x1560e8875080a3) (w 0x37f40a2804d0521 0x1b8c5d9404d849e 0xf9c1b880250762 0x2324020843d0a42)) (q (w 0xa442e1861a80b7 0x362c2de81e90ae2 0x232434588bf0cba 0x19e23381051872) (w 0x19e438e81151e41 0xbb435c801f0bc6 0x26c4a88291015a 0x24ec10481e90f36))))) (q (q (q (q (w 0x1f446628235046e 0x19c2d6808110b6 0x93c269800108ce 0x414122887f028e) (w 0x665e81251902 0xac41988df90b09 0x3a1c6624067854e 0x161203acf9907a2)) (q (w 0x11bc176832f03a2 0x1b14104807505aa 0x37f404086b5046a 0x479380671996) (w 0x414122887f027a 0x134c65e8c81049e 0x1eba000c4a1024a 0x312441e87fd02da))) (q (q (w 0x1fec4b1824507b6 0x1d628e81250fd6 0x1c5c08981fd00b5 0x1a1c45f865d129e) (w 0x41461c86b70d16 0x3f94148405b849e 0x2aea00ec01d003e 0x8d409b855f1ea2)) (q (w 0x914325887f046e 0x16c0408005020a 0x212c43f401f8a92 0x353c23382451276) (w 0x403a8105003e 0x1bba000c51d00e6 0x440287e31f22 0x603981250a3a)))) (q (q (q (w 0x1547188d4d0719 0x1fac3f880470f5e 0x7e03981250fd2 0xcc16d82190d21) (w 0x7bc34e8651028e 0x10f40ee802503fa 0x19744a780410226 0x1a2c1f786c5117e)) (q (w 0x30e446486b70d12 0x3312012c24f020a 0xf8c1e884c109e2 0x1ae43808cc1087a) (w 0x7409b8147009a 0x760028105049e 0x1b1434d893b1cbd 0x2a3c34483d10136))) (q (q (w 0x41400e8ab512a6 0x2e9200ec025049e 0x3e643c087a1054e 0x22341e880871f26) (w 0x414012801d10b2 0x353c49d87be803b 0x1065b58862804b 0x19c19881cb0f8d)) (q (w 0x21c7ad4047854e 0x1040238ccb0dee 0x286c012805100aa 0x91443f8137027a) (w 0x414127801d08ba 0x760028073003e 0x1a2c2e188bf1451 0x41461c88c90d6e)))))) (q (q (q (q (q (w 0x157c5c8401f8562 0x20404382370ee6 0x1546a58793003e 0x1f8c405864b048a) (w 0x744018815100a 0x1cc2a481250002 0x1401c8917000a 0xbdc7ac86368003)) (q (w 0x1a2415786c50ebe 0x2e2a00ec1950d6e 0x7434487270e7e 0x2f2a00ec24f032a) (w 0xac400a401f864e 0x52c233893b0f3e 0x91443f8f1d0266 0x56082851d024a))) (q (q (w 0x182012c5df0499 0x1fbc1ac83c500fe 0x14740928c810fd6 0x13648b8072808f) (w 0x140008047002a 0x147462480ec802b 0x14649d8132808f 0x5465e8917008d)) (q (w 0xe40028001048a 0x93c01b810c802b 0x120c22b40378296 0xdc026403d807a) (w 0x409287f110ee 0x326201bc005002a 0x2ccc3c887fd03a2 0x17c43d783eb1572)))) (q (q (q (w 0x1fbc1ac804d024a 0x409280230ff6 0x28ea023c005006e 0x91443f81330396) (w 0x11c01b8001020a 0x1ef40438068809b 0xf42ef8d3d003a 0x3ea42d6807b1106)) (q (w 0x1f5443c88571102 0x7612785491076 0x52c122803d10fd 0x11c0268073003a) (w 0xa5200ec001006e 0x1e4c49d81331ec6 0x202408283eb1f56 0xde2ef81250fc6))) (q (q (w 0x16dc39985710141 0xeb42ce82250b3e 0x22fc25486350c72 0x1a2434589870ebe) (w 0x7c0998f63201e 0x177c01b8073007a 0x16b4122807b102e 0x20143f1880b197a)) (q (w 0x20343e688151012 0x4092801d1006 0x1459b8039002a 0x21948198ad68003) (w 0x1a241e684c90d8a 0x18445b78cfd08ba 0xfac08280f711be 0x56002824f0296))))) (q (q (q (q (w 0x14ba00ec4d71415 0x3a54000401f800a 0x11402885f48003 0x357a01bc137024a) (w 0x24ec2c840458002 0x3d4023c0010056 0x1cdc1658fba809b 0x31240238c77004a)) (q (w 0x402682450056 0x69c00b4025808a 0x13c42e885b0fa2 0x11c39b84690562) (w 0x22a430580730002 0x52c012864b006e 0x313463b4017800a 0x365462485bb02ee))) (q (q (w 0x945d28590804b 0x2ebc4bf82ed048a 0xe0c6c340258002 0x1e6c63b893b039a) (w 0x884174885b0fa2 0xa9c19880250a7a 0x1b0c32e875d195a 0x8240f482db0d8e)) (q (w 0x64c0408235046e 0x41407a865f00e6 0x114127887f0516 0x9600b8001048a) (w 0x16ec25e8d891c8d 0x3acc68684c907c6 0x4092873708ce 0x1cc4548005048a)))) (q (q (q (w 0xde002864b0c16 0x1cdc0328c4906f9 0x1a2c4a780370822 0x1cc55a86870e2e) (w 0x94454864b0c16 0x9140008045002e 0x401d4017800a 0x3d5a00bc017024a)) (q (w 0x5e74a80170002 0x5c012c00118f1 0x3fc0078072802f 0x409280f102ba) (w 0x115c01d400f802e 0xaa01bc055024a 0xae00b80011d0e 0x914015887f0075))) (q (q (w 0x40928025006e 0x1da01bc01702ba 0x26c02086210a9a 0x10639b885d0f36) (w 0x2de45e08e230ad9 0x22fc02085af0f46 0x644345894f0cba 0x372c0c740418e6e)) (q (w 0x1043b887f50fd6 0x31dc7438a3b03a6 0x2c34454807300fa 0x3c012802b048a) (w 0x4940ae8055006e 0x3e00280170002 0x1400b81d11845 0x1cdc0a580d88057))))))) (q (q (q (q (q (q (w 0x140e584170822 0x31dc69e87c0806f 0x165c01b867f0b5e 0x49400b803d0056) (w 0x3c000853d05d2 0x1042015c025049e 0x1cc00b8001002a 0x429e82e90056)) (q (w 0x49401d8025001e 0x1b442140158002 0x5600080150057 0x28ec0e881cb0081) (w 0x1f40398c77020a 0x91432588a90c16 0x401284110296 0x1400a800f002e))) (q (q (w 0x3a5400081250076 0x35dc7594001808a 0x1422d400f90c6 0x5e0028cf6802b) (w 0x105a012c00519b1 0x145ad4037800a 0x1060028f8c807b 0x22a2022c0051ad5)) (q (w 0x145374047800a 0x160028c3c809b 0x211a027c00b123d 0xa028c72f00c6) (w 0x47db40038002 0x16e022870c80ab 0x18631b821b1851 0x19646f89291199)))) (q (q (q (w 0x1c74367875d0d25 0x34e2033c6c90d86 0xb54034c2ed0bf2 0xd52036c9fb0412) (w 0x18145f98bfd007e 0x2a45d7805e807f 0x16bc364865f1322 0x2e8c2d08e1f00da)) (q (w 0x874030407380c6 0xb541048be10b2a 0x3012019c57f0066 0x1b3c61c81131d42) (w 0x1b1c361865f0cba 0x1d9c01940618d92 0x216c3cd809917ee 0x14f45d1857f050a))) (q (q (w 0xa9c179824f00c6 0xd2019ca0f0552 0xcc2d7889100e2 0x283c2c1857f00c2) (w 0x18c01f805f020a 0x93c0398c771746 0x3d5c7db82850a7a 0x554001800118f2)) (q (w 0x27bc03340338002 0x52c03288cd0442 0x3d5c208837d18ee 0x185c63c824f00aa) (w 0x14f401982e90006 0xc7a019c00102aa 0x3124367823b00d2 0x283a01ac06d0d86))))) (q (q (q (q (w 0x11a01fc2ab01f2 0x2aa019c0030066 0x1aa025c6050096 0x34f2021c0430b5e) (w 0xfc0318043020a 0xd463b804b00be 0xa1402a8c79049e 0x11c29e80330006)) (q (w 0x18c37340358006 0x26940158036807f 0x104412783eb003a 0x14f41748c7918ee) (w 0xd40cc803f009e 0xc02380030066 0x36000800d003b 0x72015c94b051d))) (q (q (w 0x306a006c00d0042 0x12245fd401d899e 0xd60068d5e8067 0x17e465682a71cdd) (w 0x15d429f830503d2 0x3e4015854a806f 0x1e7a015c80b0f26 0xdc81886b918a6)) (q (w 0x169c5f9805f0056 0xb348048c6b1a76 0x39bc22e837f054e 0xd5c2fc8d9b1602) (w 0x14fc182856703d2 0x3fcc301800d050a 0xd401c80030aea 0x15d477e80ba8057)))) (q (q (q (w 0xac01a86031fe6 0x91c026402b8006 0x2c3c0048d74806f 0x3afa004c5751676) (w 0x14fc2c18b210066 0xac66f80350006 0x3465e800119ce 0xcc01680088067)) (q (w 0x3c9c65e801d1f52 0x340008cdf19ce 0x2c5c00180350056 0x2fea004c00d0002) (w 0x7629f8b210902 0x10f420d83730edd 0x19dc21d86370246 0x1b4436986fb0ebe))) (q (q (w 0x6641798c050d9e 0x17c75f82ab01f2 0x117424084950b3a 0x2be4598801f074e) (w 0x16f41aa823b17f6 0x339c65e801d0916 0x15d40048bcf19be 0xd400186171fe6)) (q (w 0x4142800d0056 0x6001801b0076 0x2622e84c900ad 0x600180210001) (w 0x2001c6150091 0x984000400d84be 0x7618480008037 0x200fc3070001)))))) (q (q (q (q (q (w 0x56c000402b841e 0xce0ac8000805b 0x201ac1570001 0x53c000403f82a6) (w 0x12e17280008087 0x2026c2e70001 0x834000404f85d6 0x18616f800080ab)) (q (w 0x2031ca730001 0x334400040659906 0x1a668a800080cf 0x2035c8db0001) (w 0x964000406d99c6 0x96012800080e3 0x2039cdff0001 0x315c00040759bea))) (q (q (w 0x1ee648800080ef 0x2020c0410001 0x259c000407da03e 0x20e828800080ff) (w 0x2042d0210001 0x3d0c00040879d12 0x23e5de8000811b 0x204ac55d0001)) (q (w 0x75c00040978602 0x26e51e80008133 0x2050cb230001 0x19a400040a390e2) (w 0x29e68e8000814b 0x2002c0050001 0x3ab400040a983f2 0x2b61fa80008157)))) (q (q (q (w 0x2057c0db0001 0xac6af4001813a 0x22c2ef89bc813b 0xbf439b8c771f6e) (w 0x91463b8fb7134a 0x1674055803500ea 0x27429e8083010a 0xc7c55a87e48117)) (q (w 0x208a058c6d70d1e 0x39a43f88965015e 0x2c3402f80b10e42 0x8ec1228247003a) (w 0xbb409b8035011a 0x22c00d804b009e 0xab445d404f813a 0x13e0278d5e8117))) (q (q (w 0x1fc7e280350155 0x3a442d580e280ff 0x13c0cc807f1f2a 0xc7c45780ac809f) (w 0x2fdc718843d0426 0x1c0c317845d0046 0xbb4058806300da 0x2692031c02b00be)) (q (w 0x35fc7ab8fb71912 0x12c13a862f08ba 0x914123806300da 0x4dc01a80750476) (w 0x1fc042821b0156 0x2ebc0158e452076 0x357c02780490e0e 0x18e038807a809f))))) (q (q (q (q (w 0x4405081f10539 0xb4019807100da 0xf2031c02b00c6 0x15400e83a3004a) (w 0x18c6af402589ee 0x27cc034404f809e 0x1c4032806880e3 0x64409b80aa80cb)) (q (w 0xac1228e4680ff 0x19047d7807a810b 0x1684043853d0ba2 0x1ee015804913f6) (w 0x3a032c53d00c9 0x1a1c32f87170002 0x194504805f015a 0x13c042803b00f6))) (q (q (w 0x13c03280471eae 0x24403b809a8003 0x23a433e8dd500d2 0x19404280011f8a) (w 0x66af804f0056 0x400c804f00c9 0x1946af40019abe 0x660558d5e801f)) (q (w 0xc7a00dc01b0095 0x5ec3d787fd05fa 0x31402b403b8fca 0x12d4024821b0c2a) (w 0x14f4000859b0106 0x3c04e80191abe 0x64c55a85cc809f 0x1ac61b8a2080d3)))) (q (q (q (w 0x108434381e90d9e 0x1de653845700fe 0x240203dc02b1c8d 0x166c25a805703aa) (w 0x91c1228e45006a 0x1aa02bc02b00ea 0x1f92013c0270052 0x38c465380771b46)) (q (w 0x9f417680270262 0x1744391804b0142 0x8ec122805700da 0xb401980751c8a) (w 0x182c0158019026e 0xa602780010092 0x7c76f8db10151 0x174403d804b048e))) (q (q (w 0xac024802900e2 0xa66af804f0032 0x2ac01a8095116d 0xac014800b0006) (w 0xac04a400380ca 0x22dc00f801a8017 0xa401580030016 0xdc02d8f7a8007)) (q (w 0xc6af400b8332 0x6402b8d5e8007 0x11c007853d0002 0x1c5403840018006) (w 0x405580630092 0x2f4c3f840019abe 0x3e2b180488007 0x30c02640198462))))))))) (q (q (q (q (q (q (w 0x1c5c403401b812e 0x1a1c41787b31046 0x2040528c390e62 0x1242de855f046e) (w 0x266c3e9402985da 0x1eba01bc82f1046 0x11e3fd87fd062a 0x40538cff0079)) (q (w 0xf6015853f00aa 0x4c3818777006d 0x329c6a888c91982 0xa4114824700f2) (w 0x9dc1768047020a 0xa602f827d003e 0x232436b80530025 0x3304082855f0e06))) (q (q (w 0x36b422e8023187e 0x2f3c02484eb15e2 0x104203805f0052 0x741f1803d000e) (w 0xbb402a8001002e 0x1b2a003c02b0036 0x1d7c7d48cdf1422 0x4e6738b610da2)) (q (w 0x1c00f8c8109a6 0x1cc00d804d05da 0x2c1400940078056 0x320200bcce70027) (w 0x15dc1b340238026 0x1c8475989aa8053 0x339c15687770d62 0x16464084d3020a)))) (q (q (q (w 0x29c0fa8029126e 0x9436c800d0992 0x14fc00080cd00be 0x1c125801b0056) (w 0x1d142e48fa8804b 0x320408282ad0eee 0x6c66f85df19ce 0x17c26981f50496)) (q (w 0x3401e80a719fe 0x9400380010a7e 0x2c58b40078056 0xac00381991d22) (w 0x4c2694007811e 0x172006cce71902 0x1c01c4013855a 0x33400040078002))) (q (q (w 0x1d5c34781908037 0x29466f85df0c3a 0x8dc1538e310ae2 0x9144bf8e8b0b7a) (w 0x18467f8d71026e 0xcc05381f50052 0x4015853f000e 0x18743d68b50804b)) (q (w 0xbec533832108d6 0xab40448b610bbe 0x339c66f88bf0d9e 0x1a2c3438c8109a6) (w 0x35c4012803d80d2 0x33fc014802f00be 0xd401980a703ea 0x18409b80010a92))))) (q (q (q (q (w 0x96015853f000e 0x35c4c3898f1849 0x2ad408286890d16 0x29c0fa8028805f) (w 0xa6000804300b2 0x320479381c7005d 0x2414a402f80be 0x4141f5868b0192)) (q (w 0xbc6408fa9156a 0x4dc0028ce700be 0x14fc00080cd0052 0x2601280070056) (w 0x72c66f80991f51 0x20ac3aa40299d22 0x74c6a88b8f1366 0xa476f8c810126))) (q (q (w 0xa9c2b8855f046e 0x25fc0248e8b0b7a 0x18402a8e91048a 0x17c2698001000e) (w 0xac01280090036 0x1a2c08380c88053 0xbe6408ab5020a 0x1147d48ab91d7d)) (q (w 0x339c017802300be 0x6c02f84d30052 0x1c09b80250012 0x94c05340098056) (w 0x3f144748043048e 0x240cc8e910016 0x401c80070002 0x3e007806a8013)))) (q (q (q (w 0x5606380cf0029 0x3caa00dc5a100f9 0xdc2ef8131194e 0xbb413e831f105e) (w 0x1ac2011c6870d9e 0xc01d8131194e 0x8c025824b04e6 0x197436787171cd2)) (q (w 0x1b4034868b0d0e 0x8e405280cd00be 0x440fa80a1004e 0x8ec12282470036) (w 0xcc0168e4500ea 0x240038137006a 0x6403840038002 0x400380090006))) (q (q (w 0x91c6d8800e8033 0x1c00180710032 0x1a3c034400f8002 0x12c1258b2b0e8a) (w 0x29404f805f003e 0x28c0fa8edf0472 0x1c429a801b001e 0x2400381370006)) (q (w 0x7403340038002 0x16cc03e803c801f 0x12402f803112fa 0x440fa8cff0472) (w 0xb403a8245048e 0x4dc2a480350066 0x14fc0008009000e 0xab45e240198006)))))) (q (q (q (w 0x1a464084d30d0e 0x8ec123805f19ce 0x4dc002800f019a 0xc0008009000e) (w 0x15845c88016800b 0x10c118860f002a 0x2dea007c0011686 0x4842b08e311aa2)) (q (w 0x2e440e681d3054e 0x8c4748809712fe 0x339a00ac235014a 0x3c02f80150026) (w 0x204052891b1902 0x8c411a8b4303d2 0x14fc00480070002 0x3e00280190006))) (q (q (w 0x204052808b1901 0x440fa823919ce 0x9140068043007e 0x64002800f0476) (w 0x1c09b80010006 0x2c47440038012 0x91c0218b42800b 0x3a4400580051f8a)) (q (w 0x2400380030332 0x403780010072 0x2880010042 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h40 h55 h59 h61 h79 h87 h90 h95 h103 h120 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577049 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4051,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z981 18),Z2097,(R u127 Z3045 127)⟩,⟨⟨Z300,Z4131,Z300,Z300⟩,(R u90 (R u82 Z1334 82) 90),Z2255,Z3452⟩,⟨(R u15 Z529 15),(R u90 Z1527 90),Z2369,Z3722⟩,⟨Z719,(R u98 Z1828 98),(R u55 Z2701 55),Z3909⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4069,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1088 18),(R u34 Z2132 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R Z401 u104 104),Z4157,(R Z401 u104 104),(R Z401 u104 104)⟩,(R Z1390 u95 95),Z2276,Z3521⟩,⟨Z589,(R (R Z1631 u31 31) u64 64),(R (R Z2458 u47 47) u64 64),Z3764⟩,⟨(R u15 Z781 15),(R Z1900 u103 103),(R u120 Z2781 120),Z3931⟩⟩,⟨⟨⟨Z176,Z4091,Z176,Z176⟩,(R (R Z1205 u23 23) u56 56),Z2197,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z437 65),(R u90 Z1424 90),(R Z2325 u125 125),Z3587⟩,⟨Z625,(R u98 (R u65 Z1694 65) 98),(R u34 (R u18 Z2551 18) 34),Z3837⟩,⟨Z814,(R u98 Z1950 98),Z2912,Z3955⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4111 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u90 Z1268 90),Z2226,Z3339⟩,⟨(R u90 Z488 90),Z1490,Z2345,Z3637⟩,⟨(R Z667 u79 79),Z1766,Z2630,Z3875⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R u40 Z2034 40) u56 56),Z2968,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4055,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1023,Z2106,(R u127 Z3055 127)⟩,⟨⟨(R u15 Z315 15),Z4136,(R u15 Z315 15),(R u15 Z315 15)⟩,(R Z1362 u31 31),Z2259,Z3462⟩,⟨Z536,(R u90 Z1533 90),Z2375,Z3733⟩,⟨Z723,(R u98 Z1841 98),(R u55 Z2716 55),Z3915⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4074,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u87 Z1156 87),(R u98 Z2148 98),(R Z3119 u128 128)⟩,⟨⟨Z406,Z4165,Z406,Z406⟩,Z1399,(R (R Z2300 u47 47) u61 61),Z3547⟩,⟨Z611,(R Z1653 u95 95),(R (R Z2482 u104 104) u128 128),Z3794⟩,⟨(R u15 Z785 15),(R u40 (R u34 Z1906 34) 40),(R (R Z2804 u86 86) u114 114),Z3938⟩⟩,⟨⟨⟨Z194,Z4097,Z194,Z194⟩,(R u120 Z1228 120),Z2203,(R u127 Z3258 127)⟩,⟨(R u65 Z446 65),(R u90 Z1432 90),Z2329,Z3595⟩,⟨(R u15 Z633 15),(R u34 (R Z1729 u2 2) 34),Z2594,Z3848⟩,⟨Z818,(R u40 Z1965 40),(R (R Z2935 u59 59) u61 61),Z3960⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4115,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1277,Z2230,Z3385⟩,⟨(R u90 Z497 90),(R (R Z1497 u95 95) u125 125),Z2355,Z3644⟩,⟨Z678,Z1792,(R Z2642 u119 119),Z3881⟩,⟨Z917,Z2070,(R Z2990 u26 26),Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4060,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R u87 Z1065 87),Z2115,(R u127 Z3062 127)⟩,⟨⟨(R u87 Z332 87),Z4141,(R u87 Z332 87),(R u87 Z332 87)⟩,(R (R Z1367 u31 31) u59 59),Z2266,Z3488⟩,⟨Z547,Z1542,Z2379,Z3741⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1860,Z2745,Z3923⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4079 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R u87 Z1177 87) u95 95) u119 119),(R u98 Z2158 98),Z3177⟩,⟨(R u1 Z415 1),Z1404,Z2306,Z3560⟩,⟨Z615,(R (R Z1657 u95 95) u128 128),(R (R Z2486 u104 104) u128 128),Z3816⟩,⟨Z790,(R u40 (R u34 Z1916 34) 40),(R (R u55 (R Z2829 u23 23) 55) u56 56),Z3945⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4101,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1251,Z2217,Z3319⟩,⟨(R u65 Z452 65),(R Z1445 u84 84),Z2333,Z3615⟩,⟨Z651,(R u98 Z1736 98),Z2604,Z3860⟩,⟨Z822,(R u55 Z1977 55),Z2953,(R Z3993 u103 103)⟩⟩,⟨⟨⟨Z249,Z4121,Z249,Z249⟩,(R u90 (R u82 Z1319 82) 90),Z2235,Z3420⟩,⟨Z512,Z1503,Z2359,Z3690⟩,⟨Z694,(R u40 (R u34 Z1800 34) 40),Z2647,Z3901⟩,⟨(R u87 Z960 87),Z2083,Z2997,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4065,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1081 18),(R u34 Z2122 34),Z3087⟩,⟨⟨(R u40 Z369 40),Z4151,(R u40 Z369 40),(R u40 Z369 40)⟩,Z1382,Z2270,Z3496⟩,⟨(R Z560 u79 79),Z1617,(R u127 Z2420 127),Z3759⟩,⟨Z777,Z1875,(R (R Z2750 u119 119) u125 125),Z3927⟩⟩,⟨⟨⟨Z139,Z4083,Z139,Z139⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R Z2191 u47 47) u59 59),(R (R Z3200 u61 61) u64 64)⟩,⟨(R u1 Z423 1),Z1414,Z2315,Z3578⟩,⟨(R u15 Z619 15),(R u34 (R u1 Z1668 1) 34),Z2525,Z3823⟩,⟨Z794,(R u34 Z1924 34),(R u120 (R (R Z2908 u104 104) u119 119) 120),(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4105 u103 103),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u90 Z1262 90),Z2221,Z3327⟩,⟨Z472,(R (R Z1471 u31 31) u61 61),Z2341,Z3620⟩,⟨Z663,Z1751,Z2623,Z3866⟩,⟨(R Z827 u79 79),(R u40 Z2018 40),(R Z2963 u125 125),Z4005⟩⟩,⟨⟨⟨Z275,Z4125,Z275,Z275⟩,(R u90 (R u82 Z1328 82) 90),Z2250,Z3437⟩,⟨Z522,Z1510,Z2364,Z3706⟩,⟨Z706,(R u40 (R u34 Z1812 34) 40),Z2681,Z3905⟩,⟨(R (R Z967 u81 81) u84 84),Z2091,(R u90 Z3004 90),Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4052,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z982 18),Z2100,(R u127 Z3049 127)⟩,⟨⟨(R u15 Z302 15),Z4132,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u90 Z1337 90),Z2256,Z3456⟩,⟨(R u15 Z530 15),Z1529,Z2370,Z3724⟩,⟨Z720,(R u98 Z1829 98),(R u55 Z2703 55),Z3910⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4070,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1089 18),(R u34 Z2135 34),Z3105⟩,⟨⟨(R Z403 u104 104),Z4159,(R Z403 u104 104),(R Z403 u104 104)⟩,(R Z1392 u95 95),Z2285,Z3524⟩,⟨Z590,Z1644,Z2462,Z3765⟩,⟨(R u15 Z782 15),(R Z1901 u103 103),(R u120 Z2782 120),Z3934⟩⟩,⟨⟨⟨Z185,Z4092,Z185,Z185⟩,(R u87 Z1216 87),Z2198,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z440 65),Z1426,(R Z2326 u125 125),Z3589⟩,⟨Z628,(R u98 (R u65 Z1695 65) 98),(R u34 (R u18 Z2557 18) 34),Z3840⟩,⟨Z815,(R Z1955 u104 104),Z2922,Z3956⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4112 u103 103),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u90 Z1271 90),Z2227,Z3341⟩,⟨Z489,(R Z1494 u95 95),Z2348,Z3639⟩,⟨(R Z668 u79 79),Z1769,Z2635,Z3876⟩,⟨(R u18 (R u1 Z840 1) 18),Z2064,Z2971,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4056,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1046 u23 23),Z2109,(R u127 Z3056 127)⟩,⟨⟨(R u15 Z318 15),Z4138,(R u15 Z318 15),(R u15 Z318 15)⟩,(R (R Z1363 u31 31) u59 59),Z2261,Z3463⟩,⟨Z541,Z1536,Z2376,Z3735⟩,⟨(R u15 Z735 15),(R Z1850 u104 104),Z2732,Z3916⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4076,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u87 Z1158 87),(R u98 Z2151 98),(R Z3120 u128 128)⟩,⟨⟨(R u1 Z408 1),Z4166,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1400,(R (R Z2302 u47 47) u61 61),Z3550⟩,⟨Z612,(R (R Z1654 u95 95) u128 128),(R Z2483 u104 104),Z3799⟩,⟨(R u15 Z786 15),(R u34 Z1910 34),(R u63 (R u55 Z2817 55) 63),Z3939⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4098,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1235,Z2207,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨(R u65 Z447 65),(R u90 Z1433 90),Z2330,Z3596⟩,⟨(R u15 Z634 15),(R u98 Z1730 98),(R u55 Z2595 55),Z3854⟩,⟨Z819,(R u55 (R u40 Z1968 40) 55),(R (R Z2938 u59 59) u61 61),Z3983⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4116,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1280,Z2231,Z3412⟩,⟨Z498,(R (R Z1499 u95 95) u125 125),Z2356,Z3651⟩,⟨Z681,(R Z1794 u103 103),(R Z2643 u119 119),Z3895⟩,⟨Z926,Z2076,Z2992,(R Z4038 u103 103)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4062,Z88,Z88⟩,Z1069,Z2116,(R u127 Z3063 127)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4143,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1370,Z2267,Z3489⟩,⟨Z548,(R u90 Z1545 90),Z2380,Z3745⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1866,(R (R Z2747 u119 119) u125 125),Z3924⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4080 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R u87 Z1178 87) u119 119),(R u98 Z2160 98),Z3196⟩,⟨(R u1 Z417 1),Z1411,Z2309,Z3572⟩,⟨Z616,Z1659,(R (R Z2487 u104 104) u128 128),Z3817⟩,⟨Z791,(R u40 (R u34 Z1917 34) 40),(R u120 Z2898 120),Z3946⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4102,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1256 u26 26),Z2218,Z3321⟩,⟨Z455,Z1447,Z2335,Z3616⟩,⟨Z652,(R u98 Z1739 98),(R u55 Z2606 55),Z3861⟩,⟨Z823,(R u40 Z2013 40),(R Z2959 u125 125),Z3995⟩⟩,⟨⟨⟨Z261,Z4122,Z261,Z261⟩,(R u90 (R u82 Z1322 82) 90),Z2240,Z3424⟩,⟨(R u15 Z513 15),Z1504,Z2361,Z3697⟩,⟨Z695,(R u34 Z1803 34),(R Z2670 u56 56),Z3902⟩,⟨(R u87 Z961 87),Z2086,(R u90 Z2998 90),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4066,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1082 18),(R u34 Z2125 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u40 Z372 40),Z4153,(R u40 Z372 40),(R u40 Z372 40)⟩,Z1387,Z2271,Z3498⟩,⟨(R Z564 u79 79),(R (R Z1628 u31 31) u64 64),(R (R Z2430 u79 79) u103 103),Z3760⟩,⟨(R u15 Z778 15),Z1886,(R (R Z2752 u119 119) u125 125),(R Z3928 u103 103)⟩⟩,⟨⟨⟨Z161,Z4084,Z161,Z161⟩,Z1182,(R (R Z2193 u47 47) u59 59),(R (R Z3201 u61 61) u64 64)⟩,⟨(R u1 Z424 1),(R Z1420 u26 26),Z2317,Z3579⟩,⟨(R u15 Z620 15),(R u34 (R u1 Z1669 1) 34),(R (R Z2537 u81 81) u114 114),Z3824⟩,⟨Z795,(R u98 Z1936 98),(R (R u120 (R (R Z2909 u104 104) u119 119) 120) u128 128),Z3950⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4106 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u90 Z1264 90),Z2222,Z3328⟩,⟨(R (R Z483 u2 2) u26 26),(R (R Z1473 u31 31) u61 61),Z2342,Z3632⟩,⟨Z664,Z1754,Z2624,Z3868⟩,⟨(R Z828 u79 79),(R u40 Z2020 40),(R Z2964 u125 125),Z4007⟩⟩,⟨⟨⟨Z288,Z4127,Z288,Z288⟩,(R u90 (R u82 Z1329 82) 90),Z2252,Z3439⟩,⟨(R u15 Z524 15),Z1515,Z2365,Z3716⟩,⟨Z713,(R u34 Z1813 34),(R u120 Z2690 120),(R Z3906 u103 103)⟩,⟨(R u18 Z971 18),Z2093,(R u90 Z3007 90),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4053 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z983 18),Z2102,(R u127 Z3050 127)⟩,⟨⟨(R u15 Z305 15),Z4133,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1341,Z2257,Z3458⟩,⟨(R u15 Z531 15),Z1530,Z2371,Z3726⟩,⟨Z721,(R u98 Z1839 98),(R u55 Z2704 55),Z3912⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4071,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1094 18),(R u34 Z2137 34),Z3111⟩,⟨⟨(R Z404 u104 104),Z4160,(R Z404 u104 104),(R Z404 u104 104)⟩,(R Z1393 u95 95),(R (R Z2297 u47 47) u61 61),Z3525⟩,⟨Z598,Z1646,Z2465,Z3773⟩,⟨(R u15 Z783 15),(R Z1904 u103 103),Z2787,Z3935⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4093,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R u120 (R u87 Z1217 87) 120),Z2200,(R (R Z3226 u125 125) u128 128)⟩,⟨(R u65 Z441 65),Z1427,(R Z2327 u125 125),Z3591⟩,⟨(R u15 Z630 15),(R u34 Z1719 34),(R u34 (R u18 Z2560 18) 34),Z3841⟩,⟨Z816,(R u55 (R u40 Z1961 40) 55),(R (R Z2933 u59 59) u61 61),Z3958⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4113 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1273,Z2228,Z3355⟩,⟨(R u90 Z491 90),(R (R Z1495 u95 95) u125 125),Z2349,Z3641⟩,⟨(R Z670 u79 79),Z1780,Z2636,Z3878⟩,⟨(R u18 Z886 18),Z2065,Z2977,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4057,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u87 Z1063 87),Z2112,(R u127 Z3057 127)⟩,⟨⟨(R Z323 u23 23),Z4139,(R Z323 u23 23),(R Z323 u23 23)⟩,(R (R Z1364 u31 31) u59 59),Z2262,Z3465⟩,⟨Z542,(R u90 Z1538 90),Z2377,Z3737⟩,⟨(R (R u15 Z745 15) u31 31),Z1852,Z2733,Z3917⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4077,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u87 Z1161 87),(R u98 Z2154 98),(R Z3122 u128 128)⟩,⟨⟨(R u1 Z411 1),Z4167,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1401,Z2303,Z3553⟩,⟨Z613,(R (R Z1655 u95 95) u128 128),(R Z2484 u128 128),Z3810⟩,⟨(R u15 Z787 15),(R u34 Z1911 34),(R u63 (R u55 Z2820 55) 63),Z3941⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4099,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1247,Z2209,Z3317⟩,⟨(R u65 Z449 65),(R u90 Z1436 90),Z2331,Z3613⟩,⟨Z643,(R u98 Z1732 98),(R u55 Z2600 55),Z3858⟩,⟨Z820,(R u55 Z1970 55),Z2940,Z3985⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4118,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1287 u81 81),Z2232,Z3415⟩,⟨(R u90 Z501 90),Z1500,Z2357,Z3661⟩,⟨Z692,(R Z1795 u103 103),(R Z2645 u119 119),Z3896⟩,⟨Z937,Z2077,Z2994,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4063,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1074 u81 81) u86 86),Z2117,Z3068⟩,⟨⟨Z353,Z4147,Z353,Z353⟩,Z1375,Z2268,Z3491⟩,⟨Z554,(R Z1550 u86 86),(R u127 Z2411 127),Z3756⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1867,(R (R Z2748 u119 119) u125 125),Z3925⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4081,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R u87 Z1179 87) u95 95) u119 119),Z2166,(R (R Z3198 u61 61) u64 64)⟩,⟨(R u1 Z420 1),Z1412,Z2311,Z3574⟩,⟨Z617,(R u34 (R u1 Z1663 1) 34),Z2488,Z3818⟩,⟨Z792,(R u40 (R u34 Z1918 34) 40),(R (R u120 (R (R Z2906 u104 104) u119 119) 120) u128 128),Z3947⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4103 u103 103),(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1259 u26 26),Z2219,Z3323⟩,⟨Z459,(R (R Z1469 u31 31) u61 61),Z2337,Z3618⟩,⟨Z653,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u55 Z2613 55),Z3863⟩,⟨(R Z824 u79 79),(R u40 Z2015 40),(R Z2960 u125 125),Z3997⟩⟩,⟨⟨⟨Z262,Z4123,Z262,Z262⟩,(R u90 (R u82 Z1323 82) 90),Z2242,Z3432⟩,⟨(R u15 Z518 15),Z1508,Z2362,Z3703⟩,⟨Z701,(R u40 (R u34 Z1810 34) 40),(R u120 Z2678 120),Z3903⟩,⟨(R u87 Z962 87),Z2088,(R u90 Z3001 90),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4067 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1083 18),(R u34 Z2128 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z384,Z4155,Z384,Z384⟩,(R Z1388 u95 95),Z2273,Z3500⟩,⟨Z565,(R (R Z1629 u31 31) u64 64),Z2435,Z3762⟩,⟨(R u15 Z779 15),Z1887,Z2753,Z3929⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4085,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1196,(R (R Z2195 u47 47) u59 59),Z3220⟩,⟨(R u1 Z426 1),(R u90 Z1421 90),(R Z2323 u125 125),Z3582⟩,⟨(R u15 Z621 15),(R u98 (R u65 Z1689 65) 98),(R (R Z2538 u81 81) u114 114),Z3833⟩,⟨Z796,(R u98 Z1937 98),(R (R u120 (R (R Z2910 u104 104) u119 119) 120) u128 128),Z3951⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4108 u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u90 Z1265 90),Z2223,Z3333⟩,⟨(R (R Z484 u2 2) u26 26),Z1479,Z2343,Z3633⟩,⟨(R Z665 u79 79),Z1763,Z2628,Z3873⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 Z2026 40),Z2965,Z4011⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4128,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,(R u90 (R u82 Z1331 82) 90),Z2253,Z3445⟩,⟨(R u15 Z525 15),Z1516,Z2367,Z3718⟩,⟨Z715,(R u34 Z1815 34),(R (R Z2697 u84 84) u114 114),Z3907⟩,⟨(R u18 Z972 18),Z2094,(R u90 Z3010 90),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4054,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z985 18),Z2103,(R u127 Z3051 127)⟩,⟨⟨(R u15 Z309 15),Z4135,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1344,Z2258,Z3460⟩,⟨Z532,(R u90 Z1532 90),Z2374,Z3730⟩,⟨Z722,(R u98 Z1840 98),Z2706,Z3913⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4073,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1095 18),(R u98 Z2145 98),(R Z3118 u128 128)⟩,⟨⟨(R Z405 u104 104),Z4161,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1394,(R (R Z2299 u47 47) u61 61),Z3546⟩,⟨Z606,Z1649,Z2468,Z3774⟩,⟨(R u15 Z784 15),Z1905,(R u120 Z2793 120),Z3937⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4094,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R u120 (R u87 Z1218 87) 120),Z2201,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u65 Z443 65),Z1430,(R Z2328 u125 125),Z3593⟩,⟨(R u15 Z632 15),(R u34 Z1720 34),(R u34 (R u18 Z2561 18) 34),Z3847⟩,⟨Z817,(R u55 (R u40 Z1964 40) 55),(R (R Z2934 u59 59) u61 61),Z3959⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4114,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1274,Z2229,Z3380⟩,⟨(R u90 Z495 90),(R (R Z1496 u95 95) u125 125),Z2351,Z3642⟩,⟨Z671,Z1782,(R Z2641 u119 119),Z3879⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2067,(R Z2989 u26 26),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4059,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u87 Z1064 87),Z2114,(R u127 Z3061 127)⟩,⟨⟨(R u87 Z329 87),Z4140,(R u87 Z329 87),(R u87 Z329 87)⟩,(R (R Z1366 u31 31) u59 59),Z2265,Z3467⟩,⟨Z546,(R u90 Z1539 90),Z2378,Z3739⟩,⟨(R (R u15 Z746 15) u47 47),Z1854,Z2736,Z3918⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4078,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u87 Z1167 87),(R u98 Z2157 98),(R Z3123 u128 128)⟩,⟨(R u1 Z414 1),Z1403,Z2304,Z3559⟩,⟨Z614,(R (R Z1656 u95 95) u128 128),(R (R Z2485 u104 104) u128 128),Z3813⟩,⟨Z789,(R u34 Z1912 34),(R u63 (R u55 Z2823 55) 63),Z3944⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4100,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1248,Z2214,Z3318⟩,⟨(R u65 Z450 65),Z1439,Z2332,Z3614⟩,⟨Z650,(R u98 Z1735 98),(R u55 Z2601 55),Z3859⟩,⟨Z821,(R u55 Z1974 55),Z2946,Z3987⟩⟩,⟨⟨⟨Z244,Z4119,Z244,Z244⟩,(R u90 (R u82 Z1316 82) 90),Z2233,Z3417⟩,⟨(R u90 Z504 90),Z1502,Z2358,Z3670⟩,⟨Z693,Z1799,(R Z2646 u119 119),Z3898⟩,⟨(R Z940 u23 23),Z2080,(R u90 Z2995 90),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4064,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1077 18),(R u34 Z2119 34),Z3071⟩,⟨⟨(R u40 Z363 40),Z4149,(R u40 Z363 40),(R u40 Z363 40)⟩,Z1381,Z2269,Z3495⟩,⟨Z558,Z1606,(R u127 Z2414 127),Z3758⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1872,(R Z2749 u119 119),Z3926⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4082,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R u87 Z1180 87) u95 95) u119 119),Z2170,(R (R Z3199 u61 61) u64 64)⟩,⟨(R u1 Z421 1),Z1413,Z2313,Z3575⟩,⟨Z618,(R u34 (R u1 Z1666 1) 34),Z2511,Z3820⟩,⟨Z793,(R u34 Z1922 34),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z3948⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4104 u103 103),(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1260 u26 26),Z2220,Z3325⟩,⟨Z460,(R (R Z1470 u31 31) u61 61),Z2339,Z3619⟩,⟨Z654,Z1746,Z2622,Z3864⟩,⟨(R Z825 u79 79),(R u40 Z2016 40),(R Z2961 u125 125),Z3999⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4124,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u90 (R u82 Z1325 82) 90),Z2247,Z3434⟩,⟨(R u15 Z519 15),Z1509,Z2363,Z3704⟩,⟨Z704,(R u40 (R u34 Z1811 34) 40),(R u120 Z2679 120),Z3904⟩,⟨Z963,Z2089,Z3003,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4068,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1087 18),(R u34 Z2131 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z400,Z4156,Z400,Z400⟩,(R Z1389 u95 95),Z2275,Z3505⟩,⟨Z588,(R (R Z1630 u31 31) u64 64),(R u40 Z2446 40),Z3763⟩,⟨(R u15 Z780 15),Z1898,(R Z2776 u56 56),Z3930⟩⟩,⟨⟨⟨Z172,Z4086,Z172,Z172⟩,Z1199,(R (R Z2196 u47 47) u59 59),Z3223⟩,⟨(R u65 Z434 65),(R u90 Z1423 90),Z2324,Z3586⟩,⟨(R u15 Z622 15),(R u98 (R u65 Z1692 65) 98),(R (R Z2539 u81 81) u114 114),Z3835⟩,⟨Z797,(R u98 Z1948 98),(R (R u120 (R Z2911 u104 104) 120) u128 128),Z3952⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4109 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u90 Z1267 90),Z2224,Z3337⟩,⟨Z486,Z1481,Z2344,Z3635⟩,⟨(R Z666 u79 79),Z1764,Z2629,Z3874⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 Z2029 40),Z2966,Z4013⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4130,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,(R u90 (R u82 Z1332 82) 90),Z2254,Z3451⟩,⟨Z528,Z1520,Z2368,Z3719⟩,⟨Z718,(R u98 Z1827 98),Z2700,Z3908⟩,⟨(R u18 Z974 18),Z2096,(R Z3012 u114 114),Z4050⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
