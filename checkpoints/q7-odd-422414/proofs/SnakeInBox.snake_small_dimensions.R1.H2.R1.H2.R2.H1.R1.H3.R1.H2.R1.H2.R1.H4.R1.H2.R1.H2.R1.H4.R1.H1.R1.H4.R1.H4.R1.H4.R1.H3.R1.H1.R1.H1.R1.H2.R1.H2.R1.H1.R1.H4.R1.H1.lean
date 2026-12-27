import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 133603213615283) (lf 51133398278171) (lf 3162467)) (node (lf 1204243) (lf 11658617006051033448476) (lf 108807456308923179341512744) (lf 9664503824)) (node (lf 1288081172555055126) (lf 1646729) (lf 133605831098546) (lf 13825064995)) (node (lf 12416589993) (lf 62128917192721) (lf 3490079) (lf 15033172035))) (node (node (lf 10134610055) (lf 16443154611) (lf 53332555816989) (lf 3178861)) (node (lf 30238247673875) (lf 1532079) (lf 130307900334283) (lf 10201374744)) (node (lf 12953297049) (lf 129206509461643) (lf 1693423836756607080) (lf 12215238710)) (node (lf 7315234859) (lf 8855446076609906966728) (lf 3244337) (lf 126458467762266))) (node (node (lf 10403045515) (lf 35737953558553) (lf 1843409) (lf 3277173)) (node (lf 1253527) (lf 680003) (lf 16175177901) (lf 123155772080156)) (node (lf 1368227) (lf 15906513101) (lf 25636634718) (lf 113261912113206)) (node (lf 11745452175) (lf 1089990970819895442) (lf 3440961) (lf 131956831289446))) (node (node (lf 87420906365063) (lf 1414163272303001642) (lf 1612345848116297766) (lf 3473791)) (node (lf 120407194837147) (lf 13490512007) (lf 132506990739632) (lf 123155906297886)) (node (lf 127005338443943) (lf 114363102478478) (lf 3416479) (lf 128655343566906)) (node (lf 132504104607917) (lf 1745049) (lf 3211601) (lf 132504104607917)))) (node (node (node (lf 1204363) (lf 133603213598867) (lf 12765570287955625000986) (lf 3424615)) (node (lf 14161191059) (lf 12685107357) (lf 132506789404841) (lf 136349106503696)) (node (lf 10671579279) (lf 58829979639883) (lf 66528305913909) (lf 15033172003)) (node (lf 58827831877675) (lf 114912858316945) (lf 3227941) (lf 16241279043))) (node (node (lf 13355901063) (lf 31339772796967) (lf 53332690034767) (lf 3285391)) (node (lf 30238650327047) (lf 1433759) (lf 129758144315562) (lf 133051108442136)) (node (lf 15101075613) (lf 1053962173263995018) (lf 1693423836756508728) (lf 13825851470)) (node (lf 11879686315) (lf 63228026200147) (lf 3408183) (lf 136354072559706))) (node (node (lf 13624369291) (lf 66524816023605) (lf 106994141352965631956762658) (lf 3375481)) (node (lf 32437673631771) (lf 1679561) (lf 62129722695761) (lf 131951865233436)) (node (lf 10773348927599370633250) (lf 44535523139599) (lf 8657969249) (lf 126456051843126)) (node (lf 35737416605713) (lf 7852499029) (lf 3547567) (lf 133056611369066))) (node (node (lf 113810124955787) (lf 12685107379) (lf 128108608413863) (lf 85771570872336)) (node (lf 120407194820747) (lf 15503777927) (lf 1990771) (lf 133051511095326)) (node (lf 127005875298439) (lf 53331750412365) (lf 3547567) (lf 12885450816)) (node (lf 132504104607889) (lf 2040009) (lf 3359067) (lf 132504104607889)))) (node (node (node (lf 1105927) (lf 4094074931) (lf 14698561738) (lf 3260777)) (node (lf 12013756563) (lf 12685058205) (lf 136905372803241) (lf 11678187544)) (node (lf 10671546511) (lf 120410416455883) (lf 136905641320629) (lf 15704342563)) (node (lf 129204361732267) (lf 123709085573265) (lf 3162407) (lf 13825253454))) (node (node (lf 1138699) (lf 1396146674501828630) (lf 6376087631) (lf 3482023)) (node (lf 10671546515) (lf 1441222253865304120) (lf 13429720636300764741676) (lf 10940022812)) (node (lf 864778000343957648) (lf 6241755211) (lf 16443613373) (lf 15436464230)) (node (lf 15906250925) (lf 14698586323) (lf 3522871) (lf 131956428636256))) (node (node (lf 1171471) (lf 136901614297269) (lf 133056343859362) (lf 3539321)) (node (lf 50029859659795) (lf 1630279) (lf 13577380161132188991568) (lf 10940039198)) (node (lf 1417385) (lf 12322848423588720623686) (lf 3187075) (lf 136351656640566)) (node (lf 62126769446929) (lf 2007253) (lf 3293509) (lf 136355683172466))) (node (node (lf 113811198828687) (lf 12550824107) (lf 127008761233574) (lf 11678122000)) (node (lf 6862900449933387776138) (lf 7047094345) (lf 1666395641519816754) (lf 12214255651)) (node (lf 3288670247) (lf 44535523123217) (lf 3457297) (lf 12885729344)) (node (lf 32439150206995) (lf 16711852185) (lf 3490139) (lf 32439150206995)))) (node (node (node (lf 2617368583) (lf 7852236853) (lf 120410617757850) (lf 3441003)) (node (lf 46732801122323) (lf 1581239) (lf 1630362445917470794) (lf 10201096216)) (node (lf 15100797081) (lf 120410282221707) (lf 16712114357) (lf 16241279011)) (node (lf 8633913990596238000266) (lf 132505178579089) (lf 3244331) (lf 133054732320846))) (node (node (lf 2885902347) (lf 828762948696850582) (lf 70925010313297) (lf 3424627)) (node (lf 12282159239) (lf 1581233) (lf 132507057873069) (lf 105563585773596)) (node (lf 319523) (lf 7315628109) (lf 1933500) (lf 16644423800)) (node (lf 11879702695) (lf 16309248211) (lf 3178813) (lf 15704342629))) (node (node (lf 43432789794827) (lf 33539064487979) (lf 893029) (lf 3359103)) (node (lf 50031738707987) (lf 12027736542807803314182) (lf 132507057856721) (lf 105563719991326)) (node (lf 1368103) (lf 114912858300559) (lf 3285391) (lf 119859250413626)) (node (lf 132503030849705) (lf 14161600663) (lf 3342667) (lf 132503030849705))) (node (node (lf 44533509398537) (lf 35738222026805) (lf 66527500755017) (lf 9664225296)) (node (lf 12684861595) (lf 15638012103) (lf 134706483585203) (lf 12885426211)) (node (lf 7046832169) (lf 62128917192781) (lf 3359007) (lf 133053792796736)) (node (lf 63225610002451) (lf 16711753881) (lf 3440993) (lf 63225610002451))))) (node (node (node (node (lf 1138823) (lf 133602810945683) (lf 51133398212635) (lf 3342691)) (node (lf 1812111379) (lf 11658630518499183001628) (lf 108807751488355205353373736) (lf 126453501706256)) (node (lf 1288081172555055118) (lf 1663051) (lf 2007157) (lf 13825761358)) (node (lf 15637815465) (lf 101553901283135817486237712) (lf 3522847) (lf 15435874371))) (node (node (lf 11208351879) (lf 12685090997) (lf 51133398294557) (lf 3244397)) (node (lf 17044108140551) (lf 1532063) (lf 130307900137643) (lf 126454038577176)) (node (lf 15100780697) (lf 129207314768011) (lf 13872528070710125199416) (lf 12483674170)) (node (lf 4094042157) (lf 8265082710607389065360) (lf 3277107) (lf 128657491050586))) (node (node (lf 11476787339) (lf 66524816023607) (lf 1859683) (lf 3309941)) (node (lf 1253525) (lf 811075) (lf 15906480301) (lf 10469810204)) (node (lf 1400995) (lf 1062963875027697804) (lf 8658034801) (lf 119858981978166)) (node (lf 11745419407) (lf 1744981) (lf 3473729) (lf 133056342933606))) (node (node (lf 113809185431687) (lf 1414163272303001626) (lf 1612345848116068390) (lf 3506559)) (node (lf 120407060603027) (lf 15503843527) (lf 132506990543024) (lf 126454441230366)) (node (lf 127005875314855) (lf 114363102445710) (lf 3449251) (lf 131953878499386)) (node (lf 132503030833297) (lf 1843401) (lf 3244369) (lf 132503030833297)))) (node (node (node (lf 1335435) (lf 6863008549520194945170) (lf 12765570287955624935450) (lf 3457383)) (node (lf 10403111059) (lf 12953559221) (lf 136904835915977) (lf 85772107743256)) (node (lf 1302683) (lf 50033081278475) (lf 13724904574675183108148) (lf 15033720928)) (node (lf 58827831861259) (lf 123709085573321) (lf 3260709) (lf 16643981379))) (node (node (lf 13356032135) (lf 31339772796951) (lf 6510338139) (lf 3375473)) (node (lf 10268893331) (lf 864793395251757214) (lf 129207784521898) (lf 136349643374616)) (node (lf 15100747921) (lf 1053962173398212746) (lf 13872528070710125199416) (lf 14631157850)) (node (lf 12684992683) (lf 63228026183699) (lf 3424567) (lf 15033213024))) (node (node (lf 13624500363) (lf 66524816023593) (lf 106994141370980030466244642) (lf 3424633)) (node (lf 50029859676187) (lf 1745097) (lf 62129722695729) (lf 133051376877596)) (node (lf 1384611) (lf 44535523106831) (lf 8657969217) (lf 128655075131446)) (node (lf 62126769446957) (lf 6241820693) (lf 3178821) (lf 136355146301546))) (node (node (lf 113811198697611) (lf 12685107371) (lf 127558852821190) (lf 86871082516496)) (node (lf 120409073901723) (lf 1035941177416278150) (lf 64329148424243) (lf 136350046027806)) (node (lf 6715398561535624495238) (lf 62127843434573) (lf 3383707) (lf 113262583201856)) (node (lf 7084346957107568115856) (lf 1646745) (lf 3391835) (lf 7084346957107568115856)))) (node (node (node (lf 1006706695) (lf 7852171315) (lf 120410617757850) (lf 3342697)) (node (lf 14161240211) (lf 12684992669) (lf 1117020816129196200) (lf 100065759117336)) (node (lf 10671595673) (lf 129206509478091) (lf 16443662549) (lf 15704809578)) (node (lf 129204227498123) (lf 132505178595473) (lf 3211559) (lf 126457662455886))) (node (node (lf 1812062219) (lf 1396146674501730326) (lf 6376087583) (lf 3506545)) (node (lf 12282159251) (lf 1441222253865304112) (lf 13429734148748914294828) (lf 11678220316)) (node (lf 1008911880251736208) (lf 7315497035) (lf 1999084) (lf 15704899690)) (node (lf 15906349229) (lf 16309199059) (lf 3359035) (lf 133055940280416))) (node (node (lf 17043571204107) (lf 136902151184565) (lf 133056612294818) (lf 3187075)) (node (lf 32437673615371) (lf 56630151028807) (lf 13577380161132188991536) (lf 11678236702)) (node (lf 1482921) (lf 100948774286038799349235726) (lf 3195139) (lf 105565599039546)) (node (lf 11215908654132547092496) (lf 1728711) (lf 3342661) (lf 11215908654132547092496))) (node (node (lf 6420178585566483398790) (lf 12550824091) (lf 1908841) (lf 100065222246416)) (node (lf 8043618172539944263826) (lf 5436416009) (lf 1666395641519685682) (lf 12215148598)) (node (lf 3825541159) (lf 62128917192783) (lf 3424537) (lf 126456722931776)) (node (lf 63225878454323) (lf 16711950537) (lf 3244381) (lf 63225878454323)))) (node (node (node (lf 4764852231) (lf 93091568025198314593337364) (lf 120410617757850) (lf 3457387)) (node (lf 117108525670547) (lf 1581231) (lf 1630362445917470762) (lf 113259898847256)) (node (lf 15100797073) (lf 129206375243915) (lf 1117027414004367540) (lf 16241680498)) (node (lf 1417261) (lf 132506252353737) (lf 3309867) (lf 136353267253326))) (node (node (lf 5033517067) (lf 1515577) (lf 1585337444088922204) (lf 3506547)) (node (lf 6715326495144419672198) (lf 12953559217) (lf 15906726093) (lf 10469531676)) (node (lf 352291) (lf 14027432139) (lf 16376496316) (lf 102266795671606)) (node (lf 97318524477583) (lf 14698569875) (lf 3277117) (lf 16107044965))) (node (node (lf 43432789794823) (lf 33539064487963) (lf 958565) (lf 3383707)) (node (lf 50031738707979) (lf 13893181639) (lf 132507057660081) (lf 10603749406)) (node (lf 56628540153895) (lf 113813078204559) (lf 3293443) (lf 123157785346106)) (node (lf 106114751783057) (lf 14094483606) (lf 3359055) (lf 106114751783057))) (node (node (lf 10035244958226898321416) (lf 35738222026797) (lf 66527500754985) (lf 113259361976336)) (node (lf 846763051944411276) (lf 1712329) (lf 134156727894226) (lf 12886237248)) (node (lf 7046897705) (lf 53331750395921) (lf 3408159) (lf 136352327729216)) (node (lf 63225878437907) (lf 1117015867118911640) (lf 3490145) (lf 63225878437907))))) (node (node (node (node (lf 1204359) (lf 133603213631667) (lf 50033349713947) (lf 3359079)) (node (lf 3422740499) (lf 12685107381) (lf 136905372803303) (lf 131951059927056)) (node (lf 1288081172555022350) (lf 50033081294923) (lf 66528306159701) (lf 14630469667)) (node (lf 15637749897) (lf 123709085573325) (lf 3178789) (lf 15704342595))) (node (node (lf 13355835527) (lf 16443220149) (lf 53332555767837) (lf 3309933)) (node (lf 30238650343447) (lf 1499311) (lf 129758144512202) (lf 128653061865496)) (node (lf 12953297041) (lf 981897982156300426) (lf 1693423836756607032) (lf 12886327360)) (node (lf 7315267629) (lf 8855446076609772716176) (lf 3391797) (lf 131956025983066))) (node (node (lf 13624270987) (lf 66524279136281) (lf 63229100089443) (lf 3342709)) (node (lf 1253513) (lf 598083) (lf 1080994218401956012) (lf 126454307012636)) (node (lf 1466531) (lf 1695823) (lf 8658034785) (lf 123157516910646)) (node (lf 792729753094504590) (lf 6241820755) (lf 3506497) (lf 136354877866086))) (node (node (lf 113810124972175) (lf 1414163272302936090) (lf 1612345298024710182) (lf 3539327)) (node (lf 120407060603019) (lf 13893165191) (lf 132506722107568) (lf 128653464518686)) (node (lf 127005875364007) (lf 113813011087502) (lf 3482023) (lf 133053390143546)) (node (lf 132504104607913) (lf 2040033) (lf 3277139) (lf 132504104607913)))) (node (node (node (lf 1335443) (lf 1482805) (lf 12765570287405265141786) (lf 3506535)) (node (lf 12013723795) (lf 12953559213) (lf 136904835915945) (lf 86871619387416)) (node (lf 1302679) (lf 58829174300683) (lf 13724918087123332661300) (lf 15435874339)) (node (lf 10994520700901422022666) (lf 132505178595529) (lf 3309861) (lf 119860592590926))) (node (node (lf 7305658333200028598407) (lf 30239992635415) (lf 6510338127) (lf 3441009)) (node (lf 10671562903) (lf 1581121) (lf 1941613) (lf 86871887822876)) (node (lf 15101075609) (lf 1679437) (lf 16712114409) (lf 15033811040)) (node (lf 15906218155) (lf 12470404363979179180050) (lf 3473719) (lf 126458870415456))) (node (node (lf 24740957921293) (lf 66524816023577) (lf 133606435250403) (lf 3449251)) (node (lf 50031738724379) (lf 1745101) (lf 62129722499121) (lf 136349911810076)) (node (lf 1417379) (lf 52232104534087) (lf 8657838145) (lf 131953610063926)) (node (lf 35737416572945) (lf 1745107) (lf 3195205) (lf 133057014022256))) (node (node (lf 113810124955783) (lf 103916399648939) (lf 127558852821158) (lf 9663963152)) (node (lf 120409073868947) (lf 5436416071) (lf 63228563054643) (lf 1425443)) (node (lf 8486322021408760414342) (lf 53331750412361) (lf 3211535) (lf 119859653066816)) (node (lf 1466419) (lf 2039961) (lf 3440987) (lf 1466419)))) (node (node (node (lf 4764803079) (lf 7852204085) (lf 14698561690) (lf 3359083)) (node (lf 14161436819) (lf 7084401006900703232156) (lf 1117024664621220008) (lf 102264782405656)) (node (lf 12953313437) (lf 113813212455051) (lf 16443662517) (lf 16107044899)) (node (lf 129204361715851) (lf 132506252353741) (lf 3309863) (lf 128656685744206))) (node (node (lf 2885804043) (lf 1396146124410372118) (lf 6375989279) (lf 3359091)) (node (lf 10671546503) (lf 1441222253865271344) (lf 16175177963) (lf 100066027552796)) (node (lf 1008911880251703440) (lf 6241787981) (lf 16376496316) (lf 16107552880)) (node (lf 11879702699) (lf 14295916691) (lf 3391803) (lf 136354475212896))) (node (node (lf 17043571204103) (lf 136902151184553) (lf 827491) (lf 3219847)) (node (lf 50029859659787) (lf 56630151012359) (lf 13577380161132188794928) (lf 100066161770526)) (node (lf 1482925) (lf 12322848423588720623630) (lf 3227907) (lf 12482797626)) (node (lf 11216124826914660876304) (lf 1728663) (lf 3211591) (lf 11216124826914660876304))) (node (node (lf 1187857) (lf 12550758555) (lf 66528037642343) (lf 102264245534736)) (node (lf 8043618172539944263818) (lf 14027399367) (lf 1666395090623021106) (lf 12482723875)) (node (lf 3825606697) (lf 53331750412305) (lf 3490073) (lf 128655746220096)) (node (lf 32439284424723) (lf 15101141145) (lf 3318163) (lf 32439284424723)))) (node (node (node (lf 2617434119) (lf 12416622771) (lf 53332555817045) (lf 3506539)) (node (lf 1237015) (lf 1581215) (lf 1630362445917274154) (lf 119856968712216)) (node (lf 15101075615) (lf 129207314800843) (lf 2039929) (lf 16643981347)) (node (lf 3288703019) (lf 132505178546321) (lf 3326251) (lf 123159932829786))) (node (node (lf 9597722763) (lf 35737953558581) (lf 12987084341976450695248) (lf 3539315)) (node (lf 1261038683667218452) (lf 581699) (lf 15906726061) (lf 113260167282716)) (node (lf 417827) (lf 15906480331) (lf 16376496316) (lf 105565330604086)) (node (lf 11879702671) (lf 16309182611) (lf 3350935) (lf 16241279077))) (node (node (lf 9961593089371192508422) (lf 32439015923739) (lf 1892455) (lf 3408255)) (node (lf 85232590957988797898440714) (lf 127007486189767) (lf 132506789224625) (lf 113260301500446)) (node (lf 10846928731713944436742) (lf 114363102478534) (lf 3326211) (lf 12483076154)) (node (lf 132504104607919) (lf 1843413) (lf 3457359) (lf 132504104607919))) (node (node (lf 11879456911) (lf 35738222026781) (lf 66528037642313) (lf 119856431841296)) (node (lf 1302559) (lf 15638077641) (lf 134156727894194) (lf 548899)) (node (lf 11879653543) (lf 62128917192777) (lf 3440927) (lf 13825065027)) (node (lf 92487031319405306755432466) (lf 1794139) (lf 3514795) (lf 92487031319405306755432466))))) (node (node (node (node (lf 1335431) (lf 133602945163411) (lf 12765570287955625001034) (lf 3408231)) (node (lf 5570224147) (lf 12685107373) (lf 132506789404873) (lf 133050571571216)) (node (lf 10671579287) (lf 58829979623499) (lf 66528306159669) (lf 14631067738)) (node (lf 1400875) (lf 132505178595533) (lf 3195173) (lf 16107044931))) (node (node (lf 11208417415) (lf 1499191) (lf 12839352759550854397980) (lf 3342701)) (node (lf 30238650327059) (lf 1499295) (lf 129758144512170) (lf 131951596797976)) (node (lf 15100780689) (lf 1053955576194228362) (lf 1693419988130267192) (lf 1425475)) (node (lf 7315365933) (lf 1728595) (lf 3359031) (lf 133055537627226))) (node (node (lf 11476885643) (lf 35737953542169) (lf 106993846205060452603936802) (lf 3252619)) (node (lf 1269787) (lf 11953940565911115726914) (lf 1974385) (lf 128653330300956)) (node (lf 1859747) (lf 44535523139655) (lf 8658034753) (lf 12214640694)) (node (lf 1450033) (lf 7852433491) (lf 3522881) (lf 131957099724906))) (node (node (lf 113811198713999) (lf 1414162721943142426) (lf 128108608643271) (lf 83572547584016)) (node (lf 120407194820755) (lf 127007486173319) (lf 1085497268139327664) (lf 131951999451166)) (node (lf 127005338427527) (lf 1712209) (lf 3514795) (lf 136351925076026)) (node (lf 132503030800529) (lf 1843353) (lf 3342675) (lf 132503030800529)))) (node (node (node (lf 89070240874630) (lf 3825639475) (lf 120410684874907) (lf 3211625)) (node (lf 14161207443) (lf 12953559197) (lf 136905372803273) (lf 10200834072)) (node (lf 1302671) (lf 99740291179273090748661770) (lf 16712114419) (lf 15436374118)) (node (lf 10994736873683535806474) (lf 132506252353743) (lf 3326245) (lf 123159127523406))) (node (node (lf 110510650499207) (lf 1396146674501828646) (lf 6510338079) (lf 3457393)) (node (lf 12282175639) (lf 35738222010417) (lf 62129722712109) (lf 10469269532)) (node (lf 15101075601) (lf 5436448843) (lf 136905574121656) (lf 1425509)) (node (lf 12685025453) (lf 12470512450370236071954) (lf 3506487) (lf 128657893703776))) (node (node (lf 774704907479523466) (lf 66524279021593) (lf 128658297348258) (lf 3473785)) (node (lf 32437673615379) (lf 14228750536) (lf 62129454063665) (lf 10603487262)) (node (lf 1482915) (lf 43435743043599) (lf 3162371) (lf 133053121708086)) (node (lf 62126769446953) (lf 16443416787) (lf 3227973) (lf 136355548954736))) (node (node (lf 113811198697607) (lf 103916399648923) (lf 127558852591782) (lf 10939924496)) (node (lf 120409073868939) (lf 7047028807) (lf 1666395641519816786) (lf 1425571)) (node (lf 8486322024707295297670) (lf 62127843434569) (lf 3244303) (lf 123158187999296)) (node (lf 32439284441139) (lf 16711950549) (lf 3473755) (lf 32439284441139)))) (node (node (node (lf 1543626759) (lf 4094074901) (lf 14698496154) (lf 3391851)) (node (lf 7748434236364146507923) (lf 1581243) (lf 1925227) (lf 105563317338136)) (node (lf 15100797085) (lf 129207314784459) (lf 16712114389) (lf 16107462768)) (node (lf 6862972516324592599178) (lf 123709085556881) (lf 3162411) (lf 131955220676686))) (node (node (lf 5033287691) (lf 12282388631) (lf 1843297) (lf 3391859)) (node (lf 12282224791) (lf 1581245) (lf 132507057873101) (lf 102265050841116)) (node (lf 1008911880117485712) (lf 7315529805) (lf 1999036) (lf 16241770610)) (node (lf 97318524510351) (lf 133605361361107) (lf 3522875) (lf 15435874405))) (node (node (lf 43432789811215) (lf 9150449853405299277976) (lf 860261) (lf 3416479)) (node (lf 50031738740763) (lf 12027628456416746422278) (lf 13577380161131920359472) (lf 102265185058846)) (node (lf 98967590600866) (lf 12322848423038629232654) (lf 3260675) (lf 113262180548666)) (node (lf 132503030849709) (lf 1630359) (lf 3195211) (lf 132503030849709))) (node (node (lf 44533509398543) (lf 1548349) (lf 62129454243913) (lf 105562780467216)) (node (lf 1286173) (lf 1646791) (lf 134706483716307) (lf 12483584058)) (node (lf 3288670217) (lf 62127843434513) (lf 3244315) (lf 131954281152576)) (node (lf 63225878470707) (lf 16711950489) (lf 3375457) (lf 63225878470707)))) (node (node (node (lf 4765048839) (lf 12685058227) (lf 53332555817037) (lf 3539307)) (node (lf 17044108140563) (lf 1532087) (lf 1630361895557480490) (lf 123155503644696)) (node (lf 10537345169) (lf 120410416439435) (lf 66528306077753) (lf 16644333688)) (node (lf 4094009387) (lf 132506252353681) (lf 3211569) (lf 14630559834))) (node (node (lf 11476770955) (lf 35737953558569) (lf 1585337444088922192) (lf 3228021)) (node (lf 1261038683667218440) (lf 614467) (lf 16175177933) (lf 119857237147676)) (node (lf 811043) (lf 13758980237) (lf 1056863) (lf 12214362166)) (node (lf 11745452199) (lf 133605361344659) (lf 3375425) (lf 16643981413))) (node (node (lf 113809185431691) (lf 11584825526706189451290) (lf 1612345848116297798) (lf 3441023)) (node (lf 87421711769747) (lf 15503794375) (lf 132506990739664) (lf 119857371365406)) (node (lf 10847144904496058220550) (lf 936862535504150670) (lf 3350935) (lf 126456320278586)) (node (lf 132503030849681) (lf 2040021) (lf 3490127) (lf 132503030849681))) (node (node (lf 7674638247921714299016) (lf 35738221912093) (lf 66528037642281) (lf 123154966773776)) (node (lf 17044242358287) (lf 1908937) (lf 134156727763122) (lf 1335363)) (node (lf 15637749927) (lf 53331750363153) (lf 3473695) (lf 14630469699)) (node (lf 133602945179827) (lf 51133398278219) (lf 3539297) (lf 133602945179827))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4e33881d10e49 0x1e6c214837306a1 0x10a63e787b50f52 0x1f561b9842d06a1) (w 0x1f5e15e82c308bd 0x1f6609c813f08c1 0xd823edc2fb059d 0x18123eec36505ea)) (q (w 0x196c2bc47df8cb6 0x1f8608085bf0af3 0x1f8e3d684750f69 0x10ac3f2c0d70201) (w 0x1f9e3d486eb0ece 0xd823f4c04300e5 0x1fb603387eb8712 0x17122e3c5690b8d))) (q (q (w 0x1fbe2c082b50ace 0x17043f8c64d0c95 0x192c326862c8fe7 0x1fde0e882b48feb) (w 0xfea3fcc0d70eb5 0x113423547fb85f6 0xfae1f582ce8ffb 0x17e23ffc5790c91)) (q (w 0x10fa400c64b0c9a 0x11d42904803885e 0x1e8406b875e900b 0x20262bc85f6900f) (w 0x159c405c6630a81 0x414407c581101b 0x15ac32c85409023 0x192240ac6491027)))) (q (q (q (w 0x202440148178cb6 0x17dc32d86589033 0x207621f881b8a82 0x16ca40fc7df0c91) (w 0x205429248218cb6 0x20963f982b49047 0x1194413c5650c15 0x206640c81009053)) (q (w 0x169a415c8151009 0xc742084817902e 0x20be0bf8494905b 0x1f6a418c3b90821) (w 0x20ce1b187db8676 0x10fa41ac65b0c55 0x20e62b588378bee 0x40c2c1c5690b05))) (q (q (w 0x20ee2a0866501ae 0x12c42c486470c45 0x1084364483d8292 0x9f4364483f8f4a) (w 0xac413e86be9083 0x211640a85209087 0x40a423c381087d 0x20cc1b2484981ae)) (q (w 0x212e02084169067 0x2136215842f0dbd 0x21343ce84330dc1 0x514104800e909b) (w 0x2146121822e909f 0x20d626888350c09 0x412429c387059d 0x8741054855814a))))) (q (q (q (q (w 0x6ac0d68534843b 0x216641085be90af 0x1f6a42dc4b509bd 0xa6c369485d879a) (w 0x17f42fd429d853a 0x1772430c5c510bf 0x17f42ef45dd8c62 0x158e2b185aa8bbf)) (q (w 0x16ae07180e5001d 0x17dc2f4c65b0bd1 0x219632b85b490c7 0x219e3a9854d0eb5) (w 0x21a63ce854d0ed9 0x3a383c707001d 0x1c2c007486b8df6 0x1bde37b800e90db))) (q (q (w 0x1502437c2e306b9 0xc7c3b548718cbe 0x21d6188841690e7 0xaca1f5c3e107d5) (w 0x24079486190c2 0x12420840f381ea 0x21de1c282ce81eb 0x3a400748798ed6)) (q (w 0x196c2d3487b81ce 0x21fe40b823290fb 0x15f2440c7f30a49 0x204c2df48838ac6) (w 0x3a443c2b3110b 0x159c2c046f38de6 0x15ac2d982628acf 0x90c3da45b38b7e)))) (q (q (q (w 0x168a444c7450ede 0x7f62c581fd0ab2 0x163a2acc5cb058d 0x10f22afc1490abe) (w 0x1a4435458f9036 0x222e25f84de8b47 0x129a2d1c5a30ed5 0x196c2ed488d889a)) (q (w 0x17aa447c5f70bb7 0x152c3bd48918cae 0x17742bf48938a86 0x150c2a487b4912b) (w 0x226625f84e2912f 0x226e3b785450ef5 0x226c2a685470f69 0x584244846e9137))) (q (q (w 0x227e2a38724913b 0xd8c1ae804500e5 0x1ca421a86d29143 0x229618f84109147) (w 0x229e3af827d0d89 0x22a6365827d0ec9 0x22ae37584330f51 0x1e6a231c47508c5)) (q (w 0x412456c6eb086a 0x1bbc00747ef8fde 0x1c0e381800e915f 0x22c63d6842f0dc5) (w 0x22ce37484450dc9 0x1ecc45ac4450f5d 0x1b42459c8b3085e 0x1392385c70b085e)))))) (q (q (q (q (q (w 0x124a45bc17d02fe 0x22e627184e105fa 0x1d7c37180c90d89 0x16042fe86629177) (w 0x1ec42a287ce8b03 0xbfc2724663912e 0x1594317489785f6 0x6ac0d984a8917b)) (q (w 0xb2c16683a4917f 0x185632d8614874b 0x230626887f50a51 0x18e2461c2e706c5) (w 0x196c31a48c58c9a 0x231e17283628c6b 0xd92464c2e50059 0x2c400748cb85ca))) (q (q (w 0x16cc15848cd816a 0x233e329854e8b67 0x23460a480010b0a 0x18da469c5050a49) (w 0x90c3ba46378cae 0x153c00048d58f96 0x169c118454f8aa2 0x154632481ed0ad6)) (q (w 0x235e11988170a51 0x236612082430d55 0x236e39082430e49 0x3a46ec38d059d) (w 0x16da46fc0210116 0x91429245698ad2 0x11460a3845091c3 0x14a2471c31d06c9)))) (q (q (q (w 0x12d425348e588ea 0x15962b285c291cf 0x170e216842f0db9 0x170c3c784350dc1) (w 0x23a6426831d0b87 0x16ca475c5030a65 0x18ba2d9c53f04fa 0x159626a82b50aca)) (q (w 0x140c317c2770a6d 0x23be25a853291db 0x1a7a2d9c1f70b65 0x1b62478c68d085e) (w 0x10bc36a48f38486 0x7dc27a48f58e8a 0x23e643d841a91ef 0x146a385c70b001d))) (q (q (w 0x88429b48fb87a2 0x13bc25688ea91fb 0x1cb421786d291ff 0x240e28185369203) (w 0x1b92482c0ed0829 0x186a483c7af085e 0x89429949098c62 0x7dc131490b8a72)) (q (w 0x185e32b8616921b 0x1862487c4ad0a71 0x13bc24c86390c9a 0x244624384de8c73) (w 0x244e0368071115d 0x1fda48ac4730a51 0x1f4c39a47f78a7e 0x239629f88e4922f))))) (q (q (q (q (w 0x105c04980e910d5 0x21ec20b49198822 0x2476122877a9237 0xb6c48fc3dd059d) (w 0x3c1dd892187b6 0x10cc3b6831f0622 0xc7c3b649238db2 0x2cc36c886b0866)) (q (w 0xa9c4914925816e 0x1b62491c6fb124a 0x249e21a8925854e 0x248e49189298ed6) (w 0xb3a492c42f1249 0xf8c490892b879a 0x2494491876e925b 0x249c1b1876a9247))) (q (q (w 0xac1ed83cd0fb6 0x248e4918023004e 0x24a4015802306ca 0x24a61dc841a924b) (w 0xd92497c64d0c11 0xe2c43c493185c6 0x1041b049338ed6 0x21ac4998417126b)) (q (w 0x24de3b583bb0762 0x10cc3b7876d0822 0x249c15386d9085e 0x24ca491c923124a) (w 0x249e1a2892587ba 0x24e6013802b07b5 0x10bc3b686d911f2 0x1bec493876f0856)))) (q (q (q (w 0x249e038836091f3 0x10cc49dc4110ed9 0x1bec0b789270db2 0x24f647c886f1246) (w 0x24fe011802b06bd 0x24ea47cc8f9127a 0x23e647c876b0862 0x168a49dc2db06b9)) (q (w 0x1b62036c76b00da 0x5bc3b689270866 0x24cc437893f126e 0x23e449186fb0ed6) (w 0x23b413145a387ba 0x158432485b50a4a 0x8bc2d385a90ad6 0x31c075875303ee))) (q (q (w 0x1a5c3bd8245082e 0x56429f83e707ca 0x10d436c89230e7a 0x10c43b683b90ef2) (w 0xd922b0c8f90b46 0xeec036876b0056 0x1db421786d9085a 0x23e42b0876f0856)) (q (w 0x10bc3b686d91232 0x15862b0876f0856 0x1db42b5c311123d 0x1b6421784330ede) (w 0xb8c16d816f0552 0xac2b089230df6 0x21ac18c82ce8b47 0xb7c20a83bb0762))))))) (q (q (q (q (q (q (w 0xac43d82a902de 0x10c436c876d0df6 0x248c2d1876b086a 0x15ac3b545a38ac2) (w 0x1b6421784350ede 0x15841dd83db0162 0x114c235456b8b46 0xef41da82cf0626)) (q (w 0x23340b583db02fe 0x10cc3b586d900e2 0x248c2b5876d0862 0x1584022800f0b46) (w 0xf8c3b745a78df6 0x1dba47cc42b0b53 0x2c41f186d9085e 0x1db41dd893787b6))) (q (q (w 0x3c2d185a711f2 0x169e37d8561008a 0x11400785a3126d 0x1b6247cc6fb0ac2) (w 0x1db4192843300e2 0x3c16488f90776 0x169c0b78561008a 0x1db247cc9230df6)) (q (w 0x105249bc4330ad6 0x10c43b683bb01ce 0x24dc36c80710ed6 0x3c2d3816f11f2) (w 0x158449186fb008a 0x5be492836280e3 0x10c4215876b0ede 0x1c42d1856b0eda)))) (q (q (q (w 0xd8a2b5c6fb001e 0xd8a2d3c76b1266 0x10b42d448f985f6 0x15ac47c876b0b53) (w 0x1dba2b5c0710b46 0xc7c1c5876d0856 0x15842d4876b06c6 0x16a62b580710b46)) (q (w 0x10ac21688730ed9 0x168c1a2816e90e7 0x15ac439876f00e2 0xc6448f40718ac2) (w 0x1dbc2d484310eda 0x5be2b0856b10e6 0x1c60b780710ed5 0x1c42b0885d1271))) (q (q (w 0x1c401185a306c6 0x1b64154872480e3 0x1dac2b0c43502df 0x124a038c0710ad7) (w 0x124e26f84e30306 0x3ca2d1c3d1059d 0x1db2079c3110216 0xc4c18b876b0862)) (q (w 0xf741f182ce8b53 0x1dac216876f1247 0x10ac496876e926f 0x16a449b831d0eda) (w 0x24b60d782948b53 0x1dac21a810b0db1 0x21ec36c40f381e6 0x1dbc1ed82e5085e))))) (q (q (q (q (w 0xc9c194840f1242 0x16a402486fb01e6 0x21ee17283da81e7 0x16ae37d840f0b56) (w 0x10cc3b781170db1 0x1daa49bc76d0856 0x3842d586d9086a 0x3ac36c45ab926e)) (q (w 0x1243b5832b086a 0x3b443d886a81d7 0x1b62195c049081e 0xcac3b684330546) (w 0x16a42d580f301d6 0x21ac18088c881d7 0xc7c1d883bb059e 0x3ac03884150622))) (q (q (w 0xb3a075c5610ed6 0x10cc0b740f387e6 0x3ae07583018eda 0x3ac219810f0db1) (w 0xc44491432b8eda 0x1b2195c32b0ac3 0x10bc3b686d90776 0xcac3b783db0856)) (q (w 0x15ac075834506b6 0xcae085841681d7 0x1dac21a86d901d6 0x15ae075844106be) (w 0x4260758109082d 0x1b6421a835d0ed5 0x1104075856b0212 0xe2406281368213)))) (q (q (q (w 0x246416780e11192 0x1b41af82fb082e 0xec41dd876b0db2 0x1dbc1ed842d085e) (w 0x1c607580710212 0x1b41da893306b9 0x3ac215876f06ca 0x10cc36c84310ed6)) (q (w 0x1b61ed80710eda 0x1042038c0930821 0x1b43b683d301d6 0x4260878360818b) (w 0x1b64218876b01d6 0x2494062c0c50866 0x10c4195876c826f 0x248209bc0eb026e))) (q (q (w 0x1dac49983850762 0x1b6421984350eda 0x246a062c0c5026e 0x1bec21786d905ca) (w 0x1dac215876d01d6 0x314036876f085a 0x1a41ec836480db 0x1b6437d88cd10e6)) (q (w 0x1dbc216876b085e 0x21cc074841b00da 0x1dbc21786d9119a 0x1dd2062c06d0df6) (w 0x1b62075c773088a 0x4363b58435021a 0x248c43c831106bd 0x21ac01483e307ba)))))) (q (q (q (q (q (w 0x1dac37d88df0116 0x233436c8435082a 0xa6062806d0df6 0xa601480f50829) (w 0x10d43b5893306bd 0x12407480410db2 0x4de47f849881eb 0x3d420b831f0219)) (q (w 0xec403683d9018a 0x10d42d340f58052 0x233443586d90042 0xf6404783b101ea) (w 0x1b437d80c50052 0x242424e40298602 0x23e1c5887680db 0x135a062c38f06b9))) (q (q (w 0x233c2e540f58c5a 0x2342086c2c70002 0x3a0fac1ef03ea 0xe6c167414b8296) (w 0xcae13b85388603 0x1cb21c5c3d10a65 0x10ea1cdc729085a 0x18ca1ecc54d10c2)) (q (w 0xc741ae441b8bfa 0x169e17b83da8ad7 0x13120fec1fd0291 0x13ec19e81b30942) (w 0x10ea2d4c5370a66 0x15ea2d5c1011012 0x206c21d45cb8cae 0x101c448865c8c5b)))) (q (q (q (w 0xc2c08646338a82 0x113427d4305860a 0x14dc0d985328617 0x104402483268df7) (w 0x220c0824327882a 0x2204158481b8462 0x97427a48738a8e 0x7942704877893e)) (q (w 0x220624284e490f3 0x15022e5c5cb0bd5 0x182c31885eb8cc2 0x198623984e48c17) (w 0x93415a8529038e 0x3ce1f780f29193 0x102a180c3950601 0x17c2466c3090196))) (q (q (w 0x18c42f7480d901a 0xc2424f84070c36 0x186e404843e8bdf 0xf6a404c0c90201) (w 0x8c45048cf85c6 0x12449a48df86c6 0x1024431843a91ff 0x15042c081029233)) (q (w 0x15742de85d88b03 0x14a248dc001061e 0x1292492c691049a 0x24d618989338976) (w 0x134220dc41b0bf5 0xd4223bc47706fa 0x4022fdc43f111e 0x15c408488f901e))))) (q (q (q (q (w 0x220e4418230926f 0x181622f88390c09 0x20e62a184b50e69 0x10fa49ec37309a1) (w 0xdcc39a493f86da 0x17dc25a8941887e 0x250e2a086590cb6 0x15024a2c0d7111d)) (q (w 0x2514391465d8cba 0xa2435949478da6 0x14dc4a4c4210513 0x174e2e982c69297) (w 0x11344a6c51309f5 0x1b4c2198946929f 0x246c406840c928f 0x179c1d78919083e))) (q (q (w 0x27c000855d0b7a 0xf8434889470146 0xf0c24b86ed0e4e 0x1c8c36980d70856) (w 0x20360188345054e 0x1cd423a860b08bd 0x246e11b89208c17 0x3c48d880d0e59)) (q (w 0xf4427f8207040a 0x203616684e90dde 0x11d422f881f0a51 0xb4425a87310e6a) (w 0xd9240fc24507b6 0xf5c00780bb00d2 0xf84348881f011a 0x110c27f87210dde)))) (q (q (q (w 0x1cc205dc51309f6 0x2ec39c460b8c16 0x2ee395880d07be 0x2302406c83508bd) (w 0x250a40fc47506e6 0xb34491872d0862 0x11d41b9880c906b 0x2ec41a8728901b)) (q (w 0x15a433240bb8e56 0x2ea41ac54104ce 0x20ac39a40bb8822 0x246e32b865c9183) (w 0x2ec4a1c4a11299 0x20143fa84d08177 0x1fd6398873508ea 0x19942d8c5c90b61))) (q (q (w 0x1c924a3c5410462 0x941ae48c99192 0x841b2494d86c2 0xf6a4a8c87b05ca) (w 0x91416887210172 0x1a4439c881f101a 0xf841ef87290e5a 0x110c16689511246)) (q (w 0x12d4289873509f6 0x250c05d8731095a 0x1cd41b987f48177 0x2ee4a780ba8feb) (w 0x1cd42a480f30e59 0x2ec41c8739096a 0xdcc21e40bb859a 0x207e14c8724901b)))))))) (q (q (q (q (q (q (q (w 0x2ec41cc4bb059d 0x12ec1d982ce8177 0x4ac34840bb8176 0x134c29487d3049a) (w 0x250e392862b0c92 0x142c2e885f50c85 0x11d422f494f858e 0x12340b1846c92a7)) (q (w 0x173e2e782c692ab 0x11c24abc3730b1d 0x20bc238495985ce 0x246c2da482f88d6) (w 0x1a4248dc2650b6b 0x1c8446d8245025a 0x2576287853292b7 0xc5c208495f8176))) (q (q (w 0x4124b1c72b12c3 0x35c2054965813a 0xd741c487e892cf 0x182422f82d11066) (w 0x25442a0865f0c9a 0xf6c05683fa8fd3 0x1934304845f05a2 0x12a43f485410cbe)) (q (w 0xb3c18984a50886 0x2bc1fd46098176 0x10ac30440af87b6 0x17462e882c68c13) (w 0x140c32fc44309f5 0x205640a85288fd3 0x3d2304c6090e59 0x192c258864d034a)))) (q (q (q (w 0x194c29087f50c42 0x112c27d86010a06 0x1cbc37687270886 0x11d42a1849709d2) (w 0x3d639a83730e62 0x1cc423a85430c09 0x112e39a83730856 0x204c2a185f71005)) (q (w 0xb441ed80ad0da6 0xdcc1fd80f50896 0x1cb421586090e52 0x11d42a182cf065a) (w 0x1cc439a895f0e72 0x9ac01e8196815b 0x12a445f834306c2 0x211207ac313070a))) (q (q (w 0x140c07a87290862 0x1bbc05685330a72 0x11d42a182cf0176 0x1cc439a895f0e72) (w 0x3d646d82b0815b 0xb3c4b080ad0e55 0x112e4008520815b 0x1c92258c3950925)) (q (w 0x1b4c14e82a701ea 0x16fc2db826501ae 0x1964332865b0b92 0x151413b87230a82) (w 0xe6c29c818704d6 0xcec18084a90e5a 0x257439c8493070e 0x2b605682cf0176))))) (q (q (q (q (w 0x35c06582890e45 0xb3c056896281eb 0x1c8c14f8720815b 0x16de15987248513) (w 0x1cc22e4c5fd0be1 0x144c05645f19182 0x181605d8532815b 0x16d413140ad815a)) (q (w 0x1826316872c8b6b 0x129c252804b0649 0x196628985328c97 0x196e13681ab032d) (w 0x1404252804b0a72 0x2ec056888d089a 0x121426f40ad8dde 0x1fd612688728ddf))) (q (q (w 0x32c400c0570205 0x25742a18738908b 0x113e0a3844e9183 0x114a0b5c14102d5) (w 0x50c0cb4453828e 0x6660a18198832f 0x82a0b6c14102d9 0x51410e420b828a)) (q (w 0x236e1568916843b 0x196a034c0691225 0x4ec0c7465b828a 0x20162a18804831f) (w 0x142a240c4570901 0x1534401450b88b6 0xb6615e82d89007 0x120a187c2bf061d)))) (q (q (q (w 0x116c286448388ae 0x57609c815c8a1b 0xeb2259c4590965 0xb041d743ad8582) (w 0x63609d818c875f 0xb5a0afc13902bd 0x4fc22442d7857a 0x111e09f84468893)) (q (w 0x238242ac42f10a9 0x10cc3f248e18a8a 0x211e2a488468fcb 0xc12489c42f1091) (w 0x10b42fd4305857e 0x206621788188bf7 0x20da48bc42b1231 0x156c00048378a8e))) (q (q (w 0x15762ae80008ab7 0x22a9c5530001 0x155c00045558aaa 0x155e2c281488003) (w 0x5222c2c5870291 0x162c0a445878b12 0x5262c681488b13 0xb1a10dc5a50435)) (q (w 0x19942a042c78b9a 0x86e32b821a8a83 0x15c22b9c64d0ae5 0x17f42ba45718c62) (w 0x162e32986008aeb 0x165a2c6c6530b21 0x19542eb45918ca6 0x154e32a85528b2f)))))) (q (q (q (q (q (w 0xb1a2c2c6550b09 0x191c31f42c78caa 0x155632385548b4b 0x173a2c3c6470b0d) (w 0x18a430845cd8c8e 0x631480008b9f 0x156a2c4c6290b11 0x17d42e8455b8bea)) (q (w 0x16762de859c8ba3 0x3a2aec5bd0ab9 0x53c00741418282 0x51e0a3800e829f) (w 0x3a0a1c143001d 0x5340074145828a 0x16f637f800e829b 0x3a2ebc6d1001d))) (q (q (w 0x1c6c00745f58e1e 0x180638b800e8bfb 0x3a308c6b1001d 0x1c4c00746298e3e) (w 0x3e337800e8c63 0x55a003c00702ad 0x340ab400b8016 0x55e1618448801b)) (q (w 0x55a223c2c3088d 0x1154223415788aa 0xb3c1e78532888f 0x1ce2224c0bb015a) (w 0xcec1f284930be2 0x2ec28184f7094a 0x181630280ad0892 0xe14189806906c1)))) (q (q (q (w 0x10c421987290da6 0x191e1f389248c7f 0x2b41de863f0c09 0xf9424946058892) (w 0x18144608735072a 0x181639584490176 0xc5c25284f70a65 0x112405680bb0c0a)) (q (w 0x5540b4820a8893 0x9c4174819708e2 0x1c92138c095028a 0x71c15c8523104a) (w 0x11cc0b484e312b6 0x50c2358471105e 0xf9439c83bd07a6 0x12c13884fd0a06))) (q (q (w 0x2b4446892b0676 0x112405d844d094a 0x1ce415c889e84e3 0x230439a83e509c6) (w 0x2b4495833b04e2 0x112405d844d094a 0x2ec22784fa8177 0x1126167851304e3)) (q (w 0x14da302c2af0a45 0x151c392863f856e 0xb3c1d984488c9b 0x2c00381448893) (w 0x1c9431782b08ca7 0x251c05286d3023a 0x15042e3872112b6 0xc241af87288cab))))) (q (q (q (q (w 0x40c20680510606 0x9f4158435f81ae 0x1c94359824d0caf 0xd7c369811d022e) (w 0x171c32a82050e46 0x202c2a085670b92 0x1a41b1420583da 0x10c421987290da6)) (q (w 0xf9c2208691040a 0x113c27e809507a6 0xe9c39580bb0e66 0x18ca102c73904e2) (w 0xf9410242718612 0xd7e25f8532840b 0x19562a186338e6a 0x81432a83e50e71))) (q (q (w 0x10c439442058892 0x19561ca83850be2 0x1f4c332c24d0569 0x1a4408e811b0e4a) (w 0x19441f386d30b8e 0x1cd42f888050866 0x124a337c72b0e62 0x195433786b1897e)) (q (w 0x81439c85030892 0x1956102850f0e56 0x12c2337c5c70565 0x1ce42a18735097e) (w 0x81432a850f0892 0xc5618a88ae840b 0x46439287f50d21 0x9bc07c80f1023a)))) (q (q (q (w 0x24439c853904ee 0x143c27d85030a02 0x13ec2088319067a 0x105a07cc44f082a) (w 0x324131426f8632 0xee407c44b184fa 0x3e622482050176 0xd041ca88c10e69)) (q (w 0x112628784fa840b 0x140232ac5b10461 0x40a368c4fd079e 0x1c3e1ab86ff912a) (w 0x19c435980570196 0x1b4a389c12f0252 0x11419447178206 0x1c7e1b1835d0e37))) (q (q (w 0x14cc29b81b30989 0x12641d3865e898b 0xddc2b2465f881a 0x1a4433887d3049a) (w 0x15963928123024e 0x1402402c8850569 0x5e42af48258886 0xc244378728912b)) (q (w 0x1fcc294489f8606 0x137c0e38473056a 0x1c45748c189c6 0x11ba48cc00b001a) (w 0xd52492c47302b2 0x3d402b86ff8dfe 0x1c943e9888692b7 0x19c44ad86d3023a))))))) (q (q (q (q (q (q (w 0x914411495b84ee 0x1ca4184895a92bf 0xe541c285390e6a 0x1ccc1b383970682) (w 0x1bfa1cac91f0176 0x14e21cbc05706ee 0x21bc19e86ff856e 0x1cd425f86fe92b7)) (q (w 0x32c4ad8729072e 0x4a436986710d66 0x1bfe44f811d025e 0x27c1e2847d0219) (w 0x10342958059002e 0x1fc408181010816 0x16fc2e085790bd2 0x140c13b80f50562))) (q (q (w 0x1c9c39785330a72 0x93448f832d0dda 0x17a430a865e8a57 0x9dc29882b10b7e) (w 0xe9c4124531895a 0x98c206849903da 0x16fc41085e90c2a 0x17a6391827d0562)) (q (w 0xd8c2bc80510205 0x1ca415882e30b7e 0x14e4295827701ea 0x1bfc392824d113e) (w 0x1ce405d873301f2 0x247c1ca83e70d22 0x1c8414f85e88a57 0x14c429b850312be)))) (q (q (q (w 0x1ca42b286b30196 0x14ac256833d10de 0x1bfc392824d113e 0x1a4439c873301f2) (w 0x1cd448f839507ce 0x1f4c402452b8176 0x1cd429586d30236 0x3e437f8725049a)) (q (w 0x1a4439c80bb0e66 0x14ae48f839507ce 0x93429584bf1181 0xf9c34886ff0e4a) (w 0x2ec3998739072a 0x2ee1f2891f01f2 0x2ec395833b1061 0xae42714395923e))) (q (q (w 0x1ca41cb87350a57 0x31c1818311067a 0x1b4c1dc84150822 0x14c6097811d0ce2) (w 0x7aa2b2c33d0a71 0x138c29c8489035e 0x22ba2f4c4bf09be 0x22ba32fc0b30172)) (q (w 0x41c07383db05d2 0x140c13b8872820f 0x93419e85330a72 0xf9c1dc86910822) (w 0x2ec39585310e4a 0x2ee1ca8739123e 0xe5606383a70829 0xf6a05dc3e50175))))) (q (q (q (q (w 0x1a40588531877a 0x1b4c1c282e306c6 0x1cac21884330e52 0xc4408388a28dff) (w 0xee420a84110632 0x3e448f80bb0dfe 0xfbc32687388177 0x41e05d82cf0a26)) (q (w 0x1c9439a84bf0a55 0x18fa295c5470a86 0x1ce42a587250a1e 0x2ec08382050a56) (w 0x1936242888a8c7f 0x14ac39c863f0e6a 0x2ec083820501f2 0x3e61d583048177))) (q (q (w 0x2462083c2d106a1 0xac2102c25304aa 0x4043694253910a 0x14ae02b8580860b) (w 0x12062c2860f0901 0x103c47f894d115d 0x3a407388ae8b03 0x183e28b84c481d3)) (q (w 0x14ca31fc0c7082d 0x211433846ff8a2e 0x199434848218da6 0x4a409187250fa6) (w 0x1f4e11285388ccb 0x199228dc2250a35 0x23142f64665824e 0x9601283da8bdb)))) (q (q (q (w 0x146e299851b0a71 0x35c40188630819 0xa9c39187250da6 0xaca412c29f0532) (w 0x12ca422c4e1038e 0x10fa431c4990342 0xd9c42285c510be 0x1c9448c848909be)) (q (w 0x145413b828f0526 0x1acc25f85330a72 0x252429c48458842 0x1c8c0fb8720910b) (w 0xac4392488b854e 0x79c0f18918913f 0x257e1c5851a92b7 0x20724b1c8770819))) (q (q (w 0x121c235496986e6 0x1a424b6c2df12d7 0x19c408f81251192 0x217c21f836706ea) (w 0x171c3f887391016 0x1084359854110e2 0x23264b487350c5a 0x1cd24b7c2df08d5)) (q (w 0xbd426f497192d2 0xbf427042f585f2 0x1134252497389c6 0x14a410a850a92eb) (w 0xf441d984fa8a17 0x11ba4bcc2cf12ef 0x142c290416382c6 0x25ee08f86908a17)))))) (q (q (q (q (q (w 0xc9a4bec51509f9 0xe8a4bfc4b5097e 0xb3426f84e112b6 0x1484239851b0596) (w 0x14e42998503044a 0x92c0a442258e72 0xacc15a820d04fe 0x7a40f387251232)) (q (w 0x78c376872f038e 0x17342f9842683c7 0x12dc18b84a483d3 0xb84017802c84ff) (w 0x1b4c07480b500c2 0x19c4232810302b2 0x10fc1ba83470692 0x12641818417018e))) (q (q (w 0xb3c4b68731088a 0x1ccc22983270762 0x89425684b5097e 0x15042c18437068a) (w 0x185c43887f1125e 0x1cac405885f0cba 0x10fa016c4e91192 0xb44a0402f86e6)) (q (w 0x139a016c80b10be 0x216c19384bf03c6 0x1744321850b08e6 0x1cac393872f03d2) (w 0xb2408f83fa80c3 0x1484239885b064e 0xf0c21283c90d66 0xdd439a867100c2)))) (q (q (q (w 0xd9c1b6837306d2 0xee421b8739068a 0xb421f872b0e6e 0x202c2e387f110be) (w 0xb6464854110e2 0x1262030c96d059d 0x18b2074c3390662 0x9f41ec402d805a)) (q (w 0xbec17f885a83c7 0xd1e2df82b4844b 0x105a1ecc1cb0291 0x141c1ec44278606) (w 0x234c41182b50ba2 0x250c126847f08fa 0x1bb4393872f0e4a 0x171c43887f11026))) (q (q (w 0x200433843d98a82 0xf6408e812f0da6 0x31c2b383e70d22 0x12fc20b87351016) (w 0x1cb428d84ad067a 0xb3439c8737005a 0x12fc28d447d865a 0x132c15a447f859a)) (q (w 0x1c941ec824d0c8e 0x21c43f883e70d22 0x20821ecc5410b8e 0x1acc1ec811d025e) (w 0x15042b385c70cca 0x1cac23f87351016 0x1cb448f832d08fa 0x11f639c8737005a))))) (q (q (q (q (w 0x132e41188ed0561 0xb439683e308f9 0x1cb41f180ba88fb 0x63a016c47d005a) (w 0x105a23ec5870b32 0x6bc14a80e10fb6 0x137c27085170a32 0x12d447784850a72)) (q (w 0x1b4c14e89710546 0x71c2db40e1805a 0x2464247897310f2 0x9dc18b81ab059e) (w 0x129425385170a32 0x250425a88ef0a72 0x202c2a0885f0b8e 0x1cac07084e788a2))) (q (q (w 0x104a070c72d005a 0xac0b5458787a6 0x11ac15388b70057 0xc9a2ccc48508da) (w 0x13c41d3850306be 0xa8c44545f389ea 0xe9c18181368c8f 0x17ca09bc415082e)) (q (w 0x111443888c50c8e 0xdcc39a85990e62 0xb4399834506ce 0x11b4015846a8b33) (w 0x1cdc2cc881c8057 0x1b4c396872b08a6 0x122c4b740e181c2 0x17ce11d852e8b33)))) (q (q (q (w 0xb3a410c4b70949 0x65a445c3e907be 0x122c23548c9808e 0xfe41f882ce8917) (w 0x9d613a88c887e3 0xfe625e88bf0a71 0x21e42ff866f0e49 0x6bc1b38919087e)) (q (w 0x137c28c8277038e 0x23bc242853909c2 0x19be0168971096a 0x9d61fc82750955) (w 0x1cb4016866f09cd 0x38c20a44e78e56 0x12fc3ed84de917f 0xf4c44583df0822))) (q (q (w 0x14ba464c48508d6 0x25c2128c51904a2 0x174a464c02d1192 0x13bc1b6855d078a) (w 0x18b4051809f00b2 0x223c0818503087e 0x1bb4393872f0a66 0x202c2b388130bee)) (q (w 0x2502476c871118a 0x1a4406388ed097e 0x222c1f68137065a 0x19742fb88c50c2e) (w 0x1cc4222881310e2 0x1cac39b802d1192 0x1ccc22980e10e5a 0xc5c49940e189ce))))))))) (q (q (q (q (q (q (q (q (w 0x2326143853889cf 0x13ba13ac275082d 0x382476c871118a 0x20e2070c02d07ca) (w 0x140c22185330b32 0x191e32384f309ea 0x24ce25e82930a71 0x250616582cd123d)) (q (w 0x246244fc277113d 0x15724a1c2910526 0x1c8c4b1818b0756 0x107c20e88850ba6) (w 0x127c37687270e5e 0x41a4adc499095a 0x1cd426f846b06ce 0x3e61d480f8820f))) (q (q (w 0xc1604e80b70609 0x24ce21089330d65 0x12b435989430a79 0xdcc4ab84d10842) (w 0x123440987350c56 0x384239852d090a 0x216c39a496f805a 0x41a4b8c36706e6)) (q (w 0xb4448c87d50986 0x222c128846b12aa 0x202c2ef896f005a 0x1cd41b384e4820f) (w 0xb440be87d506a2 0x41c235846d0056 0x19bc229880b0bbe 0x19bc399410792de)))) (q (q (q (w 0x1cb407081070612 0x19be25d8532820f 0x25be016852d1116 0xb54169895b0875) (w 0x1ccc184844508be 0x17dc396847312de 0x231449785c91026 0x202c32e861710e2)) (q (w 0x1cdc07081070e62 0x1cb44b8843e92df 0x25be4b788130bee 0xc2416a82d312b5) (w 0x644ad4971888a 0xd441ab846506da 0xc24222860912e2 0x231430b896f0e66))) (q (q (w 0x19742ef85c9125e 0x41c398880b10e2 0xf9439b80e10e5a 0xd9c27140e1805a) (w 0x25be1df8500820f 0x108429b89430d65 0x20961b9882492e3 0x10424c0c0a50201)) (q (w 0xee44458983867a 0x222c25d895c930b 0x255a4c3c0e1005a 0x1214246873512e2) (w 0x384016850f0e5a 0x1cb44ab86329313 0x18ce070802d0a1e 0x25c429b8255113d))))) (q (q (q (q (w 0x2624297823b0c66 0x384016850f0e5a 0x82a319c8130b7e 0x12fc0a98735104a) (w 0x9c4299894b12e2 0x13ec27e83a7077a 0x1cb44458633089e 0xc24070802d0a1e)) (q (w 0x25720a9c9870e66 0x54c3958271930a 0x2ea0a9c02d01c2 0xb4070815307e6) (w 0x386171846a805b 0x1c5a0a9c3cd1059 0xb3a319c05100d2 0x6b40cb47178626))) (q (q (w 0x7542c2859e904b 0x18c02f88ae83ab 0x13d4109850c8b3f 0xf3c416489f89de) (w 0x183e30782ce92af 0xb3a13ac31d04e9 0x41436946ff8dfe 0x2616063863292e3)) (q (w 0x14404e811112e1 0xb3c25d851a8223 0x12d4112849292e3 0x207e40f8720930f) (w 0xd824c4c3d111dd 0x259446740438086 0x19416783b50da6 0x259602883890b3e)))) (q (q (q (w 0x2612410c3131041 0xc7441684170776 0x160604985809317 0x263618e882d082e) (w 0x5ac1d880b3119d 0xc7c01182cf115e 0x21bc1b182ff0622 0xb3a4c7c17f05c6)) (q (w 0x67424d49918716 0x5cc0a484af09a6 0x141c29484610ba2 0x11d41be83790a0a) (w 0x1c9c39787350be2 0x192431584450dda 0x185c438892f1026 0x17524c9c7310cba))) (q (q (w 0xa2c48c4995858e 0x73c2af428b851a 0x56c23049978396 0xa2c29b499988f6) (w 0x2676011816a9337 0xf7c088c1111065 0x20c24cfc2e3119e 0xb4394865f063e)) (q (w 0x249649285289343 0x17c62f887e90c15 0x167c457832106c1 0x1fae18987ea8fd3) (w 0x1214437833d09bd 0xc4c1ae49a3870e 0x23761c388dc934b 0x264249dc38d1275)))))) (q (q (q (q (q (w 0xd8a4c8c4b5044a 0x1c6e171886f0e36 0x1c8412289250465 0x2743f286d3016e) (w 0x1c7a05bc2e3119e 0x82a119c2c905b6 0x17443214925843e 0x26a624280e0934f)) (q (w 0xd6e1ed835b0825 0x127a173c2e706c9 0x5a44ac49ab8316 0x22fe1df88be935b) (w 0x8446783cd0781 0x21bc1b18045115e 0xf7c1e049af85c6 0x30c1fd49b1933e))) (q (q (w 0xbec07a83a501f6 0xd94319859f007a 0x26bc171872b0642 0x14ec4a48722807b) (w 0xf341e884a1016e 0x160c17d8833105e 0x17e43f885ff0b62 0x1a4417183650e72)) (q (w 0x30e1b2831307d6 0x17fc2c189b1135e 0x1cb4395860905c6 0x254207ac02d0e52) (w 0x167c1ac83a50782 0x26bc01e88af01ea 0x1acc2ff85831362 0x1cb439586090842)))) (q (q (q (w 0x1fea01ec02d0e52 0x2d41f588cf079a 0xd941898321115e 0x26c401e86d300d2) (w 0xb439482e3135e 0xa2201ec5ff0b06 0x146a034c84910aa 0xb3c17f80e10942)) (q (w 0x1b4c05888cf079a 0x144445869100d2 0x21bc1b1831307d6 0xb439482e30e5a) (w 0xe24323807281eb 0xf7c44583a71066 0xa261718737133e 0xfea061c2e30185))) (q (q (w 0x259403983a50226 0x3d414482fb0186 0x18d401e80050012 0x1acc2ff85f70b06) (w 0xb439486090842 0x1a201ec72d0e56 0x1b4c1f58691101e 0xd8c032831300a2)) (q (w 0x211c1b3867110de 0xb8c39a803d087e 0x1cb4395802d0e52 0x21bc2b2871a807b) (w 0x17dc4a1843f06ce 0x11c4235881302fe 0x1084359803d08a6 0xb8c304872d0e56))))) (q (q (q (q (w 0x11ba01ec02d0e52 0x250c24484e102fa 0x2ba07ac4b50a72 0xb3407d816b0112) (w 0x1c6c4d7833f0046 0x11c40bf886f06c6 0x226171845308d6 0xb3c057c3d10a79)) (q (w 0x250c044838709b2 0x11ac4d4896d02fe 0xf407a845308e2 0x182439584210d66) (w 0xb439482e30e5a 0x24c04588ce807b 0x222c07a80c28113 0xd94024833b0652))) (q (q (w 0x10fc2ff85830c66 0x31c04489af06ce 0x108435982e3007a 0x1ca439686090e56) (w 0x167c463403d805a 0x1a44bd40c38fd2 0x1a602880650da6 0x3d61268245103d)) (q (w 0x11d429483eb0d22 0xb6c16783df0e72 0x1a41b083630626 0x1ca430484210d66) (w 0x159c3248731005a 0x19c421f83671016 0x1cd440985f7108e 0x7c22f40fb8e5a)))) (q (q (q (w 0x12644ad84c908c2 0x11144c9889f07fe 0x185c40585c90e62 0x21c4497865d0c6e) (w 0x1cd41be85d10c86 0x107c20e87270e5e 0x1cca144c6090e5a 0x17dc21f828901f6)) (q (w 0x65a07dc72d1026 0x221425284a70642 0x1572144c4b51266 0x117c31383ab003e) (w 0x12cc4b1818b08c2 0x137c0d0872308e6 0x12fc24c849f110a 0x1c9c1ae871f0606))) (q (q (w 0x131c395841f0dda 0x25a1acc733088a 0x7b403983d701be 0x13d400483b50136) (w 0xffc03a83610c66 0xb3c1c183030806 0x12b425f85e10932 0x11cc17884df058e)) (q (w 0xb4416d82e508be 0x24bc21f836706b2 0x159c2e486170c6e 0x202c32e88710bee) (w 0xa2439984451026 0x1cc422880fb098e 0x107c393872f007a 0x10843598737083a))))))) (q (q (q (q (q (q (w 0x1ca4304872d0e56 0xbfc417403d805a 0x112c21f407388d6 0x9dc14785b680eb) (w 0xd9430d898a812f 0x1cb44c6831d06ce 0x26e016872905c6 0x24e4063830502d5)) (q (w 0xd9206fc415119e 0xb3c1888875130a 0xb8c06f83b10776 0x5fc1b382fd0c36) (w 0x114c0708471131e 0xf439682e30136 0x122a04dc02d0e52 0x39c36940df85ba))) (q (q (w 0x14406386330206 0x5f60be816a81f7 0x11cc26484df0e69 0xd8c25682d108be) (w 0x10fc07d849906ce 0x17dc2b38617125e 0x204c405865d10e2 0x20b41818733088a)) (q (w 0x1ca43968411082a 0x26c398803d005a 0xd9c2c040fb8e6e 0x185c31b843f026e) (w 0x1114409865d0bee 0xf439682750e66 0x1cc4228802d0e52 0xf607d87370136)))) (q (q (q (w 0x169a04dc341059d 0x2b416582db0222 0xa2427b88ee815b 0x30c33883810e6a) (w 0x2b61b380ad077a 0xb4428785f10e71 0x1a41b083630b52 0x1ca439a88470ce2)) (q (w 0x1084359803d005a 0x1cb421f83670c12 0x159c056843e8187 0x1ca4409880b0bee) (w 0xf43968609005a 0x25c29c40ad8e56 0xc0c24c84ad099a 0x1a42c5836102ae))) (q (q (w 0xd9c1be86710ab2 0x16fc30b843f108e 0x204c32e856710be 0x1c9c39787351016) (w 0xf4274802d0e52 0x1084359841d083e 0x25e399872d0c12 0x1fc44a580b70e45)) (q (w 0x144c1d985830b62 0x1a4439c85ff0bf2 0xfac445843f059e 0x1ca438d8367071a) (w 0x117404b8845005a 0x1cac01e8609015a 0xc5416740978e5a 0x25dc1de82db05ca))))) (q (q (q (q (w 0x19c4034836306c2 0x1acc39a80c3108e 0x1ca4304803d0842 0x1cb421f8367005a) (w 0x12fc4ae849280d3 0x113c4bb8233059e 0x217c21f836700d2 0x25c227880b0ace)) (q (w 0x1cb401e802d0e52 0xad2034c72b015a 0x16fc21f8529099e 0x21c4409885f0fe2) (w 0xd9c40c40979016 0x2d401086d306c6 0x233c044809d115e 0x2382056c0c705c6))) (q (q (w 0x1b4c39081010ffe 0xf6c05a809d1342 0x140c04882db115e 0x25dc27d850107f6) (w 0xfac34880ad089e 0x20b439c8311018e 0x9c420888a5082a 0x1a401e872d0772)) (q (w 0x104201ec02d0e52 0x1a618888750b02 0xe04423841b09ad 0x2de1718362815b) (w 0xf2061c3e50079 0xf44a0897107c6 0x111430540fb8186 0xd8c05b82d10e62)))) (q (q (q (w 0x1ca401e8941011e 0x4741ec40b7805a 0xf448f832d0e72 0x40c02880b68223) (w 0x1acc08886d30196 0x171c39a803d0cca 0x30c39c85410b06 0x23c07d87330466)) (q (w 0xb4394803d1282 0x1c9205bc7370e56 0x14f413b828b110e 0x137c0e381830a5a) (w 0x23c07984bf09c6 0xb4394803d1282 0xf423f891e8187 0x89438f40c38186))) (q (q (w 0x30c07dc2c905ee 0xf44a0808f016e 0x1ce205bc02d0e52 0xfd434883f301ea) (w 0x1cc423a88150176 0x2504047871f0ffa 0x1cd4164802d0e52 0xfcc39c82f705fe)) (q (w 0x3ec01e80b70176 0x250404780b70176 0x2de01e802d0e52 0x2dc034c0691245) (w 0xb43948941011e 0x14b44cd402d807a 0x146429b403d8922 0x79448c828b016f)))))) (q (q (q (q (q (w 0xf426f84e50982 0x1304102852e8187 0x1534061872481eb 0x152439a85450e72) (w 0x14e443c828a8223 0x8141e8852e826f 0x4dc25f84c1059e 0x153439282fb007a)) (q (w 0x152439a85450e72 0x146429a41378222 0x21e40f0828b1232 0x4dc396415789c2) (w 0x19c40658396826f 0x4a409786d30d66 0xb42a58725023a 0x12a401f804e840b))) (q (q (w 0x3cc25d834307f2 0x81418183090e66 0x1ca43958129025e 0x1c942a18739026e) (w 0x206a01fc02d0a96 0x110401f404f814a 0xfe01681370e6a 0x1ea102c3e5026d)) (q (w 0x157c16c804d002a 0xb1c2e9824f0baa 0x140c21183710a4e 0x14f42058355041a) (w 0x15c42ee87131232 0xaec22e88910fe2 0xc240e3818303c2 0x124c2bd857d0afe)))) (q (q (q (w 0x12fc400873309c6 0x15c0658971065a 0x1acc33883dd1246 0x4a409786910da6) (w 0xbfc05d812d023a 0x1bb4393872f08e6 0xb439c85470e4a 0x13628a8536802b)) (q (w 0x5426f84bf1245 0x4dc394872b040a 0x4dc220803f005a 0x3d41c54015805a) (w 0xfe167803d0a2e 0x1c940888387071a 0x1cd42a287390a9a 0x1ee00a802d0a92))) (q (q (w 0x137c07ac52d0a65 0xf94396412f897e 0x248a0f0c07b026f 0x150c39a80bb08fe) (w 0x1cb401681e10e72 0x1cd41c780fb00f6 0xb40f087390a86 0x5603d872d002a)) (q (w 0xb3c03dc3cd064d 0x81625f84b503c3 0x44417d803d02ae 0x152439287390e6a) (w 0x54016854d0a8a 0x257a088c137007b 0x1cd41f180bb040a 0x1cb408887390a86))))) (q (q (q (q (w 0xf600a802d007a 0x152439280c30e69 0x30e01681370a9a 0xfa088c38501e5) (w 0x15243928735070e 0xbec088872d0a9a 0xfe01e802d0186 0x1cb439a838f00d1)) (q (w 0xfc39c85450a86 0x5600a802d007a 0x148a016c44d105d 0x9f4443403d9112) (w 0x1a61268750807f 0xb94061c3cd1065 0x34c2ae411190f6 0x91c1584137819e))) (q (q (w 0xe6444c415784f2 0x3400586f2840b 0x8c0dd817c844b 0x5f600382248047) (w 0x25da0ddc1b908dd 0xd042544225889a 0x1c603884168467 0x11b213ac2910a6d)) (q (w 0x12b4083428982c2 0xa2e19d8328820f 0x5b215dc9a70a15 0x17c37942d982fe) (w 0xbfc16742fd80c6 0xc560d784e2860b 0x1ecc280882d089d 0x22404880c70b66)))) (q (q (q (w 0x38c36085c30776 0xca642680ed0eb6 0x22241a1c3ed0d3d 0xa419483598482) (w 0xa6c480432991ea 0xa7401443298652 0xa7621780c70b66 0x20cc1c6c4ad0715)) (q (w 0x8c42d689090932 0xb9443d809d0042 0xa7435680e30e16 0x103c18f830303ee) (w 0x23c444586eb048a 0x21342e1831107d6 0x23a44838445085e 0x1b5c1508900853b))) (q (q (w 0x195214ec42f053a 0x238443d8651013a 0x7b404885030e16 0xa74374850109f6) (w 0xc7c474845d089e 0x222c3758245081e 0x170c18883eb11e2 0x13fa14ec42f109a)) (q (w 0x11cc1e885290aa2 0x11c4237883308a6 0x27438589390042 0x1b8c467808905c6) (w 0x1bac4788245053a 0xc7c207888b07d6 0x170c29f88e90622 0x240214ec42f109a)))))))) (q (q (q (q (q (q (q (w 0x104385839780de 0x170c04482e306ca 0xb941cb8364874b 0xec420843978b86) (w 0x22c38543b3859e 0x18c1b143b58826 0x2e438543d985ca 0x25441da43f58166)) (q (w 0x104a1dac84d0b86 0xffe18f83650082 0x100e035806f0e15 0xd941cb884b0e15) (w 0xe5e42683bb0b86 0x5440d7816d0389 0xa6c28c816d852a 0x14cc28d8539054a))) (q (q (w 0x39448088ff0682 0x105c023804101de 0xb9416d870b059e 0xeec22e85c3072e) (w 0x3be42683b10772 0xc7c385806f11f1 0xec416782db0776 0x21342e180ef0622)) (q (w 0xa7420a40ef9202 0xa7647a884d0822 0x1b840778901054a 0xffc1fa829c81df) (w 0x1b8c17186e1119e 0xa7642685c301de 0x222c167896d00e5 0xb8c474831108a6)))) (q (q (q (w 0xee42e180ef0dc6 0x105a1cbc84d0762 0x3bc3718397074a 0x235a077c29d109a) (w 0x11ac238847302b2 0x11bc3248914853b 0x514118893910fa 0x114c27f81ed011a)) (q (w 0x23c43da8245053a 0x14fc1f083d107be 0xfd447a809d105a 0x3bc21782e307fe) (w 0xe5e2e188cf109a 0x914292815910fd 0x222c17f87b508de 0x13fc1888503059e))) (q (q (w 0x23d404e853f1252 0x23c4046808907ea 0x20cc010870b0156 0x10bc17183ff072e) (w 0x170c467884d01de 0xb3c18883b48113 0x224229846b05fe 0x233c41683ff072e)) (q (w 0x22642685c305c6 0x21341ff83b507b5 0xa843ad40ab8b86 0xe5e11881f71202) (w 0x11cc29486510b62 0x3bc21787b50a7e 0x91404e8396874b 0xfd447a888b0f6a))))) (q (q (q (q (w 0xfac47883db07fe 0x21342e180ab0622 0x12621dac0ef085e 0xed42d68909071a) (w 0x1ecc0558303120e 0x3bc217882d1166 0x22445885c3109a 0x12b426f87b0871b)) (q (w 0x2424324849911ca 0x1f6c1cb85ad10fa 0x1ecc45983a5071a 0x20b448380891162) (w 0x1ed41228303013a 0xffc1fa88f51116 0xc441f588f107b6 0x10bc42685c30156))) (q (q (w 0x840a240ab81de 0x25dc2808833011a 0xf6c22783ff0156 0x22442685c3105a) (w 0x23618884108113 0x105419482a51201 0x1c2c077842f109a 0x2262e1808905ca)) (q (w 0x2ae0a881d71171 0x222077c8730051 0x2262e1884d114a 0xeec2e184031065) (w 0x2241e9884d0762 0x24ec42940899202 0xcec1d1432986ba 0x13ec110820a871b)))) (q (q (q (w 0xa2c1b143978a02 0xe9642e83628517 0xed61ed82f705d5 0x14021fac3b90a01) (w 0xffe1dc84fb0442 0xee41ff820b0a01 0xffe15480888417 0x11ac238817f02d5)) (q (w 0x30e06183da82d7 0x21ea1acc3590e89 0x20942524403879a 0xbfc237440f8956) (w 0x108e17184708837 0x13ba225c2e302d5 0x42c044446b888a 0xaf44ca82d68917))) (q (q (w 0x133631b84f285af 0x133e396842b0e55 0x133a26cc1f7045d 0xe9446744cf87fe) (w 0x20ca1d2c2e31262 0x133c20a83cd07a6 0x43c1ff839b0916 0x225c16740898112)) (q (w 0xe6e242846c821f 0x1e8a1ffc3670cc1 0x1114278448b888a 0x13f41348536899f) (w 0xc1429742698a1e 0x13ec04a8269043a 0x19bc4bb850f09fa 0xcf4255421d8a1e)))))) (q (q (q (q (q (w 0xf940444269894e 0xbe2a4802e860b 0x1d8c37380c90d91 0x142e2a4893c89ef) (w 0x3400580070ded 0x1c00585d68a4f 0x344354551801a 0x11c22b2c0070016)) (q (w 0x11342364571889a 0xdd41c087968b03 0x1d6c21086b68b53 0x16ce25a84e08b5b) (w 0xed22dbc30906a1 0x11143a445c3877a 0x7640eb85508ba3 0xc8c07284168bab))) (q (q (w 0x17c616683a28bc3 0x23ba269c47509a5 0x1382304c4b50fa6 0x130429c460b890a) (w 0x186c0d789728c37 0xe2c18046338982 0xa3414981330982 0x18b2099c4c10a72)) (q (w 0x11cc03a46438842 0x14cc28186eb09c2 0x224370854d0dfe 0x1b64099839f0732) (w 0x18cc29c81af051a 0x14d203ac4c106ce 0x13d2099c519050a 0x12fc4454285918a)))) (q (q (q (w 0x191e25a85348c67 0x14b432ac6330a65 0x13942ea86d28cc3 0x1534430843e8bab) (w 0x9dc18083050dc2 0x1b641b385390716 0x17540e381e509b6 0x171c2f982b083cb)) (q (w 0x136e2a6843f0bfe 0x136c36c82550a5d 0x1b8428b853704ee 0x12fc07982cf0112) (w 0xbec1b381e509c2 0x79633085510baa 0x14ba12ac5190a65 0x79428c85370446))) (q (q (w 0xc2420541e58cc2 0x136e1ce82ce8447 0x145e17f82f70ff9 0x1f5434683e70dc1) (w 0x17ac41185dd048a 0x10c42eb82070daa 0x25d436f83030636 0x1bac2a184bb09ce)) (q (w 0x113428084fb0a06 0x17ce246846c8bab 0x5440c884950055 0xff42ea83248323) (w 0xc9617186dd05a2 0x1b9c19284150dbd 0x65c0b0846d0912 0xc96025844d0aa2))))) (q (q (q (q (w 0xc9424ac1ab0a71 0x1404a82030122 0xba42eb43258946 0x14e2192c04b064a) (w 0x9b6251832504da 0x140417483bd0bad 0x9b6226804b04da 0x9b413482df12f1)) (q (w 0x89441c426d889a 0x25f2136c26d12ea 0xb7c136432583fe 0x12f442b888c84db) (w 0x13f40ff89550aa2 0x7fe226850f043a 0xc942a8426d84da 0xc0ca819302d6))) (q (q (w 0x1ff4226847102fe 0x59c0cb419384da 0x13f404a82010bae 0x154404ac51509f6) (w 0x1134238817f035a 0x8060c9826d0ffa 0x113423881550129 0x14e204ac19304da)) (q (w 0x2542a881ab0402 0x1ff4226847102fe 0x1d4271409584da 0x7fc25a807280eb) (w 0x113404a84a704da 0x55618e8360812b 0x64e1c8806706c1 0x7fe22288290bd5)))) (q (q (q (w 0x1ba2100c08f06c1 0x16742ec4095812a 0x154625d853884db 0x16763a683730e81) (w 0x14e429b83410b45 0x19c2cf45a385f6 0x175621989668b3f 0x23322ebc00d0ca5)) (q (w 0x10d440045d98862 0x198621988488ca7 0xd6207dc2fb01f5 0x15244064359855a) (w 0x19c62a682b08ccb 0x17ba359c5431055 0x151c46045ef8862 0xbe216802e8ddb))) (q (q (w 0x199223bc54908ed 0x15bc02e4665885a 0x84012456f8aaa 0x9622284608043) (w 0x65a385c31d082d 0x1c4e25384a50096 0x1e3a391c59302b9 0x18a2396c67f06ee)) (q (w 0x1cbe003800b001a 0x127a399c3090819 0x130403a47d38612 0x2c006814680eb) (w 0x340a047e9800e 0x1a1c1bb87988ff7 0x16ee2c485ba8fff 0xb9a400c4750a45))))))) (q (q (q (q (q (q (w 0xee427d42e780de 0x20364cb85d289f7 0x8c2407c5850e45 0x15c41d481b83ee) (w 0x340038142903f 0x2c0038702904b 0x12fc29c4703801a 0x1afa415c2cf1053)) (q (w 0x121401548398192 0x20ee287852e8057 0x21163c783090f39 0x1c1a41cc0d71071) (w 0x1c1e308886d0842 0x2c006800710d9 0x212e2a2881c9093 0x213606680d70d59))) (q (q (w 0x214e21884330db9 0x3a42bc0cb0d6d 0xee420a400f8016 0x1c3e21a870e90bb) (w 0xac2430c0c91301 0x151c3e748758482 0x90c40248798a96 0x19c61268670900b)) (q (w 0x57a43ec16712b1 0x19c0aa487f803a 0xefe1df8904910b 0x57e2ab858d02bd) (w 0x1c244bc9090935 0xc744a64899863a 0x22c6069854e915f 0x17ca459c4850a5d)))) (q (q (q (w 0x10bc12945f382c2 0x12dc18984a8885f 0x231e054854e9183 0x16ca466c1870389) (w 0x143c29b48d78912 0x20361bc880c91c3 0x1432474c0511199 0x16342ab48f1878e)) (q (w 0x87e10f88fc91eb 0x16d247cc50311dd 0x150c40048fd83ee 0x1194177848291ff) (w 0x33c45842ef88c2 0x231a232c557019f 0x12fc1674483814e 0x13c447884f49163))) (q (q (w 0x162c3228447118f 0x8722c5c5570abe 0x144c29b48f1889a 0x241625a84e29203) (w 0x105a217c54d085d 0x12a2483c4ab008e 0x136a48ac1a90362 0x9fc37f43998732)) (q (w 0x14f613b853c89b7 0x17043f888f90a45 0x6ac30d49198562 0xcce19984b2923f) (w 0xe76243839d09c9 0x134a494c20712dd 0x18162a384750c0a 0x372499c2430d69))))) (q (q (q (q (w 0xad206ec5550aee 0x15de11f8555839a 0x844140c5bb0501 0x24e611e85568b77) (w 0x37602c805b01b9 0x24f60d981af0c15 0x16a433d83730d09 0x16ae06585aa8b53)) (q (w 0x19fa4a0c48d08dd 0x79c2724943823e 0x1a4a4a4c3930922 0x1a5a034c8d900d2) (w 0x209248ec8d9123a 0x10842d548258016 0x1a2412186728b57 0x254612182529297))) (q (q (w 0x1e92191c3230951 0x18824aac6c90196 0x254437549598a9e 0x12fc07a49518daa) (w 0x2244197840a81eb 0xcbe20f865d0b1e 0x3e003800d001d 0x1cea110c2210bad)) (q (w 0xafc387495b81ae 0x3e4204470f857a 0xd42ad40f98816 0x24ce49986cc92c7) (w 0x25963a082430f35 0x259e0be82430e5d 0x2c003800d0c01 0xfe2a6803e801b)))) (q (q (q (w 0x25be06c80db0ab5 0x1ae220cc3a70831 0x10842ec49798842 0x6a60d488248bb3) (w 0x176435b497b8306 0xa3430d45d98ec2 0x1d8c4008766851b 0xa442b248018ebe)) (q (w 0x261618e840e92fb 0xcd43f883c90575 0x21c423a86b306fa 0x1c4a15dc84b0c5a) (w 0xcf4271498b896a 0xfee16683fa931b 0x263e05980b9028d 0x1fea039c2e300e5))) (q (q (w 0x2052003c00b000e 0xb8c419400b88ea 0x16b62d687588ff7 0x21bc271833d0e3d) (w 0x237c211499385c6 0x26561b9869a91bf 0x16da4cdc1430955 0x10b449f45b78862)) (q (w 0x134e2a184d2885b 0x7d2056c5490159 0x10ac2d541f5827a 0x14ae21a852a8b57) (w 0x10b2215c42b0c85 0x10c4111442d8a8a 0x151628984c48447 0x186a321c5471009)))))) (q (q (w 0x10c407c48058526 0x207e218881e81f3 0x2092165c2cb0be1 0x3343d045f1835a) (w 0x7c16b493f8d8a 0x141416b499f88c2 0x12a40db836085af 0x26864b08922836f)) (q (w 0xe3c46f49a78772 0x10843d448df85c6 0x26be08f86a29353 0x1db24d8c2a50029) (w 0x1ccc3b5497992f2 0x399c7750eda 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600871),(5,4722911480553876996152),(6,1080962878159519856),(7,810742502202146832),(10,1425502),(16,14094033031),(17,100067437764751),(18,13208386729564038815782),(20,12885680192),(21,75264524642109965081100456),(22,74962367014719950362837190),(23,193521630584911),(30,62478746394127924395127306217507848288),(31,3579091724402713559069),(33,936862535503929483),(38,16308994229),(39,28411823044005510452027406),(48,1085494518957637836),(52,1116992773347090489),(54,1914089222441615402),(56,14698496147),(57,1117024664487215311),(58,1085464278830661662),(61,1053962723623813324),(68,1835103),(70,120410617798861),(71,123709286916303),(74,1058472916629209118),(75,38690090848694061817667640),(77,130306356682952),(85,9150670557827942441133),(86,4169432588352227770385),(87,15839436988),(91,16711647413),(93,133605763907758),(97,113812742258830),(98,1085491219147604166),(103,117570471193471488694116358),(110,14955417426364607916704153666395979791),(111,1121523315976560841),(112,127558852821199),(116,1630361895557636173),(117,8634112159971199967296),(119,7084094723637429895224),(121,16711950540),(122,136905372803277),(124,57491443542417847953778846112267059206),(125,132505782575305),(131,132502963200081),(132,114363102478495),(134,2028448957264014187361744988487686),(135,132505379897520),(136,113809520967815),(151,136905372598477),(153,136905036882101),(155,123615100291544634567647238),(160,91819019944070),(161,94018043199622),(162,98416089710726),(163,124804368777350),(164,14905419600110310195234),(165,92918531571846),(166,95117554827398),(167,99515601338502),(169,129207314849999),(170,1058466322915647630),(171,11806492703664504217625),(174,1324087979945549830),(175,252569993078367505851036745734),(177,1044962120432017577),(181,8523413684433464967302),(182,313091682872998208164800610350533086134406),(183,12885426206),(190,819754099772031030),(198,1342104577746755594),(199,1342130966025822218),(200,5030631863957386563715866889134251),(201,1013423729169260689),(203,837765199746654346),(204,1053944578930204810),(212,98967926169768),(219,71335294263840300300902575),(221,1044962120431968431),(234,277328793864097631546246447120),(240,1053962723154034888),(241,29319919527907518688133149),(242,1121528809910419486),(244,247616118703174372530829410332),(250,2028404386284037923462673126735878),(254,2312442300355490579888528234397714),(255,38689869460746878073749542),(256,1013426478284095630),(258,132504909906065),(261,8966135553747634798738),(269,126034796609696959604080660),(270,1121529913650462902),(271,1482931),(272,134702188298408),(273,12765628834750780792858),(274,133606435250389),(281,1058460825156141226),(296,136904768413877),(297,576512433712496696),(298,16712040629),(308,129207784546474),(310,2711851),(311,120410281820299),(312,16712098011),(314,16376045725),(319,1085496717980950733),(320,247606446115881701997610811420),(322,1896078671618916402),(324,1044962122311000233),(325,70730204160228680669446282),(326,16174817453),(334,571996609764141094017264181270),(349,2596448045215476163395107301343298),(355,14499591248083033849922),(357,1008923428546789520),(363,2454461274771351914339831692976134),(364,1049465169229701254),(371,1040445326933483655),(375,891425031574052344718489354278),(378,132506990485703),(382,7637771781922016583734),(384,132506252378321),(386,2039903),(389,1099011915513651410),(391,12175328513094859710474),(394,1085497266528559277),(401,1062978719373934731),(402,133605830877365),(403,1053962723422486732),(404,1085484072322023622),(405,1933373),(407,4722803383716654194714),(409,1639371844329496620),(417,136904230830104),(419,1855553419583356976),(428,1008906378532102201),(429,8080619774016320880783),(431,16376537293),(453,1933525),(454,8265082710607321956496),(458,14697521179),(459,8966135548799832473746),(460,132505379938449),(461,1121528813870399654),(462,1085494517279621265),(466,127007485771918),(470,1522266157712302098),(471,1522279351851835410),(473,120410215104712),(474,1035943376841785478),(479,133605361148051),(492,114363102011527),(501,1671321),(504,16711778457),(506,133605831172274),(508,15772237997),(509,1117015866649149592),(511,132502963167313),(513,117111881121927),(519,8670987639222433071242),(524,120410080493651),(525,127007083511974),(529,127008761307302),(531,14698102859),(532,6774938898422957770335480774737990),(533,70375254482973),(534,1585333595798102089),(535,436884902009831455),(547,194620672491619),(548,136905506963666),(549,8523413689381267292294),(551,15705358563),(552,16242229475),(553,16242262243),(561,13208413754460270542886),(562,16616688732437931716369072554770653190),(565,13651113095330943262802),(571,13577312604388663763017),(574,262473513392650549699564290058),(575,136355684163789),(576,2271889873848535090615370251567138),(577,117570471175457090184601610),(581,8634058074443668545626),(585,9150670557827942711496),(586,15839109291),(600,11584848044704326213661),(601,1639371844329504812),(610,134156526633164),(613,11806492734453178703928),(614,1878064824006098994),(615,13651113095330943262770),(617,13577348635934797389872),(620,11437499272096421175334),(621,75264524664632913973436616),(627,129207784661197),(635,8855274911783164182555),(637,134156727894235),(645,13577312604388730871887),(646,1675405039931916340),(651,133606435250377),(653,136355684122836),(659,837768498281513018),(661,576504185093308433),(664,133603951558803),(670,16376496189),(672,28992077918),(674,1094506666551582924),(679,14351864145614343323654),(680,15772262588),(681,14499438098204019736582),(682,11806492703664302792721),(683,14315123789751604543522),(684,14315123807345938333762),(685,14942159955973048975366),(686,15089733908562725388294),(687,15089887040847405711394),(688,123709756661963),(689,3449143),(690,864790096045736000),(691,3514655),(692,3547451),(693,1058466322915647686),(695,193138594659002634868287946758),(696,1094503917571063974),(697,3449113),(698,3514649),(699,11806492703664235683857),(700,3383583),(704,1094503917638443174),(705,3547423),(706,14499591230488700059682),(707,120410080862362),(708,14794739135668052885538),(709,503637843795665278203456558679590902759458),(710,3186983),(711,576514084926357584),(712,3186987),(715,3219787),(716,136904701657289),(718,8855364996965891448886),(719,113809252556943),(721,1712316),(722,3252597),(723,14094508182),(724,1080977169931051089),(725,4722803382063359827990),(726,8265123232005697019962),(728,3547447),(729,132506923630768),(730,4722789854223926706202),(731,12322906976431257542726),(733,247606446115877198397983440924),(734,80273610948675),(737,8966153560996902494342),(739,3547457),(740,3514715),(741,2842911),(742,14647165200672710262850),(743,3285353),(744,8486321992267675230262),(745,15052993570294320398402),(746,12765561280205473407007),(747,98968060395688),(748,7018293135022669957784852675117087),(749,3383631),(750,3481935),(751,3514703),(752,129207314391179),(756,72846303964404896910131344),(757,28455207006),(758,3039579),(759,32342381650910976496230442),(760,130304208887976),(761,1121523315976298665),(762,1035908187906162790),(765,4722803376019267469382),(766,1089951383434608754),(768,1080944184179867760),(770,7627097171416228316220263823319101),(772,16175161525),(773,1121528814205984944),(775,1121528264315732168),(776,702641815480746012),(778,3383659),(779,3416427),(781,16174776493),(788,1116972981198831736),(790,70375254507612),(791,1998909),(792,1053922586415644778),(793,16712081645),(794,3383667),(795,3416435),(796,35063092006408789468790858),(799,14698496027),(801,544987236320862256),(803,134156593750204),(805,8707921672962785788108),(806,1121528813870252237),(809,1288072926217846801),(810,16712106225),(811,11806492703664504242205),(812,16309387477),(813,851278747542053002),(814,27918336094),(815,100616992120970),(816,1288079525166702606),(817,136355549806721),(818,1585329197751697487),(823,16376488141),(824,11806461196059701379097),(856,9150670554527931408584),(857,544999334170386526),(872,133605831123122),(886,8892393607397393309752),(887,1121528814205984976),(889,819735405792378934),(891,837749804301860922),(893,1999021),(895,136905037021384),(897,927840490828922958),(899,67707889381477186628796509),(901,129207314800794),(903,355821206282387470),(905,8707921672960638042284),(907,1058462474557808840),(909,8634116677870720508108),(911,8634058125577939419334),(913,1765440743427858438),(918,8265069165717538734161),(919,1116991675178483832),(921,7018293144695921616952871096942618),(1001,13355924648408021327914),(1002,12322934001327489499206),(1003,196819561537603),(1004,196819561537571),(1005,14228791499),(1006,113813011112078),(1007,3383655),(1008,1445707159513022486),(1009,9150621011627119288416),(1010,1288079525166702614),(1011,708176663915671796788658708502),(1012,124806650757288),(1013,1058459725644046478),(1014,932357836364963985),(1015,316941062212147251711515475982),(1016,3449209),(1017,3088705),(1018,544999330948808729),(1019,11806425166163170754577),(1020,8264979067335235330075),(1021,127007821783182),(1022,1094503917638443206),(1023,8929151952371149840465),(1024,7626800101776549144912080545464376),(1025,1585320400517603359),(1026,16174653597),(1027,8486484160886587252763),(1028,10551960980964509982742),(1029,28723642462),(1030,153824247165813226898073070772647151149090),(1031,247604330274300416515931127814),(1032,576512431430483982),(1033,27717009502),(1034,576527279736995896),(1035,3088695),(1036,4722803376016045850646),(1037,11437499272096421175318),(1038,70375254507600),(1039,4722776353870404902929),(1040,1085496717980852429),(1041,576527280542302264),(1042,98967590625448),(1043,3481959),(1044,16174915772),(1045,132505379864764),(1046,129207314825423),(1047,9150666051479267770566),(1048,16309248202),(1049,116562125701262),(1050,4722789853673566847002),(1051,15200662105624205197377),(1052,981870484633411611),(1053,136905507012792),(1054,269902968788123804504984715298),(1055,8855419025868775497821),(1056,8855139778499468304443),(1057,792347517355773034457530327096),(1058,8265123242997524987979),(1059,1585329197751713809),(1060,1008905284121591904),(1061,66526963810384),(1062,711654509138894875),(1063,1094477525801844870),(1064,11437526296992653131814),(1065,113260301639771),(1066,10551974489564368805902),(1067,6862891406993494630427),(1068,2629947),(1069,132506923630800),(1070,16309248154),(1071,3514721),(1072,86441664356074460052430873),(1073,901329760518984575619112189995),(1074,3416379),(1075,1008911882130563130),(1076,1008926176184377434),(1077,864771402066083904),(1078,1008886590141939808),(1079,127007553347786),(1080,28186771550),(1081,544999330948808760),(1082,11806492703664571342873),(1083,7505387856700126030729720984199195),(1084,136355549028417),(1085,115462613680263),(1086,1040455772629491847),(1087,1324114368224616471),(1088,1121528813870252208),(1089,1292563883072307222),(1090,8670956117324985655441),(1091,576512433712496688),(1092,9150593972441799458873),(1093,2040012),(1094,1094504467595583658),(1095,576512431430516758),(1096,3416411),(1097,136352327802993),(1098,123616539322239865447612450),(1099,1914089222441812010),(1100,129207314800787),(1101,136354475802753),(1102,1085494517078286505),(1103,112443752355270242096283730),(1104,62871780463815627174445190),(1105,113261375897695),(1106,120410617798795),(1107,8486340029205837258813),(1108,8929061886975671803965),(1109,1117012564959494239),(1110,1117005967889727583),(1111,1058466322915647623),(1112,132507057684680),(1113,1121530463808970936),(1114,8634085096041432768608),(1115,132505111175335),(1116,9150670557827942449320),(1117,8486340030308973068315),(1118,3481969),(1119,133605360902291),(1120,1085496716705767594),(1121,1040445877024571527),(1122,3449203),(1123,112443752355270242096021554),(1124,15839223981),(1125,113813010628743),(1126,792729752825872427),(1127,127007687565462),(1128,2028404384168011861222355525255174),(1129,13872528070710057934904),(1130,9150639008432972570679),(1131,1085496718316142761),(1132,1116976274834137143),(1133,1080959577744744497),(1134,132505379938511),(1135,596756922740577782380224561296),(1136,16712097980),(1137,1058466322848465038),(1138,13872496541113814605880),(1139,132506923581610),(1140,792729752825061391),(1141,1933429),(1142,4722888963654916227154),(1143,16376537323),(1144,1121529913650503862),(1145,7084261359569871495198),(1146,10884029392041627942946),(1147,13651108582383788974135),(1148,16175161461),(1149,136355885498548),(1150,38689869402176441069002778),(1151,13872496542763753201720),(1152,16309199036),(1153,1540213),(1154,132506923434160),(1155,1058470171944501387),(1156,3481963),(1157,1933493),(1158,11585073225236054728730),(1159,1540205),(1160,1085497268072218825),(1161,10551974509357457203214),(1162,129206173704365),(1163,4722803382617142607898),(1164,596758128050367127568916119608),(1165,4722789854223926640666),(1166,1116998270905163831),(1167,16174653611),(1168,1013425378772484246),(1169,1843404),(1170,851282596369686674),(1171,936862535503962271),(1172,1094498968963309715),(1173,14161641672),(1174,7084401006900703273116),(1175,3449191),(1176,127007486197902),(1177,9150404801458388541468),(1178,129207784562893),(1179,4722789864667407892497),(1180,960671696029278924051612762146),(1181,132505044336841),(1182,1121528813870096557),(1183,8486484144393913065499),(1184,1121523314097201318),(1185,1008892638462214160),(1186,4722789871266356781078),(1187,4722789852024635015190),(1188,1121528812259319953),(1189,9150404794861318774800),(1190,114363102478471),(1191,289712427268365160154757873716),(1192,614073271440088721703345553438),(1193,13208413754460270772294),(1194,8855419025868774957083),(1195,1103511116020621519),(1196,13466420430076284846086),(1197,6863008500583537827867),(1198,16712098028),(1199,16644980972),(1200,129207314825421),(1201,122406174399872410482499590),(1202,9150512902143969075257),(1203,74960116241692341310070841),(1204,576522881220722767),(1205,1085494518957547718),(1206,132506655146185),(1207,122407096840672632358789126),(1208,1117025764267163848),(1209,132506990485680),(1210,1094504467595583690),(1211,16309305557),(1212,8043645193034236928064),(1213,128105185681579),(1214,7084400999203316408384),(1215,1085497817022742734),(1216,10551960978765486702617),(1217,130306826453197),(1218,71032730817082911062605962),(1219,1117025214511497424),(1220,16175161557),(1221,8892389113697733558444),(1222,1085481873164558512),(1223,124806851911818),(1224,16175161548),(1225,72846414748459278496555184),(1226,7600743167640612773912),(1227,123616834470152191827386402),(1228,13208413748962376736809),(1229,8670987639219748421766),(1230,819750800968704143),(1231,59485062437019639940388342522091995207),(1232,129207717552338),(1233,1121528813870244045),(1234,1058460275534569670),(1235,133606435201243),(1236,9150566911255912357917),(1237,13355924648406880313355),(1238,1040455772629557383),(1239,1035914235689615384),(1240,1499230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x258a4d9c11f0d09 0x1a224b1c149002e 0xa9439c49b5823e 0x4f409f84f4936f) (w 0x10e0258042827b 0x1a524dcc11f0d51 0x92c2aa49bb87d6 0x1ac635882ce8aab)) (q (w 0x81e10383bd0a01 0x262c48fc91f11cd 0xb2419e8492937b 0x2aa4dfc71f06ba) (w 0x16fc26540ab8972 0x6ac4c544cb9026 0x24c280498b91ce 0x11143e940938122))) (q (q (w 0x1b7c21a878c9383 0x270e153885390a6 0x15161c28545011d 0x23c16783111299) (w 0x22405c83e30806 0x25364918088811f 0x23c4e2c2a51145 0x1b8c21a8792811f)) (q (w 0x1b9c21a8796938f 0x23e153808e9393 0x272e34684350d35 0x27361dc89611299) (w 0x138c2548915032d 0x1e8421986e2939f 0xf8c15280ba93a3 0x1443d83c10112)))) (q (q (q (w 0x2e404788530806 0x22940a2408f854e 0xee42808929011e 0x2e411b83b48173) (w 0x2e61dc808f0a02 0xee405c89a1089d 0x10cc37340b98112 0x10cc36942378f4a)) (q (w 0x10cc34643c18e56 0xf4c1ae44038d3a 0x24a615283c08da7 0x197a05cc2a70172) (w 0x48c14a465f854a 0x23ec14f82570a6e 0x2e414c865f0472 0x5340a2814f0282))) (q (q (w 0xf9404780890296 0xc4449040b98112 0x2cc1dd8071076a 0x24a4044808f0172) (w 0x1e8c21986e48173 0xec402082008297 0x22418f88a5082e 0x248c4c1895e8083)) (q (w 0x27120a6c08907aa 0x1042020c0b90082 0x10d43cc40b98632 0x1b9421a8794829f) (w 0x53e0a786e88403 0x1ba2020c0411251 0x10211cc7a70866 0xf8c3584041854e))))) (q (q (q (q (w 0x95e1c783e507ba 0x263c29843198112 0x237a1dac453028e 0x5944c9807d054e) (w 0x26941da882f0846 0xf941f189230622 0x21bc1718363008a 0x116020808f0112)) (q (w 0xee41e98453105d 0x140c13b87f4811f 0xa6429985390052 0x22b449183b59306) (w 0x11404483e71396 0x2241f18041011e 0x25841dc89708083 0xf741f189230082))) (q (q (w 0x2e419340418112 0xf9415380408173 0x10c439540418112 0x1044e143d58e52) (w 0xf9423f4041808a 0x22402084319246 0x1041dc83b48083 0x22b41f389231396)) (q (w 0xa9c429808907ca 0xd044af4041808a 0x222022c3e51246 0x248a020c0410882) (w 0x10d43a042a7870a 0x2221dac0410daa 0x23c4c144318862 0xf8c1ee84310a36)))) (q (q (q (w 0x25c404483e51246 0x2241f283e307ba 0xbb422d82d6811f 0x1264268846b069a) (w 0x146c1ed84ad074e 0x1184168801f029a 0x185431a88bd12a6 0x2394324864f0fbe)) (q (w 0x111421889c908ea 0xf740a7853f0402 0x272c1228923065a 0x2241f288ad07ce) (w 0x25c404789c7076a 0x2241f283dd07c6 0x4b60968028811f 0x22412282431396))) (q (q (w 0x1b4c208414d876a 0x23c0a7c0890ac2 0x138a022c089008a 0x1fec38d833d0046) (w 0x1d0a047c86f0846 0x80602086d50866 0x248a16bc3131245 0xb5c4378493096e)) (q (w 0x70425542ed87c6 0x90c0968402869b 0x4b61008089048a 0x23e229808f00e5) (w 0xd741dac33d12bd 0x1f7c4a982d10e3e 0xc6411b88e50c92 0x4b404789d1088a)))))) (q (q (q (q (q (w 0x214c11c804107ba 0x114455814b0112 0x214c153808907ca 0x25c2022c0450112) (w 0x2241f283dd07c6 0xae40144045808a 0x1ab2096c4e30dda 0xa6c451414b824e)) (q (w 0x140c13b88730052 0x260c2998539029a 0x1141dc88ad064e 0x1141dc84110ac2) (w 0xe3c2a2414d8112 0x536182814c8473 0x5360a689cd0089 0xc64437833d0259))) (q (q (w 0x233a096c0891246 0xadc07742a7813a 0x14cc29c850304ee 0x214c43780ef867a) (w 0xf9c20182451246 0x22410083e51156 0x1fdc33542b9829a 0xa6c0c980a50052)) (q (w 0x14040f680bb0462 0x114429835d07a6 0x19442d885c707c6 0xf9c201824511ca) (w 0x80404483e51156 0x8dc49180ef029a 0x4b415c844f13a2 0x8041f38403048a)))) (q (q (q (w 0x214c04483e51156 0x214c0448239029a 0xd32022c045029a 0x1f7c4a983c10886) (w 0x274416888e50c92 0x21bc1b0835d048a 0x8041f382d70806 0x11417682371156)) (q (w 0x534044885307ca 0x1141c2894c808b 0x116044814d10a6 0xcf420b40ef8216) (w 0x1144af810b025b 0x1052085c0891246 0x3be08583b901de 0x11407782a907a9))) (q (q (w 0xf744d3897081df 0xb341db83268217 0x8061548044829b 0x1cd205dc0890176) (w 0x8de1da8045124e 0x17043f888e50e61 0x1ce429f88db056a 0xc6403482370402)) (q (w 0x46c08e808f0052 0x2241f383dd1246 0x2ec07780450082 0x22416b81088053) (w 0xa6014804501de 0xa6014814f01dd 0xc1401483e30111 0x10625a864a8053))))) (q (q (q (q (w 0xa604484410051 0x2542022c91d0e79 0x35c20440898052 0xa4405408f8052) (w 0x3be014862c8177 0xa443a80a50fc1 0x476014858e8213 0x53e3c683730f49)) (q (w 0x80644988790eed 0xe7211bc0291025 0x12d44b9423983be 0xb5e12485568573) (w 0xbb62a4854d0eed 0x1dda182c84d04c5 0x1a415a43199082 0xe76014843a869b))) (q (q (w 0x94a1dac029110d 0x5844a042538052 0xba40b384708783 0xa0610c828087ab) (w 0x190a201c02910e1 0x12d429c44098052 0x40601481008863 0x10fa082c0290209)) (q (w 0xa408144338052 0x10d601488468207 0x101a205c0290815 0xa421e44078052) (w 0x1036014840c8877 0xd5221ec029106d 0xa41a943558052 0xd46014835086a7)))) (q (q (q (w 0x20421abc02906ad 0xa43f7443f8052 0x14c6014880888d7 0x208a29fc029128d) (w 0xa42a045458052 0x163e014865c8a83 0x20d22f5c0290bd5 0xa4447462d8052)) (q (w 0x5601480148c87 0x7fa327c0291039 0xa447641ff8052 0x78e01481e28cbb) (w 0x260232fc0290d65 0xa405646b38052 0x16d601485b4815b 0x212a369c02910c1))) (q (q (w 0xa419747298052 0x1cae014891a865f 0xfa398c029126d 0xa4027403f8052) (w 0x1cd601488fc809f 0x2a15dc0290575 0xa440a400b8052 0x1f8601489b08fbf)) (q (w 0x25a2399c0290e65 0xa404b47ef8052 0x1fd60148944812f 0x2ea014c0290995) (w 0x4bc07944cb8b92 0x3cc1f7830081e7 0x12e448a84e281e7 0x12e6154801487df))))))) (q (q (q (q (q (q (w 0x1fde08087e510ad 0x412404c29b0029 0xc44437480b80ae 0xe261c4888a9023) (w 0x17f202fc05f06c5 0x107c21d45fd863e 0x11cc056443b86d2 0x204e0648102815b)) (q (w 0x20562bc85f70865 0x4361e580830219 0xc521e5c3bb119d 0x6c444043158982) (w 0x159c08041b18dde 0x2f40418100903b 0x160c2a04083813e 0x20be2e385409047))) (q (q (w 0x15aa014c5470051 0x19da41ac2fb05ee 0xa2c1b2483786ee 0x13d42f6840c8517) (w 0x11c60b284708bdb 0x52420c1e50dd5 0x172c206484783b2 0x212e09586848b97)) (q (w 0x2122429c9590965 0x1dba424c5650a9a 0xbb617687b10a96 0xbb22a5c4c10a65) (w 0x237426f852d06be 0xf9417683df1116 0xf94176888b097e 0x14d4143884890af)))) (q (q (q (w 0x6f42f441338266 0xb3c3fd84bf09c6 0xe3c1ee83e30d62 0x215e42b889b0402) (w 0x1dca099c4910265 0x1dd2430c7ad0a9a 0x2122438c7af0a9a 0x21e629c890b062a)) (q (w 0x1de2443c1f70ec5 0x1592447c7b30a9a 0x1fea2b2c72f0a8e 0xb3425f84e300fa) (w 0x215c1f282011246 0x1f412b820080fb 0x18cc43c407d87ca 0x226c42b82ed1292))) (q (q (w 0xe44176407d80fa 0x1f603e88570726 0x1f43b5854d0f1d 0x17341b8867e84af) (w 0x10341e284390582 0x834463825d0446 0x77c0eb85a51092 0x62425980150c46)) (q (w 0x185c31b85b70fa6 0x183430385df0b92 0x131c44d851d08be 0x111412b830905da) (w 0xeac206420d88b2 0x1884312854f12de 0x4ec0c581890966 0x181c2e486170fa6))))) (q (q (q (q (w 0x17b21b8c3090c1a 0x214a1d5c3ab03f6 0x99221cc18b0312 0x187c2b484b38a7a) (w 0xc241d584390fa6 0x23141e484ee8a7b 0x1f4c1d486190bde 0x3642a784390ab2)) (q (w 0xdc43ec853d01b6 0x83415e82d305aa 0x95c17684c708b2 0xf2431c420d888a) (w 0x18644628401113e 0x15343b842d58932 0x62c25943718f56 0x3641d540db81b6))) (q (q (w 0x103416a840681b3 0x157432285d30752 0x7c16980db01b2 0x1f5c3ec846108be) (w 0x18742b4892f0b92 0x83424c861f0c32 0x137c239852d0922 0x222c19684bf09c6)) (q (w 0x226c28e82ed088a 0x36612b830906e2 0x364447850f0ca9 0x366176889b10d2) (w 0x3641f4812f03c1 0xbb444d807d10e2 0x4bc4c840d990c2 0x366176889b01b2)))) (q (q (q (w 0x226c26f852d0265 0x364433863305da 0x1bba06cc2ed1136 0xbb444d80d90c66) (w 0x36e1ef839881b3 0x4ce06c82ed1136 0x75c0ec82551091 0x13820f0c2ed1136)) (q (w 0xe8c1a081e101ea 0x36417d80150266 0x1f603e889b05da 0xf7403e40d98882) (w 0x116034804481eb 0x1ac2099c92300f9 0x36407980f508ba 0x1dca07ac2ff00fa))) (q (q (w 0x15920f0c7c50a8e 0x3d40f08489062a 0x242c03e80f301b2 0x36606c84df0a72) (w 0x36606c84bf0265 0x1f406c83e50401 0x366095869680fb 0x1cf2079c12b0ced)) (q (w 0x6bc29c40f58fc2 0x78625a84da8267 0x80606b85cb0cc1 0x1b02106c237068d) (w 0x1f43b7875b0cae 0x129419d864a84af 0x13c4462840285ab 0xbfe45e85ea85db)))))) (q (q (q (q (q (w 0x13521a3c9650ed5 0x48c34d437183a2 0x100640e85ae8757 0xcc4187826d031d) (w 0x23c206819f0076 0x15a42e4826704c6 0x35c27a863d0c76 0x9b6266858e8077)) (q (w 0x101e09d813f093d 0x17aa248c2a10029 0x1224272406d80da 0x133648485ea8967) (w 0x10320fec21103f9 0x12b4302421189da 0x5e424044db8a06 0x14b611482ee8903))) (q (q (w 0xd8a29ec43108a5 0x1941b140238046 0x1b6184806c80cb 0x10522b2c2870c35) (w 0x1032139c4f904e6 0x210c3b644f98612 0x254c3b945a580fa 0x5c0c488d08b5f)) (q (w 0x190c0818265006a 0x163c43280bb0ace 0xdbc1b585d28b6f 0x68c10b88d086d7) (w 0x20c05e81770026 0x20e08280bf056a 0xac40e481cd05ad 0xdfc2ac41778566)))) (q (q (q (w 0x1e405f421786f6 0x42e1f1810a80f3 0x163a041c0830561 0x133424f42d780fa) (w 0x1d9c121875286df 0x1f410686d886f7 0x13362d2875887c7 0x16963d280d70ec5)) (q (w 0x17b60a884c11171 0x1e122f7c1f70c59 0x181615f82c30932 0x1d3c121807d0fbd) (w 0x11d414d8779054a 0x25c3d946078fa2 0x1f0c17183630722 0x19c3e882430c0e))) (q (q (w 0x1d3c14d877900fa 0x1fd43d34391854a 0x222c3548311014a 0xe441c4836107da) (w 0x1d3c14d807d00ce 0x1ba41508765054a 0x128c0cc43898552 0xb640e28043035a)) (q (w 0xd8c27284e305c6 0x77c0ccc3d906c2 0xa841c487cd0726 0x540d6c067054a) (w 0x15241c0864e85b3 0xb6434383e50f66 0x1024152874e8713 0x20243bc81d10e6e))))) (q (q (q (q (w 0xb6434383890fa2 0x14e40d584a685b3 0x1ffc09387b28713 0x14e425684d506e6) (w 0xed431582771152 0xab403e8799046e 0x9044dc42d985b2 0x155c241853e8723)) (q (w 0xe44158827904b6 0x1e2406480d30d96 0x12e437487190f7a 0xab403e82370b7e) (w 0xf6613c81488723 0x1640fa855b04c6 0x190c08180a70152 0x1f42a085690b06))) (q (q (w 0x1e641c884d5855a 0x1c643de8789035a 0xa943a784b90dd2 0x7440e587370d0e) (w 0x6b63b282d9039e 0xa940ef80670331 0x208c33041998726 0x1f340cc801485b3)) (q (w 0x11940814199835a 0x8f411f827b0723 0x8341da85830152 0xab403e8541087e) (w 0x183604e83a48c0f 0x44420b83bb0bf9 0x40c3d380c7082a 0x10fc2c1809d0cc2)))) (q (q (q (w 0x1f425c86e90a82 0x9e42ab45fd855a 0x3fe07f848304c6 0x190c29f80cf1271) (w 0x15042b481f501fe 0xed207fc2ad00fa 0x15dc07f81c904f6 0xab403e82370b7e)) (q (w 0x1e242fe805300aa 0x12e437487190f7a 0x2a4067810283eb 0x155c2a0843f0b06) (w 0xad415881c904f2 0x1ba438c87bd0f12 0xab403e85770972 0x2a40e483908bfb))) (q (q (w 0x150421f86070b06 0x1c643de8789047a 0xab403e84b90dd2 0xab403e85770bfa) (w 0x14441782a50e9e 0x54152874f03ea 0x1a1c156807d0eca 0x31c38541998332)) (q (w 0xc840ca84aa83eb 0x17f613b84308723 0xb3c19d86ef0a35 0x114425a84a91312) (w 0x121c0dd461991ce 0x186425a82f50572 0xb520ddc8e708a2 0x12d4305845103c2)))))))) (q (q (q (q (q (q (q (w 0x24620f0c9050572 0x9dc0f087d10486 0x6d42d984730862 0x1d3c156807d0376) (w 0x6ee00a87cd054a 0x135406b807b0f4d 0x1ba438c87bd0f12 0xb343a787990972)) (q (w 0x31c21387a680f7 0x694132806d093a 0x15042b481a3033a 0x3fa036c58f0c2e) (w 0x9ec11f805900b6 0x16fc15982b50c0e 0x786156807d046e 0x160c32982050d0d))) (q (q (w 0x71c156807d0a82 0x1c6425c86e903c2 0x2632132c7890f7a 0x35c3d384170676) (w 0x7840e38265018e 0x1ef438c84b90dd2 0xfb435442658f12 0x1f9429480a50fa2)) (q (w 0x1ec3d3817902ea 0x1f241e6806d064e 0x15042c182370c92 0x1d3c0f082ad00fa) (w 0x1c6425c86e90f32 0xac2036c7890f7a 0x5c40ba822f04b2 0x43a03dc2ad00fa)))) (q (q (q (w 0x71c3e6826500da 0x1cdc152874f03c2 0x1ef438c84b90dd2 0x1e640d681bb0f12) (w 0x1de2036c7650332 0x23ba036c06d1012 0x241a0ccc8dd12ae 0x2943fa41ad863a)) (q (w 0x904052846a8377 0x13e120804e84cb 0x19f2166c3671185 0x111417643cd8256) (w 0x109e45a87ac85db 0x135a119c33b0465 0x133c3d142ff85fe 0x16a439687b088d7))) (q (q (w 0xd9419d8362893b 0x13560338362899f 0xb8c1de80b307b5 0x1dcc17687788b53) (w 0xd92176c07d0eea 0xb9603782e50622 0x13fa272c1df09c9 0x22821dbc513076e)) (q (w 0x229405c405f80be 0x151e2a385548173 0x120223ec13b08f9 0xc02f448188ae) (w 0x25e2a6809680bf 0xaca21cc13b0871 0x2a159c2ad00fa 0x15243f7400b8a86))))) (q (q (q (q (w 0x42e1f2810a8a87 0xd822a4c8f30da9 0x175a04dc7dd0136 0x25ec26f454d843e) (w 0x9a425b82d509c6 0x1a74052874285ab 0x1a5412687668aab 0x1e3406b87568c0f)) (q (w 0x35c27c46198dba 0x1a7c0dd875a8c3b 0x187e370879d0e8a 0x8261de82090a01) (w 0x472311c1bb0d35 0x1f8c01e462586ea 0xf633187b10f6a 0x1cea319c5490dd5))) (q (q (w 0x90c3e7437b86f6 0x1a9a31cc74d0eee 0xb5402041218242 0xb562a187ce8083) (w 0x2572311c6230ead 0x1d0231dc8e10366 0x188e36e878d0c46 0x18f637381d10cd5)) (q (w 0x1d4a32ac8150205 0x1db43b58677103e 0x19ae36c866380fa 0x1a1e44480290f69) (w 0x9d2354c05110a9 0x17c425546cb8a2a 0xdcc3b545f1894a 0xdcc3b146e98eee)))) (q (q (q (w 0x87c49584fe8e33 0x1b44167421f8a2a 0x87e10f85d70fd2 0x98401c819d08f9) (w 0x9f4182403984c6 0x18f41da43058d5a 0x132e26582228baf 0x1d64065884d0d6d)) (q (w 0x130448840cb9072 0x1af413e876a8d5b 0x1cb6093867c8da3 0x1f43bd88750d55) (w 0x1a74120876c8e9f 0x1de609386748ecb 0x235a3c4c95b0e85 0x175c36c479983b2))) (q (q (w 0xddc1b845d780fa 0xdde4cf845e86e3 0x93435a82990d71 0xb543da47a7848a) (w 0x142e142d58f36 0x1e9e3d3868a8b87 0x5ce0bd817308c1 0x22020bdc4bd0711)) (q (w 0x24a1a0c60b0682 0x1343f44389889a 0x25b4356846f116e 0x20a416782df090e) (w 0x11143af404d8b46 0x17443a542df8ec2 0x121e23f899088df 0x12f60a98835059d)))))) (q (q (q (q (q (w 0x1f942e8c2a10ea5 0x29403e85410b06 0x216a356c6970e7a 0x1ece03e843306ce) (w 0x2942d8881b0ba1 0x19dc038859e8ba3 0x1ba421a831d02aa 0xd9c23987b30eee)) (q (w 0x17fc32884330a52 0x1f4356876d0ba2 0x1a5c022873d0ef6 0x436179810c8b3f) (w 0x82179c59f0029 0x145c16740218772 0xdd43274225844a 0x36606c876e8b3f))) (q (q (w 0x1b122e8c0d70819 0x23744df46518246 0x19dc21a87768d5b 0x10c25446e98ede) (w 0x4ac33440438642 0xd061a0888a8953 0x1e00387e90735 0x38421184dd0045)) (q (w 0x9c088402385c6 0x9e211844b133a 0x65a1cdc4cf059d 0x12dc1f784e3036e) (w 0xfbe1c388c10626 0x112427e83bd1249 0x2943f244498a1e 0x112622488e08897)))) (q (q (q (w 0x1c421cdc2e30735 0x4fe09d813f0fa6 0x132e3d784cb0f1d 0x137639c82a90dd5) (w 0x4140808055019d 0x55e0ab846480ab 0x220a036c2a100d9 0x119605286b3048a)) (q (w 0x174a0d6c1ad1309 0x3bc327841d06da 0x13f605d885f0876 0x34432180870819) (w 0x1cda068c0bb0b92 0xcdc41e406d80da 0x190c12d8230866f 0x1ace2a085b1014a))) (q (q (w 0x269239bc2f10901 0x96c29f4385870a 0xab403e864304a6 0x1f428f82528e73) (w 0xa9439247b3855a 0x33435c42998532 0x1ef618188768e4b 0x1f0e20a83a7082e)) (q (w 0x1a423e4c0450051 0xa9434847cd8536 0x1a5c3558029008a 0x94a348c7cd07ca) (w 0x1b23e6c07d008a 0x107c2ac45718ae2 0x238403647d1883a 0x87610e806c8faf))))) (q (q (q (q (w 0x9b21fac3f500d9 0x9b60fb85ef072a 0xe5633980570e81 0x1f7634480570f35) (w 0xb3a3f7c0a50d21 0x140403645a78b4e 0x5360a6806c8a03 0x1fee26e80c90d99)) (q (w 0x208c03ec80900f9 0x150603e85408fff 0x14aa40ac1270d99 0x44c366452b80fa) (w 0x207e09187ee903b 0x10fa2e1c5c300d9 0x18f41f1443f80fa 0x18f631983e38db2))) (q (q (w 0x1d8c3bb83190769 0x1f417f482380fa 0x16be2d7877685ff 0x20be3b189530ebd) (w 0x5d40fb823d0071 0x20d6446806c8073 0x1b21dcc3b900d9 0x144403642038406)) (q (w 0x145628a806c8a23 0x1b227fc4ff00d9 0x213c036444d889a 0x114e27484529073) (w 0x10ca15ac07d0569 0x1f41ce443380fa 0x143e287806c873b 0x1492289c51300d9)))) (q (q (q (w 0x1f4294452580fa 0x148603e85208a53 0x1b2291c07d0a45 0x1f426843bd877a) (w 0xac603e82b089a3 0x114226bc07d09ad 0x1f4469445189d2 0x3be03e80ee907b)) (q (w 0x14fa2fdc07d0bf5 0x2574036453f80fa 0x206603e88189087 0x245a32cc65900d9) (w 0x13a428d484980fa 0x21364bb806c8a37 0x8da3fec7fd00d9 0x1f42a2423780fa))) (q (q (w 0x100e03e84028a8b 0x2ea2c7c07d0b1d 0x1f42f540bb80fa 0x18b603e862c8bd7) (w 0x1b2321c07d0c85 0x9c4036484f92ea 0x214e274895e84e3 0x1b223fc4e908fd)) (q (w 0x22fc036402d805a 0x82e105806c90af 0xa72327c07d0c9d 0x1f40ff429d80fa) (w 0x197603e865c83ff 0x47227dc4fb00d9 0x20ec036411d80fa 0xe5e1cb806c9077))))))) (q (q (q (q (q (q (w 0x1b22dac07d0b69 0x1f41da485d90ba 0xc96192806c876b 0x1b2430c8f100d9) (w 0x1f404443bf877e 0x16ae03e85aa8113 0x1caa197c07d065d 0x1f42bb472b80fa)) (q (w 0x1cc603e87308aef 0x1cd2400c07d1001 0x1f415d473580fa 0xc2e185806c8577) (w 0x1f7a433c9a700d9 0x81c03647df80fa 0x1fd603e87f4840f 0x422049c09300d9))) (q (q (w 0x1f41a6410980fa 0x20c6418806c869b 0x83221dc07d0875 0x1f432b420d80fa) (w 0x17be03e85ee8caf 0x6ea2dbc07d0b6d 0x1f413241bb80fa 0x20e03e808284cb)) (q (w 0x5da2c0c58100d9 0x1f41b7417780fa 0x9ce139806c86df 0x14f2215c07d0855) (w 0x13a4176453d89d2 0xede1db806c85db 0x19522d4c5a900d9 0x18ec036465580fa)))) (q (q (q (w 0x1b2e365806c8c77 0xdc2129c07d04a5 0x1f416c437180fa 0x188e03e862285b3) (w 0x1b230fc07d0c3d 0x87c03642098412 0x136026806c843f 0x1b2224c44900d9)) (q (w 0x145c03648699202 0xe261c4806c8a2f 0x132a112c22500d9 0x1f431244cb80fa) (w 0x13f603e84fc8c4b 0x167a0abc07d02ad 0x13a4243459f80fa 0x13a603e86b2890f))) (q (q (w 0x342010c02100d9 0x1f4136406d80fa 0x97c0ce82b280fb 0x8f4115855704f6) (w 0x3462b485c7047e 0x83212fc3190ec5 0x9f4129426d83a2 0x193c34386e88567)) (q (w 0x1ace4d487b48d0f 0x94a438c8910b1d 0x9dc12948758482 0x220e0fb853e90f3) (w 0x22362f58445112d 0x92447c2370c55 0xdf4406489388ea 0x3bc13c841d101b))))) (q (q (q (q (w 0x225e10682530c9e 0x226e39e81f705d9 0x1d5a44fc3730bf5 0x1d8c3ad88a18a86) (w 0x10ae21587429147 0x19cc17182fd06c5 0xd9c2a183810e82 0x1f263e4873c85fb)) (q (w 0x1094406847f0e99 0xfc077864f0492 0x1bc43a3875104a6 0x1ad439d827d0e7e) (w 0xd9c097874c914b 0xfc3278247101a 0x1cfc378874704a6 0x1ad439d842504fa))) (q (q (w 0x124445283ed0d26 0xf9c3e6403f81de 0xab401f874507ca 0x124439d86b504fa) (w 0x222c1f587cc807f 0x1cec35a827d055a 0x1c8201fc03f0922 0xfe01f873d0536)) (q (w 0x1d321fdc2c907f5 0x9dc1da44258a86 0x203611b85f68f9b 0x1f22452c0c70c85) (w 0xf943e4c7510252 0x22a601f8123007e 0x174c13d88950419 0x141428387b30a3e)))) (q (q (q (w 0x150c271874c8a3f 0x22a43a2864f06ce 0xf744c883a08ba7 0xee419d8327059e) (w 0x1b521d0c83105f6 0x8323d9c7210552 0x1f343eb48958476 0x48c3e447cd83a2)) (q (w 0x8dc2df47c987ca 0x22b641385ea9157 0x23741cc838d1061 0x6bc4b983150602) (w 0xe3626086590a72 0x94129822909e1 0x1d7c3a9876105be 0x8a620188c5125e))) (q (q (w 0x1cd427980c70831 0xc5419d822903ee 0xa3420188c50a06 0x239c24786ff08e6) (w 0x9dc49e81ab08a2 0xe342b284c10a72 0x14e40d784e10df6 0xdec12942298982)) (q (w 0x21e430d44198ea6 0x24cc06484dc891f 0x89c39a848f0486 0x8a430d829304ee) (w 0x90c158448f871a 0x1d406487348acb 0x123c35c80150552 0x6bc1498277051a)))))) (q (q (q (q (q (w 0x89c20c838d0c36 0x186c1438277051a 0x75c01540758452 0x25aa0a8c1510c16) (w 0x14b446341d785ea 0x16242af86410c26 0x94a114c23d047e 0x1bd4143c2290656)) (q (w 0x13040cd84c70eba 0x124420188c5125e 0xbd446482de85eb 0x114448f851d0982) (w 0xbd4464875285eb 0x1d4a17ac28d0982 0x23241bd827704a6 0x1d7a1c6c4c10c36))) (q (q (w 0x89c1c682f51192 0x1cd217ac28d0982 0x24fc362877304fa 0x239c2458228871b) (w 0x33409d81870f3e 0x195c48682610486 0x11440cd84c704fa 0x15042b485c703ee)) (q (w 0xe3420188c5125e 0x1d4402828d05ea 0x14d4281889a8833 0x1cd40c3827711ce) (w 0x10643b680cd0bde 0x1d414684c1044e 0x1b1a20cc2f508a2 0x239c1218229088a)))) (q (q (q (w 0x186c13b81ab04a6 0x106435786b90d86 0x100c49788c5071a 0x66c263845105ea) (w 0x66e03a828d100a 0xed449981c70c15 0x222412b41ab84a6 0x90c392876c84af)) (q (w 0x1fec37d85030a46 0x6bc48684e108e6 0x130430d8277127a 0x15042b4819b100a) (w 0xa3403a84030fe2 0x54449e853c85eb 0x23ac29141518982 0x1d4c15885c10fe2))) (q (q (w 0x1384239876706f6 0x148c3f982b0871b 0x6bc17a838c8833 0x54430d88c904ee) (w 0xa3426082270336 0x66e121841882a3 0x25e40cd86b30355 0x201403a8227023a)) (q (w 0xd9c2708473051a 0x1d626085ed09c6 0x1d43da819b0edd 0xa3426084e108e6) (w 0x130409981510c76 0x1d4281854a80eb 0x6bc18084e280eb 0x1d426086590a72))))) (q (q (q (q (w 0x1d6260832b02a2 0x4ce118887f045d 0x1cec3a182d90da9 0x6ae17b841a82a3) (w 0x24e105809310b9 0x24c1fa827309f5 0xdcc249874c835f 0x1d1444585fb06ce)) (q (w 0x113c43383170942 0xb4417082e90e82 0x6bc1dc83db10f6 0x1b52105c8310606) (w 0x82c04e80b50c86 0x2d61dc8415018e 0xd4424c84c90a45 0x17042ed86150fe2))) (q (q (w 0xf9c02286570b7e 0x210c3a8889f0e8a 0xa6c26f873d0e9a 0xbac3a584670e42) (w 0x260c18883170e82 0x140c1e887db059e 0x1ad427f82d105ee 0x215c048873b07b6)) (q (w 0x2d437983bf0116 0x20c420a83030092 0x1260d784430772 0x12d432c81d7059d) (w 0x210a045c44d04fe 0xd9c3274091896a 0x6be4548745016b 0xd8c0bf81c3004d)))) (q (q (q (w 0x6bc17180e10846 0x70e3a0899108a6 0x28c06a854f0fa1 0x12f421f81030e86) (w 0x114c04080510daa 0xbf41b180650d26 0x19cc17183eb00e6 0x222c2b3838106fa)) (q (w 0x3bc05d864f035e 0x1d1439f86f10e8e 0x70c3a687411152 0x222c1f5804480cb) (w 0x1514178851e8103 0x1d1c39e80810fbe 0x107c327873f0de2 0x222c151873b0ea2))) (q (q (w 0x1d0c454874501de 0x572040c03f022a 0x54423d81ff0032 0x26fc14b837705a2) (w 0x26443a4846f0e96 0x1d343a080650b1a 0xe041ba837f042e 0x1cfc3a381250ce6)) (q (w 0x10740d7864f007e 0x100c49780ef083e 0x22a43a2888b0ea2 0xa02040c0810e86) (w 0x5e40d182f10a3e 0xd3433887df0a8a 0x1cf41f58693008a 0x107c2df87510102))))))))) (q (q (q (q (q (q (q (q (w 0x3bc11b864f1116 0x1cfc37887470e86 0x22a43a2803f01ee 0x1f7c17881e88103) (w 0x1cfc3a38045107a 0x100c3f8803f01ee 0x1d14077864f066a 0x197208ac7511152)) (q (w 0x11bc0f483c9078a 0xdfc3a08065097a 0x454092867306ea 0x3dc39f874707d6) (w 0x222c04083fd007e 0x1d14077864f066a 0x47c01f40659152 0x20603288a907f6))) (q (q (w 0xa440be81e70ba5 0x1d3440284bf0a72 0xfc454874506e6 0xa84390411580ca) (w 0xdd408f8672824b 0x38c07286f2823f 0x47e08f864e82fb 0x1fac276836f0e95)) (q (w 0x19cc3a08267081a 0x14c02c8035006e 0x163c448886501ae 0x15ba0d7c2d900a2) (w 0x15742a784fd042e 0x1074051809f035e 0x3bc32782d90fea 0x1d1439f86f10e8e)))) (q (q (q (w 0x1cec36a80651152 0x70e1f68693024a 0xb943a081150729 0xfc063817d0206) (w 0x1d0c36a872100ca 0x22a43a2864f0386 0x138a08ac0bb0ace 0x1fb2096c1df025a)) (q (w 0x1d342a187410622 0x161c1ae412d825a 0x19cc1ba87410622 0x193c1b38115025a) (w 0x22a43a281c30e86 0xd6a08ac72100ca 0xd741b0817d07a6 0x1d04060831105ca))) (q (q (w 0xfec390803f023e 0x454327836700ca 0xe5201fc8a90e8a 0x193c1b3808106c2) (w 0x1cec36a82d900a2 0x1d1401f8743024a 0x153a060c1151152 0x19cc181821700da)) (q (w 0x107400b80810182 0x1d0c16c87f5035e 0x454077864f007e 0x1d1c36a81250e76) (w 0x22a43a2873f0de2 0xaa4390403f80ca 0x10943a2403f807e 0x231420140658e82))))) (q (q (q (q (w 0x36246800c8103 0x3063f280d70b95 0x1d5208ac2f30db1 0x7dc142411f8542) (w 0x17d437b84450806 0xf8441941258c62 0x43405f412d87ae 0x10d205ec335017a)) (q (w 0xfb434c410d90be 0xa6c393417d8f16 0xd440838604835f 0x2ec2c785df0c2e) (w 0x41e24b82bf057a 0x12b420486ef0f15 0x185c1a8860506ce 0xaf405d858f0bbe))) (q (q (w 0x6bc3b48497057e 0x41e3be8107038e 0x1b6a0e1c9a31115 0x8043bf41d78552) (w 0xe1c267881100a2 0xb8c16082bf07d6 0x1fc4294878a8403 0x7242be83410902)) (q (w 0x215433c81ef038e 0x144033804f04ca 0x117426382c50dfa 0x80434c8241002a) (w 0x1da408384910eaa 0xe4c09a404f835e 0xb8c3c0804f06c6 0x12443aa820101fa)))) (q (q (q (w 0x312027c1af020e 0x3043bf804f0ac2 0xafc1008699014a 0xb8c24887550582) (w 0x13e00a81d7020e 0x1da4132824100f1 0x15cc2ee83530536 0x15c405857d0afe)) (q (w 0x1a643f781270cf2 0x1e615f82bd0246 0xa843aa80c90e1d 0x77c48240c180ae) (w 0x1aec0608679073e 0x1e6027878500f2 0x6e411981ab0745 0x182c37781df036a))) (q (q (w 0x17f42b240c1896a 0x9dc47c819a818b 0x12d4270843108e6 0x6d447b8834820f) (w 0x3142df8635020e 0xa6c3b480c10f16 0xb0c1508755096a 0xd1402787850582)) (q (w 0xb0c47b407980f2 0x208411240c18582 0x54c1944107889a 0xec3bf82e3063a) (w 0xb04161810703ee 0x1e43be804f0f0a 0xafc2e8403b823e 0x20406040798582)))))) (q (q (q (q (q (w 0xee01d87268183 0x54e01d82a30db5 0x54c22680750e25 0x1b6c02787850552) (w 0x13c3c284b50076 0x26444d18852809f 0x3040274153896a 0x13c1518754809f)) (q (w 0x20b201dc03b0db6 0x139433c404f8772 0xd5c1a8805706ce 0x1e43bf804f0efa) (w 0x17ac2ee80bb0b92 0xaa436d82bf057a 0x66e23982a10eaa 0xaf40cd88ad08bd))) (q (q (w 0x30401d87830586 0x3043aa411f823e 0x47e08f87268183 0xad4121824102f9) (w 0x13840e385410b8e 0x100c497845f08e6 0x242424c84ad057a 0x47c3c282c30bd6)) (q (w 0x5f615f803b0f06 0x13840be81dd0ed1 0x117c24c8473095a 0x100c2f5892f1212) (w 0x1e1416182bf057a 0x1c9c01d8783023e 0x1dfc43880788077 0xa843aa804f023f)))) (q (q (q (w 0xa84393417d8e4e 0x1d54049811e8337 0x89c0be844f0336 0x30208fc72703ae) (w 0x47e08f80c18336 0x1f543c583e50f01 0x17ac49785dd12a6 0xb0c15f82bd0806)) (q (w 0x1e1c3c1811f0efa 0xcac2b2411f8076 0x5f6393829b0ed2 0x12b40be88430f15) (w 0x17ac2e389090c0a 0x20427a417d8a82 0x1d5422586da8337 0xa8405886990efe))) (q (q (w 0x1c9c1d2812d11c6 0x47c17180bb0ace 0x1e041c289228163 0x2c40338679086a) (w 0x217c393803b0f0e 0x2c608f82e30176 0x1b6c06681170d75 0xb0415f8079081a)) (q (w 0x1e4049877e80f3 0x1d5422680bb0b92 0x1c9c08f80c10542 0x21f42de4079844e) (w 0x113439380b10722 0x1e02058c11f0182 0x2c43be87d500f2 0xec3c382bf057a))))) (q (q (q (q (w 0x3040be80bb0bbe 0xec152873e8077 0x1e613b87d68077 0x20ca01dc03b0e4d) (w 0x52058c2e307ba 0x892060c57102ce 0x15c40df80cd84d2 0x306060844d02d6)) (q (w 0x17c208bc44d0199 0x113408b804b064a 0x3042b887fd02fe 0x65c2518494823f) (w 0x594226829f081e 0x33408f85710182 0x12ec11240c1889a 0x47e1e980c0819b))) (q (q (w 0x198a0b2c2dd0e2d 0x41608287dd10e6 0x1fc42df85230e9d 0x1fbc082857d0af2) (w 0x49c0228473012a 0xa2415487c90246 0xadc32d8295054a 0x140c110827704d6)) (q (w 0x210c0bd890b0a02 0x192c08f866f0a72 0x1964427804b02ca 0x45c060844d019a) (w 0x16406a81028097 0x3061cc84e2812b 0x1a7c37080a50c85 0x14942838480819b)))) (q (q (q (w 0x1c407841058a52 0x10744a740f1882e 0xf2a08bc03b083e 0x139c11240b38166) (w 0x9ac4c5411f889a 0x87401684b50a72 0x8942b8826902d2 0x113417483d50a2e)) (q (w 0x1c4c0b08824805b 0x586234885b0322 0x984214837b0a45 0x17e42b485db0fe2) (w 0x9dc34385ff0bee 0x61c03f8551093a 0x247c0c8407f84d2 0x70403f41658592))) (q (q (w 0xa6c24481850306 0x11cc0b28713104a 0xb4428181610b02 0xf6c18581ed0406) (w 0xef410482070a02 0xcfc18d88430286 0x213c181833b0626 0x12c16482690976)) (q (w 0xb4226811f044a 0xab40958044805b 0x50e23c852080ff 0x1f4208dc11b0ce9) (w 0x159c1b680950906 0xec05d864f01de 0x106304804082c3 0x8c20b2c7d70c71))))))) (q (q (q (q (q (q (w 0xfb403941678802 0x5ae0ed877682d3 0x5ee3bb825f04a5 0x6740ba89631025) (w 0x5ec411856703e6 0x2ec32185b50e56 0x1d8c37387bb0e2a 0x5d601d825f0d92)) (q (w 0x190c0bd822b0b69 0x1d340bdc25f0ec6 0x31c4048015054a 0x39c07186e701da) (w 0x13dc0ba40e7882a 0x39e1dd80e681db 0x1d8c2d284e90211 0x1f843a682410922))) (q (q (w 0x48c09486a70eee 0x4a625c86e701ce 0x1d8c2d281f702cd 0x5f609587ee82eb) (w 0x5fe3a687ef0c85 0x60e18488630fa5 0x25541f387e102fd 0x12e409480e70dce)) (q (w 0x84c17881168253 0x17dc2928529073a 0x59c2be85790fe2 0x1d8a0bfc1011032) (w 0x7b441c821904c6 0x140c17884ff022e 0x17dc29285290866 0x15f42bc88650fe2)))) (q (q (q (w 0x1eec00480050af6 0x4a43d887cf077a 0xe0a002c0e70f4a 0x120c2f1809500a6) (w 0xec20e87d10b9a 0x2417887de8013 0x1e943dd87150866 0x14081880d065a)) (q (w 0x5fc05286a707d6 0x1e9409487b10f9e 0x12e437387bb01ce 0x1ec2002c7e10e9a) (w 0x482077c12901de 0x20fc0028639048a 0x4a43d880e701de 0x163f087cf0e9a))) (q (q (w 0x9dc14781090eed 0x2942d586c90fae 0x3bc1f686a681df 0x1f843a6800501df) (w 0x12e437380e70f4a 0x2002c1290f62 0xec2ad40018076 0x48601d855c822f)) (q (w 0x1732094c03b03d1 0xec2ac417f8076 0x64601d82c6830b 0x154a0cbc03b0a9d) (w 0xec09b41af8076 0x6d601d8482826f 0x372067c03b019d 0xec15d40dd8076))))) (q (q (q (q (w 0x70601d8438837f 0x3fa0e4c03b0b6d 0xec04140ff8076 0x75e01d81e08107) (w 0x15ba0edc03b06d5 0xec0ab41dd8076 0x15601d805482af 0x2f20f0c03b112d)) (q (w 0x229442e403b8076 0x1ac30040bd813a 0x32e07e80ca83d3 0x14e20f6c0c90e55) (w 0xec404d890b02da 0xa6c07282a10822 0xc7c49887e1008e 0x1cf2001c06b0006))) (q (q (w 0xed4023c7530e6a 0xac40e8894a80d7 0x26e2a085c7076a 0x5418f8003082d) (w 0xc44c899a8007 0x1c60388003028e 0x920b6c06f0221 0x10c1f74025915a)) (q (w 0x26aa021c387096e 0x7c410d41ef861a 0x9e412485090132 0x164c0d781910b0a) (w 0x44c353409982ba 0x6d40cb86e70142 0x1d8c12f82790aae 0x28615687150f76)))) (q (q (q (w 0x44e2da822b0c85 0x9ec41388c50451 0x17ac201820d088a 0x1eec3e38409076a) (w 0x2940ba41918e2a 0x18340ba41af8482 0x80601a847c83e3 0x16d42f782d904f6)) (q (w 0x80e11e823f03ee 0x16c40c5807b01fd 0x15042f782d90b7e 0x1f040c88207846e) (w 0x8263e387150f76 0x5a43cb820703ad 0x1f1c38a87bb0412 0x9ec129420788a6))) (q (q (w 0x6bc35387a5040e 0x1d8c2d281750152 0x169439a876282eb 0x6d402989b2840f) (w 0x1ffc38a81030202 0x1eec38a85570b4a 0x6bc3eb420b84be 0x9dc3bb820b0d4e)) (q (w 0x4c06a803a8417 0x40442a839d0866 0x15d42b3885f017e 0x65c2ab4013814a) (w 0x22bc18e80708077 0x3560ef816a817f 0x1d32080c1950645 0xd40ee416b910e)))))) (q (q (q (q (q (w 0x84e0fb8464832b 0x85e48688590ac9 0x86e210885f0739 0xda41aa83310239) (w 0x12ca10ec0bb0bbe 0x16c07c41e783ce 0x86415840f98206 0x1d4a110c50d048e)) (q (w 0x3e2112c76d01ae 0xdcc32181030012 0x17242b3836906da 0x5c40ea40098176) (w 0x1024428827904f6 0x4b41d240f98aca 0xee44c183ea825b 0xeec07184128457))) (q (q (w 0x8be0e7855681c7 0x1a9a118c0670029 0xfb41ac869b0a86 0x91625d88428467) (w 0x63a123c5430ed5 0x1fd20c7c1170b36 0x16c09b426382c2 0x193c1ff87de84cb)) (q (w 0x6400d81fe84cf 0x6e1e080148033 0x1dba019c0330105 0x11340204083822a) (w 0x159c2df8032822b 0x190c21f87650aea 0x1db43a180bb046e 0x2202019c7050f3e)))) (q (q (q (w 0x165206ac77701aa 0x1fe43ce4269822e 0xe6157803884d7 0x1362139c0c70ca9) (w 0xa062398529102e 0x1bac31980970dcd 0x77c06042858db2 0xa2639886768183)) (q (w 0x1ad2146c8f50265 0xd24205428f8856 0x3e4366411d823a 0x10840fb86af0d86) (w 0x171c08e89790b5a 0x85a14ac5410b62 0x1db43d486bf04fa 0x95c14782950eb2))) (q (q (w 0x171c0818653054a 0x150400a88910ace 0x32c26382d70176 0xa3e1478744852b) (w 0x10841d7861d0d8d 0x4742f285ad083a 0x40c04a82570002 0x185c2b385c7027e)) (q (w 0x150405480a71122 0x32c32182d70176 0x2740164297851e 0x1592016c0cb0c86) (w 0x1ea435f85c704fa 0xa5c2a087590eda 0x1f8414a828f005a 0x99e0e38266805b))))) (q (q (q (q (w 0x35c1bd8767041a 0x1fa2147c26b044a 0x1043cc88051216 0x58439d4295896a) (w 0x5843a842978eba 0x60c3dc429b8f7e 0x58414fc62108aa 0x217c21d803f036a)) (q (w 0x190c05d8567012a 0x7dc07c42a1827e 0x1dbc3ad87b50e8a 0xa5409f82a10f56) (w 0xd14263828f0ca6 0x2ec2b382d70c2e 0xa942a085b10b8e 0x68c082402d805a))) (q (q (w 0x75c121842d0aca 0x1d643b687a90e86 0xb4382879f0f3a 0x217c263845d054a) (w 0x19242a085c70176 0x1d6a016c015046e 0x1b40cb4105852e 0x1d1c3a581850612)) (q (w 0xa5605d8567012a 0xa5413181b5053d 0x47414d841d085a 0x25409f885f0876) (w 0x159c081805b0c86 0x21a4415411d8176 0x19fc2b2823904ee 0x4743b787b50e8a)))) (q (q (q (w 0xa3c3218653020a 0x159c44884c7054a 0x4fc2a085c70176 0xb408a82d70c2e) (w 0x99a016c015068a 0x1d0c08ac4090486 0x1e743b687a90fc2 0xa9439d402d805a)) (q (w 0x1fbc39887788473 0x4ac33a42958246 0x1fdc32987ef052f 0xa9439d82950196) (w 0xb400a80bb0ace 0x1d440be87dc852b 0x814485892c8537 0x248c2f484bf024e))) (q (q (w 0xa941ee804d0882 0x4ac0348656853f 0x1fba150c3950d6a 0xa8439e42a387ce) (w 0x5415282a30f92 0x171c14a87f505b2 0xa5601683450a82 0x1ce426681230aa9)) (q (w 0x5415287430486 0x1db43d485410b8e 0xb601682950eb2 0x1fd416c80510c19) (w 0x1e6c0628740852b 0x171c01681530ed6 0x3fa154c7e10a82 0x2a413d81710316)))))))) (q (q (q (q (q (q (q (w 0x85c20485ef09b2 0x1d041a387f505b2 0x1d5c30c879b0f2a 0x3f43b587910e02) (w 0x332156c5410b62 0xe1c327826b07d6 0x8c01f899306ce 0x1c7a158c45301fa)) (q (w 0xac41c782e308fe 0xb43f082a9055a 0x2941c389ba8563 0xb8c011829d1326) (w 0xf62011c73b0ece 0x45c0bb854704f6 0x1b2c3f44177832e 0x21a4026429d900a))) (q (q (w 0x1f841a3825304ee 0x136016876b0562 0x149a0b1c48902c5 0xa9a15bc8050d96) (w 0x1adc42485ab074e 0x58c15b80cb0b5a 0xa9e171829f0eb6 0x1fa410f84bf1215)) (q (w 0xdec44e80750046 0x3ec15382ab0e76 0xac407e82e3020e 0x78c3084023809a) (w 0x18c0e3886d0e0e 0x17c1b189930bd2 0xe2a0f1c2e30e36 0x23742d1821f0366)))) (q (q (q (w 0x50421141b3870e 0x78c2f48063053a 0x6cc38d805f06c6 0x16a41528107053e) (w 0x78e171816301f6 0xd8c2f4806310d5 0x78c0d9871b00be 0x16a407d8163020e)) (q (w 0x8c02fc2a505c6 0x8e158804d01fa 0x6cc1b181bd1325 0xb8c07d8107113a) (w 0x3ee0ec84b280c7 0x8c031c0630555 0x8e15880fd009a 0x54c22984710029))) (q (q (w 0xb4011878d05c6 0x1e343ac80fd00be 0xa02026c02d0046 0x17e21180e102b2) (w 0xb43c682a908a6 0x1d0c3b687a90486 0x41e0118759009a 0xb43c680fd00c5)) (q (w 0x8e0838023009a 0x1d6c3b183730e51 0x155a016c7570ece 0x9e401a81cf036a) (w 0x75c16c87f504f6 0x1f3c0fb85b50c5a 0x35c3df871d0ea2 0x1c543dd8262809b))))) (q (q (q (q (w 0x18e2a180230e9a 0x1e6c083c347012d 0x1f8445180630f2e 0x73c07f40638046) (w 0xb64204805902a7 0x85c0b3827b0152 0x1eac3da87b103ee 0x1e3c3a288890e12)) (q (w 0x8c45180d700c6 0x150c3ce40638fc2 0x18c3c687a502c7 0x49c3fb40638046) (w 0x159c33a812b0fde 0xdec3b180bb04da 0x48c18c41678e76 0x1d340d782170d4e))) (q (q (w 0x18c3f0816701ae 0x9ec0a941af8046 0x26c33686810812 0x1fbc4544153872a) (w 0x16402d81530256 0x6bc29582d90fea 0x1f840b380d7009a 0x1b420d7c02300c6)) (q (w 0x1d0410b82130756 0x59c06b81af0f36 0x59e03180230fc2 0x206c13683cd0aa9) (w 0x16c43f087430486 0x1d643d487a50a82 0x18e011806302ce 0x19520b3c3810879)))) (q (q (q (w 0xc844c741af80a2 0x6ce03983a51262 0xb620dec8150d11 0x1d8c31c81f100a2) (w 0x1f8403180230e9a 0xdec04b875a83c7 0x18c14a81f18ece 0x25a140c1e30fc2)) (q (w 0x1e743a1829d8486 0x8c14087a90f4a 0x19c05842818fc2 0x541368675053f) (w 0xa040f1837b054f 0x2c20f1c0630fc2 0x18c0f182d900a2 0x9b43d240b18502))) (q (q (w 0x78c14f867c83c7 0x1ea43a18243002a 0x18c3f082810162 0x98c06c40638046) (w 0x19ac2c1873d0896 0x3f43b585410fc2 0x1d4c3b687710df2 0x3660d7812c8163)) (q (w 0x2c43a982950ed9 0x1d32031c0630163 0x1ec43f0812d84c6 0x1eec38a87630f2e) (w 0x1fba0d7c0230f4a 0x1d3402b81e39096 0x6bc3f082d90fea 0x8c3cb87630f4a)))))) (q (q (q (q (q (w 0xa062a1875a835f 0x6d413d8279045d 0x22243a28253041a 0x1642a187090f56) (w 0x1f8414082d90fea 0x41c3c7422f835e 0x6bc3f0822f0f36 0x8bc0b1878c845f)) (q (w 0x2a41344163835e 0x1b40fe853f0266 0x159418481cb039e 0x1cec1bd87610812) (w 0x16c42e3875d0ece 0x4fc2a08583012a 0x1d2a099c2d70c2e 0x179c1d741fd82fa))) (q (q (w 0x1b4117c3c50242 0x7f4184861d0446 0x14ac02d829b02a6 0x4cc06b82d90fea) (w 0x15042c18095027e 0xb5c30b80bb0b92 0x9b439684cc8267 0x171c3d487430486)) (q (w 0x58c0d787e10a82 0x9b4095867a82a7 0x54c09983470c46 0x6bc0b1804b0fc2) (w 0x12e031845d01fa 0xdec3b182a703e1 0x18e3f0804b0046 0x18e03182950095)))) (q (q (q (w 0x1ad2099c06f03d1 0xe920a9c7c90566 0x5404e867d00ce 0x1d0c121873904da) (w 0x18c3ac87a90f4a 0x2c4011804b0fc2 0x23bc1e784148047 0x12e23f82b9059e)) (q (w 0x94a016c4870059 0x18dc01c858b04f2 0xb5c0e581cf0ad2 0x1f3c0fb81d70a82) (w 0x18e3df871d0ea2 0x4dc30184470335 0x17841d386010022 0x3f406384f7082a))) (q (q (w 0x460738715092e 0x9dc353855107d5 0x1d3400882170426 0x125c031802302d6) (w 0x121c3f0854308ba 0xa940834011805a 0x443cb879b002a 0x73c1464011890e)) (q (w 0x75c031c27b04f2 0x1d1444481f70aca 0x15042df85b10fc2 0x1eac3da878f046e) (w 0xb400887b10e12 0x8a008c45d090e 0x3fa008c011023e 0x72c0e7805900b6))))) (q (q (q (q (w 0x273a016c1d7087e 0xc7425a82a50332 0xd9c139405b8006 0x6cc437870b00a2) (w 0x66405f4067863a 0x5417380708163 0xd9c3944071863a 0x8c0388010823f)) (q (w 0x1c625a851a8023 0x4de01184110762 0xc5c14c83eb0105 0x4401180fd026e) (w 0x1dba045c0230116 0x1dac04587770a86 0x16c033408b8022 0x44011808b0ede))) (q (q (w 0xd9c06380d880b7 0x20c18e886f0e16 0x443b780fd00b6 0x21aa02dc0230116) (w 0x6b420b82e70712 0xc74001805b089a 0x42c01180110116 0x1fc12940118046)) (q (w 0x1ad43a6827d0136 0x19e0fc80dc80b7 0x8a03fc0f30d2d 0x11fc19380610762) (w 0x18600884530046 0x1d4436681f70961 0x5c414640838ece 0x159426c827b04f2)))) (q (q (q (w 0x1d3431c816b0812 0x8dc2df87150f76 0x142a045c4030ac6 0x10f206cc45708b2) (w 0x1174045823706e6 0xad40fb806281bb 0x1c041a38741085e 0x8dc2df80dd0f22)) (q (w 0x117404584030ac6 0x18e031856481bb 0x1d14444840903ee 0x22c06e87090f56) (w 0x16fc2b182d51146 0x1843f082370806 0x1640da408b88ba 0x4a40c288130a62))) (q (q (w 0x3ce2a1877681bb 0x22c3b5876f00c2 0x26b405986288117 0x44011800308a6) (w 0x2741e586288217 0x564013823510fa 0xc07084230912 0x62413040278ea2)) (q (w 0x7dc2b1802681c3 0x1d9c08587510806 0x9e00884530046 0xc21180b30281) (w 0x114c04580b3935a 0x2ca085c0230022 0x141c39b412988a6 0x15942a287df0346))))))) (q (q (q (q (w 0x1cec1bd864f0812 0x4de22e86f50eb6 0x4dc01f824300bd 0x9c2a085c70216) (w 0x22c0088453098e 0x22c008845300e6 0xfac1b38810804f 0x8c02f80450c9e)) (q (w 0x1d4c045801108a6 0x9c39e876f0ef6 0x44011808b0252 0x2cc4c788ce804f) (w 0x195a02fc0030772 0x16fc064827d0226 0xe84271408b846e 0x2ce0e383b912fe))) (q (q (w 0x1e6c3df871d03ae 0x1d443b380270046 0x233a085c2d50fc2 0x1d4205ec3b9017a) (w 0x8416641138116 0x215c06386291032 0x233c04e8003082a 0x42c08986cd0772)) (q (w 0x9c3b387b50fc2 0x51c1fa40218046 0xee442b80b9028a 0x42e10283268173) (w 0x1f8402480b30811 0x2ce01180270042 0x1f84089c1f10ec5 0x5ea09bc0b30253)))) (q (q (q (w 0x31c17480970172 0x1ce404e885d07b6 0x4dc02482430772 0x1f8401080270046) (w 0x7ba04bc0110166 0x52404981170886 0x2a4053861704f2 0xb5c12981cb039e)) (q (w 0x22243d881d7005a 0x1c243d5878f0e8a 0x2cc04b87af0eb6 0x1f8401380110046) (w 0x25c02f8022812f 0x90c014405f804e 0x259a059c049012f 0x14e429b84c10a2a))) (q (q (w 0x14541af82ce8173 0xc542a68967076e 0x2ca05cc0fb0172 0x8c013802100be) (w 0x42a02fc2990043 0x190a059c2ab03be 0x482085c43f04ca 0x42e08580a9014e)) (q (w 0x167c33b80b301e5 0x9c3b580fd0772 0x17c3b780110046 0x9c05e40218042) (w 0xe52010c0230042 0x24cc409812b0116 0x94c2b3837b00d2 0x9e3f080210176))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(1,14698537099),(2,1080944732324888602),(3,9187564043223227007144),(4,19109680920556404512522981911174570010),(5,66528037625912),(6,75264487757631765561573488),(7,810742502202146832),(8,9150643533478849101855),(9,8701401337294232373236341236031513),(10,174),(12,517972787932028935),(13,136904701427881),(16,9150625515232048922655),(17,9150625511933514039327),(18,517972787999858726),(19,5030609572270528208458925639958559),(20,8120705080),(21,75264524642109965081100456),(22,2292159897099179113822144528900118),(23,193521630584911),(25,539799892283066741510144991254),(28,6368961373795884011951493940174897),(29,247603725516224686323537100806),(30,7626800101776549316084055187292256),(31,12214755382),(32,1085496717980942542),(33,1085496716705767610),(34,1116998272919207993),(35,58035302350015978734583834),(36,120408737988662),(37,74962293205216857603391603),(38,41210936098283714778547633101881171999),(39,129207314800754),(42,117578587760863920896786449),(45,614090803336580068168197169206),(48,614091105789504006900392288287),(49,29233489526839273614888700171184993228694682476578),(50,1080987069697146934),(51,156544844201038249854373295587863847723023),(52,1116992773347090489),(53,58035302350015978466050074),(54,50032745373715),(56,1117025214511349875),(57,1117024664487215311),(58,16174653495),(60,16711041085),(61,792375319292005981896594251817),(62,8080196385067437056042),(63,1013415473569792016),(64,371),(65,6369290690027875991286394055565343),(68,9150404802557900193822),(69,292766415063343133),(70,120410617798861),(71,12765561280206010277919),(72,136905372819570),(73,1017933924792713330),(74,1288079526508879883),(75,8120705079),(76,312047499297970129331924029042210458677167662586478598),(77,9150404794864540065852),(80,326701979066793750471126912718056376582150),(85,9150670557278186627245),(86,1049400842094247953),(87,15839436988),(88,132506923524303),(90,1712225),(91,16711647413),(92,337600155664722875398603839593773879795769),(93,428),(95,129207314809039),(96,1085497266796880017),(97,113812742258830),(98,11807001703885046292535),(101,981886983817388059),(102,8264852997332330274842),(103,14351832620417824284678),(104,71952335094392443547660377490425331735),(106,616563962704912443743230885952),(108,1657386792058101839),(109,136905372606609),(110,3189142691790748560486774424787266656574652447),(111,1121523315976560841),(112,11585037196439035723821),(113,120410080518291),(115,131956093378672),(116,1630361895557636173),(117,8634112159971199967296),(118,594269254159224484082668666898),(119,5050914236986641284683454893776922),(120,8080583733674698309770),(121,1080969470195392576),(122,12885426230),(124,435612939698086789559390399353373533159440),(125,1085494517749375145),(127,136123747942639491146247041674447245361158),(128,1062978719373975691),(129,157232243359758),(130,4543720319922070792129748031234071),(131,5030547671036954343154891249795137),(132,2398346975798534291481),(133,123615579906902096089440266),(134,235852828254225),(135,132505379897520),(136,113809520967815),(137,614090803299731632517577973818),(138,1085434037159862327),(139,1823976541990764550),(141,1013412181410529296),(142,4036905872940675771275072670609112505864413210),(143,14026743905),(146,4746653355892999837050313785360439),(148,74962256262174271546597434),(150,39880531549424136315625138815328600095),(151,136905372598477),(153,8855369496720516964464),(158,203417369329699),(159,1630431714076123171),(161,1693419988130259017),(163,124804368777350),(164,14905419600110310195234),(165,1013396787307986972),(166,1053962723623813234),(167,8855419053355559501905),(168,8043618185734217187342),(169,8301854524039567441974),(170,1058466322915647630),(171,435578046327251259143184955956175504089094),(174,1324087979945549830),(175,252569993078367505851036745734),(176,247617327665864945761863852055),(178,72542633573378848105300025),(179,15200662114420499423249),(180,1080990919330226329),(181,8855274924974552252467),(182,113811198754951),(183,12885426206),(185,1612345298024603689),(186,39881586497192807100286871427202080799),(187,53171574250566331846787305714336481286),(190,1013389634442616855),(191,1787984033285242952),(193,901329760518984575620118863948),(194,1747451636638908488),(198,1342104577746755594),(199,32038157726939636452900870),(200,4868357695575536308215592518082608),(201,1013423729169260689),(202,23575640055607891937320966),(203,1751918947952836614),(212,98967926169768),(213,15503794342),(214,8670987648569691291822),(216,1121528813870252205),(218,14351814606019314769930),(219,71335294263840300300902575),(221,409860005374976025),(222,1117016410699300880),(223,4464625538324551729249),(224,277331515976455218006417620998),(225,136905372786895),(228,17780452833154253255857309269266481170),(234,277328793864097631546246447120),(235,247611886540355916106073128991),(237,15053052125886106181711),(238,23575307942155871548686342),(240,279804675603064521460401242146),(241,72543850716144316696420368),(242,1121528809910419486),(243,1085494517749325969),(246,270248416054075421),(247,13355924648407215857675),(248,614085966415834529482049855546),(250,129207314800667),(255,517972787932479526),(256,32040223802813787805122575),(257,19109802622441666067871925993744883738),(259,594277112176858300195380060191),(260,21925134060230659347520827065118335169569914830854),(261,2776769484514664250376527209779171211555962911),(262,4362534960),(264,104576326593708772664172570),(269,235851754463261),(270,53331616178190),(271,918844286690459762),(272,112441907680863969713070105),(273,12765628834750780792858),(274,8043645209524696244251),(276,33801217360022313011377338762068873468206637219874),(277,130306825986162),(279,34457817327232103433191430),(280,13892722831),(281,616566683378365441255284351000),(283,413),(284,102266325909558),(290,136904969920626),(291,927847083938684992),(296,136904768413877),(297,4362567736),(298,16712040629),(299,792356586808465621361402019936),(303,8855301948774091194429),(305,247617327665864947962296418335),(307,1085434037159788593),(309,8265123232001669980187),(310,62126769504273),(311,120410281820299),(312,16711901298),(314,16376045725),(319,1085496717980950733),(322,74962256118053584033816606),(323,33801217517914162091059664019925704623202169618466),(324,7084198286085813690390),(325,8634058125027579117706),(326,51509653890049997393332488773183012898),(327,41210956484709903253997044497903771675),(331,1013412181007876112),(334,544997683828891703),(336,435602640290722812754871406975961805348879),(337,123698749366295),(342,337598992326523047472502126038567032045599),(346,175926222979120),(348,132506923376816),(357,1008923428546789520),(362,1117024664017289336),(363,3408064),(364,50031738740750),(367,8634112156672665083962),(370,986402131606364295),(374,70730646814484620961644594),(375,891425031574052344718489354278),(383,62129386946608),(384,132506252378321),(386,777474102996887604790609461278),(391,12175328513094859710474),(394,132505111339181),(403,1053962723422486732),(407,53332421484570),(409,1639371844329496620),(411,269902968788146322503121567778),(416,136905372786864),(417,136904230830104),(419,9150512907648506642489),(428,1008906378532102201),(439,58830449360938),(440,13577312604387052888081),(443,7261360160768999016160686343028808),(445,9150449853955188408377),(458,7600878292668978028559),(459,8338874179505261527154),(461,1040448076048302222),(464,120410550681714),(466,127007485771918),(470,1522266157712302098),(473,120410215104712),(474,4362567728),(476,14698569842),(490,127008761045127),(497,8855301933380122640414),(501,1671321),(504,16711778457),(508,15772237997),(513,420),(515,199018785882147),(516,66524816007216),(518,1558295504352788506),(531,8634112177563386011744),(534,1585333595798102089),(535,436884902009831455),(536,16175161532),(538,193521630584849),(541,1585320401255915597),(543,2080555022),(548,1121520564512931954),(551,15705358563),(552,15436898419),(553,15705333875),(561,13208413754460270542886),(565,916146359274931756155043266610),(567,8634112154473641828406),(571,13577312604388663763017),(574,32040223802813787805122570),(575,136355616759923),(579,136355617005683),(584,187),(585,9150670557827942711496),(596,1013395688333213712),(600,11584848044704326213661),(604,159),(610,134156526633164),(613,70730425516595134570651674),(616,1657386792527921232),(617,13577348635934797389872),(618,936862535235526801),(619,1657386792259289136),(620,11437499272096421175334),(621,7627097208897392872371151748735037),(622,16643981342),(627,129207784661197),(636,12765628834200420999194),(647,16712114290),(648,136905640812658),(649,16443416690),(653,136355281272947),(657,1693419988130267192),(664,1288061931101593622),(671,30790016974870),(672,432),(673,7584096335),(675,1441218405574451217),(676,7084369466306188484638),(682,8043600154838469697559),(683,14315123789751604543522),(687,15089887040847405711394),(688,123709756661963),(689,3449143),(690,1441218405574606903),(691,3514655),(692,3547451),(693,1058466322915647686),(699,1441187618577784849),(705,3547423),(706,14499591230488700059682),(710,3186983),(711,416),(712,3186987),(715,3219787),(716,136904701657289),(718,8855364996965891448886),(722,8855419042361449373723),(723,116562327077014),(727,886437612163876186140134916160),(728,3547447),(729,132506923630768),(730,32989308665882),(733,247606446115877198397983440924),(737,1035941174060408946),(739,3547457),(740,3514715),(743,3285353),(746,12765561280205473407007),(747,8855301933380122673182),(748,7018293135022669957784852675117087),(759,517946396431958042),(761,1121523315976298665),(766,16175161405),(768,1080944184179867760),(771,9150422813657874776121),(775,1121528264315732168),(779,3416427),(780,8043708259925788049435),(782,104576031409769848825667615),(783,67707889516604968001536096),(786,53332488609809),(790,32438948806682),(791,1998909),(793,9150449851754554531870),(796,9150666030035837517881),(798,74962256118053584034201630),(799,14698496027),(801,2080587798),(803,134156593750204),(806,1121528813870252237),(807,794704),(808,1035951619621830684),(809,1288072926217846801),(811,1441187618846343197),(812,15839436914),(814,63779392733266),(815,66528239034471),(816,1288079525166702606),(818,1585329197751697487),(821,65894058092349051997651008),(840,15100739608),(852,10552181678238582693913),(854,614091105900292572029103235270),(856,9150670554528199868616),(872,7600923335263932358715),(873,10551803352778528759833),(884,12987588814960281649216),(886,8892393607397393309752),(895,136905037021384),(897,927840490828922958),(901,129207314800794),(908,8855274878243026100282),(913,1765440743427858438),(917,32989308600346),(919,1116991675178483832),(921,856725237389638869256136818714),(922,517946946456313882),(924,2398342472750273388566),(946,8043645190834743615543),(964,8043618185727237677083),(972,1085496718316134569),(979,702645112874147868),(985,12214255646),(990,7505387883296789250697935456788507),(993,7505387888133931411227947395670043),(996,123707273224246),(998,1121458986961870865),(1003,16711647346),(1004,196819561537571),(1006,9150512881256066441231),(1008,183),(1009,9150621011627119288416),(1010,1288079525166702614),(1011,708176663915671796788658708502),(1012,124806650757288),(1014,932357836364963985),(1015,1013393482733314071),(1018,50031738740758),(1024,931005871798895159290219675704),(1025,1585320400517603359),(1027,8486484160886587252763),(1028,193),(1031,247604330274300416515931127814),(1033,1288061931101593614),(1037,11437499272096421175318),(1038,1116980129030930460),(1039,1013396231512383511),(1040,1085496717980852429),(1044,16174915772),(1047,886437612163849164542370693178),(1048,14698496114),(1051,7084198304778652606528),(1053,136904768422002),(1056,1085462078800461854),(1057,16712040562),(1058,8265123242997524987979),(1059,16174686377),(1062,15168348274),(1064,11437526296992653131814),(1065,16644931699),(1069,132506923630800),(1070,14698102898),(1072,1121525515335155826),(1075,129207717552242),(1082,35738154885145),(1083,7505387856700126030729720984199195),(1088,1121528813870252208),(1089,517946396499173398),(1090,8670956117324985655441),(1092,9150593972441799458873),(1093,2040012),(1094,517973337956999210),(1095,369),(1097,108203325485551235583762470),(1098,12415672368),(1104,927843785403801658),(1105,1080987069697179706),(1107,8486340029205837258813),(1108,123707272880182),(1109,321),(1112,132507057684680),(1113,1121530463808970936),(1115,132505111175335),(1117,8486340030308973068315),(1122,3449203),(1123,112443752355270242096021554),(1125,113813010628743),(1126,792729752825872427),(1130,9150639008432972570679),(1132,1116976274834137143),(1134,132505379938511),(1139,132506923581610),(1140,792729752825061391),(1143,16376537323),(1151,13872496542763753201720),(1153,1540213),(1157,1933493),(1158,11585073225236054728730),(1159,1540205),(1161,10551974509357457203214),(1169,1843404),(1175,3449191),(1177,9150404801458388541468),(1178,129207784562893),(1181,132505044336841),(1185,1008892638462214160),(1193,13208413754460270772294),(1200,129207314825421),(1214,7084400999203316408384),(1217,130306826453197),(1219,1117025214511497424),(1224,16175161548),(1226,7600743167640612773912),(1227,123616834470152191827386402),(1228,13208413748962376736809),(1239,1035914235689615384),(1242,1116979029519302672),(1243,16644497528),(1246,1085496717980680366),(1248,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x190c37a80670ead 0x3dc441853f087e 0x22a409180450fde 0x19e1bd802880bf) (w 0x1f842a085690106 0x2f60be86688167 0xdc435786c3005a 0x2cc368827d00b6)) (q (w 0x9dc12f8539095a 0x18411b862b004e 0xff402f80210fc2 0x9e3f080210046) (w 0x16e35a82a11025 0x43c16781b90355 0x1bb418a872e80bf 0x12fc05c890b0a72))) (q (q (w 0xc0407d805f0592 0x443f082ab029a 0x3f401180270042 0x186033876680bf) (w 0x2f439c40678fc2 0x22c49986c904da 0x159c11b85bf00b6 0xabc0eb405b8176)) (q (w 0x4ac3df871d0136 0xd1c03486390486 0x1fbc11585388137 0x26c129873904ee) (w 0x84033805b0f92 0x17c01180270fc2 0x1b4c329807e804f 0x1fbc144405b8192)))) (q (q (q (w 0x16c35c8123024e 0x1cf43b587530042 0x9c3f080bb0ace 0x16e23f8922804f) (w 0x9c22980730042 0x1584418405f8022 0x8c013802100be 0x1d5c2ec875a8043)) (q (w 0x132c3ce40238eb2 0x17e3f0873a804f 0x1d143a087890239 0x185c02f87e10e86) (w 0x10405d82d70b92 0x19e263802108a2 0x1caa039c27d03d9 0xf3c13b8415018e))) (q (q (w 0x8e403888ef0a72 0x12d44de88e7030e 0x1c6033802108a2 0x2234125825d0391) (w 0x14cc13b84ad085e 0x7ec0f985030a6e 0xc9c1d384f509de 0x1d44378874b08de)) (q (w 0x1f843a487450e8e 0x1c420188c500be 0x17e010806708fe 0x1d9c033c8ab0189) (w 0x140c03e407180be 0x1040c3807111de 0x17c010845111ce 0x1afc361826280e3))))) (q (q (q (q (w 0x17bc04586d10276 0x32c0118257121a 0x172411b85bf044e 0x8e2a085690176) (w 0x266429f819d0b75 0x41420485651382 0x1d841bd875f05be 0x1d7437a87570ece)) (q (w 0x8dc2df82270eb2 0xb5c30b8403125e 0x8e01180f70042 0x2ec2e480d70239) (w 0x189410e80dc80fb 0x3e4216850500ae 0x1e7c3d487a108d6 0x16fc113807d0e0a))) (q (q (w 0x2ec2b382370bee 0x7dc20188c50ac6 0x1fe156878c80fb 0x1eac3da865301f1) (w 0x1fc03e826b0e12 0x16fc113802303ee 0x158c05d8567046e 0x8416b86170806)) (q (w 0x18611380608047 0x159446a84450f89 0x140c29b827704a6 0xc9c1d384f509e6) (w 0x100c46282370b7e 0x8c23f806103ee 0x131c010805f00e2 0x1144410899080bf)))) (q (q (q (w 0x1022030c05f0042 0x1f8439d837b04ce 0xeca038c7670eb6 0x70203ec3031276) (w 0x5c1b7849900da 0xd8204dc7f505b2 0x185c04d8303016a 0x111416b832f00a2)) (q (w 0x1f143e580d705b2 0x2ce26380210f52 0x12642ea83390135 0x5742c681848173) (w 0x7fc22f854708f2 0x2374168867f0786 0xc1c1b083650726 0x24bc30b80b90606))) (q (q (w 0x17242e38051002e 0xb643fa840305ae 0x1ed43d680bb0a82 0x109c3ce87af0f56) (w 0x47c1b040b9898e 0xcbc30b809b0606 0x11bc0a8805105ae 0x1f843a187890e96)) (q (w 0x8407e80b90166 0x1c4030805f098e 0x2e646680148137 0x18402f81150165) (w 0x772059c0710136 0x62c2df80ff0a8e 0x8dc00c80a70312 0x1eb416c87f50bde)))))) (q (q (q (q (q (w 0x1ebc38487ab0f6a 0x26c059879d04d6 0x18402f83450042 0xa1c3a8409b80e2) (w 0x12644db8189095a 0x231430b807d06de 0x111420182d7125e 0x1efc38e87c50f96)) (q (w 0x2ce23f84c70042 0x214a05ec7e10e95 0x1f842378499095a 0x25c23f807d017a) (w 0x2cc01082d70c2e 0x17c03080710136 0x1861d387bc80bf 0x4a2038c0c70f85))) (q (q (w 0x1f843a8407d80be 0x5415280648137 0x1343cd406580be 0x3642ab404d8f52) (w 0x3f430c85a5019e 0x40c47485ee8167 0x4e400e81710166 0x1ce413c827b02b2)) (q (w 0x90c2b28851038e 0x7dc00a804d0812 0x16fc02f8065044e 0x2ec2b382370c56) (w 0x11f2026c4030ac6 0x1024283819d00f6 0xa943a2803d0bde 0x1ed43c78095002a)))) (q (q (q (w 0x1343ce826b0f56 0x8dc32485bf00be 0x100c2b180bb0ace 0x9ec0c7404d8042) (w 0x17bc39a80a7006a 0xb6400b87e10ea2 0x1c743d487e701ae 0x19605d856701fa)) (q (w 0x13b4275814306ed 0x1754206862d083a 0x8dc3248037006a 0x100c49780bb0b92) (w 0x15b42cb830e8167 0x2cc0ee805d00da 0x1fd41978167002e 0x1e243a6847505b2))) (q (q (w 0x1d243a386f10e86 0x155a02ec021046e 0x2ce06b80cf0f3e 0x40c2f780510171) (w 0x4e400e81710166 0x1ce413c827b02b2 0x90c2b28851038e 0x1f8402e81f70812)) (q (w 0x159c11b85bf00ca 0xd1420185630176 0x72c0e78200803b 0xf420485ef0a0e) (w 0x1ec416c87e10e8a 0x1e7413587ab0f6a 0x8dc324804d003a 0x1f424b805f0042))))) (q (q (q (q (w 0x33c02c8102803b 0x94c13c8557036a 0xe40e581cf0152 0xa943a881d7005a) (w 0x1c743df879b002a 0x2ec2b387cf0ece 0x1d42026c5410ad2 0x18fc0c385ef054a)) (q (w 0x1340d6831d0956 0x13624b84510ece 0x17602f88a10ec5 0x134433a83671109) (w 0x12b411b862b02ce 0x1740d6831d094a 0x11443b1875f08ea 0x8402f801d009a))) (q (q (w 0x194c06980a080bb 0x3e413d80a902b6 0x5ac2b2873909b2 0x1f043f0874d0c72) (w 0x16fc3cb87150f76 0x158c05d8567046e 0x57a032c0210806 0x72c0e780a904f2)) (q (w 0x1024016856510a2 0x1edc386874903ee 0x158c11b85bf0f26 0x150c083402d8806) (w 0x1340328015054a 0x8402e805f003a 0x4cc465860080cb 0x1f618e800301ce)))) (q (q (q (w 0x2f622882a50359 0x34e3a481f50bdd 0x2fe2688367017d 0x1f405e80d308ea) (w 0x129425584ad030e 0x18ac03281ad063a 0x134228805d046e 0x176010805f003a)) (q (w 0x265c25681db09a1 0x141c28282770a76 0xf420485650a06 0x1e3c00a82a50e8a) (w 0x1eb423a87ab0e12 0x17c3d8801d009a 0x8dc324862b0b7e 0x2fa01ec02100ba))) (q (q (w 0xf418e84a5095a 0x1ec411b84750c56 0x1144026805d0f5a 0x7600e805f0042) (w 0x7402f80230e99 0x743f0807f0a86 0x7742bb80fe8047 0x29c2f781890316)) (q (w 0x1d4406b82d90152 0x1c743d487cb0fce 0x8dc2df80fd0f7e 0x1d3201ec0bb0ace) (w 0x772026c63902ea 0xd94018830300da 0x17602883450516 0x5444a9801905a2))))))) (q (q (q (q (q (q (w 0x1d24378874308de 0x100c49780fd0e96 0x44c01e804d02ce 0x8dc01183450fc2) (w 0xa7402f8021003a 0x1f84089803d009a 0x17c00e8023068a 0x65c1d481848033)) (q (w 0x187416980e900da 0x1e3c013884503de 0x1ebc3ce80bb0b92 0x9b2011c7ab0e12) (w 0x5402e82a51112 0x224c168801f0046 0x1eb43d8895305b2 0x1ebc3ad87090f6a))) (q (q (w 0x64213879d04d6 0xb5c30b8403125e 0x66010805f003a 0x7bc054827b0141) (w 0x111439c82531332 0x1f043e386390e9a 0x185c201892f0f2e 0x262011c02105ae)) (q (w 0x3a40e581cf003e 0x199417f895303de 0x11bc449842d06e6 0x17dc3a587410e8e) (w 0x11d43ec8617046e 0xb414e8403125e 0x1f8445182d50046 0x8402f801d05ae)))) (q (q (q (w 0x104418884c48047 0x13c427a8503074e 0x1f2c3a8844503ee 0x9e20188c50f8a) (w 0x7dc204824300c5 0x1f043db870d0e92 0x100c2b182370b7e 0x1bc04e8110805b)) (q (w 0x1d3430080150e72 0xf600180e70c72 0xb4405a84d50029 0x59c339846f12a6) (w 0x100c497802d046e 0x9c01e829d0042 0x7401187e10226 0x8e00c802100be))) (q (q (w 0x135c24f81c71199 0x1e3c1a5834f002a 0x30c02882370c56 0xb440ac809d00a2) (w 0x224c3f186430206 0x1eb43d8807112a6 0x109c3d7875b0f6a 0x231430b80190046)) (q (w 0x100c16b8567125e 0x8402f801d0176 0x126c199836e8033 0x189c32288c704b2) (w 0x231413c827b0abe 0x10543d4401d8806 0x7cc0e480c701ae 0x197427883a703f6))))) (q (q (q (q (w 0x100c462871d0f7e 0x6240d2849a8047 0x5e40b88024804f 0x1114129820d003a) (w 0x20c0918068804b 0x15a430b80250fc2 0x121c3e5854105ae 0x1c743df8019098e)) (q (w 0xb63b380210f8a 0x9dc29c84bb1245 0xed401c809a807b 0x15a43b387bf007a) (w 0x6f201cc4970a82 0x1d9c01c826d0cae 0x45a01cc2370b7e 0x40c1b78017006e))) (q (q (w 0x7ec12d82590c86 0x157c0a48645118e 0x2ec2b3827904f6 0x1ea201bc403118a) (w 0x21dc04783030c7e 0x7ec27583c90392 0x191435588c70442 0x85434489970256)) (q (w 0xdc1da802303a2 0x16fc38e87bf02e6 0x24bc05d85c9046e 0x8e2228403118a) (w 0x94c10681cf006d 0xe43e584450046 0xb43e782d70c2e 0x1efc38e87c50ece)))) (q (q (q (w 0x40a011c0190042 0x27c0ab811700a6 0x155c0ea80550146 0x1fbc40d402d8292) (w 0xf602d80188073 0x134c26b81a7066d 0x11d4124824b055e 0x1564818800809b)) (q (w 0x19243158277009a 0x1d8c37a875d046e 0x843af8023007a 0x74414b405b892e) (w 0x17612983b50c0e 0xabc26984af101d 0x18ac12182490496 0x17437a875d046e))) (q (q (w 0x224c417801f00aa 0x9dc02d876105be 0x643af876300ba 0x8dc324803d0046) (w 0x1560108403125e 0x1a84347804d0d45 0x13202dc24d0d4e 0x48c12f86af0d86)) (q (w 0x13624b805b0ca2 0x9b402dc1270d05 0xb202fc7c10d8a 0x1c543dd86a708f6) (w 0x14dc28188ff0a46 0x8dc32485bf00be 0x9f413b80bb0ace 0x17e106827b04f2)))))) (q (q (q (q (q (w 0x48c12f826d0951 0x9f4026805f00c7 0x204a026c2370c56 0x2ec2b380730402) (w 0x17c09387a680bf 0x1a840e881cb0cce 0x92c12682490d4e 0x1b240e884a880cb)) (q (w 0x5c0fd818e80d3 0x12c409d819d006a 0x159c03985311026 0x1b62a085690176) (w 0x194036812300d1 0x125c0268253076a 0x64010803d0046 0x7c391404d80aa))) (q (q (w 0x1962c28953003f 0x1abc36184451126 0x24bc12f88a70d8e 0x48c12582430806) (w 0x9e413e824d0d22 0x7c22f406f84f6 0x73c44984450b0a 0x1b1c35786c308ea)) (q (w 0xb200fc25f114e 0x1a9c0938685039a 0x16a016c7150f76 0x7c016826d0016) (w 0x159c11b85bf0072 0x100c49785630176 0x83413d827904fa 0x9f4037806300de)))) (q (q (q (w 0x224c0138064803f 0x1a8434786a3088a 0x1eda016c6a50d4e 0x3b40e481591126) (w 0x1440fd8015038a 0x12c4036813b030e 0x1a406480731026 0x24bc05d856701fa)) (q (w 0x9242a085690806 0xed40e382530496 0x934125802d0246 0x94c1da85650492) (w 0x6402a804d003e 0x8dc2df803d0046 0xb5c30b8403125e 0x7644be40198042))) (q (q (w 0x894064804b0d72 0x10c413b872b018e 0x26f447380ab030e 0x8400c875308a2) (w 0x31c20b8224803f 0x2140f981c88047 0x1052016c6430b6a 0x31c112802300c2)) (q (w 0x96448182ec8073 0x9dc3ba8773111a 0x843a98277121e 0x1d4a01ec019003e) (w 0x185c20188c50072 0x1f84023403985ae 0x1dd401e8039008f 0x64010801f01d6))))) (q (q (q (q (w 0x14416c876c803f 0x47c01ec3630ad6 0x24bc3bd85af05a2 0x12e3b5876f0806) (w 0x136063870b0449 0x16842ea841d02fd 0x5540e983030eda 0x134081805106c2)) (q (w 0xf4168846302e2 0x68c1b383790702 0x1dc423b84d309a2 0x18b202ac4750ea6) (w 0x61c3b682250422 0x12942538303063a 0x16e05d85c90ea6 0x12b402a804d008d))) (q (q (w 0x150c3b5804b00b6 0x1ddc3a984510ede 0x8dc31587730ef6 0x24bc05d85c90ace) (w 0x64010801f0806 0xa943f7873c808f 0x1dc00a86770256 0x2ec2b386430206)) (q (w 0x49c41b876a8097 0x32401186b9063a 0x134c268804b044a 0x1dec3bb84750ea6) (w 0x7c11b862b0ee6 0x8e00c80470042 0x105429983cf0a35 0x129a023c0c7044a)))) (q (q (q (w 0x243c13b872b030e 0x114401184ad008e 0x8e01080190ea6 0x134c44681c70171) (w 0xb40b98522808f 0x14e429982770a06 0x40c0288047095a 0x1dd423081590072)) (q (w 0x159c497802301d6 0x100c23a862b0c92 0x7c3bb82370176 0x1dec3a987710df2) (w 0x6601080190ee6 0xa3a00fc1bf0b49 0x7c21b87590fc2 0x643af87670eba))) (q (q (w 0x181c014401f8042 0x14da011c7670246 0x11e13b853909b6 0x8c3ad404b80ba) (w 0x1e2200fc0cb003e 0x56c42840238fc2 0x9e412d80a90166 0x90c2b287390346)) (q (w 0x16fc06b87050812 0x8c2018563046e 0x7c06b87a90f42 0x6442e401f8042) (w 0x12e025875a8047 0x8a026c8dd06c5 0xfaa00fc01f018e 0x29413b86951052)))))))) (q (q (q (q (q (q (q (w 0x54152873b0aca 0x8e32182370b7e 0x1d7c3ae81bf0095 0x1d8c11b86490c56) (w 0x7c00c87670046 0xb6c35840238042 0x213446e86ad0097 0x12d40604055889e)) (q (w 0x1e6c00a87dd023a 0xf8405d85c905b2 0x131c3d481bb0d56 0x22c366881f0f6a) (w 0x16e3f086430ea2 0x16c02688dd0095 0x1aac1f082d900a2 0x1f843a887a90376))) (q (q (w 0x73c0e580fe8097 0x342026c1d700b2 0x15041368053036a 0x1f3c4da805b8c86) (w 0x185c36686ab0096 0xb5c16c808b0376 0x1c743d487e10ea2 0x8c00f80210f7e)) (q (w 0x15402189908097 0x1a8c09586828087 0xbe4249405d8f5a 0xe5428980c080c3) (w 0x12d406288ef0556 0x13e43a0406381fa 0xe9c04b87430e96 0x170c031844f072e)))) (q (q (q (w 0x2742e482370b7e 0x190c05d85670206 0x18e01080190fc2 0x216a029c05302ed) (w 0x18a030c4b500c2 0x18e00c80210086 0x1c543dd812d0f49 0x1e440df40658a86)) (q (w 0x19603287970f26 0x1a63a681e30f61 0x1b63a287c90541 0x194c034804700b9) (w 0x2ec2b386490c56 0x16fc2b28643014a 0x11c3c94069846e 0x1b42b280690f2e))) (q (q (w 0x8dc324862b0b7e 0x19405d85670206 0x18c00c80210fc2 0x11e00f80230096) (w 0x29c018805303b9 0x1eec3a680050c02 0x1600b83450e2a 0x274002816d0029)) (q (w 0x2944d786c4800b 0xc63a486830116 0xc44a98455037d 0x100c49780c305a2) (w 0x8dc0b3809d00a2 0x12c0318019000a 0x16fc32180470046 0x2ec2b38103046e))))) (q (q (q (q (w 0xc600f80210fc2 0x1d24052805b00b9 0x40c32187b70e1a 0x112029c0bb0ace) (w 0x1163a2815307ce 0x8b40ee80350c59 0x115402280a700b6 0x30c168846312a6)) (q (w 0x5c028809d068a 0x40c00284750fb2 0x8dc2df80bb0ace 0x14c201892f0c86) (w 0x190c11b85bf000a 0xc405d85670206 0x8403180470fc2 0x12c011801f0032))) (q (q (w 0x169c18b844e800b 0xf841dc80931062 0x2743a880a50d56 0x128405785a68047) (w 0x113c2088277062e 0xee402480930aca 0x16fc00c80050046 0x1f84321809d046e)) (q (w 0x52002c01f0042 0x2c41d0401f8182 0x98c07a4023930e 0x10c3b886f90ed6) (w 0x6400287530eda 0x7c33540318042 0x19641808061007a 0x3f425a80310ede)))) (q (q (q (w 0x1401087530032 0x1dc400c81be803f 0x7c3bb87730ef6 0x7e002876f0042) (w 0x1fd43f082a30e79 0x1400f87530eda 0xc40df8776803f 0x1dcc3bd87710032)) (q (w 0x8ba018c021000a 0x1ccc1118059010e 0x1dd411286f90ed6 0x1db43fa82d9002e) (w 0xf605d85c90ea6 0x27c29b82770391 0x1a5c2818215049e 0x1be41f3865f0016))) (q (q (w 0x1ddc3a987750ee2 0xc43b7803d00aa 0x1db4112801f0fea 0x1dcc3bd87530032) (w 0x8a00fc021000a 0x3cc00f80190042 0x13c002876f0ed6 0x219a002c01f0032)) (q (w 0x16002801f0032 0x7c00a82a50125 0x84002844f0032 0x71c2fe83b4800b) (w 0x6600284850b66 0x1407e83ed0269 0x22dc0dc81ea803f 0xaa011c1b11102)))))) (q (q (q (q (q (w 0x79c00381df04a2 0x36c24281b11102 0x1400c8453003e 0x6040d5821e8033) (w 0x6c4440864d0046 0x22c200fc4851076 0x7c165853305f6 0x8e00280190a1e)) (q (w 0x1c28888950a5d 0x6c444081e7038e 0x8c0028019090a 0x66002802301b6) (w 0x193c011c26b0199 0x1eec004402b807e 0x53c2d287970e2a 0x240dd89948013))) (q (q (w 0xfc4518023029e 0x1407e83ed0fc2 0x223c06c40098032 0x3f41f6802a8047) (w 0x2600280090fc2 0x1d5a015c1cf0569 0x42434d40318e32 0xdcc3eb83ed04ee)) (q (w 0x53c01880d701de 0x4241a140318b3a 0x9ac3a287d704ee 0xf4018864e807b) (w 0x8fc01540318fc2 0x6400480308057 0x16440c64019800a 0x12640c181a10c42)))) (q (q (q (w 0xdbc30b843b012a 0xc2416b85f70ace 0xb7c3b082370176 0x7401640318eae) (w 0x24bc30b802502e6 0x1e5420182d7088a 0x14743c987910e02 0x111401b401d800a)) (q (w 0x10e122888a807b 0x82a022c4510081 0x17bc13c827b00f6 0x1eec3a6820703ae) (w 0x158c11b85bf0e2a 0x1142a180050806 0xd401d404781ae 0x17bc053827904f6))) (q (q (w 0x1c043a0802b121a 0x5c02387910f2e 0x16fc3fa82d901ae 0x1142a08569046e) (w 0x11e0a7864e8077 0x6402288a30076 0xee00280430fc2 0xc626380310eb1)) (q (w 0x1914463845502c1 0x7dc486810b04f2 0x7401f8095027e 0x159c28e80d70fea) (w 0x15a420188c50176 0x1416b86170a82 0x1a7200ec031098e 0xeb41f680a70066))))) (q (q (q (q (w 0x42c1e385e70e86 0x11140f7846b09ea 0x1e343a187a303ee 0xc400e87a10e0a) (w 0xb5c30b8403118a 0x8c026401d800a 0x4fc486827b0412 0x35c2a08569007e)) (q (w 0x8e16c87f5002e 0x1e54015803d1219 0x1e443cb87010e82 0x147406b80230f26) (w 0x15042b482370b7e 0x185c00e88a3008e 0x1f8400c800505ae 0x113c224401d8076))) (q (q (w 0x64002803b003a 0x250c360401d8fc2 0x187c16c808b00ae 0x1d6c3c7879d0e8a) (w 0x7607e87e1003a 0x2dc29c84c30e05 0xc6072826e8047 0x8a2019c3ed0d29)) (q (w 0x9e2228025004e 0x222c4018367025d 0xee00282370bee 0x2584445403d9146) (w 0x110c22984f5074e 0x11e273888a808b 0x39c36480310c01 0xf542cc860f0a86)))) (q (q (q (w 0x23140fb80450116 0x8a018c0150806 0x1664381860f0526 0x146413a40238be6) (w 0xc435e80150046 0x22c0fb8045008e 0xf420188c5007e 0x1400e803b0fc2)) (q (w 0x136412082328047 0xc620185630272 0x642025c0470009 0x1f043dd87c7004e) (w 0x24bc28e804b0a86 0xb5c30b8403118a 0x14ca013c00508a2 0x140c1d384c51306))) (q (q (w 0x1114025c4f109ea 0x9c3c980470f2a 0xfc01e81f70062 0x7420188c50076) (w 0x1401184510fc2 0x8c138801c8047 0x198434a4027800a 0xe941f680510aaa)) (q (w 0xe6a018c09d014a 0x159c018403d87be 0xeb2026c0bb087e 0x86c27a84f1078e) (w 0x8642dc85e50506 0x62c27881b50002 0x17bc222819f0276 0x100c462873503ee))))))) (q (q (q (q (q (q (w 0x190c05480a70176 0xd40cf818e8003 0x1cd42f780a70276 0x1b9a00bc103002e) (w 0xf201ac6dd0a86 0xd4370405587d2 0x15e3f68014806b 0x5202cc1930029)) (q (w 0x17cc00a405d836e 0x18e172801480c3 0x52032c0d50029 0x1e6400a40698202) (w 0x18cc00586e6802b 0x1437586e3044e 0x19c375400b9012 0x19e40480050db2))) (q (q (w 0x52a005c4b90016 0x1be1f1806d84fa 0x222a038c1d10235 0x1ee2288077926a) (w 0x1db40dd83ed0d2d 0x1d4c03d804f00fb 0x1dbc123800b1012 0x10a027c8090eee)) (q (w 0x1ee005807708a2 0x13e404804f0db1 0x1fe36b80230eb5 0x114440480470039) (w 0x150c36e40838016 0x1ec0418034810b 0x12e40058043009e 0x116c22a84f0809f)))) (q (q (q (w 0x2c1f2804e8107 0x90408c8694809f 0x23e25c86d6810f 0x2a42ab80cf002d) (w 0x83439c81a304f2 0x20c2a08583085e 0x5e0fb8403118a 0xe1c189805d09c5)) (q (w 0x1b5a02ec991096e 0x20243ad87530076 0x9dc28c86468077 0xae413088470352) (w 0x12d447386ff030e 0x11442a0856904fe 0x13c005803b03ee 0x1ec02784510082))) (q (q (w 0x2c02780910972 0x1b82005c00b07ca 0x89c25c803b850a 0x106404800b0022) (w 0x13e40481f10ea5 0x1b5c36c806f0111 0x4411386eb0a92 0x10425c800b1012)) (q (w 0x5c409c828c8023 0x83426c827b04f2 0x20c2a085b104a6 0x1060fb8403118a) (w 0x4625c80670021 0x1dc3b54047808e 0x19e00888090a86 0x7dc00880810089))))) (q (q (q (q (w 0x19c03e88090ea6 0x443a986d90eee 0x10436b40459012 0x202403b802280cf) (w 0x1174033806f8022 0x212033c00b008a 0x1b9c34683f1126a 0x44033824100de)) (q (w 0x222c0084067808a 0x1fa4174801a80df 0x3c407183f9028e 0x12ec18b80691216) (w 0x6e008800b00de 0x14402a406780ce 0x89c4048009009a 0x114004c0110016))) (q (q (w 0x904020404d80ce 0x1b5c22e83ed0d1a 0x440058045009a 0x6e00d8046808b) (w 0x6c40480090edd 0x1a004c0450dc2 0x1d425a801504aa 0x12e400580110012)) (q (w 0x1d4a004c01107ca 0x1d4a00ac80900fe 0x83200dc809010e 0x4200dc01b00e2) (w 0x24113800b10c2 0x2024002803a8013 0x18c445400b844e 0xee046888a8023)))) (q (q (q (w 0x241d383bb0249 0xc00580110076 0x3ac01c80008007 0x20243b9876f0eea) (w 0x109c02540018012 0x202401a80010046 0x540fb8403118a 0x4a001c0030012)) (q (w 0x1bd41f686950482 0x2ec40487530eba 0x2c3ad86d70eb2 0x35c10140118006) (w 0x20c38880170f46 0x4e20188c503ee 0x94c06b83ed0ec9 0x14742228037005a))) (q (q (w 0x100c46281f70106 0xe611b85bf0056 0x16c05380a90329 0x201c3f289130bde) (w 0x160c40480390f42 0x23140fb80830a82 0x16fc01580130806 0x17ba01dc009046e)) (q (w 0x4f42038705080a 0xac009803b0276 0x100c46282370b7e 0x4e004858f0c2e) (w 0x169401282af0e69 0x1c543e087c70322 0x7dc041858f0c2e 0xae0048403118a)))))) (q (q (q (q (q (w 0x1c243d680390f5d 0xac1a288090026 0x4e28e80090002 0xfb40f082410d19) (w 0x1b6437386df0d9e 0x2c40480130dc2 0x440fb80830006 0x2008c403118a)) (q (w 0x544048035003a 0xe25c80030022 0x1b5c008c3e50009 0xc009c01b1012) (w 0x6e3b188090ea6 0x2440480110dc9 0x22ea015c4b90006 0x1a8c3e080530246))) (q (q (w 0x111402086e30482 0x10dc11384b90056 0x2440480eb0006 0x2420188c50096) (w 0x1d4a015c01b03ee 0x4e3b188090026 0xd640480110db1 0x18f436f81270609)) (q (w 0xf941138809000a 0x15042b484b9006a 0x6c0fb802b0006 0x16fc2b284dc8007) (w 0xfb4352401b846e 0xc010816e8057 0x8c437440359012 0x8dc2fb80df007a)))) (q (q (q (w 0xe4017876a8073 0x1ddc11b85f70ede 0xc229803507ca 0x23a017c0091012) (w 0xd600188090042 0x5a401e86a90d29 0xc22986d7002a 0x1d6c00485410b06)) (q (w 0x2422985990972 0xd200ac0350006 0x207200ac01507ca 0x6c46c863304fa) (w 0x90c11388090042 0x199a00dc45d0082 0xd643538231086a 0x8cc2cc8169007a))) (q (q (w 0x90411b85f7044e 0x24229845d0082 0xc01780150036 0xbc00a801b07ca) (w 0x89c22440038006 0x21d401940158006 0x143c31788090ea6 0xc1138763009e)) (q (w 0x12e400540138026 0x14cc19e80568017 0x1ba4123801b898a 0x1dbc28782370bee) (w 0x2c00480031012 0x1ce413880308043 0x113c0098003044e 0x15042c18009002a))))) (q (q (q (q (w 0xa4421a800e805f 0x20ec3eb848d0526 0x8dc2fb802f0476 0x2400a844f0006) (w 0xad408685c4801f 0x143c00d800e8063 0x9a007c0030012 0xfb434540279012)) (q (w 0x4c045802f0482 0x2c013800f0067 0x1f3433f400f8042 0x24001850f0036) (w 0x3e00780210016 0x202400782710031 0xc0048015089e 0x175a007c0210016))) (q (q (w 0x143c00d401980f2 0x1b8425c8019010a 0x2425c8809001e 0x32007c00b0006) (w 0x59441d82930522 0x89c01780330476 0x2400a844f0006 0x9c37388090eee)) (q (w 0x1b9c40487770f62 0xe005800f0972 0x2e404800502dd 0x222006c00307ca) (w 0x1425c863d00da 0x89c00680131012 0xe00183e50006 0x89c31980290dd5)))) (q (q (q (w 0x12e40058809000a 0xd9c097888a8017 0x2c001875b0c9e 0x425c81e4801b) (w 0xc006800b00ea 0x9400b87ae8003 0x1364020813902b6 0x163c30b85410b62)) (q (w 0x100c46281f70106 0x3c120802a801f 0x147400680751082 0x2400184c70016) (w 0xdc07082288027 0x24bc2a08569088a 0x100c46281f70106 0xfb43514015847e))) (q (q (w 0x1d4420800f0482 0x131c005851d001a 0x5e00080090006 0x4e432085cf05dd) (w 0x5c2228015118e 0x3c11e823f0026 0x1d426380091082 0x100c462892f0a3a)) (q (w 0x340fb800b0006 0x113c22484b90002 0x60058009044e 0x146426c823b1165) (w 0x184236800702b2 0x1e242807508a6 0x193c1b38065003d 0xd02007c4c70ede))))))))) (q (q (q (q (w 0x8ec007820d038e 0x424280071076 0x15042d880091012 0xf940058003001a) (w 0x1f8436a40018016 0x12e440480050002 0x1e000803e8007 0x10c22740098fc2)) (q (w 0x1f8400180090892 0x8ec056883a8017 0x8c433981d10062 0x1d34404873d00aa) (w 0xc00580090e8a 0x17a001c7e10002 0x94c0ce81cf041e 0x9f403983b50b6a))) (q (q (w 0x202439e84970192 0x1ad43a687470e76 0x1ecc00080030f92 0x73c01640098002) (w 0x1cec404873d00d6 0x2e00087470de2 0xfdc19e80590261 0x2c1f988430c1e)) (q (w 0x1d3436a80050192 0xc3e486b504fa 0x1d2c39d88090e7a 0x1f8425c80010012) (w 0x1122004c05d0007 0x113c4048005000e 0x1e00087b30012 0x436a81c30009)))) (q (q (w 0x12e400380031012 0x8c3a240038fc2 0x72002c73d0daa 0x1e39e86d50092) (w 0xc00088090009 0x44048006800b 0x1f8400240038006 0x143f08002800b)) (q (w 0x4436a40038972 0x1f8400180011012 0x4910972 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h55 h59 h61 h80 h95 h97 h107 h108 h110 h114 h125 h126
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1268,Z2283,Z3765⟩,⟨Z406,(R Z1525 u62 62),Z2670,Z3910⟩,⟨(R (R Z747 u16 16) u31 31),(R u108 (R u98 Z1840 98) 108),(R (R Z2964 u123 123) u125 125),Z3993⟩,⟨(R u82 Z1007 82),Z2031,Z3465,Z4085⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1323 82),Z2333,Z3810⟩,⟨Z515,(R u127 (R u95 Z1594 95) 127),Z2732,Z3932⟩,⟨(R u80 Z815 80),Z1894,(R (R Z3092 u44 44) u59 59),(R Z4017 u23 23)⟩,⟨(R u18 Z1083 18),Z2058,Z3547,Z4127⟩⟩,⟨⟨(R u65 Z231 65),Z1400,(R u108 (R u80 Z2479 80) 108),Z3847⟩,⟨(R u108 (R u80 Z598 80) 108),(R u34 (R u1 Z1668 1) 34),(R u126 Z2794 126),Z3952⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1943 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4038⟩,⟨(R u95 Z1169 95),(R Z2115 u97 97),Z3616,Z4154⟩⟩,⟨⟨Z331,(R (R Z1469 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3884⟩,⟨Z648,(R u107 Z1781 107),(R (R Z2907 u119 119) u128 128),Z3972⟩,⟨Z950,(R (R Z2008 u111 111) u119 119),Z3331,Z4060⟩,⟨Z1223,(R u108 (R u107 Z2253 107) 108),Z3690,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1280,(R Z2299 u61 61),Z3787⟩,⟨(R u65 Z441 65),(R u126 Z1536 126),Z2680,Z3916⟩,⟨(R u80 Z752 80),Z1866,Z2981,Z3999⟩,⟨Z1032,Z2041,Z3491,Z4097⟩⟩,⟨⟨(R u65 Z129 65),Z1343,Z2384,Z3823⟩,⟨Z529,(R u127 (R u95 Z1599 95) 127),(R (R Z2750 u119 119) u125 125),Z3937⟩,⟨(R u80 Z819 80),(R Z1903 u97 97),(R (R Z3096 u44 44) u59 59),(R Z4022 u23 23)⟩,⟨(R u82 Z1103 82),Z2070,Z3574,Z4131⟩⟩,⟨⟨(R u65 Z238 65),Z1407,Z2512,Z3858⟩,⟨Z621,(R u98 Z1735 98),Z2871,Z3957⟩,⟨(R u18 (R Z900 u2 2) 18),Z1962,(R u63 Z3272 63),Z4044⟩,⟨Z1196,(R u34 Z2134 34),Z3620,Z4159⟩⟩,⟨⟨Z341,(R u95 Z1474 95),Z2630,Z3896⟩,⟨Z659,(R u107 Z1792 107),Z2912,Z3978⟩,⟨Z963,Z2013,Z3339,Z4065⟩,⟨Z1228,(R u108 (R u107 Z2257 107) 108),Z3733,Z1228⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1293 18),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3797⟩,⟨(R u65 Z449 65),(R u126 Z1545 126),Z2691,(R Z3922 u23 23)⟩,⟨(R u95 Z767 95),Z1880,Z2995,Z4007⟩,⟨Z1053,Z2046,Z3498,Z4106⟩⟩,⟨⟨Z194,(R (R Z1364 u31 31) u59 59),(R u63 Z2396 63),Z3830⟩,⟨(R u107 Z551 107),(R (R Z1629 u16 16) u31 31),(R Z2778 u62 62),Z3942⟩,⟨(R u80 Z824 80),(R u34 Z1910 34),(R u126 Z3221 126),(R Z4028 u23 23)⟩,⟨(R u82 Z1115 82),(R u107 Z2091 107),Z3579,Z4137⟩⟩,⟨⟨Z300,Z1424,(R (R Z2538 u97 97) u114 114),Z3864⟩,⟨Z631,Z1746,(R Z2880 u55 55),Z3962⟩,⟨(R u82 Z906 82),(R Z1979 u55 55),Z3318,Z4048⟩,⟨Z1202,(R u108 (R u98 Z2157 98) 108),Z3639,Z4165⟩⟩,⟨⟨Z346,(R u95 Z1484 95),(R (R Z2646 u119 119) u123 123),(R Z3900 u23 23)⟩,⟨Z665,(R u34 Z1811 34),(R (R Z2934 u59 59) u61 61),Z3983⟩,⟨(R u18 Z971 18),Z2018,Z3395,Z4071⟩,⟨Z1241,(R u108 Z2265 108),Z3739,Z1241⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1306 18),(R (R Z2327 u110 110) u125 125),Z3805⟩,⟨Z469,(R u127 (R u95 Z1586 95) 127),(R (R Z2721 u55 55) u61 61),Z3926⟩,⟨(R u80 Z810 80),Z1887,(R u126 Z3004 126),Z4011⟩,⟨Z1074,Z2053,Z3521,Z4111⟩⟩,⟨⟨(R u1 Z211 1),(R Z1391 u123 123),Z2449,Z3837⟩,⟨(R u107 Z558 107),(R u95 (R u80 Z1640 80) 95),Z2783,Z3946⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1922 34),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),(R Z4032 u23 23)⟩,⟨(R u95 Z1160 95),(R u107 Z2102 107),Z3598,Z4143⟩⟩,⟨⟨Z315,Z1452,(R u34 (R u18 Z2560 18) 34),Z3880⟩,⟨Z637,(R Z1770 u43 43),Z2897,Z3966⟩,⟨Z917,Z1988,Z3324,Z4055⟩,⟨Z1215,(R u107 Z2211 107),Z3670,Z1215⟩⟩,⟨⟨Z372,Z1501,Z2655,Z3904⟩,⟨(R u80 Z700 80),(R u98 Z1828 98),Z2948,Z3987⟩,⟨(R u18 Z983 18),Z2025,Z3460,Z4076⟩,⟨Z1251,(R u108 Z2269 108),Z3760,Z1251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1271,Z2285,Z3774⟩,⟨(R u1 Z411 1),(R Z1526 u62 62),Z2673,Z3912⟩,⟨(R (R Z748 u16 16) u31 31),Z1852,Z2965,Z3994⟩,⟨(R u82 Z1009 82),Z2034,Z3467,Z4091⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1325 82),Z2336,Z3813⟩,⟨Z517,(R u127 (R u95 Z1595 95) 127),Z2736,Z3934⟩,⟨(R u80 Z816 80),Z1898,(R Z3093 u59 59),(R Z4018 u23 23)⟩,⟨(R u18 Z1087 18),Z2059,Z3559,Z4128⟩⟩,⟨⟨(R u65 Z232 65),Z1401,Z2488,Z3848⟩,⟨(R u108 (R u80 Z604 80) 108),(R u34 (R u1 Z1669 1) 34),(R u126 Z2799 126),Z3953⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1955 u110 110),(R u63 Z3269 63),Z4040⟩,⟨(R u95 Z1172 95),Z2117,Z3617,Z4155⟩⟩,⟨⟨Z333,(R (R Z1470 u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3885⟩,⟨Z651,(R u107 Z1789 107),(R (R Z2909 u119 119) u128 128),Z3975⟩,⟨Z952,(R (R Z2009 u111 111) u119 119),Z3333,Z4061⟩,⟨Z1224,(R u108 (R u107 Z2254 107) 108),Z3691,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1282,(R Z2300 u61 61),Z3789⟩,⟨(R u65 Z443 65),(R u126 Z1539 126),Z2681,Z3918⟩,⟨(R u95 (R u80 Z753 80) 95),Z1867,(R Z2990 u62 62),Z4000⟩,⟨Z1043,Z2042,Z3493,Z4099⟩⟩,⟨⟨(R u65 Z130 65),Z1344,(R u63 Z2385 63),Z3826⟩,⟨(R u107 Z542 107),(R u95 Z1600 95),(R (R Z2752 u119 119) u125 125),Z3938⟩,⟨(R u80 Z821 80),(R Z1904 u97 97),(R Z3097 u44 44),(R Z4024 u23 23)⟩,⟨(R u82 Z1107 82),Z2083,Z3575,Z4133⟩⟩,⟨⟨(R u65 Z239 65),Z1412,Z2513,Z3860⟩,⟨Z622,(R u98 Z1736 98),Z2872,Z3958⟩,⟨(R u82 Z901 82),Z1965,(R u63 Z3273 63),Z4045⟩,⟨Z1197,(R u34 Z2135 34),Z3632,Z4160⟩⟩,⟨⟨Z342,(R u95 Z1475 95),(R (R Z2641 u119 119) u123 123),Z3897⟩,⟨Z660,(R Z1795 u97 97),Z2922,Z3979⟩,⟨Z964,Z2014,Z3341,Z4067⟩,⟨Z1229,(R u108 (R u107 Z2258 107) 108),Z3735,Z1229⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1297 18),(R (R Z2324 u110 110) u111 111),Z3800⟩,⟨(R u65 Z450 65),(R u126 Z1546 126),(R Z2697 u114 114),Z3923⟩,⟨(R u80 Z804 80),Z1881,(R u126 Z2997 126),Z4008⟩,⟨Z1059,Z2047,Z3500,Z4108⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1366 u31 31) u59 59),(R u63 Z2398 63),Z3831⟩,⟨(R u107 Z554 107),(R (R Z1630 u16 16) u31 31),(R Z2779 u62 62),(R Z3943 u23 23)⟩,⟨(R u80 Z827 80),(R u34 Z1911 34),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),(R Z4029 u23 23)⟩,⟨(R u82 Z1120 82),(R u107 Z2093 107),Z3589,Z4138⟩⟩,⟨⟨Z302,Z1433,(R (R Z2539 u97 97) u114 114),Z3866⟩,⟨Z632,Z1752,(R Z2881 u55 55),(R Z3963 u23 23)⟩,⟨(R u82 Z907 82),Z1980,Z3319,Z4050⟩,⟨(R Z1203 u23 23),(R u108 (R u107 Z2198 107) 108),Z3641,(R Z1203 u23 23)⟩⟩,⟨⟨Z347,(R u95 Z1485 95),Z2647,Z3901⟩,⟨Z667,(R u34 Z1812 34),(R (R Z2935 u59 59) u61 61),Z3984⟩,⟨(R u18 Z972 18),Z2019,Z3434,Z4073⟩,⟨Z1242,(R u108 Z2266 108),Z3745,Z1242⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1311,(R (R Z2328 u111 111) u125 125),Z3806⟩,⟨Z492,(R u127 (R u95 Z1588 95) 127),(R (R Z2722 u55 55) u61 61),Z3928⟩,⟨(R u80 Z812 80),Z1888,(R Z3015 u114 114),Z4012⟩,⟨Z1076,Z2054,Z3524,Z4112⟩⟩,⟨⟨(R u1 Z213 1),Z1394,(R (R Z2458 u16 16) u44 44),Z3840⟩,⟨Z559,(R u80 Z1646 80),(R u126 Z2787 126),Z3947⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1932 98),(R u126 (R (R Z3228 u110 110) u125 125) 126),Z4034⟩,⟨Z1161,(R u107 Z2103 107),Z3602,Z4145⟩⟩,⟨⟨Z318,Z1453,(R u34 (R u18 Z2561 18) 34),Z3881⟩,⟨Z638,(R u107 Z1777 107),Z2901,Z3967⟩,⟨Z926,Z1997,Z3325,Z4056⟩,⟨Z1216,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3680,Z1216⟩⟩,⟨⟨(R Z374 u16 16),Z1502,Z2656,Z3906⟩,⟨(R Z722 u110 110),(R u108 (R u98 Z1836 98) 108),(R (R Z2959 u123 123) u125 125),Z3988⟩,⟨(R u18 Z985 18),Z2026,Z3462,Z4077⟩,⟨Z1254,(R u108 Z2275 108),Z3762,Z1254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1274,Z2294,Z3784⟩,⟨(R u1 Z420 1),(R u126 Z1533 126),Z2678,Z3914⟩,⟨(R (R Z749 u16 16) u31 31),Z1854,Z2968,Z3997⟩,⟨(R u82 Z1012 82),Z2039,Z3488,Z4093⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1332 82),Z2342,Z3816⟩,⟨Z518,(R u127 (R u95 Z1597 95) 127),(R (R Z2747 u119 119) u125 125),Z3935⟩,⟨(R u80 Z817 80),(R Z1900 u97 97),(R (R Z3094 u44 44) u59 59),(R Z4019 u23 23)⟩,⟨(R u18 Z1089 18),Z2063,Z3564,Z4129⟩⟩,⟨⟨(R u65 Z233 65),Z1404,Z2499,Z3849⟩,⟨(R u108 (R u80 Z609 80) 108),(R u34 Z1714 34),(R Z2802 u114 114),Z3955⟩,⟨(R u82 (R u65 Z864 65) 82),Z1958,(R u63 Z3270 63),Z4041⟩,⟨(R Z1178 u119 119),(R u34 Z2122 34),Z3618,Z4156⟩⟩,⟨⟨Z335,(R (R Z1471 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3886⟩,⟨Z653,(R u107 Z1790 107),(R (R Z2910 u119 119) u128 128),Z3976⟩,⟨Z961,(R (R Z2010 u111 111) u119 119),Z3335,Z4062⟩,⟨Z1226,(R u108 (R u107 Z2255 107) 108),Z3703,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1288,(R Z2302 u61 61),Z3791⟩,⟨(R u65 Z446 65),(R u126 Z1541 126),Z2682,Z3919⟩,⟨(R u95 (R u80 Z756 80) 95),Z1868,(R Z2991 u62 62),Z4005⟩,⟨(R Z1044 u23 23),Z2043,Z3495,Z4104⟩⟩,⟨⟨Z139,Z1355,(R u63 Z2390 63),Z3828⟩,⟨(R u107 Z545 107),Z1606,Z2753,Z3940⟩,⟨(R u80 Z822 80),Z1905,(R u108 Z3111 108),(R Z4025 u23 23)⟩,⟨(R u82 Z1109 82),(R Z2086 u43 43),Z3577,Z4135⟩⟩,⟨⟨Z261,Z1413,Z2525,Z3861⟩,⟨Z628,(R u98 Z1739 98),Z2875,Z3959⟩,⟨(R u82 Z902 82),Z1969,(R u63 Z3274 63),Z4046⟩,⟨Z1199,(R u108 (R u98 Z2145 98) 108),Z3633,Z4162⟩⟩,⟨⟨Z344,Z1478,(R (R Z2642 u119 119) u123 123),Z3898⟩,⟨Z663,(R u34 Z1800 34),Z2932,(R Z3981 u23 23)⟩,⟨Z967,Z2016,Z3384,Z4069⟩,⟨Z1235,(R u108 (R u107 Z2259 107) 108),Z3737,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u18 Z1303 18),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3801⟩,⟨(R u65 Z452 65),Z1547,(R Z2699 u114 114),Z3924⟩,⟨(R u80 Z806 80),Z1882,(R u126 Z2998 126),Z4009⟩,⟨Z1065,Z2051,Z3505,Z4109⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1367 u31 31) u59 59),(R u63 Z2402 63),Z3833⟩,⟨(R u107 Z556 107),(R (R Z1631 u16 16) u31 31),(R u126 Z2781 126),Z3944⟩,⟨(R u80 Z828 80),(R u34 Z1916 34),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R Z4030 u23 23)⟩,⟨(R u95 Z1157 95),(R u107 Z2094 107),Z3591,Z4139⟩⟩,⟨⟨Z305,Z1438,(R u34 (R u18 Z2551 18) 34),Z3868⟩,⟨Z633,Z1765,(R Z2883 u55 55),Z3964⟩,⟨(R u82 Z910 82),(R Z1982 u55 55),Z3321,Z4051⟩,⟨(R Z1205 u23 23),(R u108 (R u107 Z2200 107) 108),Z3644,(R Z1205 u23 23)⟩⟩,⟨⟨Z353,(R u95 Z1487 95),Z2652,Z3902⟩,⟨Z668,(R u98 Z1826 98),(R (R Z2938 u59 59) u61 61),Z3985⟩,⟨(R u18 Z981 18),Z2020,Z3437,Z4074⟩,⟨Z1247,(R u108 Z2267 108),Z3756,Z1247⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1316 82),Z2330,Z3808⟩,⟨Z512,(R u127 (R u95 Z1589 95) 127),(R (R Z2724 u55 55) u61 61),Z3930⟩,⟨(R u80 Z813 80),Z1892,Z3071,Z4013⟩,⟨(R u18 Z1077 18),Z2056,Z3525,Z4124⟩⟩,⟨⟨(R u65 Z221 65),Z1395,(R Z2459 u16 16),Z3841⟩,⟨(R (R Z588 u16 16) u44 44),(R u34 (R u1 Z1663 1) 34),(R u126 Z2788 126),Z3949⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1937 98),(R (R u126 (R Z3229 u110 110) 126) u128 128),Z4035⟩,⟨(R u95 Z1163 95),(R u107 Z2106 107),Z3613,Z4147⟩⟩,⟨⟨(R Z323 u23 23),Z1464,Z2594,Z3882⟩,⟨Z643,Z1778,Z2904,Z3969⟩,⟨(R Z938 u23 23),(R (R Z2005 u111 111) u119 119),Z3327,Z4057⟩,⟨Z1217,(R u108 (R u107 Z2250 107) 108),Z3684,Z1217⟩⟩,⟨⟨(R u80 Z387 80),Z1503,Z2664,Z3908⟩,⟨Z724,(R u98 Z1837 98),(R (R Z2960 u123 123) u125 125),Z3989⟩,⟨(R u82 Z997 82),Z2028,Z3463,Z4079⟩,⟨Z1260,Z2276,Z3763,Z1260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1277,(R Z2297 u61 61),Z3786⟩,⟨(R u1 Z421 1),(R u126 Z1535 126),Z2679,Z3915⟩,⟨(R u80 Z751 80),Z1860,Z2969,Z3998⟩,⟨Z1023,Z2040,Z3489,Z4095⟩⟩,⟨⟨(R u65 Z128 65),Z1341,(R Z2354 u62 62),Z3817⟩,⟨Z524,(R u127 (R u95 Z1598 95) 127),(R (R Z2748 u119 119) u125 125),Z3936⟩,⟨(R u80 Z818 80),(R Z1901 u97 97),(R (R Z3095 u44 44) u59 59),(R Z4020 u23 23)⟩,⟨(R u18 Z1094 18),Z2064,Z3572,Z4130⟩⟩,⟨⟨(R u65 Z237 65),Z1406,Z2511,Z3854⟩,⟨Z618,(R u34 (R Z1729 u2 2) 34),Z2859,Z3956⟩,⟨(R u82 (R u65 Z866 65) 82),Z1959,(R u63 Z3271 63),Z4042⟩,⟨Z1182,(R u34 Z2125 34),Z3619,Z4158⟩⟩,⟨⟨Z336,(R (R Z1473 u31 31) u61 61),Z2623,Z3895⟩,⟨Z657,Z1791,(R Z2911 u128 128),Z3977⟩,⟨Z962,Z2011,Z3337,Z4063⟩,⟨Z1227,(R u108 (R u107 Z2256 107) 108),Z3706,Z1227⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z1290 18),Z2320,Z3794⟩,⟨(R u65 Z447 65),(R u126 Z1542 126),Z2690,Z3920⟩,⟨(R u95 (R u80 Z758 80) 95),Z1875,(R u126 Z2992 126),Z4006⟩,⟨(R Z1046 u23 23),Z2045,Z3496,Z4105⟩⟩,⟨⟨Z174,(R (R Z1363 u31 31) u59 59),(R u63 Z2392 63),Z3829⟩,⟨(R u107 Z548 107),Z1617,Z2757,Z3941⟩,⟨(R u80 Z823 80),(R u34 Z1906 34),(R (R Z3119 u123 123) u128 128),(R Z4026 u23 23)⟩,⟨(R u82 Z1113 82),(R Z2088 u43 43),Z3578,Z4136⟩⟩,⟨⟨(R Z294 u66 66),Z1414,(R (R Z2537 u97 97) u114 114),Z3862⟩,⟨Z630,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2878,Z3961⟩,⟨(R u82 Z903 82),Z1971,Z3317,Z4047⟩,⟨Z1200,(R u98 Z2151 98),Z3635,Z4163⟩⟩,⟨⟨Z345,Z1479,(R (R Z2645 u119 119) u123 123),Z3899⟩,⟨Z664,(R u34 Z1802 34),(R (R Z2933 u59 59) u61 61),(R Z3982 u23 23)⟩,⟨Z969,Z2017,Z3385,Z4070⟩,⟨Z1236,(R u108 Z2261 108),Z3738,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1305 18),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3803⟩,⟨Z455,(R u127 (R u95 Z1583 95) 127),Z2700,Z3925⟩,⟨(R u80 Z807 80),Z1886,(R u126 Z3003 126),Z4010⟩,⟨Z1070,Z2052,Z3517,Z4110⟩⟩,⟨⟨(R u1 Z207 1),(R u95 Z1379 95),Z2435,Z3835⟩,⟨(R u107 Z557 107),(R u95 (R u80 Z1635 80) 95),Z2782,Z3945⟩,⟨(R u80 Z829 80),(R u34 Z1917 34),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),(R Z4031 u23 23)⟩,⟨Z1158,Z2096,Z3596,Z4141⟩⟩,⟨⟨Z309,Z1446,(R u34 (R u18 Z2557 18) 34),Z3875⟩,⟨Z634,(R Z1768 u43 43),(R Z2884 u55 55),Z3965⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1984 u55 55),Z3323,Z4053⟩,⟨Z1212,(R u108 (R u107 Z2205 107) 108),Z3663,Z1212⟩⟩,⟨⟨Z363,Z1500,Z2653,Z3903⟩,⟨Z671,(R u108 (R u98 Z1827 98) 108),Z2946,Z3986⟩,⟨(R u18 Z982 18),Z2021,Z3445,Z4075⟩,⟨Z1248,(R u108 Z2268 108),Z3758,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1319 82),Z2331,Z3809⟩,⟨Z513,(R u127 (R u95 Z1592 95) 127),(R (R Z2726 u55 55) u61 61),Z3931⟩,⟨(R u80 Z814 80),Z1893,Z3086,Z4014⟩,⟨(R u18 Z1081 18),Z2057,Z3546,Z4125⟩⟩,⟨⟨(R u65 Z226 65),Z1399,(R (R Z2460 u16 16) u44 44),Z3845⟩,⟨(R (R Z590 u16 16) u44 44),(R u34 (R u1 Z1666 1) 34),(R u126 Z2793 126),Z3951⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1938 98),(R u63 Z3235 63),Z4036⟩,⟨(R u95 Z1166 95),Z2109,Z3614,Z4149⟩⟩,⟨⟨Z330,(R Z1468 u31 31),(R (R Z2615 u55 55) u59 59),Z3883⟩,⟨Z645,(R u107 Z1780 107),(R (R Z2906 u119 119) u128 128),Z3971⟩,⟨(R Z940 u23 23),(R Z2006 u111 111),Z3328,Z4059⟩,⟨Z1218,(R u108 (R u107 Z2252 107) 108),Z3686,Z1218⟩⟩,⟨⟨Z402,Z1514,Z2665,Z3909⟩,⟨Z735,(R u108 (R u98 Z1839 98) 108),(R (R Z2961 u123 123) u125 125),Z3991⟩,⟨(R u82 Z1000 82),Z2029,Z3464,Z4083⟩,⟨Z1265,Z2281,Z3764,Z1265⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
