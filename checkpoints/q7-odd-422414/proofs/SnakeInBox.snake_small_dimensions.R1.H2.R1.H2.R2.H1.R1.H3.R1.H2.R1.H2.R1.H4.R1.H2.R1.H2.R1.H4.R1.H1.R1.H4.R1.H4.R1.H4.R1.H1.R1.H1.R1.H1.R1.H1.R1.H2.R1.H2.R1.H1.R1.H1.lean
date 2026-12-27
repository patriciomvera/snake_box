import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2571237 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1071953480082866318) (lf 14832836821) (lf 68727329366109)) (node (lf 11879456911) (lf 4094107701) (lf 68725718491165) (lf 3473719)) (node (lf 102814874558603) (lf 95509714816837451367415836) (lf 1117024664621220008) (lf 3441009)) (node (lf 7046832169) (lf 7315497035) (lf 132507191877809) (lf 117659421818926))) (node (node (lf 11208417415) (lf 132503030849709) (lf 119311441649815) (lf 1958111)) (node (lf 14161240211) (lf 11437260579116744491030) (lf 778327) (lf 3547567)) (node (lf 990878240020267148) (lf 1679561) (lf 1071986469458690250) (lf 3449251)) (node (lf 58827831861259) (lf 6375956551) (lf 1666395090623021106) (lf 105565599039546))) (node (node (lf 9597722763) (lf 8855301943827497320592) (lf 119311441666201) (lf 3416479)) (node (lf 10268893319) (lf 66524279119897) (lf 1612345298024710182) (lf 3424599)) (node (lf 12953264273) (lf 1646665) (lf 132507057873069) (lf 100065222246416)) (node (lf 1053944578930204810) (lf 114912656949392) (lf 13724918087124272185396) (lf 1753174))) (node (node (lf 1140973575) (lf 100617462112403) (lf 122610379350227) (lf 3326245)) (node (lf 48932092846089) (lf 12550815898) (lf 66527500755017) (lf 3457383)) (node (lf 96218610196615) (lf 15638012041) (lf 16040943791) (lf 126454038577176)) (node (lf 26941189349415) (lf 133605361377491) (lf 2039929) (lf 2064508)))) (node (node (node (lf 9799024774) (lf 35737416622125) (lf 14832803989) (lf 14020102025498824769596)) (node (lf 1812127763) (lf 16443154611) (lf 121510733389981) (lf 3391803)) (node (lf 12550627467) (lf 4228341815) (lf 58830516477995) (lf 3359091)) (node (lf 15637749927) (lf 7315496973) (lf 1085498367919587536) (lf 128654538260526))) (node (node (lf 1122313) (lf 106114751783057) (lf 999917878962077846) (lf 8658067521)) (node (lf 954862087250813074) (lf 12282380438) (lf 1859683) (lf 3342661)) (node (lf 1237135) (lf 1630279) (lf 1071985919098699946) (lf 3375485)) (node (lf 102816082665643) (lf 1504253957957566534) (lf 133605898215603) (lf 128655343566906))) (node (node (lf 13624270987) (lf 32439284441139) (lf 1117012018962530504) (lf 3547567)) (node (lf 118209782161559) (lf 66524279021593) (lf 131407277777063) (lf 3178841)) (node (lf 1482921) (lf 5973352521) (lf 139104396091597) (lf 119856431841296)) (node (lf 7315234859) (lf 50033618231379) (lf 136905641320661) (lf 1785946))) (node (node (lf 9731956875) (lf 102816619585683) (lf 122610245066907) (lf 3309867)) (node (lf 972861642219094152) (lf 35738222026797) (lf 13282196226605859799080) (lf 3359083)) (node (lf 100617059360903) (lf 7181393995) (lf 62129722695761) (lf 138548666662936)) (node (lf 11142112670088899674150) (lf 1089990970954121427) (lf 13872528070710125199416) (lf 136354877866086)))) (node (node (node (lf 4764852231) (lf 62125695688721) (lf 48934106488855) (lf 16980541676)) (node (lf 5570256915) (lf 31339772796967) (lf 1135028616763703500) (lf 3522875)) (node (lf 120409073868939) (lf 35738222010417) (lf 1630361895557480490) (lf 3506547)) (node (lf 1044931881915957384) (lf 13758980237) (lf 1085497268139327664) (lf 105565330604086))) (node (node (lf 900803498022609030) (lf 132504104607917) (lf 48934106603545) (lf 14167680481138641338432)) (node (lf 47830433718291) (lf 35737953558581) (lf 133606435250403) (lf 3440975)) (node (lf 122056126677134) (lf 5839052807) (lf 68726792478797) (lf 3383707)) (node (lf 129204227498123) (lf 1712209) (lf 1099011914909499570) (lf 117660629778496))) (node (node (lf 7453250302387237781643) (lf 32439284424723) (lf 1117012018828214424) (lf 3391763)) (node (lf 12282159239) (lf 32439015923739) (lf 1071984270166999238) (lf 3490139)) (node (lf 30239724216359) (lf 99135754527527676485877768) (lf 1135039063399415980) (lf 131951059927056)) (node (lf 7315234829) (lf 63228026216531) (lf 139104933028053) (lf 133055537627226))) (node (node (lf 11745239183) (lf 837769598330101906) (lf 999920078253867162) (lf 3457327)) (node (lf 50031738724379) (lf 68723570860085) (lf 136904835915977) (lf 3506539)) (node (lf 819750800968704134) (lf 120410282221707) (lf 13577380161132188991568) (lf 126454307012636)) (node (lf 97318524510375) (lf 6241820755) (lf 136905574121688) (lf 138554169589866)))) (node (node (node (lf 13355786375) (lf 62126769446953) (lf 12617996332616565440534) (lf 1056863)) (node (lf 10403111059) (lf 30239992635415) (lf 1135028616360984732) (lf 3408193)) (node (lf 51131384569869) (lf 11806492703664705568816) (lf 130307900137643) (lf 3342709)) (node (lf 58827831877675) (lf 14832738445) (lf 64329148424243) (lf 128655075131446))) (node (node (lf 1812062219) (lf 132503030800529) (lf 12691900403601361141784) (lf 3285391)) (node (lf 47832446984199) (lf 66524279136297) (lf 1892455) (lf 3244369)) (node (lf 1253521) (lf 127008023044231) (lf 13429788191944845393964) (lf 3506559)) (node (lf 129205167022219) (lf 62127843385361) (lf 68727597867123) (lf 128655746220096))) (node (node (lf 918820095555379338) (lf 11289668611578937106450) (lf 12765570287955625001034) (lf 3178789)) (node (lf 7896026202252887867526) (lf 11584834533905444192282) (lf 1071984270166769830) (lf 3309923)) (node (lf 56628540137479) (lf 14564335817) (lf 16175194347) (lf 102264782405656)) (node (lf 15906250925) (lf 12470404365078758055954) (lf 1135043461982863540) (lf 1917034))) (node (node (lf 44533509398543) (lf 1089973376620322962) (lf 1810525) (lf 3277107)) (node (lf 10537361547) (lf 68723839311917) (lf 136904835670185) (lf 3342701)) (node (lf 3288670247) (lf 128657491845258) (lf 132507192107241) (lf 138548935098396)) (node (lf 131403384971431) (lf 7852499029) (lf 16712007896) (lf 131403384971431))))) (node (node (node (node (lf 1138823) (lf 1071953480082833550) (lf 16443449557) (lf 68727329366077)) (node (lf 14026940559) (lf 3825639445) (lf 139103053766869) (lf 3506487)) (node (lf 120409073885339) (lf 4362592315) (lf 1925227) (lf 3457393)) (node (lf 7046897705) (lf 6241787981) (lf 132507057856721) (lf 119858445107246))) (node (node (lf 13355901063) (lf 106114751783081) (lf 118211661586583) (lf 1949918)) (node (lf 14161436819) (lf 100617327796375) (lf 14967070935) (lf 3178821)) (node (lf 1269911) (lf 1745097) (lf 1071986469458690218) (lf 3473785)) (node (lf 10994520702001000833034) (lf 5033746447) (lf 134706483716307) (lf 119859250413626))) (node (node (lf 11476770955) (lf 8855301943827497287824) (lf 136903762043033) (lf 3449251)) (node (lf 12282175639) (lf 35737953443865) (lf 131407277777123) (lf 3473751)) (node (lf 105563586494608) (lf 5436416071) (lf 139104127639757) (lf 102264245534736)) (node (lf 1417261) (lf 131955422757008) (lf 13724936101522781667380) (lf 126458199326806))) (node (node (lf 3154255887) (lf 133602945179827) (lf 121510733439179) (lf 3162407)) (node (lf 10330573028832560988180) (lf 12550750362) (lf 66527500754985) (lf 3506535)) (node (lf 127005338443943) (lf 1663051) (lf 16040911023) (lf 128653061865496)) (node (lf 26941189349391) (lf 120410953375891) (lf 66528306077785) (lf 128658296356966)))) (node (node (node (lf 1105927) (lf 35737416622121) (lf 16443416725) (lf 14020102025498287898684)) (node (lf 3422740499) (lf 16443154581) (lf 139103053766813) (lf 3440955)) (node (lf 14698111115) (lf 4228341807) (lf 1630362445917470794) (lf 3391859)) (node (lf 11879653513) (lf 14027432139) (lf 1085498367919587504) (lf 131953073193006))) (node (node (lf 13745036271623) (lf 132504104607919) (lf 999917328870719638) (lf 8658034801)) (node (lf 954862087519248530) (lf 100617260679318) (lf 63229100089443) (lf 3490121)) (node (lf 1826967) (lf 5839069255) (lf 1941613) (lf 3391869)) (node (lf 129204361732267) (lf 1504253957957566478) (lf 134156727894226) (lf 131953878499386))) (node (node (lf 11476885643) (lf 63225610018867) (lf 977398781112287384) (lf 3383707)) (node (lf 12282159251) (lf 1531963) (lf 131407143526599) (lf 3359067)) (node (lf 1482925) (lf 7047094345) (lf 139104396091565) (lf 1179664)) (node (lf 4094042157) (lf 63227757764691) (lf 136905641320629) (lf 126458467762266))) (node (node (lf 96216999387275) (lf 133603213631667) (lf 120410684874907) (lf 3359023)) (node (lf 1269787) (lf 35738222026781) (lf 136905372803303) (lf 3391851)) (node (lf 127005875364007) (lf 6107521035) (lf 62129722695729) (lf 102265050841116)) (node (lf 11142112670088899674126) (lf 981902380739747986) (lf 13872528070710125068344) (lf 138553901154406)))) (node (node (node (lf 2617434119) (lf 35737416605713) (lf 12617996333166656897094) (lf 16980541660)) (node (lf 82814444134824463330082835) (lf 31339772796951) (lf 995415378645057692) (lf 3277117)) (node (lf 8043618171440365453450) (lf 96718788228421268288241712) (lf 131407546245347) (lf 3539315)) (node (lf 1400875) (lf 14832771277) (lf 1990771) (lf 119858981978166))) (node (node (lf 900812294652502150) (lf 132503030833297) (lf 66526426882121) (lf 3162371)) (node (lf 47830433718279) (lf 35737953558569) (lf 15705358563) (lf 3457359)) (node (lf 1286297) (lf 6912794631) (lf 68727060930637) (lf 3408255)) (node (lf 102816082649227) (lf 7583965261) (lf 1099011914909499570) (lf 119859653066816))) (node (node (lf 15944059559947) (lf 63225878470707) (lf 1794139) (lf 3490067)) (node (lf 14429642887) (lf 11584834534455804051498) (lf 1071984270166999206) (lf 3318163)) (node (lf 56628540153895) (lf 14027399367) (lf 1080994218401956012) (lf 136349106503696)) (node (lf 11879686315) (lf 50033618214931) (lf 139104933028021) (lf 136354072559706))) (node (node (lf 11745222795) (lf 1089973376620331187) (lf 999920078253801626) (lf 3506479)) (node (lf 50031738707987) (lf 33539064438813) (lf 136904835915945) (lf 3539307)) (node (lf 1035923583082487942) (lf 129207314768011) (lf 13577380161132188991536) (lf 128653330300956)) (node (lf 97318524510351) (lf 7852433491) (lf 16712106216) (lf 136355548954736)))) (node (node (node (lf 10134610055) (lf 62126769446929) (lf 122610110882003) (lf 1056831)) (node (lf 12013723795) (lf 11437260579666835947558) (lf 1826911) (lf 3440961)) (node (lf 10478164998020038606868) (lf 1581232) (lf 131407411962059) (lf 3252619)) (node (lf 32438747488267) (lf 15906480269) (lf 1666395641519816786) (lf 131953610063926))) (node (node (lf 2885804043) (lf 132504104607889) (lf 136903762043093) (lf 3293443)) (node (lf 10268893331) (lf 66524279136281) (lf 1612345848116297798) (lf 3342675)) (node (lf 1581209) (lf 126458200129735) (lf 13429788193594314162220) (lf 3539327)) (node (lf 837765199746654346) (lf 12396716465226405969936) (lf 66528306159701) (lf 131954281152576))) (node (node (lf 918828892453732493) (lf 11289920813158069854226) (lf 12765570287955625000986) (lf 3227941)) (node (lf 1253401) (lf 102816351084699) (lf 1071983720075411622) (lf 3359079)) (node (lf 10847144907794660253702) (lf 15638077641) (lf 16175194343) (lf 105563317338136)) (node (lf 15906218125) (lf 120410953392339) (lf 1117027414004367540) (lf 1966192))) (node (node (lf 10035389090457605750796) (lf 1482805) (lf 68725718605901) (lf 3359031)) (node (lf 12550643867) (lf 68723839311901) (lf 1117024664621465800) (lf 3285391)) (node (lf 3825541159) (lf 1679437) (lf 132507192107217) (lf 100067235512366)) (node (lf 131403384971407) (lf 14564368595) (lf 136905574121688) (lf 131403384971407))))) (node (node (node (node (lf 1204359) (lf 1071952929991475342) (lf 14564368533) (lf 14020102025498824900700)) (node (lf 7674638247921714299016) (lf 7852204085) (lf 121510733455517) (lf 3522871)) (node (lf 12550627475) (lf 4362592311) (lf 59930565173291) (lf 3482023)) (node (lf 7046766601) (lf 7315529805) (lf 132507057856689) (lf 1425454))) (node (node (lf 13356032135) (lf 97318524493969) (lf 999917878962176198) (lf 8658067577)) (node (lf 15944596496403) (lf 100617260679318) (lf 1827035) (lf 3227973)) (node (lf 1269903) (lf 1745101) (lf 1071986469458493610) (lf 3539321)) (node (lf 10994736874783114616842) (lf 6375956495) (lf 134706483716275) (lf 1523770))) (node (node (lf 10403045515) (lf 8855301943827363070096) (lf 136903762026649) (lf 3482023)) (node (lf 14429659287) (lf 66524816023593) (lf 128108608643271) (lf 3490135)) (node (lf 160532187676712) (lf 5973286983) (lf 139104127639725) (lf 105562780467216)) (node (lf 3288703019) (lf 131955422724240) (lf 13724936103172250435636) (lf 128657222615126))) (node (node (lf 3154239499) (lf 102816485367955) (lf 121510733439131) (lf 3162411)) (node (lf 14563877015) (lf 102816283967642) (lf 66528037642281) (lf 3539303)) (node (lf 100616656707719) (lf 6107537483) (lf 1080995317913796782) (lf 131951596797976)) (node (lf 26941189316623) (lf 133605092909203) (lf 70926620893241) (lf 131956831289446)))) (node (node (node (lf 1543626759) (lf 35737416622097) (lf 1761367) (lf 139104664527069)) (node (lf 5570224147) (lf 134152566751380) (lf 139103053717661) (lf 3473723)) (node (lf 14698373275) (lf 4228309039) (lf 1630362445917470762) (lf 3424627)) (node (lf 15637815465) (lf 14832738507) (lf 1085498367919390896) (lf 133052584837166))) (node (node (lf 40133852274697) (lf 132503030849681) (lf 1777753) (lf 8658034753)) (node (lf 1237015) (lf 12282282134) (lf 194620672491619) (lf 3359055)) (node (lf 1826959) (lf 6912811079) (lf 68727060930667) (lf 3416479)) (node (lf 102815948431499) (lf 1504253957957533710) (lf 134156727894194) (lf 136351925076026))) (node (node (lf 13624369291) (lf 63225878454323) (lf 1117012018962530456) (lf 3490065)) (node (lf 14429642899) (lf 33539064487979) (lf 131407143526567) (lf 3391835)) (node (lf 12081004712) (lf 7047159881) (lf 132507057627309) (lf 126453501706256)) (node (lf 7315267629) (lf 63228026200147) (lf 139104664576213) (lf 128657491050586))) (node (node (lf 9731956871) (lf 133602945163411) (lf 999920078253867210) (lf 3408175)) (node (lf 50029725442067) (lf 68723839311931) (lf 132506789404873) (lf 3441003)) (node (lf 127005338427527) (lf 7181262859) (lf 62129722499121) (lf 105563585773596)) (node (lf 11142112670088899641358) (lf 1089988771796639890) (lf 13872528070709319761976) (lf 131957099724906)))) (node (node (node (lf 4764917767) (lf 62126769446957) (lf 12617996333166656897046) (lf 16980476124)) (node (lf 10403094675) (lf 34638441930791) (lf 1135028616763703452) (lf 3350935)) (node (lf 1286173) (lf 11806492703664705601592) (lf 131407546245291) (lf 3277173)) (node (lf 32438747504683) (lf 15906513101) (lf 64329148555347) (lf 1490998))) (node (node (lf 900812294652559497) (lf 106114751733905) (lf 48934106505241) (lf 3187075)) (node (lf 47832447000599) (lf 35737953558553) (lf 16242229475) (lf 3490127)) (node (lf 1286289) (lf 127008023060679) (lf 68727060930605) (lf 3441023)) (node (lf 129205167055019) (lf 7583965257) (lf 133605831098546) (lf 1572928))) (node (node (lf 24740957921293) (lf 63225610002451) (lf 51133398278219) (lf 3490073)) (node (lf 14429905047) (lf 11584834534455804051482) (lf 8781695141208057757862) (lf 3514795)) (node (lf 30239724199943) (lf 14564270279) (lf 1135037413930401964) (lf 138548129792016)) (node (lf 15906218155) (lf 63227757748243) (lf 136905641074869) (lf 138553095848026))) (node (node (lf 11745222791) (lf 1089971177462849682) (lf 990912328639266970) (lf 3522863)) (node (lf 50031738707979) (lf 68723570860061) (lf 136905372803273) (lf 3178861)) (node (lf 1035927981128999046) (lf 119860459298954) (lf 13577380161132188794928) (lf 131951865233436)) (node (lf 131403519221931) (lf 6241853525) (lf 16712106200) (lf 138554572243056)))) (node (node (node (lf 11208351879) (lf 106114751783085) (lf 119311441748167) (lf 778303)) (node (lf 14161207443) (lf 11437260579666835947542) (lf 6376087639) (lf 3473729)) (node (lf 14832345243) (lf 630857) (lf 131407411962027) (lf 3375481)) (node (lf 58827831894059) (lf 8707854109071898132620) (lf 1666395641519816754) (lf 136351656640566))) (node (node (lf 5033287691) (lf 8855301943827497320616) (lf 119311441764505) (lf 3326211)) (node (lf 100615582834835) (lf 35737953542169) (lf 1612345848116297766) (lf 3359063)) (node (lf 1581201) (lf 117661167575174) (lf 139104396091627) (lf 3277185)) (node (lf 1053944579064430763) (lf 132505178579089) (lf 68727597867093) (lf 136352327729216))) (node (node (lf 1171471) (lf 11289920815357093109778) (lf 12765570287955624935450) (lf 3260709)) (node (lf 31337759301641) (lf 102816283967642) (lf 1908841) (lf 3408231)) (node (lf 10847144912192706764806) (lf 15638143177) (lf 16175194287) (lf 119856968712216)) (node (lf 1062946280693907596) (lf 133605092925651) (lf 1135041812513849524) (lf 1982578))) (node (node (lf 10035389090457605750792) (lf 3825639475) (lf 68725718605853) (lf 3408183)) (node (lf 14698127515) (lf 68723570810909) (lf 1080992019110232232) (lf 3375473)) (node (lf 7046766631) (lf 5436448843) (lf 132507192107185) (lf 102266258800686)) (node (lf 792729753094504590) (lf 14832804051) (lf 2072701) (lf 792729753094504590))))) (node (node (node (node (lf 1204363) (lf 1450033) (lf 16443482325) (lf 14020102025498824900668)) (node (lf 5570207763) (lf 7852236853) (lf 139103053766861) (lf 3359035)) (node (lf 14698111123) (lf 4362592303) (lf 59930564976683) (lf 3539313)) (node (lf 11879653543) (lf 7315628109) (lf 132506789224625) (lf 126455514972206))) (node (node (lf 7305658333200028598407) (lf 132503030849705) (lf 999917878962176150) (lf 8658067569)) (node (lf 954848893111279762) (lf 12282380454) (lf 1827031) (lf 3293509)) (node (lf 1826971) (lf 14228750536) (lf 1062978719843958954) (lf 3187075)) (node (lf 10994736881380184383498) (lf 6375923727) (lf 134706483585203) (lf 126456320278586))) (node (node (lf 11476787339) (lf 1466419) (lf 136903761928345) (lf 3514795)) (node (lf 100615582834823) (lf 66524816023577) (lf 128108608643239) (lf 3539287)) (node (lf 1417385) (lf 7047028807) (lf 130307900154029) (lf 117657408552976)) (node (lf 4094009387) (lf 1728595) (lf 139104933028083) (lf 131955757547606))) (node (node (lf 3154239495) (lf 133603213615283) (lf 121510733373595) (lf 3244331)) (node (lf 119307280507017) (lf 35738222026805) (lf 13282196222757367775272) (lf 3342697)) (node (lf 127005875314855) (lf 7181279307) (lf 1974385) (lf 136349643374616)) (node (lf 34637770743847) (lf 133605361344659) (lf 13872528070710125199448) (lf 133056342933606)))) (node (node (node (lf 2617368583) (lf 62126769446959) (lf 48934106587207) (lf 139104597410012)) (node (lf 3422773267) (lf 1499191) (lf 139103053652125) (lf 3506491)) (node (lf 120409073868947) (lf 1581121) (lf 1630362445917274154) (lf 3473779)) (node (lf 15637749897) (lf 15906480331) (lf 1085498367650955440) (lf 102266795671606))) (node (node (lf 92918464454791) (lf 106114751766673) (lf 66526426882133) (lf 8657969217)) (node (lf 30238247673875) (lf 100617260679318) (lf 194621209362531) (lf 3408207)) (node (lf 14966546575) (lf 6912925767) (lf 62129722712109) (lf 3359103)) (node (lf 129205167038635) (lf 1504253957554880526) (lf 134156727763122) (lf 138550948364346))) (node (node (lf 13624500363) (lf 63225475784723) (lf 1117012018962432152) (lf 3522833)) (node (lf 118209782145171) (lf 33539064422427) (lf 131407143297191) (lf 3473755)) (node (lf 1368103) (lf 7047028745) (lf 139104127393965) (lf 128652524994576)) (node (lf 7315365933) (lf 63227623530515) (lf 139104664576181) (lf 131956025983066))) (node (node (lf 96216999387271) (lf 133603213598867) (lf 8191345281055680184474) (lf 3440943)) (node (lf 32437539397643) (lf 33539064504349) (lf 132506789404841) (lf 3457387)) (node (lf 127005875298439) (lf 129207314784459) (lf 62129454063665) (lf 1277980)) (node (lf 11142112669538808283150) (lf 1089990970819895442) (lf 136905641238745) (lf 136355146301546)))) (node (node (node (lf 10134560903) (lf 35737416572945) (lf 12617996333166656798742) (lf 139104597410012)) (node (lf 14161191059) (lf 31339772698647) (lf 1135028616763637916) (lf 3375425)) (node (lf 33537051025429) (lf 11806492703664705601584) (lf 130307900334251) (lf 3309941)) (node (lf 58827026571307) (lf 15906611405) (lf 64329148555315) (lf 126456051843126))) (node (node (lf 1138699) (lf 132504104607913) (lf 66526426882073) (lf 3260675)) (node (lf 47832446984211) (lf 66524816023607) (lf 16242262243) (lf 3539279)) (node (lf 1581213) (lf 118210990497927) (lf 13429734148749316948012) (lf 3473791)) (node (lf 129204361715851) (lf 7583965201) (lf 2007157) (lf 126456722931776))) (node (node (lf 774704907479523466) (lf 63225878437907) (lf 50033349713947) (lf 3391773)) (node (lf 118209782145159) (lf 11584834534455803985946) (lf 1044962122311188646) (lf 3162467)) (node (lf 56628540203047) (lf 15638012103) (lf 1135039063399170220) (lf 100065759117336)) (node (lf 11879686285) (lf 63228026183699) (lf 139104664330421) (lf 1884262))) (node (node (lf 783705509597364358) (lf 1089973376486105234) (lf 999919527894007962) (lf 3162419)) (node (lf 10537361555) (lf 68723839311925) (lf 136905372803241) (lf 3244397)) (node (lf 1384489) (lf 128656552321162) (lf 13577380161131920359472) (lf 136349911810076)) (node (lf 131403519221927) (lf 7852466261) (lf 136905574121688) (lf 138555109113976)))) (node (node (node (lf 13355835527) (lf 97318524526737) (lf 119311441748119) (lf 210015311609918)) (node (lf 12013756563) (lf 11437260579666835849238) (lf 778331) (lf 3522881)) (node (lf 14832345229) (lf 178126521466952) (lf 131407411765419) (lf 3424633)) (node (lf 58827026554891) (lf 6376005707) (lf 1666395641519685682) (lf 138550679928886))) (node (node (lf 2885902347) (lf 8855234388183685070992) (lf 136903762043081) (lf 3350935)) (node (lf 118207768879251) (lf 66524816023605) (lf 1612345848116068390) (lf 3408215)) (node (lf 12953297041) (lf 126457260597382) (lf 132507057873101) (lf 95667175669776)) (node (lf 1053937981860438154) (lf 132505178546321) (lf 68727597867061) (lf 138551351017536))) (node (node (lf 1140973579) (lf 102816619602099) (lf 12765570287405265141786) (lf 3309861)) (node (lf 48932092846103) (lf 12550815914) (lf 66528037642343) (lf 3424615)) (node (lf 100617059377319) (lf 14564270217) (lf 16040943847) (lf 1245208)) (node (lf 1433647) (lf 133605361361107) (lf 1135043461982617780) (lf 2031736))) (node (node (lf 9731956877) (lf 4094074931) (lf 68725718556701) (lf 3424567)) (node (lf 102814874558611) (lf 68723570745373) (lf 1117020816129196200) (lf 3408241)) (node (lf 3825606697) (lf 6241755211) (lf 132507192074417) (lf 105564793733166)) (node (lf 1071953480082866342) (lf 16443416787) (lf 70926889492541) (lf 1071953480082866342))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e123fcc3e10849 0x1dfa3fdc74b0422 0x1d123fec2110436 0x1cfe3fe873f041e) (w 0x1b6a3fec359064d 0x1c8433747ff8e62 0x1f7a401c6df1003 0x1a5a402c7d709be)) (q (w 0x192434f48078e62 0x2026390871e8d3f 0x1c84380480b8d36 0x12c4268471f8e3e) (w 0x203e2208326901b 0x1dea408c7310cd5 0x179a3bdc307060a 0x1cbc30f481389be))) (q (q (w 0x1cc438e48158c96 0x2066398872e902f 0x1a1a40dc7ff0e39 0x191437046878e62) (w 0x1c7240fc4c1103b 0x208630f88199032 0x19ea335c8070cd5 0x1cc437e4817902e)) (q (w 0x15dc412c72f1047 0x1c6c37b48278c3e 0x1932414c5390cb6 0x6d4102464d8daa) (w 0x20b60ab81e89057 0xc62417c8110df9 0x1ce430f4831841e 0x187c324873a9067)))) (q (q (q (w 0x20de185877e906b 0x20e618183050f1d 0x1df241dc19d03d5 0x223bec3070606) (w 0x1c9c33b483d84de 0x96e0a2825b0cb2 0xa6a33bc0d50261 0xbb4189483f856e)) (q (w 0xd4c1ac84289083 0x1b6e41186da9087 0x804422c0490a49 0x21260ea8610908f) (w 0x1622425c6870d2d 0x14f4290484d8a7a 0x192e3258728909f 0x1aca428c303062d))) (q (q (w 0xeb439b88538e0a 0x1b5435a48558c3e 0x19fa42bc6730d6b 0x1cb434c48598c86) (w 0x1cc4365485b8e56 0x2176323868e8d97 0x1b4242fc72d0d11 0x18a43f0485d90ba)) (q (w 0x218e365872890c3 0x198418f863f0d51 0x1cd639a861e90cb 0x203a41ac8350d09) (w 0x1914338443d887a 0x219e25087c0901f 0x21a6083810b0011 0x1a5c33dc7310cf5))))) (q (q (q (q (w 0x191e323868290d7 0x1af2360c7210d81 0x192438346bd8e62 0x1c1439b486d8aee) (w 0x7b4338c61f0ce2 0x21c6324867490df 0xc9a439c6c10d61 0x1cb43954875890e)) (q (w 0x21e60c4814c90ef 0x21ee3da82b70fbd 0x8740a6487d8f2a 0x97431c867890ff) (w 0x1a8c18f425d8cba 0x51431f86608c73 0x19862e385f48c7f 0xb7a43fc22310fd))) (q (q (w 0x21e2440c31b03a6 0x21e62fa85f90b96 0x22441c10d0261 0x221e3c288858366) (w 0x424444c1050011 0x22360da81fe9117 0x424447c0730261 0x1dfe186877e9123)) (q (w 0x1e52449c1b50a49 0xc6a44ac7b5060a 0x20a40a248978456 0x226642f867c9053) (w 0x148a44dc5c70b59 0x1cc4356489d8962 0x1b3639686cc913f 0x18943de48a18d7e)))) (q (q (q (w 0x171c2f848a38c52 0x18ac31787bc914b 0x22a631287de914f 0x1f7a455c62b0fbd) (w 0x1362456c7b50c5a 0x1b0a457c16309de 0x22c620b84bf103a 0x81233fc8010cfd)) (q (w 0xf443e5480182d6 0x1de23f3c7e71167 0x1cba45ac2ed05d6 0x1cbe30f8317100e) (w 0xbac3b8480785f6 0xbec3f848b78f4e 0x137c25f48b98ee6 0x22f625587d89177))) (q (q (w 0x13fa45fc1b30401 0x23062c6858b06b6 0x230e0af82230405 0x1f6a39cc6d50e71) (w 0x97c16f48c59156 0x232613482a8918f 0x232e1ac835d0b1d 0x1f22466c6450e05)) (q (w 0x233e3b787e108fa 0x1ba2468c5b90bd5 0x67416b48d38e62 0x83418c48d585ea) (w 0xd8c1e3847691af 0x236e390870c91b3 0x127c3e448dd8d16 0x1ba641186e891bf)))))) (q (q (q (q (q (w 0x1552398c7310e11 0x23862c7858b072a 0xc52471c6490e25 0x55c3e5485b90b6) (w 0x1cc437e48e58f26 0x1c2c396867c8e63 0x192e325870891cf 0x143a384c71d0bd9)) (q (w 0xb52374c5750dd2 0xa6a474c3151096 0x94c0ce81ef0cfe 0x1c9c31948eb8c3a) (w 0x514000865911db 0x23c60cb819f11df 0x1c2a479c5bb0bd5 0x205c14d48f58e5a))) (q (q (w 0x23de0ce81ee902f 0x19ae0f5866b062d 0x18ce31a86330001 0x70231ac8770dfd) (w 0x1cb433648f983a6 0x1d9a47ec68911f7 0xb5a47fc2b5056e 0xc6a425c3151096)) (q (w 0x55c0f74901846e 0x192632486909207 0x1a02348c1570981 0xb943d249058c8a) (w 0x2426123890784a6 0x242e025804d0a51 0xaec486c13b0ebd 0x243e3ef828f10fa)))) (q (q (q (w 0x239e14d88e70b3d 0x244602380490a51 0x17b2489c2b70631 0x14f4291491589be) (w 0x1ab641186ac922f 0x23a2322c6450d39 0x208e30e861905d6 0x15ca474c21b0fb5)) (q (w 0x19143814919900a 0x1c0e2db86128c8b 0x183a44cc8990535 0x120c43a491b8a7a) (w 0x240a48ec46d10eb 0x21ac14e49038c3a 0x55c475486b862a 0x1c2e47d870a91d7))) (q (q (w 0x802377c7050ddd 0x2414370491f830e 0x1874260829b0dc3 0x248612982d4920b) (w 0x1baa491c19d0a1d 0xffc1f649258e5a 0x1c3439086ec924f 0x24a62cd850b0e1b)) (q (w 0x1622495c64905a5 0x20bc0f5492d89da 0x23ee47d86ea905f 0x1852497c1570535) (w 0x137425d4931880e 0x24d605a875e9267 0x1e2e3c5820d0ea1 0x1e2a49bc1df041e))))) (q (q (q (q (w 0x186448a478b8e7e 0x24e60a7829e922b 0x17c249dc52d0c15 0xaec3de493d89ba) (w 0x14441d084c0927f 0x190432186eb0dbe 0x6740f7866d0cde 0x11da1d0c61d0956)) (q (w 0x14b42ba464187c2 0x1b7e39086de8c87 0x10aa375c2f50ed9 0xc9a390c021004a) (w 0x238c2d0476d8802 0x238e15084ab0d0a 0x11c24a0c355084d 0x41c0984943871a))) (q (q (w 0x251e0a58244928b 0x16242c6818d09fd 0x100c1af83269293 0x19fe33f81e89297) (w 0xaba4a6c355064d 0x126c311494f848e 0x254e21b85ea92a3 0x90612181470481)) (q (w 0x90e3db84ab0f71 0x255625f86e1053d 0x17e24abc5b70be1 0x6dc1024959831a) (w 0x2576377850e92b7 0x257e346880f03d5 0x1a8a33ac86d0ce9 0x1a8e18f800111da)))) (q (q (q (w 0x21b62b185610965 0x23b6124825111dd 0xaba4b0c4a90b59 0x13742f9496384d6) (w 0x259e13582e492cb 0x183a432c8650289 0x12843e349698806 0x25ae2e3860e8f8f)) (q (w 0xcf233fc67f0541 0xc9424b496d86aa 0xdbc2394495892a 0x101c2d54497890e) (w 0x25064a0842a92df 0x21212ec25d0289 0x22724b8c3930732 0x250c23b489d8abe))) (q (q (w 0x25ce13585b49287 0x17aa130c2610551 0x16e440cc61f1032 0x25de366873292eb) (w 0x1a8a4bcc61f08b2 0xdda1b2c36506d6 0x136238846d009a 0x25ee31482fb0629)) (q (w 0x25f614485a70bb5 0xb824bfc3970aa9 0x8dc2c54981821a 0x2616296850a9307) (w 0x25fa4c3c4eb0b1d 0x25fe2c7858903b2 0xdd24c4c28905bd 0x8124c5c32707b6))))))) (q (q (q (q (q (q (w 0x1b54388491f923e 0x16b24c6c6d10b36 0x91c2d7498f84d6 0x20d641a829c9323) (w 0x191e14e86470d89 0x1c1439bc7370c3d 0x2642359c3af0d66 0x6e44b347058b6e)) (q (w 0x59c27784d29323 0x26560c381729327 0x1ce630f87390d89 0x6ea4cbc7330c3d) (w 0x594156499983aa 0x1cac39687329337 0x1cce302872b8c3e 0x1b12354c6a9063d))) (q (q (w 0x6e441e46c58daa 0xb64324873a933b 0xcfc212499f8c3e 0x1a1635086849343) (w 0x268e05a82bb1069 0x26962128023084d 0xa824d3c2f505a9 0x26944d049a98d0a)) (q (w 0xab24d5c42d1343 0x204a4d6c0250046 0x840b948219042 0x26c615382a9135f) (w 0xa9c1548149135d 0x26ce1978412935f 0x188a412c8250c3d 0x137c25d49b58ab2)))) (q (q (q (w 0x26e604e82a8936f 0x26ee26d8023055d 0x16b24dec4f30bf1 0x188a4dfc5cb04c6) (w 0x1a9418f49c18abe 0x134c012833c8d4b 0x265a4e2c4d11387 0xb5c344c6890e5a)) (q (w 0x272627585f0938f 0x17e44e5c18909f9 0x273e09d844a939b 0x17d44e8c5b70c11) (w 0x172c13185ae93a7 0xc7e353831e93ab 0x16ac2da82890bbd 0x13040be84e88d4f))) (q (q (w 0x129431149d78976 0x26824edc55913b3 0x11142fa49dd8876 0x1b4636a86d093bf) (w 0x25224f0c11108ed 0x120c30749e38ab2 0x148402783748907 0x1a2416a49e58a46)) (q (w 0x187c4bb845a8d13 0xea24f3c0f112ef 0x13ac2c449e9865e 0x27b603b813093d7) (w 0xa9a4f7c2b50631 0x19024f8c2a90042 0xc3c3c546418946 0x27ce31787da8f17))))) (q (q (q (q (w 0x256a409c62b1025 0x31c4cd495b80e6 0x210618188409337 0x201a41fc305107d) (w 0x18ec00048078c52 0x18f631e80008c77 0x24a000c6370001 0x194404946378ca6)) (q (w 0x194632c81448127 0x512329c65b0289 0x197c0a246598cba 0xd463558350828b) (w 0x18c230fc73b0c3d 0x1cb432b46318e7a 0x24e39680928caf 0x18da32ac6d50ca9))) (q (q (w 0x1b541a846378daa 0x193e350864e86a3 0x198a32dc7270dad 0x1c9c332465d8e4e) (w 0x194e38d86528cbf 0x2331c71b0d49 0x1bec32c40018df6 0x18ee369863a8cb3)) (q (w 0x18f218fc6d3063d 0xffc4be463d8d2a 0x1a562b0895a8ccb 0x2352350c6291081) (w 0x10bc18f46a58616 0xda44f446ab8866 0x1b5636686ae8da7 0x16b236bc0f1134d)))) (q (q (q (w 0x1bee2d583eb0146 0xc5238dc36908bd 0xda44bc472785d6 0x1cee1cb858c8e5b) (w 0x1cf627084e310c9 0xaa415380d11329 0x235602581be9083 0x1a5a4adc0a105c1)) (q (w 0x20942ba4979902a 0x265643983ae92fb 0x25ba4d3c5491291 0xffc2da496f87fa) (w 0x156c31149e98b5a 0x163c0ec855493eb 0x3ec17049f78b12 0x27ee17c863e93f3))) (q (q (w 0x3c4305886308b9 0x22431c2f508fa 0x15c24fec0d10196 0x2741f549ff904a) (w 0x280e25485b49403 0x181a502c16f0559 0xc62503c5750c6a 0x202c2f64a0992f2)) (q (w 0xf1c2d7480b8632 0x2836162825a9417 0x280a507c3b70ae9 0x2192501c247078e) (w 0x91c4b04a118332 0x284e06582a892c3 0x13ac4bf4a1584da 0x285e492850a92ff)))))) (q (q (q (q (q (w 0xd924bec52d12f9 0x228420a4a1987ae 0x285c3574a1b88b6 0x116436886e2942f) (w 0x28761b4832f0976 0x116a50fc97912f5 0x288630486d70b32 0xd92511c01d0011)) (q (w 0x18f43734a258656 0x289e47a859a8c7b 0x104c28586ef0d85 0xf441b4832f0956) (w 0x28ae08684729453 0x14ce29a853310c9 0x183a42ac32f10a9 0x13ac4e248658ba2))) (q (q (w 0x28be2a0858a945b 0x2882518c5b70be9 0x26e2510c47d01e2 0x91c1704a338146) (w 0x116251bc0eb146b 0x7c215498d931a 0x28ee1c685209473 0x156c51ec4a70c45)) (q (w 0x29062ac8a3c947f 0x290e25380c5084d 0x2916246848f064d 0xab2523c63f0df1) (w 0x10044b44a4982ce 0x1816296860492d3 0x10a4212809d07dd 0x14de37b85369497)))) (q (q (q (w 0xcd42ad84ed09a1 0x293e0628428949b 0x29461ab83530b11 0x294e2c6835b0b15) (w 0x1482406c55f1019 0x295e2af8a558962 0x170a52cc97910a1 0x16aa52dc5ed050a)) (q (w 0x179a52ec5cd07ba 0x173c2d64a5b94b6 0xe0c1bf83a894bf 0x298e1c7837694c3) (w 0x299629f836f0a41 0x2132533c4a30c45 0xca4214484d8ab2 0xe1c1bf850a94d3))) (q (q (w 0x29ae31f86e686ff 0x1812536c3350849 0x16dc2d646058b72 0x136c1ab84d294df) (w 0x26be4d785de94e3 0x12c452a838d13c9 0x29ce19c842894ab 0x2132528ca510849)) (q (w 0xa7253ac35906ba 0x29d45284a77848e 0xb8a528c5590a7a 0x29e60dc81018202) (w 0x1a8253dc09f0551 0x296253ec219058a 0x28c4ad4a5985da 0x29fe197841692b7))))) (q (q (q (q (w 0x2a0617081d311a9 0x27da541c1af05c5 0x27de190855b09da 0x11ca542c3c70b3d) (w 0x1c0508a8786ee 0xa9a544c04d07da 0x12a45374a8b84d6 0x2a36381881894df)) (q (w 0xc9a547c63f0e31 0x2702242c489090a 0x16dc2f94a91894a 0x194c33381a49527) (w 0x199e0128170834b 0x134254ac5490c1d 0x2812333c4d30cce 0x156c4bf4a9781a2))) (q (q (w 0xcd421f842892ff 0x2a6e21685f49533 0xc9a54ec4f5064d 0x271254fc43f0876) (w 0xc9a550c4d106aa 0x1ff2551c447088a 0x17e23fec4010726 0x13ac2fc4aa589ea)) (q (w 0x2aa61768314954f 0x17ca555c2ed10a1 0x151430a4aad8ba6 0x2ac62e98612955f) (w 0x2ace171809f04e9 0x157c25a4ab585be 0x1cd446d859a956f 0x33c13482ae9573)))) (q (q (q (w 0x2af625389c09577 0x53255fc4f70bf1 0xf3450c4ac18ba6 0x2b0e26382ac9433) (w 0x1942562c2690011 0x8c4b64ac785d2 0x26ce1e889b29593 0x172c2fa47398e72)) (q (w 0x216e42d86089597 0x2b3613581af05bd 0x1642567c87512d5 0xd644fb4ad18466) (w 0x2b4e2b2862293ef 0x2b561cb838f08d9 0x281256bc48712d5 0x2b5454f4a05818e))) (q (q (w 0xb8256cc3e10946 0x99c2d74adb84d6 0x2b6456b4add8b96 0xbdc18a4ad7953e) (w 0x2b7e2a5861095b3 0x21d4193854912d5 0x12a429343df87be 0x2b8e13589b095c3)) (q (w 0x13f2510c2f51441 0x14fc1934ae5831a 0x17562ea85f495cf 0x5ca574c5d10be9) (w 0xc9a575c4f709d6 0x15143084aed8ba2 0x21d4432832695df 0x2bc62dc860890cb)))))))) (q (q (q (q (q (q (q (w 0x18fa579c3230925 0x12f257ac2150432 0x96a271c4e302a6 0x1c5c2e0425b84fa) (w 0xe343b6427d863e 0x2be626e84d895ef 0x109a547ca8f0b81 0x16aa57dc3e5019e)) (q (w 0x2bfe1ee8afd8b92 0x2c061f3810f08ed 0xc9a581c3e5084d 0x29d629e8a7512d2) (w 0x260a582c0c30551 0x9bc1724b0789de 0x96633c82589613 0xfba33cc31f0e2d))) (q (q (w 0x1b143884b0b87f6 0x2c3e2a48614961b 0x1052588c3250aa5 0x10f45274b1387a2) (w 0x2c561e88412949f 0xb5a58bc83d05c1 0x91c1534b1990ba 0x2c762e985f49637)) (q (w 0x2c7e30787fd0be1 0x1bc2590c5cf0c21 0x289c35f4b238d6a 0x2c960ec8610944f) (w 0x1772593c2070635 0x2cae2f98b298806 0x9da596c13d047d 0x2cbe15382ad0196)))) (q (q (q (w 0x2cb2503c61b140d 0x14ca596c1490296 0x116a598c5bf0b7a 0x21f42f44b3381e2) (w 0x1f1c32087ce966b 0x27400447c7893e 0x34c09847cf8042 0x194432f81a6966f)) (q (w 0x197e0d982e2834f 0x1da59cc2c70f39 0x6d41724b3b83be 0x2cfe2588528967b) (w 0xb925a0c36908b9 0x19143214b438372 0x2b6615f8ad88c8b 0xbdc18a82850c11))) (q (q (w 0x8241058650968b 0xb9c15e8314968f 0x82410581449693 0x2d3608684769697) (w 0x16aa081c10305c5 0x80a5a7c40307f6 0x12a42684b5180de 0x2d56116820096a7)) (q (w 0x2d3a5abc1b505c5 0x8841004b598962 0x2d761fd83ea96b7 0x23e610188f90409) (w 0x134a5afc22d0405 0xfec5004b6182c6 0x2d8e1b485109403 0x265619789951365))))) (q (q (q (q (w 0xdd25b2c26705bd 0x2d9e2948523071e 0x11362268323089d 0xb82227c67914b5) (w 0x137c405467984de 0x206c25f480b841e 0xd74193481b8bda 0x99c2e585ac94b7)) (q (w 0x2dae0b181fe96d3 0x2db6171809f05bd 0x15c25b7c3971291 0x1ad41d983a90702) (w 0x2dc63ff86fd0dc6 0xad443e84430ebd 0x2dd6129859c96e7 0x15d25bbc28904e9))) (q (q (w 0x10042384b798a56 0x1b8637084c096f7 0x8844604b7d853e 0x21c40f548c1828e) (w 0x19d633a81ec96ff 0x20be321819d105d 0xf025c0c9850fc1 0x2dec1934b838716)) (q (w 0x3344a24b7b9286 0x1dbc17a87e0928b 0x121646f848510ea 0x2e1646f849b08e6) (w 0x187430c82b510d5 0xb925c3c2eb10d7 0x2c2c2144b898546 0x2e3604d80089717)))) (q (q (q (w 0x16d42d5828904e1 0x2e461aa833e971f 0xf8c5c9c42b084e 0x1d40948009172b) (w 0x237c2b1849b00e6 0x20144aa4b9790ce 0x18740a785f9121e 0x1c0440485e89733)) (q (w 0x201430885770b6e 0x17e42a987df121e 0x12643a583b7043a 0x158c30c8137027a) (w 0x25442ae87db0ac2 0x241c3ee4b9b840e 0x241e14e82470b6a 0xad418c86970cf6))) (q (q (w 0x7f41038b9b0f6a 0x11dc238804f1732 0x1084190832306ae 0x1864194833f0846) (w 0x158c3eb886d0c3a 0x1d7c056855d0fb6 0x4c406a8795018a 0x237c4a280090216)) (q (w 0x25444338b970936 0x15dc10381fc9733 0x4f43a583b7029e 0xad42fc87b509ba) (w 0x1bfc150829d121e 0x24242d088f50cfa 0x15743ed861d0c32 0x1e54062875f015a)))))) (q (q (q (q (q (w 0x2e5c24d813101aa 0x15843ec84ab10ce 0x24264a885630fae 0xa7415a831b0f69) (w 0x94c2d087130d0a 0x24240fa81b30f4a 0x10943ee83c70956 0x158c3eb861d0ff2)) (q (w 0x1d7c05685610fb2 0x4c406a8795018a 0x237c4a280090216 0x25444338b970936) (w 0x1a1448349099732 0x1f7c48789150e4a 0x11dc4a1804f153e 0x1e54484842d083e))) (q (q (w 0x42c09880ad01aa 0x1f5c436861d0012 0x25142ae87db0ac6 0x254443388df172e) (w 0xf842da47258936 0x94c484c7dd120f 0xa242da4b99848e 0x1f825cdc3e10b56)) (q (w 0x1c3c2e988cd0c86 0x16dc201859d08a2 0x10140534b9d8c32 0x109c19b8b9d051a) (w 0x219c069849b0856 0x2e7e0e388ee973b 0x192416c82d50342 0x2e741e385a10e26)))) (q (q (q (w 0x2e6c3ee82790956 0x874111814d04f6 0x53c0a981fd040e 0x187414e829b015e) (w 0x15843ec85630fae 0x1d7c147800b128a 0x4f43a583b70276 0x21b45cc88230f6a)) (q (w 0x1e9407580fd0ede 0x1c940698131021a 0x237c5cb849b10ce 0x9e64a8855d0fb6) (w 0x10ac309833710e9 0x16842ce83c70b6e 0x9c42da48238956 0x26125cdc3e11736))) (q (q (w 0x23343778575073e 0xbd429682d50d1a 0x18521cfc61d0c32 0x247443a837715aa) (w 0xcdc103839f0fc2 0x1f6c390842b03fa 0x1dbc07580030aba 0x12ac3d28b9901fa)) (q (w 0x4341478b9b0fba 0x251439280d30262 0x237c433849b172e 0x1f5c2b087d910da) (w 0x2b021cfc9510ac6 0xc6c309821d0446 0xbac17a87b50fc2 0x192413c82d5121e))))) (q (q (q (q (w 0x11942d087130d0a 0x1f74255839f078e 0x18741478b991736 0x1f642b187d710da) (w 0x1e9407589450ac2 0x4c407e876f021a 0x126c433872501a6 0x9e64a888df172e)) (q (w 0x1e541cfc1690559 0x219c39280d304f2 0x2b5606982ac84f3 0x1434411852d0fc1) (w 0x1a3434586ef11b6 0x2e643ee82d90956 0x7e456a87951736 0x4343d282790326))) (q (q (w 0x1c94069813101d6 0x1f6c3ec8b97128a 0x158446f88670fae 0x254443685630aba) (w 0x237a13cc61d0936 0x1914555472590d2 0x243c46846458436 0xab2411c6190fbe)) (q (w 0x8ac0a148d182d6 0x12ac37082a095ab 0x136c0c481708dc3 0x6743ec4b9789a2) (w 0x2e861758850973b 0x1e925b9cb730f29 0x12a42884ba3973a 0x2d2c0cd863a974b)))) (q (q (q (w 0x192418982d7174f 0x1b9412882490d3e 0x187430c84c1120a 0x226416a490582ae) (w 0x55c48284a91732 0xca419c8b730fae 0x187424d842b084e 0x219c18782790f0a)) (q (w 0x1e5244cc00b0f2a 0x24161238253055e 0x1f6c29383b716f1 0x18642af8559096a) (w 0x2e6647e82d296f3 0x55c0f64ba983d6 0x157c3ed87d70ff6 0x9e43c2861d0ab2))) (q (q (w 0x14a44cc85209757 0xc9c1ae84d89333 0x14942948397096a 0x13f42f94bad88e6) (w 0x2ec619a8326975f 0x5245d9c2770551 0x1ed25dac2ad02e6 0x1e143fd820f027a)) (q (w 0xe5c2494bb784f2 0x167a5dcc6130c22 0x14ac2924bbb84a6 0x23d42cf4bbd86c6) (w 0x2f0643881e8977f 0x18425e1c2530535 0x83c4f74bc58512 0x2f1e118831a93df))))))) (q (q (q (q (q (q (w 0x2f261ae83570851 0x94c3ee83e11131 0xc5c34b868705aa 0x3ac30e861905d6) (w 0x1dbc08687a50e4a 0x226614788df01fa 0x13641ae818f0069 0x2eac19c8a73004e)) (q (w 0x53c0ab87d90fae 0x126c0f581ed033a 0x1e143a580630c3a 0xce43eb403584f2) (w 0x1e140a78157004e 0x11ac2154bab84f2 0x2f2e2af83390a4a 0x2de623583e116f1))) (q (q (w 0x2a7c260836f15c1 0x2de421584270652 0x2f2c3eb88050c46 0x126c0c9819d0fb2) (w 0x1e9439282790f0a 0x14ac2bb88df021a 0x4f43a583b70aea 0xb62570cbb70c32)) (q (w 0x6145d58ae111da 0x15d40e880530052 0x1bf403d807d0aee 0x204442f86df0c9a) (w 0xd4336866f0ce6 0x4f43a58063076e 0x2edc44c87b50276 0x9e43c2861d0c32)))) (q (q (q (w 0x1e94392800b01d6 0x4c407e876f021a 0x1f72005c8df0936 0x55c1d080299736) (w 0x156c3ec87d70966 0x9e43c288df0ab2 0x18c311828f0f4a 0x43413c87850936)) (q (w 0xad4425403591be 0x4e43da875f05d6 0x186401a874b027a 0x4343d280eb0c3a) (w 0xd646f80fd0ede 0x6740c2c9b50fb1 0x2c3ed80351097 0x4343d282790f0a))) (q (q (w 0x2e46f849b0262 0x9e43c2849b1095 0xd646f810d0f4a 0x130428889250db9) (w 0xe8425583a7074a 0x53c39083e10fba 0x9e43c288df0936 0x15643ec82ad0743)) (q (w 0xd44fa86230fae 0x237c392810d0f4a 0x233448c40358936 0xb544e5868d0be6) (w 0x14ac2ab82f50642 0x6ec30985270fc2 0x91c13b814b0512 0x1e9413c861d0c32))))) (q (q (q (q (w 0xe9625a87db176e 0xaa21d3c06303d9 0x126c39083e1074a 0xe9646f82ad02de) (w 0xe943ec819d0741 0x1c843eb846b08ca 0x1e5401a82ad02de 0x1e143d2876f0016)) (q (w 0x43439280eb04f2 0x126c098810b01fa 0x205c48a400b91be 0xd630e87df121e) (w 0x237c24d89450015 0x10b419a87f88017 0x16dc20385eb064e 0x243c14e82470b5e))) (q (q (w 0x2b430e86190fbe 0x250c23880d50f2a 0x2c091849b11be 0xc9c20385f68743) (w 0x2a7c3fc84c5066a 0x1bb434288090742 0x12a425985110de6 0x250c23880d51736)) (q (w 0x1e140ce82cb06c6 0x11dc1b987d904f2 0x34c00481230936 0xe8646f800b019a) (w 0xc9c1d2c4070be9 0x126c54f8425066a 0x1f5c0ab86e088d7 0x2a7c212832908d6)))) (q (q (q (w 0x9e43c2861d0936 0x1e543ee8253015a 0x1f82235c00b01aa 0x17ac41185b70c22) (w 0x121419a8425085a 0xb4c29584ab0fae 0x217c38e850f0a22 0x1a0433e867b0dde)) (q (w 0x11ac3ef890f053a 0x6741d087dd04a6 0x9e43c2861d0c32 0x11c406a8795015a) (w 0xdcc3ec83631286 0x24091849b08ee 0x237c00580cd01a6 0x11ae17187a48743))) (q (q (w 0x126c23b804f0742 0x34c004812311be 0x2efa1d0c00b019a 0xa743f0867d0b72) (w 0x154c3ef890f0c22 0x187426b8a4d09e2 0xf1c06a8795015a 0x12dc3ee800b0846)) (q (w 0xe841ed832707c2 0x55c471448591be 0x17d428045eb8c3a 0x135c242855b0642) (w 0x12dc2f587d7172e 0x5c417181b90fb2 0x9d40a4814b0512 0x2b413c8785048e)))))) (q (q (q (q (q (w 0x2406a87950246 0x107c1e380cd01a6 0xf843ee800b0846 0x48c17088df0742) (w 0x13c42fc41718016 0x180c30a87e08847 0x143c169859f0a56 0x19f4377885f11ea)) (q (w 0x108c487829d0d02 0x1f640ce85eb0fae 0xd8c1b88373064e 0x1e1430e849b08e6) (w 0x2409180ad04f2 0x107c1e380cd01a6 0x5c43d2825307b6 0x237c1d083e10fba))) (q (q (w 0xdc600580d50f2a 0x76e0ea81db00a1 0x154c2f58a4d0fad 0x12a413c87850fb2) (w 0x1f8443a84870b42 0x19f447a859f0b72 0x1874056890f053a 0x5c43d28253078e)) (q (w 0x1f743ef80d50f2a 0xdc423181db07c2 0x34c00488df0742 0x108e0058123019a) (w 0x4f43da8b870edd 0x108c28a805100b6 0x126c311861103b6 0x33406980090ebe)))) (q (q (q (w 0x16dc23180c50246 0x16e43f0848b090e 0xa7433e88f50b3e 0xf1c30e80ad121e) (w 0x1e540b887a504a6 0x1f743ef800b01aa 0xdc446f83a107c2 0x76e176886a80b7)) (q (w 0x236c211ca310b3d 0x64c5c282d2890b 0x1264190839900a2 0x1f840ed87b5026e) (w 0x13c43eb40518c3a 0x187415081570bf2 0x108a0edc2790f0a 0x21d40ed867d11ea))) (q (q (w 0x16c242868b00a2 0x1e94129837108c6 0xf841ed87dd02e2 0x237c1d083c7083e) (w 0x3543ca8123015a 0x1d7c06680d30012 0x1dba005c00b018a 0xbd43da8051826e)) (q (w 0x53c156405b85da 0x203c0edc1ef02e3 0x17430e82d30d1a 0x1e140ce800b0252) (w 0xaa21b8c05b04f2 0x2c0948371048e 0x240c1298b9886e3 0x67402d83710f2a))))) (q (q (q (q (w 0x1e14005805d0c3a 0x16821b8c7d704f2 0x249447a851111b2 0x12ac24d89030cda) (w 0xe860c982e28733 0x49402e87950732 0x1f7413c87850016 0x7c5c8442391be)) (q (w 0xab2242c42b084e 0x49417145eb803a 0x2c3f083710f4a 0x64c0ed45f78fba) (w 0x168438988710bee 0x1e1402e861d0846 0x4a424283c704f2 0x1f5c255849b0016))) (q (q (w 0x1f843ee83710f4a 0x1f741b887a5146a 0x76e3f0800b024a 0xdc6005812505c1) (w 0x208c21f89b5175d 0x524144866f1012 0x1743ca82751206 0xf8c3eb82790f0a)) (q (w 0x76c3ec87e10fba 0x2c094848507c2 0xab421688df0936 0x7400f842906e2) (w 0xf8c0c980470012 0x126c0058129090a 0x2c09282e311be 0x11cc1cb852686e3)))) (q (q (q (w 0x2f242fc442386de 0x108c2fbc327153e 0xf8425a81db0fb2 0x237c24283db024a) (w 0x76e24d800b0252 0x55c129890f11cd 0x108e13c87850c3a 0x108a2f5c5eb1769)) (q (w 0x7ba211c7df0b72 0x108c0ed81931732 0x17ac3ca815704a6 0x1f841b887a500b6) (w 0x9e43c2805d0c3a 0x1f741f183c70fae 0x2c094848507c2 0x29a20edc8df0936))) (q (q (w 0x137c01a84bf085a 0x210c5e4884d0fb6 0x1a0424b881d064e 0x243c475829b0fb2) (w 0x49402e861d0fbe 0x1f5c0ab81db07b6 0x17ac3ca82530f0a 0xf843ee827907c6)) (q (w 0x126c0058129090a 0xe6201ac7a511be 0x17dc24b87d9033a 0x17ac3ca8253006a) (w 0x1e14092805d0f4a 0xf8c1ed87d704f2 0x4a424283e10fba 0x237c0ed849b0016))))))))) (q (q (q (q (q (q (q (q (w 0xdc6106874a806b 0x237c1ccc487161d 0x2402382e28847 0x49454f8429003e) (w 0x2c094848507c6 0x17de01a88df0936 0x17dc24b84230ac9 0x2c09282790c46)) (q (w 0x108e46f81db0936 0x125c2438b0f15a5 0x126c0058279024a 0x2b4a2fbc8df03b6) (w 0x1842301c49b04f2 0xb8c17085150cca 0x49430189510cf7 0x1214211803503b6))) (q (q (w 0x180e24d800b0252 0x11c0df86651091 0x180c42682e305c2 0x17dc19388431792) (w 0xf6c0ed80350846 0x4a40928279090a 0xd646f849b0016 0x76e00e801f09b5)) (q (w 0x108e01a855b12a1 0x10ac213833516f5 0x9ec12b88ee8bef 0x18442db85db0b3e) (w 0x14bc01582e30f4a 0x15d403e84e50a56 0x23d432686fd0aee 0x7b433686731022)))) (q (q (q (w 0x10fc0a7875f0fbe 0xcd421484d7149e 0x186443a84871792 0x11c01b805d0c3a) (w 0x1f7413c87850422 0x1f6c034874b076e 0xf6c1e384730846 0x157c25b87d908ee)) (q (w 0x124320803512a2 0x2c09488df024a 0x67423542578936 0x190c383887103d6) (w 0x157c3ec82570fc2 0x17430e861912a2 0x8440238035024a 0x1d2c1db82790f0a))) (q (q (w 0x2c21187db00d2 0x11ae107866a84af 0x262a272c61d1751 0x13645d68bc906de) (w 0x64c0ce87d90abe 0x17402d890509ca 0x741f087dd07b6 0x1d2c1088a73003e)) (q (w 0x17dc1f1800900da 0x126c0928129006a 0x1f6c005825711be 0x16e13c87850846) (w 0x1c1c43883a103d5 0x14b426b84dd0ae6 0x25442af87d9096e 0x18643f0805b0f4a))))) (q (q (q (q (w 0x741f0805d0c3a 0x1b43a58211003e 0xd42fb83e30012 0x237c24d81250252) (w 0x108c3ed800b04ae 0x183a02dc2790f0a 0xe3c30a42798bde 0x2f24193887508e6)) (q (w 0x7c00e84b709ae 0x13645e483268847 0x16c211855f092e 0xf8c004801d003e) (w 0x95c2fb83e107b6 0x4a409288df006a 0x13ea005c49b0016 0xbb418b40359792))) (q (q (w 0x274098405b841a 0x122c2394107820e 0xff4239412981fa 0x36212bc9e107da) (w 0x4c206cc003000e 0x2c433442393fa 0xb4c0a78b1a8017 0x125e438864903d2)) (q (w 0xab415380d11719 0x13ee1fe83ec89cb 0x1f722fbc1570fad 0x13ac26946038b5e) (w 0x1a2e0c3831a8c33 0xaa415380d102e6 0x92417882d28d1b 0x153c30a42498612)))) (q (q (q (w 0x1b864658ae68dbb 0x1f32392c14f129d 0x15447748178956 0x12ac2ce482380a6) (w 0x219e27a85889097 0x1842435ca5b0be5 0x2d3c2e3886b0a86 0x14a244cc5c70bea)) (q (w 0x1bea1c7c523071e 0x147c1b786230836 0x1bea1b7cb4f0b56 0x188c28fc41b094a) (w 0x11aa46cc5ab169e 0x1dbc3da862705f6 0xcbc1d6446b8fc2 0x238e19d802691bf))) (q (q (w 0x7ba473c3b70aed 0x11cc50048eb8ce2 0x174098897101a6 0x19c40f481ef0f16) (w 0x1fd43e381570c52 0x1f1e3cd87bb0fca 0xd7406980c10895 0x11cc244846a9207)) (q (w 0x1d7c4f989ee88d7 0x1bec22187950f6a 0x7ac408869708d6 0x63c19387c70e7e) (w 0x1741ae84fd031a 0x2d3c481813100da 0x1e42235c7850b56 0x11ac3bdc77b0efe)))))) (q (q (q (q (q (w 0xc6c1b788d90c42 0x64c0da82db133a 0x6345a783271132 0xd7427e814904e2) (w 0xdbe2d685ab0146 0x1e52235c15710dd 0xedc3a545f78bee 0x1f1e18687948eff)) (q (w 0x13f40a482e304e1 0x16ac1ae85ad0146 0x236608480089023 0x107c20e8125004e) (w 0x5241388b4f0df6 0x4342d685ab0146 0x16ac051814904e2 0xbec3b749038b5a))) (q (q (w 0x63c4e58902920b 0xd741b784fd1022 0x2046497878486df 0x27021b7c36f0be5) (w 0xdbc5a785ab0a3e 0x1bec532886a86df 0xdbc4da85590836 0x148a1b7c5ab169e)) (q (w 0x15c220dc5590a82 0x434171451f8c4e 0xdbe1b785f48ae3 0xbb4435c92b0c3d) (w 0x68c31d86689207 0x19a608682e48347 0x8040fe856302e9 0x7fc0228a22922b)))) (q (q (q (w 0x42417140458402 0xb8c5b680449233 0xeaa495c1a9008b 0xedc1b486430d5a) (w 0x184420385da925f 0x25460d4814c929f 0x5a44b8c0c7055d 0x187430d892e9317)) (q (w 0x23062ae88c0925f 0x7fa4f0c0750011 0x4ec3da49f38aba 0x28c65b680089447) (w 0x2ee05d81050261 0x2782122c1390489 0x28c23b49e180e6 0x20de41b87a0946b))) (q (q (w 0x1ec2526ca710679 0x134a527c7b7065e 0x2842d74a5b8962 0x15144a78aae94cb) (w 0x29a61fe83ea929f 0x29ce23b894306ed 0x154a498c9310bb5 0x18440df83970aba)) (q (w 0x6fa569c8490c26 0x18540ea85530aba 0x2b4e5698325080e 0x23e610281ab11f1) (w 0x148a460c54b1181 0x15840d58ae18a8a 0x2c6e0d482e295cf 0x17625bcc5610c45))))) (q (q (q (q (w 0x222c3d245d99262 0x2dee43685ac9263 0x20da5c2c3250781 0x2f2427f477d8efa) (w 0x2e1e2b18622906f 0x12fa5c8c0710e95 0xc2c3c24b97903a 0x2e6e2ad88ca9733)) (q (w 0x20e43d083090f21 0xc2618487949073 0x188a5d4c5631725 0x7dc3114bab83f6) (w 0x2ebe1b483a8975b 0x2e2a1f2c3e51725 0x1d2a5dbc721004a 0x1d40984bcb827a))) (q (q (w 0x129c5e7c0d3179b 0x241f18a7297a3 0x6cc253810d17a2 0x15845b343e3836a) (w 0xb9605182e497a7 0x1e145eac3070f69 0x1a4036800897af 0x2f6e2af84d897b3)) (q (w 0x27b23e3c7c70f09 0x156c2594bdd971a 0x187450d4bdf8ab2 0x2f862e386109437) (w 0x154a5f1c4ab0f2d 0x18440da8be5872e 0x6d45e94be78c26 0x20ae2b0882a97a7)))) (q (q (q (w 0x282a294c1b50a51 0xedc3744a0b8b6e 0x1eca374c61b06d2 0x1e7a5f4c793060a) (w 0x19e25f5c7bf060a 0x2f943094a6594ca 0x11945344be58c22 0x58403781fc94d3)) (q (w 0x841014bed844a 0x2e343108bef8036 0x124a5f8c2ad054e 0x101c522839310ea) (w 0x106e0d5841a97e7 0x17d45fac35d1395 0xc8c4e64bf78be6 0x27365fb85dd0806))) (q (q (w 0xf125c2c3231709 0xfba1e1c3c30642 0x11c0e043c58b8e 0x137c2b941c18406) (w 0x2fee29e861497f3 0x1852496c55b1259 0x162a5f9c61117e6 0x13fa5fec4eb0ab6)) (q (w 0x13fe2c685910ab6 0x25e25ffc5d30c21 0x14f43084c018016 0x265c3668b409807) (w 0x301e1df8326980b 0xfbc5258005067d 0x189c29689fe9497 0x302654f8b5c93ff))))))) (q (q (q (q (q (q (w 0x2032605c19d0a19 0x134a606c35d06aa 0x215c0f64c0f89e6 0x22a645487e09823) (w 0x1cda430c8610f69 0x188a40fc4ab103e 0x10dc3af4c138aba 0x28c13b4c158fbe)) (q (w 0x306614485a7182f 0x239a60dc32f097d 0xc0c3da4c1d919a 0x308660a87c0983f) (w 0xc6a611c1270c45 0x48c1568c2583ee 0x30a614482a6984f 0x307c1848c271845))) (q (q (w 0x20062b18800984f 0x30ae21283571341 0x22612cc250c45 0x109c15480730146) (w 0x354253867717a2 0x30b643f831a97a3 0x87418d4c2f8512 0x30bc61282a69863)) (q (w 0x309c5e88c210bea 0x30962168309183e 0xaa41448c310299 0x1884096812b1186) (w 0x2f4461085f5184a 0x309c60f8309085a 0x2f4602381fe9187 0x1e12612c33f0851)))) (q (q (q (w 0x288a461c30b1186 0x211a461c8c30606 0x2f441014847836e 0x17cc20186e09447) (w 0x1682370c5f911c2 0x2c361e88b13161a 0x2f460c681890405 0x2382613c88b0ced)) (q (w 0xd5c2fc4c3389ee 0x32c4644c35884a 0x30de03988be9193 0x996082826505c1) (w 0xb8a61cc1090cbd 0x308261dc31b03e2 0x30ea61ec42d0bf2 0x30ee61c8009020a))) (q (q (w 0x30ec00488c91129 0x6cc5c64c3b9872 0x233a61fc2e105c6 0x532620c47908e2) (w 0x311611b8c438462 0x112a623c5d7064d 0x312e1908c49864a 0x1fe2500c41f1401)) (q (w 0x158444947f98946 0x27ae2ad89ea9127 0x4a233bc4a70ced 0x156c5834129894a) (w 0x120e2e68482960f 0x22ba555c6291555 0x189c32148af8ab6 0x251625389448c87))))) (q (q (q (q (w 0x2bc2083c4a5020d 0x189c49d4af18c4a 0x2c4e24e8b129277 0x1b4a5b5c56316d5) (w 0x127c4d946d3893e 0x2b663128ad89367 0x2dca5a4c3031691 0x18845d44b73861e)) (q (w 0x253e0a5894e9753 0x30d2423c561108d 0x127c39c4c35887e 0x16e183805a8e73) (w 0x27ba322c62f0c89 0x51c61949ef860a 0x208631588209867 0x216a4bac62512e9))) (q (q (w 0x18a45a2485b8c52 0x19ae183866a968b 0x240a52cc30314b1 0xc1c40543038606) (w 0x240e2508a1c9017 0x2c52185c30b092d 0x9bc5324497893a 0x18163158604943b)) (q (w 0x27ba02dc62900b5 0x129c61349ef8c5e 0x1cb624f872c94cb 0x265252ac55f14a9) (w 0x18a452c49958942 0xc0e314830294b3 0x202a514c4a11451 0x189c417480b8c5e)))) (q (q (q (w 0x154e0ea8552905f 0x177e4f485df0b59 0x270a51cc01b1471 0xf024e1c80d0962) (w 0x158c51e4b15872a 0x313625584bc984f 0xdd2627c0cb04c1 0x31241e0438b8716)) (q (w 0x314609586229893 0x9da629c31b183d 0x140b94c55813e 0x6c1564c5784ee) (w 0x316e0b58bf698b3 0x16d262ec12b0559 0xa2462a4c5f8142 0x112a62ac1310552))) (q (q (w 0x52406a8b2f169e 0x21b462d84fd055a 0x31862f9835d0ac6 0x22c2631cc5b0559) (w 0x29c428048b18c3a 0x313c0a6450189a6 0x206e30d881a98cb 0x319e60f813d0efd)) (q (w 0x104c2f383f30c71 0x1b1438e863306a2 0x2dc405880b301ba 0x22c440d86e30ffe) (w 0x2419780371176 0x186c40287d70ebe 0x13c0dd40dd8c3a 0x1f20ddc5230a42)))))) (q (q (q (q (q (w 0x139a015c02b00c2 0x12dc268435194d6 0x18e627585f289cf 0x1b8e37e87ff136d) (w 0x2eca391cc1d0e45 0x61c0b9800501a2 0x5a4004481b965e 0xa2415448b189ca)) (q (w 0x316c1534b718be6 0x155a5d9c2630b96 0x136a60ec523071e 0x32c53d4a4d949a) (w 0x30bc63085f494f7 0xb2c4ec81f7054e 0xc2409880c30ace 0x12945cc80730216))) (q (q (w 0x30be3ef8c53183e 0xab2630cc651161 0x30bc6304c658246 0x307c111821d0612) (w 0x1f02617cc531732 0x1f74630c7c91626 0x31ae26e8aac98d3 0x233450d8577119e)) (q (w 0x1f0436180f107a2 0x1f7463487c90ede 0x319c10388c30c36 0x2ecc06a80ad185e) (w 0x53409b83090ace 0x314c5cc8223043a 0x53250dc7df183e 0x1f7c62d8bb38512)))) (q (q (q (w 0x88c50d82ad0552 0x314c1848c1f043a 0x1f0250dc5671732 0x319c46184a701ba) (w 0x4ec3118a1b0bc2 0x2344156814f03ee 0x1c0018c530612 0x21fc5cc40dd9732)) (q (w 0x313c4584c2f98a6 0x2e6418480dd185e 0x30be62880dd983e 0x18743eb8a7f0f81) (w 0x1bf435e8c2f0ac6 0x81c461861b0aee 0x2b46338b9918a6 0xc2618480dd01aa))) (q (q (w 0x137c5cc85630fad 0x3746288a1b0612 0x307c11587da81bb 0x37606e8c531732) (w 0xb82019c3610065 0x235417043098132 0x18760a588c706c3 0x185235ec5170b15)) (q (w 0x59c25948c38a96 0x176456f48d58bbe 0xee42994a1b8a96 0x2b8c0c38a8a8773) (w 0x29fe12f814c8a67 0xc6a325c64b0b3d 0x1a4a5ccc8c703e2 0x16544c246938cb2))))) (q (q (q (q (w 0x307e111831a8b2b 0xb82617c4df0bd1 0x11251ac10f146a 0x16aa628c1b50ac2) (w 0x18d43214c5387c2 0x1bc10246359276 0x149455b852680df 0xb7a633c363156f)) (q (w 0x841544c6d84d6 0xaa2637c26b1516 0x86010816514fe 0x1db22ecc5d90c21) (w 0x31c6213842b06aa 0x2f942ec8b110bb5 0x174420085f48bb7 0x316600e8c5898e7))) (q (q (w 0xd6e1ad83590bf1 0x31d6135825f0bb9 0x17624acc95903fd 0x148a63bc5db03b2) (w 0x240a63ccc1d03b2 0xd8c23b4c7b87a2 0x31fe06782a898fb 0x29fa640c16b054d)) (q (w 0x320e15482ad02ce 0x1cae312872b15e1 0x1ca422d8a0b0c11 0x282e41988150da2) (w 0x13dc595cb2b0bf1 0x321e19784c0990b 0x2342644c4f31655 0x94c14e4c8b81aa)))) (q (q (q (w 0x17741ff89a4991b 0x57c15645dd9652 0x324640181ec991f 0x324e30885850be5) (w 0xc6a64ac0d50895 0x1c342ce4c939926 0x94c386c4ab1816 0x167438581e8992f)) (q (w 0x24045608c928e17 0x2a4a560c31b0462 0x171c2f94a9389ba 0x32661b487c89927) (w 0x1e3e06e830d0f1d 0x245a64dc55b0ccd 0x13ac64d49178ab2 0x25560ab8954993b))) (q (q (w 0x1dda64fc3930781 0x3745e14ca1826e 0x2ebe24f8bae9787 0xb5a38dc49f0e35) (w 0x215c1d5495f92be 0x2f0430f485783d6 0x1e740ab87e89783 0x328e2ad84d28f3b)) (q (w 0xf844a18c7108e1 0xd743fc4ca58946 0xd643fc4ca786ae 0x189c39b4ca986a6) (w 0xec5cf4cab81ba 0x1a225cfc1ed03d2 0x1d4102468981ba 0x12f42db8960995b)))))))) (q (q (q (q (q (q (q (w 0x216436f85e9107e 0x99c52f49619012 0x2b860d78ae0995f 0xab2658c20f062d) (w 0x9441504cb38042 0x21842e988ac996b 0x32e62e787dc996f 0x172c3ee4cbb8fc2)) (q (w 0x189c2e987e0997b 0xaa265fc7db118a 0x330e1448cc18256 0x9441e980a50125) (w 0x5440aa81450c76 0x7ac0f6819b032a 0x3c430f899710e2 0x1dbc3d28063016a))) (q (q (w 0x1f24170874b0ebe 0x4f409d81370f82 0x2c25384a5024e 0x1f1c3c2828904f6) (w 0xc6c1038cc30f2a 0x1b5c2f28630998b 0x1afc347829d082a 0x29404986370cfa)) (q (w 0x196431d825107a6 0x2d40a88155028a 0x24e0ca819b01e2 0xa8448782531979) (w 0x7b43378859053e 0xbd41298cba814b 0x19b442f82d705b2 0x3c4052809303d6)))) (q (q (q (w 0x1dbc03187a5016a 0x1f043e482e10ebe 0x1294093813b026e 0x159c11d874b094e) (w 0xc6c1038cc5197e 0xa2413d800b061e 0x330c3ca87c70f0a 0x2963628c688127)) (q (w 0x3084099897b0edd 0x187c40c869f094e 0x173c3ef887d0fc2 0x1f1c2db800b0b96) (w 0x330c0498cb70f6a 0x18c6031874a8bcb 0x1e9431bc12705c1 0x1cd446d859f04a6))) (q (q (w 0x1f7425387c107a2 0x32dc25287c90bca 0x330c3ca87c70126 0x24e14485b70016) (w 0x4cc3da8ba10edd 0xf445dd45e58276 0x1b5e2db8a9a8d1f 0x1cfe49b873f0f75)) (q (w 0x25ee317862d0fe5 0x31b2504c2b71411 0x9ac2d74bbb835a 0x2d560388b54996f) (w 0x32ee31383b712f9 0x80a58ccb1908b9 0xbdc4fd4cbf82c2 0x331657a871893f7))))) (q (q (q (q (w 0x331e10f82250299 0xa161428cc50b81 0x2712664c593165d 0x572665c4d106a6) (w 0x5760f481eb001e 0x56a666c3530679 0x2f4428040138026 0x19740ae415b89a6)) (q (w 0x29fc153415d8ca2 0x24440db8200999f 0x136c0ed833c99a3 0x26e42da4a7194e2) (w 0x1ac45f49b984da 0x22fe377850c80d7 0x303a669c0dd1029 0x303e2b084b102c6))) (q (q (w 0x238229bc6530a6d 0x532329cbfd03aa 0x86c4734cd58442 0x3366005881499af) (w 0x33763038cdb8e52 0x337e2da89e907d5 0x17124e8c47913a1 0x197432845c587e6)) (q (w 0x13dc55185f88cbb 0x16dc5424ce18a92 0x338e06e8cd8950b 0xc62672c00b0c3d) (w 0x33a61038ce79802 0xc52490c0dd1241 0x171c3094c019802 0x33b6129868899d7)))) (q (q (q (w 0x33be34b86871241 0x2962617c62b185d 0xd1c2744cf1841e 0x181a679c4bd0982) (w 0x21aa537cc0b14de 0x1682435c0dd033a 0x12b42e2c59d0b8a 0x194431f865b0e32)) (q (w 0x22662588898895b 0x7a267ac8750c25 0x28c1384195832a 0x33de2e6861284e3) (w 0x33e629e85590b19 0x2f6e5ed84b709ad 0x33ee0e981d90a49 0x16342c7854d1539))) (q (q (w 0x2a761de8c068a9b 0x6741694c078a9a 0x18245a28a8e99fb 0x8e4119814c951f) (w 0x33fe0058a58968b 0xb5c169808f04b5 0x2fbc5c6425b81ba 0x5ac46882a71446)) (q (w 0x2fdc14489cc97df 0x2fc65118bf09a03 0x2fca681c4ab0b41 0x341e2c68d0594a6) (w 0x1984649835d15c9 0x33ac1ae8a4495cb 0x17d2684c6611926 0x2ab42e984fd06ba)))))) (q (q (q (q (q (w 0x246e23c891a9a17 0x297a155c14f0555 0xfdc2e14d0d84c6 0x14ea687c5e90bda) (w 0xe0429d4a47948e 0x13b41df858e9a23 0x345638c85c49a27 0x33ca413c4df104d)) (q (w 0x12ea68bc63f0dce 0xda44914d19865a 0x346e0af8b2e9247 0x162a4afc19d12bd) (w 0x8ac4d846e18dc2 0x18c0f54d1d89d6 0x348610689129a3f 0xb8a080c1b30201))) (q (q (w 0x21f450f4d2383aa 0x2bc250fc7b5112a 0x1f742dc83d10c96 0x287c154824704d6) (w 0x129409588cf0f92 0x2184099876f05f6 0x192e3f087df0f6a 0x79450fc2030f09)) (q (w 0x796103805d029e 0x2bc615982170631 0x1492180c6930601 0xcbc34845478a8e) (w 0x1b82692c6df0d27 0x6d40374d2789ee 0xc9c27c85f880df 0x34ae6478a7e9a53)))) (q (q (q (w 0x1b5c2cf4d2d9636 0x1cd436288db082a 0x83439746d79066 0x85c1098a8e9a5f) (w 0xf241e886970e52 0x84e39688150e5e 0x1e141098b570fb1 0x233c3e482fb1a5e)) (q (w 0x4cc25281270ede 0x1ed432585e110c2 0x1d2c44a82138fc2 0x84c3a542178272) (w 0x34b417042138272 0xc1c093812b0f0a 0x84e3da82170426 0xb8a10bc2371a4d))) (q (q (w 0x2a3e18d864b83a6 0x1362109c13b0425 0x1a5c46b4d2d89e6 0x189c3ed4d31902a) (w 0x10041ae844a9a67 0x17e269ac5f50be6 0x87c1004d378896 0x2ce43ab4d398352)) (q (w 0x24fc3ad4b3991fe 0x83c39748ff91fe 0x34ee2e386fa927f 0x34f65228b0f064d) (w 0x2aca333c1870ccd 0x2db2559c14b03aa 0x174c13a8007037e 0x207a559cab317ca))))) (q (q (q (q (w 0xb7a69fc157065e 0x150c551436186c2 0x111427986fb0966 0x99c0a685f51926) (w 0x2c7413a4d418b8e 0x6fc2a480071546 0x2ace69182e31566 0x19ae10680630cd5)) (q (w 0x11e43ee83d10e59 0x348c30a8be10fb2 0x35043084d439506 0xa5c0f64d458b8e) (w 0x187c34f88710632 0x35143ee83d10dae 0x1e543e4840d048e 0x350c1708063041a))) (q (q (w 0x4e43da87c90e96 0x1e1410984a5024e 0x1744682854c8daf 0x348c1718adf03a6) (w 0x14f4559454d8c42 0x2fca559c54d1a82 0x13dc2c48adf86b6 0x18845598bff029a)) (q (w 0x1f6c170854d081a 0x84c09387b50c5e 0x1d0236bc4a50dae 0x834559c753056e) (w 0x2822682c317062a 0x1f7c3ca874b041a 0x1e1409c87b51a47 0x298a36bc6d7115a)))) (q (q (q (w 0x32ca531c04f0a32 0x18c4374cb3818e 0x21be3da874b041a 0x162a6a0c14f0f0a) (w 0x534575818719c2 0x18bc3ed854d1966 0xab412f8d410f6a 0x49c09581390552)) (q (w 0x84e36b86210426 0x4e4156814f10dd 0x22b436b87850256 0x2aa109cbd70426) (w 0x1fd2205c0950816 0x1f022a6c77505f6 0x84e10986d7894e 0x1f843a582ed1a5d))) (q (q (w 0x17923fac8610f4a 0x1e943a5820d12f2 0x179610987850efa 0xcbc0ab8c91097d) (w 0x21344f584dd0fae 0x304446f486f8a7a 0x2374347497982ae 0x2c7c3ee85b71242)) (q (w 0x25e43eb84eb1132 0x1f6429e886f0762 0xbac3e480f112be 0x1dbc031820d094a) (w 0x4cc3ca874b0fb6 0x1fd42f287a50c5e 0x84c3e0877d0f0a 0x348c3c245e58272))))))) (q (q (q (q (q (q (w 0x179445682130efa 0x1a222f2c7b50272 0x23f416a47f5848e 0x834031886f83da) (w 0x23f60b38b2e91bb 0x1dbc3a582eb1a5d 0x1e143d281330272 0x17e24afc2130efa)) (q (w 0xa9c4f880e515d6 0x53c46e49f18552 0x1f24156874b01e2 0x1294095813905d6) (w 0x27c412381330ede 0x22b43d2862f0fb6 0x84c3be878512be 0x152413c42138bca))) (q (q (w 0x84e10987b484f3 0x84a0b8c17103d9 0x31bc0044213894e 0x237653f89b08bcb) (w 0x1b724afca7f05c1 0xd2c13e46dd891e 0x18b41078a0884fb 0x24fe317893e93e3)) (q (w 0x1f6258fcc750be9 0x18845384c119932 0x2d9e3108b6694e3 0x2f0263ac32f136d) (w 0x286422d4c91829e 0x55c60d4cb388ba 0x338613382e09837 0x16b2691c19d16c5)))) (q (q (q (w 0x18e2697c5ab04e2 0x3d431d4d418b96 0x172c2f94d4381e6 0x11d61e384749a8b) (w 0x5326a3c4930c29 0x55c6264d4983a6 0x35360a58be49a97 0x1fb26a7c3c70e59)) (q (w 0x20ba6a8c7ab033a 0x20be3a5877f00c6 0x2c12109c13b0425 0x30c1564b05848e) (w 0x5240a5823e9aa7 0x355e0c382ac9aab 0x1f5c3bf862710a9 0x21563ed87c10fc2))) (q (q (w 0x184a6acc0e50559 0x35762e98d5b9a6a 0x59c2798c93165d 0x2c1e29e8b069abf) (w 0xc6c6b0c12b1aad 0x35960c48c5c9ac7 0x295e59f81d514ad 0x26fc13184b11361)) (q (w 0x359e117814c967f 0x179a6b4c0fb05c5 0x1cd440487330ad2 0x35b65a786fa9ad7) (w 0x19845a784f90895 0x34d467544f99926 0x52c50d4d6f8b8e 0x156429e81ba9437))))) (q (q (q (q (w 0x26604c84769ae3 0xab421580251725 0x52446a82a69ae7 0x35d626684b291ab) (w 0x11ba6bbc26b0551 0x6743f84d7986c6 0x52447e4d7b8f5e 0x23765e388dc91fb)) (q (w 0x2caa6bec25f0c39 0x27043118d7d0992 0x36060a48c849aff 0x8c42c8884317e5) (w 0x2f7c686814d0a96 0x188c2ad8ac1106e 0x1c2640a8708906f 0xd542658a5d08a1))) (q (q (w 0x2f92421c4270856 0x28042d54b25964a 0x11426c1c5c70cc2 0x3616213842b06aa) (w 0x1c226c3c5c717ed 0x28cc2f24d8989be 0x12c2b2851d12e6 0x362e636826b05c2)) (q (w 0xaa4156818714fd 0x13bc4704d8d8636 0x2372470c147046e 0x10844b64d8f9b02) (w 0x67464840238046 0x32460ec823e8843 0x1ca4492824714dd 0x29be40a899710d6)))) (q (q (q (w 0xc6a130c0bd04c1 0x20944734d919aaa 0x2cba6c9c211104b 0x315c5974d95939a) (w 0x361c6ac4c579362 0x21d46754d598cc2 0x130c22284430df6 0x19842e38d5909e2)) (q (w 0x356656086231926 0x27044408d7d0299 0x361e545816704d6 0x5326cbc52d0e65) (w 0x18745ddc0091776 0x187613589c111aa 0x36660b3818d09a5 0x108a6cdc1b90011))) (q (q (w 0x5cc0018c590226 0x3546b982ad07c2 0x29ec5ee4113942a 0xab213bc277000e) (w 0x44e06a81130d16 0x1392211cd911655 0x1642345c00902de 0x112c190835b0aaa)) (q (w 0xa9c29984f710f2 0x35406188dd178e 0x2f7c6bb85df13d2 0x188c4fa89b51afa) (w 0x27d46c7453384d6 0xce0c7803294f7 0x84a0c7c28b0815 0x35415442138936)))))) (q (q (q (q (q (w 0x102e0ef873e8517 0x295a24dc55b1325 0x8d46b3473f8abe 0xb5606e82d49327) (w 0xb6216bc0dd05ad 0x37416942d981ba 0x20ee06e883a85a7 0x237a52bc55d16a9)) (q (w 0x156c68948df8942 0x335e3178cd696ab 0x270a689cac11435 0x26c18449c38abe) (w 0x32260a48c888613 0x2fba418c62f1061 0x13dc68e4bef8ac6 0x2fe63158bf89a3b))) (q (q (w 0x235a5f8c62117e1 0xc1457848d7860e 0x359e5608d8095e3 0x348258cc0dd1631) (w 0xc342354d21860e 0x27c618689f088d7 0x25524cfc0dd133d 0xc145044955861a)) (q (w 0x271e06e89c69413 0x2882250c4a11a7d 0x127c3594a2181ba 0x85e56082168d67) (w 0x3232417c0dd105d 0xc1c4184c8d81ba 0x1be2b0806e9063 0x33f25a0c49f1681)))) (q (q (q (w 0x18b46904cfd81ba 0x34fe0a48d5e9a43 0x282224ec49d1619 0x189c4be4a098c5a) (w 0x2c361198c0692fb 0x25e2250c30d0941 0x127c6594979861a 0x301e0248256893f)) (q (w 0x1642463c8c70299 0x11cc24c83970726 0x26442b2449987b6 0x31bc6c380091967) (w 0xaa450a81230c46 0x35fc6674d5f84d6 0xc945434ccf9912 0x2a1e53983ed07fa))) (q (q (w 0x2b8c084899111a9 0x31bc135861d0012 0x2edc532461d942a 0x264606a8125021a) (w 0x2e2e51c801f1715 0x13c2a984771a8d 0x112c19084e50372 0x17cc2fc89270ba2)) (q (w 0x5341348187031a 0x4dc17182e1151e 0x154e560831b0276 0x31da0eac1d50299) (w 0xa244d849279aaa 0x14746ba4bb78c22 0x43408282af19be 0x9ac63682e10246))))) (q (q (q (q (w 0x351e0ef8564855f 0xc6a6bac1d3037d 0x5bc2b24d7f924e 0xb8402581050012) (w 0x35fc135896318da 0x35fe09e80d50c46 0x36340a388371435 0xaa460b8d729b03)) (q (w 0xaa42be8bc4982f 0x36043118c170636 0x36060788772978b 0x36341348991151d) (w 0x361e06a82ad0552 0x1f7c40287230bcd 0x1ec08c86048e47 0x1c1c37f864f10ee))) (q (q (w 0x32ec0318575140e 0x77c3fd874b0efe 0x1f6408cc52d0b72 0x1d2c3b787231382) (w 0x1f842dc81df0ff6 0x30543ee813d0fbe 0x1f6c09b813b0f82 0x16f416483b88c0b)) (q (w 0x17b42b985770b7e 0x20bc3ec42c98bce 0xbd42968a6e8773 0x27043ec45bd81ba) (w 0x202416488050b7a 0x3746558735119a 0x1fec3028d5f0f4a 0x4dc3b781df0fb6)))) (q (q (q (w 0x1d7c3ef813d0e96 0x1f843e0813b182a 0xd8c12b8c988593 0x105c3618853075e) (w 0x243e08063065e 0x2b409180d10196 0x26d43ec813d0e96 0x1f2464c89948c0b)) (q (w 0x1c8e51384128dff 0xf1c5398007180d 0x1bfc08681310e46 0x12ac3e08063065e) (w 0x26d430287dd0fb2 0x18163eb813d0e96 0x1cf412381c905a5 0x179c30389011362))) (q (q (w 0xb04324848108fe 0x187c395871d0e52 0x37417a8cd312ea 0x77c3eb86050f4a) (w 0x4ec3af81370ede 0x27d43f087dd0b72 0x1f0409d8c150fbe 0x27d434642c18592)) (q (w 0xbd4435847f848e 0x26d429987d90f4a 0x77c3f082c90582 0xb8a160c1370ede) (w 0x76428a8d8d0246 0x36442ec831b124e 0x20ea164c623027a 0x27043ec860580c6)))))))))) (q (q (q (q (q (w 0x187c4388825100a 0x1fec16487a501ba 0x4f43a581df0fb6 0x1bfe480814c8593) (w 0x1642391ca1b1afa 0x12ec10383b109ba 0x18c197883b11be 0x1f04255850d0a56)) (q (w 0x1b7c30f8871033a 0x214c4cb89250e6a 0x26d43ec80dd0e6e 0x27d43eb473d8fba) (w 0x26d439187a50e7a 0x4f43a581df0592 0x203c30242c18582 0x237a164c0dd0e6e))) (q (q (w 0x1c8e03185770d5a 0x27043bf87d7100a 0x77c3fd82c90fb2 0x2b415642c98e96) (w 0x1b040f78417029e 0xcbc39b8735101e 0x1f643eb819d00c6 0xb243ed89b513ea)) (q (w 0x188c15787a501ba 0x1d2c3e08c150582 0x1f5a157c13d0276 0x12f2160c7d91382) (w 0x79e255850d03ce 0x333c2728109151d 0x326422c42c98992 0x1f5c16486228993)))) (q (q (q (w 0x1ffc469881503ce 0x1fec26e85730dfa 0x29ec3ed84230a5a 0x1f640ef87dd0fc2) (w 0x1a344fa87da83cf 0x21ac18582470ff6 0x37417a819d0c3e 0x4f43b781e70f4a)) (q (w 0x77c3f082af026e 0x137439141e78fb2 0x108c3bf87d70ff6 0x77c4da89c10fb6) (w 0xabc0f3813d0e96 0x1a2c2b241e78f82 0x188c2a981050212 0x37421042c99582))) (q (q (w 0x1f6416487a5165e 0x2b043ed87fb1b22 0xb260ef82af03ce 0x10b433183cb0825) (w 0x137429c85f90dee 0x15d41a781d10712 0x1bf403e807b11ce 0x1ac444f864f0d82)) (q (w 0x18c19788df0d6e 0xb2428182c10efe 0x1f040ef874b0ff6 0x2b043ed85fd0fba) (w 0x74609e82af03ce 0x1f6a0f3c5331abd 0x77c2de886b08fe 0x1e943f0876f05ea))))) (w 0x270403188548593 0x1d2c3d280dd136a 0x617 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(5,95),(9,10847144907794660253719),(16,842273747176317063),(17,14564253847),(20,68312389450507019835555954),(21,10035389090458142646279),(25,128103306305670),(26,74962256302727561331007638),(34,1071959527463968938),(38,8634076146574324023500),(40,1581084),(45,11806479192865622056977),(53,8781492448984833335435),(55,8670811983992216232071),(73,134705141162158),(76,8191340772507713200275),(82,15828396406213748391958),(93,999901931882307726),(108,963870386017198219),(110,516155),(128,102816082534539),(129,120409073991837),(131,120410684416142),(137,4929195053208743145806244909269148),(140,23928700382079337196731306131797172253),(148,139102919409821),(162,222104838832168),(173,614090803816416128956676489358),(174,50180425800181033961131493015947657256),(184,91280651564809512573853710),(194,16175054954),(199,134700644655253),(202,91276187042908412123127846),(209,17531121683048928624328710),(210,32038452888361113923944458),(211,32038674276311596202786826),(221,71939794188743396533059756),(224,589330187723269991831885406374),(232,599230082293188423860047560751),(234,130304208887976),(237,1071983720074961031),(242,130845172359183),(243,76171292753246693547761838),(265,14966702233),(267,9187564047072390119593),(288,1080969475564880016),(289,8634112159971199967296),(290,8855301943827363070105),(292,11585118260682304167978),(299,4908892835657731691631724427624587),(300,14757656497436332810258),(301,6368958884011645846577117779017768),(302,34456525915544702910005266),(304,100617461899411),(306,12550840467),(312,950361788171845811),(315,4908892825682949882594875237597318),(316,76473745654669620723523789),(318,297140974715045566830726447156),(322,297140974715081595626671513649),(325,14429905074),(341,100617260548135),(343,614085362764612987158837051439),(352,14899036262),(356,343045005659850771078358871376231335182383),(361,1414163272303001642),(362,1414163272303001626),(363,1414163272302936090),(364,1414162721943142426),(370,950362337122140307),(384,37478951172067865624117276),(385,4612109392530448465962),(388,12550594707),(389,623992812383052259324716630063),(399,222656742391880),(424,36271648864101102147436584),(429,16711819465),(432,1053945129088696492),(434,3357685765020355543046),(439,9187577560622870315190),(440,79169199677487),(447,1630361895557636173),(453,119860794843274),(455,1071985919098724522),(460,139104395944141),(463,100617059221639),(464,12550619179),(466,136904030486741),(467,11142112670088899641361),(476,70727473672761114859274287),(481,16107839632),(482,76473745672675772358877330),(495,76473745663681217957617864),(497,986406528444915883),(498,73450730043779953600913542),(517,1080969473349263407),(525,1085496717980590253),(542,119311441690777),(550,136354006220952),(551,62476312257366017395436919340032163912),(565,38689426680315922522431502),(570,990912328102002771),(577,1139544312226996437),(578,8486502191235264069775),(586,138553297944732),(587,12618090910408166268998),(588,343044673555747731383004752899957096415386),(589,1085494518957400233),(590,34760233285634986286137366),(591,104576326562183575138156550),(592,38689869460746877603864623),(598,61479310120983581885907971940762877992),(612,104580126659018404326498386),(625,13208413748962376736809),(626,12282282122),(627,8929296117045168758982),(636,76473745663672971284521112),(637,1089992620221554834),(639,74962293209714411527602344),(640,74962256325246109491724454),(655,13577366650333306880080),(660,8781708649256550097071),(667,33853944816841031007174696),(675,8781708637711677890730),(678,9298239962829606625341),(696,14698373290),(714,896306371691534365523446489162),(738,921139219441970303187357696050),(746,136903694917813),(748,1139547061408858292),(749,76473708765688922161709228),(750,76171366630310925731004551),(751,9298276039463032750258),(754,1094477526070345866),(757,599232499111764944048062873743),(763,126456051392551),(769,134154512908402),(770,11142315338119512449041),(780,9187564047074940698790),(782,76171477315278965736661166),(783,237503102304318),(792,9664061455),(793,213856219643910),(794,37783101309053563100954672),(795,14966808754),(796,136905574195431),(797,222652312666118),(798,198463056855046),(799,224853617901608),(800,1094495120404332698),(801,13577366650333239574576),(802,37783101309046965024546833),(803,12654745688531666354198),(804,3547451),(805,102816216883354),(806,3514641),(807,3547409),(808,213308745809960),(809,5111783787106347402141972267663531),(810,3514649),(811,3416349),(812,220455571390504),(813,3187043),(814,162181455118376),(815,102816082509963),(816,139104933011672),(817,218258695880776),(818,136355885244595),(819,589329584920792334981152489639),(820,120409074057386),(821,4722659249833927589905),(824,166584602312766),(826,2596428235151315378489095767769102),(827,118209782169742),(828,133603213394067),(829,76473708752175372957081754),(831,153521189446297461233054695446),(834,3547447),(835,3383611),(836,4722789854223926706202),(837,127005875126410),(839,111829918476942290041921591),(840,13208332681418425950255),(841,13208332681419566800943),(842,129204361674891),(847,3547457),(848,11806479192865622130736),(849,3099395317538511470598),(850,94905289007684416478355482),(851,9298276039463033012434),(852,224306009833544),(853,1824024375511933004),(854,3023183),(857,4722776351122364284942),(858,3514703),(862,72846562340433964538658987),(864,3449175),(866,3514711),(869,3383643),(870,3416411),(872,3514715),(873,12322906983029065572432),(874,2842959),(875,1826902),(877,3023207),(878,139101979648157),(879,3449191),(880,76171514199768713013887148),(881,13614242124081880907846),(884,279807093823638631092691746833),(885,7084252354570109820987),(887,3481963),(893,9003105606939157643476),(895,132504104632492),(897,16980344949),(898,133604756594739),(900,38690090808160015501213752),(901,2353044269853599608671035514503206),(902,287236849716500806075570077743),(909,1558304301049856026),(911,3088753),(912,999917328870465671),(914,100615380688935),(915,96718788228421268221132829),(917,37783396492988639789695036),(918,4722848418613416312894),(919,4722789856972907184176),(920,3039601),(921,38690238436163497690366014),(922,230906032537662),(923,233105055793214),(924,38689869442725882091987006),(925,8892402621749313249456),(927,1094503917571096749),(950,121510599164104),(957,105565331505215),(958,105565599940671),(959,9664602193),(965,1080959577744744497),(967,102266795712559),(974,9150620988537844391975),(995,12215238719),(999,116009685147786),(1011,8929260079443331440723),(1018,6604510890821396422682),(1020,1094495120471548102),(1021,95667176218673),(1022,14832836817),(1024,1040432130981970062),(1025,2941231),(1026,136354877808745),(1027,4612109392530649776157),(1028,3449209),(1029,36574175471422335386845231),(1030,1094503917638443206),(1031,3481903),(1032,93698170950976262201860146),(1033,13872496542763753201752),(1034,227057741840446),(1035,8634058074443668545626),(1036,38690090862203211029659704),(1037,73148498426729119549366446),(1038,3481959),(1039,316947410622438425180156444710),(1040,36574286196931022201487422),(1041,15717511525130361974661126),(1042,38689795660254834403442705),(1043,316949224232528776009104212016),(1044,37480722275684918531293224),(1045,1058448728514674830),(1046,91277699689437103546294314),(1048,1441214007528063023),(1049,235304079048766),(1050,38689094494807957900247062),(1051,5132051341428937266602425405735062),(1052,105565600006207),(1053,11142315338119512449038),(1054,1094477525801844870),(1055,11437526296992653131814),(1056,1035928531555983534),(1057,42041866005990771028660504276531085462),(1058,8781713157801831948427),(1059,1062978716488294539),(1060,139104596893867),(1061,13651113095330943262770),(1062,1139543212648366288),(1063,9335137999664885547210),(1064,11806492703664571375664),(1065,3481935),(1067,232756908632441156741873614862),(1068,3449143),(1069,37783211921949166332772408),(1070,2842939),(1071,3416379),(1072,16913006721),(1073,316950432973840415854866948125),(1074,9335174027361318961352),(1075,9187564047075276095689),(1076,14698111110),(1077,38689574254271261716135983),(1078,16040878255),(1079,1257657966064618541839491944103950),(1080,3547439),(1081,2810191),(1082,139103053766856),(1083,3416445),(1084,1121529912374952103),(1085,136352327213111),(1086,136352328237113),(1087,106114953126063),(1088,106115422896301),(1089,999919526350078094),(1090,842269349062525062),(1091,842267148361449518),(1092,102814740201606),(1093,12550627462),(1094,8781708627814328426662),(1095,999895334879674507),(1096,999901933358727307),(1097,1062978718233223343),(1098,12886392895),(1099,16174817455),(1100,1139547611231772903),(1101,1139547611231699122),(1102,1094504467595583658),(1104,2842967),(1105,136352327803005),(1106,1139547611231748312),(1107,136352327802993),(1108,16913465473),(1109,16644055153),(1110,16644571265),(1111,1085494517078286505),(1112,100617059188874),(1113,8486484121853924925523),(1114,1134992872366907451),(1115,8486340029205837258813),(1116,9298212941231439749181),(1117,13208413754460270542886),(1118,128650578813027),(1119,1914089222441812010),(1120,9335169526511208620205),(1121,139104395952301),(1122,16644964481),(1123,842273747176341672),(1124,12550856851),(1125,1085498366644265136),(1126,3481969),(1127,138553096110173),(1128,127005875363990),(1129,3383659),(1130,76171477315285562537951401),(1131,11806492703664302841873),(1132,102814740267142),(1133,3449203),(1134,72846267003352858871840936),(1135,1504258906229702670),(1136,76171219038350535688724649),(1137,569517102982069618609310728327),(1138,8486484158686758821927),(1139,13577380161131920097297),(1140,131945757810705),(1141,38689094494803009225408526),(1142,17833685210871661313736710),(1143,1918659564040838266886),(1144,32340684347767820887670790),(1145,113643749955256794804297784),(1146,3416435),(1147,91277847263391892178780174),(1148,71937949244090909535092874),(1149,2973999),(1150,1089998115900416169),(1151,1116998270905163831),(1152,16174817449),(1153,264950604278852041718247383122),(1154,85770296107069),(1155,1094498968963571890),(1156,1017933926738837618),(1157,1071985919098314891),(1158,1581080),(1159,16643465271),(1160,1071985919098216587),(1161,96718788480624496822640688),(1162,55012618834602977764950150),(1163,1139543212648317098),(1164,12550750347),(1165,1139544862318485597),(1166,9335052420824927125704),(1167,1071952929991499918),(1168,11585073225236054728730),(1169,13355929156955450859567),(1170,3416427),(1172,35063092006408789468790858),(1173,1071959527463968941),(1174,1085497268072218825),(1175,309519165923762275976738906126),(1176,10402971706),(1177,1612416766616289350),(1178,83568722632727),(1179,1080943079768596527),(1180,11437733460926311882774),(1181,14020088508102268911676),(1182,136905573990505),(1183,4169387534761620635695),(1184,999917328870744214),(1185,999919527894032538),(1186,120410952851598),(1187,8855301946026721869968),(1188,74962293218737005958660296),(1189,134704738697353),(1190,119311240364231),(1191,1139547061408850093),(1192,842272098110234792),(1193,113643749955257344492765209),(1194,31435871654542306642878486),(1195,136904768684149),(1196,75264413894063490061377702),(1197,14161502355),(1198,1914089222441615402),(1199,842273747176325274),(1200,69955552220664109067963232467118645286),(1201,1094477526070509718),(1202,16712106089),(1203,1094477526070542490),(1204,139104060383445),(1205,1139547611231781084),(1206,119311374540934),(1207,133605831188693),(1208,824256599484997767),(1209,1094498968359362743),(1210,37783396492988639521259576),(1211,38689094629935189986885658),(1212,255044061059643067450268180494),(1213,136355549028417),(1214,37783101309054662612598832),(1215,76171514199766513923891408),(1216,14698373298),(1217,8892402629997260972201),(1218,13356005721448725102666),(1219,9187564047074940551344),(1220,134702725243050),(1221,824256600088977543),(1222,287236849347507371761057022026),(1223,1099011914909311159),(1224,599230082330054890412320186514),(1225,106114953126033),(1227,228707009282110),(1228,71939757254709658328088714),(1229,100616656593031),(1230,8966176068551625236614),(1231,4722789853673566847002),(1232,8486502191785355919560),(1233,316949223531480426020239458329),(1234,999917878962176135),(1235,626472622171621152804904214728),(1236,15975159621249294188566),(1237,8486502191235264479321),(1238,13356163207),(1239,623996742240588306150480822446),(1240,1035928531555958952),(1241,12618090917005437370455),(1242,16175161566),(1243,13208413754460270772294),(1244,133605830877331),(1245,71939609680746622754275463),(1246,136904701575337),(1247,1121529913046130869),(1248,15772475614),(1249,8966176093294126874824),(1250,8781695141208057888968),(1251,4722789854223926640666),(1252,1121530463808970968),(1253,1080992019110232231),(1254,76171514204273412018700455),(1255,977398781112287425),(1256,14020628999432590827580),(1257,114857140314786375599358012),(1258,1121529911972389045),(1259,891425031574052344718489616454),(1260,1949915),(1261,16175161563),(1262,75264118773201901591347400),(1263,136905573965977),(1264,11745247375),(1265,74962293209729256948105416),(1266,8781713157805590659276),(1267,316941063208429076372567580701),(1268,133605831123122),(1269,1121528814205984976),(1270,67101803149186385772101766),(1271,11806425149669825175577),(1272,4464621024277013389359),(1273,1085464278964977830),(1274,16175128798),(1275,9298244509318174679241),(1276,12550815901),(1277,1842040971433844776),(1278,12282159242),(1279,37783101309060161110409278),(1280,119861331779735),(1281,133597307232307),(1282,127005875183751),(1284,544987236320862256),(1285,40378910957826702094111176657683841050),(1286,2454453832017956928785391987032082),(1287,13577380161132188532753),(1288,264944558653512676857186967592),(1289,12282380435),(1290,16308953235),(1291,1508765255978467402),(1292,4243161010154053894150),(1293,1139547061408899245),(1294,134156727574675),(1295,1071953479478657070),(1296,63145348290971402350547985950191345693),(1297,1071953480082833547),(1298,27506272508045244336586758),(1300,34760602292582301121052759),(1301,999920078253801659),(1302,75264524673637914204881096),(1303,8892402629447505019053),(1304,102815746834566),(1305,14161469587),(1306,999919527357014163),(1307,12549775387),(1308,999917328870269063),(1309,8781713157805590683853),(1310,1949911),(1311,16175128791),(1312,16175161559),(1313,118761685926041),(1314,139103053611165),(1315,37480832969660159670714408),(1316,127005875314838),(1317,4908912643605202259445476209877192),(1318,8781690634858845749382),(1319,1035945574924869696),(1320,76473450479736795956920521),(1321,1085498367919333552),(1322,8966180598543021744346),(1323,132502896590993),(1324,563001634830377008),(1325,8966189605742343676070),(1326,1139544311555875029),(1327,1139544311555596466),(1328,1504253958830006342),(1329,15906463915),(1330,968376736503939206),(1331,15973703895),(1332,995413179554291858),(1333,198465338834984),(1334,8523395679932775022793),(1336,8523413698179507732623),(1337,8634076146023963771018),(1338,1139543212648243404),(1339,11437787504121840328726),(1340,129205166907531),(1342,96718677800186443045756969),(1343,842273747646120104),(1344,8633918497494803005611),(1345,129205167038618),(1346,1666466566462398514),(1347,599233709365912283561411625098),(1348,599233709365916789913845137612),(1349,133603213631654),(1350,626464155521392693811075334200),(1351,106115422855322),(1352,15772475611),(1353,16711065705),(1354,1139544862318362829),(1355,15503646855),(1356,9187519002281500024982),(1357,16712106073),(1358,132505379938449),(1359,136903762043084),(1360,8781695141208057913558),(1361,136903761952921),(1362,136905372664009),(1363,136905372786904),(1364,96718788498638895332155448),(1365,1441220604597854256),(1366,139104932921525),(1367,139103993299117),(1368,139104932823221),(1369,9150404794861318774800),(1370,1089973926376145066),(1371,1090000867967975594),(1372,38689906390261073732845630),(1373,968376736504135827),(1374,15772475607),(1375,136905372663977),(1376,139104932995265),(1377,1049465722005545110),(1378,842273747645841542),(1379,14314966168713455632424),(1380,119311374540951),(1381,136905506881717),(1382,1094503914618151085),(1383,9335174031210750632136),(1384,8892393620597372199057),(1385,9335128990265130705034),(1386,8892127876879786115216),(1387,9335174031209609765079),(1388,11806479223652350410805),(1389,133603213631642),(1390,1121529911972421813),(1391,139104932954321),(1392,9335124487216131694765),(1393,8966153550553756844200),(1394,9335174031211019157681),(1395,1139539913509036205),(1396,139104932790485),(1397,9187564044322335940742),(1398,1139547611365736648),(1399,139104597401773),(1400,11806492703664235683857),(1401,995415378108162204),(1402,1842034374364004401),(1403,121510599155912),(1404,1071983718196101225),(1405,8966117537701804040339),(1406,1121529913046376658),(1407,1121529913046393045),(1408,8966117539350199099539),(1409,8966117537701803770003),(1410,12282175539),(1411,9335137998015349399721),(1412,1094477525197996179),(1413,1089990971155439762),(1414,9187564047073665196177),(1415,139104395952333),(1416,1080994218402029740),(1417,12618090910408166268950),(1418,130306155282576),(1419,1094477524124123270),(1420,232760536037143348928926007322),(1421,102816082665626),(1422,139104932790453),(1423,76171514087164425658622131),(1424,139104530301109),(1425,2974031),(1426,1139544862251368625),(1427,1581105),(1428,1135041812513890484),(1429,1135044011537268916),(1430,1080970025589153966),(1431,1089973376687440038),(1432,37783396502006285545832488),(1433,104575551798932480008347677),(1434,931005870027791523546487750760),(1435,999917325112164487),(1436,1116992773347090489),(1437,648596970684858415),(1438,1058448728716075162),(1439,75264598447077018861682856),(1440,1558304301117038618),(1441,1058448728715903115),(1442,132503232192657),(1443,1747432393037717551),(1444,11806492703664504217625),(1445,1819489987075645487),(1446,999919527894007995),(1447,133605831155925),(1448,8781442908838572466311),(1449,1071984270166769763),(1450,1085494517279621265),(1451,129205167055002),(1452,1094503917571219669),(1453,8892402596458196713614),(1454,981904030141407378),(1455,8892402596457726746766),(1456,8781695141208057569449),(1457,1630361895557619754),(1458,133603213615274),(1459,8670987650769452613770),(1460,1121529913046163637),(1461,1040428282691272873),(1462,12550750355),(1463,614091106047866526267778638024),(1464,1121523862846480534),(1465,977399328853729337),(1466,13651113095330338922551),(1467,1103514961828012178),(1468,15772401839),(1469,1099011915781652655),(1470,255045269358192319330250965014),(1471,15975159617400802197518),(1472,13356577678601401155658),(1473,114912589840528),(1474,14295900304),(1475,15503966383),(1476,6899906535768877908119),(1477,599230082440861437500792627335),(1478,98416425255046),(1479,8966135548799832473746),(1480,11745222672),(1481,8486502191235264069766),(1482,69521425968616430548181126),(1483,1914087023149891622),(1484,7121285486199667286183),(1485,1085494518353567920),(1486,128646820257835),(1487,50179614501320403205255507223513284614),(1488,11806492703664504176669),(1489,128655343083563),(1490,1630427866859126826),(1491,160950038681620837406156668934),(1492,8818512056613516525702),(1493,122057536135311),(1494,122057670385831),(1495,1504261105521393734),(1496,1040449725651321031),(1497,134702188298408),(1498,599232499111764944048062873734),(1499,76473265989756617965813928),(1500,1139544860774793372),(1501,73449143448129988866490502),(1502,1071985915339841611),(1503,1878064824006098994),(1504,38689094494803559316799526),(1505,11437499272096421175334),(1506,42041866003515495376106062892760490134),(1507,16174817453),(1508,1049460773398061206),(1509,1581072),(1510,999895334879674503),(1511,999917326521548935),(1512,1071984816164249742),(1513,8670987648018593210506),(1514,12885418031),(1515,12886327359),(1516,9799082127),(1517,1089998668676251814),(1518,67101987706701314438283398),(1519,16175194339),(1520,139104933011692),(1521,8486321992267675230262),(1522,1139544862251368620),(1523,76473561182699992212930731),(1524,981890284097585215),(1525,1135012671428460607),(1526,788223404620783751),(1527,127005875372207),(1528,1004403334030155942),(1529,139104060317896),(1530,1080992019110371495),(1531,1121530463741853863),(1532,13577348635934797389872),(1533,139104396075228),(1534,1121528814205984944),(1535,139104932954293),(1536,576496490592567352),(1537,139104597450987),(1538,38689574254288856049762330),(1540,9187460452737296728210),(1541,13355929156955920621615),(1542,1094503917571219657),(1543,9187573052624927580329),(1544,15705260107),(1545,16175055023),(1546,136349643120727),(1547,599232500440074639142511083670),(1548,134704335896755),(1549,13208337187767973240879),(1550,76171182144862937689718954),(1551,12953444521),(1552,136353804386393),(1553,1949851),(1554,69521425955105635021537414),(1555,15503909039),(1556,134702456807590),(1557,8597218688323234226386),(1558,12953485487),(1559,13872496542763753201720),(1560,12953444525),(1561,76171514199768713148104873),(1562,1121518367436062921),(1563,1071959527463968907),(1564,12550791307),(1565,842269348793991231),(1566,127557711364185),(1567,842269347921715334),(1568,9298158927726081425501),(1569,1085473625149415592),(1570,132504104632497),(1571,1139545409590984885),(1572,8006850813222590808208),(1573,119311374590104),(1574,13208386729564038815782),(1575,12282405011),(1576,129205167063215),(1577,1099011914909573335),(1578,74055635675429096513519758),(1579,73148498426729119549341864),(1580,12282093703),(1581,9187577558970112794791),(1582,14966775974),(1583,1094498966211616915),(1584,12618554848791562485782),(1585,9187577558970112794774),(1586,12282282139),(1587,1090000867967713355),(1588,12618662937388286410774),(1589,139104932503657),(1590,133603213631658),(1591,133603213631623),(1592,8191349782456284315798),(1593,139104932831445),(1594,13208413754460270772311),(1595,76473708765688922161709233),(1596,76171182144862937689759914),(1597,284758551638698846532672381015),(1598,999919527893614667),(1599,118209782366355),(1600,127005875388591),(1601,1040434330542112918),(1602,9298280542513910939817),(1603,1612345298024849446),(1604,1135044011537260713),(1605,127008022913199),(1606,11437499272096421175318),(1607,100617059377302),(1608,8855504605810728960144),(1609,139104933011688),(1610,8006841801074392891543),(1611,287236849716500806075570118703),(1612,14630608971),(1613,72846340961487379959759016),(1614,75264524642109965081100456),(1615,121510062260368),(1616,136352394838044),(1617,1085495069049110694),(1618,1094495120403939478),(1619,1094502817254269129),(1620,1094495120404390089),(1621,1909594969065898043),(1622,1071952929991475335),(1623,1139544311555645621),(1624,96718788444595699803717679),(1625,4929219817148016962072880534995083),(1626,93694038682141518159069203),(1627,1099011913835569335),(1628,139104664068210),(1629,37783101309054661404524561),(1630,136905640812658),(1631,8781442908838773768327),(1632,14966775986),(1633,134705141178549),(1634,1679904787778666545),(1635,98967926202513),(1636,837770148085809267),(1637,8781695141208057888977),(1638,117661771554950),(1640,8781708649254805168267),(1642,1085466478122492072),(1643,1657386792259166225),(1644,27717009470),(1645,25569525822),(1646,4722929496601989201980),(1647,8966135553199758000274),(1648,133603213615258),(1649,27717009467),(1650,28992077886),(1651,576496490592534576),(1652,797207507151339576),(1653,139104933011676),(1654,38689869402176441069002778),(1655,11843327642267988451354),(1656,4612194976866689835055),(1657,891425031574052344718489354278),(1658,139104597270728),(1659,139104530170069),(1660,1139543212648169648),(1661,1071985917487882413),(1662,11585037196439035723823),(1663,68723839295536),(1664,76171514204273412018692263),(1665,13651108587333000773682),(1666,6490985146439458115534816769703983),(1667,1139543212849725616),(1668,139104933011613),(1669,9335174029561080225960),(1670,1139544311555612853),(1671,7627107077052457967525339045756980),(1672,13429788193594314154028),(1673,1139543762806513837),(1674,1010270902270517682980094640178),(1675,7261399777570449922909246547361830),(1676,1612345848116297801),(1677,8929061901823508865193),(1678,75264524651099022461124785),(1679,11142112670088899674129),(1680,11806461178466844139537),(1681,13355924648408021164079),(1682,15532622434706970304559),(1683,76171514199768709255757993),(1684,1121515068699803817),(1685,6899906540717217251478),(1686,9187550532425552830630),(1687,9003105606937009897652),(1688,38689094508322055384326161),(1689,16107184253),(1690,1121530462466654360),(1691,9187523501482879549592),(1692,8781492448434943303822),(1693,76473745663672971553325268),(1694,1139543211104600221),(1695,9335174024610325127337),(1696,1121529914053157045),(1697,1824007880823758854),(1698,136905507012789),(1699,1080995317913796655),(1700,98967926169768),(1701,108203104088588605979025455),(1702,1139544862251368629),(1703,7785102518687781052478),(1704,8855491099955487432747),(1705,12282282137),(1706,1080963428250927248),(1707,100617193595030),(1708,76473745663670770852094105),(1709,1139547611298709656),(1710,1139547609285173400),(1712,122607828869289),(1713,122608500007081),(1714,128108071411881),(1715,1121529364297031849),(1716,12550750365),(1717,21270183533375662950482306749323419710),(1718,9003105606939157668054),(1719,1139547611231600792),(1720,76473450479738993033724076),(1721,8486502191235264340118),(1722,1053939631262097546),(1723,133603213631638),(1724,8191345281055679791179),(1725,9298212957725321977899),(1726,1053945129424298158),(1727,42041865998561619303600773720333279406),(1728,8633778846318163615771),(1729,9335174031210079535255),(1730,74961592138866218084008086),(1731,8929224049003152761015),(1732,316949224232528776009641082936),(1733,73451099055230870277775534),(1736,1080970025589129360),(1737,38689795660254834403434513),(1738,623997044361407791257596911796),(1739,316950433269073898224575283262),(1740,8781690634856765464745),(1741,1058448728246075526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2571237,get4 s2571237 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2571237 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2c3ec81370591 0x4f40ef81d103ce 0x79c6ac8d6e83cf 0x12720e8c2af03a2) (w 0x3c43bc41e78956 0x1f84467872a855f 0x1f2a164c7df0fba 0xc2e20b8b13065e)) (q (w 0x237a1a7c52d17f1 0x3c43e54389876e 0x88c3c244218ee2 0x11fe0e884238636) (w 0x14ce5fc871f1025 0x14e60af85611119 0x27f415282db0261 0x7ce0f881b303e6))) (q (q (w 0x30ea2a9cc6505c5 0x1e940f9855302d2 0x16e46b541f381ba 0x1f843ed87d912fa) (w 0x233c10381f30fba 0x7ce09d8c21026e 0xc6a2a9c0dd0f49 0x1f7c0e8878503e6)) (q (w 0x14b42dc853283e7 0x1f743ed87d90fae 0x14ce1038c210fc2 0x2e640878971110d) (w 0x1e9453f82e105be 0x1e1418d821d029a 0x1f5c37e834e8b7b 0x20543f087db0fb2)))) (q (q (q (w 0x11fc29985bd01ba 0x74418d820703e6 0x158c28041f38fbe 0x12dc0f9834f82d6) (w 0x7ce0e8878508fe 0x7ca23fc1b5118d 0x7ce0e8878516f2 0x1e12000c00104b1)) (q (w 0x7440f98259912e 0x14ce2b0852283e7 0xa9a2dec87f0f09 0x1e142de8263175a) (w 0x7ce18d81d103e6 0x9ac2ae88d51361 0x1e122dec9b50c46 0x1fec3ed468d9826))) (q (q (w 0x167a391c13d0e3f 0x91c1e388e70e62 0xaa46b985b9100a 0x1f743ed87df0fc2) (w 0x4f406a87230e96 0x3842f3473183e6 0x193c404807d0bd2 0xedc47387070e02)) (q (w 0x187630e873081c3 0x3546188d2b0551 0x130230ec61d03e6 0x137c070464f8db6) (w 0x1b6e30e855281c3 0x1f642968b2717f1 0x1b6c40a86fd0fc2 0x2d0236dc7db0fae))))) (q (q (q (q (w 0x1b6c3ef470181e2 0x1b6c5bc87308db7 0x1c1c5bc81128e0f 0x44e36d861d03e6) (w 0x44a30ec1491a35 0x4643ee4113826e 0x270409e87d90ede 0x1f6c3f087850226)) (q (w 0x158c6cc8bee8233 0x270425b8119069e 0xbd416441198226 0x1b6e3f0876f0f4a) (w 0x35f406b80cf1775 0x9ac2b18d7711aa 0x1e92383c9c10c46 0x1f843ed83b98772))) (q (q (w 0x1e144e0813d0e46 0x7cc08981190e0e 0x44e09b8113170e 0xc9a08cc8711075) (w 0x88c5f7470794da 0x44e08987de8e63 0x1b4446784c90f91 0x166c02487110932)) (q (w 0x256c0048a651262 0x8411b8189078e 0x2f1c15688dd1ae6 0x1f6425580d50596) (w 0x1f742dc87d7136a 0x4dc3f081f30226 0x3ac1e38d788093 0x6743528ab90a22)))) (q (q (q (w 0x249430f86490956 0x11e40c280dd132e 0x16e417a86db0e56 0x1f5c3ee876f01ba) (w 0x1e1409b87a50fc2 0x27d43ef80490226 0x241c3e440498226 0x21ac4e3824701e2)) (q (w 0x1dbc3ec82f5033a 0x1e1425987a50fc2 0x44c2de81f3136a 0x44c4fa81370092) (w 0x1e12024c1131826 0x7ce6c3811383a2 0x7ce0f98d8b0c45 0x7ce0f9890111b9))) (q (q (w 0xb845cc81230549 0x8741118c7714fe 0xa960f980490636 0x253c23f82230a71) (w 0xa9602481f3054a 0x9ac63681f9054d 0x7cc44b82a50c46 0x1d2c4028d9283e7)) (q (w 0x1e142a9813d0fb6 0x1dfc46f41f983e6 0x11fe60f814c854b 0x154a0e0c1c103fd) (w 0x201441241f383e6 0xc6c11482070e96 0x7ce3ed81f903e6 0x3545e28901106d)))))) (q (q (q (q (q (w 0x1e140f9804903a2 0x44a0e8c1f31826 0x1240e889c11afe 0x1c8c302874a8093) (w 0x37430f8871027a 0x12416087850f4a 0x7445c381d10972 0x31fa024c1d113ea)) (q (w 0x7c416f411384d2 0x57c51141d1854e 0x7e6163880a83e7 0x1aa2114c4070b5d) (w 0x6b44af42c193f6 0x2b14170449985c6 0x14e66628d0e8993 0x1d4a2dec48b08e1))) (q (q (w 0xf9c2da4605826a 0x1b545d746a584da 0x1b6e1838d308dab 0xfbc19183fb1849) (w 0x1ffe1e88d028e7b 0xc9a39ec73d1725 0x89c0f9480b934e 0x204e5198b9283e7)) (q (w 0xdd2412ca1b1ae1 0x57c0ff482f871a 0x95a41bc55d044e 0x15c4264804f000e) (w 0x223632f84c890ab 0x227e17180470ced 0x317a463c2890c25 0x10044d048d5813e)))) (q (q (q (w 0x253e2558b62924f 0x21524afc96f0921 0x145c5489f913e 0x2a6054812092e3) (w 0x95a4cac26905c1 0x2e52088c0070222 0xd5c19f4257819e 0x281e1078572934f)) (q (w 0x22511cb270ae5 0xfec0264945928a 0x29b60668b02944f 0x216a335c19d0cd5) (w 0x283a42dc2fb0b72 0x2ec43fc4a0f8436 0x29be2758aa08ff3 0x13ac65181871865))) (q (q (w 0x92c4774a7b993a 0x2e2e29e89e49607 0x1f5247fc8ff0f21 0x6c21442af855e) (w 0x189c3f94b95803e 0x3743964b998c4a 0x10a45ca833e975b 0x1f6219fc0d50cee)) (q (w 0x3745544bad975a 0x2ec609a874a9553 0x2c07882f51631 0xb3c49d4bbb86d2) (w 0x1b44394850f1682 0x32ac41988150dde 0x2c296862701ba 0x18c42b42cf86d2))))) (q (q (q (q (w 0x3743fa8a0a978b 0x6745dd47f58016 0xc8419184909417 0x1f3433587489777) (w 0x156c4d083c7175a 0x125423c8135147a 0x304c3c288611776 0x1162335c2ed094e)) (q (w 0x67467e85111406 0x234c365868706d2 0x19ac3da4a038016 0x19ae24a81371482) (w 0x1fc451f8d4f1341 0x1f545dd80dd08f2 0x26d433584a710c2 0x19ae24a8137094e))) (q (q (w 0x23ae005815711d5 0x2954258839712bd 0x1cee1c9873a92bf 0x2eb60058c050fb1) (w 0x30161c9839713c5 0x301e1c68cfb0e75 0x30963dd82cf0f71 0x317e3ec852d0fb5)) (q (w 0x3c43fa4c658c16 0xb3c3ed4c7785ea 0x1f2433584790fb2 0x1e540ac88ba859f) (w 0x2cc40a2832d1a86 0x3ac253833f0fae 0x1ed219fc5350b7e 0x18243ed833f14fa)))) (q (q (q (w 0x187c34f87f50c16 0x1cd436f899710ee 0x1ed219fc00b01ba 0x2e6419f853585da) (w 0x11e45dd895f0fbe 0xa7a167c2cf0cd6 0xb3a19fc2b902a6 0xb3e3e48495026e)) (q (w 0x3744cb887713a5 0xb3c23c85350016 0x24ec5018728859f 0x1fd65c387848b7f) (w 0xb3c31386290f75 0x4dc24a42cf8cd6 0x16aa167c2cf0cd7 0x1f82262c5f1098a))) (q (q (w 0x4cc24a42cf859e 0xb3c5dd840108a2 0x265c43b8c6494fb 0x16fc3ec4b318016) (w 0x1f243fa85350fb6 0x11e44af8a7d12fe 0xb3c20084910726 0x116442e8cfc8b7f)) (q (w 0x16ac2d683c7048e 0x280c39486090b6e 0x1ed43ec82ed06d2 0x304c3c288610016) (w 0xbb4598485d8966 0x217461280dd08f2 0x1f2423c85bf10c2 0x2aa415a825a8b7f))))))) (q (q (q (q (q (q (w 0x217c34f8219042a 0x3744cb861f14b2 0x14940c9800b05da 0x1e1242ec5930ac2) (w 0x1d7c06e885d127e 0x1f6c00582ed0886 0x16fc43087b5136a 0x12441cb838d14fa)) (q (w 0xb3e33582cf0802 0x26122dfc52d1245 0x129c167466b86d2 0x3545c742cf8fc2) (w 0x1eea42eca6d084e 0x1f62453c8a712f6 0x25fe23c897b8e5a 0xf1c501c8ad0f92))) (q (q (w 0x1f64380876e94b3 0x374380c9970d9a 0x29f64568a6d8016 0x67407882eb1631) (w 0x2c3ec876f1932 0x29f653e87c89663 0x29f2612c0f10edd 0x22b44bf4a7d88f2)) (q (w 0x123c2468707078e 0xb3c53e87c901ba 0xf1c06e8a028e0f 0xb2c38384b310ba) (w 0x25fe1168b548e0f 0x2832383c4a70e0d 0xc541418087056e 0x1a7c0e2811b1666)))) (q (q (q (w 0x271c39786570d9a 0xbac4cb861f0d12 0x1f7c3da876f01e2 0x2c06e859308f2) (w 0x21c4da88a6810f 0x156452940878e0e 0x201429c411b8a7a 0xb9c103811b0fb6)) (q (w 0x17f406e83150632 0x4cc3af42838fbe 0x1c741418539858e 0x270430f88150d3e) (w 0x22b438380dd0b26 0x123419387b50fbe 0x21c00582cf091e 0xe5c52e8492810f))) (q (q (w 0x21a141ca550962 0x2bca043c7c9094e 0x279c3b746578642 0x21a383c00b01ba) (w 0x2ee2043c2cf0cc2 0xb3c4fa84b314ba 0x280e4628a6c93cf 0x132e21284cb10b9)) (q (w 0x279c23c8a030f91 0x279e09b808690bb 0x311418d485d90ba 0xb3c42e85cf1407) (w 0x132c4d0485d810e 0xf1c4bd87c88997 0x11e446284cb141b 0x188c42e82cb01ba))))) (q (q (q (q (w 0x2e743c244cb8cae 0x132e4f384ca90bb 0x1c1a4f3c2310b21 0x26841e387c9118a) (w 0x11e44da86570506 0x21c09b82cf0996 0x21e1678661094e 0x1e14265cb310f69)) (q (w 0x301252ac4791826 0x1f22536c6570506 0x10042498a6d14aa 0x2e9252ac2cf010e) (w 0x16dc3c285ab033a 0x20644928c13078e 0x326406e89970e5a 0x1d7c163800b0fb2))) (q (q (w 0x11e43ef87b5087a 0x22b42478087085a 0x29d43e482cf14aa 0x21c1678a55091e) (w 0x37423c870094ab 0x295445387018016 0x2084382868894fb 0x1f5c07882eb078e)) (q (w 0x1ed43b787db0e0e 0x2c45380dd0fbe 0x10b423c8a7d0506 0x1f2404382cf14aa) (w 0x91c41a87948e0b 0x31c42d780ad01aa 0x1cb440c83c70b6e 0x2c3ec80dd08f2)))) (q (q (q (w 0x1f7c3af82c714fb 0x30346c487d695e7 0x10f43af82c715e6 0x1f7c3da87db148a) (w 0x229c043842d01ba 0xb3c382848f14aa 0x10f625387c90016 0x5dc0a6823109fd)) (q (w 0x1bbc2e78923148e 0xbcc17786cf1772 0xe5c0788b191682 0x1dbc42e8c9906f6) (w 0x1ff43ec86570926 0x17f423c8c130f0a 0xb3c21e80870802 0x84a177c00b0ace))) (q (q (w 0x124c228873b0456 0x100417786210cae 0x1e52177c43d010e 0x1f7c0248a7d0576) (w 0x152c4f346cf8016 0x10f409b82ee8e0b 0xbbc462870085df 0x1d7c25386ce8e03)) (q (w 0x1c04522848f0882 0x21c21682ef118a 0x29b2177c2cf087a 0x3462220ca75091e) (w 0x1b7c2d5844f0952 0x1cd42db83f30e3a 0xdec1e38821102a 0x124c38387d7100a)))))) (q (q (q (q (q (w 0x3742c984790506 0x1f7c200842d0bfa 0xbbc22087db118a 0xfce00582cf010e) (w 0x1bf4308852b1445 0x201441088150b6e 0xfcc5228c0d0fae 0x1f7c22088c50fb6)) (q (w 0x21c21680dd05de 0x1f2400582cf087a 0xfce2008bb885df 0x21c17782cf0b8e) (w 0xbbc21f82cf148a 0x2c3974087810e 0x1fdc31687be859f 0x1df439642ef9146))) (q (q (w 0x263c13589ae887b 0x113e1838cb08883 0x1b3e0058307127d 0x1c062fc84f711b9) (w 0x1c1e3a681570e81 0x2542397c4a71825 0x40458b474184ce 0xc9c1fe82288efb)) (q (w 0x19c600586708453 0x1d06171874105c1 0x258a40ac16d16a1 0x22451c16f01ae) (w 0x2b6c02580ff81fe 0xe4c5b748a798da 0x25bc2ae8bbb0922 0x1ea246eca3f0966)))) (q (q (q (w 0x1dec52c443d887a 0xf1c46e843d0882 0x21c23c82ef0d4e 0xbbe51f84b312de) (w 0x25ea21ec0870f49 0x1b6c3a5444190c2 0x16445a2800b16e6 0xf1c4d085ab0bde)) (q (w 0x21842598b690882 0x11e43bd87850f6a 0xe5c1c98bbb0e5e 0x28fc259896f0922) (w 0xbbe25382ef087a 0xbbc220c26b0515 0x91c40842ef887a 0x26842da885916e6))) (q (q (w 0x1e544bd83c70e6a 0x2c25987b50fae 0x204650082a88d4f 0x125409b82ef0f91) (w 0x158c0b18d2c85df 0x40407f877c91bb 0x40662f87e081ff 0x2f123bec8a3114d)) (q (w 0x1f6c3a583690efe 0x64c451c00b0fb2 0x3ec09a82e30816 0x1df43bd87a50f0a) (w 0x20444b9477d8f4a 0x309c3be481184d6 0x1f241778495010e 0x228a3bec495026e))))) (q (q (q (q (w 0x2cda451c7db0ff6 0x3ec5e748a781f6 0x254607f893f894e 0x21e04384950f4a) (w 0x1df404385651479 0x81c022408785de 0xe5c1c68892808b 0x1df615b896085df)) (q (w 0x229a449c3fd124d 0x16a4293899d172a 0x4cc22889a105c2 0xe5c1c6889301f6) (w 0x10f424a88930922 0x129c043895f1776 0xff42038cb68b53 0x25861848008924f))) (q (q (w 0x229e07d88a70262 0x258e3f281570f35 0x1740f781eb041e 0x35a40c981b9114e) (w 0x2c30f88710f0a 0x263e430877b0f6a 0x26be4d085a30be9 0xbbc24a89b5131d)) (q (w 0x257c4498491087a 0x1f82177c0871776 0x4dc177498f9a66 0x301a177c4a7092a) (w 0x366c29349e78ab2 0x35dc4d78afb01ae 0x204428e8c6c935f 0xe5c5dd8623135e)))) (q (q (q (w 0xbbc4938491071a 0x16a604385a912be 0x149463781131b35 0xe5c1c685a90c42) (w 0x21c21e89270922 0x2c39a408785de 0x1a140568a7685df 0xf1c30f8c710b6a)) (q (w 0x124600584790e5a 0x1f6a2d4c00b1411 0x1fd4005861f93e2 0x28fc3da87df094e) (w 0x11e435347358f2a 0x157431087c9115a 0x124c1c986571016 0x1cd404384b314ba))) (q (q (w 0xf1c4d58d888d4f 0x1f5c43e87db12f6 0x129c00588ad0fbe 0x1cd435386570f92) (w 0x21a353c89508f2 0x55c3be42838506 0x20c43eb88050d36 0x22b43ed87df056e)) (q (w 0x124c3c28a6d0f2a 0xa0c043889316f2 0xc6234dc6570d4e 0x129c34d4045808a) (w 0x187c3ef469b8f6a 0x2e1c3c289f50016 0x12443ec461f8f2a 0x22b424782b70f92)))))))) (q (q (q (q (q (q (q (w 0x1a6c3ef84b3010e 0x229a248c7950c3e 0x188c4ce867b1472 0x3ec17182e114f2) (w 0x21c34d843d0922 0x1dea248c4a70f6a 0x10f434d849112a2 0x114450689a08923)) (q (w 0x304c449813b118a 0x187e2488479170e 0x4f409183a11145 0x1f6439683c71086) (w 0x1e1431184790f92 0xc6a33dc9f5118a 0x4ec33d469b964a 0x187c043843d0922))) (q (q (w 0x15946578a028cf7 0x19ec04386230966 0x195c21e84910c3e 0xb7c2d286108c3f) (w 0x25da28ec51d0a26 0x3843a5467b8016 0x1f5c3ed875f0e46 0x18c446287df027a)) (q (w 0x3864da8b79027a 0x29745dc85b70276 0xa0c5bc87850a3a 0x124421e86230c3e) (w 0x129c2488137010e 0xb7c0fa831a8507 0x195c22889a10b4e 0x304c436869b14ba)))) (q (q (q (w 0x124421e8623170e 0xa0e14187c7010e 0x2ee42db80e10f09 0x157c5bc851d14ba) (w 0x1244311813b0506 0x4dc253843d010e 0x10041d240e18922 0xa0c2e38bb88507)) (q (w 0x384684808701c2 0x12c6364087810e 0x110421e404b95b6 0x2c2094087810e) (w 0xa0e005845c81c3 0x11621d2c00b08b5 0x2c20b44138016 0x10660058418882f))) (q (q (w 0x117a20ac00b0829 0x2c1d5443d8016 0xeb600583ac8757 0xeba1d4c00b0751) (w 0x2c40343af8016 0x116600589748883 0x268a22dc00b1069 0x2c40c445d8016)) (q (w 0x1246005899688bf 0x1cda28ec00b1065 0x2c4c6461f8016 0x1c8e005899e8d4f) (w 0x218a39ac00b1441 0x2c53047378016 0xc0e00583028feb 0x27fa403c00b1665))))) (q (q (q (q (w 0x2c40f480b8016 0x20660058ab89023 0x215a40fc00b1041 0x2c39948218016) (w 0x1cae005872a8e67 0x32ea344c00b0d11 0x2c65548338016 0x210e005886a906b)) (q (w 0x33c242bc00b12f9 0x2c5e048638016 0x11ae005846a90d7 0x271a449c00b12f1) (w 0x2c4f848a38016 0x249e0058cec914f 0xb224a8c00b1b2d 0x2c18542c98016))) (q (q (w 0x1c2600587088617 0x1b6a024c00b0091 0x2c41346db8016 0x2e0058a8c904f) (w 0x10524afc6c5082d 0x532323c61b0c8e 0x740ba497584c6 0xb4c2ff8c0a92ef)) (q (w 0x20ec336885f124a 0xd422ffc4ab033a 0x25e62bb8575039e 0x208200dc01b12e1) (w 0x1e124b8c369033a 0x113c103897b97de 0x30a42fa4317862e 0x26f44b684d692fb)))) (q (q (q (w 0x12dc26d498d89e6 0x26765e484fc932f 0x2d6a12bc4a304ad 0x30a431c499f8aba) (w 0x5ee0bd81e89347 0x27224c3c55b130d 0x7644c349ab8ba2 0x1440949af93d6)) (q (w 0x271e0c183509027 0x5c20aec17b02b9 0x272c156417190e2 0x110c21485f906ae) (w 0x4245a1417b8426 0x272e66d860a86af 0x27c62b081b5123d 0x2a4ffc19d0e45))) (q (q (w 0x5a4562400b8c5a 0x532500c2ad0552 0x280e0d98b1b123e 0x190c356c6ad0755) (w 0xe24591850c9413 0x237c43989b2941b 0x26ce0b584da90e7 0x254a510c16d1875)) (q (w 0x264415649538b72 0x34c08284a718de 0x360c56b86609447 0x19ee1e8867a9473) (w 0x26ee310816f1375 0x29561e383d10c05 0x1f0252cc61110c1 0x12ac3e484a718f6)))))) (q (q (q (q (q (w 0x18543ec847910ea 0x12d43ee81d3071e 0x17442e3814d064e 0x137427b8a590ba6) (w 0x27ac2c488670fae 0x218445686210b1a 0x16263da862f0fb6 0x16244308adf1159)) (q (w 0xefc1de88648b13 0xcbc26c87d690cb 0x1f224f5c6210652 0x160c2f94a61894a) (w 0x16243da862f0fb6 0x285c3694a6d915a 0x12943e087c91932 0x13443eb84ab094e))) (q (q (w 0xc9c3ee84b706a6 0x160c53685d10b8e 0x14ac45686210762 0x1f6c29e87d90a92) (w 0x21842c487b50c5e 0x285e51487d68b07 0x163c0c384d3187a 0x5343ee84b709ee)) (q (w 0x1f6431085d30b8e 0x12943e484a70f82 0x18bc3ed80db1ab6 0x2c740a64a6d894e) (w 0x29b253bcaa3157e 0x1d7c2c1853d0a56 0x1f6c2a5854914ee 0x21842c487b50c5e)))) (q (q (q (w 0xf4421e4583915a 0x240e25589028b13 0x1ed2536c5830c45 0x1f7253bc7db0c5e) (w 0x6743eb850d0956 0x218253cc7a50fb2 0x94c3d54a7d8c2a 0x2ae62c189f4951b)) (q (w 0x2b6e3e68cfd1b01 0x218454f848f0995 0x132e23c87c9115a 0x19400783d50c79) (w 0x20ec0f480e113ae 0x1bb443886c10dbe 0x186c0ce8a790de6 0x29dc2b388ad0bc2))) (q (q (w 0x1f643ee84ab0596 0x35b21eac7d7065e 0x1f2451487dd0b8e 0x1f04456842d10c2) (w 0x6fc02781108c7b 0x171c3068a888223 0x275e2f988ac8c1b 0x21842c1860d0be5)) (q (w 0x183653b8559115a 0x15640a381110ae1 0x29e62c18a770aba 0x2a260a681d30ae1) (w 0x2ffc4eb85c714f2 0x29e630688ad10c2 0x1e941ea85c713ad 0x18342c8820714f2))))) (q (q (q (q (w 0xd7421f87c10c7a 0x218419083230682 0x1f5c5ef88ad085a 0x1e142ac87d90ab6) (w 0xd0653b8a6d0aba 0x21d4307857913ad 0x2a521eaca7710c2 0xf5431e8a9f0996)) (q (w 0x1f5c5ef88ad10c2 0x1e142ac87d90ab6 0xf563d28a770aba 0x164412388410f29) (w 0x1f742a48c970e1a 0x17442e385ef064e 0x21843d283d50b6e 0x1f642ad87d7115a))) (q (q (w 0x29b42ae87850ab2 0x1a8a1eac34114ee 0x13040cf8067065a 0x21c436f81e903da) (w 0x24a437986ed079a 0x12ac30d83690a16 0xcb44c087c8865b 0xdec2ac87d904aa)) (q (w 0x156c3eb8157040e 0xcb653b855d0f0a 0x7b426083a30a15 0x1c3c438881d0dde) (w 0x55c196859d0e26 0x15743c288410f2a 0x156c3eb84ab0c36 0x81c53b85590fb2)))) (q (q (q (w 0xdee43a8614865b 0x1bbc28583690f92 0xcb4123859d0e1e 0x1f742a484ab0b22) (w 0x17442e385ef064e 0x1f5c45688610b6e 0x29b42ac87d90ab6 0xcb61ea834114ee)) (q (w 0xe8e53b857f13ad 0xc9c31e8401144d 0xcb452c8549153e 0x22b443085830682) (w 0x1f642ad87d717be 0xcb653b8a6d0ab2 0x22b42c885ef0c21 0x2184196852b14ee))) (q (q (w 0x55c129870a8683 0x206c3ca43d58c36 0x1e143d2819d07aa 0x1f5c3ee84ab040e) (w 0x21c431881ea8997 0x91c5a2859d0e26 0x18361038a770c36 0xf1c3e0843f1239)) (q (w 0x166c34983630f92 0x23d436f851116c6 0x7a4336866f124a 0x1834420879502ae) (w 0x186c2ae87850b06 0x12ac2e985b7040e 0xd041d185c70fba 0x156c3eb88ad10c2))))))) (q (q (q (q (q (q (w 0x29dc53685590fb2 0x18340c98ab48c1b 0x1f642db85c70996 0x29dc2ad855d0ab2) (w 0x29b41a083a30ba6 0x1f02265c861115a 0x53c19782ad01aa 0x214c31881ed075e)) (q (w 0x1674389870f10e2 0x132c4208247168a 0x1f74255860d0a0e 0xe8c2db85d30b8e) (w 0x1e141968341040e 0x15642ae87d70fb2 0x218430d8a6d0ab6 0x29b2196ca77115a))) (q (q (w 0xd061968a770b02 0x1f5c3ee88730f91 0x21845fe896b10ca 0xe8e1d88a77115a) (w 0x18f4265ca6f0fad 0x1abc492850b0952 0xec43e483690756 0x21841de8a750fb2)) (q (w 0x1f041d1857b0a56 0xd044568a9d0876 0xcb453b842d0ffa 0xef41fd8a75009a) (w 0x29dc4308583153a 0x18521a0c32d0ffa 0x21841a083c1072a 0xd0619683590ffa)))) (q (q (q (w 0x14ac2bd8a290995 0x1f6421d87c1085a 0xef453a804d0f92 0x16ac3ee85830ffa) (w 0xcb454e83fb0806 0x25a443088ad14ee 0x29dc430832d153a 0xe8c55c84b28747)) (q (w 0x18c41d1c3bd14ea 0xcb453b88610682 0xcb41d188608683 0x2ab40a643a394ee) (w 0x21842c38221044e 0x162a265ca77115a 0xf041ca84cb04f2 0xd043c2855d0746))) (q (q (w 0x29dc19687fd06b2 0x188a13cc861115a 0x2ce447f432d97be 0x136c19483ae8683) (w 0x132e12986468747 0x20822bdc4c30965 0x55c5be458780c6 0x1f643eb82b50956)) (q (w 0x35430d875f0f2a 0x290c2138329015a 0x304c3c28279084a 0x160c311855b136a) (w 0x11e45a0460d94ee 0xf1c30687c08c7b 0x30d44d0460d87a2 0x191e13c858313ea))))) (q (q (q (q (w 0x29dc30687b1115a 0x17c2306c3d1078e 0x1c2e4e486af9856 0x1f742e3832d0b55) (w 0x22b4196c8610b06 0x18361e38a770c1a 0x160c4da8b0f0099 0x14f4026470d90c2)) (q (w 0x2a9443a404d8a92 0x218413c870d1037 0x219613c85f88e1b 0x1834456870d0f91) (w 0x532306ca77078e 0x9e44eb85d3157e 0x1c36430854b115a 0x160c38685790c45))) (q (q (w 0x13d41bd470d94ee 0x22b21bdc861115a 0x18c43c2486590ca 0x1c341bd886490e7) (w 0x292c1f4437b94ee 0x183c47fc5d10e1b 0x9e4430858312d6 0x219427584f506f6)) (q (w 0x1c32307c8ad14ee 0x13ac30783fd0cc2 0x21842c1886509ea 0xdec4568a7704f2) (w 0x5341fe8ab08c1f 0x218427a84f7064e 0x24a2386c8ad14ee 0x1f741b484ab12ae)))) (q (q (q (w 0x21844568279114a 0xc9c19a83e890cb 0x1f5c4d5855b09a2 0x1c3445284b710ca) (w 0x152c2a4853d0fb2 0x9e4430860f0a56 0x1f24456860d14ee 0x2ae453b433586f6)) (q (w 0x2e2c1c68a7c87d3 0x134643085590a42 0x1f042db893d1205 0x29f423c86470d4e) (w 0x13443ec83690956 0x1f5c3e4860d04f2 0xcb42c983e9096a 0x29dc1bd88ad066a))) (q (q (w 0xcbc38587c089a3 0x16dc37686df0976 0x2194494850b09ba 0x14f43ec83690956) (w 0xfa43eb84d10a56 0xdec3e48335065a 0x9e44308583115a 0x18ca13cc60d14ee)) (q (w 0x4440de432d8072 0xaa404f81308223 0x32c003800500ee 0x6f60848498813f) (w 0x1dba19ac3d10831 0x9e43da87a50e4e 0xfa629e8bf286f7 0x12662ae82211255)))))) (q (q (q (q (q (w 0x13462a589e70c29 0x187a2c1c15f17e1 0x11f463b460d919a 0x183e10d85a888fb) (w 0x14045388bd109a5 0x1b1420c45018c42 0x1a9e23c83a48c8f 0x1242376c20f19cd)) (q (w 0x9e4167470d977e 0x21961b48a0890c3 0x17e2456c8530c3d 0x187a481c2ad1592) (w 0x156c2c7491d92ba 0x7c19e492989de 0x24ae109844a867b 0x337249ec6ef0c3d))) (q (q (w 0x34d24aec52d0c4e 0x25a62e386611546 0x27a4050846907d5 0x11a613382e10b6a) (w 0x7fa4d5c1d918a1 0x319a4bbc20112ee 0x28c13a49d78326 0x976045825c93cf)) (q (w 0x1160da85610089 0x20ba504c9890299 0xa2423f4a2788ce 0x2f92514c1a917ca) (w 0x1842525c14b0ba6 0xd4c19e4a599312 0x58c494820309aa 0x80a19ec55d09de)))) (q (q (q (w 0xa4467944d59442 0x17643fe89bc94db 0x21340a4853d0c2a 0x29d625b84b509de) (w 0x16ba53bc2bb08bd 0x524133874114d2 0xda448e4a69943a 0x29e654e8590923b)) (q (w 0xff423280a107d5 0x52c2ac836087d7 0xf4438d4a7d84ce 0x1b4a38dc7930f32) (w 0xecc35446d3915a 0xcbc20b43b3876a 0x81448f8174876b 0xc3c17588609573))) (q (q (w 0xcbc4af851c90c3 0x2b265b1879292bf 0x19424e5c2ed1395 0x144217ec2fd05fe) (w 0xe1c29b42ff927a 0x14de0dc82e2870f 0x22ea49ecc5f17f1 0x207460d48bb8822)) (q (w 0x1c8e129872295bf 0x1472579c20f03d1 0x89c5b54afb8c4e 0x2c5e1ae84fc961f) (w 0x272c30383f90b81 0x170666c872905da 0x15d258cc19d10d5 0x256c53946ad8d5a))))) (q (q (q (q (w 0x2082598c007021e 0x6e448c48218326 0xc8c1ae8b1e9667 0x97c1358b2b09fa) (w 0x20dc66a89f289fb 0x1584294483784be 0x22f645e87d68a53 0x1f743e0849d0f91)) (q (w 0xcd61978334893b 0x2b12306c60d0aed 0xef42c849f381a2 0x39c4a580310a92) (w 0x20da018c19106be 0x156c30c40e78366 0x1f4442587cc877b 0x1f4642587728c33))) (q (q (w 0x1e243c381e70f05 0x1d1a0f3c78d0f02 0x24623a3c74d12be 0x13dc0a689f3035a) (w 0x1e06135825f1656 0x1d1a3c1c4a510a9 0x339443881eb00c6 0x126c3c181e717aa)) (q (w 0xb8c0c981b914ea 0x10b401882070472 0x13dc55f82790be6 0x4243c081bd1582) (w 0x9ac12380e701aa 0x27cc00182a3015a 0x9e45ea851c8063 0x1f6c0808a0681cf)))) (q (q (q (w 0x6f20f3c2790f6a 0xc3118565131a 0xc409584b701aa 0x223413582a313e6) (w 0x1d1e4f981090006 0x18662cf83d10c31 0x30f2185c6c50615 0x2ccc3a3478189ba)) (q (w 0xffc1f7474793e6 0x7f40c684fc87ff 0x9ac59580731002 0x6cc01882a304be) (w 0xffc2fa403193e6 0x24143da47839616 0x1e263bf87da8f0f 0x32141568c831a01))) (q (q (w 0x1d1c12f826b029a 0x1f2433d87c08f1b 0x49c54748378fba 0x21566b1814c9097) (w 0x14ca482c84b04be 0x24146604533836a 0x18845338086920b 0x16ac23086fa9233)) (q (w 0x88c2c1446192de 0x2fe467186fc9297 0x27ce13182a8931b 0x1842503c2631981) (w 0x24f43ef4a759986 0xaa40f88d01183a 0x20d4466812b055a 0x1f5c25a8a750fc2))))))))) (q (q (q (q (q (q (q (q (w 0x81c50387db0c42 0x281e09588d0927b 0x53444b831b127a 0x24143d28c311296) (w 0x22ac103898c927b 0x1f6c631831b0fbe 0x234444b82890fae 0x252c0a6812b0552)) (q (w 0x24143d2893d0a56 0x2b9459748ab9862 0x53c437493d830e 0x18c3b782ad01e2) (w 0x1d2c3fd81370256 0x37425287c9027a 0x22ac3c287db0f4a 0x1744249486f920a))) (q (q (w 0x33ec5778615071a 0x25c417a87d90fc2 0x1f243bf876f00c6 0x37431084a5026e) (w 0x8bc3a581d9040e 0x1e9442a87850636 0x252e3ed88ab120a 0x252c43782471981)) (q (w 0x20da437c855178e 0x1dbc06e80f108fa 0x233c3d287e10f92 0xf0241bc9051152) (w 0x294c2c686150e76 0x4f409b88370a96 0x8c431084a7094a 0x27aa39dc86f10aa)))) (q (q (q (w 0xeb40f684dd029e 0x1d2c3bf806311ce 0x1ad4466813d0ff6 0x339428e861f10e2) (w 0x1e943e087db01ba 0x1e14253873b118a 0x1cee43789051156 0x1f643f08a0b0edd)) (q (w 0x4dc46787a50f92 0x215648288ab0f0a 0x1f643e08a170fb9 0x14ac2c289c50f92) (w 0x231c30884b70cae 0xaa4610828904c6 0x2b040958137094e 0x84c31088550636))) (q (q (w 0x300a42ac73b1156 0x2cfa473c73b1986 0x161418d494b8292 0x18e42f984b50376) (w 0x330c0a586211296 0x239c2538137106e 0x1cec455890510aa 0x215642e87a48b0b)) (q (w 0x124a2c2c4a50b09 0x150c69a8c730946 0x36443088613027e 0x23144c785d31496) (w 0x161439d88ab0426 0x239e1db83ac90bb 0x23e24a5c34b138d 0x158c526800303b6))))) (q (q (q (q (w 0x232c22548f982d6 0x156c31c8aa70806 0x25c605a84169197 0x7024c6ca211055) (w 0x1fea4e3c14d02be 0x171c5924a0b827a 0x8be117831a942f 0x2b2c6a28bf5054d)) (q (w 0x22a40244a7584c6 0x2cde1238a54963f 0x210259cc13f1b21 0x97c4828d7d1382) (w 0x1d1c1564b3f8636 0x89c19e4b43854e 0x2d160a58ab4867b 0x33d2087c10f1329))) (q (q (w 0x1d3a5a8c3230ba2 0x83c10687ed14f2 0x2d6e184813094f3 0x7ca42ec85d04f1) (w 0x171c2d541f38aba 0x28ae2528a2a96df 0x29f22afc55f14b5 0x24642304a5b8aba)) (q (w 0x23862ad88e088c3 0x2aa212bc00504ad 0x18bc22749198c52 0x20562b18814889f) (w 0x2d32416c30d1059 0x12c4b04a7d894a 0x2aa62b18b6092c3 0x1c9a312c62512a5)))) (q (q (q (w 0xc1c579472781ba 0x14ce4d5853292a7 0x3012380caa70e01 0x37443049ab8642) (w 0x272e06e89ca90c3 0x26424a8c62712a1 0x18ac4134991894e 0x227e084889e904f)) (q (w 0x280a18bc62f062d 0xc1c682462f8212 0x29e61038a789407 0x1df247fc5ef11fd) (w 0xc1c0b8462d8c5a 0xc1e0da8a2882e3 0x15742a08845133d 0x8c2fc477d8356))) (q (q (w 0x13cc0b382ad09ae 0x6d42b0820089af 0x85e0a38216908b 0x2e2a475c30d11d5) (w 0x18a44e54a298ab2 0x264608289908c53 0x29ea44fc4a5113d 0x33c40949cb8ab6)) (q (w 0x18be039862e9027 0x23fa064c0c902f5 0x3045e6417b8b8e 0x1d40b081fc91ff) (w 0x184c1f585ae82c3 0xe5c5f043eb85c2 0x171c27883270c26 0x143c47d81ee94f7)))))) (q (q (q (q (q (w 0x18542a586fe95e7 0x2c7c3118bdf1a1a 0x225c4204b4d8b0a 0x53418d88c716c3) (w 0x2c7c5a68d131202 0xc6a5a6c58513ea 0x184c026866516c2 0x217446289f50c2a)) (q (w 0x19960498612809b 0x13602684a50091 0x13602684a5163d 0x22ac59c84a7106d) (w 0x20de58f85850e76 0x12439d88ab0cc9 0x19945a688c48ccb 0x304a026c04d106e))) (q (q (w 0x4f46c846658b0a 0x124455873b106f 0x14ac5db4b39918a 0x19b425589251816) (w 0x1f6468681eb0fba 0xb2c4da84b310aa 0x81c0a489f50fae 0xc6c11d874b00c6)) (q (w 0x186c3328785163e 0x12659c85850092 0x12d429084671451 0x2b8c2ac853d1356) (w 0x1e9412f8d7d05c2 0x2c7c02681490092 0x2ce42c2866513ea 0x1365e3814c8093)))) (q (q (q (w 0x2ce44808b390092 0x97e6bd82d68093 0x7b462b814f1685 0xc6c3c2820715ca) (w 0x52c30d80491862 0x189c3f042d7828e 0x19cc35a82a48ccb 0x12e4332822f05ae)) (q (w 0x52449e8048854b 0x1984216841685af 0x1241568b2f015a 0x61c0fb823e90ab) (w 0x1245a1831b0c46 0x26ae685814c927b 0x57c3c287fb03d9 0x1b0449e8855029e))) (q (q (w 0x237c35b86b110e2 0x2174197861b0efe 0x12425c89ab0292 0xa961528665027a) (w 0x5343eb893d1a7d 0x122358c0490e76 0x8d418d46b79a7e 0x185a358c14d0d62)) (q (w 0x34d422589c11622 0x506024814110ba 0x136c67a84a90939 0x2b4011824704c6) (w 0x318c62d85631902 0x13c421681411b22 0x174c5568b1d1a16 0x103402486b10292))))) (q (q (q (q (w 0xb5e35b82d68283 0x50615281410cc9 0x2d0c171816f1261 0xfb224ec0490596) (w 0x21a45a884771466 0xeac3ec83631932 0x12442e877f1382 0x7b433986b502de)) (q (w 0x1f5c24e8b2f029e 0x324410381d317c2 0x8bc618831b0f0a 0x52c152840d0c36) (w 0x1f840248141028e 0x2f844c841418c4e 0xc6c49e81d9151e 0x4f442e898f0f82))) (q (q (w 0x9da152c0491686 0x7645f08c17152e 0x354154814b1862 0x5ac4d542778092) (w 0x4f40c38277047e 0xc6c02480d5055a 0x9de42e898f0f82 0x21ca0a0c141054a)) (q (w 0x1872152cc31045e 0x12435b84b309f2 0x1276525814c87db 0x18c3c28b7907da) (w 0x217409d813d0e96 0x103402487e1054a 0x2cfa13bc62704ee 0x61c53f814d03a2)))) (q (q (q (w 0x9dc5a1831b054a 0x13e20a0c0490282 0x21c69a41d19472 0x744289896b159e) (w 0x324c311835d0aca 0xab459785c70cc2 0x1f6a0e8c6b70092 0x32445f041418282)) (q (w 0x30c41178b2f0636 0x1245a1814b028e 0x198407281d0845f 0x8bc1568b2f029a) (w 0x265a0e8c0491686 0x342c13180230ac6 0xab41538149163a 0x6bc5b3422f8092))) (q (q (w 0x5346188c5684ef 0x12457282d71a16 0x1d2c3fd83a6854b 0x13e6407813d07db) (w 0x22ac5bc822f0299 0xa9416b8c3102d6 0xb5e41b822f8636 0x7443ec814f1631)) (q (w 0x37416b886f1382 0xa9411787850f4a 0xc6c10381410092 0x2d0c0c381bc83a3) (w 0x240e880490636 0x2cfc6a48b6d02de 0x61c482862303ee 0x74418d80491686))))))) (q (q (q (q (q (q (w 0x2adc5998a26845f 0x76430a822f0aca 0x35240a682e318da 0x61c31181f7167e) (w 0xc6c0e88b43120a 0x4fc1f641d18092 0x20d423e880f0ede 0x273457187a501ba)) (q (w 0x1f843ed814b028e 0x53c0a081d10f0a 0x25d4680413f8092 0x8be0e880491362) (w 0x5944e68a150011 0x12409f822f0292 0x146c04c413f83a2 0x1a9431182a90966))) (q (q (w 0x2734004826d1466 0x744252814902ca 0x13e441a40998092 0x13f40b2c7a501ba) (w 0x4fc3e480991362 0x1f843ed8049029e 0x26627281d10f0a 0x1f843ed826902c9)) (q (w 0x284c0a781d10f0a 0x264272816f0012 0x25f458b85f28133 0x7446ca861d0512) (w 0xa9c04c88ab170e 0x30b209fc0491686 0x22ac5c3813f14ea 0x2209fc0490132)))) (q (q (q (w 0x12cc09f81691372 0x59604c88ab170e 0x5944e68c4f0011 0x1244558b8703a2) (w 0x2de404c813f02d2 0x1cd204cc0991156 0x1244394885f0d9a 0x1f243b780dd19c6)) (q (w 0x5043f087a50fba 0x2fda09fc13703a2 0xaa41568b931832 0x264001804901aa) (w 0x1f2423e876e82cb 0x4dc117c7e10f4a 0x4fe0e88141027e 0xf1c2fa89d108dd))) (q (q (w 0x2b44af8419085a 0xea402e83630262 0x214c39486c111be 0xcbc30f8cd905de) (w 0x1dbc3e082f501ba 0x1f843d287d70efe 0x7440a080490fb6 0x12940b280990216)) (q (w 0xe22085c137027e 0xc416e413f915a 0x1240e888910366 0xc604c8109120a) (w 0x36444e68cb30c45 0x2d0c48281090062 0x2640e880490216 0x21bc4e04031827a))))) (q (q (q (q (w 0xc41038d550772 0x4f43ed80491686 0xc6c0e887850fc2 0x136c34a84b68217) (w 0x21fc4ba897d0046 0x2fbc2b18731043a 0x12415382ad0216 0x2ca2085c0310132)) (q (w 0x17e41948d91101a 0x1ad426e83ad0be6 0xfb403186730cea 0x1fec3a5877f0772) (w 0x1f843ed814f0092 0x5ac3c287a501ba 0x5040e880310216 0x18c3564165827a))) (q (q (w 0x227c3a5877f1932 0x317c3ed8003027a 0x24144e087d90fc2 0x5040e8816b0f0a) (w 0x42c18d804b040e 0xc60b280990062 0x27dc2aa88410b21 0xc4560832106b6)) (q (w 0x225c01840998092 0x2642018c948217 0x1c0457580e50be6 0x26d43c682a90216) (w 0x2b045a18bc70042 0x26601885850092 0x39601885851369 0x2a9c6a0802309cd)))) (q (q (q (w 0xaa44208d1d0ab6 0x8c411b814d0092 0x22f425e40238062 0x1f7431c84dd0fae) (w 0xa8c4ba828916e2 0x19bc36f80e50046 0x1d2c06e806303da 0x53c0ef80990f4a)) (q (w 0x8dc0a6823b040e 0x12418d80310462 0x8c411b89748047 0x8c153831b0062) (w 0x20ec2ff867081cb 0xc6c4d182070fae 0x91c0728b2f0fba 0x2643d280dd054e))) (q (q (w 0x1f8409e874b00c6 0x8c02480311582 0x1a340188585030a 0x1f9a011c0310b0a) (w 0xc638688f50c32 0x27c2024c5c90989 0x2aa204ccbd31222 0x39620d814d09de)) (q (w 0x8842c6838b0a49 0x42e2a081ab0efa 0x8020a0c55713c9 0x616488816598f2) (w 0x746554818d16d5 0x18840a681ab12ed 0xe6c1c8852084d3 0x6145b342a38c42)))))) (q (q (q (q (q (w 0x40448e41858c42 0xa964c787c90fb2 0x1f6c3ef88051669 0xadc3f942d7918a) (w 0x24621c8c79b0f76 0x1dfc1d5439b856e 0x11be59183aa8773 0x1eba262c15f1515)) (q (w 0xbee45a876b05f6 0x11da273c32f01c1 0x1d82239c47309f6 0x139c20a8797016a) (w 0x13ee09a874289f3 0x13f62e589bf06dd 0x3060608075004d 0x2fe21dac6c50769))) (q (q (w 0x1e2c16745138dc6 0xfc0e281a48a37 0x10620d2c2d505a6 0x37e1e8849701be) (w 0x71603182111125 0x1ee43cc89130fdd 0x155e1b483aa8423 0x1a3a28fc52d0a3d)) (q (w 0xe422b2c8f50e06 0x161613c8315089e 0xf4433d8a370e19 0x2c4c45088068bff) (w 0xbac451461787a2 0x129c1f2461981e2 0x65432843e5800a 0x65615882b3168e)))) (q (q (q (w 0x66e0cd806511d5 0x142a30ec0b71969 0x261a1bec37d070a 0x33da1cacbfd072a) (w 0x2384621448d891a 0x1ea425587a68c4f 0x19c65f187988ccb 0x16ac1fe84650925)) (q (w 0x25dc10943fd8c26 0x67441646758c42 0x1a9635a83ae8d1b 0x23ac17785091a49) (w 0x1ab619788ad075e 0x28a2358c83d1679 0x1ade2ac853d1476 0xfc371c3330d45))) (q (q (w 0xd0c1eb83cd16c6 0x12ac5a083af06fa 0x214c1b485570e5a 0x1474368861f0dde) (w 0x2ff40c38c9c8687 0x2b9418d43bd877a 0x2d6460683268e03 0x1cee1f4884c8e63)) (q (w 0xf045c1839308d9 0x2e021e0cca907c2 0x11b63ed87d9117a 0x1472018c0310921) (w 0x7e43af40a5814a 0x1f6c43187e083f3 0x1b1420a476b8f4a 0x1e3636d874a8efb))))) (q (q (q (q (w 0x1f9e18c820703b9 0x25cc66f809d1aed 0x5244a3480d84d6 0x20f62a08ab6906f) (w 0x56e0ed816d02b5 0x1c22063c0c7073d 0xae419f81531176 0x18ac672868509be)) (q (w 0xcfe1e884ca8573 0x132e1db80630aad 0x26822abc4431485 0x129c191843b07ba) (w 0x18ae447800887bb 0x19163c486450e95 0x2a7c19380490849 0x158c4d94049894e))) (q (q (w 0x210634a84e4884b 0x109464589ad1499 0x2102212c56302d6 0x12dc212484182d6) (w 0x188461d8204884b 0x21560d980730006 0x27f406881091119 0x223a437ca0110bb)) (q (w 0x2156437810910aa 0x2f5c2a9889510ba 0x1e3e3c7878490bb 0x2174437c0230f8d) (w 0x5945b284b490e7 0x1584422822b10fe 0x4945ab4165836a 0x5b45998a30911b)))) (q (q (q (w 0x6d4446882b02ca 0x37442e88730f4a 0x244141488f8bfa 0x17c36581a30826) (w 0x1ba40e386fd00c2 0xda431a8643125e 0x3743ec8c5f0e96 0x233c447887303be)) (q (w 0x159c3c48453026e 0x81c42e85fd027a 0x18418d885c80c3 0x18444b87da80c3) (w 0x1f02030c85d10e6 0x1c642e04453947a 0xc0c57a85970b83 0x1bbc29682490a1a))) (q (q (w 0x25746728649106a 0x170231ac0dd05da 0x15ca2e0c0dd15ea 0xc0c31a859704fa) (w 0x1bbc46682490a1a 0xfe46728649106a 0xe0c06e82ed12ba 0x2842124c52d0c52)) (q (w 0xacc1c182490696 0x233435088570ae6 0xfe4672869f106a 0x18a406e82ed12ba) (w 0x14241d442498a5a 0x3420b427d8d6a 0x2441ec863b075a 0x9f42d0898508aa)))))))) (q (q (q (q (q (q (q (w 0x1ad43548347069a 0x20d4377851d0d8a 0x159c5cc849111ea 0x374176895d07f2) (w 0x1eb40d0852d0c52 0x12ac1a8400d8d76 0x15bc006831d06fe 0x2bd431488350dde)) (q (w 0x159c5cc852d0b82 0x86410a81450f5a 0x341d9880a801b 0x2bd42e082531242) (w 0x339432482490c6a 0x25741fc85671732 0x14b431480dd05da 0x2462006c7ad0fde))) (q (q (w 0x339434f800d0562 0x1eb406e85671732 0x926487829a801b 0x6d42b08c7918a1) (w 0xc760b68cac84fb 0x20a21a5c9d70755 0x298c30a4351870a 0x80c5af8ad486ff)) (q (w 0xf6615d829e8707 0x17ca22ac2c71231 0x25c2284c1b51312 0x46c1f4456f886e) (w 0x165e5f9858c87d3 0x1af2005c4790015 0x188419e8b0f09de 0x26bc2758cca89df)))) (q (q (q (w 0x13be11384ee8b83 0x194a31ac0c311a1 0x1c4101464389d6 0xfa61f48cf88ca7) (w 0x1ed2037c16d00dd 0xe8428646bb8046 0xf3c2d046bd8a5a 0x1bdc3198663049e)) (q (w 0x15ac29d8a470dea 0xf400881cd0302 0x31340f7886b068e 0x187c40e8ce510e2) (w 0xbfc1c0849111ea 0x22b45d7403d8956 0xe0617689d2849f 0x30521e7c52b1245))) (q (q (w 0xb4a29dc42d0bf2 0x1ba61298bc303c2 0x5345b285cf17cd 0xc6c1158223043a) (w 0x242c51385288deb 0x14a63098b570ac2 0x20aa37bc10916ad 0x1bdc004816d024a)) (q (w 0x6d45b68529096a 0x8ac37a8be516ae 0x26240fa8c228a53 0x534294828905c2) (w 0x2d12294c31b0446 0x8c37a85290352 0x1bd60e9831a8a53 0x161a37bc023168a))))) (q (q (q (q (w 0x1d2c3ed87fb1932 0x161e3c287890fb2 0x1e5422ec45d0ebd 0x2f8446287c70fbe) (w 0x1f0418d8bc703b2 0xb7c12385290046 0x1bd637b813b0dea 0x171c5f288990e01)) (q (w 0x29a37bcac10dea 0x17ea04ac409012a 0x2ee418d818d0802 0x260404a828d029a) (w 0xfca04ac13705c2 0x63428c85fb14fa 0x53455a89e70636 0x2f9430881370046))) (q (q (w 0x4f464843f39582 0x2541f981490636 0x2f7204acac10c22 0x195c69b43f3894a) (w 0xb6c002800707e6 0x221f9c40716ee 0x48c32b89c111c6 0xd5c0828127024a)) (q (w 0xfcc17083611302 0x6340c3818b027a 0x174c0a68ab50636 0x14a40118137012a) (w 0x71204ac6f70dea 0x1d2c3ed87d70f12 0x308c17043f38f2a 0x1bd41b085150803)))) (q (q (q (w 0x2ac455a86150a52 0x102637b8023012a 0x1e543a581c50fb5 0x7163c487850fae) (w 0x145428b84d30f82 0x10245bb8007037e 0xc6c0c68187046a 0x1854558814d156a)) (q (w 0x2b0437b80950c26 0x25637a85290046 0x8d62e7826707d5 0x8c3e089350f29) (w 0xa7c1da868287d7 0x1f5c3ca875f0576 0x21bc3c287df0bee 0x8c3e080951842))) (q (q (w 0x2f921dac3eb0a52 0xfae1b085db0512 0x10260868a3508e5 0x2fea28ac0230f29) (w 0xb841b080eb0d4e 0x1a14366829d048e 0x1f2436386bf07a2 0x1f043e3890f18d2)) (q (w 0x145401186f50a52 0x8d43ee80951842 0x44428c86108a2f 0x15c425284090512) (w 0x14a411a85171302 0x24d437a86ff0dea 0x31a2088c5150f82 0x1b14204c75f016a)))))) (q (q (q (q (q (w 0x1e14186851c8a2f 0x1f7c3e3845c8a33 0x145c28c445d848e 0x308428a85290f82) (w 0x2a440888095118a 0x25437a852907d6 0x157a1f5c111076a 0x146618d8187031a)) (q (w 0x53428c845d06c1 0x14a43e083eb046a 0x14541da80230dea 0x2560888095118a) (w 0x5341b082db14b1 0x44611b85590afa 0x23c204ac13b0129 0x229211ac2550496))) (q (q (w 0x47454f83fd0af6 0x171c5f08ceb072e 0xb8c5258ab5147a 0x8c4c788c5012a) (w 0x4765d1819304f2 0x1f5c4708a090c71 0x2f1c454819302ae 0x2b721dac279023a)) (q (w 0x272c0a684b70b46 0x22a401188e10c72 0x9e21f5c279178e 0x44431143fd8a2a) (w 0x129c0ef811d0462 0x64c45482e3012a 0x9e418d82791746 0x117618d82788223)))) (q (q (q (w 0x121625384850261 0xf3429883470dc5 0x142c6a584c101da 0x1b7c45e8b410826) (w 0x19bc3ee86cd124a 0x1f246088b690cda 0x7b425987d7119e 0xed41f58571029a)) (q (w 0x18c10382370462 0xff40cf861b08ba 0x2e8c0ef81930fb2 0x4dc3b7813d0e96) (w 0x4740888ac10fc2 0x200c6a540ed84f2 0x4764b28111905a 0xff413c80b51219))) (q (q (w 0x35142bf8453076b 0x2164150811d0fba 0xff441681570cde 0x53414486390fae) (w 0x81c123861b1152 0x47613c8231046e 0x7a433788590491 0x2b043ca82070c36)) (q (w 0x1f5a124c2790046 0x91c1248157147e 0x3b43ec811d0f2a 0x1f02124c2790046) (w 0x19fa124c249076a 0x45c16c43cd8c36 0x195442f80e319fa 0x308414e86830cfa))))) (q (q (q (q (w 0x4ec487876f0ebe 0x186c04a87a5026e 0x2b040118795048e 0x9e407687d9023a) (w 0x55c3eb8a3f0492 0x8c3ca8249079a 0x9e4103824701da 0x35d208bc98f01c7)) (q (w 0x292c55a8b77000e 0x285c13c8023164a 0x4745968272823b 0x9e401188c5142e) (w 0x38e08b80e303be 0x45e19085490b2d 0x109a08ec0631795 0x38c22e4249894e))) (q (q (w 0x9ce08e827881c7 0x233c60884130f91 0x1b0427c87c1120e 0x7bc336866f0d9a) (w 0x16d42168063078e 0x4dc6b38abf0e96 0x8c30d813b027a 0x9e445480e301da)) (q (w 0x12e425983fd02ae 0x272c6a284b6879b 0x30421f5c02309d6 0x16dc1ea87a51302) (w 0x12ac28880e30be6 0x24943ec8d450fba 0xfac3eb882d0cda 0x22a418d820703be)))) (q (q (q (w 0x114e07683fd04f2 0x16c41fd8097014d 0x1f742e58acb051a 0x1f5c22984dd0222) (w 0x81c09d83eb0966 0x3b40ef81370636 0xff445487d901c6 0xf34026411184f2)) (q (w 0xc6a1e6c11104f2 0x9e41e687d70c4e 0x19c456441118222 0x16d43ee43cd8f32) (w 0xc9c2eb861287d7 0x114e2a58549029a 0xaec19f44f98c2a 0x1e543af8c21016a))) (q (q (w 0xcfe13c80230f82 0x328228ac13b04f1 0x2d4610833f0c2e 0x8c3ca875f0f82) (w 0x344c1b0433f84f2 0x14c62c985d88a33 0x1f222afc90104f1 0x27643e4457b984a)) (q (w 0x11bc287459786d2 0x23ec286446f8b2e 0x186c0ab84ab03de 0x3b41d8846e8b2f) (w 0x160418d446f8fb2 0x1062237c27908de 0x173c2d983c7076a 0x306c26e8705029a))))))) (q (w 0x1f2448387c1065e 0x19bc1b486c10dbe 0x165c0f78af30fba 0x186c25987d702ae) (w 0x1e543ec80e301da 0x44413c855f0046 0x58188de 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(5,76469022621574281231319096),(6,614088988508747883508341940279),(9,10847144907794660253719),(13,8929224050653896237191),(16,842273747176317063),(17,1581239),(20,68312389450507019835555954),(21,10035389090458142646279),(24,40213893525859268897552254628077748274),(25,128103306305670),(26,74962256302727561331007638),(30,174245177230202167180350143428537725829158),(34,792352656434416219274722394168),(36,75264598429080214484648136),(37,133603213631627),(38,132504104632488),(40,1581084),(45,11806479192865622056977),(48,8389353535),(53,8781492448984833335435),(55,8671010148973494280327),(67,133605495619799),(73,134705141162158),(74,139102583791803),(76,71939757254718454488228009),(79,999899734268338320),(82,73148055830941897341779990),(84,544757696995541912651406917772),(93,999901931882307726),(96,7305698874393506152583),(99,100617059246215),(100,75264487744112170787782809),(108,963870386017198219),(110,516155),(111,103367400738063147178860569),(112,1540279456911474758),(113,128654873993263),(114,8892389116449197031599),(115,28724166703),(118,128651517878315),(127,1094477525533565062),(128,138554573144173),(129,120409073991837),(131,120410684416142),(133,8892402629446565486765),(135,120409074098323),(136,1135039612953042991),(137,118210050842771),(139,1139543212849471664),(140,15975362285431414972430),(141,1139543212648112304),(142,12952395791),(148,139102919409821),(159,38689795655747386485121038),(160,623994324130717185557264957612),(162,222104838832168),(173,74962256325246109491781767),(174,50180425800181940729301195231133532202),(176,792729753094529159),(178,76170997641370311213834382),(184,130872972157190267312922638),(189,5132066197918740406719914658390216),(194,623994324019996187069093634218),(199,134700644655253),(202,7870322661647908724924154431004710),(205,4722830386070548766731),(209,17531121683048928624328710),(210,6368939076971017257972522568499240),(211,32038674276311596202786826),(221,71939794188743396533059756),(222,102816619495563),(224,71939720181063231424790694),(226,8855473083362116239447),(232,1040455770481967273),(234,130304208887976),(237,1071983720074961031),(242,130845172359183),(243,111230473644551600002105391),(249,1085468127255666827),(252,45943645766385134998134831),(264,6490985162157264901185089604927536),(265,14966702233),(267,1121528814339891369),(276,1094496219177746610),(279,9298253507718315999360),(282,284758549830683712087677796358),(288,1080969475564880016),(289,8634112159971199967296),(290,8855301943827363070105),(292,118761685926038),(295,4722848418062922203198),(299,1035948325248360595),(300,16174817326),(301,6368958884011645846577117779017768),(302,34456525915544702910005271),(303,6369300608055447539508555838513178),(304,100617461899411),(306,12550840467),(308,581901339926824181354634535080),(312,950361788171845811),(313,8657428495),(315,71032730835103356953141386),(316,1572993),(318,9298240006267967332527),(321,1558296054712582170),(322,297140974715081595626671513649),(325,14429905074),(337,1058470172212961421),(338,9298240005717673623594),(341,100617260548135),(343,9298140883638609731611),(348,886401642303803698613202640937),(352,37782031258274703375573032),(356,76171477310773165004668988),(359,576496490592567344),(361,1414163272303001642),(362,1414163272303001626),(363,113648177709826069652488308),(364,1414162721943142426),(370,950362337122140307),(375,28186771518),(381,1135009371148263485),(382,1747465378990456861),(383,4722848421910810181674),(384,37478951172067865624117276),(385,562985691509047338),(387,76473413397078220318564523),(388,12550594707),(389,129665780637790831972638742),(395,96722588789153246367694908),(398,1071983716652630151),(399,222656742391880),(406,1751915099662180358),(410,12618090917005437362198),(414,8892371099301103132841),(415,614082942625289224998540238907),(416,1116998272919207993),(417,316947410622438424082054103054),(421,100954235224931921555709966),(423,74962256293718160435437736),(424,37480722275687667310362664),(427,129205167079563),(429,16711819465),(432,1053945129088696492),(434,3357685765020355543046),(439,9187577560622870315190),(440,79169199677487),(445,11806781000567619043384),(446,1630361895557537869),(447,139102986526891),(448,940909693458729988909940875323),(449,72846562070181698247786638),(451,33853944816850376856010792),(452,12322934004626560786446),(453,119860794843274),(455,1071985919098724522),(456,9150666030035837517881),(458,1121528813870227632),(460,139104395944141),(461,11806479223652350386231),(463,100617059221639),(464,12550619179),(465,100954087628456391711735822),(466,1558296054712647706),(467,11142112670088899641361),(468,183623811153990),(469,183623811153934),(470,183623811121166),(471,183623408467982),(473,224307956056145),(474,8657756183),(476,1504281447962853390),(478,75264524664630714949877934),(480,8966117539351071694992),(481,16107839632),(482,76473745672675772358877330),(486,896339319089546933522122850346),(487,13356510121307381653551),(490,21436154476303134535663187721095340074),(492,93696215411453014768295958),(494,1121529913314828501),(495,76473745663681217957617864),(497,986406528444915883),(498,1094501167717859475),(500,139104396075184),(501,124258908258418),(502,91280319496422626523734054),(505,8855473083360102506543),(510,1056822),(511,1103514964244193426),(512,15973441714),(516,846824134927031063122482487351),(517,1080969473349263407),(521,1558296054712647754),(522,1540279456911474710),(523,1540279456911376406),(524,1540278906820018198),(525,1085496717980590253),(528,8486484144393913065499),(529,12953395246),(530,1089999768187756719),(542,1558295504352788506),(544,562985691710357533),(550,136354006220952),(551,1441214007528095791),(553,9335137999114122887336),(554,11806479223652350386201),(556,4612231017210124419128),(557,4722645736836559159318),(558,1441921),(559,4722911482202137542712),(560,1099011914909606109),(564,8966135555948537143477),(565,4722830383871055749134),(566,109417084915129658790273098),(567,72846414649331151714770958),(569,73148203427459771806204050),(570,990912328102002771),(574,8965694149300729634845),(575,106114953109676),(577,1139544312226996437),(578,1035946125889323158),(582,139104530112669),(584,27918336062),(586,138553297944732),(587,12618090910408166268998),(588,132503701938349),(589,1085494518957400233),(590,9335174029561348587688),(591,104576326562183575138156550),(592,38689869460746877603864623),(598,61479310120983581885907971940762877992),(610,1094477526070583465),(612,842273745968119942),(613,12322934006825852723217),(616,1139543212648145069),(618,71939609505102388794605631),(619,1121523315976364201),(625,13208413748962376736809),(626,12282282122),(627,1540287703315832914),(631,72846451641950175097118889),(636,1139543211641471144),(637,102265117949968),(638,1121529913650462901),(639,74962293209714411527602344),(640,614090803558139192279955792038),(644,9187537022175688433839),(649,36574175493948582075613232),(650,1253505),(651,1062225701762687230954930102327),(652,626470808782873696120258052270),(653,72541969292404120854446140),(654,28723642430),(655,13577366650333239771216),(660,139101174456495),(664,1139547061005746291),(665,1058470169796796589),(666,105561505374267),(667,129205166882955),(668,86319783485497),(669,127553550098519),(675,8781708637711677890730),(678,9298239962829606625341),(681,1523775),(683,136903627784345),(687,16174620801),(690,1032518465439183130984138104887),(695,12618117929805699014681),(696,14698373290),(701,119857236893723),(704,72846414743906743889551374),(705,1004403334030155945),(706,6490985163970653630572395797905455),(707,72544183234984632495095850),(708,12765664862997775466522),(714,896306371691534365523446489162),(724,66524816007216),(734,9335052420824926757018),(735,109412398870107955571154991),(736,75264524673637914204881069),(738,921139219441970303187357696050),(746,136903694917813),(750,76171366630310925731004551),(751,9298276039463032750258),(754,1094477526070345866),(757,599232499111764944048062873743),(763,126456051392551),(767,463028264599122480587269136446),(769,134154512908402),(770,136349978918928),(774,4722875446807511941168),(775,544997681681326097),(779,284754017687192385712879280150),(780,4722776346173823598621),(782,93694961032858202682998803),(783,28455206974),(786,113643639274792352479641625),(788,563009333223759931),(789,8191142583334293618822),(790,1042418959786412277015595376678),(791,1071959527732404363),(792,9664061455),(793,213856219643910),(794,127005875363993),(795,14966808754),(796,136905574195431),(797,222652312666118),(798,1558366974286454810),(799,224853617901608),(800,1094495120404332698),(801,623997044324505298112966164651),(802,72540862402183061842698299),(803,1932092074401251350),(804,3547451),(805,102816216883354),(806,3514641),(807,1661884893925785638),(808,213308745809960),(809,1071953480082833553),(811,121510666248348),(812,220455571390504),(813,3187043),(814,162181455118376),(815,102816082509963),(816,139104933011672),(817,218258695880776),(818,8634112156672665083962),(819,589329584920792334981152489639),(820,120409074057386),(821,13356005721448725102683),(826,69521462695449952620183705),(827,118209782169742),(828,133603213394067),(829,38689869393186286123597850),(834,3547447),(835,3383611),(836,576493741612089370),(837,127005875126410),(838,91277847448039477437923375),(839,111829918476942290041921591),(840,13208332681418425950255),(841,13208332681419566800943),(842,129204361674891),(845,1139544862251368641),(847,3547457),(848,11806479192865622130736),(849,3099395317538511470598),(850,235850210787342),(852,224306009833544),(853,1824024375511933004),(854,316944992623153168144899891214),(855,75264635318068610969821394),(856,73450914353572713774268550),(857,4722776351122364284942),(858,3514703),(859,9335137998015014084826),(861,1499200),(862,109414686451030577359183970),(864,3449175),(866,3514711),(869,3383643),(870,3416411),(871,62126769537071),(872,3514715),(873,38689574294820702671994942),(874,1562807900677210182),(875,1826902),(877,576496490189807633),(878,139101979648157),(879,3449191),(880,76171514199768713013887148),(884,6369444173129812637842476311650351),(885,7084252354570109820987),(886,4722875425365827190831),(887,3481963),(893,9003105606939157643476),(897,16980344949),(899,8486322008206566809616),(900,4722911475605067776056),(901,75264635367608206870896850),(902,4722888963653842223154),(909,856725237389530740534217719834),(911,131953073455153),(912,999917328870465671),(913,4722884429266077171738),(914,100615380688935),(915,11806492703664504242205),(917,4612231017210392854588),(918,4722848418613416312894),(919,16174997679),(920,1094503917571219660),(921,4722929496601989447742),(922,7708172398800220013494626989596701),(923,38690238400125353480118301),(924,38689869442725882091987006),(925,1139543212648366280),(926,599232500440088165882096926854),(927,1094503917571096749),(928,1094477525533655194),(931,1121499123834839191),(949,1135039059975479343),(950,121510599164104),(957,105565331505215),(958,1932092624492707862),(959,9664602193),(960,117657945579609),(961,1121529362753675410),(963,105563586273341),(964,16107307089),(965,1080959577744744497),(966,648588719448064047),(967,102266796621887),(974,9150620988537844391975),(995,12215238719),(999,116009685147786),(1000,916146356987535491015058538524),(1011,6490955433159391457044966790381624),(1018,183624683593798),(1020,73450766923757856256327884),(1022,14832836817),(1023,111829881547431942942285874),(1024,1040432130981970062),(1026,136354877808745),(1027,12765561280206010277917),(1028,3449209),(1029,4612194984016132833342),(1030,8966135553199758074039),(1031,3481903),(1032,38689869460746876463071270),(1033,1035949974515802259),(1034,1040428282691068039),(1035,8634058074443668545626),(1036,4722888963654916128830),(1037,9335174030110232371416),(1038,3481959),(1039,4464634545523806371902),(1040,51684530600877651254435854),(1041,15717511525130361974661126),(1042,626472622208528154501192302766),(1043,4464621029225822404656),(1045,1058448728514674830),(1046,11142297321521979711530),(1047,121510666264714),(1048,1441214007528063023),(1049,4612194984013313998865),(1051,1080969475833340048),(1052,105565600006207),(1053,11142315338119512449038),(1054,8929309628391792943274),(1055,11437526296992653131814),(1056,129208119910575),(1057,4722848401019082522671),(1058,1058448728581857422),(1059,1062978716488294539),(1060,139104596893867),(1061,122608500039853),(1062,1139543212648366288),(1063,9335137999664885547210),(1064,11806492703664571375664),(1065,3481935),(1066,842273747377504319),(1067,4612194984014522073136),(1068,3449143),(1069,309521584070553915114519986205),(1071,3416379),(1072,35738087718941),(1073,563012080190840879),(1074,37783101309053013345042446),(1075,9187564047075276095689),(1076,14698111110),(1077,4722645732437975711782),(1078,16040878255),(1079,12953436223),(1080,3547439),(1081,1425471),(1082,139103053766856),(1083,3416445),(1084,1121529912374952103),(1085,136352327213111),(1086,136352328237113),(1087,106114953126063),(1088,106115422896301),(1089,999919526350078094),(1090,842269349062525062),(1091,842267148361449518),(1092,102814740201606),(1093,12550627462),(1094,129205167054991),(1096,999901933358727307),(1098,12886392895),(1099,16174817455),(1100,1139547611231772903),(1101,1139547611231699122),(1102,1094504467595583658),(1103,8929210522810436378758),(1105,576493741612023834),(1106,1139547611231748312),(1107,544997681681326127),(1108,16913465473),(1111,1085494517078286505),(1112,100617059188874),(1113,8486484121853924925523),(1115,8486340029205837258813),(1116,9298212941231439749181),(1118,128658296430691),(1119,1914089222441812010),(1120,9335169526511208620205),(1121,139104395952301),(1122,16644964481),(1123,139102986346675),(1124,12550856851),(1125,9187564043225508741272),(1126,3481969),(1127,138553096110173),(1129,3383659),(1130,133605830647955),(1131,11806492703664302841873),(1132,102814740267142),(1133,3449203),(1134,1121523314097250473),(1135,1504258906229702670),(1138,8486484158686758821927),(1139,1504264402646474766),(1140,131945757810705),(1141,4722830383870988599310),(1142,17833685210871661313736710),(1143,1918659564040838266886),(1144,32340684347767820887670790),(1145,113643749955256794804297784),(1146,3416435),(1147,91277847263391892178780174),(1148,69823804974938738677637293),(1150,1089998115900416169),(1151,999895334879699079),(1153,9187523501482006995110),(1156,1017933926738837618),(1157,1071985919098314891),(1159,16643465271),(1162,55012618834602977764950150),(1163,1139543212648317098),(1164,1441220604597854264),(1165,1139544862318485597),(1166,4722852930459380727850),(1167,1071952929991499918),(1168,11585073225236054728730),(1170,3416427),(1171,4722884429816101527578),(1172,1085494517749383337),(1173,8228225255655572308142),(1174,1085497268072218825),(1176,10402971706),(1177,1612416766616289350),(1178,83568722632727),(1179,1080943079768596527),(1180,11437733460926311882774),(1181,14020088508102268911676),(1183,968376735967191175),(1184,999917328870744214),(1185,999919527894032538),(1186,986406525424713862),(1188,74962293218737005958660296),(1189,36271648864106050285371436),(1190,119311240364231),(1191,13355960682153648021546),(1192,4612208498113751253054),(1193,11142342363015744405542),(1194,31435871654542306642878486),(1195,136904768684149),(1196,75264413894063490061377702),(1197,14161502355),(1198,4612208498113751007292),(1199,4722830402015614976022),(1200,1094477526070386822),(1201,8855473083357954695207),(1203,1094477526070542490),(1204,9335174031209743958220),(1205,1139547611231781084),(1206,119311374540934),(1207,133605831188693),(1211,71939572589096243238879400),(1212,500916914189722934589693033385873897816104),(1213,127005875372078),(1214,1121515066753458342),(1215,1085494517279613073),(1216,14698373298),(1217,8892402629997260972201),(1219,1121528813870252208),(1220,134702725243050),(1221,824256600088977543),(1222,8671010148973494255679),(1223,16913399937),(1225,106114953126033),(1226,102816619380883),(1228,71939757254709658328088714),(1229,100616656593031),(1230,72544146395566073649102998),(1231,1085463729074946190),(1234,999917878962176135),(1235,128108541304966),(1236,15975159621249294188566),(1239,1121528813870252205),(1240,1035928531555958952),(1242,16175161566),(1243,13208413754460270772294),(1245,8523413698177427456135),(1246,136904701575337),(1248,15772475614),(1249,8966176093294126874824),(1250,8781695141208057888968),(1251,589330187723301519778324537516),(1252,1121530463808970968),(1253,623997044324487282064853745838),(1254,76171514204273412018700455),(1255,977398781112287425),(1258,1121529911972389045),(1261,16175161563),(1262,75264118773201901591347400),(1263,136905573965977),(1264,11745247375),(1265,74962293209729256948105416),(1266,8781713157805590659276),(1268,133605831123122),(1269,1044957720237236295),(1270,67101803149186385772101766),(1271,11806425149669825175577),(1272,1058448728514699406),(1273,133602945179798),(1274,16175128798),(1276,12550815901),(1277,1842040971433844776),(1278,12282159242),(1279,4722848400468722704410),(1281,792356585258722914493996171311),(1282,127005875183751),(1283,127008559784111),(1285,106114549948465),(1286,2292179712603690545416527254003726),(1287,13577380161132188672017),(1290,16308953235),(1291,9335174031211019190449),(1292,4243161010154053894150),(1293,1139547061408899245),(1294,134156727574675),(1295,1071953479478657070),(1296,1040434330005200959),(1297,968376736504045703),(1298,27506272508045244336586758),(1300,9335137998015014060236),(1301,120960977551547),(1302,75264524673637914204881096),(1303,8892402629447505019053),(1304,102815746834566),(1305,14161469587),(1310,1949911),(1312,16175161559),(1314,139103053611165),(1315,37480832969660159670714408),(1316,127005875314838),(1317,1139547611030438069),(1318,8781690634858845749382),(1319,1035945574924869696),(1320,76473450479736795956920521),(1321,1085498367919333552),(1322,1098976171720892499),(1323,132502896590993),(1325,1094507216642728117),(1326,1139544311555875029),(1327,1139544311555596466),(1328,1826906),(1330,968376736503939206),(1331,15973703895),(1332,73753441109525380443054255),(1333,198465338834984),(1334,59822521210098784730594229708680224808),(1335,75264524673637914204905686),(1336,8523413698179507732623),(1337,8634076146023963771018),(1339,38690090862199910749888537),(1340,584378429263391017159820189743),(1341,9335174031210549403860),(1343,842273747646120104),(1344,8633918497494803005611),(1345,129205167038618),(1346,1666466566462398514),(1347,599233709365912283561411625098),(1348,986391134812381352),(1349,133603213631654),(1350,8855274888140710928435),(1352,15772475611),(1353,16711065705),(1354,1139544862318362829),(1356,9187519002281500024982),(1357,16712106073),(1358,132505379938449),(1359,136903762043084),(1360,8781695141208057913558),(1361,136903761952921),(1362,136905372664009),(1363,136905372786904),(1365,1441220604597854256),(1367,139103993299117),(1368,139104932823221),(1369,9150404794861318774800),(1370,1089973926376145066),(1371,1090000867967975594),(1372,71939572589095693147291782),(1373,968376736504135827),(1374,15772475607),(1375,136905372663977),(1376,139104932995265),(1377,1049465722005545110),(1378,842273747645841542),(1379,14314966168713455632424),(1381,136905506881717),(1382,1094503914618151085),(1384,8892393620597372199057),(1385,9335128990265130705034),(1387,9335174031209609765079),(1388,11806479223652350410805),(1389,52176945458194211648724393209652174875),(1390,1121529911972421813),(1391,15680200893645053157423),(1392,9335124487216131694765),(1395,1139539913509036205),(1396,139104932790485),(1397,9187564044322335940742),(1398,1139547611365736648),(1399,139104597401773),(1400,11806492703664235683857),(1401,267427389981714202635886968846),(1402,1842034374364004401),(1403,121510599155912),(1404,1071983718196101225),(1405,235303877877822),(1406,1121529913046376658),(1407,1121529913046393045),(1408,8966117539350199099539),(1409,284742833647423240271369945094),(1410,12282175539),(1411,9335137998015349399721),(1412,1094477525197996179),(1413,1089990971155439762),(1414,9187564047073665196177),(1417,12618090910408166268950),(1418,130306155282576),(1421,102816082665626),(1422,139104932790453),(1424,139104530301109),(1426,1139544862251368625),(1427,1581105),(1429,1135044011537268916),(1432,1053964373293752467),(1433,15772115083),(1435,1098928342696615987),(1437,648596970684858415),(1438,1058448728716075162),(1441,136901748514982),(1442,1089973926376087722),(1443,1747432393037717551),(1444,11806492703664504217625),(1445,1819489987075645487),(1447,133605831155925),(1449,1071984270166769763),(1450,1085494517279621265),(1451,129205167055002),(1453,999901931949416590),(1454,981904030141407378),(1455,8892402596457726746766),(1457,1630361895557619754),(1460,1121529913046163637),(1463,1139547611231699154),(1464,1121523862846480534),(1465,977399328853729337),(1466,13651113095330338922551),(1467,1103514961828012178),(1468,15772401839),(1469,1099011915781652655),(1471,15975159617400802197518),(1474,14295900304),(1475,15503966383),(1476,6899906535768877908119),(1478,98416425255046),(1479,8966135548799832473746),(1480,11745222672),(1481,8486502191235264069766),(1483,1914087023149891622),(1485,1085494518353567920),(1487,50179614501320403205255507223513284614),(1488,11806492703664504176669),(1491,160950038681620837406156668934),(1492,8818512056613516525702),(1493,122057536135311),(1494,8633652737832015872026),(1495,1504261105521393734),(1496,1286160),(1497,134702188298408),(1498,599232499111764944048062873734),(1500,1139544860774793372),(1502,1071985915339841611),(1505,11437499272096421175334),(1507,16174817453),(1511,999917326521548935),(1512,1071984816164249742),(1513,8670987648018593210506),(1514,12885418031),(1515,12886327359),(1516,9799082127),(1517,1089998668676251814),(1519,16175194339),(1520,139104933011692),(1522,1139544862251368620),(1524,981890284097585215),(1525,1135012671428460607),(1526,788223404620783751),(1527,127005875372207),(1532,13577348635934797389872),(1533,139104396075228),(1534,1121528814205984944),(1535,139104932954293),(1536,576496490592567352),(1537,139104597450987),(1540,9187460452737296728210),(1541,13355929156955920621615),(1543,9187573052624927580329),(1545,16175055023),(1546,136349643120727),(1549,13208337187767973240879),(1551,12953444521),(1552,136353804386393),(1557,8597218688323234226386),(1558,12953485487),(1559,13872496542763753201720),(1560,12953444525),(1561,76171514199768713148104873),(1562,1121518367436062921),(1563,1071959527463968907),(1564,12550791307),(1566,127557711364185),(1567,842269347921715334),(1568,9298158927726081425501),(1570,132504104632497),(1571,1139545409590984885),(1572,8006850813222590808208),(1573,119311374590104),(1574,13208386729564038815782),(1577,1099011914909573335),(1578,74055635675429096513519758),(1579,73148498426729119549341864),(1580,12282093703),(1582,14966775974),(1583,131957099831405),(1584,12618554848791562485782),(1585,9187577558970112794774),(1589,139104932503657),(1591,133603213631623),(1592,8191349782456284315798),(1594,13208413754460270772311),(1598,999919527893614667),(1603,1612345298024849446),(1604,1135044011537260713),(1605,127008022913199),(1606,11437499272096421175318),(1607,100617059377302),(1608,8855504605810728960144),(1609,139104933011688),(1612,14630608971),(1613,72846340961487379959759016),(1614,75264524642109965081100456),(1615,121510062260368),(1618,1094495120403939478),(1619,1094502817254269129),(1620,1094495120404390089),(1623,1139544311555645621),(1628,139104664068210),(1630,136905640812658),(1631,8781442908838773768327),(1632,14966775986),(1635,98967926202513),(1636,837770148085809267),(1638,117661771554950),(1640,8781708649254805168267),(1643,1657386792259166225),(1644,27717009470),(1648,133603213615258),(1650,28992077886),(1651,576496490592534576),(1652,797207507151339576),(1653,139104933011676),(1655,11843327642267988451354),(1660,1139543212648169648),(1661,1071985917487882413),(1663,68723839295536),(1667,1139543212849725616),(1668,139104933011613),(1669,9335174029561080225960),(1671,7627107077052457967525339045756980),(1672,13429788193594314154028),(1673,1139543762806513837),(1674,1010270902270517682980094640178),(1675,7261399777570449922909246547361830),(1679,11142112670088899674129),(1680,11806461178466844139537),(1681,13355924648408021164079),(1683,76171514199768709255757993),(1684,1121515068699803817),(1687,9003105606937009897652),(1690,1121530462466654360),(1692,8781492448434943303822),(1693,76473745663672971553325268),(1694,1139543211104600221),(1696,1121529914053157045),(1697,1824007880823758854),(1699,1080995317913796655),(1700,98967926169768),(1701,108203104088588605979025455),(1702,1139544862251368629),(1704,8855491099955487432747),(1705,12282282137),(1707,100617193595030),(1709,1139547611298709656),(1710,1139547609285173400),(1712,122607828869289),(1714,128108071411881),(1716,12550750365),(1720,76473450479738993033724076),(1721,8486502191235264340118),(1723,133603213631638),(1725,9298212957725321977899),(1730,74961592138866218084008086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2571237 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x249428684a91935 0x163c10381eb0cda 0x3b40ef861b09da 0x9e42af80230fb2) (w 0x165e2c0855b08de 0x1bc40a786b50745 0x186c1b4850f15e6 0x21d427c43a38ab6)) (q (w 0x164c25b83a30f92 0x157c08887d901da 0x45a1d1c5810b2e 0x297c193814d0462) (w 0x114a27cc27913d2 0x81c27f81170452 0x1434379887103d6 0xe8c3ee84f90952))) (q (q (w 0x11bc2c0855b0b2e 0x1f6407180ed0c36 0x44413c8ac10abe 0x18440498622822f) (w 0x9e4118814d0ab6 0xd841ea87a48453 0x1f5c25586110b6e 0x1f6407181df0452)) (q (w 0x3b410380230f2a 0x8c40a68b210fba 0x157c13981170a56 0x44622e811104f2) (w 0x161a08bca8105bd 0x2d43e08c3510ea 0x1e5446286210c36 0x23ba114c2790046)))) (q (q (q (w 0x4dc3b780ef05e6 0xa740a881550502 0x1e5433788590542 0xb4c16c82790046) (w 0x186c0f5866d10be 0x11c43e440ef81da 0x1d7c3b7822901e2 0x9e409d813d026e)) (q (w 0x24407780eb0c42 0x94c16c859f078e 0x1e5450b87dd0f4a 0x2c942db8023118a) (w 0x19b447a885f0222 0x3b430d820703d6 0x77c071845d022e 0x4444c740e384f2))) (q (q (w 0x44446240e381c6 0x45e4c9827881df 0x38a114c13d04f1 0x134a071c2290c62) (w 0x44459242d98cce 0x188c252858685e7 0x186c17985d3022e 0x77c08880e301da)) (q (w 0x38e07782790636 0x263a076c5cf1a99 0x1df2071c11101c6 0xd8c41040ef878e) (w 0xc9a088c5210a46 0xe8e2ea82f3954a 0x1db21eacc1b0f81 0x1844309835d0a86))))) (q (q (q (q (w 0x1a02229c5d30be6 0x2f6a237c2a115be 0x55c3eb8aa7129a 0x1e92269c3fd029e) (w 0x216415082530802 0xff407185590c36 0xe9a200c5cb0fba 0xe9e30d84010cde)) (q (w 0x2afc026c3a30099 0x1321d1c279153e 0x28ba026c27909ee 0x10062ac82790462) (w 0xe9a026c04d0bf1 0x5345d985cb09a6 0x8ec11b80b50e96 0x1004370875f040e))) (q (q (w 0x13420185ef1546 0x38c2ac83a30f82 0x13613c8ac107fa 0x1341928321139d) (w 0x94c23743a384f2 0x55c3e0861b0f4a 0x18dc4da43a787fa 0x38c2fc84dd074e)) (q (w 0x1f041da8aa70fae 0xe8e2e587dd0746 0x2ecc1d18a4101c5 0x2f1c13c43a3829a) (w 0xe8c27b8982874f 0x1564026853f074e 0x17cc026c27901c6 0xa34202892a8747)))) (q (q (q (w 0x1a141508247136a 0x77c30d8b130d8e 0x18e43eb815701c6 0x53427a83fd009a) (w 0x10341d1842d09ee 0x1b9412389a8874f 0x12a41fd84bd0b5e 0x186c4da836f1256)) (q (w 0x55c07181df0046 0xff402686390fae 0xe8c27a84dd04f2 0xe9c4ed87c886df) (w 0x38c206836f0fba 0xdbc52087c086df 0x129c495436f81c6 0xe8c27a8325136a))) (q (q (w 0x1f021d1c0e303be 0xe8c54f8aa3126a 0x1342fa83fd06de 0x25aa026c279178e) (w 0x6340a6436f810e 0x2a7c1d1cb1d0bf2 0x263c07185450a86 0xe8c4c743a7809a)) (q (w 0x167c0478b028747 0x14c02a8a19093e 0x1f403d83b9005a 0x1f6c3a5802b00c6) (w 0x1b3447a864d0d6a 0x64c0f4866d0ce6 0x2bdc24785270ede 0x17cc2db861508f2)))))) (q (q (q (q (q (w 0x1d7c0bb818d0f12 0x110c21f814d022e 0x186c1d18a9f08a6 0x1e540ab80e3131e) (w 0x81c13c8023009a 0xffc61a402d874e 0x20bc1c68007064e 0x74c30a85d1156e)) (q (w 0x1f7425a802d15de 0x1f5c22e83a706de 0x1f24071898f1382 0x2512016c4a7009a) (w 0x118c1b989a500ee 0x10fc1d181d3156e 0x2f842e98875022e 0x11741d386110c2a))) (q (q (w 0x263c0ef802d0946 0x712016c0e3009a 0x8c3e081df0452 0x2a440268279005a) (w 0x14202ac0e300a7 0x1a3c38886d1100e 0x11e402a87c907a2 0x16dc2e386150fba)) (q (w 0x38c3ca8aef0a8a 0x2543d280230f82 0x13413c898f005a 0x11e461e861680ab) (w 0x2c4a03bcc930fba 0x1dc2b286bf187a 0x63405a8c930fba 0x4ec3b7823f0ebe)))) (q (q (q (w 0x1e540ef8137027a 0x2543d280230f82 0x15413c898f005a 0x9e43e4831b009a) (w 0x13609e81c4805b 0xb607180530059 0x129c04a833f0f49 0x21d43e48515136a)) (q (w 0x2c843ee861508f2 0x14f41f48231029a 0x9e407188c5160e 0x7aa029c02d1152) (w 0x1c3c43888530696 0xec4103861b0e26 0x2c840298273125a 0x14f41f48231029a))) (q (q (w 0x22a413c80e3160e 0x25202ac02d118a 0x167412987a5157a 0x300c2db80230f2a) (w 0x8c40a68b210fba 0x14f413c8b0707d2 0xb446280e31152 0x12a4088405580aa)) (q (w 0x24b41d8827300aa 0x186c1f4820700a6 0x38c454853d0ab2 0x1f22029c02d118a) (w 0x1b3407584670506 0x2ecc0dd866d05c2 0x81c1188237105a 0x18541f48c0308f2))))) (q (q (q (q (w 0x9e4011879503be 0x64c02987d70a7a 0x15644278363122e 0x38c01688a9118a) (w 0xfa45908c4480ab 0x14f40298055096a 0x38c01688c51152 0x225c462402d84f2)) (q (w 0x14e13c802d0f0a 0x9e40168c310f09 0xb43c28c1f093a 0x15613c80531582) (w 0x9e4016847f0f09 0x184c09d8d3480ef 0x2c7203ec27900a6 0x150c03e80e3953e))) (q (q (w 0x14c03b85d30c22 0xe3402c405380aa 0x149430a811f00fe 0x151410081dd108e) (w 0x1584029821d0356 0x9e4016878500aa 0x1560968bd080a7 0x144202ccd2f0fb9)) (q (w 0x1f7203bc1a106da 0x16b43ee407d8bbe 0x14e029898e80ff 0x14c13c802d04b1) (w 0xb405a845a805b 0x446016895e80a7 0x206208bc4a514e5 0x1bbc285872d0c02)))) (q (q (q (w 0xb41b480610c3e 0x5de2528b78823f 0x19a20d0c4a51825 0x6ee2528a730146) (w 0x1f720e2cb090fb9 0x6ac0c241dd87ca 0x171c2308cea830b 0x18442a7896883d3)) (q (w 0x8a6253814d0c26 0x28b45fe8541096d 0x8fe016851c846f 0x69212cc02d0c19) (w 0x6960bf82530562 0x1f72139c0630e0d 0x12c427e4279913a 0x2542a180e2867f))) (q (q (w 0x1f72071ca4b17fe 0x98c3ee434b87c2 0x99e13387dc84c7 0x1f721b6c5ab0fb9) (w 0x164c25b436f8962 0xe8e2d287dc86e7 0xc4a18cc02d0631 0x164c13a4313805a)) (q (w 0xe9e2c983ee84eb 0x1f721dac5c70fb9 0xb42f643e18b9a 0xfbe01685e687cb) (w 0x1f721fdc02d0bd1 0x169c3ee43e787ce 0x1006016857487fb 0x15ca202c02d0c15))))))) (q (q (q (q (q (q (w 0xb43034453805a 0x118e016860888bb 0x1f72135c26b0fb9 0x9bc3ee44678b92) (w 0x9b613687dc84df 0x15da18ac02d0629 0xb4428446f805a 0x127e43c87dc893b)) (q (w 0x12d2258c6410fb9 0xb447944b58b26 0x116e016845a896f 0x1f7225ec96b0fb9) (w 0x29743ee44d393aa 0x13f60168cd889f3 0x339222fc02d08bd 0xb4177450f805a))) (q (q (w 0x1246016849085df 0x1cb228ac02d0c3d 0x28543ee451d805a 0x149e4b787dc8a43) (w 0x1cd2241c4830fb9 0xb439b453f805a 0x153e57f87dc8a83 0x1f722accad70fb9)) (q (w 0x1bec3ee43df87be 0x159656587dc8abf 0x1ce22b9cb010fb9 0x2d3c3ee4575805a) (w 0x16060168b488aef 0x1f722cbc5931769 0xb45d0459f96d2 0x16962c985ea8b47)))) (q (q (q (w 0x27322d3c02d1021 0x19e43ee45ab8b26 0x16be01688188b5b 0x1f722d8ca1d0fb9) (w 0x2dec3ee45b39136 0x171e4e187dc8b6b 0x286a2e4cc530fb9 0x31bc3ee45cb8b26)) (q (w 0x173e54587dc8b9b 0x31522eacbe10fb9 0x164c2ee45d78b26 0x176e2c98c888bb3) (w 0x1f722eec02d0e65 0x2b743ee45df9926 0x17a65c787dc8bcf 0x1f722f5c02d0d11))) (q (q (w 0x32a43ee45ed959a 0x180665287dc8bf7 0x1aca303ccaf0fb9 0x164c55b4609805a) (w 0x183665387dc8c17 0xb3a30bc02d1085 0x33ac3ee42cf805a 0x187e33087dc8c37)) (q (w 0x1f72313cd090fb9 0xb468746319132 0x195660787dc8c83 0x1f72330c02d10d5) (w 0xb446b45e58bca 0x11ae016846a8ccf 0x2bc2334c02d1145 0xb4250466d805a))))) (q (q (q (q (w 0x19be2c98ab48943 0x249a338c73f0fb9 0x164c62b4673805a 0xb262c982c88cf3) (w 0x1c2233ec5931a25 0x164c47e467f805a 0x1a0e01686da8d03 0x6a344c5931049)) (q (w 0x164c39e401b8b26 0x1ace2c9889e8d4f 0x1f7235fc8d50fb9 0x3fc3ee4087810e) (w 0x1b1e01688ea81ff 0x1f72025c04b0fb9 0x1fe43ee46db8e82 0x18b631687dc8dc7))) (q (q (w 0x11f63ee802d08f9 0x25e233dc02d0cf5 0x164c5ed46e5805a 0x1bce4b387dc8de3) (w 0x339a37ac593150d 0x34ec3ee46f7805a 0x1bfe5b787dc8df7 0x2dda380c8a50fb9)) (q (w 0x11a43ee47058b26 0x1c1e016872288d3 0x280a384c02d0e4d 0xb417f470f805a) (w 0x1c4e53487dc85ff 0x1f72391c02d1239 0xb4022472794b6 0x1b4e01686d2808b)))) (q (q (q (w 0x1f72396cd410fb9 0x164c595446188c2 0x1cd62c987828e67 0x1f7239bca7b0fb9) (w 0x25843ee47399aee 0x1cfe2c98b0a8e7b 0x8be016822f0fb9 0x4fa386c02d0e19)) (q (w 0x164c1ff413f805a 0x1d062c98b4487ff 0x11ca3b6cafd0fb9 0xb428d44738b26) (w 0x186601686188a37 0x283a3c1c02d1801 0xb44ff47f9805a 0x200e0168a768ff7))) (q (q (w 0x17fa262c4c50fb9 0xb410845ff805a 0x66e016819a8423 0x1f72408c02d19d1) (w 0x25a43ee448d891a 0x208667087dc9033 0x1092398c7310fb9 0xb43c644258b26)) (q (w 0x20960168bac8f1b 0xd0a376c02d0dd9 0x1243ee4343805a 0x1ab601686ac8093) (w 0xc62c9802d0061 0x20f2358c6b10fb9 0xf043ee48298b26 0x1f9e01687e68783)))))) (q (q (q (q (q (w 0x1f721eec3dd0fb9 0x164c052480d901a 0xb401e40a5805a 0x93e016824e807b) (w 0x1022016c02d0701 0x164c28b43818b26 0x145e2c985188813 0x1f72076c0ed0fb9)) (q (w 0x7a43ee451993e6 0x8a611487dc83d3 0x1f7211bc593046d 0x2acc3a2433f867e) (w 0x1dae3b587b48b27 0x10a23eec80519ad 0x32c1564835894e 0x210e37b87b4907b))) (q (q (w 0x1f041978b970a29 0x16540e24847894e 0x1e9449881930dde 0x254428e87230a2a) (w 0x1f640808c990a82 0x1f2403087db000a 0x14fc11745958fc2 0x1b3442f87a5022a)) (q (w 0x1f24030849110ee 0x4dc29fc76f0fc2 0x214642c82ee909f 0xb74123885d8542) (w 0x224410280ad029e 0x24443893100e6 0xb2c011879503be 0x20ac467882485bb)))) (q (q (q (w 0x2f3c03a893f01d6 0x18442782dd02da 0x129c3f085630f92 0x124418d889485bb) (w 0x1f6464c843d0d9a 0x158408680eb0f92 0x1c841e381f702d2 0x2faa0b4c4a7179e)) (q (w 0x3a20fbcbe900c2 0x10a42fa8019031e 0x34a20c7c1430886 0x167c1ce814d153e) (w 0x1cd402b85510a9e 0x157443680051862 0x63c2b0800306f2 0x434069893f092a))) (q (q (w 0x15741e184a7179e 0x5340d481fc80af 0x38e0718c1f10fe 0x110c57483c50be9) (w 0x24fc00280e30286 0x129c03a8bcf021a 0x15e02b81690aba 0x176418d81f51311)) (q (w 0x15740b480e3094e 0x26742f940e380ea 0x63e2b1855d0446 0x6a416d828d08fd) (w 0x34c071818f03fa 0x14221843b014e 0x129c5e7807502d2 0x167c61640a7927e))))) (q (q (q (q (w 0x26942218143014e 0x21b4253893f00ae 0x10741af802680af 0x1f22013cd8508a2) (w 0x1843f040a7904a 0x233c05380e38f92 0x9c201869b031f 0x1f6436a83a4804f)) (q (w 0x32e443f428d8f92 0x233c34d831b07fe 0xca43c48005051a 0x9c2148427078e) (w 0x15840b480570276 0x34c49f80eb0aba 0x129c5e7810d00ea 0x184c2db82d6804f))) (q (q (w 0x158c27e871d0aba 0x3ac05388cf08f2 0x9c15688950ac2 0x434069893f00ae) (w 0x9e0b484a7179e 0x2ecc37b8be503ed 0x7f45f68207043e 0xffc6c2405785b6)) (q (w 0x5345f28ad30c0e 0xe9c30340a783ee 0xc569814d1b0a 0xc05382a5000a) (w 0x642053c193000a 0x7d40d480a7005e 0xd043da805705be 0x15744368035055a)))) (q (q (q (w 0x2f3c08685610ac6 0x9c09e813902d2 0xd6253807501a6 0x6442f7817b084d) (w 0x7dc152405797ca 0x15a053c5610aba 0x534215802f066e 0x2f942d98a4b07fe)) (q (w 0x64c0fa81a9014e 0x15842ae886d000a 0x2f3c08682df0ac6 0x9c01a813d02d2) (w 0x17ca017c4a701a6 0x2fb410f899d1766 0x2f3c01782db03fa 0x9c0b485630aba))) (q (q (w 0xd4253807501a6 0x28f40698169055a 0xbe18287b4804f 0x9c0da888b05c5) (w 0x15e07182c8806b 0x1cbc171830705c1 0x16b444282e2814f 0x1e4c030879e82d3)) (q (w 0xb260138168851b 0x1f6416bcc9908d9 0xb8a16dc5150dde 0x38c16d430587c6) (w 0x29c3978035060a 0x165416e42c98592 0xb2418288cf0ede 0x29c3978035026e)))))))) (q (q (q (q (q (q (q (w 0x29e27e8728806b 0xb26082802711b1 0x9c0044035806a 0xb7615a878285b7) (w 0x29ca182c93909b5 0xadc42d43078696 0x1f2445e811e866f 0xb945d4411f8a06)) (q (w 0x129c098862303f6 0x9c16482db019a 0xb6e16787b4804f 0x9e164865f004d) (w 0xc03981b71571 0x2f3c31542c98ac2 0xdcc52642e5894e 0x20040b581b7836e))) (q (q (w 0xd7e039855d0006 0x18543098549188d 0x145425588be86f3 0xf0e27e8696873b) (w 0xf163b985a70ee1 0xf8e200894b08a5 0x342a1ffcaf51a29 0x352c3c844038292)) (q (w 0x109e38a85c4883b 0x10763db841d0f71 0x117a214c2530ff5 0x1d0221dc6030b6e) (w 0xbba228c14d0352 0x194a23fcb130d82 0x12560b18563044a 0x180a26dc3c30625)))) (q (q (q (w 0xf1c1b64551848e 0x16b6176878286db 0x1f9a13ec36f04f9 0xbc3da887d0786) (w 0x294c1188d4903ae 0x51c0a5828f17be 0x1ed20ebc8750a96 0x15c43d643c38b52)) (q (w 0xf0c3bb87bd10c2 0x52c10382311a92 0x14522ecc48b028e 0xefc2c84603903a) (w 0x18b403184dd0e96 0x17dc3eb82ef0d5a 0xbc14787b50fb2 0x1f7c5e387850c57))) (q (q (w 0x294c08d855d0ab6 0x21d42a587c10bb2 0x164454485e88237 0x18342fd89090136) (w 0x46c253834b18e2 0x52c147887503ae 0x1854243854b028e 0x46e2a585d50a96)) (q (w 0x8843c2806308d5 0xad440841d7840e 0x2a8c2c8875f0f6a 0x13d4243881b0ffa) (w 0x19f4017854b10ea 0xefc56845d98236 0x152c2ec8614877f 0x14c208dc11b0b96))))) (q (q (q (q (w 0x156c31545318296 0x18441f083271a0e 0xf863c283e90a96 0x2b6a2ecc0870c29) (w 0x13d41df45e98c2e 0x2ff41108c9c8bf7 0x2a94522460d828e 0x1b041c0462b9186)) (q (w 0x2a7c55187c105de 0x230c247862b085a 0x152c56085d5005e 0xf44386462b8236) (w 0x1eb434687e88c5b 0x19f631585ca8ca7 0x20442ec83e10f81 0x123c08d87b5056e))) (q (q (w 0xbc2a5867d0c2a 0xf521f0c62b1182 0xefe1df808709ba 0x19b4158868d0601) (w 0x1c3c3a98667041a 0x1a7c43886df077e 0x1fa469e850f05de 0x1e141f087bd0fde)) (q (w 0x70c14785fd1182 0x123431581150236 0xbc2a5867d0c2a 0x294c10383c2822b) (w 0x4543ef8d3d0ab6 0x152c33e848d0c56 0x81c1e187de822b 0x2f1c315811507d2)))) (q (q (q (w 0xc060178842822b 0x17121dfc2eb0ce5 0x18fc38a86e714da 0xf0e15882b30cb2) (w 0x1e145b181e30685 0x185468384790aba 0x1e8c1e188110dee 0x70c2fe85670f52)) (q (w 0xbbc46d86df0a96 0x2f1c01785150dde 0x82c68b43438236 0x25da1f0c15707ab) (w 0x123e0a3855d0352 0x204424783e10f09 0x70c14785670dee 0xf0c01782ef0dbe))) (q (q (w 0x18442db859d0496 0x70c2fe85670686 0xbbc46d86df0a96 0x28a21a1cbc7005e) (w 0x75c3a743e189a2 0x75e2a58d07161a 0x5ee2f7817b1855 0x1f043308a7909ea)) (q (w 0x18843a085ff0326 0x17443c2815703ae 0x184424c84790b6e 0x12ac33287cd0c2a) (w 0xbc2a5828f0686 0x12d41f085e1178e 0x64c33741d78236 0x1ee425587b916c6)))))) (q (q (q (q (q (w 0xf840eb87b30f42 0x1bbc25a814b051e 0x46c5e3802f0a2a 0x16440bd87c083af) (w 0x18842fd8a9d0bfe 0x20443418d070e9a 0x16dc30a84790f96 0x5ee2a586110ba2)) (q (w 0xf1c45985570f81 0xad43b087cb0a3a 0x126423c878502f6 0x1e9c3f187b70c2a) (w 0x152c2e583e103ae 0x12d408d8bc7005e 0x1dc41df87b682f7 0x205c1e141d78842))) (q (q (w 0xadc0788193122e 0xbac384892105a6 0x12d40e185fd0ace 0x143c324869f04a6) (w 0xbc17788db0dbe 0x4545e3817b03ae 0x3c65e387b50236 0x18442db83e10fa1)) (q (w 0x236c0eb80f10a96 0x12d40bd825305de 0x46c5e3802f022a 0x5ee43e837a81e3) (w 0xdcc39d86570c29 0x14c42a5860d09d6 0x152c078811b022a 0x15ec41240f1851e)))) (q (q (q (w 0x17545e3887a83af 0x81c18080f10a96 0x195c249839309fe 0x185430885d5080e) (w 0x46c08a8bc701e2 0x20fa078c1470a96 0x55c25584e3046a 0x64c12382de822b)) (q (w 0xacc1eb88f08237 0x46c14d85a10562 0x67419981150f5a 0x12ac0ab8b630982) (w 0x236c36f850f0d0a 0x45628a86ef05de 0x4e14e80130535 0xfaa08dc4f10e01))) (q (q (w 0x26c3004097812e 0xa601489090d7e 0x29ba04dc5b70aa1 0xfe42d742358ab6) (w 0x38c152429d8796 0x1c1454d847e8603 0x1d7c1708265016a 0x1f043e487950a7e)) (q (w 0x49c09d84a70046 0x129407184a5026e 0xcce09d84a71aba 0xd0e18d887f1921) (w 0x1c445ba43938c2a 0x2a8420487a50952 0x26f4279842d0f2a 0x161a1e5c0230f82))))) (q (q (q (q (w 0x1e1429282591aa2 0x21fc6a484dd0f1e 0xc6c1c685f9040e 0xe4c32b84930896) (w 0x16dc2e883cb0686 0xccc56087891ab6 0x4ec09e80230c42 0x129c04a8137094a)) (q (w 0x1b041c087948687 0x8c1c0c7c105de 0x4ec2538c21094a 0x129c04a83430aa6) (w 0x12942a983808687 0xe3609d84a70046 0x28841b983830a01 0x4b42538621131a))) (q (q (w 0x12941c683810707 0x4ec09b84a70046 0xe341998c2c871b 0x6ac5fe8300871b) (w 0x21fc100819303aa 0x30844de8333029a 0x129c310838d085a 0x12941a1812d0276)) (q (w 0x2a941188236871b 0x165211bc5db029a 0x1dbc0a682751506 0x233c011853f05c2) (w 0xc341464393894a 0x162c1ac8b14851b 0x13ac4d782370462 0xccc2ed8393029a)))) (q (q (q (w 0x49c09e8137094e 0xe02118c3430c42 0x1e1414682311842 0x129409d8343071a) (w 0x1162118c4a70046 0x11fc3ea87d30576 0xa4c3864237816a 0xf4423f85b908b2)) (q (w 0x1d5c3ae87690ece 0xc3411b8794861b 0x104a11bc7c11842 0x2e42dd8497144a) (w 0x1c3436086cd01e6 0xbbc248867b08b6 0x3ce12983d101ba 0x7fc53881ab06e5))) (q (q (w 0x20da0d5c6210406 0x6ac0a641ff8272 0xf4428e87d88357 0x6bc1c58828861b) (w 0x26bc2e083731666 0xcce25384a50c42 0xdcc28484ef0299 0xccc55384eb14de)) (q (w 0x1f6c1a1c4a70c42 0xac4372438d8426 0x86c33686f705b6 0xcac09c87890e96) (w 0x1b0434b86fd092e 0x1ed43ca82ef09fa 0x1f0411884b9112a 0xd0c2f084a70c6a))))))) (q (q (q (q (q (q (w 0x12943e4838d0426 0xe4e10d8258871b 0xf2e0fb85d308a1 0x1d2c3da83930fb5) (w 0x137409c87890796 0x10b42fa85f9137a 0x18d411884a5071a 0xcf21a1c2130686)) (q (w 0x18da19ec4ef06e6 0xc321c6c14b1766 0x184c23c87c9112a 0x1f0411884a5071a) (w 0x129c109833d0c6a 0x1e6419b87ee861b 0x14743f887730f72 0x4cc46787c907a2))) (q (q (w 0x12940fb84a70f82 0xd0c10986350462 0x4b44cf430d861a 0xc3419bc14d0352) (w 0xc362538213067a 0x414004816d1055 0xc340da82e3025e 0xdca186c2131872)) (q (w 0x1d40ad816d1056 0x6d4518416d8c42 0x9940a6433d8426 0x58c00481051636) (w 0x5b419e83730a02 0x30e42538343061a 0x12b20b6c75f0426 0x18643b7430d85d2)))) (q (q (q (w 0x8c40c987b50f4a 0x4cc06d816d14c2 0xbac67785a2867b 0x1e943ca876f0af6) (w 0xcf410082070f6a 0x1294310812d0266 0x84c31a816d0462 0x16dc38640db81b6)) (q (w 0x6de0db8008867b 0x1e943ca83bf0edd 0xc9a1a1c57b0f6a 0x1e921c6c449072a) (w 0x13ac29d43438686 0x335a1c9c7c11842 0xe5627e86fd0f02 0x2f5c0b5897d0355))) (q (q (w 0x2a9c3ed874b072a 0x6ae35d8c21137a 0x1d2c3ef82c70d05 0x5c21dfc6bb0ebe) (w 0x2943a580ad00c6 0x2960ef878b0a1e 0x2f540528aa7077d 0x129c4bd81ab0d76)) (q (w 0x6ae11880db094a 0x188441c812d09a9 0xf2e23f87c8877f 0xe041c983950fb5) (w 0x12941df87b50e96 0x129c0d5823101b6 0x1d2c15a868287af 0xf863da875f0f2a))))) (q (q (q (q (w 0x36c0d583d70f0a 0xbc1c041ab8462 0x36c0d5842d0f2a 0xf5e25284a70462) (w 0x2e6c4c38b850719 0x1e145eb80a4871b 0xf5c35d838d17de 0x12940d5842d089a)) (q (w 0x29611880db094e 0x143c23f80ad02e1 0x1ed43a5838100c6 0x90436b83930f92) (w 0x36c25284a703be 0x6ae05282070462 0x1f6c3a583950f69 0x8c42168c21154e))) (q (q (w 0x37a120c0db094e 0x1bdc0b586c113d6 0x1d7c1c082ef09ba 0x1f6c12c87c90f6a) (w 0x129c25287890dae 0x294103823101b6 0x29612081ab0f0a 0x5ac253835f09c9)) (q (w 0x36c25284a70702 0x6ac3c280a50482 0x2f5c4208424814b 0xbc3ca8231014a) (w 0xe0a017c231014a 0x4d4663822d1496 0x20e40fb83bf131a 0x1c406d8231094a)))) (q (q (q (w 0x1bc00440a5805e 0x292c0ad800880df 0x30e4132806f06e6 0xbc1168621198e) (w 0x129409a834280df 0x1be017823100de 0x1dba0adc135005d 0x56c3da87e10882)) (q (w 0x294118820700de 0x534132800880df 0x12941a1806b1a72 0x205409a80710c42) (w 0xbc24a823100de 0x1a7c4f787da80d7 0x1d7c3da87950a1e 0x1ac3bd878501b6))) (q (q (w 0x14ec23f406f8462 0x1f0405a87c90f82 0xcf2052c4eb0ef6 0x1d6431c83d104a6) (w 0x1294052816d0eba 0x1dec25387c101b6 0x1e54037823100d6 0x2d461083ca80df)) (q (w 0x2c07940a58f2a 0x1d743ab87590ece 0x30843e0816d0eb6 0x1dec03782370682) (w 0x129c06d823100d6 0x1dec03780a5094a 0x129425387c100d6 0x532005c0db0462)))))) (q (q (q (q (q (w 0xfa41bc83730936 0x1bdc10385cb16aa 0x1f7c25b8a2480d7 0x2c403584790826) (w 0xf4423f84970166 0x1ae3e482ef1012 0x1b1403586ed0fb5 0x1f7a035c0e70da2)) (q (w 0x1ae610806b058e 0x202416386250fc1 0x1f0403587df05de 0x24c41d0895280d7) (w 0x143c43882cb0fb6 0xccc5a1814f02de 0xbc00586bb00d6 0x1294253823101b6))) (q (q (w 0x29611988ca80df 0x16dc69a86130ed5 0xc5a079c4a70e1a 0x1e944a980f3059a) (w 0x143c34f88710fb6 0x1bc664814f014a 0x1ac3e483d10296 0x1aec25380db005e)) (q (w 0x1b5c25282310016 0x3ce5a1868080df 0x2dc20adc23d030e 0x13ac11c814d0256) (w 0x1aec03581df02b6 0x8c406d802f0016 0x4ae03784a5094e 0x24e21680930be9)))) (q (q (q (w 0x112c192814103cd 0x13c45d985f51ab6 0x2b45b882a909ba 0x135c0a6809318c2) (w 0x233407386c503be 0x1bc09588cb0a2a 0x36c01786bb00d6 0x129c00584a50462)) (q (w 0x2b0c5b8412b8c42 0x24e0498c61015a 0x24c0a6816701e5 0x1bc07386c50256) (w 0x129425381df00d6 0x2c35d802f01b6 0xc0db406b8462 0x814253883d1162))) (q (q (w 0x1c4310800b02d6 0x1ac3af400b805e 0x2f5c00580db0f0a 0x188c005c2310016) (w 0x1ae3c2802f8ac6 0x362037c2b70629 0x1efa049c8910276 0x24ea06dc2fb0dd6)) (q (w 0x91c2f540a7814e 0x4ae252888281e7 0x114a06bc0d7073d 0x191c11f415b8a56) (w 0x36c17d87a082db 0x5be43e878c81b7 0x1984287827316fd 0x143c4388d1e8357))))) (q (q (q (q (w 0x8ec3c2874b033a 0x3743ec82070456 0x2d41ec41b78f4a 0x6de0db831a83cf) (w 0x45c25287cf0261 0x80461b81930602 0x215c2b880e28457 0x1f8410381f1045b)) (q (w 0x64c086830083e3 0x1f640f882010456 0x4f444b87890fb6 0x1b6c5ad86f483e3) (w 0x6cc180810d094a 0x80c10282230326 0x6ce44b803503e2 0xc6c06e82071065))) (q (q (w 0x1f6c0d981f18f4a 0x4f43a587d9112e 0x7c43ec41b38fc2 0x8b20f8c13d0e96) (w 0x1f6c3f0820703ea 0x13740c841f58aba 0x6a4466814d0a3e 0x7f43618821002e)) (q (w 0x1f3c20c86f50012 0x45c09883c7013a 0xcbc04987d9021a 0x1f5c01180350f82) (w 0x1f2407186d2802f 0x1f0405a81f5002e 0x1e243eb81f1006a 0x18842ae85630fb6)))) (q (q (q (w 0x8c3ca87d90366 0x1f8409d875f027a 0x53c3788572802f 0xa7c19483631932) (w 0x13743eb88e70772 0x202c09f86b510b2 0x1d2c3ec823f05de 0x1f5c45e8a0c813b)) (q (w 0x6ec1f38193005e 0x2d404e80e3022e 0x4040f880350f82 0x1e543ec87db0f12) (w 0x1d2c09d875f0046 0x49402e87e1027a 0x1cc03a8009025a 0x5c0968c13002e))) (q (q (w 0x18ec02f807a802f 0x14bc0be81451046 0x32342008bc3015e 0x1bf413d80ed0056) (w 0x9640a6864d10b2 0x87411f82ef09fa 0x1f6c3c482070446 0x1e940db831b01ba)) (q (w 0x1d7c3a580170a52 0x4dc09d813d0ede 0x5e01187950fb2 0x88c12c8c6b0299) (w 0x1e9406e8c31040e 0x5c0118795121e 0x6dc3ed813d0efe 0x202a015c31b0a52))))))))) (q (q (q (q (q (q (q (q (w 0x1f6c3c4895d1526 0x1e940db80dd05ea 0x4345ae405f8fb2 0x159465e85e70b62) (w 0xd4618814d1042 0x4f401587e100be 0x1e5448781370ede 0x193a03dc0170046)) (q (w 0x81c42b8401052a 0xc6c3ed81010f12 0x1f5c45e832f112e 0x1f8401a802f0f82) (w 0x8c3ca813d0056 0x17c03d87d9002e 0x1dbc487802b0fc2 0x8c3ca813d026e))) (q (q (w 0x1bf200bcc1f002e 0x404285402b89fa 0xb3c1fc8284805f 0xd64ae80a70f06) (w 0x206202fc7370965 0x1ee30d85d5072e 0x177c2788a4503ad 0x11e43d280dd0f92)) (q (w 0x845a1409d8c36 0x24640d28aaa8043 0x81c1f440a785da 0x69a057c2b70632) (w 0x7440a640dd838e 0x9f40da860715c2 0x80a076c36f0ac6 0x15dc2af4125844e)))) (q (q (q (w 0x187c54a8a9e827f 0x4820bec087076a 0xa8c13686bf012e 0x26641ba882f0012) (w 0x49204bc4a7101a 0x4c2090c56302c6 0x434069806d80da 0x20ac4f88174824b)) (q (w 0x5d6463827482c7 0x1f820c8c0c31aad 0xb6c3da81a585da 0x4bc35841a78f4a) (w 0xcec06081a702c6 0x1a542fc81f7088e 0x88c0c5818d0322 0x19542538207030e))) (q (q (w 0x71400441638426 0x6d403a812f0323 0x1d2a0e3c8450367 0x69c3da81d191d2) (w 0x71c09c8d27034f 0x51c31081f70592 0x84c0b1813b0caa 0x71e0af8d5282c7)) (q (w 0x18840b180550bbd 0x157a02ac213038e 0xed42ef844500be 0x69a02fc4a70c3e) (w 0x1c4039812f0322 0xc040c9891f02c2 0x4ec3108c3303ee 0x84c02a805f038e))))) (q (q (q (q (w 0xc740c9830080e7 0x58631088dd12da 0xb2c0c9893105c5 0xcec0d383010182) (w 0x7dc2fc844702c2 0x88c112818b031a 0x17c0398187044e 0x84c25381c700aa)) (q (w 0x1f8407f878680ab 0xa9c13589c680bf 0x51c0a4862102be 0x59c48184d880e7) (w 0x85a060c4f30c42 0x1343e040ff8c42 0x77c62587310046 0x57e253805501fe))) (q (q (w 0x26f40ef80230099 0x129c07f87c102be 0x404200404d8846 0x13f437e87db1416) (w 0x13407f813d0f12 0x5c0118785051a 0xed46ad404d809a 0x154253804d01ff)) (q (w 0x3fe25380fe809b 0x129c09f415f80aa 0x14e029875e827f 0x2d40fb81110fad) (w 0x1bb43c241618ebe 0x219c1aa87db11ba 0x1554233844b06b2 0x58427987310be6)))) (q (q (q (w 0x18843af87b5056a 0x1e54625842d028e 0x1540af804d03ee 0x1f820b0c4a70f82) (w 0xd5c259416382be 0x61e406826b0bca 0x61a060c4a70181 0x69a0c3c521094e)) (q (w 0x1dac3c28073044a 0x1840a386210282 0x3040c38cc10746 0x58c25380551896) (w 0x1f24026815f02c2 0x1846b086e080c3 0x57c0b086210be6 0x1860b08d65028e))) (q (q (w 0x173c2c1876b0f09 0x2afc2fc849f031a 0x1840af804d028e 0x1e9415a85ac80e7) (w 0x1f843af87950f6a 0x6d424f89588183 0x32fa0a0c1470c42 0x17c1708207025e)) (q (w 0x14c4ae82470dee 0x1bb43c281410fb2 0x1ed415a8abf0fb6 0x3040b1875f0f2a) (w 0x16dc03987c103ee 0x1340af80610bea 0x136253862100aa 0x734107820b148d)))))) (q (q (q (q (q (w 0x1409a89ec80a7 0x15606580f7000e 0x188429980990299 0x161202fc4a708d2) (w 0x1865ea84fd0d2e 0x1ce187887d0dd9 0x19603380650c65 0x64c16682df0f55)) (q (w 0x9fc5a3806503de 0xa6c2d482470116 0x258c3f98391053e 0xbbc42c80730f36) (w 0xc3c0308515101e 0x9fc143862c80e7 0x12ec1a283ee8117 0x225c3e3409989c2))) (q (q (w 0x9c43740c18046 0x2542a940cb8aa6 0x2eac08340f78196 0x43408b86f50376) (w 0x129401185530126 0x154c0868b570196 0x24e07b80e310de 0x30404980ed002d)) (q (w 0x14a444681648127 0x1f1c04980170183 0x151a049c5530046 0x2064259835d15ee) (w 0x11842ef861f1092 0x32e31083b50c36 0x1e12071c6b717f5 0x21544394027804e)))) (q (q (q (w 0x34444540ed8aa6 0x154c61f855301da 0x3b607680d110e6 0x24e07680931129) (w 0xcfc07281850299 0x1294026863106de 0xea435a8afa81cb 0x17543bf83630fc2)) (q (w 0x9a40ec821f19f6 0x12940268621029a 0x1f0407287d7065e 0x1f6a076c093094e) (w 0x15940a680ed0216 0x3b6252804d0c42 0x8844cf81d50b19 0xed415240f78c42))) (q (q (w 0x331c4bb85f50326 0x18840a680f70f12 0x24c1d884a5009a 0x1b4c1d7805d0aca) (w 0x1f641b487d7065e 0x129c3e0851510a6 0x2e4410240f78126 0x137426387db19ae)) (q (w 0x4be31085f11392 0x4bc1da8aa70201 0x12a42858b630326 0x2452097c7d906d2) (w 0xc743a58071198e 0x1f6c08081930ff2 0x4bc0f485c10602 0x233407b8565029a))))) (q (q (q (q (w 0x3b42488515124a 0x1ed42528621009a 0x1e22076c093094e 0x104412780f78272) (w 0x3084280814f053e 0x1fa097c093094e 0xa6c1fd82470b6e 0x2d7c4e2814f09ba)) (q (w 0x129c310807112fe 0x1fe04988591012 0x93c1d780790631 0x1a7c28a885306d2) (w 0xc120a0c0930a1e 0x1d2c0a083290822 0x1f7c310812f00fe 0x24c17788590fb2))) (q (q (w 0xfc16881a280ff 0x103c22d843d011e 0x124436683310822 0x15a4320408f8126) (w 0x331c3ed8c5f04f6 0x1aac1008a570e2e 0x5041be805d0e96 0x724047824f075e)) (q (w 0x18842858b630326 0x1f641b487df03be 0xbbc4048491124a 0x23e049851510a6) (w 0x295c1038bf90fb5 0x18840c985050402 0x18fc14384da825f 0xae4297856d185e)))) (q (q (q (w 0x1aa433186b90776 0x1d2c0978723070a 0x1b4c1d7814100ba 0x12a403f87d7065e) (w 0x1b7c4668853011e 0xbbc28a83691012 0x1f7c21784330fb2 0x180c4db407f8126)) (q (w 0x23e04987d70fbe 0x4be25381391841 0x51e30c81330edd 0x57e25387a51842) (w 0x81c51486a10fc1 0x1fe41c782010fb6 0x57c466869f0326 0x1d2c31085150a1e))) (q (q (w 0x129402f87a5025e 0x129c3e0879500fe 0x57a0b0c52b0126 0x4b40b085230326) (w 0x1fc252862100be 0x4b625387c10f2a 0x64c0da81470f49 0x51e2538c210f6a)) (q (w 0xc8404789490fb5 0x1294310838b06ea 0x23c0a38524811f 0x23e3eb832f0c42) (w 0x177422e87f50581 0x214c25d84e30bc6 0xbbc28a88770dbe 0x144a0a3c0930922))))))) (q (q (q (q (q (q (w 0x1f8429e87db0436 0xcbc047852b028e 0x12a41b782c90fae 0x1fc097874b025a) (w 0x1f7c43e8433085e 0x1e543da842d01da 0x1a8a03fc4a70f82 0x10f401c808f8fea)) (q (w 0x10bc1b286090826 0x4b604983d10866 0xebc21e832d0d91 0x2b1a097c3650872) (w 0x136c31987a50116 0x7941b5805d1056 0x22f40a7829702a6 0x12ec25f83a9075a))) (q (q (w 0x1b7c310834d0692 0x2dc28a885305de 0x1f5c197816d0172 0x1e920a3c09307a2) (w 0x3ac3ec8247167a 0x19ec28e862d0d1e 0x51c09783f507ee 0x2d405b80b9025a)) (q (w 0x1b3447a885302da 0x1f5c2488515065e 0x1ed403f83d10016 0x24c25387c10f2a) (w 0x255426e85f880ff 0x1ed415a87d7065e 0x1f043ca875f016a 0x24c428412d894e)))) (q (q (q (w 0xae049802a828f 0x136c4fd85d50fc1 0x114c0a883b30a56 0x51c015829f08de) (w 0x137427587db041e 0x10c4096800b0bf2 0x1ed43af82b5016a 0x1f043c2842d0f2a)) (q (w 0x129c03f82131842 0xae25287c90126 0x143a03fc093047d 0x24c27e412d8126) (w 0xc4c1038674828f 0x1a5c0c98293009a 0x13f433485eb0ce6 0x242c32f41538126))) (q (q (w 0x2d0a0afc62117a6 0x96a0b0c5f90312 0x192424e831502fe 0xc1a0b1c0930d3e) (w 0x24c22d41658946 0x169c14c841882ff 0x24c16e41878126 0x62e049867a8313)) (q (w 0x7aa0c6c09303d9 0x24c18c41918126 0x6ee049829e8347 0xa6a0e3c0930629) (w 0x24c15041c98126 0x75e049845e83ab 0x12420ecc09305dd 0x24c28a41e58126))))) (q (q (q (q (w 0x7ae049851c83d3 0x2b620f6c0930ae9 0x24c2d341ef8126 0x7d604985ae83e3) (w 0x2e7a0fbc093103d 0x24c39541fd8126 0x80e04986088403 0x19fa102c093059d)) (q (w 0x24c41342178126 0x576049815c843b 0x1bda10fc093062d 0x24c1bd42218126) (w 0x44604981108447 0x112112c09305fd 0x24c57d40458126 0x8b604983ec8457))) (q (q (w 0x146a118c0930e19 0x24c3c142338126 0x8e60498802846f 0x84211dc0930c39) (w 0x24c0ca42118126 0x8f60498824832b 0x1ab211fc0930dd9 0x24c01842418126)) (q (w 0x96604982588063 0xf212dc0930b0d 0x24c127403d8126 0x99604983c4849f) (w 0x4520d5c0930355 0x24c03741158126 0x9a6049884680df 0xe720b6c09302d9)))) (q (q (q (w 0x24c21d426d8126 0x9ee04988f684e7 0x4a13ec09310b9 0x24c14e40138126) (w 0x79e04981e6850b 0x2ba01ac0930069 0x24c0bd40af8126 0x69e04981a682f7)) (q (w 0x22a039c09300e5 0x1a140dd408b8126 0x51c34b4093825a 0x75c04d817e851b) (w 0xa4e25384688137 0x12a14ac55b0c85 0x2c072404b8d66 0xa5e25183c081cb))) (q (q (w 0x42a14cc55b0b81 0xe6c3f7410b8aba 0x1fc43cc87b90f52 0xa761a584708537) (w 0xa7e10680630321 0x15942698a3316b9 0x313440e81e88543 0x173439e82a88547)) (q (w 0x16643be42a584d6 0x2d411c817f00fe 0x16dc1b642398576 0xb4c01f82d48573) (w 0x207446d83c2807f 0x76411084ab05d2 0x16a467f820503d2 0xf413642c18fda)))))) (q (q (q (q (q (w 0xcbc352807e84db 0xb3e546879a8593 0x612168c62119a1 0x2f7c03e418595ce) (w 0x9f62fb827c80fb 0x1f643d281190259 0xb562fb822c8233 0x10aa00dc4a70035)) (q (w 0xb6e25388350e7e 0xc9a16ec0db0ce5 0x1fda177c4a71282 0x2841d3400d801a) (w 0xbd6221861e8143 0x117217dc4a70855 0x77217fc5b90a6a 0xad40dd40bf817e))) (q (q (w 0xc165b985f883bb 0x17e2183c5430979 0x440f840338066 0x6a43c2400f801e) (w 0x104c07a808e8023 0x2c405983650b12 0x2c3eb832f066a 0xf443af8431086a)) (q (w 0x1b4436286b50f92 0x23e25387c100fe 0xb2401d827f0001 0xda44a787ff046e) (w 0x1f6406f80b10166 0x12d413b832f066a 0x1d7c00581bd0fae 0x1f2401187b5051e)))) (q (q (q (w 0x23d4492807f0d8a 0x23c3d287c103ca 0x30842168b1d029a 0x1945a34001894e) (w 0xd943c2808b0592 0x2cc0228221046e 0xcd43ec80df0162 0x2c3eb811f065e)) (q (w 0xf443af8431086a 0x1a5c03f86c50f92 0x1e9425387c1028e 0x1ed400087e1011e) (w 0x1f5a000c4a50046 0x129c3e0832f0016 0x1f241e8804582da 0x1d7c0008795016a))) (q (q (w 0x625284a70f82 0x5843ca80b50089 0x1f2404783d10f4a 0x308400087c10ebe) (w 0x6252842d094e 0x3084000842d0c3d 0x11ec3544045894e 0xb0c15e802d0c7e)) (q (w 0xbb40a382370e52 0x5340e180450fc2 0x10b401185650f6a 0x1d7c3e08431086a) (w 0x3084000804d0f92 0x142016c7a5094e 0xac30f87e108fa 0x1f2421687a5005a))))) (q (q (q (q (w 0xb62538c210002 0x9ac17085cd1261 0x11601682cb0002 0xaa028c42d0ac9) (w 0x114028814d1096 0x4610804d005a 0x24ca000c4a5094e 0xbb40c4402d8952)) (q (w 0x1460f687d6808b 0x1f2400086d70016 0xba40ae408b894a 0xe940598d42811f) (w 0x170c1e483f9082a 0x1e9206fc28705da 0x51438c80df054a 0x6040e582870c7e))) (q (q (w 0x88411b86c50da2 0x1f2403f821703ae 0x129c3e0808b0002 0x8c3da87df058e) (w 0x3d6245876e81bf 0x157a06fc4a501bd 0x129c1b785c70646 0x3bc04d411f894a)) (q (w 0x26e15d80b500fe 0x22c00087df0f2a 0x1d7c25380df0f82 0x312c5198c0881bf) (w 0x37c253856509a6 0x2a9c1ad8c4881df 0x37c25389af014a 0x57625382a0814b)))) (q (q (q (w 0x1e12028c0510f91 0x5862df84a911f2 0xad420a8b3702fd 0x1b143da8795016a) (w 0x37c65e80ef00fe 0x1f24000808b0dae 0x72e69a861a81df 0x118a07fc0ff01bd)) (q (w 0x27920ebc4130572 0x47c19284dd02b6 0xdbc25386210abe 0x25c12389ba823f) (w 0x9e40c981b105a6 0x47c2db845d0a56 0x21dc46681d7119e 0x1a6434e86870d96))) (q (q (w 0xbb4107821f0d2e 0xd8c3d287850fb6 0x19c440688f90532 0x1f84253862106de) (w 0x234c0b0866a812f 0x1e94176821f0d2e 0x19ac254880c823f 0x1f6405287db023e)) (q (w 0x1f840f28097124a 0x53425386bb01fe 0x27e204bc0df009a 0x5fc3d28787048e) (w 0x2d415a8045046e 0x3fc3da87950fc2 0x22c07786d7012e 0x37a022c4a50f92)))))))) (q (q (q (q (q (q (w 0x58a04bc4a70196 0xbb467f8581174e 0x1e92052c12d0d3e 0x42c3c280a50bda) (w 0x2963f081c3051e 0xb2467f80790e95 0x32645d787a5161a 0x12cc3ec880d0eda)) (q (w 0x5740a68621014a 0x7a4429832f009a 0x1f043eb87c90fc2 0x4d40d34079894e) (w 0x5740a68097045e 0x12ca052c0df009a 0x1e4052880d0bda 0x2c405984e7078e))) (q (q (w 0x25c0ec81110d82 0x5343e087b50fae 0x4253804d02ba 0x1294022808b01be) (w 0x1e5405a811080f3 0x114045c0010fae 0x11625380790f82 0x1e604a86310139)) (q (w 0x25e09b85e70a7d 0x2a0c0c982950601 0x1e9407582e30c96 0x1dbc467847d0506) (w 0x1f8404b814d026e 0xf241e98a2500f2 0x105c20a8331078e 0x1b043e48795016a)))) (q (q (q (w 0x1340f281d90d9a 0x1f0406f80010016 0x129425380450046 0x8c04587c08003) (w 0x1d7c00084a7008a 0x116340834e8003 0x1f8203cca451561 0x81c3da87a519fe)) (q (w 0x534130800905a2 0x106c07180c3191e 0x84c063800b096a 0x142045c4a50002) (w 0x1f0400580978056 0x22e252808b094e 0x84a028c42d00a1 0x22c252800102be))) (q (q (w 0xb42045c00b096a 0x40618c8f048a 0x323c0a682610012 0x61406380010186) (w 0x4109800b096a 0x1f04005808b012e 0x3172045c4a5094e 0x1f5c19781f1029e)) (q (w 0x1f04045800b0fb2 0x7b43e4408b894e 0x22c3e084a50056 0x2e00587d7094e) (w 0x217c0a38697014d 0x4ec005408b83ca 0x98c153400b8002 0x1cb204bc00b02d6))))) (q (q (q (q (w 0x2f4004409d8016 0x4647899b03e6 0x2914551811a814b 0x2c000861b0dba) (w 0xd61768034814f 0x2c63ed87e10fb2 0x2ce00584a70195 0x205ec28d02f5)) (q (w 0x281c05e40c78266 0x2f606380010426 0x2c00080c30a31 0x31c096869f02f6) (w 0x534052817a81bf 0x11f434f87e11182 0x1f243d2876f025a 0x2f400082130016))) (q (q (w 0x296000813301be 0x1f5c3ef8c750fb5 0x9a2077c1d90dbe 0x137c17585eb0e4a) (w 0x1f7c3ed876f0af6 0x30c3da87d70f4a 0x3fe05e80a50002 0x1f5c3ef81f70fb5)) (q (w 0x3bc25480590b6e 0x1f0400580ff0056 0x37c05284a7017a 0x29609c800080b3) (w 0x166000813300b1 0x16205ec3c703d5 0x70202cc0010276 0x17cc09f84c703fe)))) (q (q (q (w 0x159465e833f013a 0x84c00586210296 0x8f206fc0590002 0x186c05384790af6) (w 0x1e943e480e50016 0x29e000821300b2 0x53405380c70a7d 0x2c02c804d01be)) (q (w 0x12cc48d8806814f 0x91c1da85b314aa 0xbac23e85eb0fc2 0x1ed4005876f0af6) (w 0x1fc36887a50f92 0x16405384a70f82 0x574065814c818f 0x32e005804d094e))) (q (q (w 0x31e0008133018d 0x406581330a7d 0x54a065c0a700b2 0x43b7857b05d6) (w 0x4443ca87a50f6a 0x1f5c02c80cb0056 0x37e25387c1014e 0x13405980790299)) (q (w 0x1e241d440798016 0xbb40a984570272 0x111c06f80790fc2 0x1e54076811109ce) (w 0x1b1406380cb0056 0x1e94197807f0d6a 0x29c3da87c90fae 0x1f0400082130016)))))) (q (q (q (q (q (w 0x409d8059094e 0x32e4389861280b3 0x16203cc00b094e 0x29e0008213066e) (w 0x22bc49480751999 0x29e0538121044e 0xc7400481050389 0x18bc005814d0352)) (q (w 0x30c52440b38c42 0x129c05340c78002 0x8a2053c0010426 0x32e005804d076a) (w 0x2cf206fc00b0989 0xa4c13384b3024e 0x222437940ed8016 0x2c000826b1316))) (q (q (w 0x25dc093864a81df 0x18bc0a681a901de 0x27c2077c62101da 0x3fe00584b30366) (w 0x233c3ec80bd04e5 0x1e41b7802b10fa 0x2c1498267012e 0x1f2402c80010426)) (q (w 0x410980b30fbe 0x1ec017402b80b2 0x2c149809d0952 0x1640f289250fb2) (w 0x1e1c49d402f894e 0x126446787e10fb6 0x1ca4017814d0196 0x3943ec8c99028e)))) (q (q (q (w 0x16400082130056 0x1e5430787da8057 0x31c05387df0e96 0xac0a4804d092a) (w 0x1ed400082130016 0x3bc015c0010266 0xbe000821300b2 0x1d2c02f81410fb1)) (q (w 0x37c05280ff10fa 0x1f243da800b009a 0x129c3e087d7065e 0x16401580ed0c5e) (w 0xbc31080010426 0x4a000c0010276 0x1294000400b8cba 0x4e10481628003))) (q (q (w 0xbb467f819d025a 0xbe16387088057 0x2de2026c00113e9 0x44da40598002) (w 0x1e600089c080bf 0x1ee100838708b9 0x188a02cc0590f09 0x1143c240978002)) (q (w 0xb9c10c800a808b 0x304a005c06f05d2 0xadc006409d8002 0x8f43e4400d8722) (w 0x1f2464c8588814b 0x2ba059c7d9014f 0x28cc35340af851a 0x2f600080d71726))))) (q (q (q (w 0x16a415b88a70015 0x1a5c3f2879704a6 0x2e0ec8859028e 0xb342868d110449) (w 0x18fc37c87190b8a 0x76446d82e705d2 0x6640e6850c818f 0x6040bc82a28197)) (q (w 0x12ac11b8221018e 0x37e0e78350818f 0xb141888bf908de 0x1b3c11f84df057e) (w 0x3b60d0878481cb 0x3be31f87190c81 0xb6071802d1099 0x429e8a5113c5))) (q (q (w 0x35ca07fc29701c7 0xd2c07f410b8002 0xa0c5de840481ff 0x47e11a8aa68237) (w 0x2e1a090c2190345 0xacc09041278002 0x4fe26e89568243 0x54e1838a9f0c3d)) (q (w 0x187a093c1270f09 0x10fc371415b8ab2 0xfa20aec3210646 0x57e48b8d7103a6) (w 0x58600083db13b9 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,223),(5,594280738806770214743078084667),(6,41875712499088503712552542970529128503),(7,517972787932028935),(8,102815948431406),(9,8782565628357388804040474159865898),(11,15705055407),(13,981902925864427635),(16,1121499123834781831),(17,1581239),(19,14429937710),(20,8338914727845095194738),(21,37783138202526865703747631),(22,886441541578812011424235970630),(23,11806461178467112427545),(24,70730646931578211273465906),(25,1121515064672723078),(26,37783359595007339110342715),(30,2515303550009019421672902249234470),(31,1414163272303001611),(34,614090803558139171936909811758),(36,75264155635162102235725938),(37,986391135013396614),(38,1974503),(40,1035947775626207319),(41,37480722140570882396266543),(42,999899734268420243),(43,9298276025714439249980),(44,1925166),(45,11806479192865622056977),(47,1974507),(48,74962256118053577792389167),(50,213858165866511),(53,15503089710),(54,999883789739106439),(55,1441218405574606903),(57,9150666050926558060591),(59,1630361895557357579),(60,1925351),(61,517249969361719402666559716810647616716840),(62,76171477306281111860953202),(63,428),(67,121510666362994),(69,37783175091511413495488558),(71,411078048215947592297046454630857218318378),(73,30790016876566),(74,139102583791803),(75,238),(76,113652235457531251960594505),(77,4464625524579582271513),(78,1974447),(79,999899734268338320),(80,981901281160552563),(82,128657490935834),(83,12766128746954876444698),(84,544757696995541912651406917772),(87,9335137998007966375991),(88,76171182126785309744570427),(89,12766200861174300074010),(93,999901931882307726),(94,69521278376631851853987955),(95,1035946122064060530),(96,1058472369222803631),(99,60150082125198666234387639801687269432),(100,75264487744112170787782809),(101,13355924648405873598509),(107,118209782341767),(108,963870386017198219),(109,1135012671697158205),(110,32038784983802034270830602),(111,37480722275687667914407976),(112,1540279456911474758),(113,626472622171607642006491906256),(114,911161350079068966706804695087),(115,28724166703),(118,16175030318),(119,7626493056676983223108830841110568),(120,139104395567159),(121,98410317701146),(122,139103053766684),(123,16107380817),(127,5132063720829809803319381054324850),(128,138554573144173),(129,120409073991837),(131,120410684416142),(133,1035946125889560726),(135,120409074098323),(136,56630755123222),(137,118210050842771),(138,614053020050929689506343215151),(139,1053962723422060682),(140,1053944570607689742),(141,63145348102836856805096877026569584666),(142,12952395791),(143,1121528813870399702),(144,1441214007528054825),(146,8191340775255485587591),(147,1892398),(148,139102919409821),(149,120409073827982),(150,432),(151,3858483556528270033699254185809302377705127942),(159,136903694131305),(160,3948013097827204268049),(162,222104838832168),(163,413),(169,9335174026811630346354),(173,1139547609620996210),(174,9187519000632232583282),(175,9335137998015013798062),(176,9187514497032605311176),(177,1072090530805345312993221902378),(178,8634062633022300176498),(180,842269347921576050),(182,47834259308566),(183,9150449851753615073327),(184,130872972157190267312922638),(186,9335043393282626437235),(187,15772377263),(189,11807033205447300923548),(190,9335174030110031011954),(191,30790016974870),(195,6936868843000473018281953585455155),(196,35738154885145),(197,517964540790104090),(198,1360113478899384334),(199,1135035763588825114),(200,1360113478899417102),(202,960732746783178471124440047654),(205,463903200903553035),(210,138542827675707),(213,8486322008206633984042),(219,132506856202426),(221,1396146674501730326),(222,102816619495563),(227,175926223011896),(228,1396146674501828646),(229,9335174031759029502066),(232,131951059542065),(234,1396146124410372118),(236,420),(237,1071983720074961031),(238,11437274089914821189654),(242,416),(243,11437526309087280939033),(244,424),(245,58830046847058),(246,517970588104065111),(247,1441220608355999797),(248,517972787932479526),(250,63779392733266),(252,45943645766385134998134831),(254,6125438744705404038538038238920710),(256,563016481593065532),(257,50032745693198),(258,4362567728),(264,96723216208178772049739824),(267,66527433523256),(270,544997684231667760),(272,4362534960),(273,1441257446358351928),(274,58830449360938),(277,28723617905),(278,11142617126028152528934),(280,63779392602162),(281,1080959577744744508),(283,4362567736),(284,4464630028179209642009),(285,11437373171306787553299),(287,62126769504303),(288,3948067150367910387726),(289,8634112159971199967296),(292,118761685926038),(295,58829979648070),(299,1035948325248360595),(300,62129386946608),(301,8855491117551835021354),(302,34456525915544702910005271),(303,6369300608055447539508555838513178),(306,70730646652354481600380956),(309,102816619585650),(310,307043890308155370335036063782),(311,102816350888050),(312,950361788171845811),(314,819754100241612915),(317,11142315338119445266446),(318,8486321959278500765718),(322,517967839459205205),(325,14429905074),(333,792357796619918106011788296298),(334,8191345281056015335538),(335,1360122824748253201),(341,100617260548135),(343,9298140883638609731611),(352,4868357695575536308215592518082608),(359,8855274924974552252467),(362,91282385702929208441708591),(363,896344759624742164816829767787),(364,71939646596776408078753966),(365,8043748798918967836787),(366,623979815102064580937245974554),(370,968370137488081042),(375,968390482211733654),(377,1121528812863652044),(378,1139547609352052850),(381,118211594469526),(382,1747465378990456861),(383,114855036976130557658103867),(384,1135039063197958186),(385,562985691509047338),(386,9187523502030620991545),(388,12550594707),(389,129665780637790831972638742),(390,4125806661722910743014262085153365794906062888),(399,222656742391880),(410,12618090917005437362198),(416,1116998272919207993),(421,120410953375858),(427,129205167079563),(432,1053945129088696492),(440,79169199677487),(441,15705333875),(447,139102986526891),(451,33853944816850376856010792),(452,12322934004626560786446),(456,9150666030035837517881),(460,139104395944141),(469,183623811153934),(474,139104933027954),(478,75264524664630714949877934),(481,4126125166683064173642484422395012804478689324),(486,896339319089546933522122850346),(487,13356510121307381653551),(490,487304290122605574295806762269036482232358),(494,1121522765482598514),(495,76473745654661923538010226),(496,864791194214989871),(497,7464223873909382567510261274902572),(498,1693419987324829752),(501,124258908258418),(505,8855473083360102506543),(510,134704335839346),(511,61479310120983582144144381721146966065),(513,1139547611030405301),(514,1711436585126035516),(517,1080969473349263407),(522,1540279456911474710),(526,7261682063566002567025611843829807),(531,990463861641951598581708652594),(532,4243233054552609906714),(551,1441214007528095791),(553,1657386792527921200),(554,11806479223652350386201),(558,1711436585663037500),(561,1711436585662906428),(563,136905641074802),(565,463901001410535438),(566,109417084915129658790273098),(569,67103463626397585247453299),(570,990912328102002771),(577,1139540462795399282),(578,1035946125889323158),(582,139102516387954),(592,4243233078744013266991),(598,61479310120983581885907971940762877992),(600,986406529451376754),(602,15436898419),(612,842273745968119942),(613,12322934006825852723217),(626,12282282122),(627,1540287703315832914),(636,1139534964968824946),(637,102265117949968),(651,626470506292979724547169566835),(659,124259646742642),(660,139101174456495),(667,129205166882955),(668,86319783485497),(672,4612172457219889520669),(678,9298239962829606625341),(679,1121520566459342962),(684,9335174018015335997554),(687,9003029041347177382002),(695,12618117929805699014681),(696,14698373290),(701,119857236893723),(713,9150449851753615007760),(715,569508639874179046496250413171),(719,1121520564580032626),(722,569508639874179046496250486899),(724,66524816007216),(725,76171514195260711850270835),(728,134152969150578),(729,1139547610090455154),(730,1099009712664731762),(734,9335052420824926757018),(740,1099002568590942322),(743,102816619479154),(746,139104932954226),(747,74054897643534910064017523),(748,1139540462728306802),(751,139104932921458),(756,6369256037377222894484793686614043),(757,32989308665882),(763,126456051392551),(770,136349978918928),(773,1062978718233084019),(779,481918149437308975),(780,409863304178384925),(781,139104932823154),(783,139104932790386),(787,139104932307058),(788,563009333223759931),(793,213856219643910),(797,222652312666118),(798,1558366974286454810),(802,72540862402183061842698299),(804,3547451),(808,213308745809960),(809,6125901788082387373775800200724527),(812,220455571390504),(813,3187043),(815,102816082509963),(818,8634112156672665083962),(823,842273197957398643),(827,118209782169742),(828,69520097640894297032425587),(833,35737886384145),(834,3547447),(836,626472622171607639805522198643),(837,127005875126410),(838,91277847448039477437923375),(840,13208332681418425950255),(841,13208332681419566800943),(842,129204361674891),(847,3547457),(848,11806479192865622130736),(851,569519521498012310903213572211),(855,75264635318068610969821394),(858,3514703),(862,109414686451030577359183970),(864,3449175),(866,3514711),(867,463901001343385614),(871,62126769537071),(872,3514715),(879,3449191),(884,6369444173129812637842476311650351),(887,3481963),(890,579423041849184339849221587059),(893,76473745587107379573063794),(895,1139547610090717298),(896,1139547610493419634),(897,16980344949),(899,517946396431958042),(900,1441187618846343197),(901,75264635367608206870896850),(909,856725237389530740534217719834),(911,131953073455153),(912,999917328870465671),(915,1085498914386649202),(921,1135044010865754227),(924,102816619348082),(931,1121499123834839191),(949,1135039060379123759),(963,105563586273341),(964,16107307089),(974,9150620988537844391975),(1006,13577920657409238900753),(1020,1657386792527601681),(1023,111829881547431942942285874),(1026,136354877808745),(1030,8338910223695779127410),(1031,3481903),(1033,1035949974515802259),(1036,9335174019114646208626),(1038,3481959),(1046,11142297321521979711530),(1047,121510666264714),(1048,1441214007528063023),(1050,118761685827734),(1053,11142315338119512449038),(1055,11437526296992653131814),(1065,3481935),(1068,3449143),(1072,35738087718941),(1073,563012080190840879),(1074,37783101309053013345042446),(1076,14698111110),(1080,3547439),(1083,3416445),(1086,136352328237113),(1088,106115422896301),(1091,842267148361449518),(1093,12550627462),(1107,544997681681326127),(1112,100617059188874),(1115,8486340029205837258813),(1116,9298212941231439749181),(1118,128658296430691),(1124,12550856851),(1125,9187564043225508741272),(1126,3481969),(1127,138553096110173),(1133,3449203),(1135,1504258906229702670),(1138,8486484158686758821927),(1142,17833685210871661313736710),(1143,1918659564040838266886),(1144,32340684347767820887670790),(1151,999895334879699079),(1157,1071985919098314891),(1164,1441220604597854264),(1170,3416427),(1179,1080943079768596527),(1185,999919527894032538),(1193,11142342363015744405542),(1197,14161502355),(1201,8855473083357954695207),(1216,14698373298),(1219,1121528813870252208),(1226,102816619380883),(1235,128108541304966),(1239,1121528813870252205),(1240,1035928531555958952),(1246,136904701575337),(1248,15772475614),(1253,623997044324487282064853745838),(1261,16175161563),(1263,136905573965977),(1264,11745247375),(1271,11806425149669825175577),(1278,12282159242),(1282,127005875183751),(1295,1071953479478657070),(1297,968376736504045703),(1301,120960977551547),(1317,1139547611030438069),(1318,8781690634858845749382),(1319,1035945574924869696),(1330,968376736503939206),(1331,15973703895),(1333,198465338834984),(1343,842273747646120104),(1346,1666466566462398514),(1354,1139544862318362829),(1356,9187519002281500024982),(1358,132505379938449),(1359,136903762043084),(1361,136903761952921),(1362,136905372664009),(1365,1441220604597854256),(1367,139103993299117),(1373,968376736504135827),(1375,136905372663977),(1378,842273747645841542),(1396,139104932790485),(1397,9187564044322335940742),(1398,1139547611365736648),(1404,1071983718196101225),(1410,12282175539),(1427,1581105),(1432,1053964373293752467),(1433,15772115083),(1437,648596970684858415),(1441,136901748514982),(1443,1747432393037717551),(1445,1819489987075645487),(1449,1071984270166769763),(1450,1085494517279621265),(1454,981904030141407378),(1464,1121523862846480534),(1465,977399328853729337),(1468,15772401839),(1474,14295900304),(1476,6899906535768877908119),(1478,98416425255046),(1496,1286160),(1500,1139544860774793372),(1505,11437499272096421175334),(1513,8670987648018593210506),(1516,9799082127),(1519,16175194339),(1541,13355929156955920621615),(1546,136349643120727),(1552,136353804386393),(1557,8597218688323234226386),(1564,12550791307),(1568,9298158927726081425501),(1580,12282093703),(1584,12618554848791562485782),(1585,9187577558970112794774),(1598,999919527893614667),(1603,1612345298024849446),(1605,127008022913199),(1606,11437499272096421175318),(1612,14630608971),(1614,75264524642109965081100456),(1615,121510062260368),(1636,837770148085809267),(1660,1139543212648169648),(1663,68723839295536),(1667,1139543212849725616),(1675,7261399777570449922909246547361830),(1680,11806461178466844139537),(1681,13355924648408021164079),(1694,1139543211104600221),(1697,1824007880823758854),(1699,1080995317913796655),(1701,108203104088588605979025455),(1710,1139547609285173400),(1716,12550750365),(1725,9298212957725321977899)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2571237 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd2c1da85590e15 0x156435741798002 0x616000834b076a 0x12ac06380cb0785) (w 0x22e04587f0818f 0xb02065c3030fd5 0x1c0c2ce40c7818e 0x68600b87848333)) (q (w 0x85a0d1c46713bd 0x8c20d3c14f15f2 0xbc430b41a98b6e 0xf434841b1849a) (w 0x5de0bb8784807b 0x1aba0d9c2d50f09 0xf460541c18002 0x1d2c0318118807b))) (q (q (w 0x6ca0e1c7850e3e 0x4f401189c116f2 0x1f6c000812d10e2 0x16cc13886fe8367) (w 0x5c09e81c2838b 0x31f411240178366 0x76446d85a1078e 0x423b41c38002)) (q (w 0x4c60008130839b 0x250a0e7c0010e41 0x461541d38002 0x2ee00080ba83af) (w 0x1a9a0f9c0011881 0x42de41f78002 0x84e00086f483ff 0x27a10bc0011025)))) (q (q (q (w 0x4598409f8002 0x89600088fe843f 0x175a113c00108e5 0x454c42298002) (w 0x4960008124845f 0x1b202ac00100a9 0x414e406d8002 0x5c02f81b68003)) (q (w 0x6de21b8238802f 0x1e120ccc2530331 0x6d43c242358ac2 0x1d603a8784836b) (w 0x1e120dfc1df037d 0x1c43c2416b82d6 0x7ee0fd878480e3 0x1e120b9c1df02e5))) (q (q (w 0x77c2cb42398d2a 0x91632f8784847b 0x1e12126c1df0b49 0x16d43c2426197a6) (w 0x99e4f0878484c7 0x2baa134c8b10f09 0x318c3c2427183be 0x9de645878484e7)) (q (w 0x327213cc1df1361 0x77c33c427f83be 0xa1e0ef86888507 0x272a0afc1df02bd) (w 0x2743c2428d83be 0x3260ef80c8813b 0xd8204fc1df013d 0x77c116429383be))))) (q (q (q (q (w 0x8961128784845b 0xef2119c1df0465 0x77c28b429583be 0xa660ef82d8852f) (w 0x1e1212dc1df04b5 0x5a43c2429d85ca 0xa8661c878482d3 0x152151c5290f09)) (q (w 0x3043c2405583be 0x77e0ef871e8183 0x1e1205ec0bd0f09 0x2bb42fa40d781ae) (w 0xca40d342a589e2 0x53c1038a1e834f 0x4b43428bc30442 0xae600b87b4854f))) (q (q (w 0x8d4153807103a1 0xadc14780730b52 0x1c63ef82b90f4a 0x12d403882870139) (w 0x85417380ee80e3 0x16a411b871d0432 0x2014039c2b7028e 0x17f403882b90f4a)) (q (w 0x274077c7df0fb6 0xd2c54e80e283a3 0x38e29e848301fe 0x2be15c80af01dd) (w 0x1a4c3e080e30bb1 0x1fa429e81d90dbe 0x57c2548071015e 0x8da038c0ef03a2)))) (q (q (q (w 0xae415b87a5034a 0x75a038c7df00e2 0x2be2fc85f5150a 0x38e0a98185010d) (w 0x75411d80b903f9 0x3fe16680ef82ae 0x11ac416803b01b9 0x3bc256403b8f4e)) (q (w 0xa0401d825305d2 0x83c3678121047e 0x1a1443881470d2e 0xee0ec88db025a) (w 0x114a06ec8190c35 0xc1426e825901be 0x51c37e85fd051e 0x1f0206fc281041e))) (q (q (w 0x48411f80df0076 0x1a5c2fe85e10d9e 0x2ba06fc2b9028e 0x2e431940af8886) (w 0x1d9405787c10476 0x7540ca819b056a 0x1eac4b182cf1786 0xa3c15c80df0fca)) (q (w 0x236c096868510e2 0x150c2ea40af83b2 0x140c05780e301ba 0x8c2038c07100b2) (w 0xca41e384bf027e 0x75405688350492 0x76436f812d0d0a 0x55c3e080af8886)))))) (q (q (q (q (q (w 0x27bc3f5803b0ed2 0x51c34b85e110c6 0x1dac02c403b84a6 0x3fa038c071002e) (w 0x88441682810566 0x4b43428871040a 0x2a8c0d182f281bb 0x2a940b0832681bf)) (q (w 0x17c03840ef953e 0x192437486a080e3 0x3fe176869f0d0a 0x4fe55182a50bf1) (w 0x1c20a9c1350ea1 0xac4186407180f2 0x58611f86cf0242 0x6160ec88db0331))) (q (q (w 0x5ea005c00b0fd1 0x2c25581850916 0x51c34b828f0fb2 0x5c03887a50f6a) (w 0x218415883fe82f7 0x61424580f50446 0x5ec2f087db117a 0x51c34b80170f6a)) (q (w 0x1c40ec88db04a6 0x23ba07ac7a50bfa 0x564046821505ce 0x2f0c6468221046e) (w 0x1a5c090812d0d0a 0x1f6c03b808d828e 0x2c25585a110fa 0x76446d828f0fb2)))) (q (q (q (w 0x2e12981e5124a 0x249436f80c70fc9 0x31e0ec88db03ca 0x16dc0468b730381) (w 0x167403b87c1078e 0x1f2445e87ff0b42 0x17843ec80c70fae 0x17f407a87b50016)) (q (w 0x76446d828f002e 0x94c03881e5124a 0x3f416e400b8f4a 0x11d203bc01701d6) (w 0x18a42d0836308f2 0x4043f088bd08da 0x236c00b80770f6a 0x1c40f2892503b2))) (q (q (w 0x1de00587a504a6 0x1dc3da82d70115 0x249400b87a50016 0x109a03bc07103ca) (w 0x22e478865904aa 0x1074346856b1815 0x1edc3dd87b90486 0xc445e1408d851e)) (q (w 0x94c30b81570d1a 0x5c04687a0818f 0x76436f812d10e2 0x1dc03881e5124a) (w 0x1fb401d829a811b 0x51c34b828f002e 0x2c046807700e2 0x31c065403b8f4a))))) (q (q (q (q (w 0xec065c253033a 0x1dc046800b0f4a 0x2e09688710d0a 0xbe41f1403b824e) (w 0x83c10840778a5a 0x21f4418408d8fda 0x3d614781470d2e 0x1fcc2d48135126d)) (q (w 0x18417580f50eea 0x5843f64061851e 0x236c12981470d2e 0x6a430840f583b2) (w 0xe429586330122 0x20ec32883e302aa 0x83c090883112a6 0x21c40a386fd0d2e))) (q (q (w 0xb9c214819d025a 0xe6129861705d2 0xe43ba829f02a5 0x3d40ce861705d6) (w 0x21c425c80610bc2 0xae42fe8253025a 0x1c401d800b002e 0x5c3b5400b8f4a)) (q (w 0x712005c03b0016 0x2c038828f1496 0xe409384b28073 0xedc28383aa8073) (w 0xee14f87f900c6 0x86c3a684df00e5 0x4d43b740618b52 0x1a5c15b870900c2)))) (q (q (q (w 0x17f415c87df028e 0x49c3ed800b0f4a 0xae445387de80c3 0xe2030c7db00c2) (w 0x1dba01cc06100e2 0x1ce36782eb0c4e 0x2c3d282b90fb6 0x36a01cc03900c2)) (q (w 0x88411b821b1762 0xa3c3ed87b5001a 0x3600b80710072 0xe43d2800b0161) (w 0xae400685e100e2 0x65412880648017 0xe60d3856e801b 0x4a2030c09d0015))) (q (q (w 0xdc3e4839906ee 0x1c1c0448d430c66 0x5540f08b47028a 0x13ec1738c8d1786) (w 0x82409686850d06 0x8dc03085a90416 0x1c415c82b70016 0x1a5c00b82b70446)) (q (w 0x185201bc2b9028e 0x21c3a78749079e 0x1c414781350052 0x8ec032408980c2) (w 0x1f642fb8b4704f6 0xa3c25980890f82 0x1a1443885a900e2 0xb9c0f28925025a))))))) (q (q (q (q (q (q (w 0x184341803709f6 0x22615c82b7046e 0x1d3c1a98b531815 0x14ac2768b550b1e) (w 0x2242ad8d071a7a 0x1a0c038848d09f6 0x81c0f2892500c2 0xae415b800b0b52)) (q (w 0x19413d4037806e 0x1a5c01b82228113 0xae415b8017028e 0x2461068604806f) (w 0xbac384800d0c2d 0x1e7413d80910eee 0x1eb415c828f0ca6 0x51c34b80610fde))) (q (q (w 0x1c401b812d10e2 0x9441488088801b 0x21c41028617168e 0x3201bc2b1025a) (w 0x2a006c00b009a 0x29ac2744089809a 0x65c104882c8123 0x4fc54f88ca8163)) (q (w 0x9fc14c8549137a 0x3d6275855b052a 0xf2090c17902f9 0x1edc121819d02ae) (w 0x79449286df0f72 0x4d43b8403d83b2 0x1a0c38481570e9a 0x1a140a386971786)))) (q (q (q (w 0x1e94030803d025a 0x4fe00b80710bfa 0x3743198311007d 0x2bc3e080b90476) (w 0x31c0ea8763032a 0x1924342887102ae 0xfe15a8253025a 0x1d8430b8133116d)) (q (w 0x4fc15a803f0fc6 0x1c400b8253007a 0x18400687a50bfa 0x17542bc85de807b) (w 0x34005803d012e 0x3d41b985de807b 0xa3c030803d09d6 0x36006800b00e2))) (q (q (w 0x71c11082f707a9 0x76436f81470d2e 0xac41598d16807b 0x1ebc0ab80b1007a) (w 0x1ea43d086650f4e 0x21c40058567002e 0x340ec86df025a 0xfc07f400b80e2)) (q (w 0x4d406d403d8fc6 0x2c690806f0e86 0x51c34b80170f42 0xa6a005c061001a) (w 0x1ed406587f1007a 0x1a5c14780170016 0x4b43428871028e 0x2e0308071001a))))) (q (q (q (q (w 0x6ec17b820b04b9 0x1a5c0e382210392 0xf60968685028e 0x19447681950391) (w 0x1f0411d819b00ce 0x2c259828f0052 0x82c05881570d0a 0x21c43d287f10d1a)) (q (w 0x1fac36382b9025a 0x184038800d1af6 0x186409a87788017 0x8343aa800b0faa) (w 0x1fc46bd87eb0d1a 0x1c4006812d10e2 0x2e15c80610f4a 0x18417680370fb1))) (q (q (w 0x51c34b800b1232 0x2e15c87a500e2 0x1a1415d803903cd 0x3603f86c5025a) (w 0x112005c0890015 0xaac4a9402986e6 0x1f5c61081f8806f 0x8241c340398fb6)) (q (w 0x7bc17f8201058a 0x1f8417689191556 0x159c00b84b5050e 0x46201fc7df0a06) (w 0xb9c047404586e2 0x4b4367823f10e2 0x1ed43ed819d041e 0x18600580170fb2)))) (q (q (q (w 0x187a032c28100ed 0x8340b8406796ba 0x95c434829c80e3 0xab40b581f701aa) (w 0x2f203bc0d701aa 0x9dc005879504ae 0x2c3ca80d500ee 0x1d7c16383e480ef)) (q (w 0x20143a58139182a 0x1392044c7df0fba 0x2240b580290472 0x5c3da800b0f2a) (w 0x1f040a3871d0dfa 0x17e2014c7db00ee 0xab40568111085a 0x7c425d814f09ba))) (q (q (w 0x1b7c3eb832f117a 0x1f64005879503b2 0x1f04014805900d6 0x2ec43b7402980ee) (w 0x1b3c0b882eb00c6 0x1ae06a820f025a 0xbac3b78539047d 0x4d411640778d9e)) (q (w 0x1f6c2018cc9029e 0x182047c00b0f2a 0x1f7c04784b900f2 0x21c4175876f00ee) (w 0x1f6c3b5812d0d9e 0x5c01487a50f6a 0x1de1a5810a8053 0x72a047c3b504e5)))))) (q (q (q (q (q (w 0x23e1da808f0186 0x4b2057cd47012d 0xbc3af40b182e2 0x1d2c09a81390ede) (w 0x4b4466869f0fba 0x1ed43d287df03d2 0x1643ec40bd802e 0x1e9404787e1006a)) (q (w 0x2f42f080170f6a 0x1f6c00587950052 0x1dbc09a8644806b 0x1f640808c990a82) (w 0x1f2430d87e100b2 0x1da047c7db010e 0xd4047807781aa 0x5c3da87a5017a))) (q (q (w 0xa400587950fb6 0x87407b8038806b 0x1e94005879500d6 0x1ed43ed8035041e) (w 0xe63eb87df002e 0x1e9401480730ed5 0xd43ed80170f6a 0xd609380298072)) (q (w 0xa425c80610f49 0xa60148079006a 0xab201ac0ad02d9 0x85c16d81f7004a) (w 0x274014403981aa 0x1f8422a875e80c3 0x14e15f805280d7 0x1ea039c00b0f29)))) (q (q (q (w 0x16e40f7820b0412 0x1f7c3f08cff05da 0x159c00b87a50f6a 0x51c39486970052) (w 0x12d4014850302be 0x14c430407b80c2 0x17f4094876f0446 0x14e00b87b50f4a)) (q (w 0x2645a583f1063d 0x33fc17684630b36 0x14c3f081b10b72 0x674288836306ce) (w 0x1f5c45e87d91816 0x5c3d287b50fbe 0x51c394871d0d2e 0x236c0f486ef103a))) (q (q (w 0x14e030807b03b2 0xfc45e8d230fb1 0x5c3d287b50f92 0x51c39486970052) (w 0x18402981e90dde 0x1fa01fc029009a 0x327c05440538616 0x1040a689af170a)) (q (w 0x8bc0b3813116e2 0x8f415680f909d6 0xa409a80d50012 0x276c022404180aa) (w 0x4d43a587c900c6 0x1b143da87d7066a 0x5c11e807f015a 0x1043e080550052))))) (q (q (q (q (w 0xfc0148133009a 0x1c2020c06100e6 0x4b415c874b00c6 0x1cc02080d1026a) (w 0xa24141404180c2 0xa455f85f504f2 0xe43e0805100ab 0x1682028c02913b6)) (q (w 0xaa412385eb0cca 0x2a7c1148a9501b6 0x3ac41a83c708ca 0xab433b8025039e) (w 0x35410b824d047a 0x1cc0208029002e 0x18401f81d911b6 0x1f5c45e8c86804b))) (q (q (w 0x4443eb4071829e 0x99203dc2ad015a 0x1ea047c771065e 0x1f0402a842d00e2) (w 0x1440f4881d004a 0x9601f806100e6 0xab421680ad00a5 0x17a42f5407180aa)) (q (w 0x2b417582a9048e 0x53c3d28053011e 0x192402a8071085a 0x9401c87c1025a) (w 0x18402080510572 0xa40268073007e 0x4d402e8044804b 0x3840568a4f0262)))) (q (q (q (w 0x5c03f86c5082a 0x41e38c210f82 0x3b402f848b03fe 0x3f409980250052) (w 0x1f7c03587a48003 0x51c34b81330572 0x4c43040018002 0x1dbc3ec82eb033a)) (q (w 0x3b402f82b90f4a 0x4b400080290016 0x4e43af4001804a 0x1d2c0ce829e8027) (w 0x17c04e87d90f4a 0x4b44388029026a 0x3cc14540398572 0x1e943b7857b05d6))) (q (q (w 0x1cc00082b90072 0x1f841d8802c807f 0x18c02d88df008a 0xa409a874b00c2) (w 0x214c0a386970002 0x1e9415c81e9103a 0xfc3e087d7065e 0x17ac582875e805b)) (q (w 0x1dbc2bd82eb005e 0xae43ef87a5005a 0x403981470d2e 0x97a000c029009a) (w 0xb600b80db055e 0x1f62017c48b0c35 0xbc3f0802b8056 0xae402f800b0f4a)))))))) (q (q (q (q (q (q (q (w 0x940008029013a 0x186c2438818805f 0x94039804d00ee 0x58a01fc0010052) (w 0x9402f800b1af6 0x82401582b90052 0x1e9401f80db040a 0x2c00b812d005e)) (q (w 0x9404e82b900be 0x19c37f40178052 0x2f7c29386fa805f 0x4841da80970c26) (w 0x60148001004a 0x1e94000802b0059 0xe4030812d0c92 0xa4012805f0016))) (q (q (w 0xb2c000c0170572 0x5e17180008017 0x2012c1af0001 0x6d400040298372) (w 0xb608680008057 0x201cc1090001 0x414000403f81f6 0x11616f80008083)) (q (w 0x2028c2e10001 0x44000405584d6 0x16e13780008023 0x2030c1ad0001) (w 0x220400040679116 0x1c64ad800080d7 0x2039c59f0001 0x15c40004077848a)))) (q (q (q (w 0x23e05d800080f7 0x204cc2610001 0x29fc00040a98206 0x2f653280008177) (w 0x2063c5cf0001 0x44c00040cb8b62 0x36e264800081af 0x206ec8c90001)) (q (w 0x19bc00040e19576 0x3ce1ab800081db 0x207bca2b0001 0x265400040f99446) (w 0x3f60de800081f7 0x207fcd690001 0x87c00041038526 0x4261848000820b))) (q (q (w 0x2085c7270001 0x2ccc000410d8a6e 0x44e5a180008223 0x208cc7470001) (w 0x2604000413f8e72 0x43e0878000828b 0x20a6c80d0001 0xa5c0004095812a)) (q (w 0x55635e800082a7 0x2025c04b0001 0x5a40004159910e 0x9e013800082bf) (w 0x20b0c2a10001 0x2b1400041638546 0x86010800082d3 0x20b5cb890001))))) (q (q (q (q (w 0x4ac0004125824a 0x606080008257 0xdfa005c00b0079 0x1ed201ec1290916) (w 0x3060d0887d046e 0xc02094c7870fc1 0x262015c1930056 0x2620bcc2351216)) (q (w 0x28203bc17900ee 0x1da04cc24915d2 0x840ac4077896a 0x7ec04b40118022) (w 0x45c00b8213020e 0x9c0bb8161005a 0x1ffc1e881868143 0x1f5c3e487d9065e))) (q (q (w 0x76436088db0f2a 0x9c05080770f82 0x57c112875e8143 0x1f040ec86c10ade) (w 0x1f7c3ca80a1004e 0x1f043eb832f0143 0x4a083c02d004e 0x504362874b0ade)) (q (w 0x1ed443e832f00fe 0x1f5c3e487df0fb2 0x9c3e081630f2a 0x282009c059020e) (w 0x1f841978787007e 0x4c3eb81a10182 0x4e01387c100b2 0x1f0437e871d0111)))) (q (q (q (w 0x51c01187b5004e 0x4e009809d0fb6 0x7b425d85e303e9 0x534255881d07a2) (w 0x1f2425987d903d2 0x2263e087d7065e 0x61a01ec03d0151 0x64c0e18117078e)) (q (w 0xb400b88bd02c2 0x1f0419787d90f2a 0x9c03f86c50fae 0x2860bb802d02be) (w 0x45c09583c70069 0xcbc050800300ea 0x1f0401687d702ee 0x12cc0174035804e))) (q (q (w 0xa14097405980b2 0x2e405a80b70692 0x93c0f586b50da2 0x1f6403f88bd02da) (w 0x1e5403b83d103da 0x1d63eb832f0f92 0xed402c805b04c5 0x1f0401a8075012e)) (q (w 0x9e00985e1004e 0x9c04e802b002d 0x1e1c08d4059806a 0x233c05282350002) (w 0x1ca402c80eb007e 0xac11581470da2 0x2743ed80270fc2 0x4c2000c0350f92)))))) (q (q (q (q (q (w 0x44c133801102d6 0x46000801301ba 0x4401c80dd04d1 0xe243a240018002) (w 0x49c00040118f6e 0x1f843c380568003 0x92c15881c88027 0x6040cb8090804f)) (q (w 0x642015c46b0d8e 0x63201ac1e9101e 0x9b40f84057964e 0x8840c1808a80b3) (w 0x236c00781e30b52 0x65c0ec86df1a96 0x1a140ab802700b2 0x5431d400f825a))) (q (q (w 0xadc41f81bb04aa 0x6341078b4b0056 0x1a144388027001e 0xd1c02c819f025a) (w 0x7c40ec86df1a96 0x2c9c01a400f82ae 0x44a00ac0170326 0x20bc305402782ce)) (q (w 0x840128aaf0a8a 0x9601280168057 0x1c407084cf05f5 0x1bf4032405b819e) (w 0x1c60a3823f0d9e 0x44c0b981490b55 0x52439940758002 0x1de089827102e6)))) (q (q (q (w 0x1f5c3ed80e50fbd 0xda045c1470dfa 0x1140c980090212 0x1d7a01bc1690002) (w 0x1e54022c7b513de 0x1f6c096869f0002 0xb6c19c80668123 0x2204ec1230082)) (q (w 0xb40878213024a 0x2a619c82da8143 0x2843e0805b0012 0x1e401380fd13fa) (w 0x4e404840a1812e 0x142050c0a1016f 0x112051c4850146 0x1163ed812d0d3e))) (q (q (w 0x3e405e40b98f2a 0x1f0410b8bd90cee 0x5a050c0a1016e 0x3140988b3b008e) (w 0x1f0405080010122 0x2f613a8050816f 0x292c05b80c1800a 0xb404e40b780f2)) (q (w 0x50a04ec7c1016e 0x3f407d8009140a 0x16c34540b7804e 0x27401380fd0f82) (w 0x110c04c405b812e 0xb403380b901a6 0x1f040d58193002e 0x6c00440998816))))) (q (q (q (q (w 0x50c07f803d0052 0x351c04f80c90cee 0x50a00dc001012e 0x1f04064801b007e) (w 0x4050805b0132 0x1a406c81308037 0xf600480298272 0x83c01a819301d9)) (q (w 0x2e34098805d0f6a 0xf400387db00a2 0x11201ec0c10002 0x3ac016871b0272) (w 0x1b442068001007a 0x2e34098403d80fe 0x14022c0011676 0x16e05e800700a2))) (q (q (w 0xb4076819304b5 0xf6000803d00b6 0x144004811900d9 0x104345405b81f6) (w 0x9c07e805b00d3 0xd602e803480b7 0x3fc08c81930262 0x1a400080b700a2)) (q (w 0x9c07e805b0816 0x403c8a4b007a 0x17dc4a9403d8036 0x64c3ed87b500b7) (w 0x4b44388001002e 0xd60c9803480d3 0x16e096887100b5 0x16c0c98d5d01d9)))) (q (q (q (w 0x409c87db0f6a 0xfcc01e801b081a 0x6e01e801b0002 0x21c43da80370fb5) (w 0xac0334037825a 0xda015c039005a 0xde0008d470222 0xac01b80250041)) (q (w 0xf400d80971a8e 0x19445c401b8002 0x83c227823f0fc2 0x1a7c3ed81350f6a) (w 0x409681470dfa 0x1e425c801b0bc2 0x9d40a581be8043 0x142012c051002e))) (q (q (w 0x3141f0402b808a 0xac00b80470262 0x5a01bc0210002 0xdc0698131006a) (w 0xd600080210816 0x64c02782270601 0x6c0158007002e 0x8603c80350042)) (q (w 0x8400180050049 0x86034800100f2 0x1b3a015c4a10fb1 0xd63da87db0252) (w 0x40108037807e 0x83c3ed40218036 0x1ed402e80d502e2 0x2ea01ec12d0cee))))))) (q (q (q (q (q (q (w 0x2400b805100c2 0x1ed2013c021004e 0x4c4205805d02e2 0x37401380d100da) (w 0x9e0108001025a 0x11600d802100ea 0x5c43d880110f75 0x4c4036805d0816)) (q (w 0xf435a804501a2 0x4013807f025a 0x400d80370042 0x6e0c980168023) (w 0x1f7c3da88a70f29 0x44010c0010fb6 0x4e459d808e804f 0x4e43a54037800e))) (q (q (w 0x1f64163803b0ebe 0x1bf406d81110fbe 0x51c11f86b510e2 0x44000807f025a) (w 0xf63ed87b5004e 0x1b4205805d0161 0xf406881310f6a 0x22a01ec0270002)) (q (w 0x17f434587c1014e 0x3e403f80350da2 0x10400480eb0002 0xfc3da80270072) (w 0x46008803d005a 0x9e042857f0bf1 0x299c2ad848901dd 0x50c54e8026806b)))) (q (q (q (w 0xf6c0628033006a 0x3dc0988a67083e 0x10c0238227039a 0x4400b8009009e) (w 0x407a828c804f 0x1d7c2fb81dc8067 0x1ed409686850f2a 0xcc0fb80ad018a)) (q (w 0x4004810d06e6 0x1d3a01ac0270022 0x6ac106874d0942 0x47c3da801b079a) (w 0x24086802906e6 0xd43e081e5124a 0x6e0088001004e 0x20404189870145))) (q (q (w 0x1c06681311676 0x1e5401587d6804f 0x1f0402f83730066 0x44000801b004e) (w 0x9e08680088037 0x1e1a014c04d0021 0x1bc007874b026a 0x1f5c45e87d91a42)) (q (w 0xa43ef87b50f2a 0x6c096869f0002 0x1e1c11b4027804e 0x1f22014c7b50fc2) (w 0x33e408287d9022a 0x1ed43ca87d70052 0x4d40418081009a 0x1c06681311676))))) (q (q (q (q (w 0x1d7a003c0370682 0x1f043ef8795036e 0x6c0138037000e 0x42003c0110002) (w 0x4012801b80be 0xe00380050006 0x1e082804b0011 0x1c0688c590261)) (q (w 0x7da003c01b0006 0x1643e1402581aa 0x5ac02981930f8a 0x1f02013c14f015a) (w 0x9c15482470062 0x10b408985f30b6e 0x3f42fe84f7157e 0x2243ef4027809a))) (q (q (w 0x2401280270053 0x96026800101f6 0x7416d81130051 0x940688131003e) (w 0x80a012c0fb009a 0xca43ec87c91932 0x35c02e80d505b6 0xc00d80070cee)) (q (w 0x408f8076804f 0x6c003802506e6 0xae01380110006 0x2b40618c2118c1) (w 0x1ed2018c07f0d8a 0x29340a7818d06e2 0x4b443883730ab6 0x4d400940358052)))) (q (q (q (w 0xc4098805d006a 0x9400080270056 0x44001801b000e 0xa42ad81da804b) (w 0x7c00e82db0226 0x9400280d10262 0xc00d8373000e 0xb405440038022)) (q (w 0x292002c0d30082 0x3c4081817508f2 0x1fc36887c10e36 0x401980050026) (w 0xb4020803f01d6 0xdcc008800300ce 0x12ac00740078036 0x1ed42fe87d90fae))) (q (q (w 0xb401f818f0f2a 0x2cc3e0400f81d6 0x6c003800e8023 0x22003c0030002) (w 0xc020803901f2 0x1b440084007800e 0x3ac00d800700fe 0x1f6a001c003005a)) (q (w 0x4b443885f7045a 0x408e8014800f 0x3e03380098006 0x14000805f000d) (w 0x3c09e80230012 0x18f447240078006 0x4740a9805702ea 0x1fc36880eb015e)))))) (q (q (q (q (q (w 0x63c011812d10e2 0x400280070fb2 0x10401f80eb0006 0x160078009005a) (w 0x1f04467818b0f91 0xb401f8005012a 0xe001800901d6 0x8842c9803b0721)) (q (w 0x39c35a840b011a 0x1bf409688710d3e 0xc0ad4005828e 0x62417c800a800f) (w 0x2e15a80928013 0x3e0c980eb002d 0x12c40b2804f00f5 0x1c43f04011805a))) (q (q (w 0x22009c20f0fb2 0x1e542fb87e1056a 0x2600180010ebe 0x56001804d0242) (w 0x1e542fb80b50015 0x13400a87c10ebe 0x2e04887b50002 0xbba00ac04d0121)) (q (w 0x91c1fe817f015a 0x185430981030a92 0xc00080f109f2 0x4404387950012) (w 0xc02f80150966 0x2c1a080910f6a 0x5e02f8090802b 0x40c12385f70391)))) (q (q (q (w 0x134078812d0d0a 0x343af401b8002 0x6c004855b0fbe 0x1f0461080170f2a) (w 0x2440058341002a 0x1540a240098f6a 0xa2a005c0030012 0x4fa006c00300aa)) (q (w 0x31a00ac0090006 0x3cc2598097099a 0x340a6801513fa 0x2c001800900aa) (w 0x186c00380868013 0x1ac08140078006 0x2e00081d5048e 0x5741a581d30091))) (q (q (w 0x17c0d9400d8006 0xb400640158012 0x2940078300801b 0x1d2c0318864801f) (w 0x1f2409e878903be 0x1f6c003800d0fc2 0x1e02687d90002 0xf1c18f832b02d9)) (q (w 0x10141fc81f30902 0x196c0a882fd08ba 0x554257800b0db2 0x1dbc3ed8101016a) (w 0x4dc016875f0fc2 0x254001804d0972 0x76442c81470e52 0x1c3e081e5124a))))) (q (q (q (q (w 0x400480150fb2 0x2c467800e8017 0x4dc0268007012a 0x2ee2003c009002a) (w 0x2e2a783b50b92 0x9f2006c0030021 0x12141f580ad048e 0x2940f580eb078e)) (q (w 0x43ec80230f92 0x12cc005800d119e 0x2409b8015000e 0x18c120400b8006) (w 0x409e874b0fae 0x2c3e080150fb2 0x1d2a003c0070012 0x443e4813d0996))) (q (q (w 0x243ec81e910a6 0x2e00187db0002 0x15f418d400f809a 0x722008c0970c2a) (w 0x1d7c2fb87df0576 0x21c008807d048e 0x2c04b810b001a 0x240ec88590046)) (q (w 0x54003800f0002 0x26c3af400b8006 0x30843e080030fbe 0x8c3ca80070016) (w 0x121c30d40078012 0x1c001861f1546 0x111c27a87008013 0x1c00186ff07be)))) (q (q (q (w 0xe5c55187008017 0x186c01785d50986 0xed404b80cb05ea 0x2600180070012) (w 0x8ca006c0130001 0x1c09c81330a9a 0x12e43da800d0002 0x2603c80090bc2)) (q (w 0x1c3da81390009 0x134000800900f2 0x1f0409c83f2800b 0x14003800101c6) (w 0x404b8d470006 0x4e40034009800a 0x260048020801b 0x4cc3f087870465))) (q (q (w 0x4004800d000e 0x2c01740098f6a 0x17c004400b8006 0xed4065800a801f) (w 0x269a005c0030242 0x2ac2fc80e90032 0x110c1ee80bf106a 0x1cc00380c50266)) (q (w 0x3c00284b30006 0x10b427387d68023 0x74c1e383fd0bea 0x764360802d00a2) (w 0x16dc3c384628027 0x4c0d188cf0abe 0x1c0f2887701be 0x443f087c10006))))))))) (q (w 0x2400784b30016 0x160038133000a 0x4006816f0f69 0x30c09f4001800a) (w 0x600380030002 0x813b000d 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h48 h55 h59 h61 h79 h80 h92 h94 h95 h112 h123 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2571237 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1179 u95 95),(R u98 Z2154 98),Z3194⟩,⟨(R u80 Z387 80),(R u18 Z1299 18),Z2349,Z3577⟩,⟨Z652,Z1525,(R Z2699 u114 114),Z3828⟩,⟨(R u18 Z983 18),(R u34 Z1911 34),Z2895,Z4023⟩⟩,⟨⟨(R u65 Z128 65),Z1212,Z2205,(R u127 Z3260 127)⟩,⟨(R u65 Z450 65),(R Z1367 u59 59),(R u63 (R u39 Z2399 39) 63),Z3620⟩,⟨(R Z722 u94 94),(R u98 Z1735 98),(R Z2747 u125 125),Z3861⟩,⟨Z1043,(R u39 Z1969 39),(R (R Z2938 u59 59) u61 61),Z4050⟩⟩,⟨⟨(R u65 Z221 65),Z1232,Z2258,Z3331⟩,⟨(R u79 Z543 79),Z1410,(R (R Z2620 u55 55) u59 59),Z3719⟩,⟨(R u80 Z820 80),Z1799,Z2783,Z3901⟩,⟨(R Z1074 u81 81),(R (R Z2059 u103 103) u112 112),(R Z2989 u50 50),(R (R Z4115 u48 48) u112 112)⟩⟩,⟨⟨(R u39 Z307 39),Z1264,Z2303,Z3496⟩,⟨Z585,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2655,Z3789⟩,⟨Z949,(R u98 Z1841 98),(R u127 Z2847 127),Z3934⟩,⟨Z1130,Z2102,Z3071,(R (R Z4140 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1184,(R u98 Z2161 98),(R Z3200 u61 61)⟩,⟨(R u1 Z417 1),(R u82 Z1323 82),Z2364,Z3591⟩,⟨(R u79 Z658 79),(R u63 Z1566 63),Z2719,Z3833⟩,⟨(R u82 Z1000 82),(R u34 Z1924 34),(R Z2906 u128 128),Z4029⟩⟩,⟨⟨Z141,Z1216,(R Z2221 u123 123),(R u63 Z3268 63)⟩,⟨(R Z509 u66 66),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2488,Z3641⟩,⟨(R u80 (R u79 Z755 79) 80),Z1746,(R Z2752 u125 125),Z3873⟩,⟨Z1051,(R (R u39 Z1979 39) u55 55),Z2958,Z4060⟩⟩,⟨⟨(R u65 Z233 65),Z1236,(R Z2270 u112 112),Z3339⟩,⟨Z548,Z1414,Z2627,Z3725⟩,⟨(R u82 Z907 82),(R u34 Z1810 34),Z2793,Z3908⟩,⟨(R u18 Z1083 18),Z2065,Z2994,(R (R Z4124 u48 48) u112 112)⟩⟩,⟨⟨(R u79 Z328 79),Z1273,Z2315,Z3524⟩,⟨(R Z615 u92 92),Z1502,(R Z2673 u50 50),Z3801⟩,⟨Z960,(R u39 Z1866 39),Z2871,Z3939⟩,⟨(R Z1151 u55 55),(R Z2111 u97 97),(R Z3093 u59 59),Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1192,Z2179,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R u1 Z424 1),Z1343,(R Z2376 u112 112),Z3596⟩,⟨Z664,Z1617,(R (R Z2726 u55 55) u61 61),Z3840⟩,⟨(R Z1021 u92 92),(R u98 Z1938 98),(R Z2911 u128 128),Z4035⟩⟩,⟨⟨(R Z189 u66 66),Z1223,Z2227,(R Z3290 u48 48)⟩,⟨Z516,Z1395,Z2525,Z3683⟩,⟨(R (R u79 Z776 79) u95 95),(R u39 Z1764 39),Z2761,Z3881⟩,⟨Z1059,Z2011,(R Z2962 u123 123),Z4068⟩⟩,⟨⟨Z244,Z1247,(R Z2275 u112 112),Z3403⟩,⟨(R u79 Z555 79),Z1464,(R Z2641 u123 123),Z3739⟩,⟨Z922,Z1824,(R Z2801 u114 114),Z3914⟩,⟨(R u18 Z1095 18),Z2076,Z3003,Z4130⟩⟩,⟨⟨(R u79 Z334 79),(R Z1282 u81 81),(R Z2325 u125 125),Z3540⟩,⟨Z628,Z1507,Z2681,Z3808⟩,⟨(R Z964 u81 81),Z1887,(R Z2880 u55 55),Z3955⟩,⟨Z1156,(R u34 Z2122 34),(R (R Z3118 u123 123) u128 128),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1200,(R Z2196 u59 59),(R u63 Z3235 63)⟩,⟨(R u65 Z443 65),Z1355,(R Z2381 u112 112),Z3615⟩,⟨Z691,(R Z1631 u16 16),Z2736,Z3849⟩,⟨Z1032,(R u98 Z1949 98),Z2922,Z4045⟩⟩,⟨⟨(R u1 Z205 1),Z1227,(R Z2249 u48 48),Z3324⟩,⟨Z532,Z1403,Z2594,Z3691⟩,⟨(R u80 (R u79 Z808 79) 80),Z1792,(R Z2778 u50 50),Z3885⟩,⟨Z1069,Z2030,Z2966,Z4074⟩⟩,⟨⟨(R Z295 u66 66),(R Z1256 u17 17),(R Z2297 u61 61),Z3488⟩,⟨Z562,(R Z1473 u61 61),(R Z2645 u123 123),Z3773⟩,⟨Z937,(R u98 Z1836 98),(R u127 Z2834 127),Z3924⟩,⟨(R u82 Z1115 82),(R Z2086 u33 33),(R Z3013 u114 114),(R (R Z4136 u48 48) u112 112)⟩⟩,⟨⟨Z363,(R Z1287 u81 81),Z2329,Z3559⟩,⟨(R u79 Z646 79),Z1515,Z2693,Z3817⟩,⟨(R u18 Z971 18),(R (R Z1904 u97 97) u103 103),Z2886,Z3960⟩,⟨Z1168,(R u34 Z2134 34),(R (R (R Z3122 u92 92) u123 123) u128 128),Z1168⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1180 u95 95),(R u98 Z2157 98),Z3195⟩,⟨(R u80 Z388 80),(R u18 Z1302 18),Z2361,Z3578⟩,⟨Z654,(R u63 Z1557 63),Z2700,Z3829⟩,⟨(R u18 Z985 18),(R u34 Z1916 34),Z2897,Z4024⟩⟩,⟨⟨(R u65 Z129 65),Z1213,Z2211,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u65 Z452 65),Z1381,(R u127 Z2420 127),Z3632⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1736 98),(R Z2748 u125 125),Z3862⟩,⟨(R Z1044 u17 17),(R u39 Z1971 39),Z2946,Z4055⟩⟩,⟨⟨(R u65 Z226 65),Z1233,Z2259,Z3333⟩,⟨(R u79 Z544 79),Z1411,Z2621,Z3721⟩,⟨(R (R u80 Z829 80) u112 112),(R u34 Z1800 34),Z2787,Z3902⟩,⟨Z1076,(R (R Z2061 u103 103) u112 112),(R Z2990 u50 50),Z4118⟩⟩,⟨⟨(R u39 Z310 39),Z1265,Z2307,Z3498⟩,⟨(R Z588 u16 16),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2656,Z3791⟩,⟨Z950,Z1852,(R u127 Z2850 127),Z3935⟩,⟨Z1132,Z2103,Z3085,Z4153⟩⟩⟩,⟨⟨⟨Z88,Z1187,(R u98 Z2163 98),(R Z3201 u61 61)⟩,⟨(R u1 Z420 1),(R u82 Z1334 82),Z2365,Z3593⟩,⟨(R u79 Z659 79),(R u63 Z1568 63),(R (R Z2721 u55 55) u61 61),Z3835⟩,⟨(R u82 Z1008 82),(R u98 Z1932 98),(R Z2907 u128 128),Z4030⟩⟩,⟨⟨Z146,Z1217,(R Z2222 u123 123),(R u63 Z3269 63)⟩,⟨(R Z510 u66 66),(R (R Z1391 u92 92) u123 123),Z2499,Z3658⟩,⟨(R u80 (R u79 Z757 79) 80),(R u39 Z1751 39),Z2753,Z3874⟩,⟨Z1053,(R (R u39 Z1982 39) u55 55),(R (R Z2959 u123 123) u125 125),Z4061⟩⟩,⟨⟨(R u65 Z237 65),Z1239,(R Z2271 u112 112),Z3341⟩,⟨(R u79 Z550 79),Z1447,Z2632,Z3733⟩,⟨(R u82 Z910 82),(R u34 Z1811 34),Z2794,(R (R Z3909 u48 48) u112 112)⟩,⟨(R u18 Z1087 18),Z2067,Z2995,Z4127⟩⟩,⟨⟨Z329,Z1274,Z2320,Z3536⟩,⟨Z618,Z1503,Z2678,Z3803⟩,⟨Z961,(R u39 Z1867 39),Z2872,Z3945⟩,⟨(R Z1153 u55 55),(R Z2112 u97 97),(R Z3094 u59 59),Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1196,(R Z2191 u59 59),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z429,Z1344,(R Z2377 u112 112),Z3602⟩,⟨Z669,Z1628,Z2727,Z3841⟩,⟨Z1023,(R u98 Z1942 98),Z2912,Z4040⟩⟩,⟨⟨(R Z191 u66 66),Z1224,Z2231,Z3317⟩,⟨Z521,Z1399,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3684⟩,⟨(R u80 (R u79 Z804 79) 80),(R u39 Z1765 39),Z2767,Z3882⟩,⟨Z1063,(R u39 Z2014 39),(R Z2963 u125 125),Z4069⟩⟩,⟨⟨Z249,Z1248,Z2276,Z3408⟩,⟨(R u79 Z556 79),(R Z1469 u61 61),(R Z2642 u123 123),Z3756⟩,⟨Z926,(R u98 Z1826 98),(R Z2802 u114 114),Z3916⟩,⟨(R u82 Z1103 82),Z2077,Z3004,Z4131⟩⟩,⟨⟨(R u79 Z340 79),(R Z1283 u81 81),(R Z2326 u125 125),Z3542⟩,⟨Z637,Z1508,Z2682,Z3809⟩,⟨(R Z966 u81 81),Z1898,(R Z2881 u55 55),Z3956⟩,⟨Z1158,(R u34 Z2125 34),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1202,Z2197,(R u63 Z3236 63)⟩,⟨(R u65 Z446 65),(R Z1363 u59 59),Z2382,Z3616⟩,⟨(R Z694 u16 16),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z2738,Z3854⟩,⟨Z1037,(R u98 Z1950 98),(R (R Z2933 u59 59) u61 61),Z4046⟩⟩,⟨⟨(R u1 Z206 1),Z1228,Z2252,Z3325⟩,⟨(R u79 Z539 79),Z1404,(R (R Z2615 u55 55) u59 59),Z3706⟩,⟨(R u80 (R u79 Z809 79) 80),(R (R Z1793 u97 97) u103 103),(R Z2779 u50 50),Z3886⟩,⟨(R Z1070 u81 81),(R Z2037 u48 48),Z2968,Z4075⟩⟩,⟨⟨(R Z299 u66 66),(R Z1259 u17 17),(R Z2299 u61 61),Z3491⟩,⟨Z565,Z1490,(R Z2646 u123 123),Z3784⟩,⟨(R Z940 u17 17),(R u98 Z1837 98),(R u127 Z2837 127),Z3925⟩,⟨(R u82 Z1121 82),Z2091,(R Z3015 u114 114),(R (R Z4137 u48 48) u112 112)⟩⟩,⟨⟨(R Z377 u16 16),Z1288,Z2337,Z3572⟩,⟨(R u79 Z647 79),Z1516,(R Z2694 u114 114),Z3823⟩,⟨(R u18 Z972 18),Z1905,Z2888,Z4017⟩,⟨Z1171,(R u98 Z2145 98),(R (R Z3123 u92 92) u128 128),Z1171⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1181 u95 95),(R u98 Z2158 98),(R Z3198 u61 61)⟩,⟨Z402,(R u18 Z1303 18),Z2362,Z3579⟩,⟨(R u79 Z656 79),(R u63 Z1560 63),Z2707,Z3830⟩,⟨(R u18 Z986 18),(R u34 Z1917 34),Z2898,(R (R Z4025 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z130 65),Z1214,(R Z2217 u123 123),(R u63 Z3265 63)⟩,⟨Z460,(R (R Z1388 u92 92) u95 95),(R u127 (R u79 Z2424 79) 127),Z3635⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1739 98),(R Z2750 u125 125),Z3864⟩,⟨(R Z1046 u17 17),(R u39 Z1973 39),Z2947,(R (R Z4056 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z231 65),Z1234,Z2265,Z3335⟩,⟨(R u79 Z545 79),Z1412,Z2623,Z3722⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1801 34),Z2788,Z3903⟩,⟨(R u18 Z1077 18),(R (R Z2062 u103 103) u112 112),(R Z2991 u50 50),Z4119⟩⟩,⟨⟨(R u39 Z316 39),Z1267,Z2309,Z3517⟩,⟨(R u80 Z598 80),(R (R Z1499 u95 95) u125 125),Z2665,Z3792⟩,⟨Z951,(R u39 Z1854 39),(R Z2855 u103 103),Z3936⟩,⟨Z1135,Z2106,Z3090,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1190,Z2170,Z3220⟩,⟨(R u1 Z421 1),(R (R Z1337 u92 92) u94 94),Z2374,Z3594⟩,⟨(R u79 Z660 79),(R u63 Z1571 63),(R (R Z2722 u55 55) u61 61),Z3837⟩,⟨(R u82 Z1009 82),(R u98 Z1936 98),(R Z2909 u128 128),Z4031⟩⟩,⟨⟨Z159,Z1218,Z2223,(R u63 Z3271 63)⟩,⟨Z512,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3680⟩,⟨(R u80 (R u79 Z759 79) 80),(R u39 Z1752 39),Z2755,Z3875⟩,⟨Z1057,(R (R u39 Z1983 39) u55 55),(R (R Z2960 u123 123) u125 125),Z4063⟩⟩,⟨⟨(R u65 Z238 65),Z1242,(R Z2272 u112 112),Z3397⟩,⟨(R u79 Z551 79),Z1452,Z2633,Z3735⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1813 34),Z2795,Z3912⟩,⟨(R u18 Z1089 18),Z2070,Z2997,Z4128⟩⟩,⟨⟨(R u79 Z331 79),Z1277,(R Z2323 u125 125),Z3538⟩,⟨Z625,Z1504,Z2679,Z3805⟩,⟨Z962,(R u39 Z1868 39),Z2875,Z3946⟩,⟨(R Z1154 u55 55),(R Z2114 u97 97),(R Z3096 u59 59),Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1197,(R Z2193 u59 59),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R u65 Z437 65),Z1346,(R Z2378 u112 112),Z3613⟩,⟨Z671,(R Z1629 u16 16),Z2730,Z3847⟩,⟨Z1025,(R u98 Z1943 98),Z2920,(R (R Z4041 u48 48) u112 112)⟩⟩,⟨⟨(R Z193 u66 66),Z1225,Z2232,Z3318⟩,⟨Z522,Z1400,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3686⟩,⟨(R u80 (R u79 Z805 79) 80),Z1780,Z2768,Z3883⟩,⟨Z1064,(R u39 Z2017 39),(R (R Z2964 u123 123) u125 125),(R (R Z4070 u48 48) u112 112)⟩⟩,⟨⟨Z261,Z1251,Z2281,Z3437⟩,⟨(R u79 Z557 79),(R Z1470 u61 61),Z2643,Z3763⟩,⟨Z934,(R u98 Z1827 98),(R Z2804 u114 114),Z3917⟩,⟨(R u82 Z1109 82),Z2080,Z3007,Z4132⟩⟩,⟨⟨(R u79 Z343 79),(R Z1285 u81 81),(R Z2327 u125 125),Z3543⟩,⟨Z638,Z1510,Z2690,Z3810⟩,⟨(R Z967 u81 81),(R (R Z1900 u97 97) u103 103),(R Z2883 u55 55),Z3957⟩,⟨Z1159,(R u34 Z2128 34),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1210,Z2198,(R u63 Z3246 63)⟩,⟨(R u65 Z447 65),(R Z1364 u59 59),(R u63 Z2394 63),Z3617⟩,⟨(R u80 Z701 80),(R u34 Z1719 34),Z2739,Z3858⟩,⟨Z1038,Z1955,(R (R Z2934 u59 59) u61 61),Z4048⟩⟩,⟨⟨(R u1 Z207 1),Z1230,Z2253,Z3327⟩,⟨Z541,Z1406,(R (R Z2616 u55 55) u59 59),Z3716⟩,⟨(R u80 (R u79 Z811 79) 80),(R (R Z1794 u97 97) u103 103),Z2781,Z3890⟩,⟨(R Z1071 u81 81),Z2053,Z2977,Z4077⟩⟩,⟨⟨Z300,(R Z1260 u17 17),(R Z2300 u61 61),Z3493⟩,⟨Z573,(R (R Z1494 u94 94) u95 95),Z2647,Z3786⟩,⟨(R Z941 u17 17),(R u98 Z1839 98),(R u127 Z2841 127),Z3930⟩,⟨(R Z1126 u94 94),Z2093,(R Z3016 u114 114),(R (R Z4138 u48 48) u112 112)⟩⟩,⟨⟨(R Z378 u16 16),(R u18 Z1290 18),Z2339,Z3574⟩,⟨(R u79 Z648 79),Z1519,(R Z2696 u114 114),Z3826⟩,⟨(R u18 Z974 18),(R u34 Z1906 34),Z2889,Z4018⟩,⟨(R Z1176 u95 95),(R u98 Z2148 98),Z3177,(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1182,(R u98 Z2160 98),(R Z3199 u61 61)⟩,⟨(R u1 Z415 1),(R u18 Z1306 18),Z2363,Z3589⟩,⟨(R u79 Z657 79),(R u63 Z1562 63),Z2710,Z3832⟩,⟨(R u82 Z997 82),(R u34 Z1922 34),Z2904,Z4028⟩⟩,⟨⟨Z139,Z1215,(R Z2219 u123 123),(R u63 Z3266 63)⟩,⟨(R Z507 u66 66),(R (R (R Z1389 u92 92) u95 95) u123 123),(R u127 (R u79 Z2427 79) 127),Z3639⟩,⟨(R u80 (R u79 Z754 79) 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2751 u125 125),Z3866⟩,⟨(R Z1048 u17 17),(R u39 Z1976 39),Z2948,Z4059⟩⟩,⟨⟨(R u65 Z232 65),Z1235,Z2269,Z3337⟩,⟨Z546,Z1413,Z2624,Z3724⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),Z2789,Z3907⟩,⟨(R u18 Z1081 18),Z2064,Z2992,Z4120⟩⟩,⟨⟨(R u39 Z319 39),Z1268,Z2311,Z3521⟩,⟨Z600,Z1501,(R Z2671 u50 50),Z3800⟩,⟨Z952,(R u39 Z1855 39),Z2859,Z3938⟩,⟨Z1140,Z2109,(R Z3092 u59 59),Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1191,Z2172,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u1 Z423 1),Z1341,Z2375,Z3595⟩,⟨Z663,Z1606,(R (R Z2724 u55 55) u61 61),Z3839⟩,⟨(R u82 Z1012 82),(R u98 Z1937 98),(R Z2910 u128 128),Z4034⟩⟩,⟨⟨Z173,Z1222,Z2226,(R u63 Z3273 63)⟩,⟨Z515,(R (R Z1393 u95 95) u123 123),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3682⟩,⟨(R u79 Z765 79),(R u39 Z1763 39),Z2757,Z3880⟩,⟨Z1058,(R (R u39 Z1984 39) u55 55),(R (R Z2961 u123 123) u125 125),Z4064⟩⟩,⟨⟨(R u65 Z239 65),Z1245,(R Z2274 u112 112),Z3399⟩,⟨Z554,Z1455,Z2639,Z3738⟩,⟨Z917,(R u34 Z1815 34),Z2799,Z3913⟩,⟨(R u18 Z1094 18),Z2074,Z2998,Z4129⟩⟩,⟨⟨Z332,Z1280,Z2324,Z3539⟩,⟨Z626,Z1506,Z2680,Z3806⟩,⟨Z963,Z1886,Z2878,(R (R Z3952 u48 48) u112 112)⟩,⟨(R Z1155 u55 55),(R Z2115 u97 97),Z3111,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1199,(R Z2195 u59 59),(R (R Z3229 u94 94) u128 128)⟩,⟨(R u65 Z441 65),Z1349,(R Z2379 u112 112),Z3614⟩,⟨Z677,(R Z1630 u16 16),Z2733,Z3848⟩,⟨Z1027,(R u98 Z1948 98),Z2921,Z4044⟩⟩,⟨⟨Z194,Z1226,Z2233,Z3323⟩,⟨Z528,Z1401,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3688⟩,⟨(R u80 (R u79 Z806 79) 80),Z1781,(R Z2776 u50 50),Z3884⟩,⟨Z1065,(R u39 Z2021 39),Z2965,Z4073⟩⟩,⟨⟨(R Z294 u66 66),Z1254,Z2294,Z3452⟩,⟨Z558,(R Z1471 u61 61),(R Z2644 u123 123),Z3765⟩,⟨Z935,(R u98 Z1828 98),(R Z2805 u114 114),Z3923⟩,⟨(R u82 Z1114 82),Z2083,Z3010,(R (R Z4135 u48 48) u112 112)⟩⟩,⟨⟨(R Z349 u103 103),(R Z1286 u81 81),(R Z2328 u125 125),Z3553⟩,⟨(R u79 Z645 79),Z1513,Z2691,Z3813⟩,⟨Z970,(R (R Z1901 u97 97) u103 103),(R Z2884 u55 55),Z3959⟩,⟨Z1162,(R u34 Z2131 34),(R (R Z3121 u92 92) u123 123),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1211,Z2200,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R u65 Z449 65),(R Z1366 u59 59),(R u63 (R u39 Z2396 39) 63),Z3619⟩,⟨(R u80 Z712 80),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2742,Z3860⟩,⟨Z1039,(R u39 Z1960 39),(R (R Z2935 u59 59) u61 61),Z4049⟩⟩,⟨⟨(R u1 Z211 1),Z1231,Z2257,Z3328⟩,⟨Z542,Z1407,(R (R Z2619 u55 55) u59 59),Z3718⟩,⟨(R u80 Z817 80),(R (R Z1795 u97 97) u103 103),Z2782,Z3900⟩,⟨(R Z1072 u81 81),Z2056,Z2978,Z4078⟩⟩,⟨⟨(R u39 Z304 39),Z1262,(R Z2302 u61 61),Z3495⟩,⟨Z575,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2652,Z3787⟩,⟨Z948,(R u98 Z1840 98),(R u127 Z2843 127),(R (R Z3931 u48 48) u112 112)⟩,⟨Z1129,Z2096,(R Z3017 u114 114),(R (R Z4139 u48 48) u112 112)⟩⟩,⟨⟨(R u80 Z381 80),(R u18 Z1293 18),Z2348,Z3575⟩,⟨Z650,Z1520,(R Z2697 u114 114),Z3827⟩,⟨(R u18 Z981 18),(R u34 Z1910 34),Z2892,Z4019⟩,⟨(R Z1177 u95 95),(R u98 Z2151 98),Z3192,(R Z1177 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
